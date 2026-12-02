"""Rebuild the two cited OMA modules and audit the new proof in the pinned project."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

HERE = Path(__file__).resolve().parent
REVISION = "1c0aa067f142dec047a178cb3969767365fe5938"
DEPENDENCIES = (
    ("statements/oeis-a399743.lean", "2f4b03aedfe343eceaebc66975b74598a76cad09",
     "OMAStatements/S_oeis_a399743.lean"),
    ("reductions/oeis-a399743.R1.lean", "755d1751dda2629048921f34c23cbe6b56d1ca9e",
     "OMAReductions/R_oeis_a399743_R1.lean"),
)
THEOREMS = ("stretched_log_lower_by_parity", "log_cost_square_by_parity",
            "no_polylog_bound_by_parity", "folded_no_polylog_bound")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def fetch_public_objects(root):
    """Fetch only the two pinned blobs over Git's public upload-pack service."""
    store = root / "pinned-objects.git"
    env = {**os.environ, "GIT_TERMINAL_PROMPT": "0", "GCM_INTERACTIVE": "Never"}
    try:
        subprocess.run(["git", "init", "--quiet", "--bare", str(store)], env=env, check=True)
    except (OSError, subprocess.SubprocessError):
        return None
    git = ["git", "-C", str(store), "-c", "credential.helper=", "-c", "http.extraHeader=",
           "-c", "protocol.version=2", "-c", "http.lowSpeedTime=15", "-c", "http.lowSpeedLimit=100"]
    if os.name == "nt":
        git.extend(["-c", "http.sslBackend=openssl"])
    objects = [blob for _, blob, _ in DEPENDENCIES]
    for owner in ("lefttosolve2", "thesky1231"):
        remote = f"https://github.com/{owner}/open-math-agents.git"
        try:
            subprocess.run(git + ["fetch", "--quiet", "--depth=1", "--no-write-fetch-head",
                                  "--no-tags", remote, *objects],
                           env=env, check=True, capture_output=True, timeout=35)
            return store
        except (OSError, subprocess.SubprocessError):
            continue
    return None


def dependency_bytes(path, expected_blob, checkout):
    if checkout:
        data = subprocess.check_output(["git", "-C", checkout, "cat-file", "blob", expected_blob])
    else:
        repo = "lefttosolve2/open-math-agents"
        url = f"https://api.github.com/repos/{repo}/git/blobs/{expected_blob}"
        try:
            request = Request(url, headers={"User-Agent": "fibonacci-cost-proof-verifier"})
            with urlopen(request, timeout=30) as response:
                blob = json.load(response)
            if blob.get("encoding") != "base64":
                raise ValueError(f"Unexpected GitHub blob encoding for {path}")
            data = base64.b64decode(blob["content"])
        except (HTTPError, URLError, TimeoutError):
            url = f"https://raw.githubusercontent.com/{repo}/{REVISION}/{path}"
            with urlopen(url, timeout=30) as response:
                data = response.read()
    blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    if blob != expected_blob:
        raise ValueError(f"Git blob mismatch for {path}: {blob}")
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oma", type=Path, help="read the pinned blobs from this local OMA checkout")
    args = parser.parse_args()
    project = HERE.parent
    get_env = "import os,json; print(json.dumps(dict(os.environ)))"
    env = json.loads(subprocess.check_output(["lake", "env", sys.executable, "-c", get_env],
                                            cwd=project, text=True, encoding="utf-8"))
    lean = shutil.which("lean", path=env["PATH"])
    version = subprocess.check_output([lean, "--version"], cwd=project, env=env, text=True).strip()
    if not re.search(r"Lean \(version 4\.33\.1[,)]", version):
        raise RuntimeError(f"Expected Lean 4.33.1, received {version}")
    with tempfile.TemporaryDirectory(prefix="fibonacci-cost-") as local:
        root = Path(local)
        source_objects = args.oma or fetch_public_objects(root)
        env["LEAN_PATH"] = str(root) + os.pathsep + env.get("LEAN_PATH", "")
        cmd = [lean, "-R", str(root), "-j", "1"]
        for path, blob, name in DEPENDENCIES:
            source = root / name
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes(dependency_bytes(path, blob, source_objects))
            subprocess.run(cmd + ["-o", str(source.with_suffix(".olean")), str(source)],
                           cwd=project, env=env, check=True)
        audit = root / "HuberGrowth.lean"
        statements = "".join(f"\n#print axioms HuberGrowth.{t}" for t in THEOREMS)
        audit.write_text((HERE / "HuberGrowth.lean").read_text(encoding="utf-8") + statements + "\n",
                         encoding="utf-8")
        checked = subprocess.run(cmd + [str(audit)], cwd=project, env=env, check=True,
                                 stdout=subprocess.PIPE, text=True, encoding="utf-8")
        print(checked.stdout, end="")
        for t in THEOREMS:
            matching = re.search(rf"'HuberGrowth\.{t}' depends on axioms: \[([^]]*)\]", checked.stdout)
            if not matching or set(matching.group(1).split(", ")) - AXIOMS:
                raise RuntimeError(f"Unexpected axiom audit for {t}")
    print(version)


if __name__ == "__main__":
    main()

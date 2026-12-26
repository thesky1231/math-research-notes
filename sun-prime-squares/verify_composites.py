"""Check the composite-modulus consequence on six pinned Left to Solve inputs.

From the research notes repository root, run
    lake build SunPrimeSquares
    python sun-prime-squares/verify_composites.py
Optionally provide --sources DIR with the six unmodified Git blobs, stored
as files with their original basenames. Network reads are then unnecessary.
"""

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
from urllib.request import Request, urlopen

HERE = Path(__file__).resolve().parent
REV = "1187612559b8bcc10004b6dd93feae2925abca2b"
REPO = "lefttosolve2/open-math-agents"
# Original pathname, Git blob, module name in the verification workspace.
INPUTS = [
    ("statements/oeis-a232898.lean", "1a5780e288879fc80d13b3a5a898381d0ba34c2e",
     "OMAStatements/S_oeis_a232898"),
    ("reductions/oeis-a232898.R1.lean", "1a32ecbeff0fce68ac4b266d67df179fbc764961",
     "OMAReductions/R_oeis_a232898_R1"),
    ("reductions/oeis-a232898.R1.H1.R1.lean", "17ce14e966b91de32a2e48a77185973c45d3f9c2",
     "OMAReductions/R_oeis_a232898_R1_H1_R1"),
    ("proofs/oeis-a232898.R1.H2.lean", "cbe53999fbda08d68f454ac6d8626571cd5b9192",
     "SunEvenFile"),
    ("proofs/oeis-a232898.R1.H1.R1.H3.lean", "a1fb190cb0ed2777d1af3ff75b558fb0f58b4525",
     "SunMixedFile"),
    ("reductions/oeis-a232898.R1.H1.R1.H2.R1.lean", "59c8b17e950725f9b6c1eab4c9f25ddeb786c3b1",
     "OMAReductions/R_oeis_a232898_R1_H1_R1_H2_R1"),
]
CHECK = ("composite_exception", "composite_count", "count_transfer",
         "composite_density", "all_powers_density")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def read_url(url):
    request = Request(url, headers={"User-Agent":"Math-research-notes-lean-verification"})
    with urlopen(request, timeout=30) as f:
        return f.read()


def load_source(path, blob, sources):
    if sources:
        data = (sources / Path(path).name).read_bytes()
    else:
        try:
            data = read_url(f"https://raw.githubusercontent.com/{REPO}/{REV}/{path}")
        except OSError:
            api = read_url(f"https://api.github.com/repos/{REPO}/git/blobs/{blob}")
            data = base64.b64decode(json.loads(api)["content"])
    digest = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    if digest != blob:
        raise ValueError(f"Unexpected Git object for {path}, got {digest}")
    text = data.decode("utf-8")
    # Use the original conjecture only as a proposition, with no placeholder
    # theorem in the build. The first reduction refers to that proposition.
    if path.startswith("statements/"):
        left, body = text.split("theorem main : ")
        goal, right = body.split(" := by\n  sorry")
        text = left + "def target : Prop := " + goal + right
    if path == "reductions/oeis-a232898.R1.lean":
        text = text.replace("type_of% @OMA.S_oeis_a232898.main", "OMA.S_oeis_a232898.target")
    # Both proof files call their last declaration OMA.solution upstream.
    if path == "proofs/oeis-a232898.R1.H2.lean":
        text = text.replace("theorem OMA.solution :", "theorem OMA.sunEven :")
    if re.search(r"\b(sorry|admit|native_decide)\b", text):
        raise ValueError(f"Unverified term in {path}")
    return text


def prepare(dest, sources, lean, env):
    for path, blob, name in INPUTS:
        f = dest / (name + ".lean")
        f.parent.mkdir(exist_ok=True, parents=True)
        f.write_text(load_source(path, blob, sources), encoding="utf-8", newline="\n")
        print("Compiling", path, blob, flush=True)
        subprocess.run(lean + ["-o", str(f.with_suffix(".olean")), str(f)], env=env,
                       cwd=dest, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", type=Path)
    args = parser.parse_args()
    env = json.loads(subprocess.check_output(
        ["lake","env",sys.executable,"-c","import json, os; print(json.dumps(dict(os.environ)))"],
        cwd=HERE.parent, text=True, encoding="utf-8"))
    exe = shutil.which("lean", path=env["PATH"])
    version = subprocess.check_output([exe,"--version"],env=env,text=True).strip()
    if "version 4.33.1," not in version:
        raise RuntimeError(f"Use the pinned Lean version, found {version}")
    print(version, flush=True)
    with tempfile.TemporaryDirectory(prefix="sun-composites-") as temp:
        dest = Path(temp)
        env["LEAN_PATH"] = str(dest) + os.pathsep + env["LEAN_PATH"]
        lean = [exe, "-R", str(dest), "-j2", "-DautoImplicit=false",
                "-DrelaxedAutoImplicit=false"]
        prepare(dest, args.sources, lean, env)
        src = dest / "CompositeDensity.lean"
        proof = (HERE / src.name).read_text(encoding="utf-8")
        audit = "".join(f"\n#print axioms SunComposites.{t}" for t in CHECK)
        src.write_text(proof + audit + "\n", encoding="utf-8", newline="\n")
        r = subprocess.run(lean + [str(src)], env=env, cwd=dest, check=True,
                           stdout=subprocess.PIPE, text=True, encoding="utf-8")
        print(r.stdout, end="")
        for t in CHECK:
            m = re.search(rf"'SunComposites\.{t}' depends on axioms: \[([^]]*)\]",r.stdout)
            if not m or set(m.group(1).split(", ")) - STANDARD:
                raise RuntimeError(f"Unexpected axiom audit for {t}")


if __name__ == "__main__":
    main()

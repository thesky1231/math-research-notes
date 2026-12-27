"""Check the odd-rank theorems with the original positive Fibonomial row.

Run from a checkout of math-research-notes with an initialized Lean toolchain.
The upstream definition of the polynomial is retained unchanged. The theorem
with the open problem is not imported. To work offline supply --statement FILE
or --oma DIR in addition to building the dependencies.
"""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
REV = "578313ee4ff3d27d4bc5b0a285e03e52a904bd66"
FILE = "statements/oeis-a010048.lean"
SHA256 = "cb6417771246e782fc46e5e31ba5d4075fb86d2532723eec12af9820a52da78c"


def assembled_source(statement=None):
    if statement is None:
        url = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{REV}/{FILE}"
        with urlopen(url, timeout=60) as stream:
            data = stream.read()
    else:
        data = Path(statement).read_bytes()
    data = data.replace(b"\r\n", b"\n")
    if hashlib.sha256(data).hexdigest() != SHA256:
        raise ValueError("Unexpected A010048 source revision")
    src = data.decode("utf-8")
    start = src.index("namespace OMA.S_oeis_a010048")
    stop = src.index("/-- For " + chr(96) + "n ≥ 1")
    definitions = src[start:stop] + "\nend OMA.S_oeis_a010048"
    module = (HERE / "FibRankRows.lean").read_text(encoding="utf-8")
    text = module.replace("import OMAStatements.S_oeis_a010048", definitions)
    if text == module or re.search(r"\b(sorry|admit|axiom|sorryAx|native_decide)\b", text):
        raise ValueError("Unexpected source or placeholder")
    return text


def validate_output(output):
    for name in ("original_row", "positive_row_two_primes", "positive_row_prime_pair",
                 "row_54", "row_40895488"):
        expected = f"'FibRoot.Rank.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if expected not in output:
            raise ValueError(f"Unexpected axiom report for {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--statement", type=Path, help="Path to the pinned A010048 statement")
    group.add_argument("--oma", type=Path, help="Local Open Math Agents checkout at the pinned revision")
    args = parser.parse_args()
    source = assembled_source(args.oma / FILE if args.oma else args.statement)
    subprocess.run(["lake", "build", "FibRankExamples"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "FibRankRowsCheck.lean"
        path.write_bytes(source.encode("utf-8"))
        result = subprocess.run(["lake", "env", "lean", "-j1", "-DElab.async=false",
                                 "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                                 "--root=" + tmp, str(path)], cwd=ROOT, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
    output = result.stdout.decode("utf-8", errors="replace")
    print(output, end="")
    result.check_returncode()
    validate_output(output)


if __name__ == "__main__":
    main()

"""Check the dyadic, prime-index and cofactor row theorems with pinned Lean sources.

The two unneeded top-level conjecture declarations are excluded before
compilation. The original fibPoly definition and the reciprocal criterion
are unchanged. No network access is needed with --oma PATH.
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
FILES = {
    "statements/oeis-a010048.lean":
        "cb6417771246e782fc46e5e31ba5d4075fb86d2532723eec12af9820a52da78c",
    "reductions/oeis-a010048.R2.lean":
        "73fc46c6cd63835249b87a3662c0856f118456e8a8fea4c38a611c04648f1957",
    "reductions/oeis-a010048.R2.H3.R1.lean":
        "5f72679891adb74833cea75808367a89e7fe49a045a2691f687ee8196414e314",
    "proofs/oeis-a010048.R2.H3.R1.H2.lean":
        "65aeab18b634327302a6c40776289a95d302e6ad648a47dc0ff7e9ac3e984082",
}


def source(name, checkout):
    if checkout:
        data = (checkout / name).read_bytes()
    else:
        url = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{REV}/{name}"
        with urlopen(url, timeout=60) as stream:
            data = stream.read()
    data = data.replace(b"\r\n", b"\n")
    if hashlib.sha256(data).hexdigest() != FILES[name]:
        raise ValueError(f"Source mismatch for {name} at {REV}")
    return data.decode("utf-8")


def block(name, text):
    text = re.sub(r"(?m)^import [A-Za-z0-9_.]+[ \t]*$", "", text)
    return f"\n-- {name}\nsection\n{text.strip()}\nend\n"


def assemble(checkout):
    statement, split, criterion, discriminant = [source(k, checkout) for k in FILES]
    statement = statement.split("/-- For " + chr(96) + "n ≥ 1", 1)[0] + "\nend OMA.S_oeis_a010048"
    split = split.split("theorem main :", 1)[0] + "\nend OMA.R_oeis_a010048_R2"
    discriminant = discriminant.split("theorem OMA.solution :", 1)[0]
    sections = [statement, split, criterion, discriminant]
    text = """import FibTriplePrime
import FibStrongDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import FibIndexTransfer
import FibScaledCheck
import FibPrimeCofactors
"""
    for name, part in zip(FILES, sections):
        text += block(name, part)
    text += block("FibRowTheorem", (HERE / "FibRowTheorem.lean").read_text(encoding="utf-8"))
    text += block("FibIndexRows", (HERE / "FibIndexRows.lean").read_text(encoding="utf-8"))
    if re.search(r"\b(sorry|admit|axiom|sorryAx|native_decide)\b", text):
        raise ValueError("Unexpected placeholder or declaration in combined source")
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oma", type=Path, help="Local Open Math Agents checkout at the pinned revision")
    args = parser.parse_args()
    text = assemble(args.oma)
    subprocess.run(["lake", "build", "FibTriplePrime", "FibStrongDegree", "FibIndexTransfer",
                    "FibScaledCheck", "FibPrimeCofactors"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "FibRowCheck.lean"
        path.write_bytes(text.encode("utf-8"))
        result = subprocess.run(["lake", "env", "lean", "-j1", "-DElab.async=false",
                                 "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                                 "--root=" + tmp, str(path)], cwd=ROOT,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = result.stdout.decode("utf-8", errors="replace")
    print(output, end="")
    result.check_returncode()
    for theorem in ("irreducible_row", "Gap.positive_row_high_order",
                    "Gap.positive_row_minus", "Gap.positive_row_plus",
                    "Gap.positive_row_six_minus", "Gap.positive_row_802",
                    "Gap.positive_row_binary_minus", "Gap.positive_row_binary_plus",
                    "Gap.positive_row_scaled_minus_43", "Gap.positive_row_cofactor",
                    "Gap.positive_row_cofactor_tail"):
        expected = f"'FibRoot.Triples.{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if expected not in output:
            raise RuntimeError(f"Unexpected axiom report for {theorem}")


if __name__ == "__main__":
    main()

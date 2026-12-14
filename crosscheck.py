"""Compare the two sets of literal inputs and rerun the prime-field controls.

Optional independent check, outside the Lean proof. Python 3.9 or newer.
"""
import ast
import re
import runpy
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def expect(label, actual, expected):
    if actual != expected:
        raise ValueError(f"{label} mismatch: {actual!r} vs {expected!r}")


def sequence(src, name):
    pattern = r"^def " + name + r" : [^\n]*? :=\s*#(\[.*?\])"
    match = re.search(pattern, src, re.M | re.S)
    if not match:
        raise ValueError(f"Missing literal {name}")
    return ast.literal_eval(match.group(1))


def main():
    data = runpy.run_path(str(ROOT / "certificates/verify.py"))
    diagram = (ROOT / "lean/Knot846/Diagram.lean").read_text(encoding="utf-8")
    fox = (ROOT / "lean/Knot846/Fox.lean").read_text(encoding="utf-8")
    expect("PD", sequence(diagram, "pd"), data["PD"])
    expect("crossings", sequence(fox, "crossings"), data["crossings"]())
    for key in ["U", "V"]:
        expect(key, tuple(sequence(fox, key)), data[key])
    for key in ["t0", "t1", "root"]:
        match = re.search("def " + key + " : K := ⟨(.*)⟩", fox)
        if not match:
            raise ValueError(f"Missing point {key}")
        expect(key, tuple(map(int, match.group(1).split(","))), data[key])
    print("Python and Lean inputs agree on the PD code, crossing triples, both character"
          " vectors, root and both evaluation points.")
    for script, output in [("verify.py", "rank.out"), ("checks/negative.py", "neg.out")]:
        result = subprocess.check_output(
            [sys.executable, "-I", "-B", script], cwd=ROOT / "certificates",
            encoding="utf-8")
        expected = (ROOT / "certificates/checks" / output).read_text(encoding="utf-8")
        expect(script, result, expected)
        print(script, "matches", output)
        print(result.rstrip())


if __name__ == "__main__":
    main()

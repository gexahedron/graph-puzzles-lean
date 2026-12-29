"""Recompute the finite lemmas. Python 3.10+ and a C++17 GCC or Clang compiler."""
import difflib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def run_test(name, command):
    print("Checking", name, flush=True)
    reference = (ROOT / (name + ".log")).read_text(encoding="utf-8").splitlines()
    result = subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE)
    actual = result.stdout.splitlines()
    if result.returncode or actual != reference:
        print(
            "\n".join(
                difflib.unified_diff(
                    reference,
                    actual,
                    fromfile=name + ".log",
                    tofile="recomputed",
                    lineterm="",
                )
            )
        )
        raise SystemExit("FAILED " + name)
    print("Passed", name, flush=True)


def validate_counts():
    # Confirm that the entire set of interval splits has a receipt.
    expected = {
        (b, n, a)
        for b, lo, hi in [(6, 3, 11), (8, 5, 11), (10, 12, 21), (12, 12, 15)]
        for n in range(lo, hi + 1)
        for a in range(1, b // 4 + 1)
    }
    totals = {}
    for line in (ROOT / "orders.log").read_text().splitlines()[1:]:
        b, n, a, distinct, pairs, visits, full, fail = map(int, line.split())
        if (
            fail
            or distinct != (b == 10 or (b == 8 and n >= 6))
            or not pairs
            or not visits
        ):
            raise SystemExit("Invalid order record " + line)
        expected.remove((b, n, a))
        totals[b] = totals.get(b, 0) + full
    if expected:
        raise SystemExit("Missing order records")
    print("Compatible bijections by boundary", sorted(totals.items()), flush=True)


def main():
    if len(sys.argv) > 1:
        raise SystemExit("Usage: python3 verify.py")
    if not __debug__ or sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or later with assertions enabled")
    validate_counts()
    for test in ("small", "corners"):
        run_test(test, [sys.executable, "-B", str(ROOT / (test + ".py"))])
    with tempfile.TemporaryDirectory() as work:
        program = str(Path(work) / "orders")
        compiler = os.environ.get("CXX", "c++")
        subprocess.run(
            [compiler, "-O3", "-std=c++17", str(ROOT / "orders.cpp"), "-o", program],
            check=True,
        )
        run_test("orders", [program])
    print("All local checks passed.")


if __name__ == "__main__":
    main()

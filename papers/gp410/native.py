"""Compute the Boolean hypothesis of Graph Puzzles IV.10 with Lean 4.

Run python3 papers/gp410/native.py from the graph-puzzles-lean checkout.
Requires lean and leanc on PATH. Only the Lean toolchain is needed.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import os
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE if (HERE / "lean-toolchain").is_file() else HERE.parents[1]
MODULE = Path("GraphPuzzles/FrankNonStrong")
SPEC = "IntervalSpec"
DRIVER = "RunInterval"
EXPECTED = ["IntervalSpec.check = true"]


def check(out, compile_only):
    (out / MODULE).mkdir(parents=True)
    shutil.copyfile(ROOT / "lean-toolchain", out / "lean-toolchain")
    env = dict(os.environ, LEAN_PATH=str(out))

    def run(*cmd, **opts):
        return subprocess.run(cmd, cwd=out, env=env, check=True, text=True, **opts)

    src = MODULE / (SPEC + ".lean")
    shutil.copyfile(ROOT / src, out / src)
    print(hashlib.sha256((out / src).read_bytes()).hexdigest(), src, flush=True)
    run("lean", "-o", src.with_suffix(".olean"), "-i", src.with_suffix(".ilean"),
        "-c", SPEC + ".c", src)
    shutil.copyfile(HERE / (DRIVER + ".lean"), out / (DRIVER + ".lean"))
    run("lean", "-c", DRIVER + ".c", DRIVER + ".lean")
    run("leanc", "-O3", "-o", DRIVER, SPEC + ".c", DRIVER + ".c")
    if compile_only:
        return
    result = run(str(out / DRIVER), stdout=subprocess.PIPE)
    print(result.stdout, end="", flush=True)
    if result.stdout.splitlines() != EXPECTED:
        raise SystemExit("Unexpected computation result for " + DRIVER)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path,
                        help="new directory for retained build files")
    parser.add_argument("--compile-only", action="store_true",
                        help="build without evaluating the term")
    args = parser.parse_args()
    if args.directory is None:
        with TemporaryDirectory() as tmp:
            check(Path(tmp), args.compile_only)
    else:
        args.directory.mkdir()
        check(args.directory.resolve(), args.compile_only)

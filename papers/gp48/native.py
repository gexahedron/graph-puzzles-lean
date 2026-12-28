"""Compute the five Boolean hypotheses of Graph Puzzles IV.8 with Lean 4.

Run python3 native.py from the Hexagon anc directory, or
python3 papers/gp48/native.py from the graph-puzzles-lean checkout.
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
MODULE = Path("GraphPuzzles/PfaffianPermutation")
SPECS = ("SearchSpec", "WinSpecBase", "WinSpecEasy", "WinSpecLength", "WinSpecRecords")


def check(out, compile_only):
    (out / MODULE).mkdir(parents=True)
    shutil.copyfile(ROOT / "lean-toolchain", out / "lean-toolchain")
    env = dict(os.environ, LEAN_PATH=str(out))

    def run(*cmd, **opts):
        return subprocess.run(cmd, cwd=out, env=env, check=True, text=True, **opts)

    for name in SPECS:
        src = MODULE / (name + ".lean")
        shutil.copyfile(ROOT / src, out / src)
        print(hashlib.sha256((out / src).read_bytes()).hexdigest(), src, flush=True)
        run("lean", "-o", src.with_suffix(".olean"), "-i", src.with_suffix(".ilean"),
            "-c", name + ".c", src)
    for driver, files, keys in (
        ("RunSearch", SPECS[:1], ("Search.checkA", "Search.checkB")),
        ("RunWin", SPECS[1:], ("WinSpec.easy9a", "WinSpec.easy13", "WinSpec.records")),
    ):
        shutil.copyfile(HERE / (driver + ".lean"), out / (driver + ".lean"))
        run("lean", "-c", driver + ".c", driver + ".lean")
        run("leanc", "-O3", "-o", driver, *(n + ".c" for n in files), driver + ".c")
        if compile_only:
            continue
        result = run(str(out / driver), stdout=subprocess.PIPE)
        print(result.stdout, end="", flush=True)
        if result.stdout.splitlines() != [key + " = true" for key in keys]:
            raise SystemExit("Unexpected computation result for " + driver)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path, help="new directory for retained build files")
    parser.add_argument("--compile-only", action="store_true", help="build without evaluating the five terms")
    args = parser.parse_args()
    if args.directory is None:
        with TemporaryDirectory() as tmp:
            check(Path(tmp), args.compile_only)
    else:
        args.directory.mkdir()
        check(args.directory.resolve(), args.compile_only)

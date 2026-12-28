"""Replay the finite parts of Pfaffian cycle permutation graphs are 3-edge-colourable.

Use Python 3.10+ and a C++17 compiler (Clang or GCC). No input files or
external solver are required. Set CXX to choose a compiler.
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve()
BASE = HERE.parent
sys.dont_write_bytecode = True

import argparse
import ctypes
import hashlib
import importlib
import os
import subprocess
import tempfile

CHECKS = ("holes", "supports", "windows", "terminal")
COMPILED = {"supports", "windows"}


def compiled(name, tick):
    source = BASE / (name + ".cpp")
    with tempfile.TemporaryDirectory() as tmp:
        library = Path(tmp) / (name + ".so")
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                "-pedantic",
                "-Wall",
                "-Wextra",
                "-fPIC",
                "-shared",
                str(source),
                "-o",
                str(library),
            ],
            check=True,
        )
        fn = ctypes.CDLL(str(library)).check
        cb = ctypes.CFUNCTYPE(ctypes.c_int)
        fn.argtypes = [cb]
        fn.restype = ctypes.c_int
        errors = []

        @cb
        def monitor():
            try:
                tick()
                return 1
            except BaseException as exc:
                errors.append(exc)
                return 0

        status = fn(monitor)
        if errors:
            raise errors[0]
        if status != 0:
            raise RuntimeError(f"{name} returned {status}")


def main():
    if not __debug__:
        raise RuntimeError("Python assertions must be enabled. Please omit -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=CHECKS)
    args = parser.parse_args()
    checks = (args.only,) if args.only else CHECKS
    files = [HERE, BASE / "core.hpp"]
    for name in checks:
        files.append(BASE / (name + (".cpp" if name in COMPILED else ".py")))
    for file in files:
        print(file.name, hashlib.sha256(file.read_bytes()).hexdigest(), flush=True)
    for name in checks:
        print(f"\nChecking {name}", flush=True)
        def tick():
            pass
        tick()
        if name in COMPILED:
            compiled(name, tick)
        else:
            importlib.import_module(name).run(tick)
        tick()
        print(f"Passed {name}", flush=True)
    print("All requested checks passed.", flush=True)


if __name__ == "__main__":
    main()

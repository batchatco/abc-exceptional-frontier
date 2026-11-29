#!/usr/bin/env python3
"""Capped Lake builder respecting TasksMax=64 and GOLDBACH_CPU_PERCENT=200.

Builds targets sequentially or in pairs (with `moreLeanArgs = ["-j", "1"]` in `lakefile.toml`),
so Lake never spawns a fan-out storm of concurrent `lean` processes.
"""

from __future__ import annotations

import shutil
import subprocess
import sys
from pathlib import Path

LEAN_DIR = Path(__file__).resolve().parent.parent / "lean"


def resolve_lake_bin() -> str:
    local_tc = Path("/home/bat/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lake")
    if local_tc.exists():
        return str(local_tc)
    found = shutil.which("lake")
    if found:
        return found
    elan_bin = Path.home() / ".elan" / "bin" / "lake"
    return str(elan_bin)


LAKE_BIN = resolve_lake_bin()


def run_batch(targets: list[str], keep_going: bool = False) -> int:
    cmd = [LAKE_BIN, f"--dir={LEAN_DIR}", "build", *targets]
    print(f"[build] {' '.join(targets)}", flush=True)
    res = subprocess.run(cmd)
    if res.returncode != 0 and not keep_going:
        sys.exit(res.returncode)
    return res.returncode


def main() -> None:
    args = sys.argv[1:]
    keep_going = "--keep-going" in args
    batch_all = "--batch" in args
    args = [a for a in args if a not in ("--keep-going", "--batch")]
    if not args or args == ["--tree"]:
        olean_dir = LEAN_DIR / ".lake" / "build" / "lib" / "lean" / "AbcElem916" / "Tree"
        part_files = sorted(
            [
                p
                for p in (LEAN_DIR / "AbcElem916" / "Tree").glob("Part*.lean")
                if not (olean_dir / f"{p.stem}.olean").exists()
                or (olean_dir / f"{p.stem}.olean").stat().st_mtime < p.stat().st_mtime
            ],
            key=lambda p: (-p.stat().st_size, p.name),
        )
        parts = [f"AbcElem916.Tree.{p.stem}" for p in part_files]
        for idx in range(0, len(parts), 2):
            run_batch(parts[idx : idx + 2])
        run_batch(["AbcElem916.Tree.Root"])
        if not args:
            run_batch(["AbcElem916"])
    elif batch_all:
        sys.exit(run_batch(args, keep_going=True))
    else:
        rc = 0
        for t in args:
            r = run_batch([t], keep_going=keep_going)
            if r != 0:
                rc = r
        sys.exit(rc)


if __name__ == "__main__":
    main()

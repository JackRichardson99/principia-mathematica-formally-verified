#!/usr/bin/env python3
"""Normalize a verify.sh log so that runs in different directories compare equal (CL-128).

Usage: python3 scripts/normalize_verify_log.py RAW.log > NORMALIZED.log

Only these environment-dependent values are changed. Every other byte is kept.

N1  Temporary directories made by mktemp, /tmp/tmp.XXXXXXXXXX: the ten random
    characters are replaced by the letter X.
N2  Lake progress lines such as "✔ [2/5] Built Challenge (810ms)" or
    "ℹ [2/3] Replayed Solution" are removed. Whether a module is built or
    replayed, and how long that takes, depends on the build cache and the
    machine. Warning and error text that Lake prints below such a line is kept.
N3  A last line of the form "exit N" or "verify exit: N" is removed. It is
    written by the shell that invoked verify.sh, not by verify.sh, and the exit
    status is recorded separately next to the normalized log.

The script reads and writes UTF-8 and keeps line endings as "\\n".
"""
import re
import sys

MKTEMP = re.compile(r"/tmp/tmp\.[A-Za-z0-9]{10}")
PROGRESS = re.compile(r"^[✔⚠ℹ✖] \[\d+/\d+\] (Built|Replayed) \S+( \([0-9.]+m?s\))?$")
TRAILER = re.compile(r"^(verify exit: |exit )\d+$")


def normalize(lines):
    out = [MKTEMP.sub("/tmp/tmp.XXXXXXXXXX", l) for l in lines if not PROGRESS.match(l)]
    if out and TRAILER.match(out[-1]):
        out.pop()
    return out


def main(path):
    with open(path, encoding="utf-8") as f:
        lines = f.read().split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    sys.stdout.write("\n".join(normalize(lines)) + "\n")


if __name__ == "__main__":
    main(sys.argv[1])

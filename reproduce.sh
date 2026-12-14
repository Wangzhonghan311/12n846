#!/bin/bash
# The exact certificate and the controls use only the Python standard library.
set -eu
cd "$(dirname "$0")"
python3 -I -B crosscheck.py
if [ "${1-}" = "--extended" ]; then
    out="$(mktemp -d)"
    trap 'rm -f "$out/interp" "$out/braid" "$out/braid.txt"; rmdir "$out"' EXIT
    python3 -I -B certificates/checks/interpolation.py > "$out/interp"
    diff -u certificates/checks/interp.out "$out/interp"
    c++ -std=c++17 -O2 certificates/checks/braid.cpp -o "$out/braid"
    "$out/braid" > "$out/braid.txt"
    diff -u certificates/checks/braid.out "$out/braid.txt"
    echo 'Passed the additional interpolation and braid checks.'
fi

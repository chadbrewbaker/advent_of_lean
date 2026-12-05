#!/bin/sh
# Assemble the Day 2 kernels for this machine (AI-assisted, human review required).
#   build/day02.o   linked into the Lean executable `day02` (see lakefile.toml)
#   build/day02.so  loaded by check/difftest.py through ctypes
# The .S files go through the C preprocessor only for the symbol prefix (_ on macOS).
set -e
cd "$(dirname "$0")"
mkdir -p build
case "$(uname -m)" in
  x86_64|amd64) SRC=day02_x86_64.S ;;
  arm64|aarch64) SRC=day02_aarch64.S ;;
  *) echo "no Day 2 kernel for $(uname -m)" >&2; exit 1 ;;
esac
cc -c "$SRC" -o build/day02.o
if [ "$(uname -s)" = Darwin ]; then
  cc -dynamiclib -nostdlib "$SRC" -o build/day02.so
else
  cc -shared -nostdlib "$SRC" -o build/day02.so
fi
echo "built build/day02.o and build/day02.so from $SRC"

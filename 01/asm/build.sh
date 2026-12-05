#!/bin/sh
# Assemble and link the Day 1 program for this machine: only `as` and `ld`, no C compiler, no libc.
# AI-assisted (Claude), human review required.
set -e
cd "$(dirname "$0")"
mkdir -p build
case "$(uname -s)-$(uname -m)" in
  Linux-x86_64) SRC=day01_x86_64_linux.s ;;
  Linux-aarch64|Linux-arm64) SRC=day01_aarch64_linux.s ;;
  *) echo "no Day 1 program for $(uname -s) $(uname -m) yet (Linux x86-64 and AArch64 only)" >&2; exit 1 ;;
esac
as "$SRC" -o build/day01.o
ld build/day01.o -o build/day01
echo "built build/day01 from $SRC ($(wc -c < build/day01) bytes)"

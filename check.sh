#!/bin/sh
set -eu

cd "$(dirname "$0")"

lake=lake
if [ -x .lake/toolchain/bin/lake ]; then
  lake=.lake/toolchain/bin/lake
fi

"$lake" build
audit=$("$lake" env lean --root=lean lean/Audit.lean)
printf '%s\n' "$audit"
if [ "$audit" != "$(cat AXIOMS.txt)" ]; then
  printf '%s\n' "The Lean axiom audit differs from AXIOMS.txt." >&2
  exit 1
fi

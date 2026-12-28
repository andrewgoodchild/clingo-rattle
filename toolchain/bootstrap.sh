#!/bin/bash
# Builds the Rattle compiler from the fork in ./rattle, natively on Apple silicon. It follows
# rattle/rattle/bootstrap/macos/README.md, "Building From Scratch". JOBS sets how many run at once.
# ANTT names a checker that is already built, for stage 1 to run.
set -euo pipefail
if [ -n "${ANTT:-}" ]; then
  ANTT=$(cd "$(dirname "$ANTT")" && printf '%s/%s' "$PWD" "$(basename "$ANTT")")
  [ -x "$ANTT" ] || { echo "ANTT is not executable: $ANTT" >&2; exit 1; }
fi
cd "$(dirname "$0")/rattle"
jobs=${JOBS:-4}
step() { echo "== $(date +%H:%M:%S) $*"; }

step "AnTT, the proof checker"
if [ -z "${ANTT:-}" ]; then
  (cd antt && cargo build --release --locked -j "$jobs")
  ANTT=$PWD/antt/target/release/antt
fi
step "Generated sources"
python3 -B rattle/bootstrap/macos/generate_mounts.py
python3 -B rattle/bootstrap/macos/generate_sources.py "$ANTT"
step "Stage 1, a first compiler that AnTT runs"
python3 -B rattle/bootstrap/macos/build_rattle.py write-manifest compiler/cli/bootstrap build/stage1/bootstrap.crates
python3 -B rattle/bootstrap/macos/compile.py -j "$jobs" --antt "$ANTT" --work build/stage1/bootstrap.work \
  build/stage1/bootstrap.crates build/stage1/bootstrap
step "Stages 2 to 4, where the last two have to be equal"
python3 -B rattle/bootstrap/macos/build_rattle.py self-host build/stage1/bootstrap -j "$jobs"
step "Self-test"
./rattle/bootstrap/macos/rattle-macos self-test
step "Done"

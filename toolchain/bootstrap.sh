#!/bin/bash
# Builds our fork of the Rattle compiler, natively on Apple silicon. The fork is beside this project, in ../rattle, or where
# RATTLE_FORK says. If it isn't there, this makes it from the project that it comes from and rattle.patch. The rest follows
# rattle/bootstrap/macos/README.md there, "Building From Scratch". JOBS sets how many run at once.
# After a change to the fork's sources, its rattle/bootstrap/macos/rebuild_local.py is much faster, and `toolchain/patch.sh`
# writes rattle.patch anew.
# ANTT names a checker that is already built, for stage 1 to run.
set -euo pipefail
if [ -n "${ANTT:-}" ]; then
  ANTT=$(cd "$(dirname "$ANTT")" && printf '%s/%s' "$PWD" "$(basename "$ANTT")")
  [ -x "$ANTT" ] || { echo "ANTT is not executable: $ANTT" >&2; exit 1; }
fi
here=$(cd "$(dirname "$0")" && pwd)
. "$here/base.sh"
if [ ! -e "$fork" ]; then
  git clone https://github.com/xymoxy/rattle "$fork"
  git -C "$fork" remote rename origin upstream
  git -C "$fork" switch -c clingo "$base"
  git -C "$fork" apply --index "$here/rattle.patch"
  git -C "$fork" commit -m "Changes for clingo-rattle"
fi
cd "$fork"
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

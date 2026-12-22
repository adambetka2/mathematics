#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
down=.lake/downstream
rev=50675b4f6bbce9b2c9e91d8d1f5ab4499a5bced8
export GIT_CONFIG_GLOBAL=/dev/null GIT_TERMINAL_PROMPT=0 MATHLIB_NO_CACHE_ON_UPDATE=1
if [ ! -e "$down" ]; then
  mkdir -p .lake
  git init -q "$down"
  git -C "$down" remote add origin https://github.com/leanprover/downstream-lean4.git
  git -C "$down" config remote.origin.promisor true
  git -C "$down" config remote.origin.partialclonefilter blob:none
  git -C "$down" fetch --no-tags --depth=1 --filter=blob:none origin "$rev"
  git -C "$down" sparse-checkout set .downstream .meta mathlib4 batteries aesop \
    ProofWidgets4 plausible quote4 import-graph LeanSearchClient lean4-cli
  git -C "$down" checkout -q --detach "$rev"
fi
test "$(git -C "$down" rev-parse HEAD)" = "$rev"
cmp lean-toolchain "$down/lean-toolchain"
git -C "$down" apply --reverse --check "$PWD/scripts/nightly.patch" 2>/dev/null || {
  git -C "$down" apply --check "$PWD/scripts/nightly.patch"
  git -C "$down" apply "$PWD/scripts/nightly.patch"
}
lean --version
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-6}"
lake build "$@"

#!/bin/sh
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
exec "$(dirname "$0")/../../../scripts/run.sh" PluralityStablest conjectures/partial/plurality-is-stablest/lean/PluralityStablest none

#!/bin/sh
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
exec "$(dirname "$0")/../../../checks/run.sh" plurality_stablest results/partial/plurality-is-stablest/lean/plurality_stablest none

#!/bin/sh
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
exec "$(dirname "$0")/../../../scripts/run.sh" HaldaneSpinTwo conjectures/partial/haldane-spin-2-chain/lean/HaldaneSpinTwo none

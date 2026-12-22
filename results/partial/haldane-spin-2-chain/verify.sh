#!/bin/sh
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
exec "$(dirname "$0")/../../../checks/run.sh" haldane_spin2 results/partial/haldane-spin-2-chain/lean/HaldaneSpinTwo none

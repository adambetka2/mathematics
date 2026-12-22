#!/bin/zsh
BIN=".scratch/reset_threshold"
mkdir -p .scratch
cc -O3 -o "$BIN" conjectures/partial/cerny-conjecture/experiments/reset_threshold.c || exit 1
(
  $BIN  9 3 400 800 1001 &
  $BIN 10 3 300 800 1002 &
  $BIN 11 3 180 700 1003 &
  $BIN 12 3 100 600 1004 &
  $BIN  8 4 400 800 2001 &
  $BIN  9 4 250 800 2002 &
  $BIN 10 4 150 700 2003 &
  $BIN 13 2 120 700 3001 &
  $BIN 14 2  60 600 3002 &
  wait
)

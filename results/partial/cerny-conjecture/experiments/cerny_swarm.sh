#!/bin/zsh
# Launch parallel Cerny search workers across open (n, k) frontiers!
BIN=".scratch/borsuk_cc_exp/cerny_search"
# Exhaustive limits: k=2 up to n=12, k=3 up to n=8, k=4 even lower!
# Run parallel bursts across k=3 (n=9..12), k=4 (n=8..11), k=2 (n=13..15)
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

#!/bin/bash
# The simulation of the figure: 32^3 atoms, 10000 sweeps for each point.  gcc -O3 -march=native -o disorder disorder.c -lm
# Modes: 0 = random mixture of the slopes 1 and 1.75124 (one fixed choice for each seed), 1 = the mean slope on every bond, 2 = slope 1, 3 = slope 1.75124
for t in 0.02 0.01 0.005 0.0025; do
  ./disorder 32 $t 10000 11 1 1.75124 0; ./disorder 32 $t 10000 12 1 1.75124 0
  ./disorder 32 $t 10000 13 1 1.75124 1; ./disorder 32 $t 10000 14 1 1.75124 2; ./disorder 32 $t 10000 15 1 1.75124 3
done > disorder_data.txt
./run_more.sh

#!/bin/bash
# more temperatures for the figure, also on the warm side; at tau = 0 all magnets are the same
(./disorder 32 0 10000 24 1 1.75124 2
for t in -0.02 -0.015 -0.01 -0.005 -0.0025 0.015; do
  ./disorder 32 $t 10000 11 1 1.75124 0
  ./disorder 32 $t 10000 23 1 1.75124 1; ./disorder 32 $t 10000 24 1 1.75124 2; ./disorder 32 $t 10000 25 1 1.75124 3
done) > disorder_more.txt

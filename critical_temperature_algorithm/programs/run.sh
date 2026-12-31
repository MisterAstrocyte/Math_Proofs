#!/bin/bash
# the two runs of the paper; the keys were chosen before the runs
python3 make_probs.py 0.2203 p_warm.txt; python3 make_probs.py 0.2223 p_cold.txt
mkdir -p data
./cold_exact p_cold.txt 64 8000 12000 50 66c4543a8638992dd5a42e91d28b2495 1 data/c_1.bin 8 16 24 32
for i in $(seq 1 39) $(seq 201 216); do       # any number of runs: the test may be evaluated at any time
  ./warm_exact p_warm.txt 6573495126821448823 925 49 5000 41f6796ad904df7afc7d2edcdbb65c63 $i data/w_$i.bin 0.18500982186452156 0.000386151452647883
done
python3 evaluate.py collect

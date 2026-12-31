Programs and data for the numbers in the paper "A polynomial-time algorithm for the critical temperature of the three-dimensional
Ising model" by Viet Dang, Dresden, Germany, version of 27 December 2026, 21:11.

  evaluate.py       calculates all constants anew and evaluates both tests from the files in data/   (needs numpy and scipy, takes a second)
  blocks.c          exact values for small blocks, by going through all states
  exact.h           heat bath for 512 magnets at once, and coupling from the past
  warm_exact.c      test from the warm side: ball with 117,785 sites at K = 0.2203
  cold_exact.c      test from the cold side: cube with 64^3 sites at K = 0.2223
  brute.c           values from all states for small sets, to compare with the simulation
  make_probs.py     writes the probabilities of the heat bath with 128 binary digits
  run.sh            the commands of the two runs
  data/             the results: warm.txt (three numbers for each of 28,160 magnets) and cold.txt (17 numbers for each of 512 magnets)

The simulation programs need a processor with AVX-512 and VAES (for example Intel Ice Lake or later, AMD Zen 4 or later). Compile with
  gcc -O3 -march=native -o warm_exact warm_exact.c -lm        gcc -O3 -march=native -o cold_exact cold_exact.c -lm
  gcc -O3 -march=native -fopenmp -o blocks blocks.c -lm       gcc -O2 -o brute brute.c -lm
One run of warm_exact treats 512 magnets and takes about one minute, the run of cold_exact about 16 minutes.

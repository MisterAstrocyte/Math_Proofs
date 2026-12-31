# builds the C parts of the programs with product functionals (gcc with libquadmath)
cd "$(dirname "$0")"
gcc -O3 -march=native -fopenmp -shared -fPIC conv.c -o conv.so -lquadmath -lm
gcc -O3 -march=native -ffp-contract=off -fopenmp -shared -fPIC dd21.c -o dd21.so -lquadmath -lm
for n in 16 24; do gcc -O3 -march=native -ffast-math -fno-finite-math-only -fopenmp -DNF=$n -shared -fPIC col3b.c -o col3b_$n.so -lm; done
# tables of the functionals (10 to 30 minutes each on two cores, needs python-flint):
#   python3 tab2.py 10 22 flat10.pkl .12496 .12502 .1251 .1252
#   python3 tab2.py 12 26 space12.pkl .51814 .51818 .51826 .51842
# one end, for example with 72 tests in space and the gap 5:
#   python3 ends.py end_6.json 3 6 5 .518175 .518184 space12.pkl .01

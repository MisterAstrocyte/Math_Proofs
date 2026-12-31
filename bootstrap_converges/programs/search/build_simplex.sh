# builds the parts of boot.py that are written in C (gcc with libquadmath)
cd "$(dirname "$0")"
for p in dd:dd conv:conv block:block lp:lp2; do gcc -O3 -march=native -fopenmp -shared -fPIC ${p%%:*}.c -o ${p##*:}.so -lquadmath -lm; done
gcc -O3 -march=native -ffp-contract=off -shared -fPIC ipmdd.c -o ipmdd.so -lquadmath -lm      # for newfind.py: 30 digits, no fused operations
# rough.py makes its table of blocks itself (a few minutes for each number of equations)

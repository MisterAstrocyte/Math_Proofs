#!/bin/bash
# makes z24.txt, z27.txt and removed.txt (about one minute, up to 0.5 GB of memory)
gcc -O3 -march=native -o boxes boxes.c; gcc -O3 -march=native -o remove remove.c
for a in 1 2 3 4; do for ((b=a;b<=6;b++)); do cm=$((13-a-b)); if [ $cm -ge $b ]; then ./boxes $a $b $cm 24 23; fi; done; done > z24.txt
for ab in "1 1" "1 2" "1 3" "1 4" "2 2" "2 3" "2 4" "3 3" "3 4" "4 4"; do set -- $ab; ./boxes $1 $2 6 27 28; done > z27.txt
for mj in "2 0" "2 1" "2 2" "3 0" "3 1" "3 2" "3 3" "4 0" "4 1" "4 2" "4 3" "4 4" "5 0" "5 1" "5 2" "5 3" "5 4" "5 5" "6 0" "6 1" "6 2" "6 3" "6 4"; do ./remove $mj; done > removed.txt
rm -f boxes remove

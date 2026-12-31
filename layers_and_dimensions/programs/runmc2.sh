#!/bin/bash
out=mc2.txt; : > $out
r(){ K=$1; a=$2; shift 2; sizes=$1; shift; for kp in "$@"; do for LL in $sizes; do L=${LL%x*}; Z=${LL#*x}; ./wolff $K $kp $L $Z $a $((RANDOM*7+L)) >> $out; done; done; }
r 0.30 30000 "16x12 32x24" 0.0940 0.0955 0.0970
r 0.35 30000 "20x10 40x20" 0.0432 0.0440 0.0448
r 0.40 20000 "32x8 64x16" 0.0104 0.0107 0.0110
r 0.42 6000 "64x8 128x16" 0.0030 0.0032 0.0034

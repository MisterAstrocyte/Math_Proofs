#!/bin/bash
# K, list of K', sizes L with Lz
out=mc.txt; : > $out
r(){ K=$1; a=$2; shift 2; sizes=$1; shift; for kp in "$@"; do for LL in $sizes; do L=${LL%x*}; Z=${LL#*x}; ./wolff $K $kp $L $Z $a $((RANDOM*7+L)) >> $out; done; done; }
r 0.30 6000 "16x12 32x24" 0.100 0.104 0.108 0.112
r 0.35 6000 "20x10 40x20" 0.044 0.047 0.050 0.053
r 0.40 5000 "32x8 64x16" 0.0100 0.0110 0.0120 0.0130

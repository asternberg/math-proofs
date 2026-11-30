#!/bin/bash
cd /Users/assafsternberg/code/math-proofs/sumner/work
cat part1_base.lean part2_few.lean part3_new.lean > ../AnalyticOrderTen.lean
cd /Users/assafsternberg/code/.lean-env/formal-conjectures
ELAN_HOME=/Users/assafsternberg/code/.lean-env/elan XDG_CACHE_HOME=/Users/assafsternberg/code/.lean-env/cache PATH="/Users/assafsternberg/code/.lean-env/elan/bin:$PATH" lake env lean /Users/assafsternberg/code/math-proofs/sumner/AnalyticOrderTen.lean 2>&1 | head -${1:-60}

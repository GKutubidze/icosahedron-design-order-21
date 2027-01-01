#!/usr/bin/env python3
"""Extract the true variables 1..P from a solver log ('v' lines). usage: cnf_solution.py log P"""
import sys
P = int(sys.argv[2])
vals = [int(t) for l in open(sys.argv[1]) if l.startswith("v ") for t in l.split()[1:]]
assert vals, "no model in log"
print(*[v for v in vals if 0 < v <= P])

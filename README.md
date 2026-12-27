# Exactness of the Erdős–Straus divisor test at the moduli 3, 7 and 15

Lean 4 / Mathlib proof (`ErdosStrausExactness.lean`) that, for `n` in Mordell's six residue
classes modulo 840 and for `e = 3, 7, 15`, each of the numbers `(n + e)/4` (Type II) and
`(e n + 1)/4` (Type I) passes the divisor test (there are `u, v ≥ 1` with `u v | N` and
`e | u + v`) exactly when it has a prime factor in the residue classes modulo `e` on which the
Jacobi symbol is `-1`: `2 (mod 3)`; `3, 5, 6 (mod 7)`; `7, 11, 13, 14 (mod 15)`.

Prior work. The Type II cases `e = 3, 7` are Theorem 2.9(b) of B. Dahan, arXiv:2611.08717.
The Type I cases `e = 7, 15` are Theorem 3.9 of T. Newton, "Divisor-Ratio Arithmetic and
Cross-Shift Constraints in the Erdős–Straus Problem", Zenodo (2026),
doi:10.5281/zenodo.23760689, stated for hard-class primes `p = 24t + 1` and for the
single-divisor form of the test; his Proposition 6.8 treats the shift-15 denominator
`(p + 15)/4` for a subfamily of primes. This repository machine-checks all six cases for every
`n` in Mordell's classes.

Author: Leon DeNardo (Project Threefold). Built with Lean `v4.37.1` and Mathlib `v4.37.1`.

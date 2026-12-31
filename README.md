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
`(p + 15)/4` for a subfamily of primes. A. Husain's Lean project
[erdos-straus-lean](https://github.com/Adeel-19U/erdos-straus-lean) proves, in its own
formulation (`optimality/Xi5/NonSqB.lean`, 13 December 2026), that at the residues 3, 7 and 15
and their inverses, which correspond to these shifts and their Type I forms, every prime factor
of the tested number in the classes above gives a solution by itself. This repository
machine-checks both directions of all six cases for every `n` in Mordell's classes.

## Only 3, 7 and 15 (`OnlyExactShifts.lean`)

No other shift has this property. For every `e ≡ 3 (mod 4)` other than 3, 7 and 15 there is `n`
in Mordell's classes whose tested number, `(n + e)/4` or `(e n + 1)/4`, has a prime factor `q`
with Jacobi symbol `J(q | e) = -1` and still fails the test (`typeII_not_exact`,
`typeI_not_exact`). Together with the main file this gives `typeII_exact_iff` and
`typeI_exact_iff`: the Jacobi rule decides the test for every `n` in Mordell's classes exactly
when `e` is 3, 7 or 15.

The witnesses `n` need not be prime, so these theorems do not show that the rule fails at a
prime for every other `e`. For each `e < 1000` other than 3, 7 and 15, a computation (not
formalized) finds a prime `p ≤ 21169` in Mordell's classes whose tested number has such a prime
factor and still fails the test, for each type. `data/es_prime_witnesses_nonexact_e11_to_999.csv`
lists `e`, the type, `p`, the tested number and a prime factor `q` with `J(q | e) = -1`.

Method. Type II: `(n + e)/4 = s Q R` with `s ∈ {1, 4, 9, 36}` and primes `Q, R ≡ -16 (mod e)` in
classes modulo `840 e` read from a table. Type I: `(e n + 1)/4 = s Q R` with `s ∈ {1, 2, 3, 6}`, a
prime `Q ≡ -4 (mod e)` and a prime `R` with `4 s Q R ≡ e c + 1 (mod 840 e)` for a class `c` of
Mordell's. The primes come from Mathlib's Dirichlet theorem. Every divisor pair of `s Q R` gives a
sum congruent modulo `e` to one of finitely many nonzero integers (at most 9217 in Type II, 2305
in Type I), so the test fails unless `e` divides one of them. Kernel evaluation (`decide +kernel`)
shows that this happens only for 11 shifts in Type II and 10 in Type I, and each of these has an
explicit witness.

Related work. pasky/erdos-straus, `Z57_BFII.md`, Proposition 3.1, proves that only finitely
many Type II witness moduli `f = 4acd - 1` are "complete" (the divisors of `(f + 1)/4` cover every
class of `p mod f` with Jacobi symbol `-1`) and finds that 3, 7 and 15 are the only ones below
4000. The witness modulus is a different object from the shift `e`, and neither statement implies
the other. Husain's note `notes/nonsq-b.md` (Brief 68, 13 December 2026, on the
`research-notes` branch of erdos-straus-lean) calls a residue "full" when every prime in its
non-residue classes gives a solution by itself, and a bounded computation there (residues up to
3000, primes below 6000) finds 1, 2, 4, 3, 7, 15 and their inverses to be the only full ones.
Fullness concerns one prime factor at a time; the theorems here concern the whole test, at
every `e`.

Author: Leon DeNardo (Project Threefold). Built with Lean `v4.37.1` and Mathlib `v4.37.1`.

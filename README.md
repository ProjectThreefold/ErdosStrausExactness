# Exactness of the Erdős–Straus divisor test at the moduli 3, 7 and 15

Lean 4 / Mathlib proof (`ErdosStrausExactness.lean`) that, for `n` in Mordell's six residue
classes modulo 840 and for `e = 3, 7, 15`, each of the numbers `(n + e)/4` (Type II) and
`(e n + 1)/4` (Type I) passes the divisor test (there are `u, v ≥ 1` with `u v | N` and
`e | u + v`) exactly when it has a prime factor in the residue classes modulo `e` on which the
Jacobi symbol is `-1`: `2 (mod 3)`; `3, 5, 6 (mod 7)`; `7, 11, 13, 14 (mod 15)`.

Prior work. These statements were known before this repository, mostly for hard primes, and
Lean proofs of several of them exist, earlier or independent (the shift 7 by Anaxia, the shifts 3
and 7 by Hughes, the sufficient direction at 3, 7 and 15 for primes by Hanyu Wang and, as divisor
predicates, by Arksine06, the first denominator at 3 by
tlliuca and by Di Vito, the first denominators at 3, 7 and 15 by cktang88 and by Nano-AI,
below). The repository proves both directions of
all six cases in one form, for every `n` in Mordell's classes. Sources marked "not read in
full" were checked only at the statements cited.

* Type II, `e = 3, 7`. The CENTL project
  ([chasebryan/centl](https://github.com/chasebryan/centl), `research/erdos-straus/`, files
  `FAB-HARD-FIRST-FILTERS.md`, `STRONG-ES-Q7-EXACT-FILTER.md` and `STRONG-ES-Q3-Q7-SIEVE.md`,
  14–15 August 2026; all three read in full) states both as exact filters for hard primes;
  `FAB-HARD-FIRST-FILTERS.md` §3 proves the sufficient direction at 3, and its §4 the sufficient
  direction for the Type I number `(3 p + 1)/4`. They are Theorem 2.9(b) of B. Dahan, arXiv:2611.08717 (5 November 2026;
  read in full), stated for primes `n ≡ 1 (mod 24)` and for both targets of `(n + c)/4`. A Lean
  proof of the complete description of the first denominator `(p + 7)/4`, with both targets,
  for primes `p ≡ 1 (mod 4)` is in
  [anaxia-research/ErdosProblem1](https://github.com/anaxia-research/ErdosProblem1),
  `first-denominators/lean/FirstDenominators/M7.lean` (16 November 2026; read in full); on hard
  primes the two targets coincide and this is the Type II statement at 7. T. B. Hughes's
  [mathdiscoveries/erdos-straus-type-ii](https://github.com/mathdiscoveries/erdos-straus-type-ii)
  (31 December 2026; the statements read, not the proofs) proves in Lean that the Type II test
  fails at 3 for a prime `p ≡ 1 (mod 4)` exactly when `p ≡ 1 (mod 24)` and every prime factor of
  `(p + 3)/4` is `≡ 1 (mod 3)` (`shift3_fail_iff`), and at 7 for a prime `p ≡ 1 (mod 24)` exactly
  when every prime factor of `(p + 7)/4` is a residue modulo 7 (`shift7_fail_iff_of_mod24`).
* Type II, `e = 15`. Stated for hard primes, with a computational check, in §4 of A.
  Casafranca's note ([AndyRCC/erdos-straus](https://github.com/AndyRCC/erdos-straus),
  doi:10.5281/zenodo.24569380, 26 November 2026), which also states the cases `e = 3, 7` and
  that at each of the three shifts the two targets of `(p + c)/4` hit or miss together.
  CENTL's `K15-TWO-TARGET-FILTER.md` (15 August 2026) proves that the test fails when every
  prime factor is `≡ 1, 2, 4, 8 (mod 15)`, and lists a second failing case with a prime factor
  `≡ 11 (mod 15)`. By `typeII_fifteen` the test passes in that second case.
* Type I, `e = 7, 15`. Theorem 3.9 of T. Newton, "Divisor-Ratio Arithmetic and Cross-Shift
  Constraints in the Erdős–Straus Problem", Zenodo, 29 October 2026,
  doi:10.5281/zenodo.23760689 (sections 2, 3.4, 5.1–5.4 and 6.1 read in full, the rest not),
  stated for hard-class primes `p = 24t + 1` and for the single-divisor form of the test; his
  Proposition 6.8 treats the shift-15 denominator `(p + 15)/4` for primes `p = 24t + 1` with `t`
  prime and `t ≡ 2 (mod 5)`. His Lemma 6.2 states the shifts 3 and 7 for both targets of
  `(p + c)/4` and every prime `p = 24t + 1`.
* A. Husain's Lean project
  [erdos-straus-lean](https://github.com/Adeel-19U/erdos-straus-lean) proves, in its own
  formulation (`optimality/Xi5/NonSqB.lean`, 13 December 2026), that at the residues 3, 7 and 15
  and their inverses, which correspond to these shifts and their Type I forms, every prime
  factor of the tested number in the classes above gives a solution by itself.
* [cktang88/erdos-strauss-conjecture](https://github.com/cktang88/erdos-strauss-conjecture)
  (11 and 12 December 2026; its notes `Mordell.md`, `Fifteen.md` and `SmallK.md` read in full,
  the Lean files at the statements cited) proves in Lean, for positive integers `n`, exact
  tests for a solution with the denominator `(n + 3)/4` or `(n + 7)/4` (`ESC/Mordell.lean`,
  `no_offset_three_iff`, `no_offset_seven_iff`) and, for `n` in Mordell's classes, with the
  denominator `(n + 15)/4` (`ESC/Fifteen.lean`, `no_offset_fifteen_iff`; for primes each of the
  two targets separately, `atOffset_fifteen_iff_typeII` and `atOffset_fifteen_iff_typeI`). Its
  `ESC/SmallK.lean` (`exceptional`) proves for a hard prime `p` with no solution of that
  project's unit-quotient kind that no prime factor `q` of `(3 p + 1)/4`, `(7 p + 1)/4` or
  `(15 p + 1)/4` has `(q/p) = -1`. These Lean proofs are earlier than the ones here.
* [Nano-AI/erdos-straus](https://github.com/Nano-AI/erdos-straus) (14 December 2026;
  `SevenFifteen.lean` read in full, `ErdosStraus.lean` at the statement cited) proves in Lean,
  for a prime `p`, when a solution with the first denominator `x = (p + e)/4` exists (both
  targets together): at 3, for `p ≡ 1 (mod 3)`, exactly when `x` has a divisor `≡ 2 (mod 3)`
  (`first_slice_iff`); at 7, for `p ≡ 1 (mod 8)`, exactly when `x` has a prime factor that is a
  non-residue modulo 7 (`second_slice_iff`); at 15 exactly when the prime factors of `x` are not
  all in `{1, 2, 4, 8}` and not all in `{1, 4, 7, 13}` modulo 15, which for `p ≡ 1 (mod 8)` means
  a prime factor in `{7, 11, 13, 14}` (`fourth_slice_iff`, `fourth_slice_even_iff`). These Lean
  proofs are later than cktang88's and earlier than the ones here.
* Hanyu Wang,
  [whyqwqwhy/erdos-straus-mathkg-swarm](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm)
  (one commit, 29 November 2026; not read in full: the Lean statements cited, not their proofs),
  proves in Lean for a prime `p` with no solution: every divisor of `(p + 3)/4` is `≡ 1 (mod 3)`
  if `p ≡ 1 (mod 24)` (`counterexample_mod3_divisor_lock`); every prime factor of `(p + 7)/4`
  and of `(7 p + 1)/4` is a residue modulo 7 (`counterexample_mod7_dual_factor_lock`); and, if
  `p ≡ 1 (mod 48)`, every prime factor of `(p + 15)/4` and of `(15 p + 1)/4` is
  `≡ 1, 2, 4, 8 (mod 15)` (`counterexample_mod15_dual_lock_mod48`). So a non-residue prime factor
  gives a solution; at 15 the primes `p ≡ 25 (mod 48)` are left out. Its `ConductorThreeProof`
  proves both directions at the shift 3 for the number `p c` with `p` prime and
  `p ≡ c ≡ 1 (mod 3)`, and `no_zmod_sq_divisor_of_all_qr_prime_factors` the necessity for
  `(p + q)/4` at a prime shift `q ≡ 3 (mod 4)` when `p` is a square modulo `q`.
* [Arksine06/erdos-straus-lean](https://github.com/Arksine06/erdos-straus-lean)
  (`RowSigns.lean`, 29 December 2026; read in full) proves in Lean, as divisor predicates, the
  sufficient direction at the first denominators `(p + 3)/4`, `(p + 7)/4` and `(p + 15)/4` (with
  `p ≡ 1 (mod 8)` at 7 and 15): a prime factor with Jacobi symbol `-1` gives divisor hits of both
  kinds at 3 and 7, and of one of the two kinds at 15.
* [tlliuca/erdos-straus-lean](https://github.com/tlliuca/erdos-straus-lean) (29 November 2026;
  `Greedy.lean` read in full) proves in Lean both directions for the first denominator
  `x = (n + 3)/4` of any `n` with `n x ≡ 1 (mod 3)`: a solution with this `x` exists exactly when
  `n x` has a divisor `≡ 2 (mod 3)` (`firstDenominatorShiftThree`).
  [DiVitoTommaso/egyptian-fractions-depth](https://github.com/DiVitoTommaso/egyptian-fractions-depth)
  (10 December 2026; `PAPER.md` read in full, the Lean file at the statement cited) proves the
  corresponding statement for primes `p ≡ 1 (mod 4)` (`erdos_straus_depth0`). The Lean proofs of
  Wang, tlliuca and Di Vito are earlier than cktang88's.
* On paper, the shift 3 in the same form is in
  [pottertech/erdos-straus-divisor-residue](https://github.com/pottertech/erdos-straus-divisor-residue)
  (14 August 2026, as the definition of its hard cases; not read in full), and the shifts 3 and 7
  for primes `p ≡ 1 (mod 24)` are in the entry "THETA" of the atlas in
  [KokunoYumeto/erdos-straus-workbench](https://github.com/KokunoYumeto/erdos-straus-workbench)
  (14 December 2026; the entry read in full, the rest of the atlas not), stated through theta
  coefficients, with lists of the failures at 11, 19, 23 and 27.

The Type I number here is `(e n + 1)/4`, as in Newton's and Husain's work. CENTL, Casafranca,
Anaxia and Dahan's first paper (arXiv:2608.24035) describe Type I through a second target for
the number `(n + e)/4`; those statements are not the Type I statements proved here. Dahan's
second paper (arXiv:2611.08717, Proposition A.1, Lemma A.3 and Theorem 9.10(d); read in full)
also uses `K_I(c) = (n c + 1)/4` with the divisor test used here: for primes `n ≡ 1 (mod 24)`
it states that one non-residue prime factor suffices at `c = 7` for both numbers, and Lemma A.3
gives the reciprocity `(q/c) = (q/n)` behind the necessity at prime shifts. So the Type I
statements at 3 and 7 for primes `n ≡ 1 (mod 24)` can be assembled from that paper too (after
Newton and Husain).

## Only 3, 7 and 15 (`OnlyExactShifts.lean`)

No other shift has this property on all six classes. For every `e ≡ 3 (mod 4)` other than 3, 7
and 15 there is `n` in Mordell's classes whose tested number, `(n + e)/4` or `(e n + 1)/4`, has a
prime factor `q` with Jacobi symbol `J(q | e) = -1` and still fails the test (`typeII_not_exact`,
`typeI_not_exact`). Together with the main file this gives `typeII_exact_iff` and
`typeI_exact_iff`: the Jacobi rule decides the test for every `n` in Mordell's classes exactly
when `e` is 3, 7 or 15.

Scope. These theorems are weaker than their short statement suggests in three ways.

* Single classes. The theorems concern the six classes together. On a single class the rule
  decides the test at some further shifts, because that class forces more divisors of the
  tested number. The section "Class by class" below gives the complete lists, with the earlier
  work on them. So "only 3, 7 and 15" is a statement about all six classes at once.
* Composite shifts. For composite `e` the Jacobi symbol is not the strongest condition of its
  kind. The test can pass only if `-1` lies in the subgroup of the units modulo `e` generated by
  the prime factors of the tested number (Dahan, arXiv:2608.24035, Proposition 4.9; read in
  full). Some of the formalized Type II witnesses at composite `e ≡ 3 (mod 8)` fail that
  condition: at `e = 51` both primes of the witness are `≡ 1 (mod 17)`. At such `e` the formal
  theorem does not show that the subgroup condition is insufficient. A computation (not
  formalized) does, for each of the 747 shifts `11 ≤ e ≤ 2999`, `e ≠ 15`, and each type: a prime
  `p ≤ 47881` in Mordell's classes has `-1` in that subgroup and still fails the test.
* Primes. The witnesses `n` need not be prime, so these theorems do not show that the rule
  fails at a prime for every other `e`. For each `e < 1000` other than 3, 7 and 15, a
  computation (not formalized) finds a prime `p ≤ 21169` in Mordell's classes whose tested
  number has such a prime factor and still fails the test, for each type.
  `data/es_prime_witnesses_nonexact_e11_to_999.csv` lists `e`, the type, `p`, the tested number
  and a prime factor `q` with `J(q | e) = -1`. Bebeshin's theorem (under "Related work")
  gives such primes, with a count, for infinitely many prime shifts.

Method. Type II: `(n + e)/4 = s Q R` with `s ∈ {1, 4, 9, 36}` and primes `Q, R ≡ -16 (mod e)` in
classes modulo `840 e` read from a table. Type I: `(e n + 1)/4 = s Q R` with `s ∈ {1, 2, 3, 6}`, a
prime `Q ≡ -4 (mod e)` and a prime `R` with `4 s Q R ≡ e c + 1 (mod 840 e)` for a class `c` of
Mordell's. The primes come from Mathlib's Dirichlet theorem. Every divisor pair of `s Q R` gives a
sum congruent modulo `e` to one of finitely many nonzero integers (at most 9217 in Type II, 2305
in Type I), so the test fails unless `e` divides one of them. Kernel evaluation (`decide +kernel`)
shows that this happens only for 11 shifts in Type II and 10 in Type I, and each of these has an
explicit witness.

Related work. That the rule fails beyond 3, 7 and 15 was observed before, at particular shifts
and by computation. The theorems here give a witness for every `e ≡ 3 (mod 4)`, prime or
composite, for both types, and they are machine-checked. They complete these observations and
are not a new direction.

* CENTL (August 2026) gives exact descriptions of the Type II failures at the shifts 11 and 23
  (`STRONG-ES-Q11-EXACT-FILTER.md`, read in full; `STRONG-ES-Q23-EXACT-FILTER.md`, not read in
  full), of the failures of both targets at 19 (`K19-TWO-TARGET-FILTER.md`, read in full) and
  finite-state descriptions at the shifts up to 63 (not read in full). They include failures
  with a non-residue prime factor.
* Casafranca's note, §4: for the primes `c ≥ 23` with `c ≡ 7 (mod 8)` the analogue of the rule
  fails, checked for `c ≤ 79` with prime counterexamples.
* Newton (above; 29 October 2026), after his Theorem 3.12: the Type I number `(11 p + 1)/4` of
  `p = 241` is `3 · 13 · 17`, with 13 and 17 non-residues modulo 11, and `(19 p + 1)/4` of
  `p = 409` is `29 · 67`, both non-residues modulo 19; neither passes the test (checked here in
  the two-divisor form). Both primes are `≡ 1 (mod 24)` and outside Mordell's classes. His
  Theorem 5.4: for primes `p ≡ 1 (mod 24)` and a prime shift `q`, `(q − 1)/2` non-residue prime
  factors of `(p + q)/4`, counted with multiplicity, force the Type II test.
* Nano-AI (above), `ErdosStraus.lean`, `no_shift_eleven_1201` (14 December 2026): for the prime
  `1201 ≡ 361 (mod 840)` no solution has the first denominator `303 = (1201 + 11)/4 = 3 · 101`,
  although its prime factor 101 is a non-residue modulo 11 (the failure is checked in Lean).
* hexagon:2612.00589v2, "Odd quadratic characters explain almost all failures of a prescribed
  Erdős–Straus denominator" (10 December 2026; its statements read on KokunoYumeto's page
  WB-0153, not the proofs; that page credits the paper to GPT-6 Astra and says no human has
  checked it): for every fixed shift `c ≡ 3 (mod 4)` the primes `p ≡ 1 (mod 24)` with no
  solution at the first denominator `(p + c)/4` number `≍ X (log X)^(-3/2)`, and all but
  `O(X/(log X)^(7/4-ε))` of them fail because every prime factor of `(p + c)/4` lies in the
  kernel of one odd quadratic character modulo `c`. So a character rule holds at every fixed
  shift for almost all primes; the theorems here concern the rule for every `n`.
* A. Bebeshin, "Prescribed patterns at the first quadratic nonresidue shifts in the
  Erdős–Straus equation", Zenodo, 28 November 2026, doi:10.5281/zenodo.24618671. For a prime
  `p ≡ 1 (mod 840)` take the shifts `s ≡ 3 (mod 4)` that are non-residues modulo `p`, in
  increasing order; at such a shift `(p + s)/4` has a non-residue prime factor. Theorem 1: for
  every pattern of hits and misses of length `m` there are prime shifts `q_1 < … < q_m` and, in
  `(X, 2X]`, at least `c X/(log X)^(f+1)` primes `p ≡ 1 (mod 840)` (`f` the number of misses)
  whose first `m` such shifts are these, with that pattern. At a miss both targets fail. So
  the rule fails at actual primes, with a count, at infinitely many prime shifts. The proof
  chooses the shifts (large, `≡ 11 (mod 12)`); they cannot be prescribed. Its table of examples
  has misses at the shifts 11, 19, 31 and 43.
* cktang88, `research/Adaptive.md` (11 December 2026; on paper, after Bebeshin): for every `K`
  and for arbitrarily large primes `q ≡ 3 (mod 4)` there are infinitely many primes
  `p ≡ 1 (mod 840)` with least non-residue `q` that miss at `q, 5q, …, (4K − 3)q`, their first
  `K` non-residue shifts. Liu Lijia, "Local Certificates, Prime Powers, and Norm Obstructions
  for the Erdős–Straus Equation", doi:10.5281/zenodo.25677213 (27 December 2026; §§2, 3.5, 3.6
  and 8.2 read, the rest not), Theorem 3.3: for all `k` and `M` there are `≫ X/(log X)^(k+1)`
  primes `p ≡ 1 (mod lcm(8, M))` in `(X/2, X]` that fail at their first `k` offsets free of the
  quadratic obstruction. Baohua Wang, "First failures at prescribed prime-power shifts in the
  Erdős–Straus equation", doi:10.5281/zenodo.24690867 (30 November 2026; its description read,
  its text not reached), counts the primes that fail at prescribed prime-power shifts.
* Husain's `notes/half-sieve.md` (Brief 57, on the `research-notes` branch of
  erdos-straus-lean) reports a computation over all hard primes up to `10⁸`: the conditions
  "every prime factor is a residue" and "no witness" coincide exactly at `e = 3, 7, 15` and
  differ at `e = 11` and `19`. His `notes/es-zerosum.md` (Brief 113, Proposition 4) shows, for
  prime `e`, that a sequence of residues containing a non-residue can miss `-1` among its
  signed subproducts: at any length when `(e - 1)/2` is composite, and below length
  `(e - 1)/2` at safe primes. His `notes/nonsq-b.md` (Brief 68, 13 December 2026) calls a
  residue "full" when every prime in its non-residue classes gives a solution by itself, and a
  bounded computation there (residues up to 3000, primes below 6000) finds 1, 2, 4, 3, 7, 15
  and their inverses to be the only full ones.
* [pasky/erdos-straus](https://github.com/pasky/erdos-straus): `LONGSHOT_PIGEONHOLE.md`
  (11 October 2026), Lemmas 1.1 and 1.2, describes the test by signed products of the prime
  factors and proves that a non-residue factor is necessary. `DETERMINISTIC_EXISTENCE.md`
  (13 October 2026), Proposition 6.3, proves that the signed products fill the subgroup
  generated by the prime factors for every `N` prime to `e` exactly when `e | 24`, with
  witnesses from Dirichlet's theorem, as here.
* Dahan, arXiv:2611.08717, Theorem 9.10(d) (read in full): for primes `n ≡ 1 (mod 24)` the
  tested numbers at a prime shift `p` have the common divisor `gcd((p + 1)/4, 6)`; one non-residue
  prime factor suffices at `p = 7`, and the sufficient numbers of such factors given there at
  `p = 11` and `p = 23` are 3 (one if `9 | K` at 11, or `12 | K` or `18 | K` at 23). The class
  lists here refine this from the modulus 24 to 840: at 11 on the classes 169, 289 and 529 the
  forced divisor is 15 and the quotients of its divisors fill the squares modulo 11.
* [Arksine06/erdos-straus](https://github.com/Arksine06/erdos-straus),
  `papers/row-obstructions.md` (29 December 2026; read in full): when 2 generates the
  kernel of the character modulo the shift and the tested number is divisible by a high enough
  power of 2, a prime factor of negative sign decides whether a solution of either type exists.

## Class by class (`ClassByClassII.lean`, `ClassByClassI.lean`)

For a shift `e ≡ 3 (mod 4)` and one class `h` of Mordell's modulo 840, these files decide at
which pairs `(e, h)` the Jacobi rule is exact on the whole class.

* `classII_classification`: the test on `(n + e)/4` is decided by the Jacobi rule for every
  `n ≡ h (mod 840)` prime to `e` exactly at 23 pairs: `e = 3, 7, 15` with every class; 11 with
  169, 289, 529; 19 with 121; 31 with 529.
* `classI_classification`: the test on `(e n + 1)/4` is decided by the Jacobi rule for every
  `n ≡ h (mod 840)` exactly at 28 pairs: `e = 3, 7, 15` with every class; 11 with 169, 289,
  529; 19 with 361; 31 with 169, 289, 529; 47 with 361, 529; 59 with 121.

At every other pair some `n ≡ h (mod 840)`, prime to `e` in Type II, has a tested number `N`
such that `N²` passes the test and `N` fails it (`classII_strong`, `classI_strong`). A passing
square forces a prime factor with Jacobi symbol `-1` (`JacobiNecessary.lean`), so the rule holds
at `N` while the test fails. The witnesses `n` are integers and need not be prime. The four
theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

Prior work. The exact pairs were known before, for hard primes: all of them in the form with
two targets described below, and part of them in the two forms used here. These files prove
them in Lean in the two forms above and prove that no other pair is exact.

* The divisor forced by a class, `gcd(210, (h + e)/4)`, and the fact that no larger divisor is
  forced: CENTL, `MORDELL-HARD-CLASS-CONDITIONED-SEED-LAW.md` (16 August 2026).
* Saturation. If the divisors of the square of a forced divisor fill the quadratic residues
  modulo a prime `k`, both targets at `k` miss exactly when every prime factor of `(p + k)/4` is
  a residue: CENTL, `QR-SATURATING-ROUTED-SEEDS.md` (16 August 2026), which finds exactly 17
  pairs of a class and a prime shift up to 5000 with this property. They are the 17 pairs with
  prime `e` in the Type II list above. CENTL's `JACOBI-SATURATION-CHARACTER-EXTRACTION.md`
  states the lemma for composite `k` with the Jacobi symbol.
* The further pairs. CENTL, `SMALL-PRIME-CLASS-CHARACTER-ATLAS.md` and
  `CLASS-CONDITIONED-CHARACTER-ANNIHILATION.md` (16 August 2026), prove by a machine
  enumeration of states that both targets miss exactly when `(p + k)/4` has only residue prime
  factors, for `k = 31` on the classes 169 and 289 and `k = 47` on 121 and 289. For `k = 59` on
  361 CENTL's `K59-CLASS-CONDITIONED-HARD-ATLAS.md` proves that a miss forces `(59/p) = +1`.
  They give the prime `54121 ≡ 361` as a failure at `k = 31`. The archive
  [linsen69/erdos-straus-type-ii-completion](https://github.com/linsen69/erdos-straus-type-ii-completion)
  (`PROOF.md`, 11 September 2026), consolidated in
  [linsen69/erdos-straus-cross-shift](https://github.com/linsen69/erdos-straus-cross-shift)
  (`MASTER_PROOF.md`, 12 September 2026), proves these five cases by hand (its "completion"
  theorem) and gives the complete list of the pairs of a class and a prime shift at which its
  criterion holds for the forced divisor: 22 pairs, the 17 above and these five, none beyond
  `k = 325`. Its proof uses either a divisor of the square of the forced divisor or the
  cofactor, which is the argument of `ExactByCofactor.lean`. Where the criterion fails, the
  archive restricts the non-residue prime factors of a miss and says that the restriction is
  only necessary. It gives misses with a non-residue factor at 31 on 361 (all of them
  described, Theorem 5 of `MASTER_PROOF.md`) and at 71 on 169, 289 and 529 (33 primes below
  `10⁷`).
* Single shifts. CENTL's `K19-TWO-TARGET-FILTER.md` (15 August 2026) describes every miss of
  both targets at 19; on the class 121 the misses are exactly the numbers with residue prime
  factors only and `(p/19) = +1`. Its `STRONG-ES-Q11-EXACT-FILTER.md` (15 August 2026)
  describes every Type II miss at 11: residue prime factors only, or one thin case that needs
  `v_3 = 1` and no further residue factor outside `1 (mod 11)`. The thin case cannot occur on
  the classes 169, 289 and 529, where 5 divides the tested number. Newton's Theorem 6.4
  (29 October 2026) describes exactly, for both targets, when the shifts 3, 7, 11 and 23 all
  fail at a prime `p = 24t + 1`: at 11 and 23 a failure allows, besides residue prime factors
  only, one prime factor in a fixed pair of non-residue classes (`{2, 6}` modulo 11, `{5, 14}`
  modulo 23) or one in each, all other prime factors being `≡ 1`; at 23 only the residue
  condition remains when `t` is odd. A. Bebeshin, "Prescribed search depth and the shift 11 in the
  Erdős–Straus equation", Zenodo, 27 November 2026, doi:10.5281/zenodo.24603677 (read in full),
  Theorem 3.2 and Corollary 4.1: for primes `p ≡ 1 (mod 24)` with `p ≡ 2, 6, 7, 8 (mod 11)` it
  classifies the failures at `x = (p + 11)/4` of the other target (Type I at that same
  denominator, not the Type II test here), restricted to divisors with prime squarefree part. At `p ≡ 2, 6 (mod 11)` such a failure, where exactly one prime factor of
  `(p + 11)/12` counted with multiplicity is outside `1 (mod 11)` and it is a non-residue, rules
  out both targets. These failures cannot lie on the classes 169, 289 and 529, where 5 divides
  the tested number.
* Lean. [cktang88/erdos-strauss-conjecture](https://github.com/cktang88/erdos-strauss-conjecture)
  (11 to 13 December 2026; 22 notes, 9 reviews and `ESC/DualWindow.lean` read in full, out of
  185 notes and 175 Lean files) proves in Lean an exact description of the failures at the
  first denominator `(n + 11)/4` (`ESC/Eleven.lean`, `no_eleven_iff_factors`);
  for a hard prime `p ≡ 4 (mod 5)` without a solution of two kinds defined there, that every
  divisor of `(p + 11)/4` and of `(11 p + 1)/4` is a residue modulo 11 (`ESC/SmallK.lean`,
  `joint_five`); and a general criterion (`ESC/DualWindow.lean`: `Cover`, `direct_iff`,
  `reciprocal_iff`) with the case of the shift 31 and the forced divisor 10 for primes
  `p ≡ 9 (mod 40)` (`cover31`, `both31`). Where `Cover` holds, its `reciprocal_iff` is the Type
  I statement here, for primes. Its `research/reviews/DualWindow.md` lists the eleven shifts at
  which one divisor can serve both numbers `(p + t)/4` and `(p t + 1)/4`; it takes progressions
  modulo four times that divisor, not the classes modulo 840. Its `research/InverseCenter.md`
  states the criterion on paper for a prime modulus and adds that, where it fails, "additional
  factors can still rescue a particular miss"; it does not say at which pairs a miss with a
  non-residue factor exists. Its `research/SmallK.md` describes on paper the misses of
  `(11 p + 1)/4` with a non-residue factor (besides one 3 and primes `≡ 1 (mod 11)`: one prime
  `≡ 2` and one `≡ 6`), with the primes 107881 and 534601, both `≡ 361 (mod 840)`.
  Hanyu Wang's library (above; 29 November 2026) proves in Lean, for primes `p ≡ 1 (mod 4)`
  with no solution, that every prime factor of `(11 p + 1)/4`, and of `(p + 11)/4` when
  `(p/11) = +1`, is a residue modulo 11 if 9 or 15 divides that number
  (`counterexample_k11_type1_lock`, `counterexample_k11_type2_lock`; the divisor 9 here, and 12
  or 18 in its locks at 23, are those of Dahan's Theorem 9.10(d)). On the classes 169, 289 and 529 the divisor
  15 is forced in both types, so this is the sufficient direction at those six pairs, for primes,
  in Type II only when `(p/11) = +1`. Its other locks (at 23, 31, 35, 39, 47 and 63, and of Type I
  at larger shifts) assume divisors such as 12, 20, 72 or powers of 2 and 3, which no class
  modulo 840 forces.
  Nano-AI (above; 14 December 2026), `ShiftEleven.lean` (read in full), `third_slice_iff`:
  for primes `p ≡ 1 (mod 12)` and `x = (p + 11)/4 = 3 m`, a solution with this first
  denominator exists exactly when some divisor of `m` is a non-residue modulo 11 and some
  divisor of `m` is outside `{1, 2, 6}` modulo 11. On the classes 169, 289 and 529, where 5
  divides `m`, the second condition holds, so this is the rule at 11 on those classes for both
  targets together, for primes. Its `ShiftThirtyOne.lean` (read in full) and `ThreeFactors.lean`
  (at the statements) describe the failures at 31 for primes `p ≡ 1 (mod 16)` and
  `p ≡ 1 (mod 8)` through the residues modulo 31 of the divisors or prime factors of
  `(p + 31)/16` and `(p + 31)/8`: two fifth-power classes, and in the second case seven further
  profiles (`shift_thirty_one_iff`, `no_even_shift_thirty_one_iff`).

How the two forms are related. The two targets of CENTL, linsen69 and cktang88's direct test
belong to the number `(p + k)/4`; the second of them is the Type II test here. The Type I
number here is `(e n + 1)/4`. Its forced divisor on the class `h` is the forced divisor of
`(p + e)/4` on the inverse class `h⁻¹ (mod 840)` (121 and 361 are inverse to each other, and so
are 289 and 529), and it is `≡ 1/4 (mod e)`, so that the two targets coincide. So the Type I
list is the list of 22 pairs with the classes inverted, together with `e = 15`. A computation
(not formalized; prime shifts from 11 to 71, `n < 1008000`) agrees with this. The inversion of
the classes is studied for other purposes by A. Ventas, arXiv:2610.41027 (not read in full).

What these files add. The statement for every integer `n` of the class and for the Type I and
Type II tests separately; the composite shifts; and the failure at every other pair. The
earlier lists show where a sufficient criterion applies. That the rule fails elsewhere was
known at many single pairs, with actual primes: at 11 on 361 (cktang88; in Lean at the prime
1201 by Nano-AI's `no_shift_eleven_1201`), at 31 on 361 and at 71
on three classes (linsen69), at the primes `c ≡ 7 (mod 8)` from 23 to 79 (Casafranca) and, on
the class 1, at infinitely many prime shifts (Bebeshin, in the section above). No source read
proves it at every other pair. Read in full for this (1 January 2027): both linsen69
archives, Casafranca's note, Bebeshin's paper, the CENTL files cited here without the mark
"not read in full", and 32 files of cktang88 on the fixed shifts. Searched by keyword only:
the rest of CENTL and of cktang88, pasky, Husain's 50 branches, Anaxia, Arksine06, Hughes and
Algorandius; of these, Anaxia's `M7.lean`, Arksine06's `row-obstructions.md` and `RowSigns.lean`
and CENTL's Q3–Q7, Q23 and FAB files were later read in full, and Hughes's statements were read. The repositories cited by cktang88 that had not been opened were opened on
1 January 2027: the files of Wang, tlliuca and Di Vito cited above, Q. Liu's note on prime
squares ([straysheep1228/erdos-straus-prime-squares](https://github.com/straysheep1228/erdos-straus-prime-squares))
and KokunoYumeto's entry "THETA" were read, the rest searched by keyword; none states these
lists or a failure at every other pair. Newton's, Liu Lijia's and Baohua Wang's papers and the
Hexagon preprint 2612.00589 were read on 1 January 2027 as far as marked above; none states
these lists or a failure at every other pair. Bebeshin's note on the shift 11 (doi:10.5281/zenodo.24603677) was
read in full (1 January 2027); it states neither. Read at their abstracts only: his note on prime
support (doi:10.5281/zenodo.24618560) and Kastoris's two notes (doi:10.5281/zenodo.24695010,
doi:10.5281/zenodo.24733276); no abstract states these lists or a failure at every other pair.
Not read: the rest of those papers. Both papers of Dahan were read in full
(1 January 2027); neither states the class-by-class lists. Nano-AI/erdos-straus (14 December
2026) was opened on 1 January 2027: the files cited above were read as marked and the rest
searched by keyword; none states these lists or a failure at every other pair. So the complete list is not
claimed as new. It is machine-checked here, for every shift and every class.

Method. Type I: `N = g Q R` with the forced divisor `g`, a prime `Q ≡ -4 (mod e)` and a prime
`R` with `16 g R ≡ -1 (mod e)`, in classes modulo `840 e` (`ClassConstructionI.lean`). `N²`
passes through the pair `(Q N, 1)`, and `N` fails unless `e` divides one of finitely many
integers. That happens at 233 pairs `(e, h)` only, the largest with `e = 705599`: the 28 exact
pairs and 205 others, each with an explicit witness. Type II: `N = g Q R T` with primes
`Q ≡ -z`, `R ≡ -z²`, `T ≡ t (mod e)`, where `z` is a power of 2 up to sign and `t` a small
integer, read from a table with one row for each of the 1260 pairs of `e mod 840` and `h`
(`ClassConstructionII.lean`). `N²` passes through the pair `(R, Q²)`, and the exceptions are 97
pairs: the 23 exact pairs and 74 others with explicit witnesses. The witness tables are in
`ClassWitnesses.lean` (primality by trial division, divisor pairs through `DivisorPairs.lean`,
all checked by kernel evaluation). The exact pairs are proved in `ErdosStrausExactness.lean`
(3, 7, 15), `ExactByClass.lean` (the forced divisor saturates: 11, 19, 31) and
`ExactByCofactor.lean` (Type I at 31 on 169 and 529, 47 on 361 and 529, 59 on 121).

## Complete moduli (`CompleteModuli.lean`)

Let `m = a c d` and `f = 4 m - 1`. Every `n` with `f | c n + a`, that is `n ≡ -a/c (mod f)`, has
a solution of `4/n = 1/x + 1/y + 1/z` (`supplied_solution`). This is the observation before
Theorem 1 of T. Bloom and C. Elsholtz, arXiv:2210.04496, who note that the number of such classes
modulo `4t - 1` depends on `d₃(t)` and count 13 of them modulo 47. Call a residue `r` *supplied*
by the modulus `f` if `f | c r + a` for some factorization `m = a c d`. A supplied residue has
Jacobi symbol `J(r | f) = -1` (`supplied_jacobi`). The modulus is *complete* if it supplies every
residue with that symbol.

`completeModulus_iff`: the modulus `4 m - 1` is complete exactly when `m` is 1, 2 or 4, that is
for the moduli 3, 7 and 15.

Proof. A supplied residue satisfies `f | r + 4 t` for a divisor `t` of `m²`; these are the
classes `-4 a² d (mod f)`, `4 a d | f + 1`, of Proposition 1.9 of C. Elsholtz and T. Tao,
arXiv:1107.1010. So at most `d(m²)` residues below `f` are supplied, and at least `φ(f)/2` have
Jacobi symbol `-1`. The bounds `16 d(m²)³ ≤ 405 m²` and `64 f⁵ ≤ 243 φ(f)⁶` for odd `f` give
`2 d(m²) < φ(4 m - 1)` for `m ≥ 154`. For each `m < 154` other than 1, 2 and 4 a table gives `k`
prime to `f` such that the residue `-k²` is not supplied, checked by kernel evaluation
(`decide +kernel`). The theorem depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.

Earlier work. The same classification was proved earlier for two smaller families of classes at
these moduli, and stated without an explicit bound for the family used here.

* CENTL, `JACOBI-SATURATION.md` (14 August 2026): for the classes `-e` and `-4e (mod 4k - 1)`,
  `e | k`, which are the supplied classes with `c = 1` or `a = 1`, the only moduli at which
  they fill the Jacobi-negative half are 3, 7 and 15. The proof there is different: such a
  modulus must have `k` a power of 2, and then `φ(2ⁿ - 1) = 2n`.
* pasky/erdos-straus, `FOUR_SPECIFIC.md`, Theorem 4.2 (14 October 2026): for the classes
  `-u (mod A)`, `u | A + 1`, the moduli `A` that serve every class with `(-A/p) = -1` are
  exactly 2, 3, 5, 7, 8, 15 and 20. The proof compares a divisor count with `φ(A)`, as here,
  with a Rosser–Schoenfeld bound and a check up to 3000.
* pasky/erdos-straus, `Z57_BFII.md`, Proposition 3.1 (5 November 2026): for the family used
  here, the notion of a complete modulus, the completeness of 3, 7 and 15, the fact that only
  finitely many moduli are complete, a computation that finds no other below 4000, and the
  coverage ratios 9/11 at the modulus 23, 3/4 at 39 and 3/5 at 11. The finiteness proof
  compares `d₃(m) = m^{o(1)}` with `φ(f) = f^{1 - o(1)}` and gives no explicit bound.
* A. Husain's note `notes/nonsq-b.md` (Brief 68, 13 December 2026) observes that at
  `j = 3, 7, 15` these classes are exactly the non-residue classes and that they are not at
  `j = 11` and `31`.
* Nano-AI (above), `SplitClasses.lean` (14 December 2026; at the statements cited) proves in
  Lean that these classes modulo `4 t - 1` are the residues `p` with `4 t - 1 | p C + A` for
  some `t = A C D` (`divisor_iff_typeII_class`, `split_iff_witness`), and that such a residue
  has Jacobi symbol `-1` modulo `4 t - 1` (`split_class_symbol`). This is the content of
  `supplied_jacobi` here, proved earlier; it does not address completeness.

At a modulus `4 m - 1` the Jacobi-negative classes of the first two families are among the
supplied classes, so those classifications do not imply this one. This file adds the explicit bound and the finite check for
the full family. It completes Proposition 3.1 of `Z57_BFII.md` and is not a new direction.

A computation (not formalized) shows that every other modulus `4 m - 1` with `m ≤ 60000` supplies
at most 9/11 of the residues with Jacobi symbol `-1`, a value attained only at the modulus 23; the
bounds above give the same for `m ≥ 509`.

Author: Leon DeNardo (Project Threefold). Built with Lean `v4.37.1` and Mathlib `v4.37.1`.

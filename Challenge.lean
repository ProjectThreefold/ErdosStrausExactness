module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

public section

/-!
# Advertised statements: the Erdős–Straus divisor test at fixed shifts

For a shift `e ≡ 3 (mod 4)` and a positive integer `N`, the *divisor test* asks for `u, v ≥ 1`
with `u * v ∣ N` and `e ∣ u + v`. For `n` in one of Mordell's six residue classes modulo 840
(`n ≡ 1, 121, 169, 289, 361, 529`), the test on `(n + e)/4` gives a solution of
`4/n = 1/x + 1/y + 1/z` in which `n` divides two denominators (Type II), and the test on
`(e n + 1)/4` gives one in which `n` divides one denominator (Type I).

The *Jacobi rule* for `N` is the existence of a prime factor `q` of `N` with Jacobi symbol
`J(q | e) = -1`. A number prime to `e` that passes the test satisfies it. The number `(e n + 1)/4`
is always prime to `e`, and `(n + e)/4` is prime to `e` exactly when `n` is, which holds on the
six classes for `e = 3, 7, 15`. The statements below say when the converse holds. Division and
subtraction are on natural numbers: `(n + e)/4` and `(e n + 1)/4` are integers when
`e ≡ 3 (mod 4)` and `n ≡ 1 (mod 4)`, and `4 m - 1 ≥ 3` when `m ≥ 1`.

1. The rule decides the test for every `n` in the six classes exactly when `e` is 3, 7 or 15,
   for `(n + e)/4` and for `(e n + 1)/4`.
2. Class by class, it decides the test for every `n` in the class `h` (and, for `(n + e)/4`,
   prime to `e`) exactly at 23 pairs `(e, h)` for `(n + e)/4` and 28 pairs for `(e n + 1)/4`.
3. The modulus `4 m - 1` supplies every residue with Jacobi symbol `-1` through the classes
   `n ≡ -a/c (mod 4 a c d - 1)`, `m = a c d`, of Bloom and Elsholtz exactly when `m ∈ {1, 2, 4}`.
-/

/-- **Exact shifts, Type II.** For `e ≡ 3 (mod 4)`, the divisor test on `(n + e)/4` is decided
by the Jacobi rule for every `n` in Mordell's six classes exactly when `e` is 3, 7 or 15. -/
theorem ErdosStrausExactness.exact_shifts_type_ii (e : ℕ) (he : e % 4 = 3) :
    (∀ n : ℕ, (n % 840 = 1 ∨ n % 840 = 121 ∨ n % 840 = 169 ∨ n % 840 = 289 ∨
        n % 840 = 361 ∨ n % 840 = 529) →
      ((∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u * v ∣ (n + e) / 4 ∧ e ∣ u + v) ↔
        ∃ q : ℕ, q.Prime ∧ q ∣ (n + e) / 4 ∧ jacobiSym (q : ℤ) e = -1)) ↔
      (e = 3 ∨ e = 7 ∨ e = 15) := by
  sorry

/-- **Exact shifts, Type I.** For `e ≡ 3 (mod 4)`, the divisor test on `(e n + 1)/4` is decided
by the Jacobi rule for every `n` in Mordell's six classes exactly when `e` is 3, 7 or 15. -/
theorem ErdosStrausExactness.exact_shifts_type_i (e : ℕ) (he : e % 4 = 3) :
    (∀ n : ℕ, (n % 840 = 1 ∨ n % 840 = 121 ∨ n % 840 = 169 ∨ n % 840 = 289 ∨
        n % 840 = 361 ∨ n % 840 = 529) →
      ((∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u * v ∣ (e * n + 1) / 4 ∧ e ∣ u + v) ↔
        ∃ q : ℕ, q.Prime ∧ q ∣ (e * n + 1) / 4 ∧ jacobiSym (q : ℤ) e = -1)) ↔
      (e = 3 ∨ e = 7 ∨ e = 15) := by
  sorry

/-- **Exact pairs, Type II.** For `e ≡ 3 (mod 4)` and a class `h` of Mordell's, the test on
`(n + e)/4` is decided by the Jacobi rule for every `n ≡ h (mod 840)` prime to `e` exactly at
these 23 pairs `(e, h)`. -/
theorem ErdosStrausExactness.exact_pairs_type_ii (e h : ℕ) (he : e % 4 = 3)
    (hh : h ∈ [1, 121, 169, 289, 361, 529]) :
    (∀ n : ℕ, n % 840 = h → Nat.Coprime n e →
      ((∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u * v ∣ (n + e) / 4 ∧ e ∣ u + v) ↔
        ∃ q : ℕ, q.Prime ∧ q ∣ (n + e) / 4 ∧ jacobiSym (q : ℤ) e = -1)) ↔
      (e, h) ∈ [(3, 1), (3, 121), (3, 169), (3, 289), (3, 361), (3, 529),
        (7, 1), (7, 121), (7, 169), (7, 289), (7, 361), (7, 529),
        (11, 169), (11, 289), (11, 529),
        (15, 1), (15, 121), (15, 169), (15, 289), (15, 361), (15, 529),
        (19, 121), (31, 529)] := by
  sorry

/-- **Exact pairs, Type I.** For `e ≡ 3 (mod 4)` and a class `h` of Mordell's, the test on
`(e n + 1)/4` is decided by the Jacobi rule for every `n ≡ h (mod 840)` exactly at these 28 pairs
`(e, h)`. -/
theorem ErdosStrausExactness.exact_pairs_type_i (e h : ℕ) (he : e % 4 = 3)
    (hh : h ∈ [1, 121, 169, 289, 361, 529]) :
    (∀ n : ℕ, n % 840 = h →
      ((∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u * v ∣ (e * n + 1) / 4 ∧ e ∣ u + v) ↔
        ∃ q : ℕ, q.Prime ∧ q ∣ (e * n + 1) / 4 ∧ jacobiSym (q : ℤ) e = -1)) ↔
      (e, h) ∈ [(3, 1), (3, 121), (3, 169), (3, 289), (3, 361), (3, 529),
        (7, 1), (7, 121), (7, 169), (7, 289), (7, 361), (7, 529),
        (11, 169), (11, 289), (11, 529),
        (15, 1), (15, 121), (15, 169), (15, 289), (15, 361), (15, 529),
        (19, 361), (31, 169), (31, 289), (31, 529), (47, 361), (47, 529), (59, 121)] := by
  sorry

/-- **Complete moduli.** The modulus `4 m - 1` supplies every residue with Jacobi symbol `-1`
through the Bloom–Elsholtz classes `n ≡ -a/c (mod 4 a c d - 1)` with `m = a c d` exactly when
`m` is 1, 2 or 4, that is for the moduli 3, 7 and 15. -/
theorem ErdosStrausExactness.complete_moduli (m : ℕ) (hm : 0 < m) :
    (∀ r : ℕ, jacobiSym (r : ℤ) (4 * m - 1) = -1 →
      ∃ a c d : ℕ, a * c * d = m ∧ 4 * m - 1 ∣ c * r + a) ↔
      (m = 1 ∨ m = 2 ∨ m = 4) := by
  sorry

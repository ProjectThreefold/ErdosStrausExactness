module

public import ErdosStrausExactness

@[expose] public section

/-!
# Only the shifts 3, 7 and 15 are exact

`ErdosStrausExactness.lean` proves that for `n` in Mordell's six classes modulo 840 the divisor
test at the shifts `e = 3, 7, 15` passes exactly when the tested number has a prime factor `q`
with Jacobi symbol `J(q | e) = -1`, for the Type II number `(n + e)/4` and for the Type I number
`(e n + 1)/4`.

This file proves that no other shift `e ≡ 3 (mod 4)` has this property, for either number: for
every such `e ∉ {3, 7, 15}` some `n` in Mordell's classes gives a tested number that has a prime
factor `q` with `J(q | e) = -1` and still fails the test (`typeII_not_exact`,
`typeI_not_exact`). Together with the earlier file this gives the classifications
`typeII_exact_iff` and `typeI_exact_iff`.

## Construction

Type II. Let `s = sII e ∈ {1, 4, 9, 36}`, take primes `Q, R ≡ -16 (mod e)` in residue classes
modulo `840 e` read from a table, and put `n = 4 s Q R - e`, so that `(n + e)/4 = s Q R`. Then
`J(Q | e) = J(-16 | e) = -1` and `n` lies in Mordell's classes. A divisor pair of `s Q R` has a
sum congruent modulo `e` to one of finitely many nonzero integers of absolute value at most
9217 (`patII`), so the test fails unless `e` divides one of them. That happens only for
`e ∈ {11, 23, 31, 47, 63, 71, 95, 143, 191, 287, 575}`, and each of these has an explicit
witness.

Type I. Let `s = sI e ∈ {1, 2, 3, 6}`, take a prime `Q ≡ -4 (mod e)`, a class `c` of Mordell's,
and a prime `R` with `4 s Q R ≡ e c + 1 (mod 840 e)`; then `n = (4 s Q R - 1)/e ≡ c (mod 840)`
and `(e n + 1)/4 = s Q R`. The sums, multiplied by `16 s`, are congruent to nonzero integers of
absolute value at most 2305 (`patI`), and the exceptions
`e ∈ {11, 23, 31, 47, 63, 95, 143, 191, 287, 575}` again have explicit witnesses.

Dirichlet's theorem on primes in arithmetic progressions is Mathlib's
`Nat.forall_exists_prime_gt_and_zmodEq` and `Nat.forall_exists_prime_gt_and_eq_mod`.
-/

set_option maxHeartbeats 4000000

namespace ErdosStrausExactness

/-- The Jacobi rule at the shift `e`: `N` has a prime factor `q` with `J(q | e) = -1`. -/
def JacobiRule (e N : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ jacobiSym (q : ℤ) e = -1

/-! ## Divisor pairs of `s * Q * R` -/

/-- A divisor pair of `M * Q`, with `Q` prime, either divides `M` or has the factor `Q` in one
of its two members. -/
theorem dvd_mul_prime_cases {u v M Q : ℕ} (hQ : Q.Prime) (h : u * v ∣ M * Q) :
    u * v ∣ M ∨ (∃ u', u = Q * u' ∧ u' * v ∣ M) ∨ (∃ v', v = Q * v' ∧ u * v' ∣ M) := by
  by_cases hu : Q ∣ u
  · obtain ⟨u', rfl⟩ := hu
    refine Or.inr (Or.inl ⟨u', rfl, ?_⟩)
    have h' : Q * (u' * v) ∣ Q * M := by
      rw [← mul_assoc, mul_comm Q M]
      exact h
    exact Nat.dvd_of_mul_dvd_mul_left hQ.pos h'
  · by_cases hv : Q ∣ v
    · obtain ⟨v', rfl⟩ := hv
      refine Or.inr (Or.inr ⟨v', rfl, ?_⟩)
      have h' : Q * (u * v') ∣ Q * M := by
        rw [mul_left_comm, mul_comm Q M]
        exact h
      exact Nat.dvd_of_mul_dvd_mul_left hQ.pos h'
    · refine Or.inl ?_
      have hcop : Nat.Coprime (u * v) Q := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hQ]
        intro hd
        rcases (Nat.Prime.dvd_mul hQ).mp hd with h1 | h1
        · exact hu h1
        · exact hv h1
      exact hcop.dvd_of_dvd_mul_right h

/-- The nine sums that a divisor pair of `s * Q * R` can produce, for `d₁ d₂ ∣ s`. -/
def NineSums (e s Q R : ℕ) : Prop :=
  ∀ d1 < s + 1, ∀ d2 < s + 1, d1 * d2 ∣ s →
    ¬ e ∣ d1 + d2 ∧ ¬ e ∣ Q * d1 + d2 ∧ ¬ e ∣ d1 + Q * d2 ∧ ¬ e ∣ R * d1 + d2 ∧
      ¬ e ∣ d1 + R * d2 ∧ ¬ e ∣ R * (Q * d1) + d2 ∧ ¬ e ∣ d1 + R * (Q * d2) ∧
      ¬ e ∣ Q * d1 + R * d2 ∧ ¬ e ∣ R * d1 + Q * d2

/-- With `Q` and `R` prime, the test fails on `s * Q * R` when `e` divides none of the nine
sums. -/
theorem not_passes_of_nineSums {e s Q R : ℕ} (hs : 0 < s) (hQ : Q.Prime) (hR : R.Prime)
    (h : NineSums e s Q R) : ¬ Passes e (s * Q * R) := by
  rintro ⟨u, v, -, -, huv, he⟩
  have key : ∀ a b : ℕ, a * b ∣ s → a < s + 1 ∧ b < s + 1 := fun a b hab =>
    ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hs (dvd_trans (dvd_mul_right a b) hab)),
      Nat.lt_succ_of_le (Nat.le_of_dvd hs (dvd_trans (dvd_mul_left b a) hab))⟩
  rcases dvd_mul_prime_cases hR huv with h1 | ⟨u1, rfl, h1⟩ | ⟨v1, rfl, h1⟩
  · rcases dvd_mul_prime_cases hQ h1 with h2 | ⟨u2, rfl, h2⟩ | ⟨v2, rfl, h2⟩
    · exact (h u (key _ _ h2).1 v (key _ _ h2).2 h2).1 he
    · exact (h u2 (key _ _ h2).1 v (key _ _ h2).2 h2).2.1 he
    · exact (h u (key _ _ h2).1 v2 (key _ _ h2).2 h2).2.2.1 he
  · rcases dvd_mul_prime_cases hQ h1 with h2 | ⟨u2, rfl, h2⟩ | ⟨v2, rfl, h2⟩
    · exact (h u1 (key _ _ h2).1 v (key _ _ h2).2 h2).2.2.2.1 he
    · exact (h u2 (key _ _ h2).1 v (key _ _ h2).2 h2).2.2.2.2.2.1 he
    · exact (h u1 (key _ _ h2).1 v2 (key _ _ h2).2 h2).2.2.2.2.2.2.2.2 he
  · rcases dvd_mul_prime_cases hQ h1 with h2 | ⟨u2, rfl, h2⟩ | ⟨v2, rfl, h2⟩
    · exact (h u (key _ _ h2).1 v1 (key _ _ h2).2 h2).2.2.2.2.1 he
    · exact (h u2 (key _ _ h2).1 v1 (key _ _ h2).2 h2).2.2.2.2.2.2.2.1 he
    · exact (h u (key _ _ h2).1 v2 (key _ _ h2).2 h2).2.2.2.2.2.2.1 he

/-! ## Residue facts -/

theorem jacobi_neg_four {e : ℕ} (he : e % 4 = 3) : jacobiSym (-4) e = -1 := by
  have hodd : Odd e := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hodd, jacobiSym.at_four hodd, ZMod.χ₄_nat_three_mod_four he] <;> norm_num

theorem jacobi_neg_sixteen {e : ℕ} (he : e % 4 = 3) : jacobiSym (-16) e = -1 := by
  have hodd : Odd e := Nat.odd_iff.mpr (by omega)
  have h16 : jacobiSym 16 e = 1 := by
    rw [show (16 : ℤ) = 4 * 4 by norm_num, jacobiSym.mul_left, jacobiSym.at_four hodd] <;>
      norm_num
  rw [jacobiSym.neg _ hodd, h16, ZMod.χ₄_nat_three_mod_four he] <;> norm_num

theorem coprime_sixteen {e : ℕ} (he : e % 2 = 1) : Nat.Coprime 16 e := by
  have h := Nat.Coprime.pow_left 4 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr he))
  exact h

theorem coprime_four {e : ℕ} (he : e % 2 = 1) : Nat.Coprime 4 e := by
  have h := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr he))
  exact h

theorem isCoprime_mul_sub (e : ℕ) (k c : ℤ) (hc : IsCoprime c (e : ℤ)) :
    IsCoprime ((e : ℤ) * k - c) (e : ℤ) := by
  have h := hc.neg_left.add_mul_left_left k
  convert h using 1
  ring

/-- `allBelow f n` checks `f i` for every `i < n`, by structural recursion. -/
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

theorem allBelow_spec (f : ℕ → Bool) (n : ℕ) (h : allBelow f n = true) :
    ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases hin : i = n
    · subst hin
      exact h.1
    · exact ih h.2 i (by omega)

/-- `NineSums` as a Boolean, for checking explicit witnesses by evaluation. -/
def nineB (e s Q R : ℕ) : Bool :=
  allBelow (fun d1 => allBelow (fun d2 => decide (s % (d1 * d2) = 0 →
    (d1 + d2) % e ≠ 0 ∧ (Q * d1 + d2) % e ≠ 0 ∧ (d1 + Q * d2) % e ≠ 0 ∧
      (R * d1 + d2) % e ≠ 0 ∧ (d1 + R * d2) % e ≠ 0 ∧ (R * (Q * d1) + d2) % e ≠ 0 ∧
      (d1 + R * (Q * d2)) % e ≠ 0 ∧ (Q * d1 + R * d2) % e ≠ 0 ∧
      (R * d1 + Q * d2) % e ≠ 0)) (s + 1)) (s + 1)

theorem nineSums_of_nineB {e s Q R : ℕ} (h : nineB e s Q R = true) : NineSums e s Q R := by
  unfold nineB at h
  unfold NineSums
  intro d1 hd1 d2 hd2 hd
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
    of_decide_eq_true (allBelow_spec _ _ (allBelow_spec _ _ h d1 hd1) d2 hd2)
      (Nat.mod_eq_zero_of_dvd hd)
  exact ⟨fun h' => a1 (Nat.mod_eq_zero_of_dvd h'), fun h' => a2 (Nat.mod_eq_zero_of_dvd h'),
    fun h' => a3 (Nat.mod_eq_zero_of_dvd h'), fun h' => a4 (Nat.mod_eq_zero_of_dvd h'),
    fun h' => a5 (Nat.mod_eq_zero_of_dvd h'), fun h' => a6 (Nat.mod_eq_zero_of_dvd h'),
    fun h' => a7 (Nat.mod_eq_zero_of_dvd h'), fun h' => a8 (Nat.mod_eq_zero_of_dvd h'),
    fun h' => a9 (Nat.mod_eq_zero_of_dvd h')⟩

/-- A Boolean check that the absolute values of `pat d₁ d₂` lie in `L` for every divisor pair
`(d₁, d₂)` of `s`. -/
def memB (s : ℕ) (pat : ℕ → ℕ → List ℤ) (L : List ℕ) : Bool :=
  allBelow (fun a => allBelow (fun b => decide (s % (a * b) = 0 →
    ∀ x ∈ pat a b, x.natAbs ∈ L)) (s + 1)) (s + 1)

theorem memB_spec {s : ℕ} {pat : ℕ → ℕ → List ℤ} {L : List ℕ} (h : memB s pat L = true)
    (hs : 0 < s) (d1 d2 : ℕ) (hd : d1 * d2 ∣ s) : ∀ x ∈ pat d1 d2, x.natAbs ∈ L := by
  unfold memB at h
  have h1 : d1 < s + 1 :=
    Nat.lt_succ_of_le (Nat.le_of_dvd hs (dvd_trans (dvd_mul_right d1 d2) hd))
  have h2 : d2 < s + 1 :=
    Nat.lt_succ_of_le (Nat.le_of_dvd hs (dvd_trans (dvd_mul_left d2 d1) hd))
  exact of_decide_eq_true (allBelow_spec _ _ (allBelow_spec _ _ h d1 h1) d2 h2)
    (Nat.mod_eq_zero_of_dvd hd)

/-! ## Type II -/

/-- The fixed factor of `(n + e)/4` in the Type II construction. -/
def sII (e : ℕ) : ℕ := (if e % 8 = 3 then 1 else 4) * (if e % 3 = 2 then 9 else 1)

theorem sII_cases (e : ℕ) : sII e = 1 ∨ sII e = 4 ∨ sII e = 9 ∨ sII e = 36 := by
  unfold sII
  split_ifs <;> norm_num

theorem sII_mod (e : ℕ) : sII (e % 840) = sII e := by
  have h8 : e % 840 % 8 = e % 8 := by omega
  have h3 : e % 840 % 3 = e % 3 := by omega
  simp only [sII, h8, h3]

/-- For `r ≡ 3 (mod 4)`, `r < 840`, entry `r / 4` is a pair `(k₁, k₂)`: the primes `Q, R` of the
construction lie in the classes `e k₁ - 16` and `e k₂ - 16` modulo `840 e`, where `r = e % 840`. -/
def tabII : List (ℕ × ℕ) :=
  [(1, 15), (5, 9), (3, 7), (1, 1), (3, 47), (3, 9), (1, 15), (5, 99), (1, 1), (1, 3),
    (3, 29), (1, 25), (3, 35), (3, 17), (1, 63), (1, 1), (5, 51), (3, 15), (1, 3), (3, 11),
    (1, 31), (1, 27), (3, 5), (1, 7), (1, 5), (3, 53), (7, 9), (3, 17), (5, 9), (1, 15),
    (1, 13), (5, 39), (3, 7), (3, 3), (3, 107), (1, 15), (1, 5), (3, 107), (1, 7), (1, 23),
    (3, 41), (1, 15), (5, 23), (3, 5), (1, 3), (1, 1), (5, 87), (3, 55), (1, 1), (5, 57),
    (1, 1), (1, 1), (3, 5), (1, 3), (3, 7), (3, 83), (1, 7), (3, 7), (3, 5), (1, 45),
    (1, 3), (5, 9), (3, 7), (1, 5), (3, 17), (1, 13), (1, 5), (3, 17), (3, 7), (1, 23),
    (5, 51), (1, 9), (3, 5), (3, 17), (1, 33), (3, 3), (9, 59), (7, 39), (1, 1), (3, 41),
    (1, 21), (1, 7), (3, 35), (1, 1), (1, 15), (3, 5), (1, 31), (3, 7), (3, 5), (3, 7),
    (1, 15), (5, 15), (3, 7), (1, 1), (3, 47), (1, 3), (5, 7), (3, 17), (1, 7), (1, 3),
    (3, 41), (1, 19), (3, 5), (3, 11), (1, 3), (1, 19), (5, 21), (3, 45), (1, 3), (3, 11),
    (3, 25), (1, 11), (5, 33), (1, 1), (1, 35), (3, 35), (1, 1), (3, 17), (3, 11), (1, 15),
    (1, 3), (5, 9), (3, 7), (1, 7), (3, 77), (1, 15), (1, 15), (3, 17), (1, 3), (1, 3),
    (3, 29), (7, 27), (3, 25), (5, 15), (1, 3), (1, 1), (5, 57), (3, 15), (3, 7), (3, 41),
    (1, 9), (1, 1), (3, 5), (1, 3), (1, 25), (3, 53), (1, 27), (5, 29), (3, 5), (1, 55),
    (1, 3), (5, 39), (3, 7), (1, 9), (5, 51), (1, 3), (1, 9), (3, 17), (1, 1), (3, 11),
    (3, 11), (1, 15), (3, 5), (3, 23), (1, 13), (1, 9), (5, 21), (3, 25), (1, 1), (3, 11),
    (1, 9), (1, 1), (3, 5), (3, 7), (1, 15), (5, 63), (1, 1), (3, 27), (3, 5), (1, 25),
    (3, 9), (9, 125), (7, 43), (1, 1), (3, 17), (1, 3), (1, 25), (3, 17), (1, 3), (1, 13),
    (3, 11), (1, 9), (3, 5), (3, 11), (3, 21), (1, 9), (5, 51), (3, 15), (1, 7), (3, 71),
    (1, 1), (5, 9), (3, 65), (1, 1), (1, 5), (3, 23), (1, 7), (3, 17), (3, 23), (1, 15)]

def kII1 (r : ℕ) : ℕ := (tabII.getD (r / 4) (0, 0)).1

def kII2 (r : ℕ) : ℕ := (tabII.getD (r / 4) (0, 0)).2

/-- `n = 4 s Q R - e` is congruent to `XII r` modulo 840. -/
def XII (r : ℕ) : ℤ :=
  4 * (sII r : ℤ) * ((r : ℤ) * kII1 r - 16) * ((r : ℤ) * kII2 r - 16) - r

theorem tabII_spec : ∀ r : ℕ, r < 840 → r % 4 = 3 →
    Int.gcd ((r : ℤ) * kII1 r - 16) 840 = 1 ∧ Int.gcd ((r : ℤ) * kII2 r - 16) 840 = 1 ∧
      (XII r % 840 = 1 ∨ XII r % 840 = 121 ∨ XII r % 840 = 169 ∨ XII r % 840 = 289 ∨
        XII r % 840 = 361 ∨ XII r % 840 = 529) := by
  decide +kernel

/-- The integers that the sums of a divisor pair `(d₁, d₂)` of `s` take modulo `e` when
`Q ≡ R ≡ -16 (mod e)`. -/
def patII (d1 d2 : ℕ) : List ℤ :=
  [(d1 : ℤ) + d2, -16 * (d1 : ℤ) + d2, (d1 : ℤ) - 16 * d2, 256 * (d1 : ℤ) + d2,
    (d1 : ℤ) + 256 * d2, -16 * (d1 : ℤ) - 16 * d2]

/-- The absolute values of `patII` over the divisor pairs of `s`. -/
def LII (s : ℕ) : List ℕ :=
  if s = 1 then [2, 15, 32, 257]
  else if s = 4 then
    [2, 3, 4, 5, 12, 14, 15, 30, 31, 32, 48, 63, 64, 80, 257, 258, 260, 513, 514, 1025]
  else if s = 9 then
    [2, 4, 6, 7, 10, 13, 15, 32, 45, 47, 64, 96, 143, 160, 257, 259, 265, 769, 771, 2305]
  else
    [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
      19, 20, 23, 26, 29, 30, 31, 32, 36, 37, 42, 44, 45, 46,
      47, 48, 55, 61, 63, 64, 80, 90, 93, 94, 95, 96, 112, 128,
      140, 142, 143, 144, 160, 176, 189, 191, 192, 208, 240, 257, 258, 259,
      260, 262, 265, 268, 274, 286, 287, 292, 304, 320, 513, 514, 515, 518,
      521, 530, 575, 592, 769, 770, 771, 772, 774, 780, 1025, 1027, 1033, 1537,
      1538, 1539, 1542, 2305, 2306, 2308, 3073, 3075, 4609, 4610, 9217]

theorem patII_mem (s : ℕ) (hs : s = 1 ∨ s = 4 ∨ s = 9 ∨ s = 36) (d1 d2 : ℕ)
    (hd : d1 * d2 ∣ s) : ∀ x ∈ patII d1 d2, x.natAbs ∈ LII s := by
  have hs0 : 0 < s := by omega
  rcases hs with rfl | rfl | rfl | rfl <;>
    exact memB_spec (pat := patII) (by decide +kernel) hs0 d1 d2 hd

theorem LII_bound (s : ℕ) (hs : s = 1 ∨ s = 4 ∨ s = 9 ∨ s = 36) :
    ∀ x ∈ LII s, 0 < x ∧ x < 9218 := by
  rcases hs with rfl | rfl | rfl | rfl <;> decide +kernel

/-- `e` divides none of the integers of `patII` over the divisor pairs of `sII e`. -/
def GoodII (e : ℕ) : Prop :=
  ∀ d1 d2 : ℕ, d1 * d2 ∣ sII e → ∀ x ∈ patII d1 d2, ¬ e ∣ x.natAbs

/-- The shifts at which the Type II construction meets a divisor. -/
def excII : List ℕ := [11, 23, 31, 47, 63, 71, 95, 143, 191, 287, 575]

def okII (e : ℕ) : Bool :=
  decide (e % 4 = 3 → e ≠ 3 → e ≠ 7 → e ≠ 15 → e ∉ excII → ∀ y ∈ LII (sII e), y % e ≠ 0)

theorem okII_spec (e : ℕ) (h : okII e = true) :
    e % 4 = 3 → e ≠ 3 → e ≠ 7 → e ≠ 15 → e ∉ excII → ∀ y ∈ LII (sII e), y % e ≠ 0 := by
  unfold okII at h
  exact of_decide_eq_true h

theorem okII_below : allBelow okII 9218 = true := by decide +kernel

theorem goodII_of (e : ℕ) (he : e % 4 = 3) (h3 : e ≠ 3) (h7 : e ≠ 7) (h15 : e ≠ 15)
    (hexc : e ∉ excII) : GoodII e := by
  have hs := sII_cases e
  have hL : ∀ y ∈ LII (sII e), ¬ e ∣ y := by
    intro y hy hdvd
    by_cases hlt : e < 9218
    · exact okII_spec e (allBelow_spec okII 9218 okII_below e hlt) he h3 h7 h15 hexc y hy
        (Nat.mod_eq_zero_of_dvd hdvd)
    · obtain ⟨hy0, hy1⟩ := LII_bound _ hs y hy
      have := Nat.le_of_dvd hy0 hdvd
      omega
  intro d1 d2 hd x hx hdx
  exact hL _ (patII_mem _ hs d1 d2 hd x hx) hdx

/-- The Type II construction, for a shift `e ≥ 11` with `GoodII e`. -/
theorem typeII_construction (e : ℕ) (he : e % 4 = 3) (he11 : 11 ≤ e) (hgood : GoodII e) :
    ∃ n, MordellClass n ∧ JacobiRule e ((n + e) / 4) ∧ ¬ Passes e ((n + e) / 4) := by
  obtain ⟨r, hr⟩ : ∃ r, r = e % 840 := ⟨_, rfl⟩
  have hrlt : r < 840 := by omega
  have hr4 : r % 4 = 3 := by omega
  obtain ⟨hg1, hg2, hX⟩ := tabII_spec r hrlt hr4
  have hsr : sII r = sII e := by rw [hr, sII_mod]
  have hrZ : (r : ZMod 840) = (e : ZMod 840) := by rw [hr, ZMod.natCast_mod]
  have hodd : e % 2 = 1 := by omega
  have hs := sII_cases e
  have hs0 : 0 < sII e := by omega
  have he' : (e : ℤ) = 840 * ((e / 840 : ℕ) : ℤ) + (r : ℤ) := by omega
  -- the classes `e k - 16` modulo `840 e` are units
  have hcop : ∀ k : ℕ, Int.gcd ((r : ℤ) * k - 16) 840 = 1 →
      IsCoprime ((e : ℤ) * k - 16) ((840 * e : ℕ) : ℤ) := by
    intro k hk
    have h840 : IsCoprime ((e : ℤ) * k - 16) 840 := by
      have h0 : IsCoprime ((r : ℤ) * k - 16) 840 := Int.isCoprime_iff_gcd_eq_one.mpr hk
      have h1 := h0.add_mul_left_left (((e / 840 : ℕ) : ℤ) * k)
      convert h1 using 1
      linear_combination (k : ℤ) * he'
    have hE : IsCoprime ((e : ℤ) * k - 16) (e : ℤ) :=
      isCoprime_mul_sub e k 16
        (by exact_mod_cast Nat.isCoprime_iff_coprime.mpr (coprime_sixteen hodd))
    push_cast
    exact h840.mul_right hE
  -- the residues of a number in such a class
  have hmod : ∀ P k : ℕ, (P : ℤ) ≡ (e : ℤ) * k - 16 [ZMOD ((840 * e : ℕ) : ℤ)] →
      (P : ZMod e) = -16 ∧ (P : ZMod 840) = (e : ZMod 840) * k - 16 := by
    intro P k hP
    push_cast at hP
    constructor
    · have h1 := (ZMod.intCast_eq_intCast_iff _ _ e).mpr (hP.of_mul_left 840)
      push_cast at h1
      simp [h1]
    · have h1 := (ZMod.intCast_eq_intCast_iff _ _ 840).mpr (hP.of_mul_right (e : ℤ))
      push_cast at h1
      exact h1
  obtain ⟨Q, hQgt, hQp, hQmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq (4 * e)
    (q := 840 * e) (a := (e : ℤ) * kII1 r - 16) (by omega) (hcop _ hg1)
  obtain ⟨R, hRgt, hRp, hRmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq Q
    (q := 840 * e) (a := (e : ℤ) * kII2 r - 16) (by omega) (hcop _ hg2)
  obtain ⟨hQe, hQ840⟩ := hmod Q _ hQmod
  obtain ⟨hRe, hR840⟩ := hmod R _ hRmod
  -- the number `n`
  have hQle : Q ≤ 4 * sII e * Q * R := by
    have h1 : 1 ≤ 4 * sII e := by omega
    have h2 : 1 ≤ R := hRp.pos
    calc Q = 1 * Q * 1 := by ring
      _ ≤ 4 * sII e * Q * R := Nat.mul_le_mul (Nat.mul_le_mul h1 (le_refl Q)) h2
  have hle : e ≤ 4 * sII e * Q * R := by omega
  obtain ⟨n, hn⟩ : ∃ n, n = 4 * sII e * Q * R - e := ⟨_, rfl⟩
  have hXR : 4 * sII e * Q * R = 4 * (sII e * Q * R) := by ring
  have hdiv : (n + e) / 4 = sII e * Q * R := by omega
  -- `n` lies in Mordell's classes
  have hnZ : ((n : ℤ) : ZMod 840) = ((XII r : ℤ) : ZMod 840) := by
    rw [Int.cast_natCast, hn, Nat.cast_sub hle]
    unfold XII
    push_cast
    rw [hsr, hQ840, hR840, hrZ]
  have hmodn : (n : ℤ) % 840 = XII r % 840 := by
    have h := (ZMod.intCast_eq_intCast_iff' (n : ℤ) (XII r) 840).mp hnZ
    exact_mod_cast h
  have hMn : MordellClass n := by
    rw [← hmodn] at hX
    unfold MordellClass
    omega
  -- the Jacobi rule holds through `Q`
  have hJQ : jacobiSym (Q : ℤ) e = -1 := by
    have hQm : (Q : ℤ) % (e : ℤ) = (-16 : ℤ) % (e : ℤ) := by
      apply (ZMod.intCast_eq_intCast_iff' _ _ e).mp
      push_cast
      exact hQe
    rw [jacobiSym.mod_left' hQm]
    exact jacobi_neg_sixteen he
  -- the test fails
  have hnine : NineSums e (sII e) Q R := by
    unfold NineSums
    intro d1 _ d2 _ hd
    have hg := hgood d1 d2 hd
    have hz : ∀ (y : ℕ) (x : ℤ), x ∈ patII d1 d2 → (y : ZMod e) = (x : ZMod e) →
        ¬ e ∣ y := by
      intro y x hx hyx hy
      apply hg x hx
      have h0 : (y : ZMod e) = 0 := (ZMod.natCast_eq_zero_iff y e).mpr hy
      rw [h0] at hyx
      exact Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd x e).mp hyx.symm)
    exact ⟨hz (d1 + d2) ((d1 : ℤ) + d2) (by simp [patII]) (by push_cast <;> ring),
      hz (Q * d1 + d2) (-16 * (d1 : ℤ) + d2) (by simp [patII])
        (by push_cast <;> linear_combination (d1 : ZMod e) * hQe),
      hz (d1 + Q * d2) ((d1 : ℤ) - 16 * d2) (by simp [patII])
        (by push_cast <;> linear_combination (d2 : ZMod e) * hQe),
      hz (R * d1 + d2) (-16 * (d1 : ℤ) + d2) (by simp [patII])
        (by push_cast <;> linear_combination (d1 : ZMod e) * hRe),
      hz (d1 + R * d2) ((d1 : ℤ) - 16 * d2) (by simp [patII])
        (by push_cast <;> linear_combination (d2 : ZMod e) * hRe),
      hz (R * (Q * d1) + d2) (256 * (d1 : ℤ) + d2) (by simp [patII])
        (by push_cast <;> linear_combination (Q : ZMod e) * (d1 : ZMod e) * hRe - 16 * (d1 : ZMod e) * hQe),
      hz (d1 + R * (Q * d2)) ((d1 : ℤ) + 256 * d2) (by simp [patII])
        (by push_cast <;> linear_combination (Q : ZMod e) * (d2 : ZMod e) * hRe - 16 * (d2 : ZMod e) * hQe),
      hz (Q * d1 + R * d2) (-16 * (d1 : ℤ) - 16 * d2) (by simp [patII])
        (by push_cast <;> linear_combination (d1 : ZMod e) * hQe + (d2 : ZMod e) * hRe),
      hz (R * d1 + Q * d2) (-16 * (d1 : ℤ) - 16 * d2) (by simp [patII])
        (by push_cast <;> linear_combination (d1 : ZMod e) * hRe + (d2 : ZMod e) * hQe)⟩
  refine ⟨n, hMn, ⟨Q, hQp, ?_, hJQ⟩, ?_⟩
  · rw [hdiv]
    exact dvd_mul_of_dvd_left (dvd_mul_left Q (sII e)) R
  · rw [hdiv]
    exact not_passes_of_nineSums hs0 hQp hRp hnine

/-- An explicit Type II witness. -/
theorem witnessII {e n s Q R q : ℕ} (hn : MordellClass n) (hN : (n + e) / 4 = s * Q * R)
    (hs : 0 < s) (hQ : Q.Prime) (hR : R.Prime) (hq : q = Q ∨ q = R)
    (hJ : jacobiSym (q : ℤ) e = -1) (h : NineSums e s Q R) :
    ∃ n, MordellClass n ∧ JacobiRule e ((n + e) / 4) ∧ ¬ Passes e ((n + e) / 4) := by
  refine ⟨n, hn, ⟨q, ?_, ?_, hJ⟩, ?_⟩
  · rcases hq with rfl | rfl
    · exact hQ
    · exact hR
  · rw [hN]
    rcases hq with rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_left _ _
  · rw [hN]
    exact not_passes_of_nineSums hs hQ hR h

theorem typeII_e11 :
    ∃ n, MordellClass n ∧ JacobiRule 11 ((n + 11) / 4) ∧ ¬ Passes 11 ((n + 11) / 4) :=
  witnessII (n := 2641) (s := 3) (Q := 13) (R := 17) (q := 13)
    (by unfold MordellClass; decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl rfl) (by norm_num) (nineSums_of_nineB (by decide +kernel))

theorem typeII_e23 :
    ∃ n, MordellClass n ∧ JacobiRule 23 ((n + 23) / 4) ∧ ¬ Passes 23 ((n + 23) / 4) :=
  witnessII (n := 93601) (s := 6) (Q := 47) (R := 83) (q := 83)
    (by unfold MordellClass; decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr rfl) (by norm_num) (nineSums_of_nineB (by decide +kernel))

theorem typeII_e31 :
    ∃ n, MordellClass n ∧ JacobiRule 31 ((n + 31) / 4) ∧ ¬ Passes 31 ((n + 31) / 4) :=
  witnessII (n := 2041) (s := 2) (Q := 7) (R := 37) (q := 37)
    (by unfold MordellClass; decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr rfl) (by norm_num) (nineSums_of_nineB (by decide +kernel))

theorem typeII_e47 :
    ∃ n, MordellClass n ∧ JacobiRule 47 ((n + 47) / 4) ∧ ¬ Passes 47 ((n + 47) / 4) :=
  witnessII (n := 5881) (s := 6) (Q := 13) (R := 19) (q := 13)
    (by unfold MordellClass; decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl rfl) (by norm_num) (nineSums_of_nineB (by decide +kernel))

theorem typeII_e63 :
    ∃ n, MordellClass n ∧ JacobiRule 63 ((n + 63) / 4) ∧ ¬ Passes 63 ((n + 63) / 4) :=
  witnessII (n := 2521) (s := 2) (Q := 17) (R := 19) (q := 17)
    (by unfold MordellClass; decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl rfl) (by norm_num) (nineSums_of_nineB (by decide +kernel))

theorem typeII_e71 :
    ∃ n, MordellClass n ∧ JacobiRule 71 ((n + 71) / 4) ∧ ¬ Passes 71 ((n + 71) / 4) :=
  witnessII (n := 1969) (s := 6) (Q := 5) (R := 17) (q := 17)
    (by unfold MordellClass; decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr rfl) (by norm_num) (nineSums_of_nineB (by decide +kernel))

theorem typeII_e95 :
    ∃ n, MordellClass n ∧ JacobiRule 95 ((n + 95) / 4) ∧ ¬ Passes 95 ((n + 95) / 4) :=
  witnessII (n := 13129) (s := 6) (Q := 19) (R := 29) (q := 29)
    (by unfold MordellClass; decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr rfl) (by norm_num) (nineSums_of_nineB (by decide +kernel))

theorem typeII_e143 :
    ∃ n, MordellClass n ∧ JacobiRule 143 ((n + 143) / 4) ∧ ¬ Passes 143 ((n + 143) / 4) :=
  witnessII (n := 4729) (s := 6) (Q := 7) (R := 29) (q := 29)
    (by unfold MordellClass; decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr rfl) (by norm_num) (nineSums_of_nineB (by decide +kernel))

theorem typeII_e191 :
    ∃ n, MordellClass n ∧ JacobiRule 191 ((n + 191) / 4) ∧ ¬ Passes 191 ((n + 191) / 4) :=
  witnessII (n := 1129) (s := 6) (Q := 5) (R := 11) (q := 11)
    (by unfold MordellClass; decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr rfl) (by norm_num) (nineSums_of_nineB (by decide +kernel))

theorem typeII_e287 :
    ∃ n, MordellClass n ∧ JacobiRule 287 ((n + 287) / 4) ∧ ¬ Passes 287 ((n + 287) / 4) :=
  witnessII (n := 4201) (s := 6) (Q := 11) (R := 17) (q := 11)
    (by unfold MordellClass; decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl rfl) (by norm_num) (nineSums_of_nineB (by decide +kernel))

theorem typeII_e575 :
    ∃ n, MordellClass n ∧ JacobiRule 575 ((n + 575) / 4) ∧ ¬ Passes 575 ((n + 575) / 4) :=
  witnessII (n := 4729) (s := 6) (Q := 13) (R := 17) (q := 17)
    (by unfold MordellClass; decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr rfl) (by norm_num) (nineSums_of_nineB (by decide +kernel))

/-- **Type II.** For every shift `e ≡ 3 (mod 4)` other than `3, 7, 15` there is `n` in Mordell's
classes such that `(n + e)/4` has a prime factor `q` with `J(q | e) = -1` and fails the test. -/
theorem typeII_not_exact (e : ℕ) (he : e % 4 = 3) (h3 : e ≠ 3) (h7 : e ≠ 7) (h15 : e ≠ 15) :
    ∃ n, MordellClass n ∧ JacobiRule e ((n + e) / 4) ∧ ¬ Passes e ((n + e) / 4) := by
  by_cases hexc : e ∈ excII
  · simp [excII] at hexc
    rcases hexc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [typeII_e11, typeII_e23, typeII_e31, typeII_e47, typeII_e63, typeII_e71,
      typeII_e95, typeII_e143, typeII_e191, typeII_e287, typeII_e575]
  · exact typeII_construction e he (by omega) (goodII_of e he h3 h7 h15 hexc)

/-! ## Type I -/

/-- The fixed factor of `(e n + 1)/4` in the Type I construction. -/
def sI (e : ℕ) : ℕ := (if e % 8 = 3 then 1 else 2) * (if e % 3 = 2 then 3 else 1)

/-- The cofactor `210 / sI e`. -/
def mI (e : ℕ) : ℕ := (if e % 8 = 3 then 2 else 1) * (if e % 3 = 2 then 1 else 3) * 35

theorem sI_cases (e : ℕ) : sI e = 1 ∨ sI e = 2 ∨ sI e = 3 ∨ sI e = 6 := by
  unfold sI
  split_ifs <;> norm_num

theorem sI_mul_mI (e : ℕ) : sI e * mI e = 210 := by
  unfold sI mI
  split_ifs <;> norm_num

theorem sI_mod (e : ℕ) : sI (e % 840) = sI e := by
  have h8 : e % 840 % 8 = e % 8 := by omega
  have h3 : e % 840 % 3 = e % 3 := by omega
  simp only [sI, h8, h3]

theorem mI_mod (e : ℕ) : mI (e % 840) = mI e := by
  have h8 : e % 840 % 8 = e % 8 := by omega
  have h3 : e % 840 % 3 = e % 3 := by omega
  simp only [mI, h8, h3]

/-- A class of Mordell's for which `r c + 1` is prime to 5 and to 7. -/
def cI (r : ℕ) : ℕ :=
  ([1, 121, 169, 289, 361, 529].find? fun c => (r * c + 1) % 5 != 0 && (r * c + 1) % 7 != 0).getD 1

theorem tabI_spec : ∀ r < 840, r % 4 = 3 →
    cI r < 840 ∧ MordellClass (cI r) ∧ (r * cI r + 1) % (4 * sI r) = 0 ∧
      Nat.gcd ((r * cI r + 1) / (4 * sI r)) (mI r) = 1 := by
  unfold MordellClass
  decide +kernel

/-- The integers that `16 s` times the sums of a divisor pair `(d₁, d₂)` of `s` take modulo `e`
when `Q ≡ -4` and `16 s R ≡ -1 (mod e)`. -/
def patI (s d1 d2 : ℕ) : List ℤ :=
  [16 * (s : ℤ) * ((d1 : ℤ) + d2), 16 * (s : ℤ) * ((d2 : ℤ) - 4 * d1),
    16 * (s : ℤ) * ((d1 : ℤ) - 4 * d2), -(d1 : ℤ) + 16 * s * d2, 16 * (s : ℤ) * d1 - d2,
    4 * (d1 : ℤ) + 16 * s * d2, 16 * (s : ℤ) * d1 + 4 * d2, -64 * (s : ℤ) * d1 - d2,
    -(d1 : ℤ) - 64 * s * d2]

/-- The absolute values of `patI s` over the divisor pairs of `s`. -/
def LI (s : ℕ) : List ℕ :=
  if s = 1 then [15, 20, 32, 48, 65]
  else if s = 2 then [30, 31, 36, 40, 63, 64, 68, 96, 129, 130, 224, 257]
  else if s = 3 then [45, 47, 48, 52, 60, 96, 143, 144, 148, 192, 193, 195, 528, 577]
  else
    [90, 93, 94, 95, 96, 100, 104, 108, 120, 189, 191, 192, 196, 204,
      286, 287, 288, 292, 296, 384, 385, 386, 387, 390, 480, 575, 580, 672,
      769, 771, 960, 1056, 1153, 1154, 2208, 2305]

theorem patI_mem (s : ℕ) (hs : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 6) (d1 d2 : ℕ)
    (hd : d1 * d2 ∣ s) : ∀ x ∈ patI s d1 d2, x.natAbs ∈ LI s := by
  have hs0 : 0 < s := by omega
  rcases hs with rfl | rfl | rfl | rfl
  · exact memB_spec (pat := patI 1) (by decide +kernel) hs0 d1 d2 hd
  · exact memB_spec (pat := patI 2) (by decide +kernel) hs0 d1 d2 hd
  · exact memB_spec (pat := patI 3) (by decide +kernel) hs0 d1 d2 hd
  · exact memB_spec (pat := patI 6) (by decide +kernel) hs0 d1 d2 hd

theorem LI_bound (s : ℕ) (hs : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 6) :
    ∀ x ∈ LI s, 0 < x ∧ x < 2306 := by
  rcases hs with rfl | rfl | rfl | rfl <;> decide +kernel

/-- `e` divides none of the integers of `patI` over the divisor pairs of `sI e`. -/
def GoodI (e : ℕ) : Prop :=
  ∀ d1 d2 : ℕ, d1 * d2 ∣ sI e → ∀ x ∈ patI (sI e) d1 d2, ¬ e ∣ x.natAbs

/-- The shifts at which the Type I construction meets a divisor. -/
def excI : List ℕ := [11, 23, 31, 47, 63, 95, 143, 191, 287, 575]

def okI (e : ℕ) : Bool :=
  decide (e % 4 = 3 → e ≠ 3 → e ≠ 7 → e ≠ 15 → e ∉ excI → ∀ y ∈ LI (sI e), y % e ≠ 0)

theorem okI_spec (e : ℕ) (h : okI e = true) :
    e % 4 = 3 → e ≠ 3 → e ≠ 7 → e ≠ 15 → e ∉ excI → ∀ y ∈ LI (sI e), y % e ≠ 0 := by
  unfold okI at h
  exact of_decide_eq_true h

theorem okI_below : allBelow okI 2306 = true := by decide +kernel

theorem goodI_of (e : ℕ) (he : e % 4 = 3) (h3 : e ≠ 3) (h7 : e ≠ 7) (h15 : e ≠ 15)
    (hexc : e ∉ excI) : GoodI e := by
  have hs := sI_cases e
  have hL : ∀ y ∈ LI (sI e), ¬ e ∣ y := by
    intro y hy hdvd
    by_cases hlt : e < 2306
    · exact okI_spec e (allBelow_spec okI 2306 okI_below e hlt) he h3 h7 h15 hexc y hy
        (Nat.mod_eq_zero_of_dvd hdvd)
    · obtain ⟨hy0, hy1⟩ := LI_bound _ hs y hy
      have := Nat.le_of_dvd hy0 hdvd
      omega
  intro d1 d2 hd x hx hdx
  exact hL _ (patI_mem _ hs d1 d2 hd x hx) hdx

/-- The Type I construction, for a shift `e ≥ 11` with `GoodI e`. -/
theorem typeI_construction (e : ℕ) (he : e % 4 = 3) (he11 : 11 ≤ e) (hgood : GoodI e) :
    ∃ n, MordellClass n ∧ JacobiRule e ((e * n + 1) / 4) ∧ ¬ Passes e ((e * n + 1) / 4) := by
  obtain ⟨r, hr⟩ : ∃ r, r = e % 840 := ⟨_, rfl⟩
  have hrlt : r < 840 := by omega
  have hr4 : r % 4 = 3 := by omega
  obtain ⟨hclt, hcM, hcdvd, hcgcd⟩ := tabI_spec r hrlt hr4
  have hsr : sI r = sI e := by rw [hr, sI_mod]
  have hmr : mI r = mI e := by rw [hr, mI_mod]
  rw [hsr] at hcdvd hcgcd
  rw [hmr] at hcgcd
  obtain ⟨c, hc⟩ : ∃ c, c = cI r := ⟨_, rfl⟩
  rw [← hc] at hclt hcM hcdvd hcgcd
  obtain ⟨s, hs⟩ : ∃ s, s = sI e := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = mI e := ⟨_, rfl⟩
  rw [← hs] at hcdvd hcgcd
  rw [← hm] at hcgcd
  have hsm : s * m = 210 := by rw [hs, hm]; exact sI_mul_mI e
  have hs4 := sI_cases e
  rw [← hs] at hs4
  have hs0 : 0 < s := by omega
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hm210 : m ≤ 210 := by
    have hdvd : m ∣ 210 := ⟨s, by rw [← hsm, mul_comm]⟩
    exact Nat.le_of_dvd (by norm_num) hdvd
  have hc529 : c ≤ 529 := by
    unfold MordellClass at hcM
    omega
  -- the number `t` with `4 s t = e c + 1`
  obtain ⟨tr, htr⟩ : ∃ tr, r * c + 1 = 4 * s * tr :=
    ⟨(r * c + 1) / (4 * s), (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hcdvd)).symm⟩
  have htr_cop : Nat.Coprime tr m := by
    have h1 : (r * c + 1) / (4 * s) = tr := by
      rw [htr]
      exact Nat.mul_div_cancel_left tr (by omega)
    rw [← h1]
    exact hcgcd
  obtain ⟨t, ht_def⟩ : ∃ t, t = m * (e / 840) * c + tr := ⟨_, rfl⟩
  have he840 : e = 840 * (e / 840) + r := by omega
  have ht : 4 * s * t = e * c + 1 := by
    rw [ht_def]
    have h1 : 4 * s * (m * (e / 840) * c + tr) = 4 * (s * m) * (e / 840) * c + 4 * s * tr := by
      ring
    rw [h1, hsm, ← htr]
    conv_rhs => rw [he840]
    ring
  have ht_e : Nat.Coprime t e := by
    have h1 : Nat.Coprime (e * c + 1) e :=
      (Nat.coprime_mul_left_add_left 1 e c).mpr (Nat.coprime_one_left e)
    rw [← ht] at h1
    exact Nat.Coprime.coprime_mul_left h1
  have ht_m : Nat.Coprime t m := by
    rw [ht_def, show m * (e / 840) * c + tr = tr + m * (e / 840 * c) by ring]
    exact (Nat.coprime_add_mul_left_left tr m (e / 840 * c)).mpr htr_cop
  have htcop : Nat.Coprime t (m * e) := Nat.Coprime.mul_right ht_m ht_e
  -- the prime `Q ≡ -4 (mod e)`
  have hodd : e % 2 = 1 := by omega
  have hc4 : IsCoprime (-4 : ℤ) (e : ℤ) := by
    have h4 : IsCoprime (4 : ℤ) (e : ℤ) := by
      exact_mod_cast Nat.isCoprime_iff_coprime.mpr (coprime_four hodd)
    exact h4.neg_left
  obtain ⟨Q, hQgt, hQp, hQmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq (1000 * e)
    (q := e) (a := -4) (by omega) hc4
  have hQe : (Q : ZMod e) = -4 := by
    have h1 := (ZMod.intCast_eq_intCast_iff _ _ e).mpr hQmod
    push_cast at h1
    exact h1
  have hQcop : Nat.Coprime Q (m * e) := by
    rw [Nat.Prime.coprime_iff_not_dvd hQp]
    intro h
    have h1 := Nat.le_of_dvd (Nat.mul_pos hm0 (by omega)) h
    have h2 : m * e ≤ 210 * e := Nat.mul_le_mul_right e hm210
    omega
  -- the prime `R` with `Q R ≡ t (mod m e)`
  haveI : NeZero (m * e) := ⟨(Nat.mul_pos hm0 (by omega)).ne'⟩
  obtain ⟨R, hRgt, hRp, hRmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (Units.isUnit (ZMod.unitOfCoprime t htcop * (ZMod.unitOfCoprime Q hQcop)⁻¹)) Q
  have hQRt : ((Q * R : ℕ) : ZMod (m * e)) = (t : ZMod (m * e)) := by
    rw [Nat.cast_mul, hRmod, ← ZMod.coe_unitOfCoprime Q hQcop, ← Units.val_mul,
      mul_comm (ZMod.unitOfCoprime t htcop), mul_inv_cancel_left, ZMod.coe_unitOfCoprime]
  have h1 : Q * R ≡ t [MOD m * e] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hQRt
  have h2 : 4 * s * (Q * R) ≡ 4 * s * t [MOD 4 * s * (m * e)] := Nat.ModEq.mul_left' (4 * s) h1
  have h840 : 4 * s * (m * e) = 840 * e := by
    calc 4 * s * (m * e) = 4 * (s * m) * e := by ring
      _ = 840 * e := by rw [hsm] <;> ring
  rw [h840, ht] at h2
  -- the number `n`
  have hle : e * c + 1 ≤ 4 * s * (Q * R) := by
    have h3 : e * c ≤ e * 529 := Nat.mul_le_mul_left e hc529
    have h4 : Q * 2 ≤ Q * R := Nat.mul_le_mul_left Q hRp.two_le
    have h5 : Q * R ≤ 4 * s * (Q * R) := Nat.le_mul_of_pos_left (Q * R) (by omega)
    omega
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hle).mp h2.symm
  have hnum : e * (c + 840 * j) + 1 = 4 * (s * Q * R) := by
    have h5 : 4 * s * (Q * R) = 840 * e * j + (e * c + 1) := by omega
    calc e * (c + 840 * j) + 1 = 840 * e * j + (e * c + 1) := by ring
      _ = 4 * s * (Q * R) := h5.symm
      _ = 4 * (s * Q * R) := by ring
  have hdiv : (e * (c + 840 * j) + 1) / 4 = s * Q * R := by
    rw [hnum]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have hMn : MordellClass (c + 840 * j) := by
    unfold MordellClass at hcM ⊢
    omega
  -- `16 s R ≡ -1 (mod e)`
  have hRe : 16 * (s : ZMod e) * (R : ZMod e) = -1 := by
    have h : ((e * (c + 840 * j) + 1 : ℕ) : ZMod e) = ((4 * (s * Q * R) : ℕ) : ZMod e) := by
      rw [hnum]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at h
    have he0 : (e : ZMod e) = 0 := ZMod.natCast_self e
    linear_combination h - ((c : ZMod e) + 840 * (j : ZMod e)) * he0 +
      4 * (s : ZMod e) * (R : ZMod e) * hQe
  -- the Jacobi rule holds through `Q`
  have hJQ : jacobiSym (Q : ℤ) e = -1 := by
    have hQm : (Q : ℤ) % (e : ℤ) = (-4 : ℤ) % (e : ℤ) := hQmod
    rw [jacobiSym.mod_left' hQm]
    exact jacobi_neg_four he
  -- the test fails
  have hnine : NineSums e s Q R := by
    unfold NineSums
    intro d1 _ d2 _ hd
    have hg := hgood d1 d2 (by rw [← hs]; exact hd)
    rw [← hs] at hg
    have hz : ∀ (y : ℕ) (x : ℤ), x ∈ patI s d1 d2 →
        ((16 * s * y : ℕ) : ZMod e) = (x : ZMod e) → ¬ e ∣ y := by
      intro y x hx hyx hy
      apply hg x hx
      have h0 : ((16 * s * y : ℕ) : ZMod e) = 0 :=
        (ZMod.natCast_eq_zero_iff _ e).mpr (Dvd.dvd.mul_left hy (16 * s))
      rw [h0] at hyx
      exact Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd x e).mp hyx.symm)
    exact ⟨hz (d1 + d2) (16 * (s : ℤ) * ((d1 : ℤ) + d2)) (by simp [patI])
        (by push_cast <;> ring),
      hz (Q * d1 + d2) (16 * (s : ℤ) * ((d2 : ℤ) - 4 * d1)) (by simp [patI])
        (by push_cast <;> linear_combination 16 * (s : ZMod e) * (d1 : ZMod e) * hQe),
      hz (d1 + Q * d2) (16 * (s : ℤ) * ((d1 : ℤ) - 4 * d2)) (by simp [patI])
        (by push_cast <;> linear_combination 16 * (s : ZMod e) * (d2 : ZMod e) * hQe),
      hz (R * d1 + d2) (-(d1 : ℤ) + 16 * s * d2) (by simp [patI])
        (by push_cast <;> linear_combination (d1 : ZMod e) * hRe),
      hz (d1 + R * d2) (16 * (s : ℤ) * d1 - d2) (by simp [patI])
        (by push_cast <;> linear_combination (d2 : ZMod e) * hRe),
      hz (R * (Q * d1) + d2) (4 * (d1 : ℤ) + 16 * s * d2) (by simp [patI])
        (by push_cast <;> linear_combination (Q : ZMod e) * (d1 : ZMod e) * hRe - (d1 : ZMod e) * hQe),
      hz (d1 + R * (Q * d2)) (16 * (s : ℤ) * d1 + 4 * d2) (by simp [patI])
        (by push_cast <;> linear_combination (Q : ZMod e) * (d2 : ZMod e) * hRe - (d2 : ZMod e) * hQe),
      hz (Q * d1 + R * d2) (-64 * (s : ℤ) * d1 - d2) (by simp [patI])
        (by push_cast <;> linear_combination 16 * (s : ZMod e) * (d1 : ZMod e) * hQe + (d2 : ZMod e) * hRe),
      hz (R * d1 + Q * d2) (-(d1 : ℤ) - 64 * s * d2) (by simp [patI])
        (by push_cast <;> linear_combination (d1 : ZMod e) * hRe + 16 * (s : ZMod e) * (d2 : ZMod e) * hQe)⟩
  refine ⟨c + 840 * j, hMn, ⟨Q, hQp, ?_, hJQ⟩, ?_⟩
  · rw [hdiv]
    exact dvd_mul_of_dvd_left (dvd_mul_left Q s) R
  · rw [hdiv]
    exact not_passes_of_nineSums hs0 hQp hRp hnine

/-- An explicit Type I witness. -/
theorem witnessI {e n s Q R q : ℕ} (hn : MordellClass n) (hN : (e * n + 1) / 4 = s * Q * R)
    (hs : 0 < s) (hQ : Q.Prime) (hR : R.Prime) (hq : q = Q ∨ q = R)
    (hJ : jacobiSym (q : ℤ) e = -1) (h : NineSums e s Q R) :
    ∃ n, MordellClass n ∧ JacobiRule e ((e * n + 1) / 4) ∧ ¬ Passes e ((e * n + 1) / 4) := by
  refine ⟨n, hn, ⟨q, ?_, ?_, hJ⟩, ?_⟩
  · rcases hq with rfl | rfl
    · exact hQ
    · exact hR
  · rw [hN]
    rcases hq with rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_left _ _
  · rw [hN]
    exact not_passes_of_nineSums hs hQ hR h

theorem typeI_e11 :
    ∃ n, MordellClass n ∧ JacobiRule 11 ((11 * n + 1) / 4) ∧ ¬ Passes 11 ((11 * n + 1) / 4) :=
  witnessI (n := 1801) (s := 3) (Q := 13) (R := 127) (q := 13)
    (by unfold MordellClass; decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl rfl) (by norm_num) (nineSums_of_nineB (by decide +kernel))

theorem typeI_e23 :
    ∃ n, MordellClass n ∧ JacobiRule 23 ((23 * n + 1) / 4) ∧ ¬ Passes 23 ((23 * n + 1) / 4) :=
  witnessI (n := 8401) (s := 6) (Q := 83) (R := 97) (q := 83)
    (by unfold MordellClass; decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl rfl) (by norm_num) (nineSums_of_nineB (by decide +kernel))

theorem typeI_e31 :
    ∃ n, MordellClass n ∧ JacobiRule 31 ((31 * n + 1) / 4) ∧ ¬ Passes 31 ((31 * n + 1) / 4) :=
  witnessI (n := 1201) (s := 4) (Q := 13) (R := 179) (q := 13)
    (by unfold MordellClass; decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl rfl) (by norm_num) (nineSums_of_nineB (by decide +kernel))

theorem typeI_e47 :
    ∃ n, MordellClass n ∧ JacobiRule 47 ((47 * n + 1) / 4) ∧ ¬ Passes 47 ((47 * n + 1) / 4) :=
  witnessI (n := 1129) (s := 18) (Q := 11) (R := 67) (q := 11)
    (by unfold MordellClass; decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl rfl) (by norm_num) (nineSums_of_nineB (by decide +kernel))

theorem typeI_e63 :
    ∃ n, MordellClass n ∧ JacobiRule 63 ((63 * n + 1) / 4) ∧ ¬ Passes 63 ((63 * n + 1) / 4) :=
  witnessI (n := 1129) (s := 2) (Q := 17) (R := 523) (q := 17)
    (by unfold MordellClass; decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl rfl) (by norm_num) (nineSums_of_nineB (by decide +kernel))

theorem typeI_e95 :
    ∃ n, MordellClass n ∧ JacobiRule 95 ((95 * n + 1) / 4) ∧ ¬ Passes 95 ((95 * n + 1) / 4) :=
  witnessI (n := 1129) (s := 6) (Q := 41) (R := 109) (q := 41)
    (by unfold MordellClass; decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl rfl) (by norm_num) (nineSums_of_nineB (by decide +kernel))

theorem typeI_e143 :
    ∃ n, MordellClass n ∧ JacobiRule 143 ((143 * n + 1) / 4) ∧
      ¬ Passes 143 ((143 * n + 1) / 4) :=
  witnessI (n := 3049) (s := 6) (Q := 37) (R := 491) (q := 37)
    (by unfold MordellClass; decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl rfl) (by norm_num) (nineSums_of_nineB (by decide +kernel))

theorem typeI_e191 :
    ∃ n, MordellClass n ∧ JacobiRule 191 ((191 * n + 1) / 4) ∧
      ¬ Passes 191 ((191 * n + 1) / 4) :=
  witnessI (n := 1801) (s := 6) (Q := 11) (R := 1303) (q := 11)
    (by unfold MordellClass; decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl rfl) (by norm_num) (nineSums_of_nineB (by decide +kernel))

theorem typeI_e287 :
    ∃ n, MordellClass n ∧ JacobiRule 287 ((287 * n + 1) / 4) ∧
      ¬ Passes 287 ((287 * n + 1) / 4) :=
  witnessI (n := 1969) (s := 12) (Q := 61) (R := 193) (q := 61)
    (by unfold MordellClass; decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl rfl) (by norm_num) (nineSums_of_nineB (by decide +kernel))

theorem typeI_e575 :
    ∃ n, MordellClass n ∧ JacobiRule 575 ((575 * n + 1) / 4) ∧
      ¬ Passes 575 ((575 * n + 1) / 4) :=
  witnessI (n := 1129) (s := 6) (Q := 11) (R := 2459) (q := 11)
    (by unfold MordellClass; decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl rfl) (by norm_num) (nineSums_of_nineB (by decide +kernel))

/-- **Type I.** For every shift `e ≡ 3 (mod 4)` other than `3, 7, 15` there is `n` in Mordell's
classes such that `(e n + 1)/4` has a prime factor `q` with `J(q | e) = -1` and fails the test. -/
theorem typeI_not_exact (e : ℕ) (he : e % 4 = 3) (h3 : e ≠ 3) (h7 : e ≠ 7) (h15 : e ≠ 15) :
    ∃ n, MordellClass n ∧ JacobiRule e ((e * n + 1) / 4) ∧ ¬ Passes e ((e * n + 1) / 4) := by
  by_cases hexc : e ∈ excI
  · simp [excI] at hexc
    rcases hexc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [typeI_e11, typeI_e23, typeI_e31, typeI_e47, typeI_e63, typeI_e95, typeI_e143,
      typeI_e191, typeI_e287, typeI_e575]
  · exact typeI_construction e he (by omega) (goodI_of e he h3 h7 h15 hexc)

/-! ## The classification -/

theorem jacobi_natCast_mod (q e : ℕ) :
    jacobiSym (q : ℤ) e = jacobiSym ((q % e : ℕ) : ℤ) e := by
  rw [Int.natCast_mod]
  exact jacobiSym.mod_left _ _

theorem jacobi_three_iff (q : ℕ) : jacobiSym (q : ℤ) 3 = -1 ↔ q % 3 = 2 := by
  rw [jacobi_natCast_mod]
  have h : q % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize q % 3 = a at h ⊢
  interval_cases a <;> norm_num

theorem jacobi_seven_iff (q : ℕ) :
    jacobiSym (q : ℤ) 7 = -1 ↔ (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) := by
  rw [jacobi_natCast_mod]
  have h : q % 7 < 7 := Nat.mod_lt _ (by norm_num)
  generalize q % 7 = a at h ⊢
  interval_cases a <;> norm_num

theorem jacobi_fifteen_iff (q : ℕ) :
    jacobiSym (q : ℤ) 15 = -1 ↔
      (q % 15 = 7 ∨ q % 15 = 11 ∨ q % 15 = 13 ∨ q % 15 = 14) := by
  rw [jacobi_natCast_mod]
  have h : q % 15 < 15 := Nat.mod_lt _ (by norm_num)
  generalize q % 15 = a at h ⊢
  interval_cases a <;> norm_num

/-- **Classification, Type II.** For a shift `e ≡ 3 (mod 4)`, the test on `(n + e)/4` is decided
by the Jacobi rule for every `n` in Mordell's classes exactly when `e` is 3, 7 or 15. -/
theorem typeII_exact_iff (e : ℕ) (he : e % 4 = 3) :
    (∀ n, MordellClass n → (Passes e ((n + e) / 4) ↔ JacobiRule e ((n + e) / 4))) ↔
      (e = 3 ∨ e = 7 ∨ e = 15) := by
  constructor
  · intro h
    by_contra hne
    have h3 : e ≠ 3 := fun h' => hne (Or.inl h')
    have h7 : e ≠ 7 := fun h' => hne (Or.inr (Or.inl h'))
    have h15 : e ≠ 15 := fun h' => hne (Or.inr (Or.inr h'))
    obtain ⟨n, hn, hJ, hP⟩ := typeII_not_exact e he h3 h7 h15
    exact hP ((h n hn).mpr hJ)
  · rintro (rfl | rfl | rfl) n hn
    · rw [typeII_three n hn, JacobiRule]
      exact exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ =>
        (jacobi_three_iff q).symm
    · rw [typeII_seven n hn, JacobiRule]
      exact exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ =>
        (jacobi_seven_iff q).symm
    · rw [typeII_fifteen n hn, JacobiRule]
      exact exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ =>
        (jacobi_fifteen_iff q).symm

/-- **Classification, Type I.** For a shift `e ≡ 3 (mod 4)`, the test on `(e n + 1)/4` is
decided by the Jacobi rule for every `n` in Mordell's classes exactly when `e` is 3, 7 or 15. -/
theorem typeI_exact_iff (e : ℕ) (he : e % 4 = 3) :
    (∀ n, MordellClass n →
        (Passes e ((e * n + 1) / 4) ↔ JacobiRule e ((e * n + 1) / 4))) ↔
      (e = 3 ∨ e = 7 ∨ e = 15) := by
  constructor
  · intro h
    by_contra hne
    have h3 : e ≠ 3 := fun h' => hne (Or.inl h')
    have h7 : e ≠ 7 := fun h' => hne (Or.inr (Or.inl h'))
    have h15 : e ≠ 15 := fun h' => hne (Or.inr (Or.inr h'))
    obtain ⟨n, hn, hJ, hP⟩ := typeI_not_exact e he h3 h7 h15
    exact hP ((h n hn).mpr hJ)
  · rintro (rfl | rfl | rfl) n hn
    · rw [typeI_three n hn, JacobiRule]
      exact exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ =>
        (jacobi_three_iff q).symm
    · rw [typeI_seven n hn, JacobiRule]
      exact exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ =>
        (jacobi_seven_iff q).symm
    · rw [typeI_fifteen n hn, JacobiRule]
      exact exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ =>
        (jacobi_fifteen_iff q).symm

end ErdosStrausExactness

#print axioms ErdosStrausExactness.typeII_not_exact
#print axioms ErdosStrausExactness.typeI_not_exact
#print axioms ErdosStrausExactness.typeII_exact_iff
#print axioms ErdosStrausExactness.typeI_exact_iff

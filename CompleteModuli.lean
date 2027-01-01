module

public import OnlyExactShifts

@[expose] public section

/-!
# Only the moduli 3, 7 and 15 are complete

For positive integers `a, c, d` put `f = 4 a c d - 1`. Every `n` with `f ∣ c n + a`, that is
`n ≡ -a/c (mod f)`, has a solution of `4/n = 1/x + 1/y + 1/z` (`supplied_solution`). These are
the Type II classes in the Bloom–Elsholtz covering form of the Erdős–Straus conjecture
(arXiv:2210.04496, Theorem 1). In the list of solvable congruences of Elsholtz–Tao
(arXiv:1107.1010, Proposition 1.9) they are the classes `n ≡ -4 a² d (mod f)` with
`4 a d ∣ f + 1`.

Fix the modulus `f = 4 m - 1`. A residue `r` is *supplied* by `f` if it lies in one of these
classes for some factorization `m = a c d` (`Supplied`). A supplied residue has Jacobi symbol
`J(r | f) = -1` (`supplied_jacobi`), so the residues with Jacobi symbol `-1` are the only ones
the modulus can supply. The modulus is *complete* if it supplies all of them
(`CompleteModulus`).

The main result, `completeModulus_iff`: the modulus `4 m - 1` is complete exactly when
`m ∈ {1, 2, 4}`, that is for the moduli 3, 7 and 15.

## Proof

A supplied residue `r` satisfies `f ∣ r + 4 t` for some divisor `t` of `m²`
(`supplied_dvd_sq`), so at most `d(m²)` residues below `f` are supplied, where `d` counts
divisors. At least `φ(f)/2` residues below `f` have Jacobi symbol `-1`
(`totient_le_two_mul_eligibleCount`). The explicit bounds `16 d(m²)³ ≤ 405 m²`
(`card_divisors_sq_bound`) and `64 f⁵ ≤ 243 φ(f)⁶` for odd `f` (`totient_bound`) give
`2 d(m²) < φ(4 m - 1)` for `m ≥ 154` (`two_mul_card_lt_totient`). For `m < 154`,
`m ∉ {1, 2, 4}`, a table gives `k` coprime to `f` such that the residue `-k²` is not supplied
(`table_ok`); its Jacobi symbol is `-1` (`jacobi_neg_sq`).

## Earlier work

The notion of a complete modulus and the completeness of 3, 7 and 15 are in the file
`Z57_BFII.md` (Proposition 3.1) of the public repository `pasky/erdos-straus`. That file also
shows that only finitely many moduli are complete, by `d₃(m) = m^{o(1)}` against
`φ(f) = f^{1 - o(1)}`, and reports a computation that finds no other complete modulus below
4000. A. Husain's note `notes/nonsq-b.md` (Brief 68, 13 December 2026, repository
`Adeel-19U/erdos-straus-lean`, branch `research-notes`) also observes that these classes are
exactly the non-residue classes at the moduli 3, 7 and 15 and are not at 11 and 31. The present
file proves that there is no other complete modulus at all.
-/

set_option maxHeartbeats 4000000

namespace ErdosStrausExactness

/-! ## Definitions -/

/-- The residue `r` is supplied by the modulus `4 m - 1`: some factorization `m = a c d` has
`4 m - 1 ∣ c r + a`, that is `r ≡ -a/c (mod 4 a c d - 1)`. -/
def Supplied (m r : ℕ) : Prop :=
  ∃ a c d : ℕ, a * c * d = m ∧ (4 * m - 1) ∣ c * r + a

/-- The modulus `4 m - 1` is complete: it supplies every residue with Jacobi symbol `-1`. -/
def CompleteModulus (m : ℕ) : Prop :=
  ∀ r : ℕ, jacobiSym (r : ℤ) (4 * m - 1) = -1 → Supplied m r

/-- The number of residues below `f` with Jacobi symbol `-1`. -/
def eligibleCount (f : ℕ) : ℕ :=
  ((Finset.range f).filter (fun r : ℕ => jacobiSym (r : ℤ) f = -1)).card

/-! ## Supplied residues -/

theorem pos_of_factor {a c d m : ℕ} (hm : 0 < m) (h : a * c * d = m) :
    0 < a ∧ 0 < c ∧ 0 < d := by
  refine ⟨Nat.pos_of_ne_zero ?_, Nat.pos_of_ne_zero ?_, Nat.pos_of_ne_zero ?_⟩
  · rintro rfl
    have h0 : m = 0 := by rw [← h]; ring
    omega
  · rintro rfl
    have h0 : m = 0 := by rw [← h]; ring
    omega
  · rintro rfl
    have h0 : m = 0 := by rw [← h]; ring
    omega

/-- The chain form of a supplied residue: `4 m - 1 ∣ r + 4 a (a d)`, where `a ∣ a d ∣ m`. -/
theorem supplied_chain {m r a c d : ℕ} (hm : 0 < m) (hacd : a * c * d = m)
    (hdvd : (4 * m - 1) ∣ c * r + a) : (4 * m - 1) ∣ r + 4 * (a * (a * d)) := by
  have h1 : (4 * m - 1) ∣ 4 * a * d * (c * r + a) := dvd_mul_of_dvd_right hdvd _
  have h4 : 4 * m - 1 + 1 = 4 * m := by omega
  have h2 : 4 * a * d * (c * r + a) = (4 * m - 1) * r + (r + 4 * (a * (a * d))) := by
    calc 4 * a * d * (c * r + a) = 4 * (a * c * d) * r + 4 * (a * (a * d)) := by ring
      _ = 4 * m * r + 4 * (a * (a * d)) := by rw [hacd]
      _ = (4 * m - 1 + 1) * r + 4 * (a * (a * d)) := by rw [h4]
      _ = (4 * m - 1) * r + (r + 4 * (a * (a * d))) := by ring
  rw [h2] at h1
  exact (Nat.dvd_add_right (dvd_mul_right (4 * m - 1) r)).mp h1

/-- A supplied residue `r` has `4 m - 1 ∣ r + 4 t` for a divisor `t` of `m²`. -/
theorem supplied_dvd_sq {m r : ℕ} (hm : 0 < m) (h : Supplied m r) :
    ∃ t : ℕ, t ∣ m ^ 2 ∧ (4 * m - 1) ∣ r + 4 * t := by
  obtain ⟨a, c, d, hacd, hdvd⟩ := h
  refine ⟨a * (a * d), ⟨c * (c * d), ?_⟩, supplied_chain hm hacd hdvd⟩
  rw [← hacd]
  ring

/-- Every positive `n` in a supplied class has a solution of `4/n = 1/x + 1/y + 1/z`. -/
theorem supplied_solution {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Supplied m n) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (x * y + y * z + z * x) := by
  obtain ⟨a, c, d, hacd, b, hb⟩ := h
  obtain ⟨ha, hc, hd⟩ := pos_of_factor hm hacd
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0
      omega
    · exact h0
  have e4 : 4 * m - 1 + 1 = 4 * m := by omega
  have h4 : (4 * m - 1) * b + b = 4 * m * b := by
    calc (4 * m - 1) * b + b = (4 * m - 1 + 1) * b := by ring
      _ = 4 * m * b := by rw [e4]
  have key : 4 * (a * c * d) * b = c * n + a + b := by
    rw [hacd]
    omega
  refine ⟨a * b * d, a * c * d * n, b * c * d * n, Nat.mul_pos (Nat.mul_pos ha hb0) hd,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hc) hd) hn,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb0 hc) hd) hn, ?_⟩
  have e1 : 4 * (a * b * d) * (a * c * d * n) * (b * c * d * n) =
      4 * (a * c * d) * b * (a * b * c * d ^ 2 * n ^ 2) := by ring
  have e2 : (c * n + a + b) * (a * b * c * d ^ 2 * n ^ 2) =
      n * (a * b * d * (a * c * d * n) + a * c * d * n * (b * c * d * n) +
        b * c * d * n * (a * b * d)) := by ring
  rw [e1, key, e2]

/-! ## Supplied residues have Jacobi symbol `-1` -/

/-- A prime factor of `m` has Jacobi symbol `1` modulo `4 m - 1` (quadratic reciprocity). -/
theorem jacobi_prime_dvd {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hpm : p ∣ m) :
    jacobiSym (p : ℤ) (4 * m - 1) = 1 := by
  have hodd : Odd (4 * m - 1) := Nat.odd_iff.mpr (by omega)
  have hf4 : (4 * m - 1) % 4 = 3 := by omega
  rcases hp.eq_two_or_odd with h2 | hpo
  · subst h2
    have hf8 : (4 * m - 1) % 8 = 7 := by omega
    have hf2 : (4 * m - 1) % 2 ≠ 0 := by omega
    have h : jacobiSym (2 : ℤ) (4 * m - 1) = 1 := by
      rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight, if_neg hf2, if_pos (Or.inr hf8)]
    exact_mod_cast h
  · have hpodd : Odd p := Nat.odd_iff.mpr hpo
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    obtain ⟨q, hq⟩ := hpm
    have hcast : ((4 * m - 1 : ℕ) : ℤ) = 4 * (m : ℤ) - 1 := by omega
    have hqZ : (m : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
    have hmod : ((4 * m - 1 : ℕ) : ℤ) ≡ -1 [ZMOD (p : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-(4 * (q : ℤ)), ?_⟩
      rw [hcast, hqZ]
      ring
    have hJ : jacobiSym ((4 * m - 1 : ℕ) : ℤ) p = jacobiSym (-1) p :=
      jacobiSym.mod_left' hmod.eq
    rcases hp4 with h1 | h3
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hodd, hJ, jacobiSym.at_neg_one hpodd,
        ZMod.χ₄_nat_one_mod_four h1]
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 hf4, hJ,
        jacobiSym.at_neg_one hpodd, ZMod.χ₄_nat_three_mod_four h3] <;> norm_num

/-- Every divisor of `m` has Jacobi symbol `1` modulo `4 m - 1`. -/
theorem jacobi_dvd {m : ℕ} (hm : 0 < m) :
    ∀ x : ℕ, x ∣ m → jacobiSym (x : ℤ) (4 * m - 1) = 1 := by
  intro x
  induction x using Nat.recOnMul with
  | zero =>
    intro h
    have h0 : m = 0 := Nat.eq_zero_of_zero_dvd h
    omega
  | one =>
    intro _
    rw [Nat.cast_one]
    exact jacobiSym.one_left _
  | prime p hp =>
    intro h
    exact jacobi_prime_dvd hm hp h
  | mul a b iha ihb =>
    intro h
    rw [Nat.cast_mul, jacobiSym.mul_left, iha (dvd_trans (dvd_mul_right a b) h),
      ihb (dvd_trans (dvd_mul_left b a) h)] <;> norm_num

/-- A supplied residue has Jacobi symbol `-1`. -/
theorem supplied_jacobi {m r : ℕ} (hm : 0 < m) (h : Supplied m r) :
    jacobiSym (r : ℤ) (4 * m - 1) = -1 := by
  obtain ⟨a, c, d, hacd, t, ht⟩ := h
  have hodd : Odd (4 * m - 1) := Nat.odd_iff.mpr (by omega)
  have hf : (4 * m - 1) % 4 = 3 := by omega
  have ha : jacobiSym (a : ℤ) (4 * m - 1) = 1 :=
    jacobi_dvd hm a ⟨c * d, by rw [← hacd]; ring⟩
  have hc : jacobiSym (c : ℤ) (4 * m - 1) = 1 :=
    jacobi_dvd hm c ⟨a * d, by rw [← hacd]; ring⟩
  have htZ : (c : ℤ) * (r : ℤ) + (a : ℤ) = ((4 * m - 1 : ℕ) : ℤ) * (t : ℤ) := by
    exact_mod_cast ht
  have hmod : (c : ℤ) * (r : ℤ) ≡ -(a : ℤ) [ZMOD ((4 * m - 1 : ℕ) : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-(t : ℤ), by linear_combination (-1 : ℤ) * htZ⟩
  have h1 : jacobiSym ((c : ℤ) * (r : ℤ)) (4 * m - 1) = jacobiSym (-(a : ℤ)) (4 * m - 1) :=
    jacobiSym.mod_left' hmod.eq
  rw [jacobiSym.mul_left, hc, jacobiSym.neg _ hodd, ha, ZMod.χ₄_nat_three_mod_four hf] at h1
  linarith

/-! ## Counting -/

theorem eq_of_dvd_add {f r₁ r₂ x : ℕ} (h₁ : r₁ < f) (h₂ : r₂ < f) (d₁ : f ∣ r₁ + x)
    (d₂ : f ∣ r₂ + x) : r₁ = r₂ := by
  rcases Nat.le_total r₁ r₂ with hle | hle
  · have e : r₂ + x = r₁ + x + (r₂ - r₁) := by omega
    rw [e] at d₂
    have hd : f ∣ r₂ - r₁ := (Nat.dvd_add_right d₁).mp d₂
    have h0 : r₂ - r₁ = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · have e : r₁ + x = r₂ + x + (r₁ - r₂) := by omega
    rw [e] at d₁
    have hd : f ∣ r₁ - r₂ := (Nat.dvd_add_right d₂).mp d₁
    have h0 : r₁ - r₂ = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega

/-- For `f ≡ 3 (mod 4)`, at least half of the residues coprime to `f` have Jacobi symbol `-1`:
negation maps the others into them. -/
theorem totient_le_two_mul_eligibleCount {f : ℕ} (hf : f % 4 = 3) :
    Nat.totient f ≤ 2 * eligibleCount f := by
  have hodd : Odd f := Nat.odd_iff.mpr (by omega)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.range f).filter (fun a : ℕ => f.Coprime a))
    (fun a : ℕ => jacobiSym (a : ℤ) f = -1)
  have htot : Nat.totient f = ((Finset.range f).filter (fun a : ℕ => f.Coprime a)).card :=
    Nat.totient_eq_card_coprime f
  unfold eligibleCount
  rw [htot, ← hsplit, Nat.two_mul]
  apply Nat.add_le_add
  · apply Finset.card_le_card
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha'.1).1, ha'.2⟩
  · apply Finset.card_le_card_of_injOn (fun a => f - a)
    · intro a ha
      have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      have ha'' := Finset.mem_filter.mp ha'.1
      have hlt : a < f := Finset.mem_range.mp ha''.1
      have hcop : f.Coprime a := ha''.2
      have hne : ¬ jacobiSym (a : ℤ) f = -1 := ha'.2
      have ha0 : 0 < a := by
        rcases Nat.eq_zero_or_pos a with h0 | h0
        · subst h0
          have h1 : f = 1 := (Nat.coprime_zero_right f).mp hcop
          omega
        · exact h0
      have hg : Int.gcd (a : ℤ) (f : ℤ) = 1 := by
        rw [Int.gcd_natCast_natCast, Nat.gcd_comm]
        exact hcop
      have hone : jacobiSym (a : ℤ) f = 1 := by
        rcases jacobiSym.eq_one_or_neg_one hg with h | h
        · exact h
        · exact absurd h hne
      have hmod : ((f - a : ℕ) : ℤ) ≡ -(a : ℤ) [ZMOD (f : ℤ)] := by
        rw [Nat.cast_sub (Nat.le_of_lt hlt)]
        exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
      have hJ : jacobiSym ((f - a : ℕ) : ℤ) f = -1 := by
        rw [jacobiSym.mod_left' hmod.eq, jacobiSym.neg _ hodd, hone,
          ZMod.χ₄_nat_three_mod_four hf] <;> norm_num
      have hlt' : f - a < f := by omega
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt', hJ⟩)
    · intro a₁ h₁ a₂ h₂ he
      have l₁ : a₁ < f := Finset.mem_range.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1).1
      have l₂ : a₂ < f := Finset.mem_range.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1).1
      have he' : f - a₁ = f - a₂ := he
      omega

/-- If the modulus `4 m - 1` is complete, the residues with Jacobi symbol `-1` inject into the
divisors of `m²`. -/
theorem eligibleCount_le_card_divisors {m : ℕ} (hm : 0 < m) (hc : CompleteModulus m) :
    eligibleCount (4 * m - 1) ≤ (Nat.divisors (m ^ 2)).card := by
  unfold eligibleCount
  have key : ∀ r ∈ (Finset.range (4 * m - 1)).filter
      (fun r : ℕ => jacobiSym (r : ℤ) (4 * m - 1) = -1),
      ∃ t, t ∣ m ^ 2 ∧ (4 * m - 1) ∣ r + 4 * t := by
    intro r hr
    exact supplied_dvd_sq hm (hc r (Finset.mem_filter.mp hr).2)
  choose! g hg using key
  apply Finset.card_le_card_of_injOn g
  · intro r hr
    exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr
      ⟨(hg r (Finset.mem_coe.mp hr)).1, pow_ne_zero 2 (by omega)⟩)
  · intro r₁ h₁ r₂ h₂ he
    have m₁ := Finset.mem_coe.mp h₁
    have m₂ := Finset.mem_coe.mp h₂
    have l₁ : r₁ < 4 * m - 1 := Finset.mem_range.mp (Finset.mem_filter.mp m₁).1
    have l₂ : r₂ < 4 * m - 1 := Finset.mem_range.mp (Finset.mem_filter.mp m₂).1
    have d₁ := (hg r₁ m₁).2
    have d₂ := (hg r₂ m₂).2
    rw [he] at d₁
    exact eq_of_dvd_add l₁ l₂ d₁ d₂

/-! ## The bound `16 d(m²)³ ≤ 405 m²` -/

theorem sq_pow_eq (x a : ℕ) : (x ^ a) ^ 2 = (x ^ 2) ^ a := by
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

theorem card_divisors_sq_mul {a b : ℕ} (h : Nat.Coprime a b) :
    (Nat.divisors ((a * b) ^ 2)).card =
      (Nat.divisors (a ^ 2)).card * (Nat.divisors (b ^ 2)).card := by
  rw [mul_pow]
  exact Nat.Coprime.card_divisors_mul (Nat.Coprime.pow 2 2 h)

theorem card_divisors_prime_pow_sq {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (Nat.divisors ((p ^ k) ^ 2)).card = 2 * k + 1 := by
  have h : (p ^ k) ^ 2 = p ^ (2 * k) := by rw [← pow_mul, Nat.mul_comm]
  rw [h, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem cube_add_two_le_eight {j : ℕ} (hj : 2 ≤ j) : (j + 2) ^ 3 ≤ 8 * j ^ 3 := by
  calc (j + 2) ^ 3 ≤ (2 * j) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = 8 * j ^ 3 := by ring

theorem cube_add_two_le_four {j : ℕ} (hj : 5 ≤ j) : 125 * (j + 2) ^ 3 ≤ 343 * j ^ 3 := by
  calc 125 * (j + 2) ^ 3 = (5 * (j + 2)) ^ 3 := by ring
    _ ≤ (7 * j) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = 343 * j ^ 3 := by ring

theorem cube_le_pow49 (k : ℕ) : (2 * k + 1) ^ 3 ≤ 49 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      norm_num
    · have e : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by ring
      have hs := cube_add_two_le_eight (j := 2 * k + 1) (by omega)
      have key : ∀ A B C : ℕ, A ≤ 8 * B → B ≤ C → A ≤ C * 49 := by
        intro A B C h1 h2
        omega
      rw [e, pow_succ (49 : ℕ) k]
      exact key _ _ _ hs ih

theorem two_pow_bound (k : ℕ) : 16 * (2 * k + 1) ^ 3 ≤ 125 * 4 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k <;> norm_num
    · have e : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by ring
      have hs := cube_add_two_le_four (j := 2 * k + 1) (by omega)
      have key : ∀ A B C : ℕ, 125 * A ≤ 343 * B → 16 * B ≤ 125 * C →
          16 * A ≤ 125 * (C * 4) := by
        intro A B C h1 h2
        omega
      rw [e, pow_succ (4 : ℕ) k]
      exact key _ _ _ hs ih

theorem three_pow_bound (k : ℕ) : (2 * k + 1) ^ 3 ≤ 3 * 9 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      norm_num
    · have e : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by ring
      have hs := cube_add_two_le_eight (j := 2 * k + 1) (by omega)
      have key : ∀ A B C : ℕ, A ≤ 8 * B → B ≤ 3 * C → A ≤ 3 * (C * 9) := by
        intro A B C h1 h2
        omega
      rw [e, pow_succ (9 : ℕ) k]
      exact key _ _ _ hs ih

theorem five_pow_bound (k : ℕ) : 25 * (2 * k + 1) ^ 3 ≤ 27 * 25 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      norm_num
    · have e : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by ring
      have hs := cube_add_two_le_eight (j := 2 * k + 1) (by omega)
      have key : ∀ A B C : ℕ, A ≤ 8 * B → 25 * B ≤ 27 * C → 25 * A ≤ 27 * (C * 25) := by
        intro A B C h1 h2
        omega
      rw [e, pow_succ (25 : ℕ) k]
      exact key _ _ _ hs ih

/-- For `r` prime to 30, `d(r²)³ ≤ r²`. -/
theorem card_divisors_sq_le_of_not_dvd :
    ∀ r : ℕ, ¬ 2 ∣ r → ¬ 3 ∣ r → ¬ 5 ∣ r → (Nat.divisors (r ^ 2)).card ^ 3 ≤ r ^ 2 := by
  intro r
  induction r using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro h2 h3 h5
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact h2 (dvd_pow_self 2 hk.ne')
    have hp3 : p ≠ 3 := by
      rintro rfl
      exact h3 (dvd_pow_self 3 hk.ne')
    have hp5 : p ≠ 5 := by
      rintro rfl
      exact h5 (dvd_pow_self 5 hk.ne')
    have hp4 : p ≠ 4 := by
      rintro rfl
      exact absurd hp (by norm_num)
    have hp6 : p ≠ 6 := by
      rintro rfl
      exact absurd hp (by norm_num)
    have hp7 : 7 ≤ p := by
      have := hp.two_le
      omega
    rw [card_divisors_prime_pow_sq hp k]
    calc (2 * k + 1) ^ 3 ≤ 49 ^ k := cube_le_pow49 k
      _ = (7 ^ 2) ^ k := by norm_num
      _ ≤ (p ^ 2) ^ k := Nat.pow_le_pow_left (Nat.pow_le_pow_left hp7 2) k
      _ = (p ^ k) ^ 2 := (sq_pow_eq p k).symm
  | zero =>
    intro h2 _ _
    exact absurd (dvd_zero 2) h2
  | one =>
    intro _ _ _
    simp
  | coprime a b ha hb hab iha ihb =>
    intro h2 h3 h5
    rw [card_divisors_sq_mul hab, mul_pow, mul_pow]
    exact Nat.mul_le_mul
      (iha (fun h => h2 (dvd_mul_of_dvd_left h b)) (fun h => h3 (dvd_mul_of_dvd_left h b))
        (fun h => h5 (dvd_mul_of_dvd_left h b)))
      (ihb (fun h => h2 (dvd_mul_of_dvd_right h a)) (fun h => h3 (dvd_mul_of_dvd_right h a))
        (fun h => h5 (dvd_mul_of_dvd_right h a)))

/-- `16 d(m²)³ ≤ 405 m²`, with equality at `m = 60`. -/
theorem card_divisors_sq_bound {m : ℕ} (hm : 0 < m) :
    16 * (Nat.divisors (m ^ 2)).card ^ 3 ≤ 405 * m ^ 2 := by
  obtain ⟨a, m₁, h2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 2 (by norm_num)
  have hm₁ : m₁ ≠ 0 := by
    rintro rfl
    simp at hm
  obtain ⟨b, m₂, h3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm₁ 3 (by norm_num)
  have hm₂ : m₂ ≠ 0 := by
    rintro rfl
    simp at hm₁
  obtain ⟨c, r, h5, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm₂ 5 (by norm_num)
  have h2r : ¬ 2 ∣ r := fun h => h2 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _)
  have h3r : ¬ 3 ∣ r := fun h => h3 (dvd_mul_of_dvd_right h _)
  have hr := card_divisors_sq_le_of_not_dvd r h2r h3r h5
  have c2 : Nat.Coprime (2 ^ a) (3 ^ b * (5 ^ c * r)) :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2)
  have c3 : Nat.Coprime (3 ^ b) (5 ^ c * r) :=
    Nat.Coprime.pow_left b ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3)
  have c5 : Nat.Coprime (5 ^ c) r :=
    Nat.Coprime.pow_left c ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5)
  have b2 := two_pow_bound a
  have b3 := three_pow_bound b
  have b5 := five_pow_bound c
  have e2 : (2 ^ a) ^ 2 = 4 ^ a := by
    rw [sq_pow_eq] <;> norm_num
  have e3 : (3 ^ b) ^ 2 = 9 ^ b := by
    rw [sq_pow_eq] <;> norm_num
  have e5 : (5 ^ c) ^ 2 = 25 ^ c := by
    rw [sq_pow_eq] <;> norm_num
  have eR : (2 ^ a * (3 ^ b * (5 ^ c * r))) ^ 2 = 4 ^ a * (9 ^ b * (25 ^ c * r ^ 2)) := by
    rw [mul_pow, mul_pow, mul_pow, e2, e3, e5]
  rw [card_divisors_sq_mul c2, card_divisors_sq_mul c3, card_divisors_sq_mul c5,
    card_divisors_prime_pow_sq Nat.prime_two a, card_divisors_prime_pow_sq Nat.prime_three b,
    card_divisors_prime_pow_sq Nat.prime_five c, eR]
  generalize (Nat.divisors (r ^ 2)).card = D at hr ⊢
  have eL : ((2 * a + 1) * ((2 * b + 1) * ((2 * c + 1) * D))) ^ 3 =
      (2 * a + 1) ^ 3 * ((2 * b + 1) ^ 3 * ((2 * c + 1) ^ 3 * D ^ 3)) := by ring
  rw [eL]
  have key : ∀ A₂ A₃ A₅ R P₂ P₃ P₅ Q : ℕ, 16 * A₂ ≤ 125 * P₂ → A₃ ≤ 3 * P₃ →
      25 * A₅ ≤ 27 * P₅ → R ≤ Q →
      16 * (A₂ * (A₃ * (A₅ * R))) ≤ 405 * (P₂ * (P₃ * (P₅ * Q))) := by
    intro A₂ A₃ A₅ R P₂ P₃ P₅ Q k2 k3 k5 kr
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul k2 k3) k5) kr
    have f1 : 16 * A₂ * A₃ * (25 * A₅) * R = 25 * (16 * (A₂ * (A₃ * (A₅ * R)))) := by ring
    have f2 : 125 * P₂ * (3 * P₃) * (27 * P₅) * Q =
        25 * (405 * (P₂ * (P₃ * (P₅ * Q)))) := by ring
    rw [f1, f2] at h
    exact Nat.le_of_mul_le_mul_left h (by norm_num)
  exact key _ _ _ _ _ _ _ _ b2 b3 b5 hr

/-! ## The bound `64 f⁵ ≤ 243 φ(f)⁶` for odd `f` -/

theorem pow_five_le_pred_pow_six {p : ℕ} (hp : 5 ≤ p) : p ^ 5 ≤ (p - 1) ^ 6 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hq : 4 ≤ q := by omega
  have e0 : q + 1 - 1 = q := by omega
  rw [e0]
  have h1 : (4 * (q + 1)) ^ 5 ≤ (5 * q) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have e1 : (4 * (q + 1)) ^ 5 = 1024 * (q + 1) ^ 5 := by ring
  have e2 : (5 * q) ^ 5 = 3125 * q ^ 5 := by ring
  have h2 : 4 * q ^ 5 ≤ q * q ^ 5 := Nat.mul_le_mul hq (Nat.le_refl _)
  have e3 : q * q ^ 5 = q ^ 6 := by ring
  rw [e1, e2] at h1
  rw [e3] at h2
  have key : ∀ X Y Z : ℕ, 1024 * X ≤ 3125 * Y → 4 * Y ≤ Z → X ≤ Z := by
    intro X Y Z k1 k2
    omega
  exact key _ _ _ h1 h2

/-- For `r` prime to 6, `r⁵ ≤ φ(r)⁶`. -/
theorem totient_bound_of_not_dvd :
    ∀ r : ℕ, ¬ 2 ∣ r → ¬ 3 ∣ r → r ^ 5 ≤ Nat.totient r ^ 6 := by
  intro r
  induction r using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro h2 h3
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact h2 (dvd_pow_self 2 hk.ne')
    have hp3 : p ≠ 3 := by
      rintro rfl
      exact h3 (dvd_pow_self 3 hk.ne')
    have hp4 : p ≠ 4 := by
      rintro rfl
      exact absurd hp (by norm_num)
    have hp5 : 5 ≤ p := by
      have := hp.two_le
      omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ hp j]
    have h1 := pow_five_le_pred_pow_six hp5
    have hx : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
    have h56 : (p ^ j) ^ 5 ≤ (p ^ j) ^ 6 := by
      calc (p ^ j) ^ 5 = 1 * (p ^ j) ^ 5 := (Nat.one_mul _).symm
        _ ≤ p ^ j * (p ^ j) ^ 5 := Nat.mul_le_mul hx (Nat.le_refl _)
        _ = (p ^ j) ^ 6 := by ring
    calc (p ^ (j + 1)) ^ 5 = (p ^ j) ^ 5 * p ^ 5 := by ring
      _ ≤ (p ^ j) ^ 6 * (p - 1) ^ 6 := Nat.mul_le_mul h56 h1
      _ = (p ^ j * (p - 1)) ^ 6 := by ring
  | zero =>
    intro h2 _
    exact absurd (dvd_zero 2) h2
  | one =>
    intro _ _
    simp [Nat.totient_one]
  | coprime a b ha hb hab iha ihb =>
    intro h2 h3
    rw [Nat.totient_mul hab, mul_pow, mul_pow]
    exact Nat.mul_le_mul
      (iha (fun h => h2 (dvd_mul_of_dvd_left h b)) (fun h => h3 (dvd_mul_of_dvd_left h b)))
      (ihb (fun h => h2 (dvd_mul_of_dvd_right h a)) (fun h => h3 (dvd_mul_of_dvd_right h a)))

theorem totient_three_pow_bound (b : ℕ) :
    64 * (3 ^ b) ^ 5 ≤ 243 * Nat.totient (3 ^ b) ^ 6 := by
  rcases Nat.eq_zero_or_pos b with h0 | h0
  · subst h0
    norm_num [Nat.totient_one]
  · obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ Nat.prime_three j]
    have e : (3 : ℕ) - 1 = 2 := by norm_num
    rw [e]
    have hx : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by norm_num)
    have h56 : (3 ^ j) ^ 5 ≤ (3 ^ j) ^ 6 := by
      calc (3 ^ j) ^ 5 = 1 * (3 ^ j) ^ 5 := (Nat.one_mul _).symm
        _ ≤ 3 ^ j * (3 ^ j) ^ 5 := Nat.mul_le_mul hx (Nat.le_refl _)
        _ = (3 ^ j) ^ 6 := by ring
    calc 64 * (3 ^ (j + 1)) ^ 5 = 15552 * (3 ^ j) ^ 5 := by ring
      _ ≤ 15552 * (3 ^ j) ^ 6 := Nat.mul_le_mul_left _ h56
      _ = 243 * (3 ^ j * 2) ^ 6 := by ring

/-- `64 f⁵ ≤ 243 φ(f)⁶` for odd `f`, with equality at `f = 3`. -/
theorem totient_bound {f : ℕ} (hf : f % 2 = 1) : 64 * f ^ 5 ≤ 243 * Nat.totient f ^ 6 := by
  have hf0 : f ≠ 0 := by omega
  obtain ⟨b, r, h3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hf0 3 (by norm_num)
  have h2 : ¬ 2 ∣ r := by
    intro h
    have h' : 2 ∣ 3 ^ b * r := dvd_mul_of_dvd_right h _
    omega
  have hc : Nat.Coprime (3 ^ b) r :=
    Nat.Coprime.pow_left b ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3)
  have h1 := totient_three_pow_bound b
  have hr := totient_bound_of_not_dvd r h2 h3
  rw [Nat.totient_mul hc, mul_pow, mul_pow]
  have key : ∀ A B C D : ℕ, 64 * A ≤ 243 * C → B ≤ D → 64 * (A * B) ≤ 243 * (C * D) := by
    intro A B C D k1 k2
    calc 64 * (A * B) = 64 * A * B := by ring
      _ ≤ 243 * C * D := Nat.mul_le_mul k1 k2
      _ = 243 * (C * D) := by ring
  exact key _ _ _ _ h1 hr

/-! ## Large `m` -/

theorem large_ineq {m f : ℕ} (hm : 154 ≤ m) (hf : f + 1 = 4 * m) :
    39858075 * m ^ 4 < 256 * f ^ 5 := by
  have h1 : 615 * m ≤ 154 * f := by omega
  have h2 : 615 ≤ f := by omega
  have h3 : (615 * m) ^ 4 ≤ (154 * f) ^ 4 := Nat.pow_le_pow_left h1 4
  have e1 : (615 * m) ^ 4 = 143054150625 * m ^ 4 := by ring
  have e2 : (154 * f) ^ 4 = 562448656 * f ^ 4 := by ring
  have h4 : 615 * f ^ 4 ≤ f * f ^ 4 := Nat.mul_le_mul h2 (Nat.le_refl _)
  have e3 : f * f ^ 4 = f ^ 5 := by ring
  have hpos : 0 < m ^ 4 := pow_pos (by omega) 4
  rw [e1, e2] at h3
  rw [e3] at h4
  have key : ∀ X Y Z : ℕ, 143054150625 * X ≤ 562448656 * Y → 615 * Y ≤ Z → 0 < X →
      39858075 * X < 256 * Z := by
    intro X Y Z k1 k2 k3
    omega
  exact key _ _ _ h3 h4 hpos

/-- For `m ≥ 154` there are fewer than `φ(4 m - 1)/2` divisors of `m²`. -/
theorem two_mul_card_lt_totient {m : ℕ} (hm : 154 ≤ m) :
    2 * (Nat.divisors (m ^ 2)).card < Nat.totient (4 * m - 1) := by
  by_contra hcon
  have hle : Nat.totient (4 * m - 1) ≤ 2 * (Nat.divisors (m ^ 2)).card := not_lt.mp hcon
  have hD := card_divisors_sq_bound (m := m) (by omega)
  have hφ := totient_bound (f := 4 * m - 1) (by omega)
  have hL := large_ineq (m := m) (f := 4 * m - 1) hm (by omega)
  generalize Nat.totient (4 * m - 1) = P at hle hφ
  generalize (Nat.divisors (m ^ 2)).card = D at hle hD
  have h1 : P ^ 6 ≤ (2 * D) ^ 6 := Nat.pow_le_pow_left hle 6
  have h2 : (16 * D ^ 3) ^ 2 ≤ (405 * m ^ 2) ^ 2 := Nat.pow_le_pow_left hD 2
  have e1 : (2 * D) ^ 6 = 64 * D ^ 6 := by ring
  have e2 : (16 * D ^ 3) ^ 2 = 256 * D ^ 6 := by ring
  have e3 : (405 * m ^ 2) ^ 2 = 164025 * m ^ 4 := by ring
  rw [e1] at h1
  rw [e2, e3] at h2
  have key : ∀ F5 P6 D6 M4 : ℕ, 64 * F5 ≤ 243 * P6 → P6 ≤ 64 * D6 →
      256 * D6 ≤ 164025 * M4 → 39858075 * M4 < 256 * F5 → False := by
    intro F5 P6 D6 M4 k1 k2 k3 k4
    omega
  exact key _ _ _ _ hφ h1 h2 hL

theorem not_complete_of_large {m : ℕ} (hm : 154 ≤ m) : ¬ CompleteModulus m := by
  intro hc
  have h1 := totient_le_two_mul_eligibleCount (f := 4 * m - 1) (by omega)
  have h2 := eligibleCount_le_card_divisors (m := m) (by omega) hc
  have h3 := two_mul_card_lt_totient hm
  omega

/-! ## Small `m` -/

/-- The residue `-k²` modulo `f ≡ 3 (mod 4)` has Jacobi symbol `-1` when `k` is prime to `f`. -/
theorem jacobi_neg_sq {f k : ℕ} (hf : f % 4 = 3) (hk : Nat.gcd k f = 1) :
    jacobiSym ((f - k ^ 2 % f : ℕ) : ℤ) f = -1 := by
  have hodd : Odd f := Nat.odd_iff.mpr (by omega)
  have hlt : k ^ 2 % f < f := Nat.mod_lt _ (by omega)
  have hdm : f * (k ^ 2 / f) + k ^ 2 % f = k ^ 2 := Nat.div_add_mod (k ^ 2) f
  have hdmZ : (f : ℤ) * ((k ^ 2 / f : ℕ) : ℤ) + ((k ^ 2 % f : ℕ) : ℤ) = (k : ℤ) ^ 2 := by
    exact_mod_cast hdm
  have hmod : ((f - k ^ 2 % f : ℕ) : ℤ) ≡ -((k : ℤ) ^ 2) [ZMOD (f : ℤ)] := by
    rw [Nat.cast_sub (Nat.le_of_lt hlt)]
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-(1 + ((k ^ 2 / f : ℕ) : ℤ)), by linear_combination hdmZ⟩
  have hsq : jacobiSym ((k : ℤ) ^ 2) f = 1 :=
    jacobiSym.sq_one' (by rw [Int.gcd_natCast_natCast]; exact hk)
  rw [jacobiSym.mod_left' hmod.eq, jacobiSym.neg _ hodd, hsq, ZMod.χ₄_nat_three_mod_four hf]
    <;> norm_num

/-- A Boolean check that `r` is not supplied by `4 m - 1`, through the chain form. -/
def notSuppliedB (m r : ℕ) : Bool :=
  allBelow (fun s => allBelow (fun a =>
    decide (m % s = 0 → s % a = 0 → (r + 4 * (a * s)) % (4 * m - 1) ≠ 0)) (s + 1)) (m + 1)

theorem not_supplied_of_notSuppliedB {m r : ℕ} (hm : 0 < m) (h : notSuppliedB m r = true) :
    ¬ Supplied m r := by
  rintro ⟨a, c, d, hacd, hdvd⟩
  obtain ⟨ha, hc, hd⟩ := pos_of_factor hm hacd
  have hs : a * d ∣ m := ⟨c, by rw [← hacd]; ring⟩
  have hsm : a * d < m + 1 := Nat.lt_succ_of_le (Nat.le_of_dvd hm hs)
  have has : a < a * d + 1 :=
    Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.mul_pos ha hd) (dvd_mul_right a d))
  have hch := supplied_chain hm hacd hdvd
  unfold notSuppliedB at h
  exact of_decide_eq_true (allBelow_spec _ _ (allBelow_spec _ _ h (a * d) hsm) a has)
    (Nat.mod_eq_zero_of_dvd hs) (Nat.mod_eq_zero_of_dvd (dvd_mul_right a d))
    (Nat.mod_eq_zero_of_dvd hch)

/-- Entry `m - 1`, for `1 ≤ m ≤ 153`: an integer `k` prime to `4 m - 1` such that the residue
`-k²` is not supplied by `4 m - 1` (0 for `m = 1, 2, 4`). -/
def kTab : List ℕ :=
  [0, 0, 3, 0, 3, 3, 4, 3, 4, 5, 3, 3, 4, 3, 3, 5, 3, 5, 4, 3, 3, 5, 3, 3, 4, 3, 4, 5, 3, 3,
    4, 3, 3, 7, 3, 5, 4, 3, 3, 5, 3, 3, 4, 3, 4, 5, 3, 3, 4, 3, 3, 5, 3, 7, 4, 3, 3, 5, 3, 3,
    4, 3, 4, 7, 3, 3, 4, 3, 3, 5, 3, 5, 4, 3, 3, 5, 3, 3, 4, 3, 4, 5, 3, 3, 4, 3, 3, 5, 3, 5,
    4, 3, 3, 7, 3, 3, 4, 3, 4, 11, 3, 3, 4, 3, 3, 5, 3, 5, 4, 3, 3, 5, 3, 3, 4, 3, 4, 5, 3, 3,
    4, 3, 3, 7, 3, 5, 4, 3, 3, 5, 3, 3, 4, 3, 4, 5, 3, 3, 4, 3, 3, 5, 3, 7, 4, 3, 3, 5, 3, 3,
    4, 3, 4]

def kOf (m : ℕ) : ℕ := kTab.getD (m - 1) 0

def tableB (m : ℕ) : Bool :=
  decide (m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 4 ∨
    (Nat.gcd (kOf m) (4 * m - 1) = 1 ∧
      notSuppliedB m (4 * m - 1 - kOf m ^ 2 % (4 * m - 1)) = true))

theorem tableB_spec (m : ℕ) (h : tableB m = true) :
    m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 4 ∨
      (Nat.gcd (kOf m) (4 * m - 1) = 1 ∧
        notSuppliedB m (4 * m - 1 - kOf m ^ 2 % (4 * m - 1)) = true) := by
  unfold tableB at h
  exact of_decide_eq_true h

theorem table_ok : allBelow tableB 154 = true := by decide +kernel

theorem not_complete_of_small {m : ℕ} (hm : 0 < m) (h154 : m < 154) (h1 : m ≠ 1)
    (h2 : m ≠ 2) (h4 : m ≠ 4) : ¬ CompleteModulus m := by
  intro hc
  rcases tableB_spec m (allBelow_spec tableB 154 table_ok m h154) with
    h | h | h | h | ⟨hg, hns⟩
  · omega
  · exact h1 h
  · exact h2 h
  · exact h4 h
  · have hf : (4 * m - 1) % 4 = 3 := by omega
    exact not_supplied_of_notSuppliedB hm hns (hc _ (jacobi_neg_sq hf hg))

/-! ## The classification -/

theorem completeModulus_one : CompleteModulus 1 := by
  intro r h
  have h' : jacobiSym (r : ℤ) 3 = -1 := h
  rw [jacobi_three_iff] at h'
  refine ⟨1, 1, 1, rfl, ?_⟩
  show 3 ∣ 1 * r + 1
  omega

theorem completeModulus_two : CompleteModulus 2 := by
  intro r h
  have h' : jacobiSym (r : ℤ) 7 = -1 := h
  rw [jacobi_seven_iff] at h'
  rcases h' with h3 | h5 | h6
  · refine ⟨1, 2, 1, rfl, ?_⟩
    show 7 ∣ 2 * r + 1
    omega
  · refine ⟨2, 1, 1, rfl, ?_⟩
    show 7 ∣ 1 * r + 2
    omega
  · refine ⟨1, 1, 2, rfl, ?_⟩
    show 7 ∣ 1 * r + 1
    omega

theorem completeModulus_four : CompleteModulus 4 := by
  intro r h
  have h' : jacobiSym (r : ℤ) 15 = -1 := h
  rw [jacobi_fifteen_iff] at h'
  rcases h' with h7 | h11 | h13 | h14
  · refine ⟨1, 2, 2, rfl, ?_⟩
    show 15 ∣ 2 * r + 1
    omega
  · refine ⟨4, 1, 1, rfl, ?_⟩
    show 15 ∣ 1 * r + 4
    omega
  · refine ⟨2, 1, 2, rfl, ?_⟩
    show 15 ∣ 1 * r + 2
    omega
  · refine ⟨1, 1, 4, rfl, ?_⟩
    show 15 ∣ 1 * r + 1
    omega

/-- **Classification of complete moduli.** The modulus `4 m - 1` supplies every residue with
Jacobi symbol `-1` exactly when `m` is 1, 2 or 4, that is for the moduli 3, 7 and 15. -/
theorem completeModulus_iff {m : ℕ} (hm : 0 < m) :
    CompleteModulus m ↔ m = 1 ∨ m = 2 ∨ m = 4 := by
  constructor
  · intro hc
    by_contra hne
    have h1 : m ≠ 1 := fun h => hne (Or.inl h)
    have h2 : m ≠ 2 := fun h => hne (Or.inr (Or.inl h))
    have h4 : m ≠ 4 := fun h => hne (Or.inr (Or.inr h))
    rcases Nat.lt_or_ge m 154 with hlt | hge
    · exact not_complete_of_small hm hlt h1 h2 h4 hc
    · exact not_complete_of_large hge hc
  · rintro (rfl | rfl | rfl)
    · exact completeModulus_one
    · exact completeModulus_two
    · exact completeModulus_four

end ErdosStrausExactness

#print axioms ErdosStrausExactness.completeModulus_iff
#print axioms ErdosStrausExactness.supplied_jacobi
#print axioms ErdosStrausExactness.supplied_solution

module

public import OnlyExactShifts

@[expose] public section

/-!
# Divisor pairs of `s * P₁ ⋯ P_k`

Tools for the divisor test on a number `s * P₁ ⋯ P_k` with primes `P_i`.

* `leaves Ps` lists the pairs `(X, Y)` of products over two disjoint sets of the numbers of
  `Ps`. Every divisor pair `(u, v)` of `s * Ps.prod` is `(X * d₁, Y * d₂)` for such a pair and a
  divisor pair `(d₁, d₂)` of `s` (`leaves_spec`).
* So the test fails on `s * Ps.prod` as soon as `e` divides none of the sums
  `X * d₁ + Y * d₂` (`not_passes_of_leaves`). `leavesB` is the same condition as a Boolean, for
  evaluation on explicit numbers (`not_passes_of_leavesB`).
* `leavesZ` is the version with integers in place of the primes: if `P_i ≡ a_i (mod e)`, the
  condition may be checked on the integers `a_i` (`not_passes_of_leavesZ`).
* `primeB p b` is trial division below `b`, with `p < b * b` (`prime_of_primeB`). One bound `b`
  serves a whole list of primes, small ones included (`forall_prime_of_all`).
-/

namespace ErdosStrausExactness

/-- The pairs `(X, Y)` of products over two disjoint sets of the numbers of the list. -/
def leaves : List ℕ → List (ℕ × ℕ)
  | [] => [(1, 1)]
  | P :: Ps =>
    leaves Ps ++ ((leaves Ps).map fun xy => (P * xy.1, xy.2)) ++
      ((leaves Ps).map fun xy => (xy.1, P * xy.2))

/-- Every divisor pair `(u, v)` of `s * P₁ ⋯ P_k`, with primes `P_i`, is `(X * d₁, Y * d₂)` with
`(X, Y)` in `leaves` and `d₁ * d₂ ∣ s`. -/
theorem leaves_spec (s : ℕ) : ∀ Ps : List ℕ, (∀ P ∈ Ps, P.Prime) → ∀ u v : ℕ,
    u * v ∣ s * Ps.prod →
      ∃ xy ∈ leaves Ps, ∃ d1 d2 : ℕ, d1 * d2 ∣ s ∧ u = xy.1 * d1 ∧ v = xy.2 * d2 := by
  intro Ps
  induction Ps with
  | nil =>
    intro _ u v huv
    have huv' : u * v ∣ s := by simpa using huv
    exact ⟨(1, 1), by simp [leaves], u, v, huv', (Nat.one_mul u).symm, (Nat.one_mul v).symm⟩
  | cons P Ps ih =>
    intro hP u v huv
    have hPp : P.Prime := hP P (by simp)
    have hPs : ∀ P' ∈ Ps, P'.Prime := fun P' hP' => hP P' (List.mem_cons_of_mem _ hP')
    have hprod : s * (P :: Ps).prod = s * Ps.prod * P := by
      rw [List.prod_cons]
      ring
    rw [hprod] at huv
    rcases dvd_mul_prime_cases hPp huv with h' | ⟨u', rfl, h'⟩ | ⟨v', rfl, h'⟩
    · obtain ⟨xy, hxy, d1, d2, hd, hu, hv⟩ := ih hPs u v h'
      refine ⟨xy, ?_, d1, d2, hd, hu, hv⟩
      simp only [leaves, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl hxy)
    · obtain ⟨xy, hxy, d1, d2, hd, hu, hv⟩ := ih hPs u' v h'
      refine ⟨(P * xy.1, xy.2), ?_, d1, d2, hd, ?_, hv⟩
      · simp only [leaves, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨xy, hxy, rfl⟩)
      · show P * u' = P * xy.1 * d1
        rw [hu]
        ring
    · obtain ⟨xy, hxy, d1, d2, hd, hu, hv⟩ := ih hPs u v' h'
      refine ⟨(xy.1, P * xy.2), ?_, d1, d2, hd, hu, ?_⟩
      · simp only [leaves, List.mem_append, List.mem_map]
        exact Or.inr ⟨xy, hxy, rfl⟩
      · show P * v' = P * xy.2 * d2
        rw [hv]
        ring

/-- The test fails on `s * P₁ ⋯ P_k` when `e` divides none of the sums `X * d₁ + Y * d₂`. -/
theorem not_passes_of_leaves {e s : ℕ} {Ps : List ℕ} (hP : ∀ P ∈ Ps, P.Prime)
    (h : ∀ xy ∈ leaves Ps, ∀ d1 d2 : ℕ, d1 * d2 ∣ s → ¬ e ∣ xy.1 * d1 + xy.2 * d2) :
    ¬ Passes e (s * Ps.prod) := by
  rintro ⟨u, v, -, -, huv, he⟩
  obtain ⟨xy, hxy, d1, d2, hd, rfl, rfl⟩ := leaves_spec s Ps hP u v huv
  exact h xy hxy d1 d2 hd he

/-- The hypothesis of `not_passes_of_leaves` as a Boolean. -/
def leavesB (e s : ℕ) (Ps : List ℕ) : Bool :=
  allBelow (fun d1 => allBelow (fun d2 => decide (s % (d1 * d2) = 0 →
    ∀ xy ∈ leaves Ps, (xy.1 * d1 + xy.2 * d2) % e ≠ 0)) (s + 1)) (s + 1)

theorem not_passes_of_leavesB {e s : ℕ} {Ps : List ℕ} (hs : 0 < s) (hP : ∀ P ∈ Ps, P.Prime)
    (h : leavesB e s Ps = true) : ¬ Passes e (s * Ps.prod) := by
  apply not_passes_of_leaves hP
  intro xy hxy d1 d2 hd hdvd
  unfold leavesB at h
  have h1 : d1 < s + 1 :=
    Nat.lt_succ_of_le (Nat.le_of_dvd hs (dvd_trans (dvd_mul_right d1 d2) hd))
  have h2 : d2 < s + 1 :=
    Nat.lt_succ_of_le (Nat.le_of_dvd hs (dvd_trans (dvd_mul_left d2 d1) hd))
  exact of_decide_eq_true (allBelow_spec _ _ (allBelow_spec _ _ h d1 h1) d2 h2)
    (Nat.mod_eq_zero_of_dvd hd) xy hxy (Nat.mod_eq_zero_of_dvd hdvd)

/-- Trial division: `2 ≤ p < b * b` and no `m` with `2 ≤ m < b` and `m < p` divides `p`. -/
def primeB (p b : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < b * b) &&
    allBelow (fun m => decide (m < 2 ∨ p ≤ m ∨ p % m ≠ 0)) b

theorem prime_of_primeB {p b : ℕ} (h : primeB p b = true) : p.Prime := by
  unfold primeB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h2, hb⟩, hall⟩ := h
  have h2' : 2 ≤ p := of_decide_eq_true h2
  have hb' : p < b * b := of_decide_eq_true hb
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2', fun m hm2 hmle hdvd => ?_⟩
  have hmm : m * m ≤ p := by
    have := Nat.le_sqrt.mp hmle
    simpa [sq] using this
  have hmb : m < b := by
    by_contra hge
    have hge' : b ≤ m := Nat.le_of_not_lt hge
    have hbb : b * b ≤ m * m := Nat.mul_le_mul hge' hge'
    exact Nat.lt_irrefl p (Nat.lt_of_lt_of_le hb' (Nat.le_trans hbb hmm))
  rcases of_decide_eq_true (allBelow_spec _ _ hall m hmb) with h' | h' | h'
  · omega
  · have h2m : 2 * m ≤ m * m := Nat.mul_le_mul hm2 (Nat.le_refl m)
    have h3 : 2 * m ≤ m := Nat.le_trans h2m (Nat.le_trans hmm h')
    omega
  · exact h' (Nat.mod_eq_zero_of_dvd hdvd)

theorem forall_prime_of_all {Ps : List ℕ} {b : ℕ} (h : (Ps.all fun P => primeB P b) = true) :
    ∀ P ∈ Ps, P.Prime := by
  intro P hP
  exact prime_of_primeB (List.all_eq_true.mp h P hP)

/-- An explicit number `s * P₁ ⋯ P_k` that fails the test while its square passes it. -/
theorem strong_of_leavesB {e s u v : ℕ} {Ps : List ℕ} (hs : 0 < s) (hP : ∀ P ∈ Ps, P.Prime)
    (hB : leavesB e s Ps = true) (hu : 0 < u) (hv : 0 < v)
    (huv : u * v ∣ (s * Ps.prod) ^ 2) (he : e ∣ u + v) :
    Passes e ((s * Ps.prod) ^ 2) ∧ ¬ Passes e (s * Ps.prod) :=
  ⟨⟨u, v, hu, hv, huv, he⟩, not_passes_of_leavesB hs hP hB⟩

/-! ## Integers in place of the primes -/

/-- `leaves` for a list of integers. -/
def leavesZ : List ℤ → List (ℤ × ℤ)
  | [] => [(1, 1)]
  | a :: as =>
    leavesZ as ++ ((leavesZ as).map fun xy => (a * xy.1, xy.2)) ++
      ((leavesZ as).map fun xy => (xy.1, a * xy.2))

/-- If the numbers of `Ps` are congruent modulo `e` to the integers of `as`, then every pair of
`leaves Ps` is congruent to a pair of `leavesZ as`. -/
theorem leaves_modEq (e : ℕ) {Ps : List ℕ} {as : List ℤ}
    (h : List.Forall₂ (fun (P : ℕ) (a : ℤ) => (P : ℤ) ≡ a [ZMOD (e : ℤ)]) Ps as) :
    ∀ xy ∈ leaves Ps, ∃ xy' ∈ leavesZ as,
      (xy.1 : ℤ) ≡ xy'.1 [ZMOD (e : ℤ)] ∧ (xy.2 : ℤ) ≡ xy'.2 [ZMOD (e : ℤ)] := by
  induction h with
  | nil =>
    intro xy hxy
    have hxy' : xy = (1, 1) := by simpa [leaves] using hxy
    subst hxy'
    exact ⟨(1, 1), by simp [leavesZ], by simp, by simp⟩
  | @cons P a Ps as hPa _ ih =>
    have hPa' : (P : ℤ) ≡ a [ZMOD (e : ℤ)] := hPa
    intro xy hxy
    simp only [leaves, List.mem_append, List.mem_map] at hxy
    rcases hxy with (hxy | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
    · obtain ⟨xy', hxy', h1, h2⟩ := ih xy hxy
      refine ⟨xy', ?_, h1, h2⟩
      simp only [leavesZ, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl hxy')
    · obtain ⟨w', hw', h1, h2⟩ := ih w hw
      refine ⟨(a * w'.1, w'.2), ?_, ?_, h2⟩
      · simp only [leavesZ, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨w', hw', rfl⟩)
      · show ((P * w.1 : ℕ) : ℤ) ≡ a * w'.1 [ZMOD (e : ℤ)]
        rw [Nat.cast_mul]
        exact Int.ModEq.mul hPa' h1
    · obtain ⟨w', hw', h1, h2⟩ := ih w hw
      refine ⟨(w'.1, a * w'.2), ?_, h1, ?_⟩
      · simp only [leavesZ, List.mem_append, List.mem_map]
        exact Or.inr ⟨w', hw', rfl⟩
      · show ((P * w.2 : ℕ) : ℤ) ≡ a * w'.2 [ZMOD (e : ℤ)]
        rw [Nat.cast_mul]
        exact Int.ModEq.mul hPa' h2

/-- The test fails on `s * P₁ ⋯ P_k` when the primes are congruent modulo `e` to integers `a_i`
and `e` divides none of the sums formed with the `a_i`. -/
theorem not_passes_of_leavesZ {e s : ℕ} {Ps : List ℕ} {as : List ℤ} (hP : ∀ P ∈ Ps, P.Prime)
    (hres : List.Forall₂ (fun (P : ℕ) (a : ℤ) => (P : ℤ) ≡ a [ZMOD (e : ℤ)]) Ps as)
    (h : ∀ xy ∈ leavesZ as, ∀ d1 d2 : ℕ, d1 * d2 ∣ s →
      ¬ (e : ℤ) ∣ xy.1 * (d1 : ℤ) + xy.2 * (d2 : ℤ)) :
    ¬ Passes e (s * Ps.prod) := by
  apply not_passes_of_leaves hP
  intro xy hxy d1 d2 hd hdvd
  obtain ⟨xy', hxy', h1, h2⟩ := leaves_modEq e hres xy hxy
  apply h xy' hxy' d1 d2 hd
  have hsum : (xy.1 : ℤ) * (d1 : ℤ) + (xy.2 : ℤ) * (d2 : ℤ) ≡
      xy'.1 * (d1 : ℤ) + xy'.2 * (d2 : ℤ) [ZMOD (e : ℤ)] :=
    Int.ModEq.add (Int.ModEq.mul h1 (Int.ModEq.refl _)) (Int.ModEq.mul h2 (Int.ModEq.refl _))
  have hz : (e : ℤ) ∣ (xy.1 : ℤ) * (d1 : ℤ) + (xy.2 : ℤ) * (d2 : ℤ) := by
    have h0 : (e : ℤ) ∣ ((xy.1 * d1 + xy.2 * d2 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
    push_cast at h0
    exact h0
  exact Int.modEq_zero_iff_dvd.mp (hsum.symm.trans (Int.modEq_zero_iff_dvd.mpr hz))

/-! ## Checks on explicit numbers -/

-- `1000003` is prime, by trial division below `1001`; the same bound serves the prime `3`.
example : Nat.Prime 1000003 := prime_of_primeB (b := 1001) (by decide +kernel)

example : ∀ P ∈ [3, 1000003], P.Prime := forall_prime_of_all (b := 1001) (by decide +kernel)

-- The Type II witness at `e = 11` of `OnlyExactShifts.lean`: `(2641 + 11)/4 = 3 * 13 * 17`
-- fails the test, and its square passes it through `u = 3 ^ 2 * 17 = 153`, `v = 1`.
example : Passes 11 ((3 * [13, 17].prod) ^ 2) ∧ ¬ Passes 11 (3 * [13, 17].prod) :=
  strong_of_leavesB (u := 3 ^ 2 * 17) (v := 1) (by norm_num)
    (forall_prime_of_all (b := 5) (by decide +kernel)) (by decide +kernel) (by norm_num)
    (by norm_num) (by decide +kernel) (by decide +kernel)

end ErdosStrausExactness

#print axioms ErdosStrausExactness.leaves_spec
#print axioms ErdosStrausExactness.not_passes_of_leavesB
#print axioms ErdosStrausExactness.not_passes_of_leavesZ
#print axioms ErdosStrausExactness.prime_of_primeB

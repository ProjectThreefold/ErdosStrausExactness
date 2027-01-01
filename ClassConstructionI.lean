module

public import OnlyExactShifts

@[expose] public section

/-!
# The Type I construction on a single class

For a shift `e ≡ 3 (mod 4)` and a class `h` of Mordell's modulo `840`, the tested number
`N = (e n + 1)/4` of every `n ≡ h (mod 840)` has the forced divisor
`g = gcd (210, (r h + 1)/4)`, where `r = e % 840` (`gI`). The construction takes
`N = g * Q * R` with primes `Q ≡ -4 (mod e)` and `R`, so that `16 g R ≡ -1 (mod e)`. Then

* `N ^ 2` passes the test, through the divisor pair `(Q * N, 1)`, and
* `N` fails it as soon as `e` divides none of the integers of `patI g` over the divisor pairs
  of `g` (`classI_construction`).

The pairs `(e, h)` at which `e` divides such an integer form the finite list `excIc`
(233 pairs). The kernel checks this by running through the divisors of the 1031 values that the
integers of `patI g` take (`chkI_of_dvd`, in parts of bounded size). So the construction applies
at every pair outside `excIc` (`classI_strong_generic`).
-/

set_option maxHeartbeats 4000000

namespace ErdosStrausExactness

/-- Mordell's six classes modulo 840. -/
def mordellList : List ℕ := [1, 121, 169, 289, 361, 529]

theorem mem_mordellList {h : ℕ} :
    h ∈ mordellList ↔ h = 1 ∨ h = 121 ∨ h = 169 ∨ h = 289 ∨ h = 361 ∨ h = 529 := by
  simp [mordellList]

/-- The divisors of `210`. -/
def divisors210 : List ℕ := [1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210]

theorem mem_divisors210 {d : ℕ} (hd : d ∣ 210) : d ∈ divisors210 := by
  have hle : d ≤ 210 := Nat.le_of_dvd (by decide) hd
  have key : ∀ d < 211, 210 % d = 0 → d ∈ divisors210 := by decide +kernel
  exact key d (by omega) (Nat.mod_eq_zero_of_dvd hd)

theorem divisors210_pos : ∀ g ∈ divisors210, 0 < g := by decide

/-- The forced divisor of the Type I tested number on the class `h`, at a shift
`≡ r (mod 840)`. -/
def gI (r h : ℕ) : ℕ := Nat.gcd 210 ((r * h + 1) / 4)

theorem gI_mem (r h : ℕ) : gI r h ∈ divisors210 :=
  mem_divisors210 (Nat.gcd_dvd_left 210 _)

theorem gI_spec : ∀ r < 840, r % 4 = 3 → ∀ h ∈ mordellList,
    210 % gI r h = 0 ∧ (r * h + 1) % (4 * gI r h) = 0 ∧
      Nat.gcd ((r * h + 1) / (4 * gI r h)) (210 / gI r h) = 1 := by
  decide +kernel

/-- `e` divides none of the integers of `patI g` over the divisor pairs of `g`. -/
def GoodAt (e g : ℕ) : Prop :=
  ∀ d1 d2 : ℕ, d1 * d2 ∣ g → ∀ x ∈ patI g d1 d2, ¬ e ∣ x.natAbs

/-- The Type I construction on the class `h`, for a shift `e ≥ 11` with `GoodAt e g`: some
`n ≡ h (mod 840)` has a tested number that fails the test while its square passes. -/
theorem classI_construction (e h : ℕ) (he : e % 4 = 3) (he11 : 11 ≤ e) (hh : h ∈ mordellList)
    (hgood : GoodAt e (gI (e % 840) h)) :
    ∃ n, n % 840 = h ∧ Passes e (((e * n + 1) / 4) ^ 2) ∧ ¬ Passes e ((e * n + 1) / 4) := by
  obtain ⟨r, hr⟩ : ∃ r, r = e % 840 := ⟨_, rfl⟩
  have hrlt : r < 840 := by omega
  have hr4 : r % 4 = 3 := by omega
  rw [← hr] at hgood
  obtain ⟨hg210, hcdvd, hcgcd⟩ := gI_spec r hrlt hr4 h hh
  obtain ⟨s, hs⟩ : ∃ s, s = gI r h := ⟨_, rfl⟩
  rw [← hs] at hg210 hcdvd hcgcd hgood
  obtain ⟨m, hm⟩ : ∃ m, m = 210 / s := ⟨_, rfl⟩
  rw [← hm] at hcgcd
  have hsm : s * m = 210 := by
    rw [hm]
    exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hg210)
  have hs0 : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hm210 : m ≤ 210 := by
    have hdvd : m ∣ 210 := ⟨s, by rw [← hsm, mul_comm]⟩
    exact Nat.le_of_dvd (by norm_num) hdvd
  have hhc := mem_mordellList.mp hh
  have hh529 : h ≤ 529 := by omega
  -- the number `t` with `4 s t = e h + 1`
  obtain ⟨tr, htr⟩ : ∃ tr, r * h + 1 = 4 * s * tr :=
    ⟨(r * h + 1) / (4 * s), (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hcdvd)).symm⟩
  have htr_cop : Nat.Coprime tr m := by
    have h1 : (r * h + 1) / (4 * s) = tr := by
      rw [htr]
      exact Nat.mul_div_cancel_left tr (by omega)
    rw [← h1]
    exact hcgcd
  obtain ⟨t, ht_def⟩ : ∃ t, t = m * (e / 840) * h + tr := ⟨_, rfl⟩
  have he840 : e = 840 * (e / 840) + r := by omega
  have ht : 4 * s * t = e * h + 1 := by
    rw [ht_def]
    have h1 : 4 * s * (m * (e / 840) * h + tr) = 4 * (s * m) * (e / 840) * h + 4 * s * tr := by
      ring
    rw [h1, hsm, ← htr]
    conv_rhs => rw [he840]
    ring
  have ht_e : Nat.Coprime t e := by
    have h1 : Nat.Coprime (e * h + 1) e :=
      (Nat.coprime_mul_left_add_left 1 e h).mpr (Nat.coprime_one_left e)
    rw [← ht] at h1
    exact Nat.Coprime.coprime_mul_left h1
  have ht_m : Nat.Coprime t m := by
    rw [ht_def, show m * (e / 840) * h + tr = tr + m * (e / 840 * h) by ring]
    exact (Nat.coprime_add_mul_left_left tr m (e / 840 * h)).mpr htr_cop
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
    intro hdv
    have h1 := Nat.le_of_dvd (Nat.mul_pos hm0 (by omega)) hdv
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
  have hle : e * h + 1 ≤ 4 * s * (Q * R) := by
    have h3 : e * h ≤ e * 529 := Nat.mul_le_mul_left e hh529
    have h4 : Q * 2 ≤ Q * R := Nat.mul_le_mul_left Q hRp.two_le
    have h5 : Q * R ≤ 4 * s * (Q * R) := Nat.le_mul_of_pos_left (Q * R) (by omega)
    omega
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hle).mp h2.symm
  have hnum : e * (h + 840 * j) + 1 = 4 * (s * Q * R) := by
    have h5 : 4 * s * (Q * R) = 840 * e * j + (e * h + 1) := by omega
    calc e * (h + 840 * j) + 1 = 840 * e * j + (e * h + 1) := by ring
      _ = 4 * s * (Q * R) := h5.symm
      _ = 4 * (s * Q * R) := by ring
  have hdiv : (e * (h + 840 * j) + 1) / 4 = s * Q * R := by
    rw [hnum]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  -- `16 s R ≡ -1 (mod e)`
  have hRe : 16 * (s : ZMod e) * (R : ZMod e) = -1 := by
    have hc : ((e * (h + 840 * j) + 1 : ℕ) : ZMod e) = ((4 * (s * Q * R) : ℕ) : ZMod e) := by
      rw [hnum]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hc
    have he0 : (e : ZMod e) = 0 := ZMod.natCast_self e
    linear_combination hc - ((h : ZMod e) + 840 * (j : ZMod e)) * he0 +
      4 * (s : ZMod e) * (R : ZMod e) * hQe
  -- the square passes, through the divisor pair `(Q * N, 1)`
  have hpass : Passes e ((s * Q * R) ^ 2) := by
    refine ⟨Q * (s * Q * R), 1, ?_, Nat.one_pos, ?_, ?_⟩
    · exact Nat.mul_pos hQp.pos (Nat.mul_pos (Nat.mul_pos hs0 hQp.pos) hRp.pos)
    · exact Dvd.intro (s * R) (by ring)
    · have h0 : ((Q * (s * Q * R) + 1 : ℕ) : ZMod e) = 0 := by
        push_cast
        linear_combination (s : ZMod e) * (R : ZMod e) * ((Q : ZMod e) - 4) * hQe + hRe
      exact (ZMod.natCast_eq_zero_iff _ e).mp h0
  -- the test fails
  have hnine : NineSums e s Q R := by
    unfold NineSums
    intro d1 _ d2 _ hd
    have hg := hgood d1 d2 hd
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
  refine ⟨h + 840 * j, by omega, ?_, ?_⟩
  · rw [hdiv]
    exact hpass
  · rw [hdiv]
    exact not_passes_of_nineSums hs0 hQp hRp hnine

/-! ## The exceptional pairs -/

/-- The pairs `(e, h)` at which `e` divides an integer of `patI g` over the divisor pairs of the
forced divisor `g`. -/
def excIc : List (ℕ × ℕ) :=
  [(3, 1), (3, 121), (3, 169), (3, 289), (3, 361), (3, 529), (7, 1), (7, 121), (7, 169), (7, 289),
    (7, 361), (7, 529), (11, 1), (11, 121), (11, 169), (11, 289), (11, 361), (11, 529), (15, 1),
    (15, 121), (15, 169), (15, 289), (15, 361), (15, 529), (19, 1), (19, 121), (19, 361), (23, 1),
    (23, 121), (23, 169), (23, 289), (23, 361), (23, 529), (27, 1), (27, 169), (31, 1), (31, 121),
    (31, 169), (31, 289), (31, 361), (31, 529), (39, 1), (39, 121), (39, 361), (47, 1), (47, 121),
    (47, 169), (47, 289), (47, 361), (47, 529), (55, 1), (55, 169), (59, 1), (59, 121), (59, 361),
    (63, 1), (63, 121), (63, 169), (63, 289), (63, 361), (63, 529), (79, 1), (79, 121), (79, 361),
    (83, 1), (83, 169), (87, 121), (87, 289), (95, 1), (95, 121), (95, 169), (95, 289), (95, 361),
    (95, 529), (111, 1), (111, 169), (119, 1), (119, 121), (119, 361), (139, 1), (143, 1),
    (143, 121), (143, 169), (143, 289), (143, 361), (143, 529), (159, 1), (159, 121), (159, 361),
    (167, 1), (167, 169), (191, 1), (191, 121), (191, 169), (191, 289), (191, 361), (191, 529),
    (223, 1), (223, 169), (239, 1), (239, 121), (239, 361), (279, 1), (287, 1), (287, 121),
    (287, 169), (287, 289), (287, 361), (287, 529), (311, 289), (319, 1), (319, 121), (319, 361),
    (335, 1), (335, 169), (399, 1), (399, 121), (399, 361), (419, 1), (447, 1), (447, 169),
    (479, 1), (479, 121), (479, 361), (559, 1), (575, 1), (575, 121), (575, 169), (575, 289),
    (575, 361), (575, 529), (671, 1), (671, 169), (719, 1), (719, 121), (719, 361), (783, 1),
    (783, 169), (799, 1), (799, 121), (799, 361), (839, 1), (871, 289), (959, 1), (959, 121),
    (959, 361), (1007, 1), (1007, 169), (1119, 1), (1199, 1), (1199, 121), (1199, 361), (1343, 1),
    (1343, 169), (1439, 1), (1439, 121), (1439, 361), (1567, 1), (1567, 169), (1599, 1),
    (1599, 121), (1599, 361), (1679, 1), (2015, 1), (2015, 169), (2239, 1), (2351, 1),
    (2351, 169), (2399, 1), (2399, 121), (2399, 361), (2799, 1), (2879, 1), (2879, 121),
    (2879, 361), (3135, 1), (3135, 169), (3359, 1), (3599, 1), (3599, 121), (3599, 361),
    (3919, 1), (4031, 1), (4031, 169), (4703, 1), (4703, 169), (4799, 1), (4799, 121),
    (4799, 361), (5039, 1), (5599, 1), (6719, 1), (7055, 1), (7055, 169), (7199, 1), (7199, 121),
    (7199, 361), (7839, 1), (8399, 1), (8711, 289), (9407, 1), (9407, 169), (10079, 1),
    (11199, 1), (11759, 1), (14111, 1), (14111, 169), (14399, 1), (14399, 121), (14399, 361),
    (15679, 1), (16799, 1), (19599, 1), (20159, 1), (23519, 1), (25199, 1), (28223, 1),
    (28223, 169), (33599, 1), (35279, 1), (39199, 1), (47039, 1), (50399, 1), (58799, 1),
    (70559, 1), (78399, 1), (100799, 1), (117599, 1), (141119, 1), (176399, 1), (235199, 1),
    (352799, 1), (705599, 1)]

/-- If `e ≡ 3 (mod 4)` has the forced divisor `g` on a class `h`, then `(e, h)` is in `excIc`. -/
def chkI (g e : ℕ) : Bool :=
  decide (e % 4 = 3 → ∀ h ∈ mordellList, gI (e % 840) h = g → (e, h) ∈ excIc)

/-- `chk` holds at every divisor of `y`: the divisors `f < B` and their cofactors `y / f` are
checked, with `0 < y < B * B`. -/
def divB (chk : ℕ → Bool) (B y : ℕ) : Bool :=
  decide (0 < y) && decide (y < B * B) &&
    allBelow (fun f => decide (y % f = 0 → chk f = true ∧ chk (y / f) = true)) B

theorem divB_spec {chk : ℕ → Bool} {B y : ℕ} (h : divB chk B y = true) {e : ℕ} (he : e ∣ y) :
    chk e = true := by
  unfold divB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h0, hB⟩, hall⟩ := h
  have h0' : 0 < y := of_decide_eq_true h0
  have hB' : y < B * B := of_decide_eq_true hB
  obtain ⟨f, hf⟩ := he
  by_cases hlt : e < B
  · exact (of_decide_eq_true (allBelow_spec _ _ hall e hlt)
      (Nat.mod_eq_zero_of_dvd ⟨f, hf⟩)).1
  · have hfB : f < B := by
      apply Nat.lt_of_not_le
      intro hge
      have h1 : B * B ≤ e * f := Nat.mul_le_mul (Nat.le_of_not_lt hlt) hge
      omega
    have hf0 : 0 < f := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hdiv : y / f = e := by
      rw [hf]
      exact Nat.mul_div_cancel e hf0
    have h2 := (of_decide_eq_true (allBelow_spec _ _ hall f hfB)
      (Nat.mod_eq_zero_of_dvd ⟨e, by rw [hf, Nat.mul_comm]⟩)).2
    rw [hdiv] at h2
    exact h2

/-- A bound `B` with `y < B * B`, from the binary length of `y`. -/
def bnd (y : ℕ) : ℕ := 2 ^ (y.log2 / 2 + 1)

/-- The integers of `patI g` over the divisor pairs of `g` have their absolute values in `L`.
The divisor pairs are taken from `divisors210`. -/
def patB (g : ℕ) (L : List ℕ) : Bool :=
  divisors210.all fun d1 => divisors210.all fun d2 => decide (g % (d1 * d2) = 0 →
    ∀ x ∈ patI g d1 d2, x.natAbs ∈ L)

/-- Every divisor of every number of `L` satisfies `chkI g`. -/
def listOK (g : ℕ) (L : List ℕ) : Bool := L.all fun y => divB (chkI g) (bnd y) y

theorem listOK_append {g : ℕ} {L1 L2 : List ℕ} (h1 : listOK g L1 = true)
    (h2 : listOK g L2 = true) : listOK g (L1 ++ L2) = true := by
  unfold listOK at h1 h2 ⊢
  rw [List.all_append, h1, h2]
  rfl

theorem chk_of_lists {g : ℕ} {L : List ℕ} (hg : g ∣ 210) (hpat : patB g L = true)
    (hL : listOK g L = true) {d1 d2 : ℕ} (hd : d1 * d2 ∣ g) {x : ℤ} (hx : x ∈ patI g d1 d2)
    {e : ℕ} (he : e ∣ x.natAbs) : chkI g e = true := by
  have hd1 : d1 ∈ divisors210 :=
    mem_divisors210 (Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_right d1 d2) hd) hg)
  have hd2 : d2 ∈ divisors210 :=
    mem_divisors210 (Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_left d2 d1) hd) hg)
  unfold patB at hpat
  have hy := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hpat d1 hd1) d2 hd2)
    (Nat.mod_eq_zero_of_dvd hd) x hx
  unfold listOK at hL
  exact divB_spec (List.all_eq_true.mp hL _ hy) he

/-- The absolute values of the integers of `patI 1`. -/
def valsI1 : List ℕ :=
  [15, 20, 32, 48, 65]

theorem valsI1_ok : listOK 1 valsI1 = true := by decide +kernel

theorem patB1 : patB 1 valsI1 = true := by decide +kernel

/-- The absolute values of the integers of `patI 2`. -/
def valsI2 : List ℕ :=
  [30, 31, 36, 40, 63, 64, 68, 96, 129, 130, 224, 257]

theorem valsI2_ok : listOK 2 valsI2 = true := by decide +kernel

theorem patB2 : patB 2 valsI2 = true := by decide +kernel

/-- The absolute values of the integers of `patI 3`. -/
def valsI3 : List ℕ :=
  [45, 47, 48, 52, 60, 96, 143, 144, 148, 192, 193, 195, 528, 577]

theorem valsI3_ok : listOK 3 valsI3 = true := by decide +kernel

theorem patB3 : patB 3 valsI3 = true := by decide +kernel

/-- The absolute values of the integers of `patI 5`. -/
def valsI5 : List ℕ :=
  [75, 79, 80, 84, 100, 160, 240, 321, 325, 399, 404, 480, 1520, 1601]

theorem valsI5_ok : listOK 5 valsI5 = true := by decide +kernel

theorem patB5 : patB 5 valsI5 = true := by decide +kernel

/-- The absolute values of the integers of `patI 6`. -/
def valsI6 : List ℕ :=
  [90, 93, 94, 95, 96, 100, 104, 108, 120, 189, 191, 192, 196, 204, 286, 287, 288, 292, 296, 384,
    385, 386, 387, 390, 480, 575, 580, 672, 769, 771, 960, 1056, 1153, 1154, 2208, 2305]

theorem valsI6_ok : listOK 6 valsI6 = true := by decide +kernel

theorem patB6 : patB 6 valsI6 = true := by decide +kernel

/-- The absolute values of the integers of `patI 7`. -/
def valsI7 : List ℕ :=
  [105, 111, 116, 140, 224, 336, 449, 455, 783, 788, 896, 3024, 3137]

theorem valsI7_ok : listOK 7 valsI7 = true := by decide +kernel

theorem patB7 : patB 7 valsI7 = true := by decide +kernel

/-- The absolute values of the integers of `patI 10`. -/
def valsI10 : List ℕ :=
  [150, 155, 158, 159, 160, 164, 168, 180, 200, 315, 319, 320, 324, 340, 480, 641, 642, 645, 650,
    798, 799, 804, 808, 960, 1120, 1281, 1285, 1599, 1604, 1760, 2880, 3040, 3201, 3202, 6240,
    6401]

theorem valsI10_ok : listOK 10 valsI10 = true := by decide +kernel

theorem patB10 : patB 10 valsI10 = true := by decide +kernel

/-- The absolute values of the integers of `patI 14`. -/
def valsI14 : List ℕ :=
  [210, 217, 222, 223, 224, 228, 232, 252, 280, 441, 447, 448, 452, 476, 672, 897, 898, 903, 910,
    1566, 1567, 1568, 1572, 1576, 1792, 1793, 1799, 2016, 2240, 3135, 3140, 3360, 5824, 6048,
    6273, 6274, 12320, 12545]

theorem valsI14_ok : listOK 14 valsI14 = true := by decide +kernel

theorem patB14 : patB 14 valsI14 = true := by decide +kernel

/-- The absolute values of the integers of `patI 15`. -/
def valsI15 : List ℕ :=
  [225, 235, 237, 239, 240, 244, 252, 260, 300, 480, 715, 719, 720, 724, 740, 960, 961, 963, 965,
    975, 1197, 1199, 1204, 1212, 1440, 1680, 1920, 2640, 2881, 2885, 3599, 3604, 3840, 4080, 4560,
    4801, 4803, 14160, 14401]

theorem valsI15_ok : listOK 15 valsI15 = true := by decide +kernel

theorem patB15 : patB 15 valsI15 = true := by decide +kernel

/-- The absolute values of the integers of `patI 21`. -/
def valsI21 : List ℕ :=
  [315, 329, 333, 335, 336, 340, 348, 364, 420, 672, 1001, 1007, 1008, 1012, 1036, 1344, 1345,
    1347, 1351, 1365, 1680, 2349, 2351, 2356, 2364, 2688, 3360, 3696, 4033, 4039, 5712, 7055,
    7060, 7392, 8400, 9072, 9409, 9411, 27888, 28225]

theorem valsI21_ok : listOK 21 valsI21 = true := by decide +kernel

theorem patB21 : patB 21 valsI21 = true := by decide +kernel

/-- The absolute values of the integers of `patI 30`. -/
def valsI30 : List ℕ :=
  [450, 465, 470, 474, 475, 477, 478, 479, 480, 484, 488, 492, 500, 504, 520, 540, 600, 945, 955,
    957, 959, 960, 964, 972, 980, 1020, 1430, 1435, 1438, 1439, 1440, 1444, 1448, 1460, 1480,
    1920, 1921, 1922, 1923, 1925, 1926, 1930, 1935, 1950, 2394, 2397, 2398, 2399, 2400, 2404,
    2408, 2412, 2424, 2875, 2879, 2880, 2884, 2900, 3360, 3840, 3841, 3843, 3845, 3855, 4797,
    4799, 4800, 4804, 4812, 5280, 5761, 5762, 5765, 5770, 6240, 6720, 7198, 7199, 7204, 7208,
    7680, 8160, 8640, 9120, 9601, 9602, 9603, 9606, 11040, 11521, 11525, 12480, 14399, 14404,
    14880, 17760, 18720, 19201, 19203, 27840, 28320, 28801, 28802, 57120, 57601]

theorem valsI30_ok : listOK 30 valsI30 = true := by decide +kernel

theorem patB30 : patB 30 valsI30 = true := by decide +kernel

/-- The absolute values of the integers of `patI 35`. -/
def valsI35 : List ℕ :=
  [525, 553, 555, 559, 560, 564, 580, 588, 700, 1120, 1680, 2241, 2245, 2247, 2275, 2793, 2799,
    2804, 2828, 3360, 3915, 3919, 3924, 3940, 4480, 6720, 7280, 10640, 11201, 11207, 12880, 15120,
    15681, 15685, 17360, 19599, 19604, 20160, 77840, 78401]

theorem valsI35_ok : listOK 35 valsI35 = true := by decide +kernel

theorem patB35 : patB 35 valsI35 = true := by decide +kernel

/-- The absolute values of the integers of `patI 42`. -/
def valsI42 : List ℕ :=
  [630, 651, 658, 665, 666, 669, 670, 671, 672, 676, 680, 684, 696, 700, 728, 756, 840, 1323,
    1337, 1341, 1343, 1344, 1348, 1356, 1372, 1428, 2002, 2009, 2014, 2015, 2016, 2020, 2024,
    2044, 2072, 2688, 2689, 2690, 2691, 2694, 2695, 2702, 2709, 2730, 3360, 4025, 4031, 4036,
    4060, 4698, 4701, 4702, 4703, 4704, 4708, 4712, 4716, 4728, 5376, 5377, 5379, 5383, 5397,
    6048, 6720, 7392, 8065, 8066, 8071, 8078, 8736, 9405, 9407, 9412, 9420, 10080, 11424, 14110,
    14111, 14116, 14120, 14784, 15456, 16129, 16135, 16800, 17472, 18144, 18817, 18818, 18819,
    18822, 25536, 28223, 28228, 28896, 35616, 36960, 37633, 37635, 55104, 55776, 56449, 56450,
    112224, 112897]

theorem valsI42_ok : listOK 42 valsI42 = true := by decide +kernel

theorem patB42 : patB 42 valsI42 = true := by decide +kernel

/-- The absolute values of the integers of `patI 70`. -/
def valsI70 : List ℕ :=
  [1050, 1085, 1106, 1110, 1113, 1115, 1118, 1119, 1120, 1124, 1128, 1140, 1148, 1160, 1176, 1260,
    1400, 2205, 2233, 2235, 2239, 2240, 2244, 2260, 2268, 2380, 3360, 4481, 4482, 4485, 4487,
    4490, 4494, 4515, 4550, 5586, 5593, 5598, 5599, 5604, 5608, 5628, 5656, 6720, 7830, 7835,
    7838, 7839, 7840, 7844, 7848, 7860, 7880, 8960, 8961, 8965, 8967, 8995, 10080, 11193, 11199,
    11200, 11204, 11228, 12320, 13440, 14560, 15675, 15679, 15684, 15700, 16800, 19040, 20160,
    21280, 22401, 22402, 22407, 22414, 25760, 29120, 30240, 31361, 31362, 31365, 31370, 34720,
    36960, 39198, 39199, 39204, 39208, 40320, 41440, 43680, 44801, 44807, 57120, 61600, 62721,
    62725, 73920, 78399, 78404, 79520, 154560, 155680, 156801, 156802, 312480, 313601]

theorem valsI70_ok : listOK 70 valsI70 = true := by decide +kernel

theorem patB70 : patB 70 valsI70 = true := by decide +kernel

/-- The absolute values of the integers of `patI 105`. -/
def valsI105 : List ℕ :=
  [1575, 1645, 1659, 1665, 1673, 1675, 1677, 1679, 1680, 1684, 1692, 1700, 1708, 1740, 1764, 1820,
    2100, 3360, 5005, 5033, 5035, 5039, 5040, 5044, 5060, 5068, 5180, 6720, 6721, 6723, 6725,
    6727, 6735, 6741, 6755, 6825, 8379, 8393, 8397, 8399, 8400, 8404, 8412, 8428, 8484, 10080,
    11745, 11755, 11757, 11759, 11760, 11764, 11772, 11780, 11820, 13440, 16800, 18480, 20160,
    20161, 20165, 20167, 20195, 21840, 25193, 25199, 25204, 25228, 26880, 28560, 31920, 33601,
    33603, 33607, 33621, 35275, 35279, 35284, 35300, 36960, 38640, 42000, 43680, 45360, 47041,
    47043, 47045, 47055, 52080, 58797, 58799, 58804, 58812, 60480, 63840, 89040, 99120, 100801,
    100807, 132720, 139440, 141121, 141125, 169680, 176399, 176404, 178080, 230160, 233520,
    235201, 235203, 703920, 705601]

theorem valsI105_ok : listOK 105 valsI105 = true := by decide +kernel

theorem patB105 : patB 105 valsI105 = true := by decide +kernel

/-- A part of `valsI210`. -/
def valsI210_1 : List ℕ :=
  [3150, 3255, 3290, 3318, 3325, 3330, 3339, 3345, 3346, 3350, 3353, 3354, 3355, 3357, 3358, 3359,
    3360, 3364, 3368, 3372, 3380, 3384, 3388, 3400, 3416, 3420, 3444, 3480, 3500, 3528, 3640,
    3780, 4200, 6615, 6685, 6699, 6705, 6713, 6715, 6717, 6719, 6720, 6724, 6732, 6740, 6748,
    6780, 6804, 6860, 7140, 10010, 10045, 10066, 10070, 10073, 10075, 10078, 10079, 10080, 10084,
    10088, 10100, 10108, 10120, 10136, 10220, 10360, 13440, 13441, 13442, 13443, 13445, 13446,
    13447, 13450, 13454, 13455, 13461, 13470, 13475, 13482, 13510, 13545, 13650, 16758, 16779,
    16786, 16793, 16794, 16797, 16798, 16799, 16800, 16804, 16808, 16812, 16824, 16828, 16856,
    16884, 16968, 20125, 20153, 20155, 20159, 20160, 20164, 20180, 20188, 20300, 23490, 23505,
    23510, 23514, 23515, 23517, 23518, 23519, 23520, 23524, 23528, 23532, 23540, 23544, 23560,
    23580, 23640, 26880, 26881, 26883, 26885, 26887, 26895, 26901, 26915, 26985, 30240, 33579,
    33593, 33597, 33599, 33600, 33604, 33612, 33628, 33684, 36960, 40320, 40321, 40322, 40325,
    40327, 40330, 40334, 40355, 40390, 43680, 47025, 47035, 47037, 47039, 47040, 47044, 47052,
    47060, 47100, 50386]

theorem valsI210_1_ok : listOK 210 valsI210_1 = true := by decide +kernel

/-- A part of `valsI210`. -/
def valsI210_2 : List ℕ :=
  [50393, 50398, 50399, 50400, 50404, 50408, 50428, 50456, 53760, 57120, 60480, 63840, 67201,
    67202, 67203, 67206, 67207, 67214, 67221, 67242, 70550, 70555, 70558, 70559, 70564, 70568,
    70580, 70600, 73920, 77280, 80641, 80645, 80647, 80675, 84000, 87360, 90720, 94081, 94082,
    94083, 94085, 94086, 94090, 94095, 94110, 97440, 100793, 100799, 100804, 100828, 104160,
    110880, 117594, 117597, 117598, 117599, 117604, 117608, 117612, 117624, 120960, 124320,
    127680, 131040]

theorem valsI210_2_ok : listOK 210 valsI210_2 = true := by decide +kernel

/-- A part of `valsI210`. -/
def valsI210_3 : List ℕ :=
  [134401, 134403, 134407, 134421, 137760, 141115, 141119, 141124, 141140, 144480, 154560, 157920,
    171360, 178080, 184800, 188161, 188163, 188165, 188175, 194880, 198240, 201601, 201602,
    201607, 201614, 221760, 235197, 235199, 235204, 235212, 238560, 245280, 248640, 265440,
    275520, 278880, 282241, 282242, 282245, 282250, 325920, 339360, 352798, 352799, 352804]

theorem valsI210_3_ok : listOK 210 valsI210_3 = true := by decide +kernel

/-- A part of `valsI210`. -/
def valsI210_4 : List ℕ :=
  [352808, 356160, 359520, 379680, 399840, 403201, 403207, 450240, 460320, 463680, 467040, 470401,
    470402, 470403, 470406, 547680, 561120, 564481, 564485, 692160, 705599, 705604, 708960,
    930720, 937440, 940801, 940803, 1404480]

theorem valsI210_4_ok : listOK 210 valsI210_4 = true := by decide +kernel

/-- A part of `valsI210`. -/
def valsI210_5 : List ℕ :=
  [1407840, 1411201, 1411202, 2819040, 2822401]

theorem valsI210_5_ok : listOK 210 valsI210_5 = true := by decide +kernel

/-- The absolute values of the integers of `patI 210`. -/
def valsI210 : List ℕ := valsI210_1 ++ valsI210_2 ++ valsI210_3 ++ valsI210_4 ++ valsI210_5

theorem valsI210_ok : listOK 210 valsI210 = true :=
  listOK_append (listOK_append (listOK_append (listOK_append valsI210_1_ok valsI210_2_ok)
    valsI210_3_ok) valsI210_4_ok) valsI210_5_ok

theorem patB210 : patB 210 valsI210 = true := by decide +kernel

/-- For a divisor `g` of `210`: a divisor `e` of an integer of `patI g` satisfies `chkI g`. -/
theorem chkI_of_dvd {g : ℕ} (hg : g ∈ divisors210) {d1 d2 : ℕ} (hd : d1 * d2 ∣ g) {x : ℤ}
    (hx : x ∈ patI g d1 d2) {e : ℕ} (he : e ∣ x.natAbs) : chkI g e = true := by
  have hc : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 5 ∨ g = 6 ∨ g = 7 ∨ g = 10 ∨ g = 14 ∨ g = 15 ∨ g = 21 ∨
      g = 30 ∨ g = 35 ∨ g = 42 ∨ g = 70 ∨ g = 105 ∨ g = 210 := by
    simpa [divisors210] using hg
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact chk_of_lists (by decide) patB1 valsI1_ok hd hx he
  · exact chk_of_lists (by decide) patB2 valsI2_ok hd hx he
  · exact chk_of_lists (by decide) patB3 valsI3_ok hd hx he
  · exact chk_of_lists (by decide) patB5 valsI5_ok hd hx he
  · exact chk_of_lists (by decide) patB6 valsI6_ok hd hx he
  · exact chk_of_lists (by decide) patB7 valsI7_ok hd hx he
  · exact chk_of_lists (by decide) patB10 valsI10_ok hd hx he
  · exact chk_of_lists (by decide) patB14 valsI14_ok hd hx he
  · exact chk_of_lists (by decide) patB15 valsI15_ok hd hx he
  · exact chk_of_lists (by decide) patB21 valsI21_ok hd hx he
  · exact chk_of_lists (by decide) patB30 valsI30_ok hd hx he
  · exact chk_of_lists (by decide) patB35 valsI35_ok hd hx he
  · exact chk_of_lists (by decide) patB42 valsI42_ok hd hx he
  · exact chk_of_lists (by decide) patB70 valsI70_ok hd hx he
  · exact chk_of_lists (by decide) patB105 valsI105_ok hd hx he
  · exact chk_of_lists (by decide) patB210 valsI210_ok hd hx he

/-- Outside `excIc`, the shift divides none of the integers of `patI g`. -/
theorem goodAt_of {e h : ℕ} (he : e % 4 = 3) (hh : h ∈ mordellList) (hexc : (e, h) ∉ excIc) :
    GoodAt e (gI (e % 840) h) := by
  obtain ⟨g, hg⟩ : ∃ g, g = gI (e % 840) h := ⟨_, rfl⟩
  rw [← hg]
  have hgmem : g ∈ divisors210 := by
    rw [hg]
    exact gI_mem _ _
  intro d1 d2 hd x hx hdvd
  have hc := chkI_of_dvd hgmem hd hx hdvd
  unfold chkI at hc
  exact hexc (of_decide_eq_true hc he h hh hg.symm)

/-- Type I on a single class: at every pair `(e, h)` outside `excIc`, some `n ≡ h (mod 840)`
has a tested number that fails the test while its square passes. -/
theorem classI_strong_generic (e h : ℕ) (he : e % 4 = 3) (hh : h ∈ mordellList)
    (hexc : (e, h) ∉ excIc) :
    ∃ n, n % 840 = h ∧ Passes e (((e * n + 1) / 4) ^ 2) ∧ ¬ Passes e ((e * n + 1) / 4) := by
  have he11 : 11 ≤ e := by
    apply Nat.le_of_not_lt
    intro hlt
    have hsmall : ∀ h ∈ mordellList, (3, h) ∈ excIc ∧ (7, h) ∈ excIc := by decide +kernel
    have h37 : e = 3 ∨ e = 7 := by omega
    rcases h37 with rfl | rfl
    · exact hexc (hsmall h hh).1
    · exact hexc (hsmall h hh).2
  exact classI_construction e h he he11 hh (goodAt_of he hh hexc)

end ErdosStrausExactness

#print axioms ErdosStrausExactness.classI_construction
#print axioms ErdosStrausExactness.classI_strong_generic

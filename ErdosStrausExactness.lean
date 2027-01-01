module

public import Mathlib

@[expose] public section

/-!
# Exactness of the divisor test at the moduli 3, 7 and 15

For a modulus `e` and a positive integer `N`, the divisor test `Passes e N` asks for `u, v ≥ 1`
with `u * v ∣ N` and `e ∣ u + v`. Applied to `N = (n + e)/4` and to `N = (e n + 1)/4` it is the
test behind the classical Type II and Type I constructions for `4/n = 1/x + 1/y + 1/z` at the
shift `e` (Aigner 1964; Elsholtz–Tao, Propositions 2.3 and 2.7; Dahan's `K_II(e)` and `K_I(e)`).

For `n` in Mordell's six classes modulo 840 we prove that at `e = 3, 7, 15`, for both numbers,
the test passes exactly when `N` has a prime factor in the residue classes modulo `e` on which
the Jacobi symbol modulo `e` is `-1`:

* `e = 3`: a prime factor `≡ 2 (mod 3)`;
* `e = 7`: a prime factor `≡ 3, 5, 6 (mod 7)`;
* `e = 15`: a prime factor `≡ 7, 11, 13, 14 (mod 15)`.

The statements use only the residue of `n` modulo 840, not that `n` is prime.
-/

set_option maxHeartbeats 1000000

namespace ErdosStrausExactness

/-- The divisor test at the modulus `e` applied to `N`. -/
def Passes (e N : ℕ) : Prop :=
  ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u * v ∣ N ∧ e ∣ u + v

/-- Mordell's six residue classes modulo 840 that his identities leave open. -/
def MordellClass (n : ℕ) : Prop :=
  n % 840 = 1 ∨ n % 840 = 121 ∨ n % 840 = 169 ∨ n % 840 = 289 ∨ n % 840 = 361 ∨ n % 840 = 529

theorem passes_of {e N : ℕ} (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (huv : u * v ∣ N)
    (he : e ∣ u + v) : Passes e N :=
  ⟨u, v, hu, hv, huv, he⟩

/-- If every prime factor of `n > 0` has its residue modulo `e` in a set `T` of residues that
contains `1 % e` and is closed under multiplication modulo `e`, then so does `n`. -/
theorem residue_of_prime_factors (e : ℕ) (T : ℕ → Prop) (h1 : T (1 % e))
    (hmul : ∀ a b, T a → T b → T (a * b % e)) :
    ∀ n, 0 < n → (∀ q, q.Prime → q ∣ n → T (q % e)) → T (n % e) := by
  suffices H : ∀ k n, n ≤ k → 0 < n → (∀ q, q.Prime → q ∣ n → T (q % e)) → T (n % e) by
    intro n
    exact H n n le_rfl
  intro k
  induction k with
  | zero =>
    intro n hnk hn _
    exfalso
    omega
  | succ k ih =>
    intro n hnk hn hq
    by_cases h1n : n = 1
    · subst h1n
      exact h1
    · obtain ⟨q, hqp, m, rfl⟩ := Nat.exists_prime_and_dvd h1n
      have hq2 := hqp.two_le
      have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      have h2m : 2 * m ≤ q * m := Nat.mul_le_mul hq2 (le_refl m)
      have hmk : m ≤ k := by omega
      have hTm : T (m % e) :=
        ih m hmk hm (fun r hr hrm => hq r hr (Dvd.dvd.mul_left hrm q))
      have hTq : T (q % e) := hq q hqp (dvd_mul_right q m)
      rw [Nat.mul_mod]
      exact hmul _ _ hTq hTm

/-- The test fails when every prime factor of `N` lies in a multiplicatively closed set of
residues containing no two residues that add up to `0` modulo `e`. -/
theorem not_passes_of_residues (e N : ℕ) (T : ℕ → Prop) (h1 : T (1 % e))
    (hmul : ∀ a b, T a → T b → T (a * b % e))
    (hsum : ∀ a b, T a → T b → (a + b) % e ≠ 0)
    (hN : ∀ q, q.Prime → q ∣ N → T (q % e)) : ¬ Passes e N := by
  rintro ⟨u, v, hu, hv, huv, he⟩
  have hTu : T (u % e) := residue_of_prime_factors e T h1 hmul u hu
    (fun q hq hqu => hN q hq (dvd_trans hqu (dvd_trans (dvd_mul_right u v) huv)))
  have hTv : T (v % e) := residue_of_prime_factors e T h1 hmul v hv
    (fun q hq hqv => hN q hq (dvd_trans hqv (dvd_trans (dvd_mul_left v u) huv)))
  apply hsum _ _ hTu hTv
  rw [← Nat.add_mod]
  exact Nat.mod_eq_zero_of_dvd he

/-! ## The modulus 3 -/

theorem exact_three (N : ℕ) (h3 : ¬ 3 ∣ N) :
    Passes 3 N ↔ ∃ q, q.Prime ∧ q ∣ N ∧ q % 3 = 2 := by
  constructor
  · intro hP
    by_contra hno
    push Not at hno
    refine not_passes_of_residues 3 N (fun x => x = 1) (by norm_num) ?_ ?_ ?_ hP
    · rintro a b (rfl : a = 1) (rfl : b = 1)
      norm_num
    · rintro a b (rfl : a = 1) (rfl : b = 1)
      norm_num
    · intro q hq hqN
      have hq3 : ¬ 3 ∣ q := fun h => h3 (dvd_trans h hqN)
      have hq2 := hno q hq hqN
      show q % 3 = 1
      omega
  · rintro ⟨q, hq, hqN, hq2⟩
    exact passes_of 1 q (by norm_num) hq.pos (by simpa using hqN) (by omega)

/-! ## The modulus 7 -/

theorem exact_seven (N : ℕ) (h7 : ¬ 7 ∣ N) (h2 : 2 ∣ N) :
    Passes 7 N ↔ ∃ q, q.Prime ∧ q ∣ N ∧ (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) := by
  constructor
  · intro hP
    by_contra hno
    push Not at hno
    refine not_passes_of_residues 7 N (fun x => x = 1 ∨ x = 2 ∨ x = 4) (by norm_num)
      ?_ ?_ ?_ hP
    · rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;> norm_num
    · rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;> norm_num
    · intro q hq hqN
      have hq7 : ¬ 7 ∣ q := fun h => h7 (dvd_trans h hqN)
      have hq' := hno q hq hqN
      show q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4
      omega
  · rintro ⟨q, hq, hqN, hres⟩
    have hq2 : q ≠ 2 := by omega
    have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
    have h2q : 2 * q ∣ N := hcop.mul_dvd_of_dvd_of_dvd h2 hqN
    rcases hres with h3' | h5' | h6'
    · -- the pair (1, 2q), since 1 + 2 * 3 = 7
      exact passes_of 1 (2 * q) (by norm_num) (mul_pos (by norm_num) hq.pos)
        (by simpa using h2q) (by omega)
    · -- the pair (2, q), since 2 + 5 = 7
      exact passes_of 2 q (by norm_num) hq.pos h2q (by omega)
    · -- the pair (1, q), since 1 + 6 = 7
      exact passes_of 1 q (by norm_num) hq.pos (by simpa using hqN) (by omega)

/-! ## The modulus 15 -/

/-- A prime factor `≡ 7, 13, 14 (mod 15)` of an even `N` gives the pair `(1, 2q)`, `(2, q)` or
`(1, q)`. -/
theorem passes_fifteen_of_7_13_14 (N : ℕ) (h2 : 2 ∣ N) (q : ℕ) (hq : q.Prime) (hqN : q ∣ N)
    (h : q % 15 = 7 ∨ q % 15 = 13 ∨ q % 15 = 14) : Passes 15 N := by
  have hq2 : q ≠ 2 := by omega
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  have h2q : 2 * q ∣ N := hcop.mul_dvd_of_dvd_of_dvd h2 hqN
  rcases h with h7 | h13 | h14
  · exact passes_of 1 (2 * q) (by norm_num) (mul_pos (by norm_num) hq.pos)
      (by simpa using h2q) (by omega)
  · exact passes_of 2 q (by norm_num) hq.pos h2q (by omega)
  · exact passes_of 1 q (by norm_num) hq.pos (by simpa using hqN) (by omega)

/-- Sufficiency at the modulus 15. A prime factor `q ≡ 11 (mod 15)` is the delicate case: if
`4 ∣ N` the pair `(1, 4q)` works; otherwise `N = 2m` with `m` odd and `m ≡ 2, 8 (mod 15)`, and
when no prime factor is `≡ 7, 13, 14 (mod 15)` some prime factor `r ≡ 2, 8 (mod 15)` of `m`
exists, giving the pair `(1, 2qr)` or `(2, qr)`. -/
theorem passes_fifteen_of_red (N : ℕ) (h3 : ¬ 3 ∣ N) (h5 : ¬ 5 ∣ N) (h2 : 2 ∣ N)
    (h14 : N % 15 = 1 ∨ N % 15 = 4) (q : ℕ) (hq : q.Prime) (hqN : q ∣ N)
    (hred : q % 15 = 7 ∨ q % 15 = 11 ∨ q % 15 = 13 ∨ q % 15 = 14) : Passes 15 N := by
  by_cases hother : ∃ q', q'.Prime ∧ q' ∣ N ∧ (q' % 15 = 7 ∨ q' % 15 = 13 ∨ q' % 15 = 14)
  · obtain ⟨q', hq', hq'N, h'⟩ := hother
    exact passes_fifteen_of_7_13_14 N h2 q' hq' hq'N h'
  push Not at hother
  have h11 : q % 15 = 11 := by
    have := hother q hq hqN
    omega
  have hq2 : q ≠ 2 := by omega
  have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  by_cases h4 : 4 ∣ N
  · have hnd : ¬ q ∣ 4 := fun h => by
      have := Nat.le_of_dvd (by norm_num) h
      omega
    have hq4 : Nat.Coprime 4 q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnd).symm
    have h4q : 4 * q ∣ N := hq4.mul_dvd_of_dvd_of_dvd h4 hqN
    -- the pair (1, 4q), since 1 + 4 * 11 = 45
    exact passes_of 1 (4 * q) (by norm_num) (mul_pos (by norm_num) hq.pos)
      (by simpa using h4q) (by omega)
  · obtain ⟨m, hNm⟩ : ∃ m, N = 2 * m := ⟨N / 2, by omega⟩
    have hm_odd : ¬ 2 ∣ m := by omega
    have hm_pos : 0 < m := by omega
    have hm_res : m % 15 = 2 ∨ m % 15 = 8 := by omega
    have hmN : m ∣ N := by
      rw [hNm]
      exact dvd_mul_left m 2
    obtain ⟨r, hr, hrm, hr28⟩ : ∃ r, r.Prime ∧ r ∣ m ∧ (r % 15 = 2 ∨ r % 15 = 8) := by
      by_contra hno
      push Not at hno
      have key : m % 15 = 1 ∨ m % 15 = 4 ∨ m % 15 = 11 ∨ m % 15 = 14 :=
        residue_of_prime_factors 15 (fun x => x = 1 ∨ x = 4 ∨ x = 11 ∨ x = 14) (by norm_num)
          (by rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> norm_num)
          m hm_pos (by
            intro r hr hrm
            have hrN : r ∣ N := dvd_trans hrm hmN
            have hr3 : ¬ 3 ∣ r := fun h => h3 (dvd_trans h hrN)
            have hr5 : ¬ 5 ∣ r := fun h => h5 (dvd_trans h hrN)
            have hA := hother r hr hrN
            have hB := hno r hr hrm
            show r % 15 = 1 ∨ r % 15 = 4 ∨ r % 15 = 11 ∨ r % 15 = 14
            omega)
      omega
    have hrN : r ∣ N := dvd_trans hrm hmN
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact hm_odd hrm
    have hqr : q ≠ r := by omega
    have hnd2q : ¬ r ∣ 2 * q := by
      intro h
      rcases (Nat.Prime.dvd_mul hr).mp h with h' | h'
      · have := Nat.le_of_dvd (by norm_num) h'
        have := hr.two_le
        omega
      · exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h').symm
    have hcop2qr : Nat.Coprime (2 * q) r :=
      ((Nat.Prime.coprime_iff_not_dvd hr).mpr hnd2q).symm
    have h2qN : 2 * q ∣ N := hcop2q.mul_dvd_of_dvd_of_dvd h2 hqN
    have h2qrN : 2 * q * r ∣ N := hcop2qr.mul_dvd_of_dvd_of_dvd h2qN hrN
    have hq' : Nat.ModEq 15 q 11 := by
      unfold Nat.ModEq
      omega
    rcases hr28 with hr2' | hr8
    · -- the pair (1, 2qr), since 1 + 2 * 11 * 2 = 45
      have hr' : Nat.ModEq 15 r 2 := by
        unfold Nat.ModEq
        omega
      have hs : Nat.ModEq 15 (1 + 2 * q * r) (1 + 2 * 11 * 2) :=
        Nat.ModEq.add_left 1 (Nat.ModEq.mul (Nat.ModEq.mul_left 2 hq') hr')
      have h0 : Nat.ModEq 15 (1 + 2 * 11 * 2) 0 := by decide
      exact passes_of 1 (2 * q * r) (by norm_num) (mul_pos (mul_pos (by norm_num) hq.pos) hr.pos)
        (by simpa using h2qrN) (Nat.modEq_zero_iff_dvd.mp (hs.trans h0))
    · -- the pair (2, qr), since 2 + 11 * 8 = 90
      have hr' : Nat.ModEq 15 r 8 := by
        unfold Nat.ModEq
        omega
      have hs : Nat.ModEq 15 (2 + q * r) (2 + 11 * 8) :=
        Nat.ModEq.add_left 2 (Nat.ModEq.mul hq' hr')
      have h0 : Nat.ModEq 15 (2 + 11 * 8) 0 := by decide
      exact passes_of 2 (q * r) (by norm_num) (mul_pos hq.pos hr.pos)
        (by rw [← mul_assoc]; exact h2qrN) (Nat.modEq_zero_iff_dvd.mp (hs.trans h0))

theorem exact_fifteen (N : ℕ) (h3 : ¬ 3 ∣ N) (h5 : ¬ 5 ∣ N) (h2 : 2 ∣ N)
    (h14 : N % 15 = 1 ∨ N % 15 = 4) :
    Passes 15 N ↔
      ∃ q, q.Prime ∧ q ∣ N ∧ (q % 15 = 7 ∨ q % 15 = 11 ∨ q % 15 = 13 ∨ q % 15 = 14) := by
  constructor
  · intro hP
    by_contra hno
    push Not at hno
    refine not_passes_of_residues 15 N (fun x => x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8) (by norm_num)
      ?_ ?_ ?_ hP
    · rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> norm_num
    · rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> norm_num
    · intro q hq hqN
      have hq3 : ¬ 3 ∣ q := fun h => h3 (dvd_trans h hqN)
      have hq5 : ¬ 5 ∣ q := fun h => h5 (dvd_trans h hqN)
      have hq' := hno q hq hqN
      show q % 15 = 1 ∨ q % 15 = 2 ∨ q % 15 = 4 ∨ q % 15 = 8
      omega
  · rintro ⟨q, hq, hqN, hred⟩
    exact passes_fifteen_of_red N h3 h5 h2 h14 q hq hqN hred

/-! ## The two numbers for `n` in Mordell's classes -/

/-- Type II at `e = 3`: `(n + 3)/4` passes iff it has a prime factor `≡ 2 (mod 3)`. -/
theorem typeII_three (n : ℕ) (hn : MordellClass n) :
    Passes 3 ((n + 3) / 4) ↔ ∃ q, q.Prime ∧ q ∣ (n + 3) / 4 ∧ q % 3 = 2 := by
  unfold MordellClass at hn
  apply exact_three
  rcases hn with h | h | h | h | h | h <;> omega

/-- Type I at `e = 3`: `(3n + 1)/4` passes iff it has a prime factor `≡ 2 (mod 3)`. -/
theorem typeI_three (n : ℕ) (hn : MordellClass n) :
    Passes 3 ((3 * n + 1) / 4) ↔ ∃ q, q.Prime ∧ q ∣ (3 * n + 1) / 4 ∧ q % 3 = 2 := by
  unfold MordellClass at hn
  apply exact_three
  rcases hn with h | h | h | h | h | h <;> omega

/-- Type II at `e = 7`: `(n + 7)/4` passes iff it has a prime factor `≡ 3, 5, 6 (mod 7)`. -/
theorem typeII_seven (n : ℕ) (hn : MordellClass n) :
    Passes 7 ((n + 7) / 4) ↔
      ∃ q, q.Prime ∧ q ∣ (n + 7) / 4 ∧ (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) := by
  unfold MordellClass at hn
  apply exact_seven
  all_goals rcases hn with h | h | h | h | h | h <;> omega

/-- Type I at `e = 7`: `(7n + 1)/4` passes iff it has a prime factor `≡ 3, 5, 6 (mod 7)`. -/
theorem typeI_seven (n : ℕ) (hn : MordellClass n) :
    Passes 7 ((7 * n + 1) / 4) ↔
      ∃ q, q.Prime ∧ q ∣ (7 * n + 1) / 4 ∧ (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) := by
  unfold MordellClass at hn
  apply exact_seven
  all_goals rcases hn with h | h | h | h | h | h <;> omega

/-- Type II at `e = 15`: `(n + 15)/4` passes iff it has a prime factor
`≡ 7, 11, 13, 14 (mod 15)`. -/
theorem typeII_fifteen (n : ℕ) (hn : MordellClass n) :
    Passes 15 ((n + 15) / 4) ↔
      ∃ q, q.Prime ∧ q ∣ (n + 15) / 4 ∧
        (q % 15 = 7 ∨ q % 15 = 11 ∨ q % 15 = 13 ∨ q % 15 = 14) := by
  unfold MordellClass at hn
  apply exact_fifteen
  all_goals rcases hn with h | h | h | h | h | h <;> omega

/-- Type I at `e = 15`: `(15n + 1)/4` passes iff it has a prime factor
`≡ 7, 11, 13, 14 (mod 15)`. -/
theorem typeI_fifteen (n : ℕ) (hn : MordellClass n) :
    Passes 15 ((15 * n + 1) / 4) ↔
      ∃ q, q.Prime ∧ q ∣ (15 * n + 1) / 4 ∧
        (q % 15 = 7 ∨ q % 15 = 11 ∨ q % 15 = 13 ∨ q % 15 = 14) := by
  unfold MordellClass at hn
  apply exact_fifteen
  all_goals rcases hn with h | h | h | h | h | h <;> omega

end ErdosStrausExactness

#print axioms ErdosStrausExactness.typeII_three
#print axioms ErdosStrausExactness.typeI_three
#print axioms ErdosStrausExactness.typeII_seven
#print axioms ErdosStrausExactness.typeI_seven
#print axioms ErdosStrausExactness.typeII_fifteen
#print axioms ErdosStrausExactness.typeI_fifteen

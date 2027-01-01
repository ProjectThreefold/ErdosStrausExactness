module

public import ExactByClass
public import JacobiNecessary

@[expose] public section

/-!
# Exactness on single classes: Type I pairs that use the cofactor

`ExactByClass.lean` treats the pairs of a shift `e` and a class modulo 840 at which the forced
divisor `g` of the tested number gives every quadratic residue modulo `e`. At five further pairs,
all of Type I, the forced divisor gives only a part of the residues, and the Jacobi rule still
decides the test:

* `e = 31`, `g = 10`: the classes 169 and 529;
* `e = 47`, `g = 42`: the classes 361 and 529;
* `e = 59`, `g = 105`: the class 121.

The Type I number `N = (e n + 1)/4` satisfies `4 N ≡ 1 (mod e)`, so the residue of `N` is known.
Let `q` be a prime factor of `N` that is a non-residue modulo `e`. Either `q d₁ + d₂ ≡ 0` for a
divisor pair `(d₁, d₂)` of `g`, or the cofactor `M = N / (g q)`, whose residue is then known as
well, satisfies `M d₁ + d₂ ≡ 0` for such a pair. In both cases the test passes. The converse is
`jacobiRule_of_passes`.
-/

set_option maxHeartbeats 4000000

namespace ErdosStrausExactness

/-! ## The modulus 31 with the forced divisor 10 -/

/-- For `N ≡ 8 (mod 31)` divisible by 10, a prime factor of `N` that is a quadratic
non-residue modulo 31 makes the test at the modulus 31 pass. -/
theorem passesI_thirtyone (N : ℕ) (hg : 10 ∣ N) (hN : N % 31 = 8) (q : ℕ) (hq : q.Prime)
    (hqN : q ∣ N)
    (hres : q % 31 = 3 ∨ q % 31 = 6 ∨ q % 31 = 11 ∨ q % 31 = 12 ∨ q % 31 = 13 ∨ q % 31 = 15 ∨
      q % 31 = 17 ∨ q % 31 = 21 ∨ q % 31 = 22 ∨ q % 31 = 23 ∨ q % 31 = 24 ∨ q % 31 = 26 ∨
      q % 31 = 27 ∨ q % 31 = 29 ∨ q % 31 = 30) :
    Passes 31 N := by
  have hq2 : 2 ≤ q := hq.two_le
  have hcop : Nat.Coprime q 10 := by
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    intro hd
    have hle : q ≤ 10 := Nat.le_of_dvd (by norm_num) hd
    interval_cases q <;> omega
  obtain ⟨M, hM⟩ := hcop.mul_dvd_of_dvd_of_dvd hqN hg
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0, Nat.mul_zero] at hM
      omega
    · exact h0
  have hN' : N = q * (10 * M) := by rw [hM, mul_assoc]
  have hmod : q * (10 * M) % 31 = q % 31 * (10 * M % 31) % 31 :=
    Nat.mul_mod q (10 * M) 31
  rw [← hN', hN] at hmod
  rcases hres with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · -- 3 * 10 + 1 = 31 = 31 * 1
    exact passes_of_seed (e := 31) (d1 := 10) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 1 (by norm_num)) (by omega)
  · -- 6 * 5 + 1 = 31 = 31 * 1
    exact passes_of_seed (e := 31) (d1 := 5) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 2 (by norm_num)) (by omega)
  · -- the cofactor: M ≡ 26 (mod 31) and 26 * 1 + 5 = 31 = 31 * 1
    rw [h] at hmod
    exact passes_of (M * 1) 5 (by omega) (by norm_num)
      (Dvd.intro (q * 2) (by rw [hM]; ring)) (by omega)
  · -- 12 * 5 + 2 = 62 = 31 * 2
    exact passes_of_seed (e := 31) (d1 := 5) (d2 := 2) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 1 (by norm_num)) (by omega)
  · -- 13 * 2 + 5 = 31 = 31 * 1
    exact passes_of_seed (e := 31) (d1 := 2) (d2 := 5) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 1 (by norm_num)) (by omega)
  · -- 15 * 2 + 1 = 31 = 31 * 1
    exact passes_of_seed (e := 31) (d1 := 2) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 5 (by norm_num)) (by omega)
  · -- the cofactor: M ≡ 15 (mod 31) and 15 * 2 + 1 = 31 = 31 * 1
    rw [h] at hmod
    exact passes_of (M * 2) 1 (by omega) (by norm_num)
      (Dvd.intro (q * 5) (by rw [hM]; ring)) (by omega)
  · -- 21 * 1 + 10 = 31 = 31 * 1
    exact passes_of_seed (e := 31) (d1 := 1) (d2 := 10) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 1 (by norm_num)) (by omega)
  · -- the cofactor: M ≡ 13 (mod 31) and 13 * 2 + 5 = 31 = 31 * 1
    rw [h] at hmod
    exact passes_of (M * 2) 5 (by omega) (by norm_num)
      (Dvd.intro (q * 1) (by rw [hM]; ring)) (by omega)
  · -- the cofactor: M ≡ 3 (mod 31) and 3 * 10 + 1 = 31 = 31 * 1
    rw [h] at hmod
    exact passes_of (M * 10) 1 (by omega) (by norm_num)
      (Dvd.intro (q * 1) (by rw [hM]; ring)) (by omega)
  · -- the cofactor: M ≡ 30 (mod 31) and 30 * 1 + 1 = 31 = 31 * 1
    rw [h] at hmod
    exact passes_of (M * 1) 1 (by omega) (by norm_num)
      (Dvd.intro (q * 10) (by rw [hM]; ring)) (by omega)
  · -- 26 * 1 + 5 = 31 = 31 * 1
    exact passes_of_seed (e := 31) (d1 := 1) (d2 := 5) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 2 (by norm_num)) (by omega)
  · -- the cofactor: M ≡ 6 (mod 31) and 6 * 5 + 1 = 31 = 31 * 1
    rw [h] at hmod
    exact passes_of (M * 5) 1 (by omega) (by norm_num)
      (Dvd.intro (q * 2) (by rw [hM]; ring)) (by omega)
  · -- 29 * 1 + 2 = 31 = 31 * 1
    exact passes_of_seed (e := 31) (d1 := 1) (d2 := 2) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 5 (by norm_num)) (by omega)
  · -- 30 * 1 + 1 = 31 = 31 * 1
    exact passes_of_seed (e := 31) (d1 := 1) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 10 (by norm_num)) (by omega)

/-- For `N ≡ 8 (mod 31)` divisible by 10, the test at the modulus 31 passes exactly
when `N` has a prime factor that is a quadratic non-residue modulo 31. -/
theorem exactI_thirtyone (N : ℕ) (hg : 10 ∣ N) (hN : N % 31 = 8) :
    Passes 31 N ↔ ∃ q, q.Prime ∧ q ∣ N ∧
      (q % 31 = 3 ∨ q % 31 = 6 ∨ q % 31 = 11 ∨ q % 31 = 12 ∨ q % 31 = 13 ∨ q % 31 = 15 ∨
        q % 31 = 17 ∨ q % 31 = 21 ∨ q % 31 = 22 ∨ q % 31 = 23 ∨ q % 31 = 24 ∨ q % 31 = 26 ∨
        q % 31 = 27 ∨ q % 31 = 29 ∨ q % 31 = 30) := by
  constructor
  · intro hP
    have hp : Nat.Prime 31 := by norm_num
    have hcop : Nat.Coprime N 31 :=
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr (by omega)).symm
    obtain ⟨q, hq, hqN, hJ⟩ := jacobiRule_of_passes (by norm_num) hcop hP
    exact ⟨q, hq, hqN, (jacobi_thirtyone_iff q).mp hJ⟩
  · rintro ⟨q, hq, hqN, hres⟩
    exact passesI_thirtyone N hg hN q hq hqN hres

/-- Type I at `e = 31` on the classes 169 and 529 modulo 840: `(31 n + 1)/4` passes exactly when
it has a prime factor that is a non-residue modulo 31. -/
theorem typeI_thirtyone_cofactor (n : ℕ) (hn : n % 840 = 169 ∨ n % 840 = 529) :
    Passes 31 ((31 * n + 1) / 4) ↔ ∃ q, q.Prime ∧ q ∣ (31 * n + 1) / 4 ∧
      (q % 31 = 3 ∨ q % 31 = 6 ∨ q % 31 = 11 ∨ q % 31 = 12 ∨ q % 31 = 13 ∨ q % 31 = 15 ∨
        q % 31 = 17 ∨ q % 31 = 21 ∨ q % 31 = 22 ∨ q % 31 = 23 ∨ q % 31 = 24 ∨ q % 31 = 26 ∨
        q % 31 = 27 ∨ q % 31 = 29 ∨ q % 31 = 30) := by
  apply exactI_thirtyone
  all_goals rcases hn with h | h <;> omega

/-- Type I at `e = 31` on the classes 169 and 529, stated with the Jacobi rule. -/
theorem typeI_thirtyone_cofactor_jacobi (n : ℕ) (hn : n % 840 = 169 ∨ n % 840 = 529) :
    Passes 31 ((31 * n + 1) / 4) ↔ JacobiRule 31 ((31 * n + 1) / 4) := by
  rw [typeI_thirtyone_cofactor n hn, JacobiRule]
  exact exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ =>
    (jacobi_thirtyone_iff q).symm

/-! ## The modulus 47 with the forced divisor 42 -/

/-- For `N ≡ 12 (mod 47)` divisible by 42, a prime factor of `N` that is a quadratic
non-residue modulo 47 makes the test at the modulus 47 pass. -/
theorem passesI_fortyseven (N : ℕ) (hg : 42 ∣ N) (hN : N % 47 = 12) (q : ℕ) (hq : q.Prime)
    (hqN : q ∣ N)
    (hres : q % 47 = 5 ∨ q % 47 = 10 ∨ q % 47 = 11 ∨ q % 47 = 13 ∨ q % 47 = 15 ∨ q % 47 = 19 ∨
      q % 47 = 20 ∨ q % 47 = 22 ∨ q % 47 = 23 ∨ q % 47 = 26 ∨ q % 47 = 29 ∨ q % 47 = 30 ∨
      q % 47 = 31 ∨ q % 47 = 33 ∨ q % 47 = 35 ∨ q % 47 = 38 ∨ q % 47 = 39 ∨ q % 47 = 40 ∨
      q % 47 = 41 ∨ q % 47 = 43 ∨ q % 47 = 44 ∨ q % 47 = 45 ∨ q % 47 = 46) :
    Passes 47 N := by
  have hq2 : 2 ≤ q := hq.two_le
  have hcop : Nat.Coprime q 42 := by
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    intro hd
    have hle : q ≤ 42 := Nat.le_of_dvd (by norm_num) hd
    interval_cases q <;> omega
  obtain ⟨M, hM⟩ := hcop.mul_dvd_of_dvd_of_dvd hqN hg
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0, Nat.mul_zero] at hM
      omega
    · exact h0
  have hN' : N = q * (42 * M) := by rw [hM, mul_assoc]
  have hmod : q * (42 * M) % 47 = q % 47 * (42 * M % 47) % 47 :=
    Nat.mul_mod q (42 * M) 47
  rw [← hN', hN] at hmod
  rcases hres with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h
  · -- 5 * 1 + 42 = 47 = 47 * 1
    exact passes_of_seed (e := 47) (d1 := 1) (d2 := 42) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 1 (by norm_num)) (by omega)
  · -- 10 * 14 + 1 = 141 = 47 * 3
    exact passes_of_seed (e := 47) (d1 := 14) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 3 (by norm_num)) (by omega)
  · -- 11 * 3 + 14 = 47 = 47 * 1
    exact passes_of_seed (e := 47) (d1 := 3) (d2 := 14) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 1 (by norm_num)) (by omega)
  · -- 13 * 7 + 3 = 94 = 47 * 2
    exact passes_of_seed (e := 47) (d1 := 7) (d2 := 3) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 2 (by norm_num)) (by omega)
  · -- 15 * 3 + 2 = 47 = 47 * 1
    exact passes_of_seed (e := 47) (d1 := 3) (d2 := 2) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 7 (by norm_num)) (by omega)
  · -- 19 * 42 + 1 = 799 = 47 * 17
    exact passes_of_seed (e := 47) (d1 := 42) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 1 (by norm_num)) (by omega)
  · -- 20 * 7 + 1 = 141 = 47 * 3
    exact passes_of_seed (e := 47) (d1 := 7) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 6 (by norm_num)) (by omega)
  · -- 22 * 2 + 3 = 47 = 47 * 1
    exact passes_of_seed (e := 47) (d1 := 2) (d2 := 3) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 7 (by norm_num)) (by omega)
  · -- 23 * 2 + 1 = 47 = 47 * 1
    exact passes_of_seed (e := 47) (d1 := 2) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 21 (by norm_num)) (by omega)
  · -- 26 * 1 + 21 = 47 = 47 * 1
    exact passes_of_seed (e := 47) (d1 := 1) (d2 := 21) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 2 (by norm_num)) (by omega)
  · -- 29 * 3 + 7 = 94 = 47 * 2
    exact passes_of_seed (e := 47) (d1 := 3) (d2 := 7) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 2 (by norm_num)) (by omega)
  · -- 30 * 14 + 3 = 423 = 47 * 9
    exact passes_of_seed (e := 47) (d1 := 14) (d2 := 3) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 1 (by norm_num)) (by omega)
  · -- 31 * 3 + 1 = 94 = 47 * 2
    exact passes_of_seed (e := 47) (d1 := 3) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 14 (by norm_num)) (by omega)
  · -- 33 * 1 + 14 = 47 = 47 * 1
    exact passes_of_seed (e := 47) (d1 := 1) (d2 := 14) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 3 (by norm_num)) (by omega)
  · -- the cofactor: M ≡ 19 (mod 47) and 19 * 42 + 1 = 799 = 47 * 17
    rw [h] at hmod
    exact passes_of (M * 42) 1 (by omega) (by norm_num)
      (Dvd.intro (q * 1) (by rw [hM]; ring)) (by omega)
  · -- 38 * 21 + 1 = 799 = 47 * 17
    exact passes_of_seed (e := 47) (d1 := 21) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 2 (by norm_num)) (by omega)
  · -- 39 * 6 + 1 = 235 = 47 * 5
    exact passes_of_seed (e := 47) (d1 := 6) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 7 (by norm_num)) (by omega)
  · -- 40 * 1 + 7 = 47 = 47 * 1
    exact passes_of_seed (e := 47) (d1 := 1) (d2 := 7) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 6 (by norm_num)) (by omega)
  · -- 41 * 1 + 6 = 47 = 47 * 1
    exact passes_of_seed (e := 47) (d1 := 1) (d2 := 6) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 7 (by norm_num)) (by omega)
  · -- the cofactor: M ≡ 10 (mod 47) and 10 * 14 + 1 = 141 = 47 * 3
    rw [h] at hmod
    exact passes_of (M * 14) 1 (by omega) (by norm_num)
      (Dvd.intro (q * 3) (by rw [hM]; ring)) (by omega)
  · -- 44 * 1 + 3 = 47 = 47 * 1
    exact passes_of_seed (e := 47) (d1 := 1) (d2 := 3) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 14 (by norm_num)) (by omega)
  · -- 45 * 1 + 2 = 47 = 47 * 1
    exact passes_of_seed (e := 47) (d1 := 1) (d2 := 2) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 21 (by norm_num)) (by omega)
  · -- 46 * 1 + 1 = 47 = 47 * 1
    exact passes_of_seed (e := 47) (d1 := 1) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 42 (by norm_num)) (by omega)

theorem jacobi_fortyseven_iff (q : ℕ) :
    jacobiSym (q : ℤ) 47 = -1 ↔
      (q % 47 = 5 ∨ q % 47 = 10 ∨ q % 47 = 11 ∨ q % 47 = 13 ∨ q % 47 = 15 ∨ q % 47 = 19 ∨
        q % 47 = 20 ∨ q % 47 = 22 ∨ q % 47 = 23 ∨ q % 47 = 26 ∨ q % 47 = 29 ∨ q % 47 = 30 ∨
        q % 47 = 31 ∨ q % 47 = 33 ∨ q % 47 = 35 ∨ q % 47 = 38 ∨ q % 47 = 39 ∨ q % 47 = 40 ∨
        q % 47 = 41 ∨ q % 47 = 43 ∨ q % 47 = 44 ∨ q % 47 = 45 ∨ q % 47 = 46) := by
  rw [jacobi_natCast_mod]
  have h : q % 47 < 47 := Nat.mod_lt _ (by norm_num)
  generalize q % 47 = a at h ⊢
  interval_cases a <;> norm_num

/-- For `N ≡ 12 (mod 47)` divisible by 42, the test at the modulus 47 passes exactly
when `N` has a prime factor that is a quadratic non-residue modulo 47. -/
theorem exactI_fortyseven (N : ℕ) (hg : 42 ∣ N) (hN : N % 47 = 12) :
    Passes 47 N ↔ ∃ q, q.Prime ∧ q ∣ N ∧
      (q % 47 = 5 ∨ q % 47 = 10 ∨ q % 47 = 11 ∨ q % 47 = 13 ∨ q % 47 = 15 ∨ q % 47 = 19 ∨
        q % 47 = 20 ∨ q % 47 = 22 ∨ q % 47 = 23 ∨ q % 47 = 26 ∨ q % 47 = 29 ∨ q % 47 = 30 ∨
        q % 47 = 31 ∨ q % 47 = 33 ∨ q % 47 = 35 ∨ q % 47 = 38 ∨ q % 47 = 39 ∨ q % 47 = 40 ∨
        q % 47 = 41 ∨ q % 47 = 43 ∨ q % 47 = 44 ∨ q % 47 = 45 ∨ q % 47 = 46) := by
  constructor
  · intro hP
    have hp : Nat.Prime 47 := by norm_num
    have hcop : Nat.Coprime N 47 :=
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr (by omega)).symm
    obtain ⟨q, hq, hqN, hJ⟩ := jacobiRule_of_passes (by norm_num) hcop hP
    exact ⟨q, hq, hqN, (jacobi_fortyseven_iff q).mp hJ⟩
  · rintro ⟨q, hq, hqN, hres⟩
    exact passesI_fortyseven N hg hN q hq hqN hres

/-- Type I at `e = 47` on the classes 361 and 529 modulo 840: `(47 n + 1)/4` passes exactly when
it has a prime factor that is a non-residue modulo 47. -/
theorem typeI_fortyseven_cofactor (n : ℕ) (hn : n % 840 = 361 ∨ n % 840 = 529) :
    Passes 47 ((47 * n + 1) / 4) ↔ ∃ q, q.Prime ∧ q ∣ (47 * n + 1) / 4 ∧
      (q % 47 = 5 ∨ q % 47 = 10 ∨ q % 47 = 11 ∨ q % 47 = 13 ∨ q % 47 = 15 ∨ q % 47 = 19 ∨
        q % 47 = 20 ∨ q % 47 = 22 ∨ q % 47 = 23 ∨ q % 47 = 26 ∨ q % 47 = 29 ∨ q % 47 = 30 ∨
        q % 47 = 31 ∨ q % 47 = 33 ∨ q % 47 = 35 ∨ q % 47 = 38 ∨ q % 47 = 39 ∨ q % 47 = 40 ∨
        q % 47 = 41 ∨ q % 47 = 43 ∨ q % 47 = 44 ∨ q % 47 = 45 ∨ q % 47 = 46) := by
  apply exactI_fortyseven
  all_goals rcases hn with h | h <;> omega

/-- Type I at `e = 47` on the classes 361 and 529, stated with the Jacobi rule. -/
theorem typeI_fortyseven_cofactor_jacobi (n : ℕ) (hn : n % 840 = 361 ∨ n % 840 = 529) :
    Passes 47 ((47 * n + 1) / 4) ↔ JacobiRule 47 ((47 * n + 1) / 4) := by
  rw [typeI_fortyseven_cofactor n hn, JacobiRule]
  exact exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ =>
    (jacobi_fortyseven_iff q).symm

/-! ## The modulus 59 with the forced divisor 105 -/

/-- For `N ≡ 15 (mod 59)` divisible by 105, a prime factor of `N` that is a quadratic
non-residue modulo 59 makes the test at the modulus 59 pass. -/
theorem passesI_fiftynine (N : ℕ) (hg : 105 ∣ N) (hN : N % 59 = 15) (q : ℕ) (hq : q.Prime)
    (hqN : q ∣ N)
    (hres : q % 59 = 2 ∨ q % 59 = 6 ∨ q % 59 = 8 ∨ q % 59 = 10 ∨ q % 59 = 11 ∨ q % 59 = 13 ∨
      q % 59 = 14 ∨ q % 59 = 18 ∨ q % 59 = 23 ∨ q % 59 = 24 ∨ q % 59 = 30 ∨ q % 59 = 31 ∨
      q % 59 = 32 ∨ q % 59 = 33 ∨ q % 59 = 34 ∨ q % 59 = 37 ∨ q % 59 = 38 ∨ q % 59 = 39 ∨
      q % 59 = 40 ∨ q % 59 = 42 ∨ q % 59 = 43 ∨ q % 59 = 44 ∨ q % 59 = 47 ∨ q % 59 = 50 ∨
      q % 59 = 52 ∨ q % 59 = 54 ∨ q % 59 = 55 ∨ q % 59 = 56 ∨ q % 59 = 58) :
    Passes 59 N := by
  have hq2 : 2 ≤ q := hq.two_le
  have hcop : Nat.Coprime q 105 := by
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    intro hd
    have hle : q ≤ 105 := Nat.le_of_dvd (by norm_num) hd
    interval_cases q <;> omega
  obtain ⟨M, hM⟩ := hcop.mul_dvd_of_dvd_of_dvd hqN hg
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0, Nat.mul_zero] at hM
      omega
    · exact h0
  have hN' : N = q * (105 * M) := by rw [hM, mul_assoc]
  have hmod : q * (105 * M) % 59 = q % 59 * (105 * M % 59) % 59 :=
    Nat.mul_mod q (105 * M) 59
  rw [← hN', hN] at hmod
  rcases hres with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h
  · -- the cofactor: M ≡ 38 (mod 59) and 38 * 1 + 21 = 59 = 59 * 1
    rw [h] at hmod
    exact passes_of (M * 1) 21 (by omega) (by norm_num)
      (Dvd.intro (q * 5) (by rw [hM]; ring)) (by omega)
  · -- the cofactor: M ≡ 52 (mod 59) and 52 * 1 + 7 = 59 = 59 * 1
    rw [h] at hmod
    exact passes_of (M * 1) 7 (by omega) (by norm_num)
      (Dvd.intro (q * 15) (by rw [hM]; ring)) (by omega)
  · -- 8 * 7 + 3 = 59 = 59 * 1
    exact passes_of_seed (e := 59) (d1 := 7) (d2 := 3) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 5 (by norm_num)) (by omega)
  · -- the cofactor: M ≡ 43 (mod 59) and 43 * 5 + 21 = 236 = 59 * 4
    rw [h] at hmod
    exact passes_of (M * 5) 21 (by omega) (by norm_num)
      (Dvd.intro (q * 1) (by rw [hM]; ring)) (by omega)
  · -- 11 * 21 + 5 = 236 = 59 * 4
    exact passes_of_seed (e := 59) (d1 := 21) (d2 := 5) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 1 (by norm_num)) (by omega)
  · -- 13 * 1 + 105 = 118 = 59 * 2
    exact passes_of_seed (e := 59) (d1 := 1) (d2 := 105) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 1 (by norm_num)) (by omega)
  · -- 14 * 21 + 1 = 295 = 59 * 5
    exact passes_of_seed (e := 59) (d1 := 21) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 5 (by norm_num)) (by omega)
  · -- 18 * 3 + 5 = 59 = 59 * 1
    exact passes_of_seed (e := 59) (d1 := 3) (d2 := 5) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 7 (by norm_num)) (by omega)
  · -- 23 * 5 + 3 = 118 = 59 * 2
    exact passes_of_seed (e := 59) (d1 := 5) (d2 := 3) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 7 (by norm_num)) (by omega)
  · -- 24 * 1 + 35 = 59 = 59 * 1
    exact passes_of_seed (e := 59) (d1 := 1) (d2 := 35) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 3 (by norm_num)) (by omega)
  · -- the cofactor: M ≡ 34 (mod 59) and 34 * 5 + 7 = 177 = 59 * 3
    rw [h] at hmod
    exact passes_of (M * 5) 7 (by omega) (by norm_num)
      (Dvd.intro (q * 3) (by rw [hM]; ring)) (by omega)
  · -- 31 * 15 + 7 = 472 = 59 * 8
    exact passes_of_seed (e := 59) (d1 := 15) (d2 := 7) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 1 (by norm_num)) (by omega)
  · -- 32 * 35 + 1 = 1121 = 59 * 19
    exact passes_of_seed (e := 59) (d1 := 35) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 3 (by norm_num)) (by omega)
  · -- 33 * 7 + 5 = 236 = 59 * 4
    exact passes_of_seed (e := 59) (d1 := 7) (d2 := 5) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 3 (by norm_num)) (by omega)
  · -- 34 * 5 + 7 = 177 = 59 * 3
    exact passes_of_seed (e := 59) (d1 := 5) (d2 := 7) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 3 (by norm_num)) (by omega)
  · -- 37 * 3 + 7 = 118 = 59 * 2
    exact passes_of_seed (e := 59) (d1 := 3) (d2 := 7) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 5 (by norm_num)) (by omega)
  · -- 38 * 1 + 21 = 59 = 59 * 1
    exact passes_of_seed (e := 59) (d1 := 1) (d2 := 21) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 5 (by norm_num)) (by omega)
  · -- 39 * 3 + 1 = 118 = 59 * 2
    exact passes_of_seed (e := 59) (d1 := 3) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 35 (by norm_num)) (by omega)
  · -- 40 * 7 + 15 = 295 = 59 * 5
    exact passes_of_seed (e := 59) (d1 := 7) (d2 := 15) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 1 (by norm_num)) (by omega)
  · -- 42 * 7 + 1 = 295 = 59 * 5
    exact passes_of_seed (e := 59) (d1 := 7) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 15 (by norm_num)) (by omega)
  · -- 43 * 5 + 21 = 236 = 59 * 4
    exact passes_of_seed (e := 59) (d1 := 5) (d2 := 21) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 1 (by norm_num)) (by omega)
  · -- 44 * 1 + 15 = 59 = 59 * 1
    exact passes_of_seed (e := 59) (d1 := 1) (d2 := 15) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 7 (by norm_num)) (by omega)
  · -- 47 * 5 + 1 = 236 = 59 * 4
    exact passes_of_seed (e := 59) (d1 := 5) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 21 (by norm_num)) (by omega)
  · -- 50 * 105 + 1 = 5251 = 59 * 89
    exact passes_of_seed (e := 59) (d1 := 105) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 1 (by norm_num)) (by omega)
  · -- 52 * 1 + 7 = 59 = 59 * 1
    exact passes_of_seed (e := 59) (d1 := 1) (d2 := 7) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 15 (by norm_num)) (by omega)
  · -- 54 * 1 + 5 = 59 = 59 * 1
    exact passes_of_seed (e := 59) (d1 := 1) (d2 := 5) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 21 (by norm_num)) (by omega)
  · -- 55 * 15 + 1 = 826 = 59 * 14
    exact passes_of_seed (e := 59) (d1 := 15) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 7 (by norm_num)) (by omega)
  · -- 56 * 1 + 3 = 59 = 59 * 1
    exact passes_of_seed (e := 59) (d1 := 1) (d2 := 3) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 35 (by norm_num)) (by omega)
  · -- 58 * 1 + 1 = 59 = 59 * 1
    exact passes_of_seed (e := 59) (d1 := 1) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 105 (by norm_num)) (by omega)

theorem jacobi_fiftynine_iff (q : ℕ) :
    jacobiSym (q : ℤ) 59 = -1 ↔
      (q % 59 = 2 ∨ q % 59 = 6 ∨ q % 59 = 8 ∨ q % 59 = 10 ∨ q % 59 = 11 ∨ q % 59 = 13 ∨
        q % 59 = 14 ∨ q % 59 = 18 ∨ q % 59 = 23 ∨ q % 59 = 24 ∨ q % 59 = 30 ∨ q % 59 = 31 ∨
        q % 59 = 32 ∨ q % 59 = 33 ∨ q % 59 = 34 ∨ q % 59 = 37 ∨ q % 59 = 38 ∨ q % 59 = 39 ∨
        q % 59 = 40 ∨ q % 59 = 42 ∨ q % 59 = 43 ∨ q % 59 = 44 ∨ q % 59 = 47 ∨ q % 59 = 50 ∨
        q % 59 = 52 ∨ q % 59 = 54 ∨ q % 59 = 55 ∨ q % 59 = 56 ∨ q % 59 = 58) := by
  rw [jacobi_natCast_mod]
  have h : q % 59 < 59 := Nat.mod_lt _ (by norm_num)
  generalize q % 59 = a at h ⊢
  interval_cases a <;> norm_num

/-- For `N ≡ 15 (mod 59)` divisible by 105, the test at the modulus 59 passes exactly
when `N` has a prime factor that is a quadratic non-residue modulo 59. -/
theorem exactI_fiftynine (N : ℕ) (hg : 105 ∣ N) (hN : N % 59 = 15) :
    Passes 59 N ↔ ∃ q, q.Prime ∧ q ∣ N ∧
      (q % 59 = 2 ∨ q % 59 = 6 ∨ q % 59 = 8 ∨ q % 59 = 10 ∨ q % 59 = 11 ∨ q % 59 = 13 ∨
        q % 59 = 14 ∨ q % 59 = 18 ∨ q % 59 = 23 ∨ q % 59 = 24 ∨ q % 59 = 30 ∨ q % 59 = 31 ∨
        q % 59 = 32 ∨ q % 59 = 33 ∨ q % 59 = 34 ∨ q % 59 = 37 ∨ q % 59 = 38 ∨ q % 59 = 39 ∨
        q % 59 = 40 ∨ q % 59 = 42 ∨ q % 59 = 43 ∨ q % 59 = 44 ∨ q % 59 = 47 ∨ q % 59 = 50 ∨
        q % 59 = 52 ∨ q % 59 = 54 ∨ q % 59 = 55 ∨ q % 59 = 56 ∨ q % 59 = 58) := by
  constructor
  · intro hP
    have hp : Nat.Prime 59 := by norm_num
    have hcop : Nat.Coprime N 59 :=
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr (by omega)).symm
    obtain ⟨q, hq, hqN, hJ⟩ := jacobiRule_of_passes (by norm_num) hcop hP
    exact ⟨q, hq, hqN, (jacobi_fiftynine_iff q).mp hJ⟩
  · rintro ⟨q, hq, hqN, hres⟩
    exact passesI_fiftynine N hg hN q hq hqN hres

/-- Type I at `e = 59` on the class 121 modulo 840: `(59 n + 1)/4` passes exactly when
it has a prime factor that is a non-residue modulo 59. -/
theorem typeI_fiftynine_cofactor (n : ℕ) (hn : n % 840 = 121) :
    Passes 59 ((59 * n + 1) / 4) ↔ ∃ q, q.Prime ∧ q ∣ (59 * n + 1) / 4 ∧
      (q % 59 = 2 ∨ q % 59 = 6 ∨ q % 59 = 8 ∨ q % 59 = 10 ∨ q % 59 = 11 ∨ q % 59 = 13 ∨
        q % 59 = 14 ∨ q % 59 = 18 ∨ q % 59 = 23 ∨ q % 59 = 24 ∨ q % 59 = 30 ∨ q % 59 = 31 ∨
        q % 59 = 32 ∨ q % 59 = 33 ∨ q % 59 = 34 ∨ q % 59 = 37 ∨ q % 59 = 38 ∨ q % 59 = 39 ∨
        q % 59 = 40 ∨ q % 59 = 42 ∨ q % 59 = 43 ∨ q % 59 = 44 ∨ q % 59 = 47 ∨ q % 59 = 50 ∨
        q % 59 = 52 ∨ q % 59 = 54 ∨ q % 59 = 55 ∨ q % 59 = 56 ∨ q % 59 = 58) := by
  apply exactI_fiftynine
  all_goals omega

/-- Type I at `e = 59` on the class 121, stated with the Jacobi rule. -/
theorem typeI_fiftynine_cofactor_jacobi (n : ℕ) (hn : n % 840 = 121) :
    Passes 59 ((59 * n + 1) / 4) ↔ JacobiRule 59 ((59 * n + 1) / 4) := by
  rw [typeI_fiftynine_cofactor n hn, JacobiRule]
  exact exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ =>
    (jacobi_fiftynine_iff q).symm

end ErdosStrausExactness

#print axioms ErdosStrausExactness.typeI_thirtyone_cofactor_jacobi
#print axioms ErdosStrausExactness.typeI_fortyseven_cofactor_jacobi
#print axioms ErdosStrausExactness.typeI_fiftynine_cofactor_jacobi

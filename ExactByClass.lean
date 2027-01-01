module

public import OnlyExactShifts

@[expose] public section

/-!
# Exactness on single classes

`ErdosStrausExactness.lean` and `OnlyExactShifts.lean` treat Mordell's six classes together: the
Jacobi rule decides the divisor test on all of them exactly at the shifts 3, 7 and 15. On a single
class the rule decides the test at some further shifts, because the class forces more divisors of
the tested number. This file proves the cases in which the forced divisor `g` alone gives this:
the signed products of the prime factors of `g` are all the quadratic residues modulo `e`.

* `e = 11`, `g = 15`: Type II and Type I on the classes 169, 289, 529;
* `e = 19`, `g = 35`: Type II on the class 121, Type I on the class 361;
* `e = 31`, `g = 70`: Type II on the class 529, Type I on the class 289.

For Type II and prime shifts these pairs are in the CENTL project's
`QR-SATURATING-ROUTED-SEEDS.md` (August 2026).

For each shift `e` there are three kinds of statements. `passes_*`: a prime factor that is a
non-residue modulo `e` makes the test pass (no condition on `gcd (N, e)`). `exact_*`: for `N`
prime to `e` the test passes exactly when there is such a prime factor. `typeII_*`, `typeI_*`:
the same for the two tested numbers of `n` in the stated classes modulo 840. In Type II the
number `(n + e)/4` is prime to `e` exactly when `e` does not divide `n`; in Type I the number
`(e n + 1)/4` is always prime to `e`.
-/

set_option maxHeartbeats 4000000

namespace ErdosStrausExactness

/-- If `g ∣ N`, the prime factor `q` of `N` is prime to `g`, and `d₁ d₂ ∣ g` with
`e ∣ q d₁ + d₂`, then the pair `(q d₁, d₂)` passes the test. -/
theorem passes_of_seed {e g N q d1 d2 : ℕ} (hg : g ∣ N) (hqN : q ∣ N) (hcop : Nat.Coprime q g)
    (hq0 : 0 < q) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd : d1 * d2 ∣ g) (he : e ∣ q * d1 + d2) :
    Passes e N := by
  refine ⟨q * d1, d2, Nat.mul_pos hq0 hd1, hd2, ?_, he⟩
  have h1 : q * g ∣ N := hcop.mul_dvd_of_dvd_of_dvd hqN hg
  have h2 : q * d1 * d2 ∣ q * g := by
    rw [mul_assoc]
    exact Nat.mul_dvd_mul_left q hd
  exact dvd_trans h2 h1

/-! ## The modulus 11 with the forced divisor 15 -/

/-- For `N` divisible by 15, a prime factor of `N` that is a quadratic non-residue
modulo 11 makes the test at the modulus 11 pass. -/
theorem passes_eleven (N : ℕ) (hg : 15 ∣ N) (q : ℕ) (hq : q.Prime) (hqN : q ∣ N)
    (hres : q % 11 = 2 ∨ q % 11 = 6 ∨ q % 11 = 7 ∨ q % 11 = 8 ∨ q % 11 = 10) :
    Passes 11 N := by
  have hq2 : 2 ≤ q := hq.two_le
  have hcop : Nat.Coprime q 15 := by
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    intro hd
    have hle : q ≤ 15 := Nat.le_of_dvd (by norm_num) hd
    interval_cases q <;> omega
  rcases hres with h | h | h | h | h
  · -- 2 * 5 + 1 = 11 = 11 * 1
    exact passes_of_seed (e := 11) (d1 := 5) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 3 (by norm_num)) (by omega)
  · -- 6 * 1 + 5 = 11 = 11 * 1
    exact passes_of_seed (e := 11) (d1 := 1) (d2 := 5) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 3 (by norm_num)) (by omega)
  · -- 7 * 3 + 1 = 22 = 11 * 2
    exact passes_of_seed (e := 11) (d1 := 3) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 5 (by norm_num)) (by omega)
  · -- 8 * 1 + 3 = 11 = 11 * 1
    exact passes_of_seed (e := 11) (d1 := 1) (d2 := 3) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 5 (by norm_num)) (by omega)
  · -- 10 * 1 + 1 = 11 = 11 * 1
    exact passes_of_seed (e := 11) (d1 := 1) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 15 (by norm_num)) (by omega)

/-- For `N` prime to 11 and divisible by 15, the test at the modulus 11 passes exactly
when `N` has a prime factor that is a quadratic non-residue modulo 11. -/
theorem exact_eleven (N : ℕ) (h11 : ¬ 11 ∣ N) (hg : 15 ∣ N) :
    Passes 11 N ↔ ∃ q, q.Prime ∧ q ∣ N ∧
      (q % 11 = 2 ∨ q % 11 = 6 ∨ q % 11 = 7 ∨ q % 11 = 8 ∨ q % 11 = 10) := by
  constructor
  · intro hP
    by_contra hno
    push Not at hno
    refine not_passes_of_residues 11 N
      (fun x => x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 9)
      (by norm_num) ?_ ?_ ?_ hP
    · rintro a b
        (rfl | rfl | rfl | rfl | rfl)
        (rfl | rfl | rfl | rfl | rfl) <;> norm_num
    · rintro a b
        (rfl | rfl | rfl | rfl | rfl)
        (rfl | rfl | rfl | rfl | rfl) <;> norm_num
    · intro q hq hqN
      have hq11 : ¬ 11 ∣ q := fun h => h11 (dvd_trans h hqN)
      have hq' := hno q hq hqN
      show q % 11 = 1 ∨ q % 11 = 3 ∨ q % 11 = 4 ∨ q % 11 = 5 ∨ q % 11 = 9
      omega
  · rintro ⟨q, hq, hqN, hres⟩
    exact passes_eleven N hg q hq hqN hres

theorem jacobi_eleven_iff (q : ℕ) :
    jacobiSym (q : ℤ) 11 = -1 ↔
      (q % 11 = 2 ∨ q % 11 = 6 ∨ q % 11 = 7 ∨ q % 11 = 8 ∨ q % 11 = 10) := by
  rw [jacobi_natCast_mod]
  have h : q % 11 < 11 := Nat.mod_lt _ (by norm_num)
  generalize q % 11 = a at h ⊢
  interval_cases a <;> norm_num

/-- Type II at `e = 11` on the classes 169, 289, 529 modulo 840: for `n` not divisible by
11, `(n + 11)/4` passes exactly when it has a prime factor that is a non-residue modulo 11. -/
theorem typeII_eleven (n : ℕ) (hn : n % 840 = 169 ∨ n % 840 = 289 ∨ n % 840 = 529)
    (hne : ¬ 11 ∣ n) :
    Passes 11 ((n + 11) / 4) ↔ ∃ q, q.Prime ∧ q ∣ (n + 11) / 4 ∧
      (q % 11 = 2 ∨ q % 11 = 6 ∨ q % 11 = 7 ∨ q % 11 = 8 ∨ q % 11 = 10) := by
  apply exact_eleven
  all_goals rcases hn with h | h | h <;> omega

/-- Type I at `e = 11` on the classes 169, 289, 529 modulo 840: `(11 n + 1)/4` passes exactly
when it has a prime factor that is a non-residue modulo 11. -/
theorem typeI_eleven (n : ℕ) (hn : n % 840 = 169 ∨ n % 840 = 289 ∨ n % 840 = 529) :
    Passes 11 ((11 * n + 1) / 4) ↔ ∃ q, q.Prime ∧ q ∣ (11 * n + 1) / 4 ∧
      (q % 11 = 2 ∨ q % 11 = 6 ∨ q % 11 = 7 ∨ q % 11 = 8 ∨ q % 11 = 10) := by
  apply exact_eleven
  all_goals rcases hn with h | h | h <;> omega

/-- Type II at `e = 11`, stated with the Jacobi rule. -/
theorem typeII_eleven_jacobi (n : ℕ) (hn : n % 840 = 169 ∨ n % 840 = 289 ∨ n % 840 = 529)
    (hne : ¬ 11 ∣ n) :
    Passes 11 ((n + 11) / 4) ↔ JacobiRule 11 ((n + 11) / 4) := by
  rw [typeII_eleven n hn hne, JacobiRule]
  exact exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ =>
    (jacobi_eleven_iff q).symm

/-- Type I at `e = 11`, stated with the Jacobi rule. -/
theorem typeI_eleven_jacobi (n : ℕ) (hn : n % 840 = 169 ∨ n % 840 = 289 ∨ n % 840 = 529) :
    Passes 11 ((11 * n + 1) / 4) ↔ JacobiRule 11 ((11 * n + 1) / 4) := by
  rw [typeI_eleven n hn, JacobiRule]
  exact exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ =>
    (jacobi_eleven_iff q).symm

/-- Type II at `e = 11`: the Jacobi rule is sufficient for every `n` in the
classes 169, 289, 529, also when 11 divides `n`. -/
theorem typeII_eleven_of_jacobi (n : ℕ) (hn : n % 840 = 169 ∨ n % 840 = 289 ∨ n % 840 = 529)
    (hJ : JacobiRule 11 ((n + 11) / 4)) : Passes 11 ((n + 11) / 4) := by
  obtain ⟨q, hq, hqN, hJq⟩ := hJ
  have hg : 15 ∣ (n + 11) / 4 := by rcases hn with h | h | h <;> omega
  exact passes_eleven _ hg q hq hqN ((jacobi_eleven_iff q).mp hJq)

/-! ## The modulus 19 with the forced divisor 35 -/

/-- For `N` divisible by 35, a prime factor of `N` that is a quadratic non-residue
modulo 19 makes the test at the modulus 19 pass. -/
theorem passes_nineteen (N : ℕ) (hg : 35 ∣ N) (q : ℕ) (hq : q.Prime) (hqN : q ∣ N)
    (hres : q % 19 = 2 ∨ q % 19 = 3 ∨ q % 19 = 8 ∨ q % 19 = 10 ∨ q % 19 = 12 ∨ q % 19 = 13 ∨
      q % 19 = 14 ∨ q % 19 = 15 ∨ q % 19 = 18) :
    Passes 19 N := by
  have hq2 : 2 ≤ q := hq.two_le
  have hcop : Nat.Coprime q 35 := by
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    intro hd
    have hle : q ≤ 35 := Nat.le_of_dvd (by norm_num) hd
    interval_cases q <;> omega
  rcases hres with h | h | h | h | h | h | h | h | h
  · -- 2 * 7 + 5 = 19 = 19 * 1
    exact passes_of_seed (e := 19) (d1 := 7) (d2 := 5) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 1 (by norm_num)) (by omega)
  · -- 3 * 1 + 35 = 38 = 19 * 2
    exact passes_of_seed (e := 19) (d1 := 1) (d2 := 35) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 1 (by norm_num)) (by omega)
  · -- 8 * 7 + 1 = 57 = 19 * 3
    exact passes_of_seed (e := 19) (d1 := 7) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 5 (by norm_num)) (by omega)
  · -- 10 * 5 + 7 = 57 = 19 * 3
    exact passes_of_seed (e := 19) (d1 := 5) (d2 := 7) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 1 (by norm_num)) (by omega)
  · -- 12 * 1 + 7 = 19 = 19 * 1
    exact passes_of_seed (e := 19) (d1 := 1) (d2 := 7) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 5 (by norm_num)) (by omega)
  · -- 13 * 35 + 1 = 456 = 19 * 24
    exact passes_of_seed (e := 19) (d1 := 35) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 1 (by norm_num)) (by omega)
  · -- 14 * 1 + 5 = 19 = 19 * 1
    exact passes_of_seed (e := 19) (d1 := 1) (d2 := 5) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 7 (by norm_num)) (by omega)
  · -- 15 * 5 + 1 = 76 = 19 * 4
    exact passes_of_seed (e := 19) (d1 := 5) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 7 (by norm_num)) (by omega)
  · -- 18 * 1 + 1 = 19 = 19 * 1
    exact passes_of_seed (e := 19) (d1 := 1) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 35 (by norm_num)) (by omega)

/-- For `N` prime to 19 and divisible by 35, the test at the modulus 19 passes exactly
when `N` has a prime factor that is a quadratic non-residue modulo 19. -/
theorem exact_nineteen (N : ℕ) (h19 : ¬ 19 ∣ N) (hg : 35 ∣ N) :
    Passes 19 N ↔ ∃ q, q.Prime ∧ q ∣ N ∧
      (q % 19 = 2 ∨ q % 19 = 3 ∨ q % 19 = 8 ∨ q % 19 = 10 ∨ q % 19 = 12 ∨ q % 19 = 13 ∨
        q % 19 = 14 ∨ q % 19 = 15 ∨ q % 19 = 18) := by
  constructor
  · intro hP
    by_contra hno
    push Not at hno
    refine not_passes_of_residues 19 N
      (fun x => x = 1 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 11 ∨ x = 16 ∨ x = 17)
      (by norm_num) ?_ ?_ ?_ hP
    · rintro a b
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
    · rintro a b
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
    · intro q hq hqN
      have hq19 : ¬ 19 ∣ q := fun h => h19 (dvd_trans h hqN)
      have hq' := hno q hq hqN
      show q % 19 = 1 ∨ q % 19 = 4 ∨ q % 19 = 5 ∨ q % 19 = 6 ∨ q % 19 = 7 ∨ q % 19 = 9 ∨
        q % 19 = 11 ∨ q % 19 = 16 ∨ q % 19 = 17
      omega
  · rintro ⟨q, hq, hqN, hres⟩
    exact passes_nineteen N hg q hq hqN hres

theorem jacobi_nineteen_iff (q : ℕ) :
    jacobiSym (q : ℤ) 19 = -1 ↔
      (q % 19 = 2 ∨ q % 19 = 3 ∨ q % 19 = 8 ∨ q % 19 = 10 ∨ q % 19 = 12 ∨ q % 19 = 13 ∨
        q % 19 = 14 ∨ q % 19 = 15 ∨ q % 19 = 18) := by
  rw [jacobi_natCast_mod]
  have h : q % 19 < 19 := Nat.mod_lt _ (by norm_num)
  generalize q % 19 = a at h ⊢
  interval_cases a <;> norm_num

/-- Type II at `e = 19` on the class 121 modulo 840: for `n` not divisible by
19, `(n + 19)/4` passes exactly when it has a prime factor that is a non-residue modulo 19. -/
theorem typeII_nineteen (n : ℕ) (hn : n % 840 = 121)
    (hne : ¬ 19 ∣ n) :
    Passes 19 ((n + 19) / 4) ↔ ∃ q, q.Prime ∧ q ∣ (n + 19) / 4 ∧
      (q % 19 = 2 ∨ q % 19 = 3 ∨ q % 19 = 8 ∨ q % 19 = 10 ∨ q % 19 = 12 ∨ q % 19 = 13 ∨
        q % 19 = 14 ∨ q % 19 = 15 ∨ q % 19 = 18) := by
  apply exact_nineteen
  all_goals omega

/-- Type I at `e = 19` on the class 361 modulo 840: `(19 n + 1)/4` passes exactly
when it has a prime factor that is a non-residue modulo 19. -/
theorem typeI_nineteen (n : ℕ) (hn : n % 840 = 361) :
    Passes 19 ((19 * n + 1) / 4) ↔ ∃ q, q.Prime ∧ q ∣ (19 * n + 1) / 4 ∧
      (q % 19 = 2 ∨ q % 19 = 3 ∨ q % 19 = 8 ∨ q % 19 = 10 ∨ q % 19 = 12 ∨ q % 19 = 13 ∨
        q % 19 = 14 ∨ q % 19 = 15 ∨ q % 19 = 18) := by
  apply exact_nineteen
  all_goals omega

/-- Type II at `e = 19`, stated with the Jacobi rule. -/
theorem typeII_nineteen_jacobi (n : ℕ) (hn : n % 840 = 121)
    (hne : ¬ 19 ∣ n) :
    Passes 19 ((n + 19) / 4) ↔ JacobiRule 19 ((n + 19) / 4) := by
  rw [typeII_nineteen n hn hne, JacobiRule]
  exact exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ =>
    (jacobi_nineteen_iff q).symm

/-- Type I at `e = 19`, stated with the Jacobi rule. -/
theorem typeI_nineteen_jacobi (n : ℕ) (hn : n % 840 = 361) :
    Passes 19 ((19 * n + 1) / 4) ↔ JacobiRule 19 ((19 * n + 1) / 4) := by
  rw [typeI_nineteen n hn, JacobiRule]
  exact exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ =>
    (jacobi_nineteen_iff q).symm

/-- Type II at `e = 19`: the Jacobi rule is sufficient for every `n` in the
class 121, also when 19 divides `n`. -/
theorem typeII_nineteen_of_jacobi (n : ℕ) (hn : n % 840 = 121)
    (hJ : JacobiRule 19 ((n + 19) / 4)) : Passes 19 ((n + 19) / 4) := by
  obtain ⟨q, hq, hqN, hJq⟩ := hJ
  have hg : 35 ∣ (n + 19) / 4 := by omega
  exact passes_nineteen _ hg q hq hqN ((jacobi_nineteen_iff q).mp hJq)

/-! ## The modulus 31 with the forced divisor 70 -/

/-- For `N` divisible by 70, a prime factor of `N` that is a quadratic non-residue
modulo 31 makes the test at the modulus 31 pass. -/
theorem passes_thirtyone (N : ℕ) (hg : 70 ∣ N) (q : ℕ) (hq : q.Prime) (hqN : q ∣ N)
    (hres : q % 31 = 3 ∨ q % 31 = 6 ∨ q % 31 = 11 ∨ q % 31 = 12 ∨ q % 31 = 13 ∨ q % 31 = 15 ∨
      q % 31 = 17 ∨ q % 31 = 21 ∨ q % 31 = 22 ∨ q % 31 = 23 ∨ q % 31 = 24 ∨ q % 31 = 26 ∨
      q % 31 = 27 ∨ q % 31 = 29 ∨ q % 31 = 30) :
    Passes 31 N := by
  have hq2 : 2 ≤ q := hq.two_le
  have hcop : Nat.Coprime q 70 := by
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    intro hd
    have hle : q ≤ 70 := Nat.le_of_dvd (by norm_num) hd
    interval_cases q <;> omega
  rcases hres with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · -- 3 * 10 + 1 = 31 = 31 * 1
    exact passes_of_seed (e := 31) (d1 := 10) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 7 (by norm_num)) (by omega)
  · -- 6 * 5 + 1 = 31 = 31 * 1
    exact passes_of_seed (e := 31) (d1 := 5) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 14 (by norm_num)) (by omega)
  · -- 11 * 14 + 1 = 155 = 31 * 5
    exact passes_of_seed (e := 31) (d1 := 14) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 5 (by norm_num)) (by omega)
  · -- 12 * 5 + 2 = 62 = 31 * 2
    exact passes_of_seed (e := 31) (d1 := 5) (d2 := 2) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 7 (by norm_num)) (by omega)
  · -- 13 * 2 + 5 = 31 = 31 * 1
    exact passes_of_seed (e := 31) (d1 := 2) (d2 := 5) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 7 (by norm_num)) (by omega)
  · -- 15 * 2 + 1 = 31 = 31 * 1
    exact passes_of_seed (e := 31) (d1 := 2) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 35 (by norm_num)) (by omega)
  · -- 17 * 1 + 14 = 31 = 31 * 1
    exact passes_of_seed (e := 31) (d1 := 1) (d2 := 14) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 5 (by norm_num)) (by omega)
  · -- 21 * 1 + 10 = 31 = 31 * 1
    exact passes_of_seed (e := 31) (d1 := 1) (d2 := 10) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 7 (by norm_num)) (by omega)
  · -- 22 * 7 + 1 = 155 = 31 * 5
    exact passes_of_seed (e := 31) (d1 := 7) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 10 (by norm_num)) (by omega)
  · -- 23 * 35 + 1 = 806 = 31 * 26
    exact passes_of_seed (e := 31) (d1 := 35) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 2 (by norm_num)) (by omega)
  · -- 24 * 1 + 7 = 31 = 31 * 1
    exact passes_of_seed (e := 31) (d1 := 1) (d2 := 7) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 10 (by norm_num)) (by omega)
  · -- 26 * 1 + 5 = 31 = 31 * 1
    exact passes_of_seed (e := 31) (d1 := 1) (d2 := 5) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 14 (by norm_num)) (by omega)
  · -- 27 * 1 + 35 = 62 = 31 * 2
    exact passes_of_seed (e := 31) (d1 := 1) (d2 := 35) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 2 (by norm_num)) (by omega)
  · -- 29 * 1 + 2 = 31 = 31 * 1
    exact passes_of_seed (e := 31) (d1 := 1) (d2 := 2) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 35 (by norm_num)) (by omega)
  · -- 30 * 1 + 1 = 31 = 31 * 1
    exact passes_of_seed (e := 31) (d1 := 1) (d2 := 1) hg hqN hcop hq.pos
      (by norm_num) (by norm_num) (Dvd.intro 70 (by norm_num)) (by omega)

/-- For `N` prime to 31 and divisible by 70, the test at the modulus 31 passes exactly
when `N` has a prime factor that is a quadratic non-residue modulo 31. -/
theorem exact_thirtyone (N : ℕ) (h31 : ¬ 31 ∣ N) (hg : 70 ∣ N) :
    Passes 31 N ↔ ∃ q, q.Prime ∧ q ∣ N ∧
      (q % 31 = 3 ∨ q % 31 = 6 ∨ q % 31 = 11 ∨ q % 31 = 12 ∨ q % 31 = 13 ∨ q % 31 = 15 ∨
        q % 31 = 17 ∨ q % 31 = 21 ∨ q % 31 = 22 ∨ q % 31 = 23 ∨ q % 31 = 24 ∨ q % 31 = 26 ∨
        q % 31 = 27 ∨ q % 31 = 29 ∨ q % 31 = 30) := by
  constructor
  · intro hP
    by_contra hno
    push Not at hno
    refine not_passes_of_residues 31 N
      (fun x => x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 14 ∨ x = 16 ∨
        x = 18 ∨ x = 19 ∨ x = 20 ∨ x = 25 ∨ x = 28)
      (by norm_num) ?_ ?_ ?_ hP
    · rintro a b
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl)
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl) <;> norm_num
    · rintro a b
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl)
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl) <;> norm_num
    · intro q hq hqN
      have hq31 : ¬ 31 ∣ q := fun h => h31 (dvd_trans h hqN)
      have hq' := hno q hq hqN
      show q % 31 = 1 ∨ q % 31 = 2 ∨ q % 31 = 4 ∨ q % 31 = 5 ∨ q % 31 = 7 ∨ q % 31 = 8 ∨
        q % 31 = 9 ∨ q % 31 = 10 ∨ q % 31 = 14 ∨ q % 31 = 16 ∨ q % 31 = 18 ∨ q % 31 = 19 ∨
        q % 31 = 20 ∨ q % 31 = 25 ∨ q % 31 = 28
      omega
  · rintro ⟨q, hq, hqN, hres⟩
    exact passes_thirtyone N hg q hq hqN hres

theorem jacobi_thirtyone_iff (q : ℕ) :
    jacobiSym (q : ℤ) 31 = -1 ↔
      (q % 31 = 3 ∨ q % 31 = 6 ∨ q % 31 = 11 ∨ q % 31 = 12 ∨ q % 31 = 13 ∨ q % 31 = 15 ∨
        q % 31 = 17 ∨ q % 31 = 21 ∨ q % 31 = 22 ∨ q % 31 = 23 ∨ q % 31 = 24 ∨ q % 31 = 26 ∨
        q % 31 = 27 ∨ q % 31 = 29 ∨ q % 31 = 30) := by
  rw [jacobi_natCast_mod]
  have h : q % 31 < 31 := Nat.mod_lt _ (by norm_num)
  generalize q % 31 = a at h ⊢
  interval_cases a <;> norm_num

/-- Type II at `e = 31` on the class 529 modulo 840: for `n` not divisible by
31, `(n + 31)/4` passes exactly when it has a prime factor that is a non-residue modulo 31. -/
theorem typeII_thirtyone (n : ℕ) (hn : n % 840 = 529)
    (hne : ¬ 31 ∣ n) :
    Passes 31 ((n + 31) / 4) ↔ ∃ q, q.Prime ∧ q ∣ (n + 31) / 4 ∧
      (q % 31 = 3 ∨ q % 31 = 6 ∨ q % 31 = 11 ∨ q % 31 = 12 ∨ q % 31 = 13 ∨ q % 31 = 15 ∨
        q % 31 = 17 ∨ q % 31 = 21 ∨ q % 31 = 22 ∨ q % 31 = 23 ∨ q % 31 = 24 ∨ q % 31 = 26 ∨
        q % 31 = 27 ∨ q % 31 = 29 ∨ q % 31 = 30) := by
  apply exact_thirtyone
  all_goals omega

/-- Type I at `e = 31` on the class 289 modulo 840: `(31 n + 1)/4` passes exactly
when it has a prime factor that is a non-residue modulo 31. -/
theorem typeI_thirtyone (n : ℕ) (hn : n % 840 = 289) :
    Passes 31 ((31 * n + 1) / 4) ↔ ∃ q, q.Prime ∧ q ∣ (31 * n + 1) / 4 ∧
      (q % 31 = 3 ∨ q % 31 = 6 ∨ q % 31 = 11 ∨ q % 31 = 12 ∨ q % 31 = 13 ∨ q % 31 = 15 ∨
        q % 31 = 17 ∨ q % 31 = 21 ∨ q % 31 = 22 ∨ q % 31 = 23 ∨ q % 31 = 24 ∨ q % 31 = 26 ∨
        q % 31 = 27 ∨ q % 31 = 29 ∨ q % 31 = 30) := by
  apply exact_thirtyone
  all_goals omega

/-- Type II at `e = 31`, stated with the Jacobi rule. -/
theorem typeII_thirtyone_jacobi (n : ℕ) (hn : n % 840 = 529)
    (hne : ¬ 31 ∣ n) :
    Passes 31 ((n + 31) / 4) ↔ JacobiRule 31 ((n + 31) / 4) := by
  rw [typeII_thirtyone n hn hne, JacobiRule]
  exact exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ =>
    (jacobi_thirtyone_iff q).symm

/-- Type I at `e = 31`, stated with the Jacobi rule. -/
theorem typeI_thirtyone_jacobi (n : ℕ) (hn : n % 840 = 289) :
    Passes 31 ((31 * n + 1) / 4) ↔ JacobiRule 31 ((31 * n + 1) / 4) := by
  rw [typeI_thirtyone n hn, JacobiRule]
  exact exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ =>
    (jacobi_thirtyone_iff q).symm

/-- Type II at `e = 31`: the Jacobi rule is sufficient for every `n` in the
class 529, also when 31 divides `n`. -/
theorem typeII_thirtyone_of_jacobi (n : ℕ) (hn : n % 840 = 529)
    (hJ : JacobiRule 31 ((n + 31) / 4)) : Passes 31 ((n + 31) / 4) := by
  obtain ⟨q, hq, hqN, hJq⟩ := hJ
  have hg : 70 ∣ (n + 31) / 4 := by omega
  exact passes_thirtyone _ hg q hq hqN ((jacobi_thirtyone_iff q).mp hJq)

end ErdosStrausExactness

#print axioms ErdosStrausExactness.typeII_eleven_jacobi
#print axioms ErdosStrausExactness.typeI_eleven_jacobi
#print axioms ErdosStrausExactness.typeII_eleven_of_jacobi
#print axioms ErdosStrausExactness.typeII_nineteen_jacobi
#print axioms ErdosStrausExactness.typeI_nineteen_jacobi
#print axioms ErdosStrausExactness.typeII_nineteen_of_jacobi
#print axioms ErdosStrausExactness.typeII_thirtyone_jacobi
#print axioms ErdosStrausExactness.typeI_thirtyone_jacobi
#print axioms ErdosStrausExactness.typeII_thirtyone_of_jacobi

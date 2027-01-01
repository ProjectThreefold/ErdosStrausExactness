module

public import OnlyExactShifts

@[expose] public section

/-!
# The Jacobi rule is necessary

For a shift `e ≡ 3 (mod 4)` and a number `N` prime to `e`, the divisor test can pass only if `N`
has a prime factor `q` with Jacobi symbol `J(q | e) = -1` (`jacobiRule_of_passes`). If every
prime factor of `N` has symbol `1`, then so has every divisor of `N`, and two divisors `u`, `v`
with `e ∣ u + v` would give `J(u | e) = J(-v | e) = -J(v | e)`.

So for such `N` the statement "the Jacobi rule decides the test" means that the rule is also
sufficient. The same holds with `N ^ 2` in place of `N` in the hypothesis
(`jacobiRule_of_passes_sq`): the prime factors are the same.
-/

namespace ErdosStrausExactness

/-- If every prime factor of `N > 0` has Jacobi symbol `1` modulo `e`, then so has every divisor
of `N`. -/
theorem jacobi_one_of_dvd {e N : ℕ} (hN : 0 < N)
    (hp : ∀ q : ℕ, q.Prime → q ∣ N → jacobiSym (q : ℤ) e = 1) :
    ∀ x : ℕ, x ∣ N → jacobiSym (x : ℤ) e = 1 := by
  intro x
  induction x using Nat.recOnMul with
  | zero =>
    intro h
    have h0 : N = 0 := Nat.eq_zero_of_zero_dvd h
    omega
  | one =>
    intro _
    rw [Nat.cast_one]
    exact jacobiSym.one_left _
  | prime p hpp =>
    intro h
    exact hp p hpp h
  | mul a b iha ihb =>
    intro h
    rw [Nat.cast_mul, jacobiSym.mul_left, iha (dvd_trans (dvd_mul_right a b) h),
      ihb (dvd_trans (dvd_mul_left b a) h)] <;> norm_num

/-- **The Jacobi rule is necessary.** For `e ≡ 3 (mod 4)` and `N` prime to `e`, a number that
passes the test has a prime factor with Jacobi symbol `-1`. -/
theorem jacobiRule_of_passes {e N : ℕ} (he : e % 4 = 3) (hcop : Nat.Coprime N e)
    (h : Passes e N) : JacobiRule e N := by
  by_contra hno
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, Nat.coprime_zero_left] at hcop
      omega
    · exact h0
  have hprime : ∀ q : ℕ, q.Prime → q ∣ N → jacobiSym (q : ℤ) e = 1 := by
    intro q hq hqN
    have hqe : Nat.Coprime q e := Nat.Coprime.coprime_dvd_left hqN hcop
    have hgcd : Int.gcd (q : ℤ) (e : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact hqe
    rcases jacobiSym.eq_one_or_neg_one hgcd with h1 | hm
    · exact h1
    · exact absurd (show JacobiRule e N from ⟨q, hq, hqN, hm⟩) hno
  obtain ⟨u, v, -, -, huv, hsum⟩ := h
  have hJu : jacobiSym (u : ℤ) e = 1 :=
    jacobi_one_of_dvd hN hprime u (dvd_trans (dvd_mul_right u v) huv)
  have hJv : jacobiSym (v : ℤ) e = 1 :=
    jacobi_one_of_dvd hN hprime v (dvd_trans (dvd_mul_left v u) huv)
  have hodd : Odd e := Nat.odd_iff.mpr (by omega)
  obtain ⟨t, ht⟩ := hsum
  have htZ : (u : ℤ) + (v : ℤ) = (e : ℤ) * (t : ℤ) := by exact_mod_cast ht
  have hmod : (u : ℤ) ≡ -(v : ℤ) [ZMOD (e : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-(t : ℤ), by linear_combination (-1 : ℤ) * htZ⟩
  have h1 : jacobiSym (u : ℤ) e = jacobiSym (-(v : ℤ)) e := jacobiSym.mod_left' hmod.eq
  rw [hJu, jacobiSym.neg _ hodd, hJv, ZMod.χ₄_nat_three_mod_four he] at h1
  norm_num at h1

/-- The same with the square: if `N ^ 2` passes the test, then `N` has a prime factor with Jacobi
symbol `-1`. -/
theorem jacobiRule_of_passes_sq {e N : ℕ} (he : e % 4 = 3) (hcop : Nat.Coprime N e)
    (h : Passes e (N ^ 2)) : JacobiRule e N := by
  obtain ⟨q, hq, hqN, hJ⟩ := jacobiRule_of_passes he (Nat.Coprime.pow_left 2 hcop) h
  exact ⟨q, hq, hq.dvd_of_dvd_pow hqN, hJ⟩

end ErdosStrausExactness

#print axioms ErdosStrausExactness.jacobiRule_of_passes
#print axioms ErdosStrausExactness.jacobiRule_of_passes_sq

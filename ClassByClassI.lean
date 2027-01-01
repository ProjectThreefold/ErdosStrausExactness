module

public import ClassWitnesses
public import ClassConstructionI
public import ExactByCofactor

@[expose] public section

/-!
# Type I, class by class

For a shift `e ≡ 3 (mod 4)` and a class `h` of Mordell's modulo `840`, the Jacobi rule decides
the divisor test on `(e n + 1)/4` for every `n ≡ h (mod 840)` exactly at the 28 pairs `(e, h)`
of `exactI` (`classI_classification`).

* At a pair of `exactI` the rule is exact (`classI_exact`, from the earlier files).
* At every other pair some `n ≡ h (mod 840)` has a tested number `N` such that `N ^ 2` passes
  the test and `N` fails it (`classI_strong`): by the general construction outside `excIc`, by
  the witness table inside. A passing square forces the Jacobi rule, so the rule holds at `N`
  while the test fails.
-/

namespace ErdosStrausExactness

/-- The pairs `(e, h)` at which the Jacobi rule is exact for Type I. -/
def exactI : List (ℕ × ℕ) :=
  [(3, 1), (3, 121), (3, 169), (3, 289), (3, 361), (3, 529),
    (7, 1), (7, 121), (7, 169), (7, 289), (7, 361), (7, 529),
    (11, 169), (11, 289), (11, 529),
    (15, 1), (15, 121), (15, 169), (15, 289), (15, 361), (15, 529),
    (19, 361), (31, 169), (31, 289), (31, 529), (47, 361), (47, 529), (59, 121)]

theorem exactI_cases : ∀ p ∈ exactI,
    ((p.1 = 3 ∨ p.1 = 7 ∨ p.1 = 15) ∧ p.2 ∈ mordellList) ∨
      (p.1 = 11 ∧ (p.2 = 169 ∨ p.2 = 289 ∨ p.2 = 529)) ∨ (p.1 = 19 ∧ p.2 = 361) ∨
      (p.1 = 31 ∧ (p.2 = 169 ∨ p.2 = 289 ∨ p.2 = 529)) ∨
      (p.1 = 47 ∧ (p.2 = 361 ∨ p.2 = 529)) ∨ (p.1 = 59 ∧ p.2 = 121) := by
  decide

/-- Every exceptional pair of the construction is exact or has a row in the witness table. -/
theorem excIc_split : ∀ p ∈ excIc, p ∈ exactI ∨ p ∈ witsI.map Wit.pair := by decide +kernel

/-- `4` divides `e n + 1` for `e ≡ 3` and `n ≡ 1 (mod 4)`. -/
theorem tested_I_mod_four {e n : ℕ} (he : e % 4 = 3) (hn : n % 4 = 1) :
    (e * n + 1) % 4 = 0 := by
  have h := Nat.add_mod (e * n) 1 4
  rw [Nat.mul_mod, he, hn] at h
  omega

/-- The Type I tested number is prime to the shift. -/
theorem coprime_tested_I {e n : ℕ} (h4 : (e * n + 1) % 4 = 0) :
    Nat.Coprime ((e * n + 1) / 4) e := by
  have h1 : Nat.Coprime (e * n + 1) e :=
    (Nat.coprime_mul_left_add_left 1 e n).mpr (Nat.coprime_one_left e)
  have h2 : (e * n + 1) / 4 ∣ e * n + 1 := Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h4)
  exact Nat.Coprime.coprime_dvd_left h2 h1

/-- Type I at a pair of `exactI`: the test on `(e n + 1)/4` is decided by the Jacobi rule for
every `n ≡ h (mod 840)`. -/
theorem classI_exact {e h : ℕ} (hex : (e, h) ∈ exactI) (n : ℕ) (hn : n % 840 = h) :
    Passes e ((e * n + 1) / 4) ↔ JacobiRule e ((e * n + 1) / 4) := by
  have hc := exactI_cases (e, h) hex
  dsimp only at hc
  rcases hc with ⟨h3, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, rfl⟩
  · have hhc := mem_mordellList.mp hm
    have hM : MordellClass n := by
      unfold MordellClass
      omega
    have he4 : e % 4 = 3 := by omega
    exact (typeI_exact_iff e he4).mpr h3 n hM
  · exact typeI_eleven_jacobi n (by omega)
  · exact typeI_nineteen_jacobi n hn
  · rcases hm with rfl | rfl | rfl
    · exact typeI_thirtyone_cofactor_jacobi n (Or.inl hn)
    · exact typeI_thirtyone_jacobi n hn
    · exact typeI_thirtyone_cofactor_jacobi n (Or.inr hn)
  · exact typeI_fortyseven_cofactor_jacobi n (by omega)
  · exact typeI_fiftynine_cofactor_jacobi n hn

/-- Type I outside `exactI`: some `n ≡ h (mod 840)` has a tested number that fails the test
while its square passes. -/
theorem classI_strong (e h : ℕ) (he : e % 4 = 3) (hh : h ∈ mordellList)
    (hex : (e, h) ∉ exactI) :
    ∃ n, n % 840 = h ∧ Passes e (((e * n + 1) / 4) ^ 2) ∧ ¬ Passes e ((e * n + 1) / 4) := by
  by_cases hexc : (e, h) ∈ excIc
  · rcases excIc_split _ hexc with h1 | h1
    · exact absurd h1 hex
    · exact strongI_of_mem h1
  · exact classI_strong_generic e h he hh hexc

/-- Type I outside `exactI`: at some `n ≡ h (mod 840)` the Jacobi rule holds and the test
fails. -/
theorem classI_not_exact (e h : ℕ) (he : e % 4 = 3) (hh : h ∈ mordellList)
    (hex : (e, h) ∉ exactI) :
    ∃ n, n % 840 = h ∧ JacobiRule e ((e * n + 1) / 4) ∧ ¬ Passes e ((e * n + 1) / 4) := by
  obtain ⟨n, hn, hsq, hfail⟩ := classI_strong e h he hh hex
  have hhc := mem_mordellList.mp hh
  have hn4 : n % 4 = 1 := by omega
  have hcop := coprime_tested_I (tested_I_mod_four he hn4)
  exact ⟨n, hn, jacobiRule_of_passes_sq he hcop hsq, hfail⟩

/-- **Type I, class by class.** For a shift `e ≡ 3 (mod 4)` and a class `h` of Mordell's, the
test on `(e n + 1)/4` is decided by the Jacobi rule for every `n ≡ h (mod 840)` exactly when
`(e, h)` is one of the 28 pairs of `exactI`. -/
theorem classI_classification (e h : ℕ) (he : e % 4 = 3) (hh : h ∈ mordellList) :
    (∀ n, n % 840 = h → (Passes e ((e * n + 1) / 4) ↔ JacobiRule e ((e * n + 1) / 4))) ↔
      (e, h) ∈ exactI := by
  constructor
  · intro hall
    by_cases hex : (e, h) ∈ exactI
    · exact hex
    · obtain ⟨n, hn, hJ, hfail⟩ := classI_not_exact e h he hh hex
      exact absurd ((hall n hn).mpr hJ) hfail
  · intro hex n hn
    exact classI_exact hex n hn

end ErdosStrausExactness

#print axioms ErdosStrausExactness.classI_strong
#print axioms ErdosStrausExactness.classI_classification

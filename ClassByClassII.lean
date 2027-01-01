module

public import ClassWitnesses
public import ClassConstructionII
public import ExactByClass
public import JacobiNecessary

@[expose] public section

/-!
# Type II, class by class

For a shift `e ≡ 3 (mod 4)` and a class `h` of Mordell's modulo `840`, the Jacobi rule decides
the divisor test on `(n + e)/4` for every `n ≡ h (mod 840)` prime to `e` exactly at the 23
pairs `(e, h)` of `exactII` (`classII_classification`).

* At a pair of `exactII` the rule is exact (`classII_exact`, from the earlier files).
* At every other pair some `n ≡ h (mod 840)` prime to `e` has a tested number `N` such that
  `N ^ 2` passes the test and `N` fails it (`classII_strong`): by the general construction
  outside `excIIc`, by the witness table inside. A passing square forces the Jacobi rule, so
  the rule holds at `N` while the test fails.
-/

namespace ErdosStrausExactness

/-- The pairs `(e, h)` at which the Jacobi rule is exact for Type II. -/
def exactII : List (ℕ × ℕ) :=
  [(3, 1), (3, 121), (3, 169), (3, 289), (3, 361), (3, 529),
    (7, 1), (7, 121), (7, 169), (7, 289), (7, 361), (7, 529),
    (11, 169), (11, 289), (11, 529),
    (15, 1), (15, 121), (15, 169), (15, 289), (15, 361), (15, 529),
    (19, 121), (31, 529)]

theorem exactII_cases : ∀ p ∈ exactII,
    ((p.1 = 3 ∨ p.1 = 7 ∨ p.1 = 15) ∧ p.2 ∈ mordellList) ∨
      (p.1 = 11 ∧ (p.2 = 169 ∨ p.2 = 289 ∨ p.2 = 529)) ∨ (p.1 = 19 ∧ p.2 = 121) ∨
      (p.1 = 31 ∧ p.2 = 529) := by
  decide

/-- Every exceptional pair of the construction is exact or has a row in the witness table. -/
theorem excIIc_split : ∀ p ∈ excIIc, p ∈ exactII ∨ p ∈ witsII.map Wit.pair := by
  decide +kernel

/-- The Type II tested number is prime to the shift when `n` is. -/
theorem coprime_tested_II {e n : ℕ} (hcop : Nat.Coprime n e) (h4 : (n + e) % 4 = 0) :
    Nat.Coprime ((n + e) / 4) e := by
  have h1 : Nat.Coprime (n + e) e := Nat.coprime_add_self_left.mpr hcop
  have h2 : (n + e) / 4 ∣ n + e := Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h4)
  exact Nat.Coprime.coprime_dvd_left h2 h1

/-- Type II at a pair of `exactII`: the test on `(n + e)/4` is decided by the Jacobi rule for
every `n ≡ h (mod 840)` prime to `e`. -/
theorem classII_exact {e h : ℕ} (hex : (e, h) ∈ exactII) (n : ℕ) (hn : n % 840 = h)
    (hcop : Nat.Coprime n e) :
    Passes e ((n + e) / 4) ↔ JacobiRule e ((n + e) / 4) := by
  have hc := exactII_cases (e, h) hex
  dsimp only at hc
  rcases hc with ⟨h3, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hhc := mem_mordellList.mp hm
    have hM : MordellClass n := by
      unfold MordellClass
      omega
    have he4 : e % 4 = 3 := by omega
    exact (typeII_exact_iff e he4).mpr h3 n hM
  · exact typeII_eleven_jacobi n (by omega)
      ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mp hcop.symm)
  · exact typeII_nineteen_jacobi n hn
      ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mp hcop.symm)
  · exact typeII_thirtyone_jacobi n hn
      ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mp hcop.symm)

/-- Type II outside `exactII`: some `n ≡ h (mod 840)` prime to `e` has a tested number that
fails the test while its square passes. -/
theorem classII_strong (e h : ℕ) (he : e % 4 = 3) (hh : h ∈ mordellList)
    (hex : (e, h) ∉ exactII) :
    ∃ n, n % 840 = h ∧ Nat.Coprime n e ∧ Passes e (((n + e) / 4) ^ 2) ∧
      ¬ Passes e ((n + e) / 4) := by
  by_cases hexc : (e, h) ∈ excIIc
  · rcases excIIc_split _ hexc with h1 | h1
    · exact absurd h1 hex
    · exact strongII_of_mem h1
  · exact classII_strong_generic e h he hh hexc

/-- Type II outside `exactII`: at some `n ≡ h (mod 840)` prime to `e` the Jacobi rule holds and
the test fails. -/
theorem classII_not_exact (e h : ℕ) (he : e % 4 = 3) (hh : h ∈ mordellList)
    (hex : (e, h) ∉ exactII) :
    ∃ n, n % 840 = h ∧ Nat.Coprime n e ∧ JacobiRule e ((n + e) / 4) ∧
      ¬ Passes e ((n + e) / 4) := by
  obtain ⟨n, hn, hcop, hsq, hfail⟩ := classII_strong e h he hh hex
  have hhc := mem_mordellList.mp hh
  have h4 : (n + e) % 4 = 0 := by omega
  exact ⟨n, hn, hcop, jacobiRule_of_passes_sq he (coprime_tested_II hcop h4) hsq, hfail⟩

/-- **Type II, class by class.** For a shift `e ≡ 3 (mod 4)` and a class `h` of Mordell's, the
test on `(n + e)/4` is decided by the Jacobi rule for every `n ≡ h (mod 840)` prime to `e`
exactly when `(e, h)` is one of the 23 pairs of `exactII`. -/
theorem classII_classification (e h : ℕ) (he : e % 4 = 3) (hh : h ∈ mordellList) :
    (∀ n, n % 840 = h → Nat.Coprime n e →
        (Passes e ((n + e) / 4) ↔ JacobiRule e ((n + e) / 4))) ↔
      (e, h) ∈ exactII := by
  constructor
  · intro hall
    by_cases hex : (e, h) ∈ exactII
    · exact hex
    · obtain ⟨n, hn, hcop, hJ, hfail⟩ := classII_not_exact e h he hh hex
      exact absurd ((hall n hn hcop).mpr hJ) hfail
  · intro hex n hn hcop
    exact classII_exact hex n hn hcop

end ErdosStrausExactness

#print axioms ErdosStrausExactness.classII_strong
#print axioms ErdosStrausExactness.classII_classification

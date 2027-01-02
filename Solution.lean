module

public import ClassByClassI
public import ClassByClassII
public import CompleteModuli

public section

/-!
# Proved solution

The proof development is in the other modules of this repository; see `README.md` for the
method. Comparator checks that each declaration below has exactly the statement of its
counterpart in `Challenge.lean` and uses only the permitted axioms.
-/

theorem ErdosStrausExactness.exact_shifts_type_ii (e : ℕ) (he : e % 4 = 3) :
    (∀ n : ℕ, (n % 840 = 1 ∨ n % 840 = 121 ∨ n % 840 = 169 ∨ n % 840 = 289 ∨
        n % 840 = 361 ∨ n % 840 = 529) →
      ((∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u * v ∣ (n + e) / 4 ∧ e ∣ u + v) ↔
        ∃ q : ℕ, q.Prime ∧ q ∣ (n + e) / 4 ∧ jacobiSym (q : ℤ) e = -1)) ↔
      (e = 3 ∨ e = 7 ∨ e = 15) :=
  ErdosStrausExactness.typeII_exact_iff e he

theorem ErdosStrausExactness.exact_shifts_type_i (e : ℕ) (he : e % 4 = 3) :
    (∀ n : ℕ, (n % 840 = 1 ∨ n % 840 = 121 ∨ n % 840 = 169 ∨ n % 840 = 289 ∨
        n % 840 = 361 ∨ n % 840 = 529) →
      ((∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u * v ∣ (e * n + 1) / 4 ∧ e ∣ u + v) ↔
        ∃ q : ℕ, q.Prime ∧ q ∣ (e * n + 1) / 4 ∧ jacobiSym (q : ℤ) e = -1)) ↔
      (e = 3 ∨ e = 7 ∨ e = 15) :=
  ErdosStrausExactness.typeI_exact_iff e he

theorem ErdosStrausExactness.exact_pairs_type_ii (e h : ℕ) (he : e % 4 = 3)
    (hh : h ∈ [1, 121, 169, 289, 361, 529]) :
    (∀ n : ℕ, n % 840 = h → Nat.Coprime n e →
      ((∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u * v ∣ (n + e) / 4 ∧ e ∣ u + v) ↔
        ∃ q : ℕ, q.Prime ∧ q ∣ (n + e) / 4 ∧ jacobiSym (q : ℤ) e = -1)) ↔
      (e, h) ∈ [(3, 1), (3, 121), (3, 169), (3, 289), (3, 361), (3, 529),
        (7, 1), (7, 121), (7, 169), (7, 289), (7, 361), (7, 529),
        (11, 169), (11, 289), (11, 529),
        (15, 1), (15, 121), (15, 169), (15, 289), (15, 361), (15, 529),
        (19, 121), (31, 529)] :=
  ErdosStrausExactness.classII_classification e h he hh

theorem ErdosStrausExactness.exact_pairs_type_i (e h : ℕ) (he : e % 4 = 3)
    (hh : h ∈ [1, 121, 169, 289, 361, 529]) :
    (∀ n : ℕ, n % 840 = h →
      ((∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u * v ∣ (e * n + 1) / 4 ∧ e ∣ u + v) ↔
        ∃ q : ℕ, q.Prime ∧ q ∣ (e * n + 1) / 4 ∧ jacobiSym (q : ℤ) e = -1)) ↔
      (e, h) ∈ [(3, 1), (3, 121), (3, 169), (3, 289), (3, 361), (3, 529),
        (7, 1), (7, 121), (7, 169), (7, 289), (7, 361), (7, 529),
        (11, 169), (11, 289), (11, 529),
        (15, 1), (15, 121), (15, 169), (15, 289), (15, 361), (15, 529),
        (19, 361), (31, 169), (31, 289), (31, 529), (47, 361), (47, 529), (59, 121)] :=
  ErdosStrausExactness.classI_classification e h he hh

theorem ErdosStrausExactness.complete_moduli (m : ℕ) (hm : 0 < m) :
    (∀ r : ℕ, jacobiSym (r : ℤ) (4 * m - 1) = -1 →
      ∃ a c d : ℕ, a * c * d = m ∧ 4 * m - 1 ∣ c * r + a) ↔
      (m = 1 ∨ m = 2 ∨ m = 4) :=
  ErdosStrausExactness.completeModulus_iff hm

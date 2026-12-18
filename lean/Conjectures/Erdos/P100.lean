import Conjectures.Erdos.P100.Part025

/-
Erdős100, official accepted proof credited to JenW1N.
https://conjectures.io/results/17d91a27-7493-4ca3-841b-c1763651f34a
Original SHA256: d03907ddc9c1aa1ded23ac2a793d9679f1917734aa247220c79844b40c796f73
Reused Guth–Katz and additive combinatorics: Apache-2.0, credited in original source.
Original author and license notices retained in the accepted-source archive.
-/

theorem erdos100_frozen_of_public_target
    (h : True ↔ ∃ C > (0 : ℝ),
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n →
          Erdos100.DistancesSeparated A →
            Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) > C * n) :
    (letI := Classical.propDecidable;
    open scoped Classical in
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ P.card →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ dist x y) →
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, ∀ w ∈ P,
        dist x y ≠ dist z w → 1 ≤ |dist x y - dist z w|) →
      ∃ x ∈ P, ∃ y ∈ P, c * (P.card : ℝ) ≤ dist x y) := by
  classical
  obtain ⟨c, hc, hh⟩ := h.mp True.intro
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hh
  refine ⟨c, hc, N, ?_⟩
  intro P hcard _ hsep
  have hd := hN P.card hcard P rfl
    (fun x y z w hx hy hz hw => hsep x hx y hy z hz w hw)
  by_contra! hn
  have hdiam : Metric.diam (P : Set (EuclideanSpace ℝ (Fin 2))) ≤ c * (P.card : ℝ) :=
    Metric.diam_le_of_forall_dist_le
      (mul_nonneg hc.le (Nat.cast_nonneg _))
      (fun x hx y hy => (hn x hx y hy).le)
  exact (not_le_of_gt hd) hdiam

theorem Conjectures.Erdos.P100 : ((
letI := Classical.propDecidable;
open scoped Classical in
∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ P.card →
 (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ dist x y) →
 (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, ∀ w ∈ P, dist x y ≠ dist z w → 1 ≤ |dist x y - dist z w|) →
 ∃ x ∈ P, ∃ y ∈ P, c * (P.card : ℝ) ≤ dist x y
)) := by
  exact erdos100_frozen_of_public_target target

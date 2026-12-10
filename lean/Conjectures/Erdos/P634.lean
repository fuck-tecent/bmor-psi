import Mathlib
import Conjectures.Erdos.P634.Part58

/-
Adapted from Vico Bonfioli, erdos_634_proof (MIT License).
Copyright (c) 2026 Vico Bonfioli.
Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files, to deal in the Software
without restriction, including without limitation the rights to use, copy,
modify, merge, publish, distribute, sublicense, and/or sell copies of the
Software, subject to the MIT License terms.
Modified for compiler 4.36.0 multi-file packaging and Erdős 634 n=19 bridge.
-/

open Erdos634.Geometry

private lemma p634_affineIndep_of_isTri
    (T : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hT : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
      ¬ ∃ t : ℝ, T k - T i = t • (T j - T i)) :
    AffineIndependent ℝ T := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ T (0 : Fin 3)]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g ⟨1, by decide⟩ • (T 1 - T 0) + g ⟨2, by decide⟩ • (T 2 - T 0) = 0 := by
    have hfin : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      decide
    rw [hfin, Finset.sum_pair (by decide)] at hg
    simpa [vsub_eq_sub] using hg
  have hg2 : g ⟨2, by decide⟩ = 0 := by
    by_contra h2
    have hcol : ∃ t : ℝ, T 2 - T 0 = t • (T 1 - T 0) := by
      refine ⟨-(g ⟨1, by decide⟩ / g ⟨2, by decide⟩), ?_⟩
      have h1 : g ⟨2, by decide⟩ • (T 2 - T 0) = -(g ⟨1, by decide⟩ • (T 1 - T 0)) :=
        eq_neg_of_add_eq_zero_right hsum
      calc T 2 - T 0
          = (g ⟨2, by decide⟩)⁻¹ • (g ⟨2, by decide⟩ • (T 2 - T 0)) := by
              rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
        _ = (g ⟨2, by decide⟩)⁻¹ • (-(g ⟨1, by decide⟩ • (T 1 - T 0))) := by rw [h1]
        _ = (-(g ⟨1, by decide⟩ / g ⟨2, by decide⟩)) • (T 1 - T 0) := by
              rw [smul_neg, smul_smul, ← neg_smul]; congr 1; ring
    exact hT 0 1 2 (by decide) (by decide) (by decide) hcol
  have hg1 : g ⟨1, by decide⟩ = 0 := by
    rw [hg2, zero_smul, add_zero] at hsum
    rcases smul_eq_zero.mp hsum with h1 | hsub
    · exact h1
    · exfalso
      have hcol : ∃ t : ℝ, T 1 - T 0 = t • (T 2 - T 0) := ⟨0, by rw [zero_smul]; exact hsub⟩
      exact hT 0 2 1 (by decide) (by decide) (by decide) hcol
  rintro ⟨x, hx⟩
  fin_cases x
  · exact (hx rfl).elim
  · exact hg1
  · exact hg2

theorem Conjectures.Erdos.P634 :
    (
    letI := Classical.propDecidable;
    let Collinear3 (x y z : EuclideanSpace ℝ (Fin 2)) : Prop :=
      ∃ t : ℝ, z - x = t • (y - x);
    let IsTri (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) : Prop :=
      ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear3 (T i) (T j) (T k);
    let triSet (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
      convexHull ℝ (Set.range T);
    ∀ T : Fin 3 → EuclideanSpace ℝ (Fin 2), IsTri T →
      ¬ ∃ S : Fin 19 → (Fin 3 → EuclideanSpace ℝ (Fin 2)),
        (∀ i : Fin 19, IsTri (S i)) ∧
        (∀ i j : Fin 19, i ≠ j → ∀ x : EuclideanSpace ℝ (Fin 2),
          ¬(x ∈ interior (triSet (S i)) ∧ x ∈ interior (triSet (S j)))) ∧
        (⋃ i : Fin 19, triSet (S i)) = triSet T ∧
        (∀ i j : Fin 19, ∃ e : IsometryEquiv (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
          ∀ k : Fin 3, e (S i k) = S j k)
    ) := by
  dsimp only
  intro T hT hS
  rcases hS with ⟨S, hStri, hdisj, hcov, hcong⟩
  let D : CongruentDissection 19 :=
    { target := ⟨T, p634_affineIndep_of_isTri T hT⟩
      tile := fun i => ⟨S i, p634_affineIndep_of_isTri (S i) (hStri i)⟩
      covers := hcov
      interiors_disjoint := fun {i j} hij => Set.disjoint_left.mpr fun {x} hxi hxj => hdisj i j hij x ⟨hxi, hxj⟩
      model := ⟨S 0, p634_affineIndep_of_isTri (S 0) (hStri 0)⟩
      tiles_congruent := fun i => by
         obtain ⟨e, he⟩ := hcong i 0
         exact ⟨e, Equiv.refl (Fin 3), he⟩ }
  exact Erdos634.Draft.TheoremP6.theoremP_6 19 D (by decide) (by decide) (by decide)

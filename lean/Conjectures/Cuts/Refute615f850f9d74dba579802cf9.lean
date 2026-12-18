import Mathlib
import Conjectures.Cuts.Refute1faaf91a10bd9fd45b60a2e3

/-!
Refutation of `L-math-encyclopedia-erdos-ulam-dense-plane` (Erdős–Ulam problem in
`EuclideanSpace ℝ (Fin 2)`), reduced via the standard Euclidean isometry
`EuclideanSpace ℝ (Fin 2) ≃ᵢ ℂ` to the verified refutation of `L-erdos-p212`
(`Conjectures.Cuts.Refute1faaf91a10bd9fd45b60a2e3`).
-/

private def ulamToC (p : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨p 0, p 1⟩

private def ulamOfC (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z.re, z.im]

private lemma ulamToC_ofC (z : ℂ) : ulamToC (ulamOfC z) = z := by
  apply Complex.ext <;> simp [ulamToC, ulamOfC]

private lemma dist_ulamToC (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (ulamToC p) (ulamToC q) = dist p q := by
  rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply,
    EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [ulamToC, Complex.sub_re, Complex.sub_im, Real.dist_eq, sq_abs]
  ring_nf

private lemma isometry_ulamToC : Isometry ulamToC :=
  Isometry.of_dist_eq dist_ulamToC

private theorem ulam_from_p212
    (hp212 : ¬ (letI := Classical.propDecidable;
      ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast)) :
    ¬ (by
      classical
      exact
        ∃ S : Set (EuclideanSpace ℝ (Fin 2)), Dense S ∧ ∀ p ∈ S, ∀ q ∈ S, ∃ r : ℚ, dist p q = (r : ℝ)) := by
  classical
  rintro ⟨S, hdense, hrat⟩
  apply hp212
  refine ⟨ulamToC '' S, ?_, ?_⟩
  · intro z
    rw [← ulamToC_ofC z]
    exact image_closure_subset_closure_image isometry_ulamToC.continuous
      ⟨ulamOfC z, hdense (ulamOfC z), rfl⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _
    obtain ⟨r, hr⟩ := hrat p hp q hq
    exact ⟨r, by rw [dist_ulamToC, hr]⟩

theorem Conjectures.Cuts.Refute615f850f9d74dba579802cf9 : ¬ (by
  classical
  exact
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)), Dense S ∧ ∀ p ∈ S, ∀ q ∈ S, ∃ r : ℚ, dist p q = (r : ℝ)) := by
  exact ulam_from_p212 Conjectures.Cuts.Refute1faaf91a10bd9fd45b60a2e3

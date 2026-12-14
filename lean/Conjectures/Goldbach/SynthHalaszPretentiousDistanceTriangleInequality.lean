import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthHalaszPretentiousDistanceTriangleInequality : (letI := Classical.propDecidable;
∀ (P : Finset ℕ) (f g h : ℕ → ℂ), (∀ p ∈ P, 0 < p) → (∀ p ∈ P, ‖f p‖ = 1 ∧ ‖g p‖ = 1 ∧ ‖h p‖ = 1) → let D2 : (ℕ → ℂ) → (ℕ → ℂ) → ℝ := fun u v => Finset.sum P (fun p => (1 - (u p * starRingEnd ℂ (v p)).re) / (p : ℝ)); D2 f g = (1 / 2) * Finset.sum P (fun p => ‖f p - g p‖ ^ 2 / (p : ℝ)) ∧ 0 ≤ D2 f g ∧ Real.sqrt (D2 f h) ≤ Real.sqrt (D2 f g) + Real.sqrt (D2 g h)) := by
  classical
  intro P f g h hP hunit
  let D2 : (ℕ → ℂ) → (ℕ → ℂ) → ℝ :=
    fun u v => ∑ p ∈ P, (1 - (u p * starRingEnd ℂ (v p)).re) / (p : ℝ)
  change D2 f g = (1 / 2) * (∑ p ∈ P, ‖f p - g p‖ ^ 2 / (p : ℝ)) ∧
    0 ≤ D2 f g ∧ Real.sqrt (D2 f h) ≤ Real.sqrt (D2 f g) + Real.sqrt (D2 g h)
  have heq (u v : ℕ → ℂ) (hu : ∀ p ∈ P, ‖u p‖ = 1) (hv : ∀ p ∈ P, ‖v p‖ = 1) :
      D2 u v = (1 / 2) * (∑ p ∈ P, ‖u p - v p‖ ^ 2 / (p : ℝ)) := by
    dsimp only [D2]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hsq : ‖u p - v p‖ ^ 2 = 1 ^ 2 + 1 ^ 2 - 2 * (u p * starRingEnd ℂ (v p)).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hu p hp, hv p hp]
    rw [hsq]
    ring
  have hf (p : ℕ) (hp : p ∈ P) : ‖f p‖ = 1 := (hunit p hp).1
  have hg (p : ℕ) (hp : p ∈ P) : ‖g p‖ = 1 := (hunit p hp).2.1
  have hh (p : ℕ) (hp : p ∈ P) : ‖h p‖ = 1 := (hunit p hp).2.2
  refine ⟨heq _ _ hf hg, ?_, ?_⟩
  · rw [heq _ _ hf hg]
    positivity
  let emb (u : ℕ → ℂ) : EuclideanSpace ℂ ↥P :=
    WithLp.toLp 2 (fun p : ↥P => (Real.sqrt (2 * (p.val : ℝ)))⁻¹ • u p.val)
  have hd (u v : ℕ → ℂ) (hu : ∀ p ∈ P, ‖u p‖ = 1) (hv : ∀ p ∈ P, ‖v p‖ = 1) :
      Real.sqrt (D2 u v) = ‖emb u - emb v‖ := by
    rw [heq _ _ hu hv, EuclideanSpace.norm_eq]
    congr 1
    rw [Finset.mul_sum, Finset.univ_eq_attach,
      ← Finset.sum_attach P (fun p : ℕ => (1 / 2) * (‖u p - v p‖ ^ 2 / (p : ℝ)))]
    apply Finset.sum_congr rfl
    intro p hp
    change (1 / 2) * (‖u p.val - v p.val‖ ^ 2 / (p.val : ℝ)) =
      ‖(Real.sqrt (2 * (p.val : ℝ)))⁻¹ • u p.val -
        (Real.sqrt (2 * (p.val : ℝ)))⁻¹ • v p.val‖ ^ 2
    rw [← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt (by positivity)]
    ring
  rw [hd _ _ hf hh, hd _ _ hf hg, hd _ _ hg hh]
  have htriangle := norm_add_le (emb f - emb g) (emb g - emb h)
  rwa [sub_add_sub_cancel] at htriangle

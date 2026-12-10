import Mathlib

/-!
Bookkeeping for the degree identity (AR2).
-/

open scoped ENNReal

namespace ArakDeg

noncomputable section

theorem deg_identity {ι : Type} [Fintype ι] (X : ι → ℝ≥0∞) (hX0 : ∀ i, 0 < X i) (hXt : ∀ i, X i < ⊤)
    (e : ι → ℂ) (he : ∀ i, e i ≠ 0) (a : NNReal) (ha : 0 < a) (r : ℝ) (n : ℕ)
    (idx idx' : ℝ) (hidx : 0 < idx) (hidx' : idx' = idx * ∏ i, ‖e i‖) :
    Real.log idx' - ∑ i, Real.log (‖e i‖ₑ * X i).toReal =
      Real.log idx - ∑ i, Real.log ((((a : ℝ≥0∞) ^ r) ^ n * X i).toReal) +
        Fintype.card ι * (n * r * Real.log a) := by
  have hx : ∀ i, 0 < (X i).toReal := fun i => ENNReal.toReal_pos (hX0 i).ne' (hXt i).ne
  have hne : ∀ i, 0 < ‖e i‖ := fun i => norm_pos_iff.2 (he i)
  have ha' : (0 : ℝ) < a := ha
  have h1 : ∀ i, Real.log (‖e i‖ₑ * X i).toReal = Real.log ‖e i‖ + Real.log (X i).toReal := by
    intro i
    rw [ENNReal.toReal_mul, toReal_enorm, Real.log_mul (hne i).ne' (hx i).ne']
  have h2 : ∀ i, Real.log ((((a : ℝ≥0∞) ^ r) ^ n * X i).toReal) =
      n * (r * Real.log a) + Real.log (X i).toReal := by
    intro i
    have hpos : (0 : ℝ) < ((a : ℝ) ^ r) ^ n := pow_pos (Real.rpow_pos_of_pos ha' r) n
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
      Real.log_mul hpos.ne' (hx i).ne', Real.log_pow, Real.log_rpow ha']
  have h3 : Real.log idx' = Real.log idx + ∑ i, Real.log ‖e i‖ := by
    rw [hidx', Real.log_mul hidx.ne' (Finset.prod_pos fun i _ => hne i).ne',
      Real.log_prod (fun i _ => (hne i).ne')]
  simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h3]
  ring

theorem norm_prod_embeddings (E : Type) [Field E] [NumberField E] (d : E) :
    |((Algebra.norm ℚ d : ℚ) : ℝ)| = ∏ σ : E →+* ℂ, ‖σ d‖ := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ d
  have h2 : ∏ σ : E →ₐ[ℚ] ℂ, σ d = ∏ σ : E →+* ℂ, σ d := by
    refine Fintype.prod_equiv (RingHom.equivRatAlgHom (R := E) (S := ℂ)).symm _ _ fun σ => rfl
  rw [h2] at h
  have h3 := congrArg (fun z : ℂ => ‖z‖) h
  simp only [norm_prod] at h3
  rw [← h3]
  simp [Complex.norm_ratCast]

end

end ArakDeg

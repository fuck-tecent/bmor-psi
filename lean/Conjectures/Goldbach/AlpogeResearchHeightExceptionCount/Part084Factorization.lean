import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part080Minkowski
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part006LocalLoss
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part082LocalLosses

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.ABC.LogRootDiscriminant
section

/-! # The logarithmic root discriminant -/

section

noncomputable section

namespace OAI.NumberTheory.ABC

open NumberField Real

/-- The logarithmic root discriminant. -/
def logRootDiscriminant (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / Module.finrank ℚ K

variable (K : Type*) [Field K] [NumberField K]

lemma logRootDiscriminant_nonneg : 0 ≤ logRootDiscriminant K := by
  unfold logRootDiscriminant
  refine div_nonneg (log_nonneg ?_) (by positivity)
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

end OAI.NumberTheory.ABC

end
end
end

-- OAI.NumberTheory.ABC.HeightNormalization
section

/-! # Normalizing a tuple of algebraic numbers by the adelic box lemma -/

section

namespace OAI.NumberTheory.ABC

open NumberField Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height

variable {K ι : Type*} [Field K] [NumberField K]

lemma logRootDiscriminant_eq_abs (K : Type*) [Field K] [NumberField K] :
    logRootDiscriminant K = |log (discr K)| / Module.finrank ℚ K := by
  rw [← abs_of_nonneg (logRootDiscriminant_nonneg K), logRootDiscriminant, abs_div, log_abs, Nat.abs_cast]

/-- Find a nonzero scalar in a prescribed box, adjusting the archimedean
log radii uniformly to reach mean `logRootDiscriminant K + 2`. -/
theorem exists_box {R : Place K → ℝ} {μ} (h : HasMean R μ)
    (hex : ∀ v : FinPlace K, ∃ x, v.abv x = exp (R (.fin v))) :
    ∃ a : K, a ≠ 0 ∧ ∀ v, v.abv a ≤ exp (R v + arch v (logRootDiscriminant K + 2 - μ)) := by
  have h' := h.add (hasMean_arch (logRootDiscriminant K + 2 - μ))
  apply exists_small_scalar h'.light
  · intro v hv
    rw [arch_eq_zero hv, add_zero]
    cases v with
    | inf => exact (hv rfl).elim
    | fin v => exact hex v
  · rw [h'.eq, ← logRootDiscriminant_eq_abs]
    linarith

/-- Normalize to be integral and almost as small as the height allows. -/
theorem exists_normalization [Finite ι] (x : ι → K) :
    ∃ c : K, c ≠ 0 ∧ ∀ (v : Place K) (i : ι),
      v.abv (c * x i) ≤ exp (arch v (projectiveHeight x + logRootDiscriminant K + 2)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, one_ne_zero, by simp [exp_nonneg]⟩
  have hf := Set.finite_range x
  have : Nonempty ι := (Function.ne_iff.mp hx).nonempty
  have hex (v : Place K) : ∃ y, v.abv y = exp (-log (v.abvMax x)) := by
    obtain ⟨i, hi⟩ := v.exists_eq_abvMax hf
    exact ⟨_, by rw [exp_neg, exp_log (v.abvMax_pos hf hx), ← hi, ← map_inv₀]⟩
  obtain ⟨c, hc, h⟩ := exists_box (hasMean_projectiveHeight hf).neg (fun v => hex (.fin v))
  refine ⟨c, hc, fun v i => ?_⟩
  rw [map_mul]
  refine (mul_le_mul (h v) ((v.le_abvMax hf i).trans (le_exp_log _))
    (v.abv.nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, neg_add_cancel_comm, sub_neg_eq_add, add_comm _ (projectiveHeight x),
    ← add_assoc]

end OAI.NumberTheory.ABC

end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Factorization
section

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode

open NumberField Real OAI.NumberTheory.Transcendence.Arith Gauge
open Fintype (card)

variable {γ K : Type} [Fintype γ] [Field K] [NumberField K]
    {E : ℕ} {a : γ → K}

/-- Patterns, plus correction factors (unit patterns). -/
abbrev Factors (γ : Type) (E : ℕ) := Pattern γ E ⊕ γ

section
variable [DecidableEq γ]

def powers : Factors γ E → γ → ℕ :=
  Sum.elim weights (fun i j => if i = j then 1 else 0)

omit [Fintype γ] in
lemma powers_le (hE : 0 < E) (e : Factors γ E) (j) : powers e j ≤ E := by
  cases e with
  | inl e => exact weights_le ..
  | inr i => simp only [powers, Sum.elim_inr]; split <;> omega

omit [Fintype γ] in
lemma powers_pos (hE : 0 < E) (e : Factors γ E) : ∃ j, 0 < powers e j := by
  cases e with
  | inl e => exact weights_pos hE e
  | inr i => exact ⟨i, by simp [powers]⟩

end

/-- Exact factorization up to rescaling, with factor size bounds.
`C` is a constant for absorbing box errors. -/
structure Factored {τ : Type} [Fintype τ] (E : ℕ) (C : ℝ) (a : γ → K)
    (r : τ → γ → ℕ) where
  g : τ → K
  exact : ∃ c : K, c ≠ 0 ∧ ∀ j, ∏ e, g e ^ r e j = c * a j
  m : τ → ℝ
  nonneg (e) : 0 ≤ m e
  budget (j) : ∑ e, r e j * m e = projectiveHeight a
  factors (v : Place K) : ∃ D, Splits E r a v D ∧ ∀ e,
    v.abv (g e) ≤ exp (arch v (m e + C * fieldLoss K) - D e)

section

variable {τ : Type} [Fintype τ] {r : τ → γ → ℕ}

lemma Factored.integral {C : ℝ} (A : Factored E C a r) (e : τ) :
    IsIntegral ℤ (A.g e) := by
  rw [FinPlace.isIntegral_iff]
  intro v
  obtain ⟨_, hD, h⟩ := A.factors (.fin v)
  refine (h e).trans ?_
  rw [arch_eq_zero (Place.not_isInf_fin _), exp_le_one_iff, sub_nonpos]
  exact hD.nonneg e

private lemma delta_le : OAI.NumberTheory.ABC.logRootDiscriminant K + 2 ≤ fieldLoss K := by
  rw [fieldLoss, ← OAI.NumberTheory.ABC.logRootDiscriminant_eq_abs]
  linarith [spanLoss_nonneg K]

variable {m : τ → ℝ} {D : Place K → τ → ℝ}

private lemma losses_light (hs : ∀ v, Splits E r a v (D v))
    (e : τ) (he : ∃ j, 0 < r e j) : Light (D · e) := by
  obtain ⟨j, hj⟩ := he
  refine light_squeeze light_zero (hasMean_lam a j).light (fun v => (hs v).nonneg e)
    (fun v => ?_)
  rw [← (hs v).split j]
  refine (le_mul_of_one_le_left ((hs v).nonneg e) (Nat.one_le_cast.mpr hj)).trans ?_
  exact Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg (r i j)) ((hs v).nonneg i))
    (Finset.mem_univ e)

private lemma budget_eq (hs : ∀ v, Splits E r a v (D v))
    (avg : ∀ e, HasMean (D · e) (m e)) (j) :
    ∑ e, r e j * m e = projectiveHeight a := by
  rw [← (hasMean_sum (s := Finset.univ) fun e _ => (avg e).const_mul (r e j)).eq,
    funext fun v => (hs v).split j]
  exact (hasMean_lam a j).eq

private lemma correction_height [Nonempty γ] (ha : ∀ j, a j ≠ 0)
    (hs : ∀ v, Splits E r a v (D v)) (hr : ∀ e j, r e j ≤ E)
    (avg : ∀ e, HasMean (D · e) (m e))
    {g : τ → K} (hne : ∀ e, g e ≠ 0)
    (hg : ∀ e (v : Place K), v.abv (g e) ≤ exp (arch v (m e + fieldLoss K) - D v e)) :
    projectiveHeight (fun j => a j / ∏ e, g e ^ r e j) ≤ E * (card τ * fieldLoss K) := by
  let err (e : τ) (v : Place K) :=
    arch v (m e + fieldLoss K) - D v e - log (v.abv (g e))
  have mean_err (e) : HasMean (err e) (fieldLoss K) := by
    simpa only [abv_place, add_sub_cancel_left, sub_zero] using
      ((hasMean_arch (m e + fieldLoss K)).sub (avg e)).sub (hasMean_log (g e))
  have hm := ((OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range a)).sub
    (hasMean_arch (projectiveHeight a))).add
    ((hasMean_sum (s := Finset.univ) fun e _ => mean_err e).const_mul E)
  rw [sub_self, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hm
  apply (OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range _)).le hm
  intro v
  obtain ⟨j, hj⟩ := v.exists_eq_abvMax (Set.finite_range (fun j => a j / ∏ e, g e ^ r e j))
  have nz (e) : v.abv (g e ^ r e j) ≠ 0 :=
    (v.abv.pos (pow_ne_zero _ (hne e))).ne'
  rw [← hj, map_div₀, map_prod, log_div (v.abv.pos (ha j)).ne'
    (Finset.prod_ne_zero_iff.mpr fun e _ => nz e), log_prod (fun e _ => nz e)]
  simp_rw [map_pow, log_pow]
  have key :
      ∑ e, r e j * (arch v (m e) - D v e - log (v.abv (g e))) ≤
        E * ∑ e, err e v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have he : 0 ≤ err e v :=
      sub_nonneg.mpr ((log_le_iff_le_exp (v.abv.pos (hne e))).mpr (hg e v))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr e j)) he)
    unfold err
    gcongr
    apply Gauge.arch_mono
    linarith [fieldLoss_ge K]
  simp only [mul_sub, Finset.sum_sub_distrib, (hs v).split j, lam] at key
  have hs' : ∑ e, r e j * arch v (m e) = arch v (projectiveHeight a) := by
    by_cases h : IsArch v
    · simpa [arch_eq h] using budget_eq hs avg j
    · simp [arch_eq_zero h]
  rw [hs'] at key
  linarith only [key]

end

variable [DecidableEq γ] [Nonempty γ]

/-- Factor theorem. Any `C` large enough based on the pattern
count and `E` will do. -/
lemma factor (ha : ∀ j, a j ≠ 0) (hE : 0 < E)
    {C : ℝ} (hC : E * (card (Pattern γ E) : ℝ) + 1 ≤ C) :
    Nonempty (Factored E C a (powers : Factors γ E → γ → ℕ)) := by
  choose D hs hreal using allocate ha hE
  let m (e) := mean (D · e)
  have avg (e) : HasMean (D · e) (m e) :=
    (losses_light hs e (weights_pos hE e)).hasMean
  have box (e) : ∃ g : K, g ≠ 0 ∧ ∀ v : Place K,
      v.abv g ≤ exp (arch v (m e + fieldLoss K) - D v e) := by
    obtain ⟨g, hg, h⟩ := OAI.NumberTheory.ABC.exists_box (avg e).neg
      (fun v => hreal (.fin v) (Place.not_isInf_fin _) e)
    refine ⟨g, hg, fun v => (h v).trans (exp_le_exp.mpr ?_)⟩
    rw [sub_neg_eq_add, add_comm _ (m e), add_comm (-_)]
    exact sub_le_sub_right (arch_mono v (add_le_add le_rfl delta_le)) _
  choose g hne hg using box
  let x (j) := a j / ∏ e, g e ^ weights e j
  obtain ⟨c, hc, hcx⟩ := OAI.NumberTheory.ABC.exists_normalization x
  have hΔ : 0 ≤ fieldLoss K := (by norm_num : (0 : ℝ) ≤ 100).trans (fieldLoss_ge K)
  refine ⟨{
    g := Sum.elim g (fun j => c * x j)
    m := Sum.elim m (fun _ => 0)
    exact := ⟨c, hc, fun j => ?_⟩
    nonneg := ?_
    budget := ?_
    factors := fun v => ⟨Sum.elim (D v) (fun _ => 0), ⟨?_, ?_, ?_⟩, ?_⟩
  }⟩
  · have nz : ∏ e, g e ^ weights e j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun e _ => pow_ne_zero _ (hne e))
    rw [Fintype.prod_sum_type]
    simp [powers, pow_ite, x, -Fintype.prod_sum_type]
    rw [← mul_div_assoc c, mul_div_cancel₀ _ nz]
  · rintro (e|_)
    · exact hasMean_zero.le (avg e) (fun v => (hs v).nonneg e)
    · exact le_rfl
  · simpa [powers, Fintype.sum_sum_type] using budget_eq hs avg
  · rintro (e|_)
    · exact (hs v).nonneg e
    · exact le_rfl
  · simpa [Fintype.sum_sum_type] using (hs v).budget
  · simpa [powers, Fintype.sum_sum_type] using (hs v).split
  · rintro (e|j)
    · refine (hg e v).trans ?_
      simp only [Sum.elim_inl]
      gcongr
      apply Gauge.arch_mono
      apply add_le_add le_rfl
      exact le_mul_of_one_le_left hΔ ((le_add_of_nonneg_left (by positivity)).trans hC)
    · simp only [Sum.elim_inr, zero_add, sub_zero]
      refine (hcx v j).trans ?_
      gcongr
      apply Gauge.arch_mono
      apply le_trans _ (mul_le_mul_of_nonneg_right hC hΔ)
      rw [add_one_mul, mul_assoc, add_assoc]
      exact add_le_add (correction_height ha hs weights_le avg hne hg) delta_le

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode

end
end
end

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior004
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior006
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior029
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior001
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior002
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior030
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior031
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior101
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior104

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Matching
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open NumberField OAI.NumberTheory.Transcendence.Arith Gauge

variable {α β γ K : Type} [Fintype γ] [Field K] [NumberField K]
    {idx : β → α → γ} {τ σ : Type} [Fintype τ]

structure Splits (E : ℕ) (r : τ → γ → ℕ) (a : γ → K)
    (v : Place K) (D : τ → ℝ) : Prop where
  nonneg (e) : 0 ≤ D e
  budget : ∑ e, D e ≤ localRad a v + (∑ j, lam a v j) / E
  split (j) : ∑ e, r e j * D e = lam a v j

def pad (E k : ℕ) (H i : ℝ) : ℝ :=
  (1 + i / E) * (H / k)

structure Matches {E k : ℕ} (F : ProbePlan idx τ σ E k)
    (a : γ → K) (H : ℝ) (z : σ → 𝓞 K) : Prop where
  small : ∀ i (v : InfinitePlace K), v (z i : K) ≤ Real.exp (pad E k H 3)
  factors : ∀ v : Place K, ∃ D, Splits E F.mult a v D ∧ ∀ e,
    v.abv (MvPolynomial.aeval z (F.g e)).val ≤
      Real.exp (arch v (F.len e * pad E k H 2) - D e)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.LocalLosses
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode

open OAI.NumberTheory.Transcendence.Arith

abbrev Remainder (γ : Type) (E : ℕ) := {r : γ → Fin E // ∃ j, 0 < (r j).val}

abbrev Pattern (γ : Type) (E : ℕ) := γ ⊕ Remainder γ E

variable {γ : Type} [DecidableEq γ] {E : ℕ}

def weights (e : Pattern γ E) (j : γ) : ℕ := match e with
  | .inl i => if i = j then E else 0
  | .inr r => (r.val j).val

lemma weights_le (e : Pattern γ E) (j) : weights e j ≤ E := by
  cases e with
  | inl i => simp only [weights]; split <;> simp
  | inr r => exact (r.val j).isLt.le

lemma weights_pos (hE : 0 < E) (e : Pattern γ E) : ∃ j, 0 < weights e j := by
  cases e with
  | inl i => exact ⟨i, by simpa [weights]⟩
  | inr r => exact r.property

variable [Fintype γ] {K : Type} [Field K] [NumberField K] {a : γ → K}

omit [DecidableEq γ] in
private lemma exists_steps (v : FinPlace K) (ha : ∀ j, a j ≠ 0) (j : γ) :
    ∃ n : ℕ, lam a (.fin v) j = n * Real.log v.step := by
  let : Nonempty γ := ⟨j⟩
  obtain ⟨i, hi⟩ := (Place.fin v).exists_eq_abvMax (Set.finite_range a)
  have h := lam_nonneg ha (.fin v) j
  rw [lam, ← hi, Place.abv_fin, v.abv_eq_step (ha i), v.abv_eq_step (ha j),
    Real.log_zpow, Real.log_zpow, ← sub_mul, ← Int.cast_sub] at h ⊢
  generalize (_ - _ : ℤ) = z at *
  have hz : (0 : ℝ) ≤ z :=
    nonneg_of_mul_nonneg_left h (Real.log_pos v.one_lt_step)
  refine ⟨z.toNat, ?_⟩
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast hz : 0 ≤ z)).symm

private lemma place_remainder (s : γ → Fin E) :
    ∃ c : Remainder γ E → ℕ, ∑ r, c r ≤ 1 ∧
      ∀ j, ∑ r, (r.val j).val * c r = (s j).val := by
  by_cases h : ∃ j, 0 < (s j).val
  · exact ⟨fun r => if r = ⟨s, h⟩ then 1 else 0, by simp, by simp [mul_ite]⟩
  · push Not at h
    exact ⟨0, by simp, fun j => by simp [(h j).antisymm (Nat.zero_le _)]⟩

private lemma split_mult (n : γ → ℕ) (hE : 0 < E) :
    ∃ m : Pattern γ E → ℕ, (∀ j, ∑ e, weights e j * m e = n j) ∧
      (∑ e, m e) * E ≤ (∑ j, n j) + E := by
  obtain ⟨c, hc, hc'⟩ := place_remainder fun j => (⟨n j % E, Nat.mod_lt _ hE⟩ : Fin E)
  refine ⟨Sum.elim (fun j => n j / E) c, fun j => ?_, ?_⟩
  · simpa [Fintype.sum_sum_type, weights, ite_mul, hc'] using Nat.div_add_mod (n j) E
  · rw [Fintype.sum_sum_type, add_mul, Finset.sum_mul]
    exact add_le_add (Finset.sum_le_sum fun j _ => Nat.div_mul_le_self _ _)
      (mul_le_of_le_one_left (Nat.zero_le E) hc)

lemma allocate (ha : ∀ j, a j ≠ 0) (hE : 0 < E) (v : Place K) :
    ∃ D : Pattern γ E → ℝ, Splits E weights a v D ∧
      (¬ v.IsInf → ∀ e, ∃ x : K, v.abv x = Real.exp (-D e)) := by
  have hE' : 0 < (E : ℝ) := by positivity
  cases v with
  | inf v =>

    refine ⟨Sum.elim (fun j => lam a (.inf v) j / E) (fun _ => 0),
      ⟨?_, ?_, ?_⟩, fun h => (h rfl).elim⟩
    · rintro (j|r)
      · exact div_nonneg (lam_nonneg ha _ _) hE'.le
      · exact le_rfl
    · simp [Fintype.sum_sum_type, localRad_inf, Finset.sum_div]
    · simp [Fintype.sum_sum_type, weights, ite_mul, mul_div_cancel₀ _ hE'.ne']
  | fin v =>
    by_cases h : ∀ i j, (Place.fin v).abv (a i) = (Place.fin v).abv (a j)
    · have h' (j) : lam a (.fin v) j = 0 := by
        let : Nonempty γ := ⟨j⟩
        obtain ⟨i, hi⟩ := (Place.fin v).exists_eq_abvMax (Set.finite_range a)
        rw [lam, ← hi, h i j, sub_self]
      exact ⟨0, ⟨by simp, by simp [h', localRad_eq_zero h], by simp [h']⟩,
        fun _ _ => ⟨1, by simp⟩⟩

    choose n hn using exists_steps v ha
    obtain ⟨m, hm, hbudget⟩ := split_mult n hE
    have hstep := Real.log_pos v.one_lt_step
    refine ⟨fun e => m e * Real.log v.step, ⟨fun e => by positivity, ?_, ?_⟩, ?_⟩
    · have hrad : localRad a (.fin v) = Real.log v.step :=
        (localRad_eq_step h).trans (OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step_eq_log v)
      have hbudget' : (∑ e, (m e : ℝ)) * E ≤ (∑ j, (n j : ℝ)) + E := by
        exact_mod_cast hbudget
      simp_rw [hrad, hn, ← Finset.sum_mul, ← sub_le_iff_le_add', le_div_iff₀ hE']
      linear_combination Real.log v.step * hbudget'
    · intro j
      rw [hn, ← hm, Nat.cast_sum, Finset.sum_mul]
      simp [mul_assoc]
    · intro _ e
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log v.step_pos,
        ← zpow_natCast, ← zpow_neg]
      exact v.exists_abv_eq_step_zpow _

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.LogRootDiscriminant
section
section

noncomputable section

namespace OAI.NumberTheory.ABC

open NumberField Real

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

-- OpenAI math · OAI.NumberTheory.ABC.HeightNormalization
section
section

namespace OAI.NumberTheory.ABC

open NumberField Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height

variable {K ι : Type*} [Field K] [NumberField K]

lemma logRootDiscriminant_eq_abs (K : Type*) [Field K] [NumberField K] :
    logRootDiscriminant K = |log (discr K)| / Module.finrank ℚ K := by
  rw [← abs_of_nonneg (logRootDiscriminant_nonneg K), logRootDiscriminant, abs_div, log_abs, Nat.abs_cast]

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

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Factorization
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode

open NumberField Real OAI.NumberTheory.Transcendence.Arith Gauge
open Fintype (card)

variable {γ K : Type} [Fintype γ] [Field K] [NumberField K]
    {E : ℕ} {a : γ → K}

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
    apply arch_mono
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
      apply arch_mono
      apply add_le_add le_rfl
      exact le_mul_of_one_le_left hΔ ((le_add_of_nonneg_left (by positivity)).trans hC)
    · simp only [Sum.elim_inr, zero_add, sub_zero]
      refine (hcx v j).trans ?_
      gcongr
      apply arch_mono
      apply le_trans _ (mul_le_mul_of_nonneg_right hC hΔ)
      rw [add_one_mul, mul_assoc, add_assoc]
      exact add_le_add (correction_height ha hs weights_le avg hne hg) delta_le

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Digits
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode

open NumberField Real OAI.NumberTheory.Transcendence.Arith.Gauge
open OAI.NumberTheory.ABC.Rational.Probes.Digits

variable {K : Type} [Field K] [NumberField K] {h : ℝ}

lemma integral_near (x : K) :
    ∃ q : 𝓞 K, ∀ v : InfinitePlace K, v ((q : K) - x) ≤ exp (fieldLoss K - 2) := by
  obtain ⟨s, hs, H⟩ := many_integral_near_inf (fun _ => x) le_rfl
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.cast_pos.mp ((exp_pos _).trans hs))
  refine ⟨⟨q, (H q hq).1⟩, fun v => ((H q hq).2 v).trans ?_⟩
  rw [exp_le_exp, fieldLoss]
  have : 0 ≤ |log (discr K)| / Module.finrank ℚ K := by positivity
  linarith

private lemma base_cost (hh : 0 ≤ h) : 1 + (base h : ℝ) ≤ exp (h + 2) := by
  rw [exp_add]
  linear_combination base_le h + 2 * (one_le_exp hh) + exp h * (add_one_le_exp 2)

lemma base_bound (hh : 0 ≤ h) (v : InfinitePlace K) :
    v (base h : K) ≤ exp (h + fieldLoss K) := by
  rw [v.map_natCast]
  apply le_trans (le_add_of_nonneg_left zero_le_one)
  exact (base_cost hh).trans (exp_le_exp.mpr (by linarith [fieldLoss_ge K]))

lemma to_digits {n : ℕ} (hn : 0 < n) (hh : 0 ≤ h)
    (y : 𝓞 K) (hy : ∀ v : InfinitePlace K, v (y : K) ≤ exp (n * h)) :
    ∃ d : ℕ → 𝓞 K, (∑ i : Fin n, d i * (base h : 𝓞 K) ^ i.val) = y ∧
      ∀ i (v : InfinitePlace K), v (d i : K) ≤ exp (h + fieldLoss K) := by
  let t (i : ℕ) := (y : K) / (base h : K) ^ i
  have neg (v : InfinitePlace K) (x : K) : v (-x) = v x := v.1.map_neg x
  have hb : exp h ≤ (base h : ℝ) := Nat.le_ceil _
  have hb' := (exp_pos h).trans_le hb
  have round_scaled (i : ℕ) : ∃ q : 𝓞 K, (i = 0 → q = y) ∧ (i = n → q = 0) ∧
      ∀ v : InfinitePlace K, v ((q : K) - t i) ≤ exp (fieldLoss K - 2) := by
    rcases eq_or_ne i 0 with rfl | hi
    · exact ⟨y, fun _ => rfl, by omega, by simp [t, exp_nonneg]⟩
    by_cases hin : i = n
    · subst i
      refine ⟨0, by omega, fun _ => rfl, fun v => le_trans (b := 1) ?_
        (one_le_exp (by linarith [fieldLoss_ge K]))⟩
      simpa [t, neg, div_le_one (pow_pos hb' n)] using
        (hy v).trans (show exp (n * h) ≤ (base h : ℝ) ^ n by rw [exp_nat_mul]; gcongr)
    · obtain ⟨q, hq⟩ := integral_near (t i)
      exact ⟨q, by omega, by omega, hq⟩
  choose q q0 qn hq using round_scaled
  refine ⟨fun i => q i - base h * q (i + 1), ?_, fun i v => ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun i => (q i - base h * q (i + 1)) * (base h : 𝓞 K) ^ i)]
    apply Eq.trans _ (Eq.trans (Finset.sum_range_sub' (fun i => q i * (base h : 𝓞 K) ^ i) n)
      (by simp [q0 0 rfl, qn n rfl]))
    exact Finset.sum_congr rfl (fun i _ => by ring)
  · push_cast
    apply le_trans (v.1.sub_le _ (t i) _)
    change v _ + v _ ≤ _
    have ht : t i = base h * t (i + 1) := by
      have : (base h : K) ≠ 0 := by exact_mod_cast hb'.ne'
      dsimp [t]
      rw [pow_succ, div_mul_eq_div_div, mul_div_cancel₀ _ this]
    apply le_trans (add_le_add (hq i v) le_rfl)
    rw [ht, ← mul_sub, map_mul, v.map_natCast, ← neg_sub (q (i + 1) : K), neg]
    apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hq (i + 1) v) hb'.le))
    rw [show h + fieldLoss K = (h + 2) + (fieldLoss K - 2) by ring, exp_add]
    linear_combination exp (fieldLoss K - 2) * base_cost hh

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Padding
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

def slack (E k : ℕ) (H : ℝ) : ℝ := H / k / E

variable {E k : ℕ} {H i j : ℝ}

lemma pad_nonneg (hH : 0 ≤ H) (hi : 0 ≤ i) : 0 ≤ pad E k H i := by
  unfold pad
  positivity

lemma slack_nonneg (hH : 0 ≤ H) : 0 ≤ slack E k H := by
  unfold slack
  positivity

lemma pad_step (hH : 0 ≤ H) (hij : i + 1 ≤ j) :
    pad E k H i + slack E k H ≤ pad E k H j := by
  have h := slack_nonneg (E := E) (k := k) hH
  unfold pad slack at *
  linear_combination H / k / E * hij

lemma le_slack {x : ℝ} (hE : 0 < E) (hk : 0 < k) (hx : E * k * x ≤ H) :
    x ≤ slack E k H := by
  rw [slack, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  linear_combination hx

lemma pad_small (hH : 0 ≤ H) (hE : 3 ≤ E) :
    pad E k H 3 ≤ 2 * H / k := by
  rw [pad, mul_div_assoc 2]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : (3 : ℝ) / E ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hE) (by positivity)
  linarith

lemma pad_max (hH : 0 ≤ H) (hE : 4 ≤ E) (hk : E ≤ k) :
    ((k : ℝ) + 1) * pad E k H 4 ≤ (1 + 6 / E) * H := by
  have hE' : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have hk' : (E : ℝ) ≤ k := by exact_mod_cast hk
  have : (0 : ℝ) < k := by linarith
  unfold pad
  field_simp
  linear_combination H * hE' + 2 * H * hk'

lemma room (hH : 0 < H) (hE : 0 < E) {R : ℝ}
    (h : ((E : ℝ) + 1) * R ≤ k) :
    H / pad E k H 1 + R ≤ k := by
  unfold pad
  field_simp
  linear_combination h

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Construction
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode

open Fintype (card)
open Real NumberField MvPolynomial
open OAI.NumberTheory.Transcendence.Arith Gauge
open OAI.NumberTheory.ABC.Rational.Probes.Digits

variable {α β γ τ K : Type} [Fintype τ] {E k : ℕ}

abbrev Axis (τ : Type) (k : ℕ) := Option (τ × Fin k)

abbrev Lengths (k : ℕ) (r : τ → γ → ℕ) :=
  {len : τ → Fin (k + 1) // (∀ e, 0 < (len e).val) ∧ (∀ j, ∑ e, r e j * (len e).val ≤ k)}

variable {r : τ → γ → ℕ}

def make (idx : β → α → γ) (hr : ∀ e j, r e j ≤ E)
    (len : Lengths k r) : ProbePlan idx τ (Axis τ k) E k where
  mult := r
  mult_le := hr
  len e := (len.val e).val
  len_pos := len.prop.1
  budget := len.prop.2
  g e := poly none fun i : Fin (len.val e).val =>
    some (e, i.castLE (Nat.le_of_lt_succ (len.val e).isLt))
  deg _ := degree ..

variable [Fintype γ] [Field K] [NumberField K]
    {a : γ → K} {C H : ℝ}

private lemma choose_lengths (A : Factored E C a r) (hr : ∀ e j, r e j ≤ E)
    (huse : ∀ e, ∃ j, 0 < r e j) (hE : 0 < E) (hk : 0 < k)
    (hroom : (E + 1) * (card τ * E) ≤ k) (hH : 0 < H) (hHt : projectiveHeight a = H) :
    ∃ L : Lengths k r, ∀ e, A.m e ≤ (L.val e).val * pad E k H 1 := by
  have hpad : 0 < pad E k H 1 := by unfold pad; positivity
  let len (e) := ⌊A.m e / pad E k H 1⌋₊ + 1
  have budget (j) : ∑ e, r e j * len e ≤ k := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sum]
    calc
      _ ≤ ∑ e, (r e j * A.m e / pad E k H 1 + E) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [Nat.cast_mul, Nat.cast_add_one, mul_add, mul_one, mul_div_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (Nat.floor_le (div_nonneg (A.nonneg e) hpad.le)) (by positivity))
          (Nat.cast_le.mpr (hr e j))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, A.budget, hHt, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        exact room hH hE (by exact_mod_cast hroom)
  have hlen (e) : len e < k + 1 := by
    obtain ⟨j, hj⟩ := huse e
    apply Nat.lt_succ_of_le
    refine (Nat.le_mul_of_pos_left _ hj).trans (le_trans ?_ (budget j))
    exact Finset.single_le_sum (f := fun e => r e j * len e) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ e)
  refine ⟨⟨fun e => ⟨len e, hlen e⟩, fun _ => Nat.succ_pos _, budget⟩, fun e => ?_⟩
  change _ ≤ (len e : ℝ) * _
  rw [← div_le_iff₀ hpad, Nat.cast_add_one]
  exact (Nat.lt_floor_add_one _).le

lemma digits (idx : β → α → γ) (A : Factored E C a r) (hr : ∀ e j, r e j ≤ E)
    (huse : ∀ e, ∃ j, 0 < r e j) (hE : 0 < E) (hk : 0 < k)
    (hroom : (E + 1) * (card τ * E) ≤ k) (hH : 0 < H) (hHt : projectiveHeight a = H)
    (hC : 1 ≤ C) (hslack : C * fieldLoss K ≤ slack E k H) :
    ∃ F ∈ Set.range (make (k := k) idx hr), ∃ z : Axis τ k → 𝓞 K,
      (∃ c : K, c ≠ 0 ∧ ∀ j, (F.val z j).val = c * a j) ∧ F.Matches a H z := by
  obtain ⟨L, hL⟩ := choose_lengths A hr huse hE hk hroom hH hHt
  let F := make idx hr L
  let y (e) : 𝓞 K := ⟨A.g e, A.integral e⟩
  have hlen (e) : A.m e + C * fieldLoss K ≤ F.len e * pad E k H 2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pad_step hH.le (i := 1) (by norm_num)) (by positivity))
    rw [mul_add]
    exact add_le_add (hL e) (hslack.trans (le_mul_of_one_le_left (slack_nonneg hH.le)
      (Nat.one_le_cast.mpr (F.len_pos _))))
  have hy (e) (v : InfinitePlace K) : v (y e : K) ≤ exp (F.len e * pad E k H 2) := by
    obtain ⟨D, hD, h⟩ := A.factors (.inf v)
    refine (h e).trans (exp_le_exp.mpr ?_)
    rw [arch_eq (Place.isInf_inf _)]
    exact (sub_le_self _ (hD.nonneg e)).trans (hlen e)
  have hh : 0 ≤ pad E k H 2 := pad_nonneg hH.le (by norm_num)
  choose d hd hsmall using fun e => to_digits (F.len_pos e) hh (y e) (hy e)
  let z : Axis τ k → 𝓞 K := fun
    | none => base (pad E k H 2)
    | some (e, i) => d e i
  have hzy (e) : aeval z (F.g e) = y e := by
    simp [F, make, poly, z]
    exact hd e
  refine ⟨F, Set.mem_range_self _, z, ?_, ⟨?_, ?_⟩⟩
  · obtain ⟨c, hc, hc'⟩ := A.exact
    exact ⟨c, hc, fun j => by
      simp only [val, ProbePlan.a, map_prod, map_pow, hzy]
      exact hc' j⟩
  · have hbound : exp (pad E k H 2 + fieldLoss K) ≤ exp (pad E k H 3) := by
      rw [exp_le_exp]
      apply le_trans _ (pad_step hH.le (i := 2) (by norm_num))
      exact add_le_add le_rfl (le_trans (le_mul_of_one_le_left
        (by linarith [fieldLoss_ge K]) hC) hslack)
    rintro (_|⟨e, i⟩) v
    · simpa [z] using (base_bound hh v).trans hbound
    · exact (hsmall e i v).trans hbound
  · intro v
    obtain ⟨D, hD, h⟩ := A.factors v
    refine ⟨D, hD, fun e => ?_⟩
    rw [hzy]
    refine (h e).trans ?_
    gcongr
    apply arch_mono
    exact hlen e

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Rational.CoefficientBound
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational
open MvPolynomial Real
open scoped NNReal

variable {σ R : Type*} [CommRing R] (v : RingSeminorm R)

lemma l1_shrink {r : ℝ≥0} (hr : (r : ℝ) ≤ 1) (p : MvPolynomial σ R) :
    l1 v (fun _ => r) p ≤ v (constantCoeff p) + l1 v 1 p * r := by
  classical
  let s := insert 0 p.support
  have hs : p.support ⊆ s := Finset.subset_insert ..
  rw [l1_apply_of_support_subset _ _ hs, l1_apply_of_support_subset _ _ hs]
  have hz : v (constantCoeff p) =
      ∑ d ∈ s, if d = 0 then v (coeff d p) else 0 := by
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_insert_self ..), constantCoeff_eq]
  rw [hz, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [radiusWeight_one, mul_one]
  by_cases hd : d = 0
  · rw [ite_eq_left hd, hd, radiusWeight_zero, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (apply_nonneg v _) r.coe_nonneg)
  · rw [ite_eq_right hd, zero_add, radiusWeight_const]
    exact mul_le_mul_of_nonneg_left
      (pow_le_of_le_one r.coe_nonneg hr (d.degree_eq_zero_iff.not.mpr hd)) (apply_nonneg v _)

variable {ι : Type*}

private lemma prod_bound (hv : v 1 ≤ 1)
    (a : ι → R) (b : ι → ℕ) (c : ι → ℝ) (ha : ∀ i, v (a i) ≤ exp (c i)) (s : Finset ι) :
    v (∏ i ∈ s, a i ^ b i) ≤ exp (∑ i ∈ s, b i * c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hv
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, exp_add, exp_nat_mul]
    refine (map_mul_le_mul v _ _).trans (mul_le_mul ?_ ih (apply_nonneg v _) (by positivity))
    by_cases hb : b i = 0
    · rwa [hb, pow_zero, pow_zero]
    · exact (map_pow_le_pow v _ hb).trans (pow_le_pow_left₀ (apply_nonneg v _) (ha i) _)

private lemma recover {r : ℝ≥0} (hr : (r : ℝ) ≤ 1)
    {p : MvPolynomial σ R} {a d : ℝ} (hr' : (r : ℝ) ≤ exp (-d))
    (hl : l1 v 1 p ≤ exp (a - 1)) (hc : v (constantCoeff p) ≤ exp (a - 1 - d)) :
    l1 v (fun _ => r) p ≤ exp (a - d) := by
  refine (l1_shrink v hr p).trans
    ((add_le_add hc (mul_le_mul hl hr' r.coe_nonneg (by positivity))).trans ?_)
  rw [← exp_add, ← sub_eq_add_neg, ← mul_two]
  refine (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1] : 2 ≤ exp 1)
    (exp_pos _).le).trans ?_
  rw [← exp_add, show a - 1 - d + 1 = a - d by ring]

theorem coeff_bound [Fintype ι] (hv : v 1 ≤ 1)
    (p : ι → MvPolynomial σ R) (b : ι → ℕ) (a d : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i)
    (hl : ∀ i, l1 v 1 (p i) ≤ exp (a i - 1))
    (hc : ∀ i, v (constantCoeff (p i)) ≤ exp (a i - 1 - d i))
    {q : MvPolynomial σ R} {A : ℝ} (hq : l1 v 1 q ≤ exp A)
    {k : σ →₀ ℕ} {J : ℕ} (hk : k.degree ≤ J) :
    v (coeff k ((∏ i, p i ^ b i) * q)) ≤
      exp ((∑ i, b i * a i) + A - ∑ i, ((b i - J : ℕ) : ℝ) * d i) := by

  let d' (i : ι) := if J ≤ b i then d i else 0
  have hd' (i : ι) : 0 ≤ d' i := by
    dsimp [d']
    split
    · exact hd i
    · rfl
  let D := ∑ i, d' i
  have hdD (i : ι) : d' i ≤ D :=
    Finset.single_le_sum (fun j _ => hd' j) (Finset.mem_univ i)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => hd' i
  let r : ℝ≥0 := ⟨exp (-D), (exp_pos _).le⟩
  have hr : (r : ℝ) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hD)
  let rad (_ : σ) := r
  have hq' : l1 v rad q ≤ exp A := by
    refine le_trans ?_ hq
    conv_rhs => rw [← mul_one (l1 v 1 q)]
    refine l1_le_of_radiusWeight_le v (fun e _ => ?_)
    rw [radiusWeight_const]
    exact pow_le_one₀ r.coe_nonneg hr
  have hp (i) : l1 v rad (p i) ≤ exp (a i - d' i) := by
    refine recover v hr (exp_le_exp.mpr (neg_le_neg (hdD i))) (hl i) ((hc i).trans ?_)
    refine exp_le_exp.mpr (sub_le_sub_left ?_ _)
    dsimp [d']
    split
    · rfl
    · exact hd i
  have hprod := prod_bound (l1 v rad) (by simpa using hv)
    p b (fun i => a i - d' i) hp Finset.univ

  apply le_of_mul_le_mul_right _ (exp_pos (k.degree * -D))
  rw [← exp_add]
  have hrk : exp (k.degree * -D) = radiusWeight rad k := by
    rw [radiusWeight_const, exp_nat_mul]
    rfl
  rw [hrk]
  refine (coeff_weight_le_l1 ..).trans
    ((map_mul_le_mul (l1 v rad) ..).trans
      ((mul_le_mul hprod hq' (apply_nonneg _ _) (exp_pos _).le).trans ?_))
  rw [← exp_add]
  have he :
      (∑ i, ((b i - J : ℕ) : ℝ) * d i) =
      (∑ i, b i * d' i) - J * D := by
    rw [show D = ∑ i, d' i from rfl, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← sub_mul]
    dsimp [d']
    split
    next h => rw [Nat.cast_sub h]
    next h =>
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero, zero_mul, mul_zero]
  apply exp_le_exp.mpr
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hD]

end OAI.NumberTheory.ABC.Rational
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Recovery
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open NumberField Real MvPolynomial OAI.NumberTheory.Transcendence.Arith Gauge OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ : Type}

lemma translate_bound {R : Type*} [CommRing R] (v : RingSeminorm R) (hv : v 1 = 1)
    {x : σ → R} {w : ℝ} (hw : 0 ≤ w) (hx : ∀ i, v (x i) ≤ exp w)
    (p : MvPolynomial σ R) {d : ℕ} (hd : p.totalDegree ≤ d) :
    l1 v 1 (translate x p) ≤ l1 v 1 p * exp (d * (w + 1)) := by
  let B : NNReal := ⟨exp (w + 1), (exp_pos _).le⟩
  have B_large : exp w + 1 ≤ B := by
    change _ ≤ exp _
    rw [exp_add]
    linear_combination exp w * add_one_le_exp 1 + one_le_exp hw
  have B_ge : 1 ≤ (B : ℝ) := by linarith [exp_pos w]
  rw [exp_nat_mul]
  refine (l1_bind₁_le (x := fun i => C (x i) + X i) (r := fun _ => B) ?_ p).trans
    ((l1_const_le _ (NNReal.coe_le_coe.mp B_ge) p).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ B_ge hd) (apply_nonneg _ _)))
  intro i
  refine (map_add_le_add (l1 v 1) _ _).trans ?_
  rw [l1_C, l1_X, hv, Pi.one_apply, NNReal.coe_one, one_mul]
  exact (add_le_add (hx i) le_rfl).trans B_large

variable {α β γ : Type} {idx : β → α → γ} {τ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k)

def toll : ℝ := 2 + ∑ e, ‖F.g e‖

structure Paid (H : ℝ) : Prop where
  emin : 4 ≤ E
  kmin : E ≤ k
  height : 0 ≤ H
  absorbs : F.toll ≤ slack E k H

def retained [Fintype α] (T J : ℕ) (b : β) (e : τ) : ℕ :=
  F.quota' T J b e - J

variable {K : Type} [Field K] [NumberField K]

namespace Recovery

private def lifted (x : σ → 𝓞 K) (e : τ) : MvPolynomial σ (𝓞 K) :=
  translate x (map (Int.castRingHom _) (F.g e))

omit [NumberField K] in
private lemma const_lifted (x : σ → 𝓞 K) (e : τ) :
    constantCoeff (lifted F x e) = aeval x (F.g e) := by
  rw [lifted, constantCoeff_translate, eval_map, aeval_def]
  rfl

private def normInf (v : InfinitePlace K) : RingSeminorm (𝓞 K) :=
  { toFun a := v (a : K)
    map_zero' := map_zero v, add_le' a b := (Place.inf v).abv.add_le (a : K) (b : K)
    neg' a := (Place.inf v).abv.map_neg (a : K)
    mul_le' a b := (map_mul v (a : K) (b : K)).le }

private lemma normInf_one (v : InfinitePlace K) : normInf v 1 = 1 := map_one v

private lemma cast_le (v : InfinitePlace K) (a : ℤ) :
    normInf v (Int.castRingHom _ a) ≤ SeminormedRing.toRingSeminorm ℤ a := by
  change v ((a : 𝓞 K) : K) ≤ ‖a‖
  simp

variable {F} {x : σ → 𝓞 K} {H : ℝ}
    (h : F.Paid H)

section
include h

private lemma headroom {i : ℝ} (hi : i ≤ 3) :
    pad E k H i + 1 ≤ pad E k H 4 := by
  have ht : 2 ≤ F.toll := le_add_of_nonneg_right (by positivity)
  have : 1 ≤ slack E k H := le_trans (by norm_num) (ht.trans h.absorbs)
  exact (add_le_add le_rfl this).trans (pad_step h.height (by linarith))

private lemma lifted_bound (v : InfinitePlace K)
    (hx : ∀ i, v (x i : K) ≤ exp (pad E k H 3)) (e : τ) :
    l1 (normInf v) 1 (lifted F x e) ≤ exp (F.len e * pad E k H 4 - 1) := by
  have hd : (map (Int.castRingHom (𝓞 K)) (F.g e)).totalDegree ≤ F.len e :=
    (Finset.sup_mono (support_map_subset ..)).trans (F.deg e)
  refine (translate_bound _ (normInf_one v) (pad_nonneg h.height (by norm_num))
    hx _ hd).trans ?_
  have hl :
      l1 (normInf v) 1 (map (Int.castRingHom _) (F.g e)) ≤ exp ‖F.g e‖ :=
    (l1_map_le _ (cast_le v) _).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp ‖F.g e‖))
  refine (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  have hstep := pad_step (E := E) (k := k) h.height (by norm_num : (3 : ℝ) + 1 ≤ 4)
  have he : 2 + ‖F.g e‖ ≤ slack E k H :=
    le_trans (add_le_add le_rfl (Finset.single_le_sum (fun i _ => norm_nonneg (F.g i))
      (Finset.mem_univ e))) h.absorbs
  have hm := le_mul_of_one_le_left (sub_nonneg.mpr (headroom h le_rfl))
    (Nat.one_le_cast.mpr (F.len_pos e))
  linear_combination hstep + he + hm

private lemma arch_monomial (v : InfinitePlace K)
    (hx : ∀ i, v (x i : K) ≤ exp (pad E k H 3)) {d} (n : Mon σ d) :
    l1 (normInf v) 1 (translate x (monomial n.val 1)) ≤ exp (d * pad E k H 4) := by
  refine (translate_bound _ (normInf_one v) (pad_nonneg h.height (by norm_num))
    hx _ ((totalDegree_monomial_le ..).trans n.le)).trans ?_
  rw [l1_monomial, normInf_one, radiusWeight_one, mul_one, one_mul]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (headroom h le_rfl) (Nat.cast_nonneg _))

private lemma arch_budget [Fintype α] [Nonempty α] (T J : ℕ) (b : β) :
    (∑ e, (F.quota' T J b e : ℝ) * (F.len e * pad E k H 4)) +
        F.L T J b * pad E k H 4 ≤ (T : ℝ) * ((1 + 6 / E) * H) := by
  simp_rw [← mul_assoc (F.quota' T J b _ : ℝ), ← Nat.cast_mul]
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← add_mul, ← Nat.cast_add]
  change ((F.degH T J b + F.L T J b : ℕ) : ℝ) * _ ≤ _
  rw [F.degH_add_L, Nat.cast_mul, Nat.cast_add_one, mul_comm _ (T : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (pad_max h.height h.emin h.kmin) (Nat.cast_nonneg _)

end

lemma finite_saving (v : FinPlace K) (y : τ → 𝓞 K)
    (D : τ → ℝ) (hy : ∀ e, v.abv (y e : K) ≤ exp (-D e)) (w : τ → ℕ)
    {a : 𝓞 K} (hdiv : (∏ e, y e ^ w e) ∣ a) :
    v.abv (a : K) ≤ exp (-∑ e, w e * D e) := by
  obtain ⟨b, rfl⟩ := hdiv
  push_cast
  rw [map_mul]
  refine (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one b)).trans ?_
  rw [map_prod, ← Finset.sum_neg_distrib, exp_sum]
  refine Finset.prod_le_prod₀ (fun e _ => v.abv.nonneg _) (fun e _ => ?_)
  rw [map_pow, ← mul_neg, exp_nat_mul]
  exact pow_le_pow_left₀ (v.abv.nonneg _) (hy e) _

variable [Fintype α] [Nonempty α] [DecidableEq β] [Fintype γ] {a : γ → K}

include h

lemma bound (hm : F.Matches a H x) (T J : ℕ) (v : Place K) :
    ∃ D, Splits E F.mult a v D ∧ ∀ b i m,
      v.abv (F.S T J x b i m).val ≤ exp (arch v (T * ((1 + 6 / E) * H)) -
        ∑ e, F.retained T J b e * D e) := by
  obtain ⟨D, hD, hf⟩ := hm.factors v
  refine ⟨D, hD, fun b i m => ?_⟩
  rcases i with ⟨b', n⟩
  rw [S_apply]
  rcases ne_or_eq b' b with hne | he
  · rw [ite_eq_right hne]
    simpa using (exp_pos _).le
  subst b'
  rw [ite_eq_left rfl, map_mul, ProbePlan.h, map_prod, map_prod]
  simp_rw [map_pow]
  cases v with
  | fin v =>
    rw [arch_eq_zero (Place.not_isInf_fin v), zero_sub]
    refine finite_saving v (fun e => constantCoeff (lifted F x e)) D ?_ _
      (OAI.NumberTheory.ABC.Residual.dvd_coeff_prod_pow_mul Finset.univ (lifted F x) _ _ _ m.le)
    intro e
    rw [const_lifted]
    specialize hf e
    rw [arch_eq_zero (Place.not_isInf_fin v), zero_sub] at hf
    exact hf
  | inf v =>
    rw [arch_eq (Place.isInf_inf v)]
    refine (OAI.NumberTheory.ABC.Rational.coeff_bound (normInf v) (normInf_one v).le (lifted F x) _
      (fun e => F.len e * pad E k H 4) _ hD.nonneg (lifted_bound h v (hm.small · v))
      ?_ (arch_monomial h v (hm.small · v) n) m.le).trans
        (exp_le_exp.mpr (sub_le_sub (arch_budget h T J b) le_rfl))
    intro e
    rw [const_lifted]
    refine (hf e).trans (exp_le_exp.mpr (sub_le_sub ?_ le_rfl))
    rw [arch_eq (Place.isInf_inf v), le_sub_iff_add_le]
    calc
      _ ≤ (F.len e : ℝ) * (pad E k H 2 + 1) := by
        rw [mul_add, mul_one]
        exact add_le_add le_rfl (Nat.one_le_cast.mpr (F.len_pos e))
      _ ≤ _ := mul_le_mul_of_nonneg_left (headroom h (by norm_num)) (Nat.cast_nonneg _)

end Recovery
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.GlobalSavings
section
section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open Fintype (card)
open NumberField Real OAI.NumberTheory.Transcendence.Arith Gauge

variable {α β γ : Type} {idx : β → α → γ} {τ σ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k) [Fintype α]

lemma retained_lower {T J : ℕ} (hJ : (1 : ℝ) + 3 * J ≤ (T : ℝ) / E)
    (b : β) (e : τ) :
    T * ((1 / (card α : ℝ) - 2 / E) * F.mass b e - 1 / card α) ≤
      F.retained T J b e := by
  rcases (F.mass b e).eq_zero_or_pos with hz | hp
  · rw [hz, Nat.cast_zero, mul_zero]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (by positivity))) (by positivity)
  have hJ' := hJ.trans (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr hp))
  have hr : (F.quota T b e : ℝ) ≤ F.retained T J b e + 3 * J := by
    exact_mod_cast show F.quota T b e ≤ F.retained T J b e + 3 * J from by
      rw [retained, quota']; omega
  have hq : (T : ℝ) * (((F.mass b e : ℝ) - 1) / card α - F.mass b e / E) ≤
      F.quota T b e + (1 : ℝ) :=
    (Nat.lt_floor_add_one _).le
  linear_combination hJ' + hr + hq

variable [Fintype γ] {K : Type} [Field K] [NumberField K] {a : γ → K}

lemma split_mass (b : β) {v : Place K} {D}
    (hD : Splits E F.mult a v D) :
    ∑ e, F.mass b e * D e = ∑ i, lam a v (idx b i) := by
  simp only [mass, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [hD.split]

lemma recovery_lower {T J : ℕ} (hJ : (1 : ℝ) + 3 * J ≤ (T : ℝ) / E)
    (b : β) {v : Place K} {D} (hD : Splits E F.mult a v D) :
    T * ((1 / (card α : ℝ) - 2 / E) * (∑ i, lam a v (idx b i)) -
      (1 / (card α : ℝ)) * (localRad a v + (1 / (E : ℝ)) * ∑ j, lam a v j)) ≤
      ∑ e, F.retained T J b e * D e := by
  rw [one_div (E : ℝ), ← div_eq_inv_mul, ← F.split_mass b hD]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hD.budget (by positivity)))
    (by positivity)) ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← mul_assoc _ (F.mass b e : ℝ), ← sub_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (F.retained_lower hJ b e) (hD.nonneg e)

private lemma net {n q e H R X : ℝ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (he : 0 < e) (hH : 0 ≤ H)
    (win : (n + 100 * n ^ 2 * q / e) * H + R ≤ X)
    (crude : X ≤ n * q * H) :
    (1 + 6 / e) * H -
      ((1 / n - 2 / e) * X - (1 / n) * (R + (1 / e) * (q * H))) ≤
    -(1 / e) * H := by
  have hn' : 0 < n := by linarith
  have h1 : n ≤ n ^ 2 * q :=
    (le_self_pow₀ hn two_ne_zero).trans (le_mul_of_one_le_right (by positivity) hq)
  have h2 : q ≤ n ^ 2 * q :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn)
  have h : 7 * n + q ≤ 98 * n ^ 2 * q := by linarith
  field_simp at win ⊢
  linear_combination win + 2 * n * crude + H * h

variable [Nonempty α] [Nonempty γ] [DecidableEq β] {F}
    {z : σ → 𝓞 K}

lemma saving {T J : ℕ} (hp : F.Paid (projectiveHeight a))
    (ha : ∀ j, a j ≠ 0) (hw : Win idx E a)
    (hm : F.Matches a (projectiveHeight a) z)
    (hJ : (1 : ℝ) + 3 * J ≤ (T : ℝ) / E) :
    F.HasSavings T J (projectiveHeight a) z := by
  have hE : (4 : ℝ) ≤ E := by exact_mod_cast hp.emin
  constructor
  · intro b v i m
    obtain ⟨D, hD, h⟩ := Recovery.bound hp hm T J v
    have h0 : 0 ≤ ∑ e, F.retained T J b e * D e :=
      Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) (hD.nonneg e)
    refine (h b i m).trans (exp_le_exp.mpr ((sub_le_self _ h0).trans (arch_mono _ ?_)))
    rw [mul_left_comm 3]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hp.height) (by positivity)
    rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
    linarith
  · obtain ⟨sel, hw⟩ := hw
    have hr : HasMean (localRad a) (radical a) :=
      ⟨localRad_fin ha, (radical_eq_mean a).symm⟩
    have hx := (light_sum_lam a (fun v => idx (sel v))).hasMean
    have hmean :=
      (hasMean_arch (T * ((1 + 6 / (E : ℝ)) * projectiveHeight a))).sub
        (((hx.const_mul (1 / (card α : ℝ) - 2 / E)).sub
          ((hr.add ((hasMean_sum_lam a).const_mul (1 / E))).const_mul (1 / card α))).const_mul T)
    refine ⟨_, hmean.light, hmean.eq.trans_le ?_, fun v => ⟨sel v, fun i m => ?_⟩⟩
    · rw [← mul_sub, mul_left_comm (-_)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact net (Nat.one_le_cast.mpr Fintype.card_pos)
        (Nat.one_le_cast.mpr Fintype.card_pos) (by linarith) hp.height hw.le
        (mean_sum_lam_le ha (fun v => idx (sel v)))
    · obtain ⟨D, hD, h⟩ := Recovery.bound hp hm T J v
      exact (h _ i m).trans (exp_le_exp.mpr
        (sub_le_sub le_rfl (F.recovery_lower hJ _ hD)))

open Filter in
lemma eventually_cheap (hp : F.Paid (projectiveHeight a))
    (ha : ∀ j, a j ≠ 0) (hw : Win idx E a)
    (hm : F.Matches a (projectiveHeight a) z)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / (10 * E : ℝ)) :
    ∀ᶠ T : ℕ in atTop, F.HasSavings T ⌊ρ * T⌋₊ (projectiveHeight a) z := by
  filter_upwards [eventually_ge_atTop (2 * E)] with T hT
  apply saving hp ha hw hm
  have hE : 0 < (E : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) hp.emin
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right hρ' (by positivity)))
    (by positivity))) ?_
  have : (2 : ℝ) * E ≤ T := by exact_mod_cast hT
  field_simp
  linarith

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.SavingsBound
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open Fintype (card)
open Filter
open OAI.NumberTheory.Transcendence.Arith Gauge
open Encode

theorem savingsBound : SavingsBound := by
  intro α β γ _ _ _ _ _ idx E ρ hE hρ hρ'
  classical
  have hn : 0 < card α := Fintype.card_pos
  have hE' : 0 < E := by omega
  let τ := Factors γ E
  filter_upwards [eventually_ge_atTop E, eventually_ge_atTop ((E + 1) * (card τ * E))]
    with k hk hroom
  have hk' := hE'.trans_le hk
  let plans := Set.range (make (k := k) idx (powers_le hE'))
  have hfin : plans.Finite := Set.finite_range _
  obtain ⟨C, hC⟩ := ((hfin.image toll).insert
    ((E : ℝ) * card (Pattern γ E) + 1)).bddAbove
  have hC' : (E : ℝ) * card (Pattern γ E) + 1 ≤ C := hC (Set.mem_insert ..)
  have hC1 : 1 ≤ C := (le_add_of_nonneg_left (by positivity)).trans hC'
  refine ⟨τ, Axis τ k, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    plans, hfin, (E : ℝ) * k * C, ?_⟩
  intro K _ _ a hhigh ha hw
  have hΔ : 1 ≤ fieldLoss K := by linarith [fieldLoss_ge K]
  have hslack : C * fieldLoss K ≤ slack E k (projectiveHeight a) :=
    le_slack hE' hk' (by rwa [← mul_assoc])
  have hH : 0 < projectiveHeight a := lt_of_lt_of_le (by positivity) hhigh
  obtain ⟨A⟩ := Encode.factor ha hE' hC'
  obtain ⟨F, hF, z, hz, hm⟩ := digits idx A (powers_le hE') (powers_pos hE')
    hE' hk' hroom hH rfl hC1 hslack
  have htoll : F.toll ≤ C := hC (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hF))
  have hp : F.Paid (projectiveHeight a) :=
    ⟨by omega, hk, hH.le,
      htoll.trans ((le_mul_of_one_le_right (by positivity) hΔ).trans hslack)⟩
  refine ⟨F, hF, z, hz, ?_, eventually_cheap hp ha hw hm hρ hρ'⟩
  exact fun i v => (hm.small i v).trans (Real.exp_le_exp.mpr (pad_small hH.le (by omega)))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ConstantJet
section
section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial NumberField
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

def Encoded (s r : ℕ) {L : Type} [Field L] [NumberField L] (y : 𝓞 L)
    (J cost : ℝ) : Prop :=
  ∃ D ≥ s, ∃ H : ℝ, 1 + D ≤ H ∧ D * H ≤ cost ∧
    ∃ f : MvPolynomial (Fin r) ℤ, f.totalDegree ≤ D ∧ ‖f‖ ≤ Real.exp (J + cost) ∧
      ∃ a : Fin r → L,
        (∀ i, ∃ b c : 𝓞 L, c ≠ 0 ∧ a i * (c : L) = b ∧
          ∀ v : InfinitePlace L, v (b : L) ≤ Real.exp H ∧ v (c : L) ≤ Real.exp H) ∧
        ∀ α : Fin r →₀ ℕ, α.degree < s →
          eval₂Hom (Int.castRingHom L) a (hasse α f) = if α = 0 then (y : L) else 0

def ConstantJetBound : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ u : ℝ, 0 < u →
    ∃ r : ℕ, 0 < r ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ (L : Type) [Field L] [NumberField L] (y : 𝓞 L) (J : ℝ), 0 ≤ J →
        (∀ v : InfinitePlace L, v (y : L) ≤ Real.exp J) →
        Encoded s r y J (C * cost u L)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.PolyAction.Span
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial

variable {K : Type*} [Field K]

lemma span_evalVec_of_test {σ : Type*} [Finite σ] (s : Set (σ → K)) (d : ℕ)
    (h : ∀ p : MvPolynomial σ K, p.totalDegree ≤ d → (∀ x ∈ s, eval x p = 0) → p = 0) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  classical
  by_contra hn
  obtain ⟨f, hf, hmf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  obtain ⟨v, rfl⟩ := (dotProductEquiv K (Mon σ d)).surjective f
  have hp := h (fromCoeffs v) (totalDegree_fromCoeffs v) (by
    intro x hx
    rw [eval_fromCoeffs, ← Submodule.mem_bot K, ← hmf]
    exact ⟨evalVec d x, Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩)
  have hv : v = 0 := by
    rw [← coeffVec_fromCoeffs v, hp, map_zero]
  exact hf (by rw [hv, map_zero])

variable {σ : Type*} [Finite σ] {d : ℕ}

lemma span_evalVec_grid (s : Set (σ → K)) (grid : σ → Finset K)
    (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : ∀ i, degreeOf i p + d < (grid i).card)
    (hs : ∀ x, (∀ i, x i ∈ grid i) → eval x p ≠ 0 → x ∈ s) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  apply span_evalVec_of_test
  intro q hq hv
  have h : p * q = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ grid
    · intro i
      apply lt_of_le_of_lt _ (hd i)
      exact (degreeOf_mul_le _ _ _).trans
        (Nat.add_le_add_left ((degreeOf_le_totalDegree q i).trans hq) _)
    · intro x hx
      rw [map_mul]
      by_cases hz : eval x p = 0
      · rw [hz, zero_mul]
      rw [hv x (hs x hx hz), mul_zero]
  exact (mul_eq_zero.mp h).resolve_left hp

lemma span_evalVec_open (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : Infinite K ∨ p.totalDegree + d < Nat.card K) :
    Submodule.span K (evalVec d '' {x : σ → K | eval x p ≠ 0}) = ⊤ := by
  have hgrid : ∃ grid : Finset K, p.totalDegree + d < grid.card := by
    rcases finite_or_infinite K with h | h
    · let _ := Fintype.ofFinite K
      exact ⟨Finset.univ, by
        simpa only [Finset.card_univ, Nat.card_eq_fintype_card]
          using hd.resolve_left (not_infinite_iff_finite.mpr h)⟩
    · obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq K (p.totalDegree + d + 1)
      exact ⟨s, by rw [hs]; exact Nat.lt_succ_self _⟩
  obtain ⟨grid, hgrid⟩ := hgrid
  exact span_evalVec_grid _ (fun _ => grid) p hp
    (fun i => lt_of_le_of_lt (Nat.add_le_add_right (degreeOf_le_totalDegree p i) _) hgrid)
    (fun _ _ hx => hx)

lemma span_evalVec [Infinite K] (d : ℕ) :
    Submodule.span K (Set.range (fun x : σ → K => evalVec d x)) = ⊤ := by
  simpa using span_evalVec_open (d := d) (1 : MvPolynomial σ K) one_ne_zero
    (Or.inl inferInstance)

lemma exists_basis_evalVec {s : Set (σ → K)}
    (hs : Submodule.span K (evalVec d '' s) = ⊤) :
    ∃ x : Mon σ d → σ → K, (∀ i, x i ∈ s) ∧
      ∃ b : Module.Basis (Mon σ d) K (Mon σ d → K), ∀ i, b i = evalVec d (x i) := by
  classical
  let b := Module.Basis.ofSpan hs.ge
  let b' := b.reindex (b.indexEquiv (Pi.basisFun K (Mon σ d)))
  have h : ∀ i, ∃ x ∈ s, evalVec d x = b' i := by
    intro i
    have hr : Set.range b' ⊆ evalVec d '' s := by
      unfold b'
      rw [Module.Basis.range_reindex]
      exact Module.Basis.ofSpan_subset hs.ge
    exact hr ⟨i, rfl⟩
  choose x hx he using h
  exact ⟨x, hx, b', fun i => (he i).symm⟩

private lemma choose_sample {ι α : Type*} [Nonempty α] [Fintype ι]
    (v : α → ι → K) :
    ∃ t : ι → α, Submodule.span K (Set.range v) ≤ Submodule.span K (Set.range (v ∘ t)) := by
  obtain ⟨f, hf, hs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  choose t ht using hf
  have hsiz : Fintype.card (Fin (Module.finrank K (Submodule.span K (Set.range v)))) ≤
      Fintype.card ι := by
    rw [Fintype.card_fin, ← Module.finrank_fintype_fun_eq_card K]
    exact Submodule.finrank_le _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hsiz
  refine ⟨Function.extend e t (fun _ => Classical.ofNonempty), ?_⟩
  apply hs.ge.trans
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨e i, by rw [Function.comp_apply, e.injective.extend_apply, ht]⟩

lemma exists_eval_sample {α : Type*} [Nonempty α] (x : α → σ → K) (d : ℕ) :
    ∃ t : Mon σ d → α, ∀ p : MvPolynomial σ K, p.totalDegree ≤ d →
      (∀ i, eval (x (t i)) p = 0) → (∀ a, eval (x a) p = 0) := by
  obtain ⟨t, ht⟩ := choose_sample (fun a => evalVec d (x a))
  use t
  intro p hp hv a
  let f := dotProductBilin K K (coeffVec d p)
  rw [← coeffVec_dotProduct _ hp]
  change evalVec d (x a) ∈ LinearMap.ker f
  refine ((ht.trans (Submodule.span_le.mpr ?_)) (Submodule.subset_span ⟨a, rfl⟩))
  rintro _ ⟨i, rfl⟩
  change coeffVec d p ⬝ᵥ evalVec d (x (t i)) = 0
  rw [coeffVec_dotProduct _ hp, hv]

lemma mem_of_sum_evalVec_mem [Infinite K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (S : Submodule K V) (c : Mon σ d → V)
    (h : ∀ x : σ → K, (∑ m, evalVec d x m • c m) ∈ S)
    (m : Mon σ d) : c m ∈ S := by
  classical
  have H (u : Mon σ d → K) : (∑ i, u i • c i) ∈ S := by
    have hu : u ∈ Submodule.span K (Set.range (evalVec d)) := by
      rw [span_evalVec]
      exact Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x, rfl⟩ := hu
      exact h x
    | zero => simp
    | add x y _ _ hx hy =>
      simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib] using S.add_mem hx hy
    | smul a u _ hu =>
      simpa only [Pi.smul_apply, smul_assoc, Finset.smul_sum] using S.smul_mem a hu
  simpa [Pi.single_apply] using H (Pi.single m 1)

lemma coeff_mem_of_eval_mem [Infinite K]
    {R : Type*} [CommRing R] [Algebra K R]
    (S : Submodule K R) (p : MvPolynomial σ R)
    (h : ∀ x : σ → K, eval (fun i => algebraMap K R (x i)) p ∈ S)
    (m : σ →₀ ℕ) : coeff m p ∈ S := by
  let d := max m.degree p.totalDegree
  refine mem_of_sum_evalVec_mem S (coeffVec d p) ?_ ⟨m, le_max_left ..⟩
  intro x
  specialize h x
  rw [← coeffVec_dotProduct (d := d) _ (le_max_right ..), dotProduct_comm] at h
  simp only [Algebra.smul_def, map_evalVec]
  exact h

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

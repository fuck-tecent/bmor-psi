import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Ring

/-
Original statement: OpenAI/NavierStokesAndEuler, NavierStokes/ExponentialMomentMatrix.lean,
f9e8bc5b38b6e212696e8a30e3e91517af887bbd, expBumpMomentMatrix_det_ne_zero.
Copyright (c) OpenAI. Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Changes: independent direct proof using pointwise signs and Rolle induction on
an exponential sum. No auxiliary measures or prior moment matrix theorems.
-/
namespace BumpMoment16
open MeasureTheory

theorem root_count {n : ℕ} (a c r : Fin n → ℝ)
    (ha : Function.Injective a) (hr : StrictMono r)
    (hz : ∀ j, ∑ i, c i * Real.exp (a i * r j) = 0) : ∀ i, c i = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    let b : Fin n → ℝ := fun i => a i.succ - a 0
    let d : Fin n → ℝ := fun i => c i.succ * b i
    let H : ℝ → ℝ := fun t => c 0 + ∑ i, c i.succ * Real.exp (b i * t)
    let J : ℝ → ℝ := fun t => ∑ i, d i * Real.exp (b i * t)
    have hH (j : Fin (n+1)) : H (r j) = 0 := by
      have h := congrArg (fun z : ℝ => z / Real.exp (a 0 * r j)) (hz j)
      rw [Fin.sum_univ_succ, add_div, mul_div_cancel_right₀ _ (Real.exp_ne_zero _),
        Finset.sum_div, zero_div] at h
      unfold H b
      simp_rw [sub_mul, Real.exp_sub, ← mul_div_assoc]
      exact h
    have hder (t : ℝ) : HasDerivAt H (J t) t := by
      unfold H J
      apply HasDerivAt.const_add
      apply HasDerivAt.fun_sum
      intro i _
      convert (((hasDerivAt_id' t).const_mul (b i)).exp.const_mul (c i.succ)) using 1
      unfold d
      ring
    have hR (j : Fin n) : ∃ t ∈ Set.Ioo (r j.castSucc) (r j.succ), J t = 0 :=
      exists_hasDerivAt_eq_zero (hr Fin.castSucc_lt_succ)
        (continuousOn_of_forall_continuousAt (fun t _ => (hder t).continuousAt))
        ((hH _).trans (hH _).symm) (fun t _ => hder t)
    choose s hs hs0 using hR
    have hsm : StrictMono s := by
      intro i j hij
      exact (hs i).2.trans_le ((hr.monotone (show i.succ ≤ j.castSucc from hij)).trans (hs j).1.le)
    have hbi : Function.Injective b := by
      intro i j he
      exact Fin.succ_injective n (ha (sub_left_inj.mp he))
    have hdz := ih b d s hbi hsm hs0
    have htail (i : Fin n) : c i.succ = 0 := by
      have hb : b i ≠ 0 := sub_ne_zero.mpr (ha.ne (Fin.succ_ne_zero i))
      exact (mul_eq_zero.mp (hdz i)).resolve_right hb
    intro i
    refine Fin.cases ?_ htail i
    simpa only [H,htail,zero_mul,Finset.sum_const_zero,add_zero] using hH 0

theorem force_root (l u : ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hn : ∀ t, 0 ≤ g t)
    (hne : ∃ t, g t ≠ 0) (hs : Function.support g ⊆ Set.Icc l u)
    (hz : ∫ t, f t * g t = 0) : ∃ x ∈ Set.Icc l u, f x = 0 := by
  obtain ⟨t,ht⟩ := hne
  have ht' : t ∈ Set.Icc l u := hs ht
  by_contra h
  have ht0 : f t ≠ 0 := fun he => h ⟨t,ht',he⟩
  let q := fun x => f t * (f x * g x)
  have hq : 0 ≤ q := by
    intro x
    change 0 ≤ f t * (f x * g x)
    by_cases hx : g x = 0
    · simp [hx]
    have hx' : x ∈ Set.Icc l u := hs hx
    rw [← mul_assoc]
    apply mul_nonneg _ (hn x)
    by_contra! hneg
    rcases mul_neg_iff.mp hneg with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact h (isPreconnected_Icc.intermediate_value hx' ht' hf.continuousOn ⟨h2.le,h1.le⟩)
    · exact h (isPreconnected_Icc.intermediate_value ht' hx' hf.continuousOn ⟨h1.le,h2.le⟩)
  have hc : HasCompactSupport q := by
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    exact fun x hx => hs (show g x ≠ 0 from fun he => hx (by simp [q,he]))
  have pos : 0 < ∫ x, q x := (continuous_const.mul (hf.mul hg)).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hc hq (mul_ne_zero ht0 (mul_ne_zero ht0 ht))
  rw [show (∫ x, q x) = f t * ∫ x, f x * g x by exact integral_const_mul _ _, hz, mul_zero] at pos
  exact (lt_irrefl _) pos

end BumpMoment16

open MeasureTheory in
theorem Conjectures.Millennium.ExponentialBumpInvertibility : (by
  classical
  exact
    ∀ n : ℕ, ∀ a l u : Fin n → ℝ, ∀ β : Fin n → ℝ → ℝ,
      Function.Injective a → (∀ i j, i < j → u i < l j) →
      (∀ j, Continuous (β j)) → (∀ j t, 0 ≤ β j t) →
      (∀ j, ∃ t, β j t ≠ 0) → (∀ j, Function.support (β j) ⊆ Set.Icc (l j) (u j)) →
      Matrix.det (fun i j : Fin n => ∫ t : ℝ, Real.exp (a i*t) * β j t) ≠ 0) := by
  intro n a l u β ha hord hb hn hne hs hdet
  obtain ⟨c,hc,h0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  let F : ℝ → ℝ := fun t => ∑ i, c i * Real.exp (a i * t)
  have hF : Continuous F := continuous_finsetSum _ (fun i _ => continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id')))
  have hroot (j : Fin n) : ∃ t ∈ Set.Icc (l j) (u j), F t = 0 := by
    apply BumpMoment16.force_root _ _ _ (β j) hF (hb j) (hn j) (hne j) (hs j)
    have hInt (i : Fin n) : Integrable (fun t => c i * Real.exp (a i * t) * β j t) := by
      apply Continuous.integrable_of_hasCompactSupport
      · exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id'))).mul (hb j)
      · apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        exact fun x hx => hs j (show β j x ≠ 0 from fun he => hx (by simp [he]))
    unfold F
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => hInt i)]
    simp_rw [mul_assoc, integral_const_mul]
    exact congrFun h0 j
  choose r hr hr0 using hroot
  have hrm : StrictMono r := fun i j hij => (hr i).2.trans_lt ((hord _ _ hij).trans_le (hr j).1)
  exact hc (funext (BumpMoment16.root_count a c r ha hrm hr0))

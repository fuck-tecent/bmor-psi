import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.FiniteSingularProductLower
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.KcDeviationAdditiveStructure.P0
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B1
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B2
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B4
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B3d
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B5
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B6

namespace KCDevAdd

open Complex Real Finset MeasureTheory Set Filter
open scoped BigOperators Topology Interval Classical

private lemma b7_continuous_sum {α : Type*} [TopologicalSpace α] {β : Type*} [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {ι : Type*} (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma b7_integrable_finset_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self _ _)).fun_add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma b7_integral_finset_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self _ _)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      b7_integrable_finset_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1, integral_add hfa hfs, Finset.sum_insert ha,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma b7_intervalIntegral_eq_haar (a : ℝ) (f : AddCircle (1 : ℝ) → ℝ) :
    (∫ t in a..(a + 1), f (t : AddCircle (1 : ℝ))) =
      ∫ x : AddCircle (1 : ℝ), f x ∂AddCircle.haarAddCircle := by
  have h := fourierCoeff_eq_intervalIntegral (T := (1 : ℝ)) (fun x => (f x : ℂ)) 0 a
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, div_one] at h
  rw [integral_complex_ofReal, intervalIntegral.integral_ofReal] at h
  exact_mod_cast h.symm

private lemma b7_intervalIntegrable_sum {ι : Type*} {a b : ℝ} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact intervalIntegrable_const
  | @insert i t hi ih =>
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i t)
    have h2 : IntervalIntegrable (fun x => ∑ j ∈ t, f j x) volume a b :=
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun x => ∑ j ∈ insert i t, f j x) = fun x => f i x + ∑ j ∈ t, f j x := by
      funext x; exact Finset.sum_insert hi
    rw [heq]; exact h1.add h2

private lemma b7_intervalIntegral_finset_sum {ι : Type*} {a b : ℝ} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i t)
    have h2 : IntervalIntegrable (fun x => ∑ j ∈ t, f j x) volume a b :=
      b7_intervalIntegrable_sum t f fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun x => ∑ j ∈ insert i t, f j x) = fun x => f i x + ∑ j ∈ t, f j x := by
      funext x; exact Finset.sum_insert hi
    rw [heq, intervalIntegral.integral_add h1 h2, Finset.sum_insert hi,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma b7_cauchy_schwarz_addCircle {u v : AddCircle (1 : ℝ) → ℝ}
    (_hu_nn : ∀ x, 0 ≤ u x) (_hv_nn : ∀ x, 0 ≤ v x)
    (hu2 : Integrable (fun x => (u x) ^ 2) AddCircle.haarAddCircle)
    (hv2 : Integrable (fun x => (v x) ^ 2) AddCircle.haarAddCircle)
    (huv : Integrable (fun x => u x * v x) AddCircle.haarAddCircle) :
    (∫ x, u x * v x ∂AddCircle.haarAddCircle) ^ 2 ≤
      (∫ x, (u x) ^ 2 ∂AddCircle.haarAddCircle) * (∫ x, (v x) ^ 2 ∂AddCircle.haarAddCircle) := by
  let A : ℝ := ∫ x, (u x) ^ 2 ∂AddCircle.haarAddCircle
  let B : ℝ := ∫ x, u x * v x ∂AddCircle.haarAddCircle
  let C : ℝ := ∫ x, (v x) ^ 2 ∂AddCircle.haarAddCircle
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg (u x)
  have hC : 0 ≤ C := integral_nonneg fun x => sq_nonneg (v x)
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have hpt : ∀ x, 0 ≤ (t * u x + v x) ^ 2 := fun x => sq_nonneg _
    have hexp : (fun x => (t * u x + v x) ^ 2) =
        fun x => (t ^ 2) * (u x) ^ 2 + (2 * t) * (u x * v x) + (v x) ^ 2 := by
      funext x; ring
    have hnn : 0 ≤ ∫ x, ((t ^ 2) * (u x) ^ 2 + (2 * t) * (u x * v x) + (v x) ^ 2)
        ∂AddCircle.haarAddCircle := by
      rw [← hexp]; exact integral_nonneg hpt
    rw [integral_add ((hu2.const_mul (t ^ 2)).fun_add (huv.const_mul (2 * t))) hv2,
      integral_add (hu2.const_mul (t ^ 2)) (huv.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    dsimp [A, B, C]; linarith
  by_cases hA0 : A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * B * t + C := fun t => by have := hquad t; rw [hA0, zero_mul, zero_add] at this; exact this
    have hB0 : B = 0 := by
      by_contra hB
      rcases lt_or_gt_of_ne hB with hlt | hgt
      · have := hlin ((C + 1) / (-(2 * B)))
        have heq : 2 * B * ((C + 1) / (-(2 * B))) = -(C + 1) := by field_simp [show -(2 * B) ≠ 0 by linarith]
        rw [heq] at this; linarith
      · have := hlin (-(C + 1) / (2 * B))
        have heq : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by field_simp [show 2 * B ≠ 0 by linarith]
        rw [heq] at this; linarith
    change B ^ 2 ≤ A * C
    rw [hB0, hA0]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have h := hquad (-B / A)
    have heq : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [heq, div_nonneg_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

private lemma b7_cauchy_schwarz_interval {a b : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ}
    (hu_cont : Continuous u) (hv_cont : Continuous v) :
    (∫ x in a..b, u x * v x) ^ 2 ≤ (∫ x in a..b, (u x) ^ 2) * (∫ x in a..b, (v x) ^ 2) := by
  let A : ℝ := ∫ x in a..b, (u x) ^ 2
  let B : ℝ := ∫ x in a..b, u x * v x
  let C : ℝ := ∫ x in a..b, (v x) ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg (u x)
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have hnn : 0 ≤ ∫ x in a..b, (t * u x + v x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
    have hexp : (fun x => (t * u x + v x) ^ 2) =
        fun x => (t ^ 2) * (u x) ^ 2 + (2 * t) * (u x * v x) + (v x) ^ 2 := by
      funext x; ring
    have h1 : IntervalIntegrable (fun x => (t ^ 2) * (u x) ^ 2) volume a b :=
      ((hu_cont.pow 2).const_mul (t ^ 2)).intervalIntegrable a b
    have h2 : IntervalIntegrable (fun x => (2 * t) * (u x * v x)) volume a b :=
      ((hu_cont.mul hv_cont).const_mul (2 * t)).intervalIntegrable a b
    have h3 : IntervalIntegrable (fun x => (v x) ^ 2) volume a b :=
      (hv_cont.pow 2).intervalIntegrable a b
    rw [hexp, intervalIntegral.integral_add (h1.add h2) h3,
      intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    dsimp [A, B, C]; linarith
  by_cases hA0 : A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * B * t + C := fun t => by have := hquad t; rw [hA0, zero_mul, zero_add] at this; exact this
    have hB0 : B = 0 := by
      by_contra hB
      rcases lt_or_gt_of_ne hB with hlt | hgt
      · have := hlin ((C + 1) / (-(2 * B)))
        have heq : 2 * B * ((C + 1) / (-(2 * B))) = -(C + 1) := by field_simp [show -(2 * B) ≠ 0 by linarith]
        rw [heq] at this; linarith
      · have := hlin (-(C + 1) / (2 * B))
        have heq : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by field_simp [show 2 * B ≠ 0 by linarith]
        rw [heq] at this; linarith
    change B ^ 2 ≤ A * C
    rw [hB0, hA0]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have h := hquad (-B / A)
    have heq : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [heq, div_nonneg_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

private lemma b7_parseval_on_period (k : ℕ) (hk : 1 ≤ k) (S : Finset ℕ) (c : ℕ → ℂ) :
    (∫ x : ℝ in (0 : ℝ)..(1 / (k : ℝ)),
      ‖∑ i ∈ S, c i * Complex.exp (-2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ) * (x : ℂ))‖ ^ 2) =
      (1 / (k : ℝ)) * ∑ i ∈ S, ‖c i‖ ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  let e (i : ℕ) (x : ℝ) : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ) * (x : ℂ))
  have he_cont : ∀ i : ℕ, Continuous (e i) := fun i =>
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have horth : ∀ i j : ℕ,
      (∫ x : ℝ in (0 : ℝ)..(1 / (k : ℝ)), e i x * starRingEnd ℂ (e j x)) =
        if i = j then ((1 / (k : ℝ) : ℝ) : ℂ) else 0 := by
    intro i j
    have hconj : ∀ x : ℝ, starRingEnd ℂ (e j x) =
        Complex.exp (2 * (Real.pi : ℂ) * I * ((j * k : ℕ) : ℂ) * (x : ℂ)) := by
      intro x
      dsimp [e]
      rw [← Complex.exp_conj]
      simp only [map_mul, map_neg, map_ofNat, map_natCast, Complex.conj_I, Complex.conj_ofReal]
      congr 1; ring
    have hprod : ∀ x : ℝ, e i x * starRingEnd ℂ (e j x) =
        Complex.exp (2 * (Real.pi : ℂ) * I * (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) * (k : ℂ) * (x : ℂ)) := by
      intro x
      rw [hconj, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hprod]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    · rw [ite_eq_right hij]
      let ω : ℂ := 2 * (Real.pi : ℂ) * I * (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) * (k : ℂ)
      have hω_ne : ω ≠ 0 := by
        dsimp [ω]
        have hji : (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) ≠ 0 := by
          exact_mod_cast (show (j : ℤ) - (i : ℤ) ≠ 0 by omega)
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) hji) hkC
      have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (ω * (t : ℂ)) / ω)
          (Complex.exp (ω * (x : ℂ))) x := by
        intro x
        have h1 : HasDerivAt (fun t : ℝ => ω * (t : ℂ)) ω x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul ω
        have h2 := (h1.cexp).div_const ω
        convert h2 using 1
        field_simp [hω_ne]
      have hcont : Continuous (fun x : ℝ => Complex.exp (ω * (x : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1 / (k : ℝ))
        (fun x _ => hderiv x) (hcont.intervalIntegrable (0 : ℝ) (1 / (k : ℝ)))
      have hend : Complex.exp (ω * ((1 / (k : ℝ) : ℝ) : ℂ)) = 1 := by
        have harg : ω * ((1 / (k : ℝ) : ℝ) : ℂ) = (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
          dsimp [ω]; push_cast; field_simp [hkC]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      change (∫ x : ℝ in (0 : ℝ)..(1 / (k : ℝ)), Complex.exp (ω * (x : ℂ))) = 0
      rw [heval, hend, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
  have hnorm_sq : ∀ x : ℝ,
      ((‖∑ i ∈ S, c i * e i x‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ S, ∑ j ∈ S, (c i * starRingEnd ℂ (c j)) * (e i x * starRingEnd ℂ (e j x)) := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul]; ring
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hnorm_fn : (fun x : ℝ => ((‖∑ i ∈ S, c i * e i x‖ ^ 2 : ℝ) : ℂ)) =
      fun x => ∑ i ∈ S, ∑ j ∈ S, (c i * starRingEnd ℂ (c j)) * (e i x * starRingEnd ℂ (e j x)) :=
    funext hnorm_sq
  rw [show (fun x : ℝ => ((‖∑ i ∈ S, c i * Complex.exp (-2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ) * (x : ℂ))‖ ^ 2 : ℝ) : ℂ)) =
      fun x => ∑ i ∈ S, ∑ j ∈ S, (c i * starRingEnd ℂ (c j)) * (e i x * starRingEnd ℂ (e j x)) from hnorm_fn]
  rw [b7_intervalIntegral_finset_sum]
  · have hinner : ∀ i ∈ S,
        (∫ x in (0 : ℝ)..(1 / (k : ℝ)),
          ∑ j ∈ S, (c i * starRingEnd ℂ (c j)) * (e i x * starRingEnd ℂ (e j x))) =
        ((1 / (k : ℝ) : ℝ) : ℂ) * ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
      intro i hi
      have hterm_c : ∀ j : ℕ, Continuous (fun x : ℝ => (c i * starRingEnd ℂ (c j)) * (e i x * starRingEnd ℂ (e j x))) :=
        fun j => continuous_const.mul ((he_cont i).mul (Complex.continuous_conj.comp (he_cont j)))
      rw [b7_intervalIntegral_finset_sum _ _ (fun j _ =>
        (hterm_c j).intervalIntegrable (0 : ℝ) (1 / (k : ℝ)) (μ := volume))]
      simp_rw [intervalIntegral.integral_const_mul, horth, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq S i, ite_eq_left hi,
        ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    push_cast; rfl
  · intro i _
    apply Continuous.intervalIntegrable
    exact b7_continuous_sum S _ fun j _ =>
      continuous_const.mul ((he_cont i).mul (Complex.continuous_conj.comp (he_cont j)))

private lemma b7_sobolev_interval {a b : ℝ} (hab : a < b) (g g' : ℝ → ℂ)
    (hg : ∀ t : ℝ, HasDerivAt g (g' t) t) (hg'_cont : Continuous g')
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ‖g x‖ ^ 2 ≤ (1 / (b - a)) * (∫ t in a..b, ‖g t‖ ^ 2) + 2 * (∫ t in a..b, ‖g' t‖ * ‖g t‖) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hsq_deriv : ∀ t : ℝ, HasDerivAt (fun s => ‖g s‖ ^ 2) (2 * (g' t * starRingEnd ℂ (g t)).re) t := by
    intro t
    have hre_sq : (fun s => ‖g s‖ ^ 2) = fun s => (g s).re ^ 2 + (g s).im ^ 2 := by
      funext s; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hre_sq]
    have hre : HasDerivAt (fun s => (g s).re) (g' t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hg t)
    have him : HasDerivAt (fun s => (g s).im) (g' t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hg t)
    have h1 := (hre.pow 2).add (him.pow 2)
    convert h1 using 1
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hpt : ∀ y ∈ Set.Icc a b, ‖g x‖ ^ 2 - ‖g y‖ ^ 2 ≤ 2 * ∫ t in a..b, ‖g' t‖ * ‖g t‖ := by
    intro y hy
    have hcont_d : Continuous (fun t => 2 * (g' t * starRingEnd ℂ (g t)).re) :=
      continuous_const.mul (Complex.continuous_re.comp (hg'_cont.mul (Complex.continuous_conj.comp hg_cont)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := x)
      (fun t _ => hsq_deriv t) (hcont_d.intervalIntegrable y x)
    rw [← hftc]
    have hbd_int : ∀ t : ℝ, |2 * (g' t * starRingEnd ℂ (g t)).re| ≤ 2 * (‖g' t‖ * ‖g t‖) := by
      intro t
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |(g' t * starRingEnd ℂ (g t)).re| ≤ ‖g' t * starRingEnd ℂ (g t)‖ := Complex.abs_re_le_norm _
      rw [norm_mul, Complex.norm_conj] at h1
      linarith
    have hcont_pos : Continuous (fun t => 2 * (‖g' t‖ * ‖g t‖)) :=
      continuous_const.mul (hg'_cont.norm.mul hg_cont.norm)
    have hstep1 : (∫ t in y..x, 2 * (g' t * starRingEnd ℂ (g t)).re) ≤
        ∫ t in min y x..max y x, 2 * (‖g' t‖ * ‖g t‖) := by
      rcases le_total y x with hyx | hxy
      · rw [min_eq_left hyx, max_eq_right hyx]
        exact intervalIntegral.integral_mono_on hyx (hcont_d.intervalIntegrable y x)
          (hcont_pos.intervalIntegrable y x)
          (fun t _ => (le_abs_self _).trans (hbd_int t))
      · rw [min_eq_right hxy, max_eq_left hxy, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_mono_on hxy (hcont_d.neg.intervalIntegrable x y)
          (hcont_pos.intervalIntegrable x y)
          (fun t _ => (neg_le_abs _).trans (hbd_int t))
    have hstep2 : (∫ t in min y x..max y x, 2 * (‖g' t‖ * ‖g t‖)) ≤ ∫ t in a..b, 2 * (‖g' t‖ * ‖g t‖) := by
      rw [intervalIntegral.integral_of_le min_le_max, intervalIntegral.integral_of_le hab.le]
      exact setIntegral_mono_set hcont_pos.integrableOn_Ioc
        (Eventually.of_forall fun t => by positivity)
        (Eventually.of_forall fun t ht =>
          ⟨lt_of_le_of_lt (le_min hy.1 hx.1) ht.1, ht.2.trans (max_le hy.2 hx.2)⟩)
    have hcomb := hstep1.trans hstep2
    simp_rw [intervalIntegral.integral_const_mul] at hcomb
    rw [intervalIntegral.integral_const_mul]
    exact hcomb
  have hint_const : IntervalIntegrable (fun _ : ℝ => ‖g x‖ ^ 2) volume a b := intervalIntegrable_const
  have hint_g2 : IntervalIntegrable (fun y => ‖g y‖ ^ 2) volume a b := (hg_cont.norm.pow 2).intervalIntegrable a b
  have havg := intervalIntegral.integral_mono_on hab.le (hint_const.sub hint_g2) intervalIntegrable_const hpt
  rw [intervalIntegral.integral_sub hint_const hint_g2, intervalIntegral.integral_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at havg
  rw [one_div, inv_mul_eq_div]
  have h1 : (b - a) * ‖g x‖ ^ 2 ≤ (∫ t in a..b, ‖g t‖ ^ 2) + (b - a) * (2 * ∫ t in a..b, ‖g' t‖ * ‖g t‖) := by
    linarith
  have h2 := (le_div_iff₀' hba_pos).mpr h1
  rw [add_div, mul_div_cancel_left₀ _ hba_pos.ne'] at h2
  linarith

private lemma b7_sq_sum_le_card_mul_sum_sq (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ r ∈ s, (f i - f r) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmid : (∑ i ∈ s, ∑ r ∈ s, 2 * f i * f r) = 2 * (∑ i ∈ s, f i) ^ 2 := by
    calc (∑ i ∈ s, ∑ r ∈ s, 2 * f i * f r)
        = ∑ i ∈ s, (2 * f i) * ∑ r ∈ s, f r := Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ i ∈ s, 2 * f i) * ∑ r ∈ s, f r := (Finset.sum_mul _ _ _).symm
      _ = (2 * ∑ i ∈ s, f i) * ∑ r ∈ s, f r := by rw [← Finset.mul_sum]
      _ = 2 * (∑ i ∈ s, f i) ^ 2 := by ring
  have hexp : (∑ i ∈ s, ∑ r ∈ s, (f i - f r) ^ 2) =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hmid, ← Finset.mul_sum]
    ring
  linarith

private lemma b7_holder_sum (s : Finset ℕ) (u v : ℕ → ℝ) (j : ℕ) (hj : 2 ≤ j)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    (∑ i ∈ s, u i * (v i) ^ (1 / (j : ℝ))) ≤
      (∑ i ∈ s, (u i) ^ ((j : ℝ) / ((j : ℝ) - 1))) ^ (1 - 1 / (j : ℝ)) *
        (∑ i ∈ s, v i) ^ (1 / (j : ℝ)) := by
  have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  have hjm1_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
  let p : ℝ := (j : ℝ) / ((j : ℝ) - 1)
  let w1 : ℝ := 1 - 1 / (j : ℝ)
  let w2 : ℝ := 1 / (j : ℝ)
  have hp_pos : 0 < p := div_pos hj_pos hjm1_pos
  have hw1_pos : 0 < w1 := by
    dsimp [w1]
    have : 1 / (j : ℝ) < 1 := (div_lt_one hj_pos).mpr (by linarith)
    linarith
  have hw2_pos : 0 < w2 := by dsimp [w2]; positivity
  have hwsum : w1 + w2 = 1 := by dsimp [w1, w2]; ring
  have hpw1 : p * w1 = 1 := by
    dsimp [p, w1]
    field_simp [hj_pos.ne', hjm1_pos.ne']
  let A : ℝ := ∑ i ∈ s, (u i) ^ p
  let B : ℝ := ∑ i ∈ s, v i
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hu i hi) p
  have hB_nn : 0 ≤ B := Finset.sum_nonneg hv
  by_cases hA0 : A = 0
  · have hzero : ∀ i ∈ s, u i = 0 := by
      intro i hi
      have hterm : (u i) ^ p = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun r hr => Real.rpow_nonneg (hu r hr) p)).mp hA0 i hi
      by_contra hne
      have hpos : 0 < u i := lt_of_le_of_ne (hu i hi) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos p).ne' hterm
    have hlhs : (∑ i ∈ s, u i * (v i) ^ w2) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_mul]
    change (∑ i ∈ s, u i * (v i) ^ w2) ≤ A ^ w1 * B ^ w2
    rw [hlhs]
    exact mul_nonneg (Real.rpow_nonneg hA_nn w1) (Real.rpow_nonneg hB_nn w2)
  · by_cases hB0 : B = 0
    · have hzero : ∀ i ∈ s, v i = 0 := by
        intro i hi
        exact (Finset.sum_eq_zero_iff_of_nonneg hv).mp hB0 i hi
      have hlhs : (∑ i ∈ s, u i * (v i) ^ w2) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hzero i hi, Real.zero_rpow hw2_pos.ne', mul_zero]
      change (∑ i ∈ s, u i * (v i) ^ w2) ≤ A ^ w1 * B ^ w2
      rw [hlhs]
      exact mul_nonneg (Real.rpow_nonneg hA_nn w1) (Real.rpow_nonneg hB_nn w2)
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      have hterm : ∀ i ∈ s,
          (u i * (v i) ^ w2) / (A ^ w1 * B ^ w2) ≤ w1 * ((u i) ^ p / A) + w2 * (v i / B) := by
        intro i hi
        have hgm := Real.geom_mean_le_arith_mean2_weighted hw1_pos.le hw2_pos.le
          (div_nonneg (Real.rpow_nonneg (hu i hi) p) hA_pos.le)
          (div_nonneg (hv i hi) hB_pos.le) hwsum
        have hL1 : ((u i) ^ p / A) ^ w1 = u i / A ^ w1 := by
          rw [Real.div_rpow (Real.rpow_nonneg (hu i hi) p) hA_pos.le,
            ← Real.rpow_mul (hu i hi), hpw1, Real.rpow_one]
        have hL2 : (v i / B) ^ w2 = (v i) ^ w2 / B ^ w2 :=
          Real.div_rpow (hv i hi) hB_pos.le w2
        rw [hL1, hL2, div_mul_div_comm] at hgm
        exact hgm
      have hsum := Finset.sum_le_sum hterm
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.sum_div, ← Finset.sum_div] at hsum
      have hrhs : w1 * (A / A) + w2 * (B / B) = 1 := by
        rw [div_self hA_pos.ne', div_self hB_pos.ne', mul_one, mul_one, hwsum]
      change (∑ i ∈ s, u i * (v i) ^ w2) / (A ^ w1 * B ^ w2) ≤ w1 * (A / A) + w2 * (B / B) at hsum
      rw [hrhs] at hsum
      have hden_pos : 0 < A ^ w1 * B ^ w2 :=
        mul_pos (Real.rpow_pos_of_pos hA_pos w1) (Real.rpow_pos_of_pos hB_pos w2)
      have hres := (div_le_one hden_pos).mp hsum
      simpa [A, B, p, w1, w2] using hres

set_option maxHeartbeats 2500000 in
theorem lemma17_signed_additive_bound :
    ∃ C6 : ℝ, 1 ≤ C6 ∧ ∀ (N ϑ sgn : ℝ) (a0 k m j : ℕ) (S0 : Finset ℕ),
      9 ≤ N → 0 < ϑ → ϑ ≤ 1 → (sgn = 1 ∨ sgn = -1) → 1 ≤ k → 2 ≤ m → 2 ≤ j →
      let P := (Finset.range m).image (fun i => a0 + i * k)
      (∀ n ∈ P, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) →
      S0 ⊆ P →
      let B := signedDevSet N ϑ sgn S0
      (B.card : ℝ) ≤
        C6 * (1 / ϑ) *
          (∑ f ∈ Fintype.piFinset (fun _ : Fin j => B),
            ∑ g ∈ Fintype.piFinset (fun _ : Fin j => B),
              if (∑ u : Fin j, f u) = (∑ u : Fin j, g u) then (1 : ℝ) else 0) ^ (1 / (2 * (j : ℝ))) *
          (m : ℝ) ^ (1 / (4 * (j : ℝ))) *
          (LVal N) ^ (1 + 1 / (2 * (j : ℝ))) := by
  obtain ⟨CF, hCF, hF2⟩ := FSum_l2_bound
  obtain ⟨CJ, hCJ, hJ2⟩ := JModel_l2_bound
  obtain ⟨Cdisc, hCdisc, hDisc⟩ := lemma16_coeff_discrepancy
  obtain ⟨C7, hC7, hGrid⟩ := lemma7_translated_grid
  let K0 : ℝ := 2 * Real.exp 2 * Cdisc
  have hK0_ge1 : 1 ≤ K0 := by
    dsimp [K0]
    have h1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    nlinarith
  let M_sum : ℝ := 2 * (CF + CJ)
  let M_max : ℝ := C7 * Real.sqrt 2
  let M0 : ℝ := max M_sum M_max
  have hMsum_pos : 0 < M_sum := by dsimp [M_sum]; linarith
  have hMmax_pos : 0 < M_max := by dsimp [M_max]; positivity
  have hM0_pos : 0 < M0 := lt_of_lt_of_le hMsum_pos (le_max_left _ _)
  let C_main : ℝ := Real.sqrt (4 * Real.exp 4 * M_sum * M0 * (1 + 4 * Real.pi))
  let C_small : ℝ := 4 * K0
  let C6 : ℝ := max (max 1 C_main) C_small
  refine ⟨C6, (le_max_left 1 C_main).trans (le_max_left _ _), ?_⟩
  intro N ϑ sgn a0 k m j S0 hN hϑ0 hϑ1 hsgn hk hm hj P hP_in hS0_sub B
  let b : ℕ := B.card
  let Ej : ℝ :=
    ∑ f ∈ Fintype.piFinset (fun _ : Fin j => B),
      ∑ g ∈ Fintype.piFinset (fun _ : Fin j => B),
        if (∑ u : Fin j, f u) = (∑ u : Fin j, g u) then (1 : ℝ) else 0
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hL_ge1 : 1 ≤ LVal N := by
    unfold LVal
    have h1 : Real.exp 1 < 27 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact (Real.log_lt_log (Real.exp_pos 1) (by linarith)).le
  have hLpow_ge1 : 1 ≤ (LVal N) ^ (1 + 1 / (2 * (j : ℝ))) :=
    Real.one_le_rpow hL_ge1 (by positivity)
  have hC6_ge1 : 1 ≤ C6 := (le_max_left 1 C_main).trans (le_max_left _ _)
  have hEj_nn : 0 ≤ Ej :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  by_cases hb0 : b = 0
  · change (b : ℝ) ≤ C6 * (1 / ϑ) * Ej ^ (1 / (2 * (j : ℝ))) * (m : ℝ) ^ (1 / (4 * (j : ℝ))) *
      (LVal N) ^ (1 + 1 / (2 * (j : ℝ)))
    rw [show (b : ℝ) = 0 by exact_mod_cast hb0]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (Real.rpow_nonneg hEj_nn _)) (Real.rpow_nonneg (Nat.cast_nonneg m) _))
      (Real.rpow_nonneg (by linarith) _)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb0
  have hN0 : 0 < N := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  -- Index set of B inside Finset.range m
  let idxSet : Finset ℕ := (Finset.range m).filter (fun i => a0 + i * k ∈ B)
  have hphi_inj : Function.Injective (fun i : ℕ => a0 + i * k) := fun i1 i2 hij =>
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (Nat.add_left_cancel hij)
  have hbij_B : idxSet.image (fun i => a0 + i * k) = B := by
    ext n
    simp only [Finset.mem_image, Finset.mem_filter, idxSet]
    constructor
    · rintro ⟨i, ⟨_, hiB⟩, rfl⟩; exact hiB
    · intro hnB
      have hnP : n ∈ P := hS0_sub ((Finset.filter_subset _ _) hnB)
      rcases Finset.mem_image.mp hnP with ⟨i, hi, rfl⟩
      exact ⟨i, ⟨hi, hnB⟩, rfl⟩
  have hidx_card : idxSet.card = b := by
    change idxSet.card = B.card
    rw [← hbij_B, Finset.card_image_of_injective _ hphi_inj]
  -- Count of j-tuples in idxSet with sum r
  let Rmax : ℕ := j * (m - 1) + 1
  let FIdx : Finset (Fin j → ℕ) := Fintype.piFinset (fun _ : Fin j => idxSet)
  let cSum (r : ℕ) : ℕ := (FIdx.filter (fun f => ∑ u : Fin j, f u = r)).card
  have hmaps_Rmax : ∀ f ∈ FIdx, (∑ u : Fin j, f u) ∈ Finset.range Rmax := by
    intro f hf
    rw [Finset.mem_range]
    have hle : (∑ u : Fin j, f u) ≤ ∑ _u : Fin j, (m - 1) := by
      apply Finset.sum_le_sum
      intro u _
      have hu : f u ∈ idxSet := (Fintype.mem_piFinset.mp hf) u
      have hu_lt : f u < m := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      omega
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    dsimp [Rmax]; omega
  have hsum_c : (∑ r ∈ Finset.range Rmax, (cSum r : ℝ)) = (b : ℝ) ^ j := by
    have hnat : (∑ r ∈ Finset.range Rmax, cSum r) = FIdx.card := by
      dsimp [cSum]
      have h1 := Finset.sum_fiberwise_of_maps_to hmaps_Rmax (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
      exact h1
    have hFcard : FIdx.card = b ^ j := by
      dsimp [FIdx]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hidx_card]
    rw [← Nat.cast_sum, hnat, hFcard, Nat.cast_pow]
  have hEj_eq_idx : Ej =
      ∑ f ∈ FIdx, ∑ g ∈ FIdx, if (∑ u : Fin j, f u) = (∑ u : Fin j, g u) then (1 : ℝ) else 0 := by
    let Φ : (Fin j → ℕ) → (Fin j → ℕ) := fun f u => a0 + f u * k
    have hΦ_inj : Function.Injective Φ := fun f1 f2 h12 =>
      funext fun u => hphi_inj (congrFun h12 u)
    have hΦ_img : FIdx.image Φ = Fintype.piFinset (fun _ : Fin j => B) := by
      ext f
      simp only [Finset.mem_image, Fintype.mem_piFinset, FIdx, Φ]
      constructor
      · rintro ⟨g, hg, rfl⟩ u
        exact hbij_B ▸ Finset.mem_image.mpr ⟨g u, hg u, rfl⟩
      · intro hf
        have hchoose : ∀ u : Fin j, ∃ i ∈ idxSet, a0 + i * k = f u := fun u =>
          Finset.mem_image.mp (hbij_B.symm ▸ hf u)
        choose g hg_mem hg_eq using hchoose
        exact ⟨g, hg_mem, funext hg_eq⟩
    have hsum_iff : ∀ f g : Fin j → ℕ,
        ((∑ u : Fin j, Φ f u) = (∑ u : Fin j, Φ g u)) ↔ ((∑ u : Fin j, f u) = (∑ u : Fin j, g u)) := by
      intro f g
      have hexp : ∀ h : Fin j → ℕ, (∑ u : Fin j, Φ h u) = j * a0 + (∑ u : Fin j, h u) * k := by
        intro h
        dsimp [Φ]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          ← Finset.sum_mul]
      rw [hexp f, hexp g]
      constructor
      · intro h1; exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (Nat.add_left_cancel h1)
      · intro h1; rw [h1]
    dsimp [Ej]
    rw [← hΦ_img, Finset.sum_image (fun f1 _ f2 _ h => hΦ_inj h)]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.sum_image (fun g1 _ g2 _ h => hΦ_inj h)]
    apply Finset.sum_congr rfl
    intro g _
    simp only [hsum_iff f g]
  have hEj_eq_cSq : Ej = ∑ r ∈ Finset.range Rmax, ((cSum r : ℝ) ^ 2) := by
    rw [hEj_eq_idx, ← Finset.sum_fiberwise_of_maps_to hmaps_Rmax]
    apply Finset.sum_congr rfl
    intro r _
    have hinner : ∀ f ∈ FIdx.filter (fun f => ∑ u : Fin j, f u = r),
        (∑ g ∈ FIdx, if (∑ u : Fin j, f u) = (∑ u : Fin j, g u) then (1 : ℝ) else 0) = (cSum r : ℝ) := by
      intro f hf
      have hfr : (∑ u : Fin j, f u) = r := (Finset.mem_filter.mp hf).2
      simp_rw [hfr, eq_comm (a := r)]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, sq]
  have hEj_pos : 0 < Ej := by
    have hcs := b7_sq_sum_le_card_mul_sum_sq (Finset.range Rmax) (fun r => (cSum r : ℝ))
    rw [hsum_c, ← hEj_eq_cSq, Finset.card_range] at hcs
    have hRmax_pos : (0 : ℝ) < (Rmax : ℝ) := by dsimp [Rmax]; positivity
    have hpow_pos : (0 : ℝ) < ((b : ℝ) ^ j) ^ 2 := by positivity
    nlinarith
  -- Small N regime: 9 <= N < (K0 / theta)^(8/3), solved via Cauchy-Schwarz on cSum
  let M_thr : ℝ := K0 / ϑ
  have hM_thr_ge1 : 1 ≤ M_thr := by
    dsimp [M_thr]; rw [le_div_iff₀ hϑ0]; linarith
  have hM_thr_pos : 0 < M_thr := lt_of_lt_of_le zero_lt_one hM_thr_ge1
  by_cases hsmallN : N < M_thr ^ (8 / 3 : ℝ)
  · have hm_le_N1 : (m : ℝ) ≤ N + 1 := by
      have ha0_mem : a0 ∈ P := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
      have hlast_mem : a0 + (m - 1) * k ∈ P := Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), rfl⟩
      have h1 := (hP_in a0 ha0_mem).1
      have h2 := (hP_in (a0 + (m - 1) * k) hlast_mem).2
      have hkm : (m - 1 : ℕ) ≤ (m - 1) * k := Nat.le_mul_of_pos_right _ (by omega)
      have hkmR : ((m - 1 : ℕ) : ℝ) ≤ (((m - 1) * k : ℕ) : ℝ) := by exact_mod_cast hkm
      push_cast at h2 hkmR
      have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      linarith
    have hM83_ge1 : (1 : ℝ) ≤ M_thr ^ (8 / 3 : ℝ) := Real.one_le_rpow hM_thr_ge1 (by norm_num)
    have hm_le_2M : (m : ℝ) ≤ 2 * M_thr ^ (8 / 3 : ℝ) := by linarith
    have hcs := b7_sq_sum_le_card_mul_sum_sq (Finset.range Rmax) (fun r => (cSum r : ℝ))
    rw [hsum_c, ← hEj_eq_cSq, Finset.card_range] at hcs
    have hRmax_le : (Rmax : ℝ) ≤ (j : ℝ) * (m : ℝ) := by
      have hnat : Rmax ≤ j * m := by
        dsimp [Rmax]
        have h1 : j * (m - 1) + j = j * m := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ m)]
        omega
      exact_mod_cast hnat
    have hj_le_pow : (j : ℝ) ≤ (2 : ℝ) ^ (2 * j) := by
      have h1 : 1 + (j : ℝ) * 1 ≤ (1 + 1 : ℝ) ^ j := one_add_mul_le_pow (by norm_num) j
      have h2 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (2 * j) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (1 + 1 : ℝ) ^ j = (2 : ℝ) ^ j by norm_num]
    have hb2j_le : (b : ℝ) ^ (2 * j) ≤ (2 : ℝ) ^ (2 * j) * ((m : ℝ) * Ej) := by
      have h1 : ((b : ℝ) ^ j) ^ 2 = (b : ℝ) ^ (2 * j) := by rw [← pow_mul, mul_comm]
      rw [← h1]
      calc
        ((b : ℝ) ^ j) ^ 2 ≤ (Rmax : ℝ) * Ej := hcs
        _ ≤ ((j : ℝ) * (m : ℝ)) * Ej := mul_le_mul_of_nonneg_right hRmax_le hEj_nn
        _ ≤ ((2 : ℝ) ^ (2 * j) * (m : ℝ)) * Ej := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj_le_pow hm_pos.le) hEj_nn
        _ = (2 : ℝ) ^ (2 * j) * ((m : ℝ) * Ej) := by ring
    have hb_le_rpow : (b : ℝ) ≤ 2 * (m : ℝ) ^ (1 / (2 * (j : ℝ))) * Ej ^ (1 / (2 * (j : ℝ))) := by
      have h2j_pos : (0 : ℝ) < 2 * (j : ℝ) := by positivity
      have hrp := Real.rpow_le_rpow (by positivity) hb2j_le (show (0 : ℝ) ≤ 1 / (2 * (j : ℝ)) by positivity)
      have hl : ((b : ℝ) ^ (2 * j)) ^ (1 / (2 * (j : ℝ))) = (b : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]
        have heq : ((2 * j : ℕ) : ℝ) * (1 / (2 * (j : ℝ))) = 1 := by push_cast; field_simp [hj_pos.ne']
        rw [heq, Real.rpow_one]
      have hr : ((2 : ℝ) ^ (2 * j) * ((m : ℝ) * Ej)) ^ (1 / (2 * (j : ℝ))) =
          2 * (m : ℝ) ^ (1 / (2 * (j : ℝ))) * Ej ^ (1 / (2 * (j : ℝ))) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hm_pos.le hEj_nn, ← Real.rpow_natCast (2 : ℝ) (2 * j),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have heq : ((2 * j : ℕ) : ℝ) * (1 / (2 * (j : ℝ))) = 1 := by push_cast; field_simp [hj_pos.ne']
        rw [heq, Real.rpow_one]; ring
      rw [hl, hr] at hrp; exact hrp
    have hm_split : (m : ℝ) ^ (1 / (2 * (j : ℝ))) =
        (m : ℝ) ^ (1 / (4 * (j : ℝ))) * (m : ℝ) ^ (1 / (4 * (j : ℝ))) := by
      rw [← Real.rpow_add hm_pos]
      congr 1; field_simp [hj_pos.ne']; ring
    have hm14j_le : (m : ℝ) ^ (1 / (4 * (j : ℝ))) ≤ 2 * M_thr := by
      have h1 : (m : ℝ) ^ (1 / (4 * (j : ℝ))) ≤ (2 * M_thr ^ (8 / 3 : ℝ)) ^ (1 / (4 * (j : ℝ))) :=
        Real.rpow_le_rpow hm_pos.le hm_le_2M (by positivity)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hM_thr_pos.le] at h1
      have h2a : (2 : ℝ) ^ (1 / (4 * (j : ℝ))) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by rw [div_le_one (by positivity)]; linarith)
      rw [Real.rpow_one] at h2a
      have h2b : M_thr ^ ((8 / 3 : ℝ) * (1 / (4 * (j : ℝ)))) ≤ M_thr ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hM_thr_ge1
          (by
            have : (8 / 3 : ℝ) * (1 / (4 * (j : ℝ))) = 2 / (3 * (j : ℝ)) := by field_simp [hj_pos.ne']; ring
            rw [this, div_le_one (by positivity)]; linarith)
      rw [Real.rpow_one] at h2b
      exact h1.trans (mul_le_mul h2a h2b (by positivity) (by norm_num))
    have hCsm_le : C_small ≤ C6 := le_max_right _ _
    have h4M_eq : 2 * (2 * M_thr) = C_small * (1 / ϑ) := by
      dsimp [C_small, M_thr]; ring
    change (b : ℝ) ≤ C6 * (1 / ϑ) * Ej ^ (1 / (2 * (j : ℝ))) * (m : ℝ) ^ (1 / (4 * (j : ℝ))) *
      (LVal N) ^ (1 + 1 / (2 * (j : ℝ)))
    calc
      (b : ℝ) ≤ 2 * (m : ℝ) ^ (1 / (2 * (j : ℝ))) * Ej ^ (1 / (2 * (j : ℝ))) := hb_le_rpow
      _ = 2 * (m : ℝ) ^ (1 / (4 * (j : ℝ))) * Ej ^ (1 / (2 * (j : ℝ))) * (m : ℝ) ^ (1 / (4 * (j : ℝ))) := by
            rw [hm_split]; ring
      _ ≤ 2 * (2 * M_thr) * Ej ^ (1 / (2 * (j : ℝ))) * (m : ℝ) ^ (1 / (4 * (j : ℝ))) := by gcongr
      _ = C_small * (1 / ϑ) * Ej ^ (1 / (2 * (j : ℝ))) * (m : ℝ) ^ (1 / (4 * (j : ℝ))) := by
            rw [h4M_eq]
      _ ≤ C6 * (1 / ϑ) * Ej ^ (1 / (2 * (j : ℝ))) * (m : ℝ) ^ (1 / (4 * (j : ℝ))) := by gcongr
      _ ≤ C6 * (1 / ϑ) * Ej ^ (1 / (2 * (j : ℝ))) * (m : ℝ) ^ (1 / (4 * (j : ℝ))) *
            (LVal N) ^ (1 + 1 / (2 * (j : ℝ))) := by
            exact le_mul_of_one_le_right (by positivity) hLpow_ge1
  push Not at hsmallN
  have hsgn_abs : |sgn| = 1 := by
    rcases hsgn with rfl | rfl <;> norm_num
  have hdisc_small : Cdisc * N ^ (5 / 8 : ℝ) ≤ (Real.exp (-2) / 2) * ϑ * N := by
    have hN38 : M_thr ≤ N ^ (3 / 8 : ℝ) := by
      have h1 : (M_thr ^ (8 / 3 : ℝ)) ^ (3 / 8 : ℝ) ≤ N ^ (3 / 8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hsmallN (by norm_num)
      rw [← Real.rpow_mul hM_thr_pos.le, show (8 / 3 : ℝ) * (3 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    have hmul : Cdisc * N ^ (5 / 8 : ℝ) * (2 * Real.exp 2 / ϑ) ≤ N ^ (3 / 8 : ℝ) * N ^ (5 / 8 : ℝ) := by
      have hM_eq : Cdisc * (2 * Real.exp 2 / ϑ) = M_thr := by dsimp [M_thr, K0]; ring
      calc
        Cdisc * N ^ (5 / 8 : ℝ) * (2 * Real.exp 2 / ϑ) = M_thr * N ^ (5 / 8 : ℝ) := by rw [← hM_eq]; ring
        _ ≤ N ^ (3 / 8 : ℝ) * N ^ (5 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right hN38 (Real.rpow_nonneg hN0.le _)
    rw [← Real.rpow_add hN0, show (3 / 8 : ℝ) + 5 / 8 = 1 by norm_num, Real.rpow_one] at hmul
    have hexp_inv : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    rw [hexp_inv]
    have hden_pos : 0 < 2 * Real.exp 2 / ϑ := by positivity
    have hdiv := (le_div_iff₀ hden_pos).mpr hmul
    have heq : N / (2 * Real.exp 2 / ϑ) = (Real.exp 2)⁻¹ / 2 * ϑ * N := by
      field_simp [hϑ0.ne', (Real.exp_pos 2).ne']
    linarith
  -- Step A: lower bound on signed Re of summed Fourier coefficients
  have hsum_lb : (Real.exp (-2) / 2) * ϑ * N * (b : ℝ) ≤
      ‖∑ n ∈ B, fourierCoeff (fun x : AddCircle (1 : ℝ) => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ)‖ := by
    have hterm_re : ∀ n ∈ B,
        (Real.exp (-2) / 2) * ϑ * N ≤
          sgn * (fourierCoeff (fun x : AddCircle (1 : ℝ) => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ)).re := by
      intro n hn
      obtain ⟨_, hnlo, hnhi, hneven, hndev⟩ := Finset.mem_filter.mp hn
      have hd := hDisc N n hN hnlo hnhi hneven
      have hre_le : |(fourierCoeff (fun x => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ)).re +
          Real.exp (-(n : ℝ) / N) * (RPrime n - (n : ℝ) * SSing n)| ≤ Cdisc * N ^ (5 / 8 : ℝ) := by
        have h := Complex.abs_re_le_norm (fourierCoeff (fun x => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ) +
          ((Real.exp (-(n : ℝ) / N) * (RPrime n - (n : ℝ) * SSing n) : ℝ) : ℂ))
        simpa only [Complex.add_re, Complex.ofReal_re] using h.trans hd
      have hsre_le : |sgn * (fourierCoeff (fun x => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ)).re +
          Real.exp (-(n : ℝ) / N) * (sgn * (RPrime n - (n : ℝ) * SSing n))| ≤ Cdisc * N ^ (5 / 8 : ℝ) := by
        have hfac : sgn * (fourierCoeff (fun x => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ)).re +
            Real.exp (-(n : ℝ) / N) * (sgn * (RPrime n - (n : ℝ) * SSing n)) =
            sgn * ((fourierCoeff (fun x => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ)).re +
              Real.exp (-(n : ℝ) / N) * (RPrime n - (n : ℝ) * SSing n)) := by ring
        rw [hfac, abs_mul, hsgn_abs, one_mul]
        exact hre_le
      have hre_lo := (abs_le.mp hsre_le).1
      have hexp_ge : Real.exp (-2) ≤ Real.exp (-(n : ℝ) / N) :=
        Real.exp_le_exp.mpr (by rw [le_div_iff₀ hN0]; linarith)
      have hneg_ge : ϑ * N ≤ -(sgn * (RPrime n - (n : ℝ) * SSing n)) := by
        have hϑn : ϑ * N ≤ ϑ * (n : ℝ) := mul_le_mul_of_nonneg_left hnlo hϑ0.le
        linarith
      have hprod_ge : Real.exp (-2) * ϑ * N ≤ -(Real.exp (-(n : ℝ) / N) * (sgn * (RPrime n - (n : ℝ) * SSing n))) := by
        have h1 : Real.exp (-2) * (ϑ * N) ≤
            Real.exp (-(n : ℝ) / N) * (-(sgn * (RPrime n - (n : ℝ) * SSing n))) :=
          mul_le_mul hexp_ge hneg_ge (by positivity) (Real.exp_pos _).le
        linarith
      linarith [hre_lo, hprod_ge, hdisc_small]
    have hsum_re : (Real.exp (-2) / 2) * ϑ * N * (b : ℝ) ≤
        sgn * (∑ n ∈ B, fourierCoeff (fun x => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ)).re := by
      rw [Complex.re_sum, Finset.mul_sum]
      calc
        (Real.exp (-2) / 2) * ϑ * N * (b : ℝ) = ∑ _n ∈ B, (Real.exp (-2) / 2) * ϑ * N := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ n ∈ B, sgn * (fourierCoeff (fun x => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ)).re :=
          Finset.sum_le_sum hterm_re
    have habs_le : sgn * (∑ n ∈ B, fourierCoeff (fun x => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ)).re ≤
        |(∑ n ∈ B, fourierCoeff (fun x => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ)).re| := by
      have h1 := le_abs_self (sgn * (∑ n ∈ B, fourierCoeff (fun x => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ)).re)
      rwa [abs_mul, hsgn_abs, one_mul] at h1
    exact hsum_re.trans (habs_le.trans (Complex.abs_re_le_norm _))
  -- Step B: Cauchy-Schwarz on AddCircle 1 and L2 bounds on FSum +/- JModel
  let TB (x : AddCircle (1 : ℝ)) : ℂ := ∑ n ∈ B, fourier (-(n : ℤ)) x
  have hF_mem : MeasureTheory.MemLp (FSum N) 2 AddCircle.haarAddCircle :=
    (GoldbachDensityCircle.series_continuous (GoldbachDensityCircle.mangoldtWeight_summable (by linarith))).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hJ_mem : MeasureTheory.MemLp (JModel N) 2 AddCircle.haarAddCircle := JModel_memLp hN
  have hTB_cont : Continuous TB :=
    b7_continuous_sum B _ fun n _ => (fourier (-(n : ℤ))).continuous
  have hDiff_mem : MeasureTheory.MemLp (DDiff N) 2 AddCircle.haarAddCircle := hF_mem.sub hJ_mem
  have hSum_mem : MeasureTheory.MemLp (fun x => FSum N x + JModel N x) 2 AddCircle.haarAddCircle := hF_mem.add hJ_mem
  have hDTB_mem : MeasureTheory.MemLp (fun x => DDiff N x * TB x) 2 AddCircle.haarAddCircle := by
    obtain ⟨M_TB, hM_TB⟩ := (isCompact_univ (X := AddCircle (1 : ℝ))).exists_bound_of_continuousOn hTB_cont.continuousOn
    refine (hDiff_mem.norm.const_mul (max M_TB 0)).mono'
      (hDiff_mem.aestronglyMeasurable.mul hTB_cont.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM_TB x (Set.mem_univ _)).trans (le_max_left _ _)) (norm_nonneg _)
  have hJ2F2_int : Integrable (fun x : AddCircle (1 : ℝ) => (JModel N x) ^ 2 - (FSum N x) ^ 2)
      AddCircle.haarAddCircle := by
    have h1 : Integrable (fun x : AddCircle (1 : ℝ) => JModel N x * JModel N x) AddCircle.haarAddCircle :=
      MeasureTheory.memLp_one_iff_integrable.mp (hJ_mem.fun_mul hJ_mem)
    have h2 : Integrable (fun x : AddCircle (1 : ℝ) => FSum N x * FSum N x) AddCircle.haarAddCircle :=
      MeasureTheory.memLp_one_iff_integrable.mp (hF_mem.fun_mul hF_mem)
    have hsub : (fun x : AddCircle (1 : ℝ) => (JModel N x) ^ 2 - (FSum N x) ^ 2) =
        (fun x => JModel N x * JModel N x) - (fun x => FSum N x * FSum N x) := by
      funext x; simp only [Pi.sub_apply, pow_two]
    rw [hsub]
    exact h1.sub h2
  have hsum_coeff_eq :
      (∑ n ∈ B, fourierCoeff (fun x : AddCircle (1 : ℝ) => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ)) =
        ∫ x, (-(FSum N x + JModel N x)) * (DDiff N x * TB x) ∂AddCircle.haarAddCircle := by
    have hterm : ∀ n ∈ B,
        fourierCoeff (fun x : AddCircle (1 : ℝ) => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ) =
          ∫ x, fourier (-(n : ℤ)) x * ((JModel N x) ^ 2 - (FSum N x) ^ 2) ∂AddCircle.haarAddCircle := by
      intro n _; rfl
    rw [Finset.sum_congr rfl hterm, ← b7_integral_finset_sum]
    · apply integral_congr_ae
      filter_upwards with x
      rw [← Finset.sum_mul]
      dsimp [TB, DDiff]; ring
    · intro n _
      exact hJ2F2_int.bdd_mul (c := (1 : ℝ)) (fourier (-(n : ℤ))).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [fourier_apply]; exact le_of_eq (Circle.norm_coe _))
  have hCS_sq :
      ‖∑ n ∈ B, fourierCoeff (fun x : AddCircle (1 : ℝ) => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ)‖ ^ 2 ≤
        (∫ x, ‖FSum N x + JModel N x‖ ^ 2 ∂AddCircle.haarAddCircle) *
          (∫ x, ‖DDiff N x * TB x‖ ^ 2 ∂AddCircle.haarAddCircle) := by
    rw [hsum_coeff_eq]
    have htri : ‖∫ x, (-(FSum N x + JModel N x)) * (DDiff N x * TB x) ∂AddCircle.haarAddCircle‖ ≤
        ∫ x, ‖FSum N x + JModel N x‖ * ‖DDiff N x * TB x‖ ∂AddCircle.haarAddCircle := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      apply integral_congr_ae
      filter_upwards with x
      rw [norm_mul, norm_neg]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    refine hsq.trans (b7_cauchy_schwarz_addCircle (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) ?_ ?_ ?_)
    · exact hSum_mem.norm.integrable_sq
    · exact hDTB_mem.norm.integrable_sq
    · exact MeasureTheory.memLp_one_iff_integrable.mp (hSum_mem.norm.fun_mul hDTB_mem.norm)
  have hFJ_sq : (∫ x, ‖FSum N x + JModel N x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      M_sum * N * LVal N := by
    have hpt : ∀ x, ‖FSum N x + JModel N x‖ ^ 2 ≤ 2 * ‖FSum N x‖ ^ 2 + 2 * ‖JModel N x‖ ^ 2 := by
      intro x
      have h1 : ‖FSum N x + JModel N x‖ ≤ ‖FSum N x‖ + ‖JModel N x‖ := norm_add_le _ _
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖FSum N x‖ - ‖JModel N x‖)]
    have hint1 : Integrable (fun x => ‖FSum N x‖ ^ 2) AddCircle.haarAddCircle := hF_mem.norm.integrable_sq
    have hint2 : Integrable (fun x => ‖JModel N x‖ ^ 2) AddCircle.haarAddCircle := hJ_mem.norm.integrable_sq
    have hmono := integral_mono hSum_mem.norm.integrable_sq ((hint1.const_mul 2).fun_add (hint2.const_mul 2)) hpt
    rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2), integral_const_mul, integral_const_mul] at hmono
    dsimp [M_sum]; linarith [hF2 N hN, hJ2 N hN]
  have hDDiff_L2 : (∫ x, ‖DDiff N x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤ M_sum * N * LVal N := by
    have hpt : ∀ x, ‖DDiff N x‖ ^ 2 ≤ 2 * ‖FSum N x‖ ^ 2 + 2 * ‖JModel N x‖ ^ 2 := by
      intro x
      have h1 : ‖DDiff N x‖ ≤ ‖FSum N x‖ + ‖JModel N x‖ := norm_sub_le _ _
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖FSum N x‖ - ‖JModel N x‖)]
    have hint1 : Integrable (fun x => ‖FSum N x‖ ^ 2) AddCircle.haarAddCircle := hF_mem.norm.integrable_sq
    have hint2 : Integrable (fun x => ‖JModel N x‖ ^ 2) AddCircle.haarAddCircle := hJ_mem.norm.integrable_sq
    have hmono := integral_mono hDiff_mem.norm.integrable_sq ((hint1.const_mul 2).fun_add (hint2.const_mul 2)) hpt
    rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2), integral_const_mul, integral_const_mul] at hmono
    dsimp [M_sum]; linarith [hF2 N hN, hJ2 N hN]
  -- Step C: Sobolev bound on G(t) = g(t)^j over [0, 1/k]
  let h : ℝ := (((m - 1) * k : ℕ) : ℝ)
  have hh_pos : 0 < h := by dsimp [h]; push_cast; positivity
  have hk_le_h : (k : ℝ) ≤ h := by
    dsimp [h]
    have : k ≤ (m - 1) * k := Nat.le_mul_of_pos_left k (by omega)
    exact_mod_cast this
  have hh_le_N : h ≤ N := by
    have ha0_mem : a0 ∈ P := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    have hlast_mem : a0 + (m - 1) * k ∈ P := Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), rfl⟩
    have h1 := (hP_in a0 ha0_mem).1
    have h2 := (hP_in (a0 + (m - 1) * k) hlast_mem).2
    push_cast at h2
    dsimp [h]; push_cast; linarith
  let g (t : ℝ) : ℂ := ∑ i ∈ idxSet, Complex.exp (-2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ) * (t : ℂ))
  have hg_cont : Continuous g :=
    b7_continuous_sum idxSet _ fun i _ =>
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hg_norm_eq : ∀ t : ℝ, ‖TB (t : AddCircle (1 : ℝ))‖ = ‖g t‖ := by
    intro t
    have hTB_eq : TB (t : AddCircle (1 : ℝ)) =
        Complex.exp (-2 * (Real.pi : ℂ) * I * (a0 : ℂ) * (t : ℂ)) * g t := by
      change (∑ n ∈ B, fourier (-(n : ℤ)) (t : AddCircle (1 : ℝ))) =
        Complex.exp (-2 * (Real.pi : ℂ) * I * (a0 : ℂ) * (t : ℂ)) *
          ∑ i ∈ idxSet, Complex.exp (-2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ) * (t : ℂ))
      rw [← hbij_B, Finset.sum_image (fun i1 _ i2 _ hij => hphi_inj hij), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [fourier_coe_apply, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hTB_eq, norm_mul]
    have hunit : ‖Complex.exp (-2 * (Real.pi : ℂ) * I * (a0 : ℂ) * (t : ℂ))‖ = 1 := by
      have : -2 * (Real.pi : ℂ) * I * (a0 : ℂ) * (t : ℂ) = (((-2 * Real.pi * (a0 : ℝ) * t : ℝ) : ℂ)) * I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_mul]
  have hg_per : ∀ (r : ℕ) (t : ℝ), g (t + (r : ℝ) / (k : ℝ)) = g t := by
    intro r t
    dsimp [g]
    apply Finset.sum_congr rfl
    intro i _
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have harg : -2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ) * ((t + (r : ℝ) / (k : ℝ) : ℝ) : ℂ) =
        -2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ) * (t : ℂ) +
          ((-(i * r : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
      push_cast; field_simp [hkC]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- Expand G(t) = (g t)^j as a Fourier polynomial with coefficients cSum r
  let G (t : ℝ) : ℂ :=
    ∑ r ∈ Finset.range Rmax, (cSum r : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * I * ((r * k : ℕ) : ℂ) * (t : ℂ))
  let G' (t : ℝ) : ℂ :=
    ∑ r ∈ Finset.range Rmax,
      ((-2 * (Real.pi : ℂ) * I * ((r * k : ℕ) : ℂ)) * (cSum r : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * I * ((r * k : ℕ) : ℂ) * (t : ℂ))
  have hG_eq_pow : ∀ t : ℝ, G t = (g t) ^ j := by
    intro t
    have hpow : (g t) ^ j =
        ∑ f ∈ FIdx, ∏ u : Fin j, Complex.exp (-2 * (Real.pi : ℂ) * I * ((f u * k : ℕ) : ℂ) * (t : ℂ)) := by
      dsimp [g, FIdx]
      have hpc : (∑ i ∈ idxSet, Complex.exp (-2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ) * (t : ℂ))) ^ j =
          ∏ _u : Fin j, ∑ i ∈ idxSet, Complex.exp (-2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ) * (t : ℂ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hpc]
      exact Finset.prod_univ_sum (t := fun _ : Fin j => idxSet) (f := fun (_ : Fin j) (i : ℕ) =>
        Complex.exp (-2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ) * (t : ℂ)))
    rw [hpow]
    have hprod_exp : ∀ f : Fin j → ℕ,
        (∏ u : Fin j, Complex.exp (-2 * (Real.pi : ℂ) * I * ((f u * k : ℕ) : ℂ) * (t : ℂ))) =
          Complex.exp (-2 * (Real.pi : ℂ) * I * (((∑ u : Fin j, f u) * k : ℕ) : ℂ) * (t : ℂ)) := by
      intro f
      rw [← Complex.exp_sum]
      congr 1
      have hfac : ∀ u : Fin j,
          -2 * (Real.pi : ℂ) * I * ((f u * k : ℕ) : ℂ) * (t : ℂ) =
            (-2 * (Real.pi : ℂ) * I * (k : ℂ) * (t : ℂ)) * (f u : ℂ) := by
        intro u; push_cast; ring
      simp_rw [hfac, ← Finset.mul_sum]
      push_cast; ring
    simp_rw [hprod_exp]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_Rmax]
    apply Finset.sum_congr rfl
    intro r _
    have hconst : ∀ f ∈ FIdx.filter (fun f => ∑ u : Fin j, f u = r),
        Complex.exp (-2 * (Real.pi : ℂ) * I * (((∑ u : Fin j, f u) * k : ℕ) : ℂ) * (t : ℂ)) =
          Complex.exp (-2 * (Real.pi : ℂ) * I * ((r * k : ℕ) : ℂ) * (t : ℂ)) := by
      intro f hf; rw [(Finset.mem_filter.mp hf).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (G' t) t := by
    intro t
    apply HasDerivAt.fun_sum
    intro r _
    let ω : ℂ := -2 * (Real.pi : ℂ) * I * ((r * k : ℕ) : ℂ)
    have h1 : HasDerivAt (fun s : ℝ => ω * (s : ℂ)) ω t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ω
    have h2 : HasDerivAt (fun s : ℝ => (cSum r : ℂ) * Complex.exp (ω * (s : ℂ)))
        ((cSum r : ℂ) * (Complex.exp (ω * (t : ℂ)) * ω)) t :=
      (h1.cexp).const_mul (cSum r : ℂ)
    convert h2 using 1
    dsimp [ω]; ring
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG_deriv t).continuousAt
  have hG'_cont : Continuous G' :=
    b7_continuous_sum (Finset.range Rmax) _ fun r _ =>
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hG_L2 : (∫ t in (0 : ℝ)..(1 / (k : ℝ)), ‖G t‖ ^ 2) = Ej / (k : ℝ) := by
    have h1 := b7_parseval_on_period k hk (Finset.range Rmax) (fun r => (cSum r : ℂ))
    change (∫ t in (0 : ℝ)..(1 / (k : ℝ)), ‖G t‖ ^ 2) = _ at h1
    rw [h1]
    simp only [Complex.norm_natCast]
    rw [← hEj_eq_cSq]; ring
  have hG'_L2 : (∫ t in (0 : ℝ)..(1 / (k : ℝ)), ‖G' t‖ ^ 2) ≤
      (2 * Real.pi * (j : ℝ) * h) ^ 2 * (Ej / (k : ℝ)) := by
    have h1 := b7_parseval_on_period k hk (Finset.range Rmax)
      (fun r => (-2 * (Real.pi : ℂ) * I * ((r * k : ℕ) : ℂ)) * (cSum r : ℂ))
    change (∫ t in (0 : ℝ)..(1 / (k : ℝ)), ‖G' t‖ ^ 2) = _ at h1
    rw [h1]
    have hsum_le : (∑ r ∈ Finset.range Rmax,
        ‖(-2 * (Real.pi : ℂ) * I * ((r * k : ℕ) : ℂ)) * (cSum r : ℂ)‖ ^ 2) ≤
        (2 * Real.pi * (j : ℝ) * h) ^ 2 * Ej := by
      rw [hEj_eq_cSq, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r hr
      have hr_lt : r < Rmax := Finset.mem_range.mp hr
      have hrk_le : ((r * k : ℕ) : ℝ) ≤ (j : ℝ) * h := by
        have hnat : r * k ≤ j * ((m - 1) * k) := by
          have : r ≤ j * (m - 1) := by dsimp [Rmax] at hr_lt; omega
          calc
            r * k ≤ (j * (m - 1)) * k := Nat.mul_le_mul_right k this
            _ = j * ((m - 1) * k) := Nat.mul_assoc j (m - 1) k
        dsimp [h]; exact_mod_cast hnat
      have hnorm : ‖(-2 * (Real.pi : ℂ) * I * ((r * k : ℕ) : ℂ)) * (cSum r : ℂ)‖ =
          (2 * Real.pi * ((r * k : ℕ) : ℝ)) * (cSum r : ℝ) := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
          Complex.norm_natCast, Complex.norm_natCast]
      rw [hnorm, mul_pow]
      have hfac : (2 * Real.pi * ((r * k : ℕ) : ℝ)) ^ 2 ≤ (2 * Real.pi * (j : ℝ) * h) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos]) 2
      exact mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
    calc
      1 / (k : ℝ) * ∑ r ∈ Finset.range Rmax,
          ‖(-2 * (Real.pi : ℂ) * I * ((r * k : ℕ) : ℂ)) * (cSum r : ℂ)‖ ^ 2
          ≤ 1 / (k : ℝ) * ((2 * Real.pi * (j : ℝ) * h) ^ 2 * Ej) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (2 * Real.pi * (j : ℝ) * h) ^ 2 * (Ej / (k : ℝ)) := by ring
  let S_i (i : ℕ) : ℝ :=
    h * (∫ t in ((i : ℝ) / h)..(((i + 1 : ℕ) : ℝ) / h), ‖G t‖ ^ 2) +
      2 * (∫ t in ((i : ℝ) / h)..(((i + 1 : ℕ) : ℝ) / h), ‖G' t‖ * ‖G t‖)
  have hS_i_bound : ∀ i ∈ Finset.range (m - 1), ∀ t ∈ Set.Icc ((i : ℝ) / h) (((i + 1 : ℕ) : ℝ) / h),
      ‖g t‖ ^ 2 ≤ (S_i i) ^ (1 / (j : ℝ)) := by
    intro i _ t ht
    have hlt : (i : ℝ) / h < ((i + 1 : ℕ) : ℝ) / h := by
      apply div_lt_div_of_pos_right _ hh_pos; push_cast; linarith
    have hsob := b7_sobolev_interval hlt G G' hG_deriv hG'_cont ht
    have hwidth : ((i + 1 : ℕ) : ℝ) / h - (i : ℝ) / h = 1 / h := by
      push_cast; field_simp [hh_pos.ne']; ring
    rw [hwidth, one_div_one_div] at hsob
    have hGnorm : ‖G t‖ ^ 2 = (‖g t‖ ^ 2) ^ j := by
      rw [hG_eq_pow, norm_pow, ← pow_mul, mul_comm, pow_mul]
    rw [hGnorm] at hsob
    have hrp := Real.rpow_le_rpow (by positivity) hsob (show (0 : ℝ) ≤ 1 / (j : ℝ) by positivity)
    have hl : ((‖g t‖ ^ 2) ^ j) ^ (1 / (j : ℝ)) = ‖g t‖ ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg _),
        mul_one_div_cancel hj_pos.ne', Real.rpow_one]
    rwa [hl] at hrp
  have hS_i_nn : ∀ i ∈ Finset.range (m - 1), 0 ≤ S_i i := by
    intro i _
    have hlt : (i : ℝ) / h < ((i + 1 : ℕ) : ℝ) / h :=
      div_lt_div_of_pos_right (by push_cast; linarith) hh_pos
    have hsob := b7_sobolev_interval hlt G G' hG_deriv hG'_cont
      (x := (i : ℝ) / h) ⟨le_rfl, hlt.le⟩
    have hwidth : ((i + 1 : ℕ) : ℝ) / h - (i : ℝ) / h = 1 / h := by
      push_cast; field_simp [hh_pos.ne']; ring
    rw [hwidth, one_div_one_div] at hsob
    exact (sq_nonneg _).trans hsob
  have hsum_Si : (∑ i ∈ Finset.range (m - 1), S_i i) ≤ (1 + 4 * Real.pi) ^ j * (m : ℝ) * Ej := by
    have htel : ∀ f : ℝ → ℝ, Continuous f →
        (∑ i ∈ Finset.range (m - 1), ∫ t in ((i : ℝ) / h)..(((i + 1 : ℕ) : ℝ) / h), f t) =
          ∫ t in (0 : ℝ)..(1 / (k : ℝ)), f t := by
      intro f hf
      have hgen : ∀ r : ℕ,
          (∑ i ∈ Finset.range r, ∫ t in ((i : ℝ) / h)..(((i + 1 : ℕ) : ℝ) / h), f t) =
            ∫ t in (0 : ℝ)..((r : ℝ) / h), f t := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, ih, intervalIntegral.integral_add_adjacent_intervals
            (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
      rw [hgen (m - 1)]
      have hend : ((m - 1 : ℕ) : ℝ) / h = 1 / (k : ℝ) := by
        dsimp [h]; push_cast; field_simp [hk_pos.ne', hm1_pos.ne']
      rw [hend]
    have hsum_eq : (∑ i ∈ Finset.range (m - 1), S_i i) =
        h * (∫ t in (0 : ℝ)..(1 / (k : ℝ)), ‖G t‖ ^ 2) +
          2 * (∫ t in (0 : ℝ)..(1 / (k : ℝ)), ‖G' t‖ * ‖G t‖) := by
      dsimp [S_i]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        htel (fun t => ‖G t‖ ^ 2) (hG_cont.norm.pow 2),
        htel (fun t => ‖G' t‖ * ‖G t‖) (hG'_cont.norm.mul hG_cont.norm)]
    rw [hsum_eq, hG_L2]
    have hcs_G := b7_cauchy_schwarz_interval (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
      hG'_cont.norm hG_cont.norm
    rw [hG_L2] at hcs_G
    have hprod_le : (∫ t in (0 : ℝ)..(1 / (k : ℝ)), ‖G' t‖ * ‖G t‖) ≤
        2 * Real.pi * (j : ℝ) * h * (Ej / (k : ℝ)) := by
      have hsq_le : (∫ t in (0 : ℝ)..(1 / (k : ℝ)), ‖G' t‖ * ‖G t‖) ^ 2 ≤
          (2 * Real.pi * (j : ℝ) * h * (Ej / (k : ℝ))) ^ 2 := by
        refine hcs_G.trans ?_
        have h1 := mul_le_mul_of_nonneg_right hG'_L2 (by positivity : 0 ≤ Ej / (k : ℝ))
        exact h1.trans_eq (by ring)
      exact (sq_le_sq₀ (intervalIntegral.integral_nonneg (by positivity) (fun _ _ => by positivity))
        (by positivity)).mp hsq_le
    have hhk : h / (k : ℝ) = ((m - 1 : ℕ) : ℝ) := by
      dsimp [h]; push_cast; field_simp [hk_pos.ne']
    have hm1_le_m : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have h1 : h * (Ej / (k : ℝ)) = ((m - 1 : ℕ) : ℝ) * Ej := by
      rw [← hhk]; ring
    have h2 : 2 * Real.pi * (j : ℝ) * h * (Ej / (k : ℝ)) = 2 * Real.pi * (j : ℝ) * ((m - 1 : ℕ) : ℝ) * Ej := by
      rw [← hhk]; ring
    rw [h1]
    rw [h2] at hprod_le
    have hbern : 1 + 4 * Real.pi * (j : ℝ) ≤ (1 + 4 * Real.pi) ^ j := by
      have h1 := one_add_mul_le_pow (by linarith [Real.pi_pos] : (-2 : ℝ) ≤ 4 * Real.pi) j
      linarith
    have hmEj : ((m - 1 : ℕ) : ℝ) * Ej ≤ (m : ℝ) * Ej :=
      mul_le_mul_of_nonneg_right hm1_le_m hEj_nn
    calc
      ((m - 1 : ℕ) : ℝ) * Ej + 2 * (∫ t in (0 : ℝ)..(1 / (k : ℝ)), ‖G' t‖ * ‖G t‖)
          ≤ ((m - 1 : ℕ) : ℝ) * Ej + 2 * (2 * Real.pi * (j : ℝ) * ((m - 1 : ℕ) : ℝ) * Ej) := by
            linarith
      _ = (1 + 4 * Real.pi * (j : ℝ)) * (((m - 1 : ℕ) : ℝ) * Ej) := by ring
      _ ≤ (1 + 4 * Real.pi) ^ j * ((m : ℝ) * Ej) :=
            mul_le_mul hbern hmEj (by positivity) (by positivity)
      _ = (1 + 4 * Real.pi) ^ j * (m : ℝ) * Ej := by ring
  -- Step D: partition [0, 1] into (r, i) subintervals, apply Holder + Lemma 7 + L2 bound
  have hDTB_sq :
      (∫ x, ‖DDiff N x * TB x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
        M0 * (1 + 4 * Real.pi) * N * (LVal N) ^ (1 + 1 / (j : ℝ)) *
          (m : ℝ) ^ (1 / (2 * (j : ℝ))) * Ej ^ (1 / (j : ℝ)) := by
    have hDTB_eq_int :
        (∫ x, ‖DDiff N x * TB x‖ ^ 2 ∂AddCircle.haarAddCircle) =
          ∫ t in (0 : ℝ)..1, ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 := by
      rw [← b7_intervalIntegral_eq_haar 0 (fun x : AddCircle (1 : ℝ) => ‖DDiff N x * TB x‖ ^ 2)]
      simp only [zero_add]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [norm_mul, mul_pow, hg_norm_eq]
    rw [hDTB_eq_int]
    have hD2_lift_int : ∀ a c : ℝ,
        IntervalIntegrable (fun t : ℝ => ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2) volume a c := by
      have hFc : Continuous (FSum N) :=
        GoldbachDensityCircle.series_continuous (GoldbachDensityCircle.mangoldtWeight_summable (by linarith))
      have hJ_meas : Measurable (JModel N) := by
        unfold JModel GoldbachDensityCircle.arcModel
        apply Finset.measurable_sum
        intro i _
        unfold GoldbachDensityCircle.arcTerm
        refine Measurable.ite ?_ ?_ measurable_const
        · exact measurableSet_le (GoldbachDensityCircle.measurable_arcCoordinate i).abs measurable_const
        · exact (GoldbachDensity.majorProfile_continuous hN0 i.1).measurable.comp
            (GoldbachDensityCircle.measurable_arcCoordinate i)
      obtain ⟨MF, hMF⟩ := (isCompact_univ (X := AddCircle (1 : ℝ))).exists_bound_of_continuousOn hFc.continuousOn
      let MJ : ℝ := ((GoldbachDensityCircle.majorArcIndices (QArc N)).card : ℝ) * N
      have hbdd : ∀ x : AddCircle (1 : ℝ), ‖DDiff N x‖ ^ 2 ≤ (max MF 0 + MJ) ^ 2 := by
        intro x
        have hJx : ‖JModel N x‖ ≤ MJ := by
          unfold JModel GoldbachDensityCircle.arcModel
          refine (norm_sum_le _ _).trans ?_
          calc
            ∑ i ∈ GoldbachDensityCircle.majorArcIndices (QArc N), ‖GoldbachDensityCircle.arcTerm N (PArc N) (GoldbachDensity.majorProfile N) i x‖
                ≤ ∑ _i ∈ GoldbachDensityCircle.majorArcIndices (QArc N), N := by
                  apply Finset.sum_le_sum
                  intro i hi
                  unfold GoldbachDensityCircle.arcTerm
                  split_ifs
                  · have hv_pos : 0 < i.1 := (GoldbachDensityCircle.mem_majorArcIndices.mp hi).1
                    have hφ1 : (1 : ℝ) ≤ (i.1.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hv_pos
                    have hw : N⁻¹ ≤ ‖wLap N (GoldbachDensityCircle.arcCoordinate i x)‖ := by
                      have hre := Complex.re_le_norm (wLap N (GoldbachDensityCircle.arcCoordinate i x))
                      simpa [wLap, Complex.mul_re, Complex.mul_im] using hre
                    unfold GoldbachDensity.majorProfile
                    rw [norm_div, norm_div, Complex.norm_natCast]
                    have h1 : ‖((ArithmeticFunction.moebius i.1 : ℤ) : ℂ)‖ / (i.1.totient : ℝ) ≤ 1 := by
                      rw [div_le_one (by linarith)]
                      exact (GoldbachDensity.norm_moebius_le i.1).trans hφ1
                    have h2 : (1 : ℝ) / ‖wLap N (GoldbachDensityCircle.arcCoordinate i x)‖ ≤ N := by
                      rw [div_le_iff₀ (lt_of_lt_of_le (inv_pos.mpr hN0) hw)]
                      have := mul_le_mul_of_nonneg_left hw hN0.le
                      rwa [mul_inv_cancel₀ hN0.ne'] at this
                    calc
                      ‖((ArithmeticFunction.moebius i.1 : ℤ) : ℂ)‖ / (i.1.totient : ℝ) / ‖wLap N (GoldbachDensityCircle.arcCoordinate i x)‖
                          ≤ 1 / ‖wLap N (GoldbachDensityCircle.arcCoordinate i x)‖ := by gcongr
                      _ ≤ N := h2
                  · rw [norm_zero]; linarith
            _ = MJ := by rw [Finset.sum_const, nsmul_eq_mul]
        have hstep : ‖DDiff N x‖ ≤ max MF 0 + MJ :=
          (norm_sub_le (FSum N x) (JModel N x)).trans
            (by linarith [(hMF x (Set.mem_univ _)).trans (le_max_left MF 0), hJx])
        exact pow_le_pow_left₀ (norm_nonneg _) hstep 2
      intro a c
      have : IsFiniteMeasure (volume.restrict (Set.uIoc a c)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      have hmeas : AEStronglyMeasurable (fun t : ℝ => ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2)
          (volume.restrict (Set.uIoc a c)) :=
        (((hFc.measurable.sub hJ_meas).norm.pow_const 2).comp
          (AddCircle.continuous_mk' (1 : ℝ)).measurable).aestronglyMeasurable
      exact intervalIntegrable_iff.mpr
        ((MeasureTheory.MemLp.of_bound hmeas ((max MF 0 + MJ) ^ 2)
          (Eventually.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbdd _)).integrable le_rfl)
    have hDTB_lift_int : ∀ a c : ℝ,
        IntervalIntegrable (fun t : ℝ => ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2) volume a c := by
      intro a c
      exact (hD2_lift_int a c).mul_continuousOn (hg_cont.norm.pow 2).continuousOn
    have hpart_gen : ∀ (φ : ℝ → ℝ), (∀ a c : ℝ, IntervalIntegrable φ volume a c) →
        (∫ t in (0 : ℝ)..1, φ t) =
          ∑ i ∈ Finset.range (m - 1), ∑ r ∈ Finset.range k,
            ∫ t in ((r : ℝ) / (k : ℝ) + (i : ℝ) / h)..((r : ℝ) / (k : ℝ) + ((i + 1 : ℕ) : ℝ) / h), φ t := by
      intro φ hφ
      have hp1 : (∫ t in (0 : ℝ)..1, φ t) =
          ∑ r ∈ Finset.range k, ∫ t in ((r : ℝ) / (k : ℝ))..(((r + 1 : ℕ) : ℝ) / (k : ℝ)), φ t := by
        have hgen : ∀ q : ℕ,
            (∑ r ∈ Finset.range q, ∫ t in ((r : ℝ) / (k : ℝ))..(((r + 1 : ℕ) : ℝ) / (k : ℝ)), φ t) =
              ∫ t in (0 : ℝ)..((q : ℝ) / (k : ℝ)), φ t := by
          intro q
          induction q with
          | zero => simp
          | succ q ih =>
            rw [Finset.sum_range_succ, ih,
              intervalIntegral.integral_add_adjacent_intervals (hφ _ _) (hφ _ _)]
        rw [hgen k, div_self hk_pos.ne']
      rw [hp1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      have hgen : ∀ q : ℕ,
          (∑ i ∈ Finset.range q,
            ∫ t in ((r : ℝ) / (k : ℝ) + (i : ℝ) / h)..((r : ℝ) / (k : ℝ) + ((i + 1 : ℕ) : ℝ) / h), φ t) =
            ∫ t in ((r : ℝ) / (k : ℝ))..((r : ℝ) / (k : ℝ) + (q : ℝ) / h), φ t := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Finset.sum_range_succ, ih,
            intervalIntegral.integral_add_adjacent_intervals (hφ _ _) (hφ _ _)]
      rw [hgen (m - 1)]
      have hend : (r : ℝ) / (k : ℝ) + ((m - 1 : ℕ) : ℝ) / h = ((r + 1 : ℕ) : ℝ) / (k : ℝ) := by
        dsimp [h]; push_cast; field_simp [hk_pos.ne', hm1_pos.ne']
      rw [hend]
    let D_i (i : ℕ) : ℝ :=
      ∑ r ∈ Finset.range k,
        ∫ t in ((r : ℝ) / (k : ℝ) + (i : ℝ) / h)..((r : ℝ) / (k : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
          ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2
    have hD_i_nn : ∀ i ∈ Finset.range (m - 1), 0 ≤ D_i i := by
      intro i _
      apply Finset.sum_nonneg
      intro r _
      have hle : (r : ℝ) / (k : ℝ) + (i : ℝ) / h ≤ (r : ℝ) / (k : ℝ) + ((i + 1 : ℕ) : ℝ) / h := by
        have : (i : ℝ) / h ≤ ((i + 1 : ℕ) : ℝ) / h :=
          div_le_div_of_nonneg_right (by push_cast; linarith) hh_pos.le
        linarith
      exact intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _
    have hD_i_sum : (∑ i ∈ Finset.range (m - 1), D_i i) ≤ M0 * N * LVal N := by
      have heq : (∑ i ∈ Finset.range (m - 1), D_i i) =
          ∫ x : AddCircle (1 : ℝ), ‖DDiff N x‖ ^ 2 ∂AddCircle.haarAddCircle := by
        rw [← hpart_gen _ hD2_lift_int, ← b7_intervalIntegral_eq_haar 0 (fun x => ‖DDiff N x‖ ^ 2)]
        simp only [zero_add]
      rw [heq]
      exact hDDiff_L2.trans (by
        have h1 : M_sum ≤ M0 := le_max_left _ _
        gcongr)
    let D_max : ℝ := M0 * N * (LVal N) ^ 2 / Real.sqrt (m : ℝ)
    have hD_max_pos : 0 < D_max := by dsimp [D_max]; positivity
    have hD_i_le_max : ∀ i ∈ Finset.range (m - 1), D_i i ≤ D_max := by
      intro i _
      let β : ℝ := (i : ℝ) / h + 1 / (2 * h)
      have hsub_r : ∀ r ∈ Finset.range k,
          (∫ t in ((r : ℝ) / (k : ℝ) + (i : ℝ) / h)..((r : ℝ) / (k : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
            ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2) ≤
          ∫ s in (-1 / h)..(1 / h), ‖DDiff N ((β + (r : ℝ) / (k : ℝ) + s : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
        intro r _
        have hcomp := intervalIntegral.integral_comp_add_left
          (f := fun t => ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2) (β + (r : ℝ) / (k : ℝ))
          (a := -(1 / (2 * h))) (b := 1 / (2 * h))
        have hlo_eq : β + (r : ℝ) / (k : ℝ) + -(1 / (2 * h)) = (r : ℝ) / (k : ℝ) + (i : ℝ) / h := by
          dsimp [β]; ring
        have hhi_eq : β + (r : ℝ) / (k : ℝ) + 1 / (2 * h) = (r : ℝ) / (k : ℝ) + ((i + 1 : ℕ) : ℝ) / h := by
          dsimp [β]; push_cast; field_simp [hh_pos.ne']; ring
        rw [hlo_eq, hhi_eq] at hcomp
        rw [← hcomp]
        have h1 : -(1 / (2 * h)) ≤ 1 / (2 * h) := by
          have : 0 ≤ 1 / (2 * h) := by positivity
          linarith
        have h2 : -1 / h ≤ -(1 / (2 * h)) := by
          have : 1 / (2 * h) ≤ 1 / h := by
            rw [div_le_div_iff₀ (by positivity) hh_pos]; linarith
          rw [neg_div]; linarith
        have h3 : 1 / (2 * h) ≤ 1 / h := by
          rw [div_le_div_iff₀ (by positivity) hh_pos]; linarith
        rw [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le (by linarith)]
        have hint : IntegrableOn (fun s => ‖DDiff N ((β + (r : ℝ) / (k : ℝ) + s : ℝ) : AddCircle (1 : ℝ))‖ ^ 2)
            (Set.Ioc (-1 / h) (1 / h)) volume := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
          simpa [add_sub_cancel_left] using
            (hD2_lift_int (β + (r : ℝ) / (k : ℝ) + (-1 / h)) (β + (r : ℝ) / (k : ℝ) + (1 / h))).comp_add_left
              (β + (r : ℝ) / (k : ℝ))
        exact setIntegral_mono_set hint (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall fun s hs => ⟨lt_of_le_of_lt h2 hs.1, hs.2.trans h3⟩)
      have hsqrt_kh : Real.sqrt ((k : ℝ) / h) ≤ Real.sqrt 2 / Real.sqrt (m : ℝ) := by
        have hdiv : (k : ℝ) / h ≤ 2 / (m : ℝ) := by
          have heq : (k : ℝ) / h = 1 / ((m - 1 : ℕ) : ℝ) := by
            dsimp [h]; push_cast; field_simp [hk_pos.ne', hm1_pos.ne']
          rw [heq, div_le_div_iff₀ hm1_pos hm_pos]
          have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        calc
          Real.sqrt ((k : ℝ) / h) ≤ Real.sqrt (2 / (m : ℝ)) := Real.sqrt_le_sqrt hdiv
          _ = Real.sqrt 2 / Real.sqrt (m : ℝ) := Real.sqrt_div (by norm_num) (m : ℝ)
      have h1 := (Finset.sum_le_sum hsub_r).trans (hGrid N h β k hN hk hk_le_h hh_le_N)
      calc
        D_i i ≤ C7 * N * Real.sqrt ((k : ℝ) / h) * (LVal N) ^ 2 := h1
        _ ≤ C7 * N * (Real.sqrt 2 / Real.sqrt (m : ℝ)) * (LVal N) ^ 2 := by gcongr
        _ = M_max * N * (LVal N) ^ 2 / Real.sqrt (m : ℝ) := by dsimp [M_max]; ring
        _ ≤ D_max := by
              dsimp [D_max]
              have hMle : M_max ≤ M0 := le_max_right _ _
              gcongr
    have hpull_S :
        (∫ t in (0 : ℝ)..1, ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2) ≤
          ∑ i ∈ Finset.range (m - 1), D_i i * (S_i i) ^ (1 / (j : ℝ)) := by
      rw [hpart_gen _ hDTB_lift_int]
      apply Finset.sum_le_sum
      intro i hi
      dsimp [D_i]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro r _
      rw [← intervalIntegral.integral_mul_const]
      have hle : (r : ℝ) / (k : ℝ) + (i : ℝ) / h ≤ (r : ℝ) / (k : ℝ) + ((i + 1 : ℕ) : ℝ) / h := by
        have : (i : ℝ) / h ≤ ((i + 1 : ℕ) : ℝ) / h :=
          div_le_div_of_nonneg_right (by push_cast; linarith) hh_pos.le
        linarith
      apply intervalIntegral.integral_mono_on hle (hDTB_lift_int _ _) ((hD2_lift_int _ _).mul_const _)
      intro t ht
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hshift : t = (t - (r : ℝ) / (k : ℝ)) + (r : ℝ) / (k : ℝ) := by ring
      have hmem : t - (r : ℝ) / (k : ℝ) ∈ Set.Icc ((i : ℝ) / h) (((i + 1 : ℕ) : ℝ) / h) :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [hshift, hg_per r]
      exact hS_i_bound i hi _ hmem
    have hholder := b7_holder_sum (Finset.range (m - 1)) D_i S_i j hj hD_i_nn hS_i_nn
    have hjm1_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
    have hD_p_sum :
        (∑ i ∈ Finset.range (m - 1), (D_i i) ^ ((j : ℝ) / ((j : ℝ) - 1))) ≤
          (M0 * N * LVal N) * D_max ^ (1 / ((j : ℝ) - 1)) := by
      have hterm : ∀ i ∈ Finset.range (m - 1),
          (D_i i) ^ ((j : ℝ) / ((j : ℝ) - 1)) ≤ D_i i * D_max ^ (1 / ((j : ℝ) - 1)) := by
        intro i hi
        by_cases h0 : D_i i = 0
        · rw [h0, Real.zero_rpow (by positivity), zero_mul]
        · have hpos : 0 < D_i i := lt_of_le_of_ne (hD_i_nn i hi) (Ne.symm h0)
          have hexp : (j : ℝ) / ((j : ℝ) - 1) = 1 + 1 / ((j : ℝ) - 1) := by
            field_simp [hjm1_pos.ne']; ring
          rw [hexp, Real.rpow_add hpos, Real.rpow_one]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hpos.le (hD_i_le_max i hi) (by positivity)) hpos.le
      calc
        (∑ i ∈ Finset.range (m - 1), (D_i i) ^ ((j : ℝ) / ((j : ℝ) - 1)))
            ≤ ∑ i ∈ Finset.range (m - 1), D_i i * D_max ^ (1 / ((j : ℝ) - 1)) :=
              Finset.sum_le_sum hterm
        _ = (∑ i ∈ Finset.range (m - 1), D_i i) * D_max ^ (1 / ((j : ℝ) - 1)) :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ (M0 * N * LVal N) * D_max ^ (1 / ((j : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_right hD_i_sum (by positivity)
    have hw1_nn : 0 ≤ 1 - 1 / (j : ℝ) := by
      have : 1 / (j : ℝ) ≤ 1 := (div_le_one hj_pos).mpr (by linarith)
      linarith
    have hD_factor :
        (∑ i ∈ Finset.range (m - 1), (D_i i) ^ ((j : ℝ) / ((j : ℝ) - 1))) ^ (1 - 1 / (j : ℝ)) ≤
          M0 * N * (LVal N) ^ (1 + 1 / (j : ℝ)) * (m : ℝ) ^ (-(1 / (2 * (j : ℝ)))) := by
      have h1 := Real.rpow_le_rpow
        (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hD_i_nn i hi) _) hD_p_sum hw1_nn
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hD_max_pos.le] at h1
      have hexp1 : 1 / ((j : ℝ) - 1) * (1 - 1 / (j : ℝ)) = 1 / (j : ℝ) := by
        field_simp [hj_pos.ne', hjm1_pos.ne']
      rw [hexp1] at h1
      have hsimp : (M0 * N * LVal N) ^ (1 - 1 / (j : ℝ)) * D_max ^ (1 / (j : ℝ)) =
          M0 * N * (LVal N) ^ (1 + 1 / (j : ℝ)) * (m : ℝ) ^ (-(1 / (2 * (j : ℝ)))) := by
        have hM0N_pos : 0 < M0 * N := by positivity
        have hL_pos : 0 < LVal N := by linarith
        dsimp [D_max]
        rw [Real.div_rpow (by positivity) (Real.sqrt_nonneg _),
          Real.mul_rpow hM0N_pos.le hL_pos.le,
          Real.mul_rpow hM0N_pos.le (sq_nonneg _),
          ← Real.rpow_natCast (LVal N) 2, ← Real.rpow_mul hL_pos.le,
          Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le]
        have hMN : (M0 * N) ^ (1 - 1 / (j : ℝ)) * (M0 * N) ^ (1 / (j : ℝ)) = M0 * N := by
          rw [← Real.rpow_add hM0N_pos, sub_add_cancel, Real.rpow_one]
        have hL : (LVal N) ^ (1 - 1 / (j : ℝ)) * (LVal N) ^ ((2 : ℝ) * (1 / (j : ℝ))) =
            (LVal N) ^ (1 + 1 / (j : ℝ)) := by
          rw [← Real.rpow_add hL_pos]; congr 1; ring
        have hm_inv : ((m : ℝ) ^ ((1 / 2 : ℝ) * (1 / (j : ℝ))))⁻¹ = (m : ℝ) ^ (-(1 / (2 * (j : ℝ)))) := by
          rw [← Real.rpow_neg hm_pos.le]; congr 1; ring
        calc
          ((M0 * N) ^ (1 - 1 / (j : ℝ)) * (LVal N) ^ (1 - 1 / (j : ℝ))) *
              (((M0 * N) ^ (1 / (j : ℝ)) * (LVal N) ^ ((2 : ℕ) * (1 / (j : ℝ)))) /
                (m : ℝ) ^ ((1 / 2 : ℝ) * (1 / (j : ℝ))))
              = ((M0 * N) ^ (1 - 1 / (j : ℝ)) * (M0 * N) ^ (1 / (j : ℝ))) *
                  ((LVal N) ^ (1 - 1 / (j : ℝ)) * (LVal N) ^ ((2 : ℝ) * (1 / (j : ℝ)))) *
                  ((m : ℝ) ^ ((1 / 2 : ℝ) * (1 / (j : ℝ))))⁻¹ := by push_cast; ring
          _ = M0 * N * (LVal N) ^ (1 + 1 / (j : ℝ)) * (m : ℝ) ^ (-(1 / (2 * (j : ℝ)))) := by
                rw [hMN, hL, hm_inv]
      rwa [hsimp] at h1
    have hS_factor :
        (∑ i ∈ Finset.range (m - 1), S_i i) ^ (1 / (j : ℝ)) ≤
          (1 + 4 * Real.pi) * (m : ℝ) ^ (1 / (j : ℝ)) * Ej ^ (1 / (j : ℝ)) := by
      have h1 := Real.rpow_le_rpow (Finset.sum_nonneg hS_i_nn) hsum_Si
        (show (0 : ℝ) ≤ 1 / (j : ℝ) by positivity)
      rw [Real.mul_rpow (by positivity) hEj_nn,
        Real.mul_rpow (by positivity) hm_pos.le,
        ← Real.rpow_natCast (1 + 4 * Real.pi) j,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + 4 * Real.pi),
        mul_one_div_cancel hj_pos.ne', Real.rpow_one] at h1
      exact h1
    have hm_combine :
        (m : ℝ) ^ (-(1 / (2 * (j : ℝ)))) * (m : ℝ) ^ (1 / (j : ℝ)) = (m : ℝ) ^ (1 / (2 * (j : ℝ))) := by
      rw [← Real.rpow_add hm_pos]
      congr 1; field_simp [hj_pos.ne']; ring
    calc
      (∫ t in (0 : ℝ)..1, ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2)
          ≤ ∑ i ∈ Finset.range (m - 1), D_i i * (S_i i) ^ (1 / (j : ℝ)) := hpull_S
      _ ≤ (∑ i ∈ Finset.range (m - 1), (D_i i) ^ ((j : ℝ) / ((j : ℝ) - 1))) ^ (1 - 1 / (j : ℝ)) *
            (∑ i ∈ Finset.range (m - 1), S_i i) ^ (1 / (j : ℝ)) := hholder
      _ ≤ (M0 * N * (LVal N) ^ (1 + 1 / (j : ℝ)) * (m : ℝ) ^ (-(1 / (2 * (j : ℝ))))) *
            ((1 + 4 * Real.pi) * (m : ℝ) ^ (1 / (j : ℝ)) * Ej ^ (1 / (j : ℝ))) :=
            mul_le_mul hD_factor hS_factor
              (Real.rpow_nonneg (Finset.sum_nonneg hS_i_nn) _) (by positivity)
      _ = M0 * (1 + 4 * Real.pi) * N * (LVal N) ^ (1 + 1 / (j : ℝ)) *
            ((m : ℝ) ^ (-(1 / (2 * (j : ℝ)))) * (m : ℝ) ^ (1 / (j : ℝ))) * Ej ^ (1 / (j : ℝ)) := by ring
      _ = M0 * (1 + 4 * Real.pi) * N * (LVal N) ^ (1 + 1 / (j : ℝ)) *
            (m : ℝ) ^ (1 / (2 * (j : ℝ))) * Ej ^ (1 / (j : ℝ)) := by rw [hm_combine]
  -- Step E: combine and take square root
  have hcomb : ((Real.exp (-2) / 2) * ϑ * N * (b : ℝ)) ^ 2 ≤
      (M_sum * N * LVal N) *
        (M0 * (1 + 4 * Real.pi) * N * (LVal N) ^ (1 + 1 / (j : ℝ)) *
          (m : ℝ) ^ (1 / (2 * (j : ℝ))) * Ej ^ (1 / (j : ℝ))) := by
    have h1 := pow_le_pow_left₀ (by positivity) hsum_lb 2
    exact h1.trans (hCS_sq.trans (mul_le_mul hFJ_sq hDTB_sq
      (integral_nonneg fun _ => sq_nonneg _) (by positivity)))
  have hexp4 : (Real.exp (-2)) ^ 2 * Real.exp 4 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have hsq_b : (b : ℝ) ^ 2 ≤
      (C_main * (1 / ϑ) * Ej ^ (1 / (2 * (j : ℝ))) * (m : ℝ) ^ (1 / (4 * (j : ℝ))) *
        (LVal N) ^ (1 + 1 / (2 * (j : ℝ)))) ^ 2 := by
    have hL_pos : 0 < LVal N := by linarith
    have hscale := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 4 * Real.exp 4 / (ϑ ^ 2 * N ^ 2) by positivity)
    have hlhs : (4 * Real.exp 4 / (ϑ ^ 2 * N ^ 2)) * ((Real.exp (-2) / 2) * ϑ * N * (b : ℝ)) ^ 2 = (b : ℝ) ^ 2 := by
      have h1 : (4 * Real.exp 4 / (ϑ ^ 2 * N ^ 2)) * ((Real.exp (-2) / 2) * ϑ * N * (b : ℝ)) ^ 2 =
          ((Real.exp (-2)) ^ 2 * Real.exp 4) * (b : ℝ) ^ 2 := by
        field_simp [hϑ0.ne', hN0.ne']; ring
      rw [h1, hexp4, one_mul]
    have hCmain_sq : C_main ^ 2 = 4 * Real.exp 4 * M_sum * M0 * (1 + 4 * Real.pi) :=
      Real.sq_sqrt (by positivity)
    have hEj_sq : (Ej ^ (1 / (2 * (j : ℝ)))) ^ 2 = Ej ^ (1 / (j : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hEj_nn]
      congr 1; push_cast; field_simp [hj_pos.ne']
    have hm_sq : ((m : ℝ) ^ (1 / (4 * (j : ℝ)))) ^ 2 = (m : ℝ) ^ (1 / (2 * (j : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
      congr 1; push_cast; field_simp [hj_pos.ne']; ring
    have hL_sq : ((LVal N) ^ (1 + 1 / (2 * (j : ℝ)))) ^ 2 = (LVal N) * (LVal N) ^ (1 + 1 / (j : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
      conv_rhs => arg 1; rw [← Real.rpow_one (LVal N)]
      rw [← Real.rpow_add hL_pos]
      congr 1; push_cast; field_simp [hj_pos.ne']; ring
    have hrhs : (4 * Real.exp 4 / (ϑ ^ 2 * N ^ 2)) * ((M_sum * N * LVal N) *
        (M0 * (1 + 4 * Real.pi) * N * (LVal N) ^ (1 + 1 / (j : ℝ)) *
          (m : ℝ) ^ (1 / (2 * (j : ℝ))) * Ej ^ (1 / (j : ℝ)))) =
        (C_main * (1 / ϑ) * Ej ^ (1 / (2 * (j : ℝ))) * (m : ℝ) ^ (1 / (4 * (j : ℝ))) *
          (LVal N) ^ (1 + 1 / (2 * (j : ℝ)))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hCmain_sq, hEj_sq, hm_sq, hL_sq]
      field_simp [hϑ0.ne', hN0.ne']
    linarith [hscale, hlhs, hrhs]
  have hb_le_Cmain : (b : ℝ) ≤
      C_main * (1 / ϑ) * Ej ^ (1 / (2 * (j : ℝ))) * (m : ℝ) ^ (1 / (4 * (j : ℝ))) *
        (LVal N) ^ (1 + 1 / (2 * (j : ℝ))) :=
    (sq_le_sq₀ hb_pos.le (by positivity)).mp hsq_b
  have hCmain_le : C_main ≤ C6 := (le_max_right 1 C_main).trans (le_max_left _ _)
  change (b : ℝ) ≤ C6 * (1 / ϑ) * Ej ^ (1 / (2 * (j : ℝ))) * (m : ℝ) ^ (1 / (4 * (j : ℝ))) *
    (LVal N) ^ (1 + 1 / (2 * (j : ℝ)))
  exact hb_le_Cmain.trans (by gcongr)

end KCDevAdd

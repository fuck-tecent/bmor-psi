import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.FiniteSingularProductLower
import Conjectures.Goldbach.RhSchoenfeldPiAssembly
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.KcDeviationMultipleOfEven.P0
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B1
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B2
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B4
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B3d
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B5
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B6

namespace KCDevMult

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
    have hint : Integrable (fun x => (t ^ 2) * (u x) ^ 2 + (2 * t) * (u x * v x) + (v x) ^ 2)
        AddCircle.haarAddCircle :=
      ((hu2.const_mul (t ^ 2)).add (huv.const_mul (2 * t))).add hv2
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
        have hpos : 0 < -(2 * B) := by linarith
        have heq : 2 * B * ((C + 1) / (-(2 * B))) = -(C + 1) := by field_simp [show -(2 * B) ≠ 0 by linarith]
        rw [heq] at this; linarith
      · have := hlin (-(C + 1) / (2 * B))
        have hpos : 0 < 2 * B := by linarith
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

set_option maxHeartbeats 2000000 in
theorem lemma17_neg_dev_bound :
    ∃ C6 : ℝ, 1 ≤ C6 ∧ ∀ (N : ℝ) (a0 k m : ℕ),
      9 ≤ N → 1 ≤ k → 2 ≤ m →
      let P := (Finset.range m).image (fun i => a0 + i * k)
      (∀ n ∈ P, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) →
      ((negDevSet N P).card : ℝ) ≤ C6 * Real.sqrt (m : ℝ) * (LVal N) ^ 3 := by
  obtain ⟨CF, hCF, hF2⟩ := FSum_l2_bound
  obtain ⟨CJ, hCJ, hJ2⟩ := JModel_l2_bound
  obtain ⟨Cdisc, hCdisc, hDisc⟩ := lemma16_coeff_discrepancy
  obtain ⟨C7, hC7, hGrid⟩ := lemma7_translated_grid
  let M_thr : ℝ := 4 * Real.exp 2 * Cdisc
  have hM_thr_ge1 : 1 ≤ M_thr := by
    dsimp [M_thr]
    have h1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    nlinarith
  let N2 : ℝ := max 9 (M_thr ^ 3 + 1)
  have hN2_ge9 : 9 ≤ N2 := le_max_left _ _
  let C_main : ℝ := 32 * Real.exp 4 * (CF + CJ) * (C7 * Real.sqrt 2 * (1 + 4 * Real.pi))
  let C6 : ℝ := max (max 1 C_main) (Real.sqrt (N2 + 1))
  refine ⟨C6, (le_max_left 1 C_main).trans (le_max_left _ _), ?_⟩
  intro N a0 k m hN hk hm P hP_in
  let B := negDevSet N P
  let b : ℕ := B.card
  have hL_ge1 : 1 ≤ LVal N := by
    unfold LVal
    have h1 : Real.exp 1 < 27 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact (Real.log_lt_log (Real.exp_pos 1) (by linarith)).le
  have hL3_ge1 : 1 ≤ (LVal N) ^ 3 := one_le_pow₀ hL_ge1
  have hC6_ge1 : 1 ≤ C6 := (le_max_left 1 C_main).trans (le_max_left _ _)
  by_cases hb0 : b = 0
  · rw [show (B.card : ℝ) = 0 by exact_mod_cast hb0]; positivity
  by_cases hsmallN : N < N2
  · have hb_le_m : b ≤ m := (Finset.card_le_card (Finset.filter_subset _ _)).trans
      ((Finset.card_image_le).trans (by simp))
    have hm_le_N1 : (m : ℝ) ≤ N + 1 := by
      have ha0_mem : a0 ∈ P := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
      have hlast_mem : a0 + (m - 1) * k ∈ P := Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), rfl⟩
      have h1 := (hP_in a0 ha0_mem).1
      have h2 := (hP_in (a0 + (m - 1) * k) hlast_mem).2
      have hkm : (m - 1 : ℕ) ≤ (m - 1) * k := Nat.le_mul_of_pos_right _ (by omega)
      have hkmR : ((m - 1 : ℕ) : ℝ) ≤ (((m - 1) * k : ℕ) : ℝ) := by exact_mod_cast hkm
      push_cast at h2 hkmR
      have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      linarith
    have hsq_m : Real.sqrt (m : ℝ) ≤ Real.sqrt (N2 + 1) := Real.sqrt_le_sqrt (by linarith)
    have hb_le_sq : (b : ℝ) ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := by
      rw [Real.mul_self_sqrt (Nat.cast_nonneg m)]; exact_mod_cast hb_le_m
    have hsq_C6 : Real.sqrt (N2 + 1) ≤ C6 := le_max_right _ _
    calc
      (b : ℝ) ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := hb_le_sq
      _ ≤ Real.sqrt (N2 + 1) * Real.sqrt (m : ℝ) := mul_le_mul_of_nonneg_right hsq_m (Real.sqrt_nonneg _)
      _ ≤ C6 * Real.sqrt (m : ℝ) := mul_le_mul_of_nonneg_right hsq_C6 (Real.sqrt_nonneg _)
      _ ≤ C6 * Real.sqrt (m : ℝ) * (LVal N) ^ 3 := le_mul_of_one_le_right (by positivity) hL3_ge1
  push Not at hsmallN
  have hN0 : 0 < N := by linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb0
  have hdisc_small : Cdisc * N ^ (5 / 8 : ℝ) ≤ (Real.exp (-2) / 4) * N := by
    have hM3 : M_thr ^ 3 ≤ N := by
      have : M_thr ^ 3 + 1 ≤ N2 := le_max_right _ _
      linarith
    have hN38 : M_thr ≤ N ^ (3 / 8 : ℝ) := by
      have h1 : (M_thr ^ 3) ^ (3 / 8 : ℝ) ≤ N ^ (3 / 8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hM3 (by norm_num)
      have h2 : (M_thr ^ 3) ^ (3 / 8 : ℝ) = M_thr ^ (9 / 8 : ℝ) := by
        rw [← Real.rpow_natCast M_thr 3, ← Real.rpow_mul (by positivity)]; norm_num
      have h3 : M_thr ≤ M_thr ^ (9 / 8 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one M_thr]
        exact Real.rpow_le_rpow_of_exponent_le hM_thr_ge1 (by norm_num)
      linarith
    have hmul : Cdisc * N ^ (5 / 8 : ℝ) * (4 * Real.exp 2) ≤ N ^ (3 / 8 : ℝ) * N ^ (5 / 8 : ℝ) := by
      have : Cdisc * (4 * Real.exp 2) = M_thr := by dsimp [M_thr]; ring
      calc
        Cdisc * N ^ (5 / 8 : ℝ) * (4 * Real.exp 2) = M_thr * N ^ (5 / 8 : ℝ) := by rw [← this]; ring
        _ ≤ N ^ (3 / 8 : ℝ) * N ^ (5 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right hN38 (Real.rpow_nonneg hN0.le _)
    rw [← Real.rpow_add hN0, show (3 / 8 : ℝ) + 5 / 8 = 1 by norm_num, Real.rpow_one] at hmul
    have hexp_inv : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    rw [hexp_inv]
    have h4e : 0 < 4 * Real.exp 2 := by positivity
    have hdiv := (le_div_iff₀ h4e).mpr hmul
    linarith [show N / (4 * Real.exp 2) = (Real.exp 2)⁻¹ / 4 * N by field_simp]
  -- Step A: lower bound on Re of summed Fourier coefficients
  have hsum_lb : (Real.exp (-2) / 4) * N * (b : ℝ) ≤
      ‖∑ n ∈ B, fourierCoeff (fun x : AddCircle (1 : ℝ) => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ)‖ := by
    have hterm_re : ∀ n ∈ B,
        (Real.exp (-2) / 4) * N ≤
          (fourierCoeff (fun x : AddCircle (1 : ℝ) => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ)).re := by
      intro n hn
      obtain ⟨_, hnlo, hnhi, hneven, hndev⟩ := Finset.mem_filter.mp hn
      have hd := hDisc N n hN hnlo hnhi hneven
      have hre_le : |(fourierCoeff (fun x => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ)).re +
          Real.exp (-(n : ℝ) / N) * (RPrime n - (n : ℝ) * SSing n)| ≤ Cdisc * N ^ (5 / 8 : ℝ) := by
        have h := Complex.abs_re_le_norm (fourierCoeff (fun x => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ) +
          ((Real.exp (-(n : ℝ) / N) * (RPrime n - (n : ℝ) * SSing n) : ℝ) : ℂ))
        simpa only [Complex.add_re, Complex.ofReal_re] using h.trans hd
      have hre_lo := (abs_le.mp hre_le).1
      have hexp_ge : Real.exp (-2) ≤ Real.exp (-(n : ℝ) / N) :=
        Real.exp_le_exp.mpr (by rw [le_div_iff₀ hN0]; linarith)
      have hneg_ge : (1 / 2 : ℝ) * N ≤ -(RPrime n - (n : ℝ) * SSing n) := by linarith
      have hprod_ge : (Real.exp (-2) / 2) * N ≤ -(Real.exp (-(n : ℝ) / N) * (RPrime n - (n : ℝ) * SSing n)) := by
        have h1 : Real.exp (-2) * ((1 / 2 : ℝ) * N) ≤
            Real.exp (-(n : ℝ) / N) * (-(RPrime n - (n : ℝ) * SSing n)) :=
          mul_le_mul hexp_ge hneg_ge (by positivity) (Real.exp_pos _).le
        linarith
      linarith [hre_lo, hprod_ge, hdisc_small]
    have hsum_re : (Real.exp (-2) / 4) * N * (b : ℝ) ≤
        (∑ n ∈ B, fourierCoeff (fun x => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ)).re := by
      rw [Complex.re_sum]
      calc
        (Real.exp (-2) / 4) * N * (b : ℝ) = ∑ _n ∈ B, (Real.exp (-2) / 4) * N := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ n ∈ B, (fourierCoeff (fun x => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ)).re :=
          Finset.sum_le_sum hterm_re
    exact hsum_re.trans (Complex.re_le_norm _)
  -- Step B: Cauchy-Schwarz on AddCircle 1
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
      2 * (CF + CJ) * N * LVal N := by
    have hpt : ∀ x, ‖FSum N x + JModel N x‖ ^ 2 ≤ 2 * ‖FSum N x‖ ^ 2 + 2 * ‖JModel N x‖ ^ 2 := by
      intro x
      have h1 : ‖FSum N x + JModel N x‖ ≤ ‖FSum N x‖ + ‖JModel N x‖ := norm_add_le _ _
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖FSum N x‖ - ‖JModel N x‖)]
    have hint1 : Integrable (fun x => ‖FSum N x‖ ^ 2) AddCircle.haarAddCircle := hF_mem.norm.integrable_sq
    have hint2 : Integrable (fun x => ‖JModel N x‖ ^ 2) AddCircle.haarAddCircle := hJ_mem.norm.integrable_sq
    have hmono := integral_mono hSum_mem.norm.integrable_sq ((hint1.const_mul 2).fun_add (hint2.const_mul 2)) hpt
    rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2), integral_const_mul, integral_const_mul] at hmono
    linarith [hF2 N hN, hJ2 N hN]
  -- Step C: Sobolev bound on [0, 1/k]
  let h : ℝ := (((m - 1) * k : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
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
  let idxSet : Finset ℕ := (Finset.range m).filter (fun i => a0 + i * k ∈ B)
  have hidx_card : idxSet.card = b := by
    have hbij : idxSet.image (fun i => a0 + i * k) = B := by
      ext n
      simp only [Finset.mem_image, Finset.mem_filter, idxSet]
      constructor
      · rintro ⟨i, ⟨_, hiB⟩, rfl⟩; exact hiB
      · intro hnB
        have hnP : n ∈ P := (Finset.filter_subset _ _) hnB
        rcases Finset.mem_image.mp hnP with ⟨i, hi, rfl⟩
        exact ⟨i, ⟨hi, hnB⟩, rfl⟩
    change idxSet.card = B.card
    rw [← hbij, Finset.card_image_of_injective]
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (Nat.add_left_cancel hij)
  let g (t : ℝ) : ℂ := ∑ i ∈ idxSet, Complex.exp (-2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ) * (t : ℂ))
  let g' (t : ℝ) : ℂ :=
    ∑ i ∈ idxSet, (-2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ)) *
      Complex.exp (-2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ) * (t : ℂ))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    apply HasDerivAt.fun_sum
    intro i _
    let c_i : ℂ := -2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ)
    have h1 : HasDerivAt (fun s : ℝ => c_i * (s : ℂ)) c_i t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c_i
    simpa [c_i, mul_comm] using h1.cexp
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt
  have hg'_cont : Continuous g' :=
    b7_continuous_sum idxSet _ fun i _ =>
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hg_norm_eq : ∀ t : ℝ, ‖TB (t : AddCircle (1 : ℝ))‖ = ‖g t‖ := by
    intro t
    have hbij : B = idxSet.image (fun i => a0 + i * k) := by
      ext n; simp only [Finset.mem_image, Finset.mem_filter, idxSet]
      constructor
      · intro hnB
        rcases Finset.mem_image.mp ((Finset.filter_subset _ _) hnB) with ⟨i, hi, rfl⟩
        exact ⟨i, ⟨hi, hnB⟩, rfl⟩
      · rintro ⟨i, ⟨_, hiB⟩, rfl⟩; exact hiB
    have hTB_eq : TB (t : AddCircle (1 : ℝ)) =
        Complex.exp (-2 * (Real.pi : ℂ) * I * (a0 : ℂ) * (t : ℂ)) * g t := by
      change (∑ n ∈ B, fourier (-(n : ℤ)) (t : AddCircle (1 : ℝ))) =
        Complex.exp (-2 * (Real.pi : ℂ) * I * (a0 : ℂ) * (t : ℂ)) *
          ∑ i ∈ idxSet, Complex.exp (-2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ) * (t : ℂ))
      rw [hbij, Finset.sum_image (fun i _ j _ hij => Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel hij)),
        Finset.mul_sum]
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
  have hg_per : ∀ (j : ℕ) (t : ℝ), g (t + (j : ℝ) / (k : ℝ)) = g t := by
    intro j t
    dsimp [g]
    apply Finset.sum_congr rfl
    intro i _
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have harg : -2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ) * ((t + (j : ℝ) / (k : ℝ) : ℝ) : ℂ) =
        -2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ) * (t : ℂ) +
          ((-(i * j : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
      push_cast; field_simp [hkC]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hg_L2 : (∫ t in (0 : ℝ)..(1 / (k : ℝ)), ‖g t‖ ^ 2) = (b : ℝ) / (k : ℝ) := by
    have h := b7_parseval_on_period k hk idxSet (fun _ => 1)
    simp only [one_mul, norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hidx_card] at h
    simpa [g, one_div, inv_mul_eq_div] using h
  have hg'_L2 : (∫ t in (0 : ℝ)..(1 / (k : ℝ)), ‖g' t‖ ^ 2) ≤ (2 * Real.pi * h) ^ 2 * ((b : ℝ) / (k : ℝ)) := by
    have h1 := b7_parseval_on_period k hk idxSet (fun i => -2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ))
    change (∫ t in (0 : ℝ)..(1 / (k : ℝ)), ‖g' t‖ ^ 2) = _ at h1
    rw [h1]
    have hsum_le : (∑ i ∈ idxSet, ‖-2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ)‖ ^ 2) ≤
        (b : ℝ) * (2 * Real.pi * h) ^ 2 := by
      calc
        (∑ i ∈ idxSet, ‖-2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ)‖ ^ 2)
            ≤ ∑ _i ∈ idxSet, (2 * Real.pi * h) ^ 2 := by
              apply Finset.sum_le_sum
              intro i hi
              have hi_lt : i < m := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
              have hik_le : ((i * k : ℕ) : ℝ) ≤ h := by
                have : i * k ≤ (m - 1) * k := Nat.mul_le_mul_right k (by omega)
                dsimp [h]; exact_mod_cast this
              have hnorm : ‖-2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ)‖ = 2 * Real.pi * ((i * k : ℕ) : ℝ) := by
                rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_natCast]
              rw [hnorm]
              exact pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos]) 2
        _ = (b : ℝ) * (2 * Real.pi * h) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, hidx_card]
    calc
      1 / (k : ℝ) * ∑ i ∈ idxSet, ‖-2 * (Real.pi : ℂ) * I * ((i * k : ℕ) : ℂ)‖ ^ 2
          ≤ 1 / (k : ℝ) * ((b : ℝ) * (2 * Real.pi * h) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (2 * Real.pi * h) ^ 2 * ((b : ℝ) / (k : ℝ)) := by ring
  let S_i (i : ℕ) : ℝ :=
    h * (∫ t in ((i : ℝ) / h)..(((i + 1 : ℕ) : ℝ) / h), ‖g t‖ ^ 2) +
      2 * (∫ t in ((i : ℝ) / h)..(((i + 1 : ℕ) : ℝ) / h), ‖g' t‖ * ‖g t‖)
  have hS_i_bound : ∀ i ∈ Finset.range (m - 1), ∀ t ∈ Set.Icc ((i : ℝ) / h) (((i + 1 : ℕ) : ℝ) / h),
      ‖g t‖ ^ 2 ≤ S_i i := by
    intro i _ t ht
    have hlt : (i : ℝ) / h < ((i + 1 : ℕ) : ℝ) / h := by
      apply div_lt_div_of_pos_right _ hh_pos; push_cast; linarith
    have hsob := b7_sobolev_interval hlt g g' hg_deriv hg'_cont ht
    have hwidth : ((i + 1 : ℕ) : ℝ) / h - (i : ℝ) / h = 1 / h := by
      push_cast; field_simp [hh_pos.ne']; ring
    rw [hwidth, one_div_one_div] at hsob
    exact hsob
  have hsum_Si : (∑ i ∈ Finset.range (m - 1), S_i i) ≤ (1 + 4 * Real.pi) * (m : ℝ) * (b : ℝ) := by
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
        h * (∫ t in (0 : ℝ)..(1 / (k : ℝ)), ‖g t‖ ^ 2) +
          2 * (∫ t in (0 : ℝ)..(1 / (k : ℝ)), ‖g' t‖ * ‖g t‖) := by
      dsimp [S_i]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        htel (fun t => ‖g t‖ ^ 2) (hg_cont.norm.pow 2),
        htel (fun t => ‖g' t‖ * ‖g t‖) (hg'_cont.norm.mul hg_cont.norm)]
    rw [hsum_eq, hg_L2]
    have hcs_g := b7_cauchy_schwarz_interval (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
      hg'_cont.norm hg_cont.norm
    rw [hg_L2] at hcs_g
    have hprod_le : (∫ t in (0 : ℝ)..(1 / (k : ℝ)), ‖g' t‖ * ‖g t‖) ≤
        2 * Real.pi * h * ((b : ℝ) / (k : ℝ)) := by
      have hsq_le : (∫ t in (0 : ℝ)..(1 / (k : ℝ)), ‖g' t‖ * ‖g t‖) ^ 2 ≤
          (2 * Real.pi * h * ((b : ℝ) / (k : ℝ))) ^ 2 := by
        refine hcs_g.trans ?_
        have h1 := mul_le_mul_of_nonneg_right hg'_L2 (by positivity : 0 ≤ (b : ℝ) / (k : ℝ))
        exact h1.trans_eq (by ring)
      exact (sq_le_sq₀ (intervalIntegral.integral_nonneg (by positivity) (fun _ _ => by positivity))
        (by positivity)).mp hsq_le
    have hhk : h / (k : ℝ) = ((m - 1 : ℕ) : ℝ) := by
      dsimp [h]; push_cast; field_simp [hk_pos.ne']
    have hm1_le_m : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have h1 : h * ((b : ℝ) / (k : ℝ)) = ((m - 1 : ℕ) : ℝ) * (b : ℝ) := by
      rw [← hhk]; ring
    have h2 : 2 * Real.pi * h * ((b : ℝ) / (k : ℝ)) = 2 * Real.pi * ((m - 1 : ℕ) : ℝ) * (b : ℝ) := by
      rw [← hhk]; ring
    rw [h1]
    rw [h2] at hprod_le
    have hmb : ((m - 1 : ℕ) : ℝ) * (b : ℝ) ≤ (m : ℝ) * (b : ℝ) :=
      mul_le_mul_of_nonneg_right hm1_le_m hb_pos.le
    nlinarith [hprod_le, hmb, Real.pi_pos]
  -- Step D: partition [0, 1] into (j, i) subintervals and apply Lemma 7
  have hDTB_sq :
      (∫ x, ‖DDiff N x * TB x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
        (C7 * Real.sqrt 2 * (1 + 4 * Real.pi)) * N * (LVal N) ^ 2 * Real.sqrt (m : ℝ) * (b : ℝ) := by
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
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le (FSum N x) (JModel N x)).trans
            (add_le_add ((hMF x (Set.mem_univ _)).trans (le_max_left _ _)) hJx)) 2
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
    have hpart_j :
        (∫ t in (0 : ℝ)..1, ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2) =
          ∑ j ∈ Finset.range k,
            ∫ t in ((j : ℝ) / (k : ℝ))..(((j + 1 : ℕ) : ℝ) / (k : ℝ)),
              ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 := by
      have hgen : ∀ r : ℕ,
          (∑ j ∈ Finset.range r,
            ∫ t in ((j : ℝ) / (k : ℝ))..(((j + 1 : ℕ) : ℝ) / (k : ℝ)),
              ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2) =
            ∫ t in (0 : ℝ)..((r : ℝ) / (k : ℝ)),
              ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, ih,
            intervalIntegral.integral_add_adjacent_intervals (hDTB_lift_int _ _) (hDTB_lift_int _ _)]
      rw [hgen k, div_self hk_pos.ne']
    have hpart_ji :
        (∑ j ∈ Finset.range k,
          ∫ t in ((j : ℝ) / (k : ℝ))..(((j + 1 : ℕ) : ℝ) / (k : ℝ)),
            ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2) =
        ∑ i ∈ Finset.range (m - 1), ∑ j ∈ Finset.range k,
          ∫ t in ((j : ℝ) / (k : ℝ) + (i : ℝ) / h)..((j : ℝ) / (k : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
            ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have hgen : ∀ r : ℕ,
          (∑ i ∈ Finset.range r,
            ∫ t in ((j : ℝ) / (k : ℝ) + (i : ℝ) / h)..((j : ℝ) / (k : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
              ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2) =
            ∫ t in ((j : ℝ) / (k : ℝ))..((j : ℝ) / (k : ℝ) + (r : ℝ) / h),
              ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, ih,
            intervalIntegral.integral_add_adjacent_intervals (hDTB_lift_int _ _) (hDTB_lift_int _ _)]
      rw [hgen (m - 1)]
      have hend : (j : ℝ) / (k : ℝ) + ((m - 1 : ℕ) : ℝ) / h = ((j + 1 : ℕ) : ℝ) / (k : ℝ) := by
        dsimp [h]; push_cast; field_simp [hk_pos.ne', hm1_pos.ne']
      rw [hend]
    rw [hpart_j, hpart_ji]
    have hgrid_i : ∀ i ∈ Finset.range (m - 1),
        (∑ j ∈ Finset.range k,
          ∫ t in ((j : ℝ) / (k : ℝ) + (i : ℝ) / h)..((j : ℝ) / (k : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
            ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2) ≤
          (C7 * N * Real.sqrt ((k : ℝ) / h) * (LVal N) ^ 2) * S_i i := by
      intro i hi
      have hS_nn : 0 ≤ S_i i := by
        have hlt : (i : ℝ) / h < ((i + 1 : ℕ) : ℝ) / h :=
          div_lt_div_of_pos_right (by push_cast; linarith) hh_pos
        exact (sq_nonneg _).trans (hS_i_bound i hi ((i : ℝ) / h) ⟨le_rfl, hlt.le⟩)
      have hstep1 :
          (∑ j ∈ Finset.range k,
            ∫ t in ((j : ℝ) / (k : ℝ) + (i : ℝ) / h)..((j : ℝ) / (k : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
              ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2) ≤
          (∑ j ∈ Finset.range k,
            ∫ t in ((j : ℝ) / (k : ℝ) + (i : ℝ) / h)..((j : ℝ) / (k : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
              ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2) * S_i i := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j _
        rw [← intervalIntegral.integral_mul_const]
        have hle : (j : ℝ) / (k : ℝ) + (i : ℝ) / h ≤ (j : ℝ) / (k : ℝ) + ((i + 1 : ℕ) : ℝ) / h := by
          have : (i : ℝ) / h ≤ ((i + 1 : ℕ) : ℝ) / h :=
            div_le_div_of_nonneg_right (by push_cast; linarith) hh_pos.le
          linarith
        apply intervalIntegral.integral_mono_on hle (hDTB_lift_int _ _) ((hD2_lift_int _ _).mul_const _)
        intro t ht
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        have hshift : t = (t - (j : ℝ) / (k : ℝ)) + (j : ℝ) / (k : ℝ) := by ring
        have hmem : t - (j : ℝ) / (k : ℝ) ∈ Set.Icc ((i : ℝ) / h) (((i + 1 : ℕ) : ℝ) / h) :=
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [hshift, hg_per j]
        exact hS_i_bound i hi _ hmem
      refine hstep1.trans (mul_le_mul_of_nonneg_right ?_ hS_nn)
      let β : ℝ := (i : ℝ) / h + 1 / (2 * h)
      have hsub_j : ∀ j ∈ Finset.range k,
          (∫ t in ((j : ℝ) / (k : ℝ) + (i : ℝ) / h)..((j : ℝ) / (k : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
            ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2) ≤
          ∫ s in (-1 / h)..(1 / h), ‖DDiff N ((β + (j : ℝ) / (k : ℝ) + s : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
        intro j _
        have hcomp := intervalIntegral.integral_comp_add_left
          (f := fun t => ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2) (β + (j : ℝ) / (k : ℝ))
          (a := -(1 / (2 * h))) (b := 1 / (2 * h))
        have hlo_eq : β + (j : ℝ) / (k : ℝ) + -(1 / (2 * h)) = (j : ℝ) / (k : ℝ) + (i : ℝ) / h := by
          dsimp [β]; ring
        have hhi_eq : β + (j : ℝ) / (k : ℝ) + 1 / (2 * h) = (j : ℝ) / (k : ℝ) + ((i + 1 : ℕ) : ℝ) / h := by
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
        have hint : IntegrableOn (fun s => ‖DDiff N ((β + (j : ℝ) / (k : ℝ) + s : ℝ) : AddCircle (1 : ℝ))‖ ^ 2)
            (Set.Ioc (-1 / h) (1 / h)) volume := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
          simpa [add_sub_cancel_left] using
            (hD2_lift_int (β + (j : ℝ) / (k : ℝ) + (-1 / h)) (β + (j : ℝ) / (k : ℝ) + (1 / h))).comp_add_left
              (β + (j : ℝ) / (k : ℝ))
        exact setIntegral_mono_set hint (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall fun s hs => ⟨lt_of_le_of_lt h2 hs.1, hs.2.trans h3⟩)
      exact (Finset.sum_le_sum hsub_j).trans (hGrid N h β k hN hk hk_le_h hh_le_N)
    have hsqrt_kh : Real.sqrt ((k : ℝ) / h) ≤ Real.sqrt 2 / Real.sqrt (m : ℝ) := by
      have hdiv : (k : ℝ) / h ≤ 2 / (m : ℝ) := by
        have heq : (k : ℝ) / h = 1 / ((m - 1 : ℕ) : ℝ) := by
          dsimp [h]; push_cast; field_simp [hk_pos.ne', hm1_pos.ne']
        rw [heq, div_le_div_iff₀ hm1_pos (by exact_mod_cast (show 0 < m by omega))]
        have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      calc
        Real.sqrt ((k : ℝ) / h) ≤ Real.sqrt (2 / (m : ℝ)) := Real.sqrt_le_sqrt hdiv
        _ = Real.sqrt 2 / Real.sqrt (m : ℝ) := Real.sqrt_div (by norm_num) (m : ℝ)
    calc
      (∑ i ∈ Finset.range (m - 1), ∑ j ∈ Finset.range k,
          ∫ t in ((j : ℝ) / (k : ℝ) + (i : ℝ) / h)..((j : ℝ) / (k : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
            ‖DDiff N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2)
          ≤ ∑ i ∈ Finset.range (m - 1), (C7 * N * Real.sqrt ((k : ℝ) / h) * (LVal N) ^ 2) * S_i i :=
            Finset.sum_le_sum hgrid_i
      _ = (C7 * N * Real.sqrt ((k : ℝ) / h) * (LVal N) ^ 2) * ∑ i ∈ Finset.range (m - 1), S_i i :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (C7 * N * (Real.sqrt 2 / Real.sqrt (m : ℝ)) * (LVal N) ^ 2) *
            ((1 + 4 * Real.pi) * (m : ℝ) * (b : ℝ)) := by
            have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (m - 1), S_i i := by
              apply Finset.sum_nonneg; intro i hi
              have hlt : (i : ℝ) / h < ((i + 1 : ℕ) : ℝ) / h :=
                div_lt_div_of_pos_right (by push_cast; linarith) hh_pos
              exact (sq_nonneg _).trans (hS_i_bound i hi ((i : ℝ) / h) ⟨le_rfl, hlt.le⟩)
            gcongr
      _ = (C7 * Real.sqrt 2 * (1 + 4 * Real.pi)) * N * (LVal N) ^ 2 * Real.sqrt (m : ℝ) * (b : ℝ) := by
            have hsq_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))).ne'
            field_simp [hsq_ne]
            exact (Real.sq_sqrt (Nat.cast_nonneg m)).symm
  -- Step E: combine and cancel N^2 * b
  have hcomb : ((Real.exp (-2) / 4) * N * (b : ℝ)) ^ 2 ≤
      (2 * (CF + CJ) * N * LVal N) *
        ((C7 * Real.sqrt 2 * (1 + 4 * Real.pi)) * N * (LVal N) ^ 2 * Real.sqrt (m : ℝ) * (b : ℝ)) := by
    have h1 := pow_le_pow_left₀ (by positivity) hsum_lb 2
    exact h1.trans (hCS_sq.trans (mul_le_mul hFJ_sq hDTB_sq
      (integral_nonneg fun _ => sq_nonneg _) (by positivity)))
  have hexp4 : (Real.exp (-2)) ^ 2 * Real.exp 4 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have hfinal_mul : (b : ℝ) * (N ^ 2 * (b : ℝ)) ≤
      (C_main * Real.sqrt (m : ℝ) * (LVal N) ^ 3) * (N ^ 2 * (b : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 16 * Real.exp 4 by positivity)
    have hlhs : 16 * Real.exp 4 * ((Real.exp (-2) / 4) * N * (b : ℝ)) ^ 2 = (b : ℝ) * (N ^ 2 * (b : ℝ)) := by
      have : 16 * Real.exp 4 * ((Real.exp (-2) / 4) * N * (b : ℝ)) ^ 2 =
          ((Real.exp (-2)) ^ 2 * Real.exp 4) * ((b : ℝ) * (N ^ 2 * (b : ℝ))) := by ring
      rw [this, hexp4, one_mul]
    have hrhs : 16 * Real.exp 4 * ((2 * (CF + CJ) * N * LVal N) *
        ((C7 * Real.sqrt 2 * (1 + 4 * Real.pi)) * N * (LVal N) ^ 2 * Real.sqrt (m : ℝ) * (b : ℝ))) =
        (C_main * Real.sqrt (m : ℝ) * (LVal N) ^ 3) * (N ^ 2 * (b : ℝ)) := by
      dsimp [C_main]; ring
    linarith [h1, hlhs, hrhs]
  have hb_le_Cmain : (b : ℝ) ≤ C_main * Real.sqrt (m : ℝ) * (LVal N) ^ 3 :=
    le_of_mul_le_mul_right hfinal_mul (by positivity)
  have hCmain_le : C_main ≤ C6 := (le_max_right 1 C_main).trans (le_max_left _ _)
  exact hb_le_Cmain.trans (by gcongr)

end KCDevMult

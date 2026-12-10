import Mathlib

namespace DoubleVar
open MeasureTheory Set

noncomputable def mom (n : ℕ) (u : ℝ) : ℝ := Real.exp (84 * (1 - u)) * u ^ n

private lemma mom_factor (n : ℕ) :
    mom n = fun u : ℝ => Real.exp 84 * (u ^ n * Real.exp (-(84 * u))) := by
  funext u
  rw [mom, show 84 * (1 - u) = 84 + -(84 * u) by ring, Real.exp_add]
  ring

/- The Gamma integral specialization follows `SelectorMoments.atom_integrable` and
`SelectorMoments.atom_integral` in `Conjectures/Goldbach/AlpogeRoutePrincipalAbelEffectiveError.lean`,
with scale 84 and the factor exp(84). -/
theorem mom_int (n : ℕ) : IntegrableOn (mom n) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ)) (b := 84)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) (by norm_num)
  simp only [Real.rpow_natCast, Real.rpow_one, neg_mul] at h
  rw [mom_factor]
  exact h.const_mul _

theorem mom_eval (n : ℕ) : (∫ u in Ioi (0 : ℝ), mom n u) =
    Real.exp 84 * (n.factorial : ℝ) / 84 ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (n : ℝ) + 1) (r := 84) (by positivity) (by norm_num)
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial] at h
  have hi : (∫ u in Ioi (0 : ℝ), u ^ n * Real.exp (-(84 * u))) =
      (n.factorial : ℝ) / 84 ^ (n + 1) := by
    simpa only [← Nat.cast_succ, Real.rpow_natCast, one_div_pow, one_div, one_mul,
      inv_pow, div_eq_mul_inv, mul_comm] using h
  rw [mom_factor, integral_const_mul, hi, mul_div_assoc]

end DoubleVar

namespace DoubleVar
open MeasureTheory Set
noncomputable section

def envelope (k : ℕ) (u : ℝ) : ℝ :=
  (1 + u) ^ k * u ^ 2 * (Real.exp (84 * (1 - u)) * (64 * u ^ 63 + 91 * u ^ 64))

/- The list expansion and its integration follow `ConcentratedMoments.poly`, `total`,
`integrate`, and `hExp` in
`Conjectures/Goldbach/AlpogeRouteRatiosSqrtConcentratedSelectorMoments/Moment.lean`
at repository revision 0fe89fb364c9e0b63c93f52ab20f62572173c702. The coefficients
below correspond to the doubled selector and its derivative coefficient 91. -/

private def expansion : List (ℕ × ℕ) → ℝ → ℝ
  | [], _ => 0
  | (c, n) :: l, u => (c : ℝ) * mom n u + expansion l u

private def momentSum : List (ℕ × ℕ) → ℝ
  | [] => 0
  | (c, n) :: l => (c : ℝ) * ((n.factorial : ℝ) / 84 ^ (n + 1)) + momentSum l

variable (hm_int : ∀ n, IntegrableOn (mom n) (Ioi 0))
    (hm_eval : ∀ n, (∫ u in Ioi 0, mom n u) = Real.exp 84 * (n.factorial : ℝ) / 84 ^ (n + 1))

include hm_int hm_eval in
private theorem integrate_expansion (l : List (ℕ × ℕ)) : IntegrableOn (expansion l) (Ioi 0) ∧
    (∫ u in Ioi 0, expansion l u) = Real.exp 84 * momentSum l := by
  induction l with
  | nil => simp [expansion, momentSum]
  | cons v l ih =>
    rcases v with ⟨c, n⟩
    have hi := (hm_int n).const_mul (c : ℝ)
    refine ⟨hi.add ih.1, ?_⟩
    simp only [expansion, momentSum, integral_add hi ih.1, integral_const_mul, hm_eval, ih.2]
    ring

private theorem momentSum_nonneg (l : List (ℕ × ℕ)) : 0 ≤ momentSum l := by
  induction l with
  | nil => exact le_rfl
  | cons v l ih =>
    rcases v with ⟨c, n⟩
    exact add_nonneg (by positivity) ih

include hm_int hm_eval in
private theorem integral_expansion_bound {l : List (ℕ × ℕ)} {C : ℝ}
    (h : (68 / 25 : ℝ) ^ 84 * momentSum l ≤ C) :
    IntegrableOn (expansion l) (Ioi 0) ∧ (∫ u in Ioi 0, expansion l u) ≤ C := by
  have hi := integrate_expansion hm_int hm_eval l
  have he : Real.exp 84 ≤ (68 / 25 : ℝ) ^ 84 := by
    rw [show (84 : ℝ) = (84 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  refine ⟨hi.1, hi.2.le.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right he (momentSum_nonneg l)).trans h

private def terms3 : List (ℕ × ℕ) := [(64, 65), (283, 66), (465, 67), (337, 68), (91, 69)]
private def terms4 : List (ℕ × ℕ) :=
  [(64, 65), (347, 66), (748, 67), (802, 68), (428, 69), (91, 70)]

set_option maxRecDepth 4000 in
include hm_int hm_eval in
theorem envelope3_bounds : IntegrableOn (envelope 3) (Ioi 0) ∧
    (∫ u in Ioi 0, envelope 3 u) ≤ 2100 := by
  have h : envelope 3 = expansion terms3 := by
    funext u
    simp only [envelope, terms3, expansion, mom, Nat.cast_ofNat]
    ring
  rw [h]
  apply integral_expansion_bound hm_int hm_eval
  norm_num [terms3, momentSum, Nat.factorial]

set_option maxRecDepth 4000 in
include hm_int hm_eval in
theorem envelope4_bounds : IntegrableOn (envelope 4) (Ioi 0) ∧
    (∫ u in Ioi 0, envelope 4 u) ≤ 3800 := by
  have h : envelope 4 = expansion terms4 := by
    funext u
    simp only [envelope, terms4, expansion, mom, Nat.cast_ofNat]
    ring
  rw [h]
  apply integral_expansion_bound hm_int hm_eval
  norm_num [terms4, momentSum, Nat.factorial]

end
end DoubleVar

namespace DoubleVar

open MeasureTheory Set

/-! The cosine-integral argument adapts the lemmas `sinc_eq_integral`,
`sinc_hasDerivAt_integral`, `abs_deriv_sinc_le`, and `sinc_contDiff` of
`Conjectures/Goldbach/AlpogeRoutePrincipalAbelEffectiveError.lean` to the unscaled sinc.
The weight estimate follows the product decomposition in
`AlpogeRouteRatiosSqrtConcentratedSelectorMoments/Weight.lean`, `weight_bound`. -/

private noncomputable def cosKernel (x t : ℝ) := Real.cos (x * t)
private noncomputable def cosKernelD (x t : ℝ) := -(t * Real.sin (x * t))

private lemma sinc_integral : Real.sinc = fun x => ∫ t in (0 : ℝ)..1, cosKernel x t := by
  funext x
  by_cases hx : x = 0
  · simp [hx, cosKernel]
  · rw [Real.sinc_of_ne_zero hx]
    simp only [cosKernel, mul_comm x]
    rw [intervalIntegral.integral_comp_mul_right Real.cos hx]
    simp [integral_cos, div_eq_mul_inv, mul_comm]

private lemma sinc_C1 : ContDiff ℝ 1 Real.sinc := by
  rw [sinc_integral]
  simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact ContDiff.parametric_integral (f := cosKernel) isCompact_Icc Ioc_subset_Icc_self
    measure_Ioc_lt_top.ne (by unfold Function.uncurry cosKernel; fun_prop)

private lemma cosKernelD_le (x t : ℝ) : ‖cosKernelD x t‖ ≤ |t| := by
  simp only [cosKernelD, Real.norm_eq_abs, abs_neg, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

private lemma sinc_deriv_integral (x : ℝ) :
    HasDerivAt Real.sinc (∫ t in (0 : ℝ)..1, cosKernelD x t) x := by
  have hker (u : ℝ) : Continuous (cosKernel u) := by unfold cosKernel; fun_prop
  have hker' : Continuous (cosKernelD x) := by unfold cosKernelD; fun_prop
  have hd (u t : ℝ) : HasDerivAt (fun y => cosKernel y t) (cosKernelD u t) u := by
    have hp : HasDerivAt (fun y : ℝ => y * t) t u := by
      simpa using (hasDerivAt_id' u).mul_const t
    exact hp.cos.congr_deriv (by unfold cosKernelD; ring)
  rw [sinc_integral]
  simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := cosKernel) (F' := cosKernelD)
    (μ := volume.restrict (Ioc (0 : ℝ) 1)) (s := univ) (x₀ := x)
    (bound := fun t => |t|) Filter.univ_mem
    (Filter.Eventually.of_forall fun u => (hker u).aestronglyMeasurable)
    (hker x).integrableOn_Ioc hker'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t u _ => cosKernelD_le u t)
    continuous_abs.integrableOn_Ioc
    (Filter.Eventually.of_forall fun t u _ => hd u t)).2

private lemma sinc_deriv_le (x : ℝ) : |deriv Real.sinc x| ≤ 1/2 := by
  rw [(sinc_deriv_integral x).deriv, ← Real.norm_eq_abs]
  calc
    ‖∫ t in (0 : ℝ)..1, cosKernelD x t‖ ≤ ∫ t in (0 : ℝ)..1, t := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      · exact Filter.Eventually.of_forall fun t ht =>
          (cosKernelD_le x t).trans_eq (abs_of_nonneg ht.1.le)
      · exact continuous_id.intervalIntegrable 0 1
    _ = 1/2 := by rw [integral_id]; norm_num

noncomputable def w (u : ℝ) := u^64 * Real.exp (84*(1-u)) * (Real.sinc (2*Real.pi*(u-1)))^2

set_option maxRecDepth 4000 in
theorem w_contDiff : ContDiff ℝ 1 w := by
  have h : ContDiff ℝ 1 (fun u : ℝ => Real.sinc (2 * Real.pi * (u-1))) :=
    sinc_C1.comp (by fun_prop)
  have he : ContDiff ℝ 1 (fun u : ℝ => Real.exp (84*(1-u))) := by fun_prop
  exact ((contDiff_id.pow 64).mul he).mul (h.pow 2)

theorem w_deriv_bound (u : ℝ) (hu : 0 < u) :
    |deriv w u| ≤ Real.exp (84*(1-u)) * (64*u^63 + 91*u^64) := by
  let p (x : ℝ) := 2 * Real.pi * (x - 1)
  let v := Real.sinc (p u)
  let v' := deriv Real.sinc (p u) * (2 * Real.pi)
  let E := Real.exp (84*(1-u))
  have hp : HasDerivAt p (2 * Real.pi) u := by
    simpa [p] using ((hasDerivAt_id' u).sub_const 1).const_mul (2*Real.pi)
  have hv : HasDerivAt (fun x => Real.sinc (p x)) v' u :=
    ((sinc_C1.differentiable one_ne_zero (p u)).hasDerivAt).comp u hp
  have he : HasDerivAt (fun x : ℝ => 84 * (1 - x)) (-84) u := by
    simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).const_mul 84
  have hd : deriv w u = E * (64*u^63*v^2 + u^64*(-84*v^2 + 2*v*v')) := by
    have h := ((hasDerivAt_pow 64 u).mul he.exp).mul (hv.pow 2)
    rw [show deriv w u = _ from h.deriv]
    dsimp [v, E]
    norm_num
    ring
  have hv1 : |v| ≤ 1 := Real.abs_sinc_le_one _
  have hv2 : |v^2| ≤ 1 := by simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg v) hv1 2
  have hv' : |v'| ≤ Real.pi := by
    dsimp [v']
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    calc
      _ ≤ (1/2) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right (sinc_deriv_le _) (by positivity)
      _ = _ := by ring
  have hfirst : |64*u^63*v^2| ≤ 64*u^63 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 64*u^63)]
    exact mul_le_of_le_one_right (by positivity) hv2
  have hsecond : |-84*v^2 + 2*v*v'| ≤ 91 := by
    apply (abs_add_le _ _).trans
    simp only [abs_mul, abs_neg, Nat.abs_ofNat]
    have hsq := mul_le_mul_of_nonneg_left hv2 (by norm_num : (0:ℝ) ≤ 84)
    have hprod := mul_le_mul hv1 hv' (abs_nonneg _) zero_le_one
    linarith only [hsq, hprod, Real.pi_lt_d2]
  have hfull : |u^64 * (-84*v^2 + 2*v*v')| ≤ u^64 * 91 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ u^64)]
    exact mul_le_mul_of_nonneg_left hsecond (by positivity)
  rw [hd, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  exact (abs_add_le _ _).trans (by linarith only [hfirst, hfull])

end DoubleVar

namespace DoubleVar
open MeasureTheory Set

private theorem boundedMoment {f g : ℝ → ℝ} (hf : Measurable f) (hg : IntegrableOn g (Ioi 0))
    (h : ∀ u, 0 < u → 0 ≤ f u ∧ f u ≤ g u) : IntegrableOn f (Ioi 0) ∧
    (∫ u in Ioi 0, f u) ≤ ∫ u in Ioi 0, g u := by
  have ha : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ f u ∧ f u ≤ g u := (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun u hu => h u hu))
  have hi : IntegrableOn f (Ioi 0) := hg.mono' hf.aestronglyMeasurable (ha.mono fun u h => by simpa [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2)
  exact ⟨hi, integral_mono_ae hi hg (ha.mono fun u h => h.2)⟩

theorem finish (w : ℝ → ℝ) (hd : ContDiff ℝ 1 w) (hb : ∀ u : ℝ, 0 < u →
    |deriv w u| ≤ Real.exp (84*(1-u))*(64*u^63+91*u^64))
    (en : ℕ → ℝ → ℝ) (he : ∀ k u, en k u =
      (1+u)^k*u^2*(Real.exp (84*(1-u))*(64*u^63+91*u^64)))
    (h3 : IntegrableOn (en 3) (Ioi 0) ∧ (∫ u in Ioi 0, en 3 u) ≤ 2100)
    (h4 : IntegrableOn (en 4) (Ioi 0) ∧ (∫ u in Ioi 0, en 4 u) ≤ 3800) :
    let d1 := fun u : ℝ => (1+u)^2*u^(5/2 : ℝ)*|deriv w u|
    let d2 := fun u : ℝ => (1+u)^4*u^2*|deriv w u|
    IntegrableOn d1 (Ioi 0) ∧ IntegrableOn d2 (Ioi 0) ∧
    (∫ u in Ioi 0, d1 u) ≤ 2100 ∧ (∫ u in Ioi 0, d2 u) ≤ 3800 := by
  intro d1 d2
  have hmw : Measurable w := hd.continuous.measurable
  have hm₁ : Measurable d1 := by dsimp only [d1]; fun_prop
  have hm₂ : Measurable d2 := by dsimp only [d2]; fun_prop
  have h₁ := boundedMoment hm₁ h3.1 (by
    intro u hu
    dsimp only [d1]
    refine ⟨by positivity,?_⟩
    have hroot : Real.sqrt u ≤ 1+u := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [sq_nonneg u])
    have hpow : u^(5/2:ℝ) ≤ u^2*(1+u) := by
      rw [show (5/2:ℝ) = 2+(1/2) by norm_num,Real.rpow_add hu,Real.rpow_two, ← Real.sqrt_eq_rpow]
      gcongr
    rw [he]
    calc
      _ ≤ (1+u)^2*(u^2*(1+u))*(Real.exp (84*(1-u))*(64*u^63+91*u^64)) := by
        gcongr
        exact hb u hu
      _ = _ := by ring)
  have h₂ := boundedMoment hm₂ h4.1 (by
    intro u hu
    dsimp only [d2]
    refine ⟨by positivity,?_⟩
    rw [he]
    exact mul_le_mul_of_nonneg_left (hb u hu) (by positivity))
  exact ⟨h₁.1,h₂.1,h₁.2.trans h3.2,h₂.2.trans h4.2⟩
end DoubleVar

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledSelectorVariationMoments : (by
  classical
  exact
    let w := fun u : ℝ =>
      u^64*Real.exp (84*(1-u))*(Real.sinc (2*Real.pi*(u-1)))^2
    let d1 := fun u : ℝ => (1+u)^2*u^(5/2 : ℝ)*|deriv w u|
    let d2 := fun u : ℝ => (1+u)^4*u^2*|deriv w u|
    (∀ u : ℝ, 0 < u → DifferentiableAt ℝ w u) ∧
    (∀ u : ℝ, 0 < u →
      |deriv w u| ≤ Real.exp (84*(1-u))*(64*u^63+91*u^64)) ∧
    MeasureTheory.IntegrableOn d1 (Set.Ioi (0 : ℝ)) ∧
    MeasureTheory.IntegrableOn d2 (Set.Ioi (0 : ℝ)) ∧
    (∫ u in Set.Ioi (0 : ℝ), d1 u) ≤ 2100 ∧
    (∫ u in Set.Ioi (0 : ℝ), d2 u) ≤ 3800) := by
  intro w d1 d2
  have hw : w = DoubleVar.w := rfl
  have h1 := DoubleVar.envelope3_bounds DoubleVar.mom_int DoubleVar.mom_eval
  have h2 := DoubleVar.envelope4_bounds DoubleVar.mom_int DoubleVar.mom_eval
  have h := DoubleVar.finish DoubleVar.w DoubleVar.w_contDiff DoubleVar.w_deriv_bound
    DoubleVar.envelope (fun _ _ => rfl) h1 h2
  exact ⟨fun u _ => hw ▸ DoubleVar.w_contDiff.differentiable (by norm_num) u,
    hw ▸ DoubleVar.w_deriv_bound, h⟩

import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedSelectorMoments.Weight
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedSelectorMoments.Moment

open MeasureTheory Set ConcentratedMoments

private theorem boundedMoment {f g : ℝ → ℝ} (hf : Measurable f) (hg : IntegrableOn g (Ioi 0))
    (h : ∀ u, 0 < u → 0 ≤ f u ∧ f u ≤ g u) : IntegrableOn f (Ioi 0) ∧
    (∫ u in Ioi 0, f u) ≤ ∫ u in Ioi 0, g u := by
  have ha : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ f u ∧ f u ≤ g u := (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun u hu => h u hu))
  have hi : IntegrableOn f (Ioi 0) := hg.mono' hf.aestronglyMeasurable (ha.mono fun u h => by simpa [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2)
  exact ⟨hi, integral_mono_ae hi hg (ha.mono fun u h => h.2)⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedSelectorMoments : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun u =>
      if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1))
    let w : ℝ → ℝ := fun u => u^64*Real.exp (84*(1-u))*(sinc u)^2
    let old : ℝ → ℝ := fun u => Real.exp (20*(1-u))*(sinc u)^2
    let d1 := fun u : ℝ => (1+u)^2*u^(5/2 : ℝ)*|deriv w u|
    let d2 := fun u : ℝ => (1+u)^4*u^2*|deriv w u|
    (∀ u : ℝ, 0 ≤ u → 0 ≤ w u ∧ w u ≤ old u) ∧
    (∀ k : ℕ, w k = if k=1 then 1 else 0) ∧
    (∀ u : ℝ, 0 < u → DifferentiableAt ℝ w u) ∧
    MeasureTheory.IntegrableOn d1 (Set.Ioi (0 : ℝ)) ∧
    MeasureTheory.IntegrableOn d2 (Set.Ioi (0 : ℝ)) ∧
    (∫ u in Set.Ioi (0 : ℝ), d1 u) ≤ 2100 ∧
    (∫ u in Set.Ioi (0 : ℝ), d2 u) ≤ 3700 ∧
    MeasureTheory.IntegrableOn (fun u => u^2*w u) (Set.Ioi (0 : ℝ)) ∧
    (Real.pi/8)*(∫ u in Set.Ioi (0 : ℝ), u^2*w u) ≤ 1) := by

  classical
  intro sinc w old d1 d2
  have hs : sinc = sincFn := by funext u; by_cases h : u=1 <;> simp [sinc,sincFn,h]
  have hw : w = weight := by funext u; dsimp only [w,weight,base];rw [hs];ring
  have hcompare (u : ℝ) (hu : 0 ≤ u) : 0 ≤ w u ∧ w u ≤ old u := by
    dsimp only [w,old]
    constructor
    · positivity
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h1 : u ≤ Real.exp (u-1) := by linarith only [Real.add_one_le_exp (u-1)]
    calc
      _ ≤ Real.exp (u-1)^64 * Real.exp (84*(1-u)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu h1 _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add];congr 1;push_cast;ring
  have hnat (k : ℕ) : w k = if k=1 then 1 else 0 := by
    by_cases h : k=1
    · subst k;norm_num [w,sinc]
    have h' : (k:ℝ) ≠ 1 := by exact_mod_cast h
    have hsin := Real.sin_int_mul_pi ((k:ℤ)-1)
    push_cast at hsin
    simp [w,sinc,h,h',mul_comm Real.pi ((k:ℝ)-1),hsin]
  have hdiff (u : ℝ) : DifferentiableAt ℝ w u := hw ▸ weight_diff u
  have hmw : Measurable w := (continuous_iff_continuousAt.mpr (fun u => (hdiff u).continuousAt)).measurable
  have hm₁ : Measurable d1 := by dsimp only [d1];fun_prop
  have hm₂ : Measurable d2 := by dsimp only [d2];fun_prop
  have h₁ := boundedMoment hm₁ (integrate L3).1 (by
    intro u hu
    dsimp only [d1]
    refine ⟨by positivity,?_⟩
    have hroot : Real.sqrt u ≤ 1+u := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [sq_nonneg u])
    have hpow : u^(5/2:ℝ) ≤ u^2*(1+u) := by
      rw [show (5/2:ℝ) = 2+(1/2) by norm_num,Real.rpow_add hu,Real.rpow_two, ← Real.sqrt_eq_rpow]
      gcongr
    rw [hw,← eq3]
    calc
      _ ≤ (1+u)^2*(u^2*(1+u))*(Real.exp (84*(1-u))*(64*u^63+88*u^64)) := by
        gcongr
        exact weight_bound u hu
      _ = _ := by ring)
  have h₂ := boundedMoment hm₂ (integrate L4).1 (by
    intro u hu
    dsimp only [d2]
    refine ⟨by positivity,?_⟩
    rw [hw,← eq4]
    exact mul_le_mul_of_nonneg_left (weight_bound u hu) (by positivity))
  have h₃ := boundedMoment (f:=fun u : ℝ => u^2*w u) (by fun_prop) (moment 66).1 (by
    intro u hu
    have hs₀ := abs_sinc u
    have hs₂ : (sinc u)^2 ≤ 1 := by
      rw [hs]; nlinarith only [sq_abs (sincFn u),mul_nonneg (sub_nonneg.mpr hs₀) (show 0 ≤ 1+|sincFn u| by positivity)]
    refine ⟨mul_nonneg (sq_nonneg _) (hcompare u hu.le).1,?_⟩
    dsimp only [w,mon]
    calc
      _ ≤ u^2*(u^64*Real.exp (84*(1-u))*1) := by gcongr
      _ = _ := by ring)
  exact ⟨hcompare,hnat,(fun u _ => hdiff u),h₁.1,h₂.1,h₁.2.trans cap3,h₂.2.trans cap4,
    h₃.1,(mul_le_mul_of_nonneg_left h₃.2 (by positivity)).trans cap66⟩

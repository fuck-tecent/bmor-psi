import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.HPair
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Basic

open MeasureTheory Complex
open scoped ComplexConjugate
noncomputable section
namespace Shift18.High

def amp (K : ℕ) (ω : ℝ) (g : ℝ → ℝ) (c d : ℕ → ℂ) (y : ℝ) : ℂ :=
  ∫ t in -a..a, ((g t : ℂ) * pair K c d (t+y)) * e (ω*t)

def total (K : ℕ) (u ω : ℝ) (g : ℝ → ℝ) (c d : ℕ → ℂ) : ℝ :=
  ∫ y in u..(u+K), ‖amp K ω g c d y‖

def top (K : ℕ) (u ω : ℝ) (g : ℝ → ℝ) : ℝ :=
  sSup {z | ∃ c d : ℕ → ℂ, valid K c ∧ valid K d ∧ z = total K u ω g c d}

theorem amp_cont {K : ℕ} (hK : 100 ≤ K) {g : ℝ → ℝ} (hg : Continuous g)
    (c d : ℕ → ℂ) (ω : ℝ) : Continuous (amp K ω g c d) := by
  have hp := pair_cont hK c d
  have he := e_cont
  unfold amp
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

theorem bound_total {K : ℕ} (hK : 100 ≤ K) {g : ℝ → ℝ} (hg : Continuous g)
    {B : ℝ} (hB : ∀ t ∈ Set.Icc (-a) a, |g t| ≤ B)
    {c d : ℕ → ℂ} (hc : valid K c) (hd : valid K d) (u ω : ℝ) :
    total K u ω g c d ≤ (2*a*B*massConst)*K*Real.log K := by
  have ha : -a ≤ a := by linarith [a_pos]
  have hu : u ≤ u+(K:ℝ) := by simp
  have hb : 0 ≤ B := (abs_nonneg _).trans (hB _ (Set.left_mem_Icc.mpr ha))
  have he := e_cont
  have hp := pair_cont hK c d
  let f (y t : ℝ) := B * ‖pair K c d (t+y)‖
  have hf : Continuous f.uncurry := by unfold Function.uncurry f; fun_prop
  unfold total
  calc
    _ ≤ ∫ y in u..(u+K), ∫ t in -a..a, f y t := by
      refine intervalIntegral.integral_mono_on hu
        ((amp_cont hK hg c d ω).norm.intervalIntegrable _ _)
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hf _ _).intervalIntegrable _ _) ?_
      intro y _
      unfold amp
      refine (intervalIntegral.norm_integral_le_integral_norm ha).trans ?_
      apply intervalIntegral.integral_mono_on ha
        ((show Continuous (fun t => ‖(g t:ℂ) * pair K c d (t+y) * e (ω*t)‖) by
          fun_prop).intervalIntegrable _ _)
        ((show Continuous (f y) by unfold f; fun_prop).intervalIntegrable _ _)
      intro t ht
      simp only [f, norm_mul, e_norm, mul_one, norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB t ht) (norm_nonneg _)
    _ = ∫ t in -a..a, ∫ y in u..(u+K), f y t := by
      apply intervalIntegral_intervalIntegral_swap
      exact (hf.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
    _ ≤ ∫ _t in -a..a, B * (massConst * K * Real.log K) := by
      have hfc : Continuous (Function.uncurry fun t y => f y t) := by
        unfold Function.uncurry f
        fun_prop
      apply intervalIntegral.integral_mono_on ha
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hfc _ _).intervalIntegrable _ _) intervalIntegrable_const
      intro t _
      unfold f
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (pair_mean hK hc hd u t) hb
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

theorem top_le {K : ℕ} (u ω : ℝ) {g : ℝ → ℝ} {B : ℝ}
    (h : ∀ c d : ℕ → ℂ, valid K c → valid K d → total K u ω g c d ≤ B) :
    top K u ω g ≤ B := by
  have h0 : valid K 0 := by simp [valid]
  apply csSup_le
  · exact ⟨_, 0, 0, h0, h0, rfl⟩
  rintro _ ⟨c,d,hc,hd,rfl⟩
  exact h c d hc hd

theorem le_top {K : ℕ} (hK : 100 ≤ K) {g : ℝ → ℝ} (hg : Continuous g)
    {c d : ℕ → ℂ} (hc : valid K c) (hd : valid K d) (u ω : ℝ) :
    total K u ω g c d ≤ top K u ω g := by
  apply le_csSup _ (show total K u ω g c d ∈
    {z | ∃ c d : ℕ → ℂ, valid K c ∧ valid K d ∧ z = total K u ω g c d} from
    ⟨c,d,hc,hd,rfl⟩)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-a) a) hg.continuousOn
  refine ⟨(2*a*B*massConst)*K*Real.log K, ?_⟩
  rintro _ ⟨c',d',hc',hd',rfl⟩
  exact bound_total hK hg (fun t ht => by simpa using hB t ht) hc' hd' u ω

theorem top_nn {K : ℕ} (hK : 100 ≤ K) {g : ℝ → ℝ} (hg : Continuous g)
    (u ω : ℝ) : 0 ≤ top K u ω g := by
  have h0 : valid K 0 := by simp [valid]
  refine le_trans ?_ (le_top hK hg h0 h0 u ω)
  exact intervalIntegral.integral_nonneg (by simp) (fun _ _ => norm_nonneg _)

end Shift18.High

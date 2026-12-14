import Conjectures.EmberEdisonNumberTheory.LixiangExponentialSums.AnalyticNumberTheory.AnalyticTools.FresnelIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Shear
open MeasureTheory Filter Set Real
open scoped Topology

def J (a : ℝ) : ℝ := (2 / π) * ∫ t in (0:ℝ)..π/2, Real.cos (a * Real.cos t)
def P (a : ℝ) : ℝ := (2 / π) * ∫ t in (0:ℝ)..π/2, Real.sin (a * Real.cos t) * Real.cos t
def K : ℝ := Real.sqrt (2 / π)
def X (a : ℝ) : ℝ := Real.sqrt a * J a
def Y (a : ℝ) : ℝ := Real.sqrt a * P a
def Z (a : ℝ) : ℝ := Y a - X a / (2*a)
def U (x : ℝ) : ℝ := 2 / Real.sqrt (2 - x^2)
def V (x : ℝ) : ℝ := (1 - x^2) * U x
def W (a x : ℝ) : ℂ := Complex.exp (((a * x^2 : ℝ) : ℂ) * Complex.I)
def G (a : ℝ) : ℂ := (Real.sqrt a : ℂ) * (∫ x in (0:ℝ)..1, W a x)
def C : ℂ := (Real.sqrt (2 * π) : ℂ) * ((1 + Complex.I) / 4)

-- Reduce the angular integrals by symmetry and the substitution x² = 1 - cos t.
theorem fullJ (a : ℝ) :
    (1 / (2 * π)) * (∫ t in (0:ℝ)..2*π, Real.cos (a * Real.sin t)) = J a := by
  let f := fun t : ℝ => Real.cos (a * Real.sin t)
  have hc : Continuous f := by unfold f; fun_prop
  have h1 : (∫ t in (π:ℝ)..2*π, f t) = ∫ t in (0:ℝ)..π, f t := by
    have h := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := π) f π
    rw [zero_add, ← two_mul] at h
    rw [← h]
    simp only [f, Real.sin_add_pi, mul_neg, Real.cos_neg]
  have h2 : (∫ t in (π/2:ℝ)..π, f t) = ∫ t in (0:ℝ)..π/2, f t := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := π/2) f π
    rw [sub_zero, show π - π / 2 = π / 2 by ring] at h
    rw [← h]
    simp only [f, Real.sin_pi_sub]
  have h3 : (∫ t in (0:ℝ)..π/2, f t) =
      ∫ t in (0:ℝ)..π/2, Real.cos (a * Real.cos t) := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := π/2) f (π/2)
    rw [sub_self, sub_zero] at h
    rw [← h]
    simp only [f, Real.sin_pi_div_two_sub]
  change (1 / (2 * π)) * (∫ t in (0:ℝ)..2*π, f t) = J a
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 π) (hc.intervalIntegrable π (2*π)), h1,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (π/2)) (hc.intervalIntegrable (π/2) π), h2, h3]
  unfold J
  ring

private theorem angleChange (F : ℝ → ℝ) (hF : Continuous F) :
    (∫ t in (0:ℝ)..π/2, F (Real.cos t)) =
      ∫ x in (0:ℝ)..1, U x * F (1 - x ^ 2) := by
  let φ := fun t : ℝ => Real.sqrt 2 * Real.sin (t / 2)
  let φ' := fun t : ℝ => Real.sqrt 2 * (Real.cos (t / 2) * (1 / 2))
  let g := fun x : ℝ => U x * F (1 - x ^ 2)
  have hd : ∀ t ∈ uIcc (0:ℝ) (π / 2), HasDerivAt φ (φ' t) t := by
    intro t _
    exact (((hasDerivAt_id' t).div_const 2).sin.const_mul (Real.sqrt 2))
  have hc : Continuous φ' := by unfold φ'; fun_prop
  have hp : ∀ t ∈ uIcc (0:ℝ) (π / 2), 0 < Real.sqrt 2 * Real.cos (t / 2) := by
    intro t ht
    rw [uIcc_of_le (by positivity : (0:ℝ) ≤ π / 2)] at ht
    have hc' : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
    positivity
  have hs : ∀ t ∈ uIcc (0:ℝ) (π / 2),
      Real.sqrt (2 - φ t ^ 2) = Real.sqrt 2 * Real.cos (t / 2) := by
    intro t ht
    have he : 2 - φ t ^ 2 = (Real.sqrt 2 * Real.cos (t / 2)) ^ 2 := by
      unfold φ
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      linarith [Real.sin_sq_add_cos_sq (t/2)]
    rw [he, Real.sqrt_sq (hp t ht).le]
  have hg : ContinuousOn g (φ '' uIcc (0:ℝ) (π / 2)) := by
    have hu : ContinuousOn U (φ '' uIcc (0:ℝ) (π / 2)) := by
      refine ContinuousOn.div (f := fun _ : ℝ => (2:ℝ))
        (g := fun x : ℝ => Real.sqrt (2-x^2)) continuousOn_const (by fun_prop) ?_
      rintro _ ⟨t,ht,rfl⟩
      exact ne_of_gt ((hs t ht).symm ▸ hp t ht)
    exact hu.mul (hF.comp (show Continuous (fun x : ℝ => 1 - x ^ 2) by fun_prop)).continuousOn
  have hz : φ 0 = 0 := by simp [φ]
  have he : φ (π / 2) = 1 := by
    unfold φ
    rw [show π / 2 / 2 = π / 4 by ring, Real.sin_pi_div_four, ← mul_div_assoc,
      Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have h := intervalIntegral.integral_comp_mul_deriv' hd hc.continuousOn hg
  rw [hz, he] at h
  change _ = ∫ x in (0:ℝ)..1, g x
  rw [← h]
  apply intervalIntegral.integral_congr
  intro t ht
  have heq : 1 - φ t ^ 2 = Real.cos t := by
    have ht' : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
      simpa only [show 2 * (t / 2) = t by ring] using Real.cos_two_mul (t / 2)
    unfold φ
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), ht']
    linarith [Real.sin_sq_add_cos_sq (t/2)]
  have hcancel : U (φ t) * φ' t = 1 := by
    unfold U φ'
    rw [hs t ht, show Real.sqrt 2 * (Real.cos (t / 2) * (1 / 2)) =
        (Real.sqrt 2 * Real.cos (t / 2)) / 2 by ring]
    have hne := (hp t ht).ne'
    have hco : Real.cos (t / 2) ≠ 0 := right_ne_zero_of_mul hne
    field_simp
  change F (Real.cos t) = U (φ t) * F (1 - φ t ^ 2) * φ' t
  rw [heq, mul_right_comm, hcancel, one_mul]

theorem jsub (a : ℝ) :
    J a = (2 / π) * (∫ x in (0:ℝ)..1, U x * Real.cos (a - a*x^2)) := by
  unfold J
  rw [angleChange (fun u => Real.cos (a * u)) (by fun_prop)]
  simp only [mul_sub, mul_one]

theorem psub (a : ℝ) :
    P a = (2 / π) * (∫ x in (0:ℝ)..1, V x * Real.sin (a - a*x^2)) := by
  unfold P
  rw [angleChange (fun u => Real.sin (a * u) * u) (by fun_prop)]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  unfold V
  simp only [mul_sub a, mul_one]
  ring

-- Differentiate under the integral sign and derive the Bessel system.
private theorem ode_int (a : ℝ) (F H : ℝ → ℝ → ℝ)
    (hc : ∀ x, Continuous (F x)) (hd : Continuous (H a))
    (hb : ∀ x t, |H x t| ≤ 1)
    (hf : ∀ x t, HasDerivAt (fun y => F y t) (H x t) x) :
    HasDerivAt (fun y => (2 / π) * ∫ t in (0:ℝ)..π/2, F y t)
      ((2 / π) * ∫ t in (0:ℝ)..π/2, H a t) a := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := H) (x₀ := a) (s := Set.univ) (bound := fun _ => (1 : ℝ))
    (μ := volume.restrict (Set.Ioc (0 : ℝ) (π/2))) Filter.univ_mem
    (Eventually.of_forall fun x => (hc x).aestronglyMeasurable)
    (hc a).integrableOn_Ioc hd.aestronglyMeasurable
    (Eventually.of_forall fun t x _ => by rw [Real.norm_eq_abs]; exact hb x t)
    (continuous_const.integrableOn_Ioc)
    (Eventually.of_forall fun t x _ => hf x t)
  simp only [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ π/2)]
  exact h.2.const_mul _

private theorem ode_mul {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    x * y ≤ 1 := (mul_le_of_le_one_left hy hx).trans hy1

theorem Jder (a : ℝ) : HasDerivAt J (-P a) a := by
  have h := ode_int a (fun x t => Real.cos (x * Real.cos t))
    (fun x t => -(Real.sin (x * Real.cos t) * Real.cos t))
    (by intro x; fun_prop) (by fun_prop) (by
      intro x t
      rw [abs_neg, abs_mul]
      exact ode_mul (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _))
    (by
      intro x t
      simpa only [id_eq, one_mul, neg_mul] using
        ((hasDerivAt_id x).mul_const (Real.cos t)).cos)
  rw [intervalIntegral.integral_neg, mul_neg] at h
  exact h

private theorem ode_parts (a : ℝ) :
    (∫ t in (0:ℝ)..π/2, Real.sin (a * Real.cos t) * Real.cos t) =
    a * ((∫ t in (0:ℝ)..π/2, Real.cos (a * Real.cos t)) -
         (∫ t in (0:ℝ)..π/2, Real.cos (a * Real.cos t) * Real.cos t * Real.cos t)) := by
  let g := fun t => Real.sin (a * Real.cos t) * Real.cos t
  let h := fun t => Real.cos (a * Real.cos t)
  let k := fun t => Real.cos (a * Real.cos t) * Real.cos t * Real.cos t
  have hg : Continuous g := by unfold g; fun_prop
  have hh : Continuous h := by unfold h; fun_prop
  have hk : Continuous k := by unfold k; fun_prop
  have hg' : Continuous (fun t => a * (h t - k t)) := by fun_prop
  have hd : ∀ t : ℝ, HasDerivAt (fun x => Real.sin (a * Real.cos x) * Real.sin x)
      (g t - a * (h t - k t)) t := by
    intro t
    have ht := ((Real.hasDerivAt_cos t).const_mul a).sin.mul (Real.hasDerivAt_sin t)
    unfold g h k
    convert ht using 1
    linear_combination a * Real.cos (a * Real.cos t) * Real.sin_sq_add_cos_sq t
  have hpart := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := π / 2) (f' := fun t => g t - a * (h t - k t))
    (fun t _ => hd t) ((hg.sub hg').intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hg'.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hh.intervalIntegrable _ _) (hk.intervalIntegrable _ _),
    Real.cos_pi_div_two, mul_zero, Real.sin_zero, zero_mul, mul_zero, sub_zero] at hpart
  exact sub_eq_zero.mp hpart

theorem Pder (a : ℝ) (ha : 0 < a) : HasDerivAt P (J a - P a / a) a := by
  have h := ode_int a (fun x t => Real.sin (x * Real.cos t) * Real.cos t)
    (fun x t => Real.cos (x * Real.cos t) * Real.cos t * Real.cos t)
    (by intro x; fun_prop) (by fun_prop) (by
      intro x t
      rw [abs_mul, abs_mul]
      exact ode_mul (ode_mul (Real.abs_cos_le_one _) (abs_nonneg _)
        (Real.abs_cos_le_one _)) (abs_nonneg _) (Real.abs_cos_le_one _))
    (by
      intro x t
      simpa only [id_eq, one_mul] using
        (((hasDerivAt_id x).mul_const (Real.cos t)).sin.mul_const (Real.cos t)))
  have he : J a - P a / a = (2 / π) *
      (∫ t in (0:ℝ)..π/2, Real.cos (a * Real.cos t) * Real.cos t * Real.cos t) := by
    unfold J P
    rw [ode_parts, ← mul_assoc, mul_right_comm (2 / π) a, mul_div_cancel_right₀ _ ha.ne']
    ring
  rw [he]
  exact h

private theorem ode_sqrt_der (a : ℝ) (ha : 0 < a) :
    HasDerivAt Real.sqrt (Real.sqrt a / (2 * a)) a := by
  refine (Real.hasDerivAt_sqrt ha.ne').congr_deriv ?_
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  nlinarith [Real.sq_sqrt ha.le]

theorem xder (a : ℝ) (ha : 0 < a) : HasDerivAt X (-Z a) a := by
  refine ((ode_sqrt_der a ha).mul (Jder a)).congr_deriv ?_
  unfold Z Y X
  ring

theorem zder (a : ℝ) (ha : 0 < a) :
    HasDerivAt Z (X a + X a / (4*a^2)) a := by
  have hden := (hasDerivAt_id' a).const_mul 2
  have hfrac := (xder a ha).div hden (by dsimp; positivity)
  refine (((ode_sqrt_der a ha).mul (Pder a ha)).sub hfrac).congr_deriv ?_
  unfold Z Y X
  field_simp
  ring

-- Rotate away the main oscillation to obtain a quantitative remainder.
private theorem bootBound
    (hX : ∀ a : ℝ, 0 < a → HasDerivAt X (-Z a) a)
    (limX : Tendsto (fun a => X a - K * Real.cos (a - π/4)) atTop (𝓝 0)) :
    ∃ M : ℝ, 0 < M ∧ ∀ a : ℝ, 1 ≤ a → |X a| ≤ M := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp limX) 1 one_pos)
  have hcont : ContinuousOn X (Icc 1 T) :=
    fun x hx => (hX x (lt_of_lt_of_le one_pos hx.1)).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max B (1 + |K|), lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro a ha
  rcases le_total a T with h | h
  · exact le_trans (by simpa only [Real.norm_eq_abs] using hB a ⟨ha, h⟩) (le_max_left _ _)
  · have hh := hT a h
    simp only [Real.dist_eq, sub_zero] at hh
    apply le_trans _ (le_max_right _ _)
    calc
      _ = |X a - K * cos (a - π / 4) + K * cos (a - π / 4)| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add hh.le (by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))

private theorem bootMono {f f' : ℝ → ℝ} {M a : ℝ}
    (ha : 0 < a) (hl : Tendsto f atTop (𝓝 0))
    (hd : ∀ t, a ≤ t → HasDerivAt f (f' t) t)
    (hb : ∀ t, a ≤ t → |f' t| ≤ M / t^2) :
    |f a| ≤ M / a := by
  have hdv (t : ℝ) (ht : a ≤ t) : HasDerivAt (fun x : ℝ => M / x) (- (M / t^2)) t := by
    have ht0 : t ≠ 0 := (ha.trans_le ht).ne'
    simpa [neg_div, Pi.div_def] using (hasDerivAt_const t M).div (hasDerivAt_id' t) ht0
  have hlv : Tendsto (fun t : ℝ => M / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hm : MonotoneOn (fun t => f t - M / t) (Ici a) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => f' t - -(M / t^2))
      (convex_Ici a)
    · exact fun t ht => ((hd t ht).sub (hdv t ht)).continuousAt.continuousWithinAt
    · intro t ht
      exact ((hd t (interior_subset ht)).sub (hdv t (interior_subset ht))).hasDerivWithinAt
    · exact fun t ht => sub_nonneg.mpr (abs_le.mp (hb t (interior_subset ht))).1
  have hn : AntitoneOn (fun t => f t + M / t) (Ici a) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => f' t + -(M / t^2))
      (convex_Ici a)
    · exact fun t ht => ((hd t ht).add (hdv t ht)).continuousAt.continuousWithinAt
    · intro t ht
      exact ((hd t (interior_subset ht)).add (hdv t (interior_subset ht))).hasDerivWithinAt
    · intro t ht
      rw [← sub_eq_add_neg]
      exact sub_nonpos.mpr (abs_le.mp (hb t (interior_subset ht))).2
  have hu : f a - M / a ≤ 0 - (0:ℝ) :=
    ge_of_tendsto (hl.sub hlv) ((eventually_ge_atTop a).mono
      (fun _ ht => hm (mem_Ici.mpr le_rfl) ht ht))
  have hv : 0 + (0:ℝ) ≤ f a + M / a :=
    le_of_tendsto (hl.add hlv) ((eventually_ge_atTop a).mono
      (fun _ ht => hn (mem_Ici.mpr le_rfl) ht ht))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem bootProd (f g : ℝ → ℝ) (hf : Tendsto f atTop (𝓝 0)) (hg : ∀ t, |g t| ≤ 1) :
    Tendsto (fun t => f t * g t) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero' (Eventually.of_forall fun t => abs_nonneg _)
    _ ((tendsto_zero_iff_abs_tendsto_zero _).mp hf)
  exact Eventually.of_forall fun t => by
    simp only [Function.comp_apply, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg t)

private theorem bootLin (a : ℝ)
    (limX : Tendsto (fun a => X a - K * Real.cos (a - π/4)) atTop (𝓝 0))
    (limZ : Tendsto (fun a => Z a - K * Real.sin (a - π/4)) atTop (𝓝 0)) :
    Tendsto (fun t => Z t * Real.cos (t-a) - X t * Real.sin (t-a) - K * Real.sin (a - π/4))
      atTop (𝓝 0) := by
  have h₁ := bootProd _ (fun t => Real.cos (t-a)) limZ (fun _ => Real.abs_cos_le_one _)
  have h₂ := bootProd _ (fun t => Real.sin (t-a)) limX (fun _ => Real.abs_sin_le_one _)
  have h := h₁.sub h₂
  rw [sub_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro t
  have he := Real.sin_sub (t - π/4) (t - a)
  rw [show t - π/4 - (t-a) = a - π/4 by ring] at he
  rw [he]
  ring

private theorem bootDer (a : ℝ)
    (hX : ∀ a : ℝ, 0 < a → HasDerivAt X (-Z a) a)
    (hZ : ∀ a : ℝ, 0 < a → HasDerivAt Z (X a + X a / (4*a^2)) a)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t => Z t * Real.cos (t-a) - X t * Real.sin (t-a) - K * Real.sin (a - π/4))
      ((X t * Real.cos (t-a) / 4) / t^2) t := by
  have hd := (hasDerivAt_id' t).sub_const a
  have hd' := (((hZ t ht).mul hd.cos).sub ((hX t ht).mul hd.sin)).sub_const
    (K * Real.sin (a - π/4))
  convert hd' using 1
  ring

theorem improve (hX : ∀ a : ℝ, 0 < a → HasDerivAt X (-Z a) a)
    (hZ : ∀ a : ℝ, 0 < a → HasDerivAt Z (X a + X a / (4*a^2)) a)
    (limX : Tendsto (fun a => X a - K * Real.cos (a - π/4)) atTop (𝓝 0))
    (limY : Tendsto (fun a => Y a - K * Real.sin (a - π/4)) atTop (𝓝 0)) :
    ∃ M : ℝ, 0 < M ∧ ∀ a : ℝ, 1 ≤ a → |X a| ≤ M ∧ |Y a - K * Real.sin (a - π/4)| ≤ M / a := by
  obtain ⟨M, hM, hb⟩ := bootBound hX limX
  have hcorr (t : ℝ) (ht : 1 ≤ t) : |X t / (2*t)| ≤ M / (2*t) := by
    have hp : 0 < 2*t := by linarith
    rw [abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hb t ht) hp.le
  have limc : Tendsto (fun t => X t / (2*t)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      ((eventually_ge_atTop 1).mono hcorr)
      (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)))
  have limZ : Tendsto (fun t => Z t - K * Real.sin (t - π/4)) atTop (𝓝 0) := by
    have l := limY.sub limc
    rw [sub_zero] at l
    exact l.congr' (Eventually.of_forall fun t => by unfold Z; ring)
  refine ⟨M, hM, fun a ha => ⟨hb a ha, ?_⟩⟩
  have ha0 : 0 < a := lt_of_lt_of_le one_pos ha
  have hr := bootMono (M := M / 4) (f' := fun t => X t * Real.cos (t-a) / 4 / t^2)
    ha0 (bootLin a limX limZ) (fun t ht => bootDer a hX hZ t (ha0.trans_le ht)) (by
      intro t ht
      rw [abs_div, abs_of_nonneg (sq_nonneg t), abs_div, abs_of_pos (by norm_num : (0:ℝ)<4),
        abs_mul]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hb t (ha.trans ht)))
  simp only [sub_self, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero] at hr
  calc
    _ ≤ |Y a - Z a| + |Z a - K * Real.sin (a - π/4)| := abs_sub_le _ _ _
    _ ≤ M / (2*a) + M / 4 / a := add_le_add (by rw [Z, sub_sub_cancel]; exact hcorr a ha) hr
    _ = 3 / 4 * (M / a) := by ring
    _ ≤ M / a := mul_le_of_le_one_left (by positivity) (by norm_num)

-- Integrate twice in the radial coordinate, keeping the endpoint at zero.
private theorem phaseNorm (f : ℝ → ℝ) (hf : ∀ x : ℝ, |f x| ≤ 1) :
    |(2 / π) * ∫ t in (0:ℝ)..π/2, f t| ≤ 1 := by
  rw [abs_mul, abs_of_pos (show 0 < 2 / π by positivity), ← Real.norm_eq_abs]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := π/2) (f := f) (C := 1) (fun t _ => by rw [Real.norm_eq_abs]; exact hf t)
  refine (mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 / π by positivity)).trans ?_
  rw [one_mul, sub_zero, abs_of_pos (show 0 < π / 2 by positivity)]
  apply le_of_eq
  field_simp

private theorem weightCont (F : ℝ → ℝ) (hB : ∀ u, |F u| ≤ 1)
    (hC : ∀ u : ℝ, 0 < u → ContinuousAt F u) (a : ℝ) (ha : 0 < a)
    (n : ℕ) (hn : n ≠ 0) :
    ContinuousOn (fun r : ℝ => r ^ n * F (a / r)) (Icc (0:ℝ) 1) := by
  intro r hr
  apply ContinuousAt.continuousWithinAt
  rcases eq_or_lt_of_le hr.1 with h | h
  · subst r
    change Tendsto (fun r : ℝ => r ^ n * F (a / r)) (𝓝 0) (𝓝 ((0:ℝ) ^ n * F (a / 0)))
    rw [zero_pow hn, zero_mul]
    have ht : Tendsto (fun r : ℝ => r ^ n) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq, zero_pow hn] using (continuousAt_id (x := (0:ℝ))).tendsto.pow n
    apply ht.zero_mul_isBoundedUnder_le (g := fun r => F (a / r))
    exact ⟨1, Filter.eventually_map.mpr <| Eventually.of_forall fun x => by
      change ‖F (a / x)‖ ≤ 1
      rw [Real.norm_eq_abs]
      exact hB _⟩
  · have hd : ContinuousAt (fun s : ℝ => a / s) r :=
      continuousAt_const.div continuousAt_id h.ne'
    exact (continuousAt_id.pow n).mul ((hC (a / r) (div_pos ha h)).comp hd)

set_option maxHeartbeats 1000000 in
theorem radial (hJ : ∀ a : ℝ, HasDerivAt J (-P a) a)
    (hP : ∀ a : ℝ, 0 < a → HasDerivAt P (J a - P a / a) a)
    (M : ℝ) (_hM : 0 < M)
    (hbound : ∀ a : ℝ, 1 ≤ a → |X a| ≤ M ∧ |Y a - K * Real.sin (a - π/4)| ≤ M / a)
    (a : ℝ) (ha : 1 ≤ a) :
    |(∫ r in (0:ℝ)..1, r * J (a / r)) - (-P a / a + 4 / a^2 * J a)| ≤
      16 * M / (a^2 * Real.sqrt a) := by
  have hap : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hjb (u : ℝ) : |J u| ≤ 1 :=
    phaseNorm _ fun _ => Real.abs_cos_le_one _
  have hpb (u : ℝ) : |P u| ≤ 1 := by
    apply phaseNorm
    intro t
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (Real.abs_cos_le_one _)
  have hjc := weightCont J hjb (fun u _ => (hJ u).continuousAt) a hap
  have hpc := weightCont P hpb (fun u hu => (hP u hu).continuousAt) a hap
  let f := fun r : ℝ => r * J (a / r)
  let g := fun r : ℝ => r ^ 3 * J (a / r) * (16 / a^2)
  let T := fun r : ℝ => r ^ 3 * P (a / r) * (-1 / a) + r ^ 4 * J (a / r) * (4 / a^2)
  have hf : IntervalIntegrable f volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    simpa only [pow_one, f] using hjc 1 (by decide)
  have hg : IntervalIntegrable g volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      ((hjc 3 (by decide)).mul continuousOn_const)
  have ht : ContinuousOn T (Icc 0 1) :=
    ((hpc 3 (by decide)).mul continuousOn_const).add
      ((hjc 4 (by decide)).mul continuousOn_const)
  have hder (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) : HasDerivAt T (f r + g r) r := by
    have hrp : 0 < r := hr.1
    have hd : HasDerivAt (fun s : ℝ => a / s) ((0 * r - a * 1) / r ^ 2) r :=
      (hasDerivAt_const r a).div (hasDerivAt_id' r) hrp.ne'
    have hp := (hP (a / r) (div_pos hap hrp)).comp r hd
    have hj := (hJ (a / r)).comp r hd
    have h3 := (((hasDerivAt_id' r).pow 3).mul hp).mul_const (-1 / a)
    have h4 := (((hasDerivAt_id' r).pow 4).mul hj).mul_const (4 / a^2)
    apply (h3.add h4).congr_deriv
    simp only [Function.comp_apply, Pi.pow_apply, f, g]
    norm_num
    field_simp
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := T) (f' := fun r => f r + g r) zero_le_one ht hder (hf.add hg)
  rw [intervalIntegral.integral_add hf hg] at he
  have ht1 : T 1 = -P a / a + 4 / a^2 * J a := by
    simp only [T, one_pow, one_mul, div_one]
    ring
  have ht0 : T 0 = 0 := by simp [T]
  rw [ht1, ht0, sub_zero] at he
  change |(∫ r in (0:ℝ)..1, f r) - _| ≤ _
  rw [← he, sub_add_cancel_left, abs_neg, ← Real.norm_eq_abs]
  have hb (r : ℝ) (hr : r ∈ uIoc (0:ℝ) 1) : ‖g r‖ ≤ 16 * M / (a^2 * Real.sqrt a) := by
    rw [uIoc_of_le zero_le_one] at hr
    have hrp : 0 < r := hr.1
    have hra : a ≤ a / r := (le_div_iff₀ hrp).mpr (mul_le_of_le_one_right hap.le hr.2)
    have hm := (hbound (a / r) (ha.trans hra)).1
    rw [X, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hm
    have hb : |J (a / r)| ≤ M / Real.sqrt a := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hap), mul_comm]
      exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hra) (abs_nonneg _)).trans hm
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos hrp 3),
      abs_of_pos (show 0 < 16 / a ^ 2 by positivity)]
    calc
      _ ≤ (M / Real.sqrt a) * (16 / a^2) := by
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hrp.le hr.2)).trans hb)
          (by positivity)
      _ = _ := by ring
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hb

-- Remove the constant amplitude and estimate the remainder by integration by parts.
private theorem ampWD (a x : ℝ) :
    HasDerivAt (W a) ((((2 * a : ℝ) : ℂ) * Complex.I) * (x : ℂ) * W a x) x := by
  have h := ((((hasDerivAt_pow 2 x).const_mul a).ofReal_comp).mul_const Complex.I).cexp
  unfold W
  convert h using 1
  push_cast
  ring

private theorem ampNorm (a x : ℝ) : ‖W a x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem ampErr (F D : ℝ → ℝ)
    (hD : ∀ x ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 D x)
    (hF : ∀ x ∈ Icc (0:ℝ) 1, F x - Real.sqrt 2 = D x * x) :
    Tendsto (fun a : ℝ => (Real.sqrt a : ℂ) *
      (∫ x in (0:ℝ)..1, ((F x - Real.sqrt 2 : ℝ) : ℂ) * W a x)) atTop (𝓝 0) := by
  let d : ℝ → ℂ := fun x => (D x : ℂ)
  let d' : ℝ → ℂ := fun x => ((deriv D x : ℝ) : ℂ)
  have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt d (d' x) x := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    exact ((hD x hx).differentiableAt one_ne_zero).hasDerivAt.ofReal_comp
  have hdc : ContinuousOn d' (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    have h : ContinuousAt (deriv D) x :=
      ((hD x hx).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    exact (Complex.continuous_ofReal.continuousAt.comp h).continuousWithinAt
  let M := ‖d 1‖ + ‖d 0‖ + ∫ x in (0:ℝ)..1, ‖d' x‖
  refine squeeze_zero_norm' ?_ (Real.tendsto_sqrt_atTop.const_div_atTop (M / 2))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  let z : ℂ := ((2 * a : ℝ) : ℂ) * Complex.I
  let w' : ℝ → ℂ := fun x => z * (x : ℂ) * W a x
  have hw : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (W a) (w' x) x := fun x _ => ampWD a x
  have hwc : Continuous w' := by
    unfold w' W
    fun_prop
  let B := ∫ x in (0:ℝ)..1, ((F x - Real.sqrt 2 : ℝ) : ℂ) * W a x
  have hB : z * B = d 1 * W a 1 - d 0 * W a 0 - ∫ x in (0:ℝ)..1, d' x * W a x := by
    rw [← intervalIntegral.integral_mul_deriv_eq_deriv_mul hd hw hdc.intervalIntegrable
      (hwc.intervalIntegrable _ _)]
    unfold B
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    dsimp only [d,w']
    rw [hF x hx, Complex.ofReal_mul]
    ring
  have hbound : ‖z * B‖ ≤ M := by
    rw [hB]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · simpa only [norm_mul, ampNorm, mul_one] using norm_sub_le (d 1 * W a 1) (d 0 * W a 0)
    · simpa only [norm_mul, ampNorm, mul_one] using
        (intervalIntegral.norm_integral_le_integral_norm (f := fun x => d' x * W a x)
          (μ := volume) (zero_le_one : (0:ℝ) ≤ 1))
  have hz : ‖z‖ = 2 * a := by
    unfold z
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  rw [norm_mul, hz] at hbound
  change ‖(Real.sqrt a : ℂ) * B‖ ≤ M / 2 / Real.sqrt a
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    le_div_iff₀ (Real.sqrt_pos.2 ha), le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  calc
    _ = 2 * (Real.sqrt a)^2 * ‖B‖ := by ring
    _ ≤ M := by rw [Real.sq_sqrt ha.le]; exact hbound

private def ampD (x : ℝ) := x * Real.sqrt 2 /
  (Real.sqrt (2 - x^2) * (Real.sqrt 2 + Real.sqrt (2 - x^2)))

private theorem ampPos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 < 2 - x^2 := by
  nlinarith [hx.1, hx.2]

private theorem ampSmooth {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 1 ampD x := by
  have hs : ContDiffAt ℝ 1 (fun y : ℝ => Real.sqrt (2 - y ^ 2)) x :=
    (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (ampPos hx).ne'
  have hpos := Real.sqrt_pos.2 (ampPos hx)
  exact (contDiffAt_id.mul contDiffAt_const).div
    (hs.mul (contDiffAt_const.add hs)) (by dsimp; positivity)

private theorem ampEq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : U x - Real.sqrt 2 = ampD x * x := by
  have hpos := Real.sqrt_pos.2 (ampPos hx)
  have hsq := Real.sq_sqrt (ampPos hx).le
  have hs2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold U ampD
  field_simp
  linear_combination - Real.sqrt (2 - x^2) * hs2 - Real.sqrt 2 * hsq

theorem Uerr : Tendsto (fun a : ℝ => (Real.sqrt a : ℂ) *
    (∫ x in (0:ℝ)..1, ((U x - Real.sqrt 2 : ℝ) : ℂ) * W a x)) atTop (𝓝 0) :=
  ampErr U ampD (fun _ hx => ampSmooth hx) (fun _ hx => ampEq hx)

theorem Verr : Tendsto (fun a : ℝ => (Real.sqrt a : ℂ) *
    (∫ x in (0:ℝ)..1, ((V x - Real.sqrt 2 : ℝ) : ℂ) * W a x)) atTop (𝓝 0) := by
  refine ampErr V (fun x => ampD x - x * U x) ?_ ?_
  · intro x hx
    have hs : ContDiffAt ℝ 1 (fun y : ℝ => Real.sqrt (2 - y ^ 2)) x :=
      (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (ampPos hx).ne'
    have hu : ContDiffAt ℝ 1 U x :=
      contDiffAt_const.div hs (Real.sqrt_pos.2 (ampPos hx)).ne'
    exact (ampSmooth hx).sub (contDiffAt_id.mul hu)
  · intro x hx
    unfold V
    linear_combination ampEq hx

-- Rescale the Fresnel half-line limit of lixiang90 and contributors (AnalyticNumberTheory).
theorem fres
    (hf : Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R,
      Complex.exp (2 * (π : ℂ) * ((x^2 : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 ((1 + Complex.I)/4))) :
    Tendsto G atTop (𝓝 C) := by
  let f : ℝ → ℂ := fun x => Complex.exp (2 * (π : ℂ) * ((x^2 : ℝ) : ℂ) * Complex.I)
  have ht : Tendsto (fun a : ℝ => Real.sqrt (a / (2*π))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const (by positivity : 0 < 2*π))
  refine ((hf.comp ht).const_mul (Real.sqrt (2*π) : ℂ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  let d := Real.sqrt (a / (2*π))
  have hd : 0 < d := by unfold d; positivity
  have hW : W a = fun x => f (d*x) := by
    funext x
    have hx : 2 * π * (d*x)^2 = a*x^2 := by
      unfold d
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
    unfold W f
    rw [← hx, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  change (Real.sqrt (2*π) : ℂ) * (∫ x in (0 : ℝ)..d, f x) =
    (Real.sqrt a : ℂ) * (∫ x in (0 : ℝ)..1, W a x)
  rw [hW, intervalIntegral.integral_comp_mul_left f hd.ne', mul_zero, mul_one,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  have hcoef : Real.sqrt a * d⁻¹ = Real.sqrt (2 * π) := by
    unfold d
    rw [Real.sqrt_div ha.le]
    field_simp
  rw [hcoef]

-- Combine the uniform estimates.
theorem finish_bound (M a T : ℝ) (_hM : 0 < M) (ha : 1 ≤ a) (hx : |X a| ≤ M)
    (hy : |Y a - K * Real.sin (a - π/4)| ≤ M / a)
    (ht : |T - (-P a / a + 4 / a^2 * J a)| ≤ 16 * M / (a^2 * Real.sqrt a)) :
    |2*T - (- 2 * Real.sqrt (2 / Real.pi) * (a ^ (- (3 / 2 : ℝ))) *
      Real.sin (a - Real.pi / 4))| ≤ (42 * M) * (a ^ (- (5 / 2 : ℝ))) := by
  have ha' : 0 < a := by linarith
  have hs : 0 < Real.sqrt a := Real.sqrt_pos_of_pos ha'
  have hd : 0 < a ^ 2 * Real.sqrt a := by positivity
  have hr3 : a ^ (- (3 / 2 : ℝ)) = (a * Real.sqrt a)⁻¹ := by
    rw [Real.rpow_neg ha'.le, show (3 / 2 : ℝ) = 1 + 1/2 by norm_num,
      Real.rpow_add ha', Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hr5 : a ^ (- (5 / 2 : ℝ)) = (a^2 * Real.sqrt a)⁻¹ := by
    rw [Real.rpow_neg ha'.le, show (5 / 2 : ℝ) = 2 + 1/2 by norm_num,
      Real.rpow_add ha', Real.rpow_two, ← Real.sqrt_eq_rpow]
  have hy' := (le_div_iff₀ ha').mp hy
  have ht' := (le_div_iff₀ hd).mp ht
  rw [← abs_of_pos ha', ← abs_mul, abs_of_pos ha'] at hy'
  rw [← abs_of_pos hd, ← abs_mul] at ht'
  rw [hr3, hr5, ← div_eq_mul_inv (42 * M), le_div_iff₀ hd]
  have hden : ∀ z : ℝ, |z| * (a^2 * Real.sqrt a) = |z * (a^2 * Real.sqrt a)| := by
    intro z
    rw [abs_mul, abs_of_pos hd]
  rw [hden]
  have heq : (2*T - (- 2 * Real.sqrt (2 / Real.pi) * (a * Real.sqrt a)⁻¹ *
      Real.sin (a - Real.pi / 4))) * (a^2 * Real.sqrt a) =
      2 * ((T - (-P a / a + 4 / a^2 * J a)) * (a^2 * Real.sqrt a)) +
      8 * X a - 2 * ((Y a - K * Real.sin (a - π/4)) * a) := by
    unfold X Y K
    field_simp
    ring
  rw [heq]
  obtain ⟨hlx, hux⟩ := abs_le.mp hx
  obtain ⟨hly, huy⟩ := abs_le.mp hy'
  obtain ⟨hlt, hut⟩ := abs_le.mp ht'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

-- Determine both coordinates of the limiting amplitude.
private def T (F : ℝ → ℝ) (a : ℝ) : ℂ :=
  ((2 / π * Real.sqrt a : ℝ) : ℂ) * ∫ x in (0:ℝ)..1, (F x : ℂ) * W a x

private theorem tlim (F : ℝ → ℝ) (hF : ContinuousOn F (Icc 0 1))
    (hf : Tendsto G atTop (𝓝 C))
    (herr : Tendsto (fun a : ℝ => (Real.sqrt a : ℂ) *
      (∫ x in (0:ℝ)..1, ((F x - Real.sqrt 2 : ℝ) : ℂ) * W a x)) atTop (𝓝 0)) :
    Tendsto (T F) atTop (𝓝 (((2 / π * Real.sqrt 2 : ℝ) : ℂ) * C)) := by
  have hl := (herr.add (hf.const_mul (Real.sqrt 2 : ℂ))).const_mul ((2 / π : ℝ) : ℂ)
  rw [zero_add, ← mul_assoc, ← Complex.ofReal_mul] at hl
  refine hl.congr' (Eventually.of_forall fun a => ?_)
  have hw : Continuous (W a) := by unfold W; fun_prop
  have h1 : IntervalIntegrable (fun x => (F x : ℂ) * W a x) volume 0 1 :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (by rwa [uIcc_of_le zero_le_one] : ContinuousOn F (uIcc 0 1))).mul hw.continuousOn).intervalIntegrable
  have h2 : IntervalIntegrable (fun x => (Real.sqrt 2 : ℂ) * W a x) volume 0 1 :=
    (continuous_const.mul hw).intervalIntegrable _ _
  unfold G T
  simp only [Complex.ofReal_sub, sub_mul, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, Complex.ofReal_mul]
  ring

private theorem tc :
    ((2 / π * Real.sqrt 2 : ℝ) : ℂ) * C =
      ((K * (Real.sqrt 2 / 2) : ℝ) : ℂ) * (1 + Complex.I) := by
  have h : 2 / π * Real.sqrt 2 * Real.sqrt (2 * π) / 4 =
      K * (Real.sqrt 2 / 2) := by
    unfold K
    rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
    have hp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
    field_simp
    nlinarith [Real.sq_sqrt Real.pi_pos.le]
  unfold C
  rw [← h]
  push_cast
  ring

private theorem parts (F : ℝ → ℝ) (hF : ContinuousOn F (Icc 0 1)) (a : ℝ) :
    (T F a).re = (2 / π * Real.sqrt a) * (∫ x in (0:ℝ)..1, F x * Real.cos (a*x^2)) ∧
    (T F a).im = (2 / π * Real.sqrt a) * (∫ x in (0:ℝ)..1, F x * Real.sin (a*x^2)) := by
  have hw : Continuous (W a) := by unfold W; fun_prop
  have hi : IntervalIntegrable (fun x => (F x : ℂ) * W a x) volume 0 1 :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (by rwa [uIcc_of_le zero_le_one] : ContinuousOn F (uIcc 0 1))).mul hw.continuousOn).intervalIntegrable
  have hr := Complex.reCLM.intervalIntegral_comp_comm hi
  have hs := Complex.imCLM.intervalIntegral_comp_comm hi
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, W, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hr hs
  unfold T W
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, ← hr, ← hs]
  exact ⟨rfl,rfl⟩

private theorem lims (hf : Tendsto G atTop (𝓝 C)) :
    (Tendsto (fun a => X a - K * Real.cos (a - π/4)) atTop (𝓝 0)) ∧
    (Tendsto (fun a => Y a - K * Real.sin (a - π/4)) atTop (𝓝 0)) := by
  have hU : ContinuousOn U (Icc 0 1) := by
    unfold U
    exact continuousOn_const.div (by fun_prop) fun x hx => (Real.sqrt_pos.mpr (ampPos hx)).ne'
  have hV : ContinuousOn V (Icc 0 1) := by
    unfold V
    exact (show ContinuousOn (fun x:ℝ => 1 - x^2) (Icc 0 1) by fun_prop).mul hU
  have hj := tlim U hU hf Uerr
  have hp := tlim V hV hf Verr
  rw [tc] at hj hp
  have coords (F : ℝ → ℝ)
      (h : Tendsto (T F) atTop (𝓝 (((K * (Real.sqrt 2 / 2) : ℝ) : ℂ) * (1 + Complex.I)))) :
      Tendsto (fun a => (T F a).re - K*(Real.sqrt 2/2)) atTop (𝓝 0) ∧
      Tendsto (fun a => (T F a).im - K*(Real.sqrt 2/2)) atTop (𝓝 0) := by
    have r := (Complex.continuous_re.tendsto _).comp h
    have i := (Complex.continuous_im.tendsto _).comp h
    simp [Function.comp_def, Complex.mul_re, Complex.mul_im] at r i
    exact ⟨by simpa using r.sub_const (K*(Real.sqrt 2/2)),
      by simpa using i.sub_const (K*(Real.sqrt 2/2))⟩
  obtain ⟨hr, hi⟩ := coords U hj
  obtain ⟨hs, ht⟩ := coords V hp
  have comb (F : ℝ → ℝ) (hF : ContinuousOn F (Icc 0 1)) (a c d : ℝ) :
      (∫ x in (0:ℝ)..1, F x * (c * Real.cos (a*x^2) + d * Real.sin (a*x^2))) =
        c * (∫ x in (0:ℝ)..1, F x * Real.cos (a*x^2)) +
        d * (∫ x in (0:ℝ)..1, F x * Real.sin (a*x^2)) := by
    have hu : ContinuousOn F (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
    have hc : IntervalIntegrable (fun x => c * (F x * Real.cos (a*x^2))) volume 0 1 :=
      (continuousOn_const.mul (hu.mul (by fun_prop))).intervalIntegrable
    have hd : IntervalIntegrable (fun x => d * (F x * Real.sin (a*x^2))) volume 0 1 :=
      (continuousOn_const.mul (hu.mul (by fun_prop))).intervalIntegrable
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hc hd]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  constructor
  · have h := (bootProd _ Real.cos hr Real.abs_cos_le_one).add
      (bootProd _ Real.sin hi Real.abs_sin_le_one)
    rw [add_zero] at h
    refine h.congr' (Eventually.of_forall fun a => ?_)
    dsimp only [X]
    rw [jsub, (parts U hU a).1, (parts U hU a).2, Real.cos_sub a (π/4),
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp_rw [Real.cos_sub]
    rw [comb U hU]
    ring
  · have h := (bootProd _ Real.sin hs Real.abs_sin_le_one).sub
      (bootProd _ Real.cos ht Real.abs_cos_le_one)
    rw [sub_zero] at h
    refine h.congr' (Eventually.of_forall fun a => ?_)
    dsimp only [Y]
    rw [psub, (parts V hV a).1, (parts V hV a).2, Real.sin_sub a (π/4),
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have he (x : ℝ) : Real.sin (a - a*x^2) =
        Real.sin a * Real.cos (a*x^2) + (-Real.cos a) * Real.sin (a*x^2) := by
      rw [Real.sin_sub, neg_mul, sub_eq_add_neg]
    simp_rw [he]
    rw [comb V hV]
    ring

end Shear
end

open Shear

theorem Conjectures.Goldbach.Ms04ShiftedArchimedeanBesselShearProfile : (letI := Classical.propDecidable;
let J0 : ℝ → ℝ := fun u =>
  (1 / (2 * Real.pi)) *
    intervalIntegral (fun theta : ℝ => Real.cos (u * Real.sin theta))
      0 (2 * Real.pi) MeasureTheory.volume
let Phi_bessel : ℝ → ℝ := fun a =>
  2 * intervalIntegral (fun r : ℝ => r * J0 (a / r)) 0 1 MeasureTheory.volume
Phi_bessel 0 = 1 ∧
∃ C_B : ℝ, 0 < C_B ∧
  ∀ a : ℝ, 1 ≤ a →
    |Phi_bessel a -
      (- 2 * Real.sqrt (2 / Real.pi) * (a ^ (- (3 / 2 : ℝ))) * Real.sin (a - Real.pi / 4))| ≤
      C_B * (a ^ (- (5 / 2 : ℝ)))) := by
  intro J0 Phi_bessel
  have hj : J0 = J := funext fullJ
  have hJ : J 0 = 1 := by
    simp [J]
  dsimp only [Phi_bessel]
  rw [hj]
  constructor
  · simp [hJ, integral_id]
  · have hf := fres LixiangAnalyticNumberTheory.AnalyticTools.tendsto_integral_fresnel_half
    obtain ⟨hx, hy⟩ := lims hf
    obtain ⟨M, hM, hb⟩ := improve xder zder hx hy
    refine ⟨42 * M, by positivity, ?_⟩
    intro a ha
    exact finish_bound M a _ hM ha (hb a ha).1 (hb a ha).2 (radial Jder Pder M hM hb a ha)

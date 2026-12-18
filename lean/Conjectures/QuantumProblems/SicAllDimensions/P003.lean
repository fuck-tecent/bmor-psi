import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Basic.Complex.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.GroupWithZero

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
namespace SIC
theorem ratCast_eq_zero_of_irrational_mul {τ : ℝ} (hτ : Irrational τ) {a b : ℚ}
    (h : (a : ℝ) * τ = (b : ℝ)) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    by_contra ha
    exact (irrational_ratCast_mul_iff.mpr ⟨ha, hτ⟩) ⟨b, h.symm⟩
  exact ⟨ha, by simpa [ha] using h.symm⟩
lemma intCast_add_intCast_mul_eq_iff_of_irrational (τ : ℝ) (hirr : Irrational τ)
    (m n m' n' : ℤ) :
    (m : ℂ) + (n : ℂ) * τ = (m' : ℂ) + (n' : ℂ) * τ ↔ m = m' ∧ n = n' := by
  constructor
  · intro h
    have hreal : (m : ℝ) + (n : ℝ) * τ = (m' : ℝ) + (n' : ℝ) * τ := by
      simpa using congrArg Complex.re h
    have hrel : (((n - n' : ℤ) : ℚ) : ℝ) * τ = (((m' - m : ℤ) : ℚ) : ℝ) := by
      push_cast
      linear_combination hreal
    have hn : n = n' := by
      have h := (ratCast_eq_zero_of_irrational_mul hirr hrel).1
      exact sub_eq_zero.mp (by exact_mod_cast h)
    subst n'
    have hm : (m : ℝ) = (m' : ℝ) := by nlinarith [hreal]
    exact ⟨by exact_mod_cast hm, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl
end SIC
end

section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
namespace SIC
def doubleSineKernel (z ω₁ ω₂ t : ℝ) : ℝ :=
  (sinh ((ω₁ + ω₂ - 2 * z) * t) / (sinh (ω₁ * t) * sinh (ω₂ * t))
    - (ω₁ + ω₂ - 2 * z) / (ω₁ * ω₂ * t)) / t
private lemma sinh_sub_sub_sinh_add (x y : ℝ) :
    sinh (x - y) - sinh (x + y) = -2 * cosh x * sinh y := by
  simp [sinh_add, sinh_sub]; ring
lemma doubleSineKernel_shift_sub (z ω₁ ω₂ t : ℝ)
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (ht : 0 < t) :
    doubleSineKernel (z + ω₁) ω₁ ω₂ t - doubleSineKernel z ω₁ ω₂ t =
    (2 / (ω₂ * t) - 2 * cosh ((ω₂ - 2 * z) * t) / sinh (ω₂ * t)) / t := by
  unfold doubleSineKernel
  have hs₁ : sinh (ω₁ * t) ≠ 0 := ne_of_gt (sinh_pos_iff.mpr (mul_pos hω₁ ht))
  have hs₂ : sinh (ω₂ * t) ≠ 0 := ne_of_gt (sinh_pos_iff.mpr (mul_pos hω₂ ht))
  rw [show (sinh ((ω₁ + ω₂ - 2 * (z + ω₁)) * t) / (sinh (ω₁ * t) * sinh (ω₂ * t)) -
          (ω₁ + ω₂ - 2 * (z + ω₁)) / (ω₁ * ω₂ * t)) / t -
        (sinh ((ω₁ + ω₂ - 2 * z) * t) / (sinh (ω₁ * t) * sinh (ω₂ * t)) -
          (ω₁ + ω₂ - 2 * z) / (ω₁ * ω₂ * t)) / t
      = (sinh ((ω₁ + ω₂ - 2 * (z + ω₁)) * t) / (sinh (ω₁ * t) * sinh (ω₂ * t))
          - sinh ((ω₁ + ω₂ - 2 * z) * t) / (sinh (ω₁ * t) * sinh (ω₂ * t))
          - ((ω₁ + ω₂ - 2 * (z + ω₁)) / (ω₁ * ω₂ * t) -
             (ω₁ + ω₂ - 2 * z) / (ω₁ * ω₂ * t))) / t
      from by ring]
  rw [div_sub_div_same (sinh _) (sinh _),
      show (ω₁ + ω₂ - 2 * (z + ω₁)) * t = (ω₂ - 2 * z) * t - ω₁ * t from by ring,
      show (ω₁ + ω₂ - 2 * z) * t = (ω₂ - 2 * z) * t + ω₁ * t from by ring,
      sinh_sub_sub_sinh_add]
  rw [show (ω₁ + ω₂ - 2 * (z + ω₁)) / (ω₁ * ω₂ * t) - (ω₁ + ω₂ - 2 * z) / (ω₁ * ω₂ * t)
      = -2 / (ω₂ * t) from by field_simp; ring]
  field_simp; ring
def doubleSineLogIntegral (z ω₁ ω₂ : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), doubleSineKernel z ω₁ ω₂ t
def doubleSine (z ω₁ ω₂ : ℝ) : ℝ :=
  exp (-doubleSineLogIntegral z ω₁ ω₂ / 2)
abbrev doubleSine' (z τ : ℝ) : ℝ := doubleSine z τ 1
lemma abs_sinh_le_exp_half (x : ℝ) : |sinh x| ≤ exp (|x|) / 2 := by
  rw [abs_sinh, sinh_eq]; linarith [exp_nonneg (-|x|)]
lemma sinh_sub_id_isBigO :
    (fun x : ℝ => sinh x - x) =O[nhds 0] (fun x => x ^ 3) := by
  rw [show (fun x : ℝ => sinh x - x) = fun x =>
      ((exp x - (1 + x + x ^ 2 / 2)) -
       (exp (-x) - (1 - x + x ^ 2 / 2))) / 2 from by
    ext x; rw [sinh_eq]; ring]
  have h1 := exp_sub_sum_range_isBigO_pow (n := 3)
  simp [Finset.sum_range_succ, Nat.factorial] at h1
  have hneg : Tendsto (fun x : ℝ => -x) (nhds 0) (nhds (0 : ℝ)) :=
    (continuous_neg.tendsto 0).congr (fun _ => rfl)
      |>.mono_right (by rw [neg_zero])
  have h2 : (fun x : ℝ => exp (-x) - (1 - x + x ^ 2 / 2))
      =O[nhds 0] (fun x => x ^ 3) :=
    ((h1.comp_tendsto hneg).congr_left
      (fun x => by simp [Function.comp]; ring)).trans
    ((isBigO_refl _ _).neg_left.congr_left
      (fun x => by simp [Function.comp]; ring))
  exact (h1.sub h2).const_mul_left (1 / 2)
    |>.congr_left (fun x => by ring)
lemma doubleSineKernel_continuousOn {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (z : ℝ) :
    ContinuousOn (doubleSineKernel z ω₁ ω₂) (Ioi 0) := by
  unfold doubleSineKernel
  apply ContinuousOn.div
  · apply ContinuousOn.sub
    · apply ContinuousOn.div
      · exact (continuous_sinh.comp
          (continuous_const.mul continuous_id')).continuousOn
      · exact (ContinuousOn.mul
          (continuous_sinh.comp
            (continuous_const.mul continuous_id')).continuousOn
          (continuous_sinh.comp
            (continuous_const.mul continuous_id')).continuousOn)
      · intro t ht; simp only [mem_Ioi] at ht
        exact ne_of_gt (mul_pos (sinh_pos_iff.mpr (mul_pos hω₁ ht))
                                (sinh_pos_iff.mpr (mul_pos hω₂ ht)))
    · apply ContinuousOn.div
      · exact continuousOn_const
      · exact (continuous_const.mul continuous_id').continuousOn
      · intro t ht; simp only [mem_Ioi] at ht
        exact ne_of_gt (mul_pos (mul_pos hω₁ hω₂) ht)
  · exact continuous_id'.continuousOn
  · intro t ht; simp only [mem_Ioi] at ht; exact ne_of_gt ht
private lemma sinh_mul_isEquivalent_exp_atTop (ω : ℝ) (hω : 0 < ω) :
    (fun t : ℝ => sinh (ω * t)) ~[atTop] (fun t => exp (ω * t) / 2) := by
  apply isEquivalent_of_tendsto_one
  have he : Tendsto (fun t : ℝ => exp (-2 * ω * t)) atTop (nhds 0) :=
    tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * ω < 0))
  convert (tendsto_const_nhds (x := (1 : ℝ))).sub he using 1
  · funext t
    change sinh (ω * t) / (exp (ω * t) / 2) = 1 - exp (-2 * ω * t)
    rw [sinh_eq]
    field_simp [exp_ne_zero]
    rw [mul_sub, mul_one, ← exp_add]
    congr 1
    ring_nf
  · norm_num
private lemma sinh_ratio_isBigO_exp_neg (a ω₁ ω₂ : ℝ)
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) :
    (fun t : ℝ => sinh (a * t) / (sinh (ω₁ * t) * sinh (ω₂ * t) * t))
      =O[atTop] (fun t => exp (- (ω₁ + ω₂ - |a|) * t)) := by
  have hnum : (fun t : ℝ => sinh (a * t)) =O[atTop] (fun t => exp (|a| * t)) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
    calc
      |sinh (a * t)| ≤ exp (|a| * t) / 2 := by
        simpa [abs_mul, abs_of_nonneg ht] using abs_sinh_le_exp_half (a * t)
      _ ≤ 1 * exp (|a| * t) := by rw [one_mul]; linarith [exp_pos (|a| * t)]
  have h₁ := (sinh_mul_isEquivalent_exp_atTop ω₁ hω₁).inv.isBigO
  have h₂ := (sinh_mul_isEquivalent_exp_atTop ω₂ hω₂).inv.isBigO
  have ht : (fun t : ℝ => t⁻¹) =O[atTop] (fun _ => (1 : ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_inv, abs_of_nonneg (by linarith : 0 ≤ t), norm_one,
      one_mul, inv_le_one₀ (by linarith : 0 < t)]
    exact ht
  have h := ((hnum.mul h₁).mul h₂).mul ht
  have h' : (fun t : ℝ => sinh (a * t) / (sinh (ω₁ * t) * sinh (ω₂ * t) * t))
      =O[atTop] (fun t => 4 * exp (- (ω₁ + ω₂ - |a|) * t)) := by
    apply h.congr'
    · filter_upwards with t
      simp only [Pi.inv_apply]
      simp [div_eq_mul_inv]
      ring
    · filter_upwards with t
      simp only [Pi.inv_apply]
      rw [show (exp (ω₁ * t) / 2)⁻¹ = 2 * exp (- (ω₁ * t)) by
        rw [exp_neg]; field_simp,
        show (exp (ω₂ * t) / 2)⁻¹ = 2 * exp (- (ω₂ * t)) by
        rw [exp_neg]; field_simp]
      calc
        exp (|a| * t) * (2 * exp (- (ω₁ * t))) * (2 * exp (- (ω₂ * t))) * 1 =
            4 * (exp (|a| * t) * exp (- (ω₁ * t)) * exp (- (ω₂ * t))) := by ring
        _ = 4 * exp (|a| * t + -(ω₁ * t) + -(ω₂ * t)) := by rw [exp_add, exp_add]
        _ = 4 * exp (- (ω₁ + ω₂ - |a|) * t) := by congr 2; ring
  exact h'.trans ((isBigO_refl _ _).const_mul_left 4)
private lemma sinh_ratio_integrableOn_Ioi_one (a ω₁ ω₂ : ℝ)
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (ha : |a| < ω₁ + ω₂) :
    IntegrableOn (fun t : ℝ => sinh (a * t) /
      (sinh (ω₁ * t) * sinh (ω₂ * t) * t)) (Ioi 1) := by
  apply integrable_of_isBigO_exp_neg (by linarith : 0 < ω₁ + ω₂ - |a|)
  · apply ContinuousOn.div
    · exact (continuous_sinh.comp (continuous_const.mul continuous_id')).continuousOn
    · exact ((continuous_sinh.comp (continuous_const.mul continuous_id')).mul
        (continuous_sinh.comp (continuous_const.mul continuous_id')) |>.mul
        continuous_id').continuousOn
    · intro t ht
      simp only [mem_Ici] at ht
      have ht0 : 0 < t := zero_lt_one.trans_le ht
      exact ne_of_gt (mul_pos (mul_pos (sinh_pos_iff.mpr (mul_pos hω₁ ht0))
        (sinh_pos_iff.mpr (mul_pos hω₂ ht0))) ht0)
  · exact sinh_ratio_isBigO_exp_neg a ω₁ ω₂ hω₁ hω₂
private lemma const_div_mul_sq_integrableOn_Ioi_one (a ω₁ ω₂ : ℝ) :
    IntegrableOn (fun t : ℝ => a / (ω₁ * ω₂ * (t * t))) (Ioi 1) := by
  have h := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos
  apply (h.const_mul (a / (ω₁ * ω₂))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [mem_Ioi] at ht
  rw [rpow_neg (by positivity : 0 ≤ t), rpow_two]
  field_simp
theorem doubleSineKernel_integrableOn_Ioi_one
    (z ω₁ ω₂ : ℝ) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂)
    (hz : 0 < z) (hzu : z < ω₁ + ω₂) :
    IntegrableOn (doubleSineKernel z ω₁ ω₂) (Ioi (1 : ℝ)) := by
  let a := ω₁ + ω₂ - 2 * z
  have ha : |a| < ω₁ + ω₂ := by
    simp only [a]
    rw [abs_lt]
    constructor <;> linarith
  apply (sinh_ratio_integrableOn_Ioi_one a ω₁ ω₂ hω₁ hω₂ ha).sub
      (const_div_mul_sq_integrableOn_Ioi_one a ω₁ ω₂) |>.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [mem_Ioi] at ht
  have ht0 : 0 < t := by linarith
  have hs₁ : sinh (ω₁ * t) ≠ 0 := ne_of_gt (sinh_pos_iff.mpr (mul_pos hω₁ ht0))
  have hs₂ : sinh (ω₂ * t) ≠ 0 := ne_of_gt (sinh_pos_iff.mpr (mul_pos hω₂ ht0))
  change sinh (a * t) / (sinh (ω₁ * t) * sinh (ω₂ * t) * t) -
      a / (ω₁ * ω₂ * (t * t)) = doubleSineKernel z ω₁ ω₂ t
  simp only [doubleSineKernel, a]
  field_simp [hω₁.ne', hω₂.ne', hs₁, hs₂]
private lemma sinh_mul_sub_isBigO (c : ℝ) :
    (fun t : ℝ => sinh (c * t) - c * t) =O[nhds 0] (fun t => t ^ 3) := by
  have hc : Tendsto (fun t : ℝ => c * t) (nhds 0) (nhds 0) := by
    have h : Continuous (fun t : ℝ => c * t) := continuous_const.mul continuous_id
    simpa using h.tendsto 0
  have h := sinh_sub_id_isBigO.comp_tendsto hc
  exact h.trans (((isBigO_refl (fun t : ℝ => t ^ 3) (nhds 0)).const_mul_left (c ^ 3)).congr_left
    (fun t => by simp; ring))
private lemma doubleSineKernel_isBigO_one_nhdsWithin
    (z ω₁ ω₂ : ℝ) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) :
    (doubleSineKernel z ω₁ ω₂) =O[nhdsWithin 0 (Ioi 0)] (fun _ => (1 : ℝ)) := by
  let a := ω₁ + ω₂ - 2 * z
  let r := fun c t : ℝ => sinh (c * t) - c * t
  let N := fun t : ℝ => ω₁ * ω₂ * t * r a t - a * ω₁ * t * r ω₂ t -
    a * ω₂ * t * r ω₁ t - a * r ω₁ t * r ω₂ t
  let D := fun t : ℝ => ω₁ * ω₂ * t ^ 2 * sinh (ω₁ * t) * sinh (ω₂ * t)
  have hr (c : ℝ) : r c =O[nhds 0] (fun t : ℝ => t ^ 3) := sinh_mul_sub_isBigO c
  have ht : (fun t : ℝ => t) =O[nhds 0] (fun t => t) := isBigO_refl _ _
  have hfour : (fun t : ℝ => t * t ^ 3) =O[nhds 0] (fun t => t ^ 4) :=
    (isBigO_refl (fun t : ℝ => t ^ 4) (nhds 0)).congr_left (fun t => by ring)
  have hsix_four : (fun t : ℝ => t ^ 6) =O[nhds 0] (fun t => t ^ 4) :=
    (isLittleO_pow_pow (by omega : 4 < 6)).isBigO
  have hN : N =O[nhds 0] (fun t : ℝ => t ^ 4) := by
    have h1 := ((ht.mul (hr a)).trans hfour).const_mul_left (ω₁ * ω₂)
    have h2 := ((ht.mul (hr ω₂)).trans hfour).const_mul_left (a * ω₁)
    have h3 := ((ht.mul (hr ω₁)).trans hfour).const_mul_left (a * ω₂)
    have h4 := (((hr ω₁).mul (hr ω₂)).congr_right (fun t => by ring)).trans hsix_four
      |>.const_mul_left a
    exact (((h1.sub h2).sub h3).sub h4).congr_left (fun t => by simp only [N]; ring)
  have hmul (ω : ℝ) : (fun t : ℝ => sinh (ω * t)) ~[nhds 0] (fun t => ω * t) := by
    have hc : Tendsto (fun t : ℝ => ω * t) (nhds 0) (nhds 0) := by
      have h : Continuous (fun t : ℝ => ω * t) := continuous_const.mul continuous_id
      simpa using h.tendsto 0
    exact Real.isEquivalent_sinh.comp_tendsto hc
  have hD : D ~[nhds 0]
      (fun t : ℝ => ω₁ * ω₂ * t ^ 2 * (ω₁ * t) * (ω₂ * t)) := by
    have h := ((IsEquivalent.refl (l := nhds 0) (u := fun t : ℝ => ω₁ * ω₂ * t ^ 2)).mul
      (hmul ω₁)).mul (hmul ω₂)
    change (fun t : ℝ => ω₁ * ω₂ * t ^ 2 * sinh (ω₁ * t) * sinh (ω₂ * t)) ~[nhds 0]
      (fun t => ω₁ * ω₂ * t ^ 2 * (ω₁ * t) * (ω₂ * t)) at h
    exact h
  have hquot : (fun t => N t * (D t)⁻¹) =O[nhdsWithin 0 (Ioi 0)]
      (fun t : ℝ => t ^ 4 * (ω₁ * ω₂ * t ^ 2 * (ω₁ * t) * (ω₂ * t))⁻¹) :=
    (hN.mul hD.inv.isBigO).mono nhdsWithin_le_nhds
  have hright : (fun t : ℝ => t ^ 4 *
      (ω₁ * ω₂ * t ^ 2 * (ω₁ * t) * (ω₂ * t))⁻¹)
      =O[nhdsWithin 0 (Ioi 0)] (fun _ => (1 : ℝ)) := by
    apply IsBigO.of_bound ((ω₁ * ω₂)⁻¹ ^ 2)
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [mem_Ioi] at ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_one, mul_one]
    field_simp
    norm_num
  have hratio : (fun t => N t / D t) =O[nhdsWithin 0 (Ioi 0)] (fun _ => (1 : ℝ)) :=
    (hquot.trans hright).congr_left (fun t => by simp [div_eq_mul_inv])
  refine hratio.congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [mem_Ioi] at ht
  have hs₁ : sinh (ω₁ * t) ≠ 0 := ne_of_gt (sinh_pos_iff.mpr (mul_pos hω₁ ht))
  have hs₂ : sinh (ω₂ * t) ≠ 0 := ne_of_gt (sinh_pos_iff.mpr (mul_pos hω₂ ht))
  simp only [N, D, r, a, doubleSineKernel]
  field_simp
  ring
private lemma integrableOn_Ioc_zero_one_of_isBigO_one {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ioi 0))
    (hO : f =O[nhdsWithin 0 (Ioi 0)] (fun _ => (1 : ℝ))) :
    IntegrableOn f (Ioc 0 1) := by
  obtain ⟨C, hC⟩ := hO.bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
  obtain ⟨ε, hε, hC⟩ := hC
  let δ := min (ε / 2) 1
  have hδ : 0 < δ := lt_min (div_pos hε two_pos) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hsmall : IntegrableOn f (Ioc 0 δ) := by
    apply IntegrableOn.of_bound measure_Ioc_lt_top
    · exact (hcont.mono (t := Ioc 0 δ) fun _ ht => ht.1).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp only [mem_Ioc] at ht
      simpa using hC (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
                         exact lt_of_le_of_lt ht.2 hδε) ht.1
  have hlarge : IntegrableOn f (Ioc δ 1) := by
    apply IntegrableOn.mono_set
      ((hcont.mono (t := Icc δ 1) fun _ ht => hδ.trans_le ht.1).integrableOn_Icc)
    exact Ioc_subset_Icc_self
  rw [← Ioc_union_Ioc_eq_Ioc hδ.le hδ1]
  exact hsmall.union hlarge
theorem doubleSineKernel_integrableOn_Ioc_zero_one
    (z ω₁ ω₂ : ℝ) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) :
    IntegrableOn (doubleSineKernel z ω₁ ω₂) (Ioc (0 : ℝ) 1) := by
  exact integrableOn_Ioc_zero_one_of_isBigO_one
    (doubleSineKernel_continuousOn hω₁ hω₂ z)
    (doubleSineKernel_isBigO_one_nhdsWithin z ω₁ ω₂ hω₁ hω₂)
theorem doubleSineKernel_integrableOn_Ioi
    (z ω₁ ω₂ : ℝ) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂)
    (hz : 0 < z) (hzu : z < ω₁ + ω₂) :
    IntegrableOn (doubleSineKernel z ω₁ ω₂) (Ioi (0 : ℝ)) := by
  rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi (by linarith : (0:ℝ) ≤ 1)).symm]
  exact IntegrableOn.union
    (doubleSineKernel_integrableOn_Ioc_zero_one z ω₁ ω₂ hω₁ hω₂)
    (doubleSineKernel_integrableOn_Ioi_one z ω₁ ω₂ hω₁ hω₂ hz hzu)
end SIC
end
end

section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
namespace SIC
lemma hasSum_exp_inv_sinh {s : ℝ} (hs : 0 < s) :
    HasSum (fun n : ℕ => 2 * rexp (-(2 * ↑n + 1) * s)) (1 / sinh s) := by
  have hr : ‖rexp (-2 * s)‖ < 1 := by
    rw [Real.norm_of_nonneg (le_of_lt (exp_pos _)), exp_lt_one_iff]; linarith
  have hgeo := hasSum_geometric_of_norm_lt_one hr
  have h2 := hgeo.mul_left (2 * rexp (-s))
  have hfun : ∀ n : ℕ, 2 * rexp (-s) * rexp (-2 * s) ^ n =
      2 * rexp (-(2 * ↑n + 1) * s) := by
    intro n; rw [← Real.exp_nat_mul]; simp only [mul_comm, mul_assoc, mul_left_comm]
    congr 1; rw [← exp_add]; congr 1; ring
  simp_rw [hfun] at h2
  suffices h : 2 * rexp (-s) * (1 - rexp (-2 * s))⁻¹ = 1 / sinh s from h ▸ h2
  have hsh : sinh s ≠ 0 := ne_of_gt (sinh_pos_iff.mpr hs)
  have h1 : (1 : ℝ) - rexp (-2 * s) ≠ 0 := by
    have := (exp_lt_one_iff (x := -2 * s)).mpr (by linarith); linarith
  have key : 2 * rexp (-s) * sinh s = 1 - rexp (-2 * s) := by
    rw [sinh_eq]
    have h_prod1 : rexp (-s) * rexp s = 1 := by rw [← exp_add]; simp
    have h_prod2 : rexp (-s) * rexp (-s) = rexp (-2 * s) := by rw [← exp_add]; congr 1; ring
    nlinarith
  have h1' : (1 : ℝ) - rexp (-(2 * s)) ≠ 0 := by rwa [show -(2 * s) = -2 * s from by ring]
  field_simp
  rw [show -(2 * s) = -2 * s from by ring]
  linarith
lemma integrableOn_inv_sq_sub_inv_s_sinh :
    IntegrableOn (fun s => 1 / s ^ 2 - 1 / (s * sinh s)) (Ioi (0 : ℝ)) := by
  have hint : IntegrableOn (doubleSineKernel (1/2) 1 1) (Ioi (0 : ℝ)) :=
    doubleSineKernel_integrableOn_Ioi _ _ _ one_pos one_pos (by norm_num) (by norm_num)
  exact hint.neg.congr ((ae_restrict_mem measurableSet_Ioi).mono (fun s hs => by
    simp only [mem_Ioi] at hs; unfold doubleSineKernel; simp only [Pi.neg_apply, one_mul, mul_one]
    have hs0 : s ≠ 0 := ne_of_gt hs
    have hsh : sinh s ≠ 0 := ne_of_gt (sinh_pos_iff.mpr hs)
    norm_num; field_simp; ring))
lemma integrableOn_one_sub_cosh_div_s_sinh (α : ℝ) (hα : |α| < 1) :
    IntegrableOn (fun s => (1 - cosh (α * s)) / (s * sinh s)) (Ioi (0 : ℝ)) := by
  obtain ⟨hα_neg, hα_pos⟩ := abs_lt.mp hα
  set z := (1 - α) / 2 with hz_def
  have hz : 0 < z := by linarith
  have hzu : z < 2 := by linarith
  have hint1 : IntegrableOn (doubleSineKernel (z + 1) 1 1) (Ioi (0 : ℝ)) :=
    doubleSineKernel_integrableOn_Ioi _ _ _ one_pos one_pos (by linarith) (by linarith)
  have hint2 : IntegrableOn (doubleSineKernel z 1 1) (Ioi (0 : ℝ)) :=
    doubleSineKernel_integrableOn_Ioi _ _ _ one_pos one_pos hz (by linarith)
  have h_diff : IntegrableOn
      (fun s => 2 * (1 / s ^ 2 - cosh (α * s) / (s * sinh s))) (Ioi (0 : ℝ)) := by
    exact (hint1.sub hint2).congr ((ae_restrict_mem measurableSet_Ioi).mono (fun s hs => by
      simp only [mem_Ioi] at hs
      simp only [Pi.sub_apply]
      rw [doubleSineKernel_shift_sub z 1 1 s one_pos one_pos hs]
      have hs0 : s ≠ 0 := ne_of_gt hs
      have hsh : sinh s ≠ 0 := ne_of_gt (sinh_pos_iff.mpr hs)
      have hsimp : (1 : ℝ) - 2 * ((1 - α) / 2) = α := by ring
      rw [hsimp, one_mul, mul_comm α s]; field_simp))
  have h_full : IntegrableOn
      (fun s => 1 / s ^ 2 - cosh (α * s) / (s * sinh s)) (Ioi (0 : ℝ)) := by
    have h2 : IntegrableOn (fun s => (2:ℝ)⁻¹ • (2 * (1 / s ^ 2 -
        cosh (α * s) / (s * sinh s)))) (Ioi (0 : ℝ)) := h_diff.smul (2:ℝ)⁻¹
    exact h2.congr (ae_of_all _ (fun s => by simp))
  exact (h_full.sub integrableOn_inv_sq_sub_inv_s_sinh).congr
    ((ae_restrict_mem measurableSet_Ioi).mono (fun s hs => by
      simp only [mem_Ioi, Pi.sub_apply] at hs ⊢
      have hs0 : s ≠ 0 := ne_of_gt hs
      have hsh : sinh s ≠ 0 := ne_of_gt (sinh_pos_iff.mpr hs)
      field_simp
      ring))
lemma one_sub_exp_neg_le (x : ℝ) : 1 - rexp (-x) ≤ x := by
  linarith [one_sub_le_exp_neg x]
lemma frullani_exp_bound (a b s : ℝ) (hs : 0 < s) :
    s⁻¹ * |rexp (-(a * s)) - rexp (-(b * s))| ≤
    |a - b| * rexp (-(min a b * s)) := by
  rcases le_total a b with hab | hab
  · have h1 : 0 ≤ rexp (-(a * s)) - rexp (-(b * s)) :=
      sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))
    rw [abs_of_nonneg h1, min_eq_left hab,
        show |a - b| = b - a from by rw [abs_sub_comm, abs_of_nonneg (by linarith)]]
    rw [show rexp (-(a * s)) - rexp (-(b * s)) =
        rexp (-(a * s)) * (1 - rexp (-((b - a) * s))) from by
      rw [mul_sub, mul_one, ← exp_add]; congr 1; ring_nf]
    calc s⁻¹ * (rexp (-(a * s)) * (1 - rexp (-((b - a) * s))))
        ≤ s⁻¹ * (rexp (-(a * s)) * ((b - a) * s)) := by
          gcongr; exact one_sub_exp_neg_le _
      _ = (b - a) * rexp (-(a * s)) := by field_simp
  · have h1 : rexp (-(a * s)) - rexp (-(b * s)) ≤ 0 :=
      sub_nonpos.mpr (exp_le_exp.mpr (by nlinarith))
    rw [abs_of_nonpos h1, min_eq_right hab, abs_of_nonneg (by linarith : a - b ≥ 0)]
    rw [show -(rexp (-(a * s)) - rexp (-(b * s))) =
        rexp (-(b * s)) * (1 - rexp (-((a - b) * s))) from by
      rw [neg_sub, mul_sub, mul_one, ← exp_add]; congr 1; ring_nf]
    calc s⁻¹ * (rexp (-(b * s)) * (1 - rexp (-((a - b) * s))))
        ≤ s⁻¹ * (rexp (-(b * s)) * ((a - b) * s)) := by
          gcongr; exact one_sub_exp_neg_le _
      _ = (a - b) * rexp (-(b * s)) := by field_simp
lemma integrableOn_frullani_exp (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun s => s⁻¹ * (rexp (-(a * s)) - rexp (-(b * s))))
      (Ioi 0) volume := by
  have hmin : 0 < min a b := lt_min ha hb
  apply Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hmin).const_mul |a - b|)
  · apply AEStronglyMeasurable.restrict
    exact (measurable_inv.mul (measurable_exp.comp
      (measurable_const.mul measurable_id).neg |>.sub
      (measurable_exp.comp (measurable_const.mul measurable_id).neg))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp only [mem_Ioi] at hs
    calc ‖s⁻¹ * (rexp (-(a * s)) - rexp (-(b * s)))‖
        = s⁻¹ * |rexp (-(a * s)) - rexp (-(b * s))| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hs)]
      _ ≤ |a - b| * rexp (-(min a b * s)) := frullani_exp_bound a b s hs
      _ = |a - b| * rexp (-min a b * s) := by ring_nf
lemma frullani_exp (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ s in Ioi (0 : ℝ), s⁻¹ * (rexp (-(a * s)) - rexp (-(b * s))) =
    Real.log (b / a) := by
  have h := @Frullani.integral_Ioi_eq ℝ _ _ (fun s => rexp (-s)) a b 1 0 _
    ?_ ha hb ?_ ?_ ?_
  · simp only [smul_eq_mul, sub_zero, mul_one] at h; exact h
  · exact (continuous_exp.comp continuous_neg).continuousOn.locallyIntegrableOn
      measurableSet_Ioi
  · rw [show (1 : ℝ) = rexp (-0) from by simp]
    exact (continuous_exp.comp continuous_neg).continuousWithinAt
  · exact tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  · exact integrableOn_frullani_exp a b ha hb
lemma integral_summand_J (α : ℝ) (hα : |α| < 1) (n : ℕ) :
    ∫ s in Ioi (0 : ℝ), s⁻¹ * (2 * rexp (-((2 * ↑n + 1) * s)) -
      rexp (-((2 * ↑n + 1 - α) * s)) - rexp (-((2 * ↑n + 1 + α) * s))) =
    Real.log (1 - α ^ 2 / (2 * ↑n + 1) ^ 2) := by
  have hn : (0 : ℝ) < 2 * ↑n + 1 := by positivity
  have hα_abs := abs_lt.mp hα
  have hna : 0 < 2 * (↑n : ℝ) + 1 - α := by linarith
  have hnb : 0 < 2 * (↑n : ℝ) + 1 + α := by linarith
  have intA : IntegrableOn
      (fun s => s⁻¹ * (rexp (-((2 * ↑n + 1) * s)) - rexp (-((2 * ↑n + 1 + α) * s))))
      (Ioi 0) := integrableOn_frullani_exp _ _ hn hnb
  have intB : IntegrableOn
      (fun s => s⁻¹ * (rexp (-((2 * ↑n + 1) * s)) - rexp (-((2 * ↑n + 1 - α) * s))))
      (Ioi 0) := integrableOn_frullani_exp _ _ hn hna
  have hsplit : ∀ s ∈ Ioi (0 : ℝ),
      s⁻¹ * (2 * rexp (-((2 * ↑n + 1) * s)) -
        rexp (-((2 * ↑n + 1 - α) * s)) - rexp (-((2 * ↑n + 1 + α) * s))) =
      s⁻¹ * (rexp (-((2 * ↑n + 1) * s)) - rexp (-((2 * ↑n + 1 + α) * s))) +
      s⁻¹ * (rexp (-((2 * ↑n + 1) * s)) - rexp (-((2 * ↑n + 1 - α) * s))) := by
    intro s _; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit,
      integral_add intA intB,
      frullani_exp _ _ hn hnb, frullani_exp _ _ hn hna,
      ← Real.log_mul (by positivity) (by positivity)]
  congr 1; field_simp; ring
lemma tendsto_weierstrass_cos_prod (α : ℝ) (hα : α ≠ 0) (hα1 : |α| < 1) :
    Tendsto (fun N => ∏ m ∈ Finset.range N,
      (1 - α ^ 2 / (2 * (↑m : ℝ) + 1) ^ 2))
      atTop (nhds (cos (π * α / 2))) := by
  have hsin_ne : sin (π * α / 2) ≠ 0 := by
    rw [sin_ne_zero_iff]; intro n hn
    have hpi : (0 : ℝ) < π := pi_pos
    have hnd : α = 2 * (n : ℝ) := by nlinarith [mul_comm (n : ℝ) π]
    have h_abs_n : |(n : ℝ)| < 1 := by
      have : |2 * (n : ℝ)| < 1 := hnd ▸ hα1
      rw [abs_mul, show |(2 : ℝ)| = 2 from by norm_num] at this; linarith
    have : (n : ℤ) = 0 := by
      have : (n : ℤ) < 1 := by exact_mod_cast (abs_lt.mp h_abs_n).2
      have : -(1 : ℤ) < n := by exact_mod_cast (abs_lt.mp h_abs_n).1
      omega
    rw [this] at hnd; simp only [Int.cast_zero, mul_zero] at hnd; exact hα hnd
  have h2sin_ne : 2 * sin (π * α / 2) ≠ 0 := mul_ne_zero two_ne_zero hsin_ne
  set f : ℕ → ℝ := fun N =>
    ∏ m ∈ Finset.range N, (1 - α ^ 2 / (2 * (↑m : ℝ) + 1) ^ 2)
  set g : ℕ → ℝ := fun N =>
    2 * (π * (α / 2) * ∏ m ∈ Finset.range N,
      (1 - (α / 2) ^ 2 / ((↑m : ℝ) + 1) ^ 2))
  have hg : Tendsto g atTop (nhds (2 * sin (π * α / 2))) := by
    change Tendsto (fun N => 2 * (π * (α / 2) *
        ∏ m ∈ Finset.range N,
          (1 - (α / 2) ^ 2 / ((↑m : ℝ) + 1) ^ 2))) atTop
      (nhds (2 * sin (π * α / 2)))
    have euler_half := tendsto_euler_sin_prod (α / 2)
    rw [show sin (π * (α / 2)) = sin (π * α / 2) from by ring_nf] at euler_half
    exact Tendsto.const_mul 2 euler_half
  have fg_eq : ∀ N, f N * g N =
      π * α * ∏ j ∈ Finset.range (2 * N),
        (1 - α ^ 2 / ((↑j : ℝ) + 1) ^ 2) := by
    intro N
    change (∏ m ∈ Finset.range N,
        (1 - α ^ 2 / (2 * (↑m : ℝ) + 1) ^ 2)) *
      (2 * (π * (α / 2) *
        ∏ m ∈ Finset.range N,
          (1 - (α / 2) ^ 2 / ((↑m : ℝ) + 1) ^ 2))) =
      π * α * ∏ j ∈ Finset.range (2 * N),
        (1 - α ^ 2 / ((↑j : ℝ) + 1) ^ 2)
    have split0 : ∀ (h : ℕ → ℝ), ∏ j ∈ Finset.range (2 * N), h j =
        (∏ m ∈ Finset.range N, h (2 * m)) *
        (∏ m ∈ Finset.range N, h (2 * m + 1)) := by
      intro h; induction N with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 from by omega]
        rw [Finset.prod_range_succ, Finset.prod_range_succ,
            Finset.prod_range_succ, Finset.prod_range_succ, ih]; ring
    rw [split0]
    simp_rw [show ∀ m : ℕ,
        (1 - α ^ 2 / (((2 * m : ℕ) : ℝ) + 1) ^ 2) =
        (1 - α ^ 2 / (2 * (↑m : ℝ) + 1) ^ 2) from
      fun m => by congr 1; congr 1; push_cast; ring]
    simp_rw [show ∀ m : ℕ,
        (1 - α ^ 2 / (((2 * m + 1 : ℕ) : ℝ) + 1) ^ 2) =
        (1 - (α / 2) ^ 2 / ((↑m : ℝ) + 1) ^ 2) from fun m => by
      have : (↑m : ℝ) + 1 ≠ 0 := by positivity
      have : ((2 * m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      field_simp; push_cast; ring]
    ring
  have hfg : Tendsto (fun N => f N * g N) atTop (nhds (sin (π * α))) := by
    simp_rw [fg_eq]
    exact (tendsto_euler_sin_prod α).comp
      (tendsto_atTop_atTop_of_monotone
        (fun a b h => by omega) (fun b => ⟨b, by omega⟩))
  have hdouble : sin (π * α) =
      cos (π * α / 2) * (2 * sin (π * α / 2)) := by
    have h := sin_two_mul (π * α / 2)
    have h2 : 2 * (π * α / 2) = π * α := by ring
    rw [h2] at h; linarith
  rw [hdouble] at hfg
  exact (tendsto_mul_iff_of_ne_zero hg h2sin_ne).mp hfg
private def boundaryFrullaniAux (x : ℝ) : ℝ :=
  2 / x - cosh (x / 2) / sinh (x / 2)
private lemma boundaryFrullaniAux_tendsto_zero :
    Tendsto boundaryFrullaniAux (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hhalf : Tendsto (fun x : ℝ => x / 2) (nhds 0) (nhds 0) := by
    have h : ContinuousAt (fun x : ℝ => x / 2) 0 := continuousAt_id.div_const 2
    simpa using h.tendsto
  have hsinh : (fun x : ℝ => sinh (x / 2)) ~[nhds 0] (fun x => x / 2) :=
    Real.isEquivalent_sinh.comp_tendsto hhalf
  have hsinh_rem : (fun x : ℝ => 2 * (sinh (x / 2) - x / 2)) =o[nhds 0]
      (fun x => x ^ 2) := by
    have hO := sinh_sub_id_isBigO.comp_tendsto hhalf
    have ho : (fun x : ℝ => (x / 2) ^ 3) =o[nhds 0] (fun x => x ^ 2) := by
      refine ((isLittleO_pow_pow (by omega : 2 < 3) :
        (fun x : ℝ => x ^ 3) =o[nhds 0] (fun x => x ^ 2)).const_mul_left (1 / 8)).congr'
        (Eventually.of_forall fun x => by ring) (Eventually.of_forall fun _ => rfl)
    exact (hO.trans_isLittleO ho).const_mul_left 2
  have hcosh_rem : (fun x : ℝ => x * (cosh (x / 2) - 1)) =o[nhds 0]
      (fun x => x ^ 2) := by
    have hcosh : (fun x : ℝ => cosh (x / 2) - 1) =o[nhds 0] (fun x => x / 2) := by
      refine ((Real.hasDerivAt_cosh 0).isLittleO.comp_tendsto hhalf).congr'
        (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => by simp)
      simp only [Function.comp_apply, cosh_zero, sinh_zero, smul_eq_mul]
      ring
    have hmul := (isBigO_refl (fun x : ℝ => x) (nhds 0)).mul_isLittleO hcosh
    exact (hmul.const_mul_right (by norm_num : (2 : ℝ) ≠ 0)).congr'
      (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun x => by ring)
  have hnum : (fun x : ℝ => 2 * sinh (x / 2) - x * cosh (x / 2)) =o[nhds 0]
      (fun x => x ^ 2) := by
    exact (hsinh_rem.sub hcosh_rem).congr' (Eventually.of_forall fun x => by ring)
      (Eventually.of_forall fun _ => rfl)
  have hden : (fun x : ℝ => x * sinh (x / 2)) ~[nhds 0] (fun x => x ^ 2 / 2) := by
    have h := (IsEquivalent.refl (l := nhds 0) (u := fun x : ℝ => x)).mul hsinh
    exact h.congr' (Eventually.of_forall fun x => by simp only [Pi.mul_apply, Pi.sub_apply]; ring)
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have hratio : Tendsto
      (fun x : ℝ => (2 * sinh (x / 2) - x * cosh (x / 2)) /
        (x * sinh (x / 2))) (nhds 0) (nhds 0) := by
    apply IsLittleO.tendsto_div_nhds_zero
    have hn := hnum.const_mul_right (by norm_num : (1 / 2 : ℝ) ≠ 0)
    exact (hn.congr' (Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun x => by ring)).trans_isEquivalent hden.symm
  apply (hratio.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hsh : sinh (x / 2) ≠ 0 := ne_of_gt (sinh_pos_iff.mpr (div_pos hx two_pos))
  simp only [boundaryFrullaniAux]
  field_simp
private lemma boundaryFrullaniAux_tendsto_atTop :
    Tendsto boundaryFrullaniAux atTop (nhds (-1)) := by
  have hexp : Tendsto (fun x : ℝ => exp (-x)) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hcoth : Tendsto (fun x : ℝ => cosh (x / 2) / sinh (x / 2)) atTop (nhds 1) := by
    have hquot : Tendsto (fun x : ℝ => (1 + exp (-x)) / (1 - exp (-x))) atTop
        (nhds ((1 + 0) / (1 - 0))) :=
      (tendsto_const_nhds.add hexp).div (tendsto_const_nhds.sub hexp) (by norm_num)
    have heq : Filter.EventuallyEq atTop
        (fun x : ℝ => (1 + exp (-x)) / (1 - exp (-x)))
        (fun x => cosh (x / 2) / sinh (x / 2)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hsh : sinh (x / 2) ≠ 0 := ne_of_gt (sinh_pos_iff.mpr (div_pos hx two_pos))
      change (1 + exp (-x)) / (1 - exp (-x)) = cosh (x / 2) / sinh (x / 2)
      rw [cosh_eq, sinh_eq, exp_neg]
      rw [show exp x = exp (x / 2) * exp (x / 2) by rw [← exp_add]; congr 1; ring,
        exp_neg]
      field_simp [exp_ne_zero]
    simpa using hquot.congr' heq
  have hinv : Tendsto (fun x : ℝ => 2 / x) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul (2 : ℝ))
  change Tendsto (fun x : ℝ => 2 / x - cosh (x / 2) / sinh (x / 2)) atTop (nhds (-1))
  simpa using hinv.sub hcoth
private lemma boundaryFrullaniAux_continuousOn : ContinuousOn boundaryFrullaniAux (Ioi 0) := by
  intro x hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hsh : sinh (x / 2) ≠ 0 := ne_of_gt (sinh_pos_iff.mpr (div_pos hx two_pos))
  exact ((continuousAt_const.div continuousAt_id hx0).sub
    ((Real.continuous_cosh.comp (continuous_id.div_const 2)).continuousAt.div
      (Real.continuous_sinh.comp (continuous_id.div_const 2)).continuousAt hsh)).continuousWithinAt
private lemma boundaryFrullaniAux_sub_two_mul (x : ℝ) (hx : 0 < x) :
    boundaryFrullaniAux x - boundaryFrullaniAux (2 * x) = 1 / x - 1 / sinh x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hsh : sinh x ≠ 0 := ne_of_gt (sinh_pos_iff.mpr hx)
  have hsh2 : sinh (x / 2) ≠ 0 := ne_of_gt (sinh_pos_iff.mpr (div_pos hx two_pos))
  have hsinh : sinh x = 2 * sinh (x / 2) * cosh (x / 2) := by
    rw [show x = x / 2 + x / 2 by ring, sinh_add]
    ring_nf
  have hcosh : cosh x = cosh (x / 2) ^ 2 + sinh (x / 2) ^ 2 := by
    rw [show x = x / 2 + x / 2 by ring, cosh_add]
    ring_nf
  simp only [boundaryFrullaniAux, mul_div_cancel_left₀ x two_ne_zero]
  rw [hsinh, hcosh]
  field_simp
  nlinarith [Real.cosh_sq_sub_sinh_sq (x / 2)]
private lemma boundaryFrullaniAux_integrand (x : ℝ) (hx : 0 < x) :
    1 / x ^ 2 - 1 / (x * sinh x) =
      x⁻¹ • (boundaryFrullaniAux (1 * x) - boundaryFrullaniAux (2 * x)) := by
  simp only [one_mul]
  rw [boundaryFrullaniAux_sub_two_mul x hx]
  simp only [smul_eq_mul]
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hsh : sinh x ≠ 0 := ne_of_gt (sinh_pos_iff.mpr hx)
  field_simp
lemma integral_inv_sq_sub_inv_s_sinh :
    ∫ s in Ioi (0 : ℝ), (1 / s ^ 2 - 1 / (s * sinh s)) = Real.log 2 := by
  have hloc : LocallyIntegrableOn boundaryFrullaniAux (Ioi 0) :=
    boundaryFrullaniAux_continuousOn.locallyIntegrableOn measurableSet_Ioi
  have hint : IntegrableOn
      (fun x : ℝ => x⁻¹ • (boundaryFrullaniAux (1 * x) - boundaryFrullaniAux (2 * x)))
      (Ioi 0) :=
    integrableOn_inv_sq_sub_inv_s_sinh.congr
      ((ae_restrict_mem measurableSet_Ioi).mono (fun x hx =>
        boundaryFrullaniAux_integrand x hx))
  have h := Frullani.integral_Ioi_eq hloc one_pos two_pos
    boundaryFrullaniAux_tendsto_zero boundaryFrullaniAux_tendsto_atTop hint
  calc
    ∫ s in Ioi (0 : ℝ), (1 / s ^ 2 - 1 / (s * sinh s)) =
        ∫ x in Ioi (0 : ℝ),
          x⁻¹ • (boundaryFrullaniAux (1 * x) - boundaryFrullaniAux (2 * x)) := by
      exact setIntegral_congr_fun measurableSet_Ioi boundaryFrullaniAux_integrand
    _ = Real.log 2 := by simpa [smul_eq_mul] using h
private lemma doubleSineKernel_one_eq_boundaryFrullaniAux (tau : ℝ) (htau : 0 < tau)
    {t : ℝ} (ht : 0 < t) :
    doubleSineKernel 1 tau 1 t =
      t⁻¹ • (boundaryFrullaniAux ((2 * tau) * t) - boundaryFrullaniAux (2 * t)) := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hsinh_t : sinh t ≠ 0 := ne_of_gt (sinh_pos_iff.mpr ht)
  unfold doubleSineKernel boundaryFrullaniAux
  simp only [smul_eq_mul, one_mul, mul_one]
  rw [show (2 * tau * t) / 2 = tau * t by ring,
    show (2 * t) / 2 = t by ring]
  have htaut : tau * t ≠ 0 := mul_ne_zero (ne_of_gt htau) ht0
  have hsinh_taut : sinh (tau * t) ≠ 0 := by
    rw [sinh_ne_zero]
    exact htaut
  rw [show (tau + 1 - 2) * t = (tau - 1) * t by ring]
  have hhyperbolic :
      sinh ((tau - 1) * t) = sinh (tau * t) * cosh t - cosh (tau * t) * sinh t := by
    rw [show (tau - 1) * t = tau * t - t by ring, sinh_sub]
  rw [hhyperbolic]
  field_simp
  ring
theorem doubleSineLogIntegral_one (tau : ℝ) (htau : 0 < tau) :
    doubleSineLogIntegral 1 tau 1 = Real.log (1 / tau) := by
  have hloc : LocallyIntegrableOn boundaryFrullaniAux (Ioi 0) :=
    boundaryFrullaniAux_continuousOn.locallyIntegrableOn measurableSet_Ioi
  have hkernel : IntegrableOn (doubleSineKernel 1 tau 1) (Ioi (0 : ℝ)) :=
    doubleSineKernel_integrableOn_Ioi 1 tau 1 htau one_pos one_pos (by linarith)
  have hint : IntegrableOn
      (fun t : ℝ => t⁻¹ •
        (boundaryFrullaniAux ((2 * tau) * t) - boundaryFrullaniAux (2 * t)))
      (Ioi 0) :=
    hkernel.congr ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      doubleSineKernel_one_eq_boundaryFrullaniAux tau htau ht)
  have hfrullani := Frullani.integral_Ioi_eq hloc (mul_pos two_pos htau) two_pos
    boundaryFrullaniAux_tendsto_zero boundaryFrullaniAux_tendsto_atTop hint
  unfold doubleSineLogIntegral
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun t ht => doubleSineKernel_one_eq_boundaryFrullaniAux tau htau ht)]
  have hratio : 2 / (2 * tau) = 1 / tau := by field_simp
  simpa [smul_eq_mul, hratio] using hfrullani
theorem doubleSine_one (tau : ℝ) (htau : 0 < tau) :
    doubleSine 1 tau 1 = Real.sqrt tau := by
  unfold doubleSine
  rw [doubleSineLogIntegral_one tau htau, one_div, Real.log_inv]
  rw [show - -Real.log tau / 2 = Real.log tau / 2 by ring, Real.exp_half,
    Real.exp_log htau]
private def shiftedKernelSeriesSummand (α : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  s⁻¹ * (2 * rexp (-((2 * ↑n + 1) * s)) - rexp (-((2 * ↑n + 1 - α) * s)) -
    rexp (-((2 * ↑n + 1 + α) * s)))
private lemma shiftedKernelSeriesSummand_factor (α : ℝ) (n : ℕ) (s : ℝ) :
    shiftedKernelSeriesSummand α n s =
      (1 - cosh (α * s)) * (s⁻¹ * (2 * rexp (-((2 * ↑n + 1) * s)))) := by
  unfold shiftedKernelSeriesSummand
  rw [cosh_eq,
    show -((2 * ↑n + 1 - α) * s) = -((2 * ↑n + 1) * s) + α * s by ring,
    show -((2 * ↑n + 1 + α) * s) = -((2 * ↑n + 1) * s) + -(α * s) by ring,
    exp_add, exp_add]
  ring
private lemma hasSum_shiftedKernelSeriesSummand (α : ℝ) {s : ℝ} (hs : 0 < s) :
    HasSum (fun n => shiftedKernelSeriesSummand α n s)
      ((1 - cosh (α * s)) / (s * sinh s)) := by
  have h := (hasSum_exp_inv_sinh hs).mul_left ((1 - cosh (α * s)) * s⁻¹)
  have heq : (fun n => shiftedKernelSeriesSummand α n s) = fun (n : ℕ) =>
      (1 - cosh (α * s)) * s⁻¹ * (2 * rexp (-(2 * (n : ℝ) + 1) * s)) := by
    funext n
    rw [shiftedKernelSeriesSummand_factor,
      show -(2 * (n : ℝ) + 1) * s = -((2 * n + 1) * s) by ring]
    ring
  rw [heq, show (1 - cosh (α * s)) / (s * sinh s) =
    (1 - cosh (α * s)) * s⁻¹ * (1 / sinh s) by ring]
  exact h
private lemma shiftedKernelSeriesSummand_integrableOn (α : ℝ) (hα : |α| < 1) (n : ℕ) :
    IntegrableOn (shiftedKernelSeriesSummand α n) (Ioi (0 : ℝ)) := by
  obtain ⟨hα_neg, hα_pos⟩ := abs_lt.mp hα
  have hn : (0 : ℝ) < 2 * ↑n + 1 := by positivity
  have hna : 0 < 2 * (↑n : ℝ) + 1 - α := by linarith
  have hnb : 0 < 2 * (↑n : ℝ) + 1 + α := by linarith
  have hsplit : ∀ s ∈ Ioi (0 : ℝ), shiftedKernelSeriesSummand α n s =
      s⁻¹ * (rexp (-((2 * ↑n + 1) * s)) - rexp (-((2 * ↑n + 1 + α) * s))) +
      s⁻¹ * (rexp (-((2 * ↑n + 1) * s)) - rexp (-((2 * ↑n + 1 - α) * s))) := by
    intro s _
    unfold shiftedKernelSeriesSummand
    ring
  exact ((integrableOn_frullani_exp _ _ hn hnb).add
    (integrableOn_frullani_exp _ _ hn hna)).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => (hsplit s hs).symm)
private lemma shiftedKernelSeriesSummand_nonpos (α : ℝ) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    shiftedKernelSeriesSummand α n s ≤ 0 := by
  rw [shiftedKernelSeriesSummand_factor]
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (Real.one_le_cosh (α * s))) (by positivity)
private lemma integral_norm_shiftedKernelSeriesSummand (α : ℝ) (hα : |α| < 1) (n : ℕ) :
    ∫ s in Ioi (0 : ℝ), ‖shiftedKernelSeriesSummand α n s‖ =
      -Real.log (1 - α ^ 2 / (2 * ↑n + 1) ^ 2) := by
  rw [show (∫ s in Ioi (0 : ℝ), ‖shiftedKernelSeriesSummand α n s‖) =
      ∫ s in Ioi (0 : ℝ), -shiftedKernelSeriesSummand α n s by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    change ‖shiftedKernelSeriesSummand α n s‖ = -shiftedKernelSeriesSummand α n s
    rw [Real.norm_eq_abs, abs_of_nonpos (shiftedKernelSeriesSummand_nonpos α n hs)]]
  rw [integral_neg]
  exact congrArg Neg.neg (integral_summand_J α hα n)
private lemma hasSum_neg_log_oddFactors (α : ℝ) (hα0 : α ≠ 0) (hα : |α| < 1) :
    HasSum (fun n : ℕ => -Real.log (1 - α ^ 2 / (2 * ↑n + 1) ^ 2))
      (-Real.log (cos (π * α / 2))) := by
  have hcos : 0 < cos (π * α / 2) :=
    Real.cos_pos_of_mem_Ioo (by
      obtain ⟨h1, h2⟩ := abs_lt.mp hα
      exact ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩)
  have hterm_pos (n : ℕ) : (0 : ℝ) < 1 - α ^ 2 / (2 * ↑n + 1) ^ 2 := by
    have hα2 : α ^ 2 < 1 := by
      nlinarith [sq_abs α, abs_nonneg α, sq_nonneg (1 - |α|)]
    have : α ^ 2 / (2 * ↑n + 1) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      exact lt_of_lt_of_le hα2 (by nlinarith [show 0 ≤ (n : ℝ) by positivity])
    linarith
  have hneg_nonneg (n : ℕ) :
      0 ≤ -Real.log (1 - α ^ 2 / (2 * ↑n + 1) ^ 2) :=
    neg_nonneg.mpr (Real.log_nonpos (hterm_pos n).le
      (sub_le_self _ (div_nonneg (sq_nonneg α) (sq_nonneg _))))
  rw [hasSum_iff_tendsto_nat_of_nonneg hneg_nonneg]
  have hlog_tendsto : Tendsto
      (fun N => Real.log (∏ n ∈ Finset.range N, (1 - α ^ 2 / (2 * ↑n + 1) ^ 2)))
      atTop (nhds (Real.log (cos (π * α / 2)))) :=
    (Real.continuousAt_log (ne_of_gt hcos)).tendsto.comp
      (tendsto_weierstrass_cos_prod α hα0 hα)
  convert hlog_tendsto.neg using 1
  ext N
  rw [Finset.sum_neg_distrib, Real.log_prod (fun n _ => (hterm_pos n).ne')]
lemma integral_one_sub_cosh_div_s_sinh (α : ℝ) (hα : |α| < 1) :
    ∫ s in Ioi (0 : ℝ), (1 - cosh (α * s)) / (s * sinh s) =
    Real.log (cos (π * α / 2)) := by
  by_cases hα0 : α = 0
  · subst α
    simp
  have hlogs := hasSum_neg_log_oddFactors α hα0 hα
  calc
    ∫ s in Ioi (0 : ℝ), (1 - cosh (α * s)) / (s * sinh s) =
        ∫ s in Ioi (0 : ℝ), ∑' n, shiftedKernelSeriesSummand α n s := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      exact (hasSum_shiftedKernelSeriesSummand α hs).tsum_eq.symm
    _ = ∑' n, ∫ s in Ioi (0 : ℝ), shiftedKernelSeriesSummand α n s :=
      (integral_tsum_of_summable_integral_norm
        (shiftedKernelSeriesSummand_integrableOn α hα) (by
          simpa only [integral_norm_shiftedKernelSeriesSummand α hα] using
            hlogs.summable)).symm
    _ = ∑' n : ℕ, Real.log (1 - α ^ 2 / (2 * ↑n + 1) ^ 2) :=
      tsum_congr (integral_summand_J α hα)
    _ = Real.log (cos (π * α / 2)) := by
      simpa only [neg_neg] using hlogs.neg.tsum_eq
lemma integral_inv_sq_sub_cosh_div_sinh (α : ℝ) (hα : |α| < 1) :
    ∫ s in Ioi (0 : ℝ), (1 / s ^ 2 - cosh (α * s) / (s * sinh s)) =
    Real.log (2 * cos (π * α / 2)) := by
  have hcos : 0 < cos (π * α / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    obtain ⟨h1, h2⟩ := abs_lt.mp hα
    exact ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  have hsplit : ∀ s ∈ Ioi (0 : ℝ),
      1 / s ^ 2 - cosh (α * s) / (s * sinh s) =
      (1 / s ^ 2 - 1 / (s * sinh s)) + (1 - cosh (α * s)) / (s * sinh s) := by
    intro s hs; simp only [mem_Ioi] at hs
    have hs0 : s ≠ 0 := ne_of_gt hs
    have hsh : sinh s ≠ 0 := ne_of_gt (sinh_pos_iff.mpr hs)
    field_simp; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit,
      integral_add integrableOn_inv_sq_sub_inv_s_sinh
        (integrableOn_one_sub_cosh_div_s_sinh α hα),
      integral_inv_sq_sub_inv_s_sinh,
      integral_one_sub_cosh_div_s_sinh α hα,
      ← Real.log_mul (by positivity : (2 : ℝ) ≠ 0) (ne_of_gt hcos)]
end SIC
end
end

section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
namespace SIC
lemma doubleSineKernel_comm (z ω₁ ω₂ t : ℝ) :
    doubleSineKernel z ω₁ ω₂ t = doubleSineKernel z ω₂ ω₁ t := by
  unfold doubleSineKernel; ring_nf
lemma doubleSineKernel_reflect (z ω₁ ω₂ t : ℝ) :
    doubleSineKernel (ω₁ + ω₂ - z) ω₁ ω₂ t = -doubleSineKernel z ω₁ ω₂ t := by
  unfold doubleSineKernel
  rw [show ω₁ + ω₂ - 2 * (ω₁ + ω₂ - z) = -(ω₁ + ω₂ - 2 * z) from by ring,
      show -(ω₁ + ω₂ - 2 * z) * t = -((ω₁ + ω₂ - 2 * z) * t) from by ring, sinh_neg]
  ring
lemma doubleSineLogIntegral_comm (z ω₁ ω₂ : ℝ) :
    doubleSineLogIntegral z ω₁ ω₂ = doubleSineLogIntegral z ω₂ ω₁ := by
  unfold doubleSineLogIntegral; rw [funext (doubleSineKernel_comm z ω₁ ω₂)]
lemma doubleSineLogIntegral_reflect (z ω₁ ω₂ : ℝ) :
    doubleSineLogIntegral (ω₁ + ω₂ - z) ω₁ ω₂ = -doubleSineLogIntegral z ω₁ ω₂ := by
  unfold doubleSineLogIntegral; simp_rw [doubleSineKernel_reflect]; rw [integral_neg]
theorem doubleSine_comm (z ω₁ ω₂ : ℝ) :
    doubleSine z ω₁ ω₂ = doubleSine z ω₂ ω₁ := by
  unfold doubleSine; rw [doubleSineLogIntegral_comm]
theorem doubleSine_mul_reflect (z ω₁ ω₂ : ℝ) :
    doubleSine (ω₁ + ω₂ - z) ω₁ ω₂ * doubleSine z ω₁ ω₂ = 1 := by
  unfold doubleSine
  rw [doubleSineLogIntegral_reflect, ← exp_add]
  simp; ring
theorem doubleSine_pos (z ω₁ ω₂ : ℝ) : 0 < doubleSine z ω₁ ω₂ :=
  exp_pos _
theorem doubleSine_ne_zero (z ω₁ ω₂ : ℝ) : doubleSine z ω₁ ω₂ ≠ 0 :=
  ne_of_gt (doubleSine_pos z ω₁ ω₂)
theorem doubleSine_quasiperiod_fst (z ω₁ ω₂ : ℝ)
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hz : 0 < z) (hzu : z < ω₂) :
    doubleSine (z + ω₁) ω₁ ω₂ = doubleSine z ω₁ ω₂ / (2 * sin (π * z / ω₂)) := by
  have hsin : 0 < sin (π * z / ω₂) :=
    sin_pos_of_mem_Ioo ⟨by positivity, by rw [div_lt_iff₀ hω₂]; nlinarith [pi_pos]⟩
  have h2sin : (0 : ℝ) < 2 * sin (π * z / ω₂) := by positivity
  suffices hlog : doubleSineLogIntegral (z + ω₁) ω₁ ω₂ - doubleSineLogIntegral z ω₁ ω₂ =
      2 * Real.log (2 * sin (π * z / ω₂)) by
    unfold doubleSine
    rw [show -doubleSineLogIntegral (z + ω₁) ω₁ ω₂ / 2 =
        -doubleSineLogIntegral z ω₁ ω₂ / 2 - Real.log (2 * sin (π * z / ω₂)) from by linarith]
    rw [exp_sub, exp_log h2sin]
  have hint1 : IntegrableOn (doubleSineKernel (z + ω₁) ω₁ ω₂) (Ioi 0) :=
    doubleSineKernel_integrableOn_Ioi _ _ _ hω₁ hω₂ (by linarith) (by linarith)
  have hint2 : IntegrableOn (doubleSineKernel z ω₁ ω₂) (Ioi 0) :=
    doubleSineKernel_integrableOn_Ioi _ _ _ hω₁ hω₂ hz (by linarith)
  unfold doubleSineLogIntegral
  rw [← integral_sub hint1 hint2]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => by
    simp only [mem_Ioi] at ht
    exact doubleSineKernel_shift_sub z ω₁ ω₂ t hω₁ hω₂ ht)]
  set α := 1 - 2 * z / ω₂ with hα_def
  have hα : |α| < 1 := by
    rw [abs_lt]; constructor
    · have : 2 * z / ω₂ < 2 := by rw [div_lt_iff₀ hω₂]; linarith
      linarith
    · linarith [div_pos (show (0:ℝ) < 2 * z by linarith) hω₂]
  set h : ℝ → ℝ := fun s => 1 / s ^ 2 - cosh (α * s) / (s * sinh s) with hh_def
  have hpw : ∀ t ∈ Ioi (0 : ℝ),
      (2 / (ω₂ * t) - 2 * cosh ((ω₂ - 2 * z) * t) / sinh (ω₂ * t)) / t =
      2 * ω₂ * h (ω₂ * t) := by
    intro t ht; simp only [mem_Ioi, h] at ht ⊢
    have hωne : ω₂ ≠ 0 := ne_of_gt hω₂
    have hωt : ω₂ * t ≠ 0 := ne_of_gt (mul_pos hω₂ ht)
    have hst : sinh (ω₂ * t) ≠ 0 := ne_of_gt (sinh_pos_iff.mpr (mul_pos hω₂ ht))
    have ht0 : t ≠ 0 := ne_of_gt ht
    rw [show (ω₂ - 2 * z) * t = α * (ω₂ * t) from by
      simp only [α]; field_simp]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpw]
  rw [integral_const_mul]
  have hcov := integral_comp_mul_left_Ioi h 0 hω₂
  rw [mul_zero] at hcov
  rw [hcov, smul_eq_mul]
  rw [show 2 * ω₂ * (ω₂⁻¹ * ∫ s in Ioi (0 : ℝ), h s) =
      2 * ∫ s in Ioi (0 : ℝ), h s from by
    rw [mul_assoc 2 ω₂, ← mul_assoc ω₂ ω₂⁻¹, mul_inv_cancel₀ (ne_of_gt hω₂), one_mul]]
  rw [show h = fun s => 1 / s ^ 2 - cosh (α * s) / (s * sinh s) from rfl,
      integral_inv_sq_sub_cosh_div_sinh α hα]
  congr 1; congr 1; congr 1
  rw [show π * α / 2 = π / 2 - π * z / ω₂ from by
    simp only [α]; field_simp]
  exact Real.cos_pi_div_two_sub _
theorem doubleSine_quasiperiod_snd (z ω₁ ω₂ : ℝ)
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hz : 0 < z) (hzu : z < ω₁) :
    doubleSine (z + ω₂) ω₁ ω₂ = doubleSine z ω₁ ω₂ / (2 * sin (π * z / ω₁)) := by
  rw [doubleSine_comm (z + ω₂), doubleSine_quasiperiod_fst z ω₂ ω₁ hω₂ hω₁ hz hzu,
      doubleSine_comm z]
lemma doubleSine'_quasiperiod_one (z τ : ℝ) (hτ : 0 < τ) (hz : 0 < z) (hzu : z < τ) :
    doubleSine' (z + 1) τ = doubleSine' z τ / (2 * sin (π * z / τ)) :=
  doubleSine_quasiperiod_snd z τ 1 hτ one_pos hz hzu
lemma doubleSine'_quasiperiod_tau (z τ : ℝ) (hτ : 0 < τ) (hz : 0 < z) (hzu : z < 1) :
    doubleSine' (z + τ) τ = doubleSine' z τ / (2 * sin (π * z)) := by
  have := doubleSine_quasiperiod_fst z τ 1 hτ one_pos hz hzu
  simp only [div_one] at this
  exact this
end SIC
end
end

section
noncomputable section
open Complex Real
namespace SIC
def faddeevSExpArg (z τ : ℂ) : ℂ :=
  π * I / (12 * τ) * (6 * z ^ 2 + 6 * (1 - τ) * z + τ ^ 2 - 3 * τ + 1)
theorem faddeevSExpArg_reflect (z τ : ℂ) :
    faddeevSExpArg (τ - 1 - z) τ = faddeevSExpArg z τ := by
  unfold faddeevSExpArg
  ring
theorem faddeevSExpArg_add_one (z τ : ℂ) (hτ : τ ≠ 0) :
    faddeevSExpArg (z + 1) τ - faddeevSExpArg z τ =
      π * I * ((z + 1) / τ) - π * I / 2 := by
  unfold faddeevSExpArg
  field_simp
  ring
theorem faddeevSExpArg_add_tau (z τ : ℂ) (hτ : τ ≠ 0) :
    faddeevSExpArg (z + τ) τ - faddeevSExpArg z τ =
      π * I * (z + 1) - π * I / 2 := by
  unfold faddeevSExpArg
  field_simp
  ring
theorem faddeevSExpArg_sub_one (z τ : ℂ) (hτ : τ ≠ 0) :
    faddeevSExpArg (z - 1) τ =
      2 * π * I * ((τ - 3 + τ⁻¹) / 24 + (τ - z) * (1 - z) / (4 * τ)) := by
  unfold faddeevSExpArg
  field_simp
  ring
theorem continuousAt_faddeevSExpArg {z τ : ℂ} (hτ : τ ≠ 0) :
    ContinuousAt (fun p : ℂ × ℂ => faddeevSExpArg p.1 p.2) (z, τ) := by
  have hfirst : ContinuousAt (fun p : ℂ × ℂ => π * I / (12 * p.2)) (z, τ) :=
    by fun_prop (disch := norm_num [hτ])
  have hpoly : ContinuousAt (fun p : ℂ × ℂ =>
      6 * p.1 ^ 2 + 6 * (1 - p.2) * p.1 + p.2 ^ 2 - 3 * p.2 + 1) (z, τ) := by
    fun_prop
  unfold faddeevSExpArg
  exact hfirst.mul hpoly
theorem analyticAt_exp_neg_faddeevSExpArg (z τ : ℂ) :
    AnalyticAt ℂ (fun w => Complex.exp (-faddeevSExpArg w τ)) z := by
  unfold faddeevSExpArg
  fun_prop
end SIC
end
end

section
namespace SIC
structure MetricGroup (G : Type*) [AddCommGroup G] [Fintype G] (k : Type*) [Field k] where
  gaussian : G → k
  gaussian_ne_zero (x : G) : gaussian x ≠ 0
  gaussian_neg (x : G) : gaussian (-x) = gaussian x
  bichar_add_right' (x y z : G) :
    gaussian (x + (y + z)) / (gaussian x * gaussian (y + z)) =
      gaussian (x + y) / (gaussian x * gaussian y) * (gaussian (x + z) / (gaussian x * gaussian z))
  nondegenerate (x : G) : (∀ y, gaussian (x + y) / (gaussian x * gaussian y) = 1) → x = 0
  sqrtCard : k
  sqrtCard_sq : sqrtCard ^ 2 = Fintype.card G
  sqrtCard_ne_zero : sqrtCard ≠ 0
namespace MetricGroup
variable {G : Type*} [AddCommGroup G] [Fintype G] {k : Type*} [Field k] (M : MetricGroup G k)
def bichar (x y : G) : k :=
  M.gaussian (x + y) / (M.gaussian x * M.gaussian y)
@[simp]
theorem gaussian_zero : M.gaussian 0 = 1 := by
  have h := M.bichar_add_right' (0 : G) 0 0
  simp only [add_zero] at h
  have hn := M.gaussian_ne_zero (0 : G)
  field_simp at h
  exact h
theorem gaussian_add (x y : G) :
    M.gaussian (x + y) = M.gaussian x * M.gaussian y * M.bichar x y := by
  rw [bichar, mul_div_cancel₀ _ (mul_ne_zero (M.gaussian_ne_zero x)
    (M.gaussian_ne_zero y))]
theorem bichar_comm (x y : G) : M.bichar x y = M.bichar y x := by
  simp only [bichar, add_comm x y, mul_comm (M.gaussian x) (M.gaussian y)]
theorem bichar_ne_zero (x y : G) : M.bichar x y ≠ 0 := by
  exact div_ne_zero (M.gaussian_ne_zero (x + y))
    (mul_ne_zero (M.gaussian_ne_zero x) (M.gaussian_ne_zero y))
theorem bichar_add_right (x y z : G) : M.bichar x (y + z) = M.bichar x y * M.bichar x z := by
  exact M.bichar_add_right' x y z
theorem bichar_add_left (x y z : G) : M.bichar (x + y) z = M.bichar x z * M.bichar y z := by
  rw [M.bichar_comm, M.bichar_add_right, M.bichar_comm z x, M.bichar_comm z y]
@[simp]
theorem bichar_zero_right (x : G) : M.bichar x 0 = 1 := by
  simp [bichar, M.gaussian_ne_zero]
@[simp]
theorem bichar_zero_left (y : G) : M.bichar 0 y = 1 := by
  rw [M.bichar_comm, M.bichar_zero_right]
theorem bichar_neg_right (x y : G) : M.bichar x (-y) = (M.bichar x y)⁻¹ := by
  have h := M.bichar_add_right x y (-y)
  simp only [add_neg_cancel, M.bichar_zero_right] at h
  exact eq_inv_of_mul_eq_one_right h.symm
theorem bichar_neg_left (x y : G) : M.bichar (-x) y = (M.bichar x y)⁻¹ := by
  rw [M.bichar_comm, M.bichar_neg_right, M.bichar_comm]
def bicharAddChar (x : G) : AddChar G k where
  toFun := M.bichar x
  map_zero_eq_one' := M.bichar_zero_right x
  map_add_eq_mul' := M.bichar_add_right x
@[simp]
theorem bicharAddChar_apply (x y : G) : M.bicharAddChar x y = M.bichar x y := rfl
theorem bichar_nsmul_left (n : ℕ) (x y : G) :
    M.bichar (n • x) y = M.bichar x y ^ n := by
  rw [M.bichar_comm, ← M.bicharAddChar_apply,
    AddChar.map_nsmul_eq_pow, M.bicharAddChar_apply, M.bichar_comm]
theorem bichar_nsmul_right (n : ℕ) (x y : G) :
    M.bichar x (n • y) = M.bichar x y ^ n := by
  simpa only [M.bicharAddChar_apply] using (M.bicharAddChar x).map_nsmul_eq_pow n y
theorem bichar_pow_card (x y : G) : M.bichar x y ^ Fintype.card G = 1 := by
  rw [← M.bichar_nsmul_left, card_nsmul_eq_zero, M.bichar_zero_left]
theorem gaussian_pow_two_mul_card (x : G) : M.gaussian x ^ (2 * Fintype.card G) = 1 := by
  have h := M.gaussian_add x (-x)
  rw [add_neg_cancel, M.gaussian_zero, M.gaussian_neg,
    M.bichar_neg_right] at h
  have hb : M.gaussian x ^ 2 = M.bichar x x := by
    field_simp [M.bichar_ne_zero x x] at h
    simpa only [pow_two] using h.symm
  rw [pow_mul, hb, M.bichar_pow_card]
theorem sum_bichar [DecidableEq G] (x : G) :
    ∑ y, M.bichar x y = if x = 0 then (Fintype.card G : k) else 0 := by
  split_ifs with hx
  · subst x
    simp
  · have hchar : M.bicharAddChar x ≠ 1 := by
      intro h
      apply hx
      apply M.nondegenerate
      intro y
      exact congrArg (fun ψ : AddChar G k => ψ y) h
    simpa only [bicharAddChar_apply] using AddChar.sum_eq_zero_of_ne_one hchar
def orthogonal (H : AddSubgroup G) : AddSubgroup G :=
  { carrier := {g | ∀ h ∈ H, M.bichar g h = 1}, add_mem' := by
      intro a b ha hb h hh
      rw [M.bichar_add_left, ha h hh, hb h hh, one_mul]
    zero_mem' := by
      intro h _
      exact M.bichar_zero_left h
    neg_mem' := by
      intro a ha h hh
      rw [M.bichar_neg_left, ha h hh, inv_one] }
@[simp]
theorem mem_orthogonal {H : AddSubgroup G} {g : G} :
    g ∈ M.orthogonal H ↔ ∀ h ∈ H, M.bichar g h = 1 :=
  Iff.rfl
open scoped Classical in
theorem sum_bichar_subgroup (H : AddSubgroup G) (u : G) :
    (∑ h with h ∈ H, M.bichar u h) =
      if u ∈ M.orthogonal H then (Nat.card H : k) else 0 := by
  classical
  have hsub : (∑ h with h ∈ H, M.bichar u h) = ∑ h : H, M.bichar u h := by
    simpa using
      (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun h : G => h ∈ H)
        (f := M.bichar u)).symm
  rw [hsub]
  let ψ : AddChar H k := {
    toFun := fun h => M.bichar u h
    map_zero_eq_one' := by simp
    map_add_eq_mul' := by
      intro h₁ h₂
      simpa only [AddSubgroup.coe_add] using M.bichar_add_right u (h₁ : G) (h₂ : G)
  }
  by_cases hu : u ∈ M.orthogonal H
  · have hconst (h : H) : M.bichar u h = 1 := (M.mem_orthogonal.mp hu) h h.property
    simp_rw [hconst]
    simp [hu, Nat.card_eq_fintype_card]
  · have hψ : ψ ≠ 1 := by
      intro heq
      apply hu
      rw [M.mem_orthogonal]
      intro h hh
      have heval := congrArg (fun χ : AddChar H k => χ ⟨h, hh⟩) heq
      simpa [ψ] using heval
    have hsum := AddChar.sum_eq_zero_of_ne_one hψ
    simpa [ψ, hu] using hsum
theorem card_subgroup_ne_zero (M : MetricGroup G k) (H : AddSubgroup G) :
    (Nat.card H : k) ≠ 0 := by
  have hG : (Nat.card G : k) ≠ 0 := by
    rw [Nat.card_eq_fintype_card, ← M.sqrtCard_sq]
    exact pow_ne_zero 2 M.sqrtCard_ne_zero
  obtain ⟨d, hd⟩ := H.card_addSubgroup_dvd_card
  intro hH
  apply hG
  rw [hd, Nat.cast_mul, hH, zero_mul]
open scoped Classical in
theorem card_mul_sum_orthogonal_bichar (H : AddSubgroup G) (z : G) :
    (Nat.card H : k) * ∑ u with u ∈ M.orthogonal H, M.bichar z u =
      if z ∈ H then (Fintype.card G : k) else 0 := by
  classical
  calc
    _ = ∑ u : G, (∑ h with h ∈ H, M.bichar u h) * M.bichar z u := by
      simp_rw [M.sum_bichar_subgroup H]
      simp only [ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      rw [Finset.mul_sum]
    _ = ∑ h with h ∈ H, ∑ u : G, M.bichar (z + h) u := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro u _
      rw [M.bichar_add_left, M.bichar_comm u h]
      ring_nf
    _ = ∑ h with h ∈ H, if z + h = 0 then (Fintype.card G : k) else 0 := by
      simp_rw [M.sum_bichar]
    _ = if z ∈ H then (Fintype.card G : k) else 0 := by
      have hiff (h : G) : z + h = 0 ↔ h = -z := by
        constructor
        · intro hh
          calc h = -z + (z + h) := by simp
                 _ = -z := by rw [hh, add_zero]
        · intro hh
          rw [hh]
          exact add_neg_cancel z
      simp_rw [hiff]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [H.neg_mem_iff]
theorem orthogonal_range_nsmul (n : ℕ) :
    M.orthogonal (nsmulAddMonoidHom n : G →+ G).range = (nsmulAddMonoidHom n : G →+ G).ker := by
  ext y
  constructor
  · intro hy
    change n • y = 0
    apply M.nondegenerate
    intro x
    calc
      M.bichar (n • y) x = M.bichar y (n • x) := by
        rw [M.bichar_nsmul_left, M.bichar_nsmul_right]
      _ = 1 := hy (n • x) ⟨x, rfl⟩
  · intro hy h hh
    obtain ⟨x, rfl⟩ := hh
    change n • y = 0 at hy
    calc
      M.bichar y (n • x) = M.bichar (n • y) x := by
        rw [M.bichar_nsmul_left, M.bichar_nsmul_right]
      _ = 1 := by rw [hy, M.bichar_zero_left]
theorem sqrtCard_inv_sq_mul_card : (M.sqrtCard⁻¹) ^ 2 * Fintype.card G = 1 := by
  rw [← M.sqrtCard_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 M.sqrtCard_ne_zero)]
def fourier (f : G → k) (y : G) : k :=
  M.sqrtCard⁻¹ * ∑ x, f x * M.bichar x (-y)
theorem fourier_const_mul (c : k) (f : G → k) (x : G) :
    M.fourier (fun z => c * f z) x = c * M.fourier f x := by
  simp only [fourier, Finset.mul_sum]
  ring_nf
open scoped Classical in
theorem fourier_constant [DecidableEq G] (c : k) (y : G) :
    M.fourier (fun _ => c) y = M.sqrtCard * c * (if y = 0 then 1 else 0) := by
  classical
  have hsum : (∑ t : G, M.bichar t (-y)) =
      if -y = 0 then (Fintype.card G : k) else 0 := by
    rw [← M.sum_bichar (-y)]
    apply Finset.sum_congr rfl
    intro t _
    exact M.bichar_comm t (-y)
  simp only [MetricGroup.fourier, ← Finset.mul_sum, hsum]
  by_cases hy : y = 0
  · subst y
    simp only [neg_zero, ite_true, mul_one]
    rw [← M.sqrtCard_sq]
    field_simp [M.sqrtCard_ne_zero]
  · have hny : -y ≠ 0 := neg_ne_zero.mpr hy
    simp [hy, hny]
open scoped Classical in
theorem fourier_delta [DecidableEq G] (x y : G) :
    M.fourier (fun t => if t + x = 0 then (1 : k) else 0) y =
      M.sqrtCard⁻¹ * M.bichar x y := by
  classical
  have hpoint (t : G) : (if t + x = 0 then (1 : k) else 0) =
      if t = -x then 1 else 0 := by
    simp only [add_eq_zero_iff_eq_neg]
  simp only [MetricGroup.fourier, hpoint]
  have hsum : (∑ t : G, (if t = -x then (1 : k) else 0) * M.bichar t (-y)) =
      M.bichar (-x) (-y) := by simp
  rw [hsum, M.bichar_neg_left, M.bichar_neg_right, inv_inv]
theorem fourier_add (f g : G → k) (y : G) :
    M.fourier (fun t => f t + g t) y = M.fourier f y + M.fourier g y := by
  simp only [MetricGroup.fourier, add_mul, Finset.sum_add_distrib]
  ring
theorem fourier_sub (f g : G → k) (y : G) :
    M.fourier (fun t => f t - g t) y = M.fourier f y - M.fourier g y := by
  simp only [MetricGroup.fourier, sub_mul, Finset.sum_sub_distrib]
  ring
private theorem sum_bichar_inv_mul [DecidableEq G] (x z : G) :
    (∑ y, M.bichar z (-y) * M.bichar x y) =
      if x = z then (Fintype.card G : k) else 0 := by
  have hb (y : G) : M.bichar z (-y) * M.bichar x y = M.bichar (x - z) y := by
    rw [M.bichar_neg_right, ← M.bichar_neg_left, sub_eq_add_neg,
      M.bichar_add_left, mul_comm]
  simp_rw [hb]
  rw [M.sum_bichar]
  simp only [sub_eq_zero]
theorem sum_fourier_mul_bichar (f : G → k) (x : G) :
    M.sqrtCard⁻¹ * ∑ y, M.fourier f y * M.bichar x y = f x := by
  classical
  calc
    _ = (M.sqrtCard⁻¹) ^ 2 * ∑ z, f z *
        (∑ y, M.bichar z (-y) * M.bichar x y) := by
      simp only [fourier, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [← mul_assoc]
      ring_nf
    _ = (M.sqrtCard⁻¹) ^ 2 * ∑ z, f z *
        (if x = z then (Fintype.card G : k) else 0) := by
      simp only [M.sum_bichar_inv_mul]
    _ = f x := by
      simp only [inv_pow, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      rw [mul_comm (f x) (Fintype.card G : k), ← mul_assoc,
        ← M.sqrtCard_sq, inv_mul_cancel₀ (pow_ne_zero 2 M.sqrtCard_ne_zero), one_mul]
theorem fourier_fourier (f : G → k) (y : G) : M.fourier (M.fourier f) y = f (-y) := by
  calc
    _ = M.sqrtCard⁻¹ * ∑ z, M.fourier f z * M.bichar (-y) z := by
      change M.sqrtCard⁻¹ * ∑ z, M.fourier f z * M.bichar z (-y) = _
      congr 1
      apply Finset.sum_congr rfl
      intro z _
      rw [M.bichar_comm]
    _ = f (-y) := M.sum_fourier_mul_bichar f (-y)
theorem fourier_comp_neg (f : G → k) (y : G) :
    M.fourier (fun x => f (-x)) y = M.fourier f (-y) := by
  simp only [fourier, neg_neg]
  congr 1
  calc
    (∑ x, f (-x) * M.bichar x (-y)) =
        ∑ x, f x * M.bichar (-x) (-y) := by
      apply Fintype.sum_equiv (Equiv.neg G)
      intro x
      simp
    _ = ∑ x, f x * M.bichar x y := by
      apply Finset.sum_congr rfl
      intro x _
      rw [M.bichar_neg_left, M.bichar_neg_right, inv_inv]
def gaussSum : k :=
  M.sqrtCard⁻¹ * ∑ x, (M.gaussian x)⁻¹
def weil (f : G → k) (x : G) : k :=
  (M.gaussian x)⁻¹ * M.fourier f x
theorem weil_const_mul (c : k) (f : G → k) (x : G) :
    M.weil (fun z => c * f z) x = c * M.weil f x := by
  simp only [weil, M.fourier_const_mul]
  ring
private def weilKernel (x t : G) : k :=
  M.gaussian t * (M.gaussian (x + t))⁻¹
private theorem weil_kernel (x t : G) :
    (M.gaussian x)⁻¹ * M.bichar t (-x) =
      M.weilKernel x t := by
  dsimp only [weilKernel]
  rw [M.bichar_neg_right, M.bichar_comm t x, M.gaussian_add x t]
  field_simp [M.gaussian_ne_zero x, M.gaussian_ne_zero t, M.bichar_ne_zero x t]
private theorem weil_eq_sum (f : G → k) (x : G) :
    M.weil f x = M.sqrtCard⁻¹ * ∑ t, f t * M.weilKernel x t := by
  simp only [weil, fourier]
  calc
    _ = M.sqrtCard⁻¹ * ((M.gaussian x)⁻¹ *
        ∑ t, f t * M.bichar t (-x)) := by ring
    _ = M.sqrtCard⁻¹ * ∑ t, f t *
        ((M.gaussian x)⁻¹ * M.bichar t (-x)) := by
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by simp only [M.weil_kernel]
private theorem gaussian_cross (r s t : G) :
    M.gaussian r * M.gaussian s * M.gaussian t * M.gaussian (r + s + t) =
      M.gaussian (r + t) * M.gaussian (r + s) * M.gaussian (s + t) := by
  simp only [M.gaussian_add, M.bichar_add_left]
  ring
private theorem gaussian_kernel_three (x r s t : G) :
    M.weilKernel x r * M.weilKernel r s * M.weilKernel s t =
        (M.gaussian (x + r))⁻¹ * M.gaussian (r + t) *
          (M.gaussian (r + s + t))⁻¹ := by
  have hc := M.gaussian_cross r s t
  dsimp only [weilKernel]
  field_simp [M.gaussian_ne_zero (x + r), M.gaussian_ne_zero (r + s),
    M.gaussian_ne_zero (s + t), M.gaussian_ne_zero (r + s + t)]
  convert hc using 1
  ring
private theorem sum_gaussian_shift_inv (u : G) :
    (∑ s, (M.gaussian (u + s))⁻¹) = ∑ s, (M.gaussian s)⁻¹ := by
  exact Fintype.sum_equiv (Equiv.addLeft u) _ _ (fun _ => rfl)
private theorem sum_gaussian_ratio [DecidableEq G] (x t : G) :
    (∑ r, (M.gaussian (x + r))⁻¹ * M.gaussian (r + t)) =
      if t = x then (Fintype.card G : k) else 0 := by
  have hratio (r : G) :
      (M.gaussian (x + r))⁻¹ * M.gaussian (r + t) =
        M.gaussian (t - x) * M.bichar (x + r) (t - x) := by
    have heq : r + t = (x + r) + (t - x) := by abel
    rw [heq, M.gaussian_add (x + r) (t - x)]
    field_simp [M.gaussian_ne_zero (x + r)]
  have hsum :
      (∑ r, (M.gaussian (x + r))⁻¹ * M.gaussian (r + t)) =
        M.gaussian (t - x) * M.bichar x (t - x) *
          ∑ r, M.bichar (t - x) r := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [hratio, M.bichar_add_left, M.bichar_comm r (t - x)]
    ring
  rw [hsum, M.sum_bichar]
  by_cases h : t = x
  · subst t
    simp
  · have hne : t - x ≠ 0 := sub_ne_zero.mpr h
    simp only [hne, h, ↓reduceIte, mul_zero]
private theorem sum_weilKernel [DecidableEq G] (x t : G) :
    (∑ r, ∑ s, M.weilKernel x r * M.weilKernel r s * M.weilKernel s t) =
      (∑ u, (M.gaussian u)⁻¹) *
        (if t = x then (Fintype.card G : k) else 0) := by
  simp_rw [M.gaussian_kernel_three]
  have hs (r : G) :
      (∑ s, (M.gaussian (x + r))⁻¹ * M.gaussian (r + t) *
        (M.gaussian (r + s + t))⁻¹) =
        ((M.gaussian (x + r))⁻¹ * M.gaussian (r + t)) *
          ∑ u, (M.gaussian u)⁻¹ := by
    have hshift : (∑ s, (M.gaussian (r + s + t))⁻¹) =
        ∑ u, (M.gaussian u)⁻¹ := by
      calc
        _ = ∑ s, (M.gaussian ((r + t) + s))⁻¹ := by
          apply Finset.sum_congr rfl
          intro s _
          congr 1
          abel_nf
        _ = _ := M.sum_gaussian_shift_inv (r + t)
    calc
      _ = ((M.gaussian (x + r))⁻¹ * M.gaussian (r + t)) *
          ∑ s, (M.gaussian (r + s + t))⁻¹ := by rw [Finset.mul_sum]
      _ = _ := by rw [hshift]
  simp_rw [hs]
  rw [← Finset.sum_mul, M.sum_gaussian_ratio]
  ring
private theorem weil_cube_sum (f : G → k) (x : G) :
    M.weil (M.weil (M.weil f)) x =
      (M.sqrtCard⁻¹) ^ 3 * ∑ t, f t *
        (∑ r, ∑ s, M.weilKernel x r * M.weilKernel r s * M.weilKernel s t) := by
  simp only [M.weil_eq_sum, Finset.mul_sum, Finset.sum_mul]
  have hreorder (F : G → G → G → k) :
      (∑ r, ∑ s, ∑ t, F r s t) = ∑ t, ∑ r, ∑ s, F r s t := by
    calc
      _ = ∑ r, ∑ t, ∑ s, F r s t := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_comm]
      _ = _ := by rw [Finset.sum_comm]
  have hpoint (r s t : G) :
      M.sqrtCard⁻¹ * (M.sqrtCard⁻¹ *
        (M.sqrtCard⁻¹ * (f t * M.weilKernel s t) * M.weilKernel r s) *
          M.weilKernel x r) =
        (M.sqrtCard⁻¹) ^ 3 * f t * M.weilKernel s t *
          M.weilKernel r s * M.weilKernel x r := by ring
  simp_rw [hpoint]
  rw [hreorder (fun r s t => (M.sqrtCard⁻¹) ^ 3 * f t *
    M.weilKernel s t * M.weilKernel r s * M.weilKernel x r)]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring
theorem weil_weil_weil (f : G → k) (x : G) :
    M.weil (M.weil (M.weil f)) x = M.gaussSum * f x := by
  classical
  let S : k := ∑ u, (M.gaussian u)⁻¹
  calc
    _ = (M.sqrtCard⁻¹) ^ 3 * ∑ t, f t *
        (S * if t = x then (Fintype.card G : k) else 0) := by
      rw [M.weil_cube_sum]
      simp only [M.sum_weilKernel]
      rfl
    _ = (M.sqrtCard⁻¹) ^ 3 * (f x * (S * Fintype.card G)) := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    _ = M.gaussSum * f x := by
      change (M.sqrtCard⁻¹) ^ 3 * (f x * (S * Fintype.card G)) =
        (M.sqrtCard⁻¹ * S) * f x
      calc
        _ = ((M.sqrtCard⁻¹) ^ 2 * Fintype.card G) *
            ((M.sqrtCard⁻¹ * S) * f x) := by ring
        _ = _ := by rw [M.sqrtCard_inv_sq_mul_card, one_mul]
open scoped Classical in
private theorem sum_bichar_nondegenerate_subgroup (H : AddSubgroup G)
    (hH : ∀ y ∈ H, (∀ x ∈ H, M.bichar x y = 1) → y = 0) (y : H) :
    (∑ x : H, M.bichar x y) = if y = 0 then (Nat.card H : k) else 0 := by
  classical
  have horth : (y : G) ∈ M.orthogonal H ↔ y = 0 := by
    constructor
    · intro hy
      apply Subtype.ext
      apply hH y y.property
      intro x hx
      rw [M.bichar_comm]
      exact (M.mem_orthogonal.mp hy) x hx
    · intro hy
      subst y
      simp
  calc
    _ = ∑ x : H, M.bichar y x := by
      apply Finset.sum_congr rfl
      intro x _
      exact M.bichar_comm x y
    _ = ∑ x with x ∈ H, M.bichar y x := by
      simpa using (Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
        (p := fun x : G => x ∈ H) (f := M.bichar y))
    _ = _ := by
      rw [M.sum_bichar_subgroup, horth]
      split_ifs <;> rfl
open scoped Classical in
theorem sum_gaussian_inv_mul_sum_gaussian (H : AddSubgroup G)
    (hH : ∀ y ∈ H, (∀ x ∈ H, M.bichar x y = 1) → y = 0) :
    (∑ x : H, (M.gaussian x)⁻¹) * ∑ x : H, M.gaussian x = (Nat.card H : k) := by
  classical
  have hterm (x y : H) :
      (M.gaussian x)⁻¹ * M.gaussian (x + y) = M.gaussian y * M.bichar x y := by
    rw [M.gaussian_add]
    field_simp [M.gaussian_ne_zero x]
  calc
    _ = ∑ x : H, ∑ z : H, (M.gaussian x)⁻¹ * M.gaussian z := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ x : H, ∑ y : H, (M.gaussian x)⁻¹ * M.gaussian (x + y) := by
      apply Finset.sum_congr rfl
      intro x _
      exact (Fintype.sum_equiv (Equiv.addLeft x)
        (fun y : H => (M.gaussian x)⁻¹ * M.gaussian (x + y))
        (fun z : H => (M.gaussian x)⁻¹ * M.gaussian z) (fun _ => rfl)).symm
    _ = ∑ y : H, M.gaussian y * ∑ x : H, M.bichar x y := by
      simp_rw [hterm]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp_rw [M.sum_bichar_nondegenerate_subgroup H hH]
      simp
theorem norm_gaussian (M : MetricGroup G ℂ) (x : G) : ‖M.gaussian x‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one (M.gaussian_pow_two_mul_card x)
  exact Nat.mul_ne_zero (by decide) (Fintype.card_ne_zero)
theorem conj_gaussian_inv (M : MetricGroup G ℂ) (x : G) :
    (starRingEnd ℂ) ((M.gaussian x)⁻¹) = M.gaussian x := by
  have hm : M.gaussian x * (starRingEnd ℂ) (M.gaussian x) = 1 := by
    rw [Complex.mul_conj', M.norm_gaussian x]
    norm_num
  rw [map_inv₀, eq_inv_of_mul_eq_one_right hm, inv_inv]
theorem norm_gaussSum (M : MetricGroup G ℂ)
    (hs : M.sqrtCard = (Real.sqrt (Fintype.card G) : ℂ)) : ‖M.gaussSum‖ = 1 := by
  classical
  let S : ℂ := ∑ x, (M.gaussian x)⁻¹
  have hconj : (starRingEnd ℂ) S = ∑ x, M.gaussian x := by
    simp only [S, map_sum, M.conj_gaussian_inv]
  have hcore : S * (starRingEnd ℂ) S = (Fintype.card G : ℂ) := by
    have htop := M.sum_gaussian_inv_mul_sum_gaussian (⊤ : AddSubgroup G) (by
      intro y _ hy
      apply M.nondegenerate
      intro x
      change M.bichar y x = 1
      rw [M.bichar_comm]
      exact hy x (by simp))
    have hsumInv : (∑ x : (⊤ : AddSubgroup G), (M.gaussian x)⁻¹) = S := by
      unfold S
      exact Fintype.sum_equiv AddSubgroup.topEquiv.toEquiv _ _ (fun _ => rfl)
    have hsum : (∑ x : (⊤ : AddSubgroup G), M.gaussian x) = ∑ x : G, M.gaussian x := by
      exact Fintype.sum_equiv AddSubgroup.topEquiv.toEquiv _ _ (fun _ => rfl)
    have hcard : Nat.card (⊤ : AddSubgroup G) = Fintype.card G := by
      rw [Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
    calc
      _ = (∑ x : (⊤ : AddSubgroup G), (M.gaussian x)⁻¹) *
          ∑ x : (⊤ : AddSubgroup G), M.gaussian x := by rw [hsumInv, hsum, hconj]
      _ = (Nat.card (⊤ : AddSubgroup G) : ℂ) := htop
      _ = _ := by rw [hcard]
  have hS : ‖S‖ ^ 2 = (Fintype.card G : ℝ) := by
    exact Complex.ofReal_inj.mp (by simpa using (Complex.mul_conj' S).symm.trans hcore)
  have hsqrtNorm : ‖M.sqrtCard‖ ^ 2 = (Fintype.card G : ℝ) := by
    rw [hs, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  have hsc : ‖M.sqrtCard‖ ≠ 0 := by simpa using M.sqrtCard_ne_zero
  have hnormsq : ‖M.gaussSum‖ ^ 2 = 1 := by
    unfold MetricGroup.gaussSum
    rw [norm_mul, norm_inv]
    change (‖M.sqrtCard‖⁻¹ * ‖S‖) ^ 2 = 1
    rw [mul_pow, inv_pow, hS, ← hsqrtNorm,
      inv_mul_cancel₀ (pow_ne_zero 2 hsc)]
  nlinarith [norm_nonneg M.gaussSum]
end MetricGroup
end SIC
end

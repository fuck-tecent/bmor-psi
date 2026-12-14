import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace Route252Part02Aux

open MeasureTheory Polynomial Real

abbrev I : Set ℝ := Set.Icc (-1 : ℝ) 1
abbrev Field : Type := ContinuousMap I ℝ
abbrev AT : Type := lp (fun _ : ℕ => ℝ) 1

def μ : Measure I :=
  ((volume : Measure ℝ).comap (Subtype.val : I → ℝ)).withDensity
    (fun t => ENNReal.ofReal ((2 / π) * √(1 - (t.val) ^ 2)))

def vFun (t : I) : ℝ := (1 + t.val) / 2

def UFun (l : ℕ) (t : I) : ℝ := (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval t.val

def TFun (n : ℕ) (t : I) : ℝ := (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval t.val

def cfFun (W : I → ℝ) (l : ℕ) : ℝ := ∫ t, W t * UFun l t ∂μ

def wFun : ℝ → ℝ := Function.invFun (fun s : ℝ => s + s ^ 5)

def srcFun (t : I) (s : ℝ) : ℝ :=
  let z := vFun t * s
  let b := if vFun t = 1 then 3 else min 3 ((12 / 25) * vFun t / (1 - vFun t))
  let c := max (-b) (min b z)
  let y := wFun c
  if vFun t = 0 then 0 else 5 / (vFun t) ^ 2 * (y ^ 3 + 3 * y ^ 2 / (1 + 5 * y ^ 4) * (z - c))

def nsFun (W : Field) (t : I) : ℝ := srcFun t (W t)

def natDist (m n : ℕ) : ℕ := ((m : ℤ) - (n : ℤ)).natAbs

/-! ### Small Finset sum helpers -/

lemma finset_continuous_sum {α : Type*} (s : Finset α) (f : α → I → ℝ)
    (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun t => ∑ a ∈ s, f a t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact continuous_const
  | @insert a s ha ih =>
    have h1 : (fun t => ∑ x ∈ insert a s, f x t) = fun t => f a t + ∑ x ∈ s, f x t := by
      funext t; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma finset_integrable_sum {α : Type*} (s : Finset α) (f : α → I → ℝ)
    (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun t => ∑ a ∈ s, f a t) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun t => ∑ x ∈ insert a s, f x t) = fun t => f a t + ∑ x ∈ s, f x t := by
      funext t; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma finset_integral_sum {α : Type*} (s : Finset α) (f : α → I → ℝ)
    (hf : ∀ a ∈ s, Integrable (f a) μ) :
    ∫ t, (∑ a ∈ s, f a t) ∂μ = ∑ a ∈ s, ∫ t, f a t ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun t => ∑ x ∈ insert a s, f x t) = fun t => f a t + ∑ x ∈ s, f x t := by
      funext t; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha]
    have h2 : Integrable (fun t => ∑ x ∈ s, f x t) μ :=
      finset_integrable_sum s f (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    rw [integral_add (hf a (Finset.mem_insert_self a s)) h2,
      ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]

/-! ### Part 1: Measure μ and Chebyshev U orthonormality / Bessel / Parseval -/

lemma vFun_nonneg (t : I) : 0 ≤ vFun t := by
  have ht := t.2.1
  dsimp only [vFun]
  linarith

lemma vFun_le_one (t : I) : vFun t ≤ 1 := by
  have ht := t.2.2
  dsimp only [vFun]
  linarith

lemma weight_nonneg (x : ℝ) : 0 ≤ (2 / π) * √(1 - x ^ 2) := by
  positivity

lemma integral_mu_eq_interval (f : ℝ → ℝ) :
    ∫ t : I, f t.val ∂μ = ∫ x in (-1 : ℝ)..1, ((2 / π) * √(1 - x ^ 2)) * f x := by
  have hmeas_d : Measurable (fun t : I => ENNReal.ofReal ((2 / π) * √(1 - (t.val) ^ 2))) := by
    fun_prop
  have hlt : ∀ᵐ t ∂((volume : Measure ℝ).comap (Subtype.val : I → ℝ)),
      ENNReal.ofReal ((2 / π) * √(1 - (t.val) ^ 2)) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  dsimp only [μ]
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_d hlt]
  have h1 : ∀ t : I,
      (ENNReal.ofReal ((2 / π) * √(1 - (t.val) ^ 2))).toReal • f t.val =
        ((2 / π) * √(1 - (t.val) ^ 2)) * f t.val := by
    intro t
    rw [ENNReal.toReal_ofReal (weight_nonneg t.val), smul_eq_mul]
  simp_rw [h1]
  have hme : MeasurableEmbedding (Subtype.val : I → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hmap : Measure.map (Subtype.val : I → ℝ)
      ((volume : Measure ℝ).comap (Subtype.val : I → ℝ)) = volume.restrict I := by
    rw [hme.map_comap, Subtype.range_coe]
  rw [← hme.integral_map (g := fun x => ((2 / π) * √(1 - x ^ 2)) * f x), hmap]
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

lemma integral_mu_eq_measureT (f : ℝ → ℝ) :
    ∫ t : I, f t.val ∂μ = (2 / π) * ∫ x, (1 - x ^ 2) * f x ∂Polynomial.Chebyshev.measureT := by
  rw [integral_mu_eq_interval, Polynomial.Chebyshev.integral_measureT,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with x hx
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
  have hpos : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  by_cases h0 : 1 - x ^ 2 = 0
  · simp [h0]
  · have hpos' : 0 < 1 - x ^ 2 := lt_of_le_of_ne hpos (Ne.symm h0)
    have hsq : √(1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos').ne'
    rw [Real.sqrt_inv]
    have hmul : (1 - x ^ 2) * (√(1 - x ^ 2))⁻¹ = √(1 - x ^ 2) := by
      have hs : √(1 - x ^ 2) * √(1 - x ^ 2) = 1 - x ^ 2 := Real.mul_self_sqrt hpos
      field_simp [hsq]
      linarith
    calc ((2 / π) * √(1 - x ^ 2)) * f x
        = (2 / π) * (((1 - x ^ 2) * (√(1 - x ^ 2))⁻¹) * f x) := by rw [hmul]; ring
      _ = (2 / π) * ((1 - x ^ 2) * f x * (√(1 - x ^ 2))⁻¹) := by ring

lemma integral_U_mul_U (m n : ℕ) :
    ∫ t : I, UFun m t * UFun n t ∂μ = if m = n then 1 else 0 := by
  let g : ℝ → ℝ := fun x =>
    (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x
  change ∫ t : I, g t.val ∂μ = if m = n then 1 else 0
  rw [integral_mu_eq_measureT g, Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
  have hcos : ∀ θ : ℝ,
      (1 - (cos θ) ^ 2) * g (cos θ) =
      ((Polynomial.Chebyshev.T ℝ ((m : ℤ) - (n : ℤ))).eval (cos θ) -
        (Polynomial.Chebyshev.T ℝ ((m : ℤ) + (n : ℤ) + 2)).eval (cos θ)) / 2 := by
    intro θ
    dsimp only [g]
    have h1 : 1 - (cos θ) ^ 2 = (sin θ) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    have hm := Polynomial.Chebyshev.U_real_cos θ (m : ℤ)
    have hn := Polynomial.Chebyshev.U_real_cos θ (n : ℤ)
    have htm := Polynomial.Chebyshev.T_real_cos θ ((m : ℤ) - (n : ℤ))
    have htp := Polynomial.Chebyshev.T_real_cos θ ((m : ℤ) + (n : ℤ) + 2)
    rw [h1, htm, htp]
    have hlhs : (sin θ) ^ 2 * ((Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (cos θ) *
        (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (cos θ)) =
        ((Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (cos θ) * sin θ) *
        ((Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (cos θ) * sin θ) := by ring
    rw [hlhs, hm, hn]
    have htrig := Real.two_mul_sin_mul_sin (((m : ℤ) + 1 : ℝ) * θ) (((n : ℤ) + 1 : ℝ) * θ)
    have ha1 : ((m : ℤ) + 1 : ℝ) * θ - ((n : ℤ) + 1 : ℝ) * θ = ↑((m : ℤ) - (n : ℤ)) * θ := by
      push_cast; ring
    have ha2 : ((m : ℤ) + 1 : ℝ) * θ + ((n : ℤ) + 1 : ℝ) * θ = ↑((m : ℤ) + (n : ℤ) + 2) * θ := by
      push_cast; ring
    rw [ha1, ha2] at htrig
    linarith
  let h : ℝ → ℝ := fun x =>
    ((Polynomial.Chebyshev.T ℝ ((m : ℤ) - (n : ℤ))).eval x -
      (Polynomial.Chebyshev.T ℝ ((m : ℤ) + (n : ℤ) + 2)).eval x) / 2
  have hcos' : ∀ θ : ℝ, (1 - (cos θ) ^ 2) * g (cos θ) = h (cos θ) := hcos
  simp_rw [hcos']
  rw [← Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
  dsimp only [h]
  have hint1 : Integrable (fun x => (Polynomial.Chebyshev.T ℝ ((m : ℤ) - (n : ℤ))).eval x)
      Polynomial.Chebyshev.measureT :=
    Polynomial.Chebyshev.integrable_measureT (by fun_prop)
  have hint2 : Integrable (fun x => (Polynomial.Chebyshev.T ℝ ((m : ℤ) + (n : ℤ) + 2)).eval x)
      Polynomial.Chebyshev.measureT :=
    Polynomial.Chebyshev.integrable_measureT (by fun_prop)
  rw [integral_div, integral_sub hint1 hint2]
  have hp2 : ((m : ℤ) + (n : ℤ) + 2) ≠ 0 := by omega
  rw [Polynomial.Chebyshev.integral_eval_T_real_measureT_of_ne_zero hp2, sub_zero]
  split_ifs with hmn
  · subst hmn
    rw [sub_self, Polynomial.Chebyshev.integral_eval_T_real_measureT_zero]
    field_simp [Real.pi_ne_zero]
  · have hne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
    rw [Polynomial.Chebyshev.integral_eval_T_real_measureT_of_ne_zero hne]
    simp

lemma mu_univ : μ Set.univ = 1 := by
  have h1 : ∫ t : I, (1 : ℝ) ∂μ = 1 := by
    have h0 := integral_U_mul_U 0 0
    simpa [UFun] using h0
  dsimp only [μ] at h1 ⊢
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hbound : ∀ t : I, ENNReal.ofReal ((2 / π) * √(1 - (t.val) ^ 2)) ≤ ENNReal.ofReal (2 / π) := by
    intro t
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : √(1 - (t.val) ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]
      nlinarith [sq_nonneg t.val]
    have hpi : 0 ≤ (2 / π : ℝ) := by positivity
    nlinarith
  have hfin_comap : ((volume : Measure ℝ).comap (Subtype.val : I → ℝ)) Set.univ < ⊤ := by
    have hme : MeasurableEmbedding (Subtype.val : I → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    have hmap : Measure.map (Subtype.val : I → ℝ)
        ((volume : Measure ℝ).comap (Subtype.val : I → ℝ)) = volume.restrict I := by
      rw [hme.map_comap, Subtype.range_coe]
    have hpre : (Subtype.val : I → ℝ) ⁻¹' I = Set.univ := by
      ext t; simp
    rw [← hpre, ← Measure.map_apply hme.measurable measurableSet_Icc, hmap,
      Measure.restrict_apply measurableSet_Icc, Set.inter_self]
    exact measure_Icc_lt_top
  have hne_top : ∫⁻ t : I, ENNReal.ofReal ((2 / π) * √(1 - (t.val) ^ 2))
      ∂((volume : Measure ℝ).comap (Subtype.val : I → ℝ)) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono hbound) ?_)
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_comap
  have hreal := integral_eq_lintegral_of_nonneg_ae
    (μ := ((volume : Measure ℝ).comap (Subtype.val : I → ℝ)).withDensity
      (fun t => ENNReal.ofReal ((2 / π) * √(1 - (t.val) ^ 2))))
    (f := fun _ : I => (1 : ℝ))
    (Filter.Eventually.of_forall (fun _ => by norm_num))
    aestronglyMeasurable_const
  rw [h1] at hreal
  simp only [ENNReal.ofReal_one, lintegral_const, one_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hreal
  rw [← ENNReal.ofReal_toReal hne_top, ← hreal, ENNReal.ofReal_one]

instance instIsProbabilityMeasureMu : IsProbabilityMeasure μ := ⟨mu_univ⟩

lemma abs_T_le_one (n : ℕ) (t : I) : |TFun n t| ≤ 1 := by
  dsimp only [TFun]
  have ht : t.val = cos (arccos t.val) := (Real.cos_arccos t.2.1 t.2.2).symm
  rw [ht, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

lemma T_mul_T_eval (m n : ℕ) (t : I) :
    TFun m t * TFun n t = (TFun (m + n) t + TFun (natDist m n) t) / 2 := by
  dsimp only [TFun, natDist]
  have h := congrArg (Polynomial.eval t.val) (Polynomial.Chebyshev.T_mul_T ℝ (m : ℤ) (n : ℤ))
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_add] at h
  have h1 : (m : ℤ) + (n : ℤ) = ((m + n : ℕ) : ℤ) := by push_cast; rfl
  have h2 : Polynomial.Chebyshev.T ℝ ((m : ℤ) - (n : ℤ)) =
      Polynomial.Chebyshev.T ℝ ((((m : ℤ) - (n : ℤ)).natAbs : ℕ) : ℤ) :=
    (Polynomial.Chebyshev.T_natAbs ℝ ((m : ℤ) - (n : ℤ))).symm
  rw [h1, h2] at h
  linarith

lemma abs_U_le (l : ℕ) (t : I) : |UFun l t| ≤ (l : ℝ) + 1 := by
  induction l using Nat.twoStepInduction with
  | zero =>
    simp [UFun]
  | one =>
    simp only [UFun, Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hle : |t.val| ≤ 1 := abs_le.mpr ⟨t.2.1, t.2.2⟩
    linarith
  | more k ih0 _ =>
    dsimp only [UFun]
    have hrec := congrArg (Polynomial.eval t.val) (Polynomial.Chebyshev.U_eq_two_mul_T_add_U ℝ (k : ℤ))
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] at hrec
    have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; rfl
    rw [hcast, hrec]
    have hT : |TFun (k + 2) t| ≤ 1 := abs_T_le_one (k + 2) t
    dsimp only [TFun] at hT
    rw [hcast] at hT
    calc |2 * (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2)).eval t.val +
            (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval t.val|
        ≤ |2 * (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2)).eval t.val| +
            |(Polynomial.Chebyshev.U ℝ (k : ℤ)).eval t.val| := abs_add_le _ _
      _ = 2 * |(Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2)).eval t.val| + |UFun k t| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; rfl
      _ ≤ 2 * 1 + ((k : ℝ) + 1) := by linarith
      _ = ((k + 2 : ℕ) : ℝ) + 1 := by push_cast; ring

lemma continuous_UFun (l : ℕ) : Continuous (UFun l) := by
  unfold UFun
  fun_prop

lemma continuous_TFun (n : ℕ) : Continuous (TFun n) := by
  unfold TFun
  fun_prop

lemma integrable_of_bounded_measurable {f : I → ℝ} (hm : AEStronglyMeasurable f μ)
    (C : ℝ) (hb : ∀ t : I, |f t| ≤ C) : Integrable f μ := by
  refine Integrable.of_bound hm C (Filter.Eventually.of_forall fun t => ?_)
  simpa [Real.norm_eq_abs] using hb t

lemma bessel_finset {f : I → ℝ} (hm : AEStronglyMeasurable f μ) (C : ℝ) (hb : ∀ t : I, |f t| ≤ C)
    (N : ℕ) :
    ∑ l ∈ Finset.range N, (cfFun f l) ^ 2 ≤ ∫ t, (f t) ^ 2 ∂μ := by
  have hint_f2 : Integrable (fun t => (f t) ^ 2) μ := by
    refine integrable_of_bounded_measurable (hm.pow 2) (C ^ 2) fun t => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    have hC : 0 ≤ C := le_trans (abs_nonneg (f t)) (hb t)
    nlinarith [hb t, sq_abs (f t), abs_nonneg (f t)]
  have hint_fU : ∀ l, Integrable (fun t => f t * UFun l t) μ := fun l => by
    refine integrable_of_bounded_measurable (hm.mul (continuous_UFun l).aestronglyMeasurable)
      (C * ((l : ℝ) + 1)) fun t => ?_
    rw [abs_mul]
    exact mul_le_mul (hb t) (abs_U_le l t) (abs_nonneg _) (le_trans (abs_nonneg _) (hb t))
  have hint_UU : ∀ l m, Integrable (fun t => UFun l t * UFun m t) μ := fun l m =>
    ((continuous_UFun l).mul (continuous_UFun m)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let s : I → ℝ := fun t => ∑ l ∈ Finset.range N, cfFun f l * UFun l t
  have hs_cont : Continuous s :=
    finset_continuous_sum _ _ (fun l _ => continuous_const.mul (continuous_UFun l))
  have hint_fs : Integrable (fun t => f t * s t) μ := by
    have hfun : (fun t => f t * s t) = fun t => ∑ l ∈ Finset.range N, cfFun f l * (f t * UFun l t) := by
      funext t; dsimp only [s]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [hfun]
    exact finset_integrable_sum _ _ (fun l _ => (hint_fU l).const_mul _)
  have hint_s2 : Integrable (fun t => (s t) ^ 2) μ :=
    (hs_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_int_fs : ∫ t, f t * s t ∂μ = ∑ l ∈ Finset.range N, (cfFun f l) ^ 2 := by
    have hfun : (fun t => f t * s t) = fun t => ∑ l ∈ Finset.range N, cfFun f l * (f t * UFun l t) := by
      funext t; dsimp only [s]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [hfun, finset_integral_sum _ _ (fun l _ => (hint_fU l).const_mul _)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul]
    dsimp only [cfFun]; ring
  have h_int_s2 : ∫ t, (s t) ^ 2 ∂μ = ∑ l ∈ Finset.range N, (cfFun f l) ^ 2 := by
    have hfun : (fun t => (s t) ^ 2) =
        fun t => ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (cfFun f l * cfFun f m) * (UFun l t * UFun m t) := by
      funext t; dsimp only [s]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hfun, finset_integral_sum _ _ (fun l _ =>
      finset_integrable_sum _ _ (fun m _ => (hint_UU l m).const_mul _))]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [finset_integral_sum _ _ (fun m _ => (hint_UU l m).const_mul _)]
    have hinner : ∀ m ∈ Finset.range N,
        ∫ t, (cfFun f l * cfFun f m) * (UFun l t * UFun m t) ∂μ =
          if m = l then (cfFun f l) ^ 2 else 0 := by
      intro m _
      rw [integral_const_mul, integral_U_mul_U]
      by_cases hml : m = l
      · subst hml; simp [sq]
      · simp [hml, Ne.symm hml]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range N) l]
    simp [hl]
  have hnonneg : 0 ≤ ∫ t, (f t - s t) ^ 2 ∂μ :=
    integral_nonneg (fun t => sq_nonneg _)
  have hexp : (fun t => (f t - s t) ^ 2) =
      fun t => ((f t) ^ 2 - 2 * (f t * s t)) + (s t) ^ 2 := by
    funext t; ring
  have hint_sub : Integrable (fun t => (f t) ^ 2 - 2 * (f t * s t)) μ :=
    hint_f2.sub (hint_fs.const_mul 2)
  have hadd : ∫ t, (((f t) ^ 2 - 2 * (f t * s t)) + (s t) ^ 2) ∂μ =
      (∫ t, ((f t) ^ 2 - 2 * (f t * s t)) ∂μ) + ∫ t, (s t) ^ 2 ∂μ :=
    integral_add hint_sub hint_s2
  have hsub : ∫ t, ((f t) ^ 2 - 2 * (f t * s t)) ∂μ =
      (∫ t, (f t) ^ 2 ∂μ) - ∫ t, 2 * (f t * s t) ∂μ :=
    integral_sub hint_f2 (hint_fs.const_mul 2)
  have hmul : ∫ t, 2 * (f t * s t) ∂μ = 2 * ∫ t, f t * s t ∂μ := integral_const_mul 2 _
  rw [hexp, hadd, hsub, hmul, h_int_fs, h_int_s2] at hnonneg
  linarith

lemma bessel_summable {f : I → ℝ} (hm : AEStronglyMeasurable f μ) (C : ℝ) (hb : ∀ t : I, |f t| ≤ C) :
    Summable (fun l => (cfFun f l) ^ 2) ∧ (∑' l, (cfFun f l) ^ 2) ≤ ∫ t, (f t) ^ 2 ∂μ := by
  have hsum : Summable (fun l => (cfFun f l) ^ 2) :=
    summable_of_sum_range_le (fun _ => sq_nonneg _) (bessel_finset hm C hb)
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le (bessel_finset hm C hb)⟩

lemma poly_eq_sum_U (p : ℝ[X]) :
    ∃ (N : ℕ) (a : ℕ → ℝ), p = ∑ l ∈ Finset.range N, Polynomial.C (a l) * Polynomial.Chebyshev.U ℝ (l : ℤ) := by
  classical
  suffices ∀ d : ℕ, ∀ q : ℝ[X], q.natDegree ≤ d →
      ∃ a : ℕ → ℝ, q = ∑ l ∈ Finset.range (d + 1), Polynomial.C (a l) * Polynomial.Chebyshev.U ℝ (l : ℤ) by
    obtain ⟨a, ha⟩ := this p.natDegree p le_rfl
    exact ⟨p.natDegree + 1, a, ha⟩
  intro d
  induction d with
  | zero =>
    intro q hq
    refine ⟨fun l => if l = 0 then q.coeff 0 else 0, ?_⟩
    rw [Finset.sum_range_one]
    simp only [↓reduceIte, Nat.cast_zero, Polynomial.Chebyshev.U_zero, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)
  | succ d ih =>
    intro q hq
    let c : ℝ := q.coeff (d + 1) / (2 : ℝ) ^ (d + 1)
    let r : ℝ[X] := q - Polynomial.C c * Polynomial.Chebyshev.U ℝ ((d + 1 : ℕ) : ℤ)
    have hr_deg : r.natDegree ≤ d := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hlt : r.degree < (d + 1 : ℕ) := by
          refine lt_of_le_of_ne ?_ ?_
          · refine le_trans (Polynomial.degree_sub_le _ _) (max_le ?_ ?_)
            · exact le_trans Polynomial.degree_le_natDegree (WithBot.coe_le_coe.mpr hq)
            · refine le_trans (Polynomial.degree_mul_le (Polynomial.C c) _) ?_
              rw [Polynomial.Chebyshev.degree_U_natCast]
              exact le_trans (add_le_add Polynomial.degree_C_le le_rfl) (by simp)
          · intro heq
            have hcoeff : r.coeff (d + 1) = 0 := by
              dsimp only [r]
              rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
              have hUdeg : (Polynomial.Chebyshev.U ℝ ((d + 1 : ℕ) : ℤ)).natDegree = d + 1 :=
                Polynomial.Chebyshev.natDegree_U_natCast ℝ (d + 1)
              have hUlead : (Polynomial.Chebyshev.U ℝ ((d + 1 : ℕ) : ℤ)).coeff (d + 1) = (2 : ℝ) ^ (d + 1) := by
                have hl := Polynomial.Chebyshev.leadingCoeff_U_natCast ℝ (d + 1)
                rw [Polynomial.leadingCoeff, hUdeg] at hl
                exact hl
              rw [hUlead]
              dsimp only [c]
              have h2ne : (2 : ℝ) ^ (d + 1) ≠ 0 := by positivity
              field_simp [h2ne]
              ring
            have hnd : r.natDegree = d + 1 := Polynomial.natDegree_eq_of_degree_eq_some heq
            have hne : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr0
            rw [Polynomial.leadingCoeff, hnd] at hne
            exact hne hcoeff
        have hnat : r.natDegree < d + 1 := by
          rw [Polynomial.degree_eq_natDegree hr0] at hlt
          exact_mod_cast hlt
        omega
    obtain ⟨a, ha⟩ := ih r hr_deg
    refine ⟨fun l => if l = d + 1 then c else a l, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum : ∑ l ∈ Finset.range (d + 1),
        Polynomial.C (if l = d + 1 then c else a l) * Polynomial.Chebyshev.U ℝ (l : ℤ) = r := by
      rw [ha]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hne : l ≠ d + 1 := by simp only [Finset.mem_range] at hl; omega
      simp [hne]
    rw [hsum]
    dsimp only [r]
    ring

lemma parseval_continuous (W : Field) :
    (∑' l, (cfFun W l) ^ 2) = ∫ t, (W t) ^ 2 ∂μ := by
  have hC : ∀ t : I, |W t| ≤ ‖W‖ := fun t => by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm W t
  obtain ⟨hsum, hle⟩ := bessel_summable W.continuous.aestronglyMeasurable ‖W‖ hC
  refine le_antisymm hle ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : 0 < √ε := Real.sqrt_pos.mpr hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap (-1) 1 W (√ε) hδ
  obtain ⟨N, a, rfl⟩ := poly_eq_sum_U p
  let g : I → ℝ := fun t => ∑ l ∈ Finset.range N, a l * UFun l t
  have hgp : ∀ t : I, g t = (∑ l ∈ Finset.range N, Polynomial.C (a l) * Polynomial.Chebyshev.U ℝ (l : ℤ)).eval t.val := by
    intro t
    simp [g, UFun, Polynomial.eval_finsetSum]
  have hdiff : ∀ t : I, |g t - W t| ≤ √ε := by
    intro t
    have h1 := ContinuousMap.norm_coe_le_norm
      ((∑ l ∈ Finset.range N, Polynomial.C (a l) * Polynomial.Chebyshev.U ℝ (l : ℤ)).toContinuousMapOn I - W) t
    have h2 : |g t - W t| ≤ ‖(∑ l ∈ Finset.range N, Polynomial.C (a l) * Polynomial.Chebyshev.U ℝ (l : ℤ)).toContinuousMapOn I - W‖ := by
      simpa [Real.norm_eq_abs, hgp t] using h1
    exact le_trans h2 hp.le
  have hint_W2 : Integrable (fun t => (W t) ^ 2) μ :=
    (W.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_WU : ∀ l, Integrable (fun t => W t * UFun l t) μ := fun l =>
    (W.continuous.mul (continuous_UFun l)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_UU : ∀ l m, Integrable (fun t => UFun l t * UFun m t) μ := fun l m =>
    ((continuous_UFun l).mul (continuous_UFun m)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg_cont : Continuous g :=
    finset_continuous_sum _ _ (fun l _ => continuous_const.mul (continuous_UFun l))
  have hint_diff : Integrable (fun t => (g t - W t) ^ 2) μ :=
    ((hg_cont.sub W.continuous).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_int_Wg : ∫ t, W t * g t ∂μ = ∑ l ∈ Finset.range N, a l * cfFun W l := by
    have hfun : (fun t => W t * g t) = fun t => ∑ l ∈ Finset.range N, a l * (W t * UFun l t) := by
      funext t; dsimp only [g]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [hfun, finset_integral_sum _ _ (fun l _ => (hint_WU l).const_mul _)]
    refine Finset.sum_congr rfl fun l _ => by rw [integral_const_mul]; dsimp only [cfFun]
  have h_int_g2 : ∫ t, (g t) ^ 2 ∂μ = ∑ l ∈ Finset.range N, (a l) ^ 2 := by
    have hfun : (fun t => (g t) ^ 2) =
        fun t => ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (a l * a m) * (UFun l t * UFun m t) := by
      funext t; dsimp only [g]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hfun, finset_integral_sum _ _ (fun l _ =>
      finset_integrable_sum _ _ (fun m _ => (hint_UU l m).const_mul _))]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [finset_integral_sum _ _ (fun m _ => (hint_UU l m).const_mul _)]
    have hinner : ∀ m ∈ Finset.range N,
        ∫ t, (a l * a m) * (UFun l t * UFun m t) ∂μ = if m = l then (a l) ^ 2 else 0 := by
      intro m _
      rw [integral_const_mul, integral_U_mul_U]
      by_cases hml : m = l
      · subst hml; simp [sq]
      · simp [hml, Ne.symm hml]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range N) l]
    simp [hl]
  have hWg_int : Integrable (fun t => W t * g t) μ :=
    (W.continuous.mul hg_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg2_int : Integrable (fun t => (g t) ^ 2) μ :=
    (hg_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_le_eps : ∫ t, (g t - W t) ^ 2 ∂μ ≤ ε := by
    have hconst : ∫ _t : I, ε ∂μ = ε := by rw [integral_const, probReal_univ, one_smul]
    rw [← hconst]
    refine integral_mono hint_diff (integrable_const ε) fun t => ?_
    have hdt := hdiff t
    have hsq : (g t - W t) ^ 2 ≤ (√ε) ^ 2 := by
      nlinarith [sq_abs (g t - W t), abs_nonneg (g t - W t), hdt]
    rwa [Real.sq_sqrt hε.le] at hsq
  have hexp : (fun t => (g t - W t) ^ 2) = fun t => ((g t) ^ 2 - 2 * (W t * g t)) + (W t) ^ 2 := by
    funext t; ring
  have hint_sub : Integrable (fun t => (g t) ^ 2 - 2 * (W t * g t)) μ :=
    hg2_int.sub (hWg_int.const_mul 2)
  have hadd : ∫ t, (((g t) ^ 2 - 2 * (W t * g t)) + (W t) ^ 2) ∂μ =
      (∫ t, ((g t) ^ 2 - 2 * (W t * g t)) ∂μ) + ∫ t, (W t) ^ 2 ∂μ :=
    integral_add hint_sub hint_W2
  have hsub : ∫ t, ((g t) ^ 2 - 2 * (W t * g t)) ∂μ =
      (∫ t, (g t) ^ 2 ∂μ) - ∫ t, 2 * (W t * g t) ∂μ :=
    integral_sub hg2_int (hWg_int.const_mul 2)
  have hmul : ∫ t, 2 * (W t * g t) ∂μ = 2 * ∫ t, W t * g t ∂μ := integral_const_mul 2 _
  rw [hexp, hadd, hsub, hmul, h_int_g2, h_int_Wg] at h_le_eps
  have hsq_nonneg : 0 ≤ ∑ l ∈ Finset.range N, (a l - cfFun W l) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsq_exp : ∑ l ∈ Finset.range N, (a l - cfFun W l) ^ 2 =
      ∑ l ∈ Finset.range N, (a l) ^ 2 - 2 * (∑ l ∈ Finset.range N, a l * cfFun W l) +
      ∑ l ∈ Finset.range N, (cfFun W l) ^ 2 := by
    have h1 : ∀ l, (a l - cfFun W l) ^ 2 = (a l) ^ 2 - 2 * (a l * cfFun W l) + (cfFun W l) ^ 2 := by
      intro l; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hpart : ∑ l ∈ Finset.range N, (cfFun W l) ^ 2 ≤ ∑' l, (cfFun W l) ^ 2 :=
    hsum.sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _)
  linarith

/-! ### Part 2: Properties of wFun and srcFun -/

def fPoly (s : ℝ) : ℝ := s + s ^ 5

lemma strictMono_fPoly : StrictMono fPoly := by
  have hp : StrictMono (fun s : ℝ => s ^ 5) :=
    (show Odd (5 : ℕ) from ⟨2, by decide⟩).strictMono_pow
  intro s t hst
  exact add_lt_add hst (hp hst)

lemma continuous_fPoly : Continuous fPoly := by
  unfold fPoly; fun_prop

lemma surjective_fPoly : Function.Surjective fPoly := by
  intro y
  have h1 : ∀ t : ℝ, 0 ≤ t → t ≤ fPoly t := fun t ht => by
    dsimp only [fPoly]; linarith [pow_nonneg ht 5]
  have h2 : ∀ t : ℝ, t ≤ 0 → fPoly t ≤ t := fun t ht => by
    dsimp only [fPoly]
    have hp : t ^ 5 ≤ 0 := by
      have : t ^ 5 = t * (t ^ 2) ^ 2 := by ring
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg _)
    linarith
  let M : ℝ := |y| + 1
  have hM : 0 ≤ M := by positivity
  have hlo : fPoly (-M) ≤ y := by
    have := h2 (-M) (by linarith)
    linarith [neg_abs_le y]
  have hhi : y ≤ fPoly M := by
    have := h1 M hM
    linarith [le_abs_self y]
  have hiv := intermediate_value_Icc (by linarith : -M ≤ M) continuous_fPoly.continuousOn
  obtain ⟨a, _, ha⟩ := hiv ⟨hlo, hhi⟩
  exact ⟨a, ha⟩

lemma wFun_fPoly (s : ℝ) : wFun (fPoly s) = s :=
  Function.leftInverse_invFun strictMono_fPoly.injective s

lemma fPoly_wFun (c : ℝ) : fPoly (wFun c) = c :=
  Function.rightInverse_invFun surjective_fPoly c

lemma wFun_zero : wFun 0 = 0 := by
  have h0 : fPoly 0 = 0 := by simp [fPoly]
  calc wFun 0 = wFun (fPoly 0) := by rw [h0]
    _ = 0 := wFun_fPoly 0

lemma strictMono_wFun : StrictMono wFun := by
  intro a b hab
  by_contra hle
  push Not at hle
  have h1 := strictMono_fPoly.monotone hle
  rw [fPoly_wFun, fPoly_wFun] at h1
  linarith

lemma continuous_wFun : Continuous wFun := by
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective fPoly strictMono_fPoly surjective_fPoly
  have he : (e.symm : ℝ → ℝ) = wFun := by
    funext c
    apply strictMono_fPoly.injective
    have h1 : e (e.symm c) = c := e.apply_symm_apply c
    have h2 : fPoly (e.symm c) = c := h1
    rw [h2, fPoly_wFun]
  rw [← he]
  exact e.symm.continuous

lemma abs_wFun_le (c : ℝ) : |wFun c| ≤ |c| := by
  have h := fPoly_wFun c
  dsimp only [fPoly] at h
  rcases le_or_gt 0 (wFun c) with hw | hw
  · have hc : 0 ≤ c := by linarith [pow_nonneg hw 5]
    rw [abs_of_nonneg hw, abs_of_nonneg hc]
    linarith [pow_nonneg hw 5]
  · have hp : (wFun c) ^ 5 ≤ 0 := by
      have : (wFun c) ^ 5 = (wFun c) * ((wFun c) ^ 2) ^ 2 := by ring
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg hw.le (sq_nonneg _)
    have hc : c ≤ 0 := by linarith
    rw [abs_of_neg hw, abs_of_nonpos hc]
    linarith

lemma hasDerivAt_fPoly (s : ℝ) : HasDerivAt fPoly (1 + 5 * s ^ 4) s := by
  have h3 : HasDerivAt fPoly (1 + (5 : ℕ) * s ^ (5 - 1)) s :=
    (hasDerivAt_id s).add (hasDerivAt_pow 5 s)
  convert h3 using 1

lemma hasDerivAt_wFun (c : ℝ) : HasDerivAt wFun (1 / (1 + 5 * (wFun c) ^ 4)) c := by
  have hne : (1 + 5 * (wFun c) ^ 4 : ℝ) ≠ 0 := by positivity
  have hderiv := hasDerivAt_fPoly (wFun c)
  have hinv := hderiv.of_local_left_inverse continuous_wFun.continuousAt hne
    (Filter.Eventually.of_forall fPoly_wFun)
  simpa [one_div] using hinv

lemma slope_bound (t : I) (hv : 0 < vFun t) (c : ℝ)
    (hc : |c| ≤ if vFun t = 1 then 3 else min 3 ((12 / 25) * vFun t / (1 - vFun t))) :
    0 ≤ 15 / vFun t * ((wFun c) ^ 2 / (1 + 5 * (wFun c) ^ 4)) ∧
      15 / vFun t * ((wFun c) ^ 2 / (1 + 5 * (wFun c) ^ 4)) ≤ 7 := by
  refine ⟨by positivity, ?_⟩
  have hden : 0 < 1 + 5 * (wFun c) ^ 4 := by positivity
  by_cases hv_half : vFun t ≤ 1 / 2
  · have hv_ne1 : vFun t ≠ 1 := by linarith
    simp only [hv_ne1, ↓reduceIte] at hc
    have hcb : |c| ≤ (12 / 25) * vFun t / (1 - vFun t) := le_trans hc (min_le_right _ _)
    have h1mv : (1 / 2 : ℝ) ≤ 1 - vFun t := by linarith
    have h1mv_pos : 0 < 1 - vFun t := by linarith
    have hcb' : |c| ≤ (24 / 25) * vFun t := by
      refine le_trans hcb ?_
      rw [div_le_iff₀ h1mv_pos]
      nlinarith
    have hw : |wFun c| ≤ (24 / 25) * vFun t := le_trans (abs_wFun_le c) hcb'
    have hw2 : (wFun c) ^ 2 ≤ ((24 / 25) * vFun t) ^ 2 := by
      nlinarith [sq_abs (wFun c), abs_nonneg (wFun c), hw]
    have hfrac : (wFun c) ^ 2 / (1 + 5 * (wFun c) ^ 4) ≤ (wFun c) ^ 2 := by
      refine div_le_self (sq_nonneg _) ?_
      linarith [pow_nonneg (sq_nonneg (wFun c)) 2, show (wFun c) ^ 4 = ((wFun c) ^ 2) ^ 2 by ring]
    calc 15 / vFun t * ((wFun c) ^ 2 / (1 + 5 * (wFun c) ^ 4))
        ≤ 15 / vFun t * ((24 / 25) * vFun t) ^ 2 := by
          exact mul_le_mul_of_nonneg_left (le_trans hfrac hw2) (by positivity)
      _ = (864 / 625 * 10) * vFun t := by field_simp [hv.ne']; ring
      _ ≤ (864 / 625 * 10) * (1 / 2) := by nlinarith
      _ ≤ 7 := by norm_num
  · push Not at hv_half
    have h1 : 15 / vFun t ≤ 30 := by
      rw [div_le_iff₀ hv]
      linarith
    have h2 : 30 * (wFun c) ^ 2 ≤ 7 * (1 + 5 * (wFun c) ^ 4) := by
      have hsq : 0 ≤ (35 * (wFun c) ^ 2 - 15) ^ 2 := sq_nonneg _
      nlinarith
    have h3 : (wFun c) ^ 2 / (1 + 5 * (wFun c) ^ 4) ≤ 7 / 30 := by
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 30)]
      linarith
    calc 15 / vFun t * ((wFun c) ^ 2 / (1 + 5 * (wFun c) ^ 4))
        ≤ 30 * (7 / 30) := mul_le_mul h1 h3 (by positivity) (by norm_num)
      _ = 7 := by norm_num

lemma srcFun_zero (t : I) : srcFun t 0 = 0 := by
  dsimp only [srcFun]
  have hb : 0 ≤ if vFun t = 1 then (3 : ℝ) else min 3 ((12 / 25) * vFun t / (1 - vFun t)) := by
    split_ifs with h
    · norm_num
    · refine le_min (by norm_num) (div_nonneg (by linarith [vFun_nonneg t]) ?_)
      linarith [vFun_le_one t]
  have hc : max (-(if vFun t = 1 then (3 : ℝ) else min 3 ((12 / 25) * vFun t / (1 - vFun t))))
      (min (if vFun t = 1 then (3 : ℝ) else min 3 ((12 / 25) * vFun t / (1 - vFun t)))
        (vFun t * 0)) = 0 := by
    rw [mul_zero, min_eq_right hb, max_eq_right (by linarith)]
  rw [hc, wFun_zero]
  simp

lemma srcFun_lipschitz (t : I) (s₁ s₂ : ℝ) :
    |srcFun t s₁ - srcFun t s₂| ≤ 7 * |s₁ - s₂| := by
  by_cases hv0 : vFun t = 0
  · simp [srcFun, hv0]
  · have hv : 0 < vFun t := lt_of_le_of_ne (vFun_nonneg t) (Ne.symm hv0)
    let b : ℝ := if vFun t = 1 then 3 else min 3 ((12 / 25) * vFun t / (1 - vFun t))
    have hb_pos : 0 < b := by
      dsimp only [b]
      split_ifs with h
      · norm_num
      · refine lt_min (by norm_num) (div_pos (by linarith) ?_)
        have hlt : vFun t < 1 := lt_of_le_of_ne (vFun_le_one t) h
        linarith
    let a : ℝ := b / vFun t
    have ha_pos : 0 < a := div_pos hb_pos hv
    have hmid_lip : ∀ x y : ℝ, x ∈ Set.Icc (-a) a → y ∈ Set.Icc (-a) a →
        |srcFun t x - srcFun t y| ≤ 7 * |x - y| := by
      let g : ℝ → ℝ := fun s => 5 / (vFun t) ^ 2 * (wFun (vFun t * s)) ^ 3
      have hsrc_eq : ∀ s ∈ Set.Icc (-a) a, srcFun t s = g s := by
        intro s hs
        have hzs : |vFun t * s| ≤ b := by
          rw [abs_mul, abs_of_pos hv]
          have hs' : |s| ≤ a := abs_le.mpr hs
          calc vFun t * |s| ≤ vFun t * a := mul_le_mul_of_nonneg_left hs' hv.le
            _ = b := mul_div_cancel₀ b hv0
        have hc : max (-b) (min b (vFun t * s)) = vFun t * s := by
          rw [min_eq_right (abs_le.mp hzs).2, max_eq_right (abs_le.mp hzs).1]
        dsimp only [srcFun, g]
        change (if vFun t = 0 then 0 else 5 / (vFun t) ^ 2 *
          ((wFun (max (-b) (min b (vFun t * s)))) ^ 3 +
            3 * (wFun (max (-b) (min b (vFun t * s)))) ^ 2 /
              (1 + 5 * (wFun (max (-b) (min b (vFun t * s)))) ^ 4) *
              (vFun t * s - max (-b) (min b (vFun t * s))))) = _
        simp only [hv0, ↓reduceIte, hc, sub_self, mul_zero, add_zero]
      have hderiv : ∀ s ∈ Set.Icc (-a) a,
          HasDerivAt g (15 / vFun t * ((wFun (vFun t * s)) ^ 2 / (1 + 5 * (wFun (vFun t * s)) ^ 4))) s := by
        intro s _
        have h1 : HasDerivAt (fun x => vFun t * x) (vFun t) s := by
          simpa using (hasDerivAt_id s).const_mul (vFun t)
        have h2 : HasDerivAt (fun x => wFun (vFun t * x))
            ((1 / (1 + 5 * (wFun (vFun t * s)) ^ 4)) * vFun t) s :=
          (hasDerivAt_wFun (vFun t * s)).comp s h1
        have h3 : HasDerivAt (fun x => (wFun (vFun t * x)) ^ 3)
            (3 * (wFun (vFun t * s)) ^ 2 * ((1 / (1 + 5 * (wFun (vFun t * s)) ^ 4)) * vFun t)) s := by
          have hp := HasDerivAt.comp s (hasDerivAt_pow 3 (wFun (vFun t * s))) h2
          simpa only [Function.comp_def, Nat.cast_ofNat, Nat.add_one_sub_one] using hp
        have h4 := h3.const_mul (5 / (vFun t) ^ 2)
        convert h4 using 1
        field_simp [hv0]
        ring
      have hlip_g : LipschitzOnWith (7 : NNReal) g (Set.Icc (-a) a) := by
        refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc (-a) a)
          (fun s hs => (hderiv s hs).hasDerivWithinAt) (fun s hs => ?_)
        have hzs : |vFun t * s| ≤ b := by
          rw [abs_mul, abs_of_pos hv]
          have hs' : |s| ≤ a := abs_le.mpr hs
          calc vFun t * |s| ≤ vFun t * a := mul_le_mul_of_nonneg_left hs' hv.le
            _ = b := mul_div_cancel₀ b hv0
        have hsb := slope_bound t hv (vFun t * s) hzs
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hsb.1]
        exact hsb.2
      intro x y hx hy
      rw [hsrc_eq x hx, hsrc_eq y hy]
      have hdist := hlip_g.dist_le_mul x hx y hy
      simpa [Real.dist_eq] using hdist
    have hhi_lip : ∀ x y : ℝ, a ≤ x → a ≤ y → |srcFun t x - srcFun t y| ≤ 7 * |x - y| := by
      intro x y hx hy
      have heq : ∀ s, a ≤ s → srcFun t s =
          5 / (vFun t) ^ 2 * ((wFun b) ^ 3 + 3 * (wFun b) ^ 2 / (1 + 5 * (wFun b) ^ 4) * (vFun t * s - b)) := by
        intro s hs
        have hzs : b ≤ vFun t * s := by
          calc b = vFun t * a := (mul_div_cancel₀ b hv0).symm
            _ ≤ vFun t * s := mul_le_mul_of_nonneg_left hs hv.le
        have hc : max (-b) (min b (vFun t * s)) = b := by
          rw [min_eq_left hzs, max_eq_right (by linarith)]
        dsimp only [srcFun]
        change (if vFun t = 0 then 0 else 5 / (vFun t) ^ 2 *
          ((wFun (max (-b) (min b (vFun t * s)))) ^ 3 +
            3 * (wFun (max (-b) (min b (vFun t * s)))) ^ 2 /
              (1 + 5 * (wFun (max (-b) (min b (vFun t * s)))) ^ 4) *
              (vFun t * s - max (-b) (min b (vFun t * s))))) = _
        simp only [hv0, ↓reduceIte, hc]
      rw [heq x hx, heq y hy]
      have hsub : 5 / (vFun t) ^ 2 * ((wFun b) ^ 3 + 3 * (wFun b) ^ 2 / (1 + 5 * (wFun b) ^ 4) * (vFun t * x - b)) -
          5 / (vFun t) ^ 2 * ((wFun b) ^ 3 + 3 * (wFun b) ^ 2 / (1 + 5 * (wFun b) ^ 4) * (vFun t * y - b)) =
          (15 / vFun t * ((wFun b) ^ 2 / (1 + 5 * (wFun b) ^ 4))) * (x - y) := by
        field_simp [hv0]; ring
      rw [hsub, abs_mul]
      have hsb := slope_bound t hv b (by rw [abs_of_pos hb_pos])
      rw [abs_of_nonneg hsb.1]
      exact mul_le_mul_of_nonneg_right hsb.2 (abs_nonneg _)
    have hlo_lip : ∀ x y : ℝ, x ≤ -a → y ≤ -a → |srcFun t x - srcFun t y| ≤ 7 * |x - y| := by
      intro x y hx hy
      have heq : ∀ s, s ≤ -a → srcFun t s =
          5 / (vFun t) ^ 2 * ((wFun (-b)) ^ 3 + 3 * (wFun (-b)) ^ 2 / (1 + 5 * (wFun (-b)) ^ 4) * (vFun t * s - (-b))) := by
        intro s hs
        have hzs : vFun t * s ≤ -b := by
          calc vFun t * s ≤ vFun t * (-a) := mul_le_mul_of_nonneg_left hs hv.le
            _ = -b := by rw [mul_neg, mul_div_cancel₀ b hv0]
        have hc : max (-b) (min b (vFun t * s)) = -b := by
          rw [min_eq_right (by linarith), max_eq_left hzs]
        dsimp only [srcFun]
        change (if vFun t = 0 then 0 else 5 / (vFun t) ^ 2 *
          ((wFun (max (-b) (min b (vFun t * s)))) ^ 3 +
            3 * (wFun (max (-b) (min b (vFun t * s)))) ^ 2 /
              (1 + 5 * (wFun (max (-b) (min b (vFun t * s)))) ^ 4) *
              (vFun t * s - max (-b) (min b (vFun t * s))))) = _
        simp only [hv0, ↓reduceIte, hc]
      rw [heq x hx, heq y hy]
      have hsub : 5 / (vFun t) ^ 2 * ((wFun (-b)) ^ 3 + 3 * (wFun (-b)) ^ 2 / (1 + 5 * (wFun (-b)) ^ 4) * (vFun t * x - -b)) -
          5 / (vFun t) ^ 2 * ((wFun (-b)) ^ 3 + 3 * (wFun (-b)) ^ 2 / (1 + 5 * (wFun (-b)) ^ 4) * (vFun t * y - -b)) =
          (15 / vFun t * ((wFun (-b)) ^ 2 / (1 + 5 * (wFun (-b)) ^ 4))) * (x - y) := by
        field_simp [hv0]; ring
      rw [hsub, abs_mul]
      have hsb := slope_bound t hv (-b) (by rw [abs_neg, abs_of_pos hb_pos])
      rw [abs_of_nonneg hsb.1]
      exact mul_le_mul_of_nonneg_right hsb.2 (abs_nonneg _)
    have hpasta : ∀ x y : ℝ, x ≤ y → |srcFun t x - srcFun t y| ≤ 7 * (y - x) := by
      intro x y hxy
      rcases le_or_gt x (-a) with hx1 | hx1
      · rcases le_or_gt y (-a) with hy1 | hy1
        · simpa [abs_of_nonpos (sub_nonpos.mpr hxy)] using hlo_lip x y hx1 hy1
        · rcases le_or_gt y a with hy2 | hy2
          · have h1 := hlo_lip x (-a) hx1 le_rfl
            have h2 := hmid_lip (-a) y ⟨le_rfl, by linarith⟩ ⟨hy1.le, hy2⟩
            rw [abs_of_nonpos (by linarith : x - -a ≤ 0)] at h1
            rw [abs_of_nonpos (by linarith : -a - y ≤ 0)] at h2
            calc |srcFun t x - srcFun t y|
                = |(srcFun t x - srcFun t (-a)) + (srcFun t (-a) - srcFun t y)| := by ring_nf
              _ ≤ |srcFun t x - srcFun t (-a)| + |srcFun t (-a) - srcFun t y| := abs_add_le _ _
              _ ≤ 7 * (y - x) := by linarith
          · have h1 := hlo_lip x (-a) hx1 le_rfl
            have h2 := hmid_lip (-a) a ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
            have h3 := hhi_lip a y le_rfl hy2.le
            rw [abs_of_nonpos (by linarith : x - -a ≤ 0)] at h1
            rw [abs_of_nonpos (by linarith : -a - a ≤ 0)] at h2
            rw [abs_of_nonpos (by linarith : a - y ≤ 0)] at h3
            calc |srcFun t x - srcFun t y|
                = |(srcFun t x - srcFun t (-a)) + (srcFun t (-a) - srcFun t a) + (srcFun t a - srcFun t y)| := by ring_nf
              _ ≤ |(srcFun t x - srcFun t (-a)) + (srcFun t (-a) - srcFun t a)| + |srcFun t a - srcFun t y| := abs_add_le _ _
              _ ≤ |srcFun t x - srcFun t (-a)| + |srcFun t (-a) - srcFun t a| + |srcFun t a - srcFun t y| := by
                  linarith [abs_add_le (srcFun t x - srcFun t (-a)) (srcFun t (-a) - srcFun t a)]
              _ ≤ 7 * (y - x) := by linarith
      · rcases le_or_gt x a with hx2 | hx2
        · rcases le_or_gt y a with hy2 | hy2
          · simpa [abs_of_nonpos (sub_nonpos.mpr hxy)] using hmid_lip x y ⟨hx1.le, hx2⟩ ⟨by linarith, hy2⟩
          · have h1 := hmid_lip x a ⟨hx1.le, hx2⟩ ⟨by linarith, le_rfl⟩
            have h2 := hhi_lip a y le_rfl hy2.le
            rw [abs_of_nonpos (by linarith : x - a ≤ 0)] at h1
            rw [abs_of_nonpos (by linarith : a - y ≤ 0)] at h2
            calc |srcFun t x - srcFun t y|
                = |(srcFun t x - srcFun t a) + (srcFun t a - srcFun t y)| := by ring_nf
              _ ≤ |srcFun t x - srcFun t a| + |srcFun t a - srcFun t y| := abs_add_le _ _
              _ ≤ 7 * (y - x) := by linarith
        · simpa [abs_of_nonpos (sub_nonpos.mpr hxy)] using hhi_lip x y hx2.le (by linarith)
    rcases le_or_gt s₁ s₂ with hle | hlt
    · simpa [abs_of_nonpos (sub_nonpos.mpr hle)] using hpasta s₁ s₂ hle
    · rw [abs_sub_comm (srcFun t s₁), abs_sub_comm s₁]
      simpa [abs_of_nonpos (sub_nonpos.mpr hlt.le)] using hpasta s₂ s₁ hlt.le

lemma measurable_nsFun (W : Field) : Measurable (nsFun W) := by
  have hv : Measurable vFun := by unfold vFun; fun_prop
  have hW : Measurable (fun t : I => W t) := W.continuous.measurable
  have hz : Measurable (fun t : I => vFun t * W t) := hv.mul hW
  have hb : Measurable (fun t : I => if vFun t = 1 then (3 : ℝ) else min 3 ((12 / 25) * vFun t / (1 - vFun t))) := by
    refine Measurable.ite (measurableSet_eq_fun hv measurable_const) measurable_const ?_
    exact measurable_const.min ((measurable_const.mul hv).div (measurable_const.sub hv))
  have hc : Measurable (fun t : I =>
      max (-(if vFun t = 1 then (3 : ℝ) else min 3 ((12 / 25) * vFun t / (1 - vFun t))))
        (min (if vFun t = 1 then (3 : ℝ) else min 3 ((12 / 25) * vFun t / (1 - vFun t)))
          (vFun t * W t))) :=
    hb.neg.max (hb.min hz)
  have hy : Measurable (fun t : I =>
      wFun (max (-(if vFun t = 1 then (3 : ℝ) else min 3 ((12 / 25) * vFun t / (1 - vFun t))))
        (min (if vFun t = 1 then (3 : ℝ) else min 3 ((12 / 25) * vFun t / (1 - vFun t)))
          (vFun t * W t)))) :=
    continuous_wFun.measurable.comp hc
  unfold nsFun srcFun
  refine Measurable.ite (measurableSet_eq_fun hv measurable_const) measurable_const ?_
  exact (measurable_const.div (hv.pow_const 2)).mul
    ((hy.pow_const 3).add (((measurable_const.mul (hy.pow_const 2)).div
      (measurable_const.add (measurable_const.mul (hy.pow_const 4)))).mul (hz.sub hc)))

lemma srcFun_physical_band (t : I) (u : ℝ)
    (hz : |vFun t * (u + (vFun t) ^ 4 * u ^ 5)| ≤ 3)
    (hband : |(1 - vFun t) * (u + (vFun t) ^ 4 * u ^ 5)| ≤ 12 / 25) :
    srcFun t (u + (vFun t) ^ 4 * u ^ 5) = 5 * vFun t * u ^ 3 := by
  have hv := vFun_nonneg t
  have hv1 := vFun_le_one t
  dsimp only [srcFun]
  let z := vFun t * (u + (vFun t) ^ 4 * u ^ 5)
  let b := if vFun t = 1 then (3 : ℝ) else min 3 ((12 / 25) * vFun t / (1 - vFun t))
  have hzband : |z| ≤ b := by
    dsimp only [b]
    split_ifs with h
    · exact hz
    · refine le_min hz ((le_div_iff₀ (sub_pos.mpr (lt_of_le_of_ne hv1 h))).2 ?_)
      have heq : |z| * (1 - vFun t) = vFun t * |(1 - vFun t) * (u + (vFun t) ^ 4 * u ^ 5)| := by
        dsimp only [z]
        rw [abs_mul, abs_mul, abs_of_nonneg hv, abs_of_nonneg (sub_nonneg.mpr hv1)]
        ring
      rw [heq, mul_comm (12 / 25 : ℝ) (vFun t)]
      exact mul_le_mul_of_nonneg_left hband hv
  have hc : max (-b) (min b z) = z := by
    rw [min_eq_right (abs_le.mp hzband).2, max_eq_right (abs_le.mp hzband).1]
  have hfy : fPoly (vFun t * u) = z := by dsimp only [fPoly, z]; ring
  have hw : wFun (max (-b) (min b z)) = vFun t * u := by
    rw [hc, ← hfy, wFun_fPoly]
  change (if vFun t = 0 then 0 else 5 / (vFun t) ^ 2 *
    ((wFun (max (-b) (min b z))) ^ 3 +
      3 * (wFun (max (-b) (min b z))) ^ 2 / (1 + 5 * (wFun (max (-b) (min b z))) ^ 4) *
        (z - max (-b) (min b z)))) = 5 * vFun t * u ^ 3
  rw [hw, hc, sub_self, mul_zero, add_zero]
  split_ifs with h
  · simp [h]
  · field_simp [h]

lemma srcFun_const_eighth_bound (t : I) :
    0 ≤ srcFun t (1 / 8) ∧ srcFun t (1 / 8) ≤ 5 / 512 := by
  have hv := vFun_nonneg t
  have hv1 := vFun_le_one t
  by_cases hv0 : vFun t = 0
  · dsimp only [srcFun]; simp only [hv0, ↓reduceIte]; norm_num
  · have hv_pos : 0 < vFun t := lt_of_le_of_ne hv (Ne.symm hv0)
    let z : ℝ := vFun t * (1 / 8)
    let b : ℝ := if vFun t = 1 then 3 else min 3 ((12 / 25) * vFun t / (1 - vFun t))
    have hz_nn : 0 ≤ z := by dsimp only [z]; positivity
    have hzb : z ≤ b := by
      dsimp only [b, z]
      split_ifs with h
      · linarith
      · refine le_min (by linarith) ?_
        have h1mv : 0 < 1 - vFun t := sub_pos.mpr (lt_of_le_of_ne hv1 h)
        rw [le_div_iff₀ h1mv]
        nlinarith
    have hc : max (-b) (min b z) = z := by
      rw [min_eq_right hzb, max_eq_right (by linarith)]
    have hval : srcFun t (1 / 8) = 5 / (vFun t) ^ 2 * (wFun z) ^ 3 := by
      dsimp only [srcFun]
      change (if vFun t = 0 then 0 else 5 / (vFun t) ^ 2 *
        ((wFun (max (-b) (min b z))) ^ 3 +
          3 * (wFun (max (-b) (min b z))) ^ 2 / (1 + 5 * (wFun (max (-b) (min b z))) ^ 4) *
            (z - max (-b) (min b z)))) = _
      simp only [hv0, ↓reduceIte, hc, sub_self, mul_zero, add_zero]
    rw [hval]
    have hw_nn : 0 ≤ wFun z := by
      rw [← wFun_zero]
      exact strictMono_wFun.monotone hz_nn
    have hw_le : wFun z ≤ z := by
      have h := abs_wFun_le z
      rw [abs_of_nonneg hw_nn, abs_of_nonneg hz_nn] at h
      exact h
    refine ⟨by positivity, ?_⟩
    have hw3 : (wFun z) ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ hw_nn hw_le 3
    calc 5 / (vFun t) ^ 2 * (wFun z) ^ 3
        ≤ 5 / (vFun t) ^ 2 * z ^ 3 := mul_le_mul_of_nonneg_left hw3 (by positivity)
      _ = 5 / 512 * vFun t := by dsimp only [z]; field_simp [hv0]; ring
      _ ≤ 5 / 512 := by nlinarith

/-! ### Part 3: Chebyshev-T Wiener Algebra AT = lp (fun _ : ℕ => ℝ) 1 -/

def eAT (n : ℕ) : AT := lp.single 1 n (1 : ℝ)

lemma norm_eAT (n : ℕ) : ‖eAT n‖ = 1 := by
  dsimp only [eAT]
  rw [lp.norm_single (by norm_num : (0 : ENNReal) < 1)]
  simp

lemma at_hasSum_norm (a : AT) : HasSum (fun n => |a n|) ‖a‖ := by
  have hs := lp.hasSum_norm (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal) a
  simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using hs

lemma at_summable_abs (a : AT) : Summable (fun n => |a n|) :=
  (at_hasSum_norm a).summable

lemma at_tsum_abs (a : AT) : (∑' n, |a n|) = ‖a‖ :=
  (at_hasSum_norm a).tsum_eq

def liftAT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℕ → E) (C : ℝ) (_hC : 0 ≤ C) (hf : ∀ n, ‖f n‖ ≤ C) : AT →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun a => ∑' n, a n • f n
      map_add' := fun a b => by
        have hsum : ∀ x : AT, Summable (fun n => x n • f n) := fun x => by
          refine Summable.of_norm_bounded (g := fun n => C * |x n|) ((at_summable_abs x).mul_left C) ?_
          intro n
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hf n) (abs_nonneg _)
        have h1 : (fun n => (a + b) n • f n) = fun n => a n • f n + b n • f n := by
          funext n; simp [add_smul]
        rw [h1, (hsum a).tsum_add (hsum b)]
      map_smul' := fun r a => by
        have hsum : Summable (fun n => a n • f n) := by
          refine Summable.of_norm_bounded (g := fun n => C * |a n|) ((at_summable_abs a).mul_left C) ?_
          intro n
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hf n) (abs_nonneg _)
        have h1 : (fun n => (r • a) n • f n) = fun n => r • (a n • f n) := by
          funext n; simp [smul_smul]
        rw [h1]
        exact (hsum.hasSum.const_smul r).tsum_eq }
    C
    (fun a => by
      have hbd : ∀ n, ‖a n • f n‖ ≤ C * |a n| := fun n => by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hf n) (abs_nonneg _)
      have hg : Summable (fun n => C * |a n|) := (at_summable_abs a).mul_left C
      calc ‖∑' n, a n • f n‖
          ≤ ∑' n, ‖a n • f n‖ := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hg)
        _ ≤ ∑' n, C * |a n| := (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hg).tsum_le_tsum hbd hg
        _ = C * ∑' n, |a n| := tsum_mul_left
        _ = C * ‖a‖ := by rw [at_tsum_abs])

lemma liftAT_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℕ → E) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ n, ‖f n‖ ≤ C) (a : AT) :
    liftAT f C hC hf a = ∑' n, a n • f n := rfl

lemma liftAT_eAT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℕ → E) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ n, ‖f n‖ ≤ C) (m : ℕ) :
    liftAT f C hC hf (eAT m) = f m := by
  rw [liftAT_apply, tsum_eq_single m]
  · simp [eAT]
  · intro n hn
    have h0 : (eAT m) n = 0 := by
      dsimp only [eAT]
      exact lp.single_apply_ne (E := fun _ : ℕ => ℝ) 1 m (1 : ℝ) hn
    rw [h0, zero_smul]

lemma norm_liftAT_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℕ → E) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ n, ‖f n‖ ≤ C) (a : AT) :
    ‖liftAT f C hC hf a‖ ≤ C * ‖a‖ := by
  have hop : ‖liftAT f C hC hf‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC _
  exact le_trans ((liftAT f C hC hf).le_opNorm a) (mul_le_mul_of_nonneg_right hop (norm_nonneg a))

def TCont (n : ℕ) : Field := ⟨TFun n, continuous_TFun n⟩

lemma norm_TCont_le_one (n : ℕ) : ‖TCont n‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ (by norm_num : (0 : ℝ) ≤ 1)]
  intro t
  simpa [TCont, Real.norm_eq_abs] using abs_T_le_one n t

def evalPtCLM (t : I) : Field →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun W => W t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun W => by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm W t)

def evalCLM : AT →L[ℝ] Field :=
  liftAT TCont 1 (by norm_num) norm_TCont_le_one

lemma norm_evalCLM_le (a : AT) : ‖evalCLM a‖ ≤ ‖a‖ := by
  have h := norm_liftAT_le TCont 1 (by norm_num) norm_TCont_le_one a
  rw [one_mul] at h
  exact h

lemma evalCLM_eAT (n : ℕ) : evalCLM (eAT n) = TCont n :=
  liftAT_eAT TCont 1 (by norm_num) norm_TCont_le_one n

lemma evalCLM_apply (a : AT) (t : I) : evalCLM a t = ∑' n, a n * TFun n t := by
  have hsum : Summable (fun n => a n • TCont n) := by
    refine Summable.of_norm_bounded (g := fun n => |a n|) (at_summable_abs a) fun n => ?_
    rw [norm_smul, Real.norm_eq_abs]
    calc |a n| * ‖TCont n‖ ≤ |a n| * 1 := mul_le_mul_of_nonneg_left (norm_TCont_le_one n) (abs_nonneg _)
      _ = |a n| := mul_one _
  have hev : evalPtCLM t (evalCLM a) = ∑' n, evalPtCLM t (a n • TCont n) := by
    rw [evalCLM, liftAT_apply]
    exact (evalPtCLM t).map_tsum hsum
  simpa [evalPtCLM, TCont] using hev

def mulT (a b : AT) : AT :=
  ∑' p : ℕ × ℕ, (a p.1 * b p.2 / 2) • (eAT (p.1 + p.2) + eAT (natDist p.1 p.2))

lemma mulT_norm_summable (a b : AT) :
    Summable (fun p : ℕ × ℕ =>
      ‖(a p.1 * b p.2 / 2) • (eAT (p.1 + p.2) + eAT (natDist p.1 p.2))‖) := by
  have hprod : Summable (fun p : ℕ × ℕ => |a p.1| * |b p.2|) :=
    (at_summable_abs a).mul_of_nonneg (at_summable_abs b) (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hprod
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have htri : ‖eAT (p.1 + p.2) + eAT (natDist p.1 p.2)‖ ≤ 2 := by
    calc ‖eAT (p.1 + p.2) + eAT (natDist p.1 p.2)‖
        ≤ ‖eAT (p.1 + p.2)‖ + ‖eAT (natDist p.1 p.2)‖ := norm_add_le _ _
      _ = 1 + 1 := by rw [norm_eAT, norm_eAT]
      _ = 2 := by norm_num
  calc |a p.1| * |b p.2| / 2 * ‖eAT (p.1 + p.2) + eAT (natDist p.1 p.2)‖
      ≤ |a p.1| * |b p.2| / 2 * 2 := mul_le_mul_of_nonneg_left htri (by positivity)
    _ = |a p.1| * |b p.2| := by ring

lemma mulT_summable (a b : AT) :
    Summable (fun p : ℕ × ℕ => (a p.1 * b p.2 / 2) • (eAT (p.1 + p.2) + eAT (natDist p.1 p.2))) :=
  (mulT_norm_summable a b).of_norm

lemma norm_mulT_le (a b : AT) : ‖mulT a b‖ ≤ ‖a‖ * ‖b‖ := by
  have hprod : Summable (fun p : ℕ × ℕ => |a p.1| * |b p.2|) :=
    (at_summable_abs a).mul_of_nonneg (at_summable_abs b) (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  have hbd : ∀ p : ℕ × ℕ,
      ‖(a p.1 * b p.2 / 2) • (eAT (p.1 + p.2) + eAT (natDist p.1 p.2))‖ ≤ |a p.1| * |b p.2| := by
    intro p
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have htri : ‖eAT (p.1 + p.2) + eAT (natDist p.1 p.2)‖ ≤ 2 := by
      calc ‖eAT (p.1 + p.2) + eAT (natDist p.1 p.2)‖
          ≤ ‖eAT (p.1 + p.2)‖ + ‖eAT (natDist p.1 p.2)‖ := norm_add_le _ _
        _ = 2 := by rw [norm_eAT, norm_eAT]; norm_num
    nlinarith [mul_nonneg (abs_nonneg (a p.1)) (abs_nonneg (b p.2))]
  calc ‖mulT a b‖
      ≤ ∑' p : ℕ × ℕ, ‖(a p.1 * b p.2 / 2) • (eAT (p.1 + p.2) + eAT (natDist p.1 p.2))‖ :=
        norm_tsum_le_tsum_norm (mulT_norm_summable a b)
    _ ≤ ∑' p : ℕ × ℕ, |a p.1| * |b p.2| :=
        (mulT_norm_summable a b).tsum_le_tsum hbd hprod
    _ = (∑' m, |a m|) * (∑' n, |b n|) := (tsum_mul_tsum_of_summable_norm (at_summable_abs a).norm (at_summable_abs b).norm).symm
    _ = ‖a‖ * ‖b‖ := by rw [at_tsum_abs, at_tsum_abs]

lemma mulT_sub_left (a₁ a₂ b : AT) : mulT (a₁ - a₂) b = mulT a₁ b - mulT a₂ b := by
  dsimp only [mulT]
  have hfun : (fun p : ℕ × ℕ => ((a₁ - a₂) p.1 * b p.2 / 2) • (eAT (p.1 + p.2) + eAT (natDist p.1 p.2))) =
      fun p => (a₁ p.1 * b p.2 / 2) • (eAT (p.1 + p.2) + eAT (natDist p.1 p.2)) -
        (a₂ p.1 * b p.2 / 2) • (eAT (p.1 + p.2) + eAT (natDist p.1 p.2)) := by
    funext p
    rw [lp.coeFn_sub, Pi.sub_apply, sub_mul, sub_div, sub_smul]
  rw [hfun, (mulT_summable a₁ b).tsum_sub (mulT_summable a₂ b)]

lemma mulT_sub_right (a b₁ b₂ : AT) : mulT a (b₁ - b₂) = mulT a b₁ - mulT a b₂ := by
  dsimp only [mulT]
  have hfun : (fun p : ℕ × ℕ => (a p.1 * (b₁ - b₂) p.2 / 2) • (eAT (p.1 + p.2) + eAT (natDist p.1 p.2))) =
      fun p => (a p.1 * b₁ p.2 / 2) • (eAT (p.1 + p.2) + eAT (natDist p.1 p.2)) -
        (a p.1 * b₂ p.2 / 2) • (eAT (p.1 + p.2) + eAT (natDist p.1 p.2)) := by
    funext p
    rw [lp.coeFn_sub, Pi.sub_apply, mul_sub, sub_div, sub_smul]
  rw [hfun, (mulT_summable a b₁).tsum_sub (mulT_summable a b₂)]

lemma evalCLM_mulT (a b : AT) (t : I) :
    evalCLM (mulT a b) t = evalCLM a t * evalCLM b t := by
  let L : AT →L[ℝ] ℝ := (evalPtCLM t).comp evalCLM
  have hL : L (mulT a b) = ∑' p : ℕ × ℕ,
      L ((a p.1 * b p.2 / 2) • (eAT (p.1 + p.2) + eAT (natDist p.1 p.2))) :=
    L.map_tsum (mulT_summable a b)
  change L (mulT a b) = evalCLM a t * evalCLM b t
  rw [hL]
  have hterm : ∀ p : ℕ × ℕ,
      L ((a p.1 * b p.2 / 2) • (eAT (p.1 + p.2) + eAT (natDist p.1 p.2))) =
        (a p.1 * TFun p.1 t) * (b p.2 * TFun p.2 t) := by
    intro p
    have hL1 : L ((a p.1 * b p.2 / 2) • (eAT (p.1 + p.2) + eAT (natDist p.1 p.2))) =
        (a p.1 * b p.2 / 2) * (TFun (p.1 + p.2) t + TFun (natDist p.1 p.2) t) := by
      simp only [L, ContinuousLinearMap.comp_apply, map_smul, map_add, evalCLM_eAT,
        evalPtCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        smul_eq_mul, TCont, ContinuousMap.coe_mk]
    rw [hL1]
    have hT := T_mul_T_eval p.1 p.2 t
    have hT2 : TFun (p.1 + p.2) t + TFun (natDist p.1 p.2) t = 2 * (TFun p.1 t * TFun p.2 t) := by
      linarith
    rw [hT2]
    ring
  simp_rw [hterm]
  have ha : Summable (fun m => ‖a m * TFun m t‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (at_summable_abs a)
    rw [Real.norm_eq_abs, abs_mul]
    calc |a m| * |TFun m t| ≤ |a m| * 1 := mul_le_mul_of_nonneg_left (abs_T_le_one m t) (abs_nonneg _)
      _ = |a m| := mul_one _
  have hb : Summable (fun n => ‖b n * TFun n t‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (at_summable_abs b)
    rw [Real.norm_eq_abs, abs_mul]
    calc |b n| * |TFun n t| ≤ |b n| * 1 := mul_le_mul_of_nonneg_left (abs_T_le_one n t) (abs_nonneg _)
      _ = |b n| := mul_one _
  rw [← tsum_mul_tsum_of_summable_norm ha hb, evalCLM_apply, evalCLM_apply]

def powT (a : AT) : ℕ → AT
  | 0 => eAT 0
  | n + 1 => mulT a (powT a n)

lemma norm_powT_le (a : AT) (n : ℕ) : ‖powT a n‖ ≤ ‖a‖ ^ n := by
  induction n with
  | zero => simp [powT, norm_eAT]
  | succ n ih =>
    calc ‖powT a (n + 1)‖ = ‖mulT a (powT a n)‖ := rfl
      _ ≤ ‖a‖ * ‖powT a n‖ := norm_mulT_le a (powT a n)
      _ ≤ ‖a‖ * ‖a‖ ^ n := mul_le_mul_of_nonneg_left ih (norm_nonneg a)
      _ = ‖a‖ ^ (n + 1) := by rw [pow_succ']

lemma evalCLM_powT (a : AT) (n : ℕ) (t : I) :
    evalCLM (powT a n) t = (evalCLM a t) ^ n := by
  induction n with
  | zero =>
    simp [powT, evalCLM_eAT, TCont, TFun]
  | succ n ih =>
    rw [powT, evalCLM_mulT, ih, pow_succ']

lemma norm_powT_sub_le (a b : AT) (R : ℝ) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (n : ℕ) :
    ‖powT a n - powT b n‖ ≤ (n : ℝ) * R ^ (n - 1) * ‖a - b‖ := by
  have hR : 0 ≤ R := le_trans (norm_nonneg a) ha
  induction n with
  | zero => simp [powT]
  | succ n ih =>
    have hsplit : powT a (n + 1) - powT b (n + 1) =
        mulT (a - b) (powT a n) + mulT b (powT a n - powT b n) := by
      rw [powT, powT, mulT_sub_left, mulT_sub_right]
      abel
    rw [hsplit]
    have h1 : ‖mulT (a - b) (powT a n)‖ ≤ R ^ n * ‖a - b‖ := by
      calc ‖mulT (a - b) (powT a n)‖
          ≤ ‖a - b‖ * ‖powT a n‖ := norm_mulT_le _ _
        _ ≤ ‖a - b‖ * ‖a‖ ^ n := mul_le_mul_of_nonneg_left (norm_powT_le a n) (norm_nonneg _)
        _ ≤ ‖a - b‖ * R ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a) ha n) (norm_nonneg _)
        _ = R ^ n * ‖a - b‖ := mul_comm _ _
    cases n with
    | zero =>
      simp only [tsub_self, pow_zero, one_mul, powT, sub_self] at h1 ⊢
      have hm0 : mulT b 0 = 0 := by
        have := mulT_sub_right b 0 0
        simpa using this
      rw [hm0, add_zero]
      simpa using h1
    | succ m =>
      have h2 : ‖mulT b (powT a (m + 1) - powT b (m + 1))‖ ≤ ((m + 1 : ℕ) : ℝ) * R ^ (m + 1) * ‖a - b‖ := by
        calc ‖mulT b (powT a (m + 1) - powT b (m + 1))‖
            ≤ ‖b‖ * ‖powT a (m + 1) - powT b (m + 1)‖ := norm_mulT_le _ _
          _ ≤ R * (((m + 1 : ℕ) : ℝ) * R ^ m * ‖a - b‖) :=
              mul_le_mul hb (by simpa using ih) (norm_nonneg _) hR
          _ = ((m + 1 : ℕ) : ℝ) * R ^ (m + 1) * ‖a - b‖ := by rw [pow_succ']; ring
      calc ‖mulT (a - b) (powT a (m + 1)) + mulT b (powT a (m + 1) - powT b (m + 1))‖
          ≤ ‖mulT (a - b) (powT a (m + 1))‖ + ‖mulT b (powT a (m + 1) - powT b (m + 1))‖ := norm_add_le _ _
        _ ≤ R ^ (m + 1) * ‖a - b‖ + ((m + 1 : ℕ) : ℝ) * R ^ (m + 1) * ‖a - b‖ := by linarith
        _ = ((m + 1 + 1 : ℕ) : ℝ) * R ^ (m + 1) * ‖a - b‖ := by push_cast; ring

def vAT : AT := (1 / 2 : ℝ) • eAT 0 + (1 / 2 : ℝ) • eAT 1

lemma norm_vAT_le : ‖vAT‖ ≤ 1 := by
  dsimp only [vAT]
  calc ‖(1 / 2 : ℝ) • eAT 0 + (1 / 2 : ℝ) • eAT 1‖
      ≤ ‖(1 / 2 : ℝ) • eAT 0‖ + ‖(1 / 2 : ℝ) • eAT 1‖ := norm_add_le _ _
    _ = 1 / 2 * 1 + 1 / 2 * 1 := by
        rw [norm_smul, norm_smul, norm_eAT, norm_eAT, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    _ = 1 := by norm_num

lemma evalCLM_vAT (t : I) : evalCLM vAT t = vFun t := by
  dsimp only [vAT, vFun]
  simp only [map_add, map_smul, evalCLM_eAT, ContinuousMap.coe_add, ContinuousMap.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, TCont, ContinuousMap.coe_mk, TFun,
    Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one, Nat.cast_one,
    Polynomial.Chebyshev.T_one, Polynomial.eval_X]
  ring

/-! ### Part 4: High-frequency operator H on AT -/

def uAT : ℕ → AT
  | 0 => eAT 0
  | 1 => (2 : ℝ) • eAT 1
  | n + 2 => (2 : ℝ) • eAT (n + 2) + uAT n

lemma norm_uAT_le (n : ℕ) : ‖uAT n‖ ≤ (n : ℝ) + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [uAT, norm_eAT]
  | one =>
    simp only [uAT, norm_smul, norm_eAT, Real.norm_eq_abs, Nat.cast_one]
    norm_num
  | more k ih0 _ =>
    dsimp only [uAT]
    calc ‖(2 : ℝ) • eAT (k + 2) + uAT k‖
        ≤ ‖(2 : ℝ) • eAT (k + 2)‖ + ‖uAT k‖ := norm_add_le _ _
      _ ≤ 2 + ((k : ℝ) + 1) := by
          rw [norm_smul, norm_eAT, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
          linarith
      _ = ((k + 2 : ℕ) : ℝ) + 1 := by push_cast; ring

lemma evalCLM_uAT (n : ℕ) (t : I) : evalCLM (uAT n) t = UFun n t := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [uAT, evalCLM_eAT, TCont, TFun, UFun]
  | one =>
    simp [uAT, evalCLM_eAT, TCont, TFun, UFun]
  | more k ih0 _ =>
    dsimp only [uAT]
    simp only [map_add, map_smul, evalCLM_eAT, ContinuousMap.coe_add, ContinuousMap.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, TCont, ContinuousMap.coe_mk, ih0]
    dsimp only [TFun, UFun]
    have hrec := congrArg (Polynomial.eval t.val) (Polynomial.Chebyshev.U_eq_two_mul_T_add_U ℝ (k : ℤ))
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] at hrec
    have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; rfl
    rw [hcast, hrec]

def hBasis : ℕ → AT
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => 0
  | 7 => (1 / 16 : ℝ) • uAT 7
  | 8 => (1 / 18 : ℝ) • uAT 8
  | n + 9 => ((1 : ℝ) / ((n : ℝ) + 10)) • eAT (n + 9) -
      ((1 : ℝ) / (((n : ℝ) + 10) * ((n : ℝ) + 8))) • uAT (n + 7)

lemma norm_hBasis_le (m : ℕ) : ‖hBasis m‖ ≤ 1 / 2 := by
  match m with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [hBasis]
  | 7 =>
    dsimp only [hBasis]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have h := norm_uAT_le 7
    norm_num at h
    linarith
  | 8 =>
    dsimp only [hBasis]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have h := norm_uAT_le 8
    norm_num at h
    linarith
  | n + 9 =>
    dsimp only [hBasis]
    have h1 : 0 < (n : ℝ) + 10 := by positivity
    have h2 : 0 < (n : ℝ) + 8 := by positivity
    have hu : ‖uAT (n + 7)‖ ≤ (n : ℝ) + 8 := by
      have := norm_uAT_le (n + 7)
      push_cast at this
      linarith
    have hmul : 1 / (((n : ℝ) + 10) * ((n : ℝ) + 8)) * ‖uAT (n + 7)‖ ≤
        1 / (((n : ℝ) + 10) * ((n : ℝ) + 8)) * ((n : ℝ) + 8) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    calc ‖((1 : ℝ) / ((n : ℝ) + 10)) • eAT (n + 9) -
            ((1 : ℝ) / (((n : ℝ) + 10) * ((n : ℝ) + 8))) • uAT (n + 7)‖
        ≤ ‖((1 : ℝ) / ((n : ℝ) + 10)) • eAT (n + 9)‖ +
            ‖((1 : ℝ) / (((n : ℝ) + 10) * ((n : ℝ) + 8))) • uAT (n + 7)‖ := norm_sub_le _ _
      _ ≤ 1 / ((n : ℝ) + 10) + 1 / (((n : ℝ) + 10) * ((n : ℝ) + 8)) * ((n : ℝ) + 8) := by
          rw [norm_smul, norm_smul, norm_eAT, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (by positivity), abs_of_pos (by positivity), mul_one]
          linarith
      _ = 2 / ((n : ℝ) + 10) := by field_simp [h1.ne', h2.ne']; ring
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ h1 (by norm_num : (0 : ℝ) < 2)]
          linarith

def HCLM : AT →L[ℝ] AT :=
  liftAT hBasis (1 / 2) (by norm_num) norm_hBasis_le

lemma norm_HCLM_le (a : AT) : ‖HCLM a‖ ≤ (1 / 2) * ‖a‖ :=
  norm_liftAT_le hBasis (1 / 2) (by norm_num) norm_hBasis_le a

def cfCLM (j : ℕ) : Field →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun W => cfFun W j
      map_add' := fun W₁ W₂ => by
        dsimp only [cfFun]
        have hfun : (fun t => (W₁ + W₂) t * UFun j t) = fun t => W₁ t * UFun j t + W₂ t * UFun j t := by
          funext t; simp [add_mul]
        rw [hfun]
        exact integral_add
          ((W₁.continuous.mul (continuous_UFun j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((W₂.continuous.mul (continuous_UFun j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun r W => by
        dsimp only [cfFun, RingHom.id_apply, smul_eq_mul]
        have hfun : (fun t => (r • W) t * UFun j t) = fun t => r * (W t * UFun j t) := by
          funext t; simp [mul_assoc]
        rw [hfun, integral_const_mul] }
    ((j : ℝ) + 1)
    (fun W => by
      dsimp only [cfFun]
      rw [Real.norm_eq_abs]
      calc |∫ t, W t * UFun j t ∂μ|
          ≤ ∫ t, |W t * UFun j t| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _t : I, ((j : ℝ) + 1) * ‖W‖ ∂μ := by
            refine integral_mono
              (((W.continuous.mul (continuous_UFun j)).abs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (integrable_const _) fun t => ?_
            rw [abs_mul, mul_comm ((j : ℝ) + 1)]
            exact mul_le_mul (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm W t)
              (abs_U_le j t) (abs_nonneg _) (norm_nonneg W)
        _ = ((j : ℝ) + 1) * ‖W‖ := by simp)

lemma cf_TFun (m j : ℕ) :
    cfFun (TFun m) j =
      if m = 0 then (if j = 0 then 1 else 0)
      else if m = 1 then (if j = 1 then 1 / 2 else 0)
      else (if j = m then (1 / 2 : ℝ) else 0) - (if j = m - 2 then (1 / 2 : ℝ) else 0) := by
  have hU : ∀ k, cfFun (UFun k) j = if j = k then 1 else 0 := fun k => by
    dsimp only [cfFun]
    rw [integral_U_mul_U k j]
    by_cases h : j = k
    · subst h; simp
    · simp [h, Ne.symm h]
  match m with
  | 0 =>
    have h0 : TFun 0 = UFun 0 := by funext t; simp [TFun, UFun]
    rw [h0, hU 0]
    simp
  | 1 =>
    have h1 : TFun 1 = fun t => (1 / 2 : ℝ) * UFun 1 t := by
      funext t; simp [TFun, UFun]
    dsimp only [cfFun]
    rw [h1]
    have hfun : (fun t => (1 / 2 : ℝ) * UFun 1 t * UFun j t) = fun t => (1 / 2 : ℝ) * (UFun 1 t * UFun j t) := by
      funext t; ring
    rw [hfun, integral_const_mul]
    have hu1 := hU 1
    dsimp only [cfFun] at hu1
    rw [hu1]
    simp only [Nat.one_ne_zero, ↓reduceIte]
    by_cases h1j : j = 1
    · subst h1j; norm_num
    · simp [h1j]
  | k + 2 =>
    have h2 : TFun (k + 2) = fun t => (1 / 2 : ℝ) * UFun (k + 2) t - (1 / 2 : ℝ) * UFun k t := by
      funext t
      dsimp only [TFun, UFun]
      have hrec := congrArg (Polynomial.eval t.val) (Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℝ (k : ℤ))
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_sub] at hrec
      have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; rfl
      rw [hcast]
      linarith
    dsimp only [cfFun]
    rw [h2]
    have hfun : (fun t => ((1 / 2 : ℝ) * UFun (k + 2) t - (1 / 2 : ℝ) * UFun k t) * UFun j t) =
        fun t => (1 / 2 : ℝ) * (UFun (k + 2) t * UFun j t) - (1 / 2 : ℝ) * (UFun k t * UFun j t) := by
      funext t; ring
    have hi1 : Integrable (fun t => (1 / 2 : ℝ) * (UFun (k + 2) t * UFun j t)) μ :=
      (((continuous_UFun (k + 2)).mul (continuous_UFun j)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul (1 / 2 : ℝ)
    have hi2 : Integrable (fun t => (1 / 2 : ℝ) * (UFun k t * UFun j t)) μ :=
      (((continuous_UFun k).mul (continuous_UFun j)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul (1 / 2 : ℝ)
    rw [hfun, integral_sub hi1 hi2, integral_const_mul, integral_const_mul]
    have hu1 := hU (k + 2)
    have hu2 := hU k
    dsimp only [cfFun] at hu1 hu2
    rw [hu1, hu2]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      show k + 2 ≠ 1 by omega, Nat.add_sub_cancel]
    split_ifs <;> norm_num

lemma cf_hBasis_low (m j : ℕ) (hj : j < 7) :
    cfFun (evalCLM (hBasis m)) j = 0 := by
  match m with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
    simp [hBasis, cfFun]
  | 7 =>
    have hev : ∀ t : I, evalCLM (hBasis 7) t = (1 / 16 : ℝ) * UFun 7 t := by
      intro t; simp [hBasis, evalCLM_uAT]
    dsimp only [cfFun]
    simp_rw [hev]
    have hfun : (fun t => (1 / 16 : ℝ) * UFun 7 t * UFun j t) = fun t => (1 / 16 : ℝ) * (UFun 7 t * UFun j t) := by
      funext t; ring
    rw [hfun, integral_const_mul, integral_U_mul_U]
    simp [show (7 : ℕ) ≠ j by omega]
  | 8 =>
    have hev : ∀ t : I, evalCLM (hBasis 8) t = (1 / 18 : ℝ) * UFun 8 t := by
      intro t; simp [hBasis, evalCLM_uAT]
    dsimp only [cfFun]
    simp_rw [hev]
    have hfun : (fun t => (1 / 18 : ℝ) * UFun 8 t * UFun j t) = fun t => (1 / 18 : ℝ) * (UFun 8 t * UFun j t) := by
      funext t; ring
    rw [hfun, integral_const_mul, integral_U_mul_U]
    simp [show (8 : ℕ) ≠ j by omega]
  | n + 9 =>
    have hev : ∀ t : I, evalCLM (hBasis (n + 9)) t =
        ((1 : ℝ) / ((n : ℝ) + 10)) * TFun (n + 9) t -
          ((1 : ℝ) / (((n : ℝ) + 10) * ((n : ℝ) + 8))) * UFun (n + 7) t := by
      intro t
      simp [hBasis, evalCLM_eAT, evalCLM_uAT, TCont]
    dsimp only [cfFun]
    simp_rw [hev]
    have hfun : (fun t => (((1 : ℝ) / ((n : ℝ) + 10)) * TFun (n + 9) t -
        ((1 : ℝ) / (((n : ℝ) + 10) * ((n : ℝ) + 8))) * UFun (n + 7) t) * UFun j t) =
        fun t => ((1 : ℝ) / ((n : ℝ) + 10)) * (TFun (n + 9) t * UFun j t) -
          ((1 : ℝ) / (((n : ℝ) + 10) * ((n : ℝ) + 8))) * (UFun (n + 7) t * UFun j t) := by
      funext t; ring
    have hi1 : Integrable (fun t => ((1 : ℝ) / ((n : ℝ) + 10)) * (TFun (n + 9) t * UFun j t)) μ :=
      (((continuous_TFun (n + 9)).mul (continuous_UFun j)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _
    have hi2 : Integrable (fun t => ((1 : ℝ) / (((n : ℝ) + 10) * ((n : ℝ) + 8))) * (UFun (n + 7) t * UFun j t)) μ :=
      (((continuous_UFun (n + 7)).mul (continuous_UFun j)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _
    rw [hfun, integral_sub hi1 hi2, integral_const_mul, integral_const_mul]
    have hT := cf_TFun (n + 9) j
    dsimp only [cfFun] at hT
    rw [hT, integral_U_mul_U]
    simp only [show n + 9 ≠ 0 by omega, show n + 9 ≠ 1 by omega, show j ≠ n + 9 by omega,
      show j ≠ n + 9 - 2 by omega, show n + 7 ≠ j by omega, ↓reduceIte]
    ring

lemma cf_hBasis_high (m j : ℕ) (hj : 7 ≤ j) :
    ((j : ℝ) + 1) * cfFun (evalCLM (hBasis m)) j = cfFun (evalCLM (eAT m)) j := by
  have heT : cfFun (evalCLM (eAT m)) j = cfFun (TFun m) j := by
    dsimp only [cfFun]
    congr 1; funext t; simp [evalCLM_eAT, TCont]
  rw [heT, cf_TFun m j]
  match m with
  | 0 =>
    simp [hBasis, cfFun, show j ≠ 0 by omega]
  | 1 =>
    simp [hBasis, cfFun, show j ≠ 1 by omega]
  | 2 =>
    simp [hBasis, cfFun, show j ≠ 2 by omega, show j ≠ 0 by omega]
  | 3 =>
    simp [hBasis, cfFun, show j ≠ 3 by omega, show j ≠ 1 by omega]
  | 4 =>
    simp [hBasis, cfFun, show j ≠ 4 by omega, show j ≠ 2 by omega]
  | 5 =>
    simp [hBasis, cfFun, show j ≠ 5 by omega, show j ≠ 3 by omega]
  | 6 =>
    simp [hBasis, cfFun, show j ≠ 6 by omega, show j ≠ 4 by omega]
  | 7 =>
    have hev : ∀ t : I, evalCLM (hBasis 7) t = (1 / 16 : ℝ) * UFun 7 t := by
      intro t; simp [hBasis, evalCLM_uAT]
    dsimp only [cfFun]
    simp_rw [hev]
    have hfun : (fun t => (1 / 16 : ℝ) * UFun 7 t * UFun j t) = fun t => (1 / 16 : ℝ) * (UFun 7 t * UFun j t) := by
      funext t; ring
    rw [hfun, integral_const_mul, integral_U_mul_U]
    simp only [show (7 : ℕ) ≠ 0 by omega, show (7 : ℕ) ≠ 1 by omega, show j ≠ 7 - 2 by omega, ↓reduceIte, sub_zero]
    by_cases h7 : j = 7
    · subst h7; norm_num
    · simp [h7, Ne.symm h7]
  | 8 =>
    have hev : ∀ t : I, evalCLM (hBasis 8) t = (1 / 18 : ℝ) * UFun 8 t := by
      intro t; simp [hBasis, evalCLM_uAT]
    dsimp only [cfFun]
    simp_rw [hev]
    have hfun : (fun t => (1 / 18 : ℝ) * UFun 8 t * UFun j t) = fun t => (1 / 18 : ℝ) * (UFun 8 t * UFun j t) := by
      funext t; ring
    rw [hfun, integral_const_mul, integral_U_mul_U]
    simp only [show (8 : ℕ) ≠ 0 by omega, show (8 : ℕ) ≠ 1 by omega, show j ≠ 8 - 2 by omega, ↓reduceIte, sub_zero]
    by_cases h8 : j = 8
    · subst h8; norm_num
    · simp [h8, Ne.symm h8]
  | n + 9 =>
    have hev : ∀ t : I, evalCLM (hBasis (n + 9)) t =
        ((1 : ℝ) / ((n : ℝ) + 10)) * TFun (n + 9) t -
          ((1 : ℝ) / (((n : ℝ) + 10) * ((n : ℝ) + 8))) * UFun (n + 7) t := by
      intro t
      simp [hBasis, evalCLM_eAT, evalCLM_uAT, TCont]
    dsimp only [cfFun]
    simp_rw [hev]
    have hfun : (fun t => (((1 : ℝ) / ((n : ℝ) + 10)) * TFun (n + 9) t -
        ((1 : ℝ) / (((n : ℝ) + 10) * ((n : ℝ) + 8))) * UFun (n + 7) t) * UFun j t) =
        fun t => ((1 : ℝ) / ((n : ℝ) + 10)) * (TFun (n + 9) t * UFun j t) -
          ((1 : ℝ) / (((n : ℝ) + 10) * ((n : ℝ) + 8))) * (UFun (n + 7) t * UFun j t) := by
      funext t; ring
    have hi1 : Integrable (fun t => ((1 : ℝ) / ((n : ℝ) + 10)) * (TFun (n + 9) t * UFun j t)) μ :=
      (((continuous_TFun (n + 9)).mul (continuous_UFun j)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _
    have hi2 : Integrable (fun t => ((1 : ℝ) / (((n : ℝ) + 10) * ((n : ℝ) + 8))) * (UFun (n + 7) t * UFun j t)) μ :=
      (((continuous_UFun (n + 7)).mul (continuous_UFun j)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _
    rw [hfun, integral_sub hi1 hi2, integral_const_mul, integral_const_mul]
    have hT := cf_TFun (n + 9) j
    dsimp only [cfFun] at hT
    rw [hT, integral_U_mul_U]
    simp only [show n + 9 ≠ 0 by omega, show n + 9 ≠ 1 by omega, show n + 9 - 2 = n + 7 by omega, ↓reduceIte]
    have h10 : ((n : ℝ) + 10) ≠ 0 := by positivity
    have h8 : ((n : ℝ) + 8) ≠ 0 := by positivity
    by_cases hj1 : j = n + 9
    · subst hj1
      simp only [↓reduceIte, show n + 9 ≠ n + 7 by omega, show n + 7 ≠ n + 9 by omega]
      push_cast
      field_simp [h10]
      ring
    · by_cases hj2 : j = n + 7
      · subst hj2
        simp only [hj1, ↓reduceIte]
        push_cast
        field_simp [h10, h8]
        ring
      · simp only [hj1, hj2, Ne.symm hj2, ↓reduceIte]
        ring

lemma cf_HCLM_low (a : AT) (j : ℕ) (hj : j < 7) :
    cfFun (evalCLM (HCLM a)) j = 0 := by
  let L : AT →L[ℝ] ℝ := (cfCLM j).comp evalCLM
  have hsum : Summable (fun m => a m • hBasis m) := by
    refine Summable.of_norm_bounded (g := fun m => (1 / 2) * |a m|)
      ((at_summable_abs a).mul_left (1 / 2)) fun m => ?_
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_hBasis_le m) (abs_nonneg _)
  change L (HCLM a) = 0
  rw [HCLM, liftAT_apply, L.map_tsum hsum]
  have hzero : (fun m => L (a m • hBasis m)) = fun _ => (0 : ℝ) := by
    funext m
    simp only [L, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul]
    change a m * cfFun (evalCLM (hBasis m)) j = 0
    rw [cf_hBasis_low m j hj, mul_zero]
  rw [hzero, tsum_zero]

lemma cf_HCLM_high (a : AT) (j : ℕ) (hj : 7 ≤ j) :
    ((j : ℝ) + 1) * cfFun (evalCLM (HCLM a)) j = cfFun (evalCLM a) j := by
  let L : AT →L[ℝ] ℝ := (cfCLM j).comp evalCLM
  have hsumH : Summable (fun m => a m • hBasis m) := by
    refine Summable.of_norm_bounded (g := fun m => (1 / 2) * |a m|)
      ((at_summable_abs a).mul_left (1 / 2)) fun m => ?_
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_hBasis_le m) (abs_nonneg _)
  have hsumA : HasSum (fun m => a m • eAT m) a := by
    have hs := lp.hasSum_single (p := (1 : ENNReal)) (by norm_num) a
    have heq : (fun m => lp.single 1 m (a m)) = fun m => a m • eAT m := by
      funext m
      dsimp only [eAT]
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rwa [heq] at hs
  change ((j : ℝ) + 1) * L (HCLM a) = L a
  have hL_a : L a = ∑' m, L (a m • eAT m) := by
    conv_lhs => rw [← hsumA.tsum_eq]
    exact L.map_tsum hsumA.summable
  rw [HCLM, liftAT_apply, L.map_tsum hsumH, ← tsum_mul_left, hL_a]
  refine tsum_congr fun m => ?_
  simp only [L, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul]
  change ((j : ℝ) + 1) * (a m * cfFun (evalCLM (hBasis m)) j) = a m * cfFun (evalCLM (eAT m)) j
  rw [← mul_assoc, mul_comm ((j : ℝ) + 1), mul_assoc, cf_hBasis_high m j hj]

/-! ### Part 5: Existence of W : Field with graph 7 c W via contraction in AT -/

lemma exists_graph_field :
    ∃ W : Field,
      (∀ i : Fin 7, cfFun W i = (if i = 0 then (1 / 8 : ℝ) else 0)) ∧
      (∀ j : ℕ, 7 ≤ j → ((j : ℝ) + 1) * cfFun W j = cfFun (nsFun W) j) := by
  let Bu : Type := {u : AT // ‖u‖ ≤ 1 / 4}
  have hBu_closed : IsClosed {u : AT | ‖u‖ ≤ (1 / 4 : ℝ)} :=
    isClosed_le continuous_norm continuous_const
  have : CompleteSpace Bu := hBu_closed.completeSpace_coe
  have : Nonempty Bu := ⟨⟨0, by norm_num⟩⟩
  let Ba : Type := {a : AT // ‖a - (1 / 8 : ℝ) • eAT 0‖ ≤ 1 / 16}
  have hBa_closed : IsClosed {a : AT | ‖a - (1 / 8 : ℝ) • eAT 0‖ ≤ (1 / 16 : ℝ)} :=
    isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
  have : CompleteSpace Ba := hBa_closed.completeSpace_coe
  have : Nonempty Ba := ⟨⟨(1 / 8 : ℝ) • eAT 0, by simp⟩⟩
  have ha_norm : ∀ a : Ba, ‖a.1‖ ≤ 3 / 16 := by
    intro a
    calc ‖a.1‖ = ‖(a.1 - (1 / 8 : ℝ) • eAT 0) + (1 / 8 : ℝ) • eAT 0‖ := by abel_nf
      _ ≤ ‖a.1 - (1 / 8 : ℝ) • eAT 0‖ + ‖(1 / 8 : ℝ) • eAT 0‖ := norm_add_le _ _
      _ ≤ 1 / 16 + 1 / 8 := by
          rw [norm_smul, norm_eAT, Real.norm_eq_abs, abs_of_nonneg (by norm_num), mul_one]
          linarith [a.2]
      _ = 3 / 16 := by norm_num
  let Tu : Ba → Bu → Bu := fun a u =>
    ⟨a.1 - mulT (powT vAT 4) (powT u.1 5), by
      have hv4 : ‖powT vAT 4‖ ≤ 1 := by
        calc ‖powT vAT 4‖ ≤ ‖vAT‖ ^ 4 := norm_powT_le vAT 4
          _ ≤ 1 ^ 4 := pow_le_pow_left₀ (norm_nonneg _) norm_vAT_le 4
          _ = 1 := by norm_num
      have hu5 : ‖powT u.1 5‖ ≤ (1 / 4 : ℝ) ^ 5 :=
        le_trans (norm_powT_le u.1 5) (pow_le_pow_left₀ (norm_nonneg _) u.2 5)
      calc ‖a.1 - mulT (powT vAT 4) (powT u.1 5)‖
          ≤ ‖a.1‖ + ‖mulT (powT vAT 4) (powT u.1 5)‖ := norm_sub_le _ _
        _ ≤ 3 / 16 + ‖powT vAT 4‖ * ‖powT u.1 5‖ := by linarith [ha_norm a, norm_mulT_le (powT vAT 4) (powT u.1 5)]
        _ ≤ 3 / 16 + 1 * (1 / 4 : ℝ) ^ 5 := by nlinarith [norm_nonneg (powT vAT 4), norm_nonneg (powT u.1 5)]
        _ ≤ 1 / 4 := by norm_num⟩
  let Ku : NNReal := ⟨5 / 256, by norm_num⟩
  have hKu : Ku < 1 := by
    rw [← NNReal.coe_lt_coe]
    change (5 / 256 : ℝ) < 1
    norm_num
  have hTu_ctr : ∀ a : Ba, ContractingWith Ku (Tu a) := by
    intro a
    refine ⟨hKu, LipschitzWith.of_dist_le_mul fun u₁ u₂ => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have hKu_coe : (Ku : ℝ) = 5 / 256 := rfl
    rw [hKu_coe]
    have hTu_sub : (Tu a u₁).1 - (Tu a u₂).1 =
        -(mulT (powT vAT 4) (powT u₁.1 5 - powT u₂.1 5)) := by
      dsimp only [Tu]
      rw [mulT_sub_right]; abel
    rw [hTu_sub, norm_neg]
    have hv4 : ‖powT vAT 4‖ ≤ 1 := by
      calc ‖powT vAT 4‖ ≤ ‖vAT‖ ^ 4 := norm_powT_le vAT 4
        _ ≤ 1 ^ 4 := pow_le_pow_left₀ (norm_nonneg _) norm_vAT_le 4
        _ = 1 := by norm_num
    have hpow := norm_powT_sub_le u₁.1 u₂.1 (1 / 4) u₁.2 u₂.2 5
    norm_num at hpow
    calc ‖mulT (powT vAT 4) (powT u₁.1 5 - powT u₂.1 5)‖
        ≤ ‖powT vAT 4‖ * ‖powT u₁.1 5 - powT u₂.1 5‖ := norm_mulT_le _ _
      _ ≤ 1 * (5 / 256 * ‖u₁.1 - u₂.1‖) := mul_le_mul hv4 hpow (norm_nonneg _) (by norm_num)
      _ = 5 / 256 * ‖u₁.1 - u₂.1‖ := one_mul _
  let uMap : Ba → Bu := fun a => (hTu_ctr a).fixedPoint (Tu a)
  have huMap_fix : ∀ a : Ba, (uMap a).1 + mulT (powT vAT 4) (powT (uMap a).1 5) = a.1 := by
    intro a
    have hfix : (Tu a (uMap a)).1 = (uMap a).1 := congrArg Subtype.val ((hTu_ctr a).fixedPoint_isFixedPt)
    dsimp only [Tu] at hfix
    calc (uMap a).1 + mulT (powT vAT 4) (powT (uMap a).1 5)
        = (a.1 - mulT (powT vAT 4) (powT (uMap a).1 5)) + mulT (powT vAT 4) (powT (uMap a).1 5) := by
          rw [hfix]
      _ = a.1 := sub_add_cancel _ _
  have huMap_lip : ∀ a₁ a₂ : Ba, ‖(uMap a₁).1 - (uMap a₂).1‖ ≤ (256 / 251 : ℝ) * ‖a₁.1 - a₂.1‖ := by
    intro a₁ a₂
    have hdist := (hTu_ctr a₁).dist_fixedPoint_le (uMap a₂)
    have hfix2 : (Tu a₂ (uMap a₂)).1 = (uMap a₂).1 := congrArg Subtype.val ((hTu_ctr a₂).fixedPoint_isFixedPt)
    have hd : dist (uMap a₂) (Tu a₁ (uMap a₂)) = ‖a₁.1 - a₂.1‖ := by
      rw [Subtype.dist_eq, dist_eq_norm, ← hfix2]
      dsimp only [Tu]
      have : (a₂.1 - mulT (powT vAT 4) (powT (uMap a₂).1 5)) -
          (a₁.1 - mulT (powT vAT 4) (powT (uMap a₂).1 5)) = -(a₁.1 - a₂.1) := by abel
      rw [this, norm_neg]
    rw [dist_comm, Subtype.dist_eq, dist_eq_norm] at hdist
    have hKu_coe : (Ku : ℝ) = 5 / 256 := rfl
    rw [hKu_coe, hd] at hdist
    have hdist' : ‖(uMap a₁).1 - (uMap a₂).1‖ ≤ ‖a₁.1 - a₂.1‖ / (1 - 5 / 256) := hdist
    have heq : ‖a₁.1 - a₂.1‖ / (1 - 5 / 256 : ℝ) = (256 / 251 : ℝ) * ‖a₁.1 - a₂.1‖ := by ring
    rwa [heq] at hdist'
  let srcAT : Ba → AT := fun a => (5 : ℝ) • mulT vAT (powT (uMap a).1 3)
  let Phi : Ba → Ba := fun a =>
    ⟨(1 / 8 : ℝ) • eAT 0 + HCLM (srcAT a), by
      have hsub : ((1 / 8 : ℝ) • eAT 0 + HCLM (srcAT a)) - (1 / 8 : ℝ) • eAT 0 = HCLM (srcAT a) := by abel
      rw [hsub]
      have hsrc_norm : ‖srcAT a‖ ≤ 5 / 64 := by
        dsimp only [srcAT]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
        have hu3 : ‖powT (uMap a).1 3‖ ≤ (1 / 4 : ℝ) ^ 3 :=
          le_trans (norm_powT_le _ 3) (pow_le_pow_left₀ (norm_nonneg _) (uMap a).2 3)
        have hmul : ‖mulT vAT (powT (uMap a).1 3)‖ ≤ 1 * (1 / 4 : ℝ) ^ 3 :=
          le_trans (norm_mulT_le _ _) (mul_le_mul norm_vAT_le hu3 (norm_nonneg _) (by norm_num))
        linarith
      calc ‖HCLM (srcAT a)‖ ≤ (1 / 2) * ‖srcAT a‖ := norm_HCLM_le _
        _ ≤ (1 / 2) * (5 / 64) := by linarith
        _ ≤ 1 / 16 := by norm_num⟩
  let KPhi : NNReal := ⟨120 / 251, by norm_num⟩
  have hKPhi : KPhi < 1 := by
    rw [← NNReal.coe_lt_coe]
    change (120 / 251 : ℝ) < 1
    norm_num
  have hPhi_ctr : ContractingWith KPhi Phi := by
    refine ⟨hKPhi, LipschitzWith.of_dist_le_mul fun a₁ a₂ => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have hKPhi_coe : (KPhi : ℝ) = 120 / 251 := rfl
    rw [hKPhi_coe]
    have hsub : (Phi a₁).1 - (Phi a₂).1 = HCLM (srcAT a₁ - srcAT a₂) := by
      dsimp only [Phi]
      rw [map_sub]; abel
    rw [hsub]
    have hsrc_diff : ‖srcAT a₁ - srcAT a₂‖ ≤ (15 / 16 : ℝ) * ‖(uMap a₁).1 - (uMap a₂).1‖ := by
      have hs : srcAT a₁ - srcAT a₂ = (5 : ℝ) • mulT vAT (powT (uMap a₁).1 3 - powT (uMap a₂).1 3) := by
        dsimp only [srcAT]
        rw [mulT_sub_right, smul_sub]
      rw [hs, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      have hpow := norm_powT_sub_le (uMap a₁).1 (uMap a₂).1 (1 / 4) (uMap a₁).2 (uMap a₂).2 3
      norm_num at hpow
      have hmul : ‖mulT vAT (powT (uMap a₁).1 3 - powT (uMap a₂).1 3)‖ ≤
          1 * (3 / 16 * ‖(uMap a₁).1 - (uMap a₂).1‖) :=
        le_trans (norm_mulT_le _ _) (mul_le_mul norm_vAT_le hpow (norm_nonneg _) (by norm_num))
      linarith
    calc ‖HCLM (srcAT a₁ - srcAT a₂)‖
        ≤ (1 / 2) * ‖srcAT a₁ - srcAT a₂‖ := norm_HCLM_le _
      _ ≤ (1 / 2) * ((15 / 16) * ‖(uMap a₁).1 - (uMap a₂).1‖) := by linarith
      _ ≤ (1 / 2) * ((15 / 16) * ((256 / 251) * ‖a₁.1 - a₂.1‖)) := by
          have := huMap_lip a₁ a₂
          linarith
      _ = (120 / 251) * ‖a₁.1 - a₂.1‖ := by ring
  let aStar : Ba := hPhi_ctr.fixedPoint Phi
  have haStar_fix : (1 / 8 : ℝ) • eAT 0 + HCLM (srcAT aStar) = aStar.1 :=
    congrArg Subtype.val hPhi_ctr.fixedPoint_isFixedPt
  let W : Field := evalCLM aStar.1
  have hns_eq : nsFun W = fun t => evalCLM (srcAT aStar) t := by
    funext t
    dsimp only [nsFun, W]
    have hpt : evalCLM (uMap aStar).1 t + (vFun t) ^ 4 * (evalCLM (uMap aStar).1 t) ^ 5 = evalCLM aStar.1 t := by
      have h := congrArg (fun x : AT => evalCLM x t) (huMap_fix aStar)
      simpa [map_add, evalCLM_mulT, evalCLM_powT, evalCLM_vAT] using h
    have hW_bd : |evalCLM aStar.1 t| ≤ 3 / 16 := by
      have h1 : |evalCLM aStar.1 t| ≤ ‖evalCLM aStar.1‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (evalCLM aStar.1) t
      exact le_trans h1 (le_trans (norm_evalCLM_le aStar.1) (ha_norm aStar))
    have hz_bd : |vFun t * (evalCLM (uMap aStar).1 t + (vFun t) ^ 4 * (evalCLM (uMap aStar).1 t) ^ 5)| ≤ 3 := by
      rw [hpt, abs_mul, abs_of_nonneg (vFun_nonneg t)]
      nlinarith [vFun_le_one t, vFun_nonneg t, hW_bd]
    have hband : |(1 - vFun t) * (evalCLM (uMap aStar).1 t + (vFun t) ^ 4 * (evalCLM (uMap aStar).1 t) ^ 5)| ≤ 12 / 25 := by
      rw [hpt, abs_mul, abs_of_nonneg (sub_nonneg.mpr (vFun_le_one t))]
      nlinarith [vFun_le_one t, vFun_nonneg t, hW_bd]
    rw [← hpt, srcFun_physical_band t (evalCLM (uMap aStar).1 t) hz_bd hband]
    dsimp only [srcAT]
    simp [map_smul, evalCLM_mulT, evalCLM_powT, evalCLM_vAT]
    ring
  refine ⟨W, ?_, ?_⟩
  · intro i
    have hW_split : W = (1 / 8 : ℝ) • TCont 0 + evalCLM (HCLM (srcAT aStar)) := by
      dsimp only [W]
      rw [← haStar_fix, map_add, map_smul, evalCLM_eAT]
    have hcf : cfFun W i = (1 / 8 : ℝ) * cfFun (TCont 0) i + cfFun (evalCLM (HCLM (srcAT aStar))) i := by
      have h1 := congrArg (cfCLM i) hW_split
      rw [map_add, map_smul, smul_eq_mul] at h1
      exact h1
    rw [hcf, cf_HCLM_low (srcAT aStar) i i.isLt, add_zero]
    have hT0 : cfFun (TCont 0) i = if (i : ℕ) = 0 then 1 else 0 := by
      simpa [TCont] using cf_TFun 0 i
    rw [hT0]
    by_cases hi : i = 0
    · subst hi; norm_num
    · have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp [hi, hi']
  · intro j hj
    have hW_split : W = (1 / 8 : ℝ) • TCont 0 + evalCLM (HCLM (srcAT aStar)) := by
      dsimp only [W]
      rw [← haStar_fix, map_add, map_smul, evalCLM_eAT]
    have hcf : cfFun W j = (1 / 8 : ℝ) * cfFun (TCont 0) j + cfFun (evalCLM (HCLM (srcAT aStar))) j := by
      have h1 := congrArg (cfCLM j) hW_split
      rw [map_add, map_smul, smul_eq_mul] at h1
      exact h1
    have hT0 : cfFun (TCont 0) j = 0 := by
      have := cf_TFun 0 j
      simpa [TCont, show j ≠ 0 by omega] using this
    rw [hcf, hT0, mul_zero, zero_add, cf_HCLM_high (srcAT aStar) j hj, hns_eq]

end Route252Part02Aux

theorem Conjectures.Tfc.Route252Part02 : (by
    classical
    exact
    let I := Set.Icc (-1 : ℝ) 1;
    let Field := ContinuousMap I ℝ;
    let μ := ((MeasureTheory.volume : MeasureTheory.Measure ℝ).comap (Subtype.val : I → ℝ)).withDensity
      (fun t => ENNReal.ofReal ((2/Real.pi)*Real.sqrt (1-(t.val)^2)));
    let v := fun t : I => (1+t.val)/2;
    let U := fun (l : ℕ) (t : I) => (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval t.val;
    let cf := fun (W : I → ℝ) (l : ℕ) => ∫ t, W t*U l t ∂μ;
    let w := Function.invFun (fun s : ℝ => s+s^5);
    let src := fun (t : I) (s : ℝ) =>
      let z := v t*s;
      let b := if v t = 1 then 3 else min 3 ((12/25)*v t/(1-v t));
      let c := max (-b) (min b z);
      let y := w c;
      if v t = 0 then 0 else 5/(v t)^2*(y^3+3*y^2/(1+5*y^4)*(z-c));
    let ns := fun (W : Field) t => src t (W t);
    let graph := fun (k : ℕ) (c : Fin k → ℝ) (W : Field) =>
      (∀ i : Fin k, cf W i = c i) ∧ (∀ j : ℕ, k ≤ j → ((j:ℝ)+1)*cf W j = cf (ns W) j);
    let field := fun (k : ℕ) (c : Fin k → ℝ) => Classical.epsilon (graph k c);
    let residual := fun (k : ℕ) (c : Fin k → ℝ) (i : Fin k) =>
      cf (ns (field k c)) i/((i:ℝ)+1)-c i;
    let c : Fin 7 → ℝ := fun i => if i = 0 then 1/8 else 0;
    let x := cf (field 7 c);
    let S := fun l : ℕ => ((l : ℝ)+1)*(x l)^2;
    graph 7 c (field 7 c) ∧ Summable S ∧
      Summable (fun l : ℕ => ((l : ℝ)+1)^2*(x l)^2) ∧
      (∑' l : ℕ, S l) ≤ 537/32768 ∧
      (∑' l : ℕ, ((l : ℝ)+1-467/128)*S l) ≤ -289/8192 ∧ residual 7 c 0 ≠ 0) := by
  classical
  open MeasureTheory Route252Part02Aux in
  dsimp only
  let c : Fin 7 → ℝ := fun i => if i = 0 then (1 / 8 : ℝ) else 0
  let graph7 : Field → Prop := fun W =>
    (∀ i : Fin 7, cfFun W i = c i) ∧ (∀ j : ℕ, 7 ≤ j → ((j : ℝ) + 1) * cfFun W j = cfFun (nsFun W) j)
  have hex : ∃ W : Field, graph7 W := exists_graph_field
  let W : Field := Classical.epsilon graph7
  have hW : graph7 W := Classical.epsilon_spec hex
  let W0 : Field := ContinuousMap.const I (1 / 8 : ℝ)
  have hcf_W0 : ∀ l : ℕ, cfFun W0 l = if l = 0 then (1 / 8 : ℝ) else 0 := by
    intro l
    have hfun : (fun t : I => W0 t * UFun l t) = fun t => (1 / 8 : ℝ) * (UFun 0 t * UFun l t) := by
      funext t; simp [W0, UFun]
    dsimp only [cfFun]
    rw [hfun, integral_const_mul, integral_U_mul_U]
    by_cases hl : l = 0
    · subst hl; norm_num
    · simp [hl, Ne.symm hl]
  have hcf_diff : ∀ l : ℕ, cfFun (W - W0) l = if l < 7 then 0 else cfFun W l := by
    intro l
    have hlin : cfFun (W - W0) l = cfFun W l - cfFun W0 l := by
      have := (cfCLM l).map_sub W W0
      simpa [cfCLM] using this
    rw [hlin, hcf_W0 l]
    by_cases h0 : l = 0
    · subst h0
      have h0' := hW.1 0
      simp only [↓reduceIte, Nat.ofNat_pos]
      simpa [c] using sub_eq_zero.mpr h0'
    · simp only [h0, ↓reduceIte, sub_zero]
      by_cases hl : l < 7
      · simp only [hl, ↓reduceIte]
        have hl' := hW.1 ⟨l, hl⟩
        have hne : (⟨l, hl⟩ : Fin 7) ≠ 0 := fun h => h0 (congrArg Fin.val h)
        simpa [c, hne] using hl'
      · simp [hl]
  have hns_bd : ∀ t : I, |nsFun W t| ≤ 7 * ‖W‖ := by
    intro t
    have h1 := srcFun_lipschitz t (W t) 0
    rw [srcFun_zero, sub_zero, sub_zero] at h1
    have h2 : |W t| ≤ ‖W‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm W t
    exact le_trans h1 (by linarith)
  have hns_meas : AEStronglyMeasurable (nsFun W) μ := (measurable_nsFun W).aestronglyMeasurable
  obtain ⟨hsum_ns, hbes_ns⟩ := bessel_summable hns_meas (7 * ‖W‖) hns_bd
  have hparseval := parseval_continuous (W - W0)
  have hsum_diff : Summable (fun l => (cfFun (W - W0) l) ^ 2) :=
    (bessel_summable (W - W0).continuous.aestronglyMeasurable ‖W - W0‖
      (fun t => by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (W - W0) t)).1
  have hdiff_L2_le : ∫ t, ((W - W0) t) ^ 2 ∂μ ≤ (1 / 64 : ℝ) * ∫ t, (nsFun W t) ^ 2 ∂μ := by
    rw [← hparseval]
    have hterm : ∀ l : ℕ, (cfFun (W - W0) l) ^ 2 ≤ (1 / 64 : ℝ) * (cfFun (nsFun W) l) ^ 2 := by
      intro l
      rw [hcf_diff l]
      split_ifs with hl
      · rw [zero_pow (by norm_num)]; positivity
      · push Not at hl
        have hEq := hW.2 l hl
        have hl8 : (8 : ℝ) ≤ (l : ℝ) + 1 := by
          have : (7 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
          linarith
        have hsq : ((l : ℝ) + 1) ^ 2 * (cfFun W l) ^ 2 = (cfFun (nsFun W) l) ^ 2 := by
          rw [← mul_pow, hEq]
        have h64 : (64 : ℝ) * (cfFun W l) ^ 2 ≤ (cfFun (nsFun W) l) ^ 2 := by
          rw [← hsq]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        linarith
    calc ∑' l, (cfFun (W - W0) l) ^ 2
        ≤ ∑' l, (1 / 64 : ℝ) * (cfFun (nsFun W) l) ^ 2 :=
          hsum_diff.tsum_le_tsum hterm (hsum_ns.mul_left _)
      _ = (1 / 64 : ℝ) * ∑' l, (cfFun (nsFun W) l) ^ 2 := tsum_mul_left
      _ ≤ (1 / 64 : ℝ) * ∫ t, (nsFun W t) ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_left hbes_ns (by norm_num)
  let N_ns : ℝ := √(∫ t, (nsFun W t) ^ 2 ∂μ)
  let N_diff : ℝ := √(∫ t, ((W - W0) t) ^ 2 ∂μ)
  have hN_ns_nn : 0 ≤ N_ns := Real.sqrt_nonneg _
  have hN_diff_nn : 0 ≤ N_diff := Real.sqrt_nonneg _
  have hint_ns2 : Integrable (fun t => (nsFun W t) ^ 2) μ := by
    refine integrable_of_bounded_measurable (hns_meas.pow 2) ((7 * ‖W‖) ^ 2) fun t => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    have hb := hns_bd t
    nlinarith [sq_abs (nsFun W t), abs_nonneg (nsFun W t), norm_nonneg W]
  have hint_diff2 : Integrable (fun t => ((W - W0) t) ^ 2) μ :=
    ((W - W0).continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_diff1 : Integrable (fun t => |(W - W0) t|) μ :=
    ((W - W0).continuous.abs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff_L1 : ∫ t, |(W - W0) t| ∂μ ≤ N_diff := by
    have hcs : (∫ t, |(W - W0) t| ∂μ) ^ 2 ≤ ∫ t, ((W - W0) t) ^ 2 ∂μ := by
      let r0 : ℝ := ∫ t, |(W - W0) t| ∂μ
      have hq : 0 ≤ ∫ t, (|(W - W0) t| - r0) ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
      have hexp : (fun t => (|(W - W0) t| - r0) ^ 2) =
          fun t => (((W - W0) t) ^ 2 - (2 * r0) * |(W - W0) t|) + r0 ^ 2 := by
        funext t
        have := sq_abs ((W - W0) t)
        nlinarith
      have hint_sub : Integrable (fun t => ((W - W0) t) ^ 2 - (2 * r0) * |(W - W0) t|) μ :=
        hint_diff2.sub (hint_diff1.const_mul (2 * r0))
      have hadd : ∫ t, ((((W - W0) t) ^ 2 - (2 * r0) * |(W - W0) t|) + r0 ^ 2) ∂μ =
          (∫ t, (((W - W0) t) ^ 2 - (2 * r0) * |(W - W0) t|) ∂μ) + ∫ _t : I, r0 ^ 2 ∂μ :=
        integral_add hint_sub (integrable_const (r0 ^ 2))
      have hsub : ∫ t, (((W - W0) t) ^ 2 - (2 * r0) * |(W - W0) t|) ∂μ =
          (∫ t, ((W - W0) t) ^ 2 ∂μ) - ∫ t, (2 * r0) * |(W - W0) t| ∂μ :=
        integral_sub hint_diff2 (hint_diff1.const_mul (2 * r0))
      have hmul : ∫ t, (2 * r0) * |(W - W0) t| ∂μ = (2 * r0) * ∫ t, |(W - W0) t| ∂μ :=
        integral_const_mul (2 * r0) _
      rw [hexp, hadd, hsub, hmul] at hq
      simp only [integral_const, probReal_univ, one_smul] at hq
      dsimp only [r0] at hq
      nlinarith
    have hsq_eq : N_diff ^ 2 = ∫ t, ((W - W0) t) ^ 2 ∂μ :=
      Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))
    nlinarith [integral_nonneg (μ := μ) (fun t => abs_nonneg ((W - W0) t))]
  have hns_L2_tri : N_ns ≤ 5 / 512 + 7 * N_diff := by
    have hpt : ∀ t : I, (nsFun W t) ^ 2 ≤ (5 / 512 + 7 * |(W - W0) t|) ^ 2 := by
      intro t
      have h1 := srcFun_lipschitz t (W t) (1 / 8)
      have h2 := srcFun_const_eighth_bound t
      have h3 : |nsFun W t| ≤ 5 / 512 + 7 * |(W - W0) t| := by
        calc |nsFun W t| = |(srcFun t (W t) - srcFun t (1 / 8)) + srcFun t (1 / 8)| := by
              dsimp only [nsFun]; ring_nf
          _ ≤ |srcFun t (W t) - srcFun t (1 / 8)| + |srcFun t (1 / 8)| := abs_add_le _ _
          _ ≤ 7 * |W t - 1 / 8| + 5 / 512 := by
              rw [abs_of_nonneg h2.1]; linarith
          _ = 5 / 512 + 7 * |(W - W0) t| := by simp [W0]; ring
      nlinarith [sq_abs (nsFun W t), abs_nonneg (nsFun W t)]
    have hexp : (fun t => (5 / 512 + 7 * |(W - W0) t|) ^ 2) =
        fun t => ((5 / 512 : ℝ) ^ 2 + (70 / 512 : ℝ) * |(W - W0) t|) + (49 : ℝ) * ((W - W0) t) ^ 2 := by
      funext t
      have := sq_abs ((W - W0) t)
      nlinarith
    have hiA : Integrable (fun t : I => (5 / 512 : ℝ) ^ 2 + (70 / 512 : ℝ) * |(W - W0) t|) μ :=
      (integrable_const _).add (hint_diff1.const_mul _)
    have hiB : Integrable (fun t : I => (49 : ℝ) * ((W - W0) t) ^ 2) μ :=
      hint_diff2.const_mul _
    have hint_rhs : Integrable (fun t => (5 / 512 + 7 * |(W - W0) t|) ^ 2) μ := by
      rw [hexp]
      exact hiA.add hiB
    have hint_le := integral_mono hint_ns2 hint_rhs hpt
    have hadd1 : ∫ t, (((5 / 512 : ℝ) ^ 2 + (70 / 512 : ℝ) * |(W - W0) t|) + (49 : ℝ) * ((W - W0) t) ^ 2) ∂μ =
        (∫ t, ((5 / 512 : ℝ) ^ 2 + (70 / 512 : ℝ) * |(W - W0) t|) ∂μ) +
          ∫ t, (49 : ℝ) * ((W - W0) t) ^ 2 ∂μ :=
      integral_add hiA hiB
    have hadd2 : ∫ t, ((5 / 512 : ℝ) ^ 2 + (70 / 512 : ℝ) * |(W - W0) t|) ∂μ =
        (∫ _t : I, (5 / 512 : ℝ) ^ 2 ∂μ) + ∫ t, (70 / 512 : ℝ) * |(W - W0) t| ∂μ :=
      integral_add (integrable_const ((5 / 512 : ℝ) ^ 2)) (hint_diff1.const_mul (70 / 512 : ℝ))
    have hmul1 : ∫ t, (70 / 512 : ℝ) * |(W - W0) t| ∂μ = (70 / 512 : ℝ) * ∫ t, |(W - W0) t| ∂μ :=
      integral_const_mul _ _
    have hmul2 : ∫ t, (49 : ℝ) * ((W - W0) t) ^ 2 ∂μ = (49 : ℝ) * ∫ t, ((W - W0) t) ^ 2 ∂μ :=
      integral_const_mul _ _
    rw [hexp, hadd1, hadd2, hmul1, hmul2] at hint_le
    simp only [integral_const, probReal_univ, one_smul] at hint_le
    have hsq_ns : N_ns ^ 2 = ∫ t, (nsFun W t) ^ 2 ∂μ :=
      Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))
    have hsq_diff : N_diff ^ 2 = ∫ t, ((W - W0) t) ^ 2 ∂μ :=
      Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))
    nlinarith
  have hN_diff_le : N_diff ≤ (1 / 8 : ℝ) * N_ns := by
    have hsq_ns : N_ns ^ 2 = ∫ t, (nsFun W t) ^ 2 ∂μ :=
      Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))
    have hsq_diff : N_diff ^ 2 = ∫ t, ((W - W0) t) ^ 2 ∂μ :=
      Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))
    nlinarith
  have hN_ns_le : N_ns ≤ 5 / 64 := by linarith
  have hns_L2_bound : ∫ t, (nsFun W t) ^ 2 ∂μ ≤ 25 / 4096 := by
    have hsq_ns : N_ns ^ 2 = ∫ t, (nsFun W t) ^ 2 ∂μ :=
      Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))
    nlinarith
  have htsum_ns_le : (∑' l, (cfFun (nsFun W) l) ^ 2) ≤ 25 / 4096 :=
    le_trans hbes_ns hns_L2_bound
  let x : ℕ → ℝ := cfFun W
  let S : ℕ → ℝ := fun l => ((l : ℝ) + 1) * (x l) ^ 2
  let Q : ℕ → ℝ := fun l => ((l : ℝ) + 1) ^ 2 * (x l) ^ 2
  have hx0 : x 0 = 1 / 8 := by simpa [x, c] using hW.1 0
  have hx_low : ∀ l : ℕ, 1 ≤ l → l < 7 → x l = 0 := by
    intro l hl1 hl7
    have h1 := hW.1 ⟨l, hl7⟩
    have hne : (⟨l, hl7⟩ : Fin 7) ≠ 0 := fun h => by
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    simpa [x, c, hne] using h1
  have hQ_high : ∀ l : ℕ, 7 ≤ l → Q l = (cfFun (nsFun W) l) ^ 2 := by
    intro l hl
    dsimp only [Q, x]
    rw [← mul_pow, hW.2 l hl]
  have hsum_Q : Summable Q := by
    rw [← summable_nat_add_iff 7]
    have heq : (fun n => Q (n + 7)) = fun n => (cfFun (nsFun W) (n + 7)) ^ 2 := by
      funext n; exact hQ_high (n + 7) (by omega)
    rw [heq]
    exact (summable_nat_add_iff 7).mpr hsum_ns
  have hsum_S : Summable S := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun l => ?_) hsum_Q
    dsimp only [S, Q]
    have h1 : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
    have h2 : (l : ℝ) + 1 ≤ ((l : ℝ) + 1) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg (x l))
  have hQ_tail_le : (∑' n : ℕ, Q (n + 7)) ≤ 25 / 4096 := by
    have heq : (fun n => Q (n + 7)) = fun n => (cfFun (nsFun W) (n + 7)) ^ 2 := by
      funext n; exact hQ_high (n + 7) (by omega)
    rw [heq]
    have hsplit := hsum_ns.sum_add_tsum_nat_add 7
    have hfin_nn : 0 ≤ ∑ l ∈ Finset.range 7, (cfFun (nsFun W) l) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  have hS_bound : (∑' l : ℕ, S l) ≤ 537 / 32768 := by
    rw [← hsum_S.sum_add_tsum_nat_add 7]
    have hfin : ∑ l ∈ Finset.range 7, S l = 1 / 64 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have h1 := hx_low 1 (by omega) (by omega)
      have h2 := hx_low 2 (by omega) (by omega)
      have h3 := hx_low 3 (by omega) (by omega)
      have h4 := hx_low 4 (by omega) (by omega)
      have h5 := hx_low 5 (by omega) (by omega)
      have h6 := hx_low 6 (by omega) (by omega)
      simp only [S, hx0, h1, h2, h3, h4, h5, h6]
      norm_num
    have htail : (∑' n : ℕ, S (n + 7)) ≤ (1 / 8 : ℝ) * (∑' n : ℕ, Q (n + 7)) := by
      rw [← tsum_mul_left]
      refine ((summable_nat_add_iff 7).mpr hsum_S).tsum_le_tsum (fun n => ?_)
        (((summable_nat_add_iff 7).mpr hsum_Q).mul_left _)
      dsimp only [S, Q]
      have hn : (8 : ℝ) ≤ ((n + 7 : ℕ) : ℝ) + 1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : ((n + 7 : ℕ) : ℝ) + 1 ≤ (1 / 8 : ℝ) * (((n + 7 : ℕ) : ℝ) + 1) ^ 2 := by nlinarith
      calc (((n + 7 : ℕ) : ℝ) + 1) * (x (n + 7)) ^ 2
          ≤ ((1 / 8 : ℝ) * (((n + 7 : ℕ) : ℝ) + 1) ^ 2) * (x (n + 7)) ^ 2 :=
            mul_le_mul_of_nonneg_right h2 (sq_nonneg (x (n + 7)))
        _ = (1 / 8 : ℝ) * ((((n + 7 : ℕ) : ℝ) + 1) ^ 2 * (x (n + 7)) ^ 2) := by ring
    linarith
  have hW_bound : (∑' l : ℕ, ((l : ℝ) + 1 - 467 / 128) * S l) ≤ -289 / 8192 := by
    let F : ℕ → ℝ := fun l => ((l : ℝ) + 1 - 467 / 128) * S l
    have hF_eq : F = fun l => Q l - (467 / 128 : ℝ) * S l := by
      funext l; dsimp only [F, Q, S]; ring
    have hsum_F : Summable F := by
      rw [hF_eq]
      exact hsum_Q.sub (hsum_S.mul_left _)
    change (∑' l : ℕ, F l) ≤ -289 / 8192
    rw [← hsum_F.sum_add_tsum_nat_add 7]
    have hfin : ∑ l ∈ Finset.range 7, F l = -339 / 8192 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have h1 := hx_low 1 (by omega) (by omega)
      have h2 := hx_low 2 (by omega) (by omega)
      have h3 := hx_low 3 (by omega) (by omega)
      have h4 := hx_low 4 (by omega) (by omega)
      have h5 := hx_low 5 (by omega) (by omega)
      have h6 := hx_low 6 (by omega) (by omega)
      simp only [F, S, hx0, h1, h2, h3, h4, h5, h6]
      norm_num
    have htail : (∑' n : ℕ, F (n + 7)) ≤ ∑' n : ℕ, Q (n + 7) := by
      refine ((summable_nat_add_iff 7).mpr hsum_F).tsum_le_tsum (fun n => ?_)
        ((summable_nat_add_iff 7).mpr hsum_Q)
      rw [hF_eq]
      have hSnn : 0 ≤ S (n + 7) := by dsimp only [S]; positivity
      linarith
    linarith
  have hres : cfFun (nsFun W) ((0 : Fin 7) : ℕ) / ((((0 : Fin 7) : ℕ) : ℝ) + 1) - c 0 ≠ 0 := by
    have h0sq : (cfFun (nsFun W) 0) ^ 2 ≤ 25 / 4096 := by
      have hle := hsum_ns.le_tsum 0 (fun _ _ => sq_nonneg _)
      exact le_trans hle htsum_ns_le
    have h0lt : cfFun (nsFun W) 0 < 1 / 8 := by nlinarith
    have hval : cfFun (nsFun W) ((0 : Fin 7) : ℕ) / ((((0 : Fin 7) : ℕ) : ℝ) + 1) - c 0 =
        cfFun (nsFun W) 0 - 1 / 8 := by
      simp only [Fin.val_zero, Nat.cast_zero, zero_add, div_one, c, ↓reduceIte]
    rw [hval]
    linarith
  exact ⟨hW, hsum_S, hsum_Q, hS_bound, hW_bound, hres⟩

end

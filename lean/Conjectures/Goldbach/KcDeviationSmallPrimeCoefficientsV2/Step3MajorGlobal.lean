import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.Step3Ramanujan
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.TrapezoidKernel
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.EnergySharp
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.TranslatedGrid
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.ShiftCorrCore

/-!
# Step 3A-2: Global Major-Arc Approximation `Jglobal`, Convolution, and Cross Fourier Coefficients

Provides:
1. `G0`, `Jlow`, `Jhigh`, `Jglobal`, `cQ0`, `arcModel_eq_Jlow_add_Jhigh`.
2. `Jlow_sub_Jglobal_l2_le`: `∫ ‖Jlow H Q0 - Jglobal H Q0‖^2 ≤ 500004 * Q0^3 * √H`.
3. `Jglobal_conv_trapKernel`: exact convolution of `Jglobal` with `trapKernel`.
4. `ramanujan_poly_cross_fourier_err`, `Jglobal_sq_fourier_coeff_err`, and
   `Jglobal_wheel_fourier_coeff_err`.
-/

namespace KcDeviationSpcV2

open scoped BigOperators
open Finset Complex Real MeasureTheory ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle AddCircle KcDeviation KcDev.SingularWheel

noncomputable section

/-! ### Auxiliary Finset Sum Continuity / Integrability on `AddCircle 1` -/

private lemma continuous_finset_sum_circle {ι E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] (s : Finset ι) (f : ι → AddCircle (1 : ℝ) → E)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : AddCircle (1 : ℝ) => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_haar {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → AddCircle (1 : ℝ) → E)
    (hf : ∀ i ∈ s, Integrable (f i) haarAddCircle) :
    Integrable (fun x : AddCircle (1 : ℝ) => ∑ i ∈ s, f i x) haarAddCircle := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (integrable_zero (AddCircle (1 : ℝ)) E haarAddCircle)
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_haar {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → AddCircle (1 : ℝ) → E)
    (hf : ∀ i ∈ s, Integrable (f i) haarAddCircle) :
    ∫ x : AddCircle (1 : ℝ), (∑ i ∈ s, f i x) ∂haarAddCircle =
      ∑ i ∈ s, ∫ x : AddCircle (1 : ℝ), f i x ∂haarAddCircle := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum_haar s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [MeasureTheory.integral_add h1 h2, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma abs_moebius_le_one (q : ℕ) : |(moebius q : ℝ)| ≤ 1 := by
  have h1 : ‖((moebius q : ℤ) : ℂ)‖ ≤ 1 := norm_moebius_le q
  rwa [Complex.norm_intCast] at h1

private lemma norm_fourier_eq_one (n : ℤ) (x : AddCircle (1 : ℝ)) : ‖fourier n x‖ = 1 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [fourier_coe_apply]
  have h : 2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ) / (1 : ℝ) =
      ((2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-! ### 1. `G0`, `Jlow`, `Jhigh`, `Jglobal`, and `L^2` Approximation -/

/-- The geometric damped kernel `G0 H x = ∑_{n ≥ 1} e^{-n/H} e(n x)` on `AddCircle 1`. -/
def G0 (H : ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  positiveFrequencySeries (fun n => if 1 ≤ n then ((Real.exp (-(n : ℝ) / H) : ℝ) : ℂ) else 0) x

/-- Low-denominator major-arc sum `J_{≤ Q0}`. -/
def Jlow (H : ℝ) (Q0 : ℕ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ i ∈ majorArcIndices Q0, arcTerm H (arcQ H) (majorProfile H) i x

/-- High-denominator major-arc sum `J_{> Q0}`. -/
def Jhigh (H : ℝ) (Q0 : ℕ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ i ∈ (majorArcIndices (arcQ H)).filter (fun i => Q0 < i.1),
    arcTerm H (arcQ H) (majorProfile H) i x

/-- Global low-denominator major-arc sum `J_{≤ Q0}^{global}`. -/
def Jglobal (H : ℝ) (Q0 : ℕ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ i ∈ majorArcIndices Q0,
    (((moebius i.1 : ℤ) : ℂ) / (i.1.totient : ℂ)) *
      G0 H (x - (arcCenter i : AddCircle (1 : ℝ)))

/-- Truncated Ramanujan coefficient `cQ0 Q0 n = ∑_{q ≤ Q0} (μ(q)/φ(q)) * c_q(n)`. -/
def cQ0 (Q0 n : ℕ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 Q0, (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) * ramSum q n

lemma arcModel_eq_Jlow_add_Jhigh {H : ℝ} {Q0 : ℕ} (hQ0 : Q0 ≤ arcQ H) (x : AddCircle (1 : ℝ)) :
    arcModel H (arcQ H) (arcQ H) (majorProfile H) x = Jlow H Q0 x + Jhigh H Q0 x := by
  unfold arcModel Jlow Jhigh
  have hsub : majorArcIndices Q0 = (majorArcIndices (arcQ H)).filter (fun i => i.1 ≤ Q0) := by
    ext i; simp only [Finset.mem_filter, mem_majorArcIndices]; omega
  rw [hsub]
  have hpart := (Finset.sum_filter_add_sum_filter_not (majorArcIndices (arcQ H)) (fun i => i.1 ≤ Q0)
    (fun i => arcTerm H (arcQ H) (majorProfile H) i x)).symm
  rw [hpart]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext i; simp only [Finset.mem_filter, not_le]

lemma G0_summable {H : ℝ} (hH : 0 < H) :
    Summable (fun n : ℕ => ‖if 1 ≤ n then ((Real.exp (-(n : ℝ) / H) : ℝ) : ℂ) else 0‖) := by
  have h1 := summable_exp_decay_complex hH (fun n => if 1 ≤ n then (1 : ℂ) else 0) (B := 1) (fun n => by
    split_ifs <;> simp <;> positivity)
  exact h1.norm.congr fun n => by
    split_ifs <;> simp [norm_mul, Complex.norm_real]

lemma G0_coe_eq_geom {H : ℝ} (hH : 0 < H) (u : ℝ) :
    let wu : ℂ := ((H : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ))
    G0 H (u : AddCircle (1 : ℝ)) = (1 - Complex.exp (-wu))⁻¹ - 1 := by
  intro wu
  have hnorm_r : ‖Complex.exp (-wu)‖ < 1 := by
    rw [Complex.norm_exp]
    have hre : (-wu).re = -H⁻¹ := by
      dsimp only [wu]; simp [Complex.sub_re, Complex.mul_re, Complex.inv_re, Complex.normSq_ofReal]
    rw [hre]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr hH))
  have hterm (n : ℕ) :
      ((Real.exp (-(n : ℝ) / H) : ℝ) : ℂ) * fourier (n : ℤ) (u : AddCircle (1 : ℝ)) =
      (Complex.exp (-wu)) ^ n := by
    rw [fourier_coe_apply, Complex.ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    dsimp only [wu]
    simp only [Complex.ofReal_one, div_one, Int.cast_natCast]
    push_cast; ring
  have hsum_all : Summable (fun n : ℕ => (Complex.exp (-wu)) ^ n) :=
    summable_geometric_of_norm_lt_one hnorm_r
  have hsplit : (∑' n : ℕ, if 1 ≤ n then (Complex.exp (-wu)) ^ n else 0) + 1 =
      ∑' n : ℕ, (Complex.exp (-wu)) ^ n := by
    rw [hsum_all.tsum_eq_zero_add]
    simp only [pow_zero]
    have htail : (∑' n : ℕ, if 1 ≤ n then (Complex.exp (-wu)) ^ n else 0) =
        ∑' n : ℕ, (Complex.exp (-wu)) ^ (n + 1) := by
      have hs : Summable (fun n : ℕ => if 1 ≤ n then (Complex.exp (-wu)) ^ n else 0) :=
        Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hnorm_r)
          (fun n => by
            split_ifs
            · rw [norm_pow]
            · rw [norm_zero]; exact pow_nonneg (norm_nonneg _) n)
      rw [hs.tsum_eq_zero_add]
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_add]
      exact tsum_congr fun n => by simp
    rw [htail]; ring
  unfold G0 positiveFrequencySeries
  have heq : (∑' n : ℕ, (if 1 ≤ n then ((Real.exp (-(n : ℝ) / H) : ℝ) : ℂ) else 0) *
        fourier (n : ℤ) (u : AddCircle (1 : ℝ))) =
      ∑' n : ℕ, if 1 ≤ n then (Complex.exp (-wu)) ^ n else 0 := by
    refine tsum_congr fun n => ?_
    split_ifs
    · exact hterm n
    · simp
  rw [heq, ← tsum_geometric_of_norm_lt_one hnorm_r]
  linear_combination hsplit

lemma norm_G0_sub_inv_w_le {H : ℝ} (hH : 3 ≤ H) {u : ℝ} (hu : |u| ≤ 1 / 2) :
    let wu : ℂ := ((H : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ))
    ‖G0 H (u : AddCircle (1 : ℝ)) - 1 / wu‖ ≤ 401 := by
  intro wu
  have hH0 : 0 < H := by linarith
  rw [G0_coe_eq_geom hH0 u]
  have h1 := norm_geom_model_diff_le (N := H) (q := 1) (a := 0) hH le_rfl (by linarith) (by omega)
    (by simpa using hu)
  simp only [Nat.cast_zero, zero_mul, neg_zero, Complex.exp_zero, Nat.cast_one, one_mul, one_div] at h1
  have hsplit : (1 - Complex.exp (-wu))⁻¹ - 1 - wu⁻¹ = ((1 - Complex.exp (-wu))⁻¹ - wu⁻¹) - 1 := by ring
  rw [one_div, hsplit]
  calc ‖((1 - Complex.exp (-wu))⁻¹ - wu⁻¹) - 1‖
      ≤ ‖(1 - Complex.exp (-wu))⁻¹ - wu⁻¹‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 400 + 1 := add_le_add h1 (by simp)
    _ = 401 := by norm_num

lemma norm_G0_le_inv_abs {H : ℝ} (hH : 3 ≤ H) {u : ℝ} (hu0 : u ≠ 0) (hu : |u| ≤ 1 / 2) :
    ‖G0 H (u : AddCircle (1 : ℝ))‖ ≤ 1 / (2 * |u|) + 401 := by
  let wu : ℂ := ((H : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ))
  have h1 := norm_G0_sub_inv_w_le hH hu
  have hwu_ge : 2 * |u| ≤ ‖wu‖ := by
    have him : |(wu).im| = 2 * Real.pi * |u| := by
      dsimp only [wu]
      simp [Complex.sub_im, Complex.mul_im, Complex.inv_im, Complex.normSq_ofReal, abs_mul,
        abs_of_pos Real.pi_pos]
    have hle := Complex.abs_im_le_norm wu
    rw [him] at hle
    nlinarith [Real.pi_gt_three, abs_nonneg u]
  have hinv_le : ‖(1 : ℂ) / wu‖ ≤ 1 / (2 * |u|) := by
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by positivity) hwu_ge
  have htri : ‖G0 H (u : AddCircle (1 : ℝ))‖ ≤ ‖G0 H (u : AddCircle (1 : ℝ)) - 1 / wu‖ + ‖(1 : ℂ) / wu‖ := by
    have : G0 H (u : AddCircle (1 : ℝ)) = (G0 H (u : AddCircle (1 : ℝ)) - 1 / wu) + 1 / wu := by ring
    conv_lhs => rw [this]
    exact norm_add_le _ _
  linarith

set_option maxHeartbeats 800000 in
/-- Single-arc `L^2` approximation between `arcTerm` (without `μ/φ` factor) and `G0`. -/
private lemma single_arc_sub_G0_l2_le {H : ℝ} (hH : 3 ≤ H) {i : ℕ × ℕ} (hi : i ∈ majorArcIndices (arcQ H)) :
    let δ := arcWidth H (arcQ H) i.1
    let g : AddCircle (1 : ℝ) → ℂ := fun x =>
      (if |arcCoordinate i x| ≤ δ then
        (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I)⁻¹ else 0) -
      G0 H (x - (arcCenter i : AddCircle (1 : ℝ)))
    ∫ x : AddCircle (1 : ℝ), ‖g x‖ ^ 2 ∂haarAddCircle ≤ 500004 * (i.1 : ℝ) * Real.sqrt H := by
  intro δ g
  have hH0 : 0 < H := by linarith
  obtain ⟨hq_pos, hqQ, _, _⟩ := mem_majorArcIndices.mp hi
  have hqR : (0 : ℝ) < (i.1 : ℝ) := by exact_mod_cast hq_pos
  have hδ_pos : 0 < δ := by
    dsimp only [δ, arcWidth]
    have hQ1 : (1 : ℝ) ≤ (arcQ H : ℝ) := by exact_mod_cast arcQ_ge_one hH
    positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp only [δ, arcWidth]
    have hQle : (arcQ H : ℝ) ≤ Real.sqrt (H / 3) := arcQ_le_sqrt hH
    have h1 : (arcQ H : ℝ) ≤ H / 2 := by
      have hsq : (Real.sqrt (H / 3)) ^ 2 ≤ (H / 2) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; nlinarith
      nlinarith [Real.sqrt_nonneg (H / 3)]
    have hq1 : (1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hq_pos
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hshift : ∫ x : AddCircle (1 : ℝ), ‖g x‖ ^ 2 ∂haarAddCircle =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ‖(if |u| ≤ δ then (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)⁻¹ else 0) -
          G0 H (u : AddCircle (1 : ℝ))‖ ^ 2 := by
    have h1 := MeasureTheory.integral_add_right_eq_self (μ := haarAddCircle)
      (fun x : AddCircle (1 : ℝ) => ‖g x‖ ^ 2) (arcCenter i : AddCircle (1 : ℝ))
    rw [← h1]
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    have hhaar := AddCircle.integral_preimage (T := (1 : ℝ)) (t := (-1 / 2 : ℝ))
      (fun x : AddCircle (1 : ℝ) => ‖g (x + (arcCenter i : AddCircle (1 : ℝ)))‖ ^ 2)
    rw [hvol] at hhaar
    have hhaar' : ∫ x : AddCircle (1 : ℝ), ‖g (x + (arcCenter i : AddCircle (1 : ℝ)))‖ ^ 2 ∂haarAddCircle =
        ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ‖g ((u : AddCircle (1 : ℝ)) + (arcCenter i : AddCircle (1 : ℝ)))‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
      simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using hhaar.symm
    rw [hhaar']
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    have hu_ioc : u ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
      rwa [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hu
    have hcoord : arcCoordinate i ((u : AddCircle (1 : ℝ)) + (arcCenter i : AddCircle (1 : ℝ))) = u := by
      unfold arcCoordinate
      rw [add_sub_cancel_right]
      have hmem : u ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1) := by
        simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using hu_ioc
      have heq := AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := (-1 / 2 : ℝ)) hmem
      exact congrArg Subtype.val heq
    dsimp only [g]
    rw [hcoord, add_sub_cancel_right]
  rw [hshift]
  let f_int : ℝ → ℝ := fun u =>
    ‖(if |u| ≤ δ then (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)⁻¹ else 0) -
      G0 H (u : AddCircle (1 : ℝ))‖ ^ 2
  have hG0_cont : Continuous (fun u : ℝ => G0 H (u : AddCircle (1 : ℝ))) :=
    (series_continuous (G0_summable hH0)).comp QuotientAddGroup.continuous_mk
  have hM_cont : Continuous (fun u : ℝ => (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)⁻¹) := by
    have hd : Continuous (fun u : ℝ => ((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I) :=
      continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    exact hd.inv₀ fun u => phase_den_ne hH0 u
  have hsplit_int : (∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f_int u) =
      (∫ u in (-1 / 2 : ℝ)..(-δ), f_int u) + (∫ u in (-δ)..δ, f_int u) + (∫ u in δ..(1 / 2 : ℝ), f_int u) := by
    have hInt_piece (a b : ℝ) : IntervalIntegrable f_int volume a b := by
      have hm : Measurable f_int := by
        dsimp only [f_int]
        have h1 : Measurable (fun u : ℝ => if |u| ≤ δ then
            (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)⁻¹ else 0) :=
          Measurable.ite (measurableSet_le measurable_abs measurable_const) hM_cont.measurable measurable_const
        exact ((h1.sub hG0_cont.measurable).norm).pow_const 2
      have hG0_bd : ∀ u : ℝ, ‖G0 H (u : AddCircle (1 : ℝ))‖ ≤ ∑' n : ℕ,
          ‖if 1 ≤ n then ((Real.exp (-(n : ℝ) / H) : ℝ) : ℂ) else 0‖ := fun u => by
        unfold G0 positiveFrequencySeries
        refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr fun n => ?_))
        · exact (G0_summable hH0).congr fun n => by rw [norm_mul, norm_fourier_eq_one, mul_one]
        · rw [norm_mul, norm_fourier_eq_one, mul_one]
      have hM_bd : ∀ u : ℝ, ‖(((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)⁻¹‖ ≤ H := fun u => by
        rw [norm_inv]
        have hre : H⁻¹ ≤ ‖((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖ := by
          have h1 := Complex.abs_re_le_norm (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)
          have hr : (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I).re = H⁻¹ := by
            simp [Complex.mul_re]
          rw [hr, abs_of_pos (inv_pos.mpr hH0)] at h1; exact h1
        have h1 := one_div_le_one_div_of_le (inv_pos.mpr hH0) hre
        simpa [one_div] using h1
      set B0 := H + ∑' n : ℕ, ‖if 1 ≤ n then ((Real.exp (-(n : ℝ) / H) : ℝ) : ℂ) else 0‖
      refine (IntervalIntegrable.mono_fun (intervalIntegrable_const (c := B0 ^ 2)) hm.aestronglyMeasurable ?_)
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      calc ‖(if |u| ≤ δ then (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)⁻¹ else 0) -
              G0 H (u : AddCircle (1 : ℝ))‖
          ≤ ‖if |u| ≤ δ then (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)⁻¹ else 0‖ +
            ‖G0 H (u : AddCircle (1 : ℝ))‖ := norm_sub_le _ _
        _ ≤ H + ∑' n : ℕ, ‖if 1 ≤ n then ((Real.exp (-(n : ℝ) / H) : ℝ) : ℂ) else 0‖ := by
            refine add_le_add ?_ (hG0_bd u)
            split_ifs
            · exact hM_bd u
            · rw [norm_zero]; exact hH0.le
    symm
    rw [intervalIntegral.integral_add_adjacent_intervals (hInt_piece (-1 / 2) (-δ)) (hInt_piece (-δ) δ),
      intervalIntegral.integral_add_adjacent_intervals (hInt_piece (-1 / 2) δ) (hInt_piece δ (1 / 2))]
  rw [hsplit_int]
  have hmid : (∫ u in (-δ)..δ, f_int u) ≤ 401 ^ 2 := by
    have hpt : ∀ u ∈ Set.Icc (-δ) δ, f_int u ≤ 401 ^ 2 := fun u hu => by
      have huδ : |u| ≤ δ := abs_le.mpr ⟨hu.1, hu.2⟩
      have hu_half : |u| ≤ 1 / 2 := huδ.trans hδ_le_half
      dsimp only [f_int]
      rw [ite_eq_left huδ, norm_sub_rev]
      have h1 := norm_G0_sub_inv_w_le hH hu_half
      dsimp only at h1
      have hwu_eq : (1 : ℂ) / ((H : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ)) =
          (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)⁻¹ := by
        rw [one_div]; congr 1; push_cast; ring
      rw [hwu_eq] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hInt : IntervalIntegrable f_int volume (-δ) δ := by
      have hcont_on : ContinuousOn f_int (Set.Icc (-δ) δ) := by
        have heq : Set.EqOn f_int (fun u => ‖(((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)⁻¹ -
            G0 H (u : AddCircle (1 : ℝ))‖ ^ 2) (Set.Icc (-δ) δ) := fun u hu => by
          dsimp only [f_int]; rw [ite_eq_left (abs_le.mpr ⟨hu.1, hu.2⟩)]
        exact ((hM_cont.sub hG0_cont).norm.pow 2).continuousOn.congr heq
      exact hcont_on.intervalIntegrable_of_Icc (by linarith)
    calc (∫ u in (-δ)..δ, f_int u) ≤ ∫ _u in (-δ)..δ, (401 : ℝ) ^ 2 :=
          intervalIntegral.integral_mono_on (by linarith) hInt intervalIntegrable_const hpt
      _ = (δ - -δ) * 401 ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 1 * 401 ^ 2 := by nlinarith
      _ = 401 ^ 2 := one_mul _
  have houter_bound (u : ℝ) (hu_gt : δ < |u|) (hu_le : |u| ≤ 1 / 2) :
      f_int u ≤ 1 / (2 * u ^ 2) + 2 * 401 ^ 2 := by
    dsimp only [f_int]
    rw [ite_eq_right (not_le.mpr hu_gt), zero_sub, norm_neg]
    have hu0 : u ≠ 0 := by intro h; rw [h, abs_zero] at hu_gt; linarith
    have h1 := norm_G0_le_inv_abs hH hu0 hu_le
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h2 : (1 / (2 * |u|) + 401) ^ 2 ≤ 2 * (1 / (2 * |u|)) ^ 2 + 2 * 401 ^ 2 := by
      nlinarith [sq_nonneg (1 / (2 * |u|) - 401)]
    have h3 : 2 * (1 / (2 * |u|)) ^ 2 = 1 / (2 * u ^ 2) := by
      rw [one_div_pow, mul_pow, sq_abs]; field_simp [hu0]
    linarith
  have hcont_inv2 : ContinuousOn (fun u : ℝ => (1 : ℝ) / (2 * u ^ 2)) (Set.Icc δ (1 / 2 : ℝ)) := by
    refine continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2)) fun u hu => ?_
    have hu0 : u ≠ 0 := by linarith [hu.1]
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hu0)
  have hinv_sq_int : (∫ u in δ..(1 / 2 : ℝ), (1 : ℝ) / (2 * u ^ 2)) = 1 / (2 * δ) - 1 := by
    have hderiv : ∀ u ∈ Set.uIcc δ (1 / 2 : ℝ),
        HasDerivAt (fun t : ℝ => -(1 / (2 * t))) (1 / (2 * u ^ 2)) u := fun u hu => by
      rw [Set.uIcc_of_le hδ_le_half] at hu
      have hu0 : u ≠ 0 := by linarith [hu.1]
      have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu0
      have h2 := h1.const_mul (-(1 / 2 : ℝ))
      convert h2 using 1
      · ext t; field_simp
      · field_simp [hu0]
    have hInt : IntervalIntegrable (fun u : ℝ => (1 : ℝ) / (2 * u ^ 2)) volume δ (1 / 2 : ℝ) :=
      hcont_inv2.intervalIntegrable_of_Icc hδ_le_half
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt]
    field_simp [hδ_pos.ne']
    ring
  have hright : (∫ u in δ..(1 / 2 : ℝ), f_int u) ≤ 1 / (2 * δ) + 401 ^ 2 := by
    have hInt1 : IntervalIntegrable (fun u : ℝ => (1 : ℝ) / (2 * u ^ 2)) volume δ (1 / 2) :=
      hcont_inv2.intervalIntegrable_of_Icc hδ_le_half
    have hInt_f : IntervalIntegrable f_int volume δ (1 / 2) := by
      have h1 : IntervalIntegrable (fun u : ℝ => ‖G0 H (u : AddCircle (1 : ℝ))‖ ^ 2) volume δ (1 / 2) :=
        (hG0_cont.norm.pow 2).intervalIntegrable _ _
      refine h1.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      rw [Set.uIoc_of_le hδ_le_half] at hu
      dsimp only [f_int]
      rw [ite_eq_right (by rw [abs_of_pos (by linarith [hu.1])]; linarith [hu.1]), zero_sub, norm_neg]
    have hmono : (∫ u in δ..(1 / 2 : ℝ), f_int u) ≤ ∫ u in δ..(1 / 2 : ℝ), (1 / (2 * u ^ 2) + 2 * 401 ^ 2) := by
      rw [intervalIntegral.integral_of_le hδ_le_half, intervalIntegral.integral_of_le hδ_le_half]
      refine MeasureTheory.integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_le_half).mp hInt_f)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_le_half).mp (hInt1.add intervalIntegrable_const)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact houter_bound u (by rw [abs_of_pos (by linarith [hu.1])]; exact hu.1)
        (by rw [abs_of_pos (by linarith [hu.1])]; exact hu.2)
    rw [intervalIntegral.integral_add hInt1 intervalIntegrable_const, hinv_sq_int,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    nlinarith
  have hleft : (∫ u in (-1 / 2 : ℝ)..(-δ), f_int u) ≤ 1 / (2 * δ) + 401 ^ 2 := by
    have hcomp : (∫ u in (-1 / 2 : ℝ)..(-δ), f_int u) = ∫ u in δ..(1 / 2 : ℝ), f_int (-u) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]
      exact (intervalIntegral.integral_comp_neg f_int (a := δ) (b := (1 / 2 : ℝ))).symm
    rw [hcomp]
    have hInt1 : IntervalIntegrable (fun u : ℝ => (1 : ℝ) / (2 * u ^ 2)) volume δ (1 / 2) :=
      hcont_inv2.intervalIntegrable_of_Icc hδ_le_half
    have hInt_f : IntervalIntegrable (fun u => f_int (-u)) volume δ (1 / 2) := by
      have h1 : IntervalIntegrable (fun u : ℝ => ‖G0 H ((-u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) volume δ (1 / 2) :=
        ((hG0_cont.comp continuous_neg).norm.pow 2).intervalIntegrable _ _
      refine h1.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      rw [Set.uIoc_of_le hδ_le_half] at hu
      dsimp only [f_int]
      rw [abs_neg, ite_eq_right (by rw [abs_of_pos (by linarith [hu.1])]; linarith [hu.1]), zero_sub, norm_neg]
    have hmono : (∫ u in δ..(1 / 2 : ℝ), f_int (-u)) ≤ ∫ u in δ..(1 / 2 : ℝ), (1 / (2 * u ^ 2) + 2 * 401 ^ 2) := by
      rw [intervalIntegral.integral_of_le hδ_le_half, intervalIntegral.integral_of_le hδ_le_half]
      refine MeasureTheory.integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_le_half).mp hInt_f)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_le_half).mp (hInt1.add intervalIntegrable_const)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have h1 := houter_bound (-u) (by rw [abs_neg, abs_of_pos (by linarith [hu.1])]; exact hu.1)
        (by rw [abs_neg, abs_of_pos (by linarith [hu.1])]; exact hu.2)
      simpa [neg_sq] using h1
    rw [intervalIntegral.integral_add hInt1 intervalIntegrable_const, hinv_sq_int,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    nlinarith
  have hinv_δ : 1 / δ ≤ 4 * (i.1 : ℝ) * Real.sqrt H := by
    dsimp only [δ, arcWidth]
    have hQlb : Real.sqrt (H / 3) / 2 ≤ (arcQ H : ℝ) := sqrt_div_two_le_arcQ hH
    have hQpos : 0 < (arcQ H : ℝ) := by exact_mod_cast arcQ_ge_one hH
    have hsqrt_rel : Real.sqrt H / 4 ≤ (arcQ H : ℝ) := by
      have h1 : Real.sqrt H / 2 ≤ Real.sqrt (H / 3) := by
        have hsq : (Real.sqrt H / 2) ^ 2 ≤ (Real.sqrt (H / 3)) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hH0.le, Real.sq_sqrt (by linarith)]; linarith
        nlinarith [Real.sqrt_nonneg H, Real.sqrt_nonneg (H / 3)]
      linarith
    rw [one_div_div, div_le_iff₀ hQpos]
    calc (i.1 : ℝ) * H = (i.1 : ℝ) * (Real.sqrt H * Real.sqrt H) := by rw [Real.mul_self_sqrt hH0.le]
      _ = 4 * (i.1 : ℝ) * Real.sqrt H * (Real.sqrt H / 4) := by ring
      _ ≤ 4 * (i.1 : ℝ) * Real.sqrt H * (arcQ H : ℝ) := by gcongr
  have h1_le : (1 : ℝ) ≤ (i.1 : ℝ) * Real.sqrt H := by
    have hq1 : (1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hq_pos
    have hs1 : (1 : ℝ) ≤ Real.sqrt H := by
      rw [Real.le_sqrt zero_le_one hH0.le]; linarith
    nlinarith
  linarith [show 1 / (2 * δ) + 1 / (2 * δ) = 1 / δ by ring]

set_option maxHeartbeats 800000 in
/-- Global `L^2` approximation of `Jlow H Q0` by `Jglobal H Q0`. -/
theorem Jlow_sub_Jglobal_l2_le {H : ℝ} (hH : 3 ≤ H) {Q0 : ℕ} (hQ0_pos : 1 ≤ Q0) (hQ0 : Q0 ≤ arcQ H) :
    ∫ x : AddCircle (1 : ℝ), ‖Jlow H Q0 x - Jglobal H Q0 x‖ ^ 2 ∂haarAddCircle ≤
      500004 * (Q0 : ℝ) ^ 3 * Real.sqrt H := by
  have hH0 : 0 < H := by linarith
  let δfn : (ℕ × ℕ) → AddCircle (1 : ℝ) → ℂ := fun i x =>
    (if |arcCoordinate i x| ≤ arcWidth H (arcQ H) i.1 then
      (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I)⁻¹ else 0) -
    G0 H (x - (arcCenter i : AddCircle (1 : ℝ)))
  have hdiff_eq (x : AddCircle (1 : ℝ)) :
      Jlow H Q0 x - Jglobal H Q0 x =
      ∑ i ∈ majorArcIndices Q0, (((moebius i.1 : ℤ) : ℂ) / (i.1.totient : ℂ)) * δfn i x := by
    unfold Jlow Jglobal
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold arcTerm majorProfile
    dsimp only [δfn]
    split_ifs <;> simp [div_eq_mul_inv] <;> ring
  have hsum_w : (∑ i ∈ majorArcIndices Q0, (1 : ℝ) / (i.1.totient : ℝ)) = (Q0 : ℝ) := by
    have hsplit : majorArcIndices Q0 =
        (Finset.Icc 1 Q0).biUnion (fun q => ((Finset.range q).filter (fun a => a.Coprime q)).image (fun a => (q, a))) := by
      ext ⟨q, a⟩
      simp only [mem_majorArcIndices, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
        Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hq1, hqQ, haq, hcop⟩
        exact ⟨q, ⟨hq1, hqQ⟩, a, ⟨haq, hcop⟩, rfl⟩
      · rintro ⟨q', ⟨hq1, hqQ⟩, a', ⟨haq, hcop⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨hq1, hqQ, haq, hcop⟩
    rw [hsplit, Finset.sum_biUnion]
    · have hinner (q : ℕ) (hq : q ∈ Finset.Icc 1 Q0) :
          (∑ i ∈ ((Finset.range q).filter (fun a => a.Coprime q)).image (fun a => (q, a)),
            (1 : ℝ) / (i.1.totient : ℝ)) = 1 := by
        rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
        dsimp only
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc : ((Finset.range q).filter (fun a => a.Coprime q)).card = q.totient := by
          rw [Nat.totient_eq_card_coprime]
          refine Finset.card_bij (fun a _ => a)
            (fun a ha => by simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢; exact ⟨ha.1, ha.2.symm⟩)
            (fun _ _ _ _ h => h)
            (fun a ha => by simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢; exact ⟨a, ⟨ha.1, ha.2.symm⟩, rfl⟩)
        rw [hc]
        have hqp : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Finset.mem_Icc.mp hq).1
        field_simp [hqp.ne']
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    · intro q1 _ q2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨a2, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hpt (x : AddCircle (1 : ℝ)) :
      ‖Jlow H Q0 x - Jglobal H Q0 x‖ ^ 2 ≤
      (Q0 : ℝ) * ∑ i ∈ majorArcIndices Q0, (1 / (i.1.totient : ℝ)) * ‖δfn i x‖ ^ 2 := by
    rw [hdiff_eq x]
    have hnorm_le : ‖∑ i ∈ majorArcIndices Q0, (((moebius i.1 : ℤ) : ℂ) / (i.1.totient : ℂ)) * δfn i x‖ ≤
        ∑ i ∈ majorArcIndices Q0, (1 / Real.sqrt (i.1.totient : ℝ)) * (‖δfn i x‖ / Real.sqrt (i.1.totient : ℝ)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have hφ_pos : (0 : ℝ) < (i.1.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (mem_majorArcIndices.mp hi).1
      rw [norm_mul, norm_div, Complex.norm_intCast, Complex.norm_natCast]
      have hmu_le : |(moebius i.1 : ℝ)| ≤ 1 := abs_moebius_le_one i.1
      have hsq : 1 / Real.sqrt (i.1.totient : ℝ) * (‖δfn i x‖ / Real.sqrt (i.1.totient : ℝ)) =
          (1 / (i.1.totient : ℝ)) * ‖δfn i x‖ := by
        have hs : Real.sqrt (i.1.totient : ℝ) * Real.sqrt (i.1.totient : ℝ) = (i.1.totient : ℝ) :=
          Real.mul_self_sqrt hφ_pos.le
        field_simp [(Real.sqrt_pos.mpr hφ_pos).ne']
        rw [Real.sq_sqrt hφ_pos.le]; ring
      rw [hsq]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmu_le hφ_pos.le) (norm_nonneg _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (majorArcIndices Q0)
      (fun i => 1 / Real.sqrt (i.1.totient : ℝ))
      (fun i => ‖δfn i x‖ / Real.sqrt (i.1.totient : ℝ))
    have h1 : (∑ i ∈ majorArcIndices Q0, (1 / Real.sqrt (i.1.totient : ℝ)) ^ 2) = (Q0 : ℝ) := by
      rw [← hsum_w]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hφ_pos : (0 : ℝ) < (i.1.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (mem_majorArcIndices.mp hi).1
      rw [div_pow, one_pow, Real.sq_sqrt hφ_pos.le]
    have h2 : (∑ i ∈ majorArcIndices Q0, (‖δfn i x‖ / Real.sqrt (i.1.totient : ℝ)) ^ 2) =
        ∑ i ∈ majorArcIndices Q0, (1 / (i.1.totient : ℝ)) * ‖δfn i x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hφ_pos : (0 : ℝ) < (i.1.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (mem_majorArcIndices.mp hi).1
      rw [div_pow, Real.sq_sqrt hφ_pos.le]; ring
    rw [h1, h2] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs
  have hδ_int (i : ℕ × ℕ) (hi : i ∈ majorArcIndices Q0) :
      Integrable (fun x : AddCircle (1 : ℝ) => ‖δfn i x‖ ^ 2) haarAddCircle := by
    have hG0_c : Continuous (fun x : AddCircle (1 : ℝ) => G0 H (x - (arcCenter i : AddCircle (1 : ℝ)))) :=
      (series_continuous (G0_summable hH0)).comp (continuous_id.sub continuous_const)
    have hmeas_c : Measurable (arcCoordinate i) := by
      unfold arcCoordinate
      haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc (1 : ℝ) (-1 / 2)).measurable.comp
        (measurable_id.sub measurable_const))
    have hmeas_M : Measurable (fun x : AddCircle (1 : ℝ) =>
        if |arcCoordinate i x| ≤ arcWidth H (arcQ H) i.1 then
          (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I)⁻¹ else 0) :=
      Measurable.ite (measurableSet_le (measurable_abs.comp hmeas_c) measurable_const)
        (((continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).inv₀
          (phase_den_ne hH0)).measurable.comp hmeas_c) measurable_const
    have hmeas : Measurable (fun x : AddCircle (1 : ℝ) => ‖δfn i x‖ ^ 2) :=
      ((hmeas_M.sub hG0_c.measurable).norm).pow_const 2
    obtain ⟨BG, hBG⟩ := isCompact_univ.exists_bound_of_continuousOn hG0_c.continuousOn
    refine (integrable_const ((H + max BG 0) ^ 2)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖δfn i x‖ ≤ ‖if |arcCoordinate i x| ≤ arcWidth H (arcQ H) i.1 then
            (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I)⁻¹ else 0‖ +
          ‖G0 H (x - (arcCenter i : AddCircle (1 : ℝ)))‖ := norm_sub_le _ _
      _ ≤ H + max BG 0 := by
          refine add_le_add ?_ ((hBG x (Set.mem_univ x)).trans (le_max_left _ _))
          split_ifs
          · rw [norm_inv]
            have hre : H⁻¹ ≤ ‖((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I‖ := by
              have h1 := Complex.abs_re_le_norm (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I)
              have hr : (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I).re = H⁻¹ := by
                simp [Complex.mul_re]
              rw [hr, abs_of_pos (inv_pos.mpr hH0)] at h1; exact h1
            simpa [one_div] using one_div_le_one_div_of_le (inv_pos.mpr hH0) hre
          · rw [norm_zero]; exact hH0.le
  have hrhs_int : Integrable (fun x : AddCircle (1 : ℝ) =>
      (Q0 : ℝ) * ∑ i ∈ majorArcIndices Q0, (1 / (i.1.totient : ℝ)) * ‖δfn i x‖ ^ 2) haarAddCircle :=
    (integrable_finset_sum_haar _ _ fun i hi => (hδ_int i hi).const_mul _).const_mul _
  have hlhs_meas : Measurable (fun x : AddCircle (1 : ℝ) => ‖Jlow H Q0 x - Jglobal H Q0 x‖ ^ 2) := by
    have h1 : Measurable (Jlow H Q0) := by
      unfold Jlow; exact measurable_arcModel_majorProfile hH0 (arcQ H) Q0
    have h2 : Continuous (Jglobal H Q0) := by
      unfold Jglobal
      exact continuous_finset_sum_circle _ _ fun i _ => continuous_const.mul
        ((series_continuous (G0_summable hH0)).comp (continuous_id.sub continuous_const))
    exact ((h1.sub h2.measurable).norm).pow_const 2
  have hlhs_int : Integrable (fun x : AddCircle (1 : ℝ) => ‖Jlow H Q0 x - Jglobal H Q0 x‖ ^ 2) haarAddCircle :=
    hrhs_int.mono' hlhs_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt x)
  calc ∫ x : AddCircle (1 : ℝ), ‖Jlow H Q0 x - Jglobal H Q0 x‖ ^ 2 ∂haarAddCircle
      ≤ ∫ x : AddCircle (1 : ℝ),
          ((Q0 : ℝ) * ∑ i ∈ majorArcIndices Q0, (1 / (i.1.totient : ℝ)) * ‖δfn i x‖ ^ 2) ∂haarAddCircle :=
        MeasureTheory.integral_mono hlhs_int hrhs_int hpt
    _ = (Q0 : ℝ) * ∑ i ∈ majorArcIndices Q0,
          (1 / (i.1.totient : ℝ)) * ∫ x : AddCircle (1 : ℝ), ‖δfn i x‖ ^ 2 ∂haarAddCircle := by
        rw [MeasureTheory.integral_const_mul,
          integral_finset_sum_haar _ _ (fun i hi => (hδ_int i hi).const_mul _)]
        congr 1; refine Finset.sum_congr rfl fun i _ => MeasureTheory.integral_const_mul _ _
    _ ≤ (Q0 : ℝ) * ∑ i ∈ majorArcIndices Q0,
          (1 / (i.1.totient : ℝ)) * (500004 * (i.1 : ℝ) * Real.sqrt H) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (Nat.cast_nonneg _)
        have hiQ : i ∈ majorArcIndices (arcQ H) := by
          obtain ⟨h1, h2, h3, h4⟩ := mem_majorArcIndices.mp hi
          exact mem_majorArcIndices.mpr ⟨h1, h2.trans hQ0, h3, h4⟩
        exact mul_le_mul_of_nonneg_left (single_arc_sub_G0_l2_le hH hiQ) (by positivity)
    _ ≤ (Q0 : ℝ) * ∑ i ∈ majorArcIndices Q0,
          (1 / (i.1.totient : ℝ)) * (500004 * (Q0 : ℝ) * Real.sqrt H) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (Nat.cast_nonneg _)
        have hi_le : (i.1 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast (mem_majorArcIndices.mp hi).2.1
        gcongr
    _ = 500004 * (Q0 : ℝ) ^ 3 * Real.sqrt H := by
        rw [← Finset.sum_mul, hsum_w]; ring

/-! ### 2. Convolution of `Jglobal` with `trapKernel` and Cross Fourier Coefficients -/

set_option maxHeartbeats 600000 in
lemma Jglobal_eq_positiveFrequencySeries {H : ℝ} (hH : 0 < H) (Q0 : ℕ) (x : AddCircle (1 : ℝ)) :
    Jglobal H Q0 x =
      positiveFrequencySeries
        (fun n => if 1 ≤ n then cQ0 Q0 n * ((Real.exp (-(n : ℝ) / H) : ℝ) : ℂ) else 0) x := by
  unfold Jglobal G0 positiveFrequencySeries
  have hshift (i : ℕ × ℕ) :
      (((moebius i.1 : ℤ) : ℂ) / (i.1.totient : ℂ)) *
        ∑' n : ℕ, (if 1 ≤ n then ((Real.exp (-(n : ℝ) / H) : ℝ) : ℂ) else 0) *
          fourier (n : ℤ) (x - (arcCenter i : AddCircle (1 : ℝ))) =
      ∑' n : ℕ, (if 1 ≤ n then
        ((((moebius i.1 : ℤ) : ℂ) / (i.1.totient : ℂ)) * eC (-(n : ℝ) * arcCenter i)) *
          ((Real.exp (-(n : ℝ) / H) : ℝ) : ℂ) else 0) * fourier (n : ℤ) x := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    split_ifs
    · have hfs : fourier (n : ℤ) (x - (arcCenter i : AddCircle (1 : ℝ))) =
          eC (-(n : ℝ) * arcCenter i) * fourier (n : ℤ) x := by
        obtain ⟨xR, rfl⟩ := QuotientAddGroup.mk_surjective x
        rw [← AddCircle.coe_sub, fourier_coe_apply, fourier_coe_apply]
        unfold eC; rw [← Complex.exp_add]; congr 1
        simp only [Complex.ofReal_one, div_one, Int.cast_natCast]; push_cast; ring
      rw [hfs]; ring
    · simp
  simp_rw [hshift]
  have hsumm (i : ℕ × ℕ) : Summable (fun n : ℕ =>
      (if 1 ≤ n then ((((moebius i.1 : ℤ) : ℂ) / (i.1.totient : ℂ)) * eC (-(n : ℝ) * arcCenter i)) *
        ((Real.exp (-(n : ℝ) / H) : ℝ) : ℂ) else 0) * fourier (n : ℤ) x) := by
    refine Summable.of_norm_bounded
      ((G0_summable hH).mul_left (‖(((moebius i.1 : ℤ) : ℂ) / (i.1.totient : ℂ))‖)) fun n => ?_
    by_cases hn : 1 ≤ n
    · simp only [hn, ↓reduceIte, norm_mul, norm_eC, mul_one, norm_fourier_eq_one, le_refl]
    · simp only [hn, ↓reduceIte, zero_mul, norm_zero, mul_zero, le_refl]
  rw [← Summable.tsum_finsetSum (fun i _ => hsumm i)]
  refine tsum_congr fun n => ?_
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceIte, ← Finset.sum_mul]
    have hcoeff :
        (∑ i ∈ majorArcIndices Q0, (((moebius i.1 : ℤ) : ℂ) / (i.1.totient : ℂ)) * eC (-(n : ℝ) * arcCenter i)) =
        cQ0 Q0 n := by
      have hsplit : majorArcIndices Q0 =
          (Finset.Icc 1 Q0).biUnion (fun q => ((Finset.range q).filter (fun a => a.Coprime q)).image (fun a => (q, a))) := by
        ext ⟨q, a⟩
        simp only [mem_majorArcIndices, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
          Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hq1, hqQ, haq, hcop⟩; exact ⟨q, ⟨hq1, hqQ⟩, a, ⟨haq, hcop⟩, rfl⟩
        · rintro ⟨q', ⟨hq1, hqQ⟩, a', ⟨haq, hcop⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨hq1, hqQ, haq, hcop⟩
      rw [hsplit, Finset.sum_biUnion]
      · unfold cQ0
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
        have hstep :
            (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
              (((moebius (q, a).1 : ℤ) : ℂ) / ((q, a).1.totient : ℂ)) * eC (-(n : ℝ) * arcCenter (q, a))) =
            (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
              ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), eC (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => rfl
        rw [hstep]
        congr 1
        rw [← ramSum_conj q n]
        unfold ramSum
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← eC_neg]; congr 1; ring
      · intro q1 _ q2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.mp hy1 with ⟨a1, _, rfl⟩
        rcases Finset.mem_image.mp hy2 with ⟨a2, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    rw [hcoeff]
  · simp [hn]

lemma cQ0_norm_le (Q0 n : ℕ) : ‖cQ0 Q0 n‖ ≤ (Q0 : ℝ) := by
  unfold cQ0
  calc ‖∑ q ∈ Finset.Icc 1 Q0, (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) * ramSum q n‖
      ≤ ∑ q ∈ Finset.Icc 1 Q0, ‖(((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) * ramSum q n‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q0, (1 : ℝ) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
        rw [norm_mul, norm_div, Complex.norm_intCast, Complex.norm_natCast]
        have hmu : |(moebius q : ℝ)| ≤ 1 := abs_moebius_le_one q
        have hram : ‖ramSum q n‖ ≤ (q.totient : ℝ) := by
          unfold ramSum
          have h1 := norm_sum_le ((Finset.range q).filter (fun a => a.Coprime q))
            (fun a => eC ((a : ℝ) * (n : ℝ) / (q : ℝ)))
          have hc : ((Finset.range q).filter (fun a => a.Coprime q)).card = q.totient := by
            rw [Nat.totient_eq_card_coprime]
            refine Finset.card_bij (fun a _ => a)
              (fun a ha => by simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢; exact ⟨ha.1, ha.2.symm⟩)
              (fun _ _ _ _ h => h)
              (fun a ha => by simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢; exact ⟨a, ⟨ha.1, ha.2.symm⟩, rfl⟩)
          simpa [norm_eC, hc] using h1
        calc |(moebius q : ℝ)| / (q.totient : ℝ) * ‖ramSum q n‖
            ≤ 1 / (q.totient : ℝ) * (q.totient : ℝ) :=
              mul_le_mul (div_le_div_of_nonneg_right hmu hφ_pos.le) hram (norm_nonneg _) (by positivity)
          _ = 1 := one_div_mul_cancel hφ_pos.ne'
    _ = (Q0 : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]

lemma Jglobal_conv_trapKernel {H : ℝ} (hH : 1 ≤ H) (Q0 a1 b1 L : ℕ) (x : AddCircle (1 : ℝ)) :
    ∫ θ : AddCircle (1 : ℝ), Jglobal H Q0 (x - θ) * trapKernel H a1 b1 L θ ∂haarAddCircle =
      ∑ p ∈ Finset.Ioc a1 b1, ((trapWeight a1 b1 L p : ℝ) : ℂ) * cQ0 Q0 p * fourier (p : ℤ) x := by
  have hH0 : 0 < H := by linarith
  have hsumm : Summable (fun n : ℕ =>
      ‖if 1 ≤ n then cQ0 Q0 n * ((Real.exp (-(n : ℝ) / H) : ℝ) : ℂ) else 0‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) ((G0_summable hH0).mul_left (Q0 : ℝ))
    by_cases hn : 1 ≤ n
    · simp only [hn, ↓reduceIte, norm_mul]
      exact mul_le_mul_of_nonneg_right (cQ0_norm_le Q0 n) (norm_nonneg _)
    · simp only [hn, ↓reduceIte, norm_zero, mul_zero, le_refl]
  simp_rw [Jglobal_eq_positiveFrequencySeries hH0 Q0]
  rw [conv_positiveFrequencySeries_trapKernel hsumm H a1 b1 L x]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp1 : 1 ≤ p := by have := (Finset.mem_Ioc.mp hp).1; omega
  rw [ite_eq_left hp1]
  have hexp : ((Real.exp (-(p : ℝ) / H) : ℝ) : ℂ) * ((Real.exp ((p : ℝ) / H) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show -(p : ℝ) / H + (p : ℝ) / H = 0 by ring,
      Real.exp_zero, Complex.ofReal_one]
  calc (cQ0 Q0 p * ((Real.exp (-(p : ℝ) / H) : ℝ) : ℂ)) *
        ((trapWeight a1 b1 L p * Real.exp ((p : ℝ) / H) : ℝ) : ℂ) * fourier (p : ℤ) x
      = ((trapWeight a1 b1 L p : ℝ) : ℂ) * cQ0 Q0 p *
          (((Real.exp (-(p : ℝ) / H) : ℝ) : ℂ) * ((Real.exp ((p : ℝ) / H) : ℝ) : ℂ)) *
          fourier (p : ℤ) x := by push_cast; ring
    _ = ((trapWeight a1 b1 L p : ℝ) : ℂ) * cQ0 Q0 p * fourier (p : ℤ) x := by rw [hexp, mul_one]

/-- Exact Fourier coefficient of `(∑ p ∈ Ioc a1 b1, u p * e(p x)) * conj(∑ p ∈ Ioc a1 b1, v p * e(p x))`
at frequency `d`. -/
lemma trig_poly_cross_fourier_coeff (u v : ℕ → ℂ) (a1 b1 d : ℕ) :
    ∫ x : AddCircle (1 : ℝ),
      ((∑ q ∈ Finset.Ioc a1 b1, u q * fourier (q : ℤ) x) *
        starRingEnd ℂ (∑ p ∈ Finset.Ioc a1 b1, v p * fourier (p : ℤ) x)) *
      fourier (-(d : ℤ)) x ∂haarAddCircle =
    ∑ p ∈ Finset.Ioc a1 b1, if p + d ≤ b1 then u (p + d) * starRingEnd ℂ (v p) else 0 := by
  have hexpand (x : AddCircle (1 : ℝ)) :
      ((∑ q ∈ Finset.Ioc a1 b1, u q * fourier (q : ℤ) x) *
        starRingEnd ℂ (∑ p ∈ Finset.Ioc a1 b1, v p * fourier (p : ℤ) x)) *
      fourier (-(d : ℤ)) x =
      ∑ p ∈ Finset.Ioc a1 b1, ∑ q ∈ Finset.Ioc a1 b1,
        (u q * starRingEnd ℂ (v p)) * fourier ((q : ℤ) - (p : ℤ) - (d : ℤ)) x := by
    rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul]
    have hconj_f : starRingEnd ℂ (fourier (p : ℤ) x) = fourier (-(p : ℤ)) x := by
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_div₀, map_ofNat, map_intCast, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [hconj_f]
    have hmul_f : fourier (q : ℤ) x * fourier (-(p : ℤ)) x * fourier (-(d : ℤ)) x =
        fourier ((q : ℤ) - (p : ℤ) - (d : ℤ)) x := by
      rw [← fourier_add, ← fourier_add]; rfl
    calc u q * fourier (q : ℤ) x * (starRingEnd ℂ (v p) * fourier (-(p : ℤ)) x) * fourier (-(d : ℤ)) x
        = (u q * starRingEnd ℂ (v p)) * (fourier (q : ℤ) x * fourier (-(p : ℤ)) x * fourier (-(d : ℤ)) x) := by ring
      _ = (u q * starRingEnd ℂ (v p)) * fourier ((q : ℤ) - (p : ℤ) - (d : ℤ)) x := by rw [hmul_f]
  simp_rw [hexpand]
  rw [integral_finset_sum_haar]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [integral_finset_sum_haar]
    · have horth (q : ℕ) :
          ∫ x : AddCircle (1 : ℝ), (u q * starRingEnd ℂ (v p)) * fourier ((q : ℤ) - (p : ℤ) - (d : ℤ)) x ∂haarAddCircle =
          if q = p + d then u q * starRingEnd ℂ (v p) else 0 := by
        rw [MeasureTheory.integral_const_mul]
        by_cases hq : q = p + d
        · have hz : (q : ℤ) - (p : ℤ) - (d : ℤ) = 0 := by omega
          simp [hq, hz]
        · have hnz : (q : ℤ) - (p : ℤ) - (d : ℤ) ≠ 0 := by omega
          rw [ite_eq_right hq]
          have hzero : ∫ x : AddCircle (1 : ℝ), fourier ((q : ℤ) - (p : ℤ) - (d : ℤ)) x ∂haarAddCircle = 0 := by
            have hfc := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) (n := (q : ℤ) - (p : ℤ) - (d : ℤ))) 0
            rw [Pi.single_eq_of_ne (Ne.symm hnz)] at hfc
            simpa [fourierCoeff, fourier_zero] using hfc
          rw [hzero, mul_zero]
      simp_rw [horth]
      rw [Finset.sum_ite_eq']
      by_cases hle : p + d ≤ b1
      · have hmem : p + d ∈ Finset.Ioc a1 b1 := by
          have := Finset.mem_Ioc.mp hp; exact Finset.mem_Ioc.mpr ⟨by omega, hle⟩
        rw [ite_eq_left hmem, ite_eq_left hle]
      · have hnm : p + d ∉ Finset.Ioc a1 b1 := fun h => hle (Finset.mem_Ioc.mp h).2
        rw [ite_eq_right hnm, ite_eq_right hle]
    · intro q _
      exact (continuous_const.mul (fourier ((q : ℤ) - (p : ℤ) - (d : ℤ))).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · intro p _
    exact (continuous_finset_sum_circle (Finset.Ioc a1 b1)
      (fun q x => (u q * starRingEnd ℂ (v p)) * fourier ((q : ℤ) - (p : ℤ) - (d : ℤ)) x)
      (fun q _ => continuous_const.mul (fourier ((q : ℤ) - (p : ℤ) - (d : ℤ))).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Core off-diagonal exponential sum bound for `∑_p Φ(p) Φ(p + d) e(p * (a1/q1 - a2/q2))`. -/
private lemma trap_shift_exp_offdiag_le {a1 b1 L d q1 a_1 q2 a_2 : ℕ}
    (hL : 1 ≤ L) (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) (ha1 : a_1 < q1) (ha2 : a_2 < q2)
    (hc1 : a_1.Coprime q1) (hc2 : a_2.Coprime q2) (hne : (q1, a_1) ≠ (q2, a_2)) :
    ‖∑ p ∈ Finset.Ioc a1 b1,
        ((if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0 : ℝ) : ℂ) *
        eC ((p : ℝ) * ((a_1 : ℝ) / (q1 : ℝ) - (a_2 : ℝ) / (q2 : ℝ)))‖ ≤
      10 * (q1 : ℝ) * (q2 : ℝ) := by
  have hq1R : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1
  have hq2R : (0 : ℝ) < (q2 : ℝ) := by exact_mod_cast hq2
  let α : ℝ := (a_1 : ℝ) / (q1 : ℝ) - (a_2 : ℝ) / (q2 : ℝ)
  have hα_ne_int : ∀ k : ℤ, α ≠ (k : ℝ) := by
    intro k hk
    have hqeq : (a_1 : ℤ) * (q2 : ℤ) - (a_2 : ℤ) * (q1 : ℤ) = k * (q1 : ℤ) * (q2 : ℤ) := by
      have hR : ((a_1 : ℤ) * (q2 : ℤ) - (a_2 : ℤ) * (q1 : ℤ) : ℝ) = (k * (q1 : ℤ) * (q2 : ℤ) : ℝ) := by
        dsimp only [α] at hk; push_cast; field_simp [hq1R.ne', hq2R.ne'] at hk ⊢; linarith
      exact_mod_cast hR
    have hα_lt1 : |α| < 1 := by
      dsimp only [α]
      have h1 : 0 ≤ (a_1 : ℝ) / (q1 : ℝ) := by positivity
      have h2 : (a_1 : ℝ) / (q1 : ℝ) < 1 := (div_lt_one hq1R).mpr (by exact_mod_cast ha1)
      have h3 : 0 ≤ (a_2 : ℝ) / (q2 : ℝ) := by positivity
      have h4 : (a_2 : ℝ) / (q2 : ℝ) < 1 := (div_lt_one hq2R).mpr (by exact_mod_cast ha2)
      rw [abs_lt]; constructor <;> linarith
    have hk0 : k = 0 := by
      rw [hk] at hα_lt1
      have : |k| < (1 : ℤ) := by exact_mod_cast hα_lt1
      rw [abs_lt] at this; omega
    rw [hk0, zero_mul, zero_mul] at hqeq
    have hrat : (a_1 : ℚ) / (q1 : ℚ) = (a_2 : ℚ) / (q2 : ℚ) := by
      have h_eq : (a_1 : ℤ) * (q2 : ℤ) = (a_2 : ℤ) * (q1 : ℤ) := by omega
      have hq_eq : ((a_1 : ℚ) * (q2 : ℚ)) = ((a_2 : ℚ) * (q1 : ℚ)) := by exact_mod_cast h_eq
      have hq1Q : (q1 : ℚ) ≠ 0 := by exact_mod_cast hq1R.ne'
      have hq2Q : (q2 : ℚ) ≠ 0 := by exact_mod_cast hq2R.ne'
      field_simp [hq1Q, hq2Q]
      linarith
    obtain ⟨h_a, h_q⟩ := Rat.div_int_inj (a := (a_1 : ℤ)) (b := (q1 : ℤ)) (c := (a_2 : ℤ)) (d := (q2 : ℤ))
      (by exact_mod_cast hq1) (by exact_mod_cast hq2) (by simpa using hc1) (by simpa using hc2)
      (by simpa using hrat)
    exact hne (Prod.ext (by exact_mod_cast h_q) (by exact_mod_cast h_a))
  have hdist_ge : 4 / ((q1 : ℝ) * (q2 : ℝ)) ≤ ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (α : ℂ))‖ := by
    let k0 : ℤ := round α
    let θ : ℝ := α - (k0 : ℝ)
    have hθ_le : |θ| ≤ 1 / 2 := abs_sub_round α
    have hθ_ge : 1 / ((q1 : ℝ) * (q2 : ℝ)) ≤ |θ| := by
      let num : ℤ := (a_1 : ℤ) * (q2 : ℤ) - (a_2 : ℤ) * (q1 : ℤ) - k0 * (q1 : ℤ) * (q2 : ℤ)
      have hnum_eq : (num : ℝ) = θ * (q1 : ℝ) * (q2 : ℝ) := by
        dsimp only [num, θ, α]; push_cast; field_simp [hq1R.ne', hq2R.ne']
      have hnum_ne : num ≠ 0 := by
        intro h0
        rw [h0, Int.cast_zero] at hnum_eq
        have hθ0 : θ = 0 := by
          have := (mul_eq_zero.mp hnum_eq.symm).resolve_right hq2R.ne'
          exact (mul_eq_zero.mp this).resolve_right hq1R.ne'
        exact hα_ne_int k0 (sub_eq_zero.mp hθ0)
      have hnum_ge1 : (1 : ℝ) ≤ |(num : ℝ)| := by
        have : (1 : ℤ) ≤ |num| := Int.one_le_abs hnum_ne
        exact_mod_cast this
      rw [hnum_eq, abs_mul, abs_mul, abs_of_pos hq1R, abs_of_pos hq2R] at hnum_ge1
      rw [div_le_iff₀ (by positivity)]; linarith
    have heq_e : Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) = eC θ := by
      have : α = θ + (k0 : ℝ) := by dsimp only [θ]; ring
      change eC α = eC θ
      rw [this, eC_add, eC_int, mul_one]
    rw [heq_e, norm_sub_rev]
    have h4 := norm_eC_sub_one_ge hθ_le
    linarith [show 4 * (1 / ((q1 : ℝ) * (q2 : ℝ))) = 4 / ((q1 : ℝ) * (q2 : ℝ)) by ring]
  have hα_ne1 : Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hdist_ge
    have : (0 : ℝ) < 4 / ((q1 : ℝ) * (q2 : ℝ)) := by positivity
    linarith
  let g : ℕ → ℝ := fun p => trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d)
  have hg_eq (p : ℕ) :
      (if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0) = g p := by
    by_cases hle : p + d ≤ b1
    · rw [ite_eq_left hle]
    · rw [ite_eq_right hle]; dsimp only [g]; rw [trapWeight_eq_zero_of_gt (p := p + d) (by omega), mul_zero]
  have hsum_eq :
      (∑ p ∈ Finset.Ioc a1 b1,
        ((if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0 : ℝ) : ℂ) *
        eC ((p : ℝ) * α)) =
      ∑ p ∈ Finset.Ioc a1 b1, (g p : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (α : ℂ)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hg_eq p]; unfold eC; congr 2; push_cast; ring
  rw [hsum_eq]
  have hg0 (p : ℕ) : 0 ≤ g p := mul_nonneg (trapWeight_nonneg _ _ _ _) (trapWeight_nonneg _ _ _ _)
  have hg1 (p : ℕ) : g p ≤ 1 := by
    dsimp only [g]
    exact (mul_le_mul (trapWeight_le_one _ _ _ _) (trapWeight_le_one _ _ _ _)
      (trapWeight_nonneg _ _ _ _) zero_le_one).trans (by norm_num)
  have habel := abel_sum_exp_bound (a1 := a1) (b1 := b1) g hg0 hg1 hα_ne1
  have htv : ∑ p ∈ Finset.Ioc a1 b1, |g (p + 1) - g p| ≤ 4 :=
    trapWeight_mul_shift_tv_le a1 b1 L d hL (Finset.Ioc a1 b1)
  have hnum_le : 2 + 2 * ∑ p ∈ Finset.Ioc a1 b1, |g (p + 1) - g p| ≤ 10 := by linarith
  calc ‖∑ p ∈ Finset.Ioc a1 b1, (g p : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (α : ℂ))‖
      ≤ (2 + 2 * ∑ p ∈ Finset.Ioc a1 b1, |g (p + 1) - g p|) /
          ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (α : ℂ))‖ := habel
    _ ≤ 10 / (4 / ((q1 : ℝ) * (q2 : ℝ))) :=
        div_le_div₀ (by norm_num) hnum_le (by positivity) hdist_ge
    _ ≤ 10 * (q1 : ℝ) * (q2 : ℝ) := by
        rw [div_div_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
        have : 0 ≤ (q1 : ℝ) * (q2 : ℝ) := by positivity
        linarith

set_option maxHeartbeats 800000 in
/-- Generic Fourier coefficient comparison for two Ramanujan-expanded polynomials on `Ioc a1 b1`. -/
theorem ramanujan_poly_cross_fourier_err {a1 b1 L d : ℕ} (hL : 1 ≤ L)
    (S1 S2 : Finset ℕ) (hS1 : ∀ q ∈ S1, 1 ≤ q) (hS2 : ∀ q ∈ S2, 1 ≤ q)
    {Q1 Q2 : ℕ} (hQ1 : ∀ q ∈ S1, q ≤ Q1) (hQ2 : ∀ q ∈ S2, q ≤ Q2) :
    let u : ℕ → ℂ := fun p => ((trapWeight a1 b1 L p : ℝ) : ℂ) *
      ∑ q ∈ S1, (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) * ramSum q p
    let v : ℕ → ℂ := fun p => ((trapWeight a1 b1 L p : ℝ) : ℂ) *
      ∑ q ∈ S2, (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) * ramSum q p
    let Lphi : ℝ := ∑ p ∈ Finset.Ioc a1 b1, if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0
    ‖(∫ x : AddCircle (1 : ℝ),
        ((∑ p ∈ Finset.Ioc a1 b1, u p * fourier (p : ℤ) x) *
          starRingEnd ℂ (∑ p ∈ Finset.Ioc a1 b1, v p * fourier (p : ℤ) x)) *
        fourier (-(d : ℤ)) x ∂haarAddCircle) -
      (Lphi : ℂ) * ∑ q ∈ S1 ∩ S2, ((((moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) : ℝ) : ℂ) * ramSum q d‖ ≤
      10 * (Q1 : ℝ) ^ 2 * (Q2 : ℝ) ^ 2 := by
  intro u v Lphi
  rw [trig_poly_cross_fourier_coeff u v a1 b1 d]
  let A1 : Finset (ℕ × ℕ) := S1.biUnion (fun q => ((Finset.range q).filter (fun a => a.Coprime q)).image (fun a => (q, a)))
  let A2 : Finset (ℕ × ℕ) := S2.biUnion (fun q => ((Finset.range q).filter (fun a => a.Coprime q)).image (fun a => (q, a)))
  have hdisj_bi (S : Finset ℕ) : (S : Set ℕ).PairwiseDisjoint
      (fun q => ((Finset.range q).filter (fun a => a.Coprime q)).image (fun a => (q, a))) := by
    intro q1 _ q2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a1', _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨a2', _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  have hcoeff_eq (S : Finset ℕ) (AS : Finset (ℕ × ℕ))
      (hAS : AS = S.biUnion (fun q => ((Finset.range q).filter (fun a => a.Coprime q)).image (fun a => (q, a))))
      (p : ℕ) :
      (∑ q ∈ S, (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) * ramSum q p) =
      ∑ i ∈ AS, (((moebius i.1 : ℤ) : ℂ) / (i.1.totient : ℂ)) * eC ((i.2 : ℝ) * (p : ℝ) / (i.1 : ℝ)) := by
    rw [hAS, Finset.sum_biUnion (hdisj_bi S)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
    dsimp only
    rw [← Finset.mul_sum]; rfl
  have hv_conj (p : ℕ) :
      starRingEnd ℂ (v p) = ((trapWeight a1 b1 L p : ℝ) : ℂ) *
        ∑ j ∈ A2, (((moebius j.1 : ℤ) : ℂ) / (j.1.totient : ℂ)) * eC (-((j.2 : ℝ) * (p : ℝ) / (j.1 : ℝ))) := by
    dsimp only [v]
    rw [map_mul, Complex.conj_ofReal, hcoeff_eq S2 A2 rfl p, map_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_div₀, map_intCast, map_natCast, ← eC_neg]
  have hexpand :
      (∑ p ∈ Finset.Ioc a1 b1, if p + d ≤ b1 then u (p + d) * starRingEnd ℂ (v p) else 0) =
      ∑ i ∈ A1, ∑ j ∈ A2,
        ((((moebius i.1 : ℤ) : ℂ) / (i.1.totient : ℂ)) * (((moebius j.1 : ℤ) : ℂ) / (j.1.totient : ℂ))) *
        eC ((i.2 : ℝ) * (d : ℝ) / (i.1 : ℝ)) *
        ∑ p ∈ Finset.Ioc a1 b1,
          ((if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0 : ℝ) : ℂ) *
          eC ((p : ℝ) * ((i.2 : ℝ) / (i.1 : ℝ) - (j.2 : ℝ) / (j.1 : ℝ))) := by
    have hpt (p : ℕ) :
        (if p + d ≤ b1 then u (p + d) * starRingEnd ℂ (v p) else 0) =
        ∑ i ∈ A1, ∑ j ∈ A2,
          ((((moebius i.1 : ℤ) : ℂ) / (i.1.totient : ℂ)) * (((moebius j.1 : ℤ) : ℂ) / (j.1.totient : ℂ))) *
          eC ((i.2 : ℝ) * (d : ℝ) / (i.1 : ℝ)) *
          (((if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0 : ℝ) : ℂ) *
            eC ((p : ℝ) * ((i.2 : ℝ) / (i.1 : ℝ) - (j.2 : ℝ) / (j.1 : ℝ)))) := by
      by_cases hle : p + d ≤ b1
      · rw [ite_eq_left hle, ite_eq_left hle]
        dsimp only [u]
        rw [hcoeff_eq S1 A1 rfl (p + d), hv_conj p]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hph : eC ((i.2 : ℝ) * ((p + d : ℕ) : ℝ) / (i.1 : ℝ)) * eC (-((j.2 : ℝ) * (p : ℝ) / (j.1 : ℝ))) =
            eC ((i.2 : ℝ) * (d : ℝ) / (i.1 : ℝ)) * eC ((p : ℝ) * ((i.2 : ℝ) / (i.1 : ℝ) - (j.2 : ℝ) / (j.1 : ℝ))) := by
          rw [← eC_add, ← eC_add]; congr 1; push_cast; ring
        calc ((trapWeight a1 b1 L (p + d) : ℝ) : ℂ) *
                ((((moebius i.1 : ℤ) : ℂ) / (i.1.totient : ℂ)) * eC ((i.2 : ℝ) * ((p + d : ℕ) : ℝ) / (i.1 : ℝ))) *
              (((trapWeight a1 b1 L p : ℝ) : ℂ) *
                ((((moebius j.1 : ℤ) : ℂ) / (j.1.totient : ℂ)) * eC (-((j.2 : ℝ) * (p : ℝ) / (j.1 : ℝ)))))
            = ((((moebius i.1 : ℤ) : ℂ) / (i.1.totient : ℂ)) * (((moebius j.1 : ℤ) : ℂ) / (j.1.totient : ℂ))) *
                (((trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) : ℝ) : ℂ) *
                (eC ((i.2 : ℝ) * ((p + d : ℕ) : ℝ) / (i.1 : ℝ)) * eC (-((j.2 : ℝ) * (p : ℝ) / (j.1 : ℝ))))) := by
              push_cast; ring
          _ = _ := by rw [hph]; ring
      · rw [ite_eq_right hle, ite_eq_right hle]; simp
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
  have hdiag :
      (Lphi : ℂ) * (∑ q ∈ S1 ∩ S2, ((((moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) : ℝ) : ℂ) * ramSum q d) =
      ∑ i ∈ A1, ∑ j ∈ A2, if i = j then
        ((((moebius i.1 : ℤ) : ℂ) / (i.1.totient : ℂ)) * (((moebius j.1 : ℤ) : ℂ) / (j.1.totient : ℂ))) *
        eC ((i.2 : ℝ) * (d : ℝ) / (i.1 : ℝ)) *
        ∑ p ∈ Finset.Ioc a1 b1,
          ((if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0 : ℝ) : ℂ) *
          eC ((p : ℝ) * ((i.2 : ℝ) / (i.1 : ℝ) - (j.2 : ℝ) / (j.1 : ℝ))) else 0 := by
    have hinner (i : ℕ × ℕ) :
        (∑ j ∈ A2, if i = j then
          ((((moebius i.1 : ℤ) : ℂ) / (i.1.totient : ℂ)) * (((moebius j.1 : ℤ) : ℂ) / (j.1.totient : ℂ))) *
          eC ((i.2 : ℝ) * (d : ℝ) / (i.1 : ℝ)) *
          ∑ p ∈ Finset.Ioc a1 b1,
            ((if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0 : ℝ) : ℂ) *
            eC ((p : ℝ) * ((i.2 : ℝ) / (i.1 : ℝ) - (j.2 : ℝ) / (j.1 : ℝ))) else 0) =
        if i ∈ A2 then
          ((((moebius i.1 : ℝ) ^ 2 / (i.1.totient : ℝ) ^ 2) : ℝ) : ℂ) * eC ((i.2 : ℝ) * (d : ℝ) / (i.1 : ℝ)) *
          (Lphi : ℂ) else 0 := by
      rw [Finset.sum_ite_eq A2 i]
      split_ifs
      · simp only [sub_self, mul_zero, eC_zero, mul_one]
        have hL : (∑ p ∈ Finset.Ioc a1 b1,
            ((if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0 : ℝ) : ℂ)) = (Lphi : ℂ) := by
          dsimp only [Lphi]; push_cast; rfl
        rw [hL]
        push_cast; ring
      · rfl
    simp_rw [hinner, ← Finset.sum_filter]
    have hA12 : A1.filter (fun i => i ∈ A2) =
        (S1 ∩ S2).biUnion (fun q => ((Finset.range q).filter (fun a => a.Coprime q)).image (fun a => (q, a))) := by
      ext ⟨q, a⟩
      simp only [A1, A2, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter,
        Finset.mem_range]
      constructor
      · rintro ⟨⟨q1, hq1, a1', ha1', heq1⟩, ⟨q2, hq2, a2', ha2', heq2⟩⟩
        rcases Prod.mk.inj heq1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        exact ⟨q2, ⟨hq1, hq2⟩, a2', ha1', rfl⟩
      · rintro ⟨q1, ⟨hq1, hq2⟩, a1', ha1', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨q1, hq1, a1', ha1', rfl⟩, ⟨q1, hq2, a1', ha1', rfl⟩⟩
    rw [hA12, Finset.sum_biUnion (hdisj_bi (S1 ∩ S2)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
    unfold ramSum
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hexpand, hdiag, ← Finset.sum_sub_distrib]
  have hsub_inner (i : ℕ × ℕ) :
      (∑ j ∈ A2, ((((moebius i.1 : ℤ) : ℂ) / (i.1.totient : ℂ)) * (((moebius j.1 : ℤ) : ℂ) / (j.1.totient : ℂ))) *
        eC ((i.2 : ℝ) * (d : ℝ) / (i.1 : ℝ)) *
        ∑ p ∈ Finset.Ioc a1 b1,
          ((if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0 : ℝ) : ℂ) *
          eC ((p : ℝ) * ((i.2 : ℝ) / (i.1 : ℝ) - (j.2 : ℝ) / (j.1 : ℝ)))) -
      (∑ j ∈ A2, if i = j then
        ((((moebius i.1 : ℤ) : ℂ) / (i.1.totient : ℂ)) * (((moebius j.1 : ℤ) : ℂ) / (j.1.totient : ℂ))) *
        eC ((i.2 : ℝ) * (d : ℝ) / (i.1 : ℝ)) *
        ∑ p ∈ Finset.Ioc a1 b1,
          ((if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0 : ℝ) : ℂ) *
          eC ((p : ℝ) * ((i.2 : ℝ) / (i.1 : ℝ) - (j.2 : ℝ) / (j.1 : ℝ))) else 0) =
      ∑ j ∈ A2, if i ≠ j then
        ((((moebius i.1 : ℤ) : ℂ) / (i.1.totient : ℂ)) * (((moebius j.1 : ℤ) : ℂ) / (j.1.totient : ℂ))) *
        eC ((i.2 : ℝ) * (d : ℝ) / (i.1 : ℝ)) *
        ∑ p ∈ Finset.Ioc a1 b1,
          ((if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0 : ℝ) : ℂ) *
          eC ((p : ℝ) * ((i.2 : ℝ) / (i.1 : ℝ) - (j.2 : ℝ) / (j.1 : ℝ))) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h]
  simp_rw [hsub_inner]
  have hsum_A (S : Finset ℕ) (hS : ∀ q ∈ S, 1 ≤ q) {QM : ℕ} (hQM : ∀ q ∈ S, q ≤ QM) :
      (∑ i ∈ S.biUnion (fun q => ((Finset.range q).filter (fun a => a.Coprime q)).image (fun a => (q, a))),
        ((i.1 : ℝ) / (i.1.totient : ℝ))) ≤ (QM : ℝ) ^ 2 := by
    rw [Finset.sum_biUnion (hdisj_bi S)]
    calc ∑ q ∈ S, ∑ i ∈ ((Finset.range q).filter (fun a => a.Coprime q)).image (fun a => (q, a)),
            ((i.1 : ℝ) / (i.1.totient : ℝ))
        = ∑ q ∈ S, (q : ℝ) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
          dsimp only
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc : ((Finset.range q).filter (fun a => a.Coprime q)).card = q.totient := by
            rw [Nat.totient_eq_card_coprime]
            refine Finset.card_bij (fun a _ => a)
              (fun a ha => by simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢; exact ⟨ha.1, ha.2.symm⟩)
              (fun _ _ _ _ h => h)
              (fun a ha => by simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢; exact ⟨a, ⟨ha.1, ha.2.symm⟩, rfl⟩)
          rw [hc]
          have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (hS q hq)
          field_simp [hφ.ne']
      _ ≤ ∑ _q ∈ S, (QM : ℝ) := Finset.sum_le_sum fun q hq => by exact_mod_cast hQM q hq
      _ = (S.card : ℝ) * (QM : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (QM : ℝ) * (QM : ℝ) := by
          have hsub : S ⊆ Finset.Icc 1 QM := fun q hq => Finset.mem_Icc.mpr ⟨hS q hq, hQM q hq⟩
          have hc : S.card ≤ QM := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
          gcongr
      _ = (QM : ℝ) ^ 2 := by ring
  calc ‖∑ i ∈ A1, ∑ j ∈ A2, if i ≠ j then
          ((((moebius i.1 : ℤ) : ℂ) / (i.1.totient : ℂ)) * (((moebius j.1 : ℤ) : ℂ) / (j.1.totient : ℂ))) *
          eC ((i.2 : ℝ) * (d : ℝ) / (i.1 : ℝ)) *
          ∑ p ∈ Finset.Ioc a1 b1,
            ((if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0 : ℝ) : ℂ) *
            eC ((p : ℝ) * ((i.2 : ℝ) / (i.1 : ℝ) - (j.2 : ℝ) / (j.1 : ℝ))) else 0‖
      ≤ ∑ i ∈ A1, ∑ j ∈ A2,
          (10 * ((i.1 : ℝ) / (i.1.totient : ℝ)) * ((j.1 : ℝ) / (j.1.totient : ℝ))) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_))
        by_cases hne : i ≠ j
        · rw [ite_eq_left hne]
          rcases Finset.mem_biUnion.mp hi with ⟨q1, hq1S, hi1⟩
          rcases Finset.mem_image.mp hi1 with ⟨a_1, ha_1, rfl⟩
          rcases Finset.mem_filter.mp ha_1 with ⟨ha1_r, hc1⟩
          rcases Finset.mem_biUnion.mp hj with ⟨q2, hq2S, hj2⟩
          rcases Finset.mem_image.mp hj2 with ⟨a_2, ha_2, rfl⟩
          rcases Finset.mem_filter.mp ha_2 with ⟨ha2_r, hc2⟩
          have hmu1 : |(moebius q1 : ℝ)| ≤ 1 := abs_moebius_le_one q1
          have hmu2 : |(moebius q2 : ℝ)| ≤ 1 := abs_moebius_le_one q2
          have hoff := trap_shift_exp_offdiag_le (a1 := a1) (b1 := b1) (d := d) hL
            (hS1 q1 hq1S) (hS2 q2 hq2S) (Finset.mem_range.mp ha1_r) (Finset.mem_range.mp ha2_r) hc1 hc2 hne
          rw [norm_mul, norm_mul, norm_mul, norm_div, norm_div, norm_eC, mul_one,
            Complex.norm_intCast, Complex.norm_intCast, Complex.norm_natCast, Complex.norm_natCast]
          have hφ1 : (0 : ℝ) < (q1.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (hS1 q1 hq1S)
          have hφ2 : (0 : ℝ) < (q2.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (hS2 q2 hq2S)
          calc |(moebius q1 : ℝ)| / (q1.totient : ℝ) * (|(moebius q2 : ℝ)| / (q2.totient : ℝ)) *
                ‖∑ p ∈ Finset.Ioc a1 b1,
                  ((if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0 : ℝ) : ℂ) *
                  eC ((p : ℝ) * ((a_1 : ℝ) / (q1 : ℝ) - (a_2 : ℝ) / (q2 : ℝ)))‖
              ≤ (1 / (q1.totient : ℝ)) * (1 / (q2.totient : ℝ)) * (10 * (q1 : ℝ) * (q2 : ℝ)) := by
                refine mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hmu1 hφ1.le)
                  (div_le_div_of_nonneg_right hmu2 hφ2.le) (by positivity) (by positivity))
                  hoff (norm_nonneg _) (by positivity)
            _ = 10 * ((q1 : ℝ) / (q1.totient : ℝ)) * ((q2 : ℝ) / (q2.totient : ℝ)) := by ring
        · rw [ite_eq_right hne, norm_zero]; positivity
    _ = 10 * (∑ i ∈ A1, ((i.1 : ℝ) / (i.1.totient : ℝ))) * (∑ j ∈ A2, ((j.1 : ℝ) / (j.1.totient : ℝ))) := by
        calc ∑ i ∈ A1, ∑ j ∈ A2, 10 * ((i.1 : ℝ) / (i.1.totient : ℝ)) * ((j.1 : ℝ) / (j.1.totient : ℝ))
            = ∑ i ∈ A1, (10 * ((i.1 : ℝ) / (i.1.totient : ℝ))) * ∑ j ∈ A2, ((j.1 : ℝ) / (j.1.totient : ℝ)) :=
              Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
          _ = (10 * ∑ i ∈ A1, ((i.1 : ℝ) / (i.1.totient : ℝ))) * ∑ j ∈ A2, ((j.1 : ℝ) / (j.1.totient : ℝ)) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 10 * (Q1 : ℝ) ^ 2 * (Q2 : ℝ) ^ 2 := by
        have h1 := hsum_A S1 hS1 hQ1
        have h2 := hsum_A S2 hS2 hQ2
        have h1nn : 0 ≤ ∑ i ∈ A1, ((i.1 : ℝ) / (i.1.totient : ℝ)) := Finset.sum_nonneg fun _ _ => by positivity
        have h2nn : 0 ≤ ∑ j ∈ A2, ((j.1 : ℝ) / (j.1.totient : ℝ)) := Finset.sum_nonneg fun _ _ => by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 h2nn (by positivity)

/-! ### 3. Corollaries for `|Jglobal_Φ|^2`, `W_Φ * conj(Jglobal_Φ)`, and `Jglobal_Φ * conj(W_Φ)` -/

/-- Fourier coefficient of `‖(Jglobal H Q0 * K_Φ)(x)‖^2` at even frequency `d ≥ 2`. -/
theorem Jglobal_sq_fourier_coeff_err {H : ℝ} (hH : 1 ≤ H) {Q0 a1 b1 L d : ℕ}
    (hQ0 : 1 ≤ Q0) (hL : 1 ≤ L) (hd : 0 < d) (hdeven : Even d) :
    let JgPhi : AddCircle (1 : ℝ) → ℂ := fun x =>
      ∫ θ : AddCircle (1 : ℝ), Jglobal H Q0 (x - θ) * trapKernel H a1 b1 L θ ∂haarAddCircle
    let Lphi : ℝ := ∑ p ∈ Finset.Ioc a1 b1, if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0
    ‖(∫ x : AddCircle (1 : ℝ), ((‖JgPhi x‖ ^ 2 : ℝ) : ℂ) * fourier (-(d : ℤ)) x ∂haarAddCircle) -
      ((Lphi * S d : ℝ) : ℂ)‖ ≤
      10 * (Q0 : ℝ) ^ 4 + Lphi * (256 * (2 : ℝ) ^ 65536 + 8) * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (1 / 64 : ℝ) := by
  intro JgPhi Lphi
  have hnorm_sq (x : AddCircle (1 : ℝ)) : ((‖JgPhi x‖ ^ 2 : ℝ) : ℂ) = JgPhi x * starRingEnd ℂ (JgPhi x) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp_rw [hnorm_sq]
  dsimp only [JgPhi]
  simp_rw [Jglobal_conv_trapKernel hH Q0 a1 b1 L]
  have hcross := ramanujan_poly_cross_fourier_err (a1 := a1) (b1 := b1) (L := L) (d := d) hL
    (Finset.Icc 1 Q0) (Finset.Icc 1 Q0)
    (fun _ h => (Finset.mem_Icc.mp h).1) (fun _ h => (Finset.mem_Icc.mp h).1)
    (fun _ h => (Finset.mem_Icc.mp h).2) (fun _ h => (Finset.mem_Icc.mp h).2)
  rw [Finset.inter_self] at hcross
  have hrank := rankin_singular_tail_le hQ0 hd hdeven
  have hLphi_nn : 0 ≤ Lphi := Finset.sum_nonneg fun _ _ => by
    split_ifs
    · exact mul_nonneg (trapWeight_nonneg _ _ _ _) (trapWeight_nonneg _ _ _ _)
    · exact le_rfl
  set I := ∫ x : AddCircle (1 : ℝ),
    ((∑ p ∈ Finset.Ioc a1 b1, ((trapWeight a1 b1 L p : ℝ) : ℂ) * cQ0 Q0 p * fourier (p : ℤ) x) *
      starRingEnd ℂ (∑ p ∈ Finset.Ioc a1 b1, ((trapWeight a1 b1 L p : ℝ) : ℂ) * cQ0 Q0 p * fourier (p : ℤ) x)) *
    fourier (-(d : ℤ)) x ∂haarAddCircle
  set S_tr : ℂ := ∑ q ∈ Finset.Icc 1 Q0, ((((moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) : ℝ) : ℂ) * ramSum q d
  have hsplit : I - ((Lphi * S d : ℝ) : ℂ) = (I - (Lphi : ℂ) * S_tr) + (Lphi : ℂ) * (S_tr - (S d : ℂ)) := by
    push_cast; ring
  rw [hsplit]
  calc ‖(I - (Lphi : ℂ) * S_tr) + (Lphi : ℂ) * (S_tr - (S d : ℂ))‖
      ≤ ‖I - (Lphi : ℂ) * S_tr‖ + ‖(Lphi : ℂ) * (S_tr - (S d : ℂ))‖ := norm_add_le _ _
    _ ≤ 10 * (Q0 : ℝ) ^ 2 * (Q0 : ℝ) ^ 2 +
        Lphi * ((256 * (2 : ℝ) ^ 65536 + 8) * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (1 / 64 : ℝ)) := by
        refine add_le_add ?_ ?_
        · exact hcross
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hLphi_nn]
          exact mul_le_mul_of_nonneg_left hrank hLphi_nn
    _ = 10 * (Q0 : ℝ) ^ 4 + Lphi * (256 * (2 : ℝ) ^ 65536 + 8) * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (1 / 64 : ℝ) := by
        ring

/-- Fourier coefficient of `W_Φ * conj(Jglobal_Φ)` and `Jglobal_Φ * conj(W_Φ)` at frequency `d`
when `VMod z B ≤ Q0`. -/
theorem Jglobal_wheel_fourier_coeff_err {H : ℝ} (hH : 1 ≤ H) {z B Q0 a1 b1 L d : ℕ}
    (hB : 0 < B) (hQ0 : 1 ≤ Q0) (hVb_le : VMod z B ≤ Q0) (hL : 1 ≤ L) :
    let JgPhi : AddCircle (1 : ℝ) → ℂ := fun x =>
      ∫ θ : AddCircle (1 : ℝ), Jglobal H Q0 (x - θ) * trapKernel H a1 b1 L θ ∂haarAddCircle
    let WPhi : AddCircle (1 : ℝ) → ℂ := fun x =>
      ∑ p ∈ Finset.Ioc a1 b1, ((trapWeight a1 b1 L p * wheelWeight z B p : ℝ) : ℂ) * fourier (p : ℤ) x
    let Lphi : ℝ := ∑ p ∈ Finset.Ioc a1 b1, if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0
    ‖(∫ x : AddCircle (1 : ℝ), (WPhi x * starRingEnd ℂ (JgPhi x)) * fourier (-(d : ℤ)) x ∂haarAddCircle) -
      ((Lphi * ((B : ℝ) / (B.totient : ℝ)) * Sq (VMod z B) d : ℝ) : ℂ)‖ ≤
      ((B : ℝ) / (B.totient : ℝ)) * (10 * (Q0 : ℝ) ^ 4) ∧
    ‖(∫ x : AddCircle (1 : ℝ), (JgPhi x * starRingEnd ℂ (WPhi x)) * fourier (-(d : ℤ)) x ∂haarAddCircle) -
      ((Lphi * ((B : ℝ) / (B.totient : ℝ)) * Sq (VMod z B) d : ℝ) : ℂ)‖ ≤
      ((B : ℝ) / (B.totient : ℝ)) * (10 * (Q0 : ℝ) ^ 4) := by
  intro JgPhi WPhi Lphi
  set Vb := VMod z B
  have hVb_sqf : Squarefree Vb := VMod_squarefree z B
  have hVb_pos : 0 < Vb := VMod_pos z B
  have hBr_nn : 0 ≤ (B : ℝ) / (B.totient : ℝ) := by positivity
  let W0Phi : AddCircle (1 : ℝ) → ℂ := fun x =>
    ∑ p ∈ Finset.Ioc a1 b1,
      (((trapWeight a1 b1 L p : ℝ) : ℂ) *
        ∑ q ∈ Vb.divisors, (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) * ramSum q p) * fourier (p : ℤ) x
  have hWPhi_eq (x : AddCircle (1 : ℝ)) : WPhi x = (((B : ℝ) / (B.totient : ℝ) : ℝ) : ℂ) * W0Phi x := by
    dsimp only [WPhi, W0Phi]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sum_divisors_moebius_ramSum_eq_wheel hVb_sqf p]
    unfold wheelWeight wheelCoeff
    split_ifs <;> push_cast <;> ring
  have hinter : Vb.divisors ∩ Finset.Icc 1 Q0 = Vb.divisors := by
    ext q
    simp only [Finset.mem_inter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · exact fun h => h.1
    · rintro ⟨hdvd, hne⟩
      exact ⟨⟨hdvd, hne⟩, Nat.pos_of_dvd_of_pos hdvd hVb_pos, (Nat.le_of_dvd hVb_pos hdvd).trans hVb_le⟩
  have hinter2 : Finset.Icc 1 Q0 ∩ Vb.divisors = Vb.divisors := by rw [Finset.inter_comm]; exact hinter
  have hSq_id := sum_divisors_moebius_sq_ramSum_eq_Sq hVb_sqf d
  have hVb_div_ge1 : ∀ q ∈ Vb.divisors, 1 ≤ q := fun q hq =>
    Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hq).1 hVb_pos
  have hVb_div_le : ∀ q ∈ Vb.divisors, q ≤ Q0 := fun q hq =>
    (Nat.le_of_dvd hVb_pos (Nat.mem_divisors.mp hq).1).trans hVb_le
  constructor
  · have hpull :
        (∫ x : AddCircle (1 : ℝ), (WPhi x * starRingEnd ℂ (JgPhi x)) * fourier (-(d : ℤ)) x ∂haarAddCircle) =
        (((B : ℝ) / (B.totient : ℝ) : ℝ) : ℂ) *
          ∫ x : AddCircle (1 : ℝ), (W0Phi x * starRingEnd ℂ (JgPhi x)) * fourier (-(d : ℤ)) x ∂haarAddCircle := by
      rw [← MeasureTheory.integral_const_mul]
      congr 1; ext x; rw [hWPhi_eq x]; ring
    rw [hpull, show ((Lphi * ((B : ℝ) / (B.totient : ℝ)) * Sq Vb d : ℝ) : ℂ) =
      (((B : ℝ) / (B.totient : ℝ) : ℝ) : ℂ) * ((Lphi : ℂ) * (Sq Vb d : ℂ)) by push_cast; ring,
      ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hBr_nn]
    refine mul_le_mul_of_nonneg_left ?_ hBr_nn
    dsimp only [W0Phi, JgPhi]
    simp_rw [Jglobal_conv_trapKernel hH Q0 a1 b1 L]
    have hcr := ramanujan_poly_cross_fourier_err (a1 := a1) (b1 := b1) (L := L) (d := d) hL
      Vb.divisors (Finset.Icc 1 Q0) hVb_div_ge1 (fun _ h => (Finset.mem_Icc.mp h).1)
      hVb_div_le (fun _ h => (Finset.mem_Icc.mp h).2)
    rw [hinter, hSq_id] at hcr
    exact hcr.trans (le_of_eq (by ring))
  · have hpull :
        (∫ x : AddCircle (1 : ℝ), (JgPhi x * starRingEnd ℂ (WPhi x)) * fourier (-(d : ℤ)) x ∂haarAddCircle) =
        (((B : ℝ) / (B.totient : ℝ) : ℝ) : ℂ) *
          ∫ x : AddCircle (1 : ℝ), (JgPhi x * starRingEnd ℂ (W0Phi x)) * fourier (-(d : ℤ)) x ∂haarAddCircle := by
      rw [← MeasureTheory.integral_const_mul]
      congr 1; ext x; rw [hWPhi_eq x, map_mul, Complex.conj_ofReal]; ring
    rw [hpull, show ((Lphi * ((B : ℝ) / (B.totient : ℝ)) * Sq Vb d : ℝ) : ℂ) =
      (((B : ℝ) / (B.totient : ℝ) : ℝ) : ℂ) * ((Lphi : ℂ) * (Sq Vb d : ℂ)) by push_cast; ring,
      ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hBr_nn]
    refine mul_le_mul_of_nonneg_left ?_ hBr_nn
    dsimp only [W0Phi, JgPhi]
    simp_rw [Jglobal_conv_trapKernel hH Q0 a1 b1 L]
    have hcr := ramanujan_poly_cross_fourier_err (a1 := a1) (b1 := b1) (L := L) (d := d) hL
      (Finset.Icc 1 Q0) Vb.divisors (fun _ h => (Finset.mem_Icc.mp h).1) hVb_div_ge1
      (fun _ h => (Finset.mem_Icc.mp h).2) hVb_div_le
    rw [hinter2, hSq_id] at hcr
    exact hcr.trans (le_of_eq (by ring))

end
end KcDeviationSpcV2

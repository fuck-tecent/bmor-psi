import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.VaughanCore

namespace FgkmtInput1211
noncomputable section
namespace V
open MeasureTheory Real
open DirichletCharacter (IsPrimitive isPrimitive_def conductor_inv)
open scoped BigOperators Classical ComplexConjugate Convolution FourierTransform Interval
section
open Set
def ï (a b : ℝ) : ℝ → ℂ :=
  (Icc a b).indicator fun _ => 1
lemma Ģ (a b : ℝ) : Integrable (ï a b) := by
  exact continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
lemma av (a b : ℝ) (c : a ≤ b) :
    ∫ x : ℝ, ï a b x = (b - a : ℂ) := by
  rw [ï, Â measurableSet_Icc]
  simp [c]
lemma ņ (a b ξ : ℝ) (c : a ≤ b) :
    𝓕 (ï a b) ξ =
      ∫ x in a..b, Í ((-2 * π * Ì * (ξ : ℂ)) * x) := by
  rw [Real.fourier_eq]
  simp only [ï, Û, Real.fourierChar_apply]
  rw [intervalIntegral.integral_of_le c, ← integral_Icc_eq_integral_Ioc,
    ← Â measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases d : x ∈ Icc a b
  · simp only [indicator_of_mem d, smul_eq_mul, mul_one]
    congr 1
    push_cast
    simp
    ring
  · simp [d]
lemma a3 (a b ξ : ℝ) (c : a ≤ b) (d : Ne ξ 0) :
    𝓕 (ï a b) ξ =
      (Í ((-2 * π * Ì * (ξ : ℂ)) * b) -
          Í ((-2 * π * Ì * (ξ : ℂ)) * a)) /
        (-2 * π * Ì * (ξ : ℂ)) := by
  rw [ņ a b ξ c]
  have e : Ne (-2 * π * Ì * (ξ : ℂ)) 0 := by
    norm_num [d, pi_ne_zero]
  simpa using
    (integral_exp_mul_complex (a := a) (b := b) e)
lemma ę (a b ξ : ℝ) (e : a ≤ b)
    (f : Ne ξ 0) :
    ‖𝓕 (ï a b) ξ‖ ≤ 1 / (π * |ξ|) := by
  rw [a3 a b ξ e f, norm_div]
  have c :
      ‖Í ((-2 * π * Ì * (ξ : ℂ)) * b) -
          Í ((-2 * π * Ì * (ξ : ℂ)) * a)‖ ≤ 2 := by
    calc
      _ ≤ ‖Í ((-2 * π * Ì * (ξ : ℂ)) * b)‖ +
          ‖Í ((-2 * π * Ì * (ξ : ℂ)) * a)‖ :=
        norm_sub_le _ _
      _ = 2 := by
        simp [Complex.norm_exp]
        norm_num
  have d :
      ‖-2 * π * Ì * (ξ : ℂ)‖ = 2 * π * |ξ| := by
    simp [ψ pi_pos.le, norm_eq_abs]
  rw [d]
  calc
    _ ≤ 2 / (2 * π * |ξ|) :=
      Δ c (by positivity)
    _ = 1 / (π * |ξ|) := by
      field_simp
lemma Ĕ (a b ξ : ℝ) (c : a ≤ b) :
    ‖𝓕 (ï a b) ξ‖ ≤ b - a := by
  calc
    ‖𝓕 (ï a b) ξ‖ ≤ ∫ x : ℝ, ‖ï a b x‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm
        Β volume (innerₗ ℝ) (ï a b) ξ
    _ = b - a := by
      simp only [ï, norm_indicator_eq_indicator_norm, norm_one]
      rw [Â measurableSet_Icc]
      simp [c]

def ă (ε L : ℝ) : ℝ → ℂ :=
  (ε : ℂ)⁻¹ •
    (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
      ï (-2 * ε) (L + ε))
lemma Ŕ (ε L : ℝ) : Integrable (ă ε L) := by
  have h := (Ģ 0 ε).integrable_convolution
    (ContinuousLinearMap.mul ℂ ℂ)
    (Ģ (-2 * ε) (L + ε))
  change Integrable (fun x : ℝ => (ε : ℂ)⁻¹ *
    (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
      ï (-2 * ε) (L + ε)) x)
  exact h.const_mul ((ε : ℂ)⁻¹)
lemma Ń (ε L ξ : ℝ) :
    𝓕 (ă ε L) ξ =
      (ε : ℂ)⁻¹ * 𝓕 (ï 0 ε) ξ *
        𝓕 (ï (-2 * ε) (L + ε)) ξ := by
  rw [ă]
  change VectorFourier.fourierIntegral Β volume (innerₗ ℝ)
      ((ε : ℂ)⁻¹ •
        (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
          ï (-2 * ε) (L + ε))) ξ = _
  rw [VectorFourier.fourierIntegral_const_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  have a := Real.fourier_mul_convolution_eq
    (Ģ 0 ε)
    (Ģ (-2 * ε) (L + ε)) ξ
  change VectorFourier.fourierIntegral Β volume (innerₗ ℝ)
      (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
        ï (-2 * ε) (L + ε)) ξ = _ at a
  rw [a]
  ring
lemma ő (ε L ξ : ℝ)
    (a : 0 < ε) (hL : 0 ≤ L) :
    ‖𝓕 (ă ε L) ξ‖ ≤ L + 3 * ε := by
  have b : -2 * ε ≤ L + ε := by linarith
  have e : ‖𝓕 (ï 0 ε) ξ‖ ≤ ε := by
    simpa using Ĕ 0 ε ξ a.le
  have d : ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤ L + 3 * ε := by
    convert Ĕ (-2 * ε) (L + ε) ξ b using 1
    ring
  have c : ‖(ε : ℂ)⁻¹‖ = ε⁻¹ := by
    simp [abs_of_pos a]
  rw [Ń, Ã, Ã, c]
  calc
    ε⁻¹ * ‖𝓕 (ï 0 ε) ξ‖ *
        ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤
      ε⁻¹ * ε * (L + 3 * ε) := by gcongr
    _ = L + 3 * ε := by field_simp [a.ne']
lemma ş (ε L ξ : ℝ)
    (a : 0 < ε) (hL : 0 ≤ L) (f : Ne ξ 0) :
    ‖𝓕 (ă ε L) ξ‖ ≤ 1 / (π * |ξ|) := by
  have b : -2 * ε ≤ L + ε := by linarith
  have e : ‖𝓕 (ï 0 ε) ξ‖ ≤ ε := by
    simpa using Ĕ 0 ε ξ a.le
  have d := ę
    (-2 * ε) (L + ε) ξ b f
  have c : ‖(ε : ℂ)⁻¹‖ = ε⁻¹ := by
    simp [abs_of_pos a]
  rw [Ń, Ã, Ã, c]
  calc
    ε⁻¹ * ‖𝓕 (ï 0 ε) ξ‖ *
        ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤
      ε⁻¹ * ε * (1 / (π * |ξ|)) := by gcongr
    _ = 1 / (π * |ξ|) := by field_simp [a.ne']
lemma Œ (ε L ξ : ℝ)
    (a : 0 < ε) (hL : 0 ≤ L) (b : Ne ξ 0) :
    ‖𝓕 (ă ε L) ξ‖ ≤
      1 / (ε * π ^ 2 * |ξ| ^ 2) := by
  have c : -2 * ε ≤ L + ε := by linarith
  have f := ę 0 ε ξ a.le b
  have e := ę
    (-2 * ε) (L + ε) ξ c b
  have d : ‖(ε : ℂ)⁻¹‖ = ε⁻¹ := by
    simp [abs_of_pos a]
  rw [Ń, Ã, Ã, d]
  calc
    ε⁻¹ * ‖𝓕 (ï 0 ε) ξ‖ *
        ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤
      ε⁻¹ * (1 / (π * |ξ|)) *
        (1 / (π * |ξ|)) := by gcongr
    _ = 1 / (ε * π ^ 2 * |ξ| ^ 2) := by
      field_simp [a.ne', pi_ne_zero, abs_ne_zero.2 b]
def Ď (A : ℝ) : ℝ → ℝ :=
  (Icc 0 A⁻¹).indicator fun _ => A
def ď (A ε : ℝ) : ℝ → ℝ :=
  (Ioc A⁻¹ ε⁻¹).indicator fun x => x⁻¹
def Ę (ε : ℝ) : ℝ → ℝ :=
  (Ioi ε⁻¹).indicator fun x => ε⁻¹ * x ^ (-2 : ℝ)
def ü (A ε : ℝ) : ℝ → ℝ :=
  Ď A + ď A ε + Ę ε
def Ĉ (A ε : ℝ) (x : ℝ) : ℝ :=
  ü A ε |x|
lemma Ŋ (A : ℝ) : Integrable (Ď A) := by
  exact continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
lemma ŋ (A ε : ℝ) (hA : 0 < A) :
    Integrable (ď A ε) := by
  have a : ContinuousOn (fun x : ℝ => x⁻¹) (Icc A⁻¹ ε⁻¹) :=
    continuousOn_inv₀.mono fun x hx => ne_of_gt ((inv_pos.2 hA).trans_le hx.1)
  exact IntegrableOn.integrable_indicator
    (a.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
lemma ŕ (ε : ℝ) (c : 0 < ε) :
    Integrable (Ę ε) := by
  have b := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num)
    (inv_pos.2 c)
  exact IntegrableOn.integrable_indicator (b.const_mul ε⁻¹) measurableSet_Ioi
lemma œ (A ε : ℝ)
    (hA : 0 < A) (a : 0 < ε) :
    Integrable (ü A ε) := by
  exact ((Ŋ A).add (ŋ A ε hA)).add
    (ŕ ε a)
lemma ac (A : ℝ) (hA : 0 < A) :
    ∫ x : ℝ, Ď A x = 1 := by
  rw [Ď, Â measurableSet_Icc]
  simp only [integral_const, Measure.real, smul_eq_mul]
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  simp only [sub_zero, ENNReal.toReal_ofReal (inv_nonneg.2 hA.le)]
  field_simp [hA.ne']
lemma ad (A ε : ℝ) (hA : 0 < A)
    (a : 0 < ε) (c : ε ≤ A) :
    ∫ x : ℝ, ď A ε x = log (A / ε) := by
  have b : A⁻¹ ≤ ε⁻¹ := (inv_le_inv₀ hA a).2 c
  rw [ď, Â measurableSet_Ioc]
  rw [← intervalIntegral.integral_of_le b]
  rw [integral_inv_of_pos (inv_pos.2 hA) (inv_pos.2 a)]
  congr 1
  field_simp [hA.ne', a.ne']
lemma ao (ε : ℝ) (b : 0 < ε) :
    ∫ x : ℝ, Ę ε x = 1 := by
  rw [Ę, Â measurableSet_Ioi]
  rw [integral_const_mul]
  rw [integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) (inv_pos.2 b)]
  norm_num [Real.rpow_neg_one, b.ne']
lemma Ř (A ε : ℝ) (hA : 0 < A)
    (a : 0 < ε) (b : ε ≤ A) :
    ∫ x : ℝ, ü A ε x = 2 + log (A / ε) := by
  have d := Ŋ A
  have c := ŋ A ε hA
  have e := ŕ ε a
  change ∫ x : ℝ, (Ď A x + ď A ε x) +
    Ę ε x = _
  calc
    _ = (∫ x : ℝ, Ď A x + ď A ε x) +
        ∫ x : ℝ, Ę ε x := integral_add (d.add c) e
    _ = ((∫ x : ℝ, Ď A x) +
          ∫ x : ℝ, ď A ε x) +
        ∫ x : ℝ, Ę ε x := by rw [integral_add d c]
    _ = 2 + log (A / ε) := by
      rw [ac A hA,
        ad A ε hA a b,
        ao ε a]
      ring
lemma Ĺ (A ε x : ℝ)
    (hA : 0 < A) (g : 0 < ε) (hx : x < 0) :
    ü A ε x = 0 := by
  have f : 0 < A⁻¹ := inv_pos.2 hA
  have e : 0 < ε⁻¹ := inv_pos.2 g
  have b : x ∉ Icc (0 : ℝ) A⁻¹ := fun a =>
    (not_le_of_gt hx) a.1
  have c : x ∉ Ioc A⁻¹ ε⁻¹ := fun a =>
    (not_lt_of_ge f.le) (a.1.trans hx)
  have d : x ∉ Ioi ε⁻¹ := fun a =>
    (not_lt_of_ge e.le) (a.trans hx)
  simp [ü, Ď, ď,
    Ę, b, c, d]
lemma Ľ (A ε : ℝ) (hA : 0 < A)
    (d : 0 < ε) : Integrable (Ĉ A ε) := by
  have b := œ A ε hA d
  have a : IntegrableOn (Ĉ A ε) (Ioi (0 : ℝ)) := by
    refine b.integrableOn.congr_fun ?_ measurableSet_Ioi
    intro x hx
    rw [Ĉ, abs_of_pos (mem_Ioi.1 hx)]
  change IntegrableOn (fun x : ℝ => ü A ε |x|)
    (Ioi (0 : ℝ)) at a
  have c : IntegrableOn (Ĉ A ε) (Iic (0 : ℝ)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simpa only [Function.comp_def, Ĉ, abs_neg, neg_preimage,
      neg_Iic, neg_zero] using
      (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi a)
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact c.union a
lemma a4 (A ε : ℝ) (hA : 0 < A)
    (b : 0 < ε) (c : ε ≤ A) :
    ∫ x : ℝ, Ĉ A ε x =
      4 + 2 * log (A / ε) := by
  change ∫ x : ℝ, ü A ε |x| = _
  rw [integral_comp_abs]
  have a :
      ∫ x : ℝ in Ioi 0, ü A ε x =
        ∫ x : ℝ, ü A ε x := by
    rw [← Â measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hxzero
    by_cases d : x ∈ Ioi (0 : ℝ)
    · simp [d]
    · simp only [Set.indicator_apply, ite_eq_right d]
      exact (Ĺ A ε x hA b
        (lt_of_le_of_ne (not_lt.1 d) hxzero)).symm
  rw [a, Ř A ε hA b c]
  ring
lemma ae {A ε : ℝ} (hA : 0 ≤ A) (a : 0 ≤ ε) (ξ : ℝ) :
    0 ≤ Ĉ A ε ξ := by
  unfold Ĉ ü Ď ď Ę
  have c : 0 ≤ (Icc (0 : ℝ) A⁻¹).indicator (fun _ => A) |ξ| := indicator_nonneg (fun _ _ => hA) _
  have d : 0 ≤ (Ioc A⁻¹ ε⁻¹).indicator (fun x => x⁻¹) |ξ| := indicator_nonneg (fun x (hx : x ∈ Ioc A⁻¹ ε⁻¹) => inv_nonneg.2 ((inv_nonneg.2 hA).trans hx.1.le)) _
  have b : 0 ≤ (Ioi ε⁻¹).indicator (fun x => ε⁻¹ * x ^ (-2 : ℝ)) |ξ| := indicator_nonneg (fun x (hx : x ∈ Ioi ε⁻¹) => τ (inv_nonneg.2 a) (rpow_nonneg ((inv_nonneg.2 a).trans hx.le) _)) _
  simp only [Pi.add_apply]; linarith

lemma ĕ {A ε L : ℝ} (a : 0 < ε) (hL : 0 ≤ L)
    (p : L + 3 * ε ≤ A) (ξ : ℝ) :
    ‖𝓕 (ă ε L) ξ‖ ≤ Ĉ A ε ξ := by
  have n : 0 < A := by linarith
  have j : ε ≤ A := by linarith
  have m : A⁻¹ ≤ ε⁻¹ := (inv_le_inv₀ n a).2 j
  unfold Ĉ ü Ď ď Ę
  by_cases c : |ξ| ≤ A⁻¹
  · have b : |ξ| ∈ Icc (0 : ℝ) A⁻¹ := ⟨abs_nonneg ξ, c⟩
    have e : |ξ| ∉ Ioc A⁻¹ ε⁻¹ := fun h => not_lt_of_ge c h.1
    have d : |ξ| ∉ Ioi ε⁻¹ := fun h => not_lt_of_ge (c.trans m) h
    simp only [Pi.add_apply, indicator_of_mem b, indicator_of_notMem e, indicator_of_notMem d, add_zero]
    exact (ő ε L ξ a hL).trans p
  · push Not at c
    have f : ξ ≠ 0 := abs_pos.1 ((inv_pos.2 n).trans c)
    by_cases i : |ξ| ≤ ε⁻¹
    · have g : |ξ| ∉ Icc (0 : ℝ) A⁻¹ := fun h => not_lt_of_ge h.2 c
      have b : |ξ| ∈ Ioc A⁻¹ ε⁻¹ := ⟨c, i⟩
      have d : |ξ| ∉ Ioi ε⁻¹ := fun h => not_lt_of_ge i h
      simp only [Pi.add_apply, indicator_of_notMem g, indicator_of_mem b, indicator_of_notMem d, zero_add, add_zero]
      have o : (1 : ℝ) ≤ π := by linarith [pi_gt_three]
      calc ‖𝓕 (ă ε L) ξ‖ ≤ 1 / (π * |ξ|) := ş ε L ξ a hL f
        _ ≤ 1 / (1 * |ξ|) := one_div_le_one_div_of_le (by positivity) (ν o (abs_nonneg ξ))
        _ = |ξ|⁻¹ := by simp
    · push Not at i
      have g : |ξ| ∉ Icc (0 : ℝ) A⁻¹ := fun h => not_lt_of_ge h.2 c
      have e : |ξ| ∉ Ioc A⁻¹ ε⁻¹ := fun h => not_lt_of_ge h.2 i
      have b : |ξ| ∈ Ioi ε⁻¹ := i
      simp only [Pi.add_apply, indicator_of_notMem g, indicator_of_notMem e, indicator_of_mem b, zero_add]
      have k : (1 : ℝ) ≤ π ^ 2 := by nlinarith [pi_gt_three]
      calc ‖𝓕 (ă ε L) ξ‖ ≤ 1 / (ε * π ^ 2 * |ξ| ^ 2) := Œ ε L ξ a hL f
        _ ≤ 1 / (ε * 1 * |ξ| ^ 2) := one_div_le_one_div_of_le (by positivity)
            (ν (κ k a.le) (Ρ _))
        _ = ε⁻¹ * |ξ| ^ (-2 : ℝ) := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg (abs_nonneg ξ), rpow_natCast]
            field_simp [a.ne', abs_ne_zero.2 f]

lemma Į (ε L : ℝ) (a : 0 < ε) (hL : 0 ≤ L) :
    Integrable (𝓕 (ă ε L)) :=
  (Ľ (L + 3 * ε) ε (by linarith) a).mono'
    (VectorFourier.fourierIntegral_continuous Ú (innerSL ℝ).continuous₂
      (Ŕ ε L)).aestronglyMeasurable
    (æ volume fun ξ => ĕ a hL le_rfl ξ)

lemma ů (ε L x : ℝ) (a : 0 < ε) (e : -ε ≤ x) (f : x ≤ L + ε) :
    ă ε L x = 1 := by
  have c : (fun t : ℝ => ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = ï 0 ε := by
    funext t; by_cases b : t ∈ Icc (0 : ℝ) ε
    · have d : x - t ∈ Icc (-2 * ε) (L + ε) := ⟨by linarith [b.2], by linarith [b.1]⟩
      simp only [ï, Set.indicator_apply, ite_eq_left b, ite_eq_left d, one_mul]
    · simp only [ï, Set.indicator_apply, ite_eq_right b, zero_mul]
  change (ε : ℂ)⁻¹ * (∫ t : ℝ, ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = 1
  rw [c, av 0 ε a.le]; norm_num [a.ne']

lemma Ň (ε L x : ℝ) (hx : L + 2 * ε < x) :
    ă ε L x = 0 := by
  have c : (fun t : ℝ => ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = 0 := by
    funext t; by_cases a : t ∈ Icc (0 : ℝ) ε
    · have b : x - t ∉ Icc (-2 * ε) (L + ε) := fun h => by linarith [a.2, h.2]
      simp only [ï, Set.indicator_apply, ite_eq_left a, ite_eq_right b, mul_zero]; rfl
    · simp only [ï, Set.indicator_apply, ite_eq_right a, zero_mul]; rfl
  change (ε : ℂ)⁻¹ * (∫ t : ℝ, ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = 0
  rw [c]; simp

end
end V
end
end FgkmtInput1211

import Mathlib
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.Plancherel

section
/- Real-side singular integral from Kawada and Wooley, §5, equations (5.20)–(5.22).
The parameter Q lists the remaining thirteen scales after eliminating the first variable. -/
namespace KawadaQuarticIntegral
open MeasureTheory Set Finset
noncomputable section

abbrev Point := Fin 13 → ℝ

def residual (n : ℝ) (x : Point) : ℝ := n - ∑ i, x i

def weight (t : ℝ) : ℝ := (t ^ (3 / 4 : ℝ) * Real.log t)⁻¹

def region (P n : ℝ) (Q : Point) : Set Point :=
  Icc (fun i => Q i ^ 4) (fun i => (2 * Q i) ^ 4) ∩
    residual n ⁻¹' Icc (P^4) ((2*P)^4)

def kernel (n : ℝ) (x : Point) : ℝ := weight (residual n x) * ∏ i, weight (x i)

def physicalIntegral (P n : ℝ) (Q : Point) : ℝ := ∫ x in region P n Q, kernel n x

lemma weight_pos {x : ℝ} (hx : 1 < x) : 0 < weight x := by
  exact inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.log_pos hx))

lemma weight_anti {x y : ℝ} (hx : 1 < x) (h : x ≤ y) : weight y ≤ weight x := by
  apply inv_anti₀ (mul_pos (Real.rpow_pos_of_pos (by linarith : 0 < x) _) (Real.log_pos hx))
  exact mul_le_mul (Real.rpow_le_rpow (by linarith) h (by norm_num))
    (Real.log_le_log (by linarith) h) (Real.log_pos hx).le (Real.rpow_nonneg (by linarith) _)

lemma weight_cont {x : ℝ} (hx : 1 < x) : ContinuousAt weight x := by
  have hx0 : 0 < x := by linarith
  apply ContinuousAt.inv₀
  · exact (continuousAt_id.rpow_const (Or.inl hx0.ne')).mul (Real.continuousAt_log hx0.ne')
  · exact (mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.log_pos hx)).ne'

private lemma residual_cont (n : ℝ) : Continuous (residual n) := by
  unfold residual
  fun_prop

/-- Quantitative box lower bound for the integral on the right of (5.20).
The endpoint assumptions guarantee that the subbox [Q_i^4,2 Q_i^4] lies inside (5.21). -/
theorem physicalIntegral_lower_bound {P n : ℝ} (Q : Point)
    (hP : 1 < P) (hQ : ∀ i, 1 < Q i)
    (hlo : P^4 + 2 * (∑ i, Q i ^ 4) ≤ n)
    (hhi : n ≤ (2*P)^4 + ∑ i, Q i ^ 4) :
    weight ((2*P)^4) * (∏ i, weight ((2*Q i)^4)) * (∏ i, Q i^4) ≤
      physicalIntegral P n Q := by
  let box : Set Point := Icc (fun i => Q i ^ 4) (fun i => 2 * Q i ^ 4)
  have hPl : 1 < P^4 := one_lt_pow₀ hP (by decide)
  have hQl (i : Fin 13) : 1 < Q i ^ 4 := one_lt_pow₀ (hQ i) (by decide)
  have hbnd (i : Fin 13) : 2 * Q i ^ 4 ≤ (2*Q i)^4 := by
    rw [mul_pow]
    nlinarith only [show 0 ≤ Q i ^ 4 by positivity]
  have hsub : box ⊆ region P n Q := by
    intro x hx
    have hl : ∑ i, Q i ^ 4 ≤ ∑ i, x i := sum_le_sum fun i _ => hx.1 i
    have hu : ∑ i, x i ≤ 2 * ∑ i, Q i ^ 4 := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => hx.2 i
    refine ⟨⟨hx.1, fun i => (hx.2 i).trans (hbnd i)⟩, ?_⟩
    change P^4 ≤ n - ∑ i, x i ∧ n - ∑ i, x i ≤ (2*P)^4
    constructor <;> linarith
  have hcompact : IsCompact (region P n Q) :=
    isCompact_Icc.inter_right (isClosed_Icc.preimage (residual_cont n))
  have hkpos (x : Point) (hx : x ∈ region P n Q) : 0 < kernel n x :=
    mul_pos (weight_pos (hPl.trans_le hx.2.1))
      (prod_pos fun i _ => weight_pos ((hQl i).trans_le (hx.1.1 i)))
  have hkint : IntegrableOn (kernel n) (region P n Q) := by
    apply ContinuousOn.integrableOn_compact hcompact
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hc (i : Fin 13) : ContinuousAt (fun y : Point => weight (y i)) x :=
      ContinuousAt.comp (f := fun y : Point => y i)
        (weight_cont ((hQl i).trans_le (hx.1.1 i))) (continuous_apply i).continuousAt
    unfold kernel
    exact ((weight_cont (hPl.trans_le hx.2.1)).comp (residual_cont n).continuousAt).mul
      (by fun_prop)
  have hkmin (x : Point) (hx : x ∈ box) :
      weight ((2*P)^4) * (∏ i, weight ((2*Q i)^4)) ≤ kernel n x := by
    have hxD := hsub hx
    apply mul_le_mul (weight_anti (hPl.trans_le hxD.2.1) hxD.2.2)
    · exact prod_le_prod₀ (fun i _ =>
          (weight_pos ((hQl i).trans_le ((hx.1 i).trans (hxD.1.2 i)))).le)
        (fun i _ => weight_anti ((hQl i).trans_le (hx.1 i)) (hxD.1.2 i))
    · exact prod_nonneg fun i _ =>
        (weight_pos ((hQl i).trans_le ((hx.1 i).trans (hxD.1.2 i)))).le
    · exact (weight_pos (hPl.trans_le hxD.2.1)).le
  have hboxvol : volume.real box = (∏ i, Q i ^ 4) := by
    rw [Measure.real, show (volume box).toReal = ∏ i, (2 * Q i^4 - Q i^4) from
      Real.volume_Icc_pi_toReal (fun i => by dsimp; linarith [hQl i])]
    simp only [two_mul, add_sub_cancel_left]
  rw [← hboxvol]
  refine (setIntegral_ge_of_const_le_real measurableSet_Icc isCompact_Icc.measure_ne_top
    hkmin (hkint.mono_set hsub)).trans ?_
  apply setIntegral_mono_set hkint _ (Filter.Eventually.of_forall hsub)
  exact (ae_restrict_mem hcompact.measurableSet).mono fun x hx => (hkpos x hx).le

private lemma endpoint_weight (Q : ℝ) (hQ : 1 < Q) :
    weight ((2*Q)^4) = (32 * Q^3 * Real.log (2*Q))⁻¹ := by
  have hp : (0:ℝ) ≤ 2*Q := by linarith
  have hpow : ((2*Q)^4 : ℝ) ^ (3/4 : ℝ) = (2*Q)^3 := by
    rw [← Real.rpow_natCast_mul hp]
    norm_num
  unfold weight
  rw [hpow, Real.log_pow]
  apply congrArg Inv.inv
  push_cast
  ring

/-- A uniform lower estimate with the full scale and the fourteen logarithmic weights. -/
theorem physicalIntegral_scale_bound {P n : ℝ} (Q : Point)
    (hP : 1 < P) (hQ : ∀ i, 1 < Q i)
    (hlo : P^4 + 2 * (∑ i, Q i ^ 4) ≤ n)
    (hhi : n ≤ (2*P)^4 + ∑ i, Q i ^ 4) :
    (32 * P^3 * Real.log (2*P))⁻¹ * (∏ i, Q i / (32 * Real.log (2*Q i))) ≤
      physicalIntegral P n Q := by
  refine le_trans (le_of_eq ?_) (physicalIntegral_lower_bound Q hP hQ hlo hhi)
  rw [endpoint_weight P hP, mul_assoc _ (∏ i, weight ((2*Q i)^4)) _, ← prod_mul_distrib]
  apply congrArg ((32 * P^3 * Real.log (2*P))⁻¹ * ·)
  refine prod_congr rfl fun i _ => ?_
  rw [endpoint_weight _ (hQ i)]
  have h1 : Q i ≠ 0 := by linarith [hQ i]
  have h2 := (Real.log_pos (by linarith [hQ i] : 1 < 2*Q i)).ne'
  field_simp

/-- Exponents (4.5), with the multiplicities (5.21) after eliminating the first variable. -/
def exponent (i : Fin 13) : ℝ :=
  if i.val < 3 then 1 else if i.val < 5 then 13/16 else if i.val < 7 then (13/16)^2
  else if i.val < 9 then (13/16)^2 * (91/111) else (13/16)^2 * (78/111)

def scales (P : ℝ) (i : Fin 13) : ℝ := P ^ exponent i

/-- The physical singular integral in (5.20) has the lower scale used to obtain (5.22)
for the actual diminishing ranges, with the explicit threshold P ≥ 16. -/
theorem diminishing_ranges_lower_bound {P : ℝ} (hP : 16 ≤ P) :
    (32 * P^3 * Real.log (2*P))⁻¹ *
      (∏ i, scales P i / (32 * Real.log (2*scales P i))) ≤
    physicalIntegral P ((2*P)^4) (scales P) := by
  have hp1 : 1 < P := by linarith
  have hp0 : 0 < P := by linarith
  have he (i : Fin 13) : 0 < exponent i := by
    unfold exponent
    split_ifs <;> norm_num
  have hq (i : Fin 13) : 1 < scales P i := Real.one_lt_rpow hp1 (he i)
  apply physicalIntegral_scale_bound _ hp1 hq
  · have hpart (i : Fin 13) : (scales P i)^4 ≤
          (if i.val < 3 then 1 else (1/4:ℝ)) * P^4 := by
      by_cases hi : i.val < 3
      · simp [scales, exponent, hi]
      rw [ite_eq_right hi]
      have he' : exponent i ≤ 13/16 := by
        unfold exponent
        simp only [ite_eq_right hi]
        split_ifs <;> norm_num
      have hs : 4 ≤ Real.sqrt P := (Real.le_sqrt (by norm_num) hp0.le).mpr (by linarith)
      have hpow : (4:ℝ) ≤ P ^ (3/4 : ℝ) := by
        refine hs.trans ?_
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hp1.le (by norm_num)
      have hlarge : (scales P i)^4 * 4 ≤ P^4 := by
        calc
          _ ≤ (scales P i)^4 * P ^ (3/4 : ℝ) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = P ^ (exponent i * 4 + 3/4) := by
            rw [scales, ← Real.rpow_mul_natCast hp0.le, ← Real.rpow_add hp0]
            norm_num
          _ ≤ P ^ (4:ℝ) := Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
          _ = _ := by norm_num
      linarith
    have hs := sum_le_sum (s := univ) (fun i _ => hpart i)
    rw [← sum_mul] at hs
    have hc : (∑ i : Fin 13, if i.val < 3 then 1 else (1/4:ℝ)) = 11/2 := by
      norm_num [Fin.sum_univ_succ]
    rw [hc] at hs
    rw [mul_pow]
    nlinarith only [hs, show 0 ≤ P^4 by positivity]
  · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

end
end KawadaQuarticIntegral
end

section
namespace KawadaQuarticInversion
open MeasureTheory Set Finset Filter FourierTransform KawadaQuarticIntegral
open scoped Topology
noncomputable section

def cut (R : ℝ) : ℝ → ℂ :=
  (Icc (R^4) ((2*R)^4)).indicator (fun t => (weight t : ℂ))

private lemma cut_measurable (R : ℝ) : Measurable (cut R) := by
  unfold cut weight
  exact (by fun_prop : Measurable (fun t : ℝ => (((t ^ (3/4 : ℝ) * Real.log t)⁻¹ : ℝ) : ℂ))).indicator
    measurableSet_Icc

theorem cut_integrable {R : ℝ} (hR : 1 < R) : Integrable (cut R) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Icc
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  intro x hx
  have hx1 := (one_lt_pow₀ hR (by decide : 4 ≠ 0)).trans_le hx.1
  have hx0 : 0 < x := by linarith
  apply ContinuousAt.continuousWithinAt
  unfold weight
  exact Complex.continuous_ofReal.continuousAt.comp <|
    ((continuousAt_id.rpow_const (Or.inl hx0.ne')).mul
      (Real.continuousAt_log hx0.ne')).inv₀ (mul_pos (Real.rpow_pos_of_pos hx0 _)
        (Real.log_pos hx1)).ne'

def tensor (Q : Point) (x : Point) : ℂ := ∏ i, cut (Q i) (x i)
def slice (P : ℝ) (Q : Point) (n : ℝ) (x : Point) : ℂ :=
  cut P (KawadaQuarticIntegral.residual n x) * tensor Q x

theorem physical_eq_slice (P : ℝ) (Q : Point) (n : ℝ) :
    (physicalIntegral P n Q : ℂ) = ∫ x, slice P Q n x := by
  have hm : MeasurableSet (region P n Q) :=
    measurableSet_Icc.inter (measurableSet_Icc.preimage (by unfold KawadaQuarticIntegral.residual; fun_prop))
  rw [physicalIntegral, ← integral_complex_ofReal, ← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Icc (fun i => Q i ^ 4) (fun i => (2 * Q i) ^ 4)
  · have hc (i) : x i ∈ Icc (Q i ^ 4) ((2*Q i)^4) := ⟨hx.1 i, hx.2 i⟩
    by_cases hr : KawadaQuarticIntegral.residual n x ∈ Icc (P^4) ((2*P)^4)
    · simp [region, kernel, slice, tensor, cut, hx, hc, hr]
    · simp [region, slice, cut, hx, hr]
  · have he : ∃ i, x i ∉ Icc (Q i^4) ((2*Q i)^4) := by
      by_contra! h
      exact hx ⟨fun i => (h i).1, fun i => (h i).2⟩
    obtain ⟨i, hi⟩ := he
    have ht : tensor Q x = 0 := prod_eq_zero (mem_univ i) (by simp [cut, hi])
    simp [region, hx, slice, ht]

private lemma tensor_measurable (Q : Point) : Measurable (tensor Q) := by
  unfold tensor
  exact Finset.measurable_prod _ fun i _ => (cut_measurable _).comp (measurable_pi_apply i)

private lemma tensor_integrable (Q : Point) (hQ : ∀ i, 1 < Q i) : Integrable (tensor Q) :=
  Integrable.fintype_prod (fun i => cut_integrable (hQ i))

private lemma slice_measurable (P : ℝ) (Q : Point) :
    Measurable (fun z : ℝ × Point => slice P Q z.1 z.2) := by
  unfold slice KawadaQuarticIntegral.residual
  exact ((cut_measurable _).comp (by fun_prop)).mul ((tensor_measurable Q).comp measurable_snd)

theorem slice_integrable {P : ℝ} (Q : Point) (hP : 1 < P) (hQ : ∀ i, 1 < Q i) :
    Integrable (fun z : ℝ × Point => slice P Q z.1 z.2) (volume.prod volume) := by
  apply (integrable_prod_iff' (slice_measurable P Q).aestronglyMeasurable).mpr
  constructor
  · apply Eventually.of_forall
    intro x
    change Integrable (fun n : ℝ => cut P (n - ∑ i, x i) * tensor Q x)
    exact ((cut_integrable hP).comp_sub_right (∑ i, x i)).mul_const _
  change Integrable (fun x : Point => ∫ n : ℝ, ‖slice P Q n x‖)
  have he (x : Point) : (∫ n : ℝ, ‖slice P Q n x‖) =
      (∫ y : ℝ, ‖cut P y‖) * ‖tensor Q x‖ := by
    simp only [slice, KawadaQuarticIntegral.residual, norm_mul, integral_mul_const]
    rw [integral_sub_right_eq_self (μ := volume) (fun y : ℝ => ‖cut P y‖) (∑ i, x i)]
  simp_rw [he]
  exact (tensor_integrable Q hQ).norm.const_mul _

def phase (b x : ℝ) : ℂ := Real.fourierChar (x*b)

private lemma phase_add (b x y : ℝ) : phase b (x+y) = phase b x * phase b y := by
  simp [phase, add_mul, AddChar.map_add_eq_mul]

private lemma phase_sum (b : ℝ) (x : Point) : phase b (∑ i, x i) = ∏ i, phase b (x i) := by
  have h (s : Finset (Fin 13)) : phase b (∑ i ∈ s, x i) = ∏ i ∈ s, phase b (x i) := by
    induction s using Finset.induction_on with
    | empty => simp [phase]
    | insert i s hi ih => rw [sum_insert hi, prod_insert hi, phase_add, ih]
  exact h univ

private lemma phase_cont (b : ℝ) : Continuous (phase b) := by
  unfold phase
  exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))

private lemma phase_norm (b x : ℝ) : ‖phase b x‖ = 1 := Circle.norm_coe _

private lemma inv_eq (f : ℝ → ℂ) (b : ℝ) : 𝓕⁻ f b = ∫ x, phase b x * f x := by
  rw [Real.fourierInv_eq]
  simp [phase, RCLike.inner_apply, Circle.smul_def, mul_comm]

theorem transform_physical {P : ℝ} (Q : Point) (hP : 1 < P) (hQ : ∀ i, 1 < Q i) (b : ℝ) :
    𝓕⁻ (fun n => (physicalIntegral P n Q : ℂ)) b =
      𝓕⁻ (cut P) b * ∏ i, 𝓕⁻ (cut (Q i)) b := by
  simp_rw [inv_eq, physical_eq_slice]
  have hpair : Integrable (fun z : ℝ × Point => phase b z.1 * slice P Q z.1 z.2)
      (volume.prod volume) := by
    apply (slice_integrable Q hP hQ).norm.mono' <|
      (((phase_cont b).measurable.comp measurable_fst).mul (slice_measurable P Q)).aestronglyMeasurable
    exact .of_forall fun _ => by simp [phase_norm]
  simp_rw [← integral_const_mul (phase b _) (fun x => slice P Q _ x)]
  rw [integral_integral_swap (f := fun n x => phase b n * slice P Q n x) hpair]
  have hinner (x : Point) :
      (∫ n, phase b n * slice P Q n x) =
      (∫ n, phase b n * cut P n) * (phase b (∑ i, x i) * tensor Q x) := by
    rw [← integral_mul_const, ← integral_sub_right_eq_self (μ := volume)
      (fun n => phase b n * cut P n * (phase b (∑ i, x i) * tensor Q x)) (∑ i, x i)]
    apply integral_congr_ae
    filter_upwards with n
    have hh := phase_add b (n - ∑ i, x i) (∑ i, x i)
    rw [sub_add_cancel] at hh
    simp only [slice, KawadaQuarticIntegral.residual, hh]
    ring
  simp_rw [hinner]
  rw [integral_const_mul]
  congr 1
  simp only [phase_sum, tensor, ← prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod (fun i x => phase b x * cut (Q i) x)

private lemma cut_bound {R : ℝ} (hR : 1 < R) (x : ℝ) : ‖cut R x‖ ≤ weight (R^4) := by
  have hR4 : 1 < R^4 := one_lt_pow₀ hR (by decide)
  by_cases hx : x ∈ Icc (R^4) ((2*R)^4)
  · simp only [cut, indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (weight_pos (hR4.trans_le hx.1))]
    exact weight_anti hR4 hx.1
  · simp [cut, hx, (weight_pos hR4).le]

private lemma transform_cont {R : ℝ} (hR : 1 < R) : Continuous (𝓕⁻ (cut R)) := by
  rw [show (𝓕⁻ (cut R)) = fun b : ℝ => 𝓕 (cut R) (-b) from
    funext (Real.fourierInv_eq_fourier_neg _)]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (cut_integrable hR)).comp continuous_neg

private lemma transform_L2 {R : ℝ} (hR : 1 < R) : MemLp (𝓕⁻ (cut R)) 2 := by
  have hL : MemLp (cut R) 2 := by
    apply (memLp_two_iff_integrable_sq_norm (cut_measurable R).aestronglyMeasurable).mpr
    simpa only [sq] using (cut_integrable hR).norm.mul_bdd
      ((cut_measurable R).norm.aestronglyMeasurable) (.of_forall fun x => by
        simpa only [norm_norm] using cut_bound hR x)
  apply (memLp_two_iff_integrable_sq_norm (transform_cont hR).aestronglyMeasurable).mpr
  simpa only [Real.fourierInv_eq_fourier_neg] using
    (WeightedMoment84.plancherel (cut_integrable hR) hL).1.comp_neg

def spectrum (P : ℝ) (Q : Point) (b : ℝ) : ℂ :=
  𝓕⁻ (cut P) b * ∏ i, 𝓕⁻ (cut (Q i)) b

theorem spectrum_integrable {P : ℝ} (Q : Point) (hP : 1 < P) (hQ : ∀ i, 1 < Q i) :
    Integrable (spectrum P Q) := by
  let rest (b : ℝ) := ∏ i : Fin 12, 𝓕⁻ (cut (Q i.succ)) b
  have hr : Continuous rest := by
    have hc (i : Fin 12) : Continuous (𝓕⁻ (cut (Q i.succ))) := transform_cont (hQ i.succ)
    unfold rest
    fun_prop
  have hb (b : ℝ) : ‖rest b‖ ≤ ∏ i : Fin 12, ∫ x, ‖cut (Q i.succ) x‖ := by
    simp only [rest, norm_prod]
    apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    rw [Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm _ _
  have hfirst := (transform_L2 hP).integrable_mul (transform_L2 (hQ 0))
  convert hfirst.mul_bdd hr.aestronglyMeasurable (.of_forall hb) using 1
  ext b
  simp only [spectrum, Fin.prod_univ_succ, rest, Pi.mul_apply, mul_assoc]

private lemma ae_sum_ne (c : ℝ) : ∀ᵐ x : Point, (∑ i, x i) ≠ c := by
  let S : AffineSubspace ℝ Point :=
    { carrier := {x | (∑ i, x i) = c}
      smul_vsub_vadd_mem' := by
        intro a x y z hx hy hz
        change ∑ i, (a * (x i - y i) + z i) = c
        rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hx, hy, hz]
        ring }
  have hS : S ≠ ⊤ := by
    intro e
    have hall (x : Point) : ∑ i, x i = c := by
      change x ∈ S
      simp [e]
    have h0 := hall (fun _ => 0)
    have h1 := hall (fun _ => 1)
    simp at h0 h1
    linarith
  rw [ae_iff]
  simp only [not_not]
  have hset : (S : Set Point) = {x | (∑ i, x i) = c} := rfl
  rw [← hset]
  exact Measure.addHaar_affineSubspace volume S hS

theorem continuous_physical {P : ℝ} (Q : Point) (hP : 1 < P) (hQ : ∀ i, 1 < Q i) :
    Continuous (fun n => (physicalIntegral P n Q : ℂ)) := by
  simp_rw [physical_eq_slice]
  apply continuous_iff_continuousAt.mpr
  intro n
  apply continuousAt_of_dominated (bound := fun x => weight (P^4) * ‖tensor Q x‖)
  · exact .of_forall fun n => ((slice_measurable P Q).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact .of_forall fun t => .of_forall fun x => by
      simpa only [slice, norm_mul] using
        mul_le_mul_of_nonneg_right (cut_bound hP (KawadaQuarticIntegral.residual t x)) (norm_nonneg (tensor Q x))
  · exact (tensor_integrable Q hQ).norm.const_mul _
  · filter_upwards [ae_sum_ne (n-P^4), ae_sum_ne (n-(2*P)^4)] with x hx hy
    have hc : ContinuousAt (cut P) (KawadaQuarticIntegral.residual n x) := by
      apply ContinuousOn.continuousAt_indicator
      · intro t ht
        have ht1 : 1 < t := (one_lt_pow₀ hP (by decide : 4 ≠ 0)).trans_le (interior_subset ht).1
        exact (Complex.continuous_ofReal.continuousAt.comp (weight_cont ht1)).continuousWithinAt
      · have hh : P^4 ≤ (2*P)^4 := by
          gcongr
          linarith
        rw [frontier_Icc hh]
        simp only [mem_insert_iff, mem_singleton_iff, not_or, KawadaQuarticIntegral.residual]
        constructor
        · intro h
          exact hx (by linarith)
        · intro h
          exact hy (by linarith)
    unfold slice
    exact (ContinuousAt.comp (f := fun t : ℝ => t - ∑ i, x i) hc
      (continuousAt_id.sub continuousAt_const)).mul continuousAt_const

/-- Fourier inversion (5.20), expressed through the weighted, compactly supported
densities in fourth-power coordinates. -/
theorem invert_physical {P : ℝ} (Q : Point) (hP : 1 < P) (hQ : ∀ i, 1 < Q i) (n : ℝ) :
    𝓕 (spectrum P Q) n = (physicalIntegral P n Q : ℂ) := by
  let f (t : ℝ) : ℂ := physicalIntegral P t Q
  have hf : Integrable f := by
    simpa only [f, physical_eq_slice] using (slice_integrable Q hP hQ).integral_prod_left
  have he : 𝓕⁻ f = spectrum P Q := funext (transform_physical Q hP hQ)
  have hs : Integrable (𝓕 f) := by
    have hr : ∀ b, 𝓕 f b = spectrum P Q (-b) := fun b => by
      rw [← he, Real.fourierInv_eq_fourier_neg, neg_neg]
    simpa only [show 𝓕 f = fun b => spectrum P Q (-b) from funext hr] using
      (spectrum_integrable Q hP hQ).comp_neg
  rw [← he]
  exact hf.fourier_fourierInv_eq hs (continuous_physical Q hP hQ).continuousAt

/-- The dyadic logarithmic integral denoted by u_j in §5. -/
def dyadicIntegral (R b : ℝ) : ℂ :=
  ∫ x in R..2*R, phase b (x^4) / (Real.log x : ℂ)

theorem transform_cut_eq_dyadic {R : ℝ} (hR : 1 < R) (b : ℝ) :
    𝓕⁻ (cut R) b = dyadicIntegral R b := by
  let g (u : ℝ) := phase b u * (weight u : ℂ)
  have hRle : R ≤ 2*R := by linarith
  have hR4 : R^4 ≤ (2*R)^4 := by gcongr
  have hi : 𝓕⁻ (cut R) b = ∫ u in R^4..(2*R)^4, g u := by
    rw [inv_eq, intervalIntegral.integral_of_le hR4, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with u
    by_cases hu : u ∈ Icc (R^4) ((2*R)^4) <;> simp [cut, g, hu]
  have hder (x : ℝ) : HasDerivAt (fun t : ℝ => t^4) (4*x^3) x := by
    simpa using (hasDerivAt_pow 4 x)
  have hg : ContinuousOn g ((fun t : ℝ => t^4) '' uIcc R (2*R)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [uIcc_of_le hRle] at hx
    have hx4 := one_lt_pow₀ (hR.trans_le hx.1) (by decide : 4 ≠ 0)
    exact ((phase_cont b).continuousAt.mul
      (Complex.continuous_ofReal.continuousAt.comp (weight_cont hx4))).continuousWithinAt
  rw [hi, ← intervalIntegral.integral_deriv_smul_comp' (f' := fun x : ℝ => 4*x^3)
    (fun x _ => hder x) (by fun_prop) hg]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hRle] at hx
  have hx1 : 1 < x := hR.trans_le hx.1
  have hx0 : 0 < x := by linarith
  have hxpow : (x^4 : ℝ)^(3/4 : ℝ) = x^3 := by
    rw [← Real.rpow_natCast_mul hx0.le]
    norm_num
  change (4*x^3) • (phase b (x^4) * (weight (x^4) : ℂ)) = _
  rw [weight, hxpow, Real.log_pow, Complex.real_smul]
  push_cast
  have hn : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hl : (Real.log x : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hx1).ne'
  field_simp

theorem fourier_identification {P : ℝ} (Q : Point) (hP : 1 < P) (hQ : ∀ i, 1 < Q i) (n : ℝ) :
    (∫ b : ℝ, phase (-n) b * (dyadicIntegral P b * ∏ i, dyadicIntegral (Q i) b)) =
      (physicalIntegral P n Q : ℂ) := by
  rw [← invert_physical Q hP hQ n, Real.fourier_real_eq]
  apply integral_congr_ae
  filter_upwards with b
  simp only [spectrum, transform_cut_eq_dyadic hP b, fun i => transform_cut_eq_dyadic (hQ i) b,
    phase, mul_neg, Circle.smul_def, smul_eq_mul]

end
end KawadaQuarticInversion
end

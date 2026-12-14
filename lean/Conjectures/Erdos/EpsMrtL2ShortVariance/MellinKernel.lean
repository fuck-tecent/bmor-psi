import Conjectures.Erdos.P1201

namespace MrtShortVariance

open Complex Filter Finset MeasureTheory OAI.TwoPointCorrelations
open scoped Classical ComplexConjugate FourierTransform

noncomputable section

def exponentialTail (δ r x : ℝ) : ℝ :=
  (Set.Ici r).indicator (fun y => Real.exp (-(y - r) / δ)) x

def cauchyWeight (δ t : ℝ) : ℝ :=
  δ ^ 2 / (2 * Real.pi * (1 + (δ * t) ^ 2))

theorem cauchyWeight_continuous (δ : ℝ) : Continuous (cauchyWeight δ) := by
  have hc : Continuous (fun t : ℝ => 2 * Real.pi * (1 + (δ * t) ^ 2)) := by fun_prop
  unfold cauchyWeight
  exact continuous_const.div hc (fun t => ne_of_gt
    (mul_pos (by positivity : 0 < 2 * Real.pi) (by positivity : 0 < 1 + (δ * t) ^ 2)))

theorem cauchyWeight_integrable {δ : ℝ} (hδ : 0 < δ) :
    Integrable (cauchyWeight δ) := by
  apply ((integrable_inv_one_add_mul_sq hδ.ne').const_mul
    (δ ^ 2 / (2 * Real.pi))).congr
  exact Filter.Eventually.of_forall fun t => by
    dsimp only [cauchyWeight]
    field_simp

private theorem cauchyWeight_nonneg (δ t : ℝ) : 0 ≤ cauchyWeight δ t := by
  unfold cauchyWeight
  positivity

theorem cauchyWeight_fourier {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    (∫ t : ℝ, (cauchyWeight δ t : ℂ) * Complex.exp (((r * t : ℝ) : ℂ) * I)) =
      ((δ / 2 * Real.exp (-|r| / δ) : ℝ) : ℂ) := by
  let E := fun v : ℝ => (Real.exp (-|v| / δ) : ℂ)
  have hE : Integrable E := by
    apply (mrtMeanSquareKernel_integrable hδ 0).congr
    exact Filter.Eventually.of_forall fun x => by simp [E, mrtMeanSquareKernel]
  have hep (u : ℝ) :
      𝓕 E u = ((2 * δ / (1 + (2 * Real.pi * δ * u) ^ 2) : ℝ) : ℂ) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    calc
      _ = ∫ v : ℝ, mrtMeanSquareKernel δ (-2 * Real.pi * u) v := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun v => by
          simp only [smul_eq_mul, E, mrtMeanSquareKernel,
            show -2 * Real.pi * v * u = (-2 * Real.pi * u) * v by ring]
          rw [mul_comm]
      _ = _ := by
        rw [integral_mrtMeanSquareKernel hδ]
        congr 2
        ring
  have hF : Integrable (𝓕 E) := by
    have hh : Integrable (fun u : ℝ =>
        ((2 * δ * (1 + (2 * Real.pi * δ * u) ^ 2)⁻¹ : ℝ) : ℂ)) :=
      ((integrable_inv_one_add_mul_sq (b := 2 * Real.pi * δ)
        (by positivity)).const_mul (2 * δ)).ofReal
    apply hh.congr
    exact Filter.Eventually.of_forall fun u => by
      rw [hep]
      push_cast
      field_simp
  have hInv := hE.fourierInv_fourier_eq hF
    (v := r) (show ContinuousAt E r from (show Continuous E by unfold E; fun_prop).continuousAt)
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hInv
  have hpi : 0 < 2 * Real.pi := by positivity
  let G := fun t : ℝ => (cauchyWeight δ t : ℂ) * Complex.exp (((r * t : ℝ) : ℂ) * I)
  have hscale := Measure.integral_comp_mul_left G (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr hpi)] at hscale
  have hG (u : ℝ) :
      (δ / 2 : ℂ) * (Complex.exp (↑(-2 * Real.pi * u * -r) * I) • 𝓕 E u) =
        (2 * Real.pi : ℂ) * G ((2 * Real.pi) * u) := by
    rw [hep, smul_eq_mul]
    unfold G cauchyWeight
    have hexp : -2 * Real.pi * u * -r = r * (2 * Real.pi * u) := by ring
    rw [hexp]
    have he :
        (δ / 2) * (2 * δ / (1 + (2 * Real.pi * δ * u) ^ 2)) =
          (2 * Real.pi) * (δ ^ 2 / (2 * Real.pi * (1 + (δ * (2 * Real.pi * u)) ^ 2))) := by
      rw [show δ * (2 * Real.pi * u) = 2 * Real.pi * δ * u by ring]
      field_simp
    have heC := congrArg Complex.ofReal he
    push_cast at heC
    push_cast
    linear_combination Complex.exp ((r : ℂ) * (2 * Real.pi * u) * I) * heC
  have hInt :
      (∫ u : ℝ, (δ / 2 : ℂ) * (Complex.exp (↑(-2 * Real.pi * u * -r) * I) • 𝓕 E u)) =
        (δ / 2 : ℂ) * E r := by
    rw [integral_const_mul, hInv]
  simp_rw [hG] at hInt
  rw [integral_const_mul, hscale, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc,
    mul_inv_cancel₀ (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')), one_mul]
    at hInt
  exact hInt.trans (by simp only [E, ofReal_mul, ofReal_div, ofReal_ofNat])

private theorem overlap_eq {δ r s : ℝ} (x : ℝ) :
    exponentialTail δ r x * exponentialTail δ s x =
      (Set.Ici (max r s)).indicator
        (fun y => Real.exp ((r + s) / δ) * Real.exp ((-2 / δ) * y)) x := by
  by_cases hr : r ≤ x <;> by_cases hs : s ≤ x
  · have hmax : max r s ≤ x := max_le hr hs
    simp only [exponentialTail, Set.indicator_of_mem, Set.mem_Ici, hr, hs, hmax,
      ← Real.exp_add]
    congr 1
    ring
  · have hm : ¬max r s ≤ x := fun h => hs ((le_max_right _ _).trans h)
    simp [exponentialTail, hr, hs, hm]
  · have hm : ¬max r s ≤ x := fun h => hr ((le_max_left _ _).trans h)
    simp [exponentialTail, hr, hs, hm]
  · have hm : ¬max r s ≤ x := fun h => hr ((le_max_left _ _).trans h)
    simp [exponentialTail, hr, hs, hm]

private theorem overlap_integrable {δ : ℝ} (hδ : 0 < δ) (r s : ℝ) :
    Integrable (fun x => exponentialTail δ r x * exponentialTail δ s x) := by
  have hd : -2 / δ < 0 := div_neg_of_neg_of_pos (by norm_num) hδ
  have hi := ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_Ioi hd (max r s))).const_mul
        (Real.exp ((r + s) / δ))
  exact ((integrable_indicator_iff measurableSet_Ici).mpr hi).congr
    (Filter.Eventually.of_forall (fun x => (overlap_eq x).symm))

theorem overlap_integral {δ : ℝ} (hδ : 0 < δ) (r s : ℝ) :
    (∫ x : ℝ, exponentialTail δ r x * exponentialTail δ s x) =
      δ / 2 * Real.exp (-|r - s| / δ) := by
  simp_rw [overlap_eq]
  have hd : -2 / δ < 0 := div_neg_of_neg_of_pos (by norm_num) hδ
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_exp_mul_Ioi hd]
  have hh : r + s - 2 * max r s = -|r - s| := by
    rcases le_total r s with hr | hs
    · rw [max_eq_right hr, abs_of_nonpos (sub_nonpos.mpr hr)]
      ring
    · rw [max_eq_left hs, abs_of_nonneg (sub_nonneg.mpr hs)]
      ring
  calc
    _ = (δ / 2) * (Real.exp ((r + s) / δ) * Real.exp ((-2 / δ) * max r s)) := by
      field_simp
    _ = _ := by rw [← Real.exp_add]; congr 2; rw [← hh]; ring

theorem exponentialTail_energy {ι : Type*} (S : Finset ι) (a : ι → ℂ) (r : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    (∫ x : ℝ, ‖∑ i ∈ S, a i * (exponentialTail δ (r i) x : ℂ)‖ ^ 2) =
      ∫ t : ℝ, cauchyWeight δ t * ‖mrtExponentialPolynomial S a (fun i => -r i) t‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  have he (x : ℝ) :
      ((‖∑ i ∈ S, a i * (exponentialTail δ (r i) x : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ S, ∑ j ∈ S, (a i * conj (a j)) *
          ((exponentialTail δ (r i) x * exponentialTail δ (r j) x : ℝ) : ℂ) := by
    rw [ofReal_pow, ← Complex.mul_conj']
    simp only [map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum, ofReal_mul]
    rw [sum_comm (s := S) (t := S)]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have hf (t : ℝ) :
      ((cauchyWeight δ t * ‖mrtExponentialPolynomial S a (fun i => -r i) t‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ S, ∑ j ∈ S, (a i * conj (a j)) *
          ((cauchyWeight δ t : ℂ) * Complex.exp (((((r j - r i) * t) : ℝ) : ℂ) * I)) := by
    rw [ofReal_mul, ofReal_pow, ← Complex.mul_conj']
    simp only [mrtExponentialPolynomial, map_sum, sum_mul, mul_sum]
    rw [sum_comm (s := S) (t := S)]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [map_mul, show (r j - r i) * t = (-r i) * t - (-r j) * t by ring,
      ← mrt_phase_pair]
    ring
  have hleft (i j : ι) :
      Integrable (fun x => (a i * conj (a j)) *
        ((exponentialTail δ (r i) x * exponentialTail δ (r j) x : ℝ) : ℂ)) :=
    ((overlap_integrable hδ (r i) (r j)).ofReal).const_mul _
  have hright (i : ι) (j : ι) :
      Integrable (fun t => (a i * conj (a j)) *
        ((cauchyWeight δ t : ℂ) * Complex.exp (((((r j - r i) * t) : ℝ) : ℂ) * I))) := by
    apply Integrable.const_mul _ _
    apply (cauchyWeight_integrable hδ).mono'
    · exact ((Complex.continuous_ofReal.comp (cauchyWeight_continuous δ)).mul
        (show Continuous (fun t : ℝ => Complex.exp (((((r j - r i) * t) : ℝ) : ℂ) * I)) by
          fun_prop)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (cauchyWeight_nonneg _ _)]
  simp_rw [he, hf]
  rw [integral_finsetSum S (fun i _ => integrable_finsetSum S (fun j _ => hleft i j)),
    integral_finsetSum S (fun i _ => integrable_finsetSum S (fun j _ => hright i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum S (fun j _ => hleft i j), integral_finsetSum S (fun j _ => hright i j)]
  apply sum_congr rfl
  intro j _
  rw [integral_const_mul, integral_const_mul, integral_complex_ofReal, overlap_integral hδ,
    cauchyWeight_fourier hδ, abs_sub_comm]


theorem cauchyWeight_affine_bound (F : ℝ → ℝ) (hF : Continuous F) (hFn : ∀ t, 0 ≤ F t)
    {δ A B : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hi : Integrable (fun t => cauchyWeight δ t * F t))
    (henergy : ∀ T : ℝ, 1 ≤ T → (∫ t in -T..T, F t) ≤ A + B * T) :
    (∫ t : ℝ, cauchyWeight δ t * F t) ≤
      9 * (δ ^ 2 / (2 * Real.pi)) * (A + B / δ) := by
  let W := fun t => cauchyWeight δ t * F t
  let b := fun n : ℕ => (2 : ℝ) ^ n / δ
  let D := (δ ^ 2 / (2 * Real.pi)) * (A + B / δ)
  have hD : 0 ≤ D := by unfold D; positivity
  have hb (n : ℕ) : 1 ≤ b n := by
    apply (le_div_iff₀ hδ).mpr
    simpa only [one_mul] using hδ₁.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hb' (n : ℕ) : b (n + 1) = 2 * b n := by
    dsimp [b]
    rw [pow_succ]
    ring
  have hw (n : ℕ) (t : ℝ) (ht : b n ≤ |t|) :
      cauchyWeight δ t ≤ (δ ^ 2 / (2 * Real.pi)) / ((2 : ℝ) ^ n) ^ 2 := by
    have hh := (div_le_iff₀ hδ).mp ht
    have hh' : (2 : ℝ) ^ n ≤ δ * |t| := by simpa only [mul_comm] using hh
    have he := pow_le_pow_left₀ (by positivity) hh' 2
    rw [mul_pow, sq_abs, ← mul_pow] at he
    unfold cauchyWeight
    rw [← div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hFinterval {c d : ℝ} (n : ℕ) (hc : -b (n + 1) ≤ c) (hcd : c ≤ d)
      (hd : d ≤ b (n + 1)) :
      (∫ t in c..d, F t) ≤ (2 * (2 : ℝ) ^ n) * (A + B / δ) := by
    have hmean := (intervalIntegral.integral_mono_interval hc hcd hd
        (Filter.Eventually.of_forall hFn) (hF.intervalIntegrable _ _)).trans
        (henergy (b (n + 1)) (hb _))
    apply hmean.trans
    rw [hb']
    have ha := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ 2 * (2 : ℝ) ^ n by
        nlinarith [one_le_pow₀ (n := n) (by norm_num : (1 : ℝ) ≤ 2)]) hA
    dsimp only [b]
    linarith only [ha, show B * (2 * ((2 : ℝ) ^ n / δ)) =
      (2 * (2 : ℝ) ^ n) * (B / δ) by ring]
  have hShell {c d : ℝ} (n : ℕ) (hc : -b (n + 1) ≤ c) (hcd : c ≤ d)
      (hd : d ≤ b (n + 1)) (habs : ∀ t ∈ Set.Icc c d, b n ≤ |t|) :
      (∫ t in c..d, W t) ≤ 2 * D / (2 : ℝ) ^ n := by
    let E := (δ ^ 2 / (2 * Real.pi)) / ((2 : ℝ) ^ n) ^ 2
    have hE : 0 ≤ E := by unfold E; positivity
    calc
      _ ≤ ∫ t in c..d, E * F t :=
        intervalIntegral.integral_mono_on hcd hi.intervalIntegrable
          ((hF.const_mul E).intervalIntegrable _ _)
          (fun t ht => mul_le_mul_of_nonneg_right (hw n t (habs t ht)) (hFn t))
      _ = E * (∫ t in c..d, F t) := intervalIntegral.integral_const_mul _ _
      _ ≤ E * ((2 * (2 : ℝ) ^ n) * (A + B / δ)) :=
        mul_le_mul_of_nonneg_left (hFinterval n hc hcd hd) hE
      _ = _ := by
        have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
        dsimp [D, E]
        field_simp
  have hcentral : (∫ t in -b 0..b 0, W t) ≤ D := by
    let E := δ ^ 2 / (2 * Real.pi)
    have hE : 0 ≤ E := by unfold E; positivity
    have h₀ : -b 0 ≤ b 0 := by linarith [hb 0]
    have hw0 (t : ℝ) : cauchyWeight δ t ≤ E := by
      dsimp [cauchyWeight, E]
      rw [← div_div]
      exact div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
    calc
      _ ≤ ∫ t in -b 0..b 0, E * F t :=
        intervalIntegral.integral_mono_on h₀ hi.intervalIntegrable
          ((hF.const_mul E).intervalIntegrable _ _)
          (fun t _ => mul_le_mul_of_nonneg_right (hw0 t) (hFn t))
      _ = E * (∫ t in -b 0..b 0, F t) := intervalIntegral.integral_const_mul _ _
      _ ≤ E * (A + B * b 0) := mul_le_mul_of_nonneg_left (henergy _ (hb 0)) hE
      _ = _ := by simp only [E, D, b, pow_zero, mul_one_div]
  have htrunc (n : ℕ) : (∫ t in -b n..b n, W t) ≤ D * (9 - 8 / (2 : ℝ) ^ n) := by
    induction n with
    | zero => convert hcentral using 1; norm_num
    | succ n ih =>
      have hstep : b n ≤ b (n + 1) := by rw [hb']; linarith [hb n]
      have hleft := hShell n le_rfl (neg_le_neg hstep) (by linarith [hb n, hb (n+1)])
        (fun t ht => by linarith [neg_abs_le t, ht.2])
      have hright := hShell n (by linarith [hb n, hb (n+1)]) hstep le_rfl
        (fun t ht => ht.1.trans (le_abs_self t))
      have he :
          (∫ t in -b (n + 1)..b (n + 1), W t) =
            (∫ t in -b (n + 1).. -b n, W t) +
              (∫ t in -b n..b n, W t) + ∫ t in b n..b (n + 1), W t := by
        rw [intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable,
          intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable]
      rw [he]
      apply (add_le_add (add_le_add hleft ih) hright).trans_eq
      rw [pow_succ]
      field_simp
      ring
  have ht : Tendsto b atTop atTop := by
    have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
      (inv_pos.mpr hδ)
    simpa only [b, div_eq_inv_mul] using ht
  have hlim := intervalIntegral_tendsto_integral hi (tendsto_neg_atTop_atBot.comp ht) ht
  apply le_of_tendsto' hlim
  intro n
  exact (htrunc n).trans ((mul_le_mul_of_nonneg_left
    (sub_le_self _ (by positivity)) hD).trans_eq (by unfold D; ring))

end

end MrtShortVariance

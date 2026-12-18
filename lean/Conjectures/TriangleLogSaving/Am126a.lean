import Mathlib
open MeasureTheory Set
open scoped Real FourierTransform
namespace Fejer126


noncomputable def damp (a : ℝ) (x : ℝ) : ℂ :=
  Complex.exp ((-(a * |x|) : ℝ):ℂ)

theorem transform_damp (a : ℝ) (ha : 0 < a) (v : ℝ) :
    let b := 2*π*v
    𝓕 (damp a) v = ((2*a/(a^2+b^2):ℝ):ℂ) := by
  intro b
  let c : ℂ := a - (b:ℂ) * Complex.I
  let d : ℂ := a + (b:ℂ) * Complex.I
  let F := fun x : ℝ => Complex.exp (((-2*π*x*v:ℝ):ℂ) * Complex.I) • damp a x
  have hc : 0 < c.re := by simp [c, ha]
  have hd : (-d).re < 0 := by simp [d, ha]
  have hn : c ≠ 0 := fun h => by rw [h, Complex.zero_re] at hc; exact lt_irrefl _ hc
  have hm : d ≠ 0 := fun h => by rw [h, neg_zero, Complex.zero_re] at hd; exact lt_irrefl _ hd
  have hleft (x : ℝ) (hx : x ∈ Iic (0:ℝ)) :
      F x = Complex.exp (c * (x:ℂ)) := by
    unfold F damp c b
    rw [smul_eq_mul, ← Complex.exp_add, abs_of_nonpos hx]
    congr 1
    push_cast
    ring
  have hright (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
      F x = Complex.exp (-d * (x:ℂ)) := by
    unfold F damp d b
    rw [smul_eq_mul, ← Complex.exp_add, abs_of_pos hx]
    congr 1
    push_cast
    ring

  have hL : IntegrableOn F (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic hc 0).congr_fun
      (fun x hx => (hleft x hx).symm) measurableSet_Iic
  have hR : IntegrableOn F (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hd 0).congr_fun
      (fun x hx => (hright x hx).symm) measurableSet_Ioi
  have hj : Disjoint (Iic (0:ℝ)) (Ioi 0) := disjoint_left.mpr fun x h k => not_lt_of_ge (show x ≤ 0 from h) (show 0 < x from k)
  have hsum := setIntegral_union hj measurableSet_Ioi hL hR
  rw [Iic_union_Ioi, setIntegral_univ] at hsum
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x : ℝ, F x) = _
  rw [hsum, setIntegral_congr_fun measurableSet_Iic (show EqOn F
        (fun x : ℝ => Complex.exp (c * (x:ℂ))) (Iic 0) from fun x h => hleft x h),
    setIntegral_congr_fun measurableSet_Ioi (show EqOn F
        (fun x : ℝ => Complex.exp (-d * (x:ℂ))) (Ioi 0) from fun x h => hright x h),
    integral_exp_mul_complex_Iic hc, integral_exp_mul_complex_Ioi hd]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  rw [div_add_div _ _ hn hm]
  have hprod : c*d = (a:ℂ)^2 + (b:ℂ)^2 := by
    unfold c d
    rw [mul_comm, ← sq_sub_sq, mul_pow, Complex.I_sq]
    ring
  rw [hprod]
  push_cast
  congr 1
  unfold c d
  ring

open Filter Asymptotics

theorem decay (L : ℝ) (hl : 2 ≤ L) :
    damp (2*L) =O[cocompact ℝ] fun x : ℝ => |x|^(-(2:ℝ)) := by
  refine isBigO_iff.mpr ⟨2,?_⟩
  filter_upwards [isCompact_singleton (x:=(0:ℝ)) |>.compl_mem_cocompact] with x hx
  have hne : x ≠ 0 := hx
  have hx' := abs_pos.mpr hne
  rw [damp,Complex.norm_exp,Complex.ofReal_re,Real.exp_neg,
    Real.norm_eq_abs,Real.rpow_neg hx'.le, Real.rpow_two,abs_of_pos (by positivity : 0 < (|x|^2)⁻¹)]
  have h := Real.pow_div_factorial_le_exp |x| hx'.le 2
  norm_num [Nat.factorial] at h
  have h₁ : x^2/2 ≤ Real.exp (2*L*|x|) :=
    h.trans (Real.exp_le_exp.mpr (by nlinarith))
  rw [sq_abs,inv_eq_one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem coeffDecay (L : ℝ) (hl : 2 ≤ L) :
    (𝓕 (damp (2*L))) =O[cocompact ℝ] fun x : ℝ => |x|^(-(2:ℝ)) := by
  have hp : 0 < L := by linarith
  refine isBigO_iff.mpr ⟨4*L,?_⟩
  filter_upwards [isCompact_singleton (x:=(0:ℝ)) |>.compl_mem_cocompact] with x hx
  have hne : x ≠ 0 := hx
  have hx' := abs_pos.mpr hne
  rw [transform_damp _ (by positivity),Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity),Real.norm_eq_abs,Real.rpow_neg hx'.le,
    Real.rpow_two,abs_of_pos (by positivity),← div_eq_mul_inv, sq_abs,
    show 2*(2*L) = 4*L by ring]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have h : 1 ≤ (2*π)^2 := by nlinarith [Real.pi_gt_three]
  rw [mul_pow (2*π)]
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg x)]

theorem shifted (L : ℝ) (hl : 2 ≤ L) (s : ℝ) :
    Summable (fun k : ℤ => Real.exp (-2*|s-(k:ℝ)*L|)) := by
  have ht : Summable (fun n : ℤ => damp (2*L) n) :=
    summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2))
      ((decay L hl).comp_tendsto Int.tendsto_coe_cofinite)
  refine (ht.norm.mul_left (Real.exp (2*|s|))).of_nonneg_of_le
    (fun _ => (Real.exp_pos _).le) ?_
  intro k
  rw [damp,Complex.norm_exp, Complex.ofReal_re,← Real.exp_add,Real.exp_le_exp]
  have he := abs_sub_le s 0 (s-(k:ℝ)*L)
  rw [sub_sub_cancel,sub_zero,zero_sub,abs_neg,abs_mul,abs_of_pos (by linarith : 0 < L)] at he
  linarith

noncomputable def coeff (L s : ℝ) (k : ℤ) :=
  4*Real.cos (2*π/L*(k:ℝ)*s)/(4+(2*π/L*(k:ℝ))^2)

noncomputable def W (L s : ℝ) := ∑' k : ℤ, Real.exp (-2*|s-(k:ℝ)*L|)

lemma real_term (L s : ℝ) (hl : 0 < L) (k : ℤ) :
    L*((𝓕 (damp (2*L)) (k:ℝ))*(fourier k (↑(s/L):UnitAddCircle))).re =
      coeff L s k := by
  rw [transform_damp _ (by positivity),fourier_coe_apply,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have e : 2 * (π:ℂ) * Complex.I * k * ↑(s/L:ℝ) / ↑(1:ℝ) =
      ((2*π/L*(k:ℝ)*s:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [e,Complex.exp_ofReal_mul_I_re, coeff]
  field_simp
  ring

theorem series (L : ℝ) (hl : 2 ≤ L) (s : ℝ) :
    HasSum (coeff L s) (L*W L s) := by
  have hL : 0 < L := by linarith
  have ht : Summable (fun n : ℤ => 𝓕 (damp (2*L)) n) :=
    summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2))
      ((coeffDecay L hl).comp_tendsto Int.tendsto_coe_cofinite)
  have hu : Summable (fun n : ℤ => 𝓕 (damp (2*L)) n * fourier n (↑(s/L):UnitAddCircle)) := by
    refine Summable.of_norm_bounded ht.norm (fun i => ?_)
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (show Continuous (damp (2*L)) by unfold damp; fun_prop)
    (by norm_num : (1:ℝ)<2) (decay L hl) ht (s/L)
  have hw : (∑' k : ℤ, damp (2*L) (s/L+k)) = (W L s:ℂ) := by
    rw [← (Equiv.neg ℤ).tsum_eq,W,Complex.ofReal_tsum]
    apply tsum_congr
    intro k
    rw [Equiv.neg_apply, Int.cast_neg, damp, Complex.ofReal_exp]
    congr 2
    rw [← sub_eq_add_neg, show s/L - (k:ℝ) = (s-k*L)/L by field_simp,abs_div,abs_of_pos hL]
    field_simp
  rw [hw] at h
  have g := (Complex.hasSum_re hu.hasSum).mul_left L
  rw [← h,Complex.ofReal_re] at g
  simpa only [real_term L s hL] using g

lemma major (L : ℝ) (hl : 2 ≤ L) (s : ℝ) (S : Finset ℤ) :
    |L*W L s - ∑ k ∈ S, coeff L s k| ≤
      L*W L 0 - ∑ k ∈ S, coeff L 0 k := by
  have h₁ := series L hl 0
  have h₂ := series L hl s
  have hn (k : ℤ) : |coeff L s k| ≤ coeff L 0 k := by
    rw [coeff,coeff,mul_zero,Real.cos_zero,mul_one,abs_div,
      abs_of_pos (by positivity : 0 < 4+(2*π/L*(k:ℝ))^2),
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _))
      (by positivity)
  have ha := (h₁.add h₂).summable.sum_le_tsum S (fun k _ =>
    (show 0 ≤ coeff L 0 k + coeff L s k by linarith [(abs_le.mp (hn k)).1]))
  have hb := (h₁.sub h₂).summable.sum_le_tsum S (fun k _ =>
    sub_nonneg.mpr (abs_le.mp (hn k)).2)
  rw [Finset.sum_add_distrib,(h₁.add h₂).tsum_eq] at ha
  rw [Finset.sum_sub_distrib,(h₁.sub h₂).tsum_eq] at hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Fejer126
open Fejer126

theorem Conjectures.TriangleLogSaving.Am126a : open MeasureTheory in
open scoped Classical in
∀ (L : ℝ) (K : ℕ), 2 ≤ L → L ≤ K →
 let d := 2*Real.pi/L
 let F := fun s : ℝ => ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
   4*Real.cos (d*((j:ℝ)-k)*s)/(4+(d*((j:ℝ)-k))^2)
 let w := fun (s : ℝ) (m : ℤ) => Real.exp (-2*|s-(m:ℝ)*L|)
 let D := fun s : ℝ => K*L*(∑' m : ℤ, w s m) - F s
 (∀ s : ℝ, Summable (w s) ∧ |D s| ≤ D 0) := by
  intro L K hl _ d F w D s
  refine ⟨shifted L hl s, ?_⟩
  let S := fun j : ℕ => (Finset.range K).image (fun k : ℕ => (j:ℤ)-k)
  have h (u : ℝ) : D u = ∑ j ∈ Finset.range K,
      (L*W L u - ∑ k ∈ S j, coeff L u k) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    unfold D F
    rw [mul_assoc (K:ℝ)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    unfold S
    have hinj : Function.Injective (fun k : ℕ => (j:ℤ)-k) := by
      intro k l hkl
      dsimp at hkl
      omega
    rw [Finset.sum_image hinj.injOn]
    apply Finset.sum_congr rfl
    intro k _
    unfold d coeff
    push_cast
    rfl
  rw [h,h]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => major L hl s (S j)))

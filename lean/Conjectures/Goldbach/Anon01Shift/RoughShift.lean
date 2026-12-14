import Conjectures.Goldbach.Anon03Single.AsIDefs
import Conjectures.Goldbach.MoebiusShiftedPrimesSubexpShift

noncomputable section
open Finset Filter
open scoped Classical ComplexConjugate
open ASingle.TI ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace DeltaShift

lemma common_prime_cost {H h : ℕ} (h₀ : 1 ≤ h) (hh : h ≤ H) :
    (h.primeFactors.card : ℝ) ≤ 2 * Real.log H := by
  have hp : (2:ℕ)^h.primeFactors.card ≤ H := calc
    _ = ∏ _p ∈ h.primeFactors, (2:ℕ) := by rw [prod_const]
    _ ≤ ∏ p ∈ h.primeFactors, p :=
      prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ H := (Nat.le_of_dvd h₀ (Nat.prod_primeFactors_dvd h)).trans hh
  have hl := Real.log_le_log (by positivity : (0:ℝ) < 2^h.primeFactors.card)
    (show (2:ℝ)^h.primeFactors.card ≤ H by exact_mod_cast hp)
  rw [Real.log_pow] at hl
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) h.primeFactors.card]

lemma rough_multiples {W p z : ℕ} (hp : p.Prime) (hz : 1 ≤ z) :
    (∑ d ∈ Icc 1 W, if z < p ∧ p ∣ d then (1:ℝ) / d else 0) ≤
      (1 + Real.log W) / z := by
  rw [← sum_filter]
  have hh := harmonic_le_one_add_log W
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  have hsub : (Icc 1 W).filter (fun d => z < p ∧ p ∣ d) ⊆
      (Icc 1 W).image (fun e => p*e) := by
    intro d hd
    obtain ⟨hd,_,e,rfl⟩ := mem_filter.mp hd
    obtain ⟨ha,hb⟩ := mem_Icc.mp hd
    exact mem_image.mpr ⟨e,mem_Icc.mpr ⟨(Nat.pos_of_mul_pos_left ha),
      (Nat.le_mul_of_pos_left _ hp.pos).trans hb⟩,rfl⟩
  have hnn : 0 ≤ Real.log W := Real.log_natCast_nonneg _
  by_cases hzp : z < p
  · refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    rw [sum_image (fun _ _ _ _ hx => Nat.eq_of_mul_eq_mul_left hp.pos hx)]
    refine le_trans ?_ (div_le_div_of_nonneg_right hh (Nat.cast_nonneg z))
    rw [sum_div]
    exact sum_le_sum fun e _ => by
      rw [Nat.cast_mul, one_div, mul_inv, div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (Nat.cast_le.mpr hzp.le))
        (by positivity)
  · simp only [hzp, false_and,filter_false,sum_empty]
    positivity

theorem rough_change {z W H h : ℕ} (hz : 1 ≤ z) (hw : 1 ≤ W) (hwH : W ≤ H)
    (hh : 1 ≤ h) (hhH : h ≤ H) :
    |roughD z W h| ≤ |roughD z W 1| + 2 * Real.log H * ((1 + Real.log H) / z) := by
  have hsub : rough z W h ⊆ rough z W 1 := by
    intro d hd
    obtain ⟨hd,_,hr⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hd, Nat.coprime_one_right d, hr⟩
  let S := rough z W 1 \ rough z W h
  have hS : S ⊆ Icc 1 W := fun d hd => (mem_filter.mp (mem_sdiff.mp hd).1).1
  let f (p d : ℕ) := if z < p ∧ p ∣ d then (1:ℝ) / d else 0
  have hf (p d) : 0 ≤ f p d := by unfold f; split <;> positivity
  have herr : (∑ d ∈ S, |(moebius d : ℝ) / (d:ℝ)|) ≤
      ∑ d ∈ Icc 1 W, ∑ p ∈ h.primeFactors, f p d := by
    refine le_trans (b := ∑ d ∈ S, ∑ p ∈ h.primeFactors, f p d) (sum_le_sum ?_)
      (sum_le_sum_of_subset_of_nonneg hS fun d _ _ => sum_nonneg fun p _ => hf p d)
    intro d hd
    obtain ⟨hd₁, hd₂⟩ := mem_sdiff.mp hd
    obtain ⟨hi, _, hr⟩ := mem_filter.mp hd₁
    have hd₀ : d ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hi).1
    obtain ⟨p,hp,hpd,hph⟩ := Nat.Prime.not_coprime_iff_dvd.mp
      (show ¬ d.Coprime h from fun hc => hd₂ (mem_filter.mpr ⟨hi,hc,hr⟩))
    have hpz := hr.2 p (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd₀⟩)
    refine le_trans ?_ (single_le_sum (f := fun p => f p d) (fun p _ => hf p d)
      (Nat.mem_primeFactors.mpr ⟨hp,hph,Nat.ne_of_gt hh⟩))
    unfold f
    rw [abs_div, Nat.abs_cast, ite_eq_left (And.intro hpz hpd)]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (abs_moebius_le_one (n := d))) (by positivity)
  have hid : roughD z W h = roughD z W 1 - ∑ d ∈ S, (moebius d : ℝ) / (d : ℝ) := by
    unfold S roughD
    rw [sum_sdiff_eq_sub hsub,sub_sub_cancel]
  rw [hid]
  refine (abs_sub _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans
    (herr.trans ?_)))
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ ((1 + Real.log H) / (z:ℝ)) ?_).trans ?_
  · intro p hp
    exact (rough_multiples (W := W) (Nat.prime_of_mem_primeFactors hp) hz).trans
      (div_le_div_of_nonneg_right (add_le_add le_rfl
        (Real.log_le_log (by positivity) (Nat.cast_le.mpr hwH))) (by positivity))
  · rw [nsmul_eq_mul]
    have hl := Real.log_natCast_nonneg H
    exact mul_le_mul_of_nonneg_right (common_prime_cost hh hhH) (by positivity)

lemma big_growth {ε : ℝ} (he1 : ε < 1) (A : ℝ) :
    ∀ᶠ H : ℕ in atTop,
      let L := Real.log (H:ℝ)
      L^A ≤ (⌊Real.exp (L^(1-ε/8))⌋₊ : ℝ) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg := GoldbachSubexpMajor.eventually_C_log_pow_le_exp_rpow 2 (max 1 A) (1-ε/8)
    (by linarith)
  filter_upwards [ht.eventually hg,ht.eventually_ge_atTop 1] with H hb hl L
  have hL : 1 ≤ L := hl
  have h1 := Real.one_le_rpow hL (le_trans zero_le_one (le_max_left (1:ℝ) A))
  refine (Real.rpow_le_rpow_of_exponent_le hL (le_max_right 1 A)).trans ?_
  have h2 := Nat.lt_floor_add_one (Real.exp (L^(1-ε/8)))
  change 2 * L ^ max 1 A ≤ Real.exp (L^(1-ε/8)) at hb
  linarith

lemma rough_absorb {A L z : ℝ} (hL : 10 ≤ L) (hz : L^(A+4) ≤ z) :
    1/L^(A+1) + 2 * L * ((1 + L)/z) ≤ 1/L^A := by
  have hl : 0 < L := by linarith
  have hw : 0 < L^(A+4) := by positivity
  have ht : 2 * L * (1+L) ≤ L^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg L)]
  calc
    _ ≤ 1/L^(A+1) + 2 * L * ((1 + L)/L^(A+4)) := by gcongr
    _ ≤ 1/L^(A+1) + L^3 / L^(A+4) := by
      rw [← mul_div_assoc]
      gcongr
    _ = 2/L^(A+1) := by
      rw [show A+4 = (A+1) + (3:ℝ) by ring, Real.rpow_add hl (A+1) 3,
        show L^(3:ℝ) = L^(3:ℕ) by norm_cast]
      field_simp
      ring
    _ ≤ _ := by
      rw [Real.rpow_add_one hl.ne']
      field_simp
      linarith

theorem rough_all {z W H h : ℕ} {A : ℝ} (hL : 10 ≤ Real.log H)
    (hz : 1 ≤ z) (hw : 1 ≤ W) (hwH : W ≤ H)
    (hh : 1 ≤ h) (hhH : h ≤ H)
    (hlarge : (Real.log H)^(A+4) ≤ (z:ℝ))
    (hone : |roughD z W 1| ≤ 1/(Real.log H)^(A+1)) :
    |roughD z W h| ≤ 1/(Real.log H)^A :=
  (rough_change hz hw hwH hh hhH).trans ((add_le_add hone le_rfl).trans
    (rough_absorb hL hlarge))

end DeltaShift
end

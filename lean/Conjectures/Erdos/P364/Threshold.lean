import Conjectures.Erdos.P364.Arithmetic
import Conjectures.Erdos.P364.Conclusion
import Conjectures.Erdos.P364.Masks

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- FineFrame.lean -/
section
namespace BealWork.Cover.Fine
open Filter Topology NumberField Real BealWork.Triples BealWork.Weighted
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
variable {s i z : Ω} {n : ℕ} {ε : ℝ}

private lemma log_step {x : ℝ} (hx : 0 < x) :
    log (x+1) - log x ≤ (x⁻¹ + (x+1)⁻¹) / 2 := by
  rw [← log_div (by positivity) hx.ne']
  refine (self_le_sinh_iff.mpr (log_nonneg ((one_le_div hx).mpr (by linarith)))).trans ?_
  rw [sinh_log (by positivity)]
  exact le_of_eq (by field_simp; ring)

private lemma euler_lower : 0.57720 ≤ eulerMascheroniConstant := by
  let f (n : ℕ) := (harmonic n : ℝ) - log n - (n:ℝ)⁻¹/2
  have h : Tendsto f atTop (𝓝 eulerMascheroniConstant) := by
    simpa using tendsto_harmonic_sub_log.sub
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).div_const 2)
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop 128] with n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have hh : 5.433147 ≤ (harmonic 128 : ℝ) := by norm_num
    have hl := log_pow (2:ℝ) 7
    norm_num at hl
    dsimp only [f]; rw [Nat.cast_ofNat]
    linarith only [hh, hl, log_two_lt_d9]
  | succ n hn ih =>
    refine ih.trans ?_
    have hn' : 0 < n := by omega
    dsimp only [f]
    rw [harmonic_succ]
    push_cast
    linear_combination log_step (x := n) (by positivity)

private lemma log_lower : 1.83787 ≤ log (2 * π) := by
  have h : log ((2:ℝ)^37 * (1+0.08743)) ≤ log ((2 * π)^14) :=
    log_le_log (by positivity)
      ((show _ ≤ (6.28318:ℝ)^14 by norm_num).trans
        (pow_le_pow_left₀ (by positivity) (by linarith [pi_gt_d6]) _))
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at h
  linarith only [h, log_two_gt_d9, le_log_one_add_of_nonneg (x := 0.08743) (by norm_num)]



theorem theta_tight : Spectral.theta qBand ≤ -0.99221 := by
  unfold Spectral.theta
  rw [qBand_ratio]
  dsimp only
  rw [show (8:ℝ)-1=7 by norm_num,log_eight,log_mul (by positivity) (by positivity),log_exp]
  linarith only [log_lower,euler_lower,seven_lower,log_two_lt_d9]

def UnitRowBound (s i z : Ω) (n : ℕ) (l : FinPlace (pointField s i z) → ℕ) (m : ℕ) : Prop :=
  wsum (fun v : FinPlace (pointField s i z) =>
      psi n v.resPrime.val + 2*R*delta s i z m v -
        2*charge n v.resPrime.val * Metric.unitS s i z m (l v)) ≤
    R * (Metric.unitJ s i z m + log 8 + log 12 + 4*(-0.99221))

lemma unit_row_rearrange (a : Axis s i) (h : Point i n z)
    {l : FinPlace (pointField s i z) → ℕ} {m : ℕ} (hi : UnitRowBound s i z n l m) :
    localTotal n + log 2 * weightTotal n ≤
      R * (Metric.unitJ s i z m - 2*wsum (delta s i z m) +
        log 8 + log 12 + 4*(-0.99221)) +
      wsum (penalty n l (Metric.unitS s i z m)) := by
  have ht := (((bare_total n).add ((total_wsum (split_height a h m).finite).mul (2*R))).sub
    (penalty_total n l (Metric.unitS s i z m))).eq
  unfold UnitRowBound at hi
  unfold penalty at ht ⊢
  rw [ht] at hi
  linarith only [hi]

theorem unit_row_limit (a : Axis s i) (h : Point i n z) (he : ε ≤ 1/2)
    (ha : ∀ σ : pointField s i z →+* ℂ, frameAt h σ ε)
    (l : FinPlace (pointField s i z) → ℕ)
    (hi : ∀ m, UnitRowBound s i z n l m) :
    localTotal n ≤ R * (2*splitHeight n + log ((degree s i z:ℝ)/2) +
      log 8 + log 12 + 4*(-0.99221)) + 2*ε*weightTotal n := by
  have hv := Metric.unitHeight_limit a h he ha
  have hf := penalty_limit n l (f := Metric.unitS s i z) (Metric.unitS_limit a h he ha)
  have hc := (((((hv.add_const (log 8)).add_const (log 12)).add_const (4*(-0.99221))).const_mul R).add hf)
  have hh := ge_of_tendsto' hc (fun m => unit_row_rearrange a h (hi m))
  have h1 := penalty_upper n l (Metric.S_upper a h he ha)
  have h2 := mul_nonpos_of_nonneg_of_nonpos R_pos.le (Metric.j_upper h he ha)
  linarith only [hh,h1,h2]

theorem unit_test_inequality (a : Axis s i) (h : Point i n z)
    (l : FinPlace (pointField s i z) → ℕ) (hl : Placement s i z n l) (m : ℕ)
    : UnitRowBound s i z n l m := by
  have := point_galois a h
  have := point_totally_complex s h
  have hb := quadratic_inequality (qData a h l hl m)
  unfold QInput.Bound at hb
  have hw : (qData a h l hl m).band.width = R := qBand_width
  have he : (qData a h l hl m).band.len = log 8 := qBand_len
  simp only [qData_j,qData_S,qData_psi,qData_delta,hw,he] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ R_pos.le
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left theta_tight (by norm_num))


theorem total_tight (hn : 1 < n) (he : 4 ∣ n) (hr : Regular n) :
    total n ≤ R*((log n+log 2)/6 + 0.00009 + log 72 + log 8 + 4*(-0.99221)) := by
  obtain ⟨s,i,z,a,h⟩ := cover_exists hn
  obtain ⟨l,hl⟩ := placement_exists a h he (stable_threshold hn hr)
  let k := degree s i z
  let ε := err n k
  obtain ⟨hk,hu,hd⟩ := degree_bounds a h
  obtain ⟨_,heps,hfull,hb⟩ := err_bounds k hn hr
  have hframe := unit_row_limit a h hb (arch_frame a h) l (unit_test_inequality a h l hl)
  change 2 ≤ k at hk
  change k ≤ 12 at hu
  change k ∣ 24 at hd
  change ε ≤ _ at heps
  change k = 12 → ε = 0 at hfull
  have hx : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hfee : R*log ((k:ℝ)/2) + 2*ε*weightTotal n ≤ R*log 6 := by
    rcases eq_or_lt_of_le hu with e|e
    · rw [hfull e,e,show ((12:ℕ):ℝ)/2 = 6 by norm_num]
      simp
    have herr := off_diagonal hx hr.1 (weightTotal_le (by omega : 0 < n))
      (weightTotal_nonneg n) heps
    exact le_trans (add_le_add_right herr _) (degree_saving hk (small_degree hd e))
  have hh := mul_le_mul_of_nonneg_left (split_height_bound hx hr.1) R_pos.le
  rw [log_product_band]
  linarith only [hh,hfee,hframe,total_le n]


theorem weighted_tight (hn : 1 < n) (he : 4 ∣ n) (hr : Regular n) (ht : Triple n) :
    A₀ * logWeight n < (if n.factorization 2 = 2 then (12.70684:ℝ) else 12.86074) := by
  have h := (total_lower hn he).trans (total_tight hn he hr)
  rw [simple_eq_one ht.2.1,simple_eq_one (powerful_neighbors hn ht),Nat.cast_one,log_one,
    mul_zero,mul_zero] at h
  have h₀ : A₀ * logWeight n ≤ bandConstant + lambdaTwo (n.factorization 2)*log 2 - 0.12084*R := by
    unfold bandConstant
    unfold A₀ at h ⊢
    linarith only [h]
  have h₁ := lambdaTwo_rounding (n.factorization 2)
  split <;> split at h₁ <;> first | contradiction | linarith only [h₀,h₁,R_bounds.1]

end
end BealWork.Cover.Fine
end

/- FineHeight.lean -/
section
namespace BealWork.Triples
open Real

lemma two_in_third {n : ℕ} (hn : 1 < n) (he : 4 ∣ n) (hm : n.factorization 2 ≠ 2) :
    2 ≤ thirdPart n := by
  have ht := two_center hn he
  have hp : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_trans (by decide : 2 ∣ 4) he,by omega⟩
  exact Nat.le_of_dvd (third_pos n)
    (Finset.dvd_prod_of_mem (fun p : ℕ => p) (Finset.mem_filter.mpr ⟨hp,by omega⟩))

lemma log_tight_regular {n : ℕ} (hn : 1 < n) (he : 4 ∣ n) (hr : Regular n) (ht : Triple n) :
    log n + 3 * log (oddPart n) <
      (if n.factorization 2 = 2 then 107 else 108) * log 2 := by
  have hw := BealWork.Cover.Fine.weighted_tight hn he hr ht
  have ho : (0:ℝ) < oddPart n := by exact_mod_cast oddPart_pos n
  have hm := Real.log_le_log ho
    (show (oddPart n : ℝ) ≤ thirdPart n by
      exact_mod_cast Nat.le_of_dvd (third_pos n) (oddPart_dvd_third ht.2.1))
  have hl : 0.171724 * logWeight n ≤ A₀ * logWeight n := by
    apply mul_le_mul_of_nonneg_right A₀_gt.le
    unfold logWeight
    have := log_natCast_nonneg n
    have := log_natCast_nonneg (thirdPart n)
    have := log_natCast_nonneg (extraPart n)
    linarith
  have hv := hl.trans_lt hw
  unfold logWeight at hv
  split_ifs at hv ⊢ with h
  · linarith only [hv,hm,log_natCast_nonneg (extraPart n),log_natCast_nonneg (thirdPart n),
      log_two_gt_d9]
  · have h₂ := Real.log_le_log (show (0:ℝ)<2 by norm_num)
      (show (2:ℝ) ≤ thirdPart n by exact_mod_cast two_in_third hn he h)
    linarith only [hv,hm,h₂,log_natCast_nonneg (extraPart n),log_two_gt_d9]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
theorem fine_height {n : ℕ} (hn : 1 < n) (he : 4 ∣ n) (ht : Triple n) :
    n * (oddPart n)^3 < 2^108 := by
  have hp := oddPart_pos n
  have hn' : 0 < n := by omega
  have lh : log n + 3 * log (oddPart n) < 108 * log 2 := by
    by_cases hl : 27.4 ≤ log n
    · have hr : Regular n := ⟨hl,by
        rw [simple_eq_one ht.2.1,Nat.cast_one,log_one]
        linarith⟩
      have h := log_tight_regular hn he hr ht
      split at h <;> linarith only [h,log_two_gt_d9]
    obtain ⟨a,ha,hh⟩ := square_cube hn' ht.2.1
    have hs : oddPart n ^ 3 ≤ n := by
      exact (Nat.le_mul_of_pos_left _ (pow_pos ha 2)).trans_eq hh.symm
    have hb : ((oddPart n:ℝ)^3) ≤ n := by exact_mod_cast hs
    have hh' := log_le_log (by positivity) hb
    rw [log_pow,Nat.cast_ofNat] at hh'
    linarith only [hh',hl,log_two_gt_d9]
  have h : ((n * (oddPart n)^3 : ℕ):ℝ) < 2^108 := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    push_cast
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num at lh ⊢
    exact lh
  exact_mod_cast h

theorem fine_square_bound {n A : ℕ} (hn : 1 < n) (he : 4 ∣ n) (ht : Triple n)
    (ha : n = A^2 * oddPart n^3) :
    A * oddPart n^3 < 2^54 := by
  have hh : (A * oddPart n^3)^2 < (2^54)^2 := by
    rw [mul_pow,sq (oddPart n^3),← mul_assoc,← pow_mul]
    exact lt_of_eq_of_lt (congrArg (· * oddPart n^3) ha.symm) (fine_height hn he ht)
  exact lt_of_not_ge (fun e => (not_lt.mpr (Nat.pow_le_pow_left e 2)) hh)

end BealWork.Triples
end

/- DivThree.lean -/
section
namespace BealWork.Triples
open Real

lemma active_three_refined {m r : ℕ} (hm : 2 ≤ m) :
    target m - allowance 3 m r + 1.064 ≤ credit 3 m r := by
  have hr : 0 ≤ (if r = 1 then R/2 else 0) := by split <;> linarith [R_pos]
  rw [credit,ite_eq_left hm,active,allowance,ite_eq_right (by omega : m ≠ 1)]
  norm_num only [show ¬ (3:ℕ) = 2 by decide,ite_true,ite_false]
  rcases eq_or_lt_of_le hm with h|h
  · subst m
    rw [target_two,Nat.cast_ofNat,show (2:ℝ)*(2-1) = 2 by norm_num,gain_two]
    linarith only [hr,Y_bounds.2,R_bounds.1]
  have hx : (3:ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m from h)
  have hh := gain_lower (m := 2*((m:ℝ)-1)) (by linarith)
  linarith only [hr,hh,target_upper h,R_bounds.1,star_bounds.2]

theorem total_three_lower {n : ℕ} (hn : 1 < n) (he : 4 ∣ n) (ht : Triple n) (hd : 3 ∣ n) :
    Y * log n + A₀ * (logWeight n - log n) -
      (Y * log (simplePart n) + R/2 * log (simplePart (n^2-1)) +
        lambdaTwo (n.factorization 2)*log 2 + R/2 * log 3) + 1.064 * log 3 ≤ total n := by
  have hs : (1.064:ℝ)*log 3 = ∑ p ∈ primesFor n, (if p = 3 then 1.064 else 0) * log p := by
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',ite_eq_left (primesFor_three n),Nat.cast_ofNat]
  rw [hs,← sum_target (by omega : 0 < n),← sum_allowance,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  rw [← sub_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
  by_cases h3 : p = 3
  · subst p
    rw [ite_eq_left rfl]
    exact active_three_refined (val_ge_two ht.2.1 (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_three,hd,by omega⟩))
  rw [ite_eq_right h3,add_zero]
  rcases le_or_gt 2 (n.factorization p) with h|h
  · exact active_lower h
  have hne : p ≠ 2 := by
    rintro rfl
    exact not_lt_of_ge (two_center hn he) h
  exact inactive_lower hne h (fun h => (h3 h).elim)

lemma weight_three {n : ℕ} (hn : 1 < n) (he : 4 ∣ n) (hr : Regular n)
    (ht : Triple n) (hd : 3 ∣ n) :
    A₀ * logWeight n + 1.064 * log 3 < 12.86074 := by
  have h := (total_three_lower hn he ht hd).trans (BealWork.Cover.Fine.total_tight hn he hr)
  rw [simple_eq_one ht.2.1,simple_eq_one (powerful_neighbors hn ht),Nat.cast_one,log_one,
    mul_zero,mul_zero] at h
  have h₀ : A₀ * logWeight n + 1.064 * log 3 ≤
      bandConstant + lambdaTwo (n.factorization 2)*log 2 - 0.12084*R := by
    unfold bandConstant
    unfold A₀ at h ⊢
    linarith only [h]
  have h₁ := lambdaTwo_rounding (n.factorization 2)
  split at h₁ <;> linarith only [h₀,h₁,R_bounds.1]

lemma weight_scalar (n : ℕ) : 0.171724 * logWeight n ≤ A₀ * logWeight n := by
  apply mul_le_mul_of_nonneg_right A₀_gt.le
  unfold logWeight
  have := log_natCast_nonneg n
  have := log_natCast_nonneg (thirdPart n)
  have := log_natCast_nonneg (extraPart n)
  linarith

lemma weight_odd {n : ℕ} (ht : Powerful n) :
    log (oddPart n) ≤ log (thirdPart n) :=
  Real.log_le_log (by exact_mod_cast oddPart_pos n : 0 < (oddPart n:ℝ))
    (show (oddPart n : ℝ) ≤ thirdPart n by
      exact_mod_cast Nat.le_of_dvd (third_pos n) (oddPart_dvd_third ht))

lemma log_small {n : ℕ} (hn : 1 < n) (ht : Powerful n) (hl : ¬ 27.4 ≤ log n) :
    log n + 3 * log (oddPart n) < 80 * log 2 := by
  obtain ⟨a,ha,hh⟩ := square_cube (by omega : 0 < n) ht
  have hs : oddPart n ^ 3 ≤ n := (Nat.le_mul_of_pos_left _ (pow_pos ha 2)).trans_eq hh.symm
  have hb : ((oddPart n:ℝ)^3) ≤ n := by exact_mod_cast hs
  have := oddPart_pos n
  have hh' := log_le_log (by positivity) hb
  rw [log_pow,Nat.cast_ofNat] at hh'
  linarith only [hh',hl,log_two_gt_d9]

lemma square_from_logs {n A t : ℕ} (hn : 1 < n) (ha : n = A^2 * oddPart n^3)
    (h : log n + 3 * log (oddPart n) < 2 * (t:ℝ) * log 2) :
    A * oddPart n^3 < 2^t := by
  have hp := oddPart_pos n
  have hn' : 0 < n := by omega
  have hu : ((n * (oddPart n)^3 : ℕ):ℝ) < (2^t)^2 := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    push_cast
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    push_cast
    linarith only [h]
  have hh : (A * oddPart n^3)^2 < (2^t)^2 := by
    rw [mul_pow,sq (oddPart n^3),← mul_assoc,← pow_mul,← ha,pow_mul]
    exact_mod_cast hu
  exact lt_of_not_ge (fun e => (not_lt.mpr (Nat.pow_le_pow_left e 2)) hh)

set_option maxRecDepth 5000 in
theorem div_three_bound {n A : ℕ} (hn : 1 < n) (he : 4 ∣ n) (ht : Triple n)
    (ha : n = A^2 * oddPart n^3) (hd : 3 ∣ n) (hb : 6 ≤ oddPart n) :
    A * oddPart n^3 < 2^49 := by
  apply square_from_logs hn ha
  push_cast
  by_cases hl : 27.4 ≤ log n
  · have hr : Regular n := ⟨hl,by
      rw [simple_eq_one ht.2.1,Nat.cast_one,log_one]
      linarith⟩
    have hw := weight_three hn he hr ht hd
    have hm := weight_scalar n
    have hb' := Real.log_le_log (show (0:ℝ)<6 by norm_num)
      (show (6:ℝ) ≤ oddPart n by exact_mod_cast hb)
    rw [log_six] at hb'
    unfold logWeight at hw hm
    linarith only [hw,hm,hb',weight_odd ht.2.1,log_natCast_nonneg (extraPart n),
      log_two_gt_d9,log_three_gt_d9]
  linarith only [log_small hn ht.2.1 hl,log_two_gt_d9]

end BealWork.Triples
end

/- BandTwo.lean -/
section
namespace BealWork.Triples
open Real

lemma split_two {n A b : ℕ} (hn : 1 < n) (ha : n = A^2*b^3) :
    n.factorization 2 = 2 * A.factorization 2 + 3 * b.factorization 2 := by
  have h : A^2*b^3 ≠ 0 := ha ▸ (by omega : n ≠ 0)
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp h
  rw [ha,Nat.factorization_mul h1 h2,Nat.factorization_pow,Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul]

lemma two_extra {n : ℕ} (hn : 1 < n) (he : 4 ∣ n) :
    2^(n.factorization 2 - 3) ≤ extraPart n := by
  have hp : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_trans (by decide : 2 ∣ 4) he,by omega⟩
  exact Nat.le_of_dvd (extra_pos n)
    (Finset.dvd_prod_of_mem (fun p : ℕ => p^(n.factorization p - 3)) hp)

lemma log_large_b {b : ℕ} (hb : 4096 ≤ b) : 12*log 2 ≤ log b := by
  have hu : (2:ℝ)^12 ≤ b := by exact_mod_cast (show 2^12 ≤ b from hb)
  have := log_le_log (by norm_num : (0:ℝ)<2^12) hu
  rw [log_pow] at this
  norm_num at this
  exact this

lemma log_four_extra {n : ℕ} (hn : 1 < n) (he : 4 ∣ n) (hm : n.factorization 2 = 4) :
    log 2 ≤ log (extraPart n) := by
  have h := two_extra hn he
  rw [hm,show (4:ℕ)-3=1 from rfl,pow_one] at h
  exact log_le_log (by norm_num) (by exact_mod_cast h)

lemma log_five_extra {n : ℕ} (hn : 1 < n) (he : 4 ∣ n) (hm : 5 ≤ n.factorization 2) :
    2 * log 2 ≤ log (extraPart n) := by
  have h := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 2 ≤ n.factorization 2 - 3)).trans (two_extra hn he)
  have := log_le_log (by norm_num : (0:ℝ)<2^2)
    (show (2:ℝ)^2 ≤ extraPart n by exact_mod_cast h)
  rwa [log_pow,Nat.cast_ofNat] at this

lemma log_four_third {n A : ℕ} (hn : 1 < n) (he : 4 ∣ n) (ht : Triple n)
    (ha : n = A^2 * oddPart n^3) (hm : n.factorization 2 = 4) :
    log 2 + log (oddPart n) ≤ log (thirdPart n) := by
  have ht' := split_two hn ha
  have ho : 0 < oddPart n := oddPart_pos n
  have hco : Nat.Coprime 2 (oddPart n) := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rw [Nat.prime_two.dvd_iff_one_le_factorization ho.ne']
    omega)
  have h2 : 2 ∣ thirdPart n := by
    have hp : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_trans (by decide : 2 ∣ 4) he,by omega⟩
    exact Finset.dvd_prod_of_mem (fun p : ℕ => p) (Finset.mem_filter.mpr ⟨hp,by omega⟩)
  have hle := Nat.le_of_dvd (third_pos n)
    (hco.mul_dvd_of_dvd_of_dvd h2 (oddPart_dvd_third ht.2.1))
  rw [← log_mul (by norm_num) (by positivity)]
  exact log_le_log (by positivity) (by exact_mod_cast hle)

theorem bound_v2_eq_two {n A : ℕ} (hn : 1 < n) (he : 4 ∣ n) (ht : Triple n)
    (ha : n = A^2 * oddPart n^3) (hb : 4096 ≤ oddPart n) (hm : n.factorization 2 = 2) :
    A * oddPart n^3 < 2^53 := by
  apply square_from_logs hn ha
  push_cast
  by_cases hl : 27.4 ≤ log n
  · have hr : Regular n := ⟨hl,by
      rw [simple_eq_one ht.2.1,Nat.cast_one,log_one]
      linarith⟩
    have hw := BealWork.Cover.Fine.weighted_tight hn he hr ht
    rw [ite_eq_left hm] at hw
    have hj := weight_scalar n
    unfold logWeight at hw hj
    linarith only [hw,hj,log_large_b hb,weight_odd ht.2.1,log_natCast_nonneg (extraPart n),
      log_two_gt_d9]
  linarith only [log_small hn ht.2.1 hl,log_two_gt_d9]

theorem bound_v2_ge_four {n A : ℕ} (hn : 1 < n) (he : 4 ∣ n) (ht : Triple n)
    (ha : n = A^2 * oddPart n^3) (hb : 4096 ≤ oddPart n) (hm : 4 ≤ n.factorization 2) :
    A * oddPart n^3 < 2^52 := by
  apply square_from_logs hn ha
  push_cast
  by_cases hl : 27.4 ≤ log n
  · have hr : Regular n := ⟨hl,by
      rw [simple_eq_one ht.2.1,Nat.cast_one,log_one]
      linarith⟩
    have hw := BealWork.Cover.Fine.weighted_tight hn he hr ht
    rw [ite_eq_right (by omega : n.factorization 2 ≠ 2)] at hw
    have hj := weight_scalar n
    unfold logWeight at hw hj
    rcases eq_or_lt_of_le hm with e|e
    · linarith only [hw,hj,log_large_b hb,log_four_third hn he ht ha e.symm,
        log_four_extra hn he e.symm,log_two_gt_d9]
    · linarith only [hw,hj,log_large_b hb,weight_odd ht.2.1,log_five_extra hn he e,log_two_gt_d9]
  linarith only [log_small hn ht.2.1 hl,log_two_gt_d9]

end BealWork.Triples
end

/- SparseProof.lean -/
section
namespace BealWork.Sieve
open BealWork.Triples

lemma unit_band {A b : ℕ} (ha : 0 < A) (hb : 0 < b) (h4 : 4 ∣ A^2*b^3)
    (h9 : A % 9 = 1 ∨ A % 9 = 8)
    (hu : A*b^3 < 2^54)
    (h2 : 2 ∣ A → A*b^3 < 2^53)
    (h4' : 4 ∣ A ∨ (2 ∣ b ∧ 2 ∣ A) → A*b^3 < 2^52)
    (pass : (if b % 2 = 0 then
        (progression b 1 18 (2^54) && progression b 17 18 (2^54)) &&
        (progression b 8 18 (2^52) && progression b 10 18 (2^52))
      else
        (progression b 10 36 (2^53) && progression b 26 36 (2^53)) &&
        (progression b 8 36 (2^52) && progression b 28 36 (2^52))) = true) :
    reject (A^2*b^3) = true := by
  split at pass
  · rename_i he
    simp only [Bool.and_eq_true] at pass
    by_cases e : 2 ∣ A
    · have hl := h4' (Or.inr ⟨by omega,e⟩)
      rcases h9 with e9|e9
      · exact progression_test hb (by decide) pass.2.2 (by omega) hl (by omega)
      · exact progression_test hb (by decide) pass.2.1 (by omega) hl (by omega)
    rcases h9 with e9|e9
    · exact progression_test hb (by decide) pass.1.1 (by omega) hu (by omega)
    · exact progression_test hb (by decide) pass.1.2 (by omega) hu (by omega)
  · rename_i he
    simp only [Bool.and_eq_true] at pass
    have ha2 := scale_divides h4
    rw [scale,ite_eq_right he] at ha2
    by_cases e : 4 ∣ A
    · have hl := h4' (Or.inl e)
      rcases h9 with e9|e9
      · exact progression_test hb (by decide) pass.2.2 (by omega) hl (by omega)
      · exact progression_test hb (by decide) pass.2.1 (by omega) hl (by omega)
    have hl := h2 ha2
    rcases h9 with e9|e9
    · exact progression_test hb (by decide) pass.1.1 (by omega) hl (by omega)
    · exact progression_test hb (by decide) pass.1.2 (by omega) hl (by omega)

lemma progression_start {A b d M : ℕ} (hb : 0 < b) (ha : 0 < A) (hd : 0 < d)
    (h : progression b d d M = true) (hda : d ∣ A) (ht : A*b^3 < M) :
    reject (A^2*b^3) = true :=
  progression_test hb hd h (Nat.le_of_dvd ha hda) ht (Nat.dvd_sub hda (dvd_refl _))

lemma v2_bounds {n A b : ℕ} (hn : 1 < n) (he : 4 ∣ n) (ht : Triple n)
    (ha : n = A^2 * oddPart n^3) (hb : 4096 ≤ oddPart n) (hb' : b = oddPart n) :
    (2 ∣ A → A*b^3 < 2^53) ∧
    (4 ∣ A ∨ (2 ∣ b ∧ 2 ∣ A) → A*b^3 < 2^52) := by
  subst b
  have hx : A ≠ 0 := by
    rintro rfl
    simp at ha
    omega
  have ho := (oddPart_pos n).ne'
  have hl := bound_v2_ge_four hn he ht ha hb
  have hs := split_two hn ha
  constructor
  · intro hd
    have hh := (Nat.prime_two.dvd_iff_one_le_factorization hx).mp hd
    rcases eq_or_ne (n.factorization 2) 2 with e|e
    · exact bound_v2_eq_two hn he ht ha hb e
    have := hl (by omega)
    omega
  rintro (h4|⟨hb2,ha2⟩)
  · have hh := (Nat.prime_two.pow_dvd_iff_le_factorization hx).mp
      (show 2^2 ∣ A from h4)
    exact hl (by omega)
  have h1 := (Nat.prime_two.dvd_iff_one_le_factorization hx).mp ha2
  have h2 := (Nat.prime_two.dvd_iff_one_le_factorization ho).mp hb2
  exact hl (by omega)

set_option maxHeartbeats 1000000 in
theorem sparse_sound {n A : ℕ} (hn : 1 < n) (he : 4 ∣ n) (ht : Triple n)
    (ha : n = A^2 * oddPart n^3) (hA : 0 < A) (hb : 8192 ≤ oddPart n)
    (h : sparse (oddPart n) = true) : False := by
  let b := oddPart n
  have ht0 := fine_square_bound hn he ht ha
  have h3 := fun h3 => div_three_bound hn he ht ha h3 (by omega)
  have ht' := small_center ha ht0 hb
  have hv : 0 < b := oddPart_pos n
  have hv' : 0 < scale b := by unfold scale; split <;> decide
  have hh : 4 ∣ A^2*b^3 := by rw [← ha]; exact he
  have hd := scale_divides hh
  have h0 : reject (A^2*b^3) = false := by rw [← ha]; exact reject_sound hn ht' ht
  have hs := (Nat.coprime_div_gcd_of_squarefree (n:=p512) (squarefree_oddPart n)).gcd_eq_one
  change sparse b = true at h
  rw [sparse,ite_eq_left hs] at h
  suffices reject (A^2*b^3) = true by rw [h0] at this; contradiction
  split at h
  · rename_i hdiv
    apply progression_start hv hA hv' h hd
    apply h3
    rw [ha]
    exact dvd_mul_of_dvd_right ((Nat.dvd_of_mod_eq_zero hdiv).trans
      (dvd_pow_self b (by decide : 3 ≠ 0))) _
  rename_i hdiv
  rw [Bool.and_eq_true] at h
  by_cases hda : 3 ∣ A
  · have hco : Nat.Coprime 3 (scale b) := by unfold scale; split <;> decide
    apply progression_start hv hA (by positivity) h.1 (hco.mul_dvd_of_dvd_of_dvd hda hd)
    apply h3
    rw [ha]
    exact dvd_mul_of_dvd_left (hda.trans (dvd_pow_self A (by decide : 2 ≠ 0))) _
  have h9 := mod_nine hn ht ha (by
    rw [ha]
    exact not_div_three hda (show ¬ 3 ∣ b by omega))
  obtain ⟨h1,h2⟩ := v2_bounds hn he ht ha (by omega) (rfl : b = oddPart n)
  exact unit_band hA hv hh h9 ht0 h1 h2 h.2

end BealWork.Sieve
end

/- ThreePower.lean -/
section
namespace BealWork.Triples
open Real

theorem total_high_three {n : ℕ} (hn : 1 < n) (he : 4 ∣ n) (_ht : Triple n) (hd : 27 ∣ n^2-1) :
    Y * log n + A₀ * (logWeight n - log n) -
      (Y * log (simplePart n) + R/2 * log (simplePart (n^2-1)) +
        lambdaTwo (n.factorization 2)*log 2 + R/2 * log 3) + 2.020 * log 3 ≤ total n := by
  have hs : (2.020:ℝ)*log 3 = ∑ p ∈ primesFor n, (if p = 3 then 2.020 else 0) * log p := by
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',ite_eq_left (primesFor_three n),Nat.cast_ofNat]
  rw [hs,← sum_target (by omega : 0 < n),← sum_allowance,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  rw [← sub_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
  by_cases h3 : p = 3
  · subst p
    rw [ite_eq_left rfl]
    have he : n.factorization 3 = 0 := by
      by_contra h
      have h1 := (Nat.prime_three.dvd_iff_one_le_factorization (by omega : n ≠ 0)).mpr
        (show 1 ≤ n.factorization 3 by omega)
      have h2 := h1.trans (dvd_pow_self n (by decide : 2≠0))
      have : 0<n^2 := by positivity
      omega
    have hpos : 0 < n^2-1 := by
      have := Nat.pow_le_pow_left (show 2 ≤ n from hn) 2
      omega
    have hm : 3 ≤ (n^2-1).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hpos.ne').mp hd
    have hr : (3:ℝ) ≤ (n^2-1).factorization 3 := by exact_mod_cast hm
    have h0 : max 0 (3/2 - ((n^2-1).factorization 3:ℝ)/2) = 0 :=
      max_eq_left (by linarith)
    rw [he]
    norm_num only [target,bonus_zero,allowance,credit,defect,Nat.cast_zero,ite_true,
      show ¬ (3:ℕ)=2 by decide,show ¬ (0:ℕ)=1 by decide,show ¬ 2 ≤ (0:ℕ) by decide,
      show (n^2-1).factorization 3 ≠ 1 by omega,ite_false,h0]
    linarith only [R_bounds.1]
  rw [ite_eq_right h3,add_zero]
  rcases le_or_gt 2 (n.factorization p) with h|h
  · exact active_lower h
  have hne : p ≠ 2 := by
    rintro rfl
    exact not_lt_of_ge (two_center hn he) h
  exact inactive_lower hne h (fun h => (h3 h).elim)

lemma weight_high_three {n : ℕ} (hn : 1 < n) (he : 4 ∣ n) (hr : Regular n)
    (ht : Triple n) (hd : 27 ∣ n^2-1) :
    A₀ * logWeight n + 2.020 * log 3 < 12.86074 := by
  have h := (total_high_three hn he ht hd).trans (BealWork.Cover.Fine.total_tight hn he hr)
  rw [simple_eq_one ht.2.1,simple_eq_one (powerful_neighbors hn ht),Nat.cast_one,log_one,
    mul_zero,mul_zero] at h
  have h₀ : A₀ * logWeight n + 2.020 * log 3 ≤
      bandConstant + lambdaTwo (n.factorization 2)*log 2 - 0.12084*R := by
    unfold bandConstant
    unfold A₀ at h ⊢
    linarith only [h]
  have h₁ := lambdaTwo_rounding (n.factorization 2)
  split at h₁ <;> linarith only [h₀,h₁,R_bounds.1]


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 6000 in
theorem saving3 {n : ℕ} (hn : 1<n) (he : 4 ∣ n) (ht : Triple n) :
    (3 ∣ n → n*oddPart n^3 < 2^99) ∧ (27 ∣ n^2-1 → n*oddPart n^3 < 2^90) := by
  have hp := oddPart_pos n
  have hn' : 0 < n := by omega
  have hmain {e : ℕ} (h : log n + 3*log (oddPart n) < (e:ℝ)*log 2) :
      n * oddPart n^3 < 2^e := by
    have h1 : ((n * oddPart n^3 : ℕ):ℝ) < 2^e := by
      apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      push_cast
      rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
      push_cast
      exact h
    exact_mod_cast h1
  by_cases hl : 27.4 ≤ log n
  · have hr : Regular n := ⟨hl,by
      rw [simple_eq_one ht.2.1,Nat.cast_one,log_one]
      linarith⟩
    have h1 := weight_scalar n
    unfold logWeight at h1
    have h2 := weight_odd ht.2.1
    have h3 := log_natCast_nonneg (thirdPart n)
    have h4 := log_natCast_nonneg (extraPart n)
    constructor
    · intro hd
      have hw := weight_three hn he hr ht hd
      unfold logWeight at hw
      apply hmain
      push_cast
      linarith only [hw,h1,h2,h3,h4,log_two_gt_d9,log_three_gt_d9]
    intro hd
    have hw := weight_high_three hn he hr ht hd
    unfold logWeight at hw
    apply hmain
    push_cast
    linarith only [hw,h1,h2,h3,h4,log_two_gt_d9,log_three_gt_d9]
  constructor <;> intro _ <;> apply hmain <;> push_cast <;>
    linarith only [log_small hn ht.2.1 hl,log_two_gt_d9]

end BealWork.Triples
end

/- Thin.lean -/
section
namespace BealWork.Triples.Thin
open Real

lemma log_large_b {b : ℕ} (hb : 1024 ≤ b) : 10*log 2 ≤ log b := by
  have hu : (2:ℝ)^10 ≤ b := by exact_mod_cast (show 2^10 ≤ b from hb)
  have := log_le_log (by norm_num : (0:ℝ)<2^10) hu
  rw [log_pow] at this
  norm_num at this
  exact this

theorem bound_v2_eq_two {n A : ℕ} (hn : 1 < n) (he : 4 ∣ n) (ht : Triple n)
    (ha : n = A^2 * oddPart n^3) (hb : 1024 ≤ oddPart n) (hm : n.factorization 2 = 2) :
    A * oddPart n^3 < 2^53 := by
  apply square_from_logs hn ha
  push_cast
  by_cases hl : 27.4 ≤ log n
  · have hr : Regular n := ⟨hl,by
      rw [simple_eq_one ht.2.1,Nat.cast_one,log_one]
      linarith⟩
    have hw := BealWork.Cover.Fine.weighted_tight hn he hr ht
    rw [ite_eq_left hm] at hw
    have hj := weight_scalar n
    unfold logWeight at hw hj
    linarith only [hw,hj,log_large_b hb,weight_odd ht.2.1,log_natCast_nonneg (extraPart n),
      log_two_gt_d9]
  linarith only [log_small hn ht.2.1 hl,log_two_gt_d9]

theorem bound_v2_ge_four {n A : ℕ} (hn : 1 < n) (he : 4 ∣ n) (ht : Triple n)
    (ha : n = A^2 * oddPart n^3) (hb : 1024 ≤ oddPart n) (hm : 4 ≤ n.factorization 2) :
    A * oddPart n^3 < 2^52 := by
  apply square_from_logs hn ha
  push_cast
  by_cases hl : 27.4 ≤ log n
  · have hr : Regular n := ⟨hl,by
      rw [simple_eq_one ht.2.1,Nat.cast_one,log_one]
      linarith⟩
    have hw := BealWork.Cover.Fine.weighted_tight hn he hr ht
    rw [ite_eq_right (by omega : n.factorization 2 ≠ 2)] at hw
    have hj := weight_scalar n
    unfold logWeight at hw hj
    rcases eq_or_lt_of_le hm with e|e
    · linarith only [hw,hj,log_large_b hb,log_four_third hn he ht ha e.symm,
        log_four_extra hn he e.symm,log_two_gt_d9]
    · linarith only [hw,hj,log_large_b hb,weight_odd ht.2.1,log_five_extra hn he e,log_two_gt_d9]
  linarith only [log_small hn ht.2.1 hl,log_two_gt_d9]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
lemma three_quarters {n A : ℕ} (hn : 1 < n) (he : 4 ∣ n) (ht : Triple n)
    (ha : n = A^2 * oddPart n^3) (hb : 1024 ≤ oddPart n) :
    A * oddPart n^3 < 3*2^52 := by
  have hp := oddPart_pos n
  have hn' : 0 < n := by omega
  have hl : log n + 3*log (oddPart n) < 2*(log 3+52*log 2) := by
    by_cases ht' : 27.4 ≤ log n
    · have hr : Regular n := ⟨ht',by
        rw [simple_eq_one ht.2.1,Nat.cast_one,log_one]
        linarith⟩
      have hw := BealWork.Cover.Fine.weighted_tight hn he hr ht
      have hj := weight_scalar n
      unfold logWeight at hw hj
      split at hw <;> linarith only [hw,hj,log_large_b hb,weight_odd ht.2.1,
        log_natCast_nonneg (extraPart n),log_two_gt_d9,log_three_gt_d9]
    linarith only [log_small hn ht.2.1 ht',log_two_gt_d9,log_three_gt_d9]
  have hh : ((n * (oddPart n)^3 : ℕ):ℝ) < (3*2^52)^2 := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    push_cast
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,
      log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    exact hl
  have h' : (A * oddPart n^3)^2 < (3*2^52)^2 := by
    rw [mul_pow,sq (oddPart n^3),← mul_assoc,← ha]
    exact_mod_cast hh
  exact lt_of_not_ge (fun e => (not_lt.mpr (Nat.pow_le_pow_left e 2)) h')

end BealWork.Triples.Thin
end

/- WheelProof.lean -/
section
namespace BealWork.Sieve.Wheel
open BealWork.Triples

lemma small_center {n A b : ℕ} (ha : n = A^2*b^3)
    (hs : A*b^3 < 2^54) (hb : 1024 ≤ b) : n < 2^78 := by
  have hc : n*b^3 < 2^108 := by
    rw [ha,show A^2*b^3*b^3=(A*b^3)^2 by ring]
    exact Nat.pow_lt_pow_left hs (by decide : 2 ≠ 0)
  by_contra! e
  have hh := Nat.mul_le_mul e (Nat.pow_le_pow_left hb 3)
  omega



lemma unit_band {A b : ℕ} (ha : 0 < A) (hb : 0 < b) (h4 : 4 ∣ A^2*b^3)
    (h9 : A % 9 = 1 ∨ A % 9 = 8)
    (hu : A*b^3 < 3*2^52)
    (h2 : 2 ∣ A → A*b^3 < 2^53)
    (h4' : 4 ∣ A ∨ (2 ∣ b ∧ 2 ∣ A) → A*b^3 < 2^52)
    (hn : 1 < A^2*b^3) (hh : Triple (A^2*b^3))
    (pass : (if b % 2 = 0 then
        (filtered b 1 18 (3*2^52) && filtered b 17 18 (3*2^52)) &&
        (filtered b 8 18 (2^52) && filtered b 10 18 (2^52))
      else
        (filtered b 10 36 (2^53) && filtered b 26 36 (2^53)) &&
        (filtered b 8 36 (2^52) && filtered b 28 36 (2^52))) = true) :
    fastReject (A^2*b^3) = true := by
  split at pass
  · rename_i he
    simp only [Bool.and_eq_true] at pass
    by_cases e : 2 ∣ A
    · have hl := h4' (Or.inr ⟨by omega,e⟩)
      rcases h9 with e9|e9
      · exact filtered_test hb (by decide) pass.2.2 (by omega) hl (by omega) hn hh
      · exact filtered_test hb (by decide) pass.2.1 (by omega) hl (by omega) hn hh
    rcases h9 with e9|e9
    · exact filtered_test hb (by decide) pass.1.1 (by omega) hu (by omega) hn hh
    · exact filtered_test hb (by decide) pass.1.2 (by omega) hu (by omega) hn hh
  · rename_i he
    simp only [Bool.and_eq_true] at pass
    have ha2 := scale_divides h4
    rw [scale,ite_eq_right he] at ha2
    by_cases e : 4 ∣ A
    · have hl := h4' (Or.inl e)
      rcases h9 with e9|e9
      · exact filtered_test hb (by decide) pass.2.2 (by omega) hl (by omega) hn hh
      · exact filtered_test hb (by decide) pass.2.1 (by omega) hl (by omega) hn hh
    have hl := h2 ha2
    rcases h9 with e9|e9
    · exact filtered_test hb (by decide) pass.1.1 (by omega) hl (by omega) hn hh
    · exact filtered_test hb (by decide) pass.1.2 (by omega) hl (by omega) hn hh

lemma filtered_start {A b d M : ℕ} (hb : 0 < b) (ha : 0 < A) (hd : 0 < d)
    (hn : 1 < A^2*b^3) (hh : Triple (A^2*b^3))
    (h : filtered b d d M = true) (hda : d ∣ A) (ht : A*b^3 < M) :
    fastReject (A^2*b^3) = true :=
  filtered_test hb hd h (Nat.le_of_dvd ha hda) ht (Nat.dvd_sub hda (dvd_refl _)) hn hh

lemma v2_bounds {n A b : ℕ} (hn : 1 < n) (he : 4 ∣ n) (ht : Triple n)
    (ha : n = A^2 * oddPart n^3) (hb : 1024 ≤ oddPart n) (hb' : b = oddPart n) :
    (2 ∣ A → A*b^3 < 2^53) ∧
    (4 ∣ A ∨ (2 ∣ b ∧ 2 ∣ A) → A*b^3 < 2^52) := by
  subst b
  have hx : A ≠ 0 := by
    rintro rfl
    simp at ha
    omega
  have ho := (oddPart_pos n).ne'
  have hl := Thin.bound_v2_ge_four hn he ht ha hb
  have hs := split_two hn ha
  constructor
  · intro hd
    have hh := (Nat.prime_two.dvd_iff_one_le_factorization hx).mp hd
    rcases eq_or_ne (n.factorization 2) 2 with e|e
    · exact Thin.bound_v2_eq_two hn he ht ha hb e
    have := hl (by omega)
    omega
  rintro (h4|⟨hb2,ha2⟩)
  · have hh := (Nat.prime_two.pow_dvd_iff_le_factorization hx).mp
      (show 2^2 ∣ A from h4)
    exact hl (by omega)
  have h1 := (Nat.prime_two.dvd_iff_one_le_factorization hx).mp ha2
  have h2 := (Nat.prime_two.dvd_iff_one_le_factorization ho).mp hb2
  exact hl (by omega)

set_option maxHeartbeats 1000000 in
theorem screen_sound {n A : ℕ} (hn : 1 < n) (he : 4 ∣ n) (ht : Triple n)
    (ha : n = A^2 * oddPart n^3) (hA : 0 < A) (hb : 1024 ≤ oddPart n)
    (h : screen (oddPart n) = true) : False := by
  let b := oddPart n
  have ht0 := Thin.three_quarters hn he ht ha hb
  have hnn : 1 < A^2*b^3 := by rw [← ha]; exact hn
  have htr : Triple (A^2*b^3) := by rw [← ha]; exact ht
  have h3 := fun h3 => div_three_bound hn he ht ha h3 (by omega)
  have ht' := small_center ha (fine_square_bound hn he ht ha) hb
  have hv : 0 < b := oddPart_pos n
  have hv' : 0 < scale b := by unfold scale; split <;> decide
  have hh : 4 ∣ A^2*b^3 := by rw [← ha]; exact he
  have hd := scale_divides hh
  have h0 : fastReject (A^2*b^3) = false := by rw [← ha]; exact fastReject_sound hn ht' ht
  have hs := (Nat.coprime_div_gcd_of_squarefree (n:=p512) (squarefree_oddPart n)).gcd_eq_one
  change screen b = true at h
  rw [screen,ite_eq_left hs] at h
  suffices fastReject (A^2*b^3) = true by rw [h0] at this; contradiction
  split at h
  · rename_i hdiv
    apply filtered_start hv hA hv' hnn htr h hd
    apply h3
    rw [ha]
    exact dvd_mul_of_dvd_right ((Nat.dvd_of_mod_eq_zero hdiv).trans
      (dvd_pow_self b (by decide : 3 ≠ 0))) _
  rename_i hdiv
  rw [Bool.and_eq_true] at h
  by_cases hda : 3 ∣ A
  · have hco : Nat.Coprime 3 (scale b) := by unfold scale; split <;> decide
    apply filtered_start hv hA (by positivity) hnn htr h.1 (hco.mul_dvd_of_dvd_of_dvd hda hd)
    apply h3
    rw [ha]
    exact dvd_mul_of_dvd_left (hda.trans (dvd_pow_self A (by decide : 2 ≠ 0))) _
  have h9 := mod_nine hn ht ha (by
    rw [ha]
    exact not_div_three hda (show ¬ 3 ∣ b by omega))
  obtain ⟨h1,h2⟩ := v2_bounds hn he ht ha (by omega) (rfl : b = oddPart n)
  exact unit_band hA hv hh h9 ht0 h1 h2 hnn htr h.2

end BealWork.Sieve.Wheel
end

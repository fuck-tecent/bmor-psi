import Conjectures.Erdos.P364.Squares
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- Prices.lean -/
section
namespace BealWork.Triples
open Real

noncomputable def sStar : ℝ := 2 / √3
noncomputable def Jinf : ℝ := 2*sStar - 2/√3
noncomputable def lambdaTwo (m : ℕ) : ℝ :=
  if m = 2 then 2*Y - Jinf else 3*Y + 3.09*A₀ - 2*Jinf

noncomputable def bandConstant : ℝ :=
  R * (log 72 + log 8 + 4 * (-0.962) + log 2 / 6 + log 3 / 2 + 0.00009)

lemma sStar_sqrt : sStar = 2*√3/3 := by
  unfold sStar
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

lemma R_star : R = 7*sStar/2 := by
  have hz : (1 : ℝ)/√3 = sStar / 2 := by unfold sStar; ring
  rw [R,hz,sStar_sqrt]
  ring

lemma Y_star : Y = 2 - sStar := rfl

lemma Jinf_eq : Jinf = sStar := by unfold Jinf sStar; ring

lemma star_bounds : 1.15470053 < sStar ∧ sStar < 1.15470054 := by
  rw [sStar_sqrt]
  have hp : (0 : ℝ) < √3 := by positivity
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  constructor <;> nlinarith

lemma R_bounds : 4.04145185 < R ∧ R < 4.0414519 := by
  rw [R_star]
  constructor <;> linarith [star_bounds.1,star_bounds.2]

lemma Y_bounds : 0.84529946 < Y ∧ Y < 0.84529947 := by
  rw [Y_star]
  constructor <;> linarith [star_bounds.1,star_bounds.2]

lemma A₀_lt : A₀ < 0.17172417 := by
  rw [A₀]
  linarith [Y_bounds.2,R_bounds.1]

lemma A₀_pos : 0 < A₀ := by linarith only [A₀_gt]
lemma Y_pos : 0 < Y := by linarith only [Y_bounds.1]
lemma R_pos : 0 < R := by linarith only [R_bounds.1]
lemma sStar_pos : 0 < sStar := by linarith only [star_bounds.1]

lemma log_eight : log 8 = 3*log 2 := by
  rw [show (8:ℝ) = 2^3 by norm_num,log_pow]
  norm_num

lemma log_seventy_two : log 72 = 3*log 2+2*log 3 := by
  rw [show (72:ℝ) = 8*3^2 by norm_num,log_mul (by norm_num) (by norm_num),log_eight,log_pow]
  norm_num

lemma bandConstant_lt : bandConstant < 12.82365 := by
  unfold bandConstant
  rw [log_seventy_two,log_eight]
  have h : 3*log 2+2*log 3+3*log 2+4 * (-0.962)+log 2/6+log 3/2+0.00009 <
      3.1730284 := by linarith only [log_two_lt_d9,log_three_lt_d9]
  have hr := R_pos
  have hh := mul_lt_mul_of_pos_left h hr
  linarith only [hh,R_bounds.2]

lemma lambdaTwo_rounding (m : ℕ) :
    bandConstant + lambdaTwo m * log 2 <
      (if m = 2 then (13.1952:ℝ) else 13.3491) := by
  have hl : 0 < log 2 := by linarith only [log_two_gt_d9]
  unfold lambdaTwo
  rw [Jinf_eq]
  split
  · have h : 2*Y-sStar < 0.535899 := by linarith only [Y_bounds.2,star_bounds.1]
    linarith only [bandConstant_lt,mul_lt_mul_of_pos_right h hl,log_two_lt_d9]
  · have h : 3*Y+3.09*A₀-2*sStar < 0.757135 := by
      linarith only [Y_bounds.2,A₀_lt,star_bounds.1]
    linarith only [bandConstant_lt,mul_lt_mul_of_pos_right h hl,log_two_lt_d9]

end BealWork.Triples
end

/- Gains.lean -/
section
namespace BealWork.Triples
open Real

noncomputable def gain (m : ℝ) := 2*sStar*√(m^2-1) - sStar*m

noncomputable def bonus (m : ℕ) : ℝ :=
  (if 3 ≤ m then 3.09 else 0) + 1.801 * ((m-3 : ℕ) : ℝ)

noncomputable def target (m : ℕ) : ℝ := Y*m + A₀*bonus m

noncomputable def active (p m : ℕ) : ℝ :=
  if p = 2 then (m-1 : ℝ)*Jinf else
  if p = 3 then gain (2*(m-1 : ℝ)) / 2 else gain m

lemma bonus_two : bonus 2 = 0 := by norm_num [bonus]
lemma bonus_one : bonus 1 = 0 := by norm_num [bonus]
lemma bonus_zero : bonus 0 = 0 := by norm_num [bonus]

lemma bonus_at {m : ℕ} (hm : 3 ≤ m) :
    bonus m = 3.09 + 1.801*((m:ℝ)-3) := by
  rw [bonus,ite_eq_left hm,Nat.cast_sub hm]
  norm_num

lemma bonus_upper (m : ℕ) :
    bonus m ≤ 1.801*(m:ℝ) - (if m = 1 then 1.801 else 0) := by
  by_cases hm : 3 ≤ m
  · rw [bonus_at hm,ite_eq_right (by omega : m ≠ 1)]
    linarith
  interval_cases m <;> norm_num [bonus]

lemma target_two : target 2 = 2*Y := by
  norm_num [target,bonus_two,mul_comm]

lemma gain_two : gain 2 = 2*Y := by
  have h : sStar * √3 = 2 := by
    rw [sStar,div_mul_cancel₀ _ (by positivity)]
  rw [gain,show (2 : ℝ)^2-1 = 3 by norm_num,Y_star]
  linarith only [h]

 
lemma gain_lower {m : ℝ} (hm : 3 ≤ m) :
    sStar*m - 0.3964 ≤ gain m := by
  have hs : m-0.1716 ≤ √(m^2-1) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have ht := mul_le_mul_of_nonneg_left hs sStar_pos.le
  rw [gain]
  linarith only [ht,star_bounds.2]

lemma target_upper {m : ℕ} (hm : 3 ≤ m) :
    target m ≤ sStar*m - 0.3964 := by
  have hx : Jinf - Y > 1.801*A₀ := by
    rw [Jinf_eq]
    linarith only [star_bounds.1,Y_bounds.2,A₀_lt]
  rw [Jinf_eq] at hx
  have hc : (3:ℝ) ≤ m := by exact_mod_cast hm
  rw [target,bonus_at hm]
  linarith only [mul_le_mul_of_nonneg_right hx.le (sub_nonneg.mpr hc),
    star_bounds.1,Y_bounds.2,A₀_lt]

lemma gain_large_prime {m : ℕ} (hm : 2 ≤ m) :
    target m ≤ gain m := by
  rcases eq_or_lt_of_le hm with h|h
  · subst m; rw [target_two,Nat.cast_ofNat,gain_two]
  exact le_trans (target_upper h) (gain_lower (by exact_mod_cast (show 3 ≤ m from h)))

lemma gain_at_three {m : ℕ} (hm : 2 ≤ m) :
    target m - R/2 ≤ gain (2*(m-1 : ℝ))/2 := by
  rcases eq_or_lt_of_le hm with h|h
  · subst m
    rw [target_two,Nat.cast_ofNat,show (2:ℝ)*(2-1) = 2 by norm_num,gain_two]
    linarith only [Y_bounds.2,R_bounds.1]
  have hx : (3:ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m from h)
  have hh := gain_lower (m := 2*((m:ℝ)-1)) (by linarith)
  linarith only [hh,target_upper h,R_bounds.1,star_bounds.2]

lemma gain_at_two {m : ℕ} (hm : 2 ≤ m) :
    target m - lambdaTwo m ≤ ((m:ℝ)-1)*Jinf := by
  rcases eq_or_lt_of_le hm with h|h
  · subst m; rw [target_two]; norm_num [lambdaTwo]
  have hx : 1.801*A₀ ≤ Jinf - Y := by
    rw [Jinf_eq]
    linarith only [star_bounds.1,Y_bounds.2,A₀_lt]
  have hc : (3:ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m from h)
  rw [target,bonus_at h,lambdaTwo,ite_eq_right (by omega : m ≠ 2)]
  linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hc)]


 
noncomputable def defect (p m r : ℕ) : ℝ :=
  if p = 3 then
    if m = 1 then 1/2 else max 0 (3/2 - (r:ℝ)/2)
  else if r = 1 then 1/2 else 0

noncomputable def credit (p m r : ℕ) : ℝ :=
  if 2 ≤ m then active p m else -R * defect p m r

noncomputable def allowance (p m r : ℕ) : ℝ :=
  (if m = 1 then Y else 0) + (if r = 1 then R/2 else 0) +
  (if p = 2 then lambdaTwo m else 0) + (if p = 3 then R/2 else 0)

lemma active_lower {p m r : ℕ} (hm : 2 ≤ m) :
    target m - allowance p m r ≤ credit p m r := by
  have hr : 0 ≤ (if r = 1 then R/2 else 0) := by split <;> linarith [R_pos]
  rw [credit,ite_eq_left hm,active,allowance,ite_eq_right (by omega : m ≠ 1)]
  by_cases hp : p = 2
  · subst p; norm_num; linarith only [hr,gain_at_two hm]
  rw [ite_eq_right hp,ite_eq_right hp]
  by_cases hq : p = 3
  · subst p; norm_num; linarith only [hr,gain_at_three hm]
  rw [ite_eq_right hq,ite_eq_right hq]
  linarith only [hr,gain_large_prime hm]

lemma inactive_bound_three {m r : ℕ} (h : m = 0 → 1 ≤ r) (hm : m < 2) :
    defect 3 m r ≤ (if r = 1 then (1:ℝ)/2 else 0) + 1/2 := by
  unfold defect
  rw [ite_eq_left rfl]
  split
  · split <;> norm_num
  have hr := h (by omega)
  by_cases he : r = 1
  · subst r; norm_num
  have h2 : (2:ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
  rw [ite_eq_right he]
  apply max_le <;> linarith

lemma inactive_lower {p m r : ℕ} (hp : p ≠ 2) (hm : m < 2)
    (h : p = 3 → m = 0 → 1 ≤ r) : target m - allowance p m r ≤ credit p m r := by
  have ht : target m = if m = 1 then Y else 0 := by
    interval_cases m <;> norm_num [target,bonus]
  rw [credit,ite_eq_right (not_le.mpr hm),ht,allowance,ite_eq_right hp]
  by_cases he : p = 3
  · subst p
    have hx := mul_le_mul_of_nonneg_left (inactive_bound_three (h rfl) hm) R_pos.le
    rw [ite_eq_left rfl]
    split_ifs at hx ⊢ <;> linarith
  rw [defect,ite_eq_right he,ite_eq_right he]
  split_ifs <;> linarith

end BealWork.Triples
end

/- LogFactors.lean -/
section
namespace BealWork.Triples
open Real

def primesFor (n : ℕ) := n.primeFactors ∪ (n^2-1).primeFactors ∪ {2,3}

lemma primesFor_near (n : ℕ) : n.primeFactors ⊆ primesFor n :=
  fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)

lemma primesFor_far (n : ℕ) : (n^2-1).primeFactors ⊆ primesFor n :=
  fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)

lemma primesFor_two (n : ℕ) : 2 ∈ primesFor n := by simp [primesFor]
lemma primesFor_three (n : ℕ) : 3 ∈ primesFor n := by simp [primesFor]

lemma primesFor_prime {n p : ℕ} (hp : p ∈ primesFor n) : Nat.Prime p := by
  simp only [primesFor,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with (h|h)|(rfl|rfl)
  · exact (Nat.mem_primeFactors.mp h).1
  · exact (Nat.mem_primeFactors.mp h).1
  · exact Nat.prime_two
  · exact Nat.prime_three

lemma factor_zero {n p : ℕ} (hp : p ∉ n.primeFactors) : n.factorization p = 0 :=
  Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])

lemma log_factor_power (n : ℕ) (f : ℕ → ℕ) :
    log ((∏ p ∈ n.primeFactors, p^(f p) : ℕ) : ℝ) =
      ∑ p ∈ n.primeFactors, (f p : ℝ) * log p := by
  push_cast
  rw [Real.log_prod]
  · simp only [Real.log_pow]
  · intro p hp
    exact pow_ne_zero _ (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero)

lemma log_filtered (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    log ((∏ p ∈ n.primeFactors.filter P, p : ℕ) : ℝ) =
      ∑ p ∈ n.primeFactors, if P p then log p else 0 := by
  push_cast
  rw [Real.log_prod]
  · rw [Finset.sum_filter]
  · intro p hp
    exact_mod_cast (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.ne_zero

variable {n : ℕ} {S : Finset ℕ}

lemma sum_log (hn : 0 < n) (h : n.primeFactors ⊆ S) :
    (∑ p ∈ S, (n.factorization p : ℝ) * log p) = log n := by
  trans ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p
  · symm
    apply Finset.sum_subset h
    intro p _ hp
    simp [factor_zero hp]
  rw [← log_factor_power n (fun p => n.factorization p),
    ← Nat.prod_primeFactors_pow_factorization hn.ne']

lemma sum_simple (z : ℝ) (h : n.primeFactors ⊆ S) :
    (∑ p ∈ S, (if n.factorization p = 1 then z else 0) * log p) = z * log (simplePart n) := by
  rw [simplePart,log_filtered,Finset.mul_sum]
  symm
  calc
    _ = ∑ p ∈ n.primeFactors, (if n.factorization p = 1 then z else 0) * log p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      split <;> simp
    _ = _ := Finset.sum_subset h (fun p _ hp => by simp [factor_zero hp])

lemma sum_bonus (h : n.primeFactors ⊆ S) :
    (∑ p ∈ S, bonus (n.factorization p) * log p) =
      3.09 * log (thirdPart n) + 1.801 * log (extraPart n) := by
  trans ∑ p ∈ n.primeFactors, bonus (n.factorization p) * log p
  · symm
    exact Finset.sum_subset h (fun p _ hp => by simp [factor_zero hp,bonus_zero])
  rw [thirdPart,extraPart,log_filtered,log_factor_power,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [bonus]
  split <;> ring

theorem logWeight_upper (hn : 0 < n) :
    logWeight n ≤ 2.801 * log n - 1.801 * log (simplePart n) := by
  have he := Finset.sum_le_sum (s := n.primeFactors) (fun (p : ℕ) _ =>
    mul_le_mul_of_nonneg_right (bonus_upper (n.factorization p)) (Real.log_natCast_nonneg p))
  have hh : n.primeFactors ⊆ n.primeFactors := by rfl
  simp only [sub_mul,Finset.sum_sub_distrib,mul_assoc] at he
  rw [sum_bonus hh,← Finset.mul_sum,sum_log hn hh,sum_simple 1.801 hh] at he
  unfold logWeight
  linarith only [he]

lemma sum_target (hn : 0 < n) :
    (∑ p ∈ primesFor n, target (n.factorization p)*log p) =
    Y * log n + A₀ * (logWeight n - log n) := by
  have h := primesFor_near n
  simp only [target,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [sum_log hn h,sum_bonus h,logWeight]
  ring

lemma sum_allowance (n : ℕ) :
    (∑ p ∈ primesFor n, allowance p (n.factorization p) ((n^2-1).factorization p)*log p) =
    Y * log (simplePart n) + R/2 * log (simplePart (n^2-1)) +
      lambdaTwo (n.factorization 2)*log 2 + R/2*log 3 := by
  simp only [allowance,add_mul,Finset.sum_add_distrib]
  rw [sum_simple Y (primesFor_near n),sum_simple (R/2) (primesFor_far n)]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',ite_eq_left (primesFor_two n),
    ite_eq_left (primesFor_three n),Nat.cast_ofNat]

end BealWork.Triples
end

/- Summation.lean -/
section
namespace BealWork.Triples
open Real

noncomputable def total (n : ℕ) : ℝ :=
  ∑ p ∈ primesFor n, credit p (n.factorization p) ((n^2-1).factorization p) * log p

lemma three_neighbor {n : ℕ} (hn : 1 < n) (h : n.factorization 3 = 0) :
    1 ≤ (n^2-1).factorization 3 := by
  have he : ¬ 3 ∣ n := by
    intro hd
    have := Nat.prime_three.factorization_pos_of_dvd (by omega : n ≠ 0) hd
    omega
  have hpos : 1 < n^2 := by nlinarith
  have hmod : n^2 % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with h1 | h1 <;> rw [h1]
  exact Nat.prime_three.factorization_pos_of_dvd (by omega : n^2-1 ≠ 0) (by omega)

lemma two_center {n : ℕ} (hn : 1 < n) (he : 4 ∣ n) :
    2 ≤ n.factorization 2 :=
  (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp he

theorem total_lower {n : ℕ} (hn : 1 < n) (he : 4 ∣ n) :
    Y * log n + A₀ * (logWeight n - log n) -
      (Y * log (simplePart n) + R/2 * log (simplePart (n^2-1)) +
        lambdaTwo (n.factorization 2)*log 2 + R/2 * log 3) ≤ total n := by
  rw [← sum_target (by omega : 0 < n),← sum_allowance,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro p hp
  rw [← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
  rcases le_or_gt 2 (n.factorization p) with h|h
  · exact active_lower h
  have hne : p ≠ 2 := by
    rintro rfl
    exact not_lt_of_ge (two_center hn he) h
  exact inactive_lower hne h (fun h3 => by subst p; exact three_neighbor hn)

def Regular (n : ℕ) : Prop :=
  27.4 ≤ log n ∧ log (simplePart n) ≤ 0.42 * log n

def Desired (n : ℕ) : Prop := A₀ * logWeight n <
  (if n.factorization 2 = 2 then (13.1952 : ℝ) else 13.3491) +
    Y * log (simplePart n) + R / 2 * log (simplePart (n^2-1))

 
set_option maxHeartbeats 1000000 in
theorem regular_of_failure {n : ℕ} (hn : 1 < n) (h : ¬ Desired n) : Regular n := by
  have hl : 13.1952 + Y*log (simplePart n) ≤ A₀ * logWeight n := by
    unfold Desired at h
    have hp := mul_nonneg (half_pos R_pos).le (Real.log_natCast_nonneg (simplePart (n^2-1)))
    split at h <;> linarith only [h,hp]
  have hh := mul_le_mul_of_nonneg_left (logWeight_upper (by omega : 0 < n)) A₀_pos.le
  have hu : 13.1952 + 1.1545 * log (simplePart n) ≤ 0.4811 * log n := by
    linarith only [hl,hh,
      mul_le_mul_of_nonneg_right A₀_lt.le (log_natCast_nonneg n),
      mul_le_mul_of_nonneg_right A₀_gt.le (log_natCast_nonneg (simplePart n)),
      mul_le_mul_of_nonneg_right Y_bounds.1.le (log_natCast_nonneg (simplePart n)),
      log_natCast_nonneg n,log_natCast_nonneg (simplePart n)]
  constructor
  · linarith only [hu,log_natCast_nonneg (simplePart n)]
  · linarith only [hu,log_natCast_nonneg n]

 
def TotalBound : Prop := ∀ n : ℕ, 1 < n → 4 ∣ n → Regular n →
  total n ≤ R * ((log n + log 2)/6 + 0.00009 + log 72 + log 8 + 4*(-0.962))

theorem weighted_bound (hi : TotalBound) {n : ℕ} (hn : 1 < n) (he : 4 ∣ n)
    (hr : Regular n) :
    A₀ * logWeight n ≤ bandConstant + lambdaTwo (n.factorization 2)*log 2 +
      Y*log (simplePart n) + R/2*log (simplePart (n^2-1)) := by
  have h := (total_lower hn he).trans (hi n hn he hr)
  unfold bandConstant
  unfold A₀ at h ⊢
  linarith only [h]

theorem estimate_of_total (hi : TotalBound) : StepOneEstimate := by
  intro n hn he
  change Desired n
  by_contra hf
  have hr := regular_of_failure hn hf
  have hw := weighted_bound hi hn he hr
  exact hf (hw.trans_lt (add_lt_add_left (add_lt_add_left (lambdaTwo_rounding _) _) _))

end BealWork.Triples
end

/- SplitHeight.lean -/
section
namespace BealWork.Triples
open Real

noncomputable def major (x : ℝ) := x + √(x^2-1)
noncomputable def rawHeight (x : ℝ) := log (major x) / 12
noncomputable def splitHeight (x : ℝ) :=
  rawHeight x + log (1 + exp (-4*rawHeight x)) / 2
noncomputable def modulus (x : ℝ) := exp (2*rawHeight x)

lemma major_lower {x : ℝ} (hx : 0 < x) (h : 27.4 ≤ log x) :
    2^41/3 ≤ x := by
  apply (Real.log_le_log_iff (by positivity) hx).mp
  rw [log_div (by norm_num) (by norm_num),log_pow]
  norm_num
  linarith only [h,log_two_lt_d9,log_three_gt_d9]

lemma major_bounds {x : ℝ} (hx : 0 < x) (h : 27.4 ≤ log x) :
    1.99*x ≤ major x ∧ major x ≤ 2*x := by
  have hl : 10 ≤ x := by linarith only [major_lower hx h]
  have hs : 0.99*x ≤ √(x^2-1) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hu : √(x^2-1) ≤ x := (sqrt_le_left hx.le).mpr (by linarith)
  unfold major
  constructor <;> linarith

lemma major_pos {x : ℝ} (hx : 0 < x) : 0 < major x := add_pos_of_pos_of_nonneg hx (sqrt_nonneg _)

lemma major_upper {x : ℝ} (hx : 0 < x) (h : 27.4 ≤ log x) :
    2 * rawHeight x ≤ (log x+log 2)/6 := by
  have hh := log_le_log (major_pos hx) (major_bounds hx h).2
  rw [log_mul (by norm_num) hx.ne'] at hh
  rw [rawHeight]
  linarith only [hh]

lemma exp_error {x : ℝ} (hx : 0 < x) (h : 27.4 ≤ log x) :
    exp (-4*rawHeight x) ≤ 0.00009 := by
  have hl := major_lower hx h
  have hm := (major_bounds hx h).1
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by norm_num)
  rw [← Real.exp_nat_mul,show (↑(3:ℕ):ℝ) * (-4*rawHeight x) = -log (major x) by
    norm_num [rawHeight]; ring,exp_neg,exp_log (major_pos hx)]
  rw [inv_eq_one_div,div_le_iff₀ (major_pos hx)]
  linarith only [hl,hm]

theorem split_height_bound {x : ℝ} (hx : 0 < x) (h : 27.4 ≤ log x) :
    2*splitHeight x ≤ (log x + log 2)/6 + 0.00009 := by
  have hs := log_le_sub_one_of_pos (show 0 < 1 + exp (-4*rawHeight x) by positivity)
  unfold splitHeight
  linarith only [hs,exp_error hx h,major_upper hx h]

lemma modulus_lower {x : ℝ} (hx : 0 < x) :
    exp (log x/6) ≤ modulus x := by
  apply exp_le_exp.mpr
  have hm : x ≤ major x := le_add_of_nonneg_right (sqrt_nonneg _)
  unfold rawHeight
  linarith only [Real.log_le_log hx hm]

lemma exp_lower_band : 81 ≤ exp ((27.4:ℝ)/6) := by
  apply (log_le_iff_le_exp (by norm_num : (0:ℝ)<81)).mp
  rw [show (81:ℝ) = 3^4 by norm_num,log_pow]
  norm_num
  linarith only [log_three_lt_d9]

lemma modulus_large {x : ℝ} (hx : 0 < x) (h : 27.4 ≤ log x) :
    81 ≤ modulus x :=
  exp_lower_band.trans ((exp_le_exp.mpr (by linarith : (27.4:ℝ)/6 ≤ log x/6)).trans
    (modulus_lower hx))

lemma modulus_error {x : ℝ} (hx : 0 < x) (h : 27.4 ≤ log x) :
    2 / modulus x ≤ 1/2 := by
  have hm := modulus_large hx h
  rw [div_le_iff₀ (by linarith : 0 < modulus x)]
  linarith


 
lemma exp_tail {H : ℝ} (h : 27.4 ≤ H) : H ≤ 27.4/81 * exp (H/6) := by
  have h1 : H ≤ (27.4:ℝ)*exp (H/6-27.4/6) := by
    linarith only [h,Real.add_one_le_exp (H/6-27.4/6)]
  rw [exp_sub,mul_div_assoc',le_div_iff₀ (exp_pos _)] at h1
  linarith only [h1,mul_le_mul_of_nonneg_left exp_lower_band (show 0 ≤ H by linarith)]

lemma off_diagonal {x w ε : ℝ} (hx : 0 < x) (h : 27.4 ≤ log x)
    (hw : w ≤ sStar*log x) (hw0 : 0 ≤ w) (he : ε ≤ 2 / modulus x) :
    2*ε*w ≤ 1.58 := by
  have hm : 0 < modulus x := exp_pos _
  have ht : log x ≤ 27.4/81 * modulus x :=
    (exp_tail h).trans (mul_le_mul_of_nonneg_left (modulus_lower hx) (by norm_num))
  have hl : w ≤ 1.15470054 * (27.4/81 * modulus x) :=
    hw.trans (mul_le_mul star_bounds.2.le ht (by linarith) (by norm_num))
  calc
    _ ≤ 2 * (2 / modulus x) * w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hw0
    _ = 4*w/modulus x := by ring
    _ ≤ _ := (div_le_iff₀ hm).mpr (by linarith only [hl,hm])

lemma small_degree {k : ℕ} (hd : k ∣ 24) (h : k < 12) : k ≤ 8 := by
  by_contra! hg
  interval_cases k <;> norm_num at hd

lemma degree_saving {k : ℕ} (hk : 2 ≤ k) (hl : k ≤ 8) :
    R*log ((k:ℝ)/2) + 1.58 ≤ R*log 6 := by
  have h1 : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h2 : (k:ℝ) ≤ 8 := by exact_mod_cast hl
  have h3 := Real.log_le_log (show 0 < (k:ℝ)/2 by positivity)
    (show (k:ℝ)/2 ≤ 4 by linarith)
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at h3
  have h4 : 0.40546 ≤ log 6 - log ((k:ℝ)/2) := by
    rw [show (6:ℝ) = 2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    norm_num at h3
    linarith only [h3,log_two_lt_d9,log_three_gt_d9]
  linarith only [mul_le_mul_of_nonneg_left h4 R_pos.le,R_bounds.1]

end BealWork.Triples
end

/- Envelope.lean -/
section
namespace BealWork.Triples
open Real MeasureTheory Set
noncomputable section

def envelope (c d w : ℝ) : ℝ :=
  ∫ t in -log 8..0, min w (min (2*(c/√3)*exp (-t) - w) ((d/√3)*exp (-t)))

def weight (c d : ℝ) : ℝ := sStar * √(d*(2*c-d))

private theorem integral_exp_neg (x a b : ℝ) :
    (∫ t in a..b, x * exp (-t)) = x * (exp (-a) - exp (-b)) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg, integral_exp]


 
private theorem up_to_crossing (a b : ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (h₁ : ∀ t ≤ b, g t ≤ f t) (h₂ : ∀ t ≥ b, f t ≤ g t) :
    (∫ t in a..b, g t) ≤ ∫ t in a..b, f t := by
  rcases le_total a b with h | h
  · exact intervalIntegral.integral_mono_on h (hg.intervalIntegrable ..)
      (hf.intervalIntegrable ..) (fun t ht ↦ h₁ t ht.2)
  · rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm b a,
      neg_le_neg_iff]
    exact intervalIntegral.integral_mono_on h (hf.intervalIntegrable ..)
      (hg.intervalIntegrable ..) (fun t ht ↦ h₂ t ht.1)

private theorem integral_min (a : ℝ) {x w : ℝ} (hx : 0 < x) (hw : 0 < w) :
    (log x - log w - a)*w + w - x ≤ ∫ t in a..0, min w (x * exp (-t)) := by
  let b := log x - log w
  have hcross : x * exp (-b) = w := by
    dsimp [b]
    rw [neg_sub, exp_sub, exp_log hx, exp_log hw, mul_div_cancel₀ _ hx.ne']
  let f := fun t ↦ min w (x * exp (-t))
  have hf : Continuous f := by unfold f; fun_prop
  have h₁ := up_to_crossing a b f (fun _ ↦ w) hf continuous_const
    (fun _ ht ↦ le_min le_rfl (hcross.ge.trans (by gcongr))) (fun _ _ ↦ min_le_left ..)
  have h₂ := up_to_crossing 0 b (fun t ↦ x * exp (-t)) f (by fun_prop) hf
    (fun _ _ ↦ min_le_right ..)
    (fun _ ht ↦ le_min ((by gcongr : _ ≤ x * exp (-b)).trans hcross.le) le_rfl)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₁
  rw [integral_exp_neg, mul_sub, hcross, neg_zero, exp_zero, mul_one] at h₂
  change (b - a)*w + w - x ≤ ∫ t in a..0, f t
  linear_combination h₁ + h₂ -
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable a 0) (hf.intervalIntegrable 0 b)


private lemma split_integral (c d w : ℝ) (hd : d ≤ c) :
    envelope c d w =
      ((∫ t in -log 8..0, min w ((d/√3) * exp (-t))) +
       ∫ t in -log 8..0, min w (((2*c-d)/√3) * exp (-t))) - log 8*w := by
  have hi (x : ℝ) : IntervalIntegrable (fun t => min w (x * exp (-t))) volume (-log 8) 0 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [envelope,← intervalIntegral.integral_add (hi _) (hi _),
    show log 8*w = ∫ _t in -log 8..0, w by simp,
    ← intervalIntegral.integral_sub ((hi _).add (hi _)) intervalIntegrable_const]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp
  rw [show (2*c-d)/√3 = 2*(c/√3) - d/√3 by ring,sub_mul]
  have h := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hd (by positivity : (0:ℝ) ≤ √3)) (exp_pos (-t)).le
  grind

lemma envelope_active {c d : ℝ} (hp : 0 < d) (hd : d ≤ c) :
    2*weight c d - sStar*c ≤ envelope c d (weight c d) - weight c d*log 2 := by
  have he : 0 < 2*c-d := by linarith
  have hw : 0 < weight c d := mul_pos sStar_pos (by positivity)
  have hs : (0:ℝ) < √3 := by positivity
  have hl : log (weight c d) =
      log 2 + (log (d/√3) + log ((2*c-d)/√3))/2 := by
    rw [weight,sStar,log_mul (by positivity) (by positivity),
      Real.log_sqrt (by positivity),log_mul hp.ne' he.ne',
      log_div (by norm_num) hs.ne',log_div hp.ne' hs.ne',log_div he.ne' hs.ne']
    ring
  have h1 := integral_min (-log 8) (div_pos hp hs) hw
  have h2 := integral_min (-log 8) (div_pos he hs) hw
  rw [split_integral c d _ hd,log_eight]
  rw [log_eight] at h1 h2
  have hs' : sStar*c = d/√3 + (2*c-d)/√3 := by rw [sStar]; ring
  rw [hs']
  linarith only [h1,h2,congrArg (fun x : ℝ => x*weight c d) hl]

lemma envelope_inactive {d : ℝ} (h : d ≤ 0) :
    envelope 0 d 0 = R*d := by
  have hm (t : ℝ) :
      min 0 (min (2*((0:ℝ)/√3)*exp (-t)-0) (d/√3*exp (-t))) = d/√3*exp (-t) := by
    have hn := mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg h (by positivity : (0:ℝ) ≤ √3)) (exp_pos (-t)).le
    simp only [zero_div,mul_zero,zero_mul,sub_zero,min_eq_right hn]
  unfold envelope
  simp_rw [hm]
  rw [integral_exp_neg,neg_neg,exp_log (by norm_num),neg_zero,exp_zero,R_star,sStar]
  ring

lemma weight_bounds {c d : ℝ} (hc : 0 < c) (hl : c/2 ≤ d) (hu : d ≤ c) :
    c ≤ weight c d ∧ weight c d ≤ sStar*c := by
  have hs := sStar_pos
  have hpos : 0 ≤ d*(2*c-d) := mul_nonneg (by linarith) (by linarith)
  constructor
  · have h : √3/2*c ≤ √(d*(2*c-d)) := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 3*c/2 - d by linarith)]
    have hh := mul_le_mul_of_nonneg_left h hs.le
    have eq : sStar*(√3/2*c) = c := by
      rw [sStar]; field_simp
    rw [eq] at hh
    exact hh
  · apply mul_le_mul_of_nonneg_left _ hs.le
    rw [Real.sqrt_le_left hc.le]
    nlinarith [sq_nonneg (c-d)]

lemma weight_scale (c d L : ℝ) (hL : 0 ≤ L) :
    weight (c*L) (d*L) = weight c d * L := by
  rw [weight,weight,show d*L*(2*(c*L)-d*L) = L^2*(d*(2*c-d)) by ring,
    Real.sqrt_mul (sq_nonneg L),Real.sqrt_sq hL]
  ring

end
end BealWork.Triples
end

/- Local.lean -/
section
namespace BealWork.Triples
open Real
noncomputable section

def proximity (p m : ℕ) : ℝ :=
  if 2 ≤ m then
    if p = 2 ∨ p = 3 then (m:ℝ)-1 else m
  else 0

def slope (p m r : ℕ) : ℝ :=
  if 2 ≤ m then
    if p = 3 then (m:ℝ)-3/2 else (m:ℝ)-1
  else -defect p m r

def mass (p m r : ℕ) : ℝ :=
  if 2 ≤ m then weight (proximity p m) (slope p m r) else 0

def localValue (p m r : ℕ) : ℝ :=
  envelope (proximity p m*log p) (slope p m r*log p) (mass p m r*log p) -
    mass p m r * log p * log 2

lemma prox_active {m : ℕ} (p r : ℕ) (h : 2 ≤ m) :
    0 < proximity p m ∧ proximity p m/2 ≤ slope p m r ∧ slope p m r ≤ proximity p m := by
  have h' : (2:ℝ) ≤ m := by exact_mod_cast h
  rw [proximity,slope,ite_eq_left h,ite_eq_left h]
  split_ifs <;> grind

lemma defect_nonneg (p m r : ℕ) : 0 ≤ defect p m r := by
  unfold defect
  split_ifs <;> first | exact le_max_left 0 _ | norm_num

lemma prox_value_bounds (p m : ℕ) :
    0 ≤ proximity p m ∧ proximity p m ≤ m := by
  by_cases h : 2 ≤ m
  · refine ⟨(prox_active p 0 h).1.le,?_⟩
    rw [proximity,ite_eq_left h]
    split <;> linarith
  simp [proximity,h]

lemma slope_upper (p m r : ℕ) : slope p m r ≤ proximity p m := by
  by_cases h : 2 ≤ m
  · exact (prox_active p r h).2.2
  simpa [slope,proximity,h] using neg_nonpos.mpr (defect_nonneg p m r)

lemma mass_bounds (p m r : ℕ) :
    proximity p m ≤ mass p m r ∧ mass p m r ≤ sStar * proximity p m := by
  by_cases h : 2 ≤ m
  · obtain ⟨hc,hl,hu⟩ := prox_active p r h
    rw [mass,ite_eq_left h]
    exact weight_bounds hc hl hu
  simp [mass,proximity,h]

lemma mass_nonneg (p m r : ℕ) : 0 ≤ mass p m r :=
  (prox_value_bounds p m).1.trans (mass_bounds p m r).1

lemma price_full (m : ℝ) (hm : 1 ≤ m) :
    2 * weight (m-1) (m-1) - sStar*(m-1) = (m-1)*Jinf := by
  rw [weight, show (m-1)*(2*(m-1)-(m-1)) = (m-1)^2 by ring,
    Real.sqrt_sq (by linarith),Jinf_eq]
  ring

lemma price_half (m : ℝ) :
    2 * weight (m-1) (m-3/2) - sStar*(m-1) = gain (2*(m-1))/2 := by
  rw [gain,weight,show (2*(m-1))^2-1 = (2:ℝ)^2*((m-3/2)*(2*(m-1)-(m-3/2))) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num)]
  ring

lemma price_one (m : ℝ) :
    2 * weight m (m-1) - sStar*m = gain m := by
  rw [gain,weight,show (m-1)*(2*m-(m-1)) = m^2-1 by ring]
  ring

lemma price_active (p m r : ℕ) (h : 2 ≤ m) :
    2 * mass p m r - sStar * proximity p m = active p m := by
  simp only [mass,proximity,slope,active,ite_eq_left h]
  by_cases h2 : p = 2
  · subst p
    norm_num
    exact price_full _ (by exact_mod_cast (show 1 ≤ m by omega))
  by_cases h3 : p = 3
  · subst p; norm_num; exact price_half _
  simpa only [h2,h3,or_self,ite_false] using price_one m

lemma local_value_lower (p m r : ℕ) (hp : Nat.Prime p) :
    credit p m r * log p ≤ localValue p m r := by
  have hl : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  by_cases ha : 2 ≤ m
  · obtain ⟨hc,hd,hq⟩ := prox_active p r ha
    have ht := envelope_active (mul_pos (show 0 < slope p m r by linarith) hl)
      (mul_le_mul_of_nonneg_right hq hl.le)
    rw [weight_scale _ _ _ hl.le] at ht
    rw [credit,ite_eq_left ha,← price_active p m r ha,localValue,mass,ite_eq_left ha]
    linarith only [ht]
  · have h := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (defect_nonneg p m r)) hl.le
    simp only [credit,localValue,mass,proximity,slope,ite_eq_right ha,zero_mul,
      envelope_inactive h,sub_zero]
    exact le_of_eq (by ring)

def localTotal (n : ℕ) : ℝ :=
  ∑ p ∈ primesFor n, localValue p (n.factorization p) ((n^2-1).factorization p)

def weightTotal (n : ℕ) : ℝ :=
  ∑ p ∈ primesFor n, mass p (n.factorization p) ((n^2-1).factorization p) * log p

def proximityTotal (n : ℕ) : ℝ :=
  ∑ p ∈ primesFor n, proximity p (n.factorization p) * log p

theorem total_le (n : ℕ) : total n ≤ localTotal n :=
  Finset.sum_le_sum fun p hp => local_value_lower p _ _ (primesFor_prime hp)

lemma weightTotal_nonneg (n : ℕ) : 0 ≤ weightTotal n :=
  Finset.sum_nonneg fun p _ => mul_nonneg (mass_nonneg p _ _) (log_natCast_nonneg p)

lemma weightTotal_le {n : ℕ} (hn : 0 < n) : weightTotal n ≤ sStar * log n := by
  rw [← sum_log hn (primesFor_near n),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mass_bounds _ _ _).2.trans
    (mul_le_mul_of_nonneg_left (prox_value_bounds _ _).2 sStar_pos.le))
    (log_natCast_nonneg p)

lemma proximityTotal_le (n : ℕ) : proximityTotal n ≤ weightTotal n :=
  Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
    (mass_bounds _ _ _).1 (log_natCast_nonneg p)

lemma proximity_lower (p m : ℕ) :
    (m:ℝ) - (if m = 1 then 1 else 0) - (if p = 2 then 1 else 0) -
      (if p = 3 then 1 else 0) ≤ proximity p m := by
  unfold proximity
  by_cases h : 2 ≤ m
  · rw [ite_eq_left h]
    split_ifs <;> grind
  interval_cases m <;> norm_num <;> split_ifs <;> norm_num

lemma proximityTotal_lower {n : ℕ} (hn : 0 < n) :
    log n - log (simplePart n) - log 6 ≤ proximityTotal n := by
  have h := Finset.sum_le_sum (s := primesFor n) (fun p _ =>
    mul_le_mul_of_nonneg_right (proximity_lower p (n.factorization p)) (log_natCast_nonneg p))
  simp only [sub_mul,Finset.sum_sub_distrib] at h
  rw [sum_log hn (primesFor_near n),sum_simple 1 (primesFor_near n)] at h
  simp only [ite_mul,zero_mul,one_mul,Finset.sum_ite_eq',ite_eq_left (primesFor_two n),
    ite_eq_left (primesFor_three n),Nat.cast_ofNat] at h
  rw [show (6:ℝ) = 2 * 3 by norm_num,log_mul (by norm_num) (by norm_num)]
  unfold proximityTotal
  linarith only [h]

end
end BealWork.Triples
end

/- Theta.lean -/
section
namespace BealWork.Triples
open Filter Topology Real

noncomputable def archPsi (x : ℝ) :=
  (x*(1 - eulerMascheroniConstant + log (x/(x-1))) + log (x-1))/(2*(x-1))

noncomputable def thetaMin (x : ℝ) := archPsi x - log (2*π*exp 1)/2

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


lemma seven_lower : 1.94590 ≤ log 7 := by
  have eq : (7:ℝ)^3 * 3 = 2^10 * (1 + 5/1024) := by norm_num
  have hl := congrArg Real.log eq
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),log_pow,log_pow] at hl
  linarith only [hl,log_two_gt_d9,log_three_lt_d9,
    le_log_one_add_of_nonneg (x := 5/1024) (by norm_num)]

theorem theta8 : thetaMin 8 ≤ -0.962 := by
  unfold thetaMin archPsi
  rw [show (8:ℝ)-1=7 by norm_num,log_div (by norm_num) (by norm_num),log_eight,
    log_mul (by positivity) (by positivity),log_exp]
  linarith only [log_lower,euler_lower,seven_lower,log_two_lt_d9]

lemma band_ratio : √3/(3/(8*√3)) = (8:ℝ) := by
  have hs : (0:ℝ) < √3 := by positivity
  rw [div_eq_iff (by positivity)]
  field_simp
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

lemma band_width : 1/(3/(8*√3)) - 1/√3 = R := by
  unfold R
  rw [div_div_eq_mul_div]
  ring

end BealWork.Triples
end

/- FrameEstimate.lean -/
section
namespace BealWork.Triples
open Real
noncomputable section

def margin (n : ℕ) : ℝ :=
  weightTotal n / 2 - sStar * (splitHeight n + log 2/2)

lemma log_six : log 6 = log 2 + log 3 := by
  rw [show (6:ℝ) = 2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

lemma log_product_band : log 72 = log 6 + log 12 := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

lemma margin_bound {n : ℕ} (hn : 1 < n) (h : Regular n) : 3.9 < margin n := by
  have hn' : 0 < n := by omega
  have hx : (0:ℝ) < n := by positivity
  have lower := (proximityTotal_lower hn').trans (proximityTotal_le n)
  have hi := split_height_bound hx h.1
  have hs : sStar * (splitHeight n + log 2/2) ≤
      1.15470054 * ((log n + log 2)/12 + 0.00009/2 + log 2/2) := by
    calc
      _ ≤ sStar * ((log n + log 2)/12 + 0.00009/2 + log 2/2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hi]) sStar_pos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right star_bounds.2.le
        (by linarith only [h.1,log_two_gt_d9])
  unfold margin
  rw [log_six] at lower
  linarith only [lower,hs,h.1,h.2,log_two_lt_d9,log_three_lt_d9]

lemma stable_threshold {n : ℕ} (hn : 1 < n) (h : Regular n) : R/2 < margin n := by
  linarith only [margin_bound hn h,R_bounds.2]


 
def FrameEstimate : Prop :=
  ∀ n : ℕ, 1 < n → 4 ∣ n → Regular n → R/2 < margin n → thetaMin 8 ≤ -0.962 →
    ∃ (k : ℕ) (ε : ℝ), 2 ≤ k ∧ k ≤ 12 ∧ k ∣ 24 ∧
      0 ≤ ε ∧ ε ≤ 2/modulus n ∧ (k = 12 → ε = 0) ∧
      localTotal n ≤ R * (2*splitHeight n + log ((k:ℝ)/2) +
        log 8 + log 12 + 4*(-0.962)) + 2*ε*weightTotal n

theorem total_of_frame (h : FrameEstimate) : TotalBound := by
  intro n hn he hr
  obtain ⟨k,ε,hk,hu,hd,_,heps,hfull,hframe⟩ :=
    h n hn he hr (stable_threshold hn hr) theta8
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

theorem estimate_of_frame (h : FrameEstimate) : StepOneEstimate :=
  estimate_of_total (total_of_frame h)

theorem height_of_frame (h : FrameEstimate) : HeightOne :=
  height_of_estimate (estimate_of_frame h)

end
end BealWork.Triples
end

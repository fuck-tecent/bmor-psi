import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part001
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part002
import Mathlib
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/- MovingScale.  -/
section
open Filter
open scoped Topology

namespace PrimeHalfGap.MovingScale

noncomputable def cutoff (B X : ℕ) : ℕ := ⌊(Real.log (X : ℝ)) ^ B⌋₊
noncomputable def depth (X : ℕ) : ℕ := ⌊Real.sqrt (Real.log (X : ℝ))⌋₊

private theorem log_nat_tendsto : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem loglog_le {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop, Real.log (Real.log (X : ℝ)) ≤ a * Real.sqrt (Real.log (X : ℝ)) := by
  have small := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1/2 : ℝ))).bound ha
  filter_upwards [log_nat_tendsto.eventually small, log_nat_tendsto.eventually_ge_atTop 1] with X h hX
  change ‖Real.log (Real.log X)‖ ≤ a * ‖(Real.log X) ^ (1/2 : ℝ)‖ at h
  rw [Real.norm_of_nonneg (Real.log_nonneg hX), ← Real.sqrt_eq_rpow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  exact h

private theorem exp_decay {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) {a : ℝ}
    (ha : 0 < a) (C : ℝ) :
    Tendsto (fun X => C * Real.exp (-a * f X)) atTop (𝓝 0) := by
  have exponent : Tendsto (fun X => -a * f X) atTop atBot :=
    hf.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
  simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_atBot.comp exponent).const_mul C

theorem truncated_error_tendsto_zero {B : ℕ} (hB : 1 ≤ B) :
    Tendsto (fun X : ℕ => (cutoff B X : ℝ)^3 * ((cutoff B X : ℝ)+1)^6 /
      (2 : ℝ) ^ depth X) atTop (𝓝 0) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : Tendsto (fun X : ℕ => Real.sqrt (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp log_nat_tendsto
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_
    (exp_decay hs (show 0 < Real.log 2 / 2 by positivity) 128)
  filter_upwards [loglog_le (show 0 < Real.log 2 / (18*(B:ℝ)) by positivity),
    log_nat_tendsto.eventually_ge_atTop 1] with X hsmall hlarge
  let y := Real.log (X : ℝ)
  have hy : 0 < y := zero_lt_one.trans_le hlarge
  have hyB : (1 : ℝ) ≤ y^B := one_le_pow₀ hlarge
  have hz : (cutoff B X : ℝ) ≤ y^B := Nat.floor_le (by positivity)
  have hk : Real.sqrt y - 1 ≤ (depth X : ℝ) := by
    have h := Nat.lt_floor_add_one (Real.sqrt y)
    change Real.sqrt y < (depth X : ℝ) + 1 at h
    linarith
  have growth : 9*(B:ℝ)*Real.log y ≤ (Real.log 2/2)*Real.sqrt y := by
    calc
      _ ≤ (9*(B:ℝ)) * (Real.log 2 / (18*(B:ℝ)) * Real.sqrt y) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = _ := by field_simp; ring
  have rate : 9*(B:ℝ)*Real.log y - (depth X : ℝ)*Real.log 2 ≤
      Real.log 2 + (-(Real.log 2/2)) * Real.sqrt y := by
    nlinarith only [growth, mul_le_mul_of_nonneg_right hk logTwo.le]
  have numerator : (cutoff B X : ℝ)^3 * ((cutoff B X : ℝ)+1)^6 ≤
      64 * Real.exp (9*(B:ℝ)*Real.log y) := by
    have hp : y^B = Real.exp ((B:ℝ)*Real.log y) := by
      rw [Real.exp_nat_mul, Real.exp_log hy]
    have hs : (cutoff B X : ℝ)+1 ≤ 2*y^B := by linarith
    calc
      _ ≤ (y^B)^3 * (2*y^B)^6 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hz 3)
          (pow_le_pow_left₀ (by positivity) hs 6) (by positivity) (by positivity)
      _ = 64 * (y^B)^9 := by ring
      _ = _ := by
        rw [hp, ← Real.exp_nat_mul]
        push_cast
        congr 2
        ring
  calc
    _ ≤ (64 * Real.exp (9*(B:ℝ)*Real.log y)) / (2:ℝ)^depth X :=
      div_le_div_of_nonneg_right numerator (by positivity)
    _ = 64 * Real.exp (9*(B:ℝ)*Real.log y - (depth X:ℝ)*Real.log 2) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2), mul_div_assoc]
    _ ≤ 64 * Real.exp (Real.log 2 + (-(Real.log 2/2))*Real.sqrt y) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr rate) (by norm_num)
    _ = 128 * Real.exp ((-(Real.log 2/2))*Real.sqrt y) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2)]
      ring

theorem enumeration_error_tendsto_zero {B : ℕ} (hB : 1 ≤ B) :
    Tendsto (fun X : ℕ => (cutoff B X : ℝ)^(depth X+3) / (width X : ℝ)) atTop (𝓝 0) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have height : Tendsto (fun X : ℕ => (X:ℝ)^(11/20 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (11/20 : ℝ))).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_
    (exp_decay log_nat_tendsto (show 0 < (11/40 : ℝ) by norm_num) 2)
  filter_upwards [loglog_le (show 0 < (11/40 : ℝ)/(4*(B:ℝ)) by positivity),
    log_nat_tendsto.eventually_ge_atTop 1, height.eventually_ge_atTop 2,
    eventually_ge_atTop (1 : ℕ)] with X hsmall hlarge ht hX
  let y := Real.log (X : ℝ)
  have hy : 0 < y := zero_lt_one.trans_le hlarge
  have xPos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have sOne : 1 ≤ Real.sqrt y := Real.le_sqrt_of_sq_le (by simpa using hlarge)
  have sSq : (Real.sqrt y)^2 = y := Real.sq_sqrt hy.le
  have hz : (cutoff B X : ℝ) ≤ y^B := Nat.floor_le (by positivity)
  have hk : (depth X : ℝ) ≤ Real.sqrt y := Nat.floor_le (Real.sqrt_nonneg _)
  have hw : (X:ℝ)^(11/20 : ℝ)/2 ≤ (width X : ℝ) := by
    have h := Nat.lt_floor_add_one ((X : ℝ)^(11/20 : ℝ))
    change (X : ℝ)^(11/20 : ℝ) < (width X : ℝ) + 1 at h
    change (2 : ℝ) ≤ (X : ℝ)^(11/20 : ℝ) at ht
    linarith
  have growth : 4*(B:ℝ)*Real.log y ≤ (11/40)*Real.sqrt y := by
    calc
      _ ≤ (4*(B:ℝ)) * ((11/40 : ℝ)/(4*(B:ℝ)) * Real.sqrt y) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = _ := by field_simp
  have rate : ((depth X : ℝ)+3)*(B:ℝ)*Real.log y ≤ (11/40)*y := by
    have hk' : (depth X : ℝ)+3 ≤ 4*Real.sqrt y := by linarith
    have log0 : 0 ≤ Real.log y := Real.log_nonneg hlarge
    calc
      _ = ((depth X : ℝ)+3)*((B:ℝ)*Real.log y) := by ring
      _ ≤ (4*Real.sqrt y)*((B:ℝ)*Real.log y) :=
        mul_le_mul_of_nonneg_right hk' (by positivity)
      _ = Real.sqrt y * (4*(B:ℝ)*Real.log y) := by ring
      _ ≤ Real.sqrt y * ((11/40)*Real.sqrt y) :=
        mul_le_mul_of_nonneg_left growth (Real.sqrt_nonneg _)
      _ = _ := by nlinarith only [sSq]
  have numerator : (cutoff B X : ℝ)^(depth X+3) ≤ Real.exp ((11/40)*y) := by
    have hp : y^B = Real.exp ((B:ℝ)*Real.log y) := by
      rw [Real.exp_nat_mul, Real.exp_log hy]
    calc
      _ ≤ (y^B)^(depth X+3) := pow_le_pow_left₀ (by positivity) hz _
      _ = Real.exp (((depth X : ℝ)+3)*(B:ℝ)*Real.log y) := by
        rw [hp, ← Real.exp_nat_mul]
        push_cast
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr rate
  have denomPos : 0 < (X:ℝ)^(11/20 : ℝ)/2 := by positivity
  calc
    _ ≤ Real.exp ((11/40)*y) / (width X:ℝ) :=
      div_le_div_of_nonneg_right numerator (by positivity)
    _ ≤ Real.exp ((11/40)*y) / ((X:ℝ)^(11/20 : ℝ)/2) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) denomPos hw
    _ = 2 * Real.exp (-(11/40)*y) := by
      rw [Real.rpow_def_of_pos xPos, div_div_eq_mul_div,
        show -(11/40 : ℝ)*y = (11/40)*y-y*(11/20) by ring, Real.exp_sub]
      change Real.exp ((11/40)*y) * 2 / Real.exp (y*(11/20)) =
        2 * (Real.exp ((11/40)*y) / Real.exp (y*(11/20)))
      ring

theorem errors_eventually {B : ℕ} (hB : 1 ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop,
      (cutoff B X : ℝ)^3 * ((cutoff B X : ℝ)+1)^6 / (2 : ℝ)^depth X ≤ δ ∧
        (cutoff B X : ℝ)^(depth X+3) / (width X : ℝ) ≤ δ := by
  filter_upwards [(tendsto_order.1 (truncated_error_tendsto_zero hB)).2 δ hδ,
    (tendsto_order.1 (enumeration_error_tendsto_zero hB)).2 δ hδ] with X h₁ h₂
  exact ⟨h₁.le, h₂.le⟩

end PrimeHalfGap.MovingScale
end

/- EulerMass.  -/
section
open Finset
open scoped BigOperators

namespace HalfGapEulerMass

private theorem weighted_union (P : Finset ℕ) (b : ℕ → ℝ) (w : ℕ)
    (hb : ∀ p ∈ P, 0 ≤ b p) :
    (∑ T ∈ P.powerset.filter (fun T => ∃ p ∈ T, w < p), ∏ p ∈ T, b p) ≤
      (∏ p ∈ P, (1 + b p)) * ∑ p ∈ P.filter (w < ·), b p := by
  classical
  rw [Finset.sum_filter]
  induction P using Finset.induction_on with
  | empty => simp
  | @insert j P hj ih =>
    have hbj : 0 ≤ b j := hb j (by simp)
    have hbP : ∀ p ∈ P, 0 ≤ b p := fun p hp => hb p (mem_insert_of_mem hp)
    have hprod : 0 ≤ ∏ p ∈ P, (1 + b p) :=
      prod_nonneg (fun p hp => by linarith [hbP p hp])
    have hsum : 0 ≤ ∑ p ∈ P.filter (w < ·), b p :=
      sum_nonneg (fun p hp => hbP p (mem_filter.mp hp).1)
    specialize ih hbP
    rw [sum_powerset_insert hj, prod_insert hj]
    by_cases hjw : w < j
    · have expand :
          (∑ T ∈ P.powerset, if ∃ p ∈ insert j T, w < p then ∏ p ∈ insert j T, b p else 0)
            = b j * ∏ p ∈ P, (1 + b p) := by
        rw [prod_one_add P, mul_sum]
        apply sum_congr rfl
        intro T hT
        have hjT : j ∉ T := fun h => hj ((mem_powerset.mp hT) h)
        rw [ite_eq_left ⟨j, mem_insert_self j T, hjw⟩, prod_insert hjT]
      rw [expand, filter_insert, ite_eq_left hjw, sum_insert (fun h => hj (mem_filter.mp h).1)]
      calc
        _ ≤ (∏ p ∈ P, (1 + b p)) * (∑ p ∈ P.filter (w < ·), b p) +
              b j * ∏ p ∈ P, (1 + b p) := add_le_add ih le_rfl
        _ ≤ _ := by
          nlinarith [mul_nonneg (mul_nonneg hbj hprod) (add_nonneg hbj hsum)]
    · have expand :
          (∑ T ∈ P.powerset, if ∃ p ∈ insert j T, w < p then ∏ p ∈ insert j T, b p else 0)
            = b j * (∑ T ∈ P.powerset, if ∃ p ∈ T, w < p then ∏ p ∈ T, b p else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro T hT
        have hjT : j ∉ T := fun h => hj ((mem_powerset.mp hT) h)
        have heq : (∃ p ∈ insert j T, w < p) ↔ (∃ p ∈ T, w < p) := by
          simp [hjw]
        by_cases hT' : ∃ p ∈ T, w < p
        · rw [ite_eq_left (heq.mpr hT'), ite_eq_left hT', prod_insert hjT]
        · rw [ite_eq_right (mt heq.mp hT'), ite_eq_right hT', mul_zero]
      rw [expand, filter_insert, ite_eq_right hjw]
      calc
        _ = (1 + b j) * (∑ T ∈ P.powerset,
              if ∃ p ∈ T, w < p then ∏ p ∈ T, b p else 0) := by ring
        _ ≤ (1 + b j) * ((∏ p ∈ P, (1 + b p)) * ∑ p ∈ P.filter (w < ·), b p) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
        _ = _ := by ring

private theorem recip_bound (Q : Finset ℕ) (w : ℕ) (hw : 1 ≤ w)
    (hQ : ∀ p ∈ Q, w < p) : (∑ p ∈ Q, ((p : ℝ)^2)⁻¹) ≤ (w : ℝ)⁻¹ := by
  let n := max w (Q.sup id)
  have hn : w ≤ n := le_max_left _ _
  calc
    _ ≤ ∑ p ∈ Ioc w n, ((p : ℝ)^2)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact mem_Ioc.mpr ⟨hQ p hp, (le_sup (f := id) hp).trans (le_max_right _ _)⟩
      · intro i _ _
        positivity
    _ ≤ (w : ℝ)⁻¹ - (n : ℝ)⁻¹ := sum_Ioc_inv_sq_le_sub (by omega) hn
    _ ≤ _ := by exact sub_le_self _ (by positivity)

theorem euler_tail_le (P : Finset ℕ) (a : ℕ → ℝ) (w : ℕ) (hw : 1 ≤ w)
    (hP : ∀ p ∈ P, 2 ≤ p) (ha0 : ∀ p ∈ P, 0 ≤ a p)
    (ha : ∀ p ∈ P, a p ≤ 20 / (p : ℝ)) :
    (∑ T ∈ P.powerset.filter (fun T => ∃ p ∈ T, w < p),
        ∏ p ∈ T, (a p / (p : ℝ))) ≤ (20 * Real.exp 20) / (w : ℝ) := by
  classical
  let b := fun p : ℕ => a p / (p : ℝ)
  have hb : ∀ p ∈ P, 0 ≤ b p := fun p hp => div_nonneg (ha0 p hp) (by positivity)
  have upper : ∀ p ∈ P, b p ≤ 20 * ((p : ℝ)^2)⁻¹ := by
    intro p hp
    calc
      _ ≤ (20 / (p : ℝ)) / (p : ℝ) := div_le_div_of_nonneg_right (ha p hp) (by positivity)
      _ = _ := by ring_nf
  have bounded (Q : Finset ℕ) (u : ℕ) (hu : 1 ≤ u) (hQP : Q ⊆ P)
      (hQ : ∀ p ∈ Q, u < p) : (∑ p ∈ Q, b p) ≤ 20 * (u : ℝ)⁻¹ := by
    calc
      _ ≤ ∑ p ∈ Q, 20 * ((p : ℝ)^2)⁻¹ := sum_le_sum fun p hp => upper p (hQP hp)
      _ = 20 * ∑ p ∈ Q, ((p : ℝ)^2)⁻¹ := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (recip_bound Q u hu hQ) (by norm_num)
  have total : (∑ p ∈ P, b p) ≤ 20 := by
    simpa using bounded P 1 le_rfl (by rfl) hP
  have prod_bound : (∏ p ∈ P, (1 + b p)) ≤ Real.exp 20 := by
    calc
      _ ≤ ∏ p ∈ P, Real.exp (b p) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          linarith [hb p hp]
        · intro p _
          linarith [Real.add_one_le_exp (b p)]
      _ = Real.exp (∑ p ∈ P, b p) := (Real.exp_sum ..).symm
      _ ≤ _ := Real.exp_le_exp.mpr total
  have tail := bounded (P.filter (w < ·)) w hw (filter_subset ..)
    (fun p hp => (mem_filter.mp hp).2)
  calc
    _ ≤ _ := weighted_union P b w hb
    _ ≤ Real.exp 20 * (20 * (w : ℝ)⁻¹) :=
      mul_le_mul prod_bound tail (sum_nonneg fun p hp => hb p (mem_filter.mp hp).1)
        (Real.exp_pos _).le
    _ = _ := by ring

end HalfGapEulerMass
end

/- DivisorRemainder.  -/
section
open Finset Filter
open scoped BigOperators Topology

namespace HalfGapDivisor

noncomputable def truncatedWeight (P : Finset ℕ) (a : ℕ → ℝ) (D : ℕ) : ℝ :=
  ∑ T ∈ P.powerset.filter (fun T => (∏ p ∈ T, p) ≤ D), ∏ p ∈ T, a p

noncomputable def rankinConstant : ℝ :=
  Real.exp (20 * ∑' n : ℕ, (n : ℝ) ^ (-(5/4) : ℝ))

private theorem prod_nat_rpow (T : Finset ℕ) (r : ℝ) :
    ((∏ p ∈ T, p : ℕ) : ℝ) ^ r = ∏ p ∈ T, (p : ℝ) ^ r := by
  rw [Nat.cast_prod]
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    rw [prod_insert hp, prod_insert hp, Real.mul_rpow (by positivity) (by positivity), ih]

theorem truncated_weight_le (P : Finset ℕ) (a : ℕ → ℝ) (D : ℕ) (U : ℝ)
    (hU : 1 ≤ U) (hD : (D : ℝ) ≤ U)
    (hp : ∀ p ∈ P, 0 < p)
    (ha : ∀ p ∈ P, 0 ≤ a p ∧ a p ≤ 20 / (p : ℝ)) :
    0 ≤ truncatedWeight P a D ∧ truncatedWeight P a D ≤ rankinConstant * U ^ (1/4 : ℝ) := by
  classical
  let b : ℕ → ℝ := fun p => a p / (p : ℝ) ^ (1/4 : ℝ)
  have bNonneg (p : ℕ) (h : p ∈ P) : 0 ≤ b p := by
    exact div_nonneg (ha p h).1 (by positivity)
  have bLe (p : ℕ) (h : p ∈ P) : b p ≤ 20 * (p : ℝ) ^ (-(5/4) : ℝ) := by
    have pos : (0 : ℝ) < p := by exact_mod_cast hp p h
    have split : (p : ℝ) ^ (-(5/4) : ℝ) = (p : ℝ)⁻¹ / (p : ℝ) ^ (1/4 : ℝ) := by
      rw [show (-(5/4) : ℝ) = (-1 : ℝ) - 1/4 by norm_num, Real.rpow_sub pos, Real.rpow_neg_one]
    calc
      b p ≤ (20 / (p : ℝ)) / (p : ℝ) ^ (1/4 : ℝ) :=
        div_le_div_of_nonneg_right (ha p h).2 (by positivity)
      _ = _ := by rw [split, div_eq_mul_inv 20, ← mul_div_assoc]
  have weighted (T : Finset ℕ) (hT : T ⊆ P) (dT : (∏ p ∈ T, p) ≤ D) :
      (∏ p ∈ T, a p) ≤ U ^ (1/4 : ℝ) * ∏ p ∈ T, b p := by
    have bound : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ U := by
      exact (Nat.cast_le.mpr dT).trans hD
    have bProduct : 0 ≤ ∏ p ∈ T, b p := prod_nonneg fun p h => bNonneg p (hT h)
    calc
      (∏ p ∈ T, a p) = ∏ p ∈ T, ((p : ℝ) ^ (1/4 : ℝ) * b p) := by
        apply prod_congr rfl
        intro p h
        have pos : (0 : ℝ) < p := by exact_mod_cast hp p (hT h)
        dsimp [b]
        field_simp [(Real.rpow_pos_of_pos pos (1/4 : ℝ)).ne']
      _ = ((∏ p ∈ T, p : ℕ) : ℝ) ^ (1/4 : ℝ) * ∏ p ∈ T, b p := by
        rw [prod_mul_distrib, prod_nat_rpow]
      _ ≤ U ^ (1/4 : ℝ) * ∏ p ∈ T, b p :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) bound (by norm_num)) bProduct
  have boundSum : ∑ p ∈ P, b p ≤ 20 * ∑' n : ℕ, (n : ℝ) ^ (-(5/4) : ℝ) := by
    rw [← tsum_mul_left]
    refine (sum_le_sum bLe).trans (Summable.sum_le_tsum _ (fun n _ => by positivity) ?_)
    exact (Real.summable_nat_rpow.mpr (by norm_num : (-(5/4) : ℝ) < -1)).mul_left _
  have boundProd : ∏ p ∈ P, (1 + b p) ≤ rankinConstant := by
    calc
      _ ≤ ∏ p ∈ P, Real.exp (b p) :=
        prod_le_prod₀ (fun p h => add_nonneg zero_le_one (bNonneg p h))
          (fun p _ => by simpa [add_comm] using Real.add_one_le_exp (b p))
      _ = Real.exp (∑ p ∈ P, b p) := (Real.exp_sum P b).symm
      _ ≤ rankinConstant := Real.exp_le_exp.mpr boundSum
  unfold truncatedWeight
  constructor
  · exact sum_nonneg fun T hT =>
      prod_nonneg fun p h => (ha p (mem_powerset.mp (mem_filter.mp hT).1 h)).1
  · calc
      _ ≤ ∑ T ∈ P.powerset.filter (fun T => (∏ p ∈ T, p) ≤ D),
          U ^ (1/4 : ℝ) * ∏ p ∈ T, b p :=
        sum_le_sum fun T hT => weighted T (mem_powerset.mp (mem_filter.mp hT).1) (mem_filter.mp hT).2
      _ ≤ ∑ T ∈ P.powerset, U ^ (1/4 : ℝ) * ∏ p ∈ T, b p :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun T hT _ => mul_nonneg (by positivity)
            (prod_nonneg fun p h => bNonneg p (mem_powerset.mp hT h)))
      _ = U ^ (1/4 : ℝ) * ∏ p ∈ P, (1 + b p) := by rw [prod_one_add, mul_sum]
      _ ≤ rankinConstant * U ^ (1/4 : ℝ) := by
        rw [mul_comm rankinConstant]
        exact mul_le_mul_of_nonneg_left boundProd (by positivity)

theorem truncated_discrepancy_abs_le (P : Finset ℕ) (a : ℕ → ℝ) (D : ℕ) (U : ℝ)
    (r : Finset ℕ → ℝ) (hU : 1 ≤ U) (hD : (D : ℝ) ≤ U)
    (hp : ∀ p ∈ P, 0 < p) (ha : ∀ p ∈ P, |a p| ≤ 20 / (p : ℝ))
    (hr : ∀ T ⊆ P, (∏ p ∈ T, p) ≤ D → |r T| ≤ 1) :
    |∑ T ∈ P.powerset.filter (fun T => (∏ p ∈ T, p) ≤ D), (∏ p ∈ T, a p) * r T| ≤
      rankinConstant * U ^ (1/4 : ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (truncated_weight_le P (fun p => |a p|) D U hU hD hp
    (fun p h => ⟨abs_nonneg _, ha p h⟩)).2
  apply sum_le_sum
  intro T hT
  rw [abs_mul, abs_prod]
  exact mul_le_of_le_one_right (prod_nonneg (fun _ _ => abs_nonneg _))
    (hr T (mem_powerset.mp (mem_filter.mp hT).1) (mem_filter.mp hT).2)

theorem normalized_weight_le {P : Finset ℕ} {a : ℕ → ℝ} {D : ℕ} {X : ℝ}
    (hX : 4 ≤ X) (hD : (D : ℝ) ≤ 3 * X)
    (hp : ∀ p ∈ P, 0 < p)
    (ha : ∀ p ∈ P, 0 ≤ a p ∧ a p ≤ 20 / (p : ℝ)) :
    truncatedWeight P a D / (⌊X ^ (11/20 : ℝ)⌋₊ : ℝ) ≤
      (2 * rankinConstant * (3 : ℝ) ^ (1/4 : ℝ)) * X ^ (-(3/10) : ℝ) := by
  have xPos : 0 < X := by linarith
  have height : 2 ≤ X ^ (11/20 : ℝ) := by
    calc
      2 = (4 : ℝ) ^ (1/2 : ℝ) := by rw [← Real.sqrt_eq_rpow]; norm_num
      _ ≤ X ^ (1/2 : ℝ) := Real.rpow_le_rpow (by norm_num) hX (by norm_num)
      _ ≤ X ^ (11/20 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have floorLower : X ^ (11/20 : ℝ) / 2 ≤ (⌊X ^ (11/20 : ℝ)⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (X ^ (11/20 : ℝ))]
  have floorPos : 0 < (⌊X ^ (11/20 : ℝ)⌋₊ : ℝ) := by linarith
  have bound := truncated_weight_le P a D (3 * X) (by linarith) hD hp ha
  calc
    _ ≤ rankinConstant * (3*X) ^ (1/4 : ℝ) / (⌊X ^ (11/20 : ℝ)⌋₊ : ℝ) :=
      div_le_div_of_nonneg_right bound.2 floorPos.le
    _ ≤ rankinConstant * (3*X) ^ (1/4 : ℝ) / (X ^ (11/20 : ℝ) / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg (Real.exp_nonneg _) (by positivity)) (by linarith) floorLower
    _ = (2 * rankinConstant * (3 : ℝ) ^ (1/4 : ℝ)) * (X ^ (1/4 : ℝ) / X ^ (11/20 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) xPos.le, div_div_eq_mul_div]
      ring
    _ = _ := by rw [← Real.rpow_sub xPos]; norm_num

theorem normalized_weight_tendsto_zero (P : ℝ → Finset ℕ) (a : ℝ → ℕ → ℝ) (D : ℝ → ℕ)
    (h : ∀ᶠ X in atTop, (D X : ℝ) ≤ 3 * X ∧ ∀ p ∈ P X, 0 < p ∧ 0 ≤ a X p ∧ a X p ≤ 20 / (p : ℝ)) :
    Tendsto (fun X : ℝ => truncatedWeight (P X) (a X) (D X) / (⌊X ^ (11/20 : ℝ)⌋₊ : ℝ))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun X : ℝ =>
      (2 * rankinConstant * (3 : ℝ) ^ (1/4 : ℝ)) * X ^ (-(3/10) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3/10))
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [h, eventually_ge_atTop (4 : ℝ)] with X hX large
    exact div_nonneg
      (truncated_weight_le _ _ _ (3*X) (by linarith) hX.1
        (fun p hp => (hX.2 p hp).1) (fun p hp => (hX.2 p hp).2)).1 (by positivity)
  · filter_upwards [h, eventually_ge_atTop (4 : ℝ)] with X hX large
    exact normalized_weight_le large hX.1 (fun p hp => (hX.2 p hp).1)
      (fun p hp => (hX.2 p hp).2)

end HalfGapDivisor
end

/- WindowMoment.  -/
section
open Finset
open scoped BigOperators

namespace HalfGapEuler

private theorem tail_finite_window {w X M H : ℕ} (hw : w ≤ X) (hM : M ≤ 2*X) (hH : H ≤ X) :
    let P := primeSupport X 0
    (∑ m ∈ Ioc M (M+H), ((Z X m)^2 - (Z w m)^2)) ≤
      (H : ℝ) * (∑ T ∈ P.powerset.filter (fun T => ∃ p ∈ T, w < p), ∏ p ∈ T, (a p / (p:ℝ))) +
        ∑ T ∈ P.powerset.filter (fun T => (∏ p ∈ T, p) ≤ 3*X), ∏ p ∈ T, a p := by
  classical
  intro P
  let A := tailSets X w 0
  let D (T : Finset ℕ) := ∏ p ∈ T, p
  let W (T : Finset ℕ) := ∏ p ∈ T, a p
  let B := A.filter (fun T => D T ≤ 3*X)
  have hsA {T : Finset ℕ} (h : T ∈ A) : T ⊆ P := (mem_tailSets_iff.mp h).1
  have hA : A = P.powerset.filter (fun T => ∃ p ∈ T, w < p) := by
    ext T
    simp only [A, P, mem_tailSets_iff, mem_filter, mem_powerset]
  have hW {T : Finset ℕ} (h : T ⊆ P) : 0 ≤ W T := squarefree_weight_nonneg h
  have hD {T : Finset ℕ} (h : T ⊆ P) : 0 < D T := by
    apply prod_pos
    intro p hp
    exact lt_of_lt_of_le (by decide : 0 < 5) (mem_primeSupport.mp (h hp)).1
  have hB : B ⊆ A := filter_subset _ _
  have hquot (T : Finset ℕ) : W T / (D T : ℝ) = ∏ p ∈ T, (a p / (p:ℝ)) := by
    simp only [W, D, Nat.cast_prod, prod_div_distrib]
  have hwb := (HalfGapDivisors.weighted_bounds B D W M H
    (fun _ h => hD (hsA (hB h))) (fun _ h => hW (hsA (hB h)))).2
  have hmass : (∑ T ∈ B, W T / (D T : ℝ)) ≤
      ∑ T ∈ P.powerset.filter (fun T => ∃ p ∈ T, w < p), ∏ p ∈ T, (a p / (p:ℝ)) := by
    rw [← hA]
    simp_rw [← hquot]
    exact sum_le_sum_of_subset_of_nonneg hB
      (fun T hT _ => div_nonneg (hW (hsA hT)) (by positivity))
  have hrem : (∑ T ∈ B, W T) ≤
      ∑ T ∈ P.powerset.filter (fun T => (∏ p ∈ T, p) ≤ 3*X), ∏ p ∈ T, a p := by
    change (∑ T ∈ B, W T) ≤ ∑ T ∈ P.powerset.filter (fun T => D T ≤ 3*X), W T
    apply sum_le_sum_of_subset_of_nonneg
    · intro T hT
      exact mem_filter.mpr ⟨mem_powerset.mpr (hsA (hB hT)), (mem_filter.mp hT).2⟩
    · intro T hT _
      exact hW (mem_powerset.mp (mem_filter.mp hT).1)
  calc
    _ = ∑ m ∈ Ioc M (M+H), ∑ T ∈ A, if D T ∣ m then W T else 0 :=
      sum_congr rfl (fun m _ => Z_sq_sub_eq_indicator hw m)
    _ = ∑ m ∈ Ioc M (M+H), ∑ T ∈ B, if D T ∣ m then W T else 0 :=
      HalfGapDivisors.truncate_weighted A D W hM hH
    _ ≤ ∑ T ∈ B, W T * ((H:ℝ) / D T + 1) := hwb
    _ = H * (∑ T ∈ B, W T / (D T : ℝ)) + ∑ T ∈ B, W T := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro T _
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg H)) hrem

theorem window_moment_bounds :
    ∃ C : ℝ, 0 < C ∧
      (∀ (w X M H : ℕ), 1 ≤ w → w ≤ X → M ≤ 2*X → H ≤ X →
        (∑ m ∈ Ioc M (M+H), ((Z X m)^2 - (Z w m)^2)) ≤
          C * ((H:ℝ) / w + (3*(X:ℝ))^(1/4:ℝ))) ∧
      (∀ (X M H : ℕ), 1 ≤ X → M ≤ 2*X → H ≤ X →
        (∑ m ∈ Ioc M (M+H), (Z X m)^2) ≤ C * ((H:ℝ) + (3*(X:ℝ))^(1/4:ℝ))) := by
  classical
  let L := 20 * Real.exp 20
  let K := HalfGapDivisor.rankinConstant
  let A := L + K
  have hL : 0 < L := by dsimp [L]; positivity
  have hK : 0 < K := by dsimp [K, HalfGapDivisor.rankinConstant]; positivity
  have ht (w X M H : ℕ) (hw : 1 ≤ w) (hwX : w ≤ X) (hM : M ≤ 2*X) (hH : H ≤ X) :
      (∑ m ∈ Ioc M (M+H), ((Z X m)^2 - (Z w m)^2)) ≤
        A * ((H:ℝ) / w + (3*(X:ℝ))^(1/4:ℝ)) := by
    let P := primeSupport X 0
    have hP (p : ℕ) (hp : p ∈ P) : 5 ≤ p := (mem_primeSupport.mp hp).1
    have hm := HalfGapEulerMass.euler_tail_le P a w hw
      (fun p hp => le_trans (by decide : 2 ≤ 5) (hP p hp))
      (fun p hp => (a_bounds (hP p hp)).1) (fun p hp => (a_bounds (hP p hp)).2)
    have hX : (1:ℝ) ≤ X := by exact_mod_cast hw.trans hwX
    have hr := (HalfGapDivisor.truncated_weight_le P a (3*X) (3*(X:ℝ))
      (by linarith) (by simp) (fun p hp => lt_of_lt_of_le (by decide : 0 < 5) (hP p hp))
      (fun p hp => a_bounds (hP p hp))).2
    have hb := (tail_finite_window hwX hM hH).trans
      (add_le_add (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg H)) hr)
    change _ ≤ (H:ℝ) * (L / w) + K * (3*(X:ℝ))^(1/4:ℝ) at hb
    refine hb.trans ?_
    rw [show (H:ℝ) * (L / w) = L * ((H:ℝ) / w) by ring]
    dsimp only [A]
    have h1 : 0 ≤ (H:ℝ) / w := by positivity
    have h2 : 0 ≤ (3*(X:ℝ))^(1/4:ℝ) := by positivity
    nlinarith only [mul_nonneg hK.le h1, mul_nonneg hL.le h2]
  have hA : 0 < A := add_pos hL hK
  refine ⟨A+1, by linarith, ?_, ?_⟩
  · intro w X M H hw hwX hM hH
    exact (ht w X M H hw hwX hM hH).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · intro X M H hX hM hH
    have ho (m : ℕ) : Z 1 m = 1 := by simp [Z, primeSupport]
    have h := ht 1 X M H le_rfl hX hM hH
    simp only [ho, one_pow, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
      Nat.card_Ioc, Nat.add_sub_cancel_left, Nat.cast_one, div_one] at h
    have h2 : 0 ≤ (3*(X:ℝ))^(1/4:ℝ) := by positivity
    linarith

end HalfGapEuler
end

/- FixedCutoff.  -/
section
namespace PrimeHalfGap

theorem unconditional_truncation : TruncationControl := by
  obtain ⟨C,hC,ht,hf⟩ := HalfGapEuler.window_moment_bounds
  exact HalfGapEuler.truncation_from_moments hC ht hf

theorem frozen_iff_fixed_cutoff : (by
  classical
  exact
    let H : ℕ → ℕ := fun X => ⌊Real.rpow (X : ℝ) (11 / 20 : ℝ)⌋₊
    let w : ℕ → ℝ := fun n => if n.Prime then Real.log (n : ℝ) else 0
    let R : ℕ → ℕ → ℝ := fun X m =>
      ∑ d ∈ Finset.Ioc (H X) (2 * H X), w d * w (m - d) * w (m + d)
    let S : ℕ → ℕ → ℝ := fun X m =>
      9 * ∏ q ∈ (Finset.Icc 5 X).filter Nat.Prime,
        (1 - (if q ∣ m then 1 else 3 : ℝ) / (q : ℝ)) /
          (1 - 1 / (q : ℝ)) ^ 3
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 10 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ M : ℕ, X ≤ M → M ≤ 2 * X →
        (∑ m ∈ (Finset.Ioc M (M + H X)).filter (fun m => 6 ∣ m),
          (R X m - (H X : ℝ) * S X m) ^ 2) ≤ ε * (H X : ℝ) ^ 3) ↔ FixedModelEstimate := frozen_iff_fixed_model unconditional_truncation

end PrimeHalfGap
end

/- MovingCutoff.  -/
section
open Filter Finset
namespace PrimeHalfGap

theorem moving_model (z : ℕ → ℕ) (hz : Tendsto z atTop atTop)
    (hsmall : ∀ᶠ X : ℕ in atTop, z X ≤ X) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, X ≤ M → M ≤ 2*X →
        modelDifference X (z X) M (width X) ≤ η*(width X:ℝ) := by
  obtain ⟨C,hC,ht,hf⟩ := HalfGapEuler.window_moment_bounds
  let K := 10000*C
  have hk : 0 < K := by dsimp [K]; positivity
  obtain ⟨W,hW⟩ := exists_nat_gt (2*K/η)
  filter_upwards [hz.eventually_ge_atTop (max 6 W),hsmall,
    HalfGapEuler.quarter_negligible (η/(2*K)) (by positivity)] with X hw hzX hR
  intro M _ hM
  let w := z X
  let H := width X
  let R := (3*(X:ℝ))^(1/4:ℝ)
  have h6 : 6 ≤ w := (le_max_left ..).trans hw
  have hw0 : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
  have ht' : 2*K/η ≤ (w:ℝ) := hW.le.trans (by exact_mod_cast ((le_max_right ..).trans hw : W ≤ w))
  have hkw : K/(w:ℝ) ≤ η/2 := by
    rw [div_le_iff₀ hw0]; have h := (div_le_iff₀ hη).mp ht'; linarith
  have hh : H ≤ X := width_le (by dsimp [w] at h6; omega)
  have hX : 1 ≤ X := by dsimp [w] at h6; omega
  have h₁ := ht w X M H (by omega) hzX hM hh
  have h₂ := hf X M H hX hM hh
  calc
    _ ≤ _ := HalfGapEuler.model_window (w:=w) (X:=X) (by omega) hzX M H
    _ ≤ 162*(C*((H:ℝ)/w+R)+(6/(w:ℝ))^2*(C*((H:ℝ)+R))) := by gcongr
    _ ≤ K*((H:ℝ)/w+R) := HalfGapEuler.model_scalar (by exact_mod_cast h6)
      (by positivity) (by dsimp [R]; positivity) hC.le
    _ = (K/w)*(H:ℝ)+K*R := by ring
    _ ≤ η/2*(H:ℝ) + K*(η/(2*K)*(H:ℝ)) := add_le_add
      (mul_le_mul_of_nonneg_right hkw (by positivity)) (mul_le_mul_of_nonneg_left hR hk.le)
    _ = _ := by field_simp; ring

namespace Wheel

private lemma integer_norm (z : ℕ) (hz : 1 ≤ z) :
    ∏ p ∈ Icc 2 z, (1 - 1/(p:ℝ))⁻¹ = (z:ℝ) := by
  induction z, hz using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hi : insert (n+1) (Icc 2 n) = Icc 2 (n+1) := insert_Icc_right_eq_Icc_succ (show 2 ≤ n+1 by omega)
    rw [← hi,prod_insert (by simp), ih]
    push_cast
    have hr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have h1 : 0 < (n:ℝ) := by linarith
    have h2 : 0 < (n:ℝ)+1 := by linarith
    field_simp
    ring_nf
    exact mul_inv_cancel₀ h1.ne'

theorem normalizer_bounds {z : ℕ} (hz : 1 ≤ z) : 0 ≤ normalizer z ∧ normalizer z ≤ z := by
  have hlo (p : ℕ) (hp : p ∈ Icc 2 z) : 1 ≤ (1-1/(p:ℝ))⁻¹ := by
    have hr : 2 ≤ (p:ℝ) := by exact_mod_cast (mem_Icc.mp hp).1
    have hh : 0 < 1-(1/(p:ℝ)) := by
      rw [sub_pos,div_lt_one (by linarith)]
      linarith
    rw [← one_div,le_div_iff₀ hh]
    linarith [one_div_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  have hsub : primes z ⊆ Icc 2 z := filter_subset .. 
  unfold normalizer
  exact ⟨prod_nonneg (fun p hp => zero_le_one.trans (hlo p (hsub hp))),
    (prod_le_prod_of_subset_of_one_le₀ hsub (fun p hp => zero_le_one.trans (hlo p (hsub hp)))
      (fun p hp _ => hlo p hp)).trans (integer_norm z hz).le⟩
end Wheel

end PrimeHalfGap
end

/- WheelBonferroni.  -/
section
open Finset
open scoped Classical

namespace PrimeHalfGap.Wheel.Bonferroni

noncomputable def partialSum (b k : ℕ) : ℝ :=
  ∑ j ∈ range k, (-1 : ℝ)^j * (b.choose j : ℝ)

theorem pointwise (b k : ℕ) :
    |(if b = 0 then (1 : ℝ) else 0) - partialSum b k| ≤ (b.choose k : ℝ) := by
  cases k with
  | zero =>
    by_cases hb : b = 0 <;> simp [partialSum, hb]
  | succ k =>
    cases b with
    | zero =>
      simp [partialSum, Finset.sum_range_succ', Nat.choose_zero_succ]
    | succ b =>
      have he : partialSum (b+1) (k+1) = (-1 : ℝ)^k * (b.choose k : ℝ) := by
        unfold partialSum
        exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := b) (m := k))
      rw [he]
      simp only [Nat.succ_ne_zero, ite_false, zero_sub, abs_neg, abs_mul, abs_pow, abs_one,
        one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (b.choose k))]
      exact_mod_cast (show b.choose k ≤ (b+1).choose (k+1) by rw [Nat.choose_succ_succ]; omega)

variable {α β : Type*} [DecidableEq α]

noncomputable def intersectionCount (D : Finset β) (bad : β → Finset α) (T : Finset α) : ℝ :=
  ((D.filter fun d => T ⊆ bad d).card : ℝ)

theorem layer_count (D : Finset β) (P : Finset α) (bad : β → Finset α) (j : ℕ) :
    (∑ d ∈ D, (((P ∩ bad d).card.choose j : ℕ) : ℝ)) =
      ∑ T ∈ P.powersetCard j, intersectionCount D bad T := by
  classical
  calc
    _ = ∑ d ∈ D, ∑ T ∈ P.powersetCard j, if T ⊆ bad d then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro d _
      rw [Finset.sum_boole, ← Finset.card_powersetCard]
      congr 2
      ext T
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
      tauto
    _ = _ := by rw [sum_comm]; simp [intersectionCount]

theorem partialSum_sum (D : Finset β) (P : Finset α) (bad : β → Finset α) (k : ℕ) :
    (∑ d ∈ D, partialSum ((P ∩ bad d).card) k) =
      ∑ j ∈ range k, (-1 : ℝ)^j * ∑ T ∈ P.powersetCard j, intersectionCount D bad T := by
  classical
  unfold partialSum
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, layer_count]

theorem window_error (D : Finset β) (P : Finset α) (bad : β → Finset α) (k : ℕ) :
    |((D.filter (fun d => (P ∩ bad d).card = 0)).card : ℝ) -
      (∑ j ∈ range k, (-1 : ℝ)^j * ∑ T ∈ P.powersetCard j, intersectionCount D bad T)| ≤
      ∑ T ∈ P.powersetCard k, intersectionCount D bad T := by
  classical
  rw [← partialSum_sum, ← layer_count, ← Finset.sum_boole, ← sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => pointwise _ _)

end PrimeHalfGap.Wheel.Bonferroni
end

/- BonferroniTransfer.  -/
section
open Finset
open scoped Classical

namespace PrimeHalfGap.Wheel.Bonferroni

variable {α β γ : Type*} [DecidableEq α]

noncomputable def goodCount (D : Finset β) (P : Finset α) (bad : β → Finset α) : ℝ :=
  ((D.filter (fun d => (P ∩ bad d).card = 0)).card : ℝ)

noncomputable def layer (P : Finset α) (F : Finset α → ℝ) (j : ℕ) : ℝ :=
  ∑ T ∈ P.powersetCard j, F T

noncomputable def truncation (P : Finset α) (F : Finset α → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, (-1 : ℝ)^j * layer P F j

theorem layer_scale (P : Finset α) (F : Finset α → ℝ) (j : ℕ) (s : ℝ) :
    layer P (fun T => s * F T) j = s * layer P F j := by
  simp only [layer, Finset.mul_sum]

theorem truncation_scale (P : Finset α) (F : Finset α → ℝ) (k : ℕ) (s : ℝ) :
    truncation P (fun T => s * F T) k = s * truncation P F k := by
  unfold truncation
  simp only [Finset.mul_sum, layer_scale]
  exact sum_congr rfl (fun _ _ => by ring)

theorem layer_difference {P : Finset α} {F G e : Finset α → ℝ} {j : ℕ}
    (hb : ∀ T ∈ P.powersetCard j, |F T-G T| ≤ e T) :
    |layer P F j - layer P G j| ≤ layer P e j := by
  unfold layer
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb)

theorem truncation_difference {P : Finset α} {F G e : Finset α → ℝ} {k : ℕ}
    (hb : ∀ T ⊆ P, T.card ≤ k → |F T-G T| ≤ e T) :
    |truncation P F k - truncation P G k| ≤ ∑ j ∈ range k, layer P e j := by
  unfold truncation
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  apply layer_difference
  intro T hT
  obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hT
  exact hb T hsub (hc.trans_le (Finset.mem_range.mp hj).le)

theorem compare_window_period (D : Finset β) (D₀ : Finset γ) (P : Finset α)
    (bad : β → Finset α) (bad₀ : γ → Finset α) (k : ℕ) (θ e : Finset α → ℝ)
    {H W : ℝ} (hH : 0 ≤ H) (hW : 0 < W)
    (href : ∀ T ⊆ P, T.card ≤ k → intersectionCount D₀ bad₀ T = W * θ T)
    (hwin : ∀ T ⊆ P, T.card ≤ k → |intersectionCount D bad T - H*θ T| ≤ e T) :
    |goodCount D P bad - (H/W)*goodCount D₀ P bad₀| ≤
      2*H*layer P θ k + ∑ j ∈ range (k+1), layer P e j := by
  classical
  let I := intersectionCount D bad
  let R := intersectionCount D₀ bad₀
  let s := H/W
  have hs : 0 ≤ s := div_nonneg hH hW.le
  have heq {T : Finset α} (hT : T ⊆ P) (hTk : T.card ≤ k) : s * R T = H*θ T := by
    change (H/W) * intersectionCount D₀ bad₀ T = _
    rw [href T hT hTk]
    field_simp
  have herr (T : Finset α) (hT : T ⊆ P) (hTk : T.card ≤ k) :
      |I T - s*R T| ≤ e T := by rw [heq hT hTk]; exact hwin T hT hTk
  have hrefk : s * layer P R k = H * layer P θ k := by
    rw [← layer_scale, ← layer_scale]
    apply sum_congr rfl
    intro T hT
    obtain ⟨hsub,hc⟩ := Finset.mem_powersetCard.mp hT
    exact heq hsub hc.le
  have h1 : |goodCount D P bad - truncation P I k| ≤ layer P I k :=
    window_error D P bad k
  have h2 : |truncation P I k - s*truncation P R k| ≤ ∑ j ∈ range k, layer P e j := by
    rw [← truncation_scale]
    exact truncation_difference herr
  have h3 : |s*truncation P R k - s*goodCount D₀ P bad₀| ≤ s * layer P R k := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (window_error D₀ P bad₀ k) hs
  have h4 : layer P I k ≤ s * layer P R k + layer P e k := by
    have hd : |layer P I k - s * layer P R k| ≤ layer P e k := by
      rw [← layer_scale]
      apply layer_difference
      intro T hT
      obtain ⟨hsub,hc⟩ := Finset.mem_powersetCard.mp hT
      exact herr T hsub hc.le
    linarith [(abs_le.mp hd).2]
  change |goodCount D P bad - s * goodCount D₀ P bad₀| ≤ _
  rw [Finset.sum_range_succ]
  have ht := abs_sub_le (goodCount D P bad) (truncation P I k) (s*goodCount D₀ P bad₀)
  have ht' := abs_sub_le (truncation P I k) (s*truncation P R k) (s*goodCount D₀ P bad₀)
  linarith only [ht, ht', h1, h2, h3, h4, hrefk]

end PrimeHalfGap.Wheel.Bonferroni
end

import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.LeftPeak
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part054

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/LeftSum.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure
(Apache 2.0, ff8607e35d06ec684a7780f05b7d294d93a72f90).
-/

noncomputable section
open Finset MeasureTheory Filter
open scoped UpperHalfPlane
open Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
open R15 R15Gram R13Mass

namespace HBFixedSieve.Left


open R15Spec (small small_pos)

def widthK : ℝ := 1 + leftRatio + leftRatio * small * leftDensity
def massL : ℝ := 1 + 1 / (small * leftDensity)
def height (P : ℕ) : ℝ := small / P

theorem K_spec : 1 ≤ widthK ∧ leftRatio ≤ widthK ∧ leftRatio * small * leftDensity ≤ widthK := by
  have hs := small_pos
  have hr := leftRatio_pos
  have hd := leftDensity_pos
  have hn : 0 ≤ leftRatio * small * leftDensity := by positivity
  unfold widthK
  exact ⟨by linarith,by linarith,by linarith⟩

theorem L_ge : 1 ≤ massL := by
  have hs := small_pos
  have hd := leftDensity_pos
  exact le_add_of_nonneg_right (by positivity)

variable {q e P i k : ℕ} {a b J C D H K : ℝ}

theorem height_pos (P : ℕ) [NeZero P] : 0 < height P :=
  div_pos small_pos (Nat.cast_pos.mpr (NeZero.pos P))

theorem scale_cut [NeZero P] (hJ : 0 < J) :
    1 / (lowHeight (height P) J * (P:ℝ)) ≤ massL * J := by
  have hp : 0 < (P:ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hs := small_pos
  calc
    _ = (1/(small*leftDensity))*J := by unfold lowHeight height leftDensity; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hJ.le

theorem pair_budget (hH : 4 ≤ (2:ℝ)^k) (hK : 1 ≤ K) (hk : K ≤ 2^k)
    (he : (e:ℝ) ≤ 2^k) (hq : (q:ℝ) ≤ ((2:ℝ)^k)^3) (hd : 1 ≤ D) :
    divisorBudget e e q k K (e+q/D) D (r3Tau ((2^k)^128)) := by
  let X := (2:ℝ)^k
  have hx : 4 ≤ X := hH
  have hx' : 1 ≤ X := by linarith
  have hc : (e:ℝ)+q/D ≤ X^4 := by
    calc
      _ ≤ X + X^3 := add_le_add he ((div_le_self (Nat.cast_nonneg q) hd).trans hq)
      _ ≤ X^3 + X^3 := add_le_add_left (le_self_pow₀ hx' (by decide)) _
      _ ≤ _ := by rw [← two_mul,show 4 = 3+1 from rfl,pow_succ X 3,mul_comm]; gcongr; linarith
  intro j hj n hn h
  have hd' := zero_lt_one.trans_le hd
  obtain ⟨hi,hj'⟩ := mem_product.mp hj
  have hi' : (2:ℝ)^j.1 ≤ X := pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (mem_range.mp hi))
  have hj'' : (2:ℝ)^j.2 ≤ X := pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (mem_range.mp hj'))
  have hf : ((fee K (e+q/D) D j.1 j.2:ℕ):ℝ) ≤ X^9 := by
    apply le_trans _ (le_of_eq (show (((2^k:ℕ)^9:ℕ):ℝ) = X^9 by simp [X]))
    apply Nat.cast_le.mpr
    apply Nat.ceil_le.mpr
    push_cast
    calc
      _ ≤ 4*K^2*(e+q/D)*(2:ℝ)^j.1*2^j.2 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_self
          (by positivity) hd) (by positivity)) (by positivity)
      _ ≤ X*X^2*X^4*X*X := by
        change K ≤ X at hk
        gcongr
      _ = X^9 := by ring
  apply r3Tau_bound hn
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine le_trans (Nat.cast_le.mpr h) ?_
  unfold pairRange
  push_cast
  calc
    _ ≤ X * X + X^3 * X^9 := by gcongr
    _ = X^2 + X^12 := by ring
    _ ≤ X^12 + X^12 := add_le_add_left (pow_le_pow_right₀ hx' (by decide)) _
    _ ≤ X^13 := by rw [← two_mul,show 13 = 12+1 from rfl,pow_succ X 12,mul_comm]; gcongr; linarith
    _ ≤ X^128 := pow_le_pow_right₀ hx' (by decide)

def Ready (k : ℕ) : Prop :=
  4 ≤ (2:ℝ)^k ∧ widthK ≤ 2^k ∧ massL ≤ 2^k

theorem eventually_ready : ∀ᶠ k : ℕ in atTop, Ready k := by
  have h : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact (h.eventually (eventually_ge_atTop 4)).and
    ((h.eventually (eventually_ge_atTop widthK)).and (h.eventually (eventually_ge_atTop massL)))

theorem setup [NeZero P] (hk : Ready k) (he : 0 < e) (hep : e < P) (hp : P ≤ 2^k)
    (hJ : (e:ℝ) ≤ J) (hj : J ≤ 2^k)
    (q : EisensteinDenominator P) (hq : q ∈ moduli P (lowHeight (height P) J)) :
    Scale q.val q.val 1 e e k (lowHeight (height P) J) (2 * highHeight (height P) J)
      widthK (e+q.val/(J/e)) (J/e) ∧
    divisorBudget e e q.val k widthK (e+q.val/(J/e)) (J/e) (r3Tau ((2^k)^128)) := by
  have hp' : (P:ℝ) ≤ 2^k := by exact_mod_cast hp
  have hp₁ : 1 ≤ (P:ℝ) := by exact_mod_cast NeZero.pos P
  have he' : 1 ≤ (e:ℝ) := by exact_mod_cast he
  have he₀ := zero_lt_one.trans_le he'
  have hd : 1 ≤ J/e := (one_le_div he₀).mpr hJ
  have hJ₀ := he₀.trans_le hJ
  have hd' := height_pos P
  obtain ⟨ha,hab,_⟩ := broad_heights hd' hJ₀
  obtain ⟨hK,hR,hD⟩ := K_spec
  constructor
  · refine window_scale he (hep.trans_le (Nat.le_of_dvd q.property.1 q.property.2)) hd
      ((div_le_self hJ₀.le he').trans hj) hK ha hab ?_ ?_
    · rw [left_ratio]
      exact mul_le_mul_of_nonneg_right (hR.trans (le_self_pow₀ hK (by decide))) ha.le
    · rw [left_ratio]
      refine le_trans ?_ hD
      calc
        _ = leftRatio * height P * leftDensity := by unfold lowHeight leftDensity;field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (div_le_self small_pos.le hp₁) leftRatio_pos.le) leftDensity_pos.le
  · refine pair_budget hk.1 hK hk.2.1 (hJ.trans hj) ?_ hd
    have hq' := (mem_moduli q).mp hq
    have hz := scale_cut (P:=P) hJ₀
    rw [div_mul_eq_div_div,div_le_iff₀ (zero_lt_one.trans_le hp₁)] at hz
    calc
      _ ≤ massL * J * P := hq'.trans hz
      _ ≤ (2:ℝ)^k * 2^k * 2^k := by have := hk.2.2; gcongr
      _ = _ := by ring

theorem charge_sum (P : ℕ) (hk : Ready k) (hJ : 1 ≤ J) (hj : J ≤ 2^k) :
    (1+Real.log (massL*J))/P + (massL*J)/J^2 ≤ (massL+1)*(1+(k:ℝ))*(1/J+1/P) := by
  have hj₀ := zero_lt_one.trans_le hJ
  have hL := L_ge
  have hZ : massL*J ≤ (2:ℝ)^k*2^k := mul_le_mul hk.2.2 hj hj₀.le (by positivity)
  have hl : 1 + Real.log (massL*J) ≤ (massL+1)*(1+(k:ℝ)) := by
    have hz := Real.log_le_log (by positivity) hZ
    rw [Real.log_mul (x:=(2:ℝ)^k) (by positivity) (by positivity), Real.log_pow] at hz
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
      (Nat.cast_nonneg (α:=ℝ) k)
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  rw [mul_add,add_comm ((massL+1)*_*(1/J))]
  refine add_le_add ?_ ?_
  · simpa only [div_eq_mul_inv,one_mul] using (div_le_div_of_nonneg_right hl (Nat.cast_nonneg P))
  · rw [show massL*J/J^2 = massL*(1/J) by field_simp]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))) (by positivity)

def tau (k : ℕ) : ℝ := r3Tau ((2^k)^128)
def weight (k e P : ℕ) (J ξ : ℝ) : ℝ :=
  (((1+(k:ℝ)) * tau k)^6) * (e:ℝ)^6 * (1+|ξ|)^6 * J * (1+J/P)

theorem tau_ge (k : ℕ) : 1 ≤ tau k := by
  have h := r3Tau_bound (X:=(2^k)^128) (n:=1) (by decide) (one_le_pow₀ (one_le_pow₀ (by decide)))
  simp only [Nat.divisors_one,Finset.card_singleton] at h
  unfold tau
  exact_mod_cast h

theorem weight_ge (k P : ℕ) (he : 0 < e) (hJ : 0 ≤ J) (ξ : ℝ) :
    (e:ℝ)^2 * J * (1+J/P) ≤ weight k e P J ξ := by
  have he' : 1 ≤ (e:ℝ) := by exact_mod_cast he
  have ht : 1 ≤ (1+(k:ℝ))*tau k :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) (tau_ge k)
  unfold weight
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ hJ
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))))
  exact (pow_le_pow_right₀ he' (by decide : 2 ≤ 6)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht))

def charge (M : ℝ) := leftRatio^2 * ((8*widthK^2+3)*2*(2*widthK*(16*M^2))) * (massL+1)

theorem charge_nn (M : ℝ) : 0 ≤ charge M := by
  have := K_spec.1
  have := L_ge
  unfold charge
  positivity

theorem charge_weight (M : ℝ) (ξ : ℝ) (he : 0 < e) (hJ : 0 ≤ J) :
    charge M * (1+(k:ℝ))^3 * tau k * (e:ℝ)^3 * (1+|ξ|)^6 * J * (1+J/P) ≤
      charge M * weight k e P J ξ := by
  have hc := charge_nn M
  have ht := tau_ge k
  have he' : 1 ≤ (e:ℝ) := by exact_mod_cast he
  have hk : 1 ≤ 1+(k:ℝ) := by simp
  unfold weight
  rw [mul_pow,←mul_assoc,←mul_assoc,←mul_assoc,←mul_assoc,←mul_assoc]
  have ht' : tau k ≤ tau k^6 := le_self_pow₀ ht (by decide)
  gcongr
  · decide
  · decide

set_option maxHeartbeats 800000 in
theorem charge_off [NeZero P] (hk : Ready k) (he : 0 < e) (hep : e < P) (hp : P ≤ 2^k)
    (hJ : (e:ℝ) ≤ J) (hj : J ≤ 2^k) (M ξ : ℝ) {s : ℍ → ℂ}
    (h : Bound s (single e (J/e)) (lowHeight (height P) J) (2*highHeight (height P) J)
      (M * Real.sqrt (2*highHeight (height P) J) * J * (1+|ξ|)^3)) :
    off P s s (lowHeight (height P) J) (2*highHeight (height P) J) ≤
      charge M * weight k e P J ξ := by
  have hJ₁ := (show 1 ≤ (e:ℝ) by exact_mod_cast he).trans hJ
  have hJ₀ := zero_lt_one.trans_le hJ₁
  obtain ⟨ha,hab,_⟩ := broad_heights (height_pos P) hJ₀
  have hb := ha.trans_le hab
  have hK := zero_le_one.trans K_spec.1
  have hz := one_le_mul_of_one_le_of_one_le L_ge hJ₁
  have hu := h.nn
  refine (off_bound ha hab hK he hJ hz (scale_cut hJ₀) h (setup hk he hep hp hJ hj)).trans ?_
  refine (mul_le_mul_of_nonneg_left (charge_sum P hk hJ₁ hj) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (charge_weight M ξ he hJ₀.le)
  have hh : ((grids k).card:ℝ) = (1+(k:ℝ))^2 := by simp [grids,sq,add_comm]
  let b := 2*highHeight (height P) J
  let a := lowHeight (height P) J
  have h₁ : b * (a^2)⁻¹ * b = leftRatio^2 := by
    have hr : b = leftRatio * a := left_ratio _ _
    rw [hr]
    have h' : 0 < a := ha
    field_simp
  rw [hh]
  unfold charge tau
  have h₃ : J^2*(1/J+1/(P:ℝ)) = J*(1+J/P) := by
    have hp₀ : 0 < (P:ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
    field_simp
  have hw : leftRatio^2 = 2*highHeight (height P) J * (lowHeight (height P) J^2)⁻¹ *
      (Real.sqrt (2*highHeight (height P) J) * Real.sqrt (2*highHeight (height P) J)) := by
    rw [Real.mul_self_sqrt hb.le];exact h₁.symm
  rw [hw,mul_assoc _ J (1+J/↑P),←h₃]
  generalize 1+|ξ| = X
  generalize 1+(k:ℝ) = Y
  generalize 8*widthK^2+3 = W
  generalize massL+1 = Z
  generalize 1/J + 1/(P:ℝ) = T
  ring

theorem freq_zero (J : ℝ) : leftFreq 0 J = leftBand J := by
  simp [leftFreq]

theorem mass_bound {B : ℝ} (hχ : ∀ x, ‖r16Band x‖ ≤ B)
    (hJ : 1 ≤ J) (ξ : ℝ) (r : ℤ) (e : ℕ) :
    coeffSq (leftBand J) (leftCoeff r16Band ξ J r e 0) ≤ 3*J*B^2 := by
  rw [←freq_zero]
  exact left_mass_le hJ hχ ξ r e 0

theorem positive_price :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {P : ℕ} [NeZero P] {k e : ℕ} {J : ℝ} {ε : ℤ}, Ready k →
      0 < e → e < P → P ≤ 2^k → (e:ℝ) ≤ J → J ≤ 2^k → |ε|=1 → ∀ ξ r,
      R15Spec.positiveCost P ε (R15Spec.profile 0 (height P)) (leftBand J)
        (leftCoeff r16Band ξ J r e 0) ≤ C * weight k e P J ξ := by
  obtain ⟨B,hB,hχ⟩ := left_cutoff_bound r16_band.continuous r16_band_support
  obtain ⟨M,_,hM⟩ := left_bound r16_band r16_band_support
  have hc := charge_nn M
  refine ⟨54*B^2+charge M,by nlinarith,?_⟩
  intro P _ k e J ε hk he hep hp hJ hj hε ξ r
  have hε' : ε = 1 ∨ ε = -1 := (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp hε
  have hε₀ : ε ≠ 0 := by omega
  have he' : 1 ≤ (e:ℝ) := by exact_mod_cast he
  have hJ₁ := he'.trans hJ
  have hJ₀ := zero_lt_one.trans_le hJ₁
  have hd := height_pos P
  have hprice := (left_prices P hε₀ 0 hd r16Band ξ hJ₀ r e 0).2
  have h := hM ε hε' 0 (height P) ξ J r e 0 hd he hJ
  simp only [pow_zero,one_mul,freq_zero,abs_zero,add_zero] at hprice h
  rw [add_mul]
  refine hprice.trans (add_le_add ?_ (charge_off hk he hep hp hJ hj M ξ h))
  calc
    _ ≤ 18 * (3*J*B^2) := mul_le_mul_of_nonneg_left (mass_bound hχ hJ₁ ξ r e) (by norm_num)
    _ = 54*B^2*J := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ (weight_ge k P he hJ₀.le ξ)
      exact (le_mul_of_one_le_left hJ₀.le (one_le_pow₀ he')).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))

end HBFixedSieve.Left

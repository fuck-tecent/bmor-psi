import Conjectures.Goldbach.Ogp12SieveShift.SsSequence
import Conjectures.Goldbach.Ogp12SieveShift.SsSeries
import Conjectures.Goldbach.Ogp12SieveShift.SsMertens

namespace Conjectures.Goldbach.Ogp12SieveShift_aux

open Finset Filter Topology Ogp12ErdosTotal_aux
noncomputable section

open Ogp12FiPrimes_aux (primeErr primeIntegral)

def SsVolume : Prop := ∀ {x : ℝ}, 4 ≤ x →
  Real.pi / 2 * x - 4 * Real.sqrt x ≤ primeIntegral x * (Real.log x)^2

def SsBV : Prop := ∀ θ : ℝ, 0 ≤ θ → θ < 1/8 → ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
    ∀ a : ℕ → ℕ, (∑ d ∈ Icc 1 ⌊(X:ℝ)^θ⌋₊, tau d * primeErr X d (a d)) ≤
      K * X / Real.log X ^ 4

def ssZ (X : ℕ) := (X:ℝ)^(1/56:ℝ)
def ssW (X : ℕ) := (X:ℝ)^(0.102:ℝ)
def ssY (X : ℕ) := (X:ℝ)^(0.289:ℝ)
def ssScale (c : ℤ) (X : ℕ) := ssBase X * ssV c (ssZ X)
def ssBudget (X : ℕ) := (X:ℝ) / Real.log X ^ 4
def ssTail (c : ℤ) (X : ℕ) (D : ℝ) := ∑ d ∈ Icc 1 ⌊D⌋₊, tau d * ssE c X d

lemma ssLog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma ssPower {b : ℝ} (hb : 0 < b) : Tendsto (fun X : ℕ => (X:ℝ)^b) atTop atTop :=
  (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop

lemma ssZ_top : Tendsto ssZ atTop atTop := ssPower (by norm_num : (0:ℝ) < 1/56)

lemma ssSave {b : ℝ} (hb : b < 1) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C * (X : ℝ)^b ≤ ssBudget X := by
  simpa only [pow_zero,mul_one,ssBudget] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (Ogp12FiWeighted_aux.power_saving hb C 0 4)

lemma ssRawBound (h : SsVolume) : ∀ᶠ X : ℕ in atTop,
    psi 1 * (Real.pi / 2) * X ≤ 1.00001 * ssBase X * Real.log X ^ 2 := by
  filter_upwards [ssPower (by norm_num : (0:ℝ) < 1/2) |>.eventually (eventually_ge_atTop 500000),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 4)] with X hs hx
  rw [← Real.sqrt_eq_rpow] at hs
  have hx' := Real.sq_sqrt (show 0 ≤ (X : ℝ) by linarith)
  have hr : 500000 * Real.sqrt X ≤ (X:ℝ) := by nlinarith
  have hp : 3 * (X:ℝ) ≤ Real.pi * X :=
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by positivity)
  have h' : Real.pi / 2 * X ≤ 1.00001 * primeIntegral X * Real.log X ^ 2 := by
    linarith only [h hx, hr, hp, Real.sqrt_nonneg (X:ℝ)]
  unfold ssBase
  linarith only [mul_le_mul_of_nonneg_left h' psi_one.1.le]

lemma ssBase_pos (h : SsVolume) : ∀ᶠ X : ℕ in atTop, 0 < ssBase X := by
  filter_upwards [ssRawBound h,eventually_ge_atTop 2] with X hX hx
  have hh : 0 < psi 1 * (Real.pi / 2) * X := by have := psi_one.1; positivity
  by_contra! hn
  exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hn) (sq_nonneg _))) (hh.trans_le hX)

lemma ssScale_pos (h : SsVolume) (c : ℤ) : ∀ᶠ X : ℕ in atTop, 0 < ssScale c X :=
  (ssBase_pos h).mono fun X hX => mul_pos hX (ssV_pos c _)

lemma ssV_scaled {c : ℤ} (hc : c ≠ 0) : Tendsto (fun X : ℕ => Real.log X * ssV c (ssZ X))
    atTop (𝓝 (56 * (Real.exp (-Real.eulerMascheroniConstant) * ssS c))) := by
  refine ((ssV_lim hc).comp ssZ_top).const_mul (56:ℝ) |>.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X hx
  simp only [Function.comp_apply, ssZ, Real.log_rpow (show (0:ℝ) < X by positivity)]
  ring

lemma ssBudget_le (h : SsVolume) {c : ℤ} (hc : c ≠ 0) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, C * ssBudget X ≤ ε * ssScale c X := by
  let d := 28 * (Real.exp (-Real.eulerMascheroniConstant) * ssS c)
  have hs := (ssRatio_lim hc).1
  have hd : 0 < d := by unfold d; positivity
  have hu : d < 56 * (Real.exp (-Real.eulerMascheroniConstant) * ssS c) := by unfold d at *; linarith
  let b := psi 1 * (Real.pi / 2)
  have hb : 0 < b := by have := psi_one.1; unfold b; positivity
  filter_upwards [ssRawBound h,ssBase_pos h,(tendsto_order.mp (ssV_scaled hc)).1 d hu,
    ssLog.eventually (eventually_ge_atTop (C * 1.00001 / (ε*d*b))), ssLog.eventually
      (eventually_gt_atTop 0)] with X hX hbX hv hl hl0
  change d < Real.log X * ssV c (ssZ X) at hv
  change b * X ≤ _ at hX
  rw [div_le_iff₀ (by positivity)] at hl
  have hh := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg X : (0:ℝ) ≤ X)
  have hi := mul_le_mul_of_nonneg_left hX (show 0 ≤ Real.log X * ε * d by positivity)
  have hj := mul_le_mul_of_nonneg_right hv.le
    (show 0 ≤ Real.log X * ε * 1.00001 * ssBase X * Real.log X ^ 2 by positivity)
  rw [ssBudget, ← mul_div_assoc, div_le_iff₀ (by positivity), ssScale]
  linarith only [hh,hi,hj]

lemma ssTau_nn (d : ℕ) : 0 ≤ tau d := Nat.cast_nonneg _

lemma ssTau_le {d : ℕ} (hd : 0 < d) : tau d ≤ d := by
  have h : d.divisors ⊆ Icc 1 d := fun e he =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors he, Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors he)⟩
  unfold tau
  exact Nat.cast_le.mpr ((card_le_card h).trans_eq (by rw [Nat.card_Icc]; omega))

lemma ssTail_le (h : SsBV) (c : ℤ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1/8) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ssTail c X ((X:ℝ)^θ) ≤ K * ssBudget X := by
  obtain ⟨K,hK,hv⟩ := h θ hθ hθ'
  refine ⟨K+1,by linarith,?_⟩
  filter_upwards [hv,ssSave (b := θ+θ) (by linarith) (c.natAbs + 1),
    eventually_ge_atTop 1] with X hx hs hx1
  let D := (X:ℝ)^θ
  let B := Icc 1 ⌊D⌋₊
  have hX : (0:ℝ) < X := by positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have h1 : (∑ d ∈ B, tau d * (c.natAbs + (1:ℝ))) ≤ ssBudget X := by
    calc
      _ ≤ ∑ _d ∈ B, D * (c.natAbs + (1:ℝ)) := by
        refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (ssTau_le (mem_Icc.mp hd).1).trans
          ((Nat.cast_le.mpr (mem_Icc.mp hd).2).trans (Nat.floor_le hD))
      _ ≤ D * (D * (c.natAbs + (1:ℝ))) := by
        rw [sum_const, nsmul_eq_mul, show B.card = ⌊D⌋₊ by unfold B; rw [Nat.card_Icc]; omega]
        exact mul_le_mul_of_nonneg_right (Nat.floor_le hD) (by positivity)
      _ ≤ _ := by
        rw [Real.rpow_add hX] at hs
        unfold D
        exact (le_of_eq (by ring)).trans hs
  rw [ssTail, add_mul, one_mul]
  rw [show K * ssBudget X = K * X / Real.log X ^ 4 by rw [ssBudget, mul_div_assoc]]
  refine le_trans ?_ (add_le_add (hx (ssRes c)) h1)
  rw [← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (ssE_le (mem_Icc.mp hd).1 c X) (ssTau_nn d)

lemma ssTail_small (h : SsVolume) (hb : SsBV) {c : ℤ} (hc : c ≠ 0)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1/8) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ssTail c X ((X:ℝ)^θ) ≤ ε * ssScale c X := by
  obtain ⟨K,_,hk⟩ := ssTail_le hb c hθ hθ'
  filter_upwards [hk,ssBudget_le h hc K he] with X h1 h2
  exact h1.trans h2

lemma ssPowSmall (h : SsVolume) {c : ℤ} (hc : c ≠ 0)
    {b : ℝ} (hb : b < 1) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, C * (X:ℝ)^b ≤ ε * ssScale c X := by
  filter_upwards [ssSave hb C,ssBudget_le h hc 1 he] with X h1 h2
  rw [one_mul] at h2
  exact h1.trans h2

end
end Conjectures.Goldbach.Ogp12SieveShift_aux

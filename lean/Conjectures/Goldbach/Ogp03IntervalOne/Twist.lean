import Mathlib
import Conjectures.Goldbach.Ogp03IntervalOne.Rankin

open Finset Filter Topology ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace Ogp

open ArithmeticFunction ASingle.TI
open scoped ArithmeticFunction.Moebius

private lemma power_saving {C L Y T U D : ℝ} (hl : 8 ≤ L) (hC : 0 ≤ C)
    (hY : Real.exp (L/100) ≤ Y) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (ht : T ≤ Real.exp (L/1000)) (hu : U ≤ Real.exp (5*L))
    (hc : 8*C * L ^ D ≤ Real.exp (L/2000)) :
    C * U ^ (1/10000:ℝ) * T * Y ^ (GoldbachQuasiRh.q0a (1/2)+1/10000) +
      Y * L ^ (-(D+1)) ≤ Y * L ^ (-D) / 4 := by
  have hL : 0 < L := by linarith
  have hy : 1 ≤ Y := (Real.one_le_exp (by positivity : 0 ≤ L/100)).trans hY
  have hy' := zero_lt_one.trans_le hy
  have hu' : U ^ (1/10000:ℝ) ≤ Real.exp (L/2000) := by
    apply (Real.rpow_le_rpow hU hu (by norm_num : (0:ℝ) ≤ 1/10000)).trans
    rw [← Real.exp_mul, show 5*L*(1/10000) = L/2000 by ring]
  have hm := mul_le_mul (mul_le_mul hc hu' (by positivity) (by positivity)) ht hT (by positivity)
  rw [← Real.exp_add,← Real.exp_add,show L/2000+L/2000+L/1000 = L/100 * (1/5) by ring,
    Real.exp_mul] at hm
  have hn := hm.trans (Real.rpow_le_rpow (Real.exp_nonneg _) hY (by norm_num))
  have ha := mul_le_mul hn (Real.rpow_le_rpow_of_exponent_le hy
    (show GoldbachQuasiRh.q0a (1/2) + 1/10000 ≤ 4/5 by norm_num [GoldbachQuasiRh.q0a]))
    (by positivity) (by positivity)
  rw [← Real.rpow_add hy', show (1:ℝ)/5+4/5 = 1 by norm_num,Real.rpow_one] at ha
  have hb : Y * L^(-(D+1)) ≤ Y * L^(-D)/8 := by
    rw [neg_add,Real.rpow_add hL,Real.rpow_neg_one,← mul_assoc,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hl
  have hd : C * U ^ (1/10000:ℝ) * T * Y ^ (GoldbachQuasiRh.q0a (1/2)+1/10000)
      ≤ Y * L ^ (-D) /8 := by
    rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, div_right_comm,le_div_iff₀ (by positivity),
      le_div_iff₀ (by norm_num)]
    exact le_trans (by apply le_of_eq; ring) ha
  linarith only [hb,hd]

set_option maxHeartbeats 800000 in
lemma twist (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ)) {ε A D : ℝ}
    (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, let L := Real.log (H:ℝ)
      ∀ (h Q Y Z : ℕ) [NeZero Q], 1 ≤ h → h ≤ H → (Q:ℝ) ≤ L^A →
      Real.exp (L/100) ≤ (Y:ℝ) → 8 ≤ Z → (Z:ℝ) ≤ Real.exp (L ^ (1-ε/8)) →
      ∀ (χ : DirichletCharacter ℂ Q) (t : ℝ), |t| ≤ (H:ℝ)^2 →
        ‖∑ d ∈ Icc 1 Y, χ (d : ZMod Q) *
          (if d.Coprime h then (1 : ℂ) else 0) * ((moebius d : ℤ) : ℂ) *
          GoldbachQuasiRh.q25 Z d * (d : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤
        Y * L ^ (-D) / 4 := by
  obtain ⟨C,hC,hq⟩ := ChowlaMajorArcRM.cm_qdp (Θ := 1/2) (eps := 1/10000)
    le_rfl (by norm_num) hGRH (by norm_num)
  obtain ⟨L₁,_,h₁⟩ := exp_rpow_beats_poly (C := 8*C) (α := D)
    (c := 1/2000) (β := 1) (by positivity) (by norm_num) zero_lt_one
  obtain ⟨L₂,_,h₂⟩ := exp_rpow_beats_poly (C := 1) (α := A)
    (c := 1) (β := 1) (by norm_num) zero_lt_one zero_lt_one
  filter_upwards [log_up.eventually_ge_atTop 2000,log_up.eventually_ge_atTop L₁,
    log_up.eventually_ge_atTop L₂,thin_smooth (A:=D+1) he,eventually_ge_atTop 2]
    with H hL hL₁ hL₂ hs hH L h Q Y Z inst hh hhH hQ hY hZ hz χ t hτ
  change 2000 ≤ L at hL
  have hpos : 0 < L := by linarith
  haveI : NeZero h := ⟨by omega⟩
  let T : ℕ := ⌈Real.exp (L/2000)⌉₊
  have ht : Real.exp (L/2000) ≤ T := Nat.le_ceil _
  have ht' : 1 ≤ T := by
    exact_mod_cast (Real.one_le_exp (by positivity : (0:ℝ) ≤ L/2000)).trans ht
  have ht₁ : (T:ℝ) ≤ Real.exp (L/1000) := by
    refine (Nat.ceil_lt_add_one (Real.exp_nonneg (L/2000))).le.trans ?_
    rw [show L/1000 = L/2000 + L/2000 by ring, Real.exp_add]
    have : 2 ≤ Real.exp (L/2000) := by
      linarith only [hL, Real.add_one_le_exp (L/2000)]
    nlinarith
  have htY : T ≤ Y := Nat.cast_le.mp
    (ht₁.trans ((Real.exp_le_exp.mpr (by linarith only [hpos] : L/1000 ≤ L/100)).trans hY))
  have hc := h₁ L hL₁
  have hd := h₂ L hL₂
  rw [Real.rpow_one,one_div_mul_eq_div] at hc
  rw [Real.rpow_one, one_mul, one_mul] at hd
  have hu : (Q:ℝ) * h * (2+|t|) ≤ Real.exp (5*L) := by
    have hp : (2:ℝ) ≤ H := by exact_mod_cast hH
    have Hexp : Real.exp L = H := Real.exp_log (by linarith)
    rw [Hexp] at hd
    have ht2 : 2+|t| ≤ (H:ℝ)^3 := by
      nlinarith only [hτ, hp, show (4:ℝ) ≤ (H:ℝ)^2 by nlinarith, mul_le_mul_of_nonneg_right hp
        (sq_nonneg (H:ℝ))]
    rw [mul_comm (5:ℝ),Real.exp_mul,Hexp,show (5:ℝ) = ↑(5:ℕ) by norm_num,Real.rpow_natCast]
    apply (mul_le_mul (mul_le_mul (hQ.trans hd) (Nat.cast_le.mpr hhH)
      (by positivity) (by positivity)) ht2 (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  have ht0 : Real.exp (L^(1-ε/16)/4000) ≤ (T:ℝ) := by
    have hw := Real.rpow_le_self_of_one_le (show 1 ≤ L by linarith)
      (show 1-ε/16 ≤ 1 by linarith)
    exact (Real.exp_le_exp.mpr (by linarith : L^(1-ε/16)/4000 ≤ L/2000)).trans ht
  refine (hq Q h Y Z T (ht'.trans htY) ht' htY χ t _ (hs Z T Y hZ hz ht0)).trans ?_
  exact power_saving (by linarith) (zero_le_one.trans hC) hY (by positivity) (by positivity)
    ht₁ hu hc

end Ogp
end

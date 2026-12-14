import Conjectures.Goldbach.Anon01Shift.Characters
import Conjectures.Goldbach.Ogp03IntervalOne.Support

/- SPDX-License-Identifier: Apache-2.0
Adapted from Ogp03IntervalOne.Twist and Support by Goldbach-Proofs contributors.
We absorb the extra factor H in the modulus into the conductor estimate. -/

open Finset Filter Topology ChowlaPoolTypeI ArithmeticFunction ASingle.TI Ogp
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
open private Ogp.power_saving from Conjectures.Goldbach.Ogp03IntervalOne.Twist
open private Ogp.dyad from Conjectures.Goldbach.Ogp03IntervalOne.Support
namespace DeltaShift

set_option maxHeartbeats 800000 in
theorem char_twist (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ)) {ε A D : ℝ}
    (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, let L := Real.log (H:ℝ)
      ∀ (h Q Y Z : ℕ) [NeZero Q], 1 ≤ h → h ≤ H → (Q:ℝ) ≤ L^A * H →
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
  obtain ⟨L₂,_,h₂⟩ := exp_rpow_beats_poly (C := 2) (α := A)
    (c := 1) (β := 1) (by norm_num) zero_lt_one zero_lt_one
  filter_upwards [log_up.eventually_ge_atTop 2000,log_up.eventually_ge_atTop L₁,
    log_up.eventually_ge_atTop L₂,thin_smooth (A:=D+1) he,eventually_ge_atTop 2]
    with H hL hL₁ hL₂ hs hH L h Q Y Z inst hh hhH hQ hY hZ hz χ t hτ
  change 2000 ≤ L at hL
  have hpos : 0 < L := by linarith
  have : NeZero h := ⟨by omega⟩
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
  rw [Real.rpow_one, one_mul] at hd
  have hu : (Q:ℝ) * h * (2+|t|) ≤ Real.exp (5*L) := by
    have hp : (2:ℝ) ≤ H := by exact_mod_cast hH
    have Hexp : Real.exp L = H := Real.exp_log (by linarith)
    rw [Hexp] at hd
    exact conductor hH Hexp hd hQ hhH hτ
  have ht0 : Real.exp (L^(1-ε/16)/4000) ≤ (T:ℝ) := by
    have hw := Real.rpow_le_self_of_one_le (show 1 ≤ L by linarith)
      (show 1-ε/16 ≤ 1 by linarith)
    exact (Real.exp_le_exp.mpr (by linarith : L^(1-ε/16)/4000 ≤ L/2000)).trans ht
  refine (hq Q h Y Z T (ht'.trans htY) ht' htY χ t _ (hs Z T Y hZ hz ht0)).trans ?_
  exact Ogp.power_saving (by linarith) (zero_le_one.trans hC) hY (by positivity) (by positivity)
    ht₁ hu hc

theorem char_supp (hGRH : GoldbachQuasiRh.q7f (1/2:ℝ)) {ε A0 D : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H:ℝ)
      ∀ (h Q M Z : ℕ) [NeZero Q], 1 ≤ h → h ≤ H → (Q:ℝ) ≤ L^A0 * H →
        Real.exp (L/100) ≤ (M:ℝ) → 8 ≤ Z → (Z:ℝ) ≤ Real.exp (L ^ (1 - ε/8)) →
        ∀ (χ : DirichletCharacter ℂ Q) (t : ℝ), |t| ≤ (H:ℝ)^2 →
          ‖GoldbachQuasiRh.q2w M h Z 0 Q χ t‖ ≤ L^(-D) := by
  filter_upwards [char_twist (A:=A0) (D:=D) hGRH hε,log_up.eventually_ge_atTop 1]
    with H ht hL L h Q M Z inst hh hh' hQ hM hZ hz χ τ hτ
  have hp := (Real.exp_pos _).trans_le hM
  have hl : 0 ≤ L := zero_le_one.trans hL
  have hm : Real.exp (L/100) ≤ ((2*M:ℕ):ℝ) := hM.trans (Nat.cast_le.mpr (by omega))
  unfold GoldbachQuasiRh.q2w
  simp only [add_zero]
  exact Ogp.dyad M hp _ _ (by positivity) (ht h Q M Z hh hh' hQ hM hZ hz χ τ hτ)
    (ht h Q (2*M) Z hh hh' hQ hm hZ hz χ τ hτ)

end DeltaShift
end

noncomputable section
open Finset Filter
open scoped Classical ComplexConjugate
open ArithmeticFunction
namespace DeltaShift

theorem long_supp (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ))
    {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) (B D : ℝ) :
    ∀ᶠ H : ℕ in atTop, let L := Real.log (H:ℝ)
      ∀ {h Q M : ℕ} [NeZero Q], 1 ≤ h → h ∣ H → Real.exp (L / 2) ≤ (h : ℝ) →
        (h : ℝ) ^ (1 / 50 : ℝ) ≤ (M : ℝ) → (Q:ℝ) ≤ L^B * h →
        ∀ {t : ℝ}, |t| ≤ L^(B+4) → ∀ χ : DirichletCharacter ℂ Q,
          ‖GoldbachQuasiRh.q2w M h (Ogp.bigZ ε H) 0 Q χ t‖ ≤ L^(-D) := by
  have ht := GoldbachSubexpMajor.eventually_C_pow_le_rpow 1 (B+4) 1 zero_lt_one
  have hE : ∀ᶠ H : ℕ in atTop, 8 ≤ Ogp.bigZ ε H := by
    filter_upwards [Ogp.big_lower he he1] with H hh
    exact hh.1.trans hh.2.1
  filter_upwards [char_supp (A0 := B) (D := D) hGRH he, Ogp.log_up.eventually ht, hE,
    eventually_ge_atTop 1] with H hb hpow hz hH L h Q M inst hh hd hlo hM hQ t hτ χ
  have hhH := Nat.le_of_dvd hH hd
  have hM' : Real.exp (L/100) ≤ (M:ℝ) := by
    rw [show L/100 = L/2 * (1/50) by ring, Real.exp_mul]
    exact (Real.rpow_le_rpow (Real.exp_nonneg _) hlo (by norm_num)).trans hM
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hQ' : (Q:ℝ) ≤ L^B * H := hQ.trans (by gcongr)
  have hT : |t| ≤ (H:ℝ)^2 := by
    change 1*L^(B+4) ≤ Real.exp (1*L) at hpow
    rw [one_mul,one_mul, show Real.exp L = H by exact Real.exp_log (by positivity)] at hpow
    exact (hτ.trans hpow).trans (le_self_pow₀ (by exact_mod_cast hH) (by decide))
  exact hb h Q M (Ogp.bigZ ε H) hh hhH hQ' hM' hz
    (Nat.floor_le (Real.exp_nonneg _)) χ t hT

end DeltaShift
end

import Mathlib
import Conjectures.Goldbach.Ogp03AmplitudeWindow.Pack
import Conjectures.Goldbach.Ogp03AmplitudeWindow.Scale

open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Ogp.Amp


open ChowlaPoolTypeI

lemma cap_growth (K : ℝ) :
    ∀ᶠ X : ℝ in atTop, 8 * (Real.log X)^K ≤ X := by
  obtain ⟨a,_,ha⟩ := exp_rpow_beats_poly (C:=8) (α:=K) (β:=1) (c:=1)
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop a,eventually_ge_atTop 1] with X h hx
  simpa only [one_mul,Real.rpow_one,Real.exp_log (zero_lt_one.trans_le hx)] using ha _ h

lemma auxiliary {z : Params} {C A K : ℝ} (hb : Big z C)
    (he : 0 < z.κ) (he1 : z.κ < 1) (hc : 2 ≤ z.c)
    (hgap : 1 ≤ (1/2-z.κ/4-z.θ)*z.U) (hcap : 8*z.L^K ≤ z.X)
    (hA : 1 ≤ A) (hAK : K ≤ A)
    {a T h q : ℕ} (ht : ((a+T:ℕ):ℝ) ≤ 3*z.X) (hh : 1 ≤ h) (hh' : (h:ℝ) ≤ z.L^K)
    (hq : 1 ≤ q) (hq' : (q:ℝ) ≤ z.L^K) :
    ∃ H : ℕ, z.X ≤ H ∧ (H:ℝ) ≤ 8*z.X*z.L^K ∧ a+T+h ≤ H ∧ h ∣ H ∧ Pack z H q h A := by
  have hx : 0 < z.X := by linarith [hb.x]
  have hx' : 1 ≤ ⌊z.X⌋₊ := Nat.le_floor (by rw [Nat.cast_one];linarith [hb.x])
  obtain ⟨u,hu,hl,hu'⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊z.X⌋₊ (by omega)
  have hlu := (Nat.floor_lt hx.le).mp hl
  have htu : (u:ℝ) ≤ 2*z.X := by
    have hn : (u:ℝ) ≤ 2*(⌊z.X⌋₊:ℝ) := by exact_mod_cast hu'
    exact hn.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) (by norm_num))
  let H := 4*u*h
  have hlo : 4*u ≤ H := Nat.le_mul_of_pos_right _ hh
  have hxu : z.X ≤ H := hlu.le.trans (Nat.cast_le.mpr (by omega))
  have hhi : (H:ℝ) ≤ 8*z.X*z.L^K := by
    unfold H
    push_cast
    exact mul_le_mul (by linarith) hh' (by positivity) (by positivity)
  have hlH : z.L ≤ Real.log H := Real.log_le_log hx hxu
  have hL : Real.log H ≤ 2*z.L := by
    have hxu' : (H:ℝ) ≤ z.X^2 := by
      nlinarith only [hhi,mul_le_mul_of_nonneg_left hcap hx.le]
    have hr := Real.log_le_log (hx.trans_le hxu) hxu'
    rw [Real.log_pow] at hr
    simpa only [Nat.cast_ofNat,Params.L] using hr
  have hend : a+T+h ≤ H := by
    have h1 : a+T ≤ 3*u := by
      exact_mod_cast ht.trans (mul_le_mul_of_nonneg_left hlu.le (by norm_num : (0:ℝ) ≤ 3))
    have hu0 := hu.pos
    unfold H
    nlinarith only [h1,Nat.mul_le_mul_left h hu0,Nat.mul_le_mul_left u hh]
  refine ⟨H,hxu,hhi,hend,dvd_mul_left h _,⟨⟨by linarith [hb.l],hc,he,he1,hlH,hL,hgap⟩,?_⟩⟩
  intro p hp
  obtain ⟨hpr,hz,hy⟩ := (in_sift hb.lp).mp hp
  have h4 : 4 < p := by exact_mod_cast (hb.low hA).trans_lt hz
  have hpk := (Real.rpow_le_rpow_of_exponent_le (by linarith [hb.l] : 1 ≤ z.L) hAK).trans_lt hz
  have hlp : h < p := by exact_mod_cast hh'.trans_lt hpk
  have hqp : q < p := by exact_mod_cast hq'.trans_lt hpk
  have hpu : p < u := by exact_mod_cast (hy.trans hb.mid.2).trans_lt hlu
  have hnd : ¬ p ∣ h := fun hd => hlp.not_ge (Nat.le_of_dvd hh hd)
  refine ⟨hpr,(hpr.coprime_iff_not_dvd.mpr
    (fun hd => hqp.not_ge (Nat.le_of_dvd hq hd))).symm,hnd,?_⟩
  intro hd
  rcases hpr.dvd_mul.mp hd with h1|h1
  · rcases hpr.dvd_mul.mp h1 with h2|h2
    · exact h4.not_ge (Nat.le_of_dvd (by decide) h2)
    exact hpu.ne ((Nat.prime_dvd_prime_iff_eq hpr hu).mp h2)
  exact hnd h1
end Ogp.Amp

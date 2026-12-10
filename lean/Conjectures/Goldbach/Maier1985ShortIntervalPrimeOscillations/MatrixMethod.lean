import Mathlib
import Lib.Speed
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.Maier1985ShortIntervalPrimeOscillations.Buchstab
import Conjectures.Goldbach.Maier1985ShortIntervalPrimeOscillations.PrimeBounds
import Conjectures.Goldbach.Maier1985ShortIntervalPrimeOscillations.RoughAsymptotic
import Conjectures.Goldbach.Maier1985ShortIntervalPrimeOscillations.PrimorialAP

noncomputable section

namespace Conjectures.Goldbach.Maier1985.MatrixMethod

open Real Set Filter Topology Finset Classical
open Conjectures.Goldbach.Maier1985.Buchstab
open Conjectures.Goldbach.Maier1985.PrimeBounds
open Conjectures.Goldbach.Maier1985.RoughAsymptotic
open Conjectures.Goldbach.Maier1985.PrimorialAP

/-! ### Elementary Pigeonhole and Matrix Swap Lemmas -/

private lemma pigeonhole_ge {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) (B : ℝ)
    (hsum : (S.card : ℝ) * B ≤ ∑ r ∈ S, f r) :
    ∃ r ∈ S, B ≤ f r := by
  by_contra h
  push Not at h
  have hlt : ∑ r ∈ S, f r < ∑ _r ∈ S, B := Finset.sum_lt_sum_of_nonempty hS h
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  linarith

private lemma pigeonhole_le {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) (B : ℝ)
    (hsum : ∑ r ∈ S, f r ≤ (S.card : ℝ) * B) :
    ∃ r ∈ S, f r ≤ B := by
  by_contra h
  push Not at h
  have hlt : ∑ _r ∈ S, B < ∑ r ∈ S, f r := Finset.sum_lt_sum_of_nonempty hS h
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  linarith

private lemma matrix_sum_swap {z : ℝ} (hz : 0 ≤ z) (R H M : ℕ) :
    (∑ r ∈ Finset.Icc (R + 1) (R + H),
      (((Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => (r * primorial z + a).Prime)).card : ℝ)) =
    ∑ a ∈ (Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => a.Coprime (primorial z)),
      (colPrimes (primorial z) R H a : ℝ) := by
  have hnat : (∑ r ∈ Finset.Icc (R + 1) (R + H),
      ((Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => (r * primorial z + a).Prime)).card) =
      ∑ a ∈ (Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => a.Coprime (primorial z)),
        colPrimes (primorial z) R H a := by
    have h1 : (∑ r ∈ Finset.Icc (R + 1) (R + H),
        ((Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => (r * primorial z + a).Prime)).card) =
        ∑ r ∈ Finset.Icc (R + 1) (R + H), ∑ a ∈ Finset.Icc (1 : ℕ) M,
          if (r * primorial z + a).Prime then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [h1, Finset.sum_comm]
    have h2 : (∑ a ∈ Finset.Icc (1 : ℕ) M, ∑ r ∈ Finset.Icc (R + 1) (R + H),
        if (r * primorial z + a).Prime then 1 else 0) =
        ∑ a ∈ Finset.Icc (1 : ℕ) M, colPrimes (primorial z) R H a := by
      apply Finset.sum_congr rfl
      intro a _
      unfold colPrimes
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [h2]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha hnot
    simp only [Finset.mem_filter] at hnot
    have hncop : ¬ a.Coprime (primorial z) := fun hc => hnot ⟨ha, hc⟩
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    unfold colPrimes
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr
    exact not_prime_of_not_coprime_primorial hz (by have := (Finset.mem_Icc.mp hr).1; omega) ha1 hncop
  exact_mod_cast hnat

/-! ### Uniform Column Prime Count Asymptotic under GRH -/

private lemma tendsto_rpow_mul_exp_neg_rpow {α p : ℝ} (hα : 1 < α) (_hp : 0 < p) :
    Tendsto (fun z : ℝ => z ^ p * Real.exp (-(z ^ α / 4))) atTop (𝓝 0) := by
  let N : ℕ := Nat.ceil (p / α) + 1
  have hN : p ≤ (N : ℝ) * α := by
    have h1 : p / α ≤ (Nat.ceil (p / α) : ℝ) := Nat.le_ceil (p / α)
    have h2 : (Nat.ceil (p / α) : ℝ) ≤ (N : ℝ) := by push_cast [N]; linarith
    have hα0 : 0 < α := by linarith
    have := mul_le_mul_of_nonneg_right (le_trans h1 h2) hα0.le
    rwa [div_mul_cancel₀ _ hα0.ne'] at this
  have hcore : Tendsto (fun t : ℝ => t ^ N * Real.exp (-t)) atTop (𝓝 0) :=
    tendsto_pow_mul_exp_neg_atTop_nhds_zero N
  have hscale : Tendsto (fun z : ℝ => z ^ α / 4) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < α)).atTop_div_const (by norm_num)
  have hcomp : Tendsto (fun z : ℝ => (z ^ α / 4) ^ N * Real.exp (-(z ^ α / 4))) atTop (𝓝 0) :=
    hcore.comp hscale
  have hmul : Tendsto (fun z : ℝ => (4 : ℝ) ^ N * ((z ^ α / 4) ^ N * Real.exp (-(z ^ α / 4))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hcomp.const_mul ((4 : ℝ) ^ N)
  refine squeeze_zero_norm' ?_ hmul
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  have hz0 : 0 < z := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hz0.le p) (Real.exp_pos _).le)]
  have hpow : z ^ p ≤ (z ^ α) ^ N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le, mul_comm α (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hz hN
  have h4 : (4 : ℝ) ^ N * (z ^ α / 4) ^ N = (z ^ α) ^ N := by
    rw [← mul_pow]; congr 1; ring
  calc z ^ p * Real.exp (-(z ^ α / 4))
      ≤ (z ^ α) ^ N * Real.exp (-(z ^ α / 4)) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (4 : ℝ) ^ N * ((z ^ α / 4) ^ N * Real.exp (-(z ^ α / 4))) := by
        rw [← mul_assoc, h4]

private lemma primorial_le_exp_two_mul {z : ℝ} (hz : 2 ≤ z) :
    (primorial z : ℝ) ≤ Real.exp (2 * z) := by
  have hP0 : (0 : ℝ) < (primorial z : ℝ) := by exact_mod_cast primorial_pos z
  rw [← Real.exp_log hP0, log_primorial_eq_theta z]
  apply Real.exp_le_exp.mpr
  have hlog4 := log_four_le_two
  have h1 := Chebyshev.theta_le_log4_mul_x (by linarith : 0 ≤ z)
  nlinarith

private lemma eventually_primorial_gt_rpow
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (u : ℝ) :
    ∀ᶠ z : ℝ in atTop, 4 * z ^ u < (primorial z : ℝ) := by
  obtain ⟨Cθ, hCθ, hθ⟩ := theta_asymp_of_RH hRH
  have hLim1 : Tendsto (fun z : ℝ => Cθ * (Real.log z) ^ 2 / Real.sqrt z) atTop (𝓝 0) := by
    have hlog := Real.tendsto_pow_log_div_mul_add_atTop (a := 1) (b := 0) 2
    -- Use elementary bound: (log z)^2 / sqrt z = (log z)^2 / z^(1/2) <= 216 / log z -> 0
    have h0 : Tendsto (fun z : ℝ => 216 * Cθ / Real.log z) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
        (tendsto_const_nhds (x := 216 * Cθ)).mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with z hz
    have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
    have hsqz : 0 < Real.sqrt z := Real.sqrt_pos.mpr (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h3 := log_cube_le_sqrt (by linarith : 1 ≤ z)
    rw [div_le_div_iff₀ hsqz hlogz]
    have hrew : Cθ * (Real.log z) ^ 2 * Real.log z = Cθ * (Real.log z) ^ 3 := by ring
    rw [hrew]
    have := mul_le_mul_of_nonneg_left h3 hCθ.le
    linarith
  have hLim2 : Tendsto (fun z : ℝ => (Real.log 4 + |u| * Real.log z) / z) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ => Real.log 4 / z) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := Real.log 4)).mul tendsto_inv_atTop_zero
    have h2 : Tendsto (fun z : ℝ => |u| * (Real.log z / z)) atTop (𝓝 0) := by
      have hlogz : Tendsto (fun z : ℝ => Real.log z / z) atTop (𝓝 0) := by
        have h0 : Tendsto (fun z : ℝ => 2 / Real.sqrt z) atTop (𝓝 0) := by
          have hsq : Tendsto Real.sqrt atTop atTop :=
            (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun x => (Real.sqrt_eq_rpow x).symm
          simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
            (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hsq)
        refine squeeze_zero_norm' ?_ h0
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
        have hz0 : 0 < z := by linarith
        have hsq : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt hz0.le
        have hsq0 : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_nonneg hz) hz0.le),
          div_le_div_iff₀ hz0 hsq0]
        have h1 := log_le_two_sqrt hz0
        nlinarith [hsq]
      simpa only [mul_zero] using hlogz.const_mul |u|
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr fun z => ?_
    ring
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    hLim1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hLim2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with z hz h1 h2
  have hz0 : 0 < z := by linarith
  have hP0 : (0 : ℝ) < (primorial z : ℝ) := by exact_mod_cast primorial_pos z
  have hth_abs := hθ z hz
  have hth_lo : z / 2 ≤ Chebyshev.theta z := by
    have hsq : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt hz0.le
    have hmul : Cθ * Real.sqrt z * (Real.log z) ^ 2 ≤ z / 2 := by
      have hsq_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
      have h1' := (div_lt_iff₀ hsq_pos).mp h1
      have h2' := mul_le_mul_of_nonneg_left h1'.le hsq_pos.le
      have hL : Real.sqrt z * (Cθ * (Real.log z) ^ 2) = Cθ * Real.sqrt z * (Real.log z) ^ 2 := by ring
      have hR : Real.sqrt z * (1 / 2 * Real.sqrt z) = z / 2 := by
        calc Real.sqrt z * (1 / 2 * Real.sqrt z) = 1 / 2 * (Real.sqrt z * Real.sqrt z) := by ring
          _ = z / 2 := by rw [hsq]; ring
      linarith
    linarith [(abs_le.mp hth_abs).1]
  have hlog_lhs : Real.log (4 * z ^ u) < Chebyshev.theta z := by
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hz0 u).ne', Real.log_rpow hz0]
    have h2' := (div_lt_iff₀ hz0).mp h2
    have hu_le : u * Real.log z ≤ |u| * Real.log z :=
      mul_le_mul_of_nonneg_right (le_abs_self u) (Real.log_nonneg (by linarith))
    linarith
  rw [← log_primorial_eq_theta z] at hlog_lhs
  exact (Real.log_lt_log_iff (by positivity) hP0).mp hlog_lhs

set_option maxHeartbeats 800000 in
private lemma colPrimes_asymp_uniform
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {α η : ℝ} (hα : 1 < α) (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∀ᶠ z : ℝ in atTop,
      let q := primorial z
      let X := Real.exp (z ^ α)
      let R := ⌊X / (q : ℝ)⌋₊
      let H := ⌊(R : ℝ) / z⌋₊
      1 ≤ R ∧ 1 ≤ H ∧ 2 ≤ (R + 1) * q ∧
      X ≤ (((R + 1) * q : ℕ) : ℝ) ∧ (((R + H + 1) * q : ℕ) : ℝ) ≤ 2 * X ∧
      Real.log (((R + H + 1) * q : ℕ) : ℝ) ≤ Real.log (((R + 1) * q : ℕ) : ℝ) + 1 / z ∧
      ∀ a : ℕ, 1 ≤ a → a < q → a.Coprime q →
        (1 - η) * ((H : ℝ) * (q : ℝ) / ((Nat.totient q : ℝ) * Real.log (((R + 1) * q : ℕ) : ℝ))) ≤
          (colPrimes q R H a : ℝ) ∧
        (colPrimes q R H a : ℝ) ≤
          (1 + η) * ((H : ℝ) * (q : ℝ) / ((Nat.totient q : ℝ) * Real.log (((R + 1) * q : ℕ) : ℝ))) := by
  obtain ⟨Cap, hCap, hAP⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  have hLim_exp : Tendsto (fun z : ℝ => z ^ (2 * α + 1) * Real.exp (-(z ^ α / 4))) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_rpow hα (by linarith)
  have hLim_alpha : Tendsto (fun z : ℝ => z ^ (α - 1)) atTop atTop :=
    tendsto_rpow_atTop (by linarith : 0 < α - 1)
  filter_upwards [eventually_ge_atTop (max 10 (6 / η)),
    hLim_alpha.eventually (eventually_ge_atTop (16 : ℝ)),
    hLim_exp.eventually (gt_mem_nhds (show 0 < η / (400 * (Cap + 2)) by positivity))]
    with z hz hα16 herr_small
  have hz10 : 10 ≤ z := le_trans (le_max_left _ _) hz
  have hzη : 6 / η ≤ z := le_trans (le_max_right _ _) hz
  have hz0 : 0 < z := by linarith
  have hza_ge : 16 * z ≤ z ^ α := by
    have hmul : z ^ α = z * z ^ (α - 1) := by
      rw [← Real.rpow_one_add' hz0.le (by linarith : 1 + (α - 1) ≠ 0)]; congr 1; ring
    nlinarith
  dsimp only
  set q := primorial z
  set X := Real.exp (z ^ α)
  set R := ⌊X / (q : ℝ)⌋₊
  set H := ⌊(R : ℝ) / z⌋₊
  have hq_pos : 0 < q := primorial_pos z
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hq_le : (q : ℝ) ≤ Real.exp (2 * z) := primorial_le_exp_two_mul (by linarith)
  have hX_pos : 0 < X := Real.exp_pos _
  -- X / q ≥ exp (14 * z) ≥ 100 * z
  have hXq_ge : Real.exp (14 * z) ≤ X / (q : ℝ) := by
    rw [le_div_iff₀ hqR]
    calc Real.exp (14 * z) * (q : ℝ)
        ≤ Real.exp (14 * z) * Real.exp (2 * z) := mul_le_mul_of_nonneg_left hq_le (Real.exp_pos _).le
      _ = Real.exp (16 * z) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (z ^ α) := Real.exp_le_exp.mpr hza_ge
  have hXq_big : 100 * z ≤ X / (q : ℝ) := by
    have h1 : 1 + 14 * z ≤ Real.exp (14 * z) := by linarith [Real.add_one_le_exp (14 * z)]
    have h2 : 100 * z ≤ Real.exp (14 * z) := by
      have hsq : Real.exp (14 * z) = Real.exp (7 * z) * Real.exp (7 * z) := by
        rw [← Real.exp_add]; congr 1; ring
      have h7 : 7 * z ≤ Real.exp (7 * z) := by linarith [Real.add_one_le_exp (7 * z)]
      have h7' : 70 ≤ Real.exp (7 * z) := by linarith
      nlinarith
    linarith
  have hR_ge : 1 ≤ R := Nat.le_floor (by push_cast; linarith)
  have hR_big : 50 * z ≤ (R : ℝ) := by
    have hlt := Nat.lt_floor_add_one (X / (q : ℝ))
    linarith
  have hR_half : X / (2 * (q : ℝ)) ≤ (R : ℝ) := by
    have hlt := Nat.lt_floor_add_one (X / (q : ℝ))
    have h1 : 2 ≤ X / (q : ℝ) := by linarith
    have h2 : X / (2 * (q : ℝ)) = X / (q : ℝ) / 2 := by ring
    linarith
  have hH_ge : 1 ≤ H := Nat.le_floor (by
    push_cast; rw [one_le_div hz0]; linarith)
  have hH_lo : X / (4 * z * (q : ℝ)) ≤ (H : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((R : ℝ) / z)
    have h1 : 50 ≤ (R : ℝ) / z := (le_div_iff₀ hz0).mpr hR_big
    have h2 : (R : ℝ) / (2 * z) ≤ (H : ℝ) := by
      have hrew : (R : ℝ) / (2 * z) = ((R : ℝ) / z) / 2 := by ring
      linarith
    have h3 : X / (4 * z * (q : ℝ)) ≤ (R : ℝ) / (2 * z) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hR_half (by positivity : 0 ≤ 2 * (q : ℝ))
      have hrew : X / (2 * (q : ℝ)) * (2 * (q : ℝ)) = X := by field_simp [hqR.ne']
      nlinarith
    linarith
  have hH_le : (H : ℝ) ≤ (R : ℝ) / z := Nat.floor_le (by positivity)
  have hX1_ge : X ≤ (((R + 1) * q : ℕ) : ℝ) := by
    push_cast
    have hlt := Nat.lt_floor_add_one (X / (q : ℝ))
    have hmul := mul_le_mul_of_nonneg_right hlt.le hqR.le
    have hrew : X / (q : ℝ) * (q : ℝ) = X := by field_simp [hqR.ne']
    linarith
  have hX1_ge2 : 2 ≤ (R + 1) * q := by
    have : (2 : ℝ) ≤ (((R + 1) * q : ℕ) : ℝ) := by
      have : 2 ≤ X := by linarith [Real.add_one_le_exp (z ^ α)]
      linarith
    exact_mod_cast this
  have hX2_le : (((R + H + 1) * q : ℕ) : ℝ) ≤ 2 * X := by
    push_cast
    have hRq : (R : ℝ) * (q : ℝ) ≤ X := by
      have hfl := Nat.floor_le (div_nonneg hX_pos.le hqR.le)
      have := mul_le_mul_of_nonneg_right hfl hqR.le
      rwa [div_mul_cancel₀ _ hqR.ne'] at this
    have hHq : (H : ℝ) * (q : ℝ) ≤ X / z := by
      have := mul_le_mul_of_nonneg_right hH_le hqR.le
      have hrew : (R : ℝ) / z * (q : ℝ) = ((R : ℝ) * (q : ℝ)) / z := by ring
      have hle := div_le_div_of_nonneg_right hRq hz0.le
      linarith
    have hq_small : (q : ℝ) ≤ X / 10 := by
      have h1 := mul_le_mul_of_nonneg_right hXq_big hqR.le
      have h2 : X / (q : ℝ) * (q : ℝ) = X := by field_simp [hqR.ne']
      nlinarith
    have hXz : X / z ≤ X / 2 := div_le_div_of_nonneg_left hX_pos.le (by norm_num) (by linarith)
    nlinarith
  have hL1_ge : z ^ α ≤ Real.log (((R + 1) * q : ℕ) : ℝ) := by
    have h := Real.log_le_log hX_pos hX1_ge
    rwa [Real.log_exp] at h
  have hL1_pos : 0 < Real.log (((R + 1) * q : ℕ) : ℝ) := by linarith
  have hL2_le_add : Real.log (((R + H + 1) * q : ℕ) : ℝ) ≤ Real.log (((R + 1) * q : ℕ) : ℝ) + 1 / z := by
    have hX1_pos : (0 : ℝ) < (((R + 1) * q : ℕ) : ℝ) := lt_of_lt_of_le hX_pos hX1_ge
    have hX2_pos : (0 : ℝ) < (((R + H + 1) * q : ℕ) : ℝ) := by
      have : (R + 1) * q ≤ (R + H + 1) * q := Nat.mul_le_mul_right q (by omega)
      exact lt_of_lt_of_le hX1_pos (by exact_mod_cast this)
    have hratio : (((R + H + 1) * q : ℕ) : ℝ) / (((R + 1) * q : ℕ) : ℝ) ≤ 1 + 1 / z := by
      rw [div_le_iff₀ hX1_pos]
      push_cast
      have h1 : (H : ℝ) ≤ ((R : ℝ) + 1) / z := by
        have : (R : ℝ) / z ≤ ((R : ℝ) + 1) / z := div_le_div_of_nonneg_right (by linarith) hz0.le
        linarith
      have h2 : (H : ℝ) * (q : ℝ) ≤ (1 / z) * (((R : ℝ) + 1) * (q : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right h1 hqR.le
        have hrew : ((R : ℝ) + 1) / z * (q : ℝ) = (1 / z) * (((R : ℝ) + 1) * (q : ℝ)) := by ring
        linarith
      linarith
    have hlog_ratio : Real.log (((R + H + 1) * q : ℕ) : ℝ) - Real.log (((R + 1) * q : ℕ) : ℝ) ≤ 1 / z := by
      rw [← Real.log_div hX2_pos.ne' hX1_pos.ne']
      exact le_trans (Real.log_le_sub_one_of_pos (div_pos hX2_pos hX1_pos)) (by linarith)
    linarith
  have hL2_le : Real.log (((R + H + 1) * q : ℕ) : ℝ) ≤
      (1 + η / 3) * Real.log (((R + 1) * q : ℕ) : ℝ) := by
    have h1 : 1 / z ≤ η / 6 := by
      rw [div_le_div_iff₀ hz0 (by norm_num)]
      have := (div_le_iff₀ hη0).mp hzη
      linarith
    have h2 : 1 ≤ Real.log (((R + 1) * q : ℕ) : ℝ) := by linarith
    nlinarith
  refine ⟨hR_ge, hH_ge, hX1_ge2, hX1_ge, hX2_le, hL2_le_add, fun a ha1 haq hcop => ?_⟩
  -- Apply GrhProgressionError to X1 and X2
  set X1 := (R + 1) * q
  set X2 := (R + H + 1) * q
  have hX1_le_X2 : X1 ≤ X2 := Nat.mul_le_mul_right q (by omega)
  have hX2_ge2 : 2 ≤ X2 := le_trans hX1_ge2 hX1_le_X2
  have hAP1 := hAP q a X1 hq_pos hcop hX1_ge2
  have hAP2 := hAP q a X2 hq_pos hcop hX2_ge2
  set ψ1 := ∑ k ∈ (Finset.range (X1 + 1)).filter (fun k => k % q = a % q),
    ArithmeticFunction.vonMangoldt k
  set ψ2 := ∑ k ∈ (Finset.range (X2 + 1)).filter (fun k => k % q = a % q),
    ArithmeticFunction.vonMangoldt k
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hq_pos)
  have hXdiff : ((X2 : ℝ) - (X1 : ℝ)) / (Nat.totient q : ℝ) =
      (H : ℝ) * (q : ℝ) / (Nat.totient q : ℝ) := by
    dsimp only [X1, X2]; push_cast; ring
  have hPsiDiff : |(ψ2 - ψ1) - (H : ℝ) * (q : ℝ) / (Nat.totient q : ℝ)| ≤
      2 * Cap * Real.sqrt (X2 : ℝ) * (Real.log (2 * (q : ℝ) * (X2 : ℝ))) ^ 2 := by
    have hrew : (ψ2 - ψ1) - (H : ℝ) * (q : ℝ) / (Nat.totient q : ℝ) =
        (ψ2 - (X2 : ℝ) / (Nat.totient q : ℝ)) - (ψ1 - (X1 : ℝ) / (Nat.totient q : ℝ)) := by
      rw [← hXdiff]; ring
    rw [hrew]
    have htri := abs_sub (ψ2 - (X2 : ℝ) / (Nat.totient q : ℝ)) (ψ1 - (X1 : ℝ) / (Nat.totient q : ℝ))
    have hmono : Cap * Real.sqrt (X1 : ℝ) * (Real.log (2 * (q : ℝ) * (X1 : ℝ))) ^ 2 ≤
        Cap * Real.sqrt (X2 : ℝ) * (Real.log (2 * (q : ℝ) * (X2 : ℝ))) ^ 2 := by
      have hleR : (X1 : ℝ) ≤ (X2 : ℝ) := by exact_mod_cast hX1_le_X2
      have hsq : Real.sqrt (X1 : ℝ) ≤ Real.sqrt (X2 : ℝ) := Real.sqrt_le_sqrt hleR
      have hlog1 : 0 ≤ Real.log (2 * (q : ℝ) * (X1 : ℝ)) := by
        apply Real.log_nonneg
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
        have hx1 : (2 : ℝ) ≤ (X1 : ℝ) := by exact_mod_cast hX1_ge2
        nlinarith
      have hlog : Real.log (2 * (q : ℝ) * (X1 : ℝ)) ≤ Real.log (2 * (q : ℝ) * (X2 : ℝ)) :=
        Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hleR (by positivity))
      have hsqlog : (Real.log (2 * (q : ℝ) * (X1 : ℝ))) ^ 2 ≤ (Real.log (2 * (q : ℝ) * (X2 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ hlog1 hlog 2
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsq hCap.le) hsqlog (sq_nonneg _) (by positivity)
    linarith
  have hθb := theta_ap_diff_bounds (H := H) hq_pos ha1 haq hX1_ge2
  -- Bound the combined error term by (η / 2) * (H * q / φ(q))
  have hErrBound : 2 * Cap * Real.sqrt (X2 : ℝ) * (Real.log (2 * (q : ℝ) * (X2 : ℝ))) ^ 2 +
      (Real.log 4 * Real.sqrt (X2 : ℝ) + 2 * ((X2 : ℝ) ^ (1 / 3 : ℝ)) * Real.log (X2 : ℝ)) ≤
      (η / 2) * ((H : ℝ) * (q : ℝ) / (Nat.totient q : ℝ)) := by
    have hX2_ge1 : (1 : ℝ) ≤ (X2 : ℝ) := by exact_mod_cast (by omega : 1 ≤ X2)
    have hlog2qX2_ge1 : 1 ≤ Real.log (2 * (q : ℝ) * (X2 : ℝ)) := by
      have h4 : (4 : ℝ) ≤ 2 * (q : ℝ) * (X2 : ℝ) := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
        have hx2 : (2 : ℝ) ≤ (X2 : ℝ) := by exact_mod_cast hX2_ge2
        nlinarith
      have h1 : (1 : ℝ) ≤ Real.log 4 := by
        have h4eq : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [h4eq, Real.log_pow]; push_cast; linarith [log_two_gt_half]
      exact le_trans h1 (Real.log_le_log (by norm_num) h4)
    have hlog2qX2_le : Real.log (2 * (q : ℝ) * (X2 : ℝ)) ≤ 3 * z ^ α := by
      have h1 : 2 * (q : ℝ) * (X2 : ℝ) ≤ Real.exp (3 * z ^ α) := by
        have h4 : (4 : ℝ) ≤ X := by dsimp only [X]; linarith [Real.add_one_le_exp (z ^ α)]
        have hqX : (q : ℝ) ≤ X := le_trans hq_le (Real.exp_le_exp.mpr (by linarith))
        calc 2 * (q : ℝ) * (X2 : ℝ)
            ≤ 2 * X * (2 * X) := by
              have := mul_le_mul hqX hX2_le (by positivity) hX_pos.le
              linarith
          _ = 4 * X * X := by ring
          _ ≤ X * X * X :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hX_pos.le) hX_pos.le
          _ = Real.exp (3 * z ^ α) := by
              dsimp only [X]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_exp] at h2
    have hExtra : Real.log 4 * Real.sqrt (X2 : ℝ) + 2 * ((X2 : ℝ) ^ (1 / 3 : ℝ)) * Real.log (X2 : ℝ) ≤
        4 * Real.sqrt (X2 : ℝ) * (Real.log (2 * (q : ℝ) * (X2 : ℝ))) ^ 2 := by
      have hlog4 := log_four_le_two
      have h13 := rpow_one_third_le_sqrt hX2_ge1
      have hlogX2_le : Real.log (X2 : ℝ) ≤ Real.log (2 * (q : ℝ) * (X2 : ℝ)) := by
        apply Real.log_le_log (by positivity)
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
        have h2q : (1 : ℝ) ≤ 2 * (q : ℝ) := by linarith
        exact le_mul_of_one_le_left (by positivity) h2q
      have hlog_sq : 1 ≤ (Real.log (2 * (q : ℝ) * (X2 : ℝ))) ^ 2 := by
        exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hlog2qX2_ge1 2)
      have hlog_le_sq : Real.log (X2 : ℝ) ≤ (Real.log (2 * (q : ℝ) * (X2 : ℝ))) ^ 2 := by
        refine le_trans hlogX2_le ?_
        rw [sq]
        exact le_mul_of_one_le_right (by linarith) hlog2qX2_ge1
      have hA : Real.log 4 * Real.sqrt (X2 : ℝ) ≤
          2 * Real.sqrt (X2 : ℝ) * (Real.log (2 * (q : ℝ) * (X2 : ℝ))) ^ 2 := by
        calc Real.log 4 * Real.sqrt (X2 : ℝ)
            ≤ 2 * Real.sqrt (X2 : ℝ) := mul_le_mul_of_nonneg_right hlog4 (Real.sqrt_nonneg _)
          _ ≤ (2 * Real.sqrt (X2 : ℝ)) * (Real.log (2 * (q : ℝ) * (X2 : ℝ))) ^ 2 :=
              le_mul_of_one_le_right (by positivity) hlog_sq
      have hB : 2 * ((X2 : ℝ) ^ (1 / 3 : ℝ)) * Real.log (X2 : ℝ) ≤
          2 * Real.sqrt (X2 : ℝ) * (Real.log (2 * (q : ℝ) * (X2 : ℝ))) ^ 2 := by
        have hlogX2_nonneg : 0 ≤ Real.log (X2 : ℝ) := Real.log_nonneg hX2_ge1
        calc 2 * ((X2 : ℝ) ^ (1 / 3 : ℝ)) * Real.log (X2 : ℝ)
            ≤ 2 * Real.sqrt (X2 : ℝ) * Real.log (X2 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h13 (by norm_num)) hlogX2_nonneg
          _ ≤ 2 * Real.sqrt (X2 : ℝ) * (Real.log (2 * (q : ℝ) * (X2 : ℝ))) ^ 2 :=
              mul_le_mul_of_nonneg_left hlog_le_sq (by positivity)
      linarith
    have hLHS_le : 2 * Cap * Real.sqrt (X2 : ℝ) * (Real.log (2 * (q : ℝ) * (X2 : ℝ))) ^ 2 +
        (Real.log 4 * Real.sqrt (X2 : ℝ) + 2 * ((X2 : ℝ) ^ (1 / 3 : ℝ)) * Real.log (X2 : ℝ)) ≤
        18 * (Cap + 2) * Real.sqrt (2 * X) * z ^ (2 * α) := by
      have hsqX2 : Real.sqrt (X2 : ℝ) ≤ Real.sqrt (2 * X) := Real.sqrt_le_sqrt hX2_le
      have hlog_sq : (Real.log (2 * (q : ℝ) * (X2 : ℝ))) ^ 2 ≤ 9 * z ^ (2 * α) := by
        have h1 : (Real.log (2 * (q : ℝ) * (X2 : ℝ))) ^ 2 ≤ (3 * z ^ α) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hlog2qX2_le 2
        have h2 : (3 * z ^ α) ^ 2 = 9 * z ^ (2 * α) := by
          rw [mul_pow, show (3 : ℝ) ^ 2 = 9 by norm_num, ← Real.rpow_natCast (z ^ α), ← Real.rpow_mul hz0.le]
          congr 2; push_cast; ring
        linarith
      have hcomb : (2 * Cap + 4) * Real.sqrt (X2 : ℝ) * (Real.log (2 * (q : ℝ) * (X2 : ℝ))) ^ 2 ≤
          (2 * Cap + 4) * Real.sqrt (2 * X) * (9 * z ^ (2 * α)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsqX2 (by positivity)) hlog_sq (sq_nonneg _) (by positivity)
      linarith
    have hH_main : X / (4 * z * (q : ℝ)) ≤ (H : ℝ) * (q : ℝ) / (Nat.totient q : ℝ) := by
      have hphi_le : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
      have h1 : (1 : ℝ) ≤ (q : ℝ) / (Nat.totient q : ℝ) := (one_le_div hphi_pos).mpr hphi_le
      have h2 : (H : ℝ) ≤ (H : ℝ) * ((q : ℝ) / (Nat.totient q : ℝ)) :=
        le_mul_of_one_le_right (Nat.cast_nonneg H) h1
      have h3 : (H : ℝ) * ((q : ℝ) / (Nat.totient q : ℝ)) =
          (H : ℝ) * (q : ℝ) / (Nat.totient q : ℝ) := by ring
      linarith
    -- Show 18 * (Cap + 2) * √(2 X) * z^(2 α) ≤ (η / 2) * (X / (4 * z * q))
    have hKey : 18 * (Cap + 2) * Real.sqrt (2 * X) * z ^ (2 * α) ≤
        (η / 2) * (X / (4 * z * (q : ℝ))) := by
      rw [show (η / 2) * (X / (4 * z * (q : ℝ))) = (η * X) / (8 * z * (q : ℝ)) by ring,
        le_div_iff₀ (by positivity)]
      have hsq2 : Real.sqrt (2 * X) ≤ 2 * Real.sqrt X := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg X)
      have hsqX : Real.sqrt X = Real.exp (z ^ α / 2) := by
        dsimp only [X]
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
      have hprod_exp : Real.exp (z ^ α / 2) * Real.exp (2 * z) ≤
          Real.exp (z ^ α) * Real.exp (-(z ^ α / 4)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith
      have hpow_z : z ^ (2 * α) * z = z ^ (2 * α + 1) := by
        rw [Real.rpow_add hz0, Real.rpow_one]
      have hstep : 18 * (Cap + 2) * Real.sqrt (2 * X) * z ^ (2 * α) * (8 * z * (q : ℝ)) ≤
          288 * (Cap + 2) * (z ^ (2 * α + 1) * Real.exp (-(z ^ α / 4))) * X := by
        calc 18 * (Cap + 2) * Real.sqrt (2 * X) * z ^ (2 * α) * (8 * z * (q : ℝ))
            ≤ 18 * (Cap + 2) * (2 * Real.sqrt X) * z ^ (2 * α) * (8 * z * Real.exp (2 * z)) := by
              have h1 : 18 * (Cap + 2) * Real.sqrt (2 * X) * z ^ (2 * α) ≤
                  18 * (Cap + 2) * (2 * Real.sqrt X) * z ^ (2 * α) := by
                have := mul_le_mul_of_nonneg_left hsq2 (by positivity : 0 ≤ 18 * (Cap + 2))
                exact mul_le_mul_of_nonneg_right this (by positivity)
              have h2 : 8 * z * (q : ℝ) ≤ 8 * z * Real.exp (2 * z) :=
                mul_le_mul_of_nonneg_left hq_le (by positivity)
              exact mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = 288 * (Cap + 2) * (z ^ (2 * α) * z) * (Real.exp (z ^ α / 2) * Real.exp (2 * z)) := by
              rw [hsqX]; ring
          _ ≤ 288 * (Cap + 2) * z ^ (2 * α + 1) * (Real.exp (z ^ α) * Real.exp (-(z ^ α / 4))) := by
              rw [hpow_z]
              exact mul_le_mul_of_nonneg_left hprod_exp (by positivity)
          _ = 288 * (Cap + 2) * (z ^ (2 * α + 1) * Real.exp (-(z ^ α / 4))) * X := by
              dsimp only [X]; ring
      have hsmall' : 288 * (Cap + 2) * (z ^ (2 * α + 1) * Real.exp (-(z ^ α / 4))) ≤ η := by
        have hmul := mul_le_mul_of_nonneg_left herr_small.le (by positivity : 0 ≤ 400 * (Cap + 2))
        have hrew : 400 * (Cap + 2) * (η / (400 * (Cap + 2))) = η := by
          field_simp [(show 400 * (Cap + 2) ≠ 0 by positivity)]
        have hpos : 0 ≤ z ^ (2 * α + 1) * Real.exp (-(z ^ α / 4)) := by positivity
        have h288 : 288 * (Cap + 2) * (z ^ (2 * α + 1) * Real.exp (-(z ^ α / 4))) ≤
            400 * (Cap + 2) * (z ^ (2 * α + 1) * Real.exp (-(z ^ α / 4))) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos
        linarith
      exact le_trans hstep (mul_le_mul_of_nonneg_right hsmall' hX_pos.le)
    exact le_trans hLHS_le (le_trans hKey (mul_le_mul_of_nonneg_left hH_main (by linarith)))
  -- Deduce both lower and upper bounds on colPrimes
  have hMainPos : 0 ≤ (H : ℝ) * (q : ℝ) / (Nat.totient q : ℝ) := by positivity
  have hExtraNonneg : 0 ≤ Real.log 4 * Real.sqrt (X2 : ℝ) +
      2 * ((X2 : ℝ) ^ (1 / 3 : ℝ)) * Real.log (X2 : ℝ) := by
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hlogX2 : 0 ≤ Real.log (X2 : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X2))
    positivity
  constructor
  · have hlo1 : (1 - η / 2) * ((H : ℝ) * (q : ℝ) / (Nat.totient q : ℝ)) ≤
        (colPrimes q R H a : ℝ) * Real.log (X2 : ℝ) := by
      have h1 := (abs_le.mp hPsiDiff).1
      linarith [hθb.2]
    have hL2_pos : 0 < Real.log (X2 : ℝ) := by
      have : (2 : ℝ) ≤ (X2 : ℝ) := by exact_mod_cast hX2_ge2
      exact Real.log_pos (by linarith)
    rw [show (H : ℝ) * (q : ℝ) / ((Nat.totient q : ℝ) * Real.log (X1 : ℝ)) =
        ((H : ℝ) * (q : ℝ) / (Nat.totient q : ℝ)) / Real.log (X1 : ℝ) by ring]
    have hdiv : (1 - η / 2) * ((H : ℝ) * (q : ℝ) / (Nat.totient q : ℝ)) / Real.log (X2 : ℝ) ≤
        (colPrimes q R H a : ℝ) := (div_le_iff₀ hL2_pos).mpr hlo1
    have hratio : (1 - η) / Real.log (X1 : ℝ) ≤ (1 - η / 2) / Real.log (X2 : ℝ) := by
      rw [div_le_div_iff₀ hL1_pos hL2_pos]
      have h1 : (1 - η) * (1 + η / 3) ≤ 1 - η / 2 := by
        have hrew : (1 - η) * (1 + η / 3) = 1 - 2 * η / 3 - η ^ 2 / 3 := by ring
        linarith [sq_nonneg η, hη0]
      calc (1 - η) * Real.log (X2 : ℝ)
          ≤ (1 - η) * ((1 + η / 3) * Real.log (X1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hL2_le (by linarith)
        _ = ((1 - η) * (1 + η / 3)) * Real.log (X1 : ℝ) := by ring
        _ ≤ (1 - η / 2) * Real.log (X1 : ℝ) := mul_le_mul_of_nonneg_right h1 hL1_pos.le
    calc (1 - η) * (((H : ℝ) * (q : ℝ) / (Nat.totient q : ℝ)) / Real.log (X1 : ℝ))
        = ((H : ℝ) * (q : ℝ) / (Nat.totient q : ℝ)) * ((1 - η) / Real.log (X1 : ℝ)) := by ring
      _ ≤ ((H : ℝ) * (q : ℝ) / (Nat.totient q : ℝ)) * ((1 - η / 2) / Real.log (X2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio hMainPos
      _ = (1 - η / 2) * ((H : ℝ) * (q : ℝ) / (Nat.totient q : ℝ)) / Real.log (X2 : ℝ) := by ring
      _ ≤ (colPrimes q R H a : ℝ) := hdiv
  · have hhi1 : (colPrimes q R H a : ℝ) * Real.log (X1 : ℝ) ≤
        (1 + η) * ((H : ℝ) * (q : ℝ) / (Nat.totient q : ℝ)) := by
      have h1 := (abs_le.mp hPsiDiff).2
      have hhalf : (η / 2) * ((H : ℝ) * (q : ℝ) / (Nat.totient q : ℝ)) ≤
          η * ((H : ℝ) * (q : ℝ) / (Nat.totient q : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hMainPos
      have hrew : (1 + η) * ((H : ℝ) * (q : ℝ) / (Nat.totient q : ℝ)) =
          ((H : ℝ) * (q : ℝ) / (Nat.totient q : ℝ)) + η * ((H : ℝ) * (q : ℝ) / (Nat.totient q : ℝ)) := by ring
      linarith [hθb.1, hhalf, hrew]
    rw [show (1 + η) * ((H : ℝ) * (q : ℝ) / ((Nat.totient q : ℝ) * Real.log (X1 : ℝ))) =
        (1 + η) * ((H : ℝ) * (q : ℝ) / (Nat.totient q : ℝ)) / Real.log (X1 : ℝ) by ring]
    exact (le_div_iff₀ hL1_pos).mpr hhi1

/-! ### Maier Matrix Upper and Lower Oscillation Proofs -/

set_option maxHeartbeats 800000 in
private lemma maier_upper_of_GRH
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (hMertens2 :
      let M0 : ℝ := Real.eulerMascheroniConstant +
        ∑' p : Nat.Primes, (Real.log ((1 : ℝ) - (1 : ℝ) / ((p : ℕ) : ℝ)) + (1 : ℝ) / ((p : ℕ) : ℝ))
      ∀ x : ℝ, (10 : ℝ) ^ (15 : ℕ) < x →
        Real.log (Real.log x) + M0 - 2964e-9 / Real.log x ≤
          ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ∧
        ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
          Real.log (Real.log x) + M0 + 6836e-9 / Real.log x)
    {lam_exp u δ X₀ : ℝ} (hlam : 1 < lam_exp) (hu : lam_exp < u)
    (hδ0 : 0 < δ) (hgap : 1 + 2 * δ < Real.exp Real.eulerMascheroniConstant * buchstab u) :
    ∃ x : ℝ, X₀ ≤ x ∧
      (1 + δ) * ((Real.log x) ^ (lam_exp - 1)) ≤
        (((Finset.Icc (⌊x⌋₊ + 1) ⌊x + ((Real.log x) ^ lam_exp)⌋₊).filter
          (fun p : ℕ => p.Prime)).card : ℝ) := by
  have hu1 : 1 < u := lt_trans hlam hu
  set α : ℝ := u / lam_exp
  have hα : 1 < α := (one_lt_div (by linarith)).mpr hu
  have hexpγ_pos : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  have hbu_pos : 0 < buchstab u := by linarith [(buchstab_mem_Icc hu1.le).1]
  set Pval : ℝ := Real.exp Real.eulerMascheroniConstant * buchstab u
  have hPval_gt : 1 + 2 * δ < Pval := hgap
  -- Choose small η ∈ (0, 1/4) so that (1 - η)^5 * Pval ≥ 1 + δ
  have hLim5 : Tendsto (fun t : ℝ => (1 - t) ^ 5 * Pval) (𝓝 0) (𝓝 Pval) := by
    have h1 : Tendsto (fun t : ℝ => (1 - t) ^ 5) (𝓝 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ => (1 - t) ^ 5) := (continuous_const.sub continuous_id).pow 5
      simpa only [sub_zero, one_pow] using hc.tendsto 0
    simpa only [one_mul] using h1.mul_const Pval
  obtain ⟨η0, hη0_pos, hη0⟩ := Metric.tendsto_nhds_nhds.mp hLim5 (Pval - (1 + δ)) (by linarith)
  set η : ℝ := min (min (η0 / 2) (1 / 4)) (1 / (4 * lam_exp))
  have hη_pos : 0 < η := lt_min (lt_min (by linarith) (by norm_num)) (by positivity)
  have hη_lt_half : η < 1 / 2 := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)
  have hη_pow5 : 1 + δ ≤ (1 - η) ^ 5 * Pval := by
    have hdist : dist η 0 < η0 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      have : η ≤ η0 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    have h := hη0 hdist
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).1]
  -- Gather all eventually-atTop conditions on z
  have hCol := colPrimes_asymp_uniform hGRH hα hη_pos hη_lt_half
  have hPrimBig := eventually_primorial_gt_rpow hRH u
  obtain ⟨z_rough, hz_rough2, hRough⟩ := roughCount_ratio_close_of_RH hRH hu1
    (show 0 < η * buchstab u by positivity)
  have hMert := tendsto_mertens_third hMertens2
  have hInvMert : Tendsto (fun z : ℝ =>
      (Real.log z * ((Nat.totient (primorial z) : ℝ) / (primorial z : ℝ)))⁻¹)
      atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
    have h := hMert.inv₀ (Real.exp_pos _).ne'
    rwa [← Real.exp_neg, neg_neg] at h
  have hLogRatio : Tendsto (fun z : ℝ => (1 + Real.log 2 / z ^ α) ^ lam_exp) atTop (𝓝 1) := by
    have h0 : Tendsto (fun z : ℝ => Real.log 2 / z ^ α) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
        (tendsto_const_nhds (x := Real.log 2)).mul
          (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by linarith : 0 < α)))
    have h1 : Tendsto (fun z : ℝ => 1 + Real.log 2 / z ^ α) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add h0
    have hc : ContinuousAt (fun t : ℝ => t ^ lam_exp) 1 :=
      Real.continuousAt_rpow_const 1 lam_exp (Or.inl one_ne_zero)
    have hcomp := hc.tendsto.comp h1
    rw [Real.one_rpow] at hcomp
    exact hcomp
  have hEv1 : ∀ᶠ z : ℝ in atTop, X₀ ≤ Real.exp (z ^ α) :=
    (Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop (by linarith : 0 < α))).eventually (eventually_ge_atTop X₀)
  have hEv2 : ∀ᶠ z : ℝ in atTop, (1 / η) ≤ z ^ u :=
    (tendsto_rpow_atTop (by linarith : 0 < u)).eventually (eventually_ge_atTop (1 / η))
  have hEv3 : ∀ᶠ z : ℝ in atTop, (1 - η) * Real.exp Real.eulerMascheroniConstant ≤
      (Real.log z * ((Nat.totient (primorial z) : ℝ) / (primorial z : ℝ)))⁻¹ :=
    hInvMert.eventually (le_mem_nhds
      (show (1 - η) * Real.exp Real.eulerMascheroniConstant < Real.exp Real.eulerMascheroniConstant by nlinarith))
  have hEv4 : ∀ᶠ z : ℝ in atTop, (1 + Real.log 2 / z ^ α) ^ lam_exp ≤ 3 / 2 :=
    hLogRatio.eventually (ge_mem_nhds (by norm_num))
  have hEv5 : ∀ᶠ z : ℝ in atTop, (1 + 1 / z) ^ (lam_exp - 1) ≤ (1 - η)⁻¹ := by
    have h0 : Tendsto (fun z : ℝ => (1 : ℝ) + 1 / z) atTop (𝓝 1) := by
      simpa only [one_div, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
    have hc : ContinuousAt (fun t : ℝ => t ^ (lam_exp - 1)) 1 :=
      Real.continuousAt_rpow_const 1 (lam_exp - 1) (Or.inl one_ne_zero)
    have hlim : Tendsto (fun z : ℝ => (1 + 1 / z) ^ (lam_exp - 1)) atTop (𝓝 1) := by
      have hcomp := hc.tendsto.comp h0
      rw [Real.one_rpow] at hcomp
      exact hcomp
    have hgt : (1 : ℝ) < (1 - η)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
    exact hlim.eventually (ge_mem_nhds hgt)
  have hEvAll := hCol.and (hPrimBig.and (hEv1.and (hEv2.and (hEv3.and (hEv4.and (hEv5.and (eventually_ge_atTop (max z_rough 4))))))))
  obtain ⟨z, hColz, hPrimz, hX0z, hzu_big, hMertz, hLogRatz, hPowRatz, hz_big⟩ := hEvAll.exists
  have hz_rough : z_rough ≤ z := le_trans (le_max_left _ _) hz_big
  have hz4 : 4 ≤ z := le_trans (le_max_right _ _) hz_big
  have hz0 : 0 < z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  dsimp only at hColz
  set q := primorial z
  set X := Real.exp (z ^ α)
  set R := ⌊X / (q : ℝ)⌋₊
  set H := ⌊(R : ℝ) / z⌋₊
  obtain ⟨hR1, hH1, hX1_2, hX1_ge, hX2_le, hL2_le, hColAP⟩ := hColz
  set X1 : ℝ := (((R + 1) * q : ℕ) : ℝ)
  set X2 : ℝ := (((R + H + 1) * q : ℕ) : ℝ)
  have hq_pos_nat : 0 < q := primorial_pos z
  have hX1_pos : 0 < X1 := by dsimp only [X1]; exact_mod_cast Nat.mul_pos (by omega : 0 < R + 1) hq_pos_nat
  have hX1_le_X2 : X1 ≤ X2 := by
    dsimp only [X1, X2]; exact_mod_cast Nat.mul_le_mul_right q (by omega : R + 1 ≤ R + H + 1)
  have hL1_ge : z ^ α ≤ Real.log X1 := by
    have := Real.log_le_log (Real.exp_pos _) hX1_ge; rwa [Real.log_exp] at this
  have hL1_le : Real.log X1 ≤ z ^ α + Real.log 2 := by
    have hX1_le_2X : X1 ≤ 2 * X := le_trans hX1_le_X2 hX2_le
    have := Real.log_le_log hX1_pos hX1_le_2X
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
    linarith
  have hL1_pos : 0 < Real.log X1 := lt_of_lt_of_le (Real.rpow_pos_of_pos hz0 α) hL1_ge
  have hL2_nonneg : 0 ≤ Real.log X2 := le_trans hL1_pos.le (Real.log_le_log hX1_pos hX1_le_X2)
  have hzu_eq : (z ^ α) ^ lam_exp = z ^ u := by
    rw [← Real.rpow_mul hz0.le]
    congr 1; dsimp only [α]; field_simp [(by linarith : lam_exp ≠ 0)]
  set M : ℕ := ⌊(Real.log X1) ^ lam_exp⌋₊
  have hL1pow_ge : z ^ u ≤ (Real.log X1) ^ lam_exp := by
    rw [← hzu_eq]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hz0.le α) hL1_ge (by linarith)
  have hL1pow_le : (Real.log X1) ^ lam_exp ≤ (3 / 2 : ℝ) * z ^ u := by
    have h1 : Real.log X1 ≤ z ^ α * (1 + Real.log 2 / z ^ α) := by
      have hza0 : z ^ α ≠ 0 := (Real.rpow_pos_of_pos hz0 α).ne'
      have hrew : z ^ α * (1 + Real.log 2 / z ^ α) = z ^ α + Real.log 2 := by field_simp [hza0]
      linarith
    calc (Real.log X1) ^ lam_exp
        ≤ (z ^ α * (1 + Real.log 2 / z ^ α)) ^ lam_exp :=
          Real.rpow_le_rpow hL1_pos.le h1 (by linarith)
      _ = (z ^ α) ^ lam_exp * (1 + Real.log 2 / z ^ α) ^ lam_exp :=
          Real.mul_rpow (Real.rpow_nonneg hz0.le α) (by positivity)
      _ = z ^ u * (1 + Real.log 2 / z ^ α) ^ lam_exp := by rw [hzu_eq]
      _ ≤ z ^ u * (3 / 2) := mul_le_mul_of_nonneg_left hLogRatz (Real.rpow_nonneg hz0.le u)
      _ = (3 / 2) * z ^ u := by ring
  have hM_le_L1pow : (M : ℝ) ≤ (Real.log X1) ^ lam_exp := Nat.floor_le (by positivity)
  have hM_ge_L1pow : (1 - η) * (Real.log X1) ^ lam_exp ≤ (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((Real.log X1) ^ lam_exp)
    have h1 : 1 ≤ η * (Real.log X1) ^ lam_exp := by
      have h2 := mul_le_mul_of_nonneg_left (le_trans hzu_big hL1pow_ge) hη_pos.le
      rwa [mul_one_div_cancel hη_pos.ne'] at h2
    linarith
  have hM_lo : (1 / 2 : ℝ) * z ^ u ≤ (M : ℝ) := by
    have : (1 / 2 : ℝ) * z ^ u ≤ (1 - η) * (Real.log X1) ^ lam_exp := by
      have : (1 / 2 : ℝ) ≤ 1 - η := by linarith
      exact mul_le_mul this hL1pow_ge (Real.rpow_nonneg hz0.le u) (by linarith)
    linarith
  have hM_hi : (M : ℝ) ≤ 2 * z ^ u := by linarith
  have hM_lt_q : M < q := by
    have : (M : ℝ) < (q : ℝ) := by linarith [Real.rpow_pos_of_pos hz0 u]
    exact_mod_cast this
  -- Apply roughCount_ratio_close_of_RH
  have hRoughM := hRough z (M : ℝ) hz_rough hM_lo hM_hi
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_lo
  have hRough_lo : (1 - η) * buchstab u * ((M : ℝ) / Real.log z) ≤ (roughCount (M : ℝ) z : ℝ) := by
    have h1 := (abs_le.mp hRoughM).1
    have h2 : (1 - η) * buchstab u ≤ (roughCount (M : ℝ) z : ℝ) / ((M : ℝ) / Real.log z) := by linarith
    exact (le_div_iff₀ (div_pos hMpos hlogz)).mp h2
  -- Sum over the matrix and lower-bound total primes
  have hSwap := matrix_sum_swap (by linarith : 0 ≤ z) R H M
  have hTot_lo1 : (roughCount (M : ℝ) z : ℝ) *
      ((1 - η) * ((H : ℝ) * (q : ℝ) / ((Nat.totient q : ℝ) * Real.log X1))) ≤
      ∑ r ∈ Finset.Icc (R + 1) (R + H),
        (((Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => (r * q + a).Prime)).card : ℝ) := by
    rw [hSwap]
    have hcard : (((Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => a.Coprime q)).card : ℝ) =
        (roughCount (M : ℝ) z : ℝ) := by
      exact_mod_cast card_coprime_primorial_eq_roughCount (by linarith : 0 ≤ z) M
    rw [← hcard]
    calc (((Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => a.Coprime q)).card : ℝ) *
          ((1 - η) * ((H : ℝ) * (q : ℝ) / ((Nat.totient q : ℝ) * Real.log X1)))
        = ∑ _a ∈ (Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => a.Coprime q),
            ((1 - η) * ((H : ℝ) * (q : ℝ) / ((Nat.totient q : ℝ) * Real.log X1))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ (Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => a.Coprime q),
            (colPrimes q R H a : ℝ) := by
            apply Finset.sum_le_sum
            intro a ha
            simp only [Finset.mem_filter, Finset.mem_Icc] at ha
            exact (hColAP a ha.1.1 (lt_of_le_of_lt ha.1.2 hM_lt_q) ha.2).1
  -- Compare (log X2)^(lam_exp - 1) vs (log X1)^(lam_exp - 1)
  have hL2_pow_ratio : (1 - η) * (Real.log X2) ^ (lam_exp - 1) ≤ (Real.log X1) ^ (lam_exp - 1) := by
    have hL1_ge1 : 1 ≤ Real.log X1 := le_trans (by
      have : (1 : ℝ) ≤ z ^ α := Real.one_le_rpow (by linarith) (by linarith)
      exact this) hL1_ge
    have hL2_mul : Real.log X2 ≤ (1 + 1 / z) * Real.log X1 := by
      have : 1 / z ≤ (1 / z) * Real.log X1 := le_mul_of_one_le_right (by positivity) hL1_ge1
      linarith
    have h1 : (Real.log X2) ^ (lam_exp - 1) ≤ (1 + 1 / z) ^ (lam_exp - 1) * (Real.log X1) ^ (lam_exp - 1) := by
      rw [← Real.mul_rpow (by positivity) hL1_pos.le]
      exact Real.rpow_le_rpow hL2_nonneg hL2_mul (by linarith)
    have h2 : (1 - η) * (1 + 1 / z) ^ (lam_exp - 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hPowRatz (by linarith : 0 ≤ 1 - η)
      rwa [mul_inv_cancel₀ (by linarith : 1 - η ≠ 0)] at this
    calc (1 - η) * (Real.log X2) ^ (lam_exp - 1)
        ≤ (1 - η) * ((1 + 1 / z) ^ (lam_exp - 1) * (Real.log X1) ^ (lam_exp - 1)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ((1 - η) * (1 + 1 / z) ^ (lam_exp - 1)) * (Real.log X1) ^ (lam_exp - 1) := by ring
      _ ≤ 1 * (Real.log X1) ^ (lam_exp - 1) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hL1_pos.le _)
      _ = (Real.log X1) ^ (lam_exp - 1) := one_mul _
  -- Combine all 5 factors: total ≥ H * (1 + δ) * (log X2)^(lam_exp - 1)
  have hFactor_prod :
      (H : ℝ) * ((1 + δ) * (Real.log X2) ^ (lam_exp - 1)) ≤
        (roughCount (M : ℝ) z : ℝ) *
        ((1 - η) * ((H : ℝ) * (q : ℝ) / ((Nat.totient q : ℝ) * Real.log X1))) := by
    have h1mη_nonneg : 0 ≤ 1 - η := by linarith
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr (primorial_pos z))
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast primorial_pos z
    have hMert_rew : (Real.log z * ((Nat.totient q : ℝ) / (q : ℝ)))⁻¹ =
        (q : ℝ) / (Real.log z * (Nat.totient q : ℝ)) := by
      field_simp [hlogz.ne', hphi_pos.ne', hq_pos.ne']
    rw [hMert_rew] at hMertz
    have hMdivL1 : (1 - η) * (Real.log X1) ^ (lam_exp - 1) ≤ (M : ℝ) / Real.log X1 := by
      rw [le_div_iff₀ hL1_pos]
      have hrpow : (Real.log X1) ^ (lam_exp - 1) * Real.log X1 = (Real.log X1) ^ lam_exp := by
        rw [← Real.rpow_add_one hL1_pos.ne']; congr 1; ring
      calc (1 - η) * (Real.log X1) ^ (lam_exp - 1) * Real.log X1
          = (1 - η) * ((Real.log X1) ^ (lam_exp - 1) * Real.log X1) := by ring
        _ = (1 - η) * (Real.log X1) ^ lam_exp := by rw [hrpow]
        _ ≤ (M : ℝ) := hM_ge_L1pow
    have hstep1 :
        (1 - η) * buchstab u * ((M : ℝ) / Real.log z) *
        ((1 - η) * ((H : ℝ) * (q : ℝ) / ((Nat.totient q : ℝ) * Real.log X1))) ≤
        (roughCount (M : ℝ) z : ℝ) *
        ((1 - η) * ((H : ℝ) * (q : ℝ) / ((Nat.totient q : ℝ) * Real.log X1))) :=
      mul_le_mul_of_nonneg_right hRough_lo (by positivity)
    have hrew1 :
        (1 - η) * buchstab u * ((M : ℝ) / Real.log z) *
        ((1 - η) * ((H : ℝ) * (q : ℝ) / ((Nat.totient q : ℝ) * Real.log X1))) =
        (H : ℝ) * ((1 - η) ^ 2 * buchstab u * ((q : ℝ) / (Real.log z * (Nat.totient q : ℝ))) *
          ((M : ℝ) / Real.log X1)) := by
      field_simp [hlogz.ne', hphi_pos.ne', hL1_pos.ne']
    have hstep2 :
        (1 - η) ^ 5 * Pval * (Real.log X2) ^ (lam_exp - 1) ≤
        (1 - η) ^ 2 * buchstab u * ((q : ℝ) / (Real.log z * (Nat.totient q : ℝ))) *
          ((M : ℝ) / Real.log X1) := by
      have hA : (1 - η) ^ 3 * Pval ≤
          (1 - η) ^ 2 * buchstab u * ((q : ℝ) / (Real.log z * (Nat.totient q : ℝ))) := by
        dsimp only [Pval]
        calc (1 - η) ^ 3 * (Real.exp Real.eulerMascheroniConstant * buchstab u)
            = (1 - η) ^ 2 * buchstab u * ((1 - η) * Real.exp Real.eulerMascheroniConstant) := by ring
          _ ≤ (1 - η) ^ 2 * buchstab u * ((q : ℝ) / (Real.log z * (Nat.totient q : ℝ))) :=
              mul_le_mul_of_nonneg_left hMertz (by positivity)
      have hB : (1 - η) ^ 2 * (Real.log X2) ^ (lam_exp - 1) ≤ (M : ℝ) / Real.log X1 := by
        calc (1 - η) ^ 2 * (Real.log X2) ^ (lam_exp - 1)
            = (1 - η) * ((1 - η) * (Real.log X2) ^ (lam_exp - 1)) := by ring
          _ ≤ (1 - η) * (Real.log X1) ^ (lam_exp - 1) :=
              mul_le_mul_of_nonneg_left hL2_pow_ratio (by linarith)
          _ ≤ (M : ℝ) / Real.log X1 := hMdivL1
      calc (1 - η) ^ 5 * Pval * (Real.log X2) ^ (lam_exp - 1)
          = ((1 - η) ^ 3 * Pval) * ((1 - η) ^ 2 * (Real.log X2) ^ (lam_exp - 1)) := by ring
        _ ≤ ((1 - η) ^ 2 * buchstab u * ((q : ℝ) / (Real.log z * (Nat.totient q : ℝ)))) *
            ((M : ℝ) / Real.log X1) :=
            mul_le_mul hA hB (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hL2_nonneg _)) (by positivity)
    have hstep3 : (1 + δ) * (Real.log X2) ^ (lam_exp - 1) ≤
        (1 - η) ^ 5 * Pval * (Real.log X2) ^ (lam_exp - 1) :=
      mul_le_mul_of_nonneg_right hη_pow5 (Real.rpow_nonneg hL2_nonneg _)
    rw [hrew1] at hstep1
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans hstep3 hstep2) (Nat.cast_nonneg H)) hstep1
  -- Pigeonhole over rows r ∈ Icc (R + 1) (R + H)
  have hS_ne : (Finset.Icc (R + 1) (R + H)).Nonempty := ⟨R + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hS_card : ((Finset.Icc (R + 1) (R + H)).card : ℝ) = (H : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : R + H + 1 - (R + 1) = H)
  obtain ⟨r, hr, hrow⟩ := pigeonhole_ge (Finset.Icc (R + 1) (R + H)) hS_ne
    (fun r => (((Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => (r * q + a).Prime)).card : ℝ))
    ((1 + δ) * (Real.log X2) ^ (lam_exp - 1))
    (by rw [hS_card]; exact le_trans hFactor_prod hTot_lo1)
  have hr_mem := Finset.mem_Icc.mp hr
  let x : ℝ := ((r * q : ℕ) : ℝ)
  have hX1_le_x : X1 ≤ x := by
    dsimp only [X1, x]; exact_mod_cast Nat.mul_le_mul_right q hr_mem.1
  have hx_le_X2 : x ≤ X2 := by
    dsimp only [X2, x]; exact_mod_cast Nat.mul_le_mul_right q (by omega : r ≤ R + H + 1)
  refine ⟨x, le_trans hX0z (le_trans hX1_ge hX1_le_x), ?_⟩
  have hlogx_ge : Real.log X1 ≤ Real.log x :=
    Real.log_le_log hX1_pos hX1_le_x
  have hlogx_le : Real.log x ≤ Real.log X2 :=
    Real.log_le_log (lt_of_lt_of_le hX1_pos hX1_le_x) hx_le_X2
  have hpow_le : (Real.log x) ^ (lam_exp - 1) ≤ (Real.log X2) ^ (lam_exp - 1) :=
    Real.rpow_le_rpow (le_trans hL1_pos.le hlogx_ge) hlogx_le (by linarith)
  have hcard_le : ((Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => (r * q + a).Prime)).card ≤
      ((Finset.Icc (⌊x⌋₊ + 1) ⌊x + (Real.log x) ^ lam_exp⌋₊).filter (fun p : ℕ => p.Prime)).card := by
    have hfl_x : ⌊x⌋₊ = r * q := Nat.floor_natCast (r * q)
    have hM_le_fl : r * q + M ≤ ⌊x + (Real.log x) ^ lam_exp⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_add]
      have h1 : (Real.log X1) ^ lam_exp ≤ (Real.log x) ^ lam_exp :=
        Real.rpow_le_rpow hL1_pos.le hlogx_ge (by linarith)
      exact add_le_add (le_rfl : ((r * q : ℕ) : ℝ) ≤ x) (le_trans hM_le_L1pow h1)
    refine Finset.card_le_card_of_injOn (fun a => r * q + a) ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
      exact ⟨⟨by omega, by omega⟩, ha.2⟩
    · intro a1 _ a2 _ h; dsimp only at h; omega
  have hcard_leR : (((Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => (r * q + a).Prime)).card : ℝ) ≤
      (((Finset.Icc (⌊x⌋₊ + 1) ⌊x + (Real.log x) ^ lam_exp⌋₊).filter (fun p : ℕ => p.Prime)).card : ℝ) := by
    exact_mod_cast hcard_le
  have hmul_le : (1 + δ) * (Real.log x) ^ (lam_exp - 1) ≤ (1 + δ) * (Real.log X2) ^ (lam_exp - 1) :=
    mul_le_mul_of_nonneg_left hpow_le (by linarith)
  linarith

set_option maxHeartbeats 800000 in
private lemma maier_lower_of_GRH
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (hMertens2 :
      let M0 : ℝ := Real.eulerMascheroniConstant +
        ∑' p : Nat.Primes, (Real.log ((1 : ℝ) - (1 : ℝ) / ((p : ℕ) : ℝ)) + (1 : ℝ) / ((p : ℕ) : ℝ))
      ∀ x : ℝ, (10 : ℝ) ^ (15 : ℕ) < x →
        Real.log (Real.log x) + M0 - 2964e-9 / Real.log x ≤
          ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ∧
        ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
          Real.log (Real.log x) + M0 + 6836e-9 / Real.log x)
    {lam_exp u δ X₀ : ℝ} (hlam : 1 < lam_exp) (hu : lam_exp < u)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hgap : Real.exp Real.eulerMascheroniConstant * buchstab u < 1 - 2 * δ) :
    ∃ y : ℝ, X₀ ≤ y ∧
      (((Finset.Icc (⌊y⌋₊ + 1) ⌊y + ((Real.log y) ^ lam_exp)⌋₊).filter
        (fun p : ℕ => p.Prime)).card : ℝ) ≤
        (1 - δ) * ((Real.log y) ^ (lam_exp - 1)) := by
  have hu1 : 1 < u := lt_trans hlam hu
  set α : ℝ := u / lam_exp
  have hα : 1 < α := (one_lt_div (by linarith)).mpr hu
  have hexpγ_pos : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  have hbu_pos : 0 < buchstab u := by linarith [(buchstab_mem_Icc hu1.le).1]
  set Pval : ℝ := Real.exp Real.eulerMascheroniConstant * buchstab u
  have hPval_lt : Pval < 1 - 2 * δ := hgap
  have hLim5 : Tendsto (fun t : ℝ => (1 + t) ^ 5 * Pval) (𝓝 0) (𝓝 Pval) := by
    have h1 : Tendsto (fun t : ℝ => (1 + t) ^ 5) (𝓝 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ => (1 + t) ^ 5) := (continuous_const.add continuous_id).pow 5
      simpa only [add_zero, one_pow] using hc.tendsto 0
    simpa only [one_mul] using h1.mul_const Pval
  obtain ⟨η0, hη0_pos, hη0⟩ := Metric.tendsto_nhds_nhds.mp hLim5 ((1 - δ) - Pval) (by linarith)
  set η : ℝ := min (η0 / 2) (1 / 4)
  have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
  have hη_lt_half : η < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hη_pow5 : (1 + η) ^ 5 * Pval ≤ 1 - δ := by
    have hdist : dist η 0 < η0 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      have : η ≤ η0 / 2 := min_le_left _ _
      linarith
    have h := hη0 hdist
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  have hCol := colPrimes_asymp_uniform hGRH hα hη_pos hη_lt_half
  have hPrimBig := eventually_primorial_gt_rpow hRH u
  obtain ⟨z_rough, hz_rough2, hRough⟩ := roughCount_ratio_close_of_RH hRH hu1
    (show 0 < η * buchstab u by positivity)
  have hMert := tendsto_mertens_third hMertens2
  have hInvMert : Tendsto (fun z : ℝ =>
      (Real.log z * ((Nat.totient (primorial z) : ℝ) / (primorial z : ℝ)))⁻¹)
      atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
    have h := hMert.inv₀ (Real.exp_pos _).ne'
    rwa [← Real.exp_neg, neg_neg] at h
  have hLogRatio : Tendsto (fun z : ℝ => (1 + (Real.log 2 + 1) / z ^ α) ^ lam_exp) atTop (𝓝 1) := by
    have h0 : Tendsto (fun z : ℝ => (Real.log 2 + 1) / z ^ α) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
        (tendsto_const_nhds (x := Real.log 2 + 1)).mul
          (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by linarith : 0 < α)))
    have h1 : Tendsto (fun z : ℝ => 1 + (Real.log 2 + 1) / z ^ α) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add h0
    have hc : ContinuousAt (fun t : ℝ => t ^ lam_exp) 1 :=
      Real.continuousAt_rpow_const 1 lam_exp (Or.inl one_ne_zero)
    have hcomp := hc.tendsto.comp h1
    rw [Real.one_rpow] at hcomp
    exact hcomp
  have hPowLam : Tendsto (fun z : ℝ => (1 + 1 / z) ^ lam_exp) atTop (𝓝 1) := by
    have h0 : Tendsto (fun z : ℝ => (1 : ℝ) + 1 / z) atTop (𝓝 1) := by
      simpa only [one_div, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
    have hc : ContinuousAt (fun t : ℝ => t ^ lam_exp) 1 :=
      Real.continuousAt_rpow_const 1 lam_exp (Or.inl one_ne_zero)
    have hcomp := hc.tendsto.comp h0
    rw [Real.one_rpow] at hcomp
    exact hcomp
  have hEv1 : ∀ᶠ z : ℝ in atTop, X₀ ≤ Real.exp (z ^ α) :=
    (Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop (by linarith : 0 < α))).eventually (eventually_ge_atTop X₀)
  have hEv2 : ∀ᶠ z : ℝ in atTop, (1 / η) ≤ z ^ u :=
    (tendsto_rpow_atTop (by linarith : 0 < u)).eventually (eventually_ge_atTop (1 / η))
  have hEv3 : ∀ᶠ z : ℝ in atTop,
      (Real.log z * ((Nat.totient (primorial z) : ℝ) / (primorial z : ℝ)))⁻¹ ≤
        (1 + η) * Real.exp Real.eulerMascheroniConstant :=
    hInvMert.eventually (ge_mem_nhds
      (show Real.exp Real.eulerMascheroniConstant < (1 + η) * Real.exp Real.eulerMascheroniConstant by nlinarith))
  have hEv4 : ∀ᶠ z : ℝ in atTop, (1 + (Real.log 2 + 1) / z ^ α) ^ lam_exp ≤ 3 / 2 :=
    hLogRatio.eventually (ge_mem_nhds (by norm_num))
  have hEv5 : ∀ᶠ z : ℝ in atTop, (1 + 1 / z) ^ lam_exp ≤ 1 + η :=
    hPowLam.eventually (ge_mem_nhds (by linarith))
  have hEvAll := hCol.and (hPrimBig.and (hEv1.and (hEv2.and (hEv3.and (hEv4.and (hEv5.and (eventually_ge_atTop (max z_rough 4))))))))
  obtain ⟨z, hColz, hPrimz, hX0z, hzu_big, hMertz, hLogRatz, hPowLamz, hz_big⟩ := hEvAll.exists
  have hz_rough : z_rough ≤ z := le_trans (le_max_left _ _) hz_big
  have hz4 : 4 ≤ z := le_trans (le_max_right _ _) hz_big
  have hz0 : 0 < z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  dsimp only at hColz
  set q := primorial z
  set X := Real.exp (z ^ α)
  set R := ⌊X / (q : ℝ)⌋₊
  set H := ⌊(R : ℝ) / z⌋₊
  obtain ⟨hR1, hH1, hX1_2, hX1_ge, hX2_le, hL2_le_add, hColAP⟩ := hColz
  set X1 : ℝ := (((R + 1) * q : ℕ) : ℝ)
  set X2 : ℝ := (((R + H + 1) * q : ℕ) : ℝ)
  have hq_pos_nat : 0 < q := primorial_pos z
  have hX1_pos : 0 < X1 := by dsimp only [X1]; exact_mod_cast Nat.mul_pos (by omega : 0 < R + 1) hq_pos_nat
  have hX1_le_X2 : X1 ≤ X2 := by
    dsimp only [X1, X2]; exact_mod_cast Nat.mul_le_mul_right q (by omega : R + 1 ≤ R + H + 1)
  have hX2_pos : 0 < X2 := lt_of_lt_of_le hX1_pos hX1_le_X2
  have hL1_ge : z ^ α ≤ Real.log X1 := by
    have := Real.log_le_log (Real.exp_pos _) hX1_ge; rwa [Real.log_exp] at this
  have hL1_pos : 0 < Real.log X1 := lt_of_lt_of_le (Real.rpow_pos_of_pos hz0 α) hL1_ge
  have hL1_ge1 : 1 ≤ Real.log X1 := le_trans (Real.one_le_rpow (by linarith) (by linarith)) hL1_ge
  have hL2_ge : Real.log X1 ≤ Real.log X2 := Real.log_le_log hX1_pos hX1_le_X2
  have hL2_pos : 0 < Real.log X2 := lt_of_lt_of_le hL1_pos hL2_ge
  have hL2_le_za : Real.log X2 ≤ z ^ α + (Real.log 2 + 1) := by
    have h := Real.log_le_log hX2_pos hX2_le
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
    linarith
  have hzu_eq : (z ^ α) ^ lam_exp = z ^ u := by
    rw [← Real.rpow_mul hz0.le]
    congr 1; dsimp only [α]; field_simp [(by linarith : lam_exp ≠ 0)]
  set M : ℕ := ⌈(Real.log X2) ^ lam_exp⌉₊
  have hL2pow_ge : z ^ u ≤ (Real.log X2) ^ lam_exp := by
    rw [← hzu_eq]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hz0.le α) (le_trans hL1_ge hL2_ge) (by linarith)
  have hL2pow_le : (Real.log X2) ^ lam_exp ≤ (3 / 2 : ℝ) * z ^ u := by
    have h1 : Real.log X2 ≤ z ^ α * (1 + (Real.log 2 + 1) / z ^ α) := by
      have hza0 : z ^ α ≠ 0 := (Real.rpow_pos_of_pos hz0 α).ne'
      have hrew : z ^ α * (1 + (Real.log 2 + 1) / z ^ α) = z ^ α + (Real.log 2 + 1) := by field_simp [hza0]
      linarith
    calc (Real.log X2) ^ lam_exp
        ≤ (z ^ α * (1 + (Real.log 2 + 1) / z ^ α)) ^ lam_exp :=
          Real.rpow_le_rpow hL2_pos.le h1 (by linarith)
      _ = (z ^ α) ^ lam_exp * (1 + (Real.log 2 + 1) / z ^ α) ^ lam_exp :=
          Real.mul_rpow (Real.rpow_nonneg hz0.le α) (by positivity)
      _ = z ^ u * (1 + (Real.log 2 + 1) / z ^ α) ^ lam_exp := by rw [hzu_eq]
      _ ≤ z ^ u * (3 / 2) := mul_le_mul_of_nonneg_left hLogRatz (Real.rpow_nonneg hz0.le u)
      _ = (3 / 2) * z ^ u := by ring
  have hL2pow_le_M : (Real.log X2) ^ lam_exp ≤ (M : ℝ) := Nat.le_ceil _
  have hM_le_L2pow : (M : ℝ) ≤ (1 + η) * (Real.log X2) ^ lam_exp := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ (Real.log X2) ^ lam_exp by positivity)
    have h1 : 1 ≤ η * (Real.log X2) ^ lam_exp := by
      have h2 := mul_le_mul_of_nonneg_left (le_trans hzu_big hL2pow_ge) hη_pos.le
      rwa [mul_one_div_cancel hη_pos.ne'] at h2
    linarith
  have hM_lo : (1 / 2 : ℝ) * z ^ u ≤ (M : ℝ) := by linarith [Real.rpow_pos_of_pos hz0 u]
  have hM_hi : (M : ℝ) ≤ 2 * z ^ u := by
    have hη_le_quarter : η ≤ 1 / 4 := min_le_right _ _
    have h15 : (1 + η) * (3 / 2 : ℝ) ≤ 2 := by linarith
    calc (M : ℝ)
        ≤ (1 + η) * (Real.log X2) ^ lam_exp := hM_le_L2pow
      _ ≤ (1 + η) * ((3 / 2 : ℝ) * z ^ u) := mul_le_mul_of_nonneg_left hL2pow_le (by linarith)
      _ = ((1 + η) * (3 / 2 : ℝ)) * z ^ u := by ring
      _ ≤ 2 * z ^ u := mul_le_mul_of_nonneg_right h15 (Real.rpow_nonneg hz0.le u)
  have hM_lt_q : M < q := by
    have : (M : ℝ) < (q : ℝ) := by linarith [Real.rpow_pos_of_pos hz0 u]
    exact_mod_cast this
  have hRoughM := hRough z (M : ℝ) hz_rough hM_lo hM_hi
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_lo
  have hRough_hi : (roughCount (M : ℝ) z : ℝ) ≤ (1 + η) * buchstab u * ((M : ℝ) / Real.log z) := by
    have h1 := (abs_le.mp hRoughM).2
    have h2 : (roughCount (M : ℝ) z : ℝ) / ((M : ℝ) / Real.log z) ≤ (1 + η) * buchstab u := by linarith
    exact (div_le_iff₀ (div_pos hMpos hlogz)).mp h2
  have hSwap := matrix_sum_swap (by linarith : 0 ≤ z) R H M
  have hTot_hi1 :
      ∑ r ∈ Finset.Icc (R + 1) (R + H),
        (((Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => (r * q + a).Prime)).card : ℝ) ≤
      (roughCount (M : ℝ) z : ℝ) *
        ((1 + η) * ((H : ℝ) * (q : ℝ) / ((Nat.totient q : ℝ) * Real.log X1))) := by
    rw [hSwap]
    have hcard : (((Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => a.Coprime q)).card : ℝ) =
        (roughCount (M : ℝ) z : ℝ) := by
      exact_mod_cast card_coprime_primorial_eq_roughCount (by linarith : 0 ≤ z) M
    rw [← hcard]
    calc ∑ a ∈ (Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => a.Coprime q),
          (colPrimes q R H a : ℝ)
        ≤ ∑ _a ∈ (Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => a.Coprime q),
            ((1 + η) * ((H : ℝ) * (q : ℝ) / ((Nat.totient q : ℝ) * Real.log X1))) := by
            apply Finset.sum_le_sum
            intro a ha
            simp only [Finset.mem_filter, Finset.mem_Icc] at ha
            exact (hColAP a ha.1.1 (lt_of_le_of_lt ha.1.2 hM_lt_q) ha.2).2
      _ = (((Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => a.Coprime q)).card : ℝ) *
            ((1 + η) * ((H : ℝ) * (q : ℝ) / ((Nat.totient q : ℝ) * Real.log X1))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hMdivL1 : (M : ℝ) / Real.log X1 ≤ (1 + η) ^ 2 * (Real.log X1) ^ (lam_exp - 1) := by
    have hL2_mul : Real.log X2 ≤ (1 + 1 / z) * Real.log X1 := by
      have : 1 / z ≤ (1 / z) * Real.log X1 := le_mul_of_one_le_right (by positivity) hL1_ge1
      linarith
    have hL2pow_vs_L1 : (Real.log X2) ^ lam_exp ≤ (1 + η) * (Real.log X1) ^ lam_exp := by
      calc (Real.log X2) ^ lam_exp
          ≤ ((1 + 1 / z) * Real.log X1) ^ lam_exp :=
            Real.rpow_le_rpow hL2_pos.le hL2_mul (by linarith)
        _ = (1 + 1 / z) ^ lam_exp * (Real.log X1) ^ lam_exp :=
            Real.mul_rpow (by positivity) hL1_pos.le
        _ ≤ (1 + η) * (Real.log X1) ^ lam_exp :=
            mul_le_mul_of_nonneg_right hPowLamz (by positivity)
    rw [div_le_iff₀ hL1_pos]
    have hrpow : (Real.log X1) ^ (lam_exp - 1) * Real.log X1 = (Real.log X1) ^ lam_exp := by
      rw [← Real.rpow_add_one hL1_pos.ne']; congr 1; ring
    calc (M : ℝ)
        ≤ (1 + η) * (Real.log X2) ^ lam_exp := hM_le_L2pow
      _ ≤ (1 + η) * ((1 + η) * (Real.log X1) ^ lam_exp) :=
          mul_le_mul_of_nonneg_left hL2pow_vs_L1 (by positivity)
      _ = (1 + η) ^ 2 * ((Real.log X1) ^ (lam_exp - 1) * Real.log X1) := by rw [hrpow]; ring
      _ = (1 + η) ^ 2 * (Real.log X1) ^ (lam_exp - 1) * Real.log X1 := by ring
  have hFactor_prod :
      (roughCount (M : ℝ) z : ℝ) *
        ((1 + η) * ((H : ℝ) * (q : ℝ) / ((Nat.totient q : ℝ) * Real.log X1))) ≤
      (H : ℝ) * ((1 - δ) * (Real.log X1) ^ (lam_exp - 1)) := by
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr (primorial_pos z))
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast primorial_pos z
    have hMert_rew : (Real.log z * ((Nat.totient q : ℝ) / (q : ℝ)))⁻¹ =
        (q : ℝ) / (Real.log z * (Nat.totient q : ℝ)) := by
      field_simp [hlogz.ne', hphi_pos.ne', hq_pos.ne']
    rw [hMert_rew] at hMertz
    have hstep1 :
        (roughCount (M : ℝ) z : ℝ) *
        ((1 + η) * ((H : ℝ) * (q : ℝ) / ((Nat.totient q : ℝ) * Real.log X1))) ≤
        (1 + η) * buchstab u * ((M : ℝ) / Real.log z) *
        ((1 + η) * ((H : ℝ) * (q : ℝ) / ((Nat.totient q : ℝ) * Real.log X1))) :=
      mul_le_mul_of_nonneg_right hRough_hi (by positivity)
    have hrew1 :
        (1 + η) * buchstab u * ((M : ℝ) / Real.log z) *
        ((1 + η) * ((H : ℝ) * (q : ℝ) / ((Nat.totient q : ℝ) * Real.log X1))) =
        (H : ℝ) * ((1 + η) ^ 2 * buchstab u * ((q : ℝ) / (Real.log z * (Nat.totient q : ℝ))) *
          ((M : ℝ) / Real.log X1)) := by
      field_simp [hlogz.ne', hphi_pos.ne', hL1_pos.ne']
    have hstep2 :
        (1 + η) ^ 2 * buchstab u * ((q : ℝ) / (Real.log z * (Nat.totient q : ℝ))) *
          ((M : ℝ) / Real.log X1) ≤
        (1 + η) ^ 5 * Pval * (Real.log X1) ^ (lam_exp - 1) := by
      have hA : (1 + η) ^ 2 * buchstab u * ((q : ℝ) / (Real.log z * (Nat.totient q : ℝ))) ≤
          (1 + η) ^ 3 * Pval := by
        dsimp only [Pval]
        calc (1 + η) ^ 2 * buchstab u * ((q : ℝ) / (Real.log z * (Nat.totient q : ℝ)))
            ≤ (1 + η) ^ 2 * buchstab u * ((1 + η) * Real.exp Real.eulerMascheroniConstant) :=
              mul_le_mul_of_nonneg_left hMertz (by positivity)
          _ = (1 + η) ^ 3 * (Real.exp Real.eulerMascheroniConstant * buchstab u) := by ring
      calc (1 + η) ^ 2 * buchstab u * ((q : ℝ) / (Real.log z * (Nat.totient q : ℝ))) *
            ((M : ℝ) / Real.log X1)
          ≤ ((1 + η) ^ 3 * Pval) * ((1 + η) ^ 2 * (Real.log X1) ^ (lam_exp - 1)) :=
            mul_le_mul hA hMdivL1 (by positivity) (by positivity)
        _ = (1 + η) ^ 5 * Pval * (Real.log X1) ^ (lam_exp - 1) := by ring
    have hstep3 : (1 + η) ^ 5 * Pval * (Real.log X1) ^ (lam_exp - 1) ≤
        (1 - δ) * (Real.log X1) ^ (lam_exp - 1) :=
      mul_le_mul_of_nonneg_right hη_pow5 (Real.rpow_nonneg hL1_pos.le _)
    rw [hrew1] at hstep1
    exact le_trans hstep1 (mul_le_mul_of_nonneg_left (le_trans hstep2 hstep3) (Nat.cast_nonneg H))
  have hS_ne : (Finset.Icc (R + 1) (R + H)).Nonempty := ⟨R + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hS_card : ((Finset.Icc (R + 1) (R + H)).card : ℝ) = (H : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : R + H + 1 - (R + 1) = H)
  obtain ⟨r, hr, hrow⟩ := pigeonhole_le (Finset.Icc (R + 1) (R + H)) hS_ne
    (fun r => (((Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => (r * q + a).Prime)).card : ℝ))
    ((1 - δ) * (Real.log X1) ^ (lam_exp - 1))
    (by rw [hS_card]; exact le_trans hTot_hi1 hFactor_prod)
  have hr_mem := Finset.mem_Icc.mp hr
  let y : ℝ := ((r * q : ℕ) : ℝ)
  have hX1_le_y : X1 ≤ y := by
    dsimp only [X1, y]; exact_mod_cast Nat.mul_le_mul_right q hr_mem.1
  have hy_le_X2 : y ≤ X2 := by
    dsimp only [X2, y]; exact_mod_cast Nat.mul_le_mul_right q (by omega : r ≤ R + H + 1)
  refine ⟨y, le_trans hX0z (le_trans hX1_ge hX1_le_y), ?_⟩
  have hlogy_ge : Real.log X1 ≤ Real.log y :=
    Real.log_le_log hX1_pos hX1_le_y
  have hlogy_le : Real.log y ≤ Real.log X2 :=
    Real.log_le_log (lt_of_lt_of_le hX1_pos hX1_le_y) hy_le_X2
  have hpow_ge : (Real.log X1) ^ (lam_exp - 1) ≤ (Real.log y) ^ (lam_exp - 1) :=
    Real.rpow_le_rpow hL1_pos.le hlogy_ge (by linarith)
  have hcard_le : ((Finset.Icc (⌊y⌋₊ + 1) ⌊y + (Real.log y) ^ lam_exp⌋₊).filter (fun p : ℕ => p.Prime)).card ≤
      ((Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => (r * q + a).Prime)).card := by
    have hfl_y : ⌊y⌋₊ = r * q := Nat.floor_natCast (r * q)
    have hfl_le_M : ⌊y + (Real.log y) ^ lam_exp⌋₊ ≤ r * q + M := by
      apply Nat.floor_le_of_le
      rw [Nat.cast_add]
      have h1 : (Real.log y) ^ lam_exp ≤ (Real.log X2) ^ lam_exp :=
        Real.rpow_le_rpow (le_trans hL1_pos.le hlogy_ge) hlogy_le (by linarith)
      exact add_le_add (le_rfl : y ≤ ((r * q : ℕ) : ℝ)) (le_trans h1 hL2pow_le_M)
    refine Finset.card_le_card_of_injOn (fun p => p - r * q) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have heq : r * q + (p - r * q) = p := by omega
      rw [heq]; exact hp.2
    · intro p1 hp1 p2 hp2 h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
      dsimp only at h
      omega
  have hcard_leR : (((Finset.Icc (⌊y⌋₊ + 1) ⌊y + (Real.log y) ^ lam_exp⌋₊).filter (fun p : ℕ => p.Prime)).card : ℝ) ≤
      (((Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => (r * q + a).Prime)).card : ℝ) := by
    exact_mod_cast hcard_le
  have hmul_le : (1 - δ) * (Real.log X1) ^ (lam_exp - 1) ≤ (1 - δ) * (Real.log y) ^ (lam_exp - 1) :=
    mul_le_mul_of_nonneg_left hpow_ge (by linarith)
  linarith

theorem maier_oscillations_of_GRH
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (hMertens2 :
      let M0 : ℝ := Real.eulerMascheroniConstant +
        ∑' p : Nat.Primes, (Real.log ((1 : ℝ) - (1 : ℝ) / ((p : ℕ) : ℝ)) + (1 : ℝ) / ((p : ℕ) : ℝ))
      ∀ x : ℝ, (10 : ℝ) ^ (15 : ℕ) < x →
        Real.log (Real.log x) + M0 - 2964e-9 / Real.log x ≤
          ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ∧
        ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
          Real.log (Real.log x) + M0 + 6836e-9 / Real.log x) :
    ∀ lam_exp : ℝ, 1 < lam_exp →
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
        ∀ X₀ : ℝ, 3 ≤ X₀ →
          (∃ x : ℝ, X₀ ≤ x ∧
            (1 + δ) * ((Real.log x) ^ (lam_exp - 1)) ≤
              (((Finset.Icc (⌊x⌋₊ + 1) ⌊x + ((Real.log x) ^ lam_exp)⌋₊).filter
                (fun p : ℕ => p.Prime)).card : ℝ)) ∧
          (∃ y : ℝ, X₀ ≤ y ∧
            (((Finset.Icc (⌊y⌋₊ + 1) ⌊y + ((Real.log y) ^ lam_exp)⌋₊).filter
              (fun p : ℕ => p.Prime)).card : ℝ) ≤
              (1 - δ) * ((Real.log y) ^ (lam_exp - 1))) := by
  intro lam_exp hlam
  obtain ⟨⟨u_pos, hu_pos, hgt⟩, ⟨u_neg, hu_neg, hlt⟩⟩ := buchstab_oscillates_above_below hlam
  let g1 : ℝ := (Real.exp Real.eulerMascheroniConstant * buchstab u_pos - 1) / 4
  let g2 : ℝ := (1 - Real.exp Real.eulerMascheroniConstant * buchstab u_neg) / 4
  let δ : ℝ := min (min g1 g2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (lt_min (by dsimp only [g1]; linarith) (by dsimp only [g2]; linarith)) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hgap1 : 1 + 2 * δ < Real.exp Real.eulerMascheroniConstant * buchstab u_pos := by
    have : δ ≤ g1 := le_trans (min_le_left _ _) (min_le_left _ _)
    dsimp only [g1] at this
    linarith
  have hgap2 : Real.exp Real.eulerMascheroniConstant * buchstab u_neg < 1 - 2 * δ := by
    have : δ ≤ g2 := le_trans (min_le_left _ _) (min_le_right _ _)
    dsimp only [g2] at this
    linarith
  refine ⟨δ, hδ0, hδ1, fun X₀ _ => ⟨?_, ?_⟩⟩
  · exact maier_upper_of_GRH hGRH hRH hMertens2 hlam hu_pos hδ0 hgap1
  · exact maier_lower_of_GRH hGRH hRH hMertens2 hlam hu_neg hδ0 hδ1 hgap2

end Conjectures.Goldbach.Maier1985.MatrixMethod


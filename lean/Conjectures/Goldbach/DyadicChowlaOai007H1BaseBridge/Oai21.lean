import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai02
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai03
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai09
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai12
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai14
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai17
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai18
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai20

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai21: 18 source units.
-/

namespace DyadicChowlaOai007

section MBoundsSingletonDecay
namespace TwoPointCorrelations

open Filter

lemma eventually_singleton_floor_bounds :
    ∀ᶠ L : ℝ in atTop,
      L ^ (1 / 12 : ℝ) / 32 ≤ ((⌊L ^ (1 / 12 : ℝ)⌋₊ / 8 : ℕ) : ℝ) ∧
        ((⌊L ^ (1 / 12 : ℝ)⌋₊ / 8 : ℕ) : ℝ) ≤ L := by
  have hr := (tendsto_rpow_atTop (show 0 < (1 / 12 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 32)
  filter_upwards [eventually_ge_atTop 1, hr] with L hL hpow
  have hf := Nat.lt_floor_add_one (L ^ (1 / 12 : ℝ))
  have hd : ⌊L ^ (1 / 12 : ℝ)⌋₊ < 8 * (⌊L ^ (1 / 12 : ℝ)⌋₊ / 8 + 1) := by
    have he := Nat.mod_add_div ⌊L ^ (1 / 12 : ℝ)⌋₊ 8
    have hm := Nat.mod_lt ⌊L ^ (1 / 12 : ℝ)⌋₊ (show 0 < 8 by decide)
    omega
  have hd' : (⌊L ^ (1 / 12 : ℝ)⌋₊ : ℝ) <
      8 * ((⌊L ^ (1 / 12 : ℝ)⌋₊ / 8 : ℕ) : ℝ) + 8 := by exact_mod_cast hd
  constructor
  · linarith
  · apply (show ((⌊L ^ (1 / 12 : ℝ)⌋₊ / 8 : ℕ) : ℝ) ≤
        (⌊L ^ (1 / 12 : ℝ)⌋₊ : ℝ) by exact_mod_cast Nat.div_le_self _ 8).trans
    apply (Nat.floor_le (Real.rpow_nonneg (by linarith) _)).trans
    simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1 / 12 : ℝ) ≤ 1 by norm_num)

theorem eventually_singleton_decay (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ r : ℕ,
      L ^ (1 / 12 : ℝ) / 32 ≤ (r : ℝ) → (r : ℝ) ≤ L →
      Real.exp (C * L * (Real.log L) ^ 2) *
        (Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r ≤
          Real.exp (-L ^ (21 / 20 : ℝ)) := by
  have h8 := (tendsto_rpow_atTop (show 0 < (19 / 300 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 8)
  have h64 := (tendsto_rpow_atTop (show 0 < (17 / 600 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 64)
  filter_upwards [eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_crude_cost_small (2 * C) (by positivity), h8, h64] with L hL hlog hcost h8 h64
  intro r hrlo hrhi
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have heq1 : L ^ (203 / 200 : ℝ) * L ^ (19 / 300 : ℝ) = L ^ (647 / 600 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  have heq2 : L ^ (21 / 20 : ℝ) * L ^ (17 / 600 : ℝ) = L ^ (647 / 600 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  have heq3 : L ^ (1 / 12 : ℝ) * L ^ (199 / 200 : ℝ) = L ^ (647 / 600 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  have hp1 := mul_le_mul_of_nonneg_left h8 (Real.rpow_nonneg hLp.le (203 / 200 : ℝ))
  rw [heq1] at hp1
  have hp2 := mul_le_mul_of_nonneg_left h64 (Real.rpow_nonneg hLp.le (21 / 20 : ℝ))
  rw [heq2] at hp2
  have hnegative := mul_le_mul_of_nonneg_right hrlo
    (Real.rpow_nonneg hLp.le (199 / 200 : ℝ))
  rw [div_mul_eq_mul_div, heq3] at hnegative
  have hpositive := mul_le_mul_of_nonneg_left hrhi
    (show 0 ≤ C * Real.log L by positivity)
  have hlog' : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
  have hpos2 := mul_le_mul_of_nonneg_left hlog' (show 0 ≤ C * L by positivity)
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

lemma progression_factor_le_exp (N : ℕ) (H T D : ℝ)
    (hH : Real.exp T ≤ H) (hN : 2 + Real.log N ≤ Real.exp D) :
    H⁻¹ + (1 + Real.log N) / H ≤ Real.exp (D - T) := by
  have hHp : 0 < H := (Real.exp_pos _).trans_le hH
  calc
    _ = (2 + Real.log N) * H⁻¹ := by rw [div_eq_mul_inv]; ring
    _ ≤ Real.exp D * Real.exp (-T) := by
      apply mul_le_mul hN _ (inv_nonneg.mpr hHp.le) (by positivity)
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hH
    _ = _ := by simp only [sub_eq_add_neg, Real.exp_add]

lemma eventually_singleton_progression_factor :
    ∀ᶠ L : ℝ in atTop, ∀ (N : ℕ) (H : ℝ), 1 ≤ N → (N : ℝ) ≤ Real.exp L →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      H⁻¹ + (1 + Real.log N) / H ≤ Real.exp (2 * Real.log L - L ^ (199 / 200 : ℝ)) ∧
        H⁻¹ + (1 + Real.log N) / H ≤ 1 := by
  have hs := (isLittleO_log_rpow_atTop (show 0 < (199 / 200 : ℝ) by norm_num)).bound
    (show 0 < (1 / 2 : ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop 2, hs] with L hL hs
  intro N H hN hNL hH
  have hLp : 0 < L := by linarith
  have hl : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg hl, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hLp _)] at hs
  have hlogN : Real.log (N : ℝ) ≤ L := by
    have ht := Real.log_le_log (show (0 : ℝ) < N by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN) hNL
    simpa only [Real.log_exp] using ht
  have hnum : 2 + Real.log N ≤ Real.exp (2 * Real.log L) := by
    have he : Real.exp (2 * Real.log L) = L ^ (2 : ℕ) := by
      rw [show 2 * Real.log L = Real.log L + Real.log L by ring,
        Real.exp_add, Real.exp_log hLp]
      ring
    rw [he]
    nlinarith
  have hb := progression_factor_le_exp N H (L ^ (199 / 200 : ℝ)) (2 * Real.log L) hH hnum
  refine ⟨hb, hb.trans ?_⟩
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  linarith

theorem eventually_singleton_total (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (r N : ℕ) (H cost total : ℝ),
      L ^ (1 / 12 : ℝ) / 32 ≤ (r : ℝ) → (r : ℝ) ≤ L →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      2 + Real.log N ≤ Real.exp (C * Real.log L) →
      0 ≤ cost → cost ≤ Real.exp (C * L * (Real.log L) ^ 2) →
      total ≤ cost * (H⁻¹ + (1 + Real.log N) / H) ^ r →
      total ≤ Real.exp (-L ^ (21 / 20 : ℝ)) := by
  filter_upwards [eventually_singleton_decay C hC] with L hL
  intro r N H cost total hrlo hrhi hH hN hcost hcost' htotal
  have hHp : 0 < H := (Real.exp_pos _).trans_le hH
  have hnum : 0 ≤ 2 + Real.log N := by
    by_cases hzero : N = 0
    · simp [hzero]
    · have hn : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hzero
      have hl := Real.log_nonneg hn
      linarith
  have hbase := progression_factor_le_exp N H (L ^ (199 / 200 : ℝ))
    (C * Real.log L) hH hN
  have hnonneg : 0 ≤ H⁻¹ + (1 + Real.log N) / H := by
    rw [show H⁻¹ + (1 + Real.log N) / H = (2 + Real.log N) * H⁻¹ by
      rw [div_eq_mul_inv]; ring]
    positivity
  apply htotal.trans
  calc
    _ ≤ cost * (Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hbase r) hcost
    _ ≤ Real.exp (C * L * (Real.log L) ^ 2) *
        (Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r :=
      mul_le_mul_of_nonneg_right hcost' (by positivity)
    _ ≤ _ := hL r hrlo hrhi

end TwoPointCorrelations
end MBoundsSingletonDecay

section MWalksManyUnlitDecay
namespace TwoPointCorrelations

open Filter

theorem eventually_many_unlit_decay (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (E : ℕ) (H : ℝ),
      L ^ (1 / 50 : ℝ) ≤ 2 * E → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      Real.exp (C * L * (Real.log L) ^ 2) * (H⁻¹) ^ E ≤
        Real.exp (-L ^ (101 / 100 : ℝ)) := by
  have hgap := (tendsto_rpow_atTop (show 0 < (1 / 200 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 4)
  filter_upwards [eventually_ge_atTop 1, eventually_crude_cost_small C hC, hgap]
    with L hL hcost hgap
  intro E H hE hH
  have hLp : 0 < L := by linarith
  have hHp : 0 < H := (Real.exp_pos _).trans_le hH
  have hinv : H⁻¹ ≤ Real.exp (-L ^ (199 / 200 : ℝ)) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hH
  have hextra := mul_le_mul_of_nonneg_right hE
    (Real.rpow_nonneg hLp.le (199 / 200 : ℝ))
  have heq : L ^ (1 / 50 : ℝ) * L ^ (199 / 200 : ℝ) = L ^ (203 / 200 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  rw [heq] at hextra
  have hgap' := mul_le_mul_of_nonneg_left hgap
    (Real.rpow_nonneg hLp.le (101 / 100 : ℝ))
  have heq' : L ^ (101 / 100 : ℝ) * L ^ (1 / 200 : ℝ) = L ^ (203 / 200 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  rw [heq'] at hgap'
  calc
    _ ≤ Real.exp (C * L * (Real.log L) ^ 2) *
        (Real.exp (-L ^ (199 / 200 : ℝ))) ^ E :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hHp.le) hinv E)
        (Real.exp_pos _).le
    _ = Real.exp (C * L * (Real.log L) ^ 2 - (E : ℝ) * L ^ (199 / 200 : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.rpow_nonneg hLp.le (203 / 200 : ℝ)]

theorem eventually_many_unlit_total (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (U E : ℕ) (H cost total : ℝ),
      L ^ (1 / 50 : ℝ) < U → U ≤ 2 * E →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      cost ≤ Real.exp (C * L * (Real.log L) ^ 2) →
      total ≤ cost * (H⁻¹) ^ E →
      total ≤ Real.exp (-L ^ (101 / 100 : ℝ)) := by
  filter_upwards [eventually_many_unlit_decay C hC] with L hdecay
  intro U E H cost total hU hUE hH hcost htotal
  have hE : L ^ (1 / 50 : ℝ) ≤ 2 * E := by
    have hUE' : (U : ℝ) ≤ 2 * E := by exact_mod_cast hUE
    linarith
  have hHp : 0 < H := (Real.exp_pos _).trans_le hH
  exact htotal.trans ((mul_le_mul_of_nonneg_right hcost
    (pow_nonneg (inv_nonneg.mpr hHp.le) E)).trans (hdecay E H hE hH))

end TwoPointCorrelations
end MWalksManyUnlitDecay

section MWalksRankEnumeration
namespace TwoPointCorrelations

open Finset

lemma rankPairChoices_exp_bound (J R r a b : ℕ) (L : ℝ)
    (hL : 1 ≤ L) (hJ : (J : ℝ) ≤ L ^ a)
    (hR : (R : ℝ) + 1 ≤ L ^ b) (hr : (r : ℝ) ≤ L) :
    (J * R ^ (2 * r) : ℕ) ≤
      Real.exp (((a : ℝ) + 2 * b) * L * Real.log L) := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hj : (J : ℝ) ≤ Real.exp ((a : ℝ) * Real.log L) := by
    simpa only [Real.exp_nat_mul, Real.exp_log hLp] using hJ
  have hlogR : Real.log ((R : ℝ) + 1) ≤ (b : ℝ) * Real.log L := by
    have ht := Real.log_le_log (by positivity : (0 : ℝ) < R + 1) hR
    simpa only [Real.log_pow] using ht
  have hp : (R : ℝ) ^ (2 * r) ≤
      Real.exp (((2 * r : ℕ) : ℝ) * ((b : ℝ) * Real.log L)) := by
    calc
      _ ≤ ((R : ℝ) + 1) ^ (2 * r) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = Real.exp (((2 * r : ℕ) : ℝ) * Real.log ((R : ℝ) + 1)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by positivity : (0 : ℝ) < R + 1)]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlogR (by positivity))
  calc
    _ = (J : ℝ) * (R : ℝ) ^ (2 * r) := by push_cast; rfl
    _ ≤ Real.exp ((a : ℝ) * Real.log L) *
        Real.exp (((2 * r : ℕ) : ℝ) * ((b : ℝ) * Real.log L)) := by
      exact mul_le_mul hj hp (by positivity) (by positivity)
    _ = Real.exp ((a : ℝ) * Real.log L +
        ((2 * r : ℕ) : ℝ) * ((b : ℝ) * Real.log L)) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have ha := mul_le_mul_of_nonneg_left hL (show 0 ≤ (a : ℝ) * Real.log L by positivity)
      have hb := mul_le_mul_of_nonneg_left hr (show 0 ≤ (2 : ℝ) * b * Real.log L by positivity)
      push_cast
      nlinarith

lemma harmonic_power_exp_bound (V L C : ℝ) (n : ℕ)
    (hL : 0 < L) (hV : 0 ≤ V) (hV' : V ≤ L ^ (2 : ℕ))
    (hn : (n : ℝ) ≤ C * L * Real.log L) (hlog : 0 ≤ Real.log L) :
    V ^ n ≤ Real.exp (2 * C * L * (Real.log L) ^ 2) := by
  calc
    _ ≤ (L ^ (2 : ℕ)) ^ n := pow_le_pow_left₀ hV hV' n
    _ = (Real.exp (2 * Real.log L)) ^ n := by
      congr 1
      rw [show 2 * Real.log L = Real.log L + Real.log L by ring,
        Real.exp_add, Real.exp_log hL]
      ring
    _ = Real.exp ((n : ℝ) * (2 * Real.log L)) := by rw [Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_right hn (show 0 ≤ 2 * Real.log L by positivity)
      nlinarith

theorem rank_enumeration_exp_bound (J R N D d a b r n : ℕ)
    (L C Cmass Cweight V W : ℝ)
    (hL : 1 ≤ Real.log L) (hL' : 1 ≤ L)
    (hRN : R ≤ N) (hR : (R : ℝ) ≤ 2 * L) (hC : 0 ≤ C)
    (hslots : (N : ℝ) ≤ C * R * Real.log L)
    (hN : (N : ℝ) + 1 ≤ L ^ (2 : ℕ)) (hD : (D : ℝ) + 1 ≤ L ^ d)
    (hJ : (J : ℝ) ≤ L ^ a) (hRpoly : (R : ℝ) + 1 ≤ L ^ b)
    (hr : (r : ℝ) ≤ L)
    (hV : 0 ≤ V) (hV' : V ≤ L ^ (2 : ℕ))
    (hn : (n : ℝ) ≤ Cmass * L * Real.log L)
    (hW : 0 ≤ W) (hW' : W ≤ Real.exp (Cweight * L * (Real.log L) ^ 2)) :
    (Fintype.card (CrudeWordCode R N D) : ℝ) *
        (J * R ^ (2 * r) : ℕ) * W * V ^ n ≤
      Real.exp ((2 * ((d : ℝ) + 4) * C + ((a : ℝ) + 2 * b) + Cweight + 2 * Cmass) *
        L * (Real.log L) ^ 2) := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL'
  have hc := crudeWordCode_bound R N D d L C hL hRN hslots hN hD
  have hc' : (Fintype.card (CrudeWordCode R N D) : ℝ) ≤
      Real.exp ((2 * ((d : ℝ) + 4) * C) * L * (Real.log L) ^ 2) := by
    apply hc.trans
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left hR
      (show 0 ≤ ((d : ℝ) + 4) * C * (Real.log L) ^ 2 by positivity)
    nlinarith
  have hp := rankPairChoices_exp_bound J R r a b L hL' hJ hRpoly hr
  have hp' : (J * R ^ (2 * r) : ℕ) ≤
      Real.exp (((a : ℝ) + 2 * b) * L * (Real.log L) ^ 2) := by
    apply hp.trans
    apply Real.exp_le_exp.mpr
    have hl : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have hv := harmonic_power_exp_bound V L Cmass n hLp hV hV' hn (by linarith)
  calc
    _ ≤ Real.exp ((2 * ((d : ℝ) + 4) * C) * L * (Real.log L) ^ 2) *
        Real.exp (((a : ℝ) + 2 * b) * L * (Real.log L) ^ 2) *
        Real.exp (Cweight * L * (Real.log L) ^ 2) *
        Real.exp (2 * Cmass * L * (Real.log L) ^ 2) := by
      apply mul_le_mul _ hv (by positivity) (by positivity)
      apply mul_le_mul _ hW' hW (by positivity)
      exact mul_le_mul hc' hp' (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

end TwoPointCorrelations
end MWalksRankEnumeration

section MWalksRankSliceCost
namespace TwoPointCorrelations

open Filter

lemma rank_slice_cost_bound (L Cj : ℝ) (R J : ℕ) (hL : 1 ≤ L)
    (hlog : 1 ≤ Real.log L) (hCj : 0 ≤ Cj)
    (hR : (R : ℝ) ≤ 2 * L) (hJ : (J : ℝ) ≤ Cj * Real.log L) :
    (2 : ℝ) ^ (R * J) * 2 ^ R * J ≤
      Real.exp ((3 * Cj + 2) * L * (Real.log L) ^ 2) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hJexp : (J : ℝ) ≤ Real.exp J := by linarith [Real.add_one_le_exp (J : ℝ)]
  have hprod : ((R * J : ℕ) : ℝ) ≤ 2 * Cj * L * Real.log L := by
    push_cast
    exact (mul_le_mul hR hJ (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have hl : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
  have hl1 : (1 : ℝ) ≤ (Real.log L) ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * Cj * L by positivity)
  have h2 := mul_le_mul_of_nonneg_left hl1 (show 0 ≤ 2 * L by positivity)
  have h3 : (J : ℝ) ≤ Cj * L * (Real.log L) ^ 2 := by
    calc
      _ ≤ Cj * Real.log L := hJ
      _ ≤ Cj * (Real.log L) ^ 2 := mul_le_mul_of_nonneg_left hl hCj
      _ ≤ _ := by nlinarith [mul_nonneg hCj (sq_nonneg (Real.log L))]
  calc
    _ ≤ (Real.exp 1) ^ (R * J) * (Real.exp 1) ^ R * Real.exp J :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by norm_num) htwo _)
        (pow_le_pow_left₀ (by norm_num) htwo _) (by positivity) (by positivity))
        hJexp (by positivity) (by positivity)
    _ = Real.exp (((R * J : ℕ) : ℝ) + R + J) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

theorem eventually_rank_slice_decay (Cj : ℝ) (hCj : 0 ≤ Cj) :
    ∀ᶠ L : ℝ in atTop, ∀ R J : ℕ,
      (R : ℝ) ≤ 2 * L → (J : ℝ) ≤ Cj * Real.log L →
      ((2 : ℝ) ^ (R * J) * 2 ^ R * J) *
        Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) ≤
        Real.exp (-L ^ (101 / 100 : ℝ)) := by
  have hgap := (tendsto_rpow_atTop (show 0 < (1 / 200 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 16)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_crude_cost_small (2 * (3 * Cj + 2)) (by positivity), hgap]
    with L hL hlog hcost hgap
  intro R J hR hJ
  have hLp : 0 < L := by linarith
  have hsmall : (3 * Cj + 2) * L * (Real.log L) ^ 2 ≤
      (1 / 16 : ℝ) * L ^ (203 / 200 : ℝ) := by nlinarith
  have hpower : L ^ (101 / 100 : ℝ) * L ^ (1 / 200 : ℝ) =
      L ^ (203 / 200 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  have hgap' := mul_le_mul_of_nonneg_left hgap
    (Real.rpow_nonneg hLp.le (101 / 100 : ℝ))
  rw [hpower] at hgap'
  calc
    _ ≤ Real.exp ((3 * Cj + 2) * L * (Real.log L) ^ 2) *
        Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) :=
      mul_le_mul_of_nonneg_right (rank_slice_cost_bound L Cj R J hL hlog hCj hR hJ) (by positivity)
    _ = Real.exp ((3 * Cj + 2) * L * (Real.log L) ^ 2 -
        (1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end TwoPointCorrelations
end MWalksRankSliceCost

section MWalksRetainedWitnessProbability
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def freshWitnessCoordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (p : ι → ℕ) (S : Finset ι) (word : Fin n → List SignedStep) : Finset ι :=
  univ.filter (fun i => i ∉ S ∧ ∃ j, p i ∈ wordDivisorPrimeSupport (word j))

def RetainedWitnessTests {ι : Type*} {n : ℕ} [DecidableEq ι]
    (p : ι → ℕ) (S : Finset ι) (h B : ℕ) (word : Fin n → List SignedStep)
    (attachment : Fin n → ℤ) (x : ι → Fin B) : Prop :=
  ∀ i, i ∉ S → ∀ (j : Fin n) (k : Fin (word j).length),
    p i ∈ (((word j).get k).padding * ((word j).get k).tuple).primeFactors →
      ((x i).val : ZMod (p i)) =
        -((attachment j + wordDisplacement h ((word j).take k.val) : ℤ) : ZMod (p i))

theorem retained_witness_probability_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n B h : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (S : Finset ι) (word : Fin n → List SignedStep) (attachment : Fin n → ℤ) :
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).probability
      (RetainedWitnessTests p S h B word attachment) ≤
      ∏ i ∈ freshWitnessCoordinates p S word, (p i : ℝ)⁻¹ := by
  let E (i : ι) (v : Fin B) : Prop := i ∉ S →
    ∀ (j : Fin n) (k : Fin (word j).length),
      p i ∈ (((word j).get k).padding * ((word j).get k).tuple).primeFactors →
        (v.val : ZMod (p i)) =
          -((attachment j + wordDisplacement h ((word j).take k.val) : ℤ) : ZMod (p i))
  change (FiniteLaw.independent _).probability (fun x => ∀ i, E i (x i)) ≤ _
  rw [FiniteLaw.independent_probability_all]
  unfold freshWitnessCoordinates
  rw [prod_filter]
  apply prod_le_prod₀
  · intro i _
    exact FiniteLaw.probability_nonneg _ _
  · intro i _
    by_cases hi : i ∉ S ∧ ∃ j, p i ∈ wordDivisorPrimeSupport (word j)
    · rw [ite_eq_left hi]
      obtain ⟨j, hj⟩ := hi.2
      obtain ⟨k, hk⟩ := (mem_wordDivisorPrimeSupport (word j) (p i)).mp hj
      exact ((uniformResidueLaw B (p i) (hp i) (hpB i)).probability_mono_of_imp
        (fun v hv => hv hi.1 j k hk)).trans_eq (uniformResidueLaw_mod_eq B (p i) (hp i) (hpB i) _)
    · rw [ite_eq_right hi]
      exact FiniteLaw.probability_le_one _ _

theorem hybrid_witness_probability_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n B h : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (S : Finset ι) (word : Fin n → List SignedStep) (attachment : Fin n → ℤ) :
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).probability
      (fun x => ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
        ∀ j, AttachedResiduePositiveWord p h (word j) (attachment j) B y) ≤
      ∏ i ∈ freshWitnessCoordinates p S word, (p i : ℝ)⁻¹ := by
  apply (FiniteLaw.probability_mono_of_imp _ ?_).trans
    (retained_witness_probability_le n B h p hp hpB S word attachment)
  rintro x ⟨y, heq, htests⟩ i hi j k hk
  rw [← heq i hi]
  exact htests j k i hk

end TwoPointCorrelations
end MWalksRetainedWitnessProbability

section MWalksWitnessPrimeSystems
namespace TwoPointCorrelations

open Finset

theorem internal_prime_system {κ : Type} [Fintype κ] [LinearOrder κ]
    {ι : Type*} [DecidableEq ι] (word : κ → LabeledPrimeWord ι)
    (h : ℕ) (value : ι → ℕ) (hinj : Function.Injective value)
    (hprime : ∀ j, (value j).Prime) (hw : ∀ i, (word i).Realizes value)
    (hsq : ∀ i t, t ∈ (word i).word → Squarefree t.tuple)
    (active : κ → ℕ) (hactive : ∀ i, ActivePrime h (word i).word (active i))
    (hfresh : ∀ i j, i < j → active j ∉ wordPrimeSupport (word i).word) :
    ∃ S : OrderedPrimeSystem ι, S.size = Fintype.card κ ∧
      S.Holds (fun z => (value z : ℤ)) := by
  obtain ⟨selected, control, left, right, _, _, hdata, htriangular⟩ :=
    select_internal_relations word h value hinj hprime hw hsq active hactive hfresh
  let S : OrderedPrimeSystem ι := {
    Index := κ
    indexFintype := inferInstance
    indexOrder := inferInstance
    Term := fun i => Fin (word i).word.length
    termFintype := fun _ => inferInstance
    relation := fun i => (word i).intervalRelation h (left i) (right i)
    selected := selected
    control := control
    control_ne := fun i => (hdata i).1
    triangular := htriangular }
  exact ⟨S, rfl, fun i => (hdata i).2.2.2⟩

theorem witness_prime_system {n K h s J : ℕ} {supply : ℕ → ℕ → Prop}
    {ι : Type*} [DecidableEq ι]
    (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (value : ι → ℕ) (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hm : main.Realizes value) (hw : ∀ i, (word i).Realizes value)
    (mark : Fin n → ι) (attachment position : Fin n → ℕ)
    (hsize : 8 * K ≤ n)
    (hminimal : ∀ i, MinimalWord (ForwardProhibited h s supply) (word i).word)
    (hsq : ∀ i t, t ∈ (word i).word → Squarefree t.tuple)
    (hcard : ∀ i t, t ∈ (word i).word → t.tuple.primeFactors.card = J)
    (hsupport : ∀ i p j, TuplePrimeAt (word i).word p j →
      ¬p ∣ h ∧ ∀ t ∈ (word i).word, ¬p ∣ t.padding)
    (hmark : ∀ i, value (mark i) ∈ wordPrimeSupport (word i).word)
    (hprivate : ∀ i j, j ≠ i → value (mark i) ∉ wordPrimeSupport (word j).word)
    (horder : Monotone attachment) (hbound : ∀ i, attachment i ≤ main.word.length)
    (hmain : ∀ i v, TuplePrimeAt main.word (value (mark i)) v → v = position i)
    (x : ℤ) (hpositive : ∀ i, PositiveWord h (x + wordDisplacement h
      (main.word.take (attachment i))) (word i).word) :
    ∃ S : OrderedPrimeSystem ι, K ≤ S.size ∧ S.Holds (fun z => (value z : ℤ)) := by
  classical
  obtain ⟨R, hRK, hcase⟩ := select_witness_relations (fun i => (word i).word)
    (fun i => value (mark i)) attachment position hsize hminimal hsq hcard hsupport hmark hprivate
  rcases hcase with hbefore | hafter | hearlier | hlater
  · obtain ⟨active, _, hactive, hfresh⟩ := select_fresh_before_labels (fun i => (word i).word)
      R hsq hbefore
    obtain ⟨S, hS, hholds⟩ := internal_prime_system (fun i : R => word i) h value hinj hprime
      (fun i => hw i) (fun i => hsq i) active hactive (fun i j hij => hfresh i j hij)
    exact ⟨S, by simpa only [hS, Fintype.card_coe] using hRK, hholds⟩
  · obtain ⟨active, _, hactive, hfresh⟩ := select_fresh_after_labels (fun i => (word i).word)
      R hsq hafter
    obtain ⟨S, hS, hholds⟩ := internal_prime_system (fun i : OrderDual R => word (OrderDual.ofDual i).val) h value hinj hprime
      (fun i => hw (OrderDual.ofDual i).val) (fun i => hsq (OrderDual.ofDual i).val) active hactive (fun i j hij => hfresh i j hij)
    exact ⟨S, by simpa only [hS, Fintype.card_orderDual, Fintype.card_coe] using hRK, hholds⟩
  · have hdata (i : R) := (hearlier i i.property).2
    choose prime ri partner hpartner _ hocc hnonzero hshared using hdata
    have hpos (i : R) := (hearlier i i.property).1
    have hex (i : R) : ∃ rj, TuplePrimeAt (word (partner i)).word (prime i) rj :=
      (mem_wordPrimeSupport_iff _ _ (hsq (partner i))).mp (hshared i)
    choose rj hocc' using hex
    obtain ⟨control, hc, ht⟩ := select_earlier_comparison_relations main word value hinj hprime hm hw
      hsq mark attachment position horder hbound hprivate hmain x hpositive R partner hpartner
      ri rj prime hpos hocc hocc' hnonzero
    let S : OrderedPrimeSystem ι := {
      Index := R
      indexFintype := inferInstance
      indexOrder := inferInstance
      Term := fun i => Fin main.word.length ⊕
        (Fin (word i).word.length ⊕ Fin (word (partner i)).word.length)
      termFintype := fun _ => inferInstance
      relation := fun i => comparisonRelation main (word i) (word (partner i)) h
        (attachment (partner i)) (attachment i) (ri i) (rj i)
      selected := fun i => mark i
      control := control
      control_ne := fun i => (hc i).2.1
      triangular := ht }
    exact ⟨S, by simpa only [S, OrderedPrimeSystem.size, Fintype.card_coe] using hRK,
      fun i => (hc i).2.2⟩
  · have hdata (i : R) := (hlater i i.property).2
    choose prime ri partner hpartner _ hocc hnonzero hshared using hdata
    have hpos (i : R) := (hlater i i.property).1
    have hex (i : R) : ∃ rj, TuplePrimeAt (word (partner i)).word (prime i) rj :=
      (mem_wordPrimeSupport_iff _ _ (hsq (partner i))).mp (hshared i)
    choose rj hocc' using hex
    obtain ⟨control, hc, ht⟩ := select_later_comparison_relations main word value hinj hprime hm hw
      hsq mark attachment position horder hbound hprivate hmain x hpositive R partner hpartner
      ri rj prime hpos hocc hocc' hnonzero
    let S : OrderedPrimeSystem ι := {
      Index := OrderDual R
      indexFintype := inferInstance
      indexOrder := inferInstance
      Term := fun i => Fin main.word.length ⊕
        (Fin (word (partner (OrderDual.ofDual i))).word.length ⊕ Fin (word (OrderDual.ofDual i).val).word.length)
      termFintype := fun _ => inferInstance
      relation := fun i => comparisonRelation main (word (partner (OrderDual.ofDual i))) (word (OrderDual.ofDual i).val) h
        (attachment (OrderDual.ofDual i).val) (attachment (partner (OrderDual.ofDual i))) (rj (OrderDual.ofDual i)) (ri (OrderDual.ofDual i))
      selected := fun i => mark (OrderDual.ofDual i).val
      control := fun i => control (OrderDual.ofDual i)
      control_ne := fun i => (hc (OrderDual.ofDual i)).2.1
      triangular := fun i j hij => ht (OrderDual.ofDual i) (OrderDual.ofDual j) hij }
    exact ⟨S, by simpa only [S, OrderedPrimeSystem.size, Fintype.card_orderDual, Fintype.card_coe] using hRK,
      fun i => (hc i).2.2⟩

end TwoPointCorrelations
end MWalksWitnessPrimeSystems

section MWalksWitnessReciprocalUnion
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma reciprocal_union_split {ι : Type*} [DecidableEq ι] (M W : Finset ι) (weight : ι → ℝ) :
    (∏ i ∈ M, weight i) * (∏ i ∈ W \ M, weight i) = ∏ i ∈ M ∪ W, weight i := by
  have hd : Disjoint M (W \ M) := by
    apply disjoint_left.mpr
    intro i hi hwi
    exact (mem_sdiff.mp hwi).2 hi
  rw [← prod_union hd]
  congr 1
  ext i
  simp only [mem_union, mem_sdiff]
  tauto

lemma freshWitnessCoordinates_eq_diff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (p : ι → ℕ) (S : Finset ι) (word : Fin n → List SignedStep) :
    freshWitnessCoordinates p S word =
      (univ.filter (fun i => ∃ j, p i ∈ wordDivisorPrimeSupport (word j))) \ S := by
  ext i
  simp only [freshWitnessCoordinates, mem_filter, mem_univ, true_and, mem_sdiff]
  tauto

theorem main_witness_reciprocal_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (p : ι → ℕ) (S : Finset ι) (word : Fin n → List SignedStep) :
    (∏ i ∈ S, (p i : ℝ)⁻¹) *
        (∏ i ∈ freshWitnessCoordinates p S word, (p i : ℝ)⁻¹) =
      ∏ i ∈ S ∪ univ.filter (fun i => ∃ j, p i ∈ wordDivisorPrimeSupport (word j)),
        (p i : ℝ)⁻¹ := by
  rw [freshWitnessCoordinates_eq_diff]
  exact reciprocal_union_split _ _ _

end TwoPointCorrelations
end MWalksWitnessReciprocalUnion

section MWalksWitnessScaleParameters
namespace TwoPointCorrelations

open Filter

lemma eventually_witness_cover_budget (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (s J S R : ℕ),
      (s : ℝ) ≤ L ^ (1 / 10 : ℝ) → (J : ℝ) ≤ C * Real.log L →
      L ^ (1 / 4 : ℝ) < S → (R : ℝ) ≤ 2 * L →
      ⌊L ^ (1 / 12 : ℝ)⌋₊ * (s * J) < S ∧
      ((R + ⌊L ^ (1 / 12 : ℝ)⌋₊ * s : ℕ) : ℝ) ≤ 4 * L := by
  have hsmall := (isLittleO_log_rpow_atTop (show 0 < (1 / 15 : ℝ) by norm_num)).bound
    (show 0 < 1 / (2 * (C + 1)) by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hsmall] with L hL hslog
  intro s J S R hs hJ hS hR
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  rw [Real.norm_eq_abs, abs_of_nonneg hlog, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hLp _)] at hslog
  have hslog' : Real.log L ≤ L ^ (1 / 15 : ℝ) / (2 * (C + 1)) := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hslog
  have hlogmul := (le_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp hslog'
  have hcoeff : C * Real.log L < L ^ (1 / 15 : ℝ) := by
    have hp := Real.rpow_pos_of_pos hLp (1 / 15 : ℝ)
    nlinarith
  have hT : (⌊L ^ (1 / 12 : ℝ)⌋₊ : ℝ) ≤ L ^ (1 / 12 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hLp.le _)
  have hTs : ((⌊L ^ (1 / 12 : ℝ)⌋₊ * s : ℕ) : ℝ) ≤ L ^ (11 / 60 : ℝ) := by
    push_cast
    calc
      _ ≤ L ^ (1 / 12 : ℝ) * L ^ (1 / 10 : ℝ) :=
        mul_le_mul hT hs (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hLp]; norm_num
  have hcover : ((⌊L ^ (1 / 12 : ℝ)⌋₊ * (s * J) : ℕ) : ℝ) < S := by
    calc
      _ = ((⌊L ^ (1 / 12 : ℝ)⌋₊ * s : ℕ) : ℝ) * J := by push_cast; ring
      _ ≤ L ^ (11 / 60 : ℝ) * (C * Real.log L) :=
        mul_le_mul hTs hJ (by positivity) (by positivity)
      _ < L ^ (11 / 60 : ℝ) * L ^ (1 / 15 : ℝ) :=
        mul_lt_mul_of_pos_left hcoeff (Real.rpow_pos_of_pos hLp _)
      _ = L ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hLp]; norm_num
      _ < S := hS
  refine ⟨by exact_mod_cast hcover, ?_⟩
  have hpow : L ^ (11 / 60 : ℝ) ≤ L := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (show (11 / 60 : ℝ) ≤ 1 by norm_num)
  push_cast at hTs ⊢
  linarith

end TwoPointCorrelations
end MWalksWitnessScaleParameters

section MBoundsTraceParameterBudget
namespace TwoPointCorrelations

open Filter

lemma eventually_trace_slot_budgets (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ k J M : ℕ,
      (k : ℝ) ≤ L → (J + M : ℕ) ≤ C * Real.log L →
      ((⌊L ^ (1 / 4 : ℝ)⌋₊ + 2 * k * J : ℕ) : ℝ) ≤
          (2 * C + 1) * L * Real.log L ∧
      ((2 * k * (J + M) : ℕ) : ℝ) + 1 ≤ L ^ 2 ∧
      ((2 * k : ℕ) : ℝ) + 1 ≤ L ^ 2 := by
  have hs := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).bound
    (show 0 < 1 / (4 * (C + 1)) by positivity)
  filter_upwards [eventually_ge_atTop (3 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1), hs] with L hL hlog hs
  intro k J M hk hJM
  have hLp : 0 < L := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log L),
    Real.norm_eq_abs, Real.rpow_one, abs_of_pos hLp] at hs
  have hs' : 4 * (C + 1) * Real.log L ≤ L := by
    have ht : Real.log L ≤ L / (4 * (C + 1)) := by
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using hs
    have ht' := (le_div_iff₀ (show 0 < 4 * (C + 1) by positivity)).mp ht
    nlinarith
  have hJ : (J : ℝ) ≤ C * Real.log L := by
    exact (show (J : ℝ) ≤ (J + M : ℕ) by exact_mod_cast Nat.le_add_right J M).trans hJM
  have hf : (⌊L ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤ L := by
    apply (Nat.floor_le (Real.rpow_nonneg hLp.le _)).trans
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L)
      (show (1 / 4 : ℝ) ≤ 1 by norm_num)
  have hprod : (2 * k * J : ℕ) ≤ 2 * L * (C * Real.log L) := by
    push_cast
    exact mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) hJ
      (by positivity) (by positivity)
  have hprod' : (2 * k * (J + M) : ℕ) ≤ 2 * L * (C * Real.log L) := by
    push_cast at hJM ⊢
    exact mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) hJM
      (by positivity) (by positivity)
  have hCL : C * Real.log L ≤ L / 4 := by nlinarith
  have hlogL : L ≤ L * Real.log L := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · push_cast
    nlinarith
  · have hm := mul_le_mul_of_nonneg_left hCL (show 0 ≤ 2 * L by positivity)
    nlinarith
  · push_cast
    nlinarith

lemma eventually_trace_witness_budgets (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      L / 2 ≤ (⌊L⌋₊ : ℝ) ∧ (⌊L⌋₊ : ℝ) ≤ L ∧
      0 < ⌊L ^ (1 / 10 : ℝ)⌋₊ ∧
      L ^ (1 / 10 : ℝ) / 2 ≤ (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) ∧
      0 < ⌊L ^ (1 / 12 : ℝ)⌋₊ ∧
      (⌊L ^ (1 / 12 : ℝ)⌋₊ : ℝ) ≤ 4 * L ∧
      8 * (⌊L ^ (1 / 12 : ℝ)⌋₊ / 8) ≤ ⌊L ^ (1 / 12 : ℝ)⌋₊ ∧
      L ^ (1 / 12 : ℝ) / 32 ≤ ((⌊L ^ (1 / 12 : ℝ)⌋₊ / 8 : ℕ) : ℝ) ∧
      ((⌊L ^ (1 / 12 : ℝ)⌋₊ / 8 : ℕ) : ℝ) ≤ L ∧
      ((2 * ⌊L⌋₊ + ⌊L ^ (1 / 12 : ℝ)⌋₊ * ⌊L ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) ≤ 4 * L ∧
      ∀ J S : ℕ, (J : ℝ) ≤ C * Real.log L → ⌊L ^ (1 / 4 : ℝ)⌋₊ < S →
        ⌊L ^ (1 / 12 : ℝ)⌋₊ * (⌊L ^ (1 / 10 : ℝ)⌋₊ * J) < S := by
  have hs := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually
    (eventually_ge_atTop 2)
  have hn := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 12 by norm_num)).eventually
    (eventually_ge_atTop 2)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hs, hn,
    eventually_singleton_floor_bounds, eventually_witness_cover_budget C hC] with
    L hL hs hn hfloor hcover
  have hLp : 0 < L := by linarith
  have hk : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hLp.le
  have hklo : L / 2 ≤ (⌊L⌋₊ : ℝ) := by
    have ht := Nat.lt_floor_add_one L
    linarith
  have hslo : L ^ (1 / 10 : ℝ) / 2 ≤ (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) := by
    have ht := Nat.lt_floor_add_one (L ^ (1 / 10 : ℝ))
    linarith
  have hspos : 0 < ⌊L ^ (1 / 10 : ℝ)⌋₊ := by
    have ht : (0 : ℝ) < (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) := by linarith
    exact_mod_cast ht
  have hnpos : 0 < ⌊L ^ (1 / 12 : ℝ)⌋₊ := by
    have ht := Nat.lt_floor_add_one (L ^ (1 / 12 : ℝ))
    have hp : (0 : ℝ) < (⌊L ^ (1 / 12 : ℝ)⌋₊ : ℝ) := by linarith
    exact_mod_cast hp
  have hnhi : (⌊L ^ (1 / 12 : ℝ)⌋₊ : ℝ) ≤ 4 * L := by
    have hp : L ^ (1 / 12 : ℝ) ≤ L := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L)
        (show (1 / 12 : ℝ) ≤ 1 by norm_num)
    have ht := Nat.floor_le (Real.rpow_nonneg hLp.le (1 / 12 : ℝ))
    linarith
  have hsbound := Nat.floor_le (Real.rpow_nonneg hLp.le (1 / 10 : ℝ))
  have hR : ((2 * ⌊L⌋₊ : ℕ) : ℝ) ≤ 2 * L := by push_cast; linarith
  have hD := (hcover ⌊L ^ (1 / 10 : ℝ)⌋₊ 0 (⌊L ^ (1 / 4 : ℝ)⌋₊ + 1)
    (2 * ⌊L⌋₊) hsbound (by simpa using mul_nonneg hC (Real.log_nonneg (by linarith)))
    (by simpa using Nat.lt_floor_add_one (L ^ (1 / 4 : ℝ))) hR).2
  refine ⟨hklo, hk, hspos, hslo, hnpos, hnhi, Nat.mul_div_le _ _,
    hfloor.1, hfloor.2, hD, ?_⟩
  intro J S hJ hS
  apply (hcover _ J S _ hsbound hJ _ hR).1
  exact (Nat.floor_lt (Real.rpow_nonneg hLp.le _)).mp hS

end TwoPointCorrelations
end MBoundsTraceParameterBudget

section MWalksWitnessRecordBudget
namespace TwoPointCorrelations

open Filter

def witnessRecordBudget (D J M n : ℕ) : ℕ := D * (J + M) + D + n

lemma witnessRecordBudget_length (D J M n : ℕ) : D ≤ witnessRecordBudget D J M n := by
  unfold witnessRecordBudget
  omega

lemma witnessRecordBudget_witnesses (D J M n : ℕ) : n ≤ witnessRecordBudget D J M n := by
  unfold witnessRecordBudget
  omega

lemma witnessRecordBudget_slots (D J M n r : ℕ) (hr : r ≤ D) :
    r * (J + M) ≤ witnessRecordBudget D J M n := by
  exact (Nat.mul_le_mul_right (J + M) hr).trans (by unfold witnessRecordBudget; omega)

lemma eventually_witnessRecordBudget (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ D J M n : ℕ,
      (D : ℝ) ≤ 4 * L → ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
      (n : ℝ) ≤ 4 * L → (witnessRecordBudget D J M n : ℝ) + 1 ≤ L ^ (2 : ℕ) := by
  have hsmall := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).bound
    (show 0 < 1 / (16 * (C + 1)) by positivity)
  filter_upwards [eventually_ge_atTop (64 : ℝ), hsmall] with L hL hlog
  intro D J M n hD hJM hn
  have hLp : 0 < L := by linarith
  have hlogpos : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg hlogpos, Real.norm_eq_abs,
    Real.rpow_one, abs_of_pos hLp] at hlog
  have hbudget : C * Real.log L ≤ L / 16 := by
    have hh : 16 * (C + 1) * Real.log L ≤ L := by
      have ht := hlog
      rw [one_div, inv_mul_eq_div] at ht
      simpa only [mul_comm] using
        (le_div_iff₀ (show 0 < 16 * (C + 1) by positivity)).mp ht
    nlinarith
  have hslots : (D : ℝ) * ((J + M : ℕ) : ℝ) ≤ L ^ (2 : ℕ) / 4 := by
    have hj : ((J + M : ℕ) : ℝ) ≤ L / 16 := hJM.trans hbudget
    have hm := mul_le_mul hD hj (Nat.cast_nonneg _) (by positivity : 0 ≤ 4 * L)
    nlinarith
  unfold witnessRecordBudget
  push_cast
  push_cast at hslots
  nlinarith

end TwoPointCorrelations
end MWalksWitnessRecordBudget

section MWalksWitnessSystemDecoding
namespace TwoPointCorrelations

structure PackedPrimeRelation (ι : Type*) where
  Term : Type
  [termFintype : Fintype Term]
  monomial : Term → PrimeMonomial ι

instance {ι : Type*} (R : PackedPrimeRelation ι) : Fintype R.Term := R.termFintype

namespace WitnessSystemData

variable {n N : ℕ} {ι : Type*} [DecidableEq ι]

abbrev selected (d : WitnessSystemData n N ι) (i : d.chosen) : ι := (d.slot i).1
abbrev control (d : WitnessSystemData n N ι) (i : d.chosen) : ι := (d.slot i).2.1
abbrev partner (d : WitnessSystemData n N ι) (i : d.chosen) : Fin n := (d.slot i).2.2.1
abbrev left (d : WitnessSystemData n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.1
abbrev right (d : WitnessSystemData n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.2.1
abbrev departure (d : WitnessSystemData n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.2.2.1
abbrev partnerDeparture (d : WitnessSystemData n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.2.2.2

def relation (d : WitnessSystemData n N ι) (main : LabeledPrimeWord ι)
    (word : Fin n → LabeledPrimeWord ι) (h : ℕ) (i : d.chosen) : PackedPrimeRelation ι :=
  if d.mode.val < 2 then {
    Term := Fin (word i).word.length
    termFintype := inferInstance
    monomial := (word i).intervalRelation h (d.left i) (d.right i) }
  else if d.mode.val = 2 then {
    Term := Fin main.word.length ⊕ (Fin (word i).word.length ⊕ Fin (word (d.partner i)).word.length)
    termFintype := inferInstance
    monomial := comparisonRelation main (word i) (word (d.partner i)) h
      (d.left i) (d.right i) (d.departure i) (d.partnerDeparture i) }
  else {
    Term := Fin main.word.length ⊕ (Fin (word (d.partner i)).word.length ⊕ Fin (word i).word.length)
    termFintype := inferInstance
    monomial := comparisonRelation main (word (d.partner i)) (word i) h
      (d.left i) (d.right i) (d.partnerDeparture i) (d.departure i) }

noncomputable abbrev chosenOrder (d : WitnessSystemData n N ι) : LinearOrder d.chosen :=
  if d.mode.val % 2 = 0 then inferInstance
  else (inferInstance : LinearOrder (OrderDual d.chosen))

def Triangular (d : WitnessSystemData n N ι) (main : LabeledPrimeWord ι)
    (word : Fin n → LabeledPrimeWord ι) (h : ℕ) : Prop :=
  (∀ i, d.control i ≠ d.selected i) ∧
    ∀ i j, @LT.lt d.chosen d.chosenOrder.toLT i j →
      d.selected j ∉ primeRelationSupport (d.relation main word h i).monomial ∧
        d.control i ≠ d.selected j

def Holds (d : WitnessSystemData n N ι) (main : LabeledPrimeWord ι)
    (word : Fin n → LabeledPrimeWord ι) (h : ℕ) (x : ι → ℤ) : Prop :=
  ∀ i, primeRelationEvent (d.relation main word h i).monomial (d.selected i) (d.control i) x

noncomputable def toSystem (d : WitnessSystemData n N ι) (main : LabeledPrimeWord ι)
    (word : Fin n → LabeledPrimeWord ι) (h : ℕ) (ht : d.Triangular main word h) :
    OrderedPrimeSystem ι where
  Index := d.chosen
  indexFintype := inferInstance
  indexOrder := d.chosenOrder
  Term i := (d.relation main word h i).Term
  termFintype i := (d.relation main word h i).termFintype
  relation i := (d.relation main word h i).monomial
  selected := d.selected
  control := d.control
  control_ne := ht.1
  triangular := ht.2

@[simp] lemma toSystem_size (d : WitnessSystemData n N ι) (main : LabeledPrimeWord ι)
    (word : Fin n → LabeledPrimeWord ι) (h : ℕ) (ht : d.Triangular main word h) :
    (d.toSystem main word h ht).size = d.chosen.card := by
  exact Fintype.card_coe d.chosen

@[simp] lemma toSystem_holds (d : WitnessSystemData n N ι) (main : LabeledPrimeWord ι)
    (word : Fin n → LabeledPrimeWord ι) (h : ℕ) (ht : d.Triangular main word h) (x : ι → ℤ) :
    (d.toSystem main word h ht).Holds x ↔ d.Holds main word h x := Iff.rfl

end WitnessSystemData

end TwoPointCorrelations
end MWalksWitnessSystemDecoding

section MWalksWitnessMetadata
namespace TwoPointCorrelations

open Finset

lemma internal_witness_metadata {n N h : ℕ} {ι : Type*} [DecidableEq ι]
    (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (R : Finset (Fin n)) (reverse : Bool)
    (selected control : R → ι) (left right : R → ℕ)
    (hleft : ∀ i, left i ≤ N) (hright : ∀ i, right i ≤ N)
    (hcontrol : ∀ i, control i ≠ selected i)
    (htriangular : ∀ i j : R, (if reverse then j.val < i.val else i.val < j.val) →
      selected j ∉ primeRelationSupport ((word i).intervalRelation h (left i) (right i)) ∧
        control i ≠ selected j)
    (value : ι → ℕ)
    (hholds : ∀ i : R, primeRelationEvent ((word i).intervalRelation h (left i) (right i))
      (selected i) (control i) (fun z => (value z : ℤ))) :
    ∃ d : WitnessSystemData n N ι, d.chosen = R ∧ d.Triangular main word h ∧
      d.Holds main word h (fun z => (value z : ℤ)) := by
  let d : WitnessSystemData n N ι := {
    mode := if reverse then 1 else 0
    chosen := R
    slot := fun i => (selected i, control i, i.val,
      ⟨left i, Nat.lt_succ_of_le (hleft i)⟩, ⟨right i, Nat.lt_succ_of_le (hright i)⟩, 0, 0) }
  refine ⟨d, rfl, ?_, ?_⟩
  · cases reverse <;> exact ⟨hcontrol, htriangular⟩
  · cases reverse <;> exact hholds

theorem witness_system_metadata {n K h s J N : ℕ} {supply : ℕ → ℕ → Prop}
    {ι : Type*} [DecidableEq ι]
    (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (value : ι → ℕ) (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hm : main.Realizes value) (hw : ∀ i, (word i).Realizes value)
    (mark : Fin n → ι) (attachment position : Fin n → ℕ)
    (hsize : 8 * K ≤ n)
    (hminimal : ∀ i, MinimalWord (ForwardProhibited h s supply) (word i).word)
    (hsq : ∀ i t, t ∈ (word i).word → Squarefree t.tuple)
    (hcard : ∀ i t, t ∈ (word i).word → t.tuple.primeFactors.card = J)
    (hsupport : ∀ i p j, TuplePrimeAt (word i).word p j →
      ¬p ∣ h ∧ ∀ t ∈ (word i).word, ¬p ∣ t.padding)
    (hmark : ∀ i, value (mark i) ∈ wordPrimeSupport (word i).word)
    (hprivate : ∀ i j, j ≠ i → value (mark i) ∉ wordPrimeSupport (word j).word)
    (horder : Monotone attachment) (hbound : ∀ i, attachment i ≤ main.word.length)
    (hmain : ∀ i v, TuplePrimeAt main.word (value (mark i)) v → v = position i)
    (hmainLength : main.word.length ≤ N) (hwordLength : ∀ i, (word i).word.length ≤ N)
    (x : ℤ) (hpositive : ∀ i, PositiveWord h (x + wordDisplacement h
      (main.word.take (attachment i))) (word i).word) :
    ∃ d : WitnessSystemData n N ι, K ≤ d.chosen.card ∧ d.Triangular main word h ∧
      d.Holds main word h (fun z => (value z : ℤ)) := by
  classical
  obtain ⟨R, hRK, hcase⟩ := select_witness_relations (fun i => (word i).word)
    (fun i => value (mark i)) attachment position hsize hminimal hsq hcard hsupport hmark hprivate
  rcases hcase with hbefore | hafter | hearlier | hlater
  · obtain ⟨active, _, hactive, hfresh⟩ := select_fresh_before_labels (fun i => (word i).word)
      R hsq hbefore
    obtain ⟨selected, control, left, right, _, _, hd, ht⟩ :=
      select_internal_relations (fun i : R => word i) h value hinj hprime
        (fun i => hw i) (fun i => hsq i) active hactive (fun i j hij => hfresh i j hij)
    obtain ⟨d, hR, htri, hholds⟩ := internal_witness_metadata main word R false selected control left right
      (fun i : R => (hd i).2.1.trans ((hd i).2.2.1.trans (hwordLength i)))
      (fun i : R => (hd i).2.2.1.trans (hwordLength i)) (fun i : R => (hd i).1)
      ht value (fun i : R => (hd i).2.2.2)
    exact ⟨d, by simpa only [hR] using hRK, htri, hholds⟩
  · obtain ⟨active, _, hactive, hfresh⟩ := select_fresh_after_labels (fun i => (word i).word)
      R hsq hafter
    obtain ⟨selected, control, left, right, _, _, hd, ht⟩ :=
      select_internal_relations (fun i : OrderDual R => word (OrderDual.ofDual i).val) h value hinj hprime
        (fun i => hw (OrderDual.ofDual i).val) (fun i => hsq (OrderDual.ofDual i).val)
        active hactive (fun i j hij => hfresh i j hij)
    obtain ⟨d, hR, htri, hholds⟩ := internal_witness_metadata main word R true selected control left right
      (fun i : R => (hd i).2.1.trans ((hd i).2.2.1.trans (hwordLength i)))
      (fun i : R => (hd i).2.2.1.trans (hwordLength i)) (fun i : R => (hd i).1)
      ht value (fun i : R => (hd i).2.2.2)
    exact ⟨d, by simpa only [hR] using hRK, htri, hholds⟩
  · have hdata (i : R) := (hearlier i i.property).2
    choose prime ri partner hpartner _ hocc hnonzero hshared using hdata
    have hpos (i : R) := (hearlier i i.property).1
    have hex (i : R) : ∃ rj, TuplePrimeAt (word (partner i)).word (prime i) rj :=
      (mem_wordPrimeSupport_iff _ _ (hsq (partner i))).mp (hshared i)
    choose rj hocc' using hex
    obtain ⟨control, hc, ht⟩ := select_earlier_comparison_relations main word value hinj hprime hm hw
      hsq mark attachment position horder hbound hprivate hmain x hpositive R partner hpartner
      ri rj prime hpos hocc hocc' hnonzero
    let d : WitnessSystemData n N ι := {
      mode := 2
      chosen := R
      slot := fun i => (mark i, control i, partner i,
        ⟨attachment (partner i), Nat.lt_succ_of_le ((hbound _).trans hmainLength)⟩,
        ⟨attachment i, Nat.lt_succ_of_le ((hbound _).trans hmainLength)⟩,
        ⟨ri i, Nat.lt_succ_of_le ((hocc i).index_lt.le.trans (hwordLength i))⟩,
        ⟨rj i, Nat.lt_succ_of_le ((hocc' i).index_lt.le.trans (hwordLength (partner i)))⟩) }
    refine ⟨d, hRK, ?_, ?_⟩
    · constructor
      · exact fun i => (hc i).2.1
      · intro i j hij
        apply ht i j
        with_unfolding_all exact hij
    · exact fun i => (hc i).2.2
  · have hdata (i : R) := (hlater i i.property).2
    choose prime ri partner hpartner _ hocc hnonzero hshared using hdata
    have hpos (i : R) := (hlater i i.property).1
    have hex (i : R) : ∃ rj, TuplePrimeAt (word (partner i)).word (prime i) rj :=
      (mem_wordPrimeSupport_iff _ _ (hsq (partner i))).mp (hshared i)
    choose rj hocc' using hex
    obtain ⟨control, hc, ht⟩ := select_later_comparison_relations main word value hinj hprime hm hw
      hsq mark attachment position horder hbound hprivate hmain x hpositive R partner hpartner
      ri rj prime hpos hocc hocc' hnonzero
    let d : WitnessSystemData n N ι := {
      mode := 3
      chosen := R
      slot := fun i => (mark i, control i, partner i,
        ⟨attachment i, Nat.lt_succ_of_le ((hbound _).trans hmainLength)⟩,
        ⟨attachment (partner i), Nat.lt_succ_of_le ((hbound _).trans hmainLength)⟩,
        ⟨ri i, Nat.lt_succ_of_le ((hocc i).index_lt.le.trans (hwordLength i))⟩,
        ⟨rj i, Nat.lt_succ_of_le ((hocc' i).index_lt.le.trans (hwordLength (partner i)))⟩) }
    refine ⟨d, hRK, ?_, ?_⟩
    · constructor
      · exact fun i => (hc i).2.1
      · intro i j hij
        apply ht i j
        with_unfolding_all exact hij
    · exact fun i => (hc i).2.2

end TwoPointCorrelations
end MWalksWitnessMetadata

section MWalksWitnessMetadataBounds
namespace TwoPointCorrelations

open Finset
open scoped Classical

private lemma nonnegative_cover_sum {A I : Type*} [Fintype A] [Fintype I]
    (weight : A → ℝ) (hw : ∀ x, 0 ≤ weight x)
    (E : A → Prop) (F : I → A → Prop) (hcover : ∀ x, E x → ∃ i, F i x) :
    (∑ x, if E x then weight x else 0) ≤
      ∑ i, ∑ x, if F i x then weight x else 0 := by
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases hx : E x
  · obtain ⟨i, hi⟩ := hcover x hx
    simp only [hx, ite_true]
    have hs := single_le_sum (f := fun i => if F i x then weight x else 0)
      (fun j _ => by split_ifs; exact hw x; exact le_rfl) (mem_univ i)
    simpa only [hi, ite_true] using hs
  · simp only [hx, ite_false]
    exact sum_nonneg (fun i _ => by split_ifs; exact hw x; exact le_rfl)

theorem witness_metadata_reciprocal_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n N K h : ℕ) (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hV : 1 ≤ primeHarmonicMass P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B)
    (hdelta : (H : ℝ)⁻¹ + (1 + Real.log B) / H ≤ 1) :
    (∑ x : ι → P, if ∃ d : WitnessSystemData n N ι,
      K ≤ d.chosen.card ∧ d.Triangular main word h ∧
        d.Holds main word h (integerPrimeAssignment Subtype.val x)
      then ∏ z, ((x z).val : ℝ)⁻¹ else 0) ≤
      (Fintype.card (WitnessSystemData n N ι) : ℝ) * primeHarmonicMass P ^ Fintype.card ι *
        ((H : ℝ)⁻¹ + (1 + Real.log B) / H) ^ K := by
  let D := {d : WitnessSystemData n N ι // K ≤ d.chosen.card ∧ d.Triangular main word h}
  let system (d : D) : OrderedPrimeSystem ι := d.val.toSystem main word h d.property.2
  have hcover (x : ι → P)
      (hx : ∃ d : WitnessSystemData n N ι, K ≤ d.chosen.card ∧ d.Triangular main word h ∧
        d.Holds main word h (integerPrimeAssignment Subtype.val x)) :
      ∃ d : D, (system d).Holds (integerPrimeAssignment Subtype.val x) := by
    obtain ⟨d, hd, ht, hh⟩ := hx
    exact ⟨⟨d, hd, ht⟩, hh⟩
  have hu := nonnegative_cover_sum (fun x : ι → P => ∏ z, ((x z).val : ℝ)⁻¹)
    (fun _ => by positivity) _
    (fun d : D => fun x : ι → P => (system d).Holds (integerPrimeAssignment Subtype.val x)) hcover
  have hs := singleton_family_bound system K
    (fun d => by simpa only [system, WitnessSystemData.toSystem_size] using d.property.1)
    P hP hV H B hH hB hlo hhi hdelta (fun _ => 1) (fun _ => by positivity)
  simp only [one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at hs
  refine le_trans ?_ (hs.trans ?_)
  · convert hu using 1
    apply sum_congr rfl
    intro x _
    split_ifs <;> rfl
  · have hc : Fintype.card D ≤ Fintype.card (WitnessSystemData n N ι) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hlog : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
    apply mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg (by linarith) _))
      (by positivity)

end TwoPointCorrelations
end MWalksWitnessMetadataBounds

section MWalksWordResampling
namespace TwoPointCorrelations

open Finset

namespace LabeledPrimeWord

variable {ι : Type*} [DecidableEq ι]

structure PatternEquiv (w v : LabeledPrimeWord ι) where
  index : Fin w.word.length ≃ Fin v.word.length
  index_val : ∀ i, (index i).val = i.val
  monomial : ∀ h i, v.monomial h (index i) = w.monomial h i

omit [DecidableEq ι] in
lemma PatternEquiv.interval {w v : LabeledPrimeWord ι} (e : PatternEquiv w v)
    (h a b : ℕ) (i : Fin w.word.length) :
    v.intervalRelation h a b (e.index i) = w.intervalRelation h a b i := by
  simp only [intervalRelation, e.index_val, e.monomial]

def resample (w : LabeledPrimeWord ι) (value : ι → ℕ) : LabeledPrimeWord ι where
  word := List.ofFn (fun i : Fin w.word.length =>
    ⟨(w.word[i.val]'i.isLt).forward, ∏ z ∈ w.labels i, value z,
      (w.word[i.val]'i.isLt).padding⟩)
  labels i := w.labels ⟨i.val, by simpa using i.isLt⟩

omit [DecidableEq ι] in
@[simp] lemma resample_length (w : LabeledPrimeWord ι) (value : ι → ℕ) :
    (w.resample value).word.length = w.word.length := by
  simp [resample]

omit [DecidableEq ι] in
lemma resample_realizes (w : LabeledPrimeWord ι) (value : ι → ℕ) :
    (w.resample value).Realizes value := by
  intro i
  simp [resample, List.getElem_ofFn]

def resamplePattern (w : LabeledPrimeWord ι) (value : ι → ℕ) :
    PatternEquiv w (w.resample value) where
  index := finCongr (w.resample_length value).symm
  index_val _ := rfl
  monomial h i := by
    simp only [monomial, resample, List.getElem_ofFn]
    rfl

end LabeledPrimeWord

variable {ι : Type*} [DecidableEq ι]

def comparisonIndexEquiv {main wi wj main' wi' wj' : LabeledPrimeWord ι}
    (hm : LabeledPrimeWord.PatternEquiv main main')
    (hi : LabeledPrimeWord.PatternEquiv wi wi')
    (hj : LabeledPrimeWord.PatternEquiv wj wj') :
    (Fin main.word.length ⊕ (Fin wi.word.length ⊕ Fin wj.word.length)) ≃
      (Fin main'.word.length ⊕ (Fin wi'.word.length ⊕ Fin wj'.word.length)) :=
  Equiv.sumCongr hm.index (Equiv.sumCongr hi.index hj.index)

lemma comparisonRelation_pattern {main wi wj main' wi' wj' : LabeledPrimeWord ι}
    (hm : LabeledPrimeWord.PatternEquiv main main')
    (hi : LabeledPrimeWord.PatternEquiv wi wi')
    (hj : LabeledPrimeWord.PatternEquiv wj wj') (h a b r s : ℕ)
    (i : Fin main.word.length ⊕ (Fin wi.word.length ⊕ Fin wj.word.length)) :
    comparisonRelation main' wi' wj' h a b r s (comparisonIndexEquiv hm hi hj i) =
      comparisonRelation main wi wj h a b r s i := by
  rcases i with i | i | i
  · exact hm.interval h a b i
  · exact hi.interval h 0 r i
  · change PrimeMonomial.mk (-(wj'.intervalRelation h 0 s (hj.index i)).coefficient)
        (wj'.intervalRelation h 0 s (hj.index i)).labels = _
    rw [hj.interval h 0 s i]
    rfl

namespace WitnessSystemData

variable {n N : ℕ}

theorem relationPattern (d : WitnessSystemData n N ι)
    {main main' : LabeledPrimeWord ι} {word word' : Fin n → LabeledPrimeWord ι}
    (hm : LabeledPrimeWord.PatternEquiv main main')
    (hw : ∀ i, LabeledPrimeWord.PatternEquiv (word i) (word' i)) (h : ℕ) (i : d.chosen) :
    (∃ e : (d.relation main word h i).Term ≃ (d.relation main' word' h i).Term,
      ∀ t, (d.relation main' word' h i).monomial (e t) = (d.relation main word h i).monomial t) := by
  rcases d with ⟨mode, chosen, slot⟩
  fin_cases mode
  · exact ⟨(hw i).index, fun t => (hw i).interval _ _ _ t⟩
  · exact ⟨(hw i).index, fun t => (hw i).interval _ _ _ t⟩
  · exact ⟨comparisonIndexEquiv hm (hw i) (hw (slot i).2.2.1),
      comparisonRelation_pattern hm (hw i) (hw (slot i).2.2.1) _ _ _ _ _⟩
  · exact ⟨comparisonIndexEquiv hm (hw (slot i).2.2.1) (hw i),
      comparisonRelation_pattern hm (hw (slot i).2.2.1) (hw i) _ _ _ _ _⟩

lemma holds_pattern (d : WitnessSystemData n N ι)
    {main main' : LabeledPrimeWord ι} {word word' : Fin n → LabeledPrimeWord ι}
    (hm : LabeledPrimeWord.PatternEquiv main main')
    (hw : ∀ i, LabeledPrimeWord.PatternEquiv (word i) (word' i)) (h : ℕ) (x : ι → ℤ) :
    d.Holds main' word' h x ↔ d.Holds main word h x := by
  unfold Holds
  apply forall_congr'
  intro i
  obtain ⟨e, he⟩ := d.relationPattern hm hw h i
  exact primeRelationEvent_reindex e _ _ he _ _ _

lemma triangular_pattern (d : WitnessSystemData n N ι)
    {main main' : LabeledPrimeWord ι} {word word' : Fin n → LabeledPrimeWord ι}
    (hm : LabeledPrimeWord.PatternEquiv main main')
    (hw : ∀ i, LabeledPrimeWord.PatternEquiv (word i) (word' i)) (h : ℕ) :
    d.Triangular main' word' h ↔ d.Triangular main word h := by
  have hs (i : d.chosen) : primeRelationSupport (d.relation main' word' h i).monomial =
      primeRelationSupport (d.relation main word h i).monomial := by
    obtain ⟨e, he⟩ := d.relationPattern hm hw h i
    exact primeRelationSupport_reindex e _ _ he
  simp only [Triangular, hs]

end WitnessSystemData

end TwoPointCorrelations
end MWalksWordResampling

section MBoundsBadWordRelations
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem ForwardProhibited.exists_active {h s J : ℕ} {supply : ℕ → ℕ → Prop}
    {w : List SignedStep} (hw : ForwardProhibited h s supply w)
    (hsq : ∀ a ∈ w, Squarefree a.tuple)
    (hcard : ∀ a ∈ w, a.tuple.primeFactors.card = J)
    (hsupport : ∀ p j, TuplePrimeAt w p j → ¬p ∣ h ∧ ∀ a ∈ w, ¬p ∣ a.padding) :
    ∃ z, ActivePrime h w z := by
  have hlen : 3 ≤ w.length := hw.1
  have hinter : TuplePrimeIntervals w := hw.2.2.2.2.1
  obtain ⟨z, hz, hzprev⟩ := adjacent_tuple_new_prime w J hsq hcard hw.2.2.2.1
    (w.length - 2) (by omega)
  have hlast : w.length - 2 + 1 = w.length - 1 := by omega
  have hzlast : TuplePrimeAt w z (w.length - 1) := hlast ▸ hz
  have hearly : ∀ i, i < w.length - 1 → ¬TuplePrimeAt w z i := by
    intro i hi hzi
    exact hzprev (hinter z i (w.length - 2) (w.length - 1)
      (by omega) (by omega) (by omega) hzi hzlast)
  refine ⟨z, hw.last_new_active hzlast hearly ?_⟩
  intro p i hp hi hnot
  apply word_prime_support hsupport p i ?_ hi hnot
  obtain ⟨j, hj⟩ := hp
  exact ⟨j, hj.index_lt, hj⟩

abbrev BadRelationCode (N : ℕ) (ι : Type*) := ι × ι × Fin (N + 1) × Fin (N + 1)

namespace BadRelationCode

variable {N : ℕ} {ι : Type*} [DecidableEq ι]

def Holds (d : BadRelationCode N ι) (w : LabeledPrimeWord ι) (h : ℕ) (x : ι → ℤ) : Prop :=
  d.2.1 ≠ d.1 ∧ primeRelationEvent (w.intervalRelation h d.2.2.1 d.2.2.2) d.1 d.2.1 x

def toSystem (d : BadRelationCode N ι) (w : LabeledPrimeWord ι) (h : ℕ)
    (hne : d.2.1 ≠ d.1) : OrderedPrimeSystem ι where
  Index := Fin 1
  Term _ := Fin w.word.length
  relation _ := w.intervalRelation h d.2.2.1 d.2.2.2
  selected _ := d.1
  control _ := d.2.1
  control_ne _ := hne
  triangular i j hij := by have hi := i.isLt; have hj := j.isLt; omega

lemma toSystem_size (d : BadRelationCode N ι) (w : LabeledPrimeWord ι) (h : ℕ)
    (hne : d.2.1 ≠ d.1) : (d.toSystem w h hne).size = 1 := by
  change Fintype.card (Fin 1) = 1
  exact Fintype.card_fin 1

end BadRelationCode

def ResampledProhibitedEvent {ι : Type*} [DecidableEq ι]
    (w : LabeledPrimeWord ι) (h s J : ℕ) (supply : ℕ → ℕ → Prop)
    (value : ι → ℕ) : Prop :=
  Function.Injective value ∧ (∀ i, (value i).Prime) ∧
  ForwardProhibited h s supply (w.resample value).word ∧
  (∀ a ∈ (w.resample value).word, Squarefree a.tuple) ∧
  (∀ a ∈ (w.resample value).word, a.tuple.primeFactors.card = J) ∧
  (∀ p j, TuplePrimeAt (w.resample value).word p j →
    ¬p ∣ h ∧ ∀ a ∈ (w.resample value).word, ¬p ∣ a.padding)

theorem resampled_prohibited_relation {ι : Type*} [DecidableEq ι]
    {h s J N : ℕ} {supply : ℕ → ℕ → Prop}
    (w : LabeledPrimeWord ι) (hN : w.word.length ≤ N) (value : ι → ℕ)
    (hevent : ResampledProhibitedEvent w h s J supply value) :
    ∃ d : BadRelationCode N ι, d.Holds w h (fun i => (value i : ℤ)) := by
  rcases hevent with ⟨hinj, hprime, hpro, hsq, hcard, hsupport⟩
  obtain ⟨z, hz⟩ := hpro.exists_active hsq hcard hsupport
  have hzseen : ∃ r, TuplePrimeAt (w.resample value).word z r := by
    by_contra! hn
    rcases hz with ⟨c, a, b, _, _, _, _, hnonzero⟩
    apply hnonzero
    have he : wordPrimeContribution h (w.resample value).word z a b = 0 := by
      unfold wordPrimeContribution
      simp only [hn, ite_false, sum_const_zero]
    rw [he]
    exact dvd_zero _
  obtain ⟨rz, hrz⟩ := hzseen
  obtain ⟨y, _, hy⟩ := (w.resample value).occurrence_has_label value hprime
    (w.resample_realizes value) z ⟨rz, hrz.index_lt⟩ hrz
  have hyactive : ActivePrime h (w.resample value).word (value y) := by simpa only [hy] using hz
  obtain ⟨control, a, b, hne, hab, hb, he⟩ := (w.resample value).active_relation h value
    hinj hprime (w.resample_realizes value) y hyactive
  have hbn : b ≤ N := hb.trans (by simpa only [LabeledPrimeWord.resample_length] using hN)
  refine ⟨⟨y, control, ⟨a, by omega⟩, ⟨b, by omega⟩⟩, hne, ?_⟩
  exact (primeRelationEvent_reindex (w.resamplePattern value).index _ _
    ((w.resamplePattern value).interval h a b) y control _).mp he

theorem bad_relation_reciprocal_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N h : ℕ) (w : LabeledPrimeWord ι)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hV : 1 ≤ primeHarmonicMass P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B) :
    (∑ x : ι → P, if ∃ d : BadRelationCode N ι,
      d.Holds w h (integerPrimeAssignment Subtype.val x)
      then ∏ i, ((x i).val : ℝ)⁻¹ else 0) ≤
      (Fintype.card ι ^ 2 * (N + 1) ^ 2 : ℕ) * primeHarmonicMass P ^ Fintype.card ι *
        ((H : ℝ)⁻¹ + (1 + Real.log B) / H) := by
  let D := {d : BadRelationCode N ι // d.2.1 ≠ d.1}
  have hone (d : D) :
      (∑ x : ι → P, if d.val.Holds w h (integerPrimeAssignment Subtype.val x)
        then ∏ i, ((x i).val : ℝ)⁻¹ else 0) ≤
      primeHarmonicMass P ^ Fintype.card ι * ((H : ℝ)⁻¹ + (1 + Real.log B) / H) := by
    have hs := (d.val.toSystem w h d.property).reciprocal_sum_bound P hP hV H B hH hB hlo hhi
    rw [BadRelationCode.toSystem_size, pow_one] at hs
    have he (x : ι → ℤ) : d.val.Holds w h x ↔ (d.val.toSystem w h d.property).Holds x := by
      constructor
      · intro hx _
        exact hx.2
      · intro hx
        exact ⟨d.property, hx (0 : Fin 1)⟩
    simpa only [he] using hs
  calc
    _ ≤ ∑ d : D, ∑ x : ι → P,
        if d.val.Holds w h (integerPrimeAssignment Subtype.val x)
          then ∏ i, ((x i).val : ℝ)⁻¹ else 0 := by
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      by_cases hx : ∃ d : BadRelationCode N ι, d.Holds w h (integerPrimeAssignment Subtype.val x)
      · rw [ite_eq_left hx]
        obtain ⟨d, hd⟩ := hx
        have hi := single_le_sum (f := fun d : D =>
          if d.val.Holds w h (integerPrimeAssignment Subtype.val x)
            then ∏ i, ((x i).val : ℝ)⁻¹ else 0)
          (fun _ _ => by split_ifs <;> positivity) (mem_univ (⟨d, hd.1⟩ : D))
        simpa only [ite_eq_left hd] using hi
      · rw [ite_eq_right hx]
        exact sum_nonneg (fun _ _ => by split_ifs <;> positivity)
    _ ≤ (Fintype.card D : ℝ) * (primeHarmonicMass P ^ Fintype.card ι *
        ((H : ℝ)⁻¹ + (1 + Real.log B) / H)) := by
      simpa only [sum_const, card_univ, nsmul_eq_mul] using
        (sum_le_sum (s := (univ : Finset D)) (fun d _ => hone d))
    _ ≤ _ := by
      have hc : Fintype.card D ≤ Fintype.card ι ^ 2 * (N + 1) ^ 2 := by
        apply (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq
        simp only [BadRelationCode, Fintype.card_prod, Fintype.card_fin]
        ring
      have hlog : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
      calc
        _ ≤ (Fintype.card ι ^ 2 * (N + 1) ^ 2 : ℕ) *
            (primeHarmonicMass P ^ Fintype.card ι * ((H : ℝ)⁻¹ + (1 + Real.log B) / H)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
        _ = _ := by ring

theorem resampled_prohibited_reciprocal_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s J : ℕ} {supply : ℕ → ℕ → Prop}
    (N h : ℕ) (w : LabeledPrimeWord ι) (hN : w.word.length ≤ N)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hV : 1 ≤ primeHarmonicMass P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B) :
    (∑ x : ι → P, if ResampledProhibitedEvent w h s J supply (fun i => (x i).val)
      then ∏ i, ((x i).val : ℝ)⁻¹ else 0) ≤
      (Fintype.card ι ^ 2 * (N + 1) ^ 2 : ℕ) * primeHarmonicMass P ^ Fintype.card ι *
        ((H : ℝ)⁻¹ + (1 + Real.log B) / H) := by
  apply le_trans _ (bad_relation_reciprocal_bound N h w P hP hV H B hH hB hlo hhi)
  apply sum_le_sum
  intro x _
  by_cases he : ResampledProhibitedEvent w h s J supply (fun i => (x i).val)
  · have hd : ∃ d : BadRelationCode N ι, d.Holds w h (integerPrimeAssignment Subtype.val x) :=
      resampled_prohibited_relation w hN (fun i => (x i).val) he
    rw [ite_eq_left he, ite_eq_left hd]
  · rw [ite_eq_right he]
    split_ifs <;> positivity

end TwoPointCorrelations
end MBoundsBadWordRelations

section MBoundsLabeledWordSegments
namespace TwoPointCorrelations
namespace LabeledPrimeWord

variable {ι : Type*} [DecidableEq ι]

def segment (w : LabeledPrimeWord ι) (a n : ℕ) : LabeledPrimeWord ι where
  word := (w.word.drop a).take n
  labels i := w.labels ⟨a + i.val, by
    have hi : i.val < min n (w.word.length - a) := by
      simpa only [List.length_take, List.length_drop] using i.isLt
    have := (lt_min_iff.mp hi).2
    omega⟩

omit [DecidableEq ι] in
@[simp] lemma segment_length (w : LabeledPrimeWord ι) (a n : ℕ) :
    (w.segment a n).word.length = min n (w.word.length - a) := by
  simp only [segment, List.length_take, List.length_drop]

omit [DecidableEq ι] in
lemma segment_resample_word (w : LabeledPrimeWord ι) (a n : ℕ) (value : ι → ℕ) :
    ((w.segment a n).resample value).word = ((w.resample value).word.drop a).take n := by
  apply List.ext_getElem
  · simp only [resample_length, segment_length, List.length_take, List.length_drop]
  · intro i hi hj
    have hi' : i < ((w.word.drop a).take n).length := by
      simpa only [resample_length, segment] using hi
    have hj' : a + i < w.word.length := by
      have ht : i < min n (w.word.length - a) := by
        simpa only [List.length_take, List.length_drop] using hi'
      have := (lt_min_iff.mp ht).2
      omega
    rw [List.getElem_take, List.getElem_drop]
    simp only [resample, List.getElem_ofFn]
    change (⟨(((w.word.drop a).take n)[i]'hi').forward,
      ∏ z ∈ w.labels ⟨a + i, hj'⟩, value z,
      (((w.word.drop a).take n)[i]'hi').padding⟩ : SignedStep) =
      ⟨(w.word[a + i]'hj').forward, ∏ z ∈ w.labels ⟨a + i, hj'⟩, value z,
        (w.word[a + i]'hj').padding⟩
    simp only [List.getElem_take, List.getElem_drop]

omit [DecidableEq ι] in
lemma segment_realizes (w : LabeledPrimeWord ι) (a n : ℕ) (value : ι → ℕ)
    (hw : w.Realizes value) : (w.segment a n).Realizes value := by
  intro i
  simp only [segment, List.getElem_take, List.getElem_drop]
  exact hw ⟨a + i.val, by
    have hi : i.val < min n (w.word.length - a) := by
      simpa only [segment_length] using i.isLt
    have := (lt_min_iff.mp hi).2
    omega⟩

end LabeledPrimeWord
end TwoPointCorrelations
end MBoundsLabeledWordSegments

section MBoundsPrimeSlotClasses
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace CrudeWordCode

variable {R N : ℕ}

def recordedSlots (c : CrudeWordCode R N R) (i : Fin R) (b : Bool) : Finset (Fin N) :=
  univ.filter (fun j => c.2.2.1 j = i ∧ c.2.2.2 j = b)

def KindConsistent (c : CrudeWordCode R N R) : Prop :=
  ∀ j, c.2.2.2 (c.2.1 j) = c.2.2.2 j

def RowInjective (c : CrudeWordCode R N R) : Prop :=
  ∀ i b, Set.InjOn c.2.1 (c.recordedSlots i b)

def tupleClasses (c : CrudeWordCode R N R) : Finset c.usedClasses :=
  univ.filter (fun z => c.2.2.2 z.val = false)

def tupleLabels (c : CrudeWordCode R N R) (i : Fin R) : Finset c.tupleClasses :=
  ((c.recordedSlots i false).image c.classAt).subtype (fun z => z ∈ c.tupleClasses)

lemma classAt_mem_tupleClasses (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (j : Fin N) (hj : c.2.2.2 j = false) : c.classAt j ∈ c.tupleClasses := by
  simp only [tupleClasses, mem_filter, mem_univ, true_and, classAt]
  exact (hc j).trans hj

lemma classAt_notMem_tupleClasses (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (j : Fin N) (hj : c.2.2.2 j = true) : c.classAt j ∉ c.tupleClasses := by
  simp only [tupleClasses, mem_filter, mem_univ, true_and, classAt]
  rw [hc j, hj]
  decide

lemma tuple_product (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (hi : c.RowInjective) (i : Fin R) (a : c.tupleClasses → ℕ)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ) :
    (∏ j ∈ c.recordedSlots i false,
      joinCoordinates c.tupleClasses a b (c.classAt j)) =
        ∏ z ∈ c.tupleLabels i, a z := by
  let f (j : Fin N) (hj : j ∈ c.recordedSlots i false) : c.tupleClasses :=
    ⟨c.classAt j, c.classAt_mem_tupleClasses hc j (mem_filter.mp hj).2.2⟩
  apply prod_bij f
  · intro j hj
    exact mem_subtype.mpr (mem_image.mpr ⟨j, hj, rfl⟩)
  · intro j hj k hk he
    exact hi i false hj hk (congrArg (fun z : c.tupleClasses => z.val.val) he)
  · intro z hz
    obtain ⟨j, hj, he⟩ := mem_image.mp (mem_subtype.mp hz)
    exact ⟨j, hj, Subtype.ext he⟩
  · intro j hj
    exact joinCoordinates_mem c.tupleClasses a b (f j hj)

lemma padding_product (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (i : Fin R) (a a' : c.tupleClasses → ℕ)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ) :
    (∏ j ∈ c.recordedSlots i true, joinCoordinates c.tupleClasses a b (c.classAt j)) =
      ∏ j ∈ c.recordedSlots i true, joinCoordinates c.tupleClasses a' b (c.classAt j) := by
  apply prod_congr rfl
  intro j hj
  have hn := c.classAt_notMem_tupleClasses hc j (mem_filter.mp hj).2.2
  simp only [joinCoordinates, hn, dite_false]

def labeledWord (c : CrudeWordCode R N R)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ) : LabeledPrimeWord c.tupleClasses where
  word := c.numericalWord (joinCoordinates c.tupleClasses (fun _ => 1) b)
  labels i := c.tupleLabels ⟨i.val, by
    exact lt_of_lt_of_eq i.isLt (numericalWord_length c _)⟩

lemma labeledWord_length (c : CrudeWordCode R N R)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ) :
    (c.labeledWord b).word.length = R := c.numericalWord_length _

theorem labeledWord_resample (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (hi : c.RowInjective) (a : c.tupleClasses → ℕ)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ) :
    ((c.labeledWord b).resample a).word =
      c.numericalWord (joinCoordinates c.tupleClasses a b) := by
  apply List.ext_getElem
  · rw [LabeledPrimeWord.resample_length, labeledWord_length, numericalWord_length]
  · intro i hi₁ hi₂
    have hiR : i < R := by simpa only [numericalWord_length] using hi₂
    let j : Fin R := ⟨i, hiR⟩
    have hp := c.padding_product hc j (fun _ => 1) a b
    have ht := c.tuple_product hc hi j a b
    have hf := c.numericalWord_get (joinCoordinates c.tupleClasses (fun _ => 1) b) j
    simp only [LabeledPrimeWord.resample, List.getElem_ofFn, labeledWord]
    rw [c.numericalWord_get _ j]
    congr 1
    · exact congrArg SignedStep.forward hf
    · exact ht.symm
    · exact (congrArg SignedStep.padding hf).trans hp

end CrudeWordCode

end TwoPointCorrelations
end MBoundsPrimeSlotClasses

section MBoundsActualSlotClasses
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace PrimeSlotData

variable {R N : ℕ}

lemma code_value_injective (a : PrimeSlotData R N) :
    Function.Injective (fun z : a.code.usedClasses => a.prime z.val) := by
  intro z t h
  obtain ⟨i, _, hi⟩ := mem_image.mp z.property
  obtain ⟨j, _, hj⟩ := mem_image.mp t.property
  apply Subtype.ext
  rw [← hi, ← hj]
  apply (a.code_class_eq_iff i j).mpr
  have he : a.prime (a.code.2.1 i) = a.prime (a.code.2.1 j) := by
    simpa only [hi, hj] using h
  exact (a.code_class_prime i).symm.trans (he.trans
    (a.code_class_prime j))

lemma code_value_image (a : PrimeSlotData R N) :
    (univ.image (fun z : a.code.usedClasses => a.prime z.val)) = univ.image a.prime := by
  ext p
  constructor
  · rintro hp
    obtain ⟨z, _, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨z.val, mem_univ _, rfl⟩
  · rintro hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨a.code.classAt i, mem_univ _, a.code_class_prime i⟩

lemma code_kindConsistent (a : PrimeSlotData R N)
    (hk : ∀ i j, a.prime i = a.prime j → a.isPadding i = a.isPadding j) :
    a.code.KindConsistent := by
  intro j
  exact hk _ _ (a.code_class_prime j)

lemma code_rowInjective (a : PrimeSlotData R N)
    (hi : ∀ i j, a.row i = a.row j → a.isPadding i = a.isPadding j →
      a.prime i = a.prime j → i = j) : a.code.RowInjective := by
  intro r b i hi' j hj' he
  have hir := (mem_filter.mp hi').2
  have hjr := (mem_filter.mp hj').2
  exact hi i j (hir.1.trans hjr.1.symm) (hir.2.trans hjr.2.symm)
    ((a.code_class_eq_iff i j).mp he)

end PrimeSlotData

variable {R : ℕ}

lemma actualSlot_eq_of_data (w : Fin R → SignedStep) (s t : ActualPrimeSlot w)
    (hr : s.1 = t.1) (hk : actualSlotKind w s = actualSlotKind w t)
    (hp : actualSlotPrime w s = actualSlotPrime w t) : s = t := by
  rcases s with ⟨i, p | p⟩ <;> rcases t with ⟨j, q | q⟩ <;> cases hr
  · congr 2
    exact Subtype.ext hp
  · cases hk
  · cases hk
  · congr 2
    exact Subtype.ext hp

lemma actualSlot_kind_of_prime (w : Fin R → SignedStep)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors)
    (s t : ActualPrimeSlot w) (hp : actualSlotPrime w s = actualSlotPrime w t) :
    actualSlotKind w s = actualSlotKind w t := by
  rcases s with ⟨i, p | p⟩ <;> rcases t with ⟨j, q | q⟩
  · rfl
  · change p.val = q.val at hp
    exact False.elim ((disjoint_left.mp (hd i j)) p.property
      (by simpa only [hp] using q.property))
  · change p.val = q.val at hp
    exact False.elim ((disjoint_left.mp (hd j i)) q.property
      (by simpa only [← hp] using p.property))
  · rfl

theorem actualPrimeSlotData_code_kindConsistent (w : Fin R → SignedStep)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) :
    (actualPrimeSlotData w).code.KindConsistent := by
  apply PrimeSlotData.code_kindConsistent
  intro i j hp
  exact actualSlot_kind_of_prime w hd _ _ hp

theorem actualPrimeSlotData_code_rowInjective (w : Fin R → SignedStep) :
    (actualPrimeSlotData w).code.RowInjective := by
  apply PrimeSlotData.code_rowInjective
  intro i j hr hk hp
  apply (actualPrimeSlotEquiv w).symm.injective
  exact actualSlot_eq_of_data w _ _ hr hk hp

end TwoPointCorrelations
end MBoundsActualSlotClasses

end DyadicChowlaOai007

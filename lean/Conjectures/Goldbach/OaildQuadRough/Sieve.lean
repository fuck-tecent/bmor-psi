import Mathlib
import Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMass

/- The lower sieve below is adapted from the Goldbach-Proofs contributors'
   Iwaniec1978WeightedSieveP2QuadraticN2Plus1, Apache-2.0, at
   https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/6a5afbc3e91f795c2e3acdd93068a8091989ff57
   We sift to x^(8/15), use s = 9/4 on both Rosser weights and keep
   just the positive lower mass. This gives a margin over the fourth
   root without the weighted subtraction for two almost-prime factors. -/
namespace Conjectures.Goldbach.OaildQuadRough_aux

open Finset Filter
open scoped BigOperators Classical
open Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMassAux
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.RedAForcedClass
open Dyadic2k.RI
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

noncomputable section

def alphaQ : ℝ := 8 / 15

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
lemma sift_block : ∃ X₁ : ℕ, ∀ x : ℕ, X₁ ≤ x → Even x →
    ∃ k ∈ Finset.Ioc (x / 2) x, ∀ p : ℕ, p.Prime → p ∣ 4 * k ^ 2 + 1 →
      ⌊(x : ℝ) ^ (8 / 15 : ℝ)⌋₊ ≤ p := by
  have hApos := suzukiLowerSieveAmplitude_pos
  obtain ⟨cV, hcV, hV_lo⟩ := quadEvenProduct_ge_inv_log
  obtain ⟨CM, hCM, hMert⟩ := quadEvenDensity_mertens_interval
  obtain ⟨Csq, hCsq, hSqTail⟩ := Conjectures.QuadraticPrimes.SieveSquareTail
  -- Fix Brun presieve parameter `ε_brun = 1 / 100000`
  let ε_brun : ℝ := 1 / 100000
  have hε_brun : 0 < ε_brun := by norm_num [ε_brun]
  obtain ⟨L_brun, hBrun⟩ := quadBrun_presieve hε_brun
  obtain ⟨R_rosser, hR_eq⟩ : ∃ R : ℕ, R = 6000 * (L_brun + 1) := ⟨_, rfl⟩
  have hR_pos : 0 < R_rosser := by rw [hR_eq]; positivity
  let b_rosser : ℝ := 1 / (R_rosser : ℝ)
  have hb_pos : 0 < b_rosser := by dsimp [b_rosser]; positivity
  have hR_ceil : ⌈1 / b_rosser⌉₊ ≤ R_rosser := by
    dsimp [b_rosser]; rw [one_div_one_div, Nat.ceil_natCast]
  obtain ⟨Ccost, hCcost, hCost_dyadic⟩ := rosserWholeCost_dyadic R_rosser
  have hBil := even_bilinear_remainder_bound (1 + R_rosser + 1)
  -- Suzuki lower and upper error margins (scaled by `suzukiLowerSieveAmplitude`)
  let ε_lo : ℝ := suzukiLowerSieveAmplitude / 100000
  let ε_up : ℝ := suzukiLowerSieveAmplitude / 100000
  have hε_lo : 0 < ε_lo := by dsimp [ε_lo]; positivity
  have hε_up : 0 < ε_up := by dsimp [ε_up]; positivity
  have hRosLo := quadEvenSieve_lower_density (s := 9 / 4) (by norm_num) hε_lo
  have hRosUp := quadEvenSieve_upper_density hε_up
  -- Assemble all `∀ᶠ x : ℕ in atTop` conditions
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have htD_lo : Tendsto (fun x : ℕ => ⌈(x : ℝ) ^ richertTheta⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num [richertTheta] : (0 : ℝ) < richertTheta)).comp hcast)
  have hRosLo_x := htD_lo.eventually hRosLo
  have hRosUp_x := htD_lo.eventually hRosUp
  -- Pick final constant `c₀`
  let c₀ : ℝ := (1 / 1000) * cV * suzukiLowerSieveAmplitude
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hEv := block_semiprime_thresholds 0 L_brun R_rosser hR_eq CM Csq Ccost c₀ hCM hCsq hCcost hc₀
  -- Extract the threshold `X₁`
  have hAll : ∀ᶠ x : ℕ in atTop,
      (∀ (c : ℕ → ℝ) (cost : ℝ), 0 ≤ cost →
        RealBilinearExpansion (Finset.Ioc 0 (⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊ * ⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊))
          c ⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊ ⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊ (1 + R_rosser + 1) cost →
        |∑ d ∈ Finset.Ioc 0 (⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊ * ⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊), c d * evenError (x : ℝ) d| ≤
          cost * (x : ℝ) ^ (1 - 1 / 20000 : ℝ)) ∧
      (∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 0 < rho p) →
        (∀ p ∈ P, p < ⌈((⌈(x : ℝ) ^ richertTheta⌉₊ : ℕ) : ℝ) ^ (1 / (9 / 4 : ℝ))⌉₊) →
        quadEvenProduct P * (suzukiContinuousLowerFactor (9 / 4) - ε_lo) ≤
          quadEvenMass ⌈(x : ℝ) ^ richertTheta⌉₊ (rosserArithmeticWeight P ⌈(x : ℝ) ^ richertTheta⌉₊ false)) ∧
      (∀ s : ℝ, 3 / 2 ≤ s → s ≤ 4 → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 0 < rho p) →
        (∀ p ∈ P, p < ⌈((⌈(x : ℝ) ^ richertTheta⌉₊ : ℕ) : ℝ) ^ (1 / s)⌉₊) →
        quadEvenMass ⌈(x : ℝ) ^ richertTheta⌉₊ (rosserArithmeticWeight P ⌈(x : ℝ) ^ richertTheta⌉₊ true) ≤
          quadEvenProduct P * (suzukiContinuousUpperFactor s + ε_up)) ∧
      (2 * 0 + 1000 ≤ x ∧
        3 ≤ ⌊(x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1)))⌋₊ ∧
        230 ≤ ⌊(x : ℝ) ^ richertAlpha⌋₊ ∧
        ((⌊(x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1)))⌋₊ : ℝ) ^ (8 * ((L_brun : ℝ) + 1))) ≤
          (⌊(x : ℝ) ^ (1 / 200 : ℝ)⌋₊ : ℝ) ∧
        ((2 : ℝ) ^ (R_rosser + 2) * (x : ℝ) ^ (1205 / 1000 : ℝ) * 2) ≤
          ((⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊ : ℝ) * (⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊ : ℝ)) ∧
        (((2 ^ (Nat.log 2 (x ^ 2) + 1) : ℕ) : ℝ) ^ b_rosser ≤ (⌊(x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1)))⌋₊ : ℝ)) ∧
        (x : ℝ) ^ (2 * richertAlpha) ≤ (x : ℝ) ^ richertTheta ∧
        (x : ℝ) ^ (1 / 200 : ℝ) * (x : ℝ) ^ richertBeta ≤ (⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊ : ℝ) ∧
        Real.log ((5 * x ^ 2 : ℕ) : ℝ) / Real.log ((⌊(x : ℝ) ^ richertBeta⌋₊ : ℝ)) ≤ 2 / richertBeta + 1 / 200 ∧
        CM / Real.log ((⌊(x : ℝ) ^ richertAlpha⌋₊ : ℝ)) ≤ 1 / 100000 ∧
        ((200 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) *
            (x : ℝ) ^ (1 - 1 / 20000 : ℝ) +
          Csq * ((x : ℝ) / ((⌊(x : ℝ) ^ richertAlpha⌋₊ - 1 : ℕ) : ℝ) + (x : ℝ) ^ (2 / 3 : ℝ))) ≤
          c₀ * (x : ℝ) / Real.log (x : ℝ)) := by
    filter_upwards [hBil, hRosLo_x, hRosUp_x, hEv] with x a b c e
    exact ⟨a, b, c, e⟩
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hAll
  refine ⟨max X₁ 1000, fun x hx hxev => ?_⟩
  obtain ⟨hBil_x, hRLo_x, hRUp_x,
    _hK_le, hz0_3, hz_old, hBrun_bud, hLev_AB, hb_z0, _hhead, huB_A, _hlam, _hMert, hErr_tot⟩ :=
    hX₁ x ((le_max_left X₁ 1000).trans hx)
  have hx1000 : 1000 ≤ x := (le_max_right X₁ 1000).trans hx
  have hxpos : 0 < x := by omega
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hx0 : (0 : ℝ) < (x : ℝ) := by linarith only [hx1]
  set A := ⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊
  set B := ⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊
  set U := ⌊(x : ℝ) ^ (1 / 200 : ℝ)⌋₊
  set z₀ := ⌊(x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1)))⌋₊
  set z := ⌊(x : ℝ) ^ alphaQ⌋₊
  have hz_230 : 230 ≤ z := hz_old.trans (Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [richertAlpha, alphaQ])))
  have hhead_x : (x : ℝ) ^ (2 * alphaQ) ≤ (x : ℝ) ^ richertTheta :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [richertTheta,alphaQ])
  set D_lo := ⌈(x : ℝ) ^ richertTheta⌉₊
  set N_dyad := 2 ^ (Nat.log 2 (x ^ 2) + 1)
  have hCost_bd : (∑ r : Fin (R_rosser + 1), rosserExpansionCost N_dyad r.val) ≤
      Ccost * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2) := by
    simpa [N_dyad] using hCost_dyadic (Nat.log 2 (x ^ 2) + 1)
  have hCost_nn : 0 ≤ ∑ r : Fin (R_rosser + 1), rosserExpansionCost N_dyad r.val := by
    apply Finset.sum_nonneg; intro r _
    unfold rosserExpansionCost
    have hlog : 0 ≤ Real.log (rosserGridModulus N_dyad r.val : ℝ) :=
      Real.log_nonneg (by exact_mod_cast NeZero.pos (rosserGridModulus N_dyad r.val))
    positivity
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ (2 * (x : ℝ)) ^ (24 / 100 : ℝ) := Real.one_le_rpow (by linarith only [hx1]) (by norm_num)
    exact Nat.le_floor this
  have hN_ge_x2 : x ^ 2 ≤ N_dyad := (Nat.lt_pow_succ_log_self (by decide) (x ^ 2)).le
  -- Obtain Brun presieve weights `sL, sU` on `P_small = quadPrimesBelow z₀`
  obtain ⟨sL, sU, hsL_ps, hsU_ps, hs_supp, hs_abs, hs_pt, hs_aL, hs_aU, hs_V, hs_LU⟩ :=
    hBrun z₀ U hz0_3 hBrun_bud
  set P_small := quadPrimesBelow z₀
  set Q_large := quadPrimesIco z₀ z
  have hz0_le_z : z₀ ≤ z := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by
    have h1 : 1 / (2000 * ((L_brun : ℝ) + 1)) ≤ 1 / 2000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) L_brun])
    exact h1.trans (by norm_num [alphaQ])))
  have hPQ_disj : Disjoint P_small Q_large := Finset.disjoint_left.mpr fun p h1 h2 => by
    have := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1; omega
  have hPQ_union : P_small ∪ Q_large = quadPrimesBelow z := by
    ext p
    simp only [Finset.mem_union, P_small, Q_large, quadPrimesBelow, quadPrimesIco,
      Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩)
      · exact ⟨h1.trans_le hz0_le_z, h2⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hlt : p < z₀
      · exact Or.inl ⟨hlt, h2⟩
      · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
  have hQ_hp : ∀ p ∈ Q_large, p.Prime ∧ 2 < p ∧ 0 < rho p := fun p h => (Finset.mem_filter.mp h).2
  have hQ_odd : ∀ p ∈ Q_large, p.Prime ∧ Odd p := fun p h =>
    ⟨(hQ_hp p h).1, Nat.odd_iff.mpr ((hQ_hp p h).1.eq_two_or_odd.resolve_left (by have := (hQ_hp p h).2.1; omega))⟩
  have hV_split : quadEvenProduct (quadPrimesBelow z) = quadEvenProduct P_small * quadEvenProduct Q_large := by
    unfold quadEvenProduct; rw [← hPQ_union, Finset.prod_union hPQ_disj]
  have hVz_ge : cV / Real.log (x : ℝ) ≤ quadEvenProduct (quadPrimesBelow z) := by
    have hz_le_x : (z : ℝ) ≤ (x : ℝ) := (Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [alphaQ])).trans_eq (Real.rpow_one _))
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    have hlog_le : Real.log (z : ℝ) ≤ Real.log (x : ℝ) := Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) hz_le_x
    exact (div_le_div_of_nonneg_left hcV.le hlogz_pos hlog_le).trans (hV_lo z (by omega))
  have hVz_pos : 0 < quadEvenProduct (quadPrimesBelow z) :=
    lt_of_lt_of_le (div_pos hcV (Real.log_pos (by exact_mod_cast (show 1 < x by omega)))) hVz_ge
  -- Pointwise equivalence between `roughSet` and `sieveSetIndicator (P_small ∪ Q_large) (Fq k)`
  set roughSet := (Finset.Ioc (x / 2) x).filter (fun k => ∀ p : ℕ, p.Prime → p ∣ Fq k → z ≤ p)
  have hrough_ind : ∀ k ∈ Finset.Ioc (x / 2) x,
      sieveSetIndicator (P_small ∪ Q_large) (Fq k) = if k ∈ roughSet then 1 else 0 := by
    intro k hk
    rw [hPQ_union]; unfold sieveSetIndicator
    have hiff : (∀ p ∈ quadPrimesBelow z, ¬ p ∣ Fq k) ↔ k ∈ roughSet := by
      simp only [roughSet, quadPrimesBelow, Finset.mem_filter, Finset.mem_range, hk, true_and]
      constructor
      · intro h p hp hdvd; by_contra hlt; push Not at hlt
        exact h p ⟨hlt, hp, rho_pos_of_dvd_Fq hp hdvd⟩ hdvd
      · intro h p ⟨hlt, hp, _, _⟩ hdvd; exact absurd (h p hp hdvd) (by omega)
    by_cases h : k ∈ roughSet
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  let w (k : ℕ) : ℝ := (fixedWindow (((2 * k : ℕ) : ℝ) / (x : ℝ))).re
  have hw_unit : ∀ k, 0 ≤ w k ∧ w k ≤ 1 := fun k => fixedWindow_re_mem_unit _
  -- Step 1: Lower bound on `∑ k ∈ roughSet, w k`
  set lL := rosserArithmeticWeight Q_large D_lo false
  set lU := rosserArithmeticWeight Q_large D_lo true
  set c_lo := presievedLower sL sU lL lU
  have hDlo_ge2 : 2 ≤ D_lo := by
    have h1 : (2 : ℝ) ≤ (x : ℝ) ^ richertTheta :=
      (by exact_mod_cast (show 2 ≤ x by omega) : (2 : ℝ) ≤ (x : ℝ)).trans
        ((Real.rpow_one (x : ℝ)).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [richertTheta])))
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hDlo_le_N : D_lo ≤ N_dyad := by
    have h1 : (x : ℝ) ^ richertTheta ≤ (x : ℝ) ^ (2 : ℕ) - 1 := by
      have hsq : (x : ℝ) ^ richertTheta ≤ (x : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [richertTheta])
      have h2 : (x : ℝ) ^ (3 / 2 : ℝ) + 1 ≤ (x : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast]; push_cast
        have hx4 : (2 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
          have hx4_ge : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 4 ≤ x by omega)
          have h4 : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
              show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
          exact h4.le.trans (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 4) hx4_ge (by norm_num))
        have hm : 2 * (x : ℝ) ^ (3 / 2 : ℝ) ≤ (x : ℝ) ^ (2 : ℝ) := by
          calc 2 * (x : ℝ) ^ (3 / 2 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right hx4 (by positivity)
            _ = (x : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_add hx0]; congr 1; norm_num
        have hge1 : (1 : ℝ) ≤ (x : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
        linarith only [hm, hge1]
      linarith only [hsq, h2]
    have h2 : D_lo ≤ x ^ 2 := by
      have h2R : (D_lo : ℝ) ≤ ((x ^ 2 : ℕ) : ℝ) := by
        push_cast
        linarith only [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (x : ℝ) ^ richertTheta), h1]
      exact_mod_cast h2R
    exact h2.trans hN_ge_x2
  have hU_le_A : U ≤ A := by
    have h1 : (x : ℝ) ^ (1 / 200 : ℝ) ≤ (x : ℝ) ^ (1 / 200 : ℝ) * (x : ℝ) ^ richertBeta :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 (by norm_num [richertBeta]))
    exact_mod_cast (Nat.floor_le (by positivity)).trans (h1.trans huB_A)
  have hUDlo_le_AB : U * (2 ^ (R_rosser + 2) * D_lo) ≤ A * B := by
    have hDlo_le : (D_lo : ℝ) ≤ 2 * (x : ℝ) ^ richertTheta := by
      have h1 : (1 : ℝ) ≤ (x : ℝ) ^ richertTheta := Real.one_le_rpow hx1 (by norm_num [richertTheta])
      linarith only [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (x : ℝ) ^ richertTheta), h1]
    have hU_le : (U : ℝ) ≤ (x : ℝ) ^ (1 / 200 : ℝ) := Nat.floor_le (by positivity)
    have hR : ((U * (2 ^ (R_rosser + 2) * D_lo) : ℕ) : ℝ) ≤ ((A * B : ℕ) : ℝ) := by
      push_cast
      calc (U : ℝ) * ((2 : ℝ) ^ (R_rosser + 2) * (D_lo : ℝ))
          ≤ (x : ℝ) ^ (1 / 200 : ℝ) * ((2 : ℝ) ^ (R_rosser + 2) * (2 * (x : ℝ) ^ richertTheta)) := by gcongr
        _ = (2 : ℝ) ^ (R_rosser + 2) * ((x : ℝ) ^ (1 / 200 : ℝ) * (x : ℝ) ^ richertTheta) * 2 := by ring
        _ = (2 : ℝ) ^ (R_rosser + 2) * (x : ℝ) ^ (1205 / 1000 : ℝ) * 2 := by
            rw [← Real.rpow_add hx0]; congr 3; norm_num [richertTheta]
        _ ≤ (A : ℝ) * (B : ℝ) := hLev_AB
    exact_mod_cast hR
  have hUDlo_le_AB' : U * D_lo ≤ A * B :=
    (Nat.mul_le_mul_left U (Nat.le_mul_of_pos_left D_lo (by positivity))).trans hUDlo_le_AB
  have hQ_N : ∀ p ∈ Q_large, p.Prime ∧ (N_dyad : ℝ) ^ b_rosser ≤ (p : ℝ) ∧ p ≤ N_dyad := fun p hp => by
    have hpI := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
    refine ⟨(hQ_hp p hp).1, hb_z0.trans (by exact_mod_cast hpI.1), ?_⟩
    have hz_le_x : z ≤ x := by
      have : (z : ℝ) ≤ (x : ℝ) := (Nat.floor_le (by positivity)).trans
        ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [alphaQ])).trans_eq (Real.rpow_one _))
      exact_mod_cast this
    exact (hpI.2.le.trans hz_le_x).trans ((Nat.le_self_pow (by decide) x).trans hN_ge_x2)
  have hQ_head : ∀ p ∈ Q_large, p ^ 2 ≤ D_lo := fun p hp => by
    have hp_lt : (p : ℝ) ≤ (x : ℝ) ^ alphaQ :=
      (Nat.cast_le.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2.le).trans (Nat.floor_le (by positivity))
    have hp2 : ((p ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) ^ richertTheta := by
      rw [Nat.cast_pow]
      calc (p : ℝ) ^ 2 ≤ ((x : ℝ) ^ alphaQ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hp_lt 2
        _ = (x : ℝ) ^ (2 * alphaQ) := by rw [← Real.rpow_natCast ((x : ℝ) ^ alphaQ) 2, ← Real.rpow_mul hx0.le, mul_comm]; push_cast; rfl
        _ ≤ (x : ℝ) ^ richertTheta := hhead_x
    exact_mod_cast hp2.trans (Nat.le_ceil _)
  have hLower_sum :
      (fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude * (1 / 100) -
        (3 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) ≤
      ∑ k ∈ roughSet, w k := by
    have hpt_lo : ∑ k ∈ Finset.Ioc (x / 2) x, w k * divisorSum c_lo (Fq k) ≤ ∑ k ∈ roughSet, w k := by
      calc ∑ k ∈ Finset.Ioc (x / 2) x, w k * divisorSum c_lo (Fq k)
          ≤ ∑ k ∈ Finset.Ioc (x / 2) x, w k * sieveSetIndicator (P_small ∪ Q_large) (Fq k) := by
            apply Finset.sum_le_sum; intro k _
            apply mul_le_mul_of_nonneg_left _ (hw_unit k).1
            exact (presievedRosser_pointwise hPQ_disj sL sU lL lU hsL_ps hsU_ps
              (fun n hn => (rosserArithmeticWeight_support Q_large D_lo false hQ_odd hn).2.2.2)
              (fun n hn => (rosserArithmeticWeight_support Q_large D_lo true hQ_odd hn).2.2.2)
              (Fq_pos k).ne' (hs_pt (Fq k) (Fq_pos k).ne')
              (rosser_divisor_sum_sandwich Q_large D_lo (Fq_pos k).ne'
                (fun p h => (hQ_hp p h).1)
                (fun p h => lt_of_lt_of_le (by have := (hQ_hp p h).2.1; nlinarith) (hQ_head p h))
                (by omega))).1
        _ = ∑ k ∈ Finset.Ioc (x / 2) x, if k ∈ roughSet then w k else 0 := by
            apply Finset.sum_congr rfl; intro k hk; rw [hrough_ind k hk]; split_ifs <;> ring
        _ = ∑ k ∈ roughSet, w k := by
            rw [← Finset.sum_filter]; apply Finset.sum_congr _ (fun _ _ => rfl)
            ext k; simp only [Finset.mem_filter, roughSet]; tauto
    have hclo_supp : ∀ n, ¬ (Odd n ∧ n ≤ A * B) → c_lo n = 0 := fun n hn =>
      (presievedRosser_support sL sU lL lU hUDlo_le_AB' (fun m hm => (hs_supp m hm).1) (fun m hm => (hs_supp m hm).2)
        (fun m hm => by by_contra h; exact hm ⟨(rosserArithmeticWeight_support Q_large D_lo false hQ_odd h).2.1,
          (rosserArithmeticWeight_support Q_large D_lo false hQ_odd h).2.2.1.le⟩)
        (fun m hm => by by_contra h; exact hm ⟨(rosserArithmeticWeight_support Q_large D_lo true hQ_odd h).2.1,
          (rosserArithmeticWeight_support Q_large D_lo true hQ_odd h).2.2.1.le⟩) n hn).1
    have hEq_lo := weighted_divisorSum_eq_main_add_error (D := A * B) hxpos hxev c_lo hclo_supp
    -- Main term bound for `c_lo`
    have hmass_lo := (presievedRosser_quadEvenMass hPQ_disj sL sU lL lU hsL_ps hsU_ps
      (fun n hn => (rosserArithmeticWeight_support Q_large D_lo false hQ_odd hn).2.2.2)
      (fun n hn => (rosserArithmeticWeight_support Q_large D_lo true hQ_odd hn).2.2.2) hUDlo_le_AB'
      (fun m hm => (hs_supp m hm).1) (fun m hm => (hs_supp m hm).2)
      (fun m hm => by by_contra h; exact hm ⟨(rosserArithmeticWeight_support Q_large D_lo false hQ_odd h).2.1,
        (rosserArithmeticWeight_support Q_large D_lo false hQ_odd h).2.2.1.le⟩)
      (fun m hm => by by_contra h; exact hm ⟨(rosserArithmeticWeight_support Q_large D_lo true hQ_odd h).2.1,
        (rosserArithmeticWeight_support Q_large D_lo true hQ_odd h).2.2.1.le⟩)).1
    have hcut_lo : ∀ p ∈ Q_large, p < ⌈(D_lo : ℝ) ^ (1 / (9 / 4 : ℝ))⌉₊ := fun p hp => by
      have hpz : p < z := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
      have hz_le : z ≤ ⌈(D_lo : ℝ) ^ (1 / (9 / 4 : ℝ))⌉₊ := by
        have h1 : (z : ℝ) ≤ (x : ℝ) ^ alphaQ := Nat.floor_le (by positivity)
        have h2 : (x : ℝ) ^ alphaQ = ((x : ℝ) ^ richertTheta) ^ (1 / (9 / 4 : ℝ)) := by
          rw [← Real.rpow_mul hx0.le]; congr 1; norm_num [alphaQ, richertTheta]
        have h3 : ((x : ℝ) ^ richertTheta) ^ (1 / (9 / 4 : ℝ)) ≤ (D_lo : ℝ) ^ (1 / (9 / 4 : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) (by norm_num)
        exact_mod_cast (h1.trans (h2.le.trans h3)).trans (Nat.le_ceil _)
      exact hpz.trans_le hz_le
    have hbL := hRLo_x Q_large hQ_hp hcut_lo
    have hbU := hRUp_x (9 / 4) (by norm_num) (by norm_num) Q_large hQ_hp hcut_lo
    have hf_val : suzukiLowerSieveAmplitude * (12 / 1000) < suzukiContinuousLowerFactor (9 / 4) := by
      rw [suzuki_lower_first_interval (by norm_num) (by norm_num), mul_div_assoc]
      refine mul_lt_mul_of_pos_left ?_ hApos
      have hlog := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 9 / 4 - 1 by norm_num)
      norm_num at hlog ⊢
      linarith only [hlog]
    have hF_val : suzukiContinuousUpperFactor (9 / 4) + ε_up ≤ suzukiLowerSieveAmplitude := by
      rw [suzuki_upper_first_interval (by norm_num) (by norm_num)]
      dsimp [ε_up]; linarith only [hApos]
    have hVP_nn : 0 ≤ quadEvenProduct P_small := Finset.prod_nonneg fun p h => by
      have hp := (Finset.mem_filter.mp h).2
      linarith only [quadEvenDensity_prime_le_two_fifths hp.1 hp.2.1]
    have hVQ_nn : 0 ≤ quadEvenProduct Q_large := Finset.prod_nonneg fun p h => by
      linarith only [quadEvenDensity_prime_le_two_fifths (hQ_hp p h).1 (hQ_hp p h).2.1]
    have hexp_eb : Real.exp ε_brun ≤ 1 + 1 / 5000 := by
      have h1 := Real.add_one_le_exp (-ε_brun)
      have h2 : 1 - ε_brun ≤ Real.exp (-ε_brun) := by linarith only [h1]
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos ε_brun).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
      dsimp [ε_brun] at h3 ⊢; linarith only [h3]
    have hdens_lo := (presievedRosser_density_bounds hVP_nn hVQ_nn
      (show 0 ≤ suzukiLowerSieveAmplitude * (11 / 1000) by positivity) hApos.le
      hs_aL hs_aU hs_V hs_LU
      (le_trans (mul_le_mul_of_nonneg_left (by dsimp [ε_lo]; linarith only [hf_val, hApos]) hVQ_nn) hbL)
      (hbU.trans (mul_le_mul_of_nonneg_left hF_val hVQ_nn))).1
    rw [← hmass_lo, ← hV_split] at hdens_lo
    have hmass_lo_bd : quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude * (1 / 100) ≤
        quadEvenMass (A * B) c_lo := by
      refine (mul_le_mul_of_nonneg_left ?_ hVz_pos.le).trans (hdens_lo.trans_eq rfl) |> fun h => by
        rw [mul_assoc]; exact h
      have herr_eb : Real.exp ε_brun - 1 + ε_brun * Real.exp ε_brun ≤ 1 / 1000 := by
        dsimp [ε_brun]; linarith only [hexp_eb]
      nlinarith only [herr_eb, hApos]
    -- Bilinear remainder bound for `c_lo = sU * lL + (sL - sU) * lU`
    have hseed_bd1 : ∀ n, |sU n| ≤ (n.divisors.card : ℝ) ^ (1 : ℕ) := fun n => by
      by_cases hn : n = 0
      · subst hn; simp
      · have h1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩⟩
        rw [pow_one]; exact (hs_abs n).2.trans h1
    have hseed_bd2 : ∀ n, |((sL - sU) n : ℝ)| ≤ (2 : ℝ) * (n.divisors.card : ℝ) ^ (1 : ℕ) := fun n => by
      by_cases hn : n = 0
      · subst hn; simp
      · have h1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩⟩
        rw [pow_one]
        change |sL n - sU n| ≤ 2 * (n.divisors.card : ℝ)
        have htri := abs_sub (sL n) (sU n)
        linarith only [htri, (hs_abs n).1, (hs_abs n).2, h1]
    have hexp1 := seeded_rosser_real_split (N := N_dyad) (D := D_lo) (R := R_rosser) (A := A) (B := B)
      (u := U) (J := 1) hb_pos hDlo_ge2 hDlo_le_N hR_ceil false Q_large hQ_N (fun _ => hQ_head)
      hUDlo_le_AB sU (Finset.Ioc 0 (A * B)) hU_le_A hB1
      (fun n hn => (hs_supp n (fun h => by omega)).2) hseed_bd1
    let halfDiff : ArithmeticFunction ℝ := ⟨fun n => (sL n - sU n) / 2, by simp⟩
    have hexp2_half := seeded_rosser_real_split (N := N_dyad) (D := D_lo) (R := R_rosser) (A := A) (B := B)
      (u := U) (J := 1) hb_pos hDlo_ge2 hDlo_le_N hR_ceil true Q_large hQ_N (fun h => by cases h)
      hUDlo_le_AB halfDiff (Finset.Ioc 0 (A * B)) hU_le_A hB1
      (fun n hn => by dsimp [halfDiff]; rw [(hs_supp n (fun h => by omega)).1, (hs_supp n (fun h => by omega)).2]; norm_num)
      (fun n => by
        by_cases hn : n = 0
        · subst hn; simp [halfDiff]
        · have h1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩⟩
          change |(sL n - sU n) / 2| ≤ (n.divisors.card : ℝ) ^ (1 : ℕ)
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), pow_one]
          have htri := abs_sub (sL n) (sU n)
          linarith only [htri, (hs_abs n).1, (hs_abs n).2, h1])
    have hexp2 : RealBilinearExpansion (Finset.Ioc 0 (A * B)) (↑((sL - sU) * lU) : ℕ → ℝ) A B (1 + R_rosser + 1)
        (2 * ∑ r : Fin (R_rosser + 1), rosserExpansionCost N_dyad r.val) := by
      have hsc := hexp2_half.scale 2
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsc
      refine hsc.congr fun n _ => ?_
      change ((sL - sU) * lU) n = 2 * (halfDiff * lU) n
      simp only [ArithmeticFunction.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d _
      change (sL d.1 - sU d.1) * lU d.2 = 2 * ((sL d.1 - sU d.1) / 2 * lU d.2); ring
    have hexp_clo : RealBilinearExpansion (Finset.Ioc 0 (A * B)) (↑c_lo : ℕ → ℝ) A B (1 + R_rosser + 1)
        (3 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) := by
      have hadd := hexp1.add hexp2
      have hcost3 : (∑ r : Fin (R_rosser + 1), rosserExpansionCost N_dyad r.val) +
          2 * (∑ r : Fin (R_rosser + 1), rosserExpansionCost N_dyad r.val) ≤
          3 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2) := by
        have hnn : 0 ≤ (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2) := by positivity
        nlinarith only [hCost_bd, hnn]
      refine (hadd.cost_mono hcost3).congr fun n _ => ?_
      change c_lo n = (sU * lL) n + ((sL - sU) * lU) n
      rfl
    have herr_lo := hBil_x (↑c_lo : ℕ → ℝ) _ (by positivity) hexp_clo
    have hmain_lo : (fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude * (1 / 100) ≤
        (fixedIntegral * (x : ℝ) / 2) * quadEvenMass (A * B) c_lo := by
      have hfi : 0 ≤ fixedIntegral * (x : ℝ) / 2 := by have := fixedIntegral_bounds.1; positivity
      calc _ = (fixedIntegral * (x : ℝ) / 2) * (quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude * (1 / 100)) := by ring
        _ ≤ (fixedIntegral * (x : ℝ) / 2) * quadEvenMass (A * B) c_lo := mul_le_mul_of_nonneg_left hmass_lo_bd hfi
    have habs_lo := (neg_le_of_abs_le herr_lo)
    linarith only [hpt_lo, hEq_lo, hmain_lo, habs_lo]
  have hmain :
      2 * c₀ * (x : ℝ) / Real.log (x : ℝ) ≤
      (fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) *
        suzukiLowerSieveAmplitude * (1 / 100) := by
    rw [show (fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) *
          suzukiLowerSieveAmplitude * (1 / 100) =
        (fixedIntegral / 2) * (1 / 100) * (x : ℝ) * quadEvenProduct (quadPrimesBelow z) *
          suzukiLowerSieveAmplitude by ring]
    have hfi : (1 / 4 : ℝ) ≤ fixedIntegral / 2 := by linarith only [fixedIntegral_bounds.1]
    have h1 : (1 / 400 : ℝ) * (x : ℝ) * (cV / Real.log (x : ℝ)) * suzukiLowerSieveAmplitude ≤
        (fixedIntegral / 2) * (1 / 100) * (x : ℝ) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude := by
      have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
      have hmul1 : (1 / 400 : ℝ) * (x : ℝ) ≤ (fixedIntegral / 2) * (1 / 100) * (x : ℝ) := by nlinarith only [hfi, hx0]
      have hmul2 : ((1 / 400 : ℝ) * (x : ℝ)) * (cV / Real.log (x : ℝ)) ≤
          ((fixedIntegral / 2) * (1 / 100) * (x : ℝ)) * quadEvenProduct (quadPrimesBelow z) :=
        mul_le_mul hmul1 hVz_ge (div_nonneg hcV.le hlogx_pos.le) (by positivity)
      exact mul_le_mul_of_nonneg_right hmul2 hApos.le
    refine le_trans ?_ h1
    dsimp [c₀]
    have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have hnn : 0 < cV * suzukiLowerSieveAmplitude * ((x : ℝ) / Real.log (x : ℝ)) := by positivity
    rw [show 2 * (1 / 1000 * cV * suzukiLowerSieveAmplitude) * (x : ℝ) / Real.log (x : ℝ) =
          (2 / 1000) * (cV * suzukiLowerSieveAmplitude * ((x : ℝ) / Real.log (x : ℝ))) by ring,
        show (1 / 400 : ℝ) * (x : ℝ) * (cV / Real.log (x : ℝ)) * suzukiLowerSieveAmplitude =
          (1 / 400) * (cV * suzukiLowerSieveAmplitude * ((x : ℝ) / Real.log (x : ℝ))) by ring]
    linarith only [hnn]
  rw [mul_assoc (2 : ℝ) c₀, mul_div_assoc (2 : ℝ)] at hmain
  have herr :
      (3 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) ≤
      c₀ * (x : ℝ) / Real.log (x : ℝ) := by
    have hnn : 0 ≤ (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) := by positivity
    have hsq_nn : 0 ≤ Csq * ((x : ℝ) / ((⌊(x : ℝ) ^ richertAlpha⌋₊ - 1 : ℕ) : ℝ) +
          (x : ℝ) ^ (2 / 3 : ℝ)) := by positivity
    linarith only [hErr_tot, hnn, hsq_nn]
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hpos : 0 < c₀ * (x : ℝ) / Real.log (x : ℝ) := by positivity
  have hsum : 0 < ∑ k ∈ roughSet, w k := by linarith only [hmain, hLower_sum, herr, hpos]
  have hne : roughSet.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
    exact lt_irrefl _ hsum
  obtain ⟨k, hk⟩ := hne
  exact ⟨k, (Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2⟩

end
end Conjectures.Goldbach.OaildQuadRough_aux

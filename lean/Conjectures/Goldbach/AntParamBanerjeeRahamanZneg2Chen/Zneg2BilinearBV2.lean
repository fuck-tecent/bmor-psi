import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Arithmetic
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Characters
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2LargeSieve
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2PNT
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2LFunctions
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Siegel
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2SiegelWalfisz
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2BilinearBV1

namespace Zneg2Chen

open scoped BigOperators
open Finset Complex Real Classical

noncomputable section

/-! ### Section 4: Fine-box decomposition of `gShiftedBilinSum` -/

def gBoxM (M_max G : ℕ) (R : ℝ) (j : ℕ) : Finset ZInt :=
  (gPrimaryBall (M_max / G)).filter (fun m' => R ^ j ≤ (gnorm m' : ℝ) ∧ (gnorm m' : ℝ) < R ^ (j + 1))

def gBoxK (K_max H Y : ℕ) (R : ℝ) (j : ℕ) : Finset ZInt :=
  gPrimaryBall (min (K_max / H) ⌊(Y : ℝ) / R ^ (j + 1)⌋₊)

private def gBoxBoundaryPairs (X M_max K_max : ℕ) (g h : ZInt) (R : ℝ) (J : ℕ) :
    Finset (ZInt × ZInt) :=
  let G := gnorm g
  let H := gnorm h
  let Y := X / (G * H)
  (gPrimaryBall (M_max / G) ×ˢ gPrimaryBall (K_max / H)).filter fun p =>
    gnorm p.1 * gnorm p.2 ≤ Y ∧
      ¬ ∃ j ∈ Finset.range J, p.1 ∈ gBoxM M_max G R j ∧ p.2 ∈ gBoxK K_max H Y R j

def gBoundaryCoeff (X M_max K_max : ℕ) (α β : ZInt → ℂ)
    (g h : ZInt) (R : ℝ) (J : ℕ) (z' : ZInt) : ℂ :=
  ∑ p ∈ (gBoxBoundaryPairs X M_max K_max g h R J).filter (fun p => primary (p.1 * p.2) = z'),
    α (primary (g * p.1)) * β (primary (h * p.2))

lemma gShiftedBilinSum_split {X M_max K_max : ℕ} {α β : ZInt → ℂ}
    {g h : ZInt} (hg : IsPrimary g) (hh : IsPrimary h)
    {c : ZInt} {χ : GaussianChar c} (he : IsEvenChar χ)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (J : ℕ) (hJ : ((X / (gnorm g * gnorm h) : ℕ) : ℝ) < (1 + Δ) ^ J) :
    let G := gnorm g
    let H := gnorm h
    let Y := X / (G * H)
    let R := 1 + Δ
    gShiftedBilinSum X M_max K_max α β g h χ =
      (∑ j ∈ Finset.range J,
        (∑ m' ∈ gBoxM M_max G R j, α (primary (g * m')) * gCharEval χ m') *
        (∑ k' ∈ gBoxK K_max H Y R j, β (primary (h * k')) * gCharEval χ k')) +
      ∑ z' ∈ (gPrimaryBall Y).filter (fun z' => (Y : ℝ) / R < (gnorm z' : ℝ)),
        gBoundaryCoeff X M_max K_max α β g h R J z' * gCharEval χ z' := by
  intro G H Y R
  have hGpos : 0 < G := (gnorm_pos_iff g).2 (isPrimary_ne_zero hg)
  have hHpos : 0 < H := (gnorm_pos_iff h).2 (isPrimary_ne_zero hh)
  have hGHpos : 0 < G * H := Nat.mul_pos hGpos hHpos
  have hR1 : 1 < R := by dsimp only [R]; linarith only [hΔ]
  have hR0 : 0 < R := by linarith only [hR1]
  -- Rewrite gShiftedBilinSum over product pairs (m', k') with gnorm m' * gnorm k' ≤ Y
  have hcond_iff : ∀ m' k' : ZInt,
      G * gnorm m' * (H * gnorm k') ≤ X ↔ gnorm m' * gnorm k' ≤ Y := by
    intro m' k'
    rw [show G * gnorm m' * (H * gnorm k') = (gnorm m' * gnorm k') * (G * H) by ring]
    exact (Nat.le_div_iff_mul_le hGHpos).symm
  let AllPairs := (gPrimaryBall (M_max / G) ×ˢ gPrimaryBall (K_max / H)).filter
    (fun p => gnorm p.1 * gnorm p.2 ≤ Y)
  have hsh_eq : gShiftedBilinSum X M_max K_max α β g h χ =
      ∑ p ∈ AllPairs, α (primary (g * p.1)) * β (primary (h * p.2)) * gCharEval χ p.1 * gCharEval χ p.2 := by
    unfold gShiftedBilinSum
    have hcond_iff' : ∀ m' k' : ZInt,
        gnorm g * gnorm m' * (gnorm h * gnorm k') ≤ X ↔ gnorm m' * gnorm k' ≤ Y := hcond_iff
    simp_rw [hcond_iff']
    rw [Finset.sum_sigma']
    have hfilt : AllPairs = ((gPrimaryBall (M_max / G)).sigma
        (fun m' => (gPrimaryBall (K_max / H)).filter (fun k' => gnorm m' * gnorm k' ≤ Y))).map
          ⟨fun x => (x.1, x.2), fun x1 x2 h => by cases x1; cases x2; simp only [Prod.mk.injEq] at h; rw [h.1, h.2]⟩ := by
      ext ⟨m', k'⟩
      simp only [AllPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_map, Finset.mem_sigma]
      constructor
      · rintro ⟨⟨hm, hk⟩, hle⟩
        exact ⟨Sigma.mk m' k', ⟨hm, hk, hle⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨hm, hk, hle⟩, heq⟩
        cases heq
        exact ⟨⟨hm, hk⟩, hle⟩
    rw [hfilt, Finset.sum_map]
    rfl
  -- Disjoint union of separated boxes inside AllPairs
  let SepPairs := (Finset.range J).biUnion fun j => gBoxM M_max G R j ×ˢ gBoxK K_max H Y R j
  have hdisj : Set.PairwiseDisjoint (Finset.range J : Set ℕ)
      (fun j => gBoxM M_max G R j ×ˢ gBoxK K_max H Y R j) := by
    intro j1 _ j2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hm1 := (Finset.mem_filter.1 (Finset.mem_product.1 hp1).1).2
    have hm2 := (Finset.mem_filter.1 (Finset.mem_product.1 hp2).1).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : R ^ (j1 + 1) ≤ R ^ j2 := pow_le_pow_right₀ hR1.le hlt
      linarith only [hm1.2, hm2.1, hpow]
    · have hpow : R ^ (j2 + 1) ≤ R ^ j1 := pow_le_pow_right₀ hR1.le hgt
      linarith only [hm2.2, hm1.1, hpow]
  have hSep_sub : SepPairs ⊆ AllPairs := by
    intro p hp
    rcases Finset.mem_biUnion.1 hp with ⟨j, _, hpj⟩
    rcases Finset.mem_product.1 hpj with ⟨hmj, hkj⟩
    rcases Finset.mem_filter.1 hmj with ⟨hmB, _, hm_lt⟩
    rcases mem_gPrimaryBall.1 hkj with ⟨hkp, hk_le⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hmB, mem_gPrimaryBall.2 ⟨hkp, hk_le.trans (min_le_left _ _)⟩⟩, ?_⟩
    have hk_fl : (gnorm p.2 : ℝ) ≤ (Y : ℝ) / R ^ (j + 1) :=
      (by exact_mod_cast hk_le.trans (min_le_right _ _) : (gnorm p.2 : ℝ) ≤ (⌊(Y : ℝ) / R ^ (j + 1)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hprod_r : (gnorm p.1 : ℝ) * (gnorm p.2 : ℝ) ≤ (Y : ℝ) := by
      calc (gnorm p.1 : ℝ) * (gnorm p.2 : ℝ)
          ≤ R ^ (j + 1) * ((Y : ℝ) / R ^ (j + 1)) :=
            mul_le_mul hm_lt.le hk_fl (Nat.cast_nonneg _) (by positivity)
        _ = (Y : ℝ) := mul_div_cancel₀ _ (pow_pos hR0 _).ne'
    exact_mod_cast hprod_r
  have hBdry_eq : AllPairs \ SepPairs = gBoxBoundaryPairs X M_max K_max g h R J := by
    ext p
    simp only [Finset.mem_sdiff, AllPairs, SepPairs, gBoxBoundaryPairs, Finset.mem_filter,
      Finset.mem_biUnion, Finset.mem_product]
    constructor
    · rintro ⟨⟨hp, hle⟩, hnot⟩
      exact ⟨hp, hle, hnot⟩
    · rintro ⟨hp, hle, hnot⟩
      exact ⟨⟨hp, hle⟩, hnot⟩
  have hSep_sum : ∑ p ∈ SepPairs, α (primary (g * p.1)) * β (primary (h * p.2)) * gCharEval χ p.1 * gCharEval χ p.2 =
      ∑ j ∈ Finset.range J,
        (∑ m' ∈ gBoxM M_max G R j, α (primary (g * m')) * gCharEval χ m') *
        (∑ k' ∈ gBoxK K_max H Y R j, β (primary (h * k')) * gCharEval χ k') := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => by ring
  -- Every boundary pair p has primary (p.1 * p.2) ∈ Ann_{Y, Δ}
  have hBdry_maps : ∀ p ∈ gBoxBoundaryPairs X M_max K_max g h R J,
      primary (p.1 * p.2) ∈ (gPrimaryBall Y).filter (fun z' => (Y : ℝ) / R < (gnorm z' : ℝ)) := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hprod, hleY, hnot⟩
    rcases Finset.mem_product.1 hprod with ⟨hmB, hkB⟩
    rcases mem_gPrimaryBall.1 hmB with ⟨hmp, _⟩
    rcases mem_gPrimaryBall.1 hkB with ⟨hkp, hkK⟩
    have hm0 := isPrimary_ne_zero hmp
    have hk0 := isPrimary_ne_zero hkp
    have hgn_m : 1 ≤ gnorm p.1 := (gnorm_pos_iff p.1).2 hm0
    have hgn_k : 1 ≤ gnorm p.2 := (gnorm_pos_iff p.2).2 hk0
    have hm_leY : gnorm p.1 ≤ Y := (Nat.le_mul_of_pos_right _ hgn_k).trans hleY
    refine Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨isPrimary_primary (mul_ne_zero hm0 hk0), ?_⟩, ?_⟩
    · rw [gnorm_primary, gnorm_mul]; exact hleY
    · rw [gnorm_primary, gnorm_mul, Nat.cast_mul]
      -- Find unique j < J with R^j ≤ gnorm p.1 < R^(j+1)
      have hex_j : ∃ j ∈ Finset.range J, R ^ j ≤ (gnorm p.1 : ℝ) ∧ (gnorm p.1 : ℝ) < R ^ (j + 1) := by
        have hlt_J : (gnorm p.1 : ℝ) < R ^ J := lt_of_le_of_lt (by exact_mod_cast hm_leY) hJ
        have hS_ne : ((Finset.range J).filter (fun j => (gnorm p.1 : ℝ) < R ^ (j + 1))).Nonempty := by
          have hJpos : 0 < J := by
            by_contra h0; push Not at h0
            have hJ0 : J = 0 := Nat.eq_zero_of_le_zero h0
            rw [hJ0, pow_zero] at hlt_J
            have : (1 : ℝ) ≤ (gnorm p.1 : ℝ) := by exact_mod_cast hgn_m
            linarith only [hlt_J, this]
          refine ⟨J - 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩⟩
          rwa [Nat.sub_add_cancel hJpos]
        let j0 := ((Finset.range J).filter (fun j => (gnorm p.1 : ℝ) < R ^ (j + 1))).min' hS_ne
        have hj0_mem := Finset.min'_mem _ hS_ne
        refine ⟨j0, (Finset.mem_filter.1 hj0_mem).1, ?_, (Finset.mem_filter.1 hj0_mem).2⟩
        by_cases hj0 : j0 = 0
        · rw [hj0, pow_zero]; exact_mod_cast hgn_m
        · by_contra hlt
          push Not at hlt
          have hprev : j0 - 1 ∈ (Finset.range J).filter (fun j => (gnorm p.1 : ℝ) < R ^ (j + 1)) := by
            refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
              have := Finset.mem_range.1 (Finset.mem_filter.1 hj0_mem).1; omega), ?_⟩
            rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
          have := Finset.min'_le _ _ hprev
          omega
      rcases hex_j with ⟨j, hjR, hm_ge, hm_lt⟩
      have hm_box : p.1 ∈ gBoxM M_max G R j := Finset.mem_filter.2 ⟨hmB, hm_ge, hm_lt⟩
      have hk_not : p.2 ∉ gBoxK K_max H Y R j := fun h => hnot ⟨j, hjR, hm_box, h⟩
      have hk_gt_fl : ⌊(Y : ℝ) / R ^ (j + 1)⌋₊ < gnorm p.2 := by
        by_contra hle; push Not at hle
        exact hk_not (mem_gPrimaryBall.2 ⟨hkp, le_min hkK hle⟩)
      have hk_gt : (Y : ℝ) / R ^ (j + 1) < (gnorm p.2 : ℝ) := by
        have := Nat.lt_floor_add_one ((Y : ℝ) / R ^ (j + 1))
        have h1 : (⌊(Y : ℝ) / R ^ (j + 1)⌋₊ : ℝ) + 1 ≤ (gnorm p.2 : ℝ) := by exact_mod_cast hk_gt_fl
        linarith only [this, h1]
      calc (Y : ℝ) / R = R ^ j * ((Y : ℝ) / R ^ (j + 1)) := by
            rw [pow_succ]; field_simp [hR0.ne', (pow_pos hR0 j).ne']
        _ < (gnorm p.1 : ℝ) * (gnorm p.2 : ℝ) :=
            mul_lt_mul' hm_ge hk_gt (by positivity) (lt_of_lt_of_le (pow_pos hR0 j) hm_ge)
  have hBdry_sum : ∑ p ∈ gBoxBoundaryPairs X M_max K_max g h R J,
        α (primary (g * p.1)) * β (primary (h * p.2)) * gCharEval χ p.1 * gCharEval χ p.2 =
      ∑ z' ∈ (gPrimaryBall Y).filter (fun z' => (Y : ℝ) / R < (gnorm z' : ℝ)),
        gBoundaryCoeff X M_max K_max α β g h R J z' * gCharEval χ z' := by
    rw [← Finset.sum_fiberwise_of_maps_to hBdry_maps]
    refine Finset.sum_congr rfl fun z' _ => ?_
    unfold gBoundaryCoeff
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hz' : primary (p.1 * p.2) = z' := (Finset.mem_filter.1 hp).2
    rw [← hz', isEvenChar_primary he, gCharEval_mul]; ring
  rw [hsh_eq, ← Finset.sum_sdiff hSep_sub, hBdry_eq, hSep_sum, hBdry_sum, add_comm]

private lemma norm_gBoundaryCoeff_le {X M_max K_max : ℕ} {α β : ZInt → ℂ}
    {C_α C_β : ℝ} (hCα : 0 ≤ C_α) (hCβ : 0 ≤ C_β)
    (hα : ∀ m ∈ gPrimaryBall M_max, ‖α m‖ ≤ C_α * (gTau m : ℝ))
    (hβ : ∀ k ∈ gPrimaryBall K_max, ‖β k‖ ≤ C_β * (Real.log (X : ℝ) + 1))
    {g h : ZInt} (hg : IsPrimary g) (hh : IsPrimary h) (R : ℝ) (J : ℕ)
    {z' : ZInt} (hz' : IsPrimary z') :
    ‖gBoundaryCoeff X M_max K_max α β g h R J z'‖ ≤
      C_α * C_β * (Real.log (X : ℝ) + 1) * (gTau g : ℝ) * (gTau z' : ℝ) ^ 2 := by
  unfold gBoundaryCoeff
  have hg0 := isPrimary_ne_zero hg
  have hh0 := isPrimary_ne_zero hh
  have hz'0 := isPrimary_ne_zero hz'
  let S := (gBoxBoundaryPairs X M_max K_max g h R J).filter (fun p => primary (p.1 * p.2) = z')
  have hcard : (S.card : ℝ) ≤ (gTau z' : ℝ) := by
    have hinj : S.card ≤ (gDivisors z').card := by
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpB, hpz⟩
        rcases Finset.mem_product.1 (Finset.mem_filter.1 hpB).1 with ⟨hmB, _⟩
        refine mem_gDivisors.2 ⟨hz'0, (mem_gPrimaryBall.1 hmB).1, ?_⟩
        rw [← hpz]
        exact (dvd_mul_right p.1 p.2).trans (primary_associated _).symm.dvd
      · intro p1 hp1 p2 hp2 hfst
        rcases Finset.mem_filter.1 hp1 with ⟨hp1B, hp1z⟩
        rcases Finset.mem_filter.1 hp2 with ⟨hp2B, hp2z⟩
        have hm1p := (mem_gPrimaryBall.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp1B).1).1).1
        have hk1p := (mem_gPrimaryBall.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp1B).1).2).1
        have hk2p := (mem_gPrimaryBall.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp2B).1).2).1
        have hass : Associated (p1.1 * p1.2) (p1.1 * p2.2) := by
          have h1 := primary_associated (p1.1 * p1.2)
          have h2 := primary_associated (p2.1 * p2.2)
          rw [hp1z] at h1; rw [hp2z] at h2; rw [← hfst] at h2
          exact h1.symm.trans h2
        have h2 : p1.2 = p2.2 := primary_unique hk1p hk2p (by
          rcases hass with ⟨u, hu⟩
          exact ⟨u, mul_left_cancel₀ (isPrimary_ne_zero hm1p) (by linear_combination hu)⟩)
        exact Prod.ext hfst h2
    exact_mod_cast hinj
  have hterm : ∀ p ∈ S, ‖α (primary (g * p.1)) * β (primary (h * p.2))‖ ≤
      C_α * C_β * (Real.log (X : ℝ) + 1) * (gTau g : ℝ) * (gTau z' : ℝ) := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpB, hpz⟩
    rcases Finset.mem_product.1 (Finset.mem_filter.1 hpB).1 with ⟨hmB, hkB⟩
    rcases mem_gPrimaryBall.1 hmB with ⟨hmp, hmM⟩
    rcases mem_gPrimaryBall.1 hkB with ⟨hkp, hkK⟩
    have hm0 := isPrimary_ne_zero hmp
    have hk0 := isPrimary_ne_zero hkp
    have hgm_mem : primary (g * p.1) ∈ gPrimaryBall M_max := by
      refine mem_gPrimaryBall.2 ⟨isPrimary_primary (mul_ne_zero hg0 hm0), ?_⟩
      rw [gnorm_primary, gnorm_mul]
      exact (Nat.mul_le_mul_left _ hmM).trans (Nat.mul_div_le M_max (gnorm g))
    have hhk_mem : primary (h * p.2) ∈ gPrimaryBall K_max := by
      refine mem_gPrimaryBall.2 ⟨isPrimary_primary (mul_ne_zero hh0 hk0), ?_⟩
      rw [gnorm_primary, gnorm_mul]
      exact (Nat.mul_le_mul_left _ hkK).trans (Nat.mul_div_le K_max (gnorm h))
    have htau_gm : (gTau (primary (g * p.1)) : ℝ) ≤ (gTau g : ℝ) * (gTau z' : ℝ) := by
      have h1 : gTau (primary (g * p.1)) ≤ gTau g * gTau p.1 := by
        rw [gTau_primary]; exact gTau_mul_le hg0 hm0
      have h2 : gTau p.1 ≤ gTau z' := by
        have hdvd : p.1 ∣ z' := by
          rw [← hpz]; exact (dvd_mul_right p.1 p.2).trans (primary_associated _).symm.dvd
        exact Finset.card_le_card fun e he => by
          rcases mem_gDivisors.1 he with ⟨_, hep, hed⟩
          exact mem_gDivisors.2 ⟨hz'0, hep, hed.trans hdvd⟩
      exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
    rw [norm_mul]
    have h1 := (hα _ hgm_mem).trans (mul_le_mul_of_nonneg_left htau_gm hCα)
    have h2 := hβ _ hhk_mem
    have hlog_nn : 0 ≤ C_β * (Real.log (X : ℝ) + 1) := by
      exact le_trans (norm_nonneg _) h2
    calc ‖α (primary (g * p.1))‖ * ‖β (primary (h * p.2))‖
        ≤ (C_α * ((gTau g : ℝ) * (gTau z' : ℝ))) * (C_β * (Real.log (X : ℝ) + 1)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = C_α * C_β * (Real.log (X : ℝ) + 1) * (gTau g : ℝ) * (gTau z' : ℝ) := by ring
  calc ‖∑ p ∈ S, α (primary (g * p.1)) * β (primary (h * p.2))‖
      ≤ ∑ p ∈ S, ‖α (primary (g * p.1)) * β (primary (h * p.2))‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S, (C_α * C_β * (Real.log (X : ℝ) + 1) * (gTau g : ℝ) * (gTau z' : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (C_α * C_β * (Real.log (X : ℝ) + 1) * (gTau g : ℝ) * (gTau z' : ℝ)) := by simp
    _ ≤ (gTau z' : ℝ) * (C_α * C_β * (Real.log (X : ℝ) + 1) * (gTau g : ℝ) * (gTau z' : ℝ)) := by
        refine mul_le_mul_of_nonneg_right hcard ?_
        have hnn : 0 ≤ Real.log (X : ℝ) + 1 := by
          by_cases hX0 : X = 0
          · subst hX0; simp
          · have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX0
            linarith only [Real.log_nonneg this]
        positivity
    _ = C_α * C_β * (Real.log (X : ℝ) + 1) * (gTau g : ℝ) * (gTau z' : ℝ) ^ 2 := by ring

/-! ### Section 5: Dyadic decomposition helper & the three bounds -/

/-- Cover `{c ∈ gPrimaryBall Q | L_lo < gnorm c}` by dyadic blocks `2^r < gnorm c ≤ 2^(r+1)`. -/
lemma sum_over_dyadic_blocks {Q L_lo : ℕ} (_hQ : 1 ≤ Q) (hlo : 1 ≤ L_lo) (f : ZInt → ℝ)
    (hf : ∀ c, 0 ≤ f c) :
    ∑ c ∈ (gPrimaryBall Q).filter (fun c => L_lo < gnorm c), f c ≤
      ∑ r ∈ (Finset.range (Nat.log 2 Q + 1)).filter (fun r => L_lo < 2 * 2 ^ r),
        ∑ c ∈ (gPrimaryBall (2 * 2 ^ r)).filter (fun c => 2 ^ r < gnorm c), f c := by
  have hsub : (gPrimaryBall Q).filter (fun c => L_lo < gnorm c) ⊆
      ((Finset.range (Nat.log 2 Q + 1)).filter (fun r => L_lo < 2 * 2 ^ r)).biUnion
        (fun r => (gPrimaryBall (2 * 2 ^ r)).filter (fun c => 2 ^ r < gnorm c)) := by
    intro c hc
    rcases Finset.mem_filter.1 hc with ⟨hcB, hc_gt⟩
    rcases mem_gPrimaryBall.1 hcB with ⟨hcp, hcQ⟩
    have hc_ge2 : 2 ≤ gnorm c := by omega
    obtain ⟨r, hr_def⟩ : ∃ r, r = Nat.log 2 (gnorm c - 1) := ⟨_, rfl⟩
    have hr_le : r ≤ Nat.log 2 Q := hr_def ▸ Nat.log_mono_right (by omega)
    have h2r_le : 2 ^ r ≤ gnorm c - 1 := hr_def ▸ Nat.pow_log_le_self 2 (by omega)
    have hlt_2r1 : gnorm c - 1 < 2 ^ (r + 1) := hr_def ▸ Nat.lt_pow_succ_log_self (by norm_num) (gnorm c - 1)
    have h2r1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
    have hlt_mul : gnorm c ≤ 2 * 2 ^ r := by omega
    have hgt_pow : 2 ^ r < gnorm c := by omega
    refine Finset.mem_biUnion.2 ⟨r, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hr_le), by omega⟩,
      Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hcp, hlt_mul⟩, hgt_pow⟩⟩
  calc ∑ c ∈ (gPrimaryBall Q).filter (fun c => L_lo < gnorm c), f c
      ≤ ∑ c ∈ ((Finset.range (Nat.log 2 Q + 1)).filter (fun r => L_lo < 2 * 2 ^ r)).biUnion
          (fun r => (gPrimaryBall (2 * 2 ^ r)).filter (fun c => 2 ^ r < gnorm c)), f c :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => hf c
    _ ≤ ∑ r ∈ (Finset.range (Nat.log 2 Q + 1)).filter (fun r => L_lo < 2 * 2 ^ r),
          ∑ c ∈ (gPrimaryBall (2 * 2 ^ r)).filter (fun c => 2 ^ r < gnorm c), f c :=
        sum_biUnion_le_sum hf

/-- Helper: `1 / √(gPhi g) ≤ gTau g / √(gnorm g)` for nonzero `g`. -/
lemma inv_sqrt_gPhi_le {g : ZInt} (hg : g ≠ 0) :
    (1 : ℝ) / Real.sqrt (gPhi g : ℝ) ≤ (gTau g : ℝ) / Real.sqrt (gnorm g : ℝ) := by
  have h1 := gnorm_div_gPhi_le_gTau hg
  have hgn_pos : (0 : ℝ) < (gnorm g : ℝ) := by exact_mod_cast (gnorm_pos_iff g).2 hg
  have hphi_pos : (0 : ℝ) < (gPhi g : ℝ) := by exact_mod_cast gPhi_pos hg
  have htau_ge1 : (1 : ℝ) ≤ (gTau g : ℝ) := by
    have : 1 ∈ gDivisors g := mem_gDivisors.2 ⟨hg, isPrimary_one, one_dvd g⟩
    exact_mod_cast Finset.card_pos.2 ⟨1, this⟩
  have hsq : ((1 : ℝ) / Real.sqrt (gPhi g : ℝ)) ^ 2 ≤ ((gTau g : ℝ) / Real.sqrt (gnorm g : ℝ)) ^ 2 := by
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt hphi_pos.le, Real.sq_sqrt hgn_pos.le]
    rw [div_le_div_iff₀ hphi_pos hgn_pos, one_mul]
    have hmul := (div_le_iff₀ hphi_pos).1 h1
    have htau_sq : (gTau g : ℝ) ≤ (gTau g : ℝ) ^ 2 := by nlinarith only [htau_ge1]
    nlinarith only [hmul, htau_sq, hphi_pos]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Helper: `∑ g ∈ gPrimaryBall Q, (gTau g)^k / (gnorm g)^(1 - α) ≤ Q^α * (20 (log Q + 1))^(2^k)`. -/
private lemma sum_gTau_pow_div_gnorm_rpow_le (k : ℕ) {Q : ℕ} (hQ : 1 ≤ Q) {α : ℝ} (hα : 0 ≤ α) :
    ∑ g ∈ gPrimaryBall Q, ((gTau g : ℝ) ^ k) / (gnorm g : ℝ) ^ (1 - α) ≤
      (Q : ℝ) ^ α * (20 * (Real.log (Q : ℝ) + 1)) ^ (2 ^ k) := by
  calc ∑ g ∈ gPrimaryBall Q, ((gTau g : ℝ) ^ k) / (gnorm g : ℝ) ^ (1 - α)
      ≤ ∑ g ∈ gPrimaryBall Q, (Q : ℝ) ^ α * (((gTau g : ℝ) ^ k) / (gnorm g : ℝ)) := by
        refine Finset.sum_le_sum fun g hg => ?_
        rcases mem_gPrimaryBall.1 hg with ⟨hgp, hgQ⟩
        have hgn_pos : (0 : ℝ) < (gnorm g : ℝ) := by exact_mod_cast (gnorm_pos_iff g).2 (isPrimary_ne_zero hgp)
        have hgQ_r : (gnorm g : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hgQ
        have hpow : (gnorm g : ℝ) ^ α ≤ (Q : ℝ) ^ α := Real.rpow_le_rpow hgn_pos.le hgQ_r hα
        have heq : (gnorm g : ℝ) ^ (1 - α) = (gnorm g : ℝ) / (gnorm g : ℝ) ^ α := by
          rw [Real.rpow_sub hgn_pos, Real.rpow_one]
        rw [heq, div_div_eq_mul_div, mul_comm ((gTau g : ℝ) ^ k), mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (Q : ℝ) ^ α * ∑ g ∈ gPrimaryBall Q, ((gTau g : ℝ) ^ k) / (gnorm g : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (Q : ℝ) ^ α * (20 * (Real.log (Q : ℝ) + 1)) ^ (2 ^ k) :=
        mul_le_mul_of_nonneg_left (sum_gTau_pow_div_gnorm_le k hQ) (by positivity)

/-- Per-`(g, h)` bound for the boundary-strip contribution in Piece 1. -/
private lemma boundary_strip_per_gh {X Q M_max K_max : ℕ} (hX : 2 ≤ X) (hQ : 1 ≤ Q) (hQX : Q ≤ X)
    {C_α C_β Δ : ℝ} (hCα : 1 ≤ C_α) (hCβ : 1 ≤ C_β) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    {α β : ZInt → ℂ}
    (hα : ∀ m ∈ gPrimaryBall M_max, ‖α m‖ ≤ C_α * (gTau m : ℝ))
    (hβ : ∀ k ∈ gPrimaryBall K_max, ‖β k‖ ≤ C_β * (Real.log (X : ℝ) + 1))
    (J : ℕ) {g h : ZInt} (hg : g ∈ gPrimaryBall Q) (hh : h ∈ gPrimaryBall Q) :
    let R := 1 + Δ
    let L := Real.log (X : ℝ) + 1
    (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
      ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
        (1 / (gPhi c : ℝ)) *
          (if hc : c = 0 then 0 else
            letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
            ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
              ‖∑ z' ∈ (gPrimaryBall (X / (gnorm g * gnorm h))).filter
                  (fun z' => ((X / (gnorm g * gnorm h) : ℕ) : ℝ) / R < (gnorm z' : ℝ)),
                gBoundaryCoeff X M_max K_max α β g h R J z' * gCharEval χ z'‖) ≤
    (40000 * C_α * C_β * (20 * L) ^ 66) *
      (((gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) * ((gTau h : ℝ) / (gnorm h : ℝ)) *
          (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
            (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
       ((gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 8 : ℝ))) *
          ((gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
       ((gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 4 : ℝ))) *
          ((gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) := by
  intro R L
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hCα0 : 0 < C_α := by linarith only [hCα]
  have hCβ0 : 0 < C_β := by linarith only [hCβ]
  have hL1 : (1 : ℝ) ≤ L := by dsimp only [L]; linarith only [Real.log_nonneg hX1]
  have h20L1 : (1 : ℝ) ≤ 20 * L := by linarith only [hL1]
  have h20L0 : 0 < 20 * L := by linarith only [h20L1]
  have hlogQ_le : Real.log (Q : ℝ) + 1 ≤ L := by
    dsimp only [L]; linarith only [Real.log_le_log hQpos (by exact_mod_cast hQX : (Q : ℝ) ≤ (X : ℝ))]
  have hdyad_cnt : (((Finset.range (Nat.log 2 Q + 1)).filter (fun r => 1 < 2 * 2 ^ r)).card : ℝ) ≤ 2 * L := by
    have h1 : ((Finset.range (Nat.log 2 Q + 1)).filter (fun r => 1 < 2 * 2 ^ r)).card ≤ Nat.log 2 Q + 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    have h2 : (Nat.log 2 Q : ℝ) ≤ Real.log (Q : ℝ) / Real.log 2 := by
      have hpow : (2 : ℝ) ^ Nat.log 2 Q ≤ (Q : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : Q ≠ 0)
      have hl := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hl
      exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 hl
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h2' : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h := Real.exp_one_lt_d9
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [h, hsq, Real.exp_pos (1 / 2 : ℝ)]
      have hl := Real.log_le_log (Real.exp_pos _) h2'
      rwa [Real.log_exp] at hl
    have hdiv : Real.log (Q : ℝ) / Real.log 2 ≤ 2 * Real.log (Q : ℝ) := by
      have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
      rw [div_le_iff₀ (by linarith only [hlog2])]
      nlinarith only [hlog2, hlogQ_nn]
    have hcast : (((Finset.range (Nat.log 2 Q + 1)).filter (fun r => 1 < 2 * 2 ^ r)).card : ℝ) ≤
        (Nat.log 2 Q : ℝ) + 1 := by exact_mod_cast h1
    linarith only [hcast, h2, hdiv, hlogQ_le, hL1]
  · have hgp := (mem_gPrimaryBall.1 hg).1
    have hhp := (mem_gPrimaryBall.1 hh).1
    have hg0 := isPrimary_ne_zero hgp
    have hh0 := isPrimary_ne_zero hhp
    let G := gnorm g
    let H := gnorm h
    let Y := X / (G * H)
    let Ann := (gPrimaryBall Y).filter (fun z' => (Y : ℝ) / R < (gnorm z' : ℝ))
    let b : ZInt → ℂ := gBoundaryCoeff X M_max K_max α β g h R J
    by_cases hY0 : Y = 0
    · have hemp : Ann = ∅ := by
        ext z'; simp only [Ann, hY0, Finset.mem_filter, mem_gPrimaryBall, notMem_empty, iff_false]
        intro ⟨⟨hzp, hz0⟩, _⟩; have := (gnorm_pos_iff z').2 (isPrimary_ne_zero hzp); omega
      have hzero : ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ‖∑ z' ∈ Ann, b z' * gCharEval χ z'‖) = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        split_ifs with hc
        · simp
        · rw [hemp]; simp
      rw [hzero, mul_zero]
      positivity
    · have hY1 : 1 ≤ Y := Nat.pos_of_ne_zero hY0
      have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
      have hGpos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (gnorm_pos_iff g).2 hg0
      have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (gnorm_pos_iff h).2 hh0
      have hYX : Y ≤ X := Nat.div_le_self X (G * H)
      have hY_le_div : (Y : ℝ) ≤ (X : ℝ) / ((G : ℝ) * (H : ℝ)) := by
        rw [le_div_iff₀ (mul_pos hGpos hHpos)]
        exact_mod_cast Nat.div_mul_le_self X (G * H)
      -- Bound L^2 norm of b on Ann via Cauchy-Schwarz + 8th moment of gTau + card_gPrimaryBall_annulus_le
      have hL2 : Real.sqrt (∑ z' ∈ Ann, ‖b z'‖ ^ 2) ≤
          C_α * C_β * L * (gTau g : ℝ) * (20 * L) ^ 64 *
            (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ)) := by
        have hlogY_le : Real.log (Y : ℝ) + 1 ≤ L := by
          dsimp only [L]; linarith only [Real.log_le_log hYpos (by exact_mod_cast hYX : (Y : ℝ) ≤ (X : ℝ))]
        have h1 : ∑ z' ∈ Ann, ‖b z'‖ ^ 2 ≤
            (C_α * C_β * L * (gTau g : ℝ)) ^ 2 * ∑ z' ∈ Ann, (gTau z' : ℝ) ^ 4 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun z' hz' => ?_
          have hz'p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 hz').1).1
          have hb_le := norm_gBoundaryCoeff_le (by linarith only [hCα]) (by linarith only [hCβ])
            hα hβ hgp hhp R J hz'p
          calc ‖b z'‖ ^ 2 ≤ (C_α * C_β * L * (gTau g : ℝ) * (gTau z' : ℝ) ^ 2) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hb_le 2
            _ = (C_α * C_β * L * (gTau g : ℝ)) ^ 2 * (gTau z' : ℝ) ^ 4 := by ring
        have hcs : ∑ z' ∈ Ann, (gTau z' : ℝ) ^ 4 ≤
            Real.sqrt (Ann.card : ℝ) * Real.sqrt (∑ z' ∈ gPrimaryBall Y, (gTau z' : ℝ) ^ 8) := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq Ann (fun _ => (1 : ℝ)) (fun z' => (gTau z' : ℝ) ^ 4)
          simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
          have hsub : ∑ z' ∈ Ann, ((gTau z' : ℝ) ^ 4) ^ 2 ≤ ∑ z' ∈ gPrimaryBall Y, (gTau z' : ℝ) ^ 8 := by
            have heq : ∀ z', ((gTau z' : ℝ) ^ 4) ^ 2 = (gTau z' : ℝ) ^ 8 := fun _ => by ring
            simp_rw [heq]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
          have hsq : (∑ z' ∈ Ann, (gTau z' : ℝ) ^ 4) ^ 2 ≤
              (Real.sqrt (Ann.card : ℝ) * Real.sqrt (∑ z' ∈ gPrimaryBall Y, (gTau z' : ℝ) ^ 8)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
            exact h.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))
          exact le_of_sq_le_sq hsq (by positivity)
        have hmom := sum_gTau_pow_le 8 hY1
        have hmom2 : ∑ z' ∈ gPrimaryBall Y, (gTau z' : ℝ) ^ 8 ≤ (Y : ℝ) * (20 * L) ^ 256 := by
          have h256 : (2 ^ 8 : ℕ) = 256 := by norm_num
          rw [h256] at hmom
          refine hmom.trans (mul_le_mul_of_nonneg_left ?_ hYpos.le)
          exact pow_le_pow_left₀ (by
            have : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY1
            linarith only [Real.log_nonneg this]) (by linarith only [hlogY_le]) 256
        have hann : (Ann.card : ℝ) ≤ 4 * Δ * (Y : ℝ) + 20 * Real.sqrt (Y : ℝ) + 60 :=
          card_gPrimaryBall_annulus_le hY1 hΔ hΔ1
        have hsqrt_ann : Real.sqrt (Ann.card : ℝ) ≤
            2 * Real.sqrt Δ * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (1 / 4 : ℝ) + 8 := by
          have hsq : (Ann.card : ℝ) ≤ (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (1 / 4 : ℝ) + 8) ^ 2 := by
            have h1 : (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ)) ^ 2 = 4 * Δ * (Y : ℝ) := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hΔ.le, Real.sq_sqrt hYpos.le]; ring
            have h2 : (5 * (Y : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 25 * Real.sqrt (Y : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast ((Y : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hYpos.le,
                Real.sqrt_eq_rpow]
              norm_num
            have hexp : (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (1 / 4 : ℝ) + 8) ^ 2 =
                (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ)) ^ 2 + (5 * (Y : ℝ) ^ (1 / 4 : ℝ)) ^ 2 + 64 +
                  2 * (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ)) * (5 * (Y : ℝ) ^ (1 / 4 : ℝ)) +
                  2 * (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ)) * 8 +
                  2 * (5 * (Y : ℝ) ^ (1 / 4 : ℝ)) * 8 := by ring
            have hc1 : 0 ≤ 2 * (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ)) * (5 * (Y : ℝ) ^ (1 / 4 : ℝ)) := by positivity
            have hc2 : 0 ≤ 2 * (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ)) * 8 := by positivity
            have hc3 : 0 ≤ 2 * (5 * (Y : ℝ) ^ (1 / 4 : ℝ)) * 8 := by positivity
            linarith only [hann, h1, h2, hexp, hc1, hc2, hc3, Real.sqrt_nonneg (Y : ℝ)]
          calc Real.sqrt (Ann.card : ℝ) ≤ Real.sqrt ((2 * Real.sqrt Δ * Real.sqrt (Y : ℝ) +
                  5 * (Y : ℝ) ^ (1 / 4 : ℝ) + 8) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = 2 * Real.sqrt Δ * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (1 / 4 : ℝ) + 8 :=
                Real.sqrt_sq (by positivity)
        have hP64_nn : 0 ≤ (20 * L) ^ 64 := pow_nonneg h20L0.le 64
        have hP128 : (20 * L) ^ 128 = ((20 * L) ^ 64) ^ 2 := by rw [← pow_mul]
        have hP256 : (20 * L) ^ 256 = ((20 * L) ^ 128) ^ 2 := by rw [← pow_mul]
        have hsqrt_mom : Real.sqrt (∑ z' ∈ gPrimaryBall Y, (gTau z' : ℝ) ^ 8) ≤
            Real.sqrt (Y : ℝ) * (20 * L) ^ 128 := by
          calc Real.sqrt (∑ z' ∈ gPrimaryBall Y, (gTau z' : ℝ) ^ 8)
              ≤ Real.sqrt ((Y : ℝ) * ((20 * L) ^ 128) ^ 2) :=
                Real.sqrt_le_sqrt (hmom2.trans_eq (by rw [hP256]))
            _ = Real.sqrt (Y : ℝ) * (20 * L) ^ 128 := by
                rw [Real.sqrt_mul hYpos.le, Real.sqrt_sq (pow_nonneg h20L0.le 128)]
        have hprod_le : ∑ z' ∈ Ann, (gTau z' : ℝ) ^ 4 ≤
            ((20 * L) ^ 64) ^ 2 *
              (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
          have hinner : (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (1 / 4 : ℝ) + 8) * Real.sqrt (Y : ℝ) ≤
              (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
            have ht1 : (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ)) ^ 2 = 4 * Real.sqrt Δ * (Y : ℝ) := by
              rw [mul_pow, mul_pow, ← Real.rpow_natCast (Δ ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hΔ.le,
                Real.sq_sqrt hYpos.le, Real.sqrt_eq_rpow]; norm_num
            have ht2 : (5 * (Y : ℝ) ^ (3 / 8 : ℝ)) ^ 2 = 25 * ((Y : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ)) := by
              rw [mul_pow, ← Real.rpow_natCast ((Y : ℝ) ^ (3 / 8 : ℝ)) 2, ← Real.rpow_mul hYpos.le,
                Real.sqrt_eq_rpow, ← Real.rpow_add hYpos]; norm_num
            have ht3 : (8 * (Y : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 64 * Real.sqrt (Y : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast ((Y : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hYpos.le,
                Real.sqrt_eq_rpow]; norm_num
            have hYsq : Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ) = (Y : ℝ) := Real.mul_self_sqrt hYpos.le
            have hmul_lhs : (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (1 / 4 : ℝ) + 8) * Real.sqrt (Y : ℝ) =
                2 * Real.sqrt Δ * (Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ)) +
                  5 * ((Y : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ)) + 8 * Real.sqrt (Y : ℝ) := by ring
            rw [hYsq] at hmul_lhs
            have hexp : (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
                (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ)) ^ 2 + (5 * (Y : ℝ) ^ (3 / 8 : ℝ)) ^ 2 + (8 * (Y : ℝ) ^ (1 / 4 : ℝ)) ^ 2 +
                  2 * (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ)) * (5 * (Y : ℝ) ^ (3 / 8 : ℝ)) +
                  2 * (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ)) * (8 * (Y : ℝ) ^ (1 / 4 : ℝ)) +
                  2 * (5 * (Y : ℝ) ^ (3 / 8 : ℝ)) * (8 * (Y : ℝ) ^ (1 / 4 : ℝ)) := by ring
            have hc1 : 0 ≤ 2 * (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ)) * (5 * (Y : ℝ) ^ (3 / 8 : ℝ)) := by positivity
            have hc2 : 0 ≤ 2 * (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ)) * (8 * (Y : ℝ) ^ (1 / 4 : ℝ)) := by positivity
            have hc3 : 0 ≤ 2 * (5 * (Y : ℝ) ^ (3 / 8 : ℝ)) * (8 * (Y : ℝ) ^ (1 / 4 : ℝ)) := by positivity
            have hnn1 : 0 ≤ Real.sqrt Δ * (Y : ℝ) := by positivity
            have hnn2 : 0 ≤ (Y : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) := by positivity
            have hnn3 : 0 ≤ Real.sqrt (Y : ℝ) := Real.sqrt_nonneg _
            linarith only [hmul_lhs, hexp, ht1, ht2, ht3, hc1, hc2, hc3, hnn1, hnn2, hnn3]
          calc ∑ z' ∈ Ann, (gTau z' : ℝ) ^ 4
              ≤ (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (1 / 4 : ℝ) + 8) *
                  (Real.sqrt (Y : ℝ) * (20 * L) ^ 128) :=
                hcs.trans (mul_le_mul hsqrt_ann hsqrt_mom (Real.sqrt_nonneg _) (by positivity))
            _ = ((20 * L) ^ 64) ^ 2 *
                  ((2 * Real.sqrt Δ * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (1 / 4 : ℝ) + 8) * Real.sqrt (Y : ℝ)) := by
                rw [hP128, ← mul_assoc, mul_comm _ (((20 * L) ^ 64) ^ 2)]
            _ ≤ ((20 * L) ^ 64) ^ 2 *
                  (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
        have htot : ∑ z' ∈ Ann, ‖b z'‖ ^ 2 ≤
            (C_α * C_β * L * (gTau g : ℝ) * (20 * L) ^ 64 *
              (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ))) ^ 2 := by
          rw [mul_pow, mul_pow, mul_assoc]
          exact h1.trans (mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _))
        calc Real.sqrt (∑ z' ∈ Ann, ‖b z'‖ ^ 2)
            ≤ Real.sqrt ((C_α * C_β * L * (gTau g : ℝ) * (20 * L) ^ 64 *
                (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ))) ^ 2) :=
              Real.sqrt_le_sqrt htot
          _ = _ := Real.sqrt_sq (mul_nonneg (mul_nonneg (by positivity) hP64_nn) (by positivity))
      -- Apply dyadic_linear_large_sieve over dyadic blocks 2^r ≤ Q
      have hdyad_sum :
          ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
            (1 / (gPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                    (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                  ‖∑ z' ∈ Ann, b z' * gCharEval χ z'‖) ≤
          (2 * L) * (600 * (2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) * Real.sqrt (∑ z' ∈ Ann, ‖b z'‖ ^ 2)) := by
        have hsub_ev : ∀ c : ZInt,
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ‖∑ z' ∈ Ann, b z' * gCharEval χ z'‖) ≤
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
                ‖∑ z' ∈ Ann, b z' * gCharEval χ z'‖) := by
          intro c; split_ifs with hc
          · exact le_rfl
          · let : Fintype (GaussianChar c) := fintypeGaussianChar hc
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
            intro χ hχ; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hχ).2.1⟩
        refine (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hsub_ev c) (by positivity)).trans ?_
        refine (sum_over_dyadic_blocks hQ le_rfl _ fun c => by
          refine mul_nonneg (by positivity) ?_
          split_ifs
          · exact le_rfl
          · exact Finset.sum_nonneg fun _ _ => norm_nonneg _).trans ?_
        calc ∑ r ∈ (Finset.range (Nat.log 2 Q + 1)).filter (fun r => 1 < 2 * 2 ^ r),
              ∑ c ∈ (gPrimaryBall (2 * 2 ^ r)).filter (fun c => 2 ^ r < gnorm c),
                (1 / (gPhi c : ℝ)) *
                  (if hc : c = 0 then 0 else
                    letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                    ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
                      ‖∑ z' ∈ Ann, b z' * gCharEval χ z'‖)
            ≤ ∑ _r ∈ (Finset.range (Nat.log 2 Q + 1)).filter (fun r => 1 < 2 * 2 ^ r),
                (600 * (2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) * Real.sqrt (∑ z' ∈ Ann, ‖b z'‖ ^ 2)) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hr_le : 2 ^ r ≤ Q := Nat.pow_log_le_self 2 (by omega : Q ≠ 0) |> fun h0 =>
                (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hr).1))).trans h0
              have hls := dyadic_linear_large_sieve (2 ^ r) Y (Nat.one_le_pow r 2 (by norm_num)) hY1 Ann
                (fun z' hz' => (mem_gPrimaryBall.1 (Finset.mem_filter.1 hz').1).2) b
              refine hls.trans ?_
              rw [Real.sqrt_mul (by positivity)]
              have hsq : Real.sqrt ((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Y : ℝ)) ≤ 2 * (Q : ℝ) + Real.sqrt (Y : ℝ) := by
                have h2rQ : ((2 ^ r : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hr_le
                have hle : (2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Y : ℝ) ≤ (2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) ^ 2 := by
                  have := Real.sq_sqrt hYpos.le
                  nlinarith only [h2rQ, this, hQpos, Real.sqrt_nonneg (Y : ℝ), Nat.cast_nonneg (α := ℝ) (2 ^ r)]
                calc Real.sqrt ((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Y : ℝ))
                    ≤ Real.sqrt ((2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) ^ 2) := Real.sqrt_le_sqrt hle
                  _ = 2 * (Q : ℝ) + Real.sqrt (Y : ℝ) := Real.sqrt_sq (by positivity)
              calc 600 * (Real.sqrt ((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Y : ℝ)) * Real.sqrt (∑ z' ∈ Ann, ‖b z'‖ ^ 2))
                  ≤ 600 * ((2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) * Real.sqrt (∑ z' ∈ Ann, ‖b z'‖ ^ 2)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)) (by norm_num)
                _ = 600 * (2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) * Real.sqrt (∑ z' ∈ Ann, ‖b z'‖ ^ 2) := by ring
          _ = (((Finset.range (Nat.log 2 Q + 1)).filter (fun r => 1 < 2 * 2 ^ r)).card : ℝ) *
                (600 * (2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) * Real.sqrt (∑ z' ∈ Ann, ‖b z'‖ ^ 2)) := by simp
          _ ≤ (2 * L) * (600 * (2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) * Real.sqrt (∑ z' ∈ Ann, ‖b z'‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right hdyad_cnt (by positivity)
      -- Combine 1 / gPhi (gPrimaryLcm g h) ≤ 1 / √(gPhi g * gPhi h) ≤ (gTau g / √G) * (gTau h / √H)
      have hphi_lcm : (1 : ℝ) / (gPhi (gPrimaryLcm g h) : ℝ) ≤
          ((gTau g : ℝ) / Real.sqrt (G : ℝ)) * ((gTau h : ℝ) / Real.sqrt (H : ℝ)) := by
        have h1 : (1 : ℝ) / (gPhi (gPrimaryLcm g h) : ℝ) ≤ 1 / Real.sqrt ((gPhi g : ℝ) * (gPhi h : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one
            (Real.sqrt_pos.2 (mul_pos (by exact_mod_cast gPhi_pos hg0) (by exact_mod_cast gPhi_pos hh0)))
            (sqrt_gPhi_mul_le_gPhi_gPrimaryLcm hg0 hh0)
        rw [Real.sqrt_mul (Nat.cast_nonneg _), ← one_div_mul_one_div] at h1
        exact h1.trans (mul_le_mul (inv_sqrt_gPhi_le hg0) (inv_sqrt_gPhi_le hh0) (by positivity) (by positivity))
      -- Bound each of the 6 terms using Y ≤ X / (G * H) and G, H ≥ 1
      have hG1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast (gnorm_pos_iff g).2 hg0
      have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (gnorm_pos_iff h).2 hh0
      have hsqY : Real.sqrt (Y : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.sqrt (G : ℝ) * Real.sqrt (H : ℝ)) := by
        calc Real.sqrt (Y : ℝ) ≤ Real.sqrt ((X : ℝ) / ((G : ℝ) * (H : ℝ))) := Real.sqrt_le_sqrt hY_le_div
          _ = Real.sqrt (X : ℝ) / (Real.sqrt (G : ℝ) * Real.sqrt (H : ℝ)) := by
              rw [Real.sqrt_div hXpos.le, Real.sqrt_mul hGpos.le]
      have hY38 : (Y : ℝ) ^ (3 / 8 : ℝ) ≤ (X : ℝ) ^ (3 / 8 : ℝ) / ((G : ℝ) ^ (3 / 8 : ℝ) * (H : ℝ) ^ (3 / 8 : ℝ)) := by
        calc (Y : ℝ) ^ (3 / 8 : ℝ) ≤ ((X : ℝ) / ((G : ℝ) * (H : ℝ))) ^ (3 / 8 : ℝ) :=
              Real.rpow_le_rpow hYpos.le hY_le_div (by norm_num)
          _ = (X : ℝ) ^ (3 / 8 : ℝ) / ((G : ℝ) ^ (3 / 8 : ℝ) * (H : ℝ) ^ (3 / 8 : ℝ)) := by
              rw [Real.div_rpow hXpos.le (by positivity), Real.mul_rpow hGpos.le hHpos.le]
      have hY14 : (Y : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) / ((G : ℝ) ^ (1 / 4 : ℝ) * (H : ℝ) ^ (1 / 4 : ℝ)) := by
        calc (Y : ℝ) ^ (1 / 4 : ℝ) ≤ ((X : ℝ) / ((G : ℝ) * (H : ℝ))) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow hYpos.le hY_le_div (by norm_num)
          _ = (X : ℝ) ^ (1 / 4 : ℝ) / ((G : ℝ) ^ (1 / 4 : ℝ) * (H : ℝ) ^ (1 / 4 : ℝ)) := by
              rw [Real.div_rpow hXpos.le (by positivity), Real.mul_rpow hGpos.le hHpos.le]
      have h6terms :
          ((1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ))) *
            ((2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) *
              (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ))) ≤
          16 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) *
              (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
            (1 / (G : ℝ) ^ (1 - (1 / 8 : ℝ))) * (1 / (H : ℝ) ^ (1 - (1 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
            (1 / (G : ℝ) ^ (1 - (1 / 4 : ℝ))) * (1 / (H : ℝ) ^ (1 - (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) := by
        have hsqrt_rpow : ∀ t : ℝ, 0 < t → Real.sqrt t = t ^ (1 / 2 : ℝ) := fun t _ => Real.sqrt_eq_rpow t
        -- Term 1: 4 * Q * Δ^(1/4) * √Y / √(G H) ≤ 4 * (1/G) * (1/H) * Q * √X * Δ^(1/4)
        have hT1 : (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
            (2 * (Q : ℝ) * (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ))) ≤
            4 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * ((Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ))) := by
          calc _ ≤ (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
                (2 * (Q : ℝ) * (2 * Δ ^ (1 / 4 : ℝ) * (Real.sqrt (X : ℝ) / (Real.sqrt (G : ℝ) * Real.sqrt (H : ℝ))))) := by
                gcongr
            _ = 4 * ((1 / (Real.sqrt (G : ℝ) * Real.sqrt (G : ℝ))) * (1 / (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ))) *
                  ((Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ))) := by ring
            _ = _ := by rw [Real.mul_self_sqrt hGpos.le, Real.mul_self_sqrt hHpos.le]
        -- Term 2: 10 * Q * Y^(3/8) / √(G H) ≤ 10 * (1/G^(7/8)) * (1/H^(7/8)) * Q * X^(3/8)
        have hT2 : (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
            (2 * (Q : ℝ) * (5 * (Y : ℝ) ^ (3 / 8 : ℝ))) ≤
            10 * ((1 / (G : ℝ) ^ (1 - (1 / 8 : ℝ))) * (1 / (H : ℝ) ^ (1 - (1 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ))) := by
          have hG78 : Real.sqrt (G : ℝ) * (G : ℝ) ^ (3 / 8 : ℝ) = (G : ℝ) ^ (1 - (1 / 8 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hGpos]; norm_num
          have hH78 : Real.sqrt (H : ℝ) * (H : ℝ) ^ (3 / 8 : ℝ) = (H : ℝ) ^ (1 - (1 / 8 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hHpos]; norm_num
          calc _ ≤ (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
                (2 * (Q : ℝ) * (5 * ((X : ℝ) ^ (3 / 8 : ℝ) / ((G : ℝ) ^ (3 / 8 : ℝ) * (H : ℝ) ^ (3 / 8 : ℝ))))) := by
                gcongr
            _ = 10 * ((1 / (Real.sqrt (G : ℝ) * (G : ℝ) ^ (3 / 8 : ℝ))) *
                  (1 / (Real.sqrt (H : ℝ) * (H : ℝ) ^ (3 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ))) := by ring
            _ = _ := by rw [hG78, hH78]
        -- Term 3: 16 * Q * Y^(1/4) / √(G H) ≤ 16 * (1/G^(3/4)) * (1/H^(3/4)) * Q * X^(1/4)
        have hT3 : (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
            (2 * (Q : ℝ) * (8 * (Y : ℝ) ^ (1 / 4 : ℝ))) ≤
            16 * ((1 / (G : ℝ) ^ (1 - (1 / 4 : ℝ))) * (1 / (H : ℝ) ^ (1 - (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) := by
          have hG34 : Real.sqrt (G : ℝ) * (G : ℝ) ^ (1 / 4 : ℝ) = (G : ℝ) ^ (1 - (1 / 4 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hGpos]; norm_num
          have hH34 : Real.sqrt (H : ℝ) * (H : ℝ) ^ (1 / 4 : ℝ) = (H : ℝ) ^ (1 - (1 / 4 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hHpos]; norm_num
          calc _ ≤ (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
                (2 * (Q : ℝ) * (8 * ((X : ℝ) ^ (1 / 4 : ℝ) / ((G : ℝ) ^ (1 / 4 : ℝ) * (H : ℝ) ^ (1 / 4 : ℝ))))) := by
                gcongr
            _ = 16 * ((1 / (Real.sqrt (G : ℝ) * (G : ℝ) ^ (1 / 4 : ℝ))) *
                  (1 / (Real.sqrt (H : ℝ) * (H : ℝ) ^ (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) := by ring
            _ = _ := by rw [hG34, hH34]
        -- Term 4: 2 * Δ^(1/4) * Y / √(G H) ≤ 2 * (1/G) * (1/H) * Δ^(1/4) * X
        have hT4 : (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
            (Real.sqrt (Y : ℝ) * (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ))) ≤
            2 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * (Δ ^ (1 / 4 : ℝ) * (X : ℝ))) := by
          have h1G : (1 : ℝ) / Real.sqrt (G : ℝ) ≤ 1 := div_le_one_of_le₀ (Real.one_le_sqrt.2 hG1) (Real.sqrt_nonneg _)
          have h1H : (1 : ℝ) / Real.sqrt (H : ℝ) ≤ 1 := div_le_one_of_le₀ (Real.one_le_sqrt.2 hH1) (Real.sqrt_nonneg _)
          have hsqY2 : Real.sqrt (Y : ℝ) * (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ)) = 2 * Δ ^ (1 / 4 : ℝ) * (Y : ℝ) := by
            calc Real.sqrt (Y : ℝ) * (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ))
                = 2 * Δ ^ (1 / 4 : ℝ) * (Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ)) := by ring
              _ = 2 * Δ ^ (1 / 4 : ℝ) * (Y : ℝ) := by rw [Real.mul_self_sqrt hYpos.le]
          rw [hsqY2]
          calc (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (2 * Δ ^ (1 / 4 : ℝ) * (Y : ℝ))
              ≤ 1 * 1 * (2 * Δ ^ (1 / 4 : ℝ) * ((X : ℝ) / ((G : ℝ) * (H : ℝ)))) := by
                refine mul_le_mul (mul_le_mul h1G h1H (by positivity) zero_le_one)
                  (mul_le_mul_of_nonneg_left hY_le_div (by positivity)) (by positivity) (by norm_num)
            _ = 2 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * (Δ ^ (1 / 4 : ℝ) * (X : ℝ))) := by ring
        -- Term 5: 5 * Y^(7/8) / √(G H) ≤ 5 * (1/G) * (1/H) * X^(7/8)
        have hT5 : (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
            (Real.sqrt (Y : ℝ) * (5 * (Y : ℝ) ^ (3 / 8 : ℝ))) ≤
            5 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * (X : ℝ) ^ (7 / 8 : ℝ)) := by
          have hY78 : Real.sqrt (Y : ℝ) * (Y : ℝ) ^ (3 / 8 : ℝ) = (Y : ℝ) ^ (7 / 8 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hYpos]; norm_num
          have hGH78 : (Y : ℝ) ^ (7 / 8 : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) / ((G : ℝ) ^ (7 / 8 : ℝ) * (H : ℝ) ^ (7 / 8 : ℝ)) := by
            calc (Y : ℝ) ^ (7 / 8 : ℝ) ≤ ((X : ℝ) / ((G : ℝ) * (H : ℝ))) ^ (7 / 8 : ℝ) :=
                  Real.rpow_le_rpow hYpos.le hY_le_div (by norm_num)
              _ = _ := by rw [Real.div_rpow hXpos.le (by positivity), Real.mul_rpow hGpos.le hHpos.le]
          have hGge : (G : ℝ) ≤ Real.sqrt (G : ℝ) * (G : ℝ) ^ (7 / 8 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hGpos]
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hG1 (by norm_num : (1 : ℝ) ≤ 1 / 2 + 7 / 8)
          have hHge : (H : ℝ) ≤ Real.sqrt (H : ℝ) * (H : ℝ) ^ (7 / 8 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hHpos]
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num : (1 : ℝ) ≤ 1 / 2 + 7 / 8)
          have hinvG : 1 / (Real.sqrt (G : ℝ) * (G : ℝ) ^ (7 / 8 : ℝ)) ≤ 1 / (G : ℝ) :=
            div_le_div_of_nonneg_left zero_le_one hGpos hGge
          have hinvH : 1 / (Real.sqrt (H : ℝ) * (H : ℝ) ^ (7 / 8 : ℝ)) ≤ 1 / (H : ℝ) :=
            div_le_div_of_nonneg_left zero_le_one hHpos hHge
          calc (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (Real.sqrt (Y : ℝ) * (5 * (Y : ℝ) ^ (3 / 8 : ℝ)))
              = 5 * ((1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (Y : ℝ) ^ (7 / 8 : ℝ)) := by
                rw [← hY78]; ring
            _ ≤ 5 * ((1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
                  ((X : ℝ) ^ (7 / 8 : ℝ) / ((G : ℝ) ^ (7 / 8 : ℝ) * (H : ℝ) ^ (7 / 8 : ℝ)))) := by gcongr
            _ = 5 * ((1 / (Real.sqrt (G : ℝ) * (G : ℝ) ^ (7 / 8 : ℝ))) *
                  (1 / (Real.sqrt (H : ℝ) * (H : ℝ) ^ (7 / 8 : ℝ))) * (X : ℝ) ^ (7 / 8 : ℝ)) := by ring
            _ ≤ 5 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * (X : ℝ) ^ (7 / 8 : ℝ)) := by gcongr
        -- Term 6: 8 * Y^(3/4) / √(G H) ≤ 8 * (1/G) * (1/H) * X^(3/4)
        have hT6 : (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
            (Real.sqrt (Y : ℝ) * (8 * (Y : ℝ) ^ (1 / 4 : ℝ))) ≤
            8 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * (X : ℝ) ^ (3 / 4 : ℝ)) := by
          have hY34 : Real.sqrt (Y : ℝ) * (Y : ℝ) ^ (1 / 4 : ℝ) = (Y : ℝ) ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hYpos]; norm_num
          have hGH34 : (Y : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) / ((G : ℝ) ^ (3 / 4 : ℝ) * (H : ℝ) ^ (3 / 4 : ℝ)) := by
            calc (Y : ℝ) ^ (3 / 4 : ℝ) ≤ ((X : ℝ) / ((G : ℝ) * (H : ℝ))) ^ (3 / 4 : ℝ) :=
                  Real.rpow_le_rpow hYpos.le hY_le_div (by norm_num)
              _ = _ := by rw [Real.div_rpow hXpos.le (by positivity), Real.mul_rpow hGpos.le hHpos.le]
          have hGge : (G : ℝ) ≤ Real.sqrt (G : ℝ) * (G : ℝ) ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hGpos]
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hG1 (by norm_num : (1 : ℝ) ≤ 1 / 2 + 3 / 4)
          have hHge : (H : ℝ) ≤ Real.sqrt (H : ℝ) * (H : ℝ) ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hHpos]
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num : (1 : ℝ) ≤ 1 / 2 + 3 / 4)
          have hinvG : 1 / (Real.sqrt (G : ℝ) * (G : ℝ) ^ (3 / 4 : ℝ)) ≤ 1 / (G : ℝ) :=
            div_le_div_of_nonneg_left zero_le_one hGpos hGge
          have hinvH : 1 / (Real.sqrt (H : ℝ) * (H : ℝ) ^ (3 / 4 : ℝ)) ≤ 1 / (H : ℝ) :=
            div_le_div_of_nonneg_left zero_le_one hHpos hHge
          calc (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (Real.sqrt (Y : ℝ) * (8 * (Y : ℝ) ^ (1 / 4 : ℝ)))
              = 8 * ((1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (Y : ℝ) ^ (3 / 4 : ℝ)) := by
                rw [← hY34]; ring
            _ ≤ 8 * ((1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
                  ((X : ℝ) ^ (3 / 4 : ℝ) / ((G : ℝ) ^ (3 / 4 : ℝ) * (H : ℝ) ^ (3 / 4 : ℝ)))) := by gcongr
            _ = 8 * ((1 / (Real.sqrt (G : ℝ) * (G : ℝ) ^ (3 / 4 : ℝ))) *
                  (1 / (Real.sqrt (H : ℝ) * (H : ℝ) ^ (3 / 4 : ℝ))) * (X : ℝ) ^ (3 / 4 : ℝ)) := by ring
            _ ≤ 8 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * (X : ℝ) ^ (3 / 4 : ℝ)) := by gcongr
        have hexp :
            ((1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ))) *
              ((2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) *
                (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ))) =
            (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (2 * (Q : ℝ) * (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ))) +
            (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (2 * (Q : ℝ) * (5 * (Y : ℝ) ^ (3 / 8 : ℝ))) +
            (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (2 * (Q : ℝ) * (8 * (Y : ℝ) ^ (1 / 4 : ℝ))) +
            (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (Real.sqrt (Y : ℝ) * (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ))) +
            (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (Real.sqrt (Y : ℝ) * (5 * (Y : ℝ) ^ (3 / 8 : ℝ))) +
            (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (Real.sqrt (Y : ℝ) * (8 * (Y : ℝ) ^ (1 / 4 : ℝ))) := by ring
        have hnn1 : 0 ≤ (1 / (G : ℝ)) * (1 / (H : ℝ)) * (Δ ^ (1 / 4 : ℝ) * (X : ℝ)) := by positivity
        have hnn2 : 0 ≤ (1 / (G : ℝ)) * (1 / (H : ℝ)) * ((Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ)) := by positivity
        have hnn3 : 0 ≤ (1 / (G : ℝ)) * (1 / (H : ℝ)) * (X : ℝ) ^ (7 / 8 : ℝ) := by positivity
        have hnn4 : 0 ≤ (1 / (G : ℝ)) * (1 / (H : ℝ)) * (X : ℝ) ^ (3 / 4 : ℝ) := by positivity
        have hnn5 : 0 ≤ (1 / (G : ℝ) ^ (1 - (1 / 8 : ℝ))) * (1 / (H : ℝ) ^ (1 - (1 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) := by positivity
        have hnn6 : 0 ≤ (1 / (G : ℝ) ^ (1 - (1 / 4 : ℝ))) * (1 / (H : ℝ) ^ (1 - (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) := by positivity
        linarith only [hexp, hT1, hT2, hT3, hT4, hT5, hT6, hnn1, hnn2, hnn3, hnn4, hnn5, hnn6]
      have hconst : 16 * (2 * L * 600 * (C_α * C_β * L * (20 * L) ^ 64)) ≤ 40000 * C_α * C_β * (20 * L) ^ 66 := by
        have hL20 : L ^ 2 ≤ (20 * L) ^ 2 := by nlinarith only [hL1]
        have hpow66 : (20 * L) ^ 2 * (20 * L) ^ 64 = (20 * L) ^ 66 := by rw [← pow_add]
        have halg : ∀ p : ℝ, 16 * (2 * L * 600 * (C_α * C_β * L * p)) = 19200 * C_α * C_β * (L ^ 2 * p) :=
          fun p => by ring
        calc 16 * (2 * L * 600 * (C_α * C_β * L * (20 * L) ^ 64))
            = 19200 * C_α * C_β * (L ^ 2 * (20 * L) ^ 64) := halg _
          _ ≤ 19200 * C_α * C_β * ((20 * L) ^ 2 * (20 * L) ^ 64) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL20 (pow_nonneg h20L0.le 64)) (by positivity)
          _ = 19200 * C_α * C_β * (20 * L) ^ 66 := by rw [hpow66]
          _ ≤ 40000 * C_α * C_β * (20 * L) ^ 66 := by
              have hnn : 0 ≤ C_α * C_β * (20 * L) ^ 66 := mul_nonneg (by positivity) (pow_nonneg h20L0.le 66)
              nlinarith only [hnn]
      have hP64_nn : 0 ≤ (20 * L) ^ 64 := pow_nonneg h20L0.le 64
      have halg1 : ∀ p : ℝ,
          (((gTau g : ℝ) / Real.sqrt (G : ℝ)) * ((gTau h : ℝ) / Real.sqrt (H : ℝ))) *
            ((2 * L) * (600 * (2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) *
              (C_α * C_β * L * (gTau g : ℝ) * p *
                (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ))))) =
          (2 * L * 600 * (C_α * C_β * L * p)) * ((gTau g : ℝ) ^ 2 * (gTau h : ℝ)) *
            (((1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ))) *
              ((2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) *
                (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ)))) :=
        fun p => by ring
      have halg2 : ∀ p : ℝ,
          (2 * L * 600 * (C_α * C_β * L * p)) * ((gTau g : ℝ) ^ 2 * (gTau h : ℝ)) *
            (16 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) *
                (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                  (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
              (1 / (G : ℝ) ^ (1 - (1 / 8 : ℝ))) * (1 / (H : ℝ) ^ (1 - (1 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
              (1 / (G : ℝ) ^ (1 - (1 / 4 : ℝ))) * (1 / (H : ℝ) ^ (1 - (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)))) =
          (16 * (2 * L * 600 * (C_α * C_β * L * p))) *
            (((gTau g : ℝ) ^ 2 / (G : ℝ)) * ((gTau h : ℝ) / (H : ℝ)) *
                (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                  (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
             ((gTau g : ℝ) ^ 2 / (G : ℝ) ^ (1 - (1 / 8 : ℝ))) *
                ((gTau h : ℝ) / (H : ℝ) ^ (1 - (1 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
             ((gTau g : ℝ) ^ 2 / (G : ℝ) ^ (1 - (1 / 4 : ℝ))) *
                ((gTau h : ℝ) / (H : ℝ) ^ (1 - (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) :=
        fun p => by ring
      calc (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
            ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
              (1 / (gPhi c : ℝ)) *
                (if hc : c = 0 then 0 else
                  letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                  ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                      (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                    ‖∑ z' ∈ Ann, b z' * gCharEval χ z'‖)
          ≤ (((gTau g : ℝ) / Real.sqrt (G : ℝ)) * ((gTau h : ℝ) / Real.sqrt (H : ℝ))) *
              ((2 * L) * (600 * (2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) * Real.sqrt (∑ z' ∈ Ann, ‖b z'‖ ^ 2))) :=
            mul_le_mul hphi_lcm hdyad_sum
              (Finset.sum_nonneg fun c _ => mul_nonneg (by positivity) (by
                split_ifs
                · exact le_rfl
                · exact Finset.sum_nonneg fun _ _ => norm_nonneg _))
              (by positivity)
        _ ≤ (((gTau g : ℝ) / Real.sqrt (G : ℝ)) * ((gTau h : ℝ) / Real.sqrt (H : ℝ))) *
              ((2 * L) * (600 * (2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) *
                (C_α * C_β * L * (gTau g : ℝ) * (20 * L) ^ 64 *
                  (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ))))) := by
            gcongr
        _ = (2 * L * 600 * (C_α * C_β * L * (20 * L) ^ 64)) * ((gTau g : ℝ) ^ 2 * (gTau h : ℝ)) *
              (((1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ))) *
                ((2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) *
                  (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ)))) :=
            halg1 _
        _ ≤ (2 * L * 600 * (C_α * C_β * L * (20 * L) ^ 64)) * ((gTau g : ℝ) ^ 2 * (gTau h : ℝ)) *
              (16 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) *
                  (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                    (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
                (1 / (G : ℝ) ^ (1 - (1 / 8 : ℝ))) * (1 / (H : ℝ) ^ (1 - (1 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
                (1 / (G : ℝ) ^ (1 - (1 / 4 : ℝ))) * (1 / (H : ℝ) ^ (1 - (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left h6terms (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) hP64_nn)) (by positivity))
        _ = (16 * (2 * L * 600 * (C_α * C_β * L * (20 * L) ^ 64))) *
              (((gTau g : ℝ) ^ 2 / (G : ℝ)) * ((gTau h : ℝ) / (H : ℝ)) *
                  (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                    (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
               ((gTau g : ℝ) ^ 2 / (G : ℝ) ^ (1 - (1 / 8 : ℝ))) *
                  ((gTau h : ℝ) / (H : ℝ) ^ (1 - (1 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
               ((gTau g : ℝ) ^ 2 / (G : ℝ) ^ (1 - (1 / 4 : ℝ))) *
                  ((gTau h : ℝ) / (H : ℝ) ^ (1 - (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) :=
            halg2 _
        _ ≤ (40000 * C_α * C_β * (20 * L) ^ 66) * _ :=
            mul_le_mul_of_nonneg_right hconst (by positivity)

/-- Piece 1: Boundary-strip bound summed over all `g, h ≤ Q` and all conductors `1 < gnorm c ≤ Q`. -/
lemma boundary_strip_total_bound {X Q M_max K_max : ℕ} (hX : 2 ≤ X) (hQ : 1 ≤ Q) (hQX : Q ≤ X)
    {C_α C_β Δ : ℝ} (hCα : 1 ≤ C_α) (hCβ : 1 ≤ C_β) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    {α β : ZInt → ℂ}
    (hα : ∀ m ∈ gPrimaryBall M_max, ‖α m‖ ≤ C_α * (gTau m : ℝ))
    (hβ : ∀ k ∈ gPrimaryBall K_max, ‖β k‖ ≤ C_β * (Real.log (X : ℝ) + 1))
    (J : ℕ) :
    let R := 1 + Δ
    let L := Real.log (X : ℝ) + 1
    ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
      (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ‖∑ z' ∈ (gPrimaryBall (X / (gnorm g * gnorm h))).filter
                    (fun z' => ((X / (gnorm g * gnorm h) : ℕ) : ℝ) / R < (gnorm z' : ℝ)),
                  gBoundaryCoeff X M_max K_max α β g h R J z' * gCharEval χ z'‖) ≤
      (10 ^ 8 : ℝ) * C_α * C_β * (20 * L) ^ 74 *
        (Δ ^ (1 / 4 : ℝ) * (X : ℝ) +
          (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
          (Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) +
          (Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
          (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) := by
  intro R L
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hCα0 : 0 < C_α := by linarith only [hCα]
  have hCβ0 : 0 < C_β := by linarith only [hCβ]
  have hL1 : (1 : ℝ) ≤ L := by dsimp only [L]; linarith only [Real.log_nonneg hX1]
  have h20L1 : (1 : ℝ) ≤ 20 * L := by linarith only [hL1]
  have h20L0 : 0 < 20 * L := by linarith only [h20L1]
  have hlogQ_nn : 0 ≤ 20 * (Real.log (Q : ℝ) + 1) := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    linarith only [Real.log_nonneg hQ1]
  have hlogQ_le : Real.log (Q : ℝ) + 1 ≤ L := by
    dsimp only [L]; linarith only [Real.log_le_log hQpos (by exact_mod_cast hQX : (Q : ℝ) ≤ (X : ℝ))]
  have hper_gh : ∀ g ∈ gPrimaryBall Q, ∀ h ∈ gPrimaryBall Q,
      (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ‖∑ z' ∈ (gPrimaryBall (X / (gnorm g * gnorm h))).filter
                    (fun z' => ((X / (gnorm g * gnorm h) : ℕ) : ℝ) / R < (gnorm z' : ℝ)),
                  gBoundaryCoeff X M_max K_max α β g h R J z' * gCharEval χ z'‖) ≤
      (40000 * C_α * C_β * (20 * L) ^ 66) *
        (((gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) * ((gTau h : ℝ) / (gnorm h : ℝ)) *
            (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
              (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
         ((gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 8 : ℝ))) *
            ((gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
         ((gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 4 : ℝ))) *
            ((gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) :=
    fun _ hg _ hh => boundary_strip_per_gh hX hQ hQX hCα hCβ hΔ hΔ1 hα hβ J hg hh
  -- Now sum hper_gh over g, h ∈ gPrimaryBall Q using sum_gTau_pow_div_gnorm_rpow_le
  have hsum_g0 : ∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ≤ (20 * L) ^ 4 := by
    have h := sum_gTau_pow_div_gnorm_le 2 hQ
    have h4 : (2 ^ 2 : ℕ) = 4 := by norm_num
    rw [h4] at h
    exact h.trans (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 4)
  have hsum_h0 : ∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ) ≤ (20 * L) ^ 2 := by
    have h := sum_gTau_pow_div_gnorm_le 1 hQ
    simp only [pow_one] at h
    exact h.trans (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 2)
  have hsum_g18 : ∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 8 : ℝ)) ≤
      (Q : ℝ) ^ (1 / 8 : ℝ) * (20 * L) ^ 4 := by
    have h := sum_gTau_pow_div_gnorm_rpow_le 2 hQ (by norm_num : (0 : ℝ) ≤ 1 / 8)
    have h4 : (2 ^ 2 : ℕ) = 4 := by norm_num
    rw [h4] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 4) (by positivity))
  have hsum_h18 : ∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 8 : ℝ)) ≤
      (Q : ℝ) ^ (1 / 8 : ℝ) * (20 * L) ^ 2 := by
    have h := sum_gTau_pow_div_gnorm_rpow_le 1 hQ (by norm_num : (0 : ℝ) ≤ 1 / 8)
    simp only [pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 2) (by positivity))
  have hsum_g14 : ∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 4 : ℝ)) ≤
      (Q : ℝ) ^ (1 / 4 : ℝ) * (20 * L) ^ 4 := by
    have h := sum_gTau_pow_div_gnorm_rpow_le 2 hQ (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h4 : (2 ^ 2 : ℕ) = 4 := by norm_num
    rw [h4] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 4) (by positivity))
  have hsum_h14 : ∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 4 : ℝ)) ≤
      (Q : ℝ) ^ (1 / 4 : ℝ) * (20 * L) ^ 2 := by
    have h := sum_gTau_pow_div_gnorm_rpow_le 1 hQ (by norm_num : (0 : ℝ) ≤ 1 / 4)
    simp only [pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 2) (by positivity))
  have hsum_sep : ∀ (f1 f2 : ZInt → ℝ) (c : ℝ),
      ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q, f1 g * f2 h * c =
        (∑ g ∈ gPrimaryBall Q, f1 g) * (∑ h ∈ gPrimaryBall Q, f2 h) * c := fun f1 f2 c => by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  have hQ54 : (Q : ℝ) ^ (1 / 8 : ℝ) * (Q : ℝ) ^ (1 / 8 : ℝ) * (Q : ℝ) = (Q : ℝ) ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_add hQpos, ← Real.rpow_add_one hQpos.ne']; norm_num
  have hQ32 : (Q : ℝ) ^ (1 / 4 : ℝ) * (Q : ℝ) ^ (1 / 4 : ℝ) * (Q : ℝ) = (Q : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hQpos, ← Real.rpow_add_one hQpos.ne']; norm_num
  calc ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q, _
      ≤ ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
          (40000 * C_α * C_β * (20 * L) ^ 66) *
            (((gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) * ((gTau h : ℝ) / (gnorm h : ℝ)) *
                (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                  (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
             ((gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 8 : ℝ))) *
                ((gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
             ((gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 4 : ℝ))) *
                ((gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) :=
        Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun h hh => hper_gh g hg h hh
    _ = (40000 * C_α * C_β * (20 * L) ^ 66) *
          ((∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) *
              (∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ)) *
              (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
           (∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 8 : ℝ))) *
              (∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 8 : ℝ))) *
              ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
           (∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 4 : ℝ))) *
              (∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 4 : ℝ))) *
              ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_sep]
    _ ≤ (40000 * C_α * C_β * (20 * L) ^ 66) *
          (((20 * L) ^ 4 * (20 * L) ^ 2) *
              (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
           (((Q : ℝ) ^ (1 / 8 : ℝ) * (20 * L) ^ 4) * ((Q : ℝ) ^ (1 / 8 : ℝ) * (20 * L) ^ 2)) *
              ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
           (((Q : ℝ) ^ (1 / 4 : ℝ) * (20 * L) ^ 4) * ((Q : ℝ) ^ (1 / 4 : ℝ) * (20 * L) ^ 2)) *
              ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have ha : (∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) *
            (∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ)) ≤ (20 * L) ^ 4 * (20 * L) ^ 2 :=
          mul_le_mul hsum_g0 hsum_h0 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        have hb : (∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 8 : ℝ))) *
            (∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 8 : ℝ))) ≤
            ((Q : ℝ) ^ (1 / 8 : ℝ) * (20 * L) ^ 4) * ((Q : ℝ) ^ (1 / 8 : ℝ) * (20 * L) ^ 2) :=
          mul_le_mul hsum_g18 hsum_h18 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        have hc : (∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 4 : ℝ))) *
            (∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 4 : ℝ))) ≤
            ((Q : ℝ) ^ (1 / 4 : ℝ) * (20 * L) ^ 4) * ((Q : ℝ) ^ (1 / 4 : ℝ) * (20 * L) ^ 2) :=
          mul_le_mul hsum_g14 hsum_h14 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        gcongr
    _ = 40000 * C_α * C_β * (20 * L) ^ 72 *
          (Δ ^ (1 / 4 : ℝ) * (X : ℝ) +
            (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
            (Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) +
            (Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
            (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) := by
        have hP72 : (20 * L) ^ 66 * ((20 * L) ^ 4 * (20 * L) ^ 2) = (20 * L) ^ 72 := by
          rw [← pow_add, ← pow_add]
        have halg : ∀ p66 p4 p2 : ℝ,
            (40000 * C_α * C_β * p66) *
              ((p4 * p2) *
                  (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                    (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
               (((Q : ℝ) ^ (1 / 8 : ℝ) * p4) * ((Q : ℝ) ^ (1 / 8 : ℝ) * p2)) *
                  ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
               (((Q : ℝ) ^ (1 / 4 : ℝ) * p4) * ((Q : ℝ) ^ (1 / 4 : ℝ) * p2)) *
                  ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) =
            40000 * C_α * C_β * (p66 * (p4 * p2)) *
              (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                ((Q : ℝ) ^ (1 / 8 : ℝ) * (Q : ℝ) ^ (1 / 8 : ℝ) * (Q : ℝ)) * (X : ℝ) ^ (3 / 8 : ℝ) +
                ((Q : ℝ) ^ (1 / 4 : ℝ) * (Q : ℝ) ^ (1 / 4 : ℝ) * (Q : ℝ)) * (X : ℝ) ^ (1 / 4 : ℝ) +
                (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) := fun _ _ _ => by ring
        calc (40000 * C_α * C_β * (20 * L) ^ 66) *
              (((20 * L) ^ 4 * (20 * L) ^ 2) *
                  (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                    (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
               (((Q : ℝ) ^ (1 / 8 : ℝ) * (20 * L) ^ 4) * ((Q : ℝ) ^ (1 / 8 : ℝ) * (20 * L) ^ 2)) *
                  ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
               (((Q : ℝ) ^ (1 / 4 : ℝ) * (20 * L) ^ 4) * ((Q : ℝ) ^ (1 / 4 : ℝ) * (20 * L) ^ 2)) *
                  ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)))
            = 40000 * C_α * C_β * ((20 * L) ^ 66 * ((20 * L) ^ 4 * (20 * L) ^ 2)) *
                (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                  ((Q : ℝ) ^ (1 / 8 : ℝ) * (Q : ℝ) ^ (1 / 8 : ℝ) * (Q : ℝ)) * (X : ℝ) ^ (3 / 8 : ℝ) +
                  ((Q : ℝ) ^ (1 / 4 : ℝ) * (Q : ℝ) ^ (1 / 4 : ℝ) * (Q : ℝ)) * (X : ℝ) ^ (1 / 4 : ℝ) +
                  (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) := halg _ _ _
          _ = _ := by rw [hP72, hQ54, hQ32]
    _ ≤ (10 ^ 8 : ℝ) * C_α * C_β * (20 * L) ^ 74 * _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hpow : (20 * L) ^ 72 ≤ (20 * L) ^ 74 := pow_le_pow_right₀ h20L1 (by norm_num)
        have h4 : (40000 : ℝ) ≤ 10 ^ 8 := by norm_num
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hCα0.le) hCβ0.le)
          hpow (pow_nonneg h20L0.le 72) (by positivity)

end

end Zneg2Chen

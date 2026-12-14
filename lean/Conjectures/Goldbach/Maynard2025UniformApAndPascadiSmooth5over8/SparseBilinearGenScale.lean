import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.SparseBilinearGenScaleCore

/-!
Layer 4 (Part 5c): Generalization of `bilDiff_sieve_pairs_level_kb` to arbitrary integer
`scale ≥ 1` (`N₀ ≤ 16 * scale * B * U₀`, `B ≤ K_B * U₀`, `Pairs ⊆ [U₀, 4 U₀]²` coprime,
level `g_tot * u * v`, `Q_lev = g_tot * U₀²`), carrying `(scale : ℝ) ^ 2` and `K_B ^ 2` on the RHS.

Exports:
- `bilDiff_sieve_pairs_level_kb_scale`
-/

noncomputable section

namespace PascadiTwf.Bilinear

open Finset Filter MeasureTheory Set FourierTransform Real
open scoped UpperHalfPlane ComplexConjugate BigOperators ContDiff Topology

open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open PascadiTwf.Exc
open PascadiTwf.Sparse
open PascadiTwf.Weighted
open PascadiTwf.Watt

private theorem bilDiff_pairs_scale_caseC2_le {U₀ scale c X τ_div : ℕ} {B N₀ : ℝ}
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale) (hc : 1 ≤ c) (hB1 : 1 ≤ B)
    (Pairs : Finset (ℕ × ℕ))
    (hPairs : ∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2)
    (εp : (ℕ × ℕ) → ℤ) (hεp : ∀ p ∈ Pairs, |εp p| = 1)
    (hX2 : 4 * (⌈64 * heightK * (scale : ℝ) * (c : ℝ) * (U₀ : ℝ) ^ 2⌉).toNat ^ 2 + scale ^ 2 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div) :
    let Q_pair : ℝ := (U₀ : ℝ) ^ 2
    let R_max : ℤ := ⌈64 * heightK * (scale : ℝ) * (c : ℝ) * Q_pair⌉
    let K_box : Finset ℤ := Finset.Icc (-(4 * (U₀ : ℤ))) (4 * (U₀ : ℤ))
    (∑ p ∈ Pairs,
      if hq : c * p.1 * p.2 ≠ 0 then
        haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
        ∑ w : (ZMod (c * p.1 * p.2))ˣ,
          ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
            ∑ k ∈ K_box, ∑ l ∈ K_box,
              if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                  r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                  (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                  radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
              else 0
      else 0) ≤
    8 * (scale : ℝ) * (49 * max 1 ((U₀ : ℝ) / B)) ^ 2 * (τ_div : ℝ) ^ 2 * (U₀ : ℝ) := by
  intro Q_pair R_max K_box
  have hK1 := one_le_heightK
  have hRmax_nn : 0 ≤ R_max := Int.ceil_nonneg (by positivity)
  have hsc2_ne : (-(scale : ℤ) ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 2 (by omega))
  have hsc2_X : (-(scale : ℤ) ^ 2).natAbs ≤ X := by
    rw [Int.natAbs_neg, show ((scale : ℤ) ^ 2) = ((scale ^ 2 : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
    omega
  set RR := Finset.Icc (-R_max) R_max ×ˢ Finset.Icc (-R_max) R_max
  set KK := K_box ×ˢ K_box
  let cntC2 (r r' k l : ℤ) : ℝ :=
    ∑ p ∈ Pairs,
      if hq : c * p.1 * p.2 ≠ 0 then
        haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
        (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter fun w =>
          bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
          r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
          (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0).card : ℝ)
      else 0
  have hcnt_le (r r' k l : ℤ) (hr : r ∈ Finset.Icc (-R_max) R_max) (hr' : r' ∈ Finset.Icc (-R_max) R_max) :
      cntC2 r r' k l ≤
        if (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) = -(scale : ℤ) ^ 2 then
          4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) else 0 := by
    unfold cntC2
    by_cases hss : (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) = -(scale : ℤ) ^ 2
    · rw [ite_eq_left hss]
      by_cases hMv0 : r * r' + (scale : ℤ) ^ 2 = 0
      · have h0 : ∀ p ∈ Pairs,
            (if hq : c * p.1 * p.2 ≠ 0 then
              haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
              (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter fun w =>
                bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0).card : ℝ)
            else 0) = 0 := fun p _ => by
          split_ifs with hq
          · simp [hMv0]
          · rfl
        rw [Finset.sum_eq_zero h0]; positivity
      · set Mv : ℕ := (r * r' + (scale : ℤ) ^ 2).natAbs
        have hMv_pos : 0 < Mv := Int.natAbs_pos.mpr hMv0
        have hMv_X : Mv ≤ X := (natAbs_Mv_scale_le hRmax_nn hr hr').trans (by dsimp only [R_max, Q_pair]; omega)
        let Act := Pairs.filter (fun p => p.2 ∣ Mv)
        have hper_p (p : ℕ × ℕ) (hp : p ∈ Pairs) :
            (if hq : c * p.1 * p.2 ≠ 0 then
              haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
              (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter fun w =>
                bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0).card : ℝ)
            else 0) ≤ if p ∈ Act then (scale : ℝ) else 0 := by
          split_ifs with hq hact
          · have : NeZero (c * p.1 * p.2) := ⟨hq⟩
            have hpr := hPairs p hp
            have hsub : (Finset.univ.filter fun w : (ZMod (c * p.1 * p.2))ˣ =>
                bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0) ⊆
                Finset.univ.filter (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l) :=
              fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1⟩
            exact_mod_cast (Finset.card_le_card hsub).trans
              (card_units_bilValid_scale_le hscale hc hpr.2.2.2.2 (hεp p hp) r r' k l)
          · have : NeZero (c * p.1 * p.2) := ⟨hq⟩
            suffices hempty : (Finset.univ.filter fun w : (ZMod (c * p.1 * p.2))ˣ =>
                bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0) = ∅ by
              rw [hempty, Finset.card_empty, Nat.cast_zero]
            refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw => hact ?_
            have hv := (Finset.mem_filter.mp hw).2.1
            have h1 := bilValid_dvd_rr' (hεp p hp) hv
            have hd_v : p.2 ∣ Mv := Int.natCast_dvd.mp (dvd_trans ⟨(c : ℤ), by push_cast; ring⟩ h1)
            exact Finset.mem_filter.mpr ⟨hp, hd_v⟩
          · positivity
          · exact le_rfl
        have hAct_sub : Act ⊆ Finset.Icc U₀ (4 * U₀) ×ˢ Mv.divisors := fun p hp => by
          have hm := Finset.mem_filter.mp hp
          have hpr := hPairs p hm.1
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.1, hpr.2.1⟩,
            Nat.mem_divisors.mpr ⟨hm.2, hMv_pos.ne'⟩⟩
        have hAct_card : (Act.card : ℝ) ≤ 4 * (U₀ : ℝ) * (τ_div : ℝ) := by
          have h1 : Act.card ≤ (3 * U₀ + 1) * Mv.divisors.card := by
            refine (Finset.card_le_card hAct_sub).trans ?_
            rw [Finset.card_product, Nat.card_Icc, show 4 * U₀ + 1 - U₀ = 3 * U₀ + 1 by omega]
          have h2 : Act.card ≤ (4 * U₀) * τ_div := h1.trans (Nat.mul_le_mul (by omega) (hτ Mv hMv_pos hMv_X))
          have h3 : (Act.card : ℝ) ≤ (4 * (U₀ : ℝ)) * (τ_div : ℝ) := by exact_mod_cast h2
          linarith
        calc ∑ p ∈ Pairs, _ ≤ ∑ p ∈ Pairs, if p ∈ Act then (scale : ℝ) else 0 := Finset.sum_le_sum hper_p
          _ = (Act.card : ℝ) * (scale : ℝ) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
              Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * (U₀ : ℝ) * (τ_div : ℝ)) * (scale : ℝ) := mul_le_mul_of_nonneg_right hAct_card (Nat.cast_nonneg _)
          _ = 4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) := by ring
    · rw [ite_eq_right hss]
      refine Finset.sum_nonpos fun p _ => ?_
      split_ifs with hq
      · have : NeZero (c * p.1 * p.2) := ⟨hq⟩
        suffices hempty : (Finset.univ.filter fun w : (ZMod (c * p.1 * p.2))ˣ =>
            bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
            r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0) = ∅ by
          rw [hempty, Finset.card_empty, Nat.cast_zero]
        refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw => hss (by linarith [(Finset.mem_filter.mp hw).2.2.2])
      · exact le_rfl
  have hle_drop :
      (∑ p ∈ Pairs,
        if hq : c * p.1 * p.2 ≠ 0 then
          haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
          ∑ w : (ZMod (c * p.1 * p.2))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                    (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                  gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                else 0
        else 0) ≤
      ∑ kl ∈ KK, ∑ rr ∈ RR,
        cntC2 rr.1 rr.2 kl.1 kl.2 * (gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2) := by
    have hstep1 : ∀ p ∈ Pairs,
        (if hq : c * p.1 * p.2 ≠ 0 then
          haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
          ∑ w : (ZMod (c * p.1 * p.2))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                    (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                  gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                else 0
        else 0) ≤
        ∑ kl ∈ KK, ∑ rr ∈ RR,
          (if hq : c * p.1 * p.2 ≠ 0 then
            haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
            (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter fun w =>
              bilValid scale c p.1 p.2 (εp p) w rr.1 rr.2 kl.1 kl.2 ∧
              rr.1 * rr.2 + (scale : ℤ) ^ 2 ≠ 0 ∧
              (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) + (scale : ℤ) ^ 2 = 0).card : ℝ)
          else 0) * (gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2) := fun p _ => by
      split_ifs with hq
      · have : NeZero (c * p.1 * p.2) := ⟨hq⟩
        have hprod : ∀ w : (ZMod (c * p.1 * p.2))ˣ,
            (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                    (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                  gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                else 0) ≤
            ∑ kl ∈ KK, ∑ rr ∈ RR,
              if bilValid scale c p.1 p.2 (εp p) w rr.1 rr.2 kl.1 kl.2 ∧
                  rr.1 * rr.2 + (scale : ℤ) ^ 2 ≠ 0 ∧
                  (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) + (scale : ℤ) ^ 2 = 0 then
                gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2
              else 0 := fun w => by
          rw [Finset.sum_comm (s := KK) (t := RR)]; unfold RR KK; rw [Finset.sum_product]
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun r' _ => ?_
          rw [Finset.sum_product]
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
          split_ifs
          · have h1 := radWeightQ_le_one N₀ scale c Q_pair r
            have h2 := radWeightQ_le_one N₀ scale c Q_pair r'
            have h12 : radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r' ≤ 1 :=
              (mul_le_mul h1 h2 (radWeightQ_pos _ _ _ _ _).le zero_le_one).trans_eq (mul_one 1)
            calc gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                  radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                = (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2) *
                    (radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r') := by ring
              _ ≤ (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2) * 1 :=
                mul_le_mul_of_nonneg_left h12 (by positivity)
              _ = gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 := mul_one _
          · exact le_rfl
        refine (Finset.sum_le_sum fun w _ => hprod w).trans_eq ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun kl _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun rr _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      · simp
    refine (Finset.sum_le_sum hstep1).trans_eq ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun kl _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun rr _ => ?_
    unfold cntC2; rw [Finset.sum_mul]
  refine hle_drop.trans ?_
  have hinner_kl (kl : ℤ × ℤ) :
      (∑ rr ∈ RR, cntC2 rr.1 rr.2 kl.1 kl.2 * (gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2)) ≤
        (8 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) ^ 2) * (gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2) := by
    have h1 :
        (∑ rr ∈ RR, cntC2 rr.1 rr.2 kl.1 kl.2 * (gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2)) ≤
        (∑ rr ∈ RR, if (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) = -(scale : ℤ) ^ 2 then
          4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) else 0) * (gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun rr hrr => ?_
      have hrrp := Finset.mem_product.mp hrr
      exact mul_le_mul_of_nonneg_right (hcnt_le _ _ _ _ hrrp.1 hrrp.2) (by positivity)
    refine h1.trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard_ss :
        ((RR.filter fun rr => (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) = -(scale : ℤ) ^ 2).card : ℝ) ≤
          2 * (τ_div : ℝ) := by
      set S1 := (Finset.Icc (-R_max) R_max).image (fun r => r + (c : ℤ) * kl.1)
      set S2 := (Finset.Icc (-R_max) R_max).image (fun r' => r' + (c : ℤ) * kl.2)
      have hinj : Set.InjOn (fun rr : ℤ × ℤ => (rr.1 + (c : ℤ) * kl.1, rr.2 + (c : ℤ) * kl.2))
          ((RR.filter fun rr => (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) = -(scale : ℤ) ^ 2) : Set (ℤ × ℤ)) :=
        fun a _ b _ hab => by
          obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hab; dsimp only at h1 h2
          exact Prod.ext (by linarith) (by linarith)
      have hsub : (RR.filter fun rr => (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) = -(scale : ℤ) ^ 2).image
          (fun rr : ℤ × ℤ => (rr.1 + (c : ℤ) * kl.1, rr.2 + (c : ℤ) * kl.2)) ⊆
          (S1 ×ˢ S2).filter fun ss => ss.1 * ss.2 = -(scale : ℤ) ^ 2 := by
        intro ss hss
        obtain ⟨rr, hrr, rfl⟩ := Finset.mem_image.mp hss
        have hrrf := Finset.mem_filter.mp hrr
        have hrrp := Finset.mem_product.mp hrrf.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hrrp.1,
          Finset.mem_image_of_mem _ hrrp.2⟩, hrrf.2⟩
      have hle_n : (RR.filter fun rr => (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) = -(scale : ℤ) ^ 2).card ≤
          2 * τ_div := by
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card hsub).trans (card_int_mul_eq_le hsc2_ne hsc2_X hτ (S1 ×ˢ S2))
      exact_mod_cast hle_n
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc _ ≤ (2 * (τ_div : ℝ)) * (4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_ss (by positivity)
      _ = 8 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) ^ 2 := by ring
  refine (Finset.sum_le_sum fun kl _ => hinner_kl kl).trans ?_
  rw [← Finset.mul_sum]
  have hfact_kl : (∑ kl ∈ KK, gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2) =
      (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2) ^ 2 := by
    unfold KK; rw [Finset.sum_product, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
  rw [hfact_kl]
  have hgap := sum_gapWeightU_sq_le hU₀ hB1
  have hgap_nn : 0 ≤ ∑ k ∈ K_box, gapWeightU B U₀ k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc (8 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) ^ 2) * (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2) ^ 2
      ≤ (8 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) ^ 2) * (49 * max 1 ((U₀ : ℝ) / B)) ^ 2 := by gcongr
    _ = 8 * (scale : ℝ) * (49 * max 1 ((U₀ : ℝ) / B)) ^ 2 * (τ_div : ℝ) ^ 2 * (U₀ : ℝ) := by ring

/-! ### 4. Off-diagonal assembly and main theorem `bilDiff_sieve_pairs_level_kb_scale` -/

private theorem B2N02_U_le_T1_kb_scale {U₀ scale : ℕ} {B N₀ K_B : ℝ}
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale) (hB1 : 1 ≤ B) (hKB : 1 ≤ K_B) (hB2 : B ≤ K_B * (U₀ : ℝ))
    (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ)) :
    B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 2) ≤
      256 * K_B ^ 2 * ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))) := by
  have hBpos : 0 < B := by linarith
  have hNpos : 0 < N₀ := by linarith
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀)
  have hscpos : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hscale)
  have hB2U2 : B ^ 2 ≤ K_B ^ 2 * (U₀ : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ hBpos.le hB2 2
    linarith [show (K_B * (U₀ : ℝ)) ^ 2 = K_B ^ 2 * (U₀ : ℝ) ^ 2 by ring]
  rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity), le_min_iff]
  constructor
  · have hN2_sq : N₀ ^ 2 ≤ 256 * (scale : ℝ) ^ 2 * B ^ 2 * (U₀ : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ hNpos.le hN2 2
      linarith [show (16 * (scale : ℝ) * B * (U₀ : ℝ)) ^ 2 = 256 * (scale : ℝ) ^ 2 * B ^ 2 * (U₀ : ℝ) ^ 2 by ring]
    rw [div_le_iff₀ (by positivity)]
    calc B ^ 2 * N₀ ^ 2 ≤ B ^ 2 * (256 * (scale : ℝ) ^ 2 * B ^ 2 * (U₀ : ℝ) ^ 2) := by gcongr
      _ = 256 * (scale : ℝ) ^ 2 * B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 := by ring
      _ ≤ 256 * (scale : ℝ) ^ 2 * (K_B ^ 2 * (U₀ : ℝ) ^ 2) * (U₀ : ℝ) ^ 2 * B ^ 2 := by gcongr
      _ = 256 * K_B ^ 2 * ((U₀ : ℝ) ^ 2 * B ^ 2 * 1) * ((scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 2) := by ring
  · rw [div_le_iff₀ (by positivity)]
    have hrhs : 256 * K_B ^ 2 * ((U₀ : ℝ) ^ 2 * B ^ 2 * (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))) *
        ((scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 2) =
        256 * K_B ^ 2 * (scale : ℝ) * B * N₀ * (U₀ : ℝ) ^ 3 := by
      field_simp [hBpos.ne', hUpos.ne', hscpos.ne']
    rw [hrhs]
    calc B ^ 2 * N₀ ^ 2 = B ^ 2 * N₀ * N₀ := by ring
      _ ≤ B ^ 2 * N₀ * (16 * (scale : ℝ) * B * (U₀ : ℝ)) := by gcongr
      _ = 16 * (scale : ℝ) * B * N₀ * B ^ 2 * (U₀ : ℝ) := by ring
      _ ≤ 16 * (scale : ℝ) * B * N₀ * (K_B ^ 2 * (U₀ : ℝ) ^ 2) * (U₀ : ℝ) := by gcongr
      _ = 16 * K_B ^ 2 * (scale : ℝ) * B * N₀ * (U₀ : ℝ) ^ 3 := by ring
      _ ≤ 256 * K_B ^ 2 * (scale : ℝ) * B * N₀ * (U₀ : ℝ) ^ 3 := by gcongr; norm_num

private theorem B2D2N02_U_le_T1_kb_scale {U₀ scale : ℕ} {B N₀ K_B : ℝ}
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale) (hB1 : 1 ≤ B) (hKB : 1 ≤ K_B) (hB2 : B ≤ K_B * (U₀ : ℝ))
    (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ)) :
    B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 3) ≤
      256 * K_B ^ 2 * ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))) := by
  have hBpos : 0 < B := by linarith
  have hNpos : 0 < N₀ := by linarith
  have hU1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU₀
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := lt_of_lt_of_le zero_lt_one hU1
  have hscpos : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hscale)
  have hBD : B * max 1 ((U₀ : ℝ) / B) ≤ K_B * (U₀ : ℝ) := by
    rw [mul_max_of_nonneg _ _ hBpos.le, mul_one, mul_div_cancel₀ _ hBpos.ne']
    exact max_le hB2 (le_mul_of_one_le_left hUpos.le hKB)
  have hBD2 : B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 ≤ K_B ^ 2 * (U₀ : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hBD 2
    linarith [show (B * max 1 ((U₀ : ℝ) / B)) ^ 2 = B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 by ring,
      show (K_B * (U₀ : ℝ)) ^ 2 = K_B ^ 2 * (U₀ : ℝ) ^ 2 by ring]
  have h1 : B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 3) ≤
      K_B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * (U₀ : ℝ)) := by
    calc B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 3)
        ≤ (K_B ^ 2 * (U₀ : ℝ) ^ 2) * N₀ ^ 2 / ((scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 3) := by gcongr
      _ = K_B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * (U₀ : ℝ)) := by field_simp [hUpos.ne', hscpos.ne']
  refine h1.trans ?_
  rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity), le_min_iff]
  constructor
  · have hN2_sq : N₀ ^ 2 ≤ 256 * (scale : ℝ) ^ 2 * B ^ 2 * (U₀ : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ hNpos.le hN2 2
      linarith [show (16 * (scale : ℝ) * B * (U₀ : ℝ)) ^ 2 = 256 * (scale : ℝ) ^ 2 * B ^ 2 * (U₀ : ℝ) ^ 2 by ring]
    calc K_B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * (U₀ : ℝ))
        ≤ K_B ^ 2 * (256 * (scale : ℝ) ^ 2 * B ^ 2 * (U₀ : ℝ) ^ 2) / ((scale : ℝ) ^ 2 * (U₀ : ℝ)) := by gcongr
      _ = 256 * K_B ^ 2 * (U₀ : ℝ) * B ^ 2 := by field_simp [hUpos.ne', hscpos.ne']
      _ ≤ 256 * K_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 := by
        have : (U₀ : ℝ) ≤ (U₀ : ℝ) ^ 2 := by nlinarith
        gcongr
      _ = 256 * K_B ^ 2 * ((U₀ : ℝ) ^ 2 * B ^ 2 * 1) := by ring
  · have hrhs : 256 * K_B ^ 2 * ((U₀ : ℝ) ^ 2 * B ^ 2 * (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))) =
        256 * K_B ^ 2 * (U₀ : ℝ) * B * N₀ / (scale : ℝ) := by
      field_simp [hBpos.ne', hUpos.ne', hscpos.ne']
    rw [hrhs]
    calc K_B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * (U₀ : ℝ))
        = K_B ^ 2 * N₀ * N₀ / ((scale : ℝ) ^ 2 * (U₀ : ℝ)) := by ring
      _ ≤ K_B ^ 2 * (16 * (scale : ℝ) * B * (U₀ : ℝ)) * N₀ / ((scale : ℝ) ^ 2 * (U₀ : ℝ)) := by gcongr
      _ = 16 * K_B ^ 2 * 1 * B * N₀ / (scale : ℝ) := by field_simp [hUpos.ne', hscpos.ne']
      _ ≤ 256 * K_B ^ 2 * (U₀ : ℝ) * B * N₀ / (scale : ℝ) := by gcongr; norm_num

private theorem costAt_congr_mod_scale {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ = q₂)
    (s : ℍ → ℂ) (a b : ℝ) : R15.costAt s s a b q₁ = R15.costAt s s a b q₂ := by
  subst h; rfl

private def bilOffConstUScale : ℝ := 36 * heightK ^ 5 * bilPacketConst ^ 2 * 6000000000

private theorem bilOffConstUScale_pos : 0 < bilOffConstUScale := by
  have := one_le_heightK
  have := bilPacketConst_pos
  unfold bilOffConstUScale; positivity

set_option maxHeartbeats 1200000 in
private theorem bilDiff_off_pairs_kb_scale_le {χ W₁ W₂ : ℝ → ℂ} {B N₀ Kχ Kw K_B α β U d : ℝ}
    {U₀ g_tot scale X τ_div : ℕ}
    (hU₀ : 1 ≤ U₀) (hg : 1 ≤ g_tot) (hscale : 1 ≤ scale)
    (hB1 : 1 ≤ B) (hKB : 1 ≤ K_B) (hB2 : B ≤ K_B * (U₀ : ℝ))
    (hNsc : (scale : ℝ) ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ))
    (hKχ : 0 ≤ Kχ) (hKw : 0 ≤ Kw) (hU : |U| ≤ 4) (hd : 0 < d)
    (hχ : ContDiff ℝ 2 χ)
    (hχ_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0)
    (hχ_deriv : ∀ k : ℕ, k ≤ 2 → ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ)
    (hW₁ : ContDiff ℝ 4 W₁)
    (hW₁_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0)
    (hW₁_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ)))
    (hW₂ : ContDiff ℝ 4 W₂)
    (hW₂_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0)
    (hW₂_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ)))
    (Pairs : Finset (ℕ × ℕ))
    (hPairs : ∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2)
    (εp : (ℕ × ℕ) → ℤ) (hεp : ∀ p ∈ Pairs, |εp p| = 1)
    (hX2 : 4 * (⌈64 * heightK * (scale : ℝ) * (⌊1 / (lowHeight d N₀ * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2))⌋₊ : ℝ) *
      ((g_tot : ℝ) * (U₀ : ℝ) ^ 2)⌉).toNat ^ 2 + scale ^ 2 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div) :
    let Q_lev : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
    let a : ℝ := lowHeight d N₀
    let b : ℝ := 2 * highHeight d N₀
    let L_log : ℝ := 1 + Real.log (max 1 (1 / (a * Q_lev)))
    let D_g : ℝ := max 1 ((U₀ : ℝ) / B)
    let T₁ : ℝ := (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))
    let T₂ : ℝ := B ^ 2 * D_g ^ 2 * (N₀ + 1 / a) / Q_lev
    (∑ p ∈ Pairs,
      if hN : g_tot * p.1 * p.2 ≠ 0 then
        haveI : NeZero (g_tot * p.1 * p.2) := ⟨hN⟩
        R15.off (g_tot * p.1 * p.2)
          (R15Gram.packet (εp p) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
            (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2))
          (R15Gram.packet (εp p) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
            (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2)) a b
      else 0) ≤
    bilOffConstUScale * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 *
      (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (K_B ^ 2 * T₁ + K_B * T₂) := by
  intro Q_lev a b L_log D_g T₁ T₂
  have hK1 := one_le_heightK
  have hsc1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
  have hscpos : (0 : ℝ) < (scale : ℝ) := lt_of_lt_of_le zero_lt_one hsc1
  have hN1 : 1 ≤ N₀ := hsc1.trans hNsc
  have hNpos : 0 < N₀ := by linarith
  have hBpos : 0 < B := by linarith
  have hU1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU₀
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := lt_of_lt_of_le zero_lt_one hU1
  have hg1 : (1 : ℝ) ≤ (g_tot : ℝ) := by exact_mod_cast hg
  have hgpos : (0 : ℝ) < (g_tot : ℝ) := lt_of_lt_of_le zero_lt_one hg1
  set Q_pair : ℝ := (U₀ : ℝ) ^ 2
  have hQpair_pos : 0 < Q_pair := by unfold Q_pair; positivity
  have hQlev_eq : Q_lev = (g_tot : ℝ) * Q_pair := rfl
  have hQpos : 0 < Q_lev := by rw [hQlev_eq]; positivity
  obtain ⟨ha, _, _⟩ := R15.broad_heights hd hNpos
  have hX1 : 1 ≤ X := by
    have : 1 ≤ scale ^ 2 := one_le_pow₀ hscale
    omega
  have hτ1 : (1 : ℝ) ≤ (τ_div : ℝ) := by
    have h1 := hτ 1 Nat.zero_lt_one hX1; simp at h1; exact_mod_cast h1
  have hLlog_ge1 : 1 ≤ L_log := by
    unfold L_log; linarith [Real.log_nonneg (le_max_left (1 : ℝ) (1 / (a * Q_lev)))]
  set P₀ : ℝ := bilPacketConst * Kχ * Kw ^ 2 * phaseFactorU B (N₀ / (scale : ℝ)) α β U₀
  have hP0_nn : 0 ≤ P₀ := by
    have := bilPacketConst_pos
    have := one_le_phaseFactorU (B := B) (N₀ := N₀ / (scale : ℝ)) (α := α) (β := β) (U₀ := U₀) (by linarith) (by positivity)
    unfold P₀; positivity
  set Z : ℝ := P₀ * (B * N₀ / ((scale : ℝ) * (U₀ : ℝ)))
  have hZ_sq : Z ^ 2 = P₀ ^ 2 * (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) := by
    unfold Z Q_pair; field_simp [hscpos.ne', hUpos.ne']
  set C_max : ℕ := ⌊1 / (a * Q_lev)⌋₊
  let R_max (ce : ℕ) : ℤ := ⌈64 * heightK * (scale : ℝ) * (ce : ℝ) * Q_pair⌉
  set K_box : Finset ℤ := Finset.Icc (-(4 * (U₀ : ℤ))) (4 * (U₀ : ℤ))
  let innerSum (ce : ℕ) (p : ℕ × ℕ) : ℝ :=
    if hq : ce * p.1 * p.2 ≠ 0 then
      haveI : NeZero (ce * p.1 * p.2) := ⟨hq⟩
      ∑ w : (ZMod (ce * p.1 * p.2))ˣ,
        ∑ r ∈ Finset.Icc (-(R_max ce)) (R_max ce), ∑ r' ∈ Finset.Icc (-(R_max ce)) (R_max ce),
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            if bilValid scale ce p.1 p.2 (εp p) w r r' k l then
              gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                radWeightQ N₀ scale ce Q_pair r * radWeightQ N₀ scale ce Q_pair r'
            else 0
    else 0
  have hinner_nn (ce : ℕ) (p : ℕ × ℕ) : 0 ≤ innerSum ce p := by
    unfold innerSum; split_ifs
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs
          · exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              (radWeightQ_pos _ _ _ _ _).le) (radWeightQ_pos _ _ _ _ _).le
          · exact le_rfl
    · exact le_rfl
  have hstep1 :
      (∑ p ∈ Pairs,
        if hN : g_tot * p.1 * p.2 ≠ 0 then
          haveI : NeZero (g_tot * p.1 * p.2) := ⟨hN⟩
          R15.off (g_tot * p.1 * p.2)
            (R15Gram.packet (εp p) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
              (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2))
            (R15Gram.packet (εp p) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
              (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2)) a b
        else 0) ≤
      ∑ c ∈ Finset.Icc 1 C_max,
        36 * heightK ^ 3 * Z ^ 2 * (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ *
          ∑ p ∈ Pairs, innerSum (c * g_tot) p := by
    have hper_p (p : ℕ × ℕ) (hp : p ∈ Pairs) :
        (if hN : g_tot * p.1 * p.2 ≠ 0 then
          haveI : NeZero (g_tot * p.1 * p.2) := ⟨hN⟩
          R15.off (g_tot * p.1 * p.2)
            (R15Gram.packet (εp p) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
              (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2))
            (R15Gram.packet (εp p) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
              (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2)) a b
        else 0) ≤
        ∑ c ∈ Finset.Icc 1 C_max,
          36 * heightK ^ 3 * Z ^ 2 * (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * innerSum (c * g_tot) p := by
      have hpr := hPairs p hp
      have hN_pos : 0 < g_tot * p.1 * p.2 :=
        Nat.mul_pos (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hg)
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hpr.1)))
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hpr.2.2.1))
      have hN_ge : Q_lev ≤ ((g_tot * p.1 * p.2 : ℕ) : ℝ) := by
        unfold Q_lev; push_cast
        have huR : (U₀ : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hpr.1
        have hvR : (U₀ : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hpr.2.2.1
        calc (g_tot : ℝ) * (U₀ : ℝ) ^ 2 = (g_tot : ℝ) * (U₀ : ℝ) * (U₀ : ℝ) := by ring
          _ ≤ (g_tot : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) := by gcongr
      rw [dite_eq_left hN_pos.ne']
      let : NeZero (g_tot * p.1 * p.2) := ⟨hN_pos.ne'⟩
      rw [off_eq_sum_Icc (g_tot * p.1 * p.2) _ _ ha b]
      set Qdom := (Finset.Icc 1 ⌊1 / a⌋₊).filter (fun q => g_tot * p.1 * p.2 ∣ q)
      let φ (q : ℕ) : ℕ := q / (g_tot * p.1 * p.2)
      have hinj : Set.InjOn φ (Qdom : Set ℕ) := fun q₁ hq₁ q₂ hq₂ hfeq => by
        dsimp only [φ] at hfeq
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hq₁).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp hq₂).2, hfeq]
      have hmaps : ∀ q ∈ Qdom, φ q ∈ Finset.Icc 1 C_max := by
        intro q hq
        have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
        have hd_q := (Finset.mem_filter.mp hq).2
        refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hqI.1 hd_q) hN_pos, Nat.le_floor ?_⟩
        rw [le_div_iff₀ (mul_pos ha hQpos)]
        have hq_le : (q : ℝ) ≤ 1 / a := (Nat.cast_le.mpr hqI.2).trans (Nat.floor_le (by positivity))
        have hq_eq : ((φ q : ℕ) : ℝ) * ((g_tot * p.1 * p.2 : ℕ) : ℝ) = (q : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel hd_q
        have hle1 : ((φ q : ℕ) : ℝ) * Q_lev ≤ (q : ℝ) := by
          rw [← hq_eq]; exact mul_le_mul_of_nonneg_left hN_ge (Nat.cast_nonneg _)
        have ha_mul := mul_le_mul_of_nonneg_left (hle1.trans hq_le) ha.le
        rw [mul_one_div_cancel ha.ne'] at ha_mul; linarith
      have hterm_q (q : ℕ) (hq : q ∈ Qdom) :
          (if hq0 : q ≠ 0 then
            haveI : NeZero q := ⟨hq0⟩
            R15.costAt
              (R15Gram.packet (εp p) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
                (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2))
              (R15Gram.packet (εp p) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
                (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2)) a b q
          else 0) ≤
          36 * heightK ^ 3 * Z ^ 2 * (((φ q * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * innerSum (φ q * g_tot) p := by
        have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
        have hd_q := (Finset.mem_filter.mp hq).2
        have hq0 : q ≠ 0 := by omega
        have hc1 : 1 ≤ φ q := Nat.div_pos (Nat.le_of_dvd hqI.1 hd_q) hN_pos
        have hce1 : 1 ≤ φ q * g_tot := one_le_mul_of_one_le_of_one_le hc1 hg
        have hq_eq : (φ q * g_tot) * p.1 * p.2 = q := by
          have := Nat.div_mul_cancel hd_q
          calc (φ q * g_tot) * p.1 * p.2 = φ q * (g_tot * p.1 * p.2) := by ring
            _ = q := this
        have hq0' : (φ q * g_tot) * p.1 * p.2 ≠ 0 := by rw [hq_eq]; exact hq0
        rw [dite_eq_left hq0]
        let : NeZero q := ⟨hq0⟩
        let : NeZero ((φ q * g_tot) * p.1 * p.2) := ⟨hq0'⟩
        rw [costAt_congr_mod_scale hq_eq.symm]
        have hca := bilDiff_costAt_U_scale_le (α := α) (β := β)
          (U₀ := U₀) (scale := scale) (c := φ q * g_tot) (u := p.1) (v := p.2) (ε := εp p)
          hU₀ hscale hce1 hpr.1 hpr.2.1 hpr.2.2.1 hpr.2.2.2.1 hB1 hNsc hN2 hKχ hKw hU hd (hεp p hp)
          hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv
        refine hca.trans_eq ?_
        unfold innerSum; rw [dite_eq_left hq0']
      calc ∑ q ∈ Qdom, _ ≤ ∑ q ∈ Qdom,
            36 * heightK ^ 3 * Z ^ 2 * (((φ q * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * innerSum (φ q * g_tot) p :=
            Finset.sum_le_sum hterm_q
        _ = ∑ c ∈ Qdom.image φ,
            36 * heightK ^ 3 * Z ^ 2 * (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * innerSum (c * g_tot) p :=
            (Finset.sum_image (f := fun c : ℕ =>
              36 * heightK ^ 3 * Z ^ 2 * (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * innerSum (c * g_tot) p)
              (fun q₁ hq₁ q₂ hq₂ h => hinj hq₁ hq₂ h)).symm
        _ ≤ ∑ c ∈ Finset.Icc 1 C_max,
            36 * heightK ^ 3 * Z ^ 2 * (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * innerSum (c * g_tot) p :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
              (fun c _ _ => mul_nonneg (by positivity) (hinner_nn _ _))
    refine (Finset.sum_le_sum hper_p).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
  refine hstep1.trans ?_
  let H_A (ce : ℕ) : ℝ :=
    let R_star : ℝ := 32 * (scale : ℝ) * (ce : ℝ) * Q_pair / N₀
    (if ce ∣ scale ^ 2 then 2 * (4 * heightK * (scale : ℝ) + 1 + 8 * R_star) else 0) +
      (if ce ≤ 2 * scale ^ 2 then 2 * (τ_div : ℝ) else 0) +
      36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / (ce : ℝ) +
      288 * heightK * (scale : ℝ) * (τ_div : ℝ) * (R_star / (ce : ℝ)) +
      512 * (τ_div : ℝ) * (R_star ^ 2 / (ce : ℝ))
  have hper_c (c : ℕ) (hc_mem : c ∈ Finset.Icc 1 C_max) :
      (∑ p ∈ Pairs, innerSum (c * g_tot) p) ≤
        (scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 * H_A (c * g_tot) +
        64 * (scale : ℝ) * (τ_div : ℝ) ^ 2 * Q_pair +
        16 * (scale : ℝ) * (49 * D_g) ^ 2 * (τ_div : ℝ) ^ 2 * (U₀ : ℝ) := by
    have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc_mem).1
    have hc2 : c ≤ C_max := (Finset.mem_Icc.mp hc_mem).2
    have hce1 : 1 ≤ c * g_tot := one_le_mul_of_one_le_of_one_le hc1 hg
    have hR_le : R_max (c * g_tot) ≤ ⌈64 * heightK * (scale : ℝ) * (C_max : ℝ) * Q_lev⌉ := by
      unfold R_max Q_lev Q_pair
      refine Int.ceil_mono ?_
      have hcR : (c : ℝ) ≤ (C_max : ℝ) := by exact_mod_cast hc2
      push_cast
      calc 64 * heightK * (scale : ℝ) * ((c : ℝ) * (g_tot : ℝ)) * (U₀ : ℝ) ^ 2
          = 64 * heightK * (scale : ℝ) * (c : ℝ) * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2) := by ring
        _ ≤ 64 * heightK * (scale : ℝ) * (C_max : ℝ) * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2) := by gcongr
    have hX2_c : 4 * (R_max (c * g_tot)).toNat ^ 2 + scale ^ 2 ≤ X := by
      have hto : (R_max (c * g_tot)).toNat ≤ (⌈64 * heightK * (scale : ℝ) * (C_max : ℝ) * Q_lev⌉).toNat := by omega
      exact (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hto 2)) _).trans hX2
    have hXsc : scale ^ 2 ≤ X := by omega
    have hsplit :
        (∑ p ∈ Pairs, innerSum (c * g_tot) p) =
          (∑ p ∈ Pairs,
            if hq : (c * g_tot) * p.1 * p.2 ≠ 0 then
              haveI : NeZero ((c * g_tot) * p.1 * p.2) := ⟨hq⟩
              ∑ w : (ZMod ((c * g_tot) * p.1 * p.2))ˣ,
                ∑ r ∈ Finset.Icc (-(R_max (c * g_tot))) (R_max (c * g_tot)),
                  ∑ r' ∈ Finset.Icc (-(R_max (c * g_tot))) (R_max (c * g_tot)),
                    ∑ k ∈ K_box, ∑ l ∈ K_box,
                      if bilValid scale (c * g_tot) p.1 p.2 (εp p) w r r' k l ∧
                          r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                          (r + ((c * g_tot : ℕ) : ℤ) * k) * (r' + ((c * g_tot : ℕ) : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                        gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                          radWeightQ N₀ scale (c * g_tot) Q_pair r * radWeightQ N₀ scale (c * g_tot) Q_pair r'
                      else 0
            else 0) +
          (∑ p ∈ Pairs,
            if hq : (c * g_tot) * p.1 * p.2 ≠ 0 then
              haveI : NeZero ((c * g_tot) * p.1 * p.2) := ⟨hq⟩
              ∑ w : (ZMod ((c * g_tot) * p.1 * p.2))ˣ,
                ∑ r ∈ Finset.Icc (-(R_max (c * g_tot))) (R_max (c * g_tot)),
                  ∑ r' ∈ Finset.Icc (-(R_max (c * g_tot))) (R_max (c * g_tot)),
                    ∑ k ∈ K_box, ∑ l ∈ K_box,
                      if bilValid scale (c * g_tot) p.1 p.2 (εp p) w r r' k l ∧
                          r * r' + (scale : ℤ) ^ 2 = 0 ∧
                          (r + ((c * g_tot : ℕ) : ℤ) * k) * (r' + ((c * g_tot : ℕ) : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                        gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                          radWeightQ N₀ scale (c * g_tot) Q_pair r * radWeightQ N₀ scale (c * g_tot) Q_pair r'
                      else 0
            else 0) +
          (∑ p ∈ Pairs,
            if hq : (c * g_tot) * p.1 * p.2 ≠ 0 then
              haveI : NeZero ((c * g_tot) * p.1 * p.2) := ⟨hq⟩
              ∑ w : (ZMod ((c * g_tot) * p.1 * p.2))ˣ,
                ∑ r ∈ Finset.Icc (-(R_max (c * g_tot))) (R_max (c * g_tot)),
                  ∑ r' ∈ Finset.Icc (-(R_max (c * g_tot))) (R_max (c * g_tot)),
                    ∑ k ∈ K_box, ∑ l ∈ K_box,
                      if bilValid scale (c * g_tot) p.1 p.2 (εp p) w r r' k l ∧
                          r * r' + (scale : ℤ) ^ 2 = 0 ∧
                          (r + ((c * g_tot : ℕ) : ℤ) * k) * (r' + ((c * g_tot : ℕ) : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                        gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                          radWeightQ N₀ scale (c * g_tot) Q_pair r * radWeightQ N₀ scale (c * g_tot) Q_pair r'
                      else 0
            else 0) +
          (∑ p ∈ Pairs,
            if hq : (c * g_tot) * p.1 * p.2 ≠ 0 then
              haveI : NeZero ((c * g_tot) * p.1 * p.2) := ⟨hq⟩
              ∑ w : (ZMod ((c * g_tot) * p.1 * p.2))ˣ,
                ∑ r ∈ Finset.Icc (-(R_max (c * g_tot))) (R_max (c * g_tot)),
                  ∑ r' ∈ Finset.Icc (-(R_max (c * g_tot))) (R_max (c * g_tot)),
                    ∑ k ∈ K_box, ∑ l ∈ K_box,
                      if bilValid scale (c * g_tot) p.1 p.2 (εp p) w r r' k l ∧
                          r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                          (r + ((c * g_tot : ℕ) : ℤ) * k) * (r' + ((c * g_tot : ℕ) : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                        gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                          radWeightQ N₀ scale (c * g_tot) Q_pair r * radWeightQ N₀ scale (c * g_tot) Q_pair r'
                      else 0
            else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold innerSum; split_ifs with hq
      · simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun l _ => ?_
        have : NeZero (c * g_tot * p.1 * p.2) := ⟨hq⟩
        by_cases h0 : bilValid scale (c * g_tot) p.1 p.2 (εp p) w r r' k l
        · by_cases h1 : r * r' + (scale : ℤ) ^ 2 = 0
          · by_cases h2 : (r + ((c * g_tot : ℕ) : ℤ) * k) * (r' + ((c * g_tot : ℕ) : ℤ) * l) + (scale : ℤ) ^ 2 = 0
            · rw [ite_eq_left h0, ite_eq_right (by tauto), ite_eq_left ⟨h0, h1, h2⟩,
                ite_eq_right (by tauto), ite_eq_right (by tauto)]; ring
            · rw [ite_eq_left h0, ite_eq_right (by tauto), ite_eq_right (by tauto),
                ite_eq_left ⟨h0, h1, h2⟩, ite_eq_right (by tauto)]; ring
          · by_cases h2 : (r + ((c * g_tot : ℕ) : ℤ) * k) * (r' + ((c * g_tot : ℕ) : ℤ) * l) + (scale : ℤ) ^ 2 = 0
            · rw [ite_eq_left h0, ite_eq_right (by tauto), ite_eq_right (by tauto),
                ite_eq_right (by tauto), ite_eq_left ⟨h0, h1, h2⟩]; ring
            · rw [ite_eq_left h0, ite_eq_left ⟨h0, h1, h2⟩, ite_eq_right (by tauto),
                ite_eq_right (by tauto), ite_eq_right (by tauto)]; ring
        · rw [ite_eq_right h0, ite_eq_right (fun h => h0 h.1), ite_eq_right (fun h => h0 h.1),
            ite_eq_right (fun h => h0 h.1), ite_eq_right (fun h => h0 h.1)]; ring
      · ring
    rw [hsplit]
    have hA := bilDiff_pairs_scale_caseA_le (B := B) (N₀ := N₀) hU₀ hscale hce1 hB1 hN1 Pairs hPairs εp hεp hX2_c hτ
    have hB := bilDiff_pairs_scale_caseB_le (B := B) (N₀ := N₀) hU₀ hscale hce1 Pairs hPairs εp hεp hXsc hτ
    have hC1 := bilDiff_pairs_scale_caseC1_le (B := B) (N₀ := N₀) hU₀ hscale hce1 hB1 Pairs hPairs εp hεp hX2_c hτ
    have hC2 := bilDiff_pairs_scale_caseC2_le (B := B) (N₀ := N₀) hU₀ hscale hce1 hB1 Pairs hPairs εp hεp hX2_c hτ
    linarith
  have hstep2 :
      (∑ c ∈ Finset.Icc 1 C_max,
        36 * heightK ^ 3 * Z ^ 2 * (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * ∑ p ∈ Pairs, innerSum (c * g_tot) p) ≤
      36 * heightK ^ 3 * Z ^ 2 *
        (((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
          ∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * H_A (c * g_tot)) +
         (64 * (scale : ℝ) * (τ_div : ℝ) ^ 2 * Q_pair *
          ∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹) +
         (16 * (scale : ℝ) * (49 * D_g) ^ 2 * (τ_div : ℝ) ^ 2 * (U₀ : ℝ) *
          ∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹)) := by
    have h1 :
        (∑ c ∈ Finset.Icc 1 C_max,
          36 * heightK ^ 3 * Z ^ 2 * (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * ∑ p ∈ Pairs, innerSum (c * g_tot) p) ≤
        ∑ c ∈ Finset.Icc 1 C_max,
          36 * heightK ^ 3 * Z ^ 2 * (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ *
            ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 * H_A (c * g_tot) +
              64 * (scale : ℝ) * (τ_div : ℝ) ^ 2 * Q_pair +
              16 * (scale : ℝ) * (49 * D_g) ^ 2 * (τ_div : ℝ) ^ 2 * (U₀ : ℝ)) :=
      Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hper_c c hc) (by positivity)
    refine h1.trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; · congr 1
               · refine Finset.sum_congr rfl fun c _ => by ring
               · refine Finset.sum_congr rfl fun c _ => by ring
    · refine Finset.sum_congr rfl fun c _ => by ring
  refine hstep2.trans ?_
  have hharm : (∑ c ∈ Finset.Icc 1 C_max, ((c : ℝ))⁻¹) ≤ L_log := by
    refine (harmonic_sum_le C_max).trans ?_
    unfold L_log
    have hCf : (C_max : ℝ) ≤ 1 / (a * Q_lev) := Nat.floor_le (by positivity)
    exact add_le_add le_rfl (Real.log_le_log (by positivity) (max_le_max le_rfl hCf))
  have hinv_sum : (∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹) ≤ L_log / Q_lev := by
    have hrew : ∀ c : ℕ, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ = Q_lev⁻¹ * ((c : ℝ))⁻¹ := fun c => by
      rw [hQlev_eq]; push_cast; rw [show (c : ℝ) * (g_tot : ℝ) * Q_pair = (g_tot : ℝ) * Q_pair * (c : ℝ) by ring, mul_inv]
    simp_rw [hrew, ← Finset.mul_sum]
    rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hharm (inv_nonneg.mpr hQpos.le)
  have hinvsq : (∑ c ∈ Finset.Icc 1 C_max, ((c : ℝ) ^ 2)⁻¹) ≤ 2 := by
    simpa using sum_inv_sq_Icc_le 0 C_max
  have hdiv_sc : (((Finset.Icc 1 C_max).filter (fun c => c * g_tot ∣ scale ^ 2)).card : ℝ) ≤ (τ_div : ℝ) := by
    have hsc2_pos : 0 < scale ^ 2 := Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hscale)
    have hXsc : scale ^ 2 ≤ X := by omega
    have hinj : Set.InjOn (fun c => c * g_tot) (((Finset.Icc 1 C_max).filter (fun c => c * g_tot ∣ scale ^ 2)) : Set ℕ) :=
      fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right (Nat.lt_of_lt_of_le Nat.zero_lt_one hg) hab
    have hsub : ((Finset.Icc 1 C_max).filter (fun c => c * g_tot ∣ scale ^ 2)).image (fun c => c * g_tot) ⊆
        (scale ^ 2).divisors := by
      intro d hd
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hc).2, hsc2_pos.ne'⟩
    have hle : ((Finset.Icc 1 C_max).filter (fun c => c * g_tot ∣ scale ^ 2)).card ≤ (scale ^ 2).divisors.card := by
      rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
    exact_mod_cast hle.trans (hτ (scale ^ 2) hsc2_pos hXsc)
  have hHA_sum :
      (∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * H_A (c * g_tot)) ≤
        (10 * heightK * (scale : ℝ) * (τ_div : ℝ) + 2 * (τ_div : ℝ) * L_log) / Q_lev +
        72 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / ((g_tot : ℝ) * Q_lev) +
        (512 * (scale : ℝ) ^ 3 * (τ_div : ℝ) + 9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log) * Q_pair / (N₀ * Q_lev) +
        524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / (N₀ ^ 2 * a * Q_lev) := by
    have hpt (c : ℕ) (hc_mem : c ∈ Finset.Icc 1 C_max) :
        (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * H_A (c * g_tot) ≤
          (if c * g_tot ∣ scale ^ 2 then 10 * heightK * (scale : ℝ) / Q_lev else 0) +
          (if c * g_tot ∣ scale ^ 2 then 512 * (scale : ℝ) ^ 3 * Q_pair / (N₀ * Q_lev) else 0) +
          (2 * (τ_div : ℝ) / Q_lev) * (c : ℝ)⁻¹ +
          (36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / ((g_tot : ℝ) * Q_lev)) * ((c : ℝ) ^ 2)⁻¹ +
          (9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / (N₀ * Q_lev)) * (c : ℝ)⁻¹ +
          524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / (N₀ ^ 2) := by
      have hc1_n : 1 ≤ c := (Finset.mem_Icc.mp hc_mem).1
      have hcpos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc1_n
      have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1_n
      have hcinv1 : (c : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
      have hrew : (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ = ((c : ℝ) * Q_lev)⁻¹ := by
        rw [hQlev_eq]; push_cast; congr 1; ring
      rw [hrew]; unfold H_A; dsimp only
      rw [mul_add, mul_add, mul_add, mul_add]
      have hp1 :
          ((c : ℝ) * Q_lev)⁻¹ * (if c * g_tot ∣ scale ^ 2 then
            2 * (4 * heightK * (scale : ℝ) + 1 + 8 * (32 * (scale : ℝ) * ((c * g_tot : ℕ) : ℝ) * Q_pair / N₀)) else 0) ≤
          (if c * g_tot ∣ scale ^ 2 then 10 * heightK * (scale : ℝ) / Q_lev else 0) +
          (if c * g_tot ∣ scale ^ 2 then 512 * (scale : ℝ) ^ 3 * Q_pair / (N₀ * Q_lev) else 0) := by
        split_ifs with hcd
        · have h1le : (1 : ℝ) ≤ heightK * (scale : ℝ) := one_le_mul_of_one_le_of_one_le hK1 hsc1
          have hlin : ((c : ℝ) * Q_lev)⁻¹ * (2 * (4 * heightK * (scale : ℝ) + 1)) ≤
              10 * heightK * (scale : ℝ) / Q_lev := by
            have h10 : 2 * (4 * heightK * (scale : ℝ) + 1) ≤ 10 * heightK * (scale : ℝ) := by linarith
            rw [mul_inv, mul_assoc, div_eq_inv_mul]
            exact (mul_le_of_le_one_left (by positivity) hcinv1).trans (mul_le_mul_of_nonneg_left h10 (by positivity))
          have hg_le_sc2 : (g_tot : ℝ) ≤ (scale : ℝ) ^ 2 := by
            have hsc2_pos : 0 < scale ^ 2 := Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hscale)
            have hg_dvd : g_tot ∣ scale ^ 2 := dvd_trans (dvd_mul_left g_tot c) hcd
            exact_mod_cast Nat.le_of_dvd hsc2_pos hg_dvd
          have hR_le : ((c : ℝ) * Q_lev)⁻¹ *
              (2 * (8 * (32 * (scale : ℝ) * ((c * g_tot : ℕ) : ℝ) * Q_pair / N₀))) ≤
              512 * (scale : ℝ) ^ 3 * Q_pair / (N₀ * Q_lev) := by
            have heq : ((c : ℝ) * Q_lev)⁻¹ *
                (2 * (8 * (32 * (scale : ℝ) * ((c * g_tot : ℕ) : ℝ) * Q_pair / N₀))) =
                512 * (scale : ℝ) * (g_tot : ℝ) * Q_pair / (N₀ * Q_lev) := by
              push_cast; field_simp [hcpos.ne', hQpos.ne', hNpos.ne']; ring
            rw [heq]
            calc 512 * (scale : ℝ) * (g_tot : ℝ) * Q_pair / (N₀ * Q_lev)
                ≤ 512 * (scale : ℝ) * (scale : ℝ) ^ 2 * Q_pair / (N₀ * Q_lev) := by gcongr
              _ = 512 * (scale : ℝ) ^ 3 * Q_pair / (N₀ * Q_lev) := by ring
          have hdist : ((c : ℝ) * Q_lev)⁻¹ * (2 * (4 * heightK * (scale : ℝ) + 1 +
              8 * (32 * (scale : ℝ) * ((c * g_tot : ℕ) : ℝ) * Q_pair / N₀))) =
              ((c : ℝ) * Q_lev)⁻¹ * (2 * (4 * heightK * (scale : ℝ) + 1)) +
              ((c : ℝ) * Q_lev)⁻¹ * (2 * (8 * (32 * (scale : ℝ) * ((c * g_tot : ℕ) : ℝ) * Q_pair / N₀))) := by ring
          linarith
        · simp
      have hp2 :
          ((c : ℝ) * Q_lev)⁻¹ * (if c * g_tot ≤ 2 * scale ^ 2 then 2 * (τ_div : ℝ) else 0) ≤
            (2 * (τ_div : ℝ) / Q_lev) * (c : ℝ)⁻¹ := by
        split_ifs
        · rw [mul_inv, div_eq_mul_inv]; ring_nf; exact le_rfl
        · rw [mul_zero]; positivity
      have hp3 :
          ((c : ℝ) * Q_lev)⁻¹ * (36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / ((c * g_tot : ℕ) : ℝ)) =
            (36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / ((g_tot : ℝ) * Q_lev)) * ((c : ℝ) ^ 2)⁻¹ := by
        push_cast; field_simp [hcpos.ne', hgpos.ne', hQpos.ne']
      have hp4 :
          ((c : ℝ) * Q_lev)⁻¹ * (288 * heightK * (scale : ℝ) * (τ_div : ℝ) *
              (32 * (scale : ℝ) * ((c * g_tot : ℕ) : ℝ) * Q_pair / N₀ / ((c * g_tot : ℕ) : ℝ))) =
            (9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / (N₀ * Q_lev)) * (c : ℝ)⁻¹ := by
        push_cast; field_simp [hcpos.ne', hgpos.ne', hQpos.ne', hNpos.ne']; ring
      have hp5 :
          ((c : ℝ) * Q_lev)⁻¹ * (512 * (τ_div : ℝ) *
              ((32 * (scale : ℝ) * ((c * g_tot : ℕ) : ℝ) * Q_pair / N₀) ^ 2 / ((c * g_tot : ℕ) : ℝ))) =
            524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / (N₀ ^ 2) := by
        rw [hQlev_eq]; push_cast; field_simp [hcpos.ne', hgpos.ne', hQpair_pos.ne', hNpos.ne']; ring
      linarith
    refine (Finset.sum_le_sum hpt).trans ?_
    simp_rw [Finset.sum_add_distrib]
    have hA1 : (∑ c ∈ Finset.Icc 1 C_max, if c * g_tot ∣ scale ^ 2 then 10 * heightK * (scale : ℝ) / Q_lev else 0) ≤
        10 * heightK * (scale : ℝ) * (τ_div : ℝ) / Q_lev := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ (τ_div : ℝ) * (10 * heightK * (scale : ℝ) / Q_lev) := mul_le_mul_of_nonneg_right hdiv_sc (by positivity)
        _ = 10 * heightK * (scale : ℝ) * (τ_div : ℝ) / Q_lev := by ring
    have hA2 : (∑ c ∈ Finset.Icc 1 C_max, if c * g_tot ∣ scale ^ 2 then 512 * (scale : ℝ) ^ 3 * Q_pair / (N₀ * Q_lev) else 0) ≤
        512 * (scale : ℝ) ^ 3 * (τ_div : ℝ) * Q_pair / (N₀ * Q_lev) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ (τ_div : ℝ) * (512 * (scale : ℝ) ^ 3 * Q_pair / (N₀ * Q_lev)) := mul_le_mul_of_nonneg_right hdiv_sc (by positivity)
        _ = 512 * (scale : ℝ) ^ 3 * (τ_div : ℝ) * Q_pair / (N₀ * Q_lev) := by ring
    have hA3 : (∑ c ∈ Finset.Icc 1 C_max, (2 * (τ_div : ℝ) / Q_lev) * (c : ℝ)⁻¹) ≤
        2 * (τ_div : ℝ) * L_log / Q_lev := by
      rw [← Finset.mul_sum]
      calc (2 * (τ_div : ℝ) / Q_lev) * _ ≤ (2 * (τ_div : ℝ) / Q_lev) * L_log := mul_le_mul_of_nonneg_left hharm (by positivity)
        _ = 2 * (τ_div : ℝ) * L_log / Q_lev := by ring
    have hA4 : (∑ c ∈ Finset.Icc 1 C_max, (36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / ((g_tot : ℝ) * Q_lev)) * ((c : ℝ) ^ 2)⁻¹) ≤
        72 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / ((g_tot : ℝ) * Q_lev) := by
      rw [← Finset.mul_sum]
      calc _ ≤ (36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / ((g_tot : ℝ) * Q_lev)) * 2 :=
            mul_le_mul_of_nonneg_left hinvsq (by positivity)
        _ = 72 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / ((g_tot : ℝ) * Q_lev) := by ring
    have hA5 : (∑ c ∈ Finset.Icc 1 C_max, (9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / (N₀ * Q_lev)) * (c : ℝ)⁻¹) ≤
        9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log * Q_pair / (N₀ * Q_lev) := by
      rw [← Finset.mul_sum]
      calc _ ≤ (9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / (N₀ * Q_lev)) * L_log :=
            mul_le_mul_of_nonneg_left hharm (by positivity)
        _ = 9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log * Q_pair / (N₀ * Q_lev) := by ring
    have hA6 : (∑ _c ∈ Finset.Icc 1 C_max, 524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / (N₀ ^ 2)) ≤
        524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / (N₀ ^ 2 * a * Q_lev) := by
      rw [Finset.sum_const, Nat.card_Icc, show C_max + 1 - 1 = C_max by omega, nsmul_eq_mul]
      have hCf : (C_max : ℝ) ≤ 1 / (a * Q_lev) := Nat.floor_le (by positivity)
      calc (C_max : ℝ) * (524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / (N₀ ^ 2))
          ≤ (1 / (a * Q_lev)) * (524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / (N₀ ^ 2)) :=
            mul_le_mul_of_nonneg_right hCf (by positivity)
        _ = 524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / (N₀ ^ 2 * a * Q_lev) := by
            field_simp [ha.ne', hQpos.ne', hNpos.ne']
    have h13 : 10 * heightK * (scale : ℝ) * (τ_div : ℝ) / Q_lev + 2 * (τ_div : ℝ) * L_log / Q_lev =
        (10 * heightK * (scale : ℝ) * (τ_div : ℝ) + 2 * (τ_div : ℝ) * L_log) / Q_lev := by ring
    have h25 : 512 * (scale : ℝ) ^ 3 * (τ_div : ℝ) * Q_pair / (N₀ * Q_lev) +
        9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log * Q_pair / (N₀ * Q_lev) =
        (512 * (scale : ℝ) ^ 3 * (τ_div : ℝ) + 9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log) * Q_pair / (N₀ * Q_lev) := by ring
    linarith only [hA1, hA2, hA3, hA4, hA5, hA6, h13, h25]
  have hT1_nn : 0 ≤ T₁ := mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
  have hT2_nn : 0 ≤ T₂ := by unfold T₂ D_g; positivity
  have hBN1 := B2N02_U_le_T1_kb_scale hU₀ hscale hB1 hKB hB2 hN1 hN2
  have hBDN1 := B2D2N02_U_le_T1_kb_scale hU₀ hscale hB1 hKB hB2 hN1 hN2
  have hK2 : 1 ≤ heightK ^ 2 := one_le_pow₀ hK1
  have hK12 : heightK ≤ heightK ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hK1
  have hsc12 : (scale : ℝ) ≤ (scale : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hscpos.le hsc1
  have hKB_sq : 1 ≤ K_B ^ 2 := one_le_pow₀ hKB
  have hKB12 : K_B ≤ K_B ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hKB
  have hτ23 : (τ_div : ℝ) ^ 2 ≤ (τ_div : ℝ) ^ 3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hτ1
  have hq_ge : (U₀ : ℝ) ^ 3 ≤ Q_pair * Q_lev := by
    rw [hQlev_eq]; unfold Q_pair
    have : (U₀ : ℝ) ^ 3 ≤ (U₀ : ℝ) ^ 4 := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hU1
    calc (U₀ : ℝ) ^ 3 ≤ (U₀ : ℝ) ^ 4 := this
      _ = (U₀ : ℝ) ^ 2 * (1 * (U₀ : ℝ) ^ 2) := by ring
      _ ≤ (U₀ : ℝ) ^ 2 * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2) := by gcongr
  have hdiv_BD : B ^ 2 * D_g ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair * Q_lev) ≤ 256 * K_B ^ 2 * T₁ := by
    have hmul : (scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 3 ≤ (scale : ℝ) ^ 2 * Q_pair * Q_lev := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq_ge (sq_nonneg _)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hmul).trans hBDN1
  have hTermA :
      Z ^ 2 * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
        ∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * H_A (c * g_tot)) ≤
      P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 *
        (7400000 * (K_B ^ 2 * T₁) + 4060000000 * (K_B * T₂)) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHA_sum (by positivity)) (sq_nonneg Z)).trans ?_
    rw [hZ_sq]
    have h1 :
        (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
          ((10 * heightK * (scale : ℝ) * (τ_div : ℝ) + 2 * (τ_div : ℝ) * L_log) / Q_lev)) ≤
        heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (7400000 * (K_B ^ 2 * T₁)) := by
      have hcoef : 10 * heightK * (scale : ℝ) * (τ_div : ℝ) + 2 * (τ_div : ℝ) * L_log ≤
          12 * heightK ^ 2 * (scale : ℝ) * (τ_div : ℝ) * L_log := by
        have ha1 : 10 * heightK * (scale : ℝ) * (τ_div : ℝ) ≤ 10 * heightK ^ 2 * (scale : ℝ) * (τ_div : ℝ) * L_log := by
          calc 10 * heightK * (scale : ℝ) * (τ_div : ℝ)
              = 10 * heightK * (scale : ℝ) * (τ_div : ℝ) * 1 := (mul_one _).symm
            _ ≤ 10 * heightK ^ 2 * (scale : ℝ) * (τ_div : ℝ) * L_log := by gcongr
        have ha2 : 2 * (τ_div : ℝ) * L_log ≤ 2 * heightK ^ 2 * (scale : ℝ) * (τ_div : ℝ) * L_log := by
          calc 2 * (τ_div : ℝ) * L_log = 2 * 1 * 1 * (τ_div : ℝ) * L_log := by ring
            _ ≤ 2 * heightK ^ 2 * (scale : ℝ) * (τ_div : ℝ) * L_log := by gcongr
        linarith
      calc (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
              ((10 * heightK * (scale : ℝ) * (τ_div : ℝ) + 2 * (τ_div : ℝ) * L_log) / Q_lev))
          ≤ (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
              ((12 * heightK ^ 2 * (scale : ℝ) * (τ_div : ℝ) * L_log) / Q_lev)) := by gcongr
        _ = 28812 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 *
              (B ^ 2 * D_g ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair * Q_lev)) := by
              field_simp [hscpos.ne', hQpair_pos.ne', hQpos.ne']; ring
        _ ≤ 28812 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (256 * K_B ^ 2 * T₁) := by gcongr
        _ = heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (7375872 * (K_B ^ 2 * T₁)) := by ring
        _ ≤ heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (7400000 * (K_B ^ 2 * T₁)) := by gcongr; norm_num
    have h2 :
        (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
          (72 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / ((g_tot : ℝ) * Q_lev))) ≤
        heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (2770000000 * (K_B * T₂)) := by
      have hNQ : N₀ / Q_lev ≤ 16 * K_B * (scale : ℝ) := by
        rw [div_le_iff₀ hQpos, hQlev_eq]; unfold Q_pair
        calc N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ) := hN2
          _ ≤ 16 * (scale : ℝ) * (K_B * (U₀ : ℝ)) * (U₀ : ℝ) := by gcongr
          _ = 16 * K_B * (scale : ℝ) * (1 * (U₀ : ℝ) ^ 2) := by ring
          _ ≤ 16 * K_B * (scale : ℝ) * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2) := by gcongr
      have hN_le : N₀ ≤ N₀ + 1 / a := le_add_of_nonneg_right (by positivity)
      calc (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
              (72 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / ((g_tot : ℝ) * Q_lev)))
          = 172872 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * 1 * (scale : ℝ) *
              (N₀ / Q_lev) * (B ^ 2 * D_g ^ 2 * N₀ / Q_lev) := by
              rw [hQlev_eq]; field_simp [hscpos.ne', hQpair_pos.ne', hgpos.ne']; ring
        _ ≤ 172872 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) *
              (16 * K_B * (scale : ℝ)) * (B ^ 2 * D_g ^ 2 * (N₀ + 1 / a) / Q_lev) := by gcongr
        _ = 2765952 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * K_B * (scale : ℝ) ^ 2 * T₂ := by unfold T₂; ring
        _ ≤ 2770000000 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * K_B * (scale : ℝ) ^ 2 * T₂ := by gcongr; norm_num
        _ = heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (2770000000 * (K_B * T₂)) := by ring
    have h3 :
        (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
          ((512 * (scale : ℝ) ^ 3 * (τ_div : ℝ) + 9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log) *
            Q_pair / (N₀ * Q_lev))) ≤
        heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (25000000 * (K_B * T₂)) := by
      have hcoef : 512 * (scale : ℝ) ^ 3 * (τ_div : ℝ) + 9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log ≤
          9728 * heightK ^ 2 * (scale : ℝ) ^ 3 * (τ_div : ℝ) * L_log := by
        have ha1 : 512 * (scale : ℝ) ^ 3 * (τ_div : ℝ) ≤ 512 * heightK ^ 2 * (scale : ℝ) ^ 3 * (τ_div : ℝ) * L_log := by
          calc 512 * (scale : ℝ) ^ 3 * (τ_div : ℝ) = 512 * 1 * (scale : ℝ) ^ 3 * (τ_div : ℝ) * 1 := by ring
            _ ≤ 512 * heightK ^ 2 * (scale : ℝ) ^ 3 * (τ_div : ℝ) * L_log := by gcongr
        have ha2 : 9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log ≤
            9216 * heightK ^ 2 * (scale : ℝ) ^ 3 * (τ_div : ℝ) * L_log := by
          have hsc23 : (scale : ℝ) ^ 2 ≤ (scale : ℝ) ^ 3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hsc1
          gcongr
        linarith
      have hN_le : N₀ ≤ N₀ + 1 / a := le_add_of_nonneg_right (by positivity)
      calc (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
              ((512 * (scale : ℝ) ^ 3 * (τ_div : ℝ) + 9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log) *
                Q_pair / (N₀ * Q_lev)))
          ≤ (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
              ((9728 * heightK ^ 2 * (scale : ℝ) ^ 3 * (τ_div : ℝ) * L_log) * Q_pair / (N₀ * Q_lev))) := by gcongr
        _ = 23356928 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * 1 * (scale : ℝ) ^ 2 *
              (B ^ 2 * D_g ^ 2 * N₀ / Q_lev) := by
              field_simp [hscpos.ne', hQpair_pos.ne', hNpos.ne', hQpos.ne']; ring
        _ ≤ 25000000 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * K_B * (scale : ℝ) ^ 2 *
              (B ^ 2 * D_g ^ 2 * (N₀ + 1 / a) / Q_lev) := by gcongr; norm_num
        _ = heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (25000000 * (K_B * T₂)) := by unfold T₂; ring
    have h4 :
        (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
          (524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / (N₀ ^ 2 * a * Q_lev))) ≤
        heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (1265000000 * (K_B * T₂)) := by
      have ha_le : 1 / a ≤ N₀ + 1 / a := le_add_of_nonneg_left hNpos.le
      calc (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
              (524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / (N₀ ^ 2 * a * Q_lev)))
          = 1258815488 * 1 * (τ_div : ℝ) ^ 3 * 1 * 1 * (scale : ℝ) *
              (B ^ 2 * D_g ^ 2 * (1 / a) / Q_lev) := by
              field_simp [hscpos.ne', hQpair_pos.ne', hNpos.ne', ha.ne', hQpos.ne']; ring
        _ ≤ 1265000000 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * K_B * (scale : ℝ) ^ 2 *
              (B ^ 2 * D_g ^ 2 * (N₀ + 1 / a) / Q_lev) := by gcongr; norm_num
        _ = heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (1265000000 * (K_B * T₂)) := by unfold T₂; ring
    have hdist :
        (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
          ((10 * heightK * (scale : ℝ) * (τ_div : ℝ) + 2 * (τ_div : ℝ) * L_log) / Q_lev +
            72 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / ((g_tot : ℝ) * Q_lev) +
            (512 * (scale : ℝ) ^ 3 * (τ_div : ℝ) + 9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log) * Q_pair / (N₀ * Q_lev) +
            524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / (N₀ ^ 2 * a * Q_lev))) =
        (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
          ((10 * heightK * (scale : ℝ) * (τ_div : ℝ) + 2 * (τ_div : ℝ) * L_log) / Q_lev)) +
        (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
          (72 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / ((g_tot : ℝ) * Q_lev))) +
        (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
          ((512 * (scale : ℝ) ^ 3 * (τ_div : ℝ) + 9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log) * Q_pair / (N₀ * Q_lev))) +
        (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
          (524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / (N₀ ^ 2 * a * Q_lev))) := by ring
    have hsum1234 :
        (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
          ((10 * heightK * (scale : ℝ) * (τ_div : ℝ) + 2 * (τ_div : ℝ) * L_log) / Q_lev +
            72 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / ((g_tot : ℝ) * Q_lev) +
            (512 * (scale : ℝ) ^ 3 * (τ_div : ℝ) + 9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log) * Q_pair / (N₀ * Q_lev) +
            524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / (N₀ ^ 2 * a * Q_lev))) ≤
        heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (7400000 * (K_B ^ 2 * T₁) + 4060000000 * (K_B * T₂)) := by
      rw [hdist]
      have hadd := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
      have hlin :
          heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (7400000 * (K_B ^ 2 * T₁)) +
          heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (2770000000 * (K_B * T₂)) +
          heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (25000000 * (K_B * T₂)) +
          heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (1265000000 * (K_B * T₂)) =
          heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (7400000 * (K_B ^ 2 * T₁) + 4060000000 * (K_B * T₂)) := by ring
      rwa [hlin] at hadd
    calc P₀ ^ 2 * (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 * _)
        = P₀ ^ 2 * ((B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 * _)) := by ring
      _ ≤ P₀ ^ 2 * (heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (7400000 * (K_B ^ 2 * T₁) + 4060000000 * (K_B * T₂))) :=
        mul_le_mul_of_nonneg_left hsum1234 (sq_nonneg P₀)
      _ = _ := by ring
  have hTermB :
      Z ^ 2 * (64 * (scale : ℝ) * (τ_div : ℝ) ^ 2 * Q_pair *
        ∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹) ≤
      P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * K_B ^ 2 * (scale : ℝ) ^ 2 * (16384 * T₁) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_sum (by positivity)) (sq_nonneg Z)).trans ?_
    rw [hZ_sq]
    have hdiv : B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_lev) ≤ 256 * K_B ^ 2 * T₁ := by
      have hge : (scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 2 ≤ (scale : ℝ) ^ 2 * Q_lev := by
        rw [hQlev_eq]; unfold Q_pair
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hg1) (sq_nonneg _)
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hge).trans hBN1
    calc P₀ ^ 2 * (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * (64 * (scale : ℝ) * (τ_div : ℝ) ^ 2 * Q_pair * (L_log / Q_lev))
        = P₀ ^ 2 * 1 * (τ_div : ℝ) ^ 2 * L_log * (scale : ℝ) * (64 * (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_lev))) := by
          field_simp [hscpos.ne', hQpair_pos.ne', hQpos.ne']
      _ ≤ P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (64 * (256 * K_B ^ 2 * T₁)) := by gcongr
      _ = P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * K_B ^ 2 * (scale : ℝ) ^ 2 * (16384 * T₁) := by ring
  have hTermC :
      Z ^ 2 * (16 * (scale : ℝ) * (49 * D_g) ^ 2 * (τ_div : ℝ) ^ 2 * (U₀ : ℝ) *
        ∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹) ≤
      P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * K_B ^ 2 * (scale : ℝ) ^ 2 * (9834496 * T₁) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_sum (by positivity)) (sq_nonneg Z)).trans ?_
    rw [hZ_sq]
    have hge : (scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 3 ≤ (scale : ℝ) ^ 2 * Q_pair * Q_lev / (U₀ : ℝ) := by
      rw [hQlev_eq]; unfold Q_pair
      have : (scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 3 = (scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 2 * (1 * (U₀ : ℝ) ^ 2) / (U₀ : ℝ) := by
        field_simp [hUpos.ne']
      rw [this]; gcongr
    have hdiv : B ^ 2 * D_g ^ 2 * N₀ ^ 2 * (U₀ : ℝ) / ((scale : ℝ) ^ 2 * Q_pair * Q_lev) ≤ 256 * K_B ^ 2 * T₁ := by
      have heq : B ^ 2 * D_g ^ 2 * N₀ ^ 2 * (U₀ : ℝ) / ((scale : ℝ) ^ 2 * Q_pair * Q_lev) =
          B ^ 2 * D_g ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair * Q_lev / (U₀ : ℝ)) := by
        field_simp [hUpos.ne', hscpos.ne', hQpair_pos.ne', hQpos.ne']
      rw [heq]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hge).trans hBDN1
    calc P₀ ^ 2 * (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) *
          (16 * (scale : ℝ) * (49 * D_g) ^ 2 * (τ_div : ℝ) ^ 2 * (U₀ : ℝ) * (L_log / Q_lev))
        = P₀ ^ 2 * 1 * (τ_div : ℝ) ^ 2 * L_log * (scale : ℝ) *
          (38416 * (B ^ 2 * D_g ^ 2 * N₀ ^ 2 * (U₀ : ℝ) / ((scale : ℝ) ^ 2 * Q_pair * Q_lev))) := by
          field_simp [hscpos.ne', hQpair_pos.ne', hQpos.ne']; ring
      _ ≤ P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (38416 * (256 * K_B ^ 2 * T₁)) := by gcongr
      _ = P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * K_B ^ 2 * (scale : ℝ) ^ 2 * (9834496 * T₁) := by ring
  have hsumABC :
      Z ^ 2 *
        (((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
          ∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * H_A (c * g_tot)) +
         (64 * (scale : ℝ) * (τ_div : ℝ) ^ 2 * Q_pair *
          ∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹) +
         (16 * (scale : ℝ) * (49 * D_g) ^ 2 * (τ_div : ℝ) ^ 2 * (U₀ : ℝ) *
          ∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹)) ≤
      P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (6000000000 * (K_B ^ 2 * T₁ + K_B * T₂)) := by
    rw [mul_add, mul_add]
    have hcomb := add_le_add (add_le_add hTermA hTermB) hTermC
    have hKB2T1_nn : 0 ≤ K_B ^ 2 * T₁ := mul_nonneg (sq_nonneg _) hT1_nn
    have hKBT2_nn : 0 ≤ K_B * T₂ := mul_nonneg (by linarith) hT2_nn
    have hcoeff : (7400000 * (K_B ^ 2 * T₁) + 4060000000 * (K_B * T₂)) + 16384 * (K_B ^ 2 * T₁) + 9834496 * (K_B ^ 2 * T₁) ≤
        6000000000 * (K_B ^ 2 * T₁ + K_B * T₂) := by linarith
    have hrhs_eq :
        P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (7400000 * (K_B ^ 2 * T₁) + 4060000000 * (K_B * T₂)) +
        P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * K_B ^ 2 * (scale : ℝ) ^ 2 * (16384 * T₁) +
        P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * K_B ^ 2 * (scale : ℝ) ^ 2 * (9834496 * T₁) =
        P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 *
          ((7400000 * (K_B ^ 2 * T₁) + 4060000000 * (K_B * T₂)) + 16384 * (K_B ^ 2 * T₁) + 9834496 * (K_B ^ 2 * T₁)) := by ring
    rw [hrhs_eq] at hcomb
    exact hcomb.trans (mul_le_mul_of_nonneg_left hcoeff (by positivity))
  calc 36 * heightK ^ 3 * Z ^ 2 * _
      = 36 * heightK ^ 3 * (Z ^ 2 * _) := by ring
    _ ≤ 36 * heightK ^ 3 * (P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 *
          (6000000000 * (K_B ^ 2 * T₁ + K_B * T₂))) := mul_le_mul_of_nonneg_left hsumABC (by positivity)
    _ = bilOffConstUScale * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 *
          (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (K_B ^ 2 * T₁ + K_B * T₂) := by unfold bilOffConstUScale P₀; ring

private theorem bilDiff_positiveCost_pairs_kb_scale_le {χ W₁ W₂ : ℝ → ℂ} {B N₀ Y₂ Kχ Kw K_B α β U d : ℝ}
    {U₀ g_tot scale X τ_div : ℕ}
    (hU₀ : 1 ≤ U₀) (hg : 1 ≤ g_tot) (hscale : 1 ≤ scale)
    (hB1 : 1 ≤ B) (hKB : 1 ≤ K_B) (hB2 : B ≤ K_B * (U₀ : ℝ))
    (hNsc : (scale : ℝ) ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ))
    (hY1 : 1 ≤ Y₂) (hKχ : 0 ≤ Kχ) (hKw : 0 ≤ Kw)
    (hU : |U| ≤ 4) (hd_lo : R15Spec.small / Y₂ ≤ d)
    (hχ : ContDiff ℝ 2 χ)
    (hχ_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0)
    (hχ_deriv : ∀ k : ℕ, k ≤ 2 → ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ)
    (hW₁ : ContDiff ℝ 4 W₁)
    (hW₁_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0)
    (hW₁_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ)))
    (hW₂ : ContDiff ℝ 4 W₂)
    (hW₂_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0)
    (hW₂_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ)))
    (Pairs : Finset (ℕ × ℕ))
    (hPairs : ∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2)
    (εp : (ℕ × ℕ) → ℤ) (hεp : ∀ p ∈ Pairs, |εp p| = 1)
    (hX2 : 4 * (⌈64 * heightK * (scale : ℝ) *
      (⌊1 / (lowHeight (R15Spec.small / Y₂) N₀ * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2))⌋₊ : ℝ) *
      ((g_tot : ℝ) * (U₀ : ℝ) ^ 2)⌉).toNat ^ 2 + scale ^ 2 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div) :
    let Q_lev : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
    let aY : ℝ := lowHeight (R15Spec.small / Y₂) N₀
    let L_logY : ℝ := 1 + Real.log (max 1 (1 / (aY * Q_lev)))
    let D_g : ℝ := max 1 ((U₀ : ℝ) / B)
    let T₁ : ℝ := (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))
    let T₂Y : ℝ := B ^ 2 * D_g ^ 2 * (N₀ + 1 / aY) / Q_lev
    (∑ p ∈ Pairs,
      R15Spec.positiveCost (g_tot * p.1 * p.2) (εp p) (R15Spec.profile U d)
        (Finset.Icc 1 ⌊2 * N₀⌋₊) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2)) ≤
      (18 * ((2 * K_B + 1) * (8 * (8 + K_B)))) * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) * T₁ +
      bilOffConstUScale * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 *
        (τ_div : ℝ) ^ 3 * L_logY * (scale : ℝ) ^ 2 * (K_B ^ 2 * T₁ + K_B * T₂Y) := by
  intro Q_lev aY L_logY D_g T₁ T₂Y
  have hsc1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
  have hNpos : 0 < N₀ := by linarith
  have hBpos : 0 < B := by linarith
  have hYpos : 0 < Y₂ := by linarith
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀)
  have hgpos : (0 : ℝ) < (g_tot : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hg)
  have hQpos : 0 < Q_lev := by unfold Q_lev; positivity
  have hdY : 0 < R15Spec.small / Y₂ := div_pos R15Spec.small_pos hYpos
  have hd : 0 < d := lt_of_lt_of_le hdY hd_lo
  set a := lowHeight d N₀
  set b := 2 * highHeight d N₀
  obtain ⟨ha, hab, hlog⟩ := R15.broad_heights hd hNpos
  have haY_pos : 0 < aY := (R15.broad_heights hdY hNpos).1
  have haY_le : aY ≤ a := by
    unfold aY a lowHeight
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd_lo (Real.exp_pos _).le) (by positivity)
  have hinv_le : 1 / a ≤ 1 / aY := one_div_le_one_div_of_le haY_pos haY_le
  have hinvQ_le : 1 / (a * Q_lev) ≤ 1 / (aY * Q_lev) :=
    one_div_le_one_div_of_le (mul_pos haY_pos hQpos) (mul_le_mul_of_nonneg_right haY_le hQpos.le)
  have hX2_d :
      4 * (⌈64 * heightK * (scale : ℝ) * (⌊1 / (a * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2))⌋₊ : ℝ) *
        ((g_tot : ℝ) * (U₀ : ℝ) ^ 2)⌉).toNat ^ 2 + scale ^ 2 ≤ X := by
    have hfl : ⌊1 / (a * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2))⌋₊ ≤
        ⌊1 / (aY * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2))⌋₊ := Nat.floor_mono hinvQ_le
    have hflR : (⌊1 / (a * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2))⌋₊ : ℝ) ≤
        (⌊1 / (aY * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2))⌋₊ : ℝ) := by exact_mod_cast hfl
    have hcl : ⌈64 * heightK * (scale : ℝ) * (⌊1 / (a * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2))⌋₊ : ℝ) *
          ((g_tot : ℝ) * (U₀ : ℝ) ^ 2)⌉ ≤
        ⌈64 * heightK * (scale : ℝ) * (⌊1 / (aY * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2))⌋₊ : ℝ) *
          ((g_tot : ℝ) * (U₀ : ℝ) ^ 2)⌉ := by
      refine Int.ceil_mono ?_; have := one_le_heightK; gcongr
    have hto : (⌈64 * heightK * (scale : ℝ) * (⌊1 / (a * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2))⌋₊ : ℝ) *
          ((g_tot : ℝ) * (U₀ : ℝ) ^ 2)⌉).toNat ≤
        (⌈64 * heightK * (scale : ℝ) * (⌊1 / (aY * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2))⌋₊ : ℝ) *
          ((g_tot : ℝ) * (U₀ : ℝ) ^ 2)⌉).toNat := by omega
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hto 2)) _).trans hX2
  have hper_p (p : ℕ × ℕ) (hp : p ∈ Pairs) :
      R15Spec.positiveCost (g_tot * p.1 * p.2) (εp p) (R15Spec.profile U d)
        (Finset.Icc 1 ⌊2 * N₀⌋₊) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) ≤
      18 * coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) +
      (if hN : g_tot * p.1 * p.2 ≠ 0 then
        haveI : NeZero (g_tot * p.1 * p.2) := ⟨hN⟩
        R15.off (g_tot * p.1 * p.2)
          (R15Gram.packet (εp p) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
            (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2))
          (R15Gram.packet (εp p) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
            (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2)) a b
      else 0) := by
    have hpm := hPairs p hp
    have hlev_pos : 0 < g_tot * p.1 * p.2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hg)
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hpm.1)))
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hpm.2.2.1))
    rw [dite_eq_left hlev_pos.ne']
    let : NeZero (g_tot * p.1 * p.2) := ⟨hlev_pos.ne'⟩
    have hε0 : εp p ≠ 0 := by intro h; have := hεp p hp; simp [h] at this
    have hpkt_eq :
        R15Gram.packet (εp p) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
          (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) =
        R15Gram.packet (εp p) (R15Spec.profile U d) (R15.leftBand N₀)
          (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) := by
      funext z; unfold R15Gram.packet; symm
      refine Finset.sum_subset ?_ ?_
      · intro m hm; obtain ⟨h1, h2⟩ := (R15.mem_leftBand hNpos).mp hm
        exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith), Nat.le_floor h2⟩
      · intro m _ hnot
        have hnot_mem : (m : ℝ) / N₀ ∉ Set.Icc (1 / 2 : ℝ) 2 := by
          intro hmem; apply hnot; refine (R15.mem_leftBand hNpos).mpr ⟨?_, ?_⟩
          · have := (le_div_iff₀ hNpos).mp hmem.1; linarith
          · have := (div_le_iff₀ hNpos).mp hmem.2; linarith
        unfold bilDiffCoeff; rw [hχ_supp _ hnot_mem, zero_mul, zero_mul]
    have hpos_eq :
        R15Spec.positiveCost (g_tot * p.1 * p.2) (εp p) (R15Spec.profile U d)
          (Finset.Icc 1 ⌊2 * N₀⌋₊) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) =
        R15Spec.positiveCost (g_tot * p.1 * p.2) (εp p) (R15Spec.profile U d)
          (R15.leftBand N₀) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) := by
      unfold R15Spec.positiveCost; rw [hpkt_eq]
    rw [hpos_eq]
    have hsc : R15Gram.ScaledSupport (R15Spec.profile U d) (R15.leftBand N₀) a b :=
      R15.broad_scaled U hd hNpos fun _ hm => (R15.mem_leftBand hNpos).mp hm
    have hps := R15.positive_single (g_tot * p.1 * p.2) hε0 ha hab (R15Spec.profile_smooth U hd).continuous hsc
      (R15Gram.profile_bound U d) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2)
    rw [← hpkt_eq] at hps
    refine hps.trans (add_le_add ?_ le_rfl)
    have hsub_band : R15.leftBand N₀ ⊆ Finset.Icc 1 ⌊2 * N₀⌋₊ := fun m hm => by
      obtain ⟨h1, h2⟩ := (R15.mem_leftBand hNpos).mp hm
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith), Nat.le_floor h2⟩
    have hcsq_le : coeffSq (R15.leftBand N₀) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) ≤
        coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_band fun _ _ _ => sq_nonneg _
    exact mul_le_mul hlog hcsq_le (coeffSq_nonneg _ _) (by norm_num)
  refine (Finset.sum_le_sum hper_p).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdiag := bilDiff_diag_pairs_kb_scale_le (α := α) (β := β) hU₀ hscale hB1 hKB hB2 hNsc hKχ hKw
    (fun t => by simpa [iteratedDeriv_zero] using hχ_deriv 0 (by decide) t)
    hW₁_supp (fun x => by simpa [iteratedDeriv_zero] using hW₁_deriv 0 (by decide) x)
    hW₂_supp (fun x => by simpa [iteratedDeriv_zero] using hW₂_deriv 0 (by decide) x)
    Pairs hPairs
  have hoff := bilDiff_off_pairs_kb_scale_le (α := α) (β := β) hU₀ hg hscale hB1 hKB hB2 hNsc hN2 hKχ hKw hU hd
    hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv
    Pairs hPairs εp hεp hX2_d hτ
  refine add_le_add ?_ ?_
  · exact (mul_le_mul_of_nonneg_left hdiag (by norm_num)).trans_eq (by ring)
  · refine hoff.trans ?_
    have hL_le : 1 + Real.log (max 1 (1 / (a * Q_lev))) ≤ L_logY := by
      unfold L_logY
      exact add_le_add le_rfl (Real.log_le_log (by positivity) (max_le_max le_rfl hinvQ_le))
    have hT2_le : B ^ 2 * D_g ^ 2 * (N₀ + 1 / a) / Q_lev ≤ T₂Y := by unfold T₂Y; gcongr
    have hL_nn : 0 ≤ 1 + Real.log (max 1 (1 / (a * Q_lev))) := by
      linarith [Real.log_nonneg (le_max_left (1 : ℝ) (1 / (a * Q_lev)))]
    have hLY_nn : 0 ≤ L_logY := hL_nn.trans hL_le
    have hT1_nn : 0 ≤ T₁ := mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
    have hT2_nn : 0 ≤ B ^ 2 * D_g ^ 2 * (N₀ + 1 / a) / Q_lev := by unfold D_g; positivity
    have hC_nn : 0 ≤ bilOffConstUScale := bilOffConstUScale_pos.le
    gcongr

set_option maxHeartbeats 800000 in
/-- Relaxed Contract 2 exceptional large sieve for arbitrary coprime pairs
`p = (u, v) ∈ [U₀, 4 U₀]²` at level `g_tot * u * v` (`Q_lev = g_tot * U₀²`),
allowing both `B ≤ K_B * U₀` (`1 ≤ K_B`) and integer `scale ≥ 1`
(`N₀ ≤ 16 * scale * B * U₀`), carrying `K_B ^ 2 * (scale : ℝ) ^ 2` on the RHS. -/
theorem bilDiff_sieve_pairs_level_kb_scale {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (U₀ g_tot scale : ℕ) (B N₀ Y₂ Kχ Kw K_B α β : ℝ) (χ W₁ W₂ : ℝ → ℂ),
        1 ≤ U₀ → 1 ≤ g_tot → 1 ≤ scale → 1 ≤ K_B →
        let Q_lev : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
        1 ≤ B → B ≤ K_B * (U₀ : ℝ) →
        1 ≤ N₀ → N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ) →
        1 ≤ Y₂ → Y₂ ≤ Q_lev → 0 ≤ Kχ → 0 ≤ Kw →
        ContDiff ℝ 2 χ → (∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0) → (∀ k ≤ 2, ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ) →
        ContDiff ℝ 4 W₁ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0) → (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0) → (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ∀ (Pairs : Finset (ℕ × ℕ)),
          (∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2) →
        ∀ (Ω : (ℕ × ℕ) → Type) [∀ p, MeasurableSpace (Ω p)]
          (μd μc : ∀ p, ℕ → Measure (Ω p))
          (Bspec : ∀ p, Ω p → ℕ → ℂ) (a : ∀ p, Ω p → ℝ) (εp : (ℕ × ℕ) → ℤ),
          (∀ p ∈ Pairs, |εp p| = 1) →
          (∀ p ∈ Pairs, WeightedSide (g_tot * p.1 * p.2) (εp p)
            (fun j => μd p j + μc p j) (Bspec p) (a p)) →
        (∑ p ∈ Pairs, ∫ i, Y₂ ^ (2 * a p i) *
            ‖∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
              bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n * Bspec p i n‖ ^ 2 ∂(μd p 0)) ≤
          C * Kχ ^ 2 * Kw ^ 4 *
            (1 + 7 * |α| * N₀ / (scale : ℝ)) ^ 4 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 *
            (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
            (K_B ^ 2 * ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))) +
              (if (scale : ℝ) ≤ N₀ then K_B else K_B ^ 2) *
                (B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev)) := by
  set p_exp : ℕ := ⌈24 / δ⌉₊ + 1
  have hp_pos : 0 < p_exp := Nat.succ_pos _
  have hp_ge1 : (1 : ℝ) ≤ (p_exp : ℝ) := by exact_mod_cast hp_pos
  have hp_real : 24 / δ ≤ (p_exp : ℝ) := le_trans (Nat.le_ceil _) (by unfold p_exp; push_cast; linarith)
  have h18p_le : (18 : ℝ) / (p_exp : ℝ) ≤ 3 * δ / 4 := by
    have h24 : (24 : ℝ) / (p_exp : ℝ) ≤ δ := by
      rw [div_le_iff₀ (by exact_mod_cast hp_pos)]
      have := (div_le_iff₀ hδ).mp hp_real; linarith
    calc (18 : ℝ) / (p_exp : ℝ) = (3 / 4 : ℝ) * ((24 : ℝ) / (p_exp : ℝ)) := by ring
      _ ≤ (3 / 4 : ℝ) * δ := by gcongr
      _ = 3 * δ / 4 := by ring
  set Ca : ℝ := 4 * Real.pi / (R15Spec.small * Real.exp (-8))
  have hCa_ge1 : 1 ≤ Ca := by
    unfold Ca; rw [one_le_div (mul_pos R15Spec.small_pos (Real.exp_pos _))]
    have hsm1 : R15Spec.small ≤ 1 := R15Spec.small_le_one
    have hexp1 : Real.exp (-8) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hpi : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [R15Spec.small_pos, Real.exp_pos (-8)]
  have hCa_pos : 0 < Ca := lt_of_lt_of_le zero_lt_one hCa_ge1
  have hK1 := one_le_heightK
  set Cx : ℝ := 4 * (4096 * heightK * Ca + 1) ^ 2 + 1
  have hCx_ge1 : 1 ≤ Cx := by
    unfold Cx
    have hsq0 : 0 ≤ 4 * (4096 * heightK * Ca + 1) ^ 2 := by positivity
    linarith only [hsq0]
  have hCx_pos : 0 < Cx := lt_of_lt_of_le zero_lt_one hCx_ge1
  set Cdiv : ℝ := (p_exp : ℝ) ^ (2 ^ p_exp : ℕ) * Cx ^ (1 / (p_exp : ℝ))
  have hCdiv_ge1 : 1 ≤ Cdiv := by
    unfold Cdiv
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp_ge1) (Real.one_le_rpow hCx_ge1 (by positivity))
  have hCdiv_pos : 0 < Cdiv := lt_of_lt_of_le zero_lt_one hCdiv_ge1
  set Clog : ℝ := 1 + Real.log (64 * Ca) + (δ / 4)⁻¹
  have hClog_pos : 0 < Clog := by
    have : 0 ≤ Real.log (64 * Ca) := Real.log_nonneg (by linarith)
    unfold Clog; positivity
  have hPC := R15Spec.priceConstant_pos
  have hBO := bilOffConstUScale_pos
  set C_big : ℝ := R15Spec.priceConstant * (15552 + bilOffConstUScale * (1 + Ca)) * Cdiv ^ 3 * Clog
  set C_sm : ℝ := R15Spec.priceConstant * (36 * heightK ^ 3 * 216 * (1 + Ca)) * Clog
  set C : ℝ := max C_big C_sm
  have hC_pos : 0 < C := lt_of_lt_of_le (by unfold C_big; positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro U₀ g_tot scale B N₀ Y₂ Kχ Kw K_B α β χ W₁ W₂ hU₀ hg hscale hKB Q_lev hB1 hB2 hN1 hN2 hY1 hYQ hKχ hKw
    hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv Pairs hPairs
    Ω _ μd μc Bspec a εp hεp hWside
  have hU1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU₀
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := lt_of_lt_of_le zero_lt_one hU1
  have hg1 : (1 : ℝ) ≤ (g_tot : ℝ) := by exact_mod_cast hg
  have hgpos : (0 : ℝ) < (g_tot : ℝ) := lt_of_lt_of_le zero_lt_one hg1
  have hsc1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
  have hscpos : (0 : ℝ) < (scale : ℝ) := lt_of_lt_of_le zero_lt_one hsc1
  have hQ1 : 1 ≤ Q_lev := by unfold Q_lev; exact one_le_mul_of_one_le_of_one_le hg1 (one_le_pow₀ hU1)
  have hQpos : 0 < Q_lev := lt_of_lt_of_le zero_lt_one hQ1
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hNpos : 0 < N₀ := lt_of_lt_of_le zero_lt_one hN1
  have hYpos : 0 < Y₂ := lt_of_lt_of_le zero_lt_one hY1
  set M_arg : ℝ := Q_lev * B * (scale : ℝ)
  have hM1 : 1 ≤ M_arg := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hQ1 hB1) hsc1
  have hMpos : 0 < M_arg := lt_of_lt_of_le zero_lt_one hM1
  set D_g : ℝ := max 1 ((U₀ : ℝ) / B)
  set T₁ : ℝ := (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))
  set T₂ : ℝ := B ^ 2 * D_g ^ 2 * (N₀ * Y₂) / Q_lev
  have hT1_nn : 0 ≤ T₁ := mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
  have hT2_nn : 0 ≤ T₂ := by unfold T₂ D_g; positivity
  have hpf1 : 1 ≤ phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 :=
    one_le_pow₀ (one_le_phaseFactorU hBpos.le (by positivity))
  have hpf_eq :
      phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 =
        (1 + 7 * |α| * N₀ / (scale : ℝ)) ^ 4 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 := by
    unfold phaseFactorU; ring
  have hQM : Q_lev ≤ M_arg := by
    unfold M_arg; rw [mul_assoc]; exact le_mul_of_one_le_right hQpos.le (one_le_mul_of_one_le_of_one_le hB1 hsc1)
  have hBM : B ≤ M_arg := by
    unfold M_arg; calc B = 1 * B * 1 := by ring
      _ ≤ Q_lev * B * (scale : ℝ) := by gcongr
  have hscM : (scale : ℝ) ≤ M_arg := by
    unfold M_arg; exact le_mul_of_one_le_left hscpos.le (one_le_mul_of_one_le_of_one_le hQ1 hB1)
  have hlog_bound (x : ℝ) (hx1 : 1 ≤ x) (hx2 : x ≤ 64 * Ca * M_arg) :
      1 + Real.log x ≤ Clog * M_arg ^ (δ / 4) := by
    have hlog1 : Real.log x ≤ Real.log (64 * Ca) + Real.log M_arg := by
      have h := Real.log_le_log (by linarith) hx2
      rwa [Real.log_mul (by positivity) hMpos.ne'] at h
    have hlogM : Real.log M_arg ≤ (δ / 4)⁻¹ * M_arg ^ (δ / 4) := log_le_rpow_const (by linarith) M_arg hM1
    have hMδ1 : 1 ≤ M_arg ^ (δ / 4) := Real.one_le_rpow hM1 (by linarith)
    have hlog64_nn : 0 ≤ Real.log (64 * Ca) := Real.log_nonneg (by linarith only [hCa_ge1])
    unfold Clog; rw [add_mul]
    have h1 : 1 + Real.log (64 * Ca) ≤ (1 + Real.log (64 * Ca)) * M_arg ^ (δ / 4) :=
      le_mul_of_one_le_right (add_nonneg zero_le_one hlog64_nn) hMδ1
    linarith only [hlog1, hlogM, h1]
  have hlog2B_le : 1 + Real.log (2 * B) ≤ Clog * M_arg ^ (δ / 4) :=
    hlog_bound (2 * B) (by linarith only [hB1]) (by
      calc 2 * B = 2 * 1 * B := by ring
        _ ≤ 64 * Ca * M_arg := by gcongr; norm_num)
  set S : Finset ℕ := Finset.Icc 1 ⌊2 * N₀⌋₊
  have hS_pos : ∀ n ∈ S, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  set aY : ℝ := lowHeight (R15Spec.small / Y₂) N₀
  have haY_inv : 1 / aY = Ca * Y₂ * N₀ := by
    unfold aY lowHeight Ca
    field_simp [R15Spec.small_pos.ne', hYpos.ne', hNpos.ne', (Real.exp_pos (-8)).ne', Real.pi_pos.ne']
  have haY_pos : 0 < aY := (R15.broad_heights (div_pos R15Spec.small_pos hYpos) hNpos).1
  set T₂Y : ℝ := B ^ 2 * D_g ^ 2 * (N₀ + 1 / aY) / Q_lev
  have hT2Y_nn : 0 ≤ T₂Y := by unfold T₂Y D_g; positivity
  have hT2Y_le : T₂Y ≤ (1 + Ca) * T₂ := by
    unfold T₂Y T₂; rw [haY_inv]
    have hNY : N₀ + Ca * Y₂ * N₀ ≤ (1 + Ca) * (N₀ * Y₂) :=
      (add_le_add (le_mul_of_one_le_right hNpos.le hY1) le_rfl).trans_eq (by ring)
    calc B ^ 2 * D_g ^ 2 * (N₀ + Ca * Y₂ * N₀) / Q_lev
        ≤ B ^ 2 * D_g ^ 2 * ((1 + Ca) * (N₀ * Y₂)) / Q_lev := by gcongr
      _ = (1 + Ca) * (B ^ 2 * D_g ^ 2 * (N₀ * Y₂) / Q_lev) := by ring
  have hsum_wside :
      (∑ p ∈ Pairs, ∫ i, Y₂ ^ (2 * a p i) *
          ‖∑ n ∈ S, bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n * Bspec p i n‖ ^ 2 ∂(μd p 0)) ≤
      ∑ p ∈ Pairs,
        weightedPrice (g_tot * p.1 * p.2) (εp p) Y₂ 0 S
          (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hw := hWside p hp Y₂ hY1 0 S hS_pos (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2)
    have hpkt_simp :
        (fun i => Y₂ ^ (2 * a p i) *
          ‖packet (Bspec p) S (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) 0 i‖ ^ 2) =
        (fun i => Y₂ ^ (2 * a p i) *
          ‖∑ n ∈ S, bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n * Bspec p i n‖ ^ 2) := by
      funext i; simp [packet]
    have hint := hw.1; have hbd := hw.2
    rw [hpkt_simp] at hint hbd
    exact (integral_mono_measure (Measure.le_add_right le_rfl)
      (Eventually.of_forall fun i => mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)) hint).trans hbd
  have hN_pos_p : ∀ p ∈ Pairs, 0 < g_tot * p.1 * p.2 := fun p hp => by
    have hpm := hPairs p hp
    exact Nat.mul_pos (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hg)
      (Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hpm.1)))
      (Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hpm.2.2.1))
  have hMδ_split : M_arg ^ (3 * δ / 4) * M_arg ^ (δ / 4) = M_arg ^ δ := by
    rw [← Real.rpow_add hMpos]; congr 1; ring
  have hKB_sq_ge1 : 1 ≤ K_B ^ 2 := one_le_pow₀ hKB
  have hsc_sq_ge1 : 1 ≤ (scale : ℝ) ^ 2 := one_le_pow₀ hsc1
  by_cases hNsc : (scale : ℝ) ≤ N₀
  · have hN_le_64M : N₀ ≤ 64 * M_arg := by
      unfold M_arg Q_lev
      calc N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ) := hN2
        _ = 16 * (1 * ((U₀ : ℝ) * 1)) * B * (scale : ℝ) := by ring
        _ ≤ 16 * ((g_tot : ℝ) * ((U₀ : ℝ) * (U₀ : ℝ))) * B * (scale : ℝ) := by gcongr
        _ = 16 * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2 * B * (scale : ℝ)) := by ring
        _ ≤ 64 * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2 * B * (scale : ℝ)) := by gcongr; norm_num
    have h1aYQ_le : 1 / (aY * Q_lev) ≤ 64 * Ca * M_arg := by
      have hrew : 1 / (aY * Q_lev) = Ca * (Y₂ / Q_lev) * N₀ := by rw [div_mul_eq_div_div, haY_inv]; ring
      rw [hrew]
      have hYQ1 : Y₂ / Q_lev ≤ 1 := (div_le_one hQpos).mpr hYQ
      calc Ca * (Y₂ / Q_lev) * N₀ ≤ Ca * 1 * (64 * M_arg) := by gcongr
        _ = 64 * Ca * M_arg := by ring
    set C_maxY : ℕ := ⌊1 / (aY * Q_lev)⌋₊
    set R_top : ℤ := ⌈64 * heightK * (scale : ℝ) * (C_maxY : ℝ) * Q_lev⌉
    set X_Y : ℕ := 4 * R_top.toNat ^ 2 + scale ^ 2
    set τ_div : ℕ := r3Tau X_Y
    have hτ_bd : ∀ m : ℕ, 0 < m → m ≤ X_Y → m.divisors.card ≤ τ_div := fun m hm hmx => r3Tau_bound hm hmx
    have hX_le : (X_Y : ℝ) ≤ Cx * M_arg ^ 6 := by
      have hRtop_le : (R_top.toNat : ℝ) ≤ (4096 * heightK * Ca + 1) * M_arg ^ 3 := by
        have hR_nn : 0 ≤ R_top := Int.ceil_nonneg (by positivity)
        have hcast : (R_top.toNat : ℝ) = (R_top : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hR_nn
        rw [hcast]
        have hlt : (R_top : ℝ) < 64 * heightK * (scale : ℝ) * (C_maxY : ℝ) * Q_lev + 1 := Int.ceil_lt_add_one _
        have hC_le : (C_maxY : ℝ) ≤ 64 * Ca * M_arg := (Nat.floor_le (by positivity)).trans h1aYQ_le
        have h1M3 : (1 : ℝ) ≤ M_arg ^ 3 := one_le_pow₀ hM1
        calc (R_top : ℝ) ≤ 64 * heightK * (scale : ℝ) * (C_maxY : ℝ) * Q_lev + 1 := hlt.le
          _ ≤ 64 * heightK * M_arg * (64 * Ca * M_arg) * M_arg + M_arg ^ 3 := by gcongr
          _ = (4096 * heightK * Ca + 1) * M_arg ^ 3 := by ring
      have hsq : (R_top.toNat : ℝ) ^ 2 ≤ (4096 * heightK * Ca + 1) ^ 2 * M_arg ^ 6 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hRtop_le 2).trans_eq (by ring)
      have hsc2M6 : (scale : ℝ) ^ 2 ≤ M_arg ^ 6 := by
        calc (scale : ℝ) ^ 2 ≤ M_arg ^ 2 := pow_le_pow_left₀ hscpos.le hscM 2
          _ ≤ M_arg ^ 6 := pow_le_pow_right₀ hM1 (by decide)
      unfold X_Y Cx; push_cast
      linarith only [hsq, hsc2M6]
    have hτ_le : (τ_div : ℝ) ≤ Cdiv * M_arg ^ ((6 : ℝ) / (p_exp : ℝ)) := by
      have h1 := r3Tau_rpow X_Y p_exp hp_pos
      refine h1.trans ?_
      have hr1 : (X_Y : ℝ) ^ (1 / (p_exp : ℝ)) ≤ (Cx * M_arg ^ 6) ^ (1 / (p_exp : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hX_le (by positivity)
      rw [Real.mul_rpow hCx_pos.le (by positivity), ← Real.rpow_natCast M_arg 6,
        ← Real.rpow_mul hMpos.le] at hr1
      calc (p_exp : ℝ) ^ (2 ^ p_exp : ℕ) * (X_Y : ℝ) ^ (1 / (p_exp : ℝ))
          ≤ (p_exp : ℝ) ^ (2 ^ p_exp : ℕ) * (Cx ^ (1 / (p_exp : ℝ)) * M_arg ^ ((6 : ℝ) * (1 / (p_exp : ℝ)))) :=
            mul_le_mul_of_nonneg_left hr1 (by positivity)
        _ = Cdiv * M_arg ^ ((6 : ℝ) / (p_exp : ℝ)) := by unfold Cdiv; rw [mul_one_div]; ring
    have hτ3_le : (τ_div : ℝ) ^ 3 ≤ Cdiv ^ 3 * M_arg ^ (3 * δ / 4) := by
      have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hτ_le 3
      rw [mul_pow, ← Real.rpow_mul_natCast hMpos.le] at h3
      refine h3.trans ?_
      have hexp : (6 : ℝ) / (p_exp : ℝ) * ((3 : ℕ) : ℝ) ≤ 3 * δ / 4 := by
        calc (6 : ℝ) / (p_exp : ℝ) * ((3 : ℕ) : ℝ) = (18 : ℝ) / (p_exp : ℝ) := by push_cast; ring
          _ ≤ 3 * δ / 4 := h18p_le
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM1 hexp) (by positivity)
    have hLlogY_le : 1 + Real.log (max 1 (1 / (aY * Q_lev))) ≤ Clog * M_arg ^ (δ / 4) :=
      hlog_bound _ (le_max_left _ _) (max_le (by
        calc (1 : ℝ) = 1 * 1 * 1 := by ring
          _ ≤ 64 * Ca * M_arg := by gcongr; norm_num) h1aYQ_le)
    set Q_bd : ℝ :=
      (18 * ((2 * K_B + 1) * (8 * (8 + K_B)))) * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) * T₁ +
      bilOffConstUScale * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 *
        (τ_div : ℝ) ^ 3 * (1 + Real.log (max 1 (1 / (aY * Q_lev)))) * (scale : ℝ) ^ 2 * (K_B ^ 2 * T₁ + K_B * T₂Y)
    have hQbd_nn : 0 ≤ Q_bd := by
      have h1 : 0 ≤ 1 + Real.log (2 * B) := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * B by linarith)]
      have h2 : 0 ≤ 1 + Real.log (max 1 (1 / (aY * Q_lev))) := by
        linarith [Real.log_nonneg (le_max_left (1 : ℝ) (1 / (aY * Q_lev)))]
      unfold Q_bd; positivity
    have hprice := sum_weightedPrice_zero_le Pairs (fun p => g_tot * p.1 * p.2) hN_pos_p εp hεp hY1 hS_pos
      (fun p => bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) hQbd_nn
      (fun ε' hε' U d hU hd_lo =>
        bilDiff_positiveCost_pairs_kb_scale_le hU₀ hg hscale hB1 hKB hB2 hNsc hN2 hY1 hKχ hKw hU hd_lo
          hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv
          Pairs hPairs ε' hε' le_rfl hτ_bd)
    refine (hsum_wside.trans hprice).trans ?_
    rw [ite_eq_left hNsc]
    have hpart1 :
        (18 * ((2 * K_B + 1) * (8 * (8 + K_B)))) * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) * T₁ ≤
          15552 * Cdiv ^ 3 * Clog * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 *
            M_arg ^ δ * (scale : ℝ) ^ 2 * (K_B ^ 2 * T₁ + K_B * T₂) := by
      have hlog2_nn : 0 ≤ 1 + Real.log (2 * B) := add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hB1]))
      have h1_le_cd : (1 : ℝ) ≤ Cdiv ^ 3 * M_arg ^ (3 * δ / 4) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCdiv_ge1) (Real.one_le_rpow hM1 (by linarith))
      have hT12 : K_B ^ 2 * T₁ ≤ K_B ^ 2 * T₁ + K_B * T₂ := le_add_of_nonneg_right (mul_nonneg (by linarith) hT2_nn)
      have hkb_c : 18 * ((2 * K_B + 1) * (8 * (8 + K_B))) ≤ 15552 * K_B ^ 2 := by
        have h1 : 2 * K_B + 1 ≤ 3 * K_B := by linarith
        have h2 : 8 + K_B ≤ 9 * K_B := by linarith
        calc 18 * ((2 * K_B + 1) * (8 * (8 + K_B)))
            ≤ 18 * ((3 * K_B) * (8 * (9 * K_B))) := by gcongr
          _ = 3888 * K_B ^ 2 := by ring
          _ ≤ 15552 * K_B ^ 2 := by gcongr; norm_num
      calc (18 * ((2 * K_B + 1) * (8 * (8 + K_B)))) * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) * T₁
          = (18 * ((2 * K_B + 1) * (8 * (8 + K_B)))) * Kχ ^ 2 * Kw ^ 4 * 1 *
              (1 * (1 + Real.log (2 * B))) * 1 * T₁ := by ring
        _ ≤ (15552 * K_B ^ 2) * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 *
              ((Cdiv ^ 3 * M_arg ^ (3 * δ / 4)) * (Clog * M_arg ^ (δ / 4))) * (scale : ℝ) ^ 2 * T₁ := by gcongr
        _ = 15552 * Cdiv ^ 3 * Clog * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 *
              (M_arg ^ (3 * δ / 4) * M_arg ^ (δ / 4)) * (scale : ℝ) ^ 2 * (K_B ^ 2 * T₁) := by ring
        _ ≤ 15552 * Cdiv ^ 3 * Clog * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 *
              (M_arg ^ (3 * δ / 4) * M_arg ^ (δ / 4)) * (scale : ℝ) ^ 2 * (K_B ^ 2 * T₁ + K_B * T₂) := by gcongr
        _ = _ := by rw [hMδ_split]
    have hpart2 :
        bilOffConstUScale * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 *
          (τ_div : ℝ) ^ 3 * (1 + Real.log (max 1 (1 / (aY * Q_lev)))) * (scale : ℝ) ^ 2 * (K_B ^ 2 * T₁ + K_B * T₂Y) ≤
        bilOffConstUScale * (1 + Ca) * Cdiv ^ 3 * Clog * Kχ ^ 2 * Kw ^ 4 *
          phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 * M_arg ^ δ * (scale : ℝ) ^ 2 * (K_B ^ 2 * T₁ + K_B * T₂) := by
      have hL_nn : 0 ≤ 1 + Real.log (max 1 (1 / (aY * Q_lev))) := by
        exact add_nonneg zero_le_one (Real.log_nonneg (le_max_left (1 : ℝ) (1 / (aY * Q_lev))))
      have hT_le : K_B ^ 2 * T₁ + K_B * T₂Y ≤ (1 + Ca) * (K_B ^ 2 * T₁ + K_B * T₂) := by
        have h1 : K_B ^ 2 * T₁ ≤ (1 + Ca) * (K_B ^ 2 * T₁) :=
          le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) hT1_nn) (by linarith only [hCa_ge1])
        have h2 : K_B * T₂Y ≤ (1 + Ca) * (K_B * T₂) := by
          calc K_B * T₂Y ≤ K_B * ((1 + Ca) * T₂) := mul_le_mul_of_nonneg_left hT2Y_le (by linarith)
            _ = (1 + Ca) * (K_B * T₂) := by ring
        linarith
      calc bilOffConstUScale * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 *
            (τ_div : ℝ) ^ 3 * (1 + Real.log (max 1 (1 / (aY * Q_lev)))) * (scale : ℝ) ^ 2 * (K_B ^ 2 * T₁ + K_B * T₂Y)
          ≤ bilOffConstUScale * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 *
            (Cdiv ^ 3 * M_arg ^ (3 * δ / 4)) * (Clog * M_arg ^ (δ / 4)) * (scale : ℝ) ^ 2 * ((1 + Ca) * (K_B ^ 2 * T₁ + K_B * T₂)) := by gcongr
        _ = bilOffConstUScale * (1 + Ca) * Cdiv ^ 3 * Clog * Kχ ^ 2 * Kw ^ 4 *
            phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 * (M_arg ^ (3 * δ / 4) * M_arg ^ (δ / 4)) *
            (scale : ℝ) ^ 2 * (K_B ^ 2 * T₁ + K_B * T₂) := by ring
        _ = _ := by rw [hMδ_split]
    calc R15Spec.priceConstant * Q_bd
        ≤ R15Spec.priceConstant *
            (15552 * Cdiv ^ 3 * Clog * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 *
              M_arg ^ δ * (scale : ℝ) ^ 2 * (K_B ^ 2 * T₁ + K_B * T₂) +
            bilOffConstUScale * (1 + Ca) * Cdiv ^ 3 * Clog * Kχ ^ 2 * Kw ^ 4 *
              phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 * M_arg ^ δ * (scale : ℝ) ^ 2 * (K_B ^ 2 * T₁ + K_B * T₂)) :=
          mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) hPC.le
      _ = C_big * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 *
            M_arg ^ δ * (scale : ℝ) ^ 2 * (K_B ^ 2 * T₁ + K_B * T₂) := by unfold C_big; ring
      _ ≤ C * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 *
            M_arg ^ δ * (scale : ℝ) ^ 2 * (K_B ^ 2 * T₁ + K_B * T₂) := by gcongr; exact le_max_left _ _
      _ = C * Kχ ^ 2 * Kw ^ 4 *
            (1 + 7 * |α| * N₀ / (scale : ℝ)) ^ 4 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 *
            M_arg ^ δ * (scale : ℝ) ^ 2 * (K_B ^ 2 * T₁ + K_B * T₂) := by rw [hpf_eq]; ring
  · push Not at hNsc
    rw [ite_eq_right (not_le.mpr hNsc)]
    by_cases hNhalf : (scale : ℝ) ≤ 2 * N₀
    · set Q_sm : ℝ := (36 * heightK ^ 3) * ((2 * K_B + 1) * (8 * (8 + K_B))) * Kχ ^ 2 * Kw ^ 4 *
        (1 + Real.log (2 * B)) * (T₁ + T₂Y)
      have hQsm_nn : 0 ≤ Q_sm := by
        have h1 : 0 ≤ 1 + Real.log (2 * B) := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * B by linarith)]
        unfold Q_sm; positivity
      have hprice := sum_weightedPrice_zero_le Pairs (fun p => g_tot * p.1 * p.2) hN_pos_p εp hεp hY1 hS_pos
        (fun p => bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) hQsm_nn
        (fun ε' hε' U d _ hd_lo =>
          bilDiff_positiveCost_small_N0 hU₀ hg hscale hB1 hKB hB2 hN1 hNsc hNhalf hY1 hKχ hKw hd_lo
            hχ_supp (fun t => by simpa [iteratedDeriv_zero] using hχ_deriv 0 (by decide) t)
            hW₁_supp (fun x => by simpa [iteratedDeriv_zero] using hW₁_deriv 0 (by decide) x)
            hW₂_supp (fun x => by simpa [iteratedDeriv_zero] using hW₂_deriv 0 (by decide) x)
            Pairs hPairs ε' hε')
      refine (hsum_wside.trans hprice).trans ?_
      have hkb_c : (2 * K_B + 1) * (8 * (8 + K_B)) ≤ 216 * K_B ^ 2 := by
        have h1 : 2 * K_B + 1 ≤ 3 * K_B := by linarith
        have h2 : 8 + K_B ≤ 9 * K_B := by linarith
        calc (2 * K_B + 1) * (8 * (8 + K_B)) ≤ (3 * K_B) * (8 * (9 * K_B)) := by gcongr
          _ = 216 * K_B ^ 2 := by ring
      have hT_le : T₁ + T₂Y ≤ (1 + Ca) * (T₁ + T₂) :=
        (add_le_add (le_mul_of_one_le_left hT1_nn (show 1 ≤ 1 + Ca by linarith only [hCa_ge1])) hT2Y_le).trans_eq (by ring)
      have hMδ3 : 1 ≤ M_arg ^ (3 * δ / 4) := Real.one_le_rpow hM1 (by linarith)
      have hlog2_nn : 0 ≤ 1 + Real.log (2 * B) := add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hB1]))
      calc R15Spec.priceConstant * Q_sm
          = R15Spec.priceConstant * (36 * heightK ^ 3) * ((2 * K_B + 1) * (8 * (8 + K_B))) * Kχ ^ 2 * Kw ^ 4 *
              1 * (1 * (1 + Real.log (2 * B))) * 1 * (T₁ + T₂Y) := by unfold Q_sm; ring
        _ ≤ R15Spec.priceConstant * (36 * heightK ^ 3) * (216 * K_B ^ 2) * Kχ ^ 2 * Kw ^ 4 *
              phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 * (M_arg ^ (3 * δ / 4) * (Clog * M_arg ^ (δ / 4))) *
              (scale : ℝ) ^ 2 * ((1 + Ca) * (T₁ + T₂)) := by gcongr
        _ = C_sm * K_B ^ 2 * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 *
              (M_arg ^ (3 * δ / 4) * M_arg ^ (δ / 4)) * (scale : ℝ) ^ 2 * (T₁ + T₂) := by unfold C_sm; ring
        _ = C_sm * K_B ^ 2 * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 *
              M_arg ^ δ * (scale : ℝ) ^ 2 * (T₁ + T₂) := by rw [hMδ_split]
        _ ≤ C * K_B ^ 2 * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ ^ 2 *
              M_arg ^ δ * (scale : ℝ) ^ 2 * (T₁ + T₂) := by gcongr; exact le_max_right _ _
        _ = C * Kχ ^ 2 * Kw ^ 4 *
              (1 + 7 * |α| * N₀ / (scale : ℝ)) ^ 4 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 *
              M_arg ^ δ * (scale : ℝ) ^ 2 * (K_B ^ 2 * T₁ + K_B ^ 2 * T₂) := by rw [hpf_eq]; ring
    · push Not at hNhalf
      have hzero_sum :
          (∑ p ∈ Pairs, ∫ i, Y₂ ^ (2 * a p i) *
              ‖∑ n ∈ S, bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n * Bspec p i n‖ ^ 2 ∂(μd p 0)) = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        have hzero_i : ∀ i, Y₂ ^ (2 * a p i) *
            ‖∑ n ∈ S, bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n * Bspec p i n‖ ^ 2 = 0 := fun i => by
          have hs0 : (∑ n ∈ S, bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n * Bspec p i n) = 0 := by
            refine Finset.sum_eq_zero fun n hn => ?_
            have hni := Finset.mem_Icc.mp hn
            have hlt : n < scale := by
              have h1 : (n : ℝ) ≤ 2 * N₀ := (Nat.le_floor_iff (by linarith)).mp hni.2
              have h2 : (n : ℝ) < (scale : ℝ) := h1.trans_lt hNhalf
              exact_mod_cast h2
            have hndvd : ¬ scale ∣ n := Nat.not_dvd_of_pos_of_lt hni.1 hlt
            rw [bilDiffCoeff_scale_eq_zero_of_not_dvd hndvd, zero_mul]
          rw [hs0, norm_zero, zero_pow (by decide), mul_zero]
        simp_rw [hzero_i]; simp
      rw [hzero_sum]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        hC_pos.le (sq_nonneg Kχ)) (pow_nonneg hKw _))
        (pow_nonneg (by positivity) _)) (pow_nonneg (by positivity) _))
        (Real.rpow_nonneg hMpos.le _)) (sq_nonneg _))
        (add_nonneg (mul_nonneg (sq_nonneg K_B) hT1_nn) (mul_nonneg (sq_nonneg K_B) hT2_nn))

end PascadiTwf.Bilinear
end

import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.SparseBilinearGenCore

/-!
Layer 4 (Part 5b): Generalization of `SparseBilinearSieve` (`Contract 2`) to arbitrary
coprime pairs `(u, v) ∈ [U₀, 4 U₀]²` at level `g_tot * u * v` and arbitrary `scale ≥ 1`,
saving `1 / g_tot` on both diagonal and off-diagonal terms.

Exports:
- `bilOffConstU`, `bilDiff_off_pairs_le`, `bilDiff_positiveCost_pairs_le`
- `bilDiff_sieve_pairs_level`
-/

noncomputable section

namespace Bfi47Spec.Bilinear

open Finset Filter MeasureTheory Set FourierTransform Real
open scoped UpperHalfPlane ComplexConjugate BigOperators ContDiff Topology

open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Bfi47Spec.Exc
open Bfi47Spec.Sparse
open Bfi47Spec.Weighted
open Bfi47Spec.Watt

private theorem bilDiff_pairs_caseB_le {U₀ scale c X τ_div : ℕ} {B N₀ : ℝ}
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale) (hc : 1 ≤ c)
    (Pairs : Finset (ℕ × ℕ))
    (hPairs : ∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2)
    (εp : (ℕ × ℕ) → ℤ) (hεp : ∀ p ∈ Pairs, |εp p| = 1)
    (hX1 : scale ^ 2 ≤ X) (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div) :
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
                  r * r' + (scale : ℤ) ^ 2 = 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                  radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
              else 0
      else 0) ≤
    64 * (scale : ℝ) * (τ_div : ℝ) ^ 2 * Q_pair := by
  intro Q_pair R_max K_box
  have hM_ne : -((scale : ℤ) ^ 2) ≠ 0 := by
    have : 0 < scale := Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
    exact neg_ne_zero.mpr (by positivity)
  have hM_abs : (-((scale : ℤ) ^ 2)).natAbs ≤ X := by
    rwa [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast]
  have hc_ne : (c : ℤ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hc).ne'
  set BoxR : Finset (ℤ × ℤ) := Finset.Icc (-R_max) R_max ×ˢ Finset.Icc (-R_max) R_max
  set BoxK : Finset (ℤ × ℤ) := K_box ×ˢ K_box
  have hR_card : (BoxR.filter (fun p => p.1 * p.2 = -((scale : ℤ) ^ 2))).card ≤ 2 * τ_div :=
    card_int_mul_eq_le hM_ne hM_abs hτ BoxR
  have hK_card (r r' : ℤ) :
      (BoxK.filter (fun kl => (r + (c : ℤ) * kl.1) * (r' + (c : ℤ) * kl.2) = -((scale : ℤ) ^ 2))).card ≤ 2 * τ_div := by
    let φ (kl : ℤ × ℤ) : ℤ × ℤ := (r + (c : ℤ) * kl.1, r' + (c : ℤ) * kl.2)
    have hinj : Function.Injective φ := fun a b hab => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hab; dsimp only [φ] at h1 h2
      exact Prod.ext (mul_left_cancel₀ hc_ne (by linarith)) (mul_left_cancel₀ hc_ne (by linarith))
    set F := BoxK.filter (fun kl => (r + (c : ℤ) * kl.1) * (r' + (c : ℤ) * kl.2) = -((scale : ℤ) ^ 2))
    have hsub : F.image φ ⊆ (BoxK.image φ).filter (fun p => p.1 * p.2 = -((scale : ℤ) ^ 2)) := by
      intro p hp; obtain ⟨kl, hkl, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨kl, (Finset.mem_filter.mp hkl).1, rfl⟩, (Finset.mem_filter.mp hkl).2⟩
    calc
      F.card = (F.image φ).card := (Finset.card_image_of_injOn (fun _ _ _ _ h => hinj h)).symm
      _ ≤ ((BoxK.image φ).filter (fun p => p.1 * p.2 = -((scale : ℤ) ^ 2))).card := Finset.card_le_card hsub
      _ ≤ 2 * τ_div := card_int_mul_eq_le hM_ne hM_abs hτ (BoxK.image φ)
  have hper_p (p : ℕ × ℕ) (hp : p ∈ Pairs) :
      (if hq : c * p.1 * p.2 ≠ 0 then
        haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
        ∑ w : (ZMod (c * p.1 * p.2))ˣ,
          ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
            ∑ k ∈ K_box, ∑ l ∈ K_box,
              if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                  r * r' + (scale : ℤ) ^ 2 = 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                  radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
              else 0
      else 0) ≤ 4 * (scale : ℝ) * (τ_div : ℝ) ^ 2 := by
    split_ifs with hq
    · let : NeZero (c * p.1 * p.2) := ⟨hq⟩
      have hcop := (hPairs p hp).2.2.2.2
      have hle1 :
          (∑ w : (ZMod (c * p.1 * p.2))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 = 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                  gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                else 0) ≤
          ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
            ∑ k ∈ K_box, ∑ l ∈ K_box,
              if r * r' = -((scale : ℤ) ^ 2) ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) = -((scale : ℤ) ^ 2) then
                (scale : ℝ) else 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_le_sum fun r _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_le_sum fun r' _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_le_sum fun k _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_le_sum fun l _ => ?_
        by_cases heq : r * r' = -((scale : ℤ) ^ 2) ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) = -((scale : ℤ) ^ 2)
        · rw [ite_eq_left heq]
          have hw1 : gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
              radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r' ≤ 1 := by
            have g1 := (pow_le_pow_left₀ (gapWeightU_pos B U₀ k).le (gapWeightU_le_one B U₀ k) 2).trans_eq (one_pow 2)
            have g2 := (pow_le_pow_left₀ (gapWeightU_pos B U₀ l).le (gapWeightU_le_one B U₀ l) 2).trans_eq (one_pow 2)
            have h12 := (mul_le_mul g1 g2 (sq_nonneg _) zero_le_one).trans_eq (mul_one 1)
            have h123 := (mul_le_mul h12 (radWeightQ_le_one N₀ scale c Q_pair r)
              (radWeightQ_pos _ _ _ _ _).le zero_le_one).trans_eq (mul_one 1)
            exact (mul_le_mul h123 (radWeightQ_le_one N₀ scale c Q_pair r')
              (radWeightQ_pos _ _ _ _ _).le zero_le_one).trans_eq (mul_one 1)
          have hsum_w :
              (∑ w : (ZMod (c * p.1 * p.2))ˣ,
                if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 = 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                  gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                else 0) ≤
              ∑ w : (ZMod (c * p.1 * p.2))ˣ,
                if bilValid scale c p.1 p.2 (εp p) w r r' k l then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun w _ => by
              split_ifs with h1 h2
              · exact hw1
              · exact absurd h1.1 h2
              · exact zero_le_one
              · exact le_rfl
          refine hsum_w.trans ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast card_units_bilValidU_le hc hcop hscale (hεp p hp) r r' k l
        · rw [ite_eq_right heq]
          exact (Finset.sum_eq_zero fun w _ => ite_eq_right fun h => heq ⟨by linarith [h.2.1], by linarith [h.2.2]⟩).le
      refine hle1.trans ?_
      rw [← Finset.sum_product']
      have hinner (rr : ℤ × ℤ) :
          (∑ k ∈ K_box, ∑ l ∈ K_box,
            if rr.1 * rr.2 = -((scale : ℤ) ^ 2) ∧ (rr.1 + (c : ℤ) * k) * (rr.2 + (c : ℤ) * l) = -((scale : ℤ) ^ 2) then
              (scale : ℝ) else 0) ≤
          if rr.1 * rr.2 = -((scale : ℤ) ^ 2) then 2 * (scale : ℝ) * (τ_div : ℝ) else 0 := by
        by_cases hrr : rr.1 * rr.2 = -((scale : ℤ) ^ 2)
        · rw [ite_eq_left hrr, ← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hfilt : BoxK.filter (fun kl => rr.1 * rr.2 = -((scale : ℤ) ^ 2) ∧
              (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) = -((scale : ℤ) ^ 2)) =
              BoxK.filter (fun kl => (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) = -((scale : ℤ) ^ 2)) := by
            ext kl; simp [hrr]
          rw [hfilt]
          calc _ ≤ (2 * (τ_div : ℝ)) * (scale : ℝ) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hK_card rr.1 rr.2) (Nat.cast_nonneg _)
            _ = 2 * (scale : ℝ) * (τ_div : ℝ) := by ring
        · rw [ite_eq_right hrr]; simp [hrr]
      refine (Finset.sum_le_sum fun rr _ => hinner rr).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      calc
        ((BoxR.filter (fun rr => rr.1 * rr.2 = -((scale : ℤ) ^ 2))).card : ℝ) * (2 * (scale : ℝ) * (τ_div : ℝ))
            ≤ (2 * (τ_div : ℝ)) * (2 * (scale : ℝ) * (τ_div : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hR_card) (by positivity)
        _ = 4 * (scale : ℝ) * (τ_div : ℝ) ^ 2 := by ring
    · positivity
  have hPcard : (Pairs.card : ℝ) ≤ 16 * Q_pair := by
    have hsub : Pairs ⊆ Finset.Icc U₀ (4 * U₀) ×ˢ Finset.Icc U₀ (4 * U₀) := fun p hp => by
      have h := hPairs p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩, Finset.mem_Icc.mpr ⟨h.2.2.1, h.2.2.2.1⟩⟩
    have hc : Pairs.card ≤ (3 * U₀ + 1) * (3 * U₀ + 1) := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_product, Nat.card_Icc, show 4 * U₀ + 1 - U₀ = 3 * U₀ + 1 by omega]
    have hU1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU₀
    have hcR : (Pairs.card : ℝ) ≤ (3 * (U₀ : ℝ) + 1) * (3 * (U₀ : ℝ) + 1) := by exact_mod_cast hc
    unfold Q_pair; nlinarith
  refine (Finset.sum_le_sum hper_p).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc
    (Pairs.card : ℝ) * (4 * (scale : ℝ) * (τ_div : ℝ) ^ 2)
        ≤ (16 * Q_pair) * (4 * (scale : ℝ) * (τ_div : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hPcard (by positivity)
    _ = 64 * (scale : ℝ) * (τ_div : ℝ) ^ 2 * Q_pair := by ring

private theorem bilDiff_pairs_caseC1_le {U₀ scale c X τ_div : ℕ} {B N₀ : ℝ}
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
                  r * r' + (scale : ℤ) ^ 2 = 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                  radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
              else 0
      else 0) ≤
    8 * (scale : ℝ) * (49 * max 1 ((U₀ : ℝ) / B)) ^ 2 * (τ_div : ℝ) ^ 2 * (U₀ : ℝ) := by
  intro Q_pair R_max K_box
  have hK1 := one_le_heightK
  have hR_ge : 4 * (c : ℤ) * (U₀ : ℤ) ≤ R_max := by
    have h1 : (4 * (c : ℤ) * (U₀ : ℤ) : ℝ) ≤ 64 * heightK * (scale : ℝ) * (c : ℝ) * Q_pair := by
      unfold Q_pair; push_cast
      have hU1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU₀
      have hsc1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
      have hU12 : (U₀ : ℝ) ≤ (U₀ : ℝ) ^ 2 := by nlinarith
      have h4_64 : (4 : ℝ) ≤ 64 * heightK * (scale : ℝ) := by nlinarith
      calc 4 * (c : ℝ) * (U₀ : ℝ) ≤ (64 * heightK * (scale : ℝ)) * (c : ℝ) * (U₀ : ℝ) := by gcongr
        _ ≤ (64 * heightK * (scale : ℝ)) * (c : ℝ) * (U₀ : ℝ) ^ 2 := by gcongr
    exact_mod_cast h1.trans (Int.le_ceil _)
  have hM_ne : -((scale : ℤ) ^ 2) ≠ 0 := by
    have : 0 < scale := Nat.lt_of_lt_of_le Nat.zero_lt_one hscale; exact neg_ne_zero.mpr (by positivity)
  have hM_abs : (-((scale : ℤ) ^ 2)).natAbs ≤ X := by
    rw [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast]; omega
  set Iuv := Finset.Icc U₀ (4 * U₀)
  have hIuv_card : Iuv.card ≤ 4 * U₀ := by rw [Nat.card_Icc]; omega
  let cntC1 (r r' k l : ℤ) : ℝ :=
    ∑ p ∈ Pairs,
      if hq : c * p.1 * p.2 ≠ 0 then
        haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
        (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
          (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
            r * r' + (scale : ℤ) ^ 2 = 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0)).card : ℝ)
      else 0
  have hswap :
      (∑ p ∈ Pairs,
        if hq : c * p.1 * p.2 ≠ 0 then
          haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
          ∑ w : (ZMod (c * p.1 * p.2))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 = 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                  gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                else 0
        else 0) =
      ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
        ∑ k ∈ K_box, ∑ l ∈ K_box,
          cntC1 r r' k l * (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
            radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r') := by
    have hinner (p : ℕ × ℕ) :
        (if hq : c * p.1 * p.2 ≠ 0 then
          haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
          ∑ w : (ZMod (c * p.1 * p.2))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 = 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                  gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                else 0
        else 0) =
        ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            (if hq : c * p.1 * p.2 ≠ 0 then
              haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
              (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
                (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                  r * r' + (scale : ℤ) ^ 2 = 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0)).card : ℝ)
            else 0) * (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
              radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r') := by
      split_ifs with hq
      · let : NeZero (c * p.1 * p.2) := ⟨hq⟩
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      · simp
    simp_rw [hinner]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul]
  rw [hswap]
  have hcnt (r : ℤ) (hr : r ∈ Finset.Icc (-R_max) R_max)
      (r' : ℤ) (hr' : r' ∈ Finset.Icc (-R_max) R_max)
      (k : ℤ) (hk : k ∈ K_box) (l : ℤ) (hl : l ∈ K_box) :
      cntC1 r r' k l ≤ if r * r' = -((scale : ℤ) ^ 2) then 4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) else 0 := by
    set Mu : ℤ := (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2
    by_cases hcond : r * r' = -((scale : ℤ) ^ 2) ∧ Mu ≠ 0
    · rw [ite_eq_left hcond.1]
      set Uset := Iuv.filter (fun u : ℕ => (u : ℤ) ∣ Mu)
      have hU_card : Uset.card ≤ τ_div :=
        card_int_divisors_le hcond.2 ((natAbs_MuU_le hR_ge hr hr' hk hl).trans hX2) hτ Iuv
      let Good := Pairs.filter (fun p => p.1 ∈ Uset ∧ p.2 ∈ Iuv)
      have hGood_card : Good.card ≤ 4 * U₀ * τ_div := by
        have hsub : Good ⊆ Uset ×ˢ Iuv := fun p hp => Finset.mem_product.mpr (Finset.mem_filter.mp hp).2
        calc Good.card ≤ (Uset ×ˢ Iuv).card := Finset.card_le_card hsub
          _ = Uset.card * Iuv.card := Finset.card_product _ _
          _ ≤ τ_div * (4 * U₀) := Nat.mul_le_mul hU_card hIuv_card
          _ = 4 * U₀ * τ_div := by ring
      have hterm (p : ℕ × ℕ) (hp : p ∈ Pairs) :
          (if hq : c * p.1 * p.2 ≠ 0 then
            haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
            (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
              (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l ∧ r * r' + (scale : ℤ) ^ 2 = 0 ∧ Mu ≠ 0)).card : ℝ)
          else 0) ≤ if p ∈ Good then (scale : ℝ) else 0 := by
        have hpr := hPairs p hp
        have hu_mem : p.1 ∈ Iuv := Finset.mem_Icc.mpr ⟨hpr.1, hpr.2.1⟩
        have hv_mem : p.2 ∈ Iuv := Finset.mem_Icc.mpr ⟨hpr.2.2.1, hpr.2.2.2.1⟩
        split_ifs with hq hG
        · let : NeZero (c * p.1 * p.2) := ⟨hq⟩
          have hsub :
              (Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
                (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l ∧ r * r' + (scale : ℤ) ^ 2 = 0 ∧ Mu ≠ 0) ⊆
              (Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
                (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l) :=
            fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1⟩
          exact_mod_cast (Finset.card_le_card hsub).trans
            (card_units_bilValidU_le hc hpr.2.2.2.2 hscale (hεp p hp) r r' k l)
        · let : NeZero (c * p.1 * p.2) := ⟨hq⟩
          have hemp :
              (Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
                (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l ∧ r * r' + (scale : ℤ) ^ 2 = 0 ∧ Mu ≠ 0) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
            have hv := (Finset.mem_filter.mp hw).2.1
            have hd_u : (p.1 : ℤ) ∣ Mu :=
              dvd_trans ⟨(c : ℤ), by push_cast; ring⟩ (bilValid_dvd_ss' (hεp p hp) hv)
            exact hG (Finset.mem_filter.mpr ⟨hp, Finset.mem_filter.mpr ⟨hu_mem, hd_u⟩, hv_mem⟩)
          rw [hemp, Finset.card_empty, Nat.cast_zero]
        · exact Nat.cast_nonneg _
        · exact le_rfl
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_filter, show Pairs.filter (fun p => p ∈ Good) = Good by
        ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]; intro h; exact (Finset.mem_filter.mp h).1,
        Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ (4 * (U₀ : ℝ) * (τ_div : ℝ)) * (scale : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hGood_card) (Nat.cast_nonneg _)
        _ = 4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) := by ring
    · have hzero : cntC1 r r' k l = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        split_ifs with hq
        · let : NeZero (c * p.1 * p.2) := ⟨hq⟩
          have hemp :
              (Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
                (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l ∧ r * r' + (scale : ℤ) ^ 2 = 0 ∧ Mu ≠ 0) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
            have hwf := (Finset.mem_filter.mp hw).2
            exact hcond ⟨by linarith [hwf.2.1], hwf.2.2⟩
          rw [hemp, Finset.card_empty, Nat.cast_zero]
        · rfl
      rw [hzero]; split_ifs <;> positivity
  have h1 :
      (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
        ∑ k ∈ K_box, ∑ l ∈ K_box,
          cntC1 r r' k l * (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
            radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r')) ≤
      4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) * (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2) ^ 2 *
        (((Finset.Icc (-R_max) R_max ×ˢ Finset.Icc (-R_max) R_max).filter (fun rr => rr.1 * rr.2 = -((scale : ℤ) ^ 2))).card : ℝ) := by
    have hstep :
        (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            cntC1 r r' k l * (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
              radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r')) ≤
        ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            (if r * r' = -((scale : ℤ) ^ 2) then 4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) else 0) *
              (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2) := by
      refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' =>
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => ?_
      have hrw1 : radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r' ≤ 1 :=
        (mul_le_mul (radWeightQ_le_one _ _ _ _ _) (radWeightQ_le_one _ _ _ _ _)
          (radWeightQ_pos _ _ _ _ _).le zero_le_one).trans_eq (mul_one 1)
      have hcnt_nn : 0 ≤ cntC1 r r' k l := Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have hw_le : gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
          radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r' ≤
          gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 := by
        rw [mul_assoc (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2)]
        exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hrw1
      exact (mul_le_mul_of_nonneg_left hw_le hcnt_nn).trans
        (mul_le_mul_of_nonneg_right (hcnt r hr r' hr' k hk l hl) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    refine hstep.trans_eq ?_
    have hkl : (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2) ^ 2 =
        ∑ k ∈ K_box, ∑ l ∈ K_box, gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
    rw [hkl, ← Finset.sum_product']
    have hrew :
        (∑ rr ∈ Finset.Icc (-R_max) R_max ×ˢ Finset.Icc (-R_max) R_max,
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            (if rr.1 * rr.2 = -((scale : ℤ) ^ 2) then 4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) else 0) *
              (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2)) =
        ∑ rr ∈ Finset.Icc (-R_max) R_max ×ˢ Finset.Icc (-R_max) R_max,
          if rr.1 * rr.2 = -((scale : ℤ) ^ 2) then
            4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) * (∑ k ∈ K_box, ∑ l ∈ K_box, gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2)
          else 0 := by
      refine Finset.sum_congr rfl fun rr _ => ?_
      by_cases hrr : rr.1 * rr.2 = -((scale : ℤ) ^ 2)
      · simp only [ite_eq_left hrr, ← Finset.mul_sum]
      · simp only [ite_eq_right hrr, zero_mul, Finset.sum_const_zero]
    rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  refine h1.trans ?_
  have hg_sq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sum_gapWeightU_sq_le hU₀ hB1) 2
  have hR_card : (((Finset.Icc (-R_max) R_max ×ˢ Finset.Icc (-R_max) R_max).filter
      (fun rr => rr.1 * rr.2 = -((scale : ℤ) ^ 2))).card : ℝ) ≤ 2 * (τ_div : ℝ) := by
    exact_mod_cast card_int_mul_eq_le hM_ne hM_abs hτ (Finset.Icc (-R_max) R_max ×ˢ Finset.Icc (-R_max) R_max)
  calc
    4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) * (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2) ^ 2 * _
        ≤ 4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) * (49 * max 1 ((U₀ : ℝ) / B)) ^ 2 * (2 * (τ_div : ℝ)) := by gcongr
    _ = 8 * (scale : ℝ) * (49 * max 1 ((U₀ : ℝ) / B)) ^ 2 * (τ_div : ℝ) ^ 2 * (U₀ : ℝ) := by ring

private theorem bilDiff_pairs_caseC2_le {U₀ scale c X τ_div : ℕ} {B N₀ : ℝ}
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
                  r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                  radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
              else 0
      else 0) ≤
    8 * (scale : ℝ) * (49 * max 1 ((U₀ : ℝ) / B)) ^ 2 * (τ_div : ℝ) ^ 2 * (U₀ : ℝ) := by
  intro Q_pair R_max K_box
  have hK1 := one_le_heightK
  have hRmax_nn : 0 ≤ R_max := Int.ceil_nonneg (by positivity)
  have hM_ne : -((scale : ℤ) ^ 2) ≠ 0 := by
    have : 0 < scale := Nat.lt_of_lt_of_le Nat.zero_lt_one hscale; exact neg_ne_zero.mpr (by positivity)
  have hM_abs : (-((scale : ℤ) ^ 2)).natAbs ≤ X := by
    rw [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast]; omega
  set Iuv := Finset.Icc U₀ (4 * U₀)
  have hIuv_card : Iuv.card ≤ 4 * U₀ := by rw [Nat.card_Icc]; omega
  let cntC2 (r r' k l : ℤ) : ℝ :=
    ∑ p ∈ Pairs,
      if hq : c * p.1 * p.2 ≠ 0 then
        haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
        (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
          (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
            r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0)).card : ℝ)
      else 0
  have hswap :
      (∑ p ∈ Pairs,
        if hq : c * p.1 * p.2 ≠ 0 then
          haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
          ∑ w : (ZMod (c * p.1 * p.2))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                  gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                else 0
        else 0) =
      ∑ k ∈ K_box, ∑ l ∈ K_box, ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
        cntC2 r r' k l * (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
          radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r') := by
    have hinner (p : ℕ × ℕ) :
        (if hq : c * p.1 * p.2 ≠ 0 then
          haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
          ∑ w : (ZMod (c * p.1 * p.2))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                  gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                else 0
        else 0) =
        ∑ k ∈ K_box, ∑ l ∈ K_box, ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          (if hq : c * p.1 * p.2 ≠ 0 then
            haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
            (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
              (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0)).card : ℝ)
          else 0) * (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
            radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r') := by
      split_ifs with hq
      · let : NeZero (c * p.1 * p.2) := ⟨hq⟩
        have hstep1 :
            (∑ w : (ZMod (c * p.1 * p.2))ˣ,
              ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
                ∑ k ∈ K_box, ∑ l ∈ K_box,
                  if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                      r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                    gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                      radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                  else 0) =
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
                  (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0)).card : ℝ) *
                  (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r') := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hstep1]
        have hkl_pull : ∀ (f : ℤ → ℤ → ℤ → ℤ → ℝ),
            (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max, ∑ k ∈ K_box, ∑ l ∈ K_box, f r r' k l) =
              ∑ k ∈ K_box, ∑ l ∈ K_box, ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max, f r r' k l := by
          intro f
          calc _ = ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ k ∈ K_box, ∑ r' ∈ Finset.Icc (-R_max) R_max, ∑ l ∈ K_box, f r r' k l :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ k ∈ K_box, ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max, ∑ l ∈ K_box, f r r' k l :=
                Finset.sum_comm
            _ = ∑ k ∈ K_box, ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ l ∈ K_box, ∑ r' ∈ Finset.Icc (-R_max) R_max, f r r' k l :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        exact hkl_pull _
      · simp
    simp_rw [hinner]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
    rw [← Finset.sum_mul]
  rw [hswap]
  have hcnt (k l r : ℤ) (hr : r ∈ Finset.Icc (-R_max) R_max) (r' : ℤ) (hr' : r' ∈ Finset.Icc (-R_max) R_max) :
      cntC2 r r' k l ≤ if (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) = -((scale : ℤ) ^ 2) then
        4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) else 0 := by
    set Mv : ℤ := r * r' + (scale : ℤ) ^ 2
    by_cases hcond : (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) = -((scale : ℤ) ^ 2) ∧ Mv ≠ 0
    · rw [ite_eq_left hcond.1]
      set Vset := Iuv.filter (fun v : ℕ => (v : ℤ) ∣ Mv)
      have hV_card : Vset.card ≤ τ_div :=
        card_int_divisors_le hcond.2
          ((natAbs_MvU_le hRmax_nn hr hr').trans (by unfold R_max Q_pair at *; omega)) hτ Iuv
      let Good := Pairs.filter (fun p => p.1 ∈ Iuv ∧ p.2 ∈ Vset)
      have hGood_card : Good.card ≤ 4 * U₀ * τ_div := by
        have hsub : Good ⊆ Iuv ×ˢ Vset := fun p hp => Finset.mem_product.mpr (Finset.mem_filter.mp hp).2
        calc Good.card ≤ (Iuv ×ˢ Vset).card := Finset.card_le_card hsub
          _ = Iuv.card * Vset.card := Finset.card_product _ _
          _ ≤ (4 * U₀) * τ_div := Nat.mul_le_mul hIuv_card hV_card
      have hterm (p : ℕ × ℕ) (hp : p ∈ Pairs) :
          (if hq : c * p.1 * p.2 ≠ 0 then
            haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
            (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
              (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l ∧ Mv ≠ 0 ∧
                (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0)).card : ℝ)
          else 0) ≤ if p ∈ Good then (scale : ℝ) else 0 := by
        have hpr := hPairs p hp
        have hu_mem : p.1 ∈ Iuv := Finset.mem_Icc.mpr ⟨hpr.1, hpr.2.1⟩
        have hv_mem : p.2 ∈ Iuv := Finset.mem_Icc.mpr ⟨hpr.2.2.1, hpr.2.2.2.1⟩
        split_ifs with hq hG
        · let : NeZero (c * p.1 * p.2) := ⟨hq⟩
          have hsub :
              (Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
                (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l ∧ Mv ≠ 0 ∧
                  (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0) ⊆
              (Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
                (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l) :=
            fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1⟩
          exact_mod_cast (Finset.card_le_card hsub).trans
            (card_units_bilValidU_le hc hpr.2.2.2.2 hscale (hεp p hp) r r' k l)
        · let : NeZero (c * p.1 * p.2) := ⟨hq⟩
          have hemp :
              (Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
                (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l ∧ Mv ≠ 0 ∧
                  (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
            have hv := (Finset.mem_filter.mp hw).2.1
            have hd_v : (p.2 : ℤ) ∣ Mv :=
              dvd_trans ⟨(c : ℤ), by push_cast; ring⟩ (bilValid_dvd_rr' (hεp p hp) hv)
            exact hG (Finset.mem_filter.mpr ⟨hp, hu_mem, Finset.mem_filter.mpr ⟨hv_mem, hd_v⟩⟩)
          rw [hemp, Finset.card_empty, Nat.cast_zero]
        · exact Nat.cast_nonneg _
        · exact le_rfl
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_filter, show Pairs.filter (fun p => p ∈ Good) = Good by
        ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]; intro h; exact (Finset.mem_filter.mp h).1,
        Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ (4 * (U₀ : ℝ) * (τ_div : ℝ)) * (scale : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hGood_card) (Nat.cast_nonneg _)
        _ = 4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) := by ring
    · have hzero : cntC2 r r' k l = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        split_ifs with hq
        · let : NeZero (c * p.1 * p.2) := ⟨hq⟩
          have hemp :
              (Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
                (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l ∧ Mv ≠ 0 ∧
                  (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
            have hwf := (Finset.mem_filter.mp hw).2
            exact hcond ⟨by linarith [hwf.2.2], hwf.2.1⟩
          rw [hemp, Finset.card_empty, Nat.cast_zero]
        · rfl
      rw [hzero]; split_ifs <;> positivity
  have hS_card (k l : ℤ) :
      ((Finset.Icc (-R_max) R_max ×ˢ Finset.Icc (-R_max) R_max).filter
        (fun rr => (rr.1 + (c : ℤ) * k) * (rr.2 + (c : ℤ) * l) = -((scale : ℤ) ^ 2))).card ≤ 2 * τ_div := by
    let φ (rr : ℤ × ℤ) : ℤ × ℤ := (rr.1 + (c : ℤ) * k, rr.2 + (c : ℤ) * l)
    have hinj : Function.Injective φ := fun a b hab => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hab; dsimp only [φ] at h1 h2
      exact Prod.ext (by linarith) (by linarith)
    set Brr := Finset.Icc (-R_max) R_max ×ˢ Finset.Icc (-R_max) R_max
    set F := Brr.filter (fun rr => (rr.1 + (c : ℤ) * k) * (rr.2 + (c : ℤ) * l) = -((scale : ℤ) ^ 2))
    have hsub : F.image φ ⊆ (Brr.image φ).filter (fun ss => ss.1 * ss.2 = -((scale : ℤ) ^ 2)) := by
      intro ss hss; obtain ⟨rr, hrr, rfl⟩ := Finset.mem_image.mp hss
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨rr, (Finset.mem_filter.mp hrr).1, rfl⟩, (Finset.mem_filter.mp hrr).2⟩
    calc
      F.card = (F.image φ).card := (Finset.card_image_of_injOn (fun _ _ _ _ h => hinj h)).symm
      _ ≤ ((Brr.image φ).filter (fun ss => ss.1 * ss.2 = -((scale : ℤ) ^ 2))).card := Finset.card_le_card hsub
      _ ≤ 2 * τ_div := card_int_mul_eq_le hM_ne hM_abs hτ (Brr.image φ)
  have hper_kl (k l : ℤ) :
      (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
        cntC2 r r' k l * (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
          radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r')) ≤
      8 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) ^ 2 * (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2) := by
    have hstep :
        (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          cntC2 r r' k l * (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
            radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r')) ≤
        ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          (if (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) = -((scale : ℤ) ^ 2) then
            4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) else 0) *
            (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2) := by
      refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' => ?_
      have hrw1 : radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r' ≤ 1 :=
        (mul_le_mul (radWeightQ_le_one _ _ _ _ _) (radWeightQ_le_one _ _ _ _ _)
          (radWeightQ_pos _ _ _ _ _).le zero_le_one).trans_eq (mul_one 1)
      have hcnt_nn : 0 ≤ cntC2 r r' k l := Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have hw_le : gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
          radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r' ≤
          gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 := by
        rw [mul_assoc (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2)]
        exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hrw1
      exact (mul_le_mul_of_nonneg_left hw_le hcnt_nn).trans
        (mul_le_mul_of_nonneg_right (hcnt k l r hr r' hr') (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    refine hstep.trans ?_
    rw [← Finset.sum_product', ← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcardR : (((Finset.Icc (-R_max) R_max ×ˢ Finset.Icc (-R_max) R_max).filter
        (fun rr => (rr.1 + (c : ℤ) * k) * (rr.2 + (c : ℤ) * l) = -((scale : ℤ) ^ 2))).card : ℝ) ≤ 2 * (τ_div : ℝ) := by
      exact_mod_cast hS_card k l
    calc
      _ ≤ ((2 * (τ_div : ℝ)) * (4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ))) *
            (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2) := by gcongr
      _ = 8 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) ^ 2 * (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2) := by ring
  refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hper_kl k l).trans ?_
  have hkl :
      (∑ k ∈ K_box, ∑ l ∈ K_box,
        8 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) ^ 2 * (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2)) =
      8 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) ^ 2 * (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2) ^ 2 := by
    rw [sq (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hkl]
  have hg_sq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sum_gapWeightU_sq_le hU₀ hB1) 2
  calc
    8 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) ^ 2 * (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2) ^ 2
        ≤ 8 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) ^ 2 * (49 * max 1 ((U₀ : ℝ) / B)) ^ 2 := by gcongr
    _ = 8 * (scale : ℝ) * (49 * max 1 ((U₀ : ℝ) / B)) ^ 2 * (τ_div : ℝ) ^ 2 * (U₀ : ℝ) := by ring

/-! ### 5. Level-`g_tot * u * v` off-diagonal assembly & main theorem `bilDiff_sieve_pairs_level` -/

private theorem B2N02_U_le_T1 {U₀ scale : ℕ} {B N₀ : ℝ}
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale) (hB1 : 1 ≤ B)
    (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ)) :
    B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 2) ≤
      4096 * ((max 1 (B / (U₀ : ℝ))) ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))) := by
  have hBpos : 0 < B := by linarith
  have hNpos : 0 < N₀ := by linarith
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  set M_B : ℝ := max 1 (B / (U₀ : ℝ))
  have hMB_nn : 0 ≤ M_B := le_trans zero_le_one (le_max_left _ _)
  have hB_le : B ≤ 4 * M_B * (U₀ : ℝ) := by
    have h1 : B = (B / (U₀ : ℝ)) * (U₀ : ℝ) := (div_mul_cancel₀ B hUpos.ne').symm
    have h2 : B / (U₀ : ℝ) ≤ M_B := le_max_right _ _
    nlinarith
  have hB2U2 : B ^ 2 ≤ 16 * M_B ^ 2 * (U₀ : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ hBpos.le hB_le 2
    linarith [show (4 * M_B * (U₀ : ℝ)) ^ 2 = 16 * M_B ^ 2 * (U₀ : ℝ) ^ 2 by ring]
  rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity), le_min_iff]
  constructor
  · have hN2_sq : N₀ ^ 2 ≤ 256 * (scale : ℝ) ^ 2 * B ^ 2 * (U₀ : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ hNpos.le hN2 2
      linarith [show (16 * (scale : ℝ) * B * (U₀ : ℝ)) ^ 2 = 256 * (scale : ℝ) ^ 2 * B ^ 2 * (U₀ : ℝ) ^ 2 by ring]
    rw [div_le_iff₀ (by positivity)]
    calc
      B ^ 2 * N₀ ^ 2 ≤ B ^ 2 * (256 * (scale : ℝ) ^ 2 * B ^ 2 * (U₀ : ℝ) ^ 2) := by gcongr
      _ = 256 * (scale : ℝ) ^ 2 * B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 := by ring
      _ ≤ 256 * (scale : ℝ) ^ 2 * (16 * M_B ^ 2 * (U₀ : ℝ) ^ 2) * (U₀ : ℝ) ^ 2 * B ^ 2 := by gcongr
      _ = 4096 * (M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * 1) * ((scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 2) := by ring
  · rw [div_le_iff₀ (by positivity)]
    have hrhs : 4096 * (M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))) *
        ((scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 2) = 4096 * M_B ^ 2 * (scale : ℝ) * B * N₀ * (U₀ : ℝ) ^ 3 := by
      field_simp [hBpos.ne', hUpos.ne', hscpos.ne']
    rw [hrhs]
    calc
      B ^ 2 * N₀ ^ 2 = B ^ 2 * N₀ * N₀ := by ring
      _ ≤ B ^ 2 * N₀ * (16 * (scale : ℝ) * B * (U₀ : ℝ)) := by gcongr
      _ = 16 * (scale : ℝ) * B * N₀ * B ^ 2 * (U₀ : ℝ) := by ring
      _ ≤ 16 * (scale : ℝ) * B * N₀ * (16 * M_B ^ 2 * (U₀ : ℝ) ^ 2) * (U₀ : ℝ) := by gcongr
      _ = 256 * M_B ^ 2 * (scale : ℝ) * B * N₀ * (U₀ : ℝ) ^ 3 := by ring
      _ ≤ 4096 * M_B ^ 2 * (scale : ℝ) * B * N₀ * (U₀ : ℝ) ^ 3 := by gcongr; norm_num

private theorem B2D2N02_U_le_T1 {U₀ scale : ℕ} {B N₀ : ℝ}
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale) (hB1 : 1 ≤ B)
    (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ)) :
    B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 3) ≤
      4096 * ((max 1 (B / (U₀ : ℝ))) ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))) := by
  have hBpos : 0 < B := by linarith
  have hNpos : 0 < N₀ := by linarith
  have hU1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU₀
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := lt_of_lt_of_le zero_lt_one hU1
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  set M_B : ℝ := max 1 (B / (U₀ : ℝ))
  have hMB1 : 1 ≤ M_B := le_max_left _ _
  have hMB_nn : 0 ≤ M_B := by linarith
  have hBD : B * max 1 ((U₀ : ℝ) / B) ≤ 4 * M_B * (U₀ : ℝ) := by
    rw [mul_max_of_nonneg _ _ hBpos.le, mul_one, mul_div_cancel₀ _ hBpos.ne']
    have h1 : B ≤ M_B * (U₀ : ℝ) := by
      have := (div_mul_cancel₀ B hUpos.ne').symm
      have hm : B / (U₀ : ℝ) ≤ M_B := le_max_right _ _
      nlinarith
    exact max_le (by nlinarith) (by nlinarith)
  have hBD2 : B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 ≤ 16 * M_B ^ 2 * (U₀ : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hBD 2
    linarith [show (B * max 1 ((U₀ : ℝ) / B)) ^ 2 = B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 by ring,
      show (4 * M_B * (U₀ : ℝ)) ^ 2 = 16 * M_B ^ 2 * (U₀ : ℝ) ^ 2 by ring]
  have h1 : B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 3) ≤
      16 * M_B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * (U₀ : ℝ)) := by
    calc
      B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 3)
          ≤ (16 * M_B ^ 2 * (U₀ : ℝ) ^ 2) * N₀ ^ 2 / ((scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 3) := by gcongr
      _ = 16 * M_B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * (U₀ : ℝ)) := by field_simp [hUpos.ne', hscpos.ne']
  refine h1.trans ?_
  rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity), le_min_iff]
  constructor
  · have hN2_sq : N₀ ^ 2 ≤ 256 * (scale : ℝ) ^ 2 * B ^ 2 * (U₀ : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ hNpos.le hN2 2
      linarith [show (16 * (scale : ℝ) * B * (U₀ : ℝ)) ^ 2 = 256 * (scale : ℝ) ^ 2 * B ^ 2 * (U₀ : ℝ) ^ 2 by ring]
    calc
      16 * M_B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * (U₀ : ℝ))
          ≤ 16 * M_B ^ 2 * (256 * (scale : ℝ) ^ 2 * B ^ 2 * (U₀ : ℝ) ^ 2) / ((scale : ℝ) ^ 2 * (U₀ : ℝ)) := by gcongr
      _ = 4096 * M_B ^ 2 * (U₀ : ℝ) * B ^ 2 := by field_simp [hUpos.ne', hscpos.ne']; ring
      _ ≤ 4096 * M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 := by
        have : (U₀ : ℝ) ≤ (U₀ : ℝ) ^ 2 := by nlinarith
        gcongr
      _ = 4096 * (M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * 1) := by ring
  · have hrhs : 4096 * (M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))) =
        4096 * M_B ^ 2 * (U₀ : ℝ) * B * N₀ / (scale : ℝ) := by
      field_simp [hBpos.ne', hUpos.ne', hscpos.ne']
    rw [hrhs]
    calc
      16 * M_B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * (U₀ : ℝ))
          = 16 * M_B ^ 2 * N₀ * N₀ / ((scale : ℝ) ^ 2 * (U₀ : ℝ)) := by ring
      _ ≤ 16 * M_B ^ 2 * (16 * (scale : ℝ) * B * (U₀ : ℝ)) * N₀ / ((scale : ℝ) ^ 2 * (U₀ : ℝ)) := by gcongr
      _ = 256 * M_B ^ 2 * 1 * B * N₀ / (scale : ℝ) := by field_simp [hUpos.ne', hscpos.ne']; ring
      _ ≤ 4096 * M_B ^ 2 * (U₀ : ℝ) * B * N₀ / (scale : ℝ) := by gcongr; norm_num

private theorem costAt_congr_mod_U {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ = q₂)
    (s : ℍ → ℂ) (a b : ℝ) : R15.costAt s s a b q₁ = R15.costAt s s a b q₂ := by
  subst h; rfl

def bilOffConstU : ℝ := 36 * heightK ^ 5 * bilPacketConst ^ 2 * 1300000000

theorem bilOffConstU_pos : 0 < bilOffConstU := by
  have := one_le_heightK
  have := bilPacketConst_pos
  unfold bilOffConstU; positivity

set_option maxHeartbeats 1200000 in
/-- Pair-averaged off-diagonal bound at level `g_tot * u * v` (`Q_lev = g_tot * U₀²`)
and arbitrary `scale ≥ 1`, saving `1 / g_tot` on the off-diagonal term `T₂`. -/
theorem bilDiff_off_pairs_le {χ W₁ W₂ : ℝ → ℂ} {B N₀ Kχ Kw α β U d : ℝ}
    {U₀ scale g_tot X τ_div : ℕ}
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale) (hg : 1 ≤ g_tot)
    (hB1 : 1 ≤ B)
    (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ))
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
    (hX2 : 4 * (⌈64 * heightK * (scale : ℝ) *
      (⌊1 / (lowHeight d N₀ * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2))⌋₊ : ℝ) *
      ((g_tot : ℝ) * (U₀ : ℝ) ^ 2)⌉).toNat ^ 2 + scale ^ 2 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div) :
    let Q_lev : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
    let a : ℝ := lowHeight d N₀
    let b : ℝ := 2 * highHeight d N₀
    let L_log : ℝ := 1 + Real.log (max 1 (1 / (a * Q_lev)))
    let D_g : ℝ := max 1 ((U₀ : ℝ) / B)
    let T₁ : ℝ := (max 1 (B / (U₀ : ℝ))) ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))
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
    bilOffConstU * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B N₀ α β scale U₀ ^ 2 *
      (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (T₁ + T₂) := by
  intro Q_lev a b L_log D_g T₁ T₂
  have hK1 := one_le_heightK
  have hNpos : 0 < N₀ := by linarith
  have hBpos : 0 < B := by linarith
  have hU1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU₀
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := lt_of_lt_of_le zero_lt_one hU1
  have hsc1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
  have hscpos : (0 : ℝ) < (scale : ℝ) := lt_of_lt_of_le zero_lt_one hsc1
  have hsc2 : (scale : ℝ) ≤ (scale : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hscpos.le hsc1
  have hsc23 : (scale : ℝ) ^ 2 ≤ (scale : ℝ) ^ 3 := by
    rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hsc1
  have hsc13 : (scale : ℝ) ≤ (scale : ℝ) ^ 3 := hsc2.trans hsc23
  have hg1 : (1 : ℝ) ≤ (g_tot : ℝ) := by exact_mod_cast hg
  have hgpos : (0 : ℝ) < (g_tot : ℝ) := lt_of_lt_of_le zero_lt_one hg1
  set Q_pair : ℝ := (U₀ : ℝ) ^ 2
  have hQpair_pos : 0 < Q_pair := by unfold Q_pair; positivity
  have hQlev_eq : Q_lev = (g_tot : ℝ) * Q_pair := rfl
  have hQpos : 0 < Q_lev := by rw [hQlev_eq]; positivity
  have ha : 0 < a := (R15.broad_heights hd hNpos).1
  have hLlog_ge1 : 1 ≤ L_log := by
    unfold L_log; linarith [Real.log_nonneg (le_max_left (1 : ℝ) (1 / (a * Q_lev)))]
  have hτ_ge1 : 1 ≤ τ_div := by
    have hsc2_pos : 1 ≤ scale ^ 2 := one_le_pow₀ hscale
    have h1 : 1 ≤ X := by omega
    simpa using hτ 1 zero_lt_one h1
  have hτ1 : (1 : ℝ) ≤ (τ_div : ℝ) := by exact_mod_cast hτ_ge1
  set C_max : ℕ := ⌊1 / (a * Q_lev)⌋₊
  set P₀ : ℝ := bilPacketConst * Kχ * Kw ^ 2 * phaseFactorU B N₀ α β scale U₀
  have hP0_nn : 0 ≤ P₀ := by
    have := bilPacketConst_pos
    have := one_le_phaseFactorU (B := B) (N₀ := N₀) (α := α) (β := β) (scale := scale) (U₀ := U₀) hBpos.le hNpos.le
    unfold P₀; positivity
  set Z : ℝ := P₀ * (B * N₀ / ((scale : ℝ) * (U₀ : ℝ)))
  have hZ_sq : Z ^ 2 = P₀ ^ 2 * (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) := by
    unfold Z Q_pair; field_simp [hUpos.ne', hscpos.ne']
  set K_box : Finset ℤ := Finset.Icc (-(4 * (U₀ : ℤ))) (4 * (U₀ : ℤ))
  let R_max (ce : ℕ) : ℤ := ⌈64 * heightK * (scale : ℝ) * (ce : ℝ) * Q_pair⌉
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
  -- Step 1: reduce `∑ p ∈ Pairs, R15.off (g_tot * p.1 * p.2)` to `∑ c ∈ Icc 1 C_max, ... innerSum (c * g_tot) p`.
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
        rw [costAt_congr_mod_U hq_eq.symm]
        have hcost := bilDiff_costAt_U_le (α := α) (β := β) (U₀ := U₀) (scale := scale)
          (c := φ q * g_tot) (u := p.1) (v := p.2)
          (ε := εp p) hU₀ hscale hce1 hpr.1 hpr.2.1 hpr.2.2.1 hpr.2.2.2.1 hB1 hN1 hN2 hKχ hKw hU hd (hεp p hp)
          hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv
        refine hcost.trans_eq ?_
        unfold innerSum; rw [dite_eq_left hq0']
      refine (Finset.sum_le_sum hterm_q).trans ?_
      rw [← Finset.sum_image (f := fun c : ℕ =>
        36 * heightK ^ 3 * Z ^ 2 * (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * innerSum (c * g_tot) p) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
        (fun _ _ _ => mul_nonneg (by positivity) (hinner_nn _ p))
    refine (Finset.sum_le_sum hper_p).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  refine hstep1.trans ?_
  -- Step 2: per-`c` bound using Cases A, B, C1, C2 at `ce = c * g_tot`.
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
    set ce : ℕ := c * g_tot
    have hce1 : 1 ≤ ce := one_le_mul_of_one_le_of_one_le hc1 hg
    have hR_le : R_max ce ≤ ⌈64 * heightK * (scale : ℝ) * (C_max : ℝ) * Q_lev⌉ := by
      unfold R_max Q_lev; refine Int.ceil_mono ?_
      have hce_eq : (ce : ℝ) * Q_pair = (c : ℝ) * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2) := by
        unfold ce Q_pair; push_cast; ring
      rw [mul_assoc (64 * heightK * (scale : ℝ)), hce_eq, ← mul_assoc (64 * heightK * (scale : ℝ))]
      have hcR : (c : ℝ) ≤ (C_max : ℝ) := by exact_mod_cast hc2
      gcongr
    have hX2_ce : 4 * (R_max ce).toNat ^ 2 + scale ^ 2 ≤ X := by
      have hto : (R_max ce).toNat ≤ (⌈64 * heightK * (scale : ℝ) * (C_max : ℝ) * Q_lev⌉).toNat := by omega
      exact (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hto 2)) (scale ^ 2)).trans hX2
    have hsplit :
        (∑ p ∈ Pairs, innerSum ce p) =
          (∑ p ∈ Pairs,
            if hq : ce * p.1 * p.2 ≠ 0 then
              haveI : NeZero (ce * p.1 * p.2) := ⟨hq⟩
              ∑ w : (ZMod (ce * p.1 * p.2))ˣ,
                ∑ r ∈ Finset.Icc (-(R_max ce)) (R_max ce), ∑ r' ∈ Finset.Icc (-(R_max ce)) (R_max ce),
                  ∑ k ∈ K_box, ∑ l ∈ K_box,
                    if bilValid scale ce p.1 p.2 (εp p) w r r' k l ∧
                        r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧ (r + (ce : ℤ) * k) * (r' + (ce : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                      gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                        radWeightQ N₀ scale ce Q_pair r * radWeightQ N₀ scale ce Q_pair r'
                    else 0
            else 0) +
          (∑ p ∈ Pairs,
            if hq : ce * p.1 * p.2 ≠ 0 then
              haveI : NeZero (ce * p.1 * p.2) := ⟨hq⟩
              ∑ w : (ZMod (ce * p.1 * p.2))ˣ,
                ∑ r ∈ Finset.Icc (-(R_max ce)) (R_max ce), ∑ r' ∈ Finset.Icc (-(R_max ce)) (R_max ce),
                  ∑ k ∈ K_box, ∑ l ∈ K_box,
                    if bilValid scale ce p.1 p.2 (εp p) w r r' k l ∧
                        r * r' + (scale : ℤ) ^ 2 = 0 ∧ (r + (ce : ℤ) * k) * (r' + (ce : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                      gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                        radWeightQ N₀ scale ce Q_pair r * radWeightQ N₀ scale ce Q_pair r'
                    else 0
            else 0) +
          (∑ p ∈ Pairs,
            if hq : ce * p.1 * p.2 ≠ 0 then
              haveI : NeZero (ce * p.1 * p.2) := ⟨hq⟩
              ∑ w : (ZMod (ce * p.1 * p.2))ˣ,
                ∑ r ∈ Finset.Icc (-(R_max ce)) (R_max ce), ∑ r' ∈ Finset.Icc (-(R_max ce)) (R_max ce),
                  ∑ k ∈ K_box, ∑ l ∈ K_box,
                    if bilValid scale ce p.1 p.2 (εp p) w r r' k l ∧
                        r * r' + (scale : ℤ) ^ 2 = 0 ∧ (r + (ce : ℤ) * k) * (r' + (ce : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                      gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                        radWeightQ N₀ scale ce Q_pair r * radWeightQ N₀ scale ce Q_pair r'
                    else 0
            else 0) +
          (∑ p ∈ Pairs,
            if hq : ce * p.1 * p.2 ≠ 0 then
              haveI : NeZero (ce * p.1 * p.2) := ⟨hq⟩
              ∑ w : (ZMod (ce * p.1 * p.2))ˣ,
                ∑ r ∈ Finset.Icc (-(R_max ce)) (R_max ce), ∑ r' ∈ Finset.Icc (-(R_max ce)) (R_max ce),
                  ∑ k ∈ K_box, ∑ l ∈ K_box,
                    if bilValid scale ce p.1 p.2 (εp p) w r r' k l ∧
                        r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧ (r + (ce : ℤ) * k) * (r' + (ce : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                      gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                        radWeightQ N₀ scale ce Q_pair r * radWeightQ N₀ scale ce Q_pair r'
                    else 0
            else 0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold innerSum; split_ifs with hq
      · let : NeZero (ce * p.1 * p.2) := ⟨hq⟩
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        by_cases hv : bilValid scale ce p.1 p.2 (εp p) w r r' k l <;>
          by_cases h1 : r * r' + (scale : ℤ) ^ 2 = 0 <;>
          by_cases h2 : (r + (ce : ℤ) * k) * (r' + (ce : ℤ) * l) + (scale : ℤ) ^ 2 = 0 <;>
          simp [hv, h1, h2]
      · ring
    rw [hsplit]
    have hA := bilDiff_pairs_caseA_le (B := B) (N₀ := N₀) hU₀ hscale hce1 hB1 hN1 Pairs hPairs εp hεp hX2_ce hτ
    have hB := bilDiff_pairs_caseB_le (B := B) (N₀ := N₀) hU₀ hscale hce1 Pairs hPairs εp hεp (by omega) hτ
    have hC1 := bilDiff_pairs_caseC1_le (B := B) (N₀ := N₀) hU₀ hscale hce1 hB1 Pairs hPairs εp hεp hX2_ce hτ
    have hC2 := bilDiff_pairs_caseC2_le (B := B) (N₀ := N₀) hU₀ hscale hce1 hB1 Pairs hPairs εp hεp hX2_ce hτ
    linarith only [hA, hB, hC1, hC2]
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
    have h1 := Finset.sum_le_sum fun c hc =>
      mul_le_mul_of_nonneg_left (hper_c c hc) (by positivity : 0 ≤ 36 * heightK ^ 3 * Z ^ 2 * (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹)
    refine h1.trans_eq ?_
    simp_rw [mul_assoc (36 * heightK ^ 3 * Z ^ 2), ← Finset.mul_sum]
    congr 1
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · congr 1 <;> [rw [Finset.mul_sum]; rw [Finset.mul_sum]] <;>
        (refine Finset.sum_congr rfl fun c _ => by ring)
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
  refine hstep2.trans ?_
  -- Step 3: Evaluate all `c`-sums over `Icc 1 C_max`, using `((c * g_tot) * Q_pair)⁻¹ = c⁻¹ * Q_lev⁻¹`.
  have hceQ (c : ℕ) : (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ = (c : ℝ)⁻¹ * Q_lev⁻¹ := by
    rw [Nat.cast_mul, hQlev_eq]; ring
  have hharm : (∑ c ∈ Finset.Icc 1 C_max, ((c : ℝ))⁻¹) ≤ L_log := by
    refine (harmonic_sum_le C_max).trans ?_
    unfold L_log
    have hCf : (C_max : ℝ) ≤ 1 / (a * Q_lev) := Nat.floor_le (by positivity)
    gcongr
  have hinv_sum : (∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹) ≤ L_log / Q_lev := by
    simp_rw [hceQ, ← Finset.sum_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hharm (inv_nonneg.mpr hQpos.le)
  have hinv_sq_sum : (∑ c ∈ Finset.Icc 1 C_max, ((c : ℝ) ^ 2)⁻¹) ≤ 2 := by
    rcases Nat.eq_zero_or_pos C_max with h0 | hpos
    · rw [h0]; simp
    · have hsplit : Finset.Icc 1 C_max = insert 1 (Finset.Icc 2 C_max) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have htail := sum_inv_sq_Icc_le 1 C_max
      norm_num at htail ⊢
      linarith
  have hCmax_le : (C_max : ℝ) ≤ 1 / (a * Q_lev) := Nat.floor_le (by positivity)
  have hHA_sum :
      (∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * H_A (c * g_tot)) ≤
        (100 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log) / Q_lev +
        (9728 * heightK * (scale : ℝ) ^ 3 * (τ_div : ℝ) * L_log * Q_pair) / (N₀ * Q_lev) +
        (524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair) / (N₀ ^ 2 * a * Q_lev) := by
    have hsplit_HA :
        (∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * H_A (c * g_tot)) =
          (∑ c ∈ Finset.Icc 1 C_max, if c * g_tot ∣ scale ^ 2 then
            (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ *
              (2 * (4 * heightK * (scale : ℝ) + 1 + 8 * (32 * (scale : ℝ) * ((c * g_tot : ℕ) : ℝ) * Q_pair / N₀))) else 0) +
          (∑ c ∈ Finset.Icc 1 C_max, if c * g_tot ≤ 2 * scale ^ 2 then
            (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * (2 * (τ_div : ℝ)) else 0) +
          (∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ *
            (36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / ((c * g_tot : ℕ) : ℝ))) +
          (∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ *
            (288 * heightK * (scale : ℝ) * (τ_div : ℝ) * ((32 * (scale : ℝ) * ((c * g_tot : ℕ) : ℝ) * Q_pair / N₀) / ((c * g_tot : ℕ) : ℝ)))) +
          (∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ *
            (512 * (τ_div : ℝ) * ((32 * (scale : ℝ) * ((c * g_tot : ℕ) : ℝ) * Q_pair / N₀) ^ 2 / ((c * g_tot : ℕ) : ℝ)))) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold H_A; dsimp only; split_ifs <;> ring
    rw [hsplit_HA]
    -- Term A1: `c * g_tot ∣ scale²` implies `c ∣ scale²` (≤ `τ_div` terms) and `g_tot ≤ scale²`.
    have hA1 :
        (∑ c ∈ Finset.Icc 1 C_max, if c * g_tot ∣ scale ^ 2 then
          (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ *
            (2 * (4 * heightK * (scale : ℝ) + 1 + 8 * (32 * (scale : ℝ) * ((c * g_tot : ℕ) : ℝ) * Q_pair / N₀))) else 0) ≤
        10 * heightK * (scale : ℝ) * (τ_div : ℝ) / Q_lev +
          512 * (scale : ℝ) ^ 3 * (τ_div : ℝ) * Q_pair / (N₀ * Q_lev) := by
      have hterm (c : ℕ) (hc : c ∈ Finset.Icc 1 C_max) :
          (if c * g_tot ∣ scale ^ 2 then
            (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ *
              (2 * (4 * heightK * (scale : ℝ) + 1 + 8 * (32 * (scale : ℝ) * ((c * g_tot : ℕ) : ℝ) * Q_pair / N₀))) else 0) ≤
          if c ∣ scale ^ 2 then
            10 * heightK * (scale : ℝ) / Q_lev + 512 * (scale : ℝ) ^ 3 * Q_pair / (N₀ * Q_lev) else 0 := by
        have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hc).1
        have hcpos : (0 : ℝ) < (c : ℝ) := lt_of_lt_of_le zero_lt_one hc1
        split_ifs with h1 h2
        · have hg_dvd : g_tot ∣ scale ^ 2 := dvd_trans (dvd_mul_left g_tot c) h1
          have hsc2_pos : 0 < scale ^ 2 := pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hscale) 2
          have hg_le : (g_tot : ℝ) ≤ (scale : ℝ) ^ 2 := by exact_mod_cast Nat.le_of_dvd hsc2_pos hg_dvd
          have h10 : 2 * (4 * heightK * (scale : ℝ) + 1) ≤ 10 * heightK * (scale : ℝ) := by nlinarith
          have hcinv : (c : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
          have hsplit1 :
              (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ *
                (2 * (4 * heightK * (scale : ℝ) + 1 + 8 * (32 * (scale : ℝ) * ((c * g_tot : ℕ) : ℝ) * Q_pair / N₀))) =
              (c : ℝ)⁻¹ * (2 * (4 * heightK * (scale : ℝ) + 1)) / Q_lev +
                512 * (scale : ℝ) * (g_tot : ℝ) * Q_pair / (N₀ * Q_lev) := by
            rw [hQlev_eq, Nat.cast_mul]; field_simp [hcpos.ne', hgpos.ne', hQpair_pos.ne', hNpos.ne']; ring
          rw [hsplit1]
          refine add_le_add ?_ ?_
          · calc (c : ℝ)⁻¹ * (2 * (4 * heightK * (scale : ℝ) + 1)) / Q_lev
                ≤ 1 * (10 * heightK * (scale : ℝ)) / Q_lev := by gcongr
              _ = 10 * heightK * (scale : ℝ) / Q_lev := by ring
          · calc 512 * (scale : ℝ) * (g_tot : ℝ) * Q_pair / (N₀ * Q_lev)
                ≤ 512 * (scale : ℝ) * ((scale : ℝ) ^ 2) * Q_pair / (N₀ * Q_lev) := by gcongr
              _ = 512 * (scale : ℝ) ^ 3 * Q_pair / (N₀ * Q_lev) := by ring
        · exfalso; exact h2 (dvd_trans (dvd_mul_right c g_tot) h1)
        · positivity
        · exact le_rfl
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (((Finset.Icc 1 C_max).filter (fun c => c ∣ scale ^ 2)).card : ℝ) ≤ (τ_div : ℝ) := by
        have hsc2_pos : 0 < scale ^ 2 := pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hscale) 2
        have hsub : (Finset.Icc 1 C_max).filter (fun c => c ∣ scale ^ 2) ⊆ (scale ^ 2).divisors := fun c hc =>
          Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hc).2, hsc2_pos.ne'⟩
        exact_mod_cast (Finset.card_le_card hsub).trans (hτ (scale ^ 2) hsc2_pos (by omega))
      calc
        _ ≤ (τ_div : ℝ) * (10 * heightK * (scale : ℝ) / Q_lev + 512 * (scale : ℝ) ^ 3 * Q_pair / (N₀ * Q_lev)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 10 * heightK * (scale : ℝ) * (τ_div : ℝ) / Q_lev +
              512 * (scale : ℝ) ^ 3 * (τ_div : ℝ) * Q_pair / (N₀ * Q_lev) := by ring
    -- Term A2: bounded directly via `c⁻¹ * (2 * τ_div / Q_lev)` summed via `hharm`.
    have hA2 :
        (∑ c ∈ Finset.Icc 1 C_max, if c * g_tot ≤ 2 * scale ^ 2 then
          (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * (2 * (τ_div : ℝ)) else 0) ≤
        2 * (τ_div : ℝ) * L_log / Q_lev := by
      have hterm (c : ℕ) :
          (if c * g_tot ≤ 2 * scale ^ 2 then (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * (2 * (τ_div : ℝ)) else 0) ≤
          (2 * (τ_div : ℝ) / Q_lev) * (c : ℝ)⁻¹ := by
        split_ifs
        · rw [hceQ, div_eq_mul_inv]; ring_nf; exact le_rfl
        · positivity
      refine (Finset.sum_le_sum fun c _ => hterm c).trans ?_
      rw [← Finset.mul_sum]
      calc _ ≤ (2 * (τ_div : ℝ) / Q_lev) * L_log := mul_le_mul_of_nonneg_left hharm (by positivity)
        _ = 2 * (τ_div : ℝ) * L_log / Q_lev := by ring
    -- Term A3: `∑ (36 K² scale² τ) / (c² g_tot² Q_pair) ≤ 72 K² scale² τ / Q_lev`.
    have hA3 :
        (∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ *
          (36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / ((c * g_tot : ℕ) : ℝ))) ≤
        72 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / Q_lev := by
      have hterm (c : ℕ) :
          (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ *
            (36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / ((c * g_tot : ℕ) : ℝ)) ≤
          (36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / Q_lev) * ((c : ℝ) ^ 2)⁻¹ := by
        have h1 : (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ *
              (36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / ((c * g_tot : ℕ) : ℝ)) =
            (36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / Q_lev) * ((c : ℝ) ^ 2)⁻¹ * (g_tot : ℝ)⁻¹ := by
          rw [Nat.cast_mul, hQlev_eq]; field_simp [hgpos.ne', hQpair_pos.ne']
        rw [h1]
        exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hg1)
      refine (Finset.sum_le_sum fun c _ => hterm c).trans ?_
      rw [← Finset.mul_sum]
      calc _ ≤ (36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / Q_lev) * 2 :=
            mul_le_mul_of_nonneg_left hinv_sq_sum (by positivity)
        _ = 72 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / Q_lev := by ring
    -- Term A4: `∑ 288 K scale τ * 32 scale Q_pair / (N₀ c Q_lev) ≤ 9216 K scale² τ L_log Q_pair / (N₀ Q_lev)`.
    have hA4 :
        (∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ *
          (288 * heightK * (scale : ℝ) * (τ_div : ℝ) *
            ((32 * (scale : ℝ) * ((c * g_tot : ℕ) : ℝ) * Q_pair / N₀) / ((c * g_tot : ℕ) : ℝ)))) ≤
        9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log * Q_pair / (N₀ * Q_lev) := by
      have hrew (c : ℕ) (hc : c ∈ Finset.Icc 1 C_max) :
          (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ *
            (288 * heightK * (scale : ℝ) * (τ_div : ℝ) *
              ((32 * (scale : ℝ) * ((c * g_tot : ℕ) : ℝ) * Q_pair / N₀) / ((c * g_tot : ℕ) : ℝ))) =
          (9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / (N₀ * Q_lev)) * (c : ℝ)⁻¹ := by
        have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hc).1
        rw [hceQ, Nat.cast_mul]; field_simp [hcpos.ne', hgpos.ne', hNpos.ne', hQpos.ne']; ring
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
      calc _ ≤ (9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / (N₀ * Q_lev)) * L_log :=
            mul_le_mul_of_nonneg_left hharm (by positivity)
        _ = 9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log * Q_pair / (N₀ * Q_lev) := by ring
    -- Term A5: `∑ 512 τ * 1024 scale² Q_pair / N₀² ≤ 524288 scale² τ Q_pair / (N₀² a Q_lev)`.
    have hA5 :
        (∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ *
          (512 * (τ_div : ℝ) *
            ((32 * (scale : ℝ) * ((c * g_tot : ℕ) : ℝ) * Q_pair / N₀) ^ 2 / ((c * g_tot : ℕ) : ℝ)))) ≤
        524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / (N₀ ^ 2 * a * Q_lev) := by
      have hrew (c : ℕ) (hc : c ∈ Finset.Icc 1 C_max) :
          (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ *
            (512 * (τ_div : ℝ) *
              ((32 * (scale : ℝ) * ((c * g_tot : ℕ) : ℝ) * Q_pair / N₀) ^ 2 / ((c * g_tot : ℕ) : ℝ))) =
          524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / N₀ ^ 2 := by
        have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hc).1
        rw [Nat.cast_mul]; field_simp [hcpos.ne', hgpos.ne', hQpair_pos.ne', hNpos.ne']; ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_const, Nat.card_Icc,
        show C_max + 1 - 1 = C_max by omega, nsmul_eq_mul]
      calc
        (C_max : ℝ) * (524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / N₀ ^ 2)
            ≤ (1 / (a * Q_lev)) * (524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / N₀ ^ 2) :=
          mul_le_mul_of_nonneg_right hCmax_le (by positivity)
        _ = 524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair / (N₀ ^ 2 * a * Q_lev) := by
          field_simp [ha.ne', hQpos.ne', hNpos.ne']
    have hK2 : 1 ≤ heightK ^ 2 := one_le_pow₀ hK1
    have hK12 : heightK ≤ heightK ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hK1
    have hsc2_1 : 1 ≤ (scale : ℝ) ^ 2 := one_le_pow₀ hsc1
    have hA1_1 : 10 * heightK * (scale : ℝ) * (τ_div : ℝ) / Q_lev ≤
        10 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log / Q_lev := by
      have h1 : 10 * heightK * (scale : ℝ) * (τ_div : ℝ) * 1 ≤
          10 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log := by gcongr
      rw [mul_one] at h1
      exact div_le_div_of_nonneg_right h1 hQpos.le
    have hA2_1 : 2 * (τ_div : ℝ) * L_log / Q_lev ≤
        2 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log / Q_lev := by
      have h1 : 2 * 1 * 1 * (τ_div : ℝ) * L_log ≤
          2 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log := by gcongr
      simp only [mul_one] at h1
      exact div_le_div_of_nonneg_right h1 hQpos.le
    have hA3_1 : 72 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / Q_lev ≤
        72 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log / Q_lev := by
      have h1 : 72 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * 1 ≤
          72 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log := by gcongr
      rw [mul_one] at h1
      exact div_le_div_of_nonneg_right h1 hQpos.le
    have hfirst_sum :
        10 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log / Q_lev +
        2 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log / Q_lev +
        72 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log / Q_lev ≤
        100 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log / Q_lev := by
      have h1 :
          10 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log / Q_lev +
          2 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log / Q_lev +
          72 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log / Q_lev =
          84 * (heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log / Q_lev) := by ring
      have h2 :
          100 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log / Q_lev =
          100 * (heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log / Q_lev) := by ring
      rw [h1, h2]; gcongr; norm_num
    have h512_le : 512 * (scale : ℝ) ^ 3 * (τ_div : ℝ) * Q_pair / (N₀ * Q_lev) ≤
        512 * heightK * (scale : ℝ) ^ 3 * (τ_div : ℝ) * L_log * Q_pair / (N₀ * Q_lev) := by
      have h1 : 512 * 1 * (scale : ℝ) ^ 3 * (τ_div : ℝ) * 1 * Q_pair ≤
          512 * heightK * (scale : ℝ) ^ 3 * (τ_div : ℝ) * L_log * Q_pair := by gcongr
      simp only [mul_one] at h1
      exact div_le_div_of_nonneg_right h1 (by positivity)
    have hA4_le : 9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log * Q_pair / (N₀ * Q_lev) ≤
        9216 * heightK * (scale : ℝ) ^ 3 * (τ_div : ℝ) * L_log * Q_pair / (N₀ * Q_lev) := by gcongr
    have hmid :
        512 * heightK * (scale : ℝ) ^ 3 * (τ_div : ℝ) * L_log * Q_pair / (N₀ * Q_lev) +
            9216 * heightK * (scale : ℝ) ^ 3 * (τ_div : ℝ) * L_log * Q_pair / (N₀ * Q_lev) =
          9728 * heightK * (scale : ℝ) ^ 3 * (τ_div : ℝ) * L_log * Q_pair / (N₀ * Q_lev) := by ring
    linarith only [hA1, hA2, hA3, hA4, hA5, hA1_1, hA2_1, hA3_1, hfirst_sum, h512_le, hA4_le, hmid]
  -- Step 4: Combine all three terms with `Z² = P₀² * B² N₀² / (scale² * Q_pair)` and bound by `scale³ * (T₁ + T₂)`.
  have hT1_nn : 0 ≤ T₁ := mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
  have hT2_nn : 0 ≤ T₂ := by unfold T₂ D_g; positivity
  have hBN1 := B2N02_U_le_T1 hU₀ hscale hB1 hN1 hN2
  have hBDN1 := B2D2N02_U_le_T1 hU₀ hscale hB1 hN1 hN2
  have hK2 : 1 ≤ heightK ^ 2 := one_le_pow₀ hK1
  have hτ23 : (τ_div : ℝ) ^ 2 ≤ (τ_div : ℝ) ^ 3 := by
    rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hτ1
  have hTermA :
      Z ^ 2 * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
        ∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * H_A (c * g_tot)) ≤
      P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (983449600 * T₁ + 1283000000 * T₂) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHA_sum (by positivity)) (sq_nonneg Z)).trans ?_
    rw [hZ_sq]
    have h1 :
        (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
          ((100 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log) / Q_lev)) ≤
        heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (983449600 * T₁) := by
      have hq_ge : (scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 3 ≤ (scale : ℝ) ^ 2 * Q_pair * Q_lev := by
        rw [hQlev_eq]; unfold Q_pair
        have : (U₀ : ℝ) ^ 3 ≤ (U₀ : ℝ) ^ 4 := by
          rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hU1
        calc (scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 3 ≤ (scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 4 := by gcongr
          _ = (scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 2 * (1 * (U₀ : ℝ) ^ 2) := by ring
          _ ≤ (scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 2 * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2) := by gcongr
      have hdiv : B ^ 2 * D_g ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair * Q_lev) ≤ 4096 * T₁ :=
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hq_ge).trans hBDN1
      calc
        (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
            ((100 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log) / Q_lev))
            = 240100 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 *
                (B ^ 2 * D_g ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair * Q_lev)) := by
              field_simp [hQpair_pos.ne', hQpos.ne', hscpos.ne']; ring
        _ ≤ 240100 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (4096 * T₁) := by gcongr
        _ = heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (983449600 * T₁) := by ring
    have h2 :
        (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
          ((9728 * heightK * (scale : ℝ) ^ 3 * (τ_div : ℝ) * L_log * Q_pair) / (N₀ * Q_lev))) ≤
        heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (24000000 * T₂) := by
      have hN_le : N₀ ≤ N₀ + 1 / a := le_add_of_nonneg_right (by positivity)
      have hK12 : heightK ≤ heightK ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hK1
      calc
        (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
            ((9728 * heightK * (scale : ℝ) ^ 3 * (τ_div : ℝ) * L_log * Q_pair) / (N₀ * Q_lev)))
            = 23356928 * heightK * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 2 * (B ^ 2 * D_g ^ 2 * N₀ / Q_lev) := by
              field_simp [hQpair_pos.ne', hNpos.ne', hQpos.ne', hscpos.ne']; ring
        _ ≤ 24000000 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 *
              (B ^ 2 * D_g ^ 2 * (N₀ + 1 / a) / Q_lev) := by gcongr; norm_num
        _ = heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (24000000 * T₂) := by unfold T₂; ring
    have h3 :
        (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
          ((524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair) / (N₀ ^ 2 * a * Q_lev))) ≤
        heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (1259000000 * T₂) := by
      have ha_le : 1 / a ≤ N₀ + 1 / a := le_add_of_nonneg_left hNpos.le
      calc
        (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
            ((524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair) / (N₀ ^ 2 * a * Q_lev)))
            = 1258815488 * 1 * (τ_div : ℝ) ^ 3 * 1 * (scale : ℝ) * (B ^ 2 * D_g ^ 2 * (1 / a) / Q_lev) := by
              field_simp [hQpair_pos.ne', hNpos.ne', ha.ne', hQpos.ne', hscpos.ne']; ring
        _ ≤ 1259000000 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 *
              (B ^ 2 * D_g ^ 2 * (N₀ + 1 / a) / Q_lev) := by gcongr; norm_num
        _ = heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (1259000000 * T₂) := by unfold T₂; ring
    have hsum123 :
        (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
          ((100 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log) / Q_lev +
            (9728 * heightK * (scale : ℝ) ^ 3 * (τ_div : ℝ) * L_log * Q_pair) / (N₀ * Q_lev) +
            (524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair) / (N₀ ^ 2 * a * Q_lev))) ≤
        heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (983449600 * T₁ + 1283000000 * T₂) := by
      have hdist :
          (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
            ((100 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log) / Q_lev +
              (9728 * heightK * (scale : ℝ) ^ 3 * (τ_div : ℝ) * L_log * Q_pair) / (N₀ * Q_lev) +
              (524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair) / (N₀ ^ 2 * a * Q_lev))) =
          (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
            ((100 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * L_log) / Q_lev)) +
          (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
            ((9728 * heightK * (scale : ℝ) ^ 3 * (τ_div : ℝ) * L_log * Q_pair) / (N₀ * Q_lev))) +
          (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
            ((524288 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * Q_pair) / (N₀ ^ 2 * a * Q_lev))) := by ring
      rw [hdist]
      have hadd := add_le_add (add_le_add h1 h2) h3
      have hlin : heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (983449600 * T₁) +
            heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (24000000 * T₂) +
            heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (1259000000 * T₂) =
          heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (983449600 * T₁ + 1283000000 * T₂) := by ring
      rwa [hlin] at hadd
    calc
      P₀ ^ 2 * (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 * _)
          = P₀ ^ 2 * ((B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) *
              ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 * _)) := by ring
      _ ≤ P₀ ^ 2 * (heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 *
            (983449600 * T₁ + 1283000000 * T₂)) :=
        mul_le_mul_of_nonneg_left hsum123 (sq_nonneg P₀)
      _ = _ := by ring
  have hTermB :
      Z ^ 2 * (64 * (scale : ℝ) * (τ_div : ℝ) ^ 2 * Q_pair *
        ∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹) ≤
      P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (262144 * T₁) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_sum (by positivity)) (sq_nonneg Z)).trans ?_
    rw [hZ_sq]
    have hdiv : B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_lev) ≤ 4096 * T₁ := by
      have hge : (scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 2 ≤ (scale : ℝ) ^ 2 * Q_lev := by
        rw [hQlev_eq]; unfold Q_pair
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hg1) (sq_nonneg _)
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hge).trans hBN1
    calc
      P₀ ^ 2 * (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) * (64 * (scale : ℝ) * (τ_div : ℝ) ^ 2 * Q_pair * (L_log / Q_lev))
          = P₀ ^ 2 * 1 * (τ_div : ℝ) ^ 2 * L_log * (scale : ℝ) * (64 * (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_lev))) := by
            field_simp [hQpair_pos.ne', hQpos.ne', hscpos.ne']
      _ ≤ P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (64 * (4096 * T₁)) := by gcongr
      _ = P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (262144 * T₁) := by ring
  have hTermC :
      Z ^ 2 * (16 * (scale : ℝ) * (49 * D_g) ^ 2 * (τ_div : ℝ) ^ 2 * (U₀ : ℝ) *
        ∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹) ≤
      P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (157351936 * T₁) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_sum (by positivity)) (sq_nonneg Z)).trans ?_
    rw [hZ_sq]
    have hge : (scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 3 ≤ (scale : ℝ) ^ 2 * Q_pair * Q_lev / (U₀ : ℝ) := by
      rw [hQlev_eq]; unfold Q_pair
      have : (scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 3 =
          (scale : ℝ) ^ 2 * (U₀ : ℝ) ^ 2 * (1 * (U₀ : ℝ) ^ 2) / (U₀ : ℝ) := by field_simp [hUpos.ne']
      rw [this]; gcongr
    have hdiv : B ^ 2 * D_g ^ 2 * N₀ ^ 2 * (U₀ : ℝ) / ((scale : ℝ) ^ 2 * Q_pair * Q_lev) ≤ 4096 * T₁ := by
      have heq : B ^ 2 * D_g ^ 2 * N₀ ^ 2 * (U₀ : ℝ) / ((scale : ℝ) ^ 2 * Q_pair * Q_lev) =
          B ^ 2 * D_g ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair * Q_lev / (U₀ : ℝ)) := by
        field_simp [hUpos.ne', hQpair_pos.ne', hQpos.ne', hscpos.ne']
      rw [heq]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hge).trans hBDN1
    calc
      P₀ ^ 2 * (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_pair)) *
          (16 * (scale : ℝ) * (49 * D_g) ^ 2 * (τ_div : ℝ) ^ 2 * (U₀ : ℝ) * (L_log / Q_lev))
          = P₀ ^ 2 * 1 * (τ_div : ℝ) ^ 2 * L_log * (scale : ℝ) *
              (38416 * (B ^ 2 * D_g ^ 2 * N₀ ^ 2 * (U₀ : ℝ) / ((scale : ℝ) ^ 2 * Q_pair * Q_lev))) := by
            field_simp [hQpair_pos.ne', hQpos.ne', hscpos.ne']; ring
      _ ≤ P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (38416 * (4096 * T₁)) := by gcongr
      _ = P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (157351936 * T₁) := by ring
  have hsumABC :
      Z ^ 2 *
        (((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
          ∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * H_A (c * g_tot)) +
         (64 * (scale : ℝ) * (τ_div : ℝ) ^ 2 * Q_pair *
          ∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹) +
         (16 * (scale : ℝ) * (49 * D_g) ^ 2 * (τ_div : ℝ) ^ 2 * (U₀ : ℝ) *
          ∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹)) ≤
      P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (1300000000 * (T₁ + T₂)) := by
    rw [mul_add, mul_add]
    have hcomb := add_le_add (add_le_add hTermA hTermB) hTermC
    have hcoeff :
        (983449600 * T₁ + 1283000000 * T₂) + 262144 * T₁ + 157351936 * T₁ ≤
          1300000000 * (T₁ + T₂) := by
      linarith
    have hrhs_eq :
        P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (983449600 * T₁ + 1283000000 * T₂) +
          P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (262144 * T₁) +
          P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (157351936 * T₁) =
        P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 *
          ((983449600 * T₁ + 1283000000 * T₂) + 262144 * T₁ + 157351936 * T₁) := by ring
    rw [hrhs_eq] at hcomb
    exact hcomb.trans (mul_le_mul_of_nonneg_left hcoeff (by positivity))
  calc
    36 * heightK ^ 3 * Z ^ 2 *
        (((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
          ∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * H_A (c * g_tot)) +
         (64 * (scale : ℝ) * (τ_div : ℝ) ^ 2 * Q_pair *
          ∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹) +
         (16 * (scale : ℝ) * (49 * D_g) ^ 2 * (τ_div : ℝ) ^ 2 * (U₀ : ℝ) *
          ∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹))
        = 36 * heightK ^ 3 *
            (Z ^ 2 *
              (((scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * D_g) ^ 2 *
                ∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹ * H_A (c * g_tot)) +
               (64 * (scale : ℝ) * (τ_div : ℝ) ^ 2 * Q_pair *
                ∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹) +
               (16 * (scale : ℝ) * (49 * D_g) ^ 2 * (τ_div : ℝ) ^ 2 * (U₀ : ℝ) *
                ∑ c ∈ Finset.Icc 1 C_max, (((c * g_tot : ℕ) : ℝ) * Q_pair)⁻¹))) := by ring
    _ ≤ 36 * heightK ^ 3 *
          (P₀ ^ 2 * heightK ^ 2 * (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (1300000000 * (T₁ + T₂))) :=
      mul_le_mul_of_nonneg_left hsumABC (by positivity)
    _ = bilOffConstU * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B N₀ α β scale U₀ ^ 2 *
          (τ_div : ℝ) ^ 3 * L_log * (scale : ℝ) ^ 3 * (T₁ + T₂) := by unfold bilOffConstU P₀; ring

/-- Pair-averaged `R15Spec.positiveCost` bound at level `g_tot * u * v` and arbitrary `scale ≥ 1`. -/
theorem bilDiff_positiveCost_pairs_le {χ W₁ W₂ : ℝ → ℂ} {B N₀ Y₂ Kχ Kw α β U d : ℝ}
    {U₀ scale g_tot X τ_div : ℕ}
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale) (hg : 1 ≤ g_tot)
    (hB1 : 1 ≤ B)
    (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ))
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
    let T₁ : ℝ := (max 1 (B / (U₀ : ℝ))) ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))
    let T₂Y : ℝ := B ^ 2 * D_g ^ 2 * (N₀ + 1 / aY) / Q_lev
    (∑ p ∈ Pairs,
      R15Spec.positiveCost (g_tot * p.1 * p.2) (εp p) (R15Spec.profile U d)
        (Finset.Icc 1 ⌊2 * N₀⌋₊) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2)) ≤
      15552 * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) * T₁ +
      bilOffConstU * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B N₀ α β scale U₀ ^ 2 *
        (τ_div : ℝ) ^ 3 * L_logY * (scale : ℝ) ^ 3 * (T₁ + T₂Y) := by
  intro Q_lev aY L_logY D_g T₁ T₂Y
  have hNpos : 0 < N₀ := by linarith
  have hBpos : 0 < B := by linarith
  have hYpos : 0 < Y₂ := by linarith
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  have hgpos : (0 : ℝ) < (g_tot : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hg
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
      refine Int.ceil_mono ?_
      have := one_le_heightK
      gcongr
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
    have hlev_pos : 0 < g_tot * p.1 * p.2 := by
      have h0 : 0 < U₀ := Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀
      have hg0 : 0 < g_tot := Nat.lt_of_lt_of_le Nat.zero_lt_one hg
      have h1 : 0 < p.1 := lt_of_lt_of_le h0 hpm.1
      have h2 : 0 < p.2 := lt_of_lt_of_le h0 hpm.2.2.1
      positivity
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
      · intro m hm
        obtain ⟨h1, h2⟩ := (R15.mem_leftBand hNpos).mp hm
        refine Finset.mem_Icc.mpr ⟨?_, Nat.le_floor h2⟩
        have : (0 : ℝ) < (m : ℝ) := by linarith
        exact_mod_cast this
      · intro m _ hnot
        have hnot_mem : (m : ℝ) / N₀ ∉ Set.Icc (1 / 2 : ℝ) 2 := by
          intro hmem; apply hnot
          refine (R15.mem_leftBand hNpos).mpr ⟨?_, ?_⟩
          · have := (le_div_iff₀ hNpos).mp hmem.1; linarith
          · have := (div_le_iff₀ hNpos).mp hmem.2; linarith
        unfold bilDiffCoeff
        rw [hχ_supp _ hnot_mem, zero_mul, zero_mul]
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
    have hsub_band : R15.leftBand N₀ ⊆ Finset.Icc 1 ⌊2 * N₀⌋₊ := by
      intro m hm
      obtain ⟨h1, h2⟩ := (R15.mem_leftBand hNpos).mp hm
      refine Finset.mem_Icc.mpr ⟨?_, Nat.le_floor h2⟩
      have : (0 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this
    have hcsq_le : coeffSq (R15.leftBand N₀) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) ≤
        coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_band fun _ _ _ => sq_nonneg _
    exact mul_le_mul hlog hcsq_le (coeffSq_nonneg _ _) (by norm_num)
  refine (Finset.sum_le_sum hper_p).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdiag := bilDiff_diag_pairs_le (α := α) (β := β) hU₀ hscale hB1 hN1 hKχ hKw
    (fun t => by simpa [iteratedDeriv_zero] using hχ_deriv 0 (by decide) t)
    hW₁_supp (fun x => by simpa [iteratedDeriv_zero] using hW₁_deriv 0 (by decide) x)
    hW₂_supp (fun x => by simpa [iteratedDeriv_zero] using hW₂_deriv 0 (by decide) x)
    Pairs hPairs
  have hoff := bilDiff_off_pairs_le (α := α) (β := β) hU₀ hscale hg hB1 hN1 hN2 hKχ hKw hU hd
    hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv
    Pairs hPairs εp hεp hX2_d hτ
  refine add_le_add ?_ ?_
  · exact (mul_le_mul_of_nonneg_left hdiag (by norm_num)).trans_eq (by ring)
  · refine hoff.trans ?_
    have hL_le : 1 + Real.log (max 1 (1 / (a * Q_lev))) ≤ L_logY := by
      unfold L_logY
      exact add_le_add le_rfl (Real.log_le_log (by positivity) (max_le_max le_rfl hinvQ_le))
    have hT2_le : B ^ 2 * D_g ^ 2 * (N₀ + 1 / a) / Q_lev ≤ T₂Y := by
      unfold T₂Y; gcongr
    have hL_nn : 0 ≤ 1 + Real.log (max 1 (1 / (a * Q_lev))) := by
      linarith [Real.log_nonneg (le_max_left (1 : ℝ) (1 / (a * Q_lev)))]
    have hLY_nn : 0 ≤ L_logY := hL_nn.trans hL_le
    have hT1_nn : 0 ≤ T₁ := mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
    have hT2_nn : 0 ≤ B ^ 2 * D_g ^ 2 * (N₀ + 1 / a) / Q_lev := by unfold D_g; positivity
    have hC_nn : 0 ≤ bilOffConstU := bilOffConstU_pos.le
    gcongr

set_option maxHeartbeats 800000 in
/-- Generalized Contract 2 exceptional large sieve for arbitrary coprime pairs
`p = (u, v) ∈ [U₀, 4 U₀]²` at level `g_tot * u * v` (`Q_lev = g_tot * U₀²`) and
arbitrary `scale ≥ 1`, saving `1 / g_tot` on BOTH the diagonal and off-diagonal terms. -/
theorem bilDiff_sieve_pairs_level {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (U₀ scale g_tot : ℕ) (B N₀ Y₂ Kχ Kw α β : ℝ) (χ W₁ W₂ : ℝ → ℂ),
        1 ≤ U₀ → 1 ≤ scale → 1 ≤ g_tot →
        let Q_lev : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
        1 ≤ B →
        1 ≤ N₀ → N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ) →
        1 ≤ Y₂ → Y₂ ≤ Q_lev → 0 ≤ Kχ → 0 ≤ Kw →
        ContDiff ℝ 2 χ →
        (∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0) →
        (∀ k ≤ 2, ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ) →
        ContDiff ℝ 4 W₁ →
        (∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W₂ →
        (∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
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
          C * Kχ ^ 2 * Kw ^ 4 * (1 + 7 * |α| * N₀ / (scale : ℝ)) ^ 4 *
            (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 *
            (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 *
            ((max 1 (B / (U₀ : ℝ))) ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
              B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev) := by
  set p_exp : ℕ := ⌈24 / δ⌉₊ + 1
  have hp_pos : 0 < p_exp := Nat.succ_pos _
  have hp_ge1 : (1 : ℝ) ≤ (p_exp : ℝ) := by exact_mod_cast hp_pos
  have hp_real : 24 / δ ≤ (p_exp : ℝ) := le_trans (Nat.le_ceil _) (by unfold p_exp; push_cast; linarith)
  have h24p_le : (24 : ℝ) / (p_exp : ℝ) ≤ δ := by
    rw [div_le_iff₀ (by exact_mod_cast hp_pos)]
    have := (div_le_iff₀ hδ).mp hp_real
    linarith
  have h18p_le : (18 : ℝ) / (p_exp : ℝ) ≤ 3 * δ / 4 := by
    calc
      (18 : ℝ) / (p_exp : ℝ) = (3 / 4 : ℝ) * ((24 : ℝ) / (p_exp : ℝ)) := by ring
      _ ≤ (3 / 4 : ℝ) * δ := by gcongr
      _ = 3 * δ / 4 := by ring
  set Ca : ℝ := 4 * Real.pi / (R15Spec.small * Real.exp (-8))
  have hCa_ge1 : 1 ≤ Ca := by
    unfold Ca
    rw [one_le_div (mul_pos R15Spec.small_pos (Real.exp_pos _))]
    have hsm1 : R15Spec.small ≤ 1 := R15Spec.small_le_one
    have hexp1 : Real.exp (-8) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hpi : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [R15Spec.small_pos, Real.exp_pos (-8)]
  have hCa_pos : 0 < Ca := lt_of_lt_of_le zero_lt_one hCa_ge1
  have hK1 := one_le_heightK
  set Cx : ℝ := 4 * (4096 * heightK * Ca + 1) ^ 2 + 1
  have hCx_ge1 : 1 ≤ Cx := by
    unfold Cx
    have hnn : 0 ≤ 4 * (4096 * heightK * Ca + 1) ^ 2 := by positivity
    linarith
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
  have hBO := bilOffConstU_pos
  set C : ℝ := R15Spec.priceConstant * (15552 + bilOffConstU * (1 + Ca)) * Cdiv ^ 3 * Clog
  have hC_pos : 0 < C := by unfold C; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro U₀ scale g_tot B N₀ Y₂ Kχ Kw α β χ W₁ W₂ hU₀ hscale hg Q_lev hB1 hN1 hN2 hY1 hYQ hKχ hKw
    hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv Pairs hPairs
    Ω _ μd μc Bspec a εp hεp hWside
  have hU1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU₀
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := lt_of_lt_of_le zero_lt_one hU1
  have hsc1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
  have hscpos : (0 : ℝ) < (scale : ℝ) := lt_of_lt_of_le zero_lt_one hsc1
  have hsc3 : (1 : ℝ) ≤ (scale : ℝ) ^ 3 := one_le_pow₀ hsc1
  have hg1 : (1 : ℝ) ≤ (g_tot : ℝ) := by exact_mod_cast hg
  have hgpos : (0 : ℝ) < (g_tot : ℝ) := lt_of_lt_of_le zero_lt_one hg1
  have hQ1 : 1 ≤ Q_lev := by unfold Q_lev; exact one_le_mul_of_one_le_of_one_le hg1 (one_le_pow₀ hU1)
  have hQpos : 0 < Q_lev := lt_of_lt_of_le zero_lt_one hQ1
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hNpos : 0 < N₀ := lt_of_lt_of_le zero_lt_one hN1
  have hYpos : 0 < Y₂ := lt_of_lt_of_le zero_lt_one hY1
  set M_arg : ℝ := Q_lev * B * (scale : ℝ)
  have hM1 : 1 ≤ M_arg := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hQ1 hB1) hsc1
  have hMpos : 0 < M_arg := lt_of_lt_of_le zero_lt_one hM1
  set S : Finset ℕ := Finset.Icc 1 ⌊2 * N₀⌋₊
  have hS_pos : ∀ n ∈ S, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  set aY : ℝ := lowHeight (R15Spec.small / Y₂) N₀
  have haY_inv : 1 / aY = Ca * Y₂ * N₀ := by
    unfold aY lowHeight Ca
    field_simp [R15Spec.small_pos.ne', hYpos.ne', hNpos.ne', (Real.exp_pos (-8)).ne', Real.pi_pos.ne']
  have haY_pos : 0 < aY := (R15.broad_heights (div_pos R15Spec.small_pos hYpos) hNpos).1
  have hN_le_16M : N₀ ≤ 16 * M_arg := by
    have hU_le_Q : (U₀ : ℝ) ≤ Q_lev := by
      unfold Q_lev
      have hU_sq : (U₀ : ℝ) ≤ (U₀ : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hUpos.le hU1
      exact hU_sq.trans (le_mul_of_one_le_left (sq_nonneg _) hg1)
    unfold M_arg
    calc N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ) := hN2
      _ ≤ 16 * (scale : ℝ) * B * Q_lev := by gcongr
      _ = 16 * (Q_lev * B * (scale : ℝ)) := by ring
  have hQM : Q_lev ≤ M_arg := by
    unfold M_arg; rw [mul_assoc]
    exact le_mul_of_one_le_right hQpos.le (one_le_mul_of_one_le_of_one_le hB1 hsc1)
  have hBM : B ≤ M_arg := by
    unfold M_arg
    have h1 : B ≤ Q_lev * B := le_mul_of_one_le_left hBpos.le hQ1
    exact h1.trans (le_mul_of_one_le_right (by positivity) hsc1)
  have hscM : (scale : ℝ) ≤ M_arg := by
    unfold M_arg; exact le_mul_of_one_le_left hscpos.le (one_le_mul_of_one_le_of_one_le hQ1 hB1)
  have h1aYQ_le : 1 / (aY * Q_lev) ≤ 64 * Ca * M_arg := by
    have hrew : 1 / (aY * Q_lev) = Ca * (Y₂ / Q_lev) * N₀ := by
      rw [div_mul_eq_div_div, haY_inv]; ring
    rw [hrew]
    have hYQ1 : Y₂ / Q_lev ≤ 1 := (div_le_one hQpos).mpr hYQ
    calc
      Ca * (Y₂ / Q_lev) * N₀ ≤ Ca * 1 * (16 * M_arg) := by gcongr
      _ = 16 * Ca * M_arg := by ring
      _ ≤ 64 * Ca * M_arg := by gcongr; norm_num
  set C_maxY : ℕ := ⌊1 / (aY * Q_lev)⌋₊
  set R_top : ℤ := ⌈64 * heightK * (scale : ℝ) * (C_maxY : ℝ) * Q_lev⌉
  set X_Y : ℕ := 4 * R_top.toNat ^ 2 + scale ^ 2
  set τ_div : ℕ := r3Tau X_Y
  have hτ_bd : ∀ m : ℕ, 0 < m → m ≤ X_Y → m.divisors.card ≤ τ_div :=
    fun m hm hmx => r3Tau_bound hm hmx
  have hX_le : (X_Y : ℝ) ≤ Cx * M_arg ^ 6 := by
    have hRtop_le : (R_top.toNat : ℝ) ≤ (4096 * heightK * Ca + 1) * M_arg ^ 3 := by
      have hR_nn : 0 ≤ R_top := Int.ceil_nonneg (by positivity)
      have hcast : (R_top.toNat : ℝ) = (R_top : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hR_nn
      rw [hcast]
      have hlt : (R_top : ℝ) < 64 * heightK * (scale : ℝ) * (C_maxY : ℝ) * Q_lev + 1 := Int.ceil_lt_add_one _
      have hC_le : (C_maxY : ℝ) ≤ 64 * Ca * M_arg :=
        (Nat.floor_le (by positivity)).trans h1aYQ_le
      have h1M3 : (1 : ℝ) ≤ M_arg ^ 3 := one_le_pow₀ hM1
      calc
        (R_top : ℝ) ≤ 64 * heightK * (scale : ℝ) * (C_maxY : ℝ) * Q_lev + 1 := hlt.le
        _ ≤ 64 * heightK * M_arg * (64 * Ca * M_arg) * M_arg + M_arg ^ 3 := by gcongr
        _ = (4096 * heightK * Ca + 1) * M_arg ^ 3 := by ring
    have hsq : (R_top.toNat : ℝ) ^ 2 ≤ (4096 * heightK * Ca + 1) ^ 2 * M_arg ^ 6 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hRtop_le 2).trans_eq (by ring)
    have hsc2M6 : (scale : ℝ) ^ 2 ≤ M_arg ^ 6 := by
      have h1 : (scale : ℝ) ^ 2 ≤ M_arg ^ 2 := pow_le_pow_left₀ hscpos.le hscM 2
      have h2 : M_arg ^ 2 ≤ M_arg ^ 6 := pow_le_pow_right₀ hM1 (by decide)
      exact h1.trans h2
    unfold X_Y Cx; push_cast; nlinarith
  have hτ_le : (τ_div : ℝ) ≤ Cdiv * M_arg ^ ((6 : ℝ) / (p_exp : ℝ)) := by
    have h1 := r3Tau_rpow X_Y p_exp hp_pos
    refine h1.trans ?_
    have hr1 : (X_Y : ℝ) ^ (1 / (p_exp : ℝ)) ≤ (Cx * M_arg ^ 6) ^ (1 / (p_exp : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hX_le (by positivity)
    rw [Real.mul_rpow hCx_pos.le (by positivity), ← Real.rpow_natCast M_arg 6,
      ← Real.rpow_mul hMpos.le] at hr1
    calc
      (p_exp : ℝ) ^ (2 ^ p_exp : ℕ) * (X_Y : ℝ) ^ (1 / (p_exp : ℝ))
          ≤ (p_exp : ℝ) ^ (2 ^ p_exp : ℕ) *
              (Cx ^ (1 / (p_exp : ℝ)) * M_arg ^ ((6 : ℝ) * (1 / (p_exp : ℝ)))) :=
        mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ = Cdiv * M_arg ^ ((6 : ℝ) / (p_exp : ℝ)) := by unfold Cdiv; rw [mul_one_div]; ring
  have hτ3_le : (τ_div : ℝ) ^ 3 ≤ Cdiv ^ 3 * M_arg ^ (3 * δ / 4) := by
    have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hτ_le 3
    rw [mul_pow, ← Real.rpow_mul_natCast hMpos.le] at h3
    refine h3.trans ?_
    have hexp : (6 : ℝ) / (p_exp : ℝ) * ((3 : ℕ) : ℝ) ≤ 3 * δ / 4 := by
      calc
        (6 : ℝ) / (p_exp : ℝ) * ((3 : ℕ) : ℝ) = (18 : ℝ) / (p_exp : ℝ) := by push_cast; ring
        _ ≤ 3 * δ / 4 := h18p_le
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM1 hexp) (by positivity)
  have hlog_bound (x : ℝ) (hx1 : 1 ≤ x) (hx2 : x ≤ 64 * Ca * M_arg) :
      1 + Real.log x ≤ Clog * M_arg ^ (δ / 4) := by
    have hlog1 : Real.log x ≤ Real.log (64 * Ca) + Real.log M_arg := by
      have h := Real.log_le_log (by linarith) hx2
      rwa [Real.log_mul (by positivity) hMpos.ne'] at h
    have hlogM : Real.log M_arg ≤ (δ / 4)⁻¹ * M_arg ^ (δ / 4) :=
      log_le_rpow_const (by linarith) M_arg hM1
    have hMδ1 : 1 ≤ M_arg ^ (δ / 4) := Real.one_le_rpow hM1 (by linarith)
    have hlog64_nn : 0 ≤ Real.log (64 * Ca) := Real.log_nonneg (by linarith)
    unfold Clog
    nlinarith
  have hLlogY_le : 1 + Real.log (max 1 (1 / (aY * Q_lev))) ≤ Clog * M_arg ^ (δ / 4) :=
    hlog_bound _ (le_max_left _ _) (max_le (by nlinarith) h1aYQ_le)
  have hlog2B_le : 1 + Real.log (2 * B) ≤ Clog * M_arg ^ (δ / 4) :=
    hlog_bound (2 * B) (by linarith) (by nlinarith)
  -- Pass from `μd p 0` to `μd p 0 + μc p 0` and apply `WeightedSide` + `sum_weightedPrice_zero_le`.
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
    have hint := hw.1
    have hbd := hw.2
    rw [hpkt_simp] at hint hbd
    exact (integral_mono_measure (Measure.le_add_right le_rfl)
      (Eventually.of_forall fun i => mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)) hint).trans hbd
  set D_g : ℝ := max 1 ((U₀ : ℝ) / B)
  set T₁ : ℝ := (max 1 (B / (U₀ : ℝ))) ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))
  set T₂Y : ℝ := B ^ 2 * D_g ^ 2 * (N₀ + 1 / aY) / Q_lev
  set Q_bd : ℝ :=
    15552 * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) * T₁ +
    bilOffConstU * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B N₀ α β scale U₀ ^ 2 *
      (τ_div : ℝ) ^ 3 * (1 + Real.log (max 1 (1 / (aY * Q_lev)))) * (scale : ℝ) ^ 3 * (T₁ + T₂Y)
  have hT1_nn : 0 ≤ T₁ := mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
  have hT2Y_nn : 0 ≤ T₂Y := by unfold T₂Y D_g; positivity
  have hQbd_nn : 0 ≤ Q_bd := by
    have h1 : 0 ≤ 1 + Real.log (2 * B) := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * B by linarith)]
    have h2 : 0 ≤ 1 + Real.log (max 1 (1 / (aY * Q_lev))) := by
      linarith [Real.log_nonneg (le_max_left (1 : ℝ) (1 / (aY * Q_lev)))]
    unfold Q_bd; positivity
  have hN_pos_p : ∀ p ∈ Pairs, 0 < g_tot * p.1 * p.2 := by
    intro p hp
    have hpm := hPairs p hp
    have h0 : 0 < U₀ := Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀
    have hg0 : 0 < g_tot := Nat.lt_of_lt_of_le Nat.zero_lt_one hg
    have h1 : 0 < p.1 := lt_of_lt_of_le h0 hpm.1
    have h2 : 0 < p.2 := lt_of_lt_of_le h0 hpm.2.2.1
    positivity
  have hprice := sum_weightedPrice_zero_le Pairs
    (fun p => g_tot * p.1 * p.2) hN_pos_p εp hεp hY1 hS_pos
    (fun p => bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2)
    hQbd_nn (fun ε' hε' U d hU hd_lo =>
      bilDiff_positiveCost_pairs_le hU₀ hscale hg hB1 hN1 hN2 hY1 hKχ hKw hU hd_lo
        hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv
        Pairs hPairs ε' hε' le_rfl hτ_bd)
  refine (hsum_wside.trans hprice).trans ?_
  have hpf1 : 1 ≤ phaseFactorU B N₀ α β scale U₀ ^ 2 :=
    one_le_pow₀ (one_le_phaseFactorU hBpos.le hNpos.le)
  have hpf_eq :
      phaseFactorU B N₀ α β scale U₀ ^ 2 =
        (1 + 7 * |α| * N₀ / (scale : ℝ)) ^ 4 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 := by
    unfold phaseFactorU; ring
  have hMδ_split : M_arg ^ (3 * δ / 4) * M_arg ^ (δ / 4) = M_arg ^ δ := by
    rw [← Real.rpow_add hMpos]; congr 1; ring
  have hT2Y_le : T₂Y ≤ (1 + Ca) * (B ^ 2 * D_g ^ 2 * (N₀ * Y₂) / Q_lev) := by
    unfold T₂Y
    rw [haY_inv]
    have hNY : N₀ + Ca * Y₂ * N₀ ≤ (1 + Ca) * (N₀ * Y₂) :=
      (add_le_add (le_mul_of_one_le_right hNpos.le hY1) le_rfl).trans_eq (by ring)
    calc
      B ^ 2 * D_g ^ 2 * (N₀ + Ca * Y₂ * N₀) / Q_lev
          ≤ B ^ 2 * D_g ^ 2 * ((1 + Ca) * (N₀ * Y₂)) / Q_lev := by gcongr
      _ = (1 + Ca) * (B ^ 2 * D_g ^ 2 * (N₀ * Y₂) / Q_lev) := by ring
  set T₂ : ℝ := B ^ 2 * D_g ^ 2 * (N₀ * Y₂) / Q_lev
  have hT2_nn : 0 ≤ T₂ := by unfold T₂ D_g; positivity
  have hpart1 :
      15552 * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) * T₁ ≤
        15552 * Cdiv ^ 3 * Clog * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B N₀ α β scale U₀ ^ 2 *
          M_arg ^ δ * (scale : ℝ) ^ 3 * (T₁ + T₂) := by
    have hlog2_nn : 0 ≤ 1 + Real.log (2 * B) := by
      exact add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hB1]))
    have h1_le_cd : (1 : ℝ) ≤ Cdiv ^ 3 * M_arg ^ (3 * δ / 4) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCdiv_ge1) (Real.one_le_rpow hM1 (by linarith))
    have hT12 : T₁ ≤ T₁ + T₂ := le_add_of_nonneg_right hT2_nn
    calc
      15552 * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) * T₁
          = 15552 * Kχ ^ 2 * Kw ^ 4 * 1 * (1 * (1 + Real.log (2 * B))) * 1 * T₁ := by ring
      _ ≤ 15552 * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B N₀ α β scale U₀ ^ 2 *
            ((Cdiv ^ 3 * M_arg ^ (3 * δ / 4)) * (Clog * M_arg ^ (δ / 4))) * (scale : ℝ) ^ 3 * (T₁ + T₂) := by gcongr
      _ = 15552 * Cdiv ^ 3 * Clog * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B N₀ α β scale U₀ ^ 2 *
            (M_arg ^ (3 * δ / 4) * M_arg ^ (δ / 4)) * (scale : ℝ) ^ 3 * (T₁ + T₂) := by ring
      _ = 15552 * Cdiv ^ 3 * Clog * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B N₀ α β scale U₀ ^ 2 *
            M_arg ^ δ * (scale : ℝ) ^ 3 * (T₁ + T₂) := by rw [hMδ_split]
  have hpart2 :
      bilOffConstU * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B N₀ α β scale U₀ ^ 2 *
        (τ_div : ℝ) ^ 3 * (1 + Real.log (max 1 (1 / (aY * Q_lev)))) * (scale : ℝ) ^ 3 * (T₁ + T₂Y) ≤
        bilOffConstU * (1 + Ca) * Cdiv ^ 3 * Clog * Kχ ^ 2 * Kw ^ 4 *
          phaseFactorU B N₀ α β scale U₀ ^ 2 * M_arg ^ δ * (scale : ℝ) ^ 3 * (T₁ + T₂) := by
    have hL_nn : 0 ≤ 1 + Real.log (max 1 (1 / (aY * Q_lev))) := by
      exact add_nonneg zero_le_one (Real.log_nonneg (le_max_left (1 : ℝ) (1 / (aY * Q_lev))))
    have hT_le : T₁ + T₂Y ≤ (1 + Ca) * (T₁ + T₂) :=
      (add_le_add (le_mul_of_one_le_left hT1_nn (show 1 ≤ 1 + Ca by linarith only [hCa_ge1])) hT2Y_le).trans_eq (by ring)
    calc
      bilOffConstU * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B N₀ α β scale U₀ ^ 2 *
          (τ_div : ℝ) ^ 3 * (1 + Real.log (max 1 (1 / (aY * Q_lev)))) * (scale : ℝ) ^ 3 * (T₁ + T₂Y)
          ≤ bilOffConstU * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B N₀ α β scale U₀ ^ 2 *
              (Cdiv ^ 3 * M_arg ^ (3 * δ / 4)) * (Clog * M_arg ^ (δ / 4)) * (scale : ℝ) ^ 3 * ((1 + Ca) * (T₁ + T₂)) := by gcongr
      _ = bilOffConstU * (1 + Ca) * Cdiv ^ 3 * Clog * Kχ ^ 2 * Kw ^ 4 *
            phaseFactorU B N₀ α β scale U₀ ^ 2 * (M_arg ^ (3 * δ / 4) * M_arg ^ (δ / 4)) * (scale : ℝ) ^ 3 * (T₁ + T₂) := by ring
      _ = bilOffConstU * (1 + Ca) * Cdiv ^ 3 * Clog * Kχ ^ 2 * Kw ^ 4 *
            phaseFactorU B N₀ α β scale U₀ ^ 2 * M_arg ^ δ * (scale : ℝ) ^ 3 * (T₁ + T₂) := by rw [hMδ_split]
  calc
    R15Spec.priceConstant * Q_bd
        ≤ R15Spec.priceConstant *
            (15552 * Cdiv ^ 3 * Clog * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B N₀ α β scale U₀ ^ 2 * M_arg ^ δ * (scale : ℝ) ^ 3 * (T₁ + T₂) +
            bilOffConstU * (1 + Ca) * Cdiv ^ 3 * Clog * Kχ ^ 2 * Kw ^ 4 *
              phaseFactorU B N₀ α β scale U₀ ^ 2 * M_arg ^ δ * (scale : ℝ) ^ 3 * (T₁ + T₂)) :=
      mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) hPC.le
    _ = C * Kχ ^ 2 * Kw ^ 4 * phaseFactorU B N₀ α β scale U₀ ^ 2 * M_arg ^ δ * (scale : ℝ) ^ 3 * (T₁ + T₂) := by unfold C; ring
    _ = C * Kχ ^ 2 * Kw ^ 4 * (1 + 7 * |α| * N₀ / (scale : ℝ)) ^ 4 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 *
          M_arg ^ δ * (scale : ℝ) ^ 3 * (T₁ + T₂) := by rw [hpf_eq]; ring

end Bfi47Spec.Bilinear
end

import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Trunc
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiRoughSieve

/-!
Path A (`BfiS1RoughDiag`):
Zero-`X^η` clearance of `k₁ = k₂` and `Nat.gcd k₁ k₂ ≥ 2` in `stage1S1Bfi - stage1M1Bfi`
for `P₀`-rough sequences `β` (`‖β k‖ ≤ τ(k)^2`, `P₀ ≥ (1/2) (log X)^(4 A + 20000)`),
together with exact `C₀ = 2` collapse of `stage1S1GoodBfi`, `stage1M1GoodBfi`, and
`stage1S1TruncPerG` to the coprime odd form `stage1S1TruncPerGCoprime` (`c_k = c₁ = c₂ = 1`).
-/

namespace Bfi47

open Finset ArithmeticFunction Filter Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap Classical

noncomputable section

/-! ### 1. Weighted `BadK` sum and zero-`X^η` rough diagonal clearance -/

set_option maxHeartbeats 800000 in
/-- Weighted count of off-diagonal pairs `(k₁, k₂) ∈ Icc K₁ K₂` coprime to `d` with
`k₁ ≠ k₂`, `P₀ ≤ Nat.gcd k₁ k₂`, and `k₁ % d = k₂ % d`, weighted by `τ(k₁)^2 * τ(k₂)^2`:
at most `8 * (K₁^2 / D₁) * (1 + log X)^32 / P₀` (ZERO `X^η` loss!). -/
theorem sum_badK_tau_sq_le_bfi {K₁ K₂ D₁ d P₀ X : ℕ}
    (hK₁ : 1 ≤ K₁) (hK₂ : K₂ ≤ 2 * K₁) (hD₁ : 1 ≤ D₁) (hd : D₁ ≤ d)
    (hP₀ : 1 ≤ P₀) (hK₂X : K₂ ≤ X) (hX : 1 ≤ X) :
    let Kd := (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d)
    let BadK : Finset (ℕ × ℕ) :=
      (Kd ×ˢ Kd).filter (fun p => p.1 ≠ p.2 ∧ P₀ ≤ Nat.gcd p.1 p.2 ∧ p.1 % d = p.2 % d)
    ∑ p ∈ BadK, (p.1.divisors.card : ℝ) ^ 2 * (p.2.divisors.card : ℝ) ^ 2 ≤
      8 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 32 / (P₀ : ℝ) := by
  intro Kd BadK
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by positivity
  have hP₀_pos : (0 : ℝ) < (P₀ : ℝ) := by positivity
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hd1 : 1 ≤ d := hD₁.trans hd
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc P₀ K₂) (g := fun p : ℕ × ℕ => Nat.gcd p.1 p.2)
    (fun p hp => by
      have h1 := (Finset.mem_filter.mp hp).1
      have h2 := (Finset.mem_filter.mp hp).2
      have hp1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).1
      exact Finset.mem_Icc.mpr ⟨h2.2.1, (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)).trans hp1.2⟩)]
  have hper_c : ∀ c ∈ Finset.Icc P₀ K₂,
      ∑ p ∈ BadK.filter (fun p => Nat.gcd p.1 p.2 = c),
          (p.1.divisors.card : ℝ) ^ 2 * (p.2.divisors.card : ℝ) ^ 2 ≤
        8 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 *
          ((c.divisors.card : ℝ) ^ 4 / (c : ℝ) ^ 2) := by
    intro c hc
    have hc1 : 1 ≤ c := hP₀.trans (Finset.mem_Icc.mp hc).1
    have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
    by_cases hcd_cop : c.Coprime d
    · set Fc := BadK.filter (fun p => Nat.gcd p.1 p.2 = c)
      let U := Finset.Icc 1 (K₂ / c)
      let Upairs := (U ×ˢ U).filter (fun u => u.1 ≠ u.2 ∧ u.1 % d = u.2 % d)
      have hinj : ∀ p₁ ∈ Fc, ∀ p₂ ∈ Fc, (p₁.1 / c, p₁.2 / c) = (p₂.1 / c, p₂.2 / c) → p₁ = p₂ := by
        intro p₁ hp₁ p₂ hp₂ heq
        have hg1 := (Finset.mem_filter.mp hp₁).2
        have hg2 := (Finset.mem_filter.mp hp₂).2
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
        dsimp only at h1 h2
        have ha1 : c * (p₁.1 / c) = p₁.1 := Nat.mul_div_cancel' (hg1 ▸ Nat.gcd_dvd_left _ _)
        have ha2 : c * (p₂.1 / c) = p₂.1 := Nat.mul_div_cancel' (hg2 ▸ Nat.gcd_dvd_left _ _)
        have hb1 : c * (p₁.2 / c) = p₁.2 := Nat.mul_div_cancel' (hg1 ▸ Nat.gcd_dvd_right _ _)
        have hb2 : c * (p₂.2 / c) = p₂.2 := Nat.mul_div_cancel' (hg2 ▸ Nat.gcd_dvd_right _ _)
        exact Prod.ext (by rw [← ha1, ← ha2, h1]) (by rw [← hb1, ← hb2, h2])
      have hmaps : ∀ p ∈ Fc, (p.1 / c, p.2 / c) ∈ Upairs := by
        intro p hp
        obtain ⟨hpB, hgcd⟩ := Finset.mem_filter.mp hp
        obtain ⟨hprod, hne, _, hmod⟩ := Finset.mem_filter.mp hpB
        have hp1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).1
        have hp2 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hprod).2).1
        have hc1' : c ∣ p.1 := hgcd ▸ Nat.gcd_dvd_left p.1 p.2
        have hc2' : c ∣ p.2 := hgcd ▸ Nat.gcd_dvd_right p.1 p.2
        have hm1 : c * (p.1 / c) = p.1 := Nat.mul_div_cancel' hc1'
        have hm2 : c * (p.2 / c) = p.2 := Nat.mul_div_cancel' hc2'
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hc1') hc1, Nat.div_le_div_right hp1.2⟩,
           Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hc2') hc1, Nat.div_le_div_right hp2.2⟩⟩,
          fun h => hne (by dsimp only at h; rw [← hm1, ← hm2, h]), ?_⟩
        have h1 : (c * (p.1 / c)) % d = (c * (p.2 / c)) % d := by rw [hm1, hm2]; exact hmod
        exact Nat.ModEq.cancel_left_of_coprime hcd_cop.symm h1
      have hpt_sub : ∀ p ∈ Fc,
          (p.1.divisors.card : ℝ) ^ 2 * (p.2.divisors.card : ℝ) ^ 2 ≤
            (c.divisors.card : ℝ) ^ 4 *
              (((p.1 / c).divisors.card : ℝ) ^ 2 * ((p.2 / c).divisors.card : ℝ) ^ 2) := by
        intro p hp
        have hgcd := (Finset.mem_filter.mp hp).2
        have hm1 : c * (p.1 / c) = p.1 := Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left _ _)
        have hm2 : c * (p.2 / c) = p.2 := Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_right _ _)
        have hd1' : (p.1.divisors.card : ℝ) ≤ (c.divisors.card : ℝ) * ((p.1 / c).divisors.card : ℝ) := by
          conv_lhs => rw [← hm1]
          exact_mod_cast card_divisors_mul_le c (p.1 / c)
        have hd2' : (p.2.divisors.card : ℝ) ≤ (c.divisors.card : ℝ) * ((p.2 / c).divisors.card : ℝ) := by
          conv_lhs => rw [← hm2]
          exact_mod_cast card_divisors_mul_le c (p.2 / c)
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd1' 2
        have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd2' 2
        calc (p.1.divisors.card : ℝ) ^ 2 * (p.2.divisors.card : ℝ) ^ 2
            ≤ ((c.divisors.card : ℝ) * ((p.1 / c).divisors.card : ℝ)) ^ 2 *
              ((c.divisors.card : ℝ) * ((p.2 / c).divisors.card : ℝ)) ^ 2 :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (c.divisors.card : ℝ) ^ 4 *
              (((p.1 / c).divisors.card : ℝ) ^ 2 * ((p.2 / c).divisors.card : ℝ) ^ 2) := by ring
      have hsum_img :
          ∑ p ∈ Fc, (((p.1 / c).divisors.card : ℝ) ^ 2 * ((p.2 / c).divisors.card : ℝ) ^ 2) ≤
          ∑ u ∈ Upairs, ((u.1.divisors.card : ℝ) ^ 2 * (u.2.divisors.card : ℝ) ^ 2) := by
        rw [← Finset.sum_image (f := fun u : ℕ × ℕ => (u.1.divisors.card : ℝ) ^ 2 * (u.2.divisors.card : ℝ) ^ 2)
          (fun p₁ hp₁ p₂ hp₂ h => hinj p₁ hp₁ p₂ hp₂ h)]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
        exact hmaps p hp
      have hcard_u2 : ∀ u₁ ∈ U, (U.filter (fun u₂ => u₁ ≠ u₂ ∧ u₁ % d = u₂ % d)).card ≤ 2 * (K₂ / c / d) := by
        intro u₁ hu₁
        have hsub2 : U.filter (fun u₂ => u₁ ≠ u₂ ∧ u₁ % d = u₂ % d) ⊆
            (Finset.Icc 1 (K₂ / c / d)).image (fun j => u₁ + j * d) ∪
            (Finset.Icc 1 (K₂ / c / d)).image (fun j => u₁ - j * d) := by
          intro u₂ hu₂
          obtain ⟨hu2I, hne2, hmod2⟩ := Finset.mem_filter.mp hu₂
          have hu1_hi : u₁ ≤ K₂ / c := (Finset.mem_Icc.mp hu₁).2
          have hu2_hi : u₂ ≤ K₂ / c := (Finset.mem_Icc.mp hu2I).2
          by_cases hgt : u₁ < u₂
          · obtain ⟨j, hj⟩ : d ∣ u₂ - u₁ := (Nat.modEq_iff_dvd' hgt.le).mp hmod2
            have hj1 : 1 ≤ j := by
              rcases Nat.eq_zero_or_pos j with rfl | hp
              · omega
              · exact hp
            have hj_hi : j ≤ K₂ / c / d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by rw [mul_comm] at hj; omega)
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj_hi⟩, by rw [mul_comm] at hj; omega⟩)
          · have hlt : u₂ < u₁ := by omega
            obtain ⟨j, hj⟩ : d ∣ u₁ - u₂ := (Nat.modEq_iff_dvd' hlt.le).mp hmod2.symm
            have hj1 : 1 ≤ j := by
              rcases Nat.eq_zero_or_pos j with rfl | hp
              · omega
              · exact hp
            have hj_hi : j ≤ K₂ / c / d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by rw [mul_comm] at hj; omega)
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj_hi⟩, by rw [mul_comm] at hj; omega⟩)
        calc (U.filter (fun u₂ => u₁ ≠ u₂ ∧ u₁ % d = u₂ % d)).card
            ≤ ((Finset.Icc 1 (K₂ / c / d)).image (fun j => u₁ + j * d) ∪
               (Finset.Icc 1 (K₂ / c / d)).image (fun j => u₁ - j * d)).card := Finset.card_le_card hsub2
          _ ≤ ((Finset.Icc 1 (K₂ / c / d)).image (fun j => u₁ + j * d)).card +
              ((Finset.Icc 1 (K₂ / c / d)).image (fun j => u₁ - j * d)).card := Finset.card_union_le _ _
          _ ≤ (Finset.Icc 1 (K₂ / c / d)).card + (Finset.Icc 1 (K₂ / c / d)).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * (K₂ / c / d) := by rw [Nat.card_Icc]; omega
      have hUpairs_bd :
          ∑ u ∈ Upairs, ((u.1.divisors.card : ℝ) ^ 2 * (u.2.divisors.card : ℝ) ^ 2) ≤
            8 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 / (c : ℝ) ^ 2 := by
        -- AM-GM: `a^2 * b^2 ≤ (a^4 + b^4) / 2`, then symmetry `u.1 ↔ u.2`!
        have hamgm : ∀ u ∈ Upairs,
            (u.1.divisors.card : ℝ) ^ 2 * (u.2.divisors.card : ℝ) ^ 2 ≤
              ((u.1.divisors.card : ℝ) ^ 4 + (u.2.divisors.card : ℝ) ^ 4) / 2 := fun u _ => by
          have hsq : 0 ≤ ((u.1.divisors.card : ℝ) ^ 2 - (u.2.divisors.card : ℝ) ^ 2) ^ 2 := sq_nonneg _
          nlinarith only [hsq]
        have hsym : ∑ u ∈ Upairs, (u.2.divisors.card : ℝ) ^ 4 = ∑ u ∈ Upairs, (u.1.divisors.card : ℝ) ^ 4 := by
          refine Finset.sum_bij (fun u _ => (u.2, u.1)) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro u hu
            obtain ⟨hP, hne, hmod⟩ := Finset.mem_filter.mp hu
            obtain ⟨h1, h2⟩ := Finset.mem_product.mp hP
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hne.symm, hmod.symm⟩
          · intro u₁ _ u₂ _ h; obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h; exact Prod.ext h2 h1
          · intro v hv
            obtain ⟨hP, hne, hmod⟩ := Finset.mem_filter.mp hv
            obtain ⟨h1, h2⟩ := Finset.mem_product.mp hP
            exact ⟨(v.2, v.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hne.symm, hmod.symm⟩, rfl⟩
        have hsum_u1 : ∑ u ∈ Upairs, (u.1.divisors.card : ℝ) ^ 4 ≤
            (∑ u₁ ∈ U, (u₁.divisors.card : ℝ) ^ 4) * (2 * ((K₂ / c / d : ℕ) : ℝ)) := by
          have hrew : ∑ u ∈ Upairs, (u.1.divisors.card : ℝ) ^ 4 =
              ∑ u₁ ∈ U, (u₁.divisors.card : ℝ) ^ 4 *
                ((U.filter (fun u₂ => u₁ ≠ u₂ ∧ u₁ % d = u₂ % d)).card : ℝ) := by
            dsimp only [Upairs]
            rw [Finset.sum_filter, Finset.sum_product]
            refine Finset.sum_congr rfl fun u₁ _ => ?_
            rw [← Finset.sum_filter]
            dsimp only
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          rw [hrew, Finset.sum_mul]
          refine Finset.sum_le_sum fun u₁ hu₁ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) 4)
          exact_mod_cast hcard_u2 u₁ hu₁
        have hU_sum : ∑ u₁ ∈ U, (u₁.divisors.card : ℝ) ^ 4 ≤
            (2 * (K₁ : ℝ) / (c : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 := by
          by_cases hKc0 : K₂ / c = 0
          · have : U = ∅ := by dsimp only [U]; rw [hKc0]; exact Finset.Icc_eq_empty (by omega)
            rw [this, Finset.sum_empty]; positivity
          · have hKc1 : 1 ≤ K₂ / c := Nat.one_le_iff_ne_zero.mpr hKc0
            have hKcX : K₂ / c ≤ X := (Nat.div_le_self K₂ c).trans hK₂X
            have hlog_le : Real.log ((K₂ / c : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
              Real.log_le_log (by exact_mod_cast hKc1) (by exact_mod_cast hKcX)
            have hKc_le : ((K₂ / c : ℕ) : ℝ) ≤ 2 * (K₁ : ℝ) / (c : ℝ) :=
              (Nat.cast_div_le (α := ℝ)).trans (div_le_div_of_nonneg_right (by exact_mod_cast hK₂) (by positivity))
            have h1 := sum_divisors_card_pow_le 4 (K₂ / c) hKc1
            have hpow : (1 + Real.log ((K₂ / c : ℕ) : ℝ)) ^ (2 ^ 4) ≤ (1 + Real.log (X : ℝ)) ^ 16 :=
              pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hKc1 : (1 : ℝ) ≤ ((K₂ / c : ℕ) : ℝ))])
                (by linarith) 16
            exact h1.trans (mul_le_mul hKc_le hpow (by positivity) (by positivity))
        have hKcd_le : 2 * ((K₂ / c / d : ℕ) : ℝ) ≤ 4 * (K₁ : ℝ) / ((c : ℝ) * (D₁ : ℝ)) := by
          have h1 : ((K₂ / c : ℕ) : ℝ) ≤ 2 * (K₁ : ℝ) / (c : ℝ) :=
            (Nat.cast_div_le (α := ℝ)).trans (div_le_div_of_nonneg_right (by exact_mod_cast hK₂) (by positivity))
          have h2 : ((K₂ / c / d : ℕ) : ℝ) ≤ 2 * (K₁ : ℝ) / ((c : ℝ) * (D₁ : ℝ)) := by
            calc ((K₂ / c / d : ℕ) : ℝ) ≤ ((K₂ / c : ℕ) : ℝ) / (d : ℝ) := Nat.cast_div_le
              _ ≤ (2 * (K₁ : ℝ) / (c : ℝ)) / (D₁ : ℝ) :=
                  div_le_div₀ (by positivity) h1 hD₁_pos (by exact_mod_cast hd)
              _ = 2 * (K₁ : ℝ) / ((c : ℝ) * (D₁ : ℝ)) := by rw [div_div]
          linarith only [h2, show 2 * (2 * (K₁ : ℝ) / ((c : ℝ) * (D₁ : ℝ))) = 4 * (K₁ : ℝ) / ((c : ℝ) * (D₁ : ℝ)) by ring]
        calc ∑ u ∈ Upairs, ((u.1.divisors.card : ℝ) ^ 2 * (u.2.divisors.card : ℝ) ^ 2)
            ≤ ∑ u ∈ Upairs, ((u.1.divisors.card : ℝ) ^ 4 + (u.2.divisors.card : ℝ) ^ 4) / 2 := Finset.sum_le_sum hamgm
          _ = (∑ u ∈ Upairs, (u.1.divisors.card : ℝ) ^ 4 + ∑ u ∈ Upairs, (u.2.divisors.card : ℝ) ^ 4) / 2 := by
              rw [← Finset.sum_div, Finset.sum_add_distrib]
          _ = ∑ u ∈ Upairs, (u.1.divisors.card : ℝ) ^ 4 := by rw [hsym]; ring
          _ ≤ ((2 * (K₁ : ℝ) / (c : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16) * (4 * (K₁ : ℝ) / ((c : ℝ) * (D₁ : ℝ))) :=
              hsum_u1.trans (mul_le_mul hU_sum hKcd_le (by positivity) (by positivity))
          _ = 8 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 / (c : ℝ) ^ 2 := by
              field_simp [hc_pos.ne', hD₁_pos.ne']; ring
      calc ∑ p ∈ Fc, (p.1.divisors.card : ℝ) ^ 2 * (p.2.divisors.card : ℝ) ^ 2
          ≤ ∑ p ∈ Fc, (c.divisors.card : ℝ) ^ 4 *
              (((p.1 / c).divisors.card : ℝ) ^ 2 * ((p.2 / c).divisors.card : ℝ) ^ 2) := Finset.sum_le_sum hpt_sub
        _ = (c.divisors.card : ℝ) ^ 4 *
              ∑ p ∈ Fc, (((p.1 / c).divisors.card : ℝ) ^ 2 * ((p.2 / c).divisors.card : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
        _ ≤ (c.divisors.card : ℝ) ^ 4 *
              (8 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 / (c : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (hsum_img.trans hUpairs_bd) (by positivity)
        _ = 8 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 *
              ((c.divisors.card : ℝ) ^ 4 / (c : ℝ) ^ 2) := by ring
    · have hemp : BadK.filter (fun p => Nat.gcd p.1 p.2 = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hgcd
        have hp1_cop : p.1.Coprime d := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
        exact hcd_cop (hp1_cop.coprime_dvd_left (hgcd ▸ Nat.gcd_dvd_left p.1 p.2))
      rw [hemp, Finset.sum_empty]; positivity
  have hsum_c : ∑ c ∈ Finset.Icc P₀ K₂, (c.divisors.card : ℝ) ^ 4 / (c : ℝ) ^ 2 ≤
      (1 + Real.log (X : ℝ)) ^ 16 / (P₀ : ℝ) := by
    have hpt : ∀ c ∈ Finset.Icc P₀ K₂,
        (c.divisors.card : ℝ) ^ 4 / (c : ℝ) ^ 2 ≤ (1 / (P₀ : ℝ)) * ((c.divisors.card : ℝ) ^ 4 / (c : ℝ)) := by
      intro c hc
      have hc_ge : (P₀ : ℝ) ≤ (c : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hc).1
      have hc_pos : (0 : ℝ) < (c : ℝ) := lt_of_lt_of_le hP₀_pos hc_ge
      rw [sq, ← div_div, show (1 / (P₀ : ℝ)) * ((c.divisors.card : ℝ) ^ 4 / (c : ℝ)) =
        ((c.divisors.card : ℝ) ^ 4 / (c : ℝ)) / (P₀ : ℝ) by ring]
      exact div_le_div_of_nonneg_left (by positivity) hP₀_pos hc_ge
    calc ∑ c ∈ Finset.Icc P₀ K₂, (c.divisors.card : ℝ) ^ 4 / (c : ℝ) ^ 2
        ≤ ∑ c ∈ Finset.Icc P₀ K₂, (1 / (P₀ : ℝ)) * ((c.divisors.card : ℝ) ^ 4 / (c : ℝ)) := Finset.sum_le_sum hpt
      _ = (1 / (P₀ : ℝ)) * ∑ c ∈ Finset.Icc P₀ K₂, (c.divisors.card : ℝ) ^ 4 / (c : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (P₀ : ℝ)) * ∑ c ∈ Finset.Icc 1 X, (c.divisors.card : ℝ) ^ 4 / (c : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc hP₀ hK₂X) fun _ _ _ => by positivity)
            (by positivity)
      _ ≤ (1 / (P₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 :=
          mul_le_mul_of_nonneg_left (sum_divisors_pow_div_le 4 X hX) (by positivity)
      _ = (1 + Real.log (X : ℝ)) ^ 16 / (P₀ : ℝ) := by ring
  calc ∑ c ∈ Finset.Icc P₀ K₂, ∑ p ∈ BadK.filter (fun p => Nat.gcd p.1 p.2 = c),
          (p.1.divisors.card : ℝ) ^ 2 * (p.2.divisors.card : ℝ) ^ 2
      ≤ ∑ c ∈ Finset.Icc P₀ K₂, 8 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 *
          ((c.divisors.card : ℝ) ^ 4 / (c : ℝ) ^ 2) := Finset.sum_le_sum hper_c
    _ = 8 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 *
          ∑ c ∈ Finset.Icc P₀ K₂, (c.divisors.card : ℝ) ^ 4 / (c : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ 8 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 *
          ((1 + Real.log (X : ℝ)) ^ 16 / (P₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_c (by positivity)
    _ = 8 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 32 / (P₀ : ℝ) := by ring

/-- Helper: count of `k₂ ∈ Icc K₁ K₂` with `k₂ ≠ k₁` and `k₂ % d = k₁ % d` is `≤ 2 * K₁ / d`
whenever `1 ≤ d ≤ K₁` and `K₂ ≤ 2 * K₁`. -/
private theorem card_k2_mod_eq_le {K₁ K₂ d : ℕ} (hK₂ : K₂ ≤ 2 * K₁) (hd1 : 1 ≤ d) (hdK : d ≤ K₁) (k₁ : ℕ) :
    ((Finset.Icc K₁ K₂).filter (fun k₂ => k₁ ≠ k₂ ∧ k₁ % d = k₂ % d)).card ≤ 2 * K₁ / d := by
  set S := (Finset.Icc K₁ K₂).filter (fun k₂ => k₁ ≠ k₂ ∧ k₁ % d = k₂ % d)
  by_cases hne : S.Nonempty
  · obtain ⟨m₀, hm₀, hmin⟩ := S.exists_min_image id hne
    have hsub : S ⊆ (Finset.range (K₁ / d + 1)).image (fun j => m₀ + j * d) := by
      intro m hm
      have hle0 : m₀ ≤ m := hmin m hm
      have hmod : m % d = m₀ % d := (Finset.mem_filter.mp hm).2.2.symm.trans (Finset.mem_filter.mp hm₀).2.2
      obtain ⟨j, hj⟩ : d ∣ m - m₀ := (Nat.modEq_iff_dvd' hle0).mp hmod.symm
      have hm_eq : m = m₀ + j * d := by rw [mul_comm] at hj; omega
      have hm_hi : m ≤ 2 * K₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2.trans hK₂
      have hm0_lo : K₁ ≤ m₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₀).1).1
      have hj_le : j ≤ K₁ / d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by omega)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le), hm_eq.symm⟩
    have h1 : S.card ≤ K₁ / d + 1 := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have h2 : 1 ≤ K₁ / d := Nat.div_pos hdK (by omega)
    have h3 : K₁ / d + K₁ / d ≤ 2 * K₁ / d := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < d), add_mul]
      have := Nat.div_mul_le_self K₁ d; omega
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

set_option maxHeartbeats 800000 in
/-- Zero-`X^η` bound on the `P₀ ≤ gcd(k₁, k₂)` (`k₁ ≠ k₂`) part of `stage1S1Bfi` for `‖β k‖ ≤ τ(k)^2`:
`≤ 128 * (M₁ K₁² / D₁) * (1 + log (7 X))^8192 / √P₀`! -/
theorem stage1S1_badCk_rough_bound {a : ℤ} {M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ P₀ X : ℕ}
    (hM₁ : 1 ≤ M₁) (hM : M₁ ≤ M₂)
    (hK₁ : 1 ≤ K₁) (hK₂ : K₂ ≤ 2 * K₁)
    (hMK_hi : M₂ * K₂ ≤ X)
    (hD₁ : 1 ≤ D₁) (hD : D₁ ≤ D₂) (hD₂ : D₂ ≤ 2 * D₁)
    (hD₂_le_K₁ : D₂ ≤ K₁) (hD₂_le_3M₁ : D₂ ≤ 3 * M₁)
    (ha_lt_K₁ : a.natAbs < K₁) (hP₀ : 1 ≤ P₀) (hX1 : 1 ≤ X)
    {β : ℕ → ℂ} {γr : ℕ → ℝ}
    (hβ_tau : ∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ (k.divisors.card : ℝ) ^ 2)
    (hγr : ∀ r, |γr r| ≤ 1)
    (Dset Rset : Finset ℕ)
    (hDsub : Dset ⊆ (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs)) :
    ‖∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
      ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
        ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
          if k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
            β k₁ * starRingEnd ℂ (β k₂) *
              ∑ m ∈ Finset.Icc 1 (3 * M₁),
                if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                   (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
                  dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0
          else 0‖ ≤
      128 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (1 + Real.log (7 * (X : ℝ))) ^ (2 ^ 13) / Real.sqrt (P₀ : ℝ) := by
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by positivity
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by positivity
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by positivity
  have hP₀_pos : (0 : ℝ) < (P₀ : ℝ) := by positivity
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlog7X_nn : 0 ≤ Real.log (7 * (X : ℝ)) := by
    have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
    exact Real.log_nonneg (by linarith only [hX1R])
  by_cases hK : K₁ ≤ K₂
  swap
  · have hemp : Finset.Icc K₁ K₂ = ∅ := Finset.Icc_eq_empty hK
    have h0 : (∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
      ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
        ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
          if k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
            β k₁ * starRingEnd ℂ (β k₂) *
              ∑ m ∈ Finset.Icc 1 (3 * M₁),
                if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                   (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
                  dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0
          else 0) = 0 := by simp [hemp]
    rw [h0, norm_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity))
      (pow_nonneg (by linarith only [hlog7X_nn]) _)) (Real.sqrt_nonneg _)
  have hphi1 : ∀ m : ℕ, ‖dispPhiS ((m : ℝ) / (M₁ : ℝ))‖ ≤ 1 := fun m => by
    change ‖(dispPhi ((m : ℝ) / (M₁ : ℝ)) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dispPhi_nonneg _)]
    exact dispPhi_le_one _
  -- Build the finite index set `Ω` of active 4-tuples `(d, k₁, k₂, m)`!
  let Ω : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((Dset ×ˢ Finset.Icc K₁ K₂) ×ˢ (Finset.Icc K₁ K₂ ×ˢ Finset.Icc 1 (3 * M₁))).filter fun q =>
      q.1.2.Coprime q.1.1 ∧ q.2.1.Coprime q.1.1 ∧
      q.1.2 ≠ q.2.1 ∧ P₀ ≤ Nat.gcd q.1.2 q.2.1 ∧ q.1.2 % q.1.1 = q.2.1 % q.1.1 ∧
      ((q.1.1 : ℤ) ∣ (((q.2.2 * q.1.2 : ℕ) : ℤ) - a))
  let w : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ := fun q =>
    (q.1.2.divisors.card : ℝ) ^ 2 * (q.2.1.divisors.card : ℝ) ^ 2 *
      ((((q.2.2 * q.1.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) *
      ((((q.2.2 * q.2.1 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ)
  -- Step 1: Bound the norm by `∑ q ∈ Ω, w q`!
  have hnorm_le_Ω :
      ‖∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
            if k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
              β k₁ * starRingEnd ℂ (β k₂) *
                ∑ m ∈ Finset.Icc 1 (3 * M₁),
                  if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                     (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
                    dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0
            else 0‖ ≤ ∑ q ∈ Ω, w q := by
    have hper_d (d : ℕ) (hd : d ∈ Dset) :
        ‖∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
              if k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
                β k₁ * starRingEnd ℂ (β k₂) *
                  ∑ m ∈ Finset.Icc 1 (3 * M₁),
                    if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                       (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
                      dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0
              else 0‖ ≤
        ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
          if k₁.Coprime d ∧ k₂.Coprime d ∧ k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d ∧
             ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) then w ((d, k₁), (k₂, m)) else 0 := by
      refine le_trans (b := ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
              if k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
                (k₁.divisors.card : ℝ) ^ 2 * (k₂.divisors.card : ℝ) ^ 2 *
                  ∑ m ∈ Finset.Icc 1 (3 * M₁),
                    if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                       (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then (1 : ℝ) else 0
              else 0) ?_ ?_
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have hγ1 : |γr r₁| * |γr r₂| ≤ 1 := (mul_le_mul (hγr r₁) (hγr r₂) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        refine (mul_le_of_le_one_left (norm_nonneg _) hγ1).trans ?_
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ hk₂ => ?_)
        split_ifs
        · rw [norm_mul, norm_mul, RCLike.norm_conj]
          refine mul_le_mul
            (mul_le_mul (hβ_tau k₁ (Finset.mem_filter.mp hk₁).1) (hβ_tau k₂ (Finset.mem_filter.mp hk₂).1)
              (norm_nonneg _) (by positivity))
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
              split_ifs
              · exact hphi1 m
              · rw [norm_zero]))
            (norm_nonneg _) (by positivity)
        · rw [norm_zero]
      -- Move `r₁, r₂` inside `(k₁, k₂, m)` and bound `∑ r₁, r₂ 1_{d r₁ ∣ m k₁ - a ∧ d r₂ ∣ m k₂ - a}` by `τ(|m k₁ - a|) τ(|m k₂ - a|)`!
      have hswap :
          (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
            ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
              ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
                if k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
                  (k₁.divisors.card : ℝ) ^ 2 * (k₂.divisors.card : ℝ) ^ 2 *
                    ∑ m ∈ Finset.Icc 1 (3 * M₁),
                      if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                         (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then (1 : ℝ) else 0
                else 0) =
          ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
            if k₁.Coprime d ∧ k₂.Coprime d ∧ k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
              (k₁.divisors.card : ℝ) ^ 2 * (k₂.divisors.card : ℝ) ^ 2 *
                ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
                  if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                     (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then (1 : ℝ) else 0
            else 0 := by
        have hflt : ∀ r₁ r₂,
            (∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
              ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
                if k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
                  (k₁.divisors.card : ℝ) ^ 2 * (k₂.divisors.card : ℝ) ^ 2 *
                    ∑ m ∈ Finset.Icc 1 (3 * M₁),
                      if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                         (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then (1 : ℝ) else 0
                else 0) =
            ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
              if k₁.Coprime d ∧ k₂.Coprime d ∧ k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
                (k₁.divisors.card : ℝ) ^ 2 * (k₂.divisors.card : ℝ) ^ 2 *
                  (if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                      (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then (1 : ℝ) else 0)
              else 0 := fun r₁ r₂ => by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          by_cases hk1 : k₁.Coprime d
          · rw [ite_eq_left hk1, Finset.sum_filter]
            refine Finset.sum_congr rfl fun k₂ _ => ?_
            by_cases hk2 : k₂.Coprime d
            · rw [ite_eq_left hk2]
              by_cases hc : k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d
              · rw [ite_eq_left hc, Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ => (ite_eq_left ⟨hk1, hk2, hc⟩).symm
              · rw [ite_eq_right hc]; symm
                exact Finset.sum_eq_zero fun m _ => ite_eq_right fun h => hc h.2.2
            · rw [ite_eq_right hk2]; symm
              exact Finset.sum_eq_zero fun m _ => ite_eq_right fun h => hk2 h.2.1
          · rw [ite_eq_right hk1]; symm
            exact Finset.sum_eq_zero fun k₂ _ => Finset.sum_eq_zero fun m _ => ite_eq_right fun h => hk1 h.1
        simp_rw [hflt]
        have s2 (r₁ : ℕ) :
            (∑ r₂ ∈ Rset, ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
              if k₁.Coprime d ∧ k₂.Coprime d ∧ k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
                (k₁.divisors.card : ℝ) ^ 2 * (k₂.divisors.card : ℝ) ^ 2 *
                  (if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                      (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then (1 : ℝ) else 0)
              else 0) =
            ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
              ∑ r₂ ∈ Rset,
                if k₁.Coprime d ∧ k₂.Coprime d ∧ k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
                  (k₁.divisors.card : ℝ) ^ 2 * (k₂.divisors.card : ℝ) ^ 2 *
                    (if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                        (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then (1 : ℝ) else 0)
                else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        simp_rw [s2]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₂ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hc : k₁.Coprime d ∧ k₂.Coprime d ∧ k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d
        · rw [ite_eq_left hc]; simp_rw [ite_eq_left hc, ← Finset.mul_sum]
        · rw [ite_eq_right hc]; simp_rw [ite_eq_right hc, Finset.sum_const_zero]
      rw [hswap]
      refine Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun k₂ hk₂ => Finset.sum_le_sum fun m hm => ?_
      by_cases hc : k₁.Coprime d ∧ k₂.Coprime d ∧ k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d
      · rw [ite_eq_left hc]
        by_cases hdvd : (d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)
        · rw [ite_eq_left ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, hdvd⟩]
          dsimp only [w]
          rw [mul_assoc ((k₁.divisors.card : ℝ) ^ 2 * (k₂.divisors.card : ℝ) ^ 2)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hne1 : (((m * k₁ : ℕ) : ℤ) - a).natAbs ≠ 0 := by
            have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hm).1
            have : a.natAbs < m * k₁ := lt_of_lt_of_le ha_lt_K₁ (by nlinarith)
            omega
          have hne2 : (((m * k₂ : ℕ) : ℤ) - a).natAbs ≠ 0 := by
            have := (Finset.mem_Icc.mp hk₂).1; have := (Finset.mem_Icc.mp hm).1
            have : a.natAbs < m * k₂ := lt_of_lt_of_le ha_lt_K₁ (by nlinarith)
            omega
          set N₁ := (((m * k₁ : ℕ) : ℤ) - a).natAbs
          set N₂ := (((m * k₂ : ℕ) : ℤ) - a).natAbs
          calc (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
                if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                   (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then (1 : ℝ) else 0)
              ≤ ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
                  (if r₁ ∈ N₁.divisors then (1 : ℝ) else 0) * (if r₂ ∈ N₂.divisors then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ => ?_
                by_cases h12 : (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                    (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a))
                · have h1 : r₁ ∈ N₁.divisors := Nat.mem_divisors.mpr
                    ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left r₁ d)) h12.1)), hne1⟩
                  have h2 : r₂ ∈ N₂.divisors := Nat.mem_divisors.mpr
                    ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left r₂ d)) h12.2)), hne2⟩
                  rw [ite_eq_left h12, ite_eq_left h1, ite_eq_left h2, mul_one]
                · rw [ite_eq_right h12]; positivity
            _ = (∑ r₁ ∈ Rset, if r₁ ∈ N₁.divisors then (1 : ℝ) else 0) *
                (∑ r₂ ∈ Rset, if r₂ ∈ N₂.divisors then (1 : ℝ) else 0) := by
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            _ ≤ (N₁.divisors.card : ℝ) * (N₂.divisors.card : ℝ) := by
                have hleS : ∀ N : ℕ, (∑ r ∈ Rset, if r ∈ N.divisors then (1 : ℝ) else 0) ≤ (N.divisors.card : ℝ) := fun N => by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                  exact_mod_cast Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
                exact mul_le_mul (hleS N₁) (hleS N₂) (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)
        · rw [ite_eq_right (fun h => hdvd h.2.2.2.2.2)]
          have h0 : ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
              (if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                  (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun r₂ _ => ite_eq_right fun h =>
              hdvd (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right d r₁)) h.1)
          rw [h0, mul_zero]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)]
    calc _ ≤ ∑ d ∈ Dset, ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
            if k₁.Coprime d ∧ k₂.Coprime d ∧ k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d ∧
               ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) then w ((d, k₁), (k₂, m)) else 0 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hper_d)
      _ = ∑ q ∈ Ω, w q := by
          dsimp only [Ω]; rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.sum_product]
  -- Step 2: Factor 1 — `#Ω ≤ 384 * (M₁ K₁² / D₁) / P₀`!
  have hΩ_card : (Ω.card : ℝ) ≤ 384 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (P₀ : ℝ) := by
    have hD_card : (Dset.card : ℝ) ≤ 2 * (D₁ : ℝ) := by
      have h1 : Dset.card ≤ (Finset.Icc D₁ D₂).card :=
        Finset.card_le_card (hDsub.trans (Finset.filter_subset _ _))
      rw [Nat.card_Icc] at h1; exact_mod_cast h1.trans (by omega : D₂ + 1 - D₁ ≤ 2 * D₁)
    have hcard_eq : (Ω.card : ℝ) = ∑ d ∈ Dset,
        ∑ p ∈ (((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d)) ×ˢ
                ((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d))).filter
                (fun p => p.1 ≠ p.2 ∧ P₀ ≤ Nat.gcd p.1 p.2 ∧ p.1 % d = p.2 % d),
          (((Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (d : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a))).card : ℝ) := by
      have h1 : (Ω.card : ℝ) = ∑ q ∈ Ω, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1]; dsimp only [Ω]
      rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_filter, Finset.sum_product, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_product]
      by_cases hk1 : k₁.Coprime d
      · rw [ite_eq_left hk1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        by_cases hk2 : k₂.Coprime d
        · rw [ite_eq_left hk2]
          by_cases hc : k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d
          · rw [ite_eq_left hc, ← Finset.sum_filter]
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext m; simp only [Finset.mem_filter]; tauto
          · rw [ite_eq_right hc]
            exact Finset.sum_eq_zero fun m _ => ite_eq_right fun h => hc ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
        · rw [ite_eq_right hk2]
          exact Finset.sum_eq_zero fun m _ => ite_eq_right fun h => hk2 h.2.1
      · rw [ite_eq_right hk1]
        exact Finset.sum_eq_zero fun k₂ _ => Finset.sum_eq_zero fun m _ => ite_eq_right fun h => hk1 h.1
    rw [hcard_eq]
    have hper_d (d : ℕ) (hd : d ∈ Dset) :
        (∑ p ∈ (((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d)) ×ˢ
                ((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d))).filter
                (fun p => p.1 ≠ p.2 ∧ P₀ ≤ Nat.gcd p.1 p.2 ∧ p.1 % d = p.2 % d),
          (((Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (d : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a))).card : ℝ)) ≤
        (32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (P₀ : ℝ))) * (6 * (M₁ : ℝ) / (D₁ : ℝ)) := by
      have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hDsub hd)).1
      have hd1 : 1 ≤ d := hD₁.trans hdI.1
      have hbad := card_badK_le_bfi hK₁ hK₂ hD₁ hdI.1 hP₀
      have hm_bd : ∀ p ∈ (((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d)) ×ˢ
          ((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d))).filter
          (fun p => p.1 ≠ p.2 ∧ P₀ ≤ Nat.gcd p.1 p.2 ∧ p.1 % d = p.2 % d),
          (((Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (d : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a))).card : ℝ) ≤
            6 * (M₁ : ℝ) / (D₁ : ℝ) := by
        intro p hp
        have hp1_cop : p.1.Coprime d := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
        have h1 : ((Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (d : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a))).card ≤ 3 * M₁ / d + 1 :=
          card_Icc_mul_dvd_sub_le hd1 hp1_cop
        have h1R : (((Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (d : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a))).card : ℝ) ≤
            ((3 * M₁ / d : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        have hdiv : ((3 * M₁ / d : ℕ) : ℝ) ≤ 3 * (M₁ : ℝ) / (D₁ : ℝ) := by
          have hc : ((3 * M₁ / d : ℕ) : ℝ) ≤ (3 * (M₁ : ℝ)) / (d : ℝ) := by
            simpa [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_div_le (α := ℝ) (m := 3 * M₁) (n := d))
          exact hc.trans (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 3 * (M₁ : ℝ)) hD₁_pos
            (by exact_mod_cast hdI.1 : (D₁ : ℝ) ≤ (d : ℝ)))
        have hone : (1 : ℝ) ≤ 3 * (M₁ : ℝ) / (D₁ : ℝ) := by
          rw [one_le_div hD₁_pos]; exact_mod_cast hD.trans hD₂_le_3M₁
        linarith only [h1R, hdiv, hone, show 3 * (M₁ : ℝ) / (D₁ : ℝ) + 3 * (M₁ : ℝ) / (D₁ : ℝ) = 6 * (M₁ : ℝ) / (D₁ : ℝ) by ring]
      calc _ ≤ ∑ _p ∈ (((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d)) ×ˢ
                ((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d))).filter
                (fun p => p.1 ≠ p.2 ∧ P₀ ≤ Nat.gcd p.1 p.2 ∧ p.1 % d = p.2 % d),
              (6 * (M₁ : ℝ) / (D₁ : ℝ)) := Finset.sum_le_sum hm_bd
        _ = (((((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d)) ×ˢ
                ((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d))).filter
                (fun p => p.1 ≠ p.2 ∧ P₀ ≤ Nat.gcd p.1 p.2 ∧ p.1 % d = p.2 % d)).card : ℝ) *
              (6 * (M₁ : ℝ) / (D₁ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (P₀ : ℝ))) * (6 * (M₁ : ℝ) / (D₁ : ℝ)) :=
            mul_le_mul_of_nonneg_right hbad (by positivity)
    calc _ ≤ ∑ _d ∈ Dset, (32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (P₀ : ℝ))) * (6 * (M₁ : ℝ) / (D₁ : ℝ)) :=
          Finset.sum_le_sum hper_d
      _ = (Dset.card : ℝ) * ((32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (P₀ : ℝ))) * (6 * (M₁ : ℝ) / (D₁ : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (D₁ : ℝ)) * ((32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (P₀ : ℝ))) * (6 * (M₁ : ℝ) / (D₁ : ℝ))) :=
          mul_le_mul_of_nonneg_right hD_card (by positivity)
      _ = 384 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (P₀ : ℝ) := by
          field_simp [hD₁_pos.ne', hP₀_pos.ne']; ring
  -- Step 3: Factor 2 — `∑ q ∈ Ω, (w q)^2 ≤ 26 * (M₁ K₁² / D₁) * (1 + log (7 X))^(2^14)`!
  have hΩ_sq : ∑ q ∈ Ω, (w q) ^ 2 ≤
      26 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (1 + Real.log (7 * (X : ℝ))) ^ (2 ^ 14) := by
    let F₁ : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ := fun q =>
      (q.1.2.divisors.card : ℝ) ^ 8 * ((((q.2.2 * q.1.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4
    let F₂ : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ := fun q =>
      (q.2.1.divisors.card : ℝ) ^ 8 * ((((q.2.2 * q.2.1 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4
    have hamgm : ∀ q ∈ Ω, (w q) ^ 2 ≤ (F₁ q + F₂ q) / 2 := fun q _ => by
      dsimp only [w, F₁, F₂]
      set x := (q.1.2.divisors.card : ℝ) ^ 4 * ((((q.2.2 * q.1.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2
      set y := (q.2.1.divisors.card : ℝ) ^ 4 * ((((q.2.2 * q.2.1 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2
      have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg _
      have heq1 : ((q.1.2.divisors.card : ℝ) ^ 2 * (q.2.1.divisors.card : ℝ) ^ 2 *
          ((((q.2.2 * q.1.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) *
          ((((q.2.2 * q.2.1 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ)) ^ 2 = x * y := by dsimp only [x, y]; ring
      have heq2 : (q.1.2.divisors.card : ℝ) ^ 8 * ((((q.2.2 * q.1.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4 = x ^ 2 := by
        dsimp only [x]; ring
      have heq3 : (q.2.1.divisors.card : ℝ) ^ 8 * ((((q.2.2 * q.2.1 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4 = y ^ 2 := by
        dsimp only [y]; ring
      rw [heq1, heq2, heq3]; nlinarith only [hsq]
    have hsym : ∑ q ∈ Ω, F₂ q = ∑ q ∈ Ω, F₁ q := by
      refine Finset.sum_bij (fun q _ => ((q.1.1, q.2.1), (q.1.2, q.2.2))) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro q hq
        obtain ⟨hP, hcop1, hcop2, hne, hgcd, hmod, hdvd1⟩ := Finset.mem_filter.mp hq
        obtain ⟨hP1, hP2⟩ := Finset.mem_product.mp hP
        obtain ⟨hd, hk1⟩ := Finset.mem_product.mp hP1
        obtain ⟨hk2, hm⟩ := Finset.mem_product.mp hP2
        have hdvd2 : (q.1.1 : ℤ) ∣ (((q.2.2 * q.2.1 : ℕ) : ℤ) - a) := by
          have h1 : ((q.1.2 : ℤ) ≡ (q.2.1 : ℤ) [ZMOD (q.1.1 : ℤ)]) := Int.natCast_modEq_iff.mpr hmod
          have h2 : (q.1.1 : ℤ) ∣ (q.2.1 : ℤ) - (q.1.2 : ℤ) := Int.modEq_iff_dvd.mp h1
          have h3 : (q.1.1 : ℤ) ∣ (q.2.2 : ℤ) * ((q.2.1 : ℤ) - (q.1.2 : ℤ)) := dvd_mul_of_dvd_right h2 _
          have heq : (((q.2.2 * q.2.1 : ℕ) : ℤ) - a) = (((q.2.2 * q.1.2 : ℕ) : ℤ) - a) + (q.2.2 : ℤ) * ((q.2.1 : ℤ) - (q.1.2 : ℤ)) := by
            push_cast; ring
          rw [heq]; exact dvd_add hdvd1 h3
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hd, hk2⟩, Finset.mem_product.mpr ⟨hk1, hm⟩⟩,
          hcop2, hcop1, hne.symm, by rwa [Nat.gcd_comm], hmod.symm, hdvd2⟩
      · intro q₁ _ q₂ _ h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
        obtain ⟨hd, hk2⟩ := Prod.ext_iff.mp h1
        obtain ⟨hk1, hm⟩ := Prod.ext_iff.mp h2
        exact Prod.ext (Prod.ext hd hk1) (Prod.ext hk2 hm)
      · intro r hr
        obtain ⟨hP, hcop1, hcop2, hne, hgcd, hmod, hdvd1⟩ := Finset.mem_filter.mp hr
        obtain ⟨hP1, hP2⟩ := Finset.mem_product.mp hP
        obtain ⟨hd, hk1⟩ := Finset.mem_product.mp hP1
        obtain ⟨hk2, hm⟩ := Finset.mem_product.mp hP2
        have hdvd2 : (r.1.1 : ℤ) ∣ (((r.2.2 * r.2.1 : ℕ) : ℤ) - a) := by
          have h1 : ((r.1.2 : ℤ) ≡ (r.2.1 : ℤ) [ZMOD (r.1.1 : ℤ)]) := Int.natCast_modEq_iff.mpr hmod
          have h2 : (r.1.1 : ℤ) ∣ (r.2.1 : ℤ) - (r.1.2 : ℤ) := Int.modEq_iff_dvd.mp h1
          have h3 : (r.1.1 : ℤ) ∣ (r.2.2 : ℤ) * ((r.2.1 : ℤ) - (r.1.2 : ℤ)) := dvd_mul_of_dvd_right h2 _
          have heq : (((r.2.2 * r.2.1 : ℕ) : ℤ) - a) = (((r.2.2 * r.1.2 : ℕ) : ℤ) - a) + (r.2.2 : ℤ) * ((r.2.1 : ℤ) - (r.1.2 : ℤ)) := by
            push_cast; ring
          rw [heq]; exact dvd_add hdvd1 h3
        refine ⟨((r.1.1, r.2.1), (r.1.2, r.2.2)),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hd, hk2⟩, Finset.mem_product.mpr ⟨hk1, hm⟩⟩,
            hcop2, hcop1, hne.symm, by rwa [Nat.gcd_comm], hmod.symm, hdvd2⟩, rfl⟩
    have hF1_le : ∑ q ∈ Ω, F₁ q ≤
        (2 * (K₁ : ℝ) / (D₁ : ℝ)) *
          ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
            (k₁.divisors.card : ℝ) ^ 8 * ((((m * k₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 5 := by
      have hdrop : ∑ q ∈ Ω, F₁ q ≤
          ∑ d ∈ Dset, ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
            if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) then
              (2 * (K₁ : ℝ) / (D₁ : ℝ)) *
                ((k₁.divisors.card : ℝ) ^ 8 * ((((m * k₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4)
            else 0 := by
        dsimp only [Ω]
        rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
        refine Finset.sum_le_sum fun d hd => ?_
        have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hDsub hd)).1
        have hd1 : 1 ≤ d := hD₁.trans hdI.1
        have hdK : d ≤ K₁ := hdI.2.trans hD₂_le_K₁
        refine Finset.sum_le_sum fun k₁ _ => ?_
        rw [Finset.sum_product, Finset.sum_comm]
        refine Finset.sum_le_sum fun m _ => ?_
        by_cases hdvd : (d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)
        · rw [ite_eq_left hdvd]
          have hpt : ∀ k₂ ∈ Finset.Icc K₁ K₂,
              (if k₁.Coprime d ∧ k₂.Coprime d ∧ k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d ∧
                  ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) then F₁ ((d, k₁), (k₂, m)) else 0) ≤
              if k₁ ≠ k₂ ∧ k₁ % d = k₂ % d then
                (k₁.divisors.card : ℝ) ^ 8 * ((((m * k₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4
              else 0 := fun k₂ _ => by
            dsimp only [F₁]; split_ifs with h1 h2
            · exact le_rfl
            · exact absurd ⟨h1.2.2.1, h1.2.2.2.2.1⟩ h2
            · positivity
            · exact le_rfl
          calc _ ≤ ∑ k₂ ∈ Finset.Icc K₁ K₂, if k₁ ≠ k₂ ∧ k₁ % d = k₂ % d then
                  (k₁.divisors.card : ℝ) ^ 8 * ((((m * k₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4 else 0 :=
                Finset.sum_le_sum hpt
            _ = (((Finset.Icc K₁ K₂).filter (fun k₂ => k₁ ≠ k₂ ∧ k₁ % d = k₂ % d)).card : ℝ) *
                  ((k₁.divisors.card : ℝ) ^ 8 * ((((m * k₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * (K₁ : ℝ) / (D₁ : ℝ)) *
                  ((k₁.divisors.card : ℝ) ^ 8 * ((((m * k₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hc : (((Finset.Icc K₁ K₂).filter (fun k₂ => k₁ ≠ k₂ ∧ k₁ % d = k₂ % d)).card : ℝ) ≤
                    ((2 * K₁ / d : ℕ) : ℝ) := by exact_mod_cast card_k2_mod_eq_le hK₂ hd1 hdK k₁
                exact hc.trans ((Nat.cast_div_le (α := ℝ)).trans
                  (by push_cast; exact div_le_div_of_nonneg_left (by positivity) hD₁_pos (by exact_mod_cast hdI.1)))
        · rw [ite_eq_right hdvd]
          have h0 : ∑ k₂ ∈ Finset.Icc K₁ K₂,
              (if k₁.Coprime d ∧ k₂.Coprime d ∧ k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d ∧
                  ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) then F₁ ((d, k₁), (k₂, m)) else 0) = 0 :=
            Finset.sum_eq_zero fun k₂ _ => ite_eq_right fun h => hdvd h.2.2.2.2.2
          rw [h0]
      refine hdrop.trans ?_
      -- Swap `d` inside `(k₁, m)`!
      have hsw : (∑ d ∈ Dset, ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
            if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) then
              (2 * (K₁ : ℝ) / (D₁ : ℝ)) *
                ((k₁.divisors.card : ℝ) ^ 8 * ((((m * k₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4)
            else 0) =
          (2 * (K₁ : ℝ) / (D₁ : ℝ)) *
            ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
              ((Dset.filter (fun d : ℕ => (d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a))).card : ℝ) *
                ((k₁.divisors.card : ℝ) ^ 8 * ((((m * k₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hsw]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun m hm => ?_) (by positivity)
      set N := (((m * k₁ : ℕ) : ℤ) - a).natAbs
      have hne0 : N ≠ 0 := by
        have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hm).1
        have : a.natAbs < m * k₁ := lt_of_lt_of_le ha_lt_K₁ (by nlinarith)
        dsimp only [N]; omega
      have hsubD : Dset.filter (fun d : ℕ => (d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ⊆ N.divisors := fun d hd =>
        Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Finset.mem_filter.mp hd).2), hne0⟩
      have hcD : ((Dset.filter (fun d : ℕ => (d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a))).card : ℝ) ≤ (N.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubD
      calc ((Dset.filter (fun d : ℕ => (d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a))).card : ℝ) *
              ((k₁.divisors.card : ℝ) ^ 8 * (N.divisors.card : ℝ) ^ 4)
          ≤ (N.divisors.card : ℝ) * ((k₁.divisors.card : ℝ) ^ 8 * (N.divisors.card : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_right hcD (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 8) (pow_nonneg (Nat.cast_nonneg _) 4))
        _ = (k₁.divisors.card : ℝ) ^ 8 * (N.divisors.card : ℝ) ^ 5 := by ring
    -- Group `(k₁, m)` by `n = m * k₁ ∈ Icc K₁ (6 * M₁ * K₁)`!
    have hkm_sum :
        ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
          (k₁.divisors.card : ℝ) ^ 8 * ((((m * k₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 5 ≤
        13 * (M₁ : ℝ) * (K₁ : ℝ) * (1 + Real.log (7 * (X : ℝ))) ^ (2 ^ 14) := by
      rw [← Finset.sum_product']
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc K₁ (6 * M₁ * K₁))
        (g := fun p : ℕ × ℕ => p.2 * p.1)
        (fun p hp => by
          obtain ⟨hk, hm⟩ := Finset.mem_product.mp hp
          have hkI := Finset.mem_Icc.mp hk; have hmI := Finset.mem_Icc.mp hm
          refine Finset.mem_Icc.mpr ⟨hkI.1.trans (Nat.le_mul_of_pos_left p.1 hmI.1), ?_⟩
          calc p.2 * p.1 ≤ (3 * M₁) * (2 * K₁) := Nat.mul_le_mul hmI.2 (hkI.2.trans hK₂)
            _ = 6 * M₁ * K₁ := by ring)]
      have hfib : ∀ n ∈ Finset.Icc K₁ (6 * M₁ * K₁),
          ∑ p ∈ (Finset.Icc K₁ K₂ ×ˢ Finset.Icc 1 (3 * M₁)).filter (fun p => p.2 * p.1 = n),
              (p.1.divisors.card : ℝ) ^ 8 * ((((p.2 * p.1 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 5 ≤
            (n.divisors.card : ℝ) ^ 14 + ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 14 := by
        intro n hn
        have hn1 : 1 ≤ n := hK₁.trans (Finset.mem_Icc.mp hn).1
        set Fn := (Finset.Icc K₁ K₂ ×ˢ Finset.Icc 1 (3 * M₁)).filter (fun p => p.2 * p.1 = n)
        have hFn_card : (Fn.card : ℝ) ≤ (n.divisors.card : ℝ) := by
          have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1) (Fn : Set (ℕ × ℕ)) := fun p₁ hp₁ p₂ hp₂ h1 => by
            have he1 := (Finset.mem_filter.mp hp₁).2; have he2 := (Finset.mem_filter.mp hp₂).2
            have hp1_pos : 0 < p₁.1 := hK₁.trans (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).1
            dsimp only at h1
            rw [← h1] at he2
            exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_right hp1_pos (he1.trans he2.symm))
          have himg : Fn.image (fun p : ℕ × ℕ => p.1) ⊆ n.divisors := fun d hd => by
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
            exact Nat.mem_divisors.mpr ⟨⟨p.2, by linarith [(Finset.mem_filter.mp hp).2, mul_comm p.1 p.2]⟩, by omega⟩
          exact_mod_cast (by rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card himg : Fn.card ≤ n.divisors.card)
        have hterm : ∀ p ∈ Fn,
            (p.1.divisors.card : ℝ) ^ 8 * ((((p.2 * p.1 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 5 ≤
              (n.divisors.card : ℝ) ^ 8 * ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 5 := by
          intro p hp
          have heq := (Finset.mem_filter.mp hp).2
          rw [heq]
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 8) (by positivity)
          have hdvd : p.1 ∣ n := ⟨p.2, by linarith [mul_comm p.1 p.2]⟩
          exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hdvd)
        have h95 : (n.divisors.card : ℝ) ^ 9 * ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 5 ≤
            (n.divisors.card : ℝ) ^ 14 + ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 14 := by
          set x := (n.divisors.card : ℝ); set y := ((((n : ℤ) - a).natAbs).divisors.card : ℝ)
          have hx : 0 ≤ x := Nat.cast_nonneg _; have hy : 0 ≤ y := Nat.cast_nonneg _
          rcases le_total x y with hxy | hyx
          · have h1 : x ^ 9 * y ^ 5 ≤ y ^ 9 * y ^ 5 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy 9) (by positivity)
            have h2 : y ^ 9 * y ^ 5 = y ^ 14 := by ring
            linarith [pow_nonneg hx 14]
          · have h1 : x ^ 9 * y ^ 5 ≤ x ^ 9 * x ^ 5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyx 5) (by positivity)
            have h2 : x ^ 9 * x ^ 5 = x ^ 14 := by ring
            linarith [pow_nonneg hy 14]
        calc ∑ p ∈ Fn, (p.1.divisors.card : ℝ) ^ 8 * ((((p.2 * p.1 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 5
            ≤ ∑ _p ∈ Fn, (n.divisors.card : ℝ) ^ 8 * ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 5 := Finset.sum_le_sum hterm
          _ = (Fn.card : ℝ) * ((n.divisors.card : ℝ) ^ 8 * ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 5) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n.divisors.card : ℝ) * ((n.divisors.card : ℝ) ^ 8 * ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 5) :=
              mul_le_mul_of_nonneg_right hFn_card
                (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 8) (pow_nonneg (Nat.cast_nonneg _) 5))
          _ = (n.divisors.card : ℝ) ^ 9 * ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 5 := by ring
          _ ≤ _ := h95
      have hMK_le_X : M₁ * K₁ ≤ X := (Nat.mul_le_mul hM hK).trans hMK_hi
      have h6_le : 6 * M₁ * K₁ ≤ 7 * X := by
        calc 6 * M₁ * K₁ = 6 * (M₁ * K₁) := by ring
          _ ≤ 7 * X := by omega
      have h7_le : 7 * M₁ * K₁ ≤ 7 * X := by
        calc 7 * M₁ * K₁ = 7 * (M₁ * K₁) := by ring
          _ ≤ 7 * X := by omega
      set L16 : ℝ := (1 + Real.log (7 * (X : ℝ))) ^ (2 ^ 14)
      have hS1 : ∑ n ∈ Finset.Icc K₁ (6 * M₁ * K₁), (n.divisors.card : ℝ) ^ 14 ≤
          6 * (M₁ : ℝ) * (K₁ : ℝ) * L16 := by
        have hsub : Finset.Icc K₁ (6 * M₁ * K₁) ⊆ Finset.Icc 1 (6 * M₁ * K₁) := Finset.Icc_subset_Icc_left hK₁
        have h6pos : 1 ≤ 6 * M₁ * K₁ := Nat.mul_pos (Nat.mul_pos (by decide) hM₁) hK₁
        have hlog : Real.log ((6 * M₁ * K₁ : ℕ) : ℝ) ≤ Real.log (7 * (X : ℝ)) :=
          Real.log_le_log (by exact_mod_cast h6pos) (by exact_mod_cast h6_le)
        calc ∑ n ∈ Finset.Icc K₁ (6 * M₁ * K₁), (n.divisors.card : ℝ) ^ 14
            ≤ ∑ n ∈ Finset.Icc 1 (6 * M₁ * K₁), (n.divisors.card : ℝ) ^ 14 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) 14
          _ ≤ ((6 * M₁ * K₁ : ℕ) : ℝ) * (1 + Real.log ((6 * M₁ * K₁ : ℕ) : ℝ)) ^ (2 ^ 14) :=
              sum_divisors_card_pow_le 14 (6 * M₁ * K₁) h6pos
          _ ≤ ((6 * M₁ * K₁ : ℕ) : ℝ) * L16 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast h6pos : (1 : ℝ) ≤ ((6 * M₁ * K₁ : ℕ) : ℝ))])
                  (by linarith) (2 ^ 14))
                (Nat.cast_nonneg _)
          _ = 6 * (M₁ : ℝ) * (K₁ : ℝ) * L16 := by congr 1; push_cast; ring
      have hS2 : ∑ n ∈ Finset.Icc K₁ (6 * M₁ * K₁), ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 14 ≤
          7 * (M₁ : ℝ) * (K₁ : ℝ) * L16 := by
        have hinj : ∀ n₁ ∈ Finset.Icc K₁ (6 * M₁ * K₁), ∀ n₂ ∈ Finset.Icc K₁ (6 * M₁ * K₁),
            ((n₁ : ℤ) - a).natAbs = ((n₂ : ℤ) - a).natAbs → n₁ = n₂ := by
          intro n₁ hn₁ n₂ hn₂ heq
          have h1 := (Finset.mem_Icc.mp hn₁).1; have h2 := (Finset.mem_Icc.mp hn₂).1
          omega
        have himg : (Finset.Icc K₁ (6 * M₁ * K₁)).image (fun n : ℕ => ((n : ℤ) - a).natAbs) ⊆
            Finset.Icc 1 (7 * M₁ * K₁) := by
          intro N hN
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hN
          have hnI := Finset.mem_Icc.mp hn
          have hMK1 : K₁ ≤ M₁ * K₁ := Nat.le_mul_of_pos_left K₁ hM₁
          have h67 : 6 * M₁ * K₁ + K₁ ≤ 7 * M₁ * K₁ := by
            calc 6 * M₁ * K₁ + K₁ ≤ 6 * M₁ * K₁ + M₁ * K₁ := Nat.add_le_add_left hMK1 _
              _ = 7 * M₁ * K₁ := by ring
          refine Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have h7pos : 1 ≤ 7 * M₁ * K₁ := Nat.mul_pos (Nat.mul_pos (by decide) hM₁) hK₁
        have hlog : Real.log ((7 * M₁ * K₁ : ℕ) : ℝ) ≤ Real.log (7 * (X : ℝ)) :=
          Real.log_le_log (by exact_mod_cast h7pos) (by exact_mod_cast h7_le)
        calc ∑ n ∈ Finset.Icc K₁ (6 * M₁ * K₁), ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 14
            = ∑ N ∈ (Finset.Icc K₁ (6 * M₁ * K₁)).image (fun n : ℕ => ((n : ℤ) - a).natAbs),
                (N.divisors.card : ℝ) ^ 14 := (Finset.sum_image (f := fun N : ℕ => (N.divisors.card : ℝ) ^ 14) hinj).symm
          _ ≤ ∑ N ∈ Finset.Icc 1 (7 * M₁ * K₁), (N.divisors.card : ℝ) ^ 14 :=
              Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) 14
          _ ≤ ((7 * M₁ * K₁ : ℕ) : ℝ) * (1 + Real.log ((7 * M₁ * K₁ : ℕ) : ℝ)) ^ (2 ^ 14) :=
              sum_divisors_card_pow_le 14 (7 * M₁ * K₁) h7pos
          _ ≤ ((7 * M₁ * K₁ : ℕ) : ℝ) * L16 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast h7pos : (1 : ℝ) ≤ ((7 * M₁ * K₁ : ℕ) : ℝ))])
                  (by linarith) (2 ^ 14))
                (Nat.cast_nonneg _)
          _ = 7 * (M₁ : ℝ) * (K₁ : ℝ) * L16 := by congr 1; push_cast; ring
      calc ∑ n ∈ Finset.Icc K₁ (6 * M₁ * K₁), _
          ≤ ∑ n ∈ Finset.Icc K₁ (6 * M₁ * K₁),
              ((n.divisors.card : ℝ) ^ 14 + ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 14) := Finset.sum_le_sum hfib
        _ = (∑ n ∈ Finset.Icc K₁ (6 * M₁ * K₁), (n.divisors.card : ℝ) ^ 14) +
            (∑ n ∈ Finset.Icc K₁ (6 * M₁ * K₁), ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 14) := Finset.sum_add_distrib
        _ ≤ 6 * (M₁ : ℝ) * (K₁ : ℝ) * L16 + 7 * (M₁ : ℝ) * (K₁ : ℝ) * L16 := add_le_add hS1 hS2
        _ = 13 * (M₁ : ℝ) * (K₁ : ℝ) * L16 := by rw [← add_mul]; congr 1; ring
    set L16 : ℝ := (1 + Real.log (7 * (X : ℝ))) ^ (2 ^ 14)
    calc ∑ q ∈ Ω, (w q) ^ 2
        ≤ ∑ q ∈ Ω, (F₁ q + F₂ q) / 2 := Finset.sum_le_sum hamgm
      _ = (∑ q ∈ Ω, F₁ q + ∑ q ∈ Ω, F₂ q) / 2 := by rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = ∑ q ∈ Ω, F₁ q := by rw [hsym]; ring
      _ ≤ (2 * (K₁ : ℝ) / (D₁ : ℝ)) * (13 * (M₁ : ℝ) * (K₁ : ℝ) * L16) :=
          hF1_le.trans (mul_le_mul_of_nonneg_left hkm_sum (by positivity))
      _ = 26 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * L16 := by
          rw [← mul_assoc]; congr 1; ring
  -- Step 4: Cauchy–Schwarz on `Ω`!
  set L8 : ℝ := (1 + Real.log (7 * (X : ℝ))) ^ (2 ^ 13)
  have hL8_nn : 0 ≤ L8 := pow_nonneg (by linarith only [hlog7X_nn]) _
  have hL8_sq : L8 ^ 2 = (1 + Real.log (7 * (X : ℝ))) ^ (2 ^ 14) := by
    dsimp only [L8]; rw [← pow_mul, ← pow_succ]
  have hcs_sq : (∑ q ∈ Ω, w q) ^ 2 ≤
      (128 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * L8 / Real.sqrt (P₀ : ℝ)) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Ω (fun _ => (1 : ℝ)) w
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hprod := mul_le_mul hΩ_card hΩ_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hsqP : (Real.sqrt (P₀ : ℝ)) ^ 2 = (P₀ : ℝ) := Real.sq_sqrt hP₀_pos.le
    have heq : (384 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (P₀ : ℝ)) *
        (26 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (1 + Real.log (7 * (X : ℝ))) ^ (2 ^ 14)) =
        9984 * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * L8 / Real.sqrt (P₀ : ℝ)) ^ 2 := by
      rw [← hL8_sq, div_pow, hsqP]; generalize L8 = y; ring
    have hrhs : (128 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * L8 / Real.sqrt (P₀ : ℝ)) ^ 2 =
        16384 * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * L8 / Real.sqrt (P₀ : ℝ)) ^ 2 := by
      generalize L8 = y; ring
    refine hcs.trans (hprod.trans ?_)
    rw [heq, hrhs]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hsum_le : ∑ q ∈ Ω, w q ≤
      128 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * L8 / Real.sqrt (P₀ : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hcs_sq
    have hrhs_nn : 0 ≤ 128 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * L8 / Real.sqrt (P₀ : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hL8_nn) (Real.sqrt_nonneg _)
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => by dsimp only [w]; positivity),
        Real.sqrt_sq hrhs_nn] at h1
    exact h1
  exact hnorm_le_Ω.trans hsum_le

end
end Bfi47

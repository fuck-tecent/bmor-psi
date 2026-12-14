import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1Type2S3Vne0

/-!
`Part1Type2S3V0`: Complete `V = 0` bound (`type2_s3_V0_bound`) on `type2S3AbsSum` via
twisted multiplicativity (`norm_kloostermanSum_sqf_le`), exact `gcd` ratio cancellation
(`gcd_ratio_eq_of_mul_eq`), Ramanujan `ℓ₂`-summation, and `card_V0_solutions_le`.
-/

namespace MaynardPascadi.Part1Type2S3

open Finset Filter MeasureTheory Set Real Complex
open scoped ContDiff SchwartzMap FourierTransform BigOperators Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Stage1A
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part1Type1
open MaynardPascadi.Part1Type2S1Core
open MaynardPascadi.Part1Type2S1
open MaynardPascadi.Part1Type2S2

noncomputable section

/-! ### 1. Exact `ℓ` and `ℓ₂`-coupled Ramanujan sum bounds -/

/-- Sum over `1 ≤ |ℓ| ≤ L_G` of `gcd(|ℓ|, g₁) / √g₁`: at most `2 * L_G * τ(g₁) / √g₁`. -/
lemma sum_gcd_div_sqrt_Icc_le {L_G g₁ : ℕ} (hLG : 1 ≤ L_G) (hg1 : 1 ≤ g₁) :
    (∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
      ((Nat.gcd ℓ.natAbs g₁ : ℕ) : ℝ) / Real.sqrt (g₁ : ℝ)) ≤
    2 * (L_G : ℝ) * (g₁.divisors.card : ℝ) / Real.sqrt (g₁ : ℝ) := by
  have hg1_pos : (0 : ℝ) < Real.sqrt (g₁ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hg1)
  have hpt : ∀ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
      ((Nat.gcd ℓ.natAbs g₁ : ℕ) : ℝ) ≤ ∑ t ∈ g₁.divisors, if t ∣ ℓ.natAbs then (t : ℝ) else 0 := fun ℓ _ => by
    have hmem : Nat.gcd ℓ.natAbs g₁ ∈ g₁.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, Nat.ne_of_gt hg1⟩
    have h1 := Finset.single_le_sum (f := fun t : ℕ => if t ∣ ℓ.natAbs then (t : ℝ) else 0)
      (fun t _ => by split_ifs; exact Nat.cast_nonneg _; exact le_rfl) hmem
    rwa [ite_eq_left (Nat.gcd_dvd_left _ _)] at h1
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hg1_pos.le
  calc _ ≤ ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
          ∑ t ∈ g₁.divisors, if t ∣ ℓ.natAbs then (t : ℝ) else 0 := Finset.sum_le_sum hpt
    _ = ∑ t ∈ g₁.divisors, (t : ℝ) *
          ((((Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0)).filter (fun ℓ : ℤ => t ∣ ℓ.natAbs)).card : ℝ) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ _t ∈ g₁.divisors, (2 * (L_G : ℝ)) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have ht1 : 1 ≤ t := Nat.pos_of_mem_divisors ht
        have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
        have hsub : ((Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0)).filter (fun ℓ : ℤ => t ∣ ℓ.natAbs) ⊆
            (Finset.Icc 1 (L_G / t)).image (fun q : ℕ => ((t * q : ℕ) : ℤ)) ∪
            (Finset.Icc 1 (L_G / t)).image (fun q : ℕ => -((t * q : ℕ) : ℤ)) := by
          intro ℓ hℓ
          obtain ⟨hℓ1, htdvd⟩ := Finset.mem_filter.mp hℓ
          obtain ⟨hℓI, hℓ0⟩ := Finset.mem_filter.mp hℓ1
          have hℓB := Finset.mem_Icc.mp hℓI
          have hq1 : 1 ≤ ℓ.natAbs / t := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hℓ0) htdvd) ht1
          have hqle : ℓ.natAbs / t ≤ L_G / t := Nat.div_le_div_right (by omega)
          have hqt : t * (ℓ.natAbs / t) = ℓ.natAbs := Nat.mul_div_cancel' htdvd
          by_cases hsgn : 0 ≤ ℓ
          · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ℓ.natAbs / t, Finset.mem_Icc.mpr ⟨hq1, hqle⟩, ?_⟩)
            rw [hqt]; omega
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ℓ.natAbs / t, Finset.mem_Icc.mpr ⟨hq1, hqle⟩, ?_⟩)
            rw [hqt]; omega
        have hc : (((Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0)).filter (fun ℓ : ℤ => t ∣ ℓ.natAbs)).card ≤ 2 * (L_G / t) := by
          calc _ ≤ _ := Finset.card_le_card hsub
            _ ≤ _ + _ := Finset.card_union_le _ _
            _ ≤ (Finset.Icc 1 (L_G / t)).card + (Finset.Icc 1 (L_G / t)).card :=
                Nat.add_le_add Finset.card_image_le Finset.card_image_le
            _ = 2 * (L_G / t) := by rw [Nat.card_Icc, Nat.add_sub_cancel]; ring
        calc (t : ℝ) * _ ≤ (t : ℝ) * (2 * ((L_G / t : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hc) htpos.le
          _ ≤ (t : ℝ) * (2 * ((L_G : ℝ) / (t : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_div_le (m := L_G) (n := t) (α := ℝ)) two_pos.le) htpos.le
          _ = 2 * (L_G : ℝ) := by field_simp [htpos.ne']
    _ = 2 * (L_G : ℝ) * (g₁.divisors.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Coupled `ℓ₂` sum against `gcd(|ℓ₂|, g₂) / √g₂` and Ramanujan sum `‖K(dg; c_rest - u_lin * ℓ₂, 0)‖`:
at most `τ(g₂) * τ(dg) * (2 * L_G / √g₂ + √g₂ * dg)` when `dg.Coprime g₂`. -/
lemma sum_ell2_gcd_ramanujan_le {L_G g₂ dg : ℕ} (hLG : 1 ≤ L_G) (hg2 : 1 ≤ g₂) (hdg : 1 ≤ dg)
    (hcop : dg.Coprime g₂) [NeZero dg] (u_lin : (ZMod dg)ˣ) (c_rest : ZMod dg) :
    (∑ ℓ₂ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
      (((Nat.gcd ℓ₂.natAbs g₂ : ℕ) : ℝ) / Real.sqrt (g₂ : ℝ)) *
        ‖kloostermanSum dg (c_rest - (u_lin : ZMod dg) * (ℓ₂ : ZMod dg)) 0‖) ≤
    (g₂.divisors.card : ℝ) * (dg.divisors.card : ℝ) *
      (2 * (L_G : ℝ) / Real.sqrt (g₂ : ℝ) + Real.sqrt (g₂ : ℝ) * (dg : ℝ)) := by
  have hg2_pos : (0 : ℝ) < (g₂ : ℝ) := Nat.cast_pos.mpr hg2
  have hg2_sq_pos : (0 : ℝ) < Real.sqrt (g₂ : ℝ) := Real.sqrt_pos.mpr hg2_pos
  set c₀ : ℤ := (c_rest.val : ℤ)
  set u₀ : ℤ := ((u_lin : ZMod dg).val : ℤ)
  have hu0_cop : (u_lin : ZMod dg).val.Coprime dg := (ZMod.isUnit_iff_coprime _ _).mp (by simpa using u_lin.isUnit)
  have hpt : ∀ ℓ₂ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
      (((Nat.gcd ℓ₂.natAbs g₂ : ℕ) : ℝ) / Real.sqrt (g₂ : ℝ)) *
        ‖kloostermanSum dg (c_rest - (u_lin : ZMod dg) * (ℓ₂ : ZMod dg)) 0‖ ≤
      ∑ t ∈ g₂.divisors, ∑ e ∈ dg.divisors,
        if t ∣ ℓ₂.natAbs ∧ (e : ℤ) ∣ (c₀ - u₀ * ℓ₂) then ((t : ℝ) * (e : ℝ)) / Real.sqrt (g₂ : ℝ) else 0 := by
    intro ℓ₂ _
    have h1 : ((Nat.gcd ℓ₂.natAbs g₂ : ℕ) : ℝ) ≤ ∑ t ∈ g₂.divisors, if t ∣ ℓ₂.natAbs then (t : ℝ) else 0 := by
      have hmem : Nat.gcd ℓ₂.natAbs g₂ ∈ g₂.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, Nat.ne_of_gt hg2⟩
      have h := Finset.single_le_sum (f := fun t : ℕ => if t ∣ ℓ₂.natAbs then (t : ℝ) else 0)
        (fun t _ => by split_ifs; exact Nat.cast_nonneg _; exact le_rfl) hmem
      rwa [ite_eq_left (Nat.gcd_dvd_left _ _)] at h
    have h2 : ‖kloostermanSum dg (c_rest - (u_lin : ZMod dg) * (ℓ₂ : ZMod dg)) 0‖ ≤
        ∑ e ∈ dg.divisors, if (e : ℤ) ∣ (c₀ - u₀ * ℓ₂) then (e : ℝ) else 0 := by
      rw [kloostermanSum_comm]
      have hcast : c_rest - (u_lin : ZMod dg) * (ℓ₂ : ZMod dg) = ((c₀ - u₀ * ℓ₂ : ℤ) : ZMod dg) := by
        dsimp only [c₀, u₀]; push_cast; simp only [ZMod.natCast_zmod_val]
      rw [hcast]
      exact norm_kloostermanSum_zero_le_divisors (W := dg) (c₀ - u₀ * ℓ₂)
    calc _ ≤ ((∑ t ∈ g₂.divisors, if t ∣ ℓ₂.natAbs then (t : ℝ) else 0) / Real.sqrt (g₂ : ℝ)) *
            (∑ e ∈ dg.divisors, if (e : ℤ) ∣ (c₀ - u₀ * ℓ₂) then (e : ℝ) else 0) :=
          mul_le_mul (div_le_div_of_nonneg_right h1 hg2_sq_pos.le) h2 (norm_nonneg _) (by positivity)
      _ = _ := by
          rw [Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases ht : t ∣ ℓ₂.natAbs <;> by_cases he : (e : ℤ) ∣ (c₀ - u₀ * ℓ₂) <;>
            simp [ht, he, div_mul_eq_mul_div]
  calc _ ≤ ∑ ℓ₂ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
          ∑ t ∈ g₂.divisors, ∑ e ∈ dg.divisors,
            if t ∣ ℓ₂.natAbs ∧ (e : ℤ) ∣ (c₀ - u₀ * ℓ₂) then ((t : ℝ) * (e : ℝ)) / Real.sqrt (g₂ : ℝ) else 0 :=
        Finset.sum_le_sum hpt
    _ = ∑ t ∈ g₂.divisors, ∑ e ∈ dg.divisors,
          (((t : ℝ) * (e : ℝ)) / Real.sqrt (g₂ : ℝ)) *
            ((((Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0)).filter
              (fun ℓ₂ : ℤ => t ∣ ℓ₂.natAbs ∧ (e : ℤ) ∣ (c₀ - u₀ * ℓ₂))).card : ℝ) := by
        calc _ = ∑ t ∈ g₂.divisors, ∑ ℓ₂ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
                ∑ e ∈ dg.divisors, _ := Finset.sum_comm
          _ = ∑ t ∈ g₂.divisors, ∑ e ∈ dg.divisors,
                ∑ ℓ₂ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0), _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ _t ∈ g₂.divisors, ∑ _e ∈ dg.divisors,
          (2 * (L_G : ℝ) / Real.sqrt (g₂ : ℝ) + Real.sqrt (g₂ : ℝ) * (dg : ℝ)) := by
        refine Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun e he => ?_
        have ht1 : 1 ≤ t := Nat.pos_of_mem_divisors ht
        have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
        have ht_dvd : t ∣ g₂ := Nat.dvd_of_mem_divisors ht
        have he_dvd : e ∣ dg := Nat.dvd_of_mem_divisors he
        have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
        have hepos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
        have ht_le : (t : ℝ) ≤ (g₂ : ℝ) := by exact_mod_cast Nat.le_of_dvd hg2 ht_dvd
        have he_le : (e : ℝ) ≤ (dg : ℝ) := by exact_mod_cast Nat.le_of_dvd hdg he_dvd
        by_cases htle : t ≤ L_G
        · -- Write `ℓ₂ = t * m` with `m ∈ Icc (-(L_G / t)) (L_G / t)` and apply `card_int_Icc_linear_dvd_le`!
          have hqt1 : 1 ≤ L_G / t := Nat.div_pos htle ht1
          have hcop_te : e.Coprime t := (hcop.coprime_dvd_left he_dvd).coprime_dvd_right ht_dvd
          have hcop_u0e : (u_lin : ZMod dg).val.Coprime e := hu0_cop.coprime_dvd_right he_dvd
          have hcop_lin : IsCoprime (u₀ * (t : ℤ)) (e : ℤ) := by
            have h1 : ((u_lin : ZMod dg).val * t).Coprime e := hcop_u0e.mul_left hcop_te.symm
            refine Int.isCoprime_iff_nat_coprime.mpr ?_
            dsimp only [u₀]
            rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast]
            exact h1
          have hsub : ((Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0)).filter
                (fun ℓ₂ : ℤ => t ∣ ℓ₂.natAbs ∧ (e : ℤ) ∣ (c₀ - u₀ * ℓ₂)) ⊆
              ((Finset.Icc (-((L_G / t : ℕ) : ℤ)) ((L_G / t : ℕ) : ℤ)).filter
                (fun m : ℤ => (e : ℤ) ∣ (c₀ - (u₀ * (t : ℤ)) * m))).image (fun m => (t : ℤ) * m) := by
            intro ℓ₂ hℓ₂
            obtain ⟨hℓ1, htdvd, hedvd⟩ := Finset.mem_filter.mp hℓ₂
            obtain ⟨hℓI, _⟩ := Finset.mem_filter.mp hℓ1
            have hℓB := Finset.mem_Icc.mp hℓI
            obtain ⟨m, hm⟩ := Int.natCast_dvd.mpr htdvd
            have hm_abs : m.natAbs = ℓ₂.natAbs / t := by
              have h1 : t * m.natAbs = ℓ₂.natAbs := by
                have := congrArg Int.natAbs hm; simpa [Int.natAbs_mul] using this.symm
              rw [← h1, Nat.mul_div_right _ ht1]
            have hm_le : m.natAbs ≤ L_G / t := hm_abs ▸ Nat.div_le_div_right (by omega)
            refine Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, hm.symm⟩
            have heq : c₀ - (u₀ * (t : ℤ)) * m = c₀ - u₀ * ℓ₂ := by rw [hm]; ring
            rwa [heq]
          have hc : ((((Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0)).filter
                (fun ℓ₂ : ℤ => t ∣ ℓ₂.natAbs ∧ (e : ℤ) ∣ (c₀ - u₀ * ℓ₂))).card : ℝ) ≤
              2 * (L_G : ℝ) / ((t : ℝ) * (e : ℝ)) + 1 := by
            have h1 : (((Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0)).filter
                  (fun ℓ₂ : ℤ => t ∣ ℓ₂.natAbs ∧ (e : ℤ) ∣ (c₀ - u₀ * ℓ₂))).card ≤
                ((Finset.Icc (-((L_G / t : ℕ) : ℤ)) ((L_G / t : ℕ) : ℤ)).filter
                  (fun m : ℤ => (e : ℤ) ∣ (c₀ - (u₀ * (t : ℤ)) * m))).card :=
              (Finset.card_le_card hsub).trans Finset.card_image_le
            refine ((by exact_mod_cast h1 : _ ≤ _).trans
              (card_int_Icc_linear_dvd_le hqt1 he1 c₀ (u₀ * (t : ℤ)) hcop_lin)).trans ?_
            have hdiv : 2 * ((L_G / t : ℕ) : ℝ) / (e : ℝ) ≤ 2 * (L_G : ℝ) / ((t : ℝ) * (e : ℝ)) := by
              calc 2 * ((L_G / t : ℕ) : ℝ) / (e : ℝ) ≤ 2 * ((L_G : ℝ) / (t : ℝ)) / (e : ℝ) :=
                    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_div_le (m := L_G) (n := t) (α := ℝ)) two_pos.le) hepos.le
                _ = 2 * (L_G : ℝ) / ((t : ℝ) * (e : ℝ)) := by ring
            linarith only [hdiv]
          calc (((t : ℝ) * (e : ℝ)) / Real.sqrt (g₂ : ℝ)) * _
              ≤ (((t : ℝ) * (e : ℝ)) / Real.sqrt (g₂ : ℝ)) * (2 * (L_G : ℝ) / ((t : ℝ) * (e : ℝ)) + 1) :=
                mul_le_mul_of_nonneg_left hc (by positivity)
            _ = 2 * (L_G : ℝ) / Real.sqrt (g₂ : ℝ) + ((t : ℝ) * (e : ℝ)) / Real.sqrt (g₂ : ℝ) := by
                field_simp [htpos.ne', hepos.ne', hg2_sq_pos.ne']
            _ ≤ 2 * (L_G : ℝ) / Real.sqrt (g₂ : ℝ) + Real.sqrt (g₂ : ℝ) * (dg : ℝ) := by
                have h2 : ((t : ℝ) * (e : ℝ)) / Real.sqrt (g₂ : ℝ) ≤ Real.sqrt (g₂ : ℝ) * (dg : ℝ) := by
                  have hsq : Real.sqrt (g₂ : ℝ) * Real.sqrt (g₂ : ℝ) = (g₂ : ℝ) := Real.mul_self_sqrt hg2_pos.le
                  calc ((t : ℝ) * (e : ℝ)) / Real.sqrt (g₂ : ℝ)
                      ≤ ((g₂ : ℝ) * (dg : ℝ)) / Real.sqrt (g₂ : ℝ) :=
                        div_le_div_of_nonneg_right (mul_le_mul ht_le he_le hepos.le hg2_pos.le) hg2_sq_pos.le
                    _ = Real.sqrt (g₂ : ℝ) * (dg : ℝ) := by
                        field_simp [hg2_sq_pos.ne']; linarith only [hsq]
                linarith only [h2]
        · -- `L_G < t`: zero nonzero `ℓ₂ ∈ [-L_G, L_G]` are divisible by `t`!
          have hemp : ((Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0)).filter
              (fun ℓ₂ : ℤ => t ∣ ℓ₂.natAbs ∧ (e : ℤ) ∣ (c₀ - u₀ * ℓ₂)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro ℓ₂ hℓ₂ ⟨htdvd, _⟩
            obtain ⟨hℓI, hℓ0⟩ := Finset.mem_filter.mp hℓ₂
            have hℓB := Finset.mem_Icc.mp hℓI
            have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hℓ0) htdvd
            omega
          rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]; positivity
    _ = (g₂.divisors.card : ℝ) * (dg.divisors.card : ℝ) *
          (2 * (L_G : ℝ) / Real.sqrt (g₂ : ℝ) + Real.sqrt (g₂ : ℝ) * (dg : ℝ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### 2. Main `V = 0` Stage-3 bound -/

private lemma sum4_V0_factor_le {α β γ δ : Type*} {s₁ : Finset α} {s₂ : Finset β} {s₃ : Finset γ} {s₄ : Finset δ}
    {C₁ C₂ C₃ : ℝ} {f₁ : α → ℝ} {f₂ : β → ℝ} {f₃ : γ → ℝ} {f₄ : δ → ℝ}
    {g₁ : α → ℝ} {g₂ : β → ℝ} {K : α → β → γ → δ → ℝ}
    (hf₂ : ∀ b ∈ s₂, 0 ≤ f₂ b) (hf₃ : ∀ c ∈ s₃, 0 ≤ f₃ c) (hf₄ : ∀ d ∈ s₄, 0 ≤ f₄ d)
    (hg₁ : ∀ a ∈ s₁, 0 ≤ g₁ a) (hK : ∀ a ∈ s₁, ∀ b ∈ s₂, ∀ c ∈ s₃, ∀ d ∈ s₄, 0 ≤ K a b c d)
    (hb1 : ∀ a ∈ s₁, f₁ a ≤ C₁ * g₁ a) (hb2 : ∀ b ∈ s₂, f₂ b ≤ C₂ * g₂ b)
    (hbK : ∀ a ∈ s₁, ∀ c ∈ s₃, ∀ d ∈ s₄, (∑ b ∈ s₂, g₂ b * K a b c d) ≤ C₃)
    (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂) :
    (∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, f₁ a * f₂ b * K a b c d * f₃ c * f₄ d) ≤
      C₁ * C₂ * ((∑ a ∈ s₁, g₁ a) * C₃) * ((∑ c ∈ s₃, f₃ c) * (∑ d ∈ s₄, f₄ d)) := by
  have hswap : (∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, f₁ a * f₂ b * K a b c d * f₃ c * f₄ d) =
      ∑ c ∈ s₃, ∑ d ∈ s₄, ∑ a ∈ s₁, ∑ b ∈ s₂, f₁ a * f₂ b * K a b c d * f₃ c * f₄ d := by
    calc _ = ∑ a ∈ s₁, ∑ c ∈ s₃, ∑ b ∈ s₂, ∑ d ∈ s₄, f₁ a * f₂ b * K a b c d * f₃ c * f₄ d :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c ∈ s₃, ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ d ∈ s₄, f₁ a * f₂ b * K a b c d * f₃ c * f₄ d := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun c _ => by
          calc _ = ∑ a ∈ s₁, ∑ d ∈ s₄, ∑ b ∈ s₂, f₁ a * f₂ b * K a b c d * f₃ c * f₄ d :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
  rw [hswap]
  have hper : ∀ c ∈ s₃, ∀ d ∈ s₄,
      (∑ a ∈ s₁, ∑ b ∈ s₂, f₁ a * f₂ b * K a b c d * f₃ c * f₄ d) ≤
        (C₁ * C₂ * ((∑ a ∈ s₁, g₁ a) * C₃)) * (f₃ c * f₄ d) := fun c hc d hd => by
    have h1 : (∑ a ∈ s₁, ∑ b ∈ s₂, f₁ a * f₂ b * K a b c d * f₃ c * f₄ d) =
        (∑ a ∈ s₁, ∑ b ∈ s₂, f₁ a * f₂ b * K a b c d) * (f₃ c * f₄ d) := by
      simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hf₃ c hc) (hf₄ d hd))
    calc ∑ a ∈ s₁, ∑ b ∈ s₂, f₁ a * f₂ b * K a b c d
        ≤ ∑ a ∈ s₁, ∑ b ∈ s₂, (C₁ * C₂) * (g₁ a * (g₂ b * K a b c d)) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => by
            have h12 := mul_le_mul (hb1 a ha) (hb2 b hb) (hf₂ b hb) (mul_nonneg hC1 (hg₁ a ha))
            calc _ ≤ (C₁ * g₁ a * (C₂ * g₂ b)) * K a b c d := mul_le_mul_of_nonneg_right h12 (hK a ha b hb c hc d hd)
              _ = _ := by ring
      _ = (C₁ * C₂) * ∑ a ∈ s₁, g₁ a * ∑ b ∈ s₂, g₂ b * K a b c d := by simp_rw [← Finset.mul_sum]
      _ ≤ (C₁ * C₂) * ∑ a ∈ s₁, g₁ a * C₃ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha =>
            mul_le_mul_of_nonneg_left (hbK a ha c hc d hd) (hg₁ a ha)) (mul_nonneg hC1 hC2)
      _ = C₁ * C₂ * ((∑ a ∈ s₁, g₁ a) * C₃) := by rw [← Finset.sum_mul]
  refine (Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun d hd => hper c hc d hd).trans_eq ?_
  simp_rw [← Finset.mul_sum]; congr 1
  rw [Finset.sum_mul]

private lemma type2_s3_V0_y_zero {dg s₁ s₁' s₂ s₂' : ℕ} {a₁ h h' h₂ h₂' : ℤ}
    (hc1 : s₁.Coprime dg) (hc1' : s₁'.Coprime dg) (hc2 : s₂.Coprime dg) (hc2' : s₂'.Coprime dg)
    (hV : (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) - (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ)) = 0) :
    (a₁ : ZMod dg) *
      ((↑(ZMod.unitOfCoprime s₂ hc2)⁻¹ : ZMod dg) *
        ((h : ZMod dg) * (↑(ZMod.unitOfCoprime s₁ hc1)⁻¹ : ZMod dg) -
         (h' : ZMod dg) * (↑(ZMod.unitOfCoprime s₁' hc1')⁻¹ : ZMod dg)) -
       (↑(ZMod.unitOfCoprime s₂' hc2')⁻¹ : ZMod dg) *
        ((h₂ : ZMod dg) * (↑(ZMod.unitOfCoprime s₁ hc1)⁻¹ : ZMod dg) -
         (h₂' : ZMod dg) * (↑(ZMod.unitOfCoprime s₁' hc1')⁻¹ : ZMod dg))) = 0 := by
  have hu1 : (s₁ : ZMod dg) * (↑(ZMod.unitOfCoprime s₁ hc1)⁻¹ : ZMod dg) = 1 := by simp [ZMod.coe_unitOfCoprime]
  have hu1' : (s₁' : ZMod dg) * (↑(ZMod.unitOfCoprime s₁' hc1')⁻¹ : ZMod dg) = 1 := by simp [ZMod.coe_unitOfCoprime]
  have hu2 : (s₂ : ZMod dg) * (↑(ZMod.unitOfCoprime s₂ hc2)⁻¹ : ZMod dg) = 1 := by simp [ZMod.coe_unitOfCoprime]
  have hu2' : (s₂' : ZMod dg) * (↑(ZMod.unitOfCoprime s₂' hc2')⁻¹ : ZMod dg) = 1 := by simp [ZMod.coe_unitOfCoprime]
  have hV0Z : (((s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) - (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ)) : ℤ) : ZMod dg) = 0 := by
    rw [hV, Int.cast_zero]
  push_cast at hV0Z
  linear_combination
    (a₁ : ZMod dg) * (↑(ZMod.unitOfCoprime s₁ hc1)⁻¹ : ZMod dg) * (↑(ZMod.unitOfCoprime s₁' hc1')⁻¹ : ZMod dg) *
      (↑(ZMod.unitOfCoprime s₂ hc2)⁻¹ : ZMod dg) * (↑(ZMod.unitOfCoprime s₂' hc2')⁻¹ : ZMod dg) * hV0Z -
    (a₁ : ZMod dg) * (h : ZMod dg) * (↑(ZMod.unitOfCoprime s₁ hc1)⁻¹ : ZMod dg) *
      (↑(ZMod.unitOfCoprime s₂ hc2)⁻¹ : ZMod dg) * (hu1' * (s₂' : ZMod dg) * (↑(ZMod.unitOfCoprime s₂' hc2')⁻¹ : ZMod dg) + hu2') +
    (a₁ : ZMod dg) * (h' : ZMod dg) * (↑(ZMod.unitOfCoprime s₁' hc1')⁻¹ : ZMod dg) *
      (↑(ZMod.unitOfCoprime s₂ hc2)⁻¹ : ZMod dg) * (hu1 * (s₂' : ZMod dg) * (↑(ZMod.unitOfCoprime s₂' hc2')⁻¹ : ZMod dg) + hu2') +
    (a₁ : ZMod dg) * (h₂ : ZMod dg) * (↑(ZMod.unitOfCoprime s₁ hc1)⁻¹ : ZMod dg) *
      (↑(ZMod.unitOfCoprime s₂' hc2')⁻¹ : ZMod dg) * (hu1' * (s₂ : ZMod dg) * (↑(ZMod.unitOfCoprime s₂ hc2)⁻¹ : ZMod dg) + hu2) -
    (a₁ : ZMod dg) * (h₂' : ZMod dg) * (↑(ZMod.unitOfCoprime s₁' hc1')⁻¹ : ZMod dg) *
      (↑(ZMod.unitOfCoprime s₂' hc2')⁻¹ : ZMod dg) * (hu1 * (s₂ : ZMod dg) * (↑(ZMod.unitOfCoprime s₂ hc2)⁻¹ : ZMod dg) + hu2)

private lemma type2_s3_V0_gcd_B {s dg s₁ s₁' : ℕ} [NeZero s] {a₂ h h' : ℤ}
    (hs : 1 ≤ s) (hcdg : dg.Coprime s) (hc1 : s₁.Coprime s) (hc1' : s₁'.Coprime s)
    (ha : a₂.natAbs.Coprime s) :
    Nat.gcd ((((h : ZMod s) * (↑(ZMod.unitOfCoprime s₁ hc1)⁻¹ : ZMod s) -
      (h' : ZMod s) * (↑(ZMod.unitOfCoprime s₁' hc1')⁻¹ : ZMod s)) *
      (a₂ : ZMod s) * (↑(ZMod.unitOfCoprime dg hcdg)⁻¹ : ZMod s)).val) s =
      Nat.gcd (h * (s₁' : ℤ) - h' * (s₁ : ℤ)).natAbs s := by
  set u : (ZMod s)ˣ := (isUnit_intCast_zmod_of_coprime ha.symm).unit *
    (ZMod.unitOfCoprime dg hcdg)⁻¹ * (ZMod.unitOfCoprime s₁ hc1)⁻¹ * (ZMod.unitOfCoprime s₁' hc1')⁻¹
  have hBeq : ((h : ZMod s) * (↑(ZMod.unitOfCoprime s₁ hc1)⁻¹ : ZMod s) -
      (h' : ZMod s) * (↑(ZMod.unitOfCoprime s₁' hc1')⁻¹ : ZMod s)) *
      (a₂ : ZMod s) * (↑(ZMod.unitOfCoprime dg hcdg)⁻¹ : ZMod s) =
      (u : ZMod s) * (((h * (s₁' : ℤ) - h' * (s₁ : ℤ)) : ℤ) : ZMod s) := by
    have hu1 : (s₁ : ZMod s) * (↑(ZMod.unitOfCoprime s₁ hc1)⁻¹ : ZMod s) = 1 := by simp [ZMod.coe_unitOfCoprime]
    have hu1' : (s₁' : ZMod s) * (↑(ZMod.unitOfCoprime s₁' hc1')⁻¹ : ZMod s) = 1 := by simp [ZMod.coe_unitOfCoprime]
    dsimp only [u]; simp only [Units.val_mul, IsUnit.unit_spec]; push_cast
    linear_combination
      -(a₂ : ZMod s) * (↑(ZMod.unitOfCoprime dg hcdg)⁻¹ : ZMod s) *
        (h : ZMod s) * (↑(ZMod.unitOfCoprime s₁ hc1)⁻¹ : ZMod s) * hu1' +
      (a₂ : ZMod s) * (↑(ZMod.unitOfCoprime dg hcdg)⁻¹ : ZMod s) *
        (h' : ZMod s) * (↑(ZMod.unitOfCoprime s₁' hc1')⁻¹ : ZMod s) * hu1
  rw [hBeq]; exact gcd_unit_mul_intCast_zmod hs u _

private lemma type2_s3_V0_pt {R G L_G : ℕ} {D_q : ℝ}
    {D_set : Finset ℕ} {R_set : ℕ → Finset ℕ} {a : ℕ → ℕ → ℤ} {Hset : Finset ℤ}
    (hR : 1 ≤ R) (hG : 1 ≤ G) (hLG : 1 ≤ L_G) (h2G_le : 2 * G ≤ R) (hDq : 1 ≤ D_q)
    (hSratio : 2 * R / G ≤ 8 * (R / (2 * G)))
    (hRsub : ∀ d ∈ D_set, R_set d ⊆ (Finset.Icc R (2 * R)).filter (fun r : ℕ => Squarefree r ∧ d.Coprime r))
    (hτD : ∀ d ∈ D_set, (d.divisors.card : ℝ) ≤ D_q)
    (hτR : ∀ d ∈ D_set, ∀ r ∈ R_set d, (r.divisors.card : ℝ) ≤ D_q)
    (hac : ∀ d ∈ D_set, ∀ r ∈ R_set d, (a d r).natAbs.Coprime (d * r)) :
    ∀ d ∈ D_set, ∀ g ∈ Finset.Ico G (2 * G),
      ∀ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => g ∣ r₁),
      ∀ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => g ∣ r₁'),
      ∀ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g),
      ∀ r₂' ∈ (R_set d).filter (fun r₂' : ℕ => Nat.gcd r₁ r₂' = g ∧ Nat.gcd r₁' r₂' = g),
      ∀ h ∈ Hset, ∀ h' ∈ Hset, ∀ h₂ ∈ Hset, ∀ h₂' ∈ Hset,
      let s₁ := r₁ / g; let s₁' := r₁' / g; let s₂ := r₂ / g; let s₂' := r₂' / g
      let V : ℤ := (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) - (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ))
      (1 / (((d * g : ℕ) : ℝ) ^ 2 * (s₁ : ℝ) * (s₁' : ℝ) * (s₂ : ℝ) * (s₂' : ℝ))) *
        (if V = 0 then
          if hcop : 1 ≤ d * g ∧ 1 ≤ s₁ ∧ 1 ≤ s₁' ∧ 1 ≤ s₂ ∧ 1 ≤ s₂' ∧
              (d * g).Coprime s₁ ∧ (d * g).Coprime s₁' ∧
              (d * g).Coprime s₂ ∧ (d * g).Coprime s₂' ∧
              s₁.Coprime s₂ ∧ s₁'.Coprime s₂ ∧ s₁.Coprime s₂' ∧ s₁'.Coprime s₂' ∧
              (a d r₁).natAbs.Coprime (d * g) ∧ (a d r₁').natAbs.Coprime (d * g) then
            let : NeZero (d * g) := ⟨by omega⟩
            let : NeZero s₁ := ⟨by omega⟩
            let : NeZero s₁' := ⟨by omega⟩
            let : NeZero s₂ := ⟨by omega⟩
            let : NeZero s₂' := ⟨by omega⟩
            let y_dg : ZMod (d * g) :=
              (a d r₁ : ZMod (d * g)) *
                ((↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
                  ((h : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
                   (h' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) -
                 (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
                  ((h₂ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
                   (h₂' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))))
            let B_s2 : ZMod s₂ :=
              ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂) -
               (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) *
              (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)
            let B_s2' : ZMod s₂' :=
              ((h₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂') -
               (h₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) *
              (a d r₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')
            let B_s1 : ZMod s₁ :=
              (a d r₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁) *
                ((h : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁) -
                 (h₂ : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁))
            let B_s1' : ZMod s₁' :=
              (a d r₁' : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁') *
                ((h₂' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁') -
                 (h' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁'))
            ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
              ∑ ℓ₂ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
                ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
                  ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
                    let x_dg : ZMod (d * g) :=
                      ((ℓ : ZMod (d * g)) * (a d r₂ : ZMod (d * g)) *
                          (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
                       (ℓ₂ : ZMod (d * g)) * (a d r₂' : ZMod (d * g)) *
                          (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) *
                      (a d r₁ : ZMod (d * g))⁻¹
                    let U_dg : ZMod (d * g) :=
                      x_dg + (k₁ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) +
                        ((a d r₁' : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹) * (k₂ : ZMod (d * g)) *
                          (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))
                    ‖kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) B_s2‖ *
                      ‖kloostermanSum s₂' ((ℓ₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) B_s2'‖ *
                      ‖kloostermanSum (d * g) U_dg y_dg‖ *
                      ‖kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁)) B_s1‖ *
                      ‖kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁')) B_s1'‖
          else 0
        else 0) ≤
      if V = 0 then
        (24 * D_q ^ 12 * (L_G : ℝ) * ((L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + 2 * (R : ℝ) / (G : ℝ)) ^ 2) *
          (((L_G : ℝ) + ((d * g : ℕ) : ℝ)) / ((d * g : ℕ) : ℝ) ^ 2) *
          (1 / (((R / (2 * G) : ℕ) : ℝ) ^ 3))
      else 0 := by
  set S_min : ℕ := R / (2 * G)
  set S_max : ℕ := 2 * R / G
  have hSmin : 1 ≤ S_min := Nat.div_pos h2G_le (by omega)
  have hSmin_pos : (0 : ℝ) < (S_min : ℝ) := Nat.cast_pos.mpr hSmin
  have hSmax_le : (S_max : ℝ) ≤ 2 * (R : ℝ) / (G : ℝ) := by
    simpa [Nat.cast_mul] using (Nat.cast_div_le (m := 2 * R) (n := G) (α := ℝ))
  intro d hd g hg r₁ hr₁ r₁' hr₁' r₂ hr₂ r₂' hr₂' h _ h' _ h₂ _ h₂' _
  dsimp only
  set s₁ := r₁ / g; set s₁' := r₁' / g; set s₂ := r₂ / g; set s₂' := r₂' / g
  set E₁ : ℤ := h * (s₁' : ℤ) - h' * (s₁ : ℤ)
  set E₂ : ℤ := h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ)
  set V : ℤ := (s₂' : ℤ) * E₁ - (s₂ : ℤ) * E₂
  by_cases hV : V = 0
  · rw [ite_eq_left hV, ite_eq_left hV]
    by_cases hcop : 1 ≤ d * g ∧ 1 ≤ s₁ ∧ 1 ≤ s₁' ∧ 1 ≤ s₂ ∧ 1 ≤ s₂' ∧
        (d * g).Coprime s₁ ∧ (d * g).Coprime s₁' ∧
        (d * g).Coprime s₂ ∧ (d * g).Coprime s₂' ∧
        s₁.Coprime s₂ ∧ s₁'.Coprime s₂ ∧ s₁.Coprime s₂' ∧ s₁'.Coprime s₂' ∧
        (a d r₁).natAbs.Coprime (d * g) ∧ (a d r₁').natAbs.Coprime (d * g)
    · rw [dite_eq_left hcop]
      let : NeZero (d * g) := ⟨by omega⟩
      let : NeZero s₁ := ⟨by omega⟩
      let : NeZero s₁' := ⟨by omega⟩
      let : NeZero s₂ := ⟨by omega⟩
      let : NeZero s₂' := ⟨by omega⟩
      have hgI := Finset.mem_Ico.mp hg
      obtain ⟨hr1m, hgr1⟩ := Finset.mem_filter.mp hr₁
      obtain ⟨hr1'm, hgr1'⟩ := Finset.mem_filter.mp hr₁'
      obtain ⟨hr2m, hgcd12, _⟩ := Finset.mem_filter.mp hr₂
      obtain ⟨hr2'm, hgcd12', _⟩ := Finset.mem_filter.mp hr₂'
      have hgr2 : g ∣ r₂ := hgcd12 ▸ Nat.gcd_dvd_right r₁ r₂
      have hgr2' : g ∣ r₂' := hgcd12' ▸ Nat.gcd_dvd_right r₁ r₂'
      obtain ⟨hr1I, _, _⟩ := Finset.mem_filter.mp (hRsub d hd hr1m)
      obtain ⟨hr1'I, _, _⟩ := Finset.mem_filter.mp (hRsub d hd hr1'm)
      obtain ⟨hr2I, hsq2, _⟩ := Finset.mem_filter.mp (hRsub d hd hr2m)
      obtain ⟨hr2'I, hsq2', _⟩ := Finset.mem_filter.mp (hRsub d hd hr2'm)
      have hsq_s2 : Squarefree s₂ := hsq2.squarefree_of_dvd (Nat.div_dvd_of_dvd hgr2)
      have hsq_s2' : Squarefree s₂' := hsq2'.squarefree_of_dvd (Nat.div_dvd_of_dvd hgr2')
      have hr1_pos : 1 ≤ r₁ := by have := (Finset.mem_Icc.mp hr1I).1; omega
      have hr1'_pos : 1 ≤ r₁' := by have := (Finset.mem_Icc.mp hr1'I).1; omega
      have hr2_pos : 1 ≤ r₂ := by have := (Finset.mem_Icc.mp hr2I).1; omega
      have hr2'_pos : 1 ≤ r₂' := by have := (Finset.mem_Icc.mp hr2'I).1; omega
      have hs_ge : ∀ r ∈ R_set d, g ∣ r → S_min ≤ r / g ∧ r / g ≤ S_max := fun r hrm hgr => by
        have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hrm)).1
        have hgs : g * (r / g) = r := Nat.mul_div_cancel' hgr
        dsimp only [S_min, S_max]
        exact ⟨Nat.div_le_of_le_mul (calc R ≤ r := hrI.1
            _ = g * (r / g) := hgs.symm
            _ ≤ 2 * G * (r / g) := Nat.mul_le_mul_right _ hgI.2.le),
          (Nat.le_div_iff_mul_le hG).mpr (calc (r / g) * G = G * (r / g) := mul_comm _ _
            _ ≤ g * (r / g) := Nat.mul_le_mul_right _ hgI.1
            _ = r := hgs
            _ ≤ 2 * R := hrI.2)⟩
      have hs1B := hs_ge r₁ hr1m hgr1
      have hs1'B := hs_ge r₁' hr1'm hgr1'
      have hs2B := hs_ge r₂ hr2m hgr2
      have hs2'B := hs_ge r₂' hr2'm hgr2'
      have hτdg : ((d * g).divisors.card : ℝ) ≤ D_q ^ 2 := by
        have h1 : (d * g).divisors.card ≤ d.divisors.card * r₁.divisors.card :=
          (card_divisors_mul_le d g).trans (Nat.mul_le_mul_left _
            (Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hr1_pos) hgr1)))
        calc _ ≤ (d.divisors.card : ℝ) * (r₁.divisors.card : ℝ) := by exact_mod_cast h1
          _ ≤ D_q * D_q := mul_le_mul (hτD d hd) (hτR d hd r₁ hr1m) (Nat.cast_nonneg _) (by positivity)
          _ = D_q ^ 2 := by ring
      have hτs1 : (s₁.divisors.card : ℝ) ≤ D_q :=
        (by exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hr1_pos) (Nat.div_dvd_of_dvd hgr1)) :
          _ ≤ (r₁.divisors.card : ℝ)).trans (hτR d hd r₁ hr1m)
      have hτs1' : (s₁'.divisors.card : ℝ) ≤ D_q :=
        (by exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hr1'_pos) (Nat.div_dvd_of_dvd hgr1')) :
          _ ≤ (r₁'.divisors.card : ℝ)).trans (hτR d hd r₁' hr1'm)
      have hτs2 : (s₂.divisors.card : ℝ) ≤ D_q :=
        (by exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hr2_pos) (Nat.div_dvd_of_dvd hgr2)) :
          _ ≤ (r₂.divisors.card : ℝ)).trans (hτR d hd r₂ hr2m)
      have hτs2' : (s₂'.divisors.card : ℝ) ≤ D_q :=
        (by exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hr2'_pos) (Nat.div_dvd_of_dvd hgr2')) :
          _ ≤ (r₂'.divisors.card : ℝ)).trans (hτR d hd r₂' hr2'm)
      let y_dg : ZMod (d * g) :=
        (a d r₁ : ZMod (d * g)) *
          ((↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
            ((h : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
             (h' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) -
           (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
            ((h₂ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
             (h₂' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))))
      let B_s2 : ZMod s₂ :=
        ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂) -
         (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) *
        (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)
      let B_s2' : ZMod s₂' :=
        ((h₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂') -
         (h₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) *
        (a d r₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')
      let B_s1 : ZMod s₁ :=
        (a d r₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁) *
          ((h : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁) -
           (h₂ : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁))
      let B_s1' : ZMod s₁' :=
        (a d r₁' : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁') *
          ((h₂' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁') -
           (h' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁'))
      have hy_zero : y_dg = 0 :=
        type2_s3_V0_y_zero hcop.2.2.2.2.2.1.symm hcop.2.2.2.2.2.2.1.symm
          hcop.2.2.2.2.2.2.2.1.symm hcop.2.2.2.2.2.2.2.2.1.symm hV
      set g₁ := Nat.gcd E₁.natAbs s₂
      set g₂ := Nat.gcd E₂.natAbs s₂'
      have hg1_pos : 1 ≤ g₁ := Nat.gcd_pos_of_pos_right _ hcop.2.2.2.1
      have hg2_pos : 1 ≤ g₂ := Nat.gcd_pos_of_pos_right _ hcop.2.2.2.2.1
      have hgcd_B2 : Nat.gcd B_s2.val s₂ = g₁ :=
        type2_s3_V0_gcd_B hcop.2.2.2.1 hcop.2.2.2.2.2.2.2.1 hcop.2.2.2.2.2.2.2.2.2.1 hcop.2.2.2.2.2.2.2.2.2.2.1
          ((hac d hd r₂ hr2m).coprime_dvd_right ⟨d * g, by
            calc d * r₂ = d * (g * s₂) := by rw [Nat.mul_div_cancel' hgr2]
              _ = s₂ * (d * g) := by ring⟩)
      have hgcd_B2' : Nat.gcd B_s2'.val s₂' = g₂ :=
        type2_s3_V0_gcd_B hcop.2.2.2.2.1 hcop.2.2.2.2.2.2.2.2.1 hcop.2.2.2.2.2.2.2.2.2.2.2.1 hcop.2.2.2.2.2.2.2.2.2.2.2.2.1
          ((hac d hd r₂' hr2'm).coprime_dvd_right ⟨d * g, by
            calc d * r₂' = d * (g * s₂') := by rw [Nat.mul_div_cancel' hgr2']
              _ = s₂' * (d * g) := by ring⟩)
      have hK_s2 : ∀ ℓ : ℤ,
          ‖kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) B_s2‖ ≤
            D_q ^ 2 * Real.sqrt (s₂ : ℝ) * (((Nat.gcd ℓ.natAbs g₁ : ℕ) : ℝ) / Real.sqrt (g₁ : ℝ)) := fun ℓ => by
        refine (norm_kloostermanSum_sqf_le hcop.2.2.2.1 hsq_s2 _ B_s2).trans ?_
        rw [hgcd_B2]
        have hgcd_A : Nat.gcd (((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)).val) g₁ =
            Nat.gcd ℓ.natAbs g₁ := by
          have hg1_dvd : g₁ ∣ s₂ := Nat.gcd_dvd_right _ _
          have h1 : Nat.gcd (((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)).val) s₂ =
              Nat.gcd ℓ.natAbs s₂ := by
            rw [mul_comm]; exact gcd_unit_mul_intCast_zmod hcop.2.2.2.1 (ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ ℓ
          calc Nat.gcd (((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)).val) g₁
              = Nat.gcd (Nat.gcd (((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)).val) s₂) g₁ := by
                rw [Nat.gcd_assoc, Nat.gcd_eq_right hg1_dvd]
            _ = Nat.gcd (Nat.gcd ℓ.natAbs s₂) g₁ := by rw [h1]
            _ = Nat.gcd ℓ.natAbs g₁ := by rw [Nat.gcd_assoc, Nat.gcd_eq_right hg1_dvd]
        rw [hgcd_A]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hτs2 2) (Real.sqrt_nonneg _)) (by positivity)
      have hK_s2' : ∀ ℓ₂ : ℤ,
          ‖kloostermanSum s₂' ((ℓ₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) B_s2'‖ ≤
            D_q ^ 2 * Real.sqrt (s₂' : ℝ) * (((Nat.gcd ℓ₂.natAbs g₂ : ℕ) : ℝ) / Real.sqrt (g₂ : ℝ)) := fun ℓ₂ => by
        refine (norm_kloostermanSum_sqf_le hcop.2.2.2.2.1 hsq_s2' _ B_s2').trans ?_
        rw [hgcd_B2']
        have hgcd_A : Nat.gcd (((ℓ₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')).val) g₂ =
            Nat.gcd ℓ₂.natAbs g₂ := by
          have hg2_dvd : g₂ ∣ s₂' := Nat.gcd_dvd_right _ _
          have h1 : Nat.gcd (((ℓ₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')).val) s₂' =
              Nat.gcd ℓ₂.natAbs s₂' := by
            rw [mul_comm]; exact gcd_unit_mul_intCast_zmod hcop.2.2.2.2.1 (ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ ℓ₂
          calc _ = Nat.gcd (Nat.gcd (((ℓ₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')).val) s₂') g₂ := by
                rw [Nat.gcd_assoc, Nat.gcd_eq_right hg2_dvd]
            _ = Nat.gcd (Nat.gcd ℓ₂.natAbs s₂') g₂ := by rw [h1]
            _ = Nat.gcd ℓ₂.natAbs g₂ := by rw [Nat.gcd_assoc, Nat.gcd_eq_right hg2_dvd]
        rw [hgcd_A]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hτs2' 2) (Real.sqrt_nonneg _)) (by positivity)
      have hg_ratio : Real.sqrt (g₂ : ℝ) / Real.sqrt (g₁ : ℝ) ≤ 3 := by
        have hmul : g₂ * s₂ = g₁ * s₂' := gcd_ratio_eq_of_mul_eq hcop.2.2.2.1 hcop.2.2.2.2.1 (sub_eq_zero.mp hV)
        have hmulR : (g₂ : ℝ) * (s₂ : ℝ) = (g₁ : ℝ) * (s₂' : ℝ) := by exact_mod_cast hmul
        have hs2_pos : (0 : ℝ) < (s₂ : ℝ) := Nat.cast_pos.mpr hcop.2.2.2.1
        have hg1_posR : (0 : ℝ) < (g₁ : ℝ) := Nat.cast_pos.mpr hg1_pos
        have hrat : (g₂ : ℝ) / (g₁ : ℝ) ≤ 8 := by
          have h1 : (g₂ : ℝ) / (g₁ : ℝ) = (s₂' : ℝ) / (s₂ : ℝ) := by field_simp [hg1_posR.ne', hs2_pos.ne']; linarith only [hmulR]
          rw [h1, div_le_iff₀ hs2_pos]
          have hle : s₂' ≤ 8 * s₂ := hs2'B.2.trans (hSratio.trans (Nat.mul_le_mul_left 8 hs2B.1))
          exact_mod_cast hle
        rw [← Real.sqrt_div (Nat.cast_nonneg g₂)]
        calc Real.sqrt ((g₂ : ℝ) / (g₁ : ℝ)) ≤ Real.sqrt 9 := Real.sqrt_le_sqrt (by linarith)
          _ = 3 := by norm_num
      have ha2'_dg : (a d r₂').natAbs.Coprime (d * g) :=
        (hac d hd r₂' hr2'm).coprime_dvd_right (Nat.mul_dvd_mul_left d hgr2')
      have hdg_cop_g2 : (d * g).Coprime g₂ := hcop.2.2.2.2.2.2.2.2.1.coprime_dvd_right (Nat.gcd_dvd_right _ _)
      set u_lin : (ZMod (d * g))ˣ := (isUnit_intCast_zmod_of_coprime ha2'_dg.symm).unit *
        (ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ *
        (isUnit_intCast_zmod_of_coprime hcop.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm).unit⁻¹
      have hℓ₂_bound : ∀ ℓ k₁ k₂ : ℤ,
          (∑ ℓ₂ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
            (((Nat.gcd ℓ₂.natAbs g₂ : ℕ) : ℝ) / Real.sqrt (g₂ : ℝ)) *
              ‖kloostermanSum (d * g)
                ((((ℓ : ZMod (d * g)) * (a d r₂ : ZMod (d * g)) *
                    (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
                  (ℓ₂ : ZMod (d * g)) * (a d r₂' : ZMod (d * g)) *
                    (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) *
                  (a d r₁ : ZMod (d * g))⁻¹) +
                  (k₁ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) +
                  ((a d r₁' : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹) * (k₂ : ZMod (d * g)) *
                    (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) y_dg‖) ≤
          D_q ^ 3 * (2 * (L_G : ℝ) / Real.sqrt (g₂ : ℝ) + Real.sqrt (g₂ : ℝ) * ((d * g : ℕ) : ℝ)) := by
        intro ℓ k₁ k₂
        rw [hy_zero]
        set c_rest : ZMod (d * g) :=
          (ℓ : ZMod (d * g)) * (a d r₂ : ZMod (d * g)) *
            (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹ +
          (k₁ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) +
          ((a d r₁' : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹) * (k₂ : ZMod (d * g)) *
            (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))
        have hrew_U : ∀ ℓ₂ : ℤ,
            (((ℓ : ZMod (d * g)) * (a d r₂ : ZMod (d * g)) *
                (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
              (ℓ₂ : ZMod (d * g)) * (a d r₂' : ZMod (d * g)) *
                (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) *
              (a d r₁ : ZMod (d * g))⁻¹) +
              (k₁ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) +
              ((a d r₁' : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹) * (k₂ : ZMod (d * g)) *
                (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) =
            c_rest - (u_lin : ZMod (d * g)) * (ℓ₂ : ZMod (d * g)) := fun ℓ₂ => by
          have ha1_inv : (↑(isUnit_intCast_zmod_of_coprime hcop.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm).unit⁻¹ : ZMod (d * g)) =
              (a d r₁ : ZMod (d * g))⁻¹ := by
            have hU := isUnit_intCast_zmod_of_coprime hcop.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
            have hmul : (a d r₁ : ZMod (d * g)) * (↑hU.unit⁻¹ : ZMod (d * g)) = 1 := by
              simpa using congrArg Units.val (Units.mul_inv hU.unit)
            have hmul2 := congrArg ((a d r₁ : ZMod (d * g))⁻¹ * ·) hmul
            rwa [← mul_assoc, ZMod.inv_mul_of_unit _ hU, one_mul, mul_one] at hmul2
          dsimp only [c_rest, u_lin]; simp only [Units.val_mul, IsUnit.unit_spec, ha1_inv]; ring
        simp_rw [hrew_U]
        refine (sum_ell2_gcd_ramanujan_le hLG hg2_pos hcop.1 hdg_cop_g2 u_lin c_rest).trans ?_
        have hτg2 : (g₂.divisors.card : ℝ) ≤ D_q :=
          (by exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hcop.2.2.2.2.1) (Nat.gcd_dvd_right _ _)) :
            _ ≤ (s₂'.divisors.card : ℝ)).trans hτs2'
        have hmul_τ : (g₂.divisors.card : ℝ) * ((d * g).divisors.card : ℝ) ≤ D_q ^ 3 := by
          calc _ ≤ D_q * D_q ^ 2 := mul_le_mul hτg2 hτdg (Nat.cast_nonneg _) (by positivity)
            _ = D_q ^ 3 := by ring
        exact mul_le_mul_of_nonneg_right hmul_τ (by positivity)
      have hk_sum_bd : ∀ (s : ℕ) (hs : 1 ≤ s) (hdgs : (d * g).Coprime s) [NeZero s]
          (hs_le : (s : ℝ) ≤ 2 * (R : ℝ) / (G : ℝ)) (hτs : (s.divisors.card : ℝ) ≤ D_q) (Bs : ZMod s),
          (∑ k ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
            ‖kloostermanSum s ((k : ZMod s) * (↑(ZMod.unitOfCoprime (d * g) hdgs)⁻¹ : ZMod s)) Bs‖) ≤
          2 * D_q ^ 2 * ((L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + 2 * (R : ℝ) / (G : ℝ)) := by
        intro s hs hdgs _ hs_le hτs Bs
        have herase : (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0) =
            (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).erase 0 := by ext k; simp [Finset.mem_filter, Finset.mem_erase, and_comm]
        rw [← Finset.add_sum_erase (a := (0 : ℤ)) _ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ← herase]
        have h0 : ‖kloostermanSum s (((0 : ℤ) : ZMod s) * (↑(ZMod.unitOfCoprime (d * g) hdgs)⁻¹ : ZMod s)) Bs‖ ≤ (s : ℝ) := by
          unfold kloostermanSum
          calc _ ≤ ∑ _x : (ZMod s)ˣ, (1 : ℝ) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_stdAddChar _).le)
            _ = (Nat.totient s : ℝ) := by simp [ZMod.card_units_eq_totient]
            _ ≤ (s : ℝ) := by exact_mod_cast Nat.totient_le s
        have hne := sum_weil_nonzero_Icc_le hs hLG (ZMod.unitOfCoprime (d * g) hdgs)⁻¹ Bs
        have hDq2 : 1 ≤ D_q ^ 2 := by nlinarith only [hDq]
        have hA : (s : ℝ) ≤ 2 * D_q ^ 2 * (2 * (R : ℝ) / (G : ℝ)) := by
          calc (s : ℝ) ≤ 2 * (R : ℝ) / (G : ℝ) := hs_le
            _ = 1 * (2 * (R : ℝ) / (G : ℝ)) := (one_mul _).symm
            _ ≤ (2 * D_q ^ 2) * (2 * (R : ℝ) / (G : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = _ := by ring
        have hB : 2 * (L_G : ℝ) * (s.divisors.card : ℝ) ^ 2 * Real.sqrt (s : ℝ) ≤
            2 * D_q ^ 2 * ((L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ))) := by
          have h1 := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hτs 2) (Real.sqrt_le_sqrt hs_le)
            (Real.sqrt_nonneg _) (by positivity)
          calc _ = 2 * (L_G : ℝ) * ((s.divisors.card : ℝ) ^ 2 * Real.sqrt (s : ℝ)) := by ring
            _ ≤ 2 * (L_G : ℝ) * (D_q ^ 2 * Real.sqrt (2 * (R : ℝ) / (G : ℝ))) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = _ := by ring
        have hcomb : 2 * D_q ^ 2 * (2 * (R : ℝ) / (G : ℝ)) + 2 * D_q ^ 2 * ((L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ))) =
            2 * D_q ^ 2 * ((L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + 2 * (R : ℝ) / (G : ℝ)) := by ring
        linarith only [h0, hne, hA, hB, hcomb]
      have hτg1 : (g₁.divisors.card : ℝ) ≤ D_q :=
        (by exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hcop.2.2.2.1) (Nat.gcd_dvd_right _ _)) :
          _ ≤ (s₂.divisors.card : ℝ)).trans hτs2
      have hprod_ℓ : (2 * (L_G : ℝ) * (g₁.divisors.card : ℝ) / Real.sqrt (g₁ : ℝ)) *
          (D_q ^ 3 * (2 * (L_G : ℝ) / Real.sqrt (g₂ : ℝ) + Real.sqrt (g₂ : ℝ) * ((d * g : ℕ) : ℝ))) ≤
          6 * D_q ^ 4 * (L_G : ℝ) * ((L_G : ℝ) + ((d * g : ℕ) : ℝ)) := by
        have hg1_ge1 : (1 : ℝ) ≤ Real.sqrt (g₁ : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hg1_pos)
        have hg2_ge1 : (1 : ℝ) ≤ Real.sqrt (g₂ : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hg2_pos)
        have hg12_ge1 : (1 : ℝ) ≤ Real.sqrt (g₁ : ℝ) * Real.sqrt (g₂ : ℝ) := by nlinarith
        have hT1 : 1 / (Real.sqrt (g₁ : ℝ) * Real.sqrt (g₂ : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact hg12_ge1
        have hstep1 : (2 * (L_G : ℝ) / Real.sqrt (g₁ : ℝ)) *
            (2 * (L_G : ℝ) / Real.sqrt (g₂ : ℝ) + Real.sqrt (g₂ : ℝ) * ((d * g : ℕ) : ℝ)) ≤
            6 * (L_G : ℝ) * ((L_G : ℝ) + ((d * g : ℕ) : ℝ)) := by
          have hA : (2 * (L_G : ℝ) / Real.sqrt (g₁ : ℝ)) * (2 * (L_G : ℝ) / Real.sqrt (g₂ : ℝ)) ≤ 4 * (L_G : ℝ) ^ 2 := by
            calc _ = 4 * (L_G : ℝ) ^ 2 * (1 / (Real.sqrt (g₁ : ℝ) * Real.sqrt (g₂ : ℝ))) := by ring
              _ ≤ 4 * (L_G : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hT1 (by positivity)
              _ = 4 * (L_G : ℝ) ^ 2 := mul_one _
          have hB : (2 * (L_G : ℝ) / Real.sqrt (g₁ : ℝ)) * (Real.sqrt (g₂ : ℝ) * ((d * g : ℕ) : ℝ)) ≤
              6 * (L_G : ℝ) * ((d * g : ℕ) : ℝ) := by
            calc _ = (2 * (L_G : ℝ) * ((d * g : ℕ) : ℝ)) * (Real.sqrt (g₂ : ℝ) / Real.sqrt (g₁ : ℝ)) := by ring
              _ ≤ (2 * (L_G : ℝ) * ((d * g : ℕ) : ℝ)) * 3 := mul_le_mul_of_nonneg_left hg_ratio (by positivity)
              _ = 6 * (L_G : ℝ) * ((d * g : ℕ) : ℝ) := by ring
          have hL2 : 0 ≤ 2 * (L_G : ℝ) ^ 2 := by positivity
          have hexp : (2 * (L_G : ℝ) / Real.sqrt (g₁ : ℝ)) *
              (2 * (L_G : ℝ) / Real.sqrt (g₂ : ℝ) + Real.sqrt (g₂ : ℝ) * ((d * g : ℕ) : ℝ)) =
              (2 * (L_G : ℝ) / Real.sqrt (g₁ : ℝ)) * (2 * (L_G : ℝ) / Real.sqrt (g₂ : ℝ)) +
              (2 * (L_G : ℝ) / Real.sqrt (g₁ : ℝ)) * (Real.sqrt (g₂ : ℝ) * ((d * g : ℕ) : ℝ)) := by ring
          have hR' : 6 * (L_G : ℝ) * ((L_G : ℝ) + ((d * g : ℕ) : ℝ)) =
              4 * (L_G : ℝ) ^ 2 + 2 * (L_G : ℝ) ^ 2 + 6 * (L_G : ℝ) * ((d * g : ℕ) : ℝ) := by ring
          linarith only [hA, hB, hL2, hexp, hR']
        calc _ = ((g₁.divisors.card : ℝ) * D_q ^ 3) *
              ((2 * (L_G : ℝ) / Real.sqrt (g₁ : ℝ)) *
                (2 * (L_G : ℝ) / Real.sqrt (g₂ : ℝ) + Real.sqrt (g₂ : ℝ) * ((d * g : ℕ) : ℝ))) := by ring
          _ ≤ (D_q * D_q ^ 3) * (6 * (L_G : ℝ) * ((L_G : ℝ) + ((d * g : ℕ) : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hτg1 (by positivity)) hstep1 (by positivity) (by positivity)
          _ = _ := by ring
      set M_k : ℝ := 2 * D_q ^ 2 * ((L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + 2 * (R : ℝ) / (G : ℝ))
      have hk1 := hk_sum_bd s₁ hcop.2.1 hcop.2.2.2.2.2.1 ((by exact_mod_cast hs1B.2 : (s₁ : ℝ) ≤ (S_max : ℝ)).trans hSmax_le) hτs1 B_s1
      have hk2 := hk_sum_bd s₁' hcop.2.2.1 hcop.2.2.2.2.2.2.1 ((by exact_mod_cast hs1'B.2 : (s₁' : ℝ) ≤ (S_max : ℝ)).trans hSmax_le) hτs1' B_s1'
      have hsum4 : (∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
            ∑ ℓ₂ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
              ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
                ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
                  let x_dg : ZMod (d * g) :=
                    ((ℓ : ZMod (d * g)) * (a d r₂ : ZMod (d * g)) *
                        (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
                     (ℓ₂ : ZMod (d * g)) * (a d r₂' : ZMod (d * g)) *
                        (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) *
                    (a d r₁ : ZMod (d * g))⁻¹
                  let U_dg : ZMod (d * g) :=
                    x_dg + (k₁ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) +
                      ((a d r₁' : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹) * (k₂ : ZMod (d * g)) *
                        (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))
                  ‖kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) B_s2‖ *
                    ‖kloostermanSum s₂' ((ℓ₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) B_s2'‖ *
                    ‖kloostermanSum (d * g) U_dg y_dg‖ *
                    ‖kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁)) B_s1‖ *
                    ‖kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁')) B_s1'‖) ≤
          (D_q ^ 2 * Real.sqrt (s₂ : ℝ)) * (D_q ^ 2 * Real.sqrt (s₂' : ℝ)) *
            (6 * D_q ^ 4 * (L_G : ℝ) * ((L_G : ℝ) + ((d * g : ℕ) : ℝ))) * M_k ^ 2 := by
        refine (sum4_V0_factor_le
          (C₁ := D_q ^ 2 * Real.sqrt (s₂ : ℝ)) (C₂ := D_q ^ 2 * Real.sqrt (s₂' : ℝ))
          (C₃ := D_q ^ 3 * (2 * (L_G : ℝ) / Real.sqrt (g₂ : ℝ) + Real.sqrt (g₂ : ℝ) * ((d * g : ℕ) : ℝ)))
          (g₁ := fun ℓ : ℤ => ((Nat.gcd ℓ.natAbs g₁ : ℕ) : ℝ) / Real.sqrt (g₁ : ℝ))
          (g₂ := fun ℓ₂ : ℤ => ((Nat.gcd ℓ₂.natAbs g₂ : ℕ) : ℝ) / Real.sqrt (g₂ : ℝ))
          (fun _ _ => norm_nonneg (_ : ℂ)) (fun _ _ => norm_nonneg (_ : ℂ)) (fun _ _ => norm_nonneg (_ : ℂ))
          (fun _ _ => by positivity) (fun _ _ _ _ _ _ _ _ => norm_nonneg (_ : ℂ))
          (fun ℓ _ => hK_s2 ℓ) (fun ℓ₂ _ => hK_s2' ℓ₂)
          (fun ℓ _ k₁ _ k₂ _ => hℓ₂_bound ℓ k₁ k₂)
          (by positivity) (by positivity)).trans ?_
        have h1 : ((∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
              ((Nat.gcd ℓ.natAbs g₁ : ℕ) : ℝ) / Real.sqrt (g₁ : ℝ)) *
            (D_q ^ 3 * (2 * (L_G : ℝ) / Real.sqrt (g₂ : ℝ) + Real.sqrt (g₂ : ℝ) * ((d * g : ℕ) : ℝ)))) ≤
            6 * D_q ^ 4 * (L_G : ℝ) * ((L_G : ℝ) + ((d * g : ℕ) : ℝ)) :=
          (mul_le_mul_of_nonneg_right (sum_gcd_div_sqrt_Icc_le hLG hg1_pos) (by positivity)).trans hprod_ℓ
        have h2 : (∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
              ‖kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁)) B_s1‖) *
            (∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
              ‖kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁')) B_s1'‖) ≤
            M_k ^ 2 := by
          rw [sq]; exact mul_le_mul hk1 hk2 (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
          (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
          (by positivity)
      have hs_den : (S_min : ℝ) ^ 3 ≤ (s₁ : ℝ) * (s₁' : ℝ) * Real.sqrt (s₂ : ℝ) * Real.sqrt (s₂' : ℝ) := by
        have h1 : (S_min : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast hs1B.1
        have h2 : (S_min : ℝ) ≤ (s₁' : ℝ) := by exact_mod_cast hs1'B.1
        have h3 : Real.sqrt (S_min : ℝ) ≤ Real.sqrt (s₂ : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hs2B.1)
        have h4 : Real.sqrt (S_min : ℝ) ≤ Real.sqrt (s₂' : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hs2'B.1)
        have hsq : Real.sqrt (S_min : ℝ) * Real.sqrt (S_min : ℝ) = (S_min : ℝ) := Real.mul_self_sqrt hSmin_pos.le
        calc (S_min : ℝ) ^ 3 = (S_min : ℝ) * (S_min : ℝ) * (Real.sqrt (S_min : ℝ) * Real.sqrt (S_min : ℝ)) := by rw [hsq]; ring
          _ ≤ (s₁ : ℝ) * (s₁' : ℝ) * (Real.sqrt (s₂ : ℝ) * Real.sqrt (s₂' : ℝ)) :=
              mul_le_mul (mul_le_mul h1 h2 hSmin_pos.le (by positivity))
                (mul_le_mul h3 h4 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity) (by positivity)
          _ = _ := by ring
      have hs2_pos : (0 : ℝ) < (s₂ : ℝ) := Nat.cast_pos.mpr hcop.2.2.2.1
      have hs2'_pos : (0 : ℝ) < (s₂' : ℝ) := Nat.cast_pos.mpr hcop.2.2.2.2.1
      have hs2_sq : Real.sqrt (s₂ : ℝ) * Real.sqrt (s₂ : ℝ) = (s₂ : ℝ) := Real.mul_self_sqrt hs2_pos.le
      have hs2'_sq : Real.sqrt (s₂' : ℝ) * Real.sqrt (s₂' : ℝ) = (s₂' : ℝ) := Real.mul_self_sqrt hs2'_pos.le
      calc _ ≤ (1 / (((d * g : ℕ) : ℝ) ^ 2 * (s₁ : ℝ) * (s₁' : ℝ) * (s₂ : ℝ) * (s₂' : ℝ))) *
              ((D_q ^ 2 * Real.sqrt (s₂ : ℝ)) * (D_q ^ 2 * Real.sqrt (s₂' : ℝ)) *
                (6 * D_q ^ 4 * (L_G : ℝ) * ((L_G : ℝ) + ((d * g : ℕ) : ℝ))) * M_k ^ 2) :=
            mul_le_mul_of_nonneg_left hsum4 (by positivity)
        _ = (24 * D_q ^ 12 * (L_G : ℝ) * ((L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + 2 * (R : ℝ) / (G : ℝ)) ^ 2) *
              (((L_G : ℝ) + ((d * g : ℕ) : ℝ)) / ((d * g : ℕ) : ℝ) ^ 2) *
              (1 / ((s₁ : ℝ) * (s₁' : ℝ) * Real.sqrt (s₂ : ℝ) * Real.sqrt (s₂' : ℝ))) := by
            dsimp only [M_k]
            have hs1_pos : (0 : ℝ) < (s₁ : ℝ) := Nat.cast_pos.mpr hcop.2.1
            have hs1'_pos : (0 : ℝ) < (s₁' : ℝ) := Nat.cast_pos.mpr hcop.2.2.1
            have hdg_pos : (0 : ℝ) < ((d * g : ℕ) : ℝ) := Nat.cast_pos.mpr hcop.1
            have hs2q : Real.sqrt (s₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs2_pos).ne'
            have hs2'q : Real.sqrt (s₂' : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs2'_pos).ne'
            rw [← hs2_sq, ← hs2'_sq]
            simp only [Real.sqrt_mul_self (Real.sqrt_nonneg _)]
            field_simp [hdg_pos.ne', hs1_pos.ne', hs1'_pos.ne', hs2q, hs2'q]
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hs_den) (by positivity)
    · rw [dite_eq_right hcop, mul_zero]; positivity
  · rw [ite_eq_right hV, ite_eq_right hV, mul_zero]

private lemma type2_s3_V0_per_dg {R G H_G L_G : ℕ} {D_q : ℝ}
    {D_set : Finset ℕ} {R_set : ℕ → Finset ℕ} {a : ℕ → ℕ → ℤ}
    (hR : 1 ≤ R) (hG : 1 ≤ G) (hLG : 1 ≤ L_G) (h2G_le : 2 * G ≤ R) (hDq : 1 ≤ D_q)
    (hSratio : 2 * R / G ≤ 8 * (R / (2 * G)))
    (hRsub : ∀ d ∈ D_set, R_set d ⊆ (Finset.Icc R (2 * R)).filter (fun r : ℕ => Squarefree r ∧ d.Coprime r))
    (hτD : ∀ d ∈ D_set, (d.divisors.card : ℝ) ≤ D_q)
    (hτR : ∀ d ∈ D_set, ∀ r ∈ R_set d, (r.divisors.card : ℝ) ≤ D_q)
    (hac : ∀ d ∈ D_set, ∀ r ∈ R_set d, (a d r).natAbs.Coprime (d * r)) :
    let Sset : Finset ℕ := Finset.Icc (R / (2 * G)) (2 * R / G)
    let Hset : Finset ℤ := (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)
    let C_fac : ℝ := 24 * D_q ^ 12 * (L_G : ℝ) * ((L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + 2 * (R : ℝ) / (G : ℝ)) ^ 2
    let V0_card : ℝ := ((((Sset ×ˢ Sset ×ˢ Sset ×ˢ Sset) ×ˢ (Hset ×ˢ Hset ×ˢ Hset ×ˢ Hset)).filter
        (fun x =>
          let s₁ := x.1.1; let s₁' := x.1.2.1; let s₂ := x.1.2.2.1; let s₂' := x.1.2.2.2
          let h := x.2.1; let h' := x.2.2.1; let h₂ := x.2.2.2.1; let h₂' := x.2.2.2.2
          (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) = (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ)))).card : ℝ)
    type2S3AbsSum D_set R_set a G H_G L_G (· = 0) ≤
      ∑ d ∈ D_set, ∑ g ∈ Finset.Ico G (2 * G),
        (C_fac * (((L_G : ℝ) + ((d * g : ℕ) : ℝ)) / ((d * g : ℕ) : ℝ) ^ 2) *
          (1 / (((R / (2 * G) : ℕ) : ℝ) ^ 3)) * V0_card) := by
  intro Sset Hset C_fac V0_card
  set S_min : ℕ := R / (2 * G)
  set S_max : ℕ := 2 * R / G
  have hpt := type2_s3_V0_pt (Hset := Hset) hR hG hLG h2G_le hDq hSratio hRsub hτD hτR hac
  unfold type2S3AbsSum
  refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun g hg => ?_
  have hgI := Finset.mem_Ico.mp hg
  have hdiv_mem : ∀ r ∈ (R_set d).filter (fun r => g ∣ r), r / g ∈ Sset := fun r hr => by
    obtain ⟨hrm, hgr⟩ := Finset.mem_filter.mp hr
    have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hrm)).1
    have hgs : g * (r / g) = r := Nat.mul_div_cancel' hgr
    dsimp only [Sset, S_min, S_max]
    exact Finset.mem_Icc.mpr ⟨Nat.div_le_of_le_mul (calc R ≤ r := hrI.1
        _ = g * (r / g) := hgs.symm
        _ ≤ 2 * G * (r / g) := Nat.mul_le_mul_right _ hgI.2.le),
      (Nat.le_div_iff_mul_le hG).mpr (calc (r / g) * G = G * (r / g) := mul_comm _ _
        _ ≤ g * (r / g) := Nat.mul_le_mul_right _ hgI.1
        _ = r := hgs
        _ ≤ 2 * R := hrI.2)⟩
  have hdiv_inj : Set.InjOn (fun r => r / g) ((R_set d).filter (fun r => g ∣ r)) := by
    intro x hx y hy hxy
    dsimp only at hxy
    rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2,
        ← Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2, hxy]
  have hlift : ∀ (sub : Finset ℕ), sub ⊆ (R_set d).filter (fun r => g ∣ r) →
      ∀ (F : ℕ → ℝ), (∀ s ∈ Sset, 0 ≤ F s) → (∑ r ∈ sub, F (r / g)) ≤ ∑ s ∈ Sset, F s := fun sub hsub F hFnn => by
    have hinj : Set.InjOn (fun r => r / g) sub := hdiv_inj.mono hsub
    have himg : sub.image (fun r => r / g) ⊆ Sset := fun s hs => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs; exact hdiv_mem r (hsub hr)
    rw [← Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun s hs _ => hFnn s hs
  have hsub2 : ∀ r₁ r₁' : ℕ,
      (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g) ⊆
        (R_set d).filter (fun r => g ∣ r) := fun r₁ r₁' r₂ hr₂ =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr₂).1,
      (Finset.mem_filter.mp hr₂).2.1 ▸ Nat.gcd_dvd_right r₁ r₂⟩
  set K_dg : ℝ := C_fac * (((L_G : ℝ) + ((d * g : ℕ) : ℝ)) / ((d * g : ℕ) : ℝ) ^ 2) * (1 / ((S_min : ℝ) ^ 3))
  have hK_nn : 0 ≤ K_dg := by dsimp only [K_dg, C_fac]; positivity
  have hF4_nn : ∀ s₁ s₁' s₂ s₂' : ℕ, 0 ≤ ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset,
      if (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) - (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ)) = 0 then K_dg else 0 :=
    fun _ _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact hK_nn; exact le_rfl
  have hpt_r : (∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => g ∣ r₁),
      ∑ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => g ∣ r₁'),
        ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g),
          ∑ r₂' ∈ (R_set d).filter (fun r₂' : ℕ => Nat.gcd r₁ r₂' = g ∧ Nat.gcd r₁' r₂' = g),
            let s₁ := r₁ / g; let s₁' := r₁' / g; let s₂ := r₂ / g; let s₂' := r₂' / g
            1 / (((d * g : ℕ) : ℝ) ^ 2 * (s₁ : ℝ) * (s₁' : ℝ) * (s₂ : ℝ) * (s₂' : ℝ)) *
              ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset,
                if (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) - (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ)) = 0 then
                  if hcop : 1 ≤ d * g ∧ 1 ≤ s₁ ∧ 1 ≤ s₁' ∧ 1 ≤ s₂ ∧ 1 ≤ s₂' ∧
                      (d * g).Coprime s₁ ∧ (d * g).Coprime s₁' ∧
                      (d * g).Coprime s₂ ∧ (d * g).Coprime s₂' ∧
                      s₁.Coprime s₂ ∧ s₁'.Coprime s₂ ∧ s₁.Coprime s₂' ∧ s₁'.Coprime s₂' ∧
                      (a d r₁).natAbs.Coprime (d * g) ∧ (a d r₁').natAbs.Coprime (d * g) then
                    let : NeZero (d * g) := ⟨by omega⟩
                    let : NeZero s₁ := ⟨by omega⟩
                    let : NeZero s₁' := ⟨by omega⟩
                    let : NeZero s₂ := ⟨by omega⟩
                    let : NeZero s₂' := ⟨by omega⟩
                    let y_dg : ZMod (d * g) :=
                      (a d r₁ : ZMod (d * g)) *
                        ((↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
                          ((h : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
                           (h' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) -
                         (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
                          ((h₂ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
                           (h₂' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))))
                    let B_s2 : ZMod s₂ :=
                      ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂) -
                       (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) *
                      (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)
                    let B_s2' : ZMod s₂' :=
                      ((h₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂') -
                       (h₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) *
                      (a d r₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')
                    let B_s1 : ZMod s₁ :=
                      (a d r₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁) *
                        ((h : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁) -
                         (h₂ : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁))
                    let B_s1' : ZMod s₁' :=
                      (a d r₁' : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁') *
                        ((h₂' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁') -
                         (h' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁'))
                    ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
                      ∑ ℓ₂ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
                        ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
                          ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
                            let x_dg : ZMod (d * g) :=
                              ((ℓ : ZMod (d * g)) * (a d r₂ : ZMod (d * g)) *
                                  (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
                               (ℓ₂ : ZMod (d * g)) * (a d r₂' : ZMod (d * g)) *
                                  (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) *
                              (a d r₁ : ZMod (d * g))⁻¹
                            let U_dg : ZMod (d * g) :=
                              x_dg + (k₁ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) +
                                ((a d r₁' : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹) * (k₂ : ZMod (d * g)) *
                                  (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))
                            ‖kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) B_s2‖ *
                              ‖kloostermanSum s₂' ((ℓ₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) B_s2'‖ *
                              ‖kloostermanSum (d * g) U_dg y_dg‖ *
                              ‖kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁)) B_s1‖ *
                              ‖kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁')) B_s1'‖
                  else 0
                else 0) ≤
      ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => g ∣ r₁),
        ∑ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => g ∣ r₁'),
          ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g),
            ∑ r₂' ∈ (R_set d).filter (fun r₂' : ℕ => Nat.gcd r₁ r₂' = g ∧ Nat.gcd r₁' r₂' = g),
              ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset,
                let s₁ := r₁ / g; let s₁' := r₁' / g; let s₂ := r₂ / g; let s₂' := r₂' / g
                if (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) - (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ)) = 0 then K_dg else 0 := by
    refine Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₁' hr₁' =>
      Finset.sum_le_sum fun r₂ hr₂ => Finset.sum_le_sum fun r₂' hr₂' => ?_
    simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun h' hh' =>
      Finset.sum_le_sum fun h₂ hh₂ => Finset.sum_le_sum fun h₂' hh₂' =>
        hpt d hd g hg r₁ hr₁ r₁' hr₁' r₂ hr₂ r₂' hr₂' h hh h' hh' h₂ hh₂ h₂' hh₂'
  refine hpt_r.trans ?_
  refine (Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₁' _ => Finset.sum_le_sum fun r₂ _ =>
    hlift _ (hsub2 r₁ r₁') _ (fun s₂' _ => hF4_nn _ _ _ s₂')).trans ?_
  refine (Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₁' _ =>
    hlift _ (hsub2 r₁ r₁') _ (fun s₂ _ =>
      Finset.sum_nonneg fun s₂' _ => hF4_nn _ _ s₂ s₂')).trans ?_
  refine (Finset.sum_le_sum fun r₁ _ =>
    hlift _ (Finset.Subset.refl _) _ (fun s₁' _ => Finset.sum_nonneg fun s₂ _ =>
      Finset.sum_nonneg fun s₂' _ => hF4_nn _ s₁' s₂ s₂')).trans ?_
  refine (hlift _ (Finset.Subset.refl _) _ (fun s₁ _ => Finset.sum_nonneg fun s₁' _ =>
    Finset.sum_nonneg fun s₂ _ => Finset.sum_nonneg fun s₂' _ => hF4_nn s₁ s₁' s₂ s₂')).trans_eq ?_
  have hcard_eq : (∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, ∑ s₂ ∈ Sset, ∑ s₂' ∈ Sset,
        ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset,
          if (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) - (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ)) = 0 then (1 : ℝ) else 0) =
      V0_card := by
    dsimp only [V0_card]
    rw [Finset.card_filter, Nat.cast_sum]
    simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₁' _ =>
      Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun s₂' _ =>
        Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ =>
          Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun h₂' _ => ?_
    have hiff : ((s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) - (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ)) = 0) ↔
        (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) = (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ)) := sub_eq_zero
    by_cases hc : (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) = (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ))
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, Nat.cast_one]
    · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc, Nat.cast_zero]
  rw [← hcard_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₁ _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₁' _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₂ _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₂' _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h' _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₂ _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₂' _ => by split_ifs <;> ring

/-- Complete `V = 0` bound on `type2S3AbsSum`: uses `norm_kloostermanSum_sqf_le`,
`gcd_ratio_eq_of_mul_eq`, `sum_gcd_div_sqrt_Icc_le`, `sum_ell2_gcd_ramanujan_le`, and `card_V0_solutions_le`. -/
theorem type2_s3_V0_bound {D R G H_G L_G : ℕ} {D_q D_V : ℝ}
    {D_set : Finset ℕ} {R_set : ℕ → Finset ℕ} {a : ℕ → ℕ → ℤ}
    (hD : 1 ≤ D) (hR : 1 ≤ R) (hG : 1 ≤ G) (hHG : 1 ≤ H_G) (hLG : 1 ≤ L_G)
    (h2G : 2 * G * H_G ≤ R) (hDq : 1 ≤ D_q) (hDV : 1 ≤ D_V)
    (hDsub : D_set ⊆ Finset.Icc D (2 * D))
    (hRsub : ∀ d ∈ D_set, R_set d ⊆ (Finset.Icc R (2 * R)).filter (fun r : ℕ => Squarefree r ∧ d.Coprime r))
    (hτD : ∀ d ∈ D_set, (d.divisors.card : ℝ) ≤ D_q)
    (hτR : ∀ d ∈ D_set, ∀ r ∈ R_set d, (r.divisors.card : ℝ) ≤ D_q)
    (hac : ∀ d ∈ D_set, ∀ r ∈ R_set d, (a d r).natAbs.Coprime (d * r))
    (hτ_V : ∀ m : ℕ, 1 ≤ m → m ≤ 4 * (2 * R / G) ^ 2 * H_G → (m.divisors.card : ℝ) ≤ D_V) :
    type2S3AbsSum D_set R_set a G H_G L_G (· = 0) ≤
      67108864 * D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ) / (G : ℝ)) + 1) *
        ((L_G : ℝ) / ((D : ℝ) * (G : ℝ)) + 1) * (L_G : ℝ) * (H_G : ℝ) ^ 2 *
        ((L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + 2 * (R : ℝ) / (G : ℝ)) ^ 2 := by
  have h2G_le : 2 * G ≤ R := by nlinarith
  set S_min : ℕ := R / (2 * G)
  set S_max : ℕ := 2 * R / G
  have hSmin : 1 ≤ S_min := Nat.div_pos h2G_le (by omega)
  have hSmax_ge : S_min ≤ S_max := by
    have h1 : R / (2 * G) ≤ R / G := Nat.div_le_div_left (by omega) hG
    exact h1.trans (Nat.div_le_div_right (by omega))
  have hSmax1 : 1 ≤ S_max := hSmin.trans hSmax_ge
  have hHG_le_Smax : H_G ≤ S_max := (Nat.le_div_iff_mul_le hG).mpr (by nlinarith)
  have hSratio : S_max ≤ 8 * S_min := by
    have hq := Nat.div_add_mod R (2 * G)
    have hrem : R % (2 * G) < 2 * G := Nat.mod_lt R (by omega)
    have h1 : R < 2 * G * (S_min + 1) := by dsimp only [S_min]; nlinarith
    have h2 : S_min + 1 ≤ 2 * S_min := by omega
    have h3 : 2 * R ≤ G * (8 * S_min) := by nlinarith
    exact Nat.div_le_of_le_mul h3
  have hSmax_le : (S_max : ℝ) ≤ 2 * (R : ℝ) / (G : ℝ) := by
    simpa [Nat.cast_mul] using (Nat.cast_div_le (m := 2 * R) (n := G) (α := ℝ))
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have hSmin_pos : (0 : ℝ) < (S_min : ℝ) := Nat.cast_pos.mpr hSmin
  set Sset : Finset ℕ := Finset.Icc S_min S_max
  set Hset : Finset ℤ := (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)
  set C_fac : ℝ := 24 * D_q ^ 12 * (L_G : ℝ) * ((L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + 2 * (R : ℝ) / (G : ℝ)) ^ 2
  set V0_card : ℝ := ((((Sset ×ˢ Sset ×ˢ Sset ×ˢ Sset) ×ˢ (Hset ×ˢ Hset ×ˢ Hset ×ˢ Hset)).filter
      (fun x =>
        let s₁ := x.1.1; let s₁' := x.1.2.1; let s₂ := x.1.2.2.1; let s₂' := x.1.2.2.2
        let h := x.2.1; let h' := x.2.2.1; let h₂ := x.2.2.2.1; let h₂' := x.2.2.2.2
        (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) = (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ)))).card : ℝ)
  have hV0_le : V0_card ≤ 128 * (S_max : ℝ) ^ 3 * (H_G : ℝ) ^ 2 * D_V * (Real.log (2 * (R : ℝ) / (G : ℝ)) + 1) := by
    refine (card_V0_solutions_le hSmin hSmax_ge hSratio hHG hHG_le_Smax hDV hτ_V).trans ?_
    have hlog_le : Real.log (S_max : ℝ) + 1 ≤ Real.log (2 * (R : ℝ) / (G : ℝ)) + 1 := by
      have := Real.log_le_log (Nat.cast_pos.mpr hSmax1) hSmax_le
      linarith only [this]
    exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hper_all := type2_s3_V0_per_dg (H_G := H_G) hR hG hLG h2G_le hDq hSratio hRsub hτD hτR hac
  -- Step 3: Sum `(L_G + d * g) / (d * g)^2` over `(d, g)` and cancel `S_max^3 / S_min^3 ≤ 512`!
  have hsum_dg : (∑ d ∈ D_set, ∑ g ∈ Finset.Ico G (2 * G),
        (((L_G : ℝ) + ((d * g : ℕ) : ℝ)) / ((d * g : ℕ) : ℝ) ^ 2)) ≤
      2 * ((L_G : ℝ) / ((D : ℝ) * (G : ℝ)) + 1) := by
    have hDcard : (D_set.card : ℝ) ≤ 2 * (D : ℝ) := by
      have : D_set.card ≤ 2 * D := (Finset.card_le_card hDsub).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast this
    have hGcard : ((Finset.Ico G (2 * G)).card : ℝ) = (G : ℝ) := by
      have : (Finset.Ico G (2 * G)).card = G := by rw [Nat.card_Ico]; omega
      exact_mod_cast this
    have hpt_dg : ∀ d ∈ D_set, ∀ g ∈ Finset.Ico G (2 * G),
        ((L_G : ℝ) + ((d * g : ℕ) : ℝ)) / ((d * g : ℕ) : ℝ) ^ 2 ≤
        (L_G : ℝ) / ((D : ℝ) * (G : ℝ)) ^ 2 + 1 / ((D : ℝ) * (G : ℝ)) := by
      intro d hd g hg
      have hdI := Finset.mem_Icc.mp (hDsub hd)
      have hgI := Finset.mem_Ico.mp hg
      have hdg_ge : (D : ℝ) * (G : ℝ) ≤ ((d * g : ℕ) : ℝ) := by
        rw [Nat.cast_mul]; exact mul_le_mul (by exact_mod_cast hdI.1) (by exact_mod_cast hgI.1) (by positivity) (by positivity)
      have hdg_pos : (0 : ℝ) < ((d * g : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hdg_ge
      have h1 : ((L_G : ℝ) + ((d * g : ℕ) : ℝ)) / ((d * g : ℕ) : ℝ) ^ 2 =
          (L_G : ℝ) / ((d * g : ℕ) : ℝ) ^ 2 + 1 / ((d * g : ℕ) : ℝ) := by field_simp [hdg_pos.ne']
      rw [h1]
      exact add_le_add
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hdg_ge 2))
        (one_div_le_one_div_of_le (by positivity) hdg_ge)
    calc _ ≤ ∑ _d ∈ D_set, ∑ _g ∈ Finset.Ico G (2 * G),
            ((L_G : ℝ) / ((D : ℝ) * (G : ℝ)) ^ 2 + 1 / ((D : ℝ) * (G : ℝ))) :=
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun g hg => hpt_dg d hd g hg
      _ = (D_set.card : ℝ) * (G : ℝ) * ((L_G : ℝ) / ((D : ℝ) * (G : ℝ)) ^ 2 + 1 / ((D : ℝ) * (G : ℝ))) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hGcard]; ring
      _ ≤ (2 * (D : ℝ)) * (G : ℝ) * ((L_G : ℝ) / ((D : ℝ) * (G : ℝ)) ^ 2 + 1 / ((D : ℝ) * (G : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDcard hGpos.le) (by positivity)
      _ = 2 * ((L_G : ℝ) / ((D : ℝ) * (G : ℝ)) + 1) := by field_simp [hDpos.ne', hGpos.ne']
  have hlog : 0 ≤ Real.log (2 * (R : ℝ) / (G : ℝ)) := by
    apply Real.log_nonneg; rw [one_le_div hGpos]
    have : G ≤ 2 * R := by omega
    exact_mod_cast this
  have hratio3 : (1 / ((S_min : ℝ) ^ 3)) * (S_max : ℝ) ^ 3 ≤ 512 := by
    have h1 : (S_max : ℝ) ≤ 8 * (S_min : ℝ) := by exact_mod_cast hSratio
    have h2 : (S_max : ℝ) ^ 3 ≤ (8 * (S_min : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
    calc (1 / ((S_min : ℝ) ^ 3)) * (S_max : ℝ) ^ 3 ≤ (1 / ((S_min : ℝ) ^ 3)) * (8 * (S_min : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 512 := by field_simp [hSmin_pos.ne']; ring
  calc type2S3AbsSum D_set R_set a G H_G L_G (· = 0)
      ≤ ∑ d ∈ D_set, ∑ g ∈ Finset.Ico G (2 * G),
          (C_fac * (((L_G : ℝ) + ((d * g : ℕ) : ℝ)) / ((d * g : ℕ) : ℝ) ^ 2) * (1 / ((S_min : ℝ) ^ 3)) * V0_card) :=
        hper_all
    _ = C_fac * (1 / ((S_min : ℝ) ^ 3)) * V0_card *
          ∑ d ∈ D_set, ∑ g ∈ Finset.Ico G (2 * G), (((L_G : ℝ) + ((d * g : ℕ) : ℝ)) / ((d * g : ℕ) : ℝ) ^ 2) := by
        calc _ = ∑ d ∈ D_set, (C_fac * (1 / ((S_min : ℝ) ^ 3)) * V0_card) *
                ∑ g ∈ Finset.Ico G (2 * G), (((L_G : ℝ) + ((d * g : ℕ) : ℝ)) / ((d * g : ℕ) : ℝ) ^ 2) := by
              refine Finset.sum_congr rfl fun d _ => ?_; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun g _ => by ring
          _ = _ := (Finset.mul_sum _ _ _).symm
    _ ≤ C_fac * (1 / ((S_min : ℝ) ^ 3)) *
          (128 * (S_max : ℝ) ^ 3 * (H_G : ℝ) ^ 2 * D_V * (Real.log (2 * (R : ℝ) / (G : ℝ)) + 1)) *
          (2 * ((L_G : ℝ) / ((D : ℝ) * (G : ℝ)) + 1)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hV0_le (by positivity)) hsum_dg
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = (256 * C_fac * (H_G : ℝ) ^ 2 * D_V * (Real.log (2 * (R : ℝ) / (G : ℝ)) + 1) *
          ((L_G : ℝ) / ((D : ℝ) * (G : ℝ)) + 1)) * ((1 / ((S_min : ℝ) ^ 3)) * (S_max : ℝ) ^ 3) := by ring
    _ ≤ (256 * C_fac * (H_G : ℝ) ^ 2 * D_V * (Real.log (2 * (R : ℝ) / (G : ℝ)) + 1) *
          ((L_G : ℝ) / ((D : ℝ) * (G : ℝ)) + 1)) * 512 :=
        mul_le_mul_of_nonneg_left hratio3 (by positivity)
    _ = 3145728 * D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ) / (G : ℝ)) + 1) *
          ((L_G : ℝ) / ((D : ℝ) * (G : ℝ)) + 1) * (L_G : ℝ) * (H_G : ℝ) ^ 2 *
          ((L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + 2 * (R : ℝ) / (G : ℝ)) ^ 2 := by
        dsimp only [C_fac]; ring
    _ ≤ 67108864 * D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ) / (G : ℝ)) + 1) *
          ((L_G : ℝ) / ((D : ℝ) * (G : ℝ)) + 1) * (L_G : ℝ) * (H_G : ℝ) ^ 2 *
          ((L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + 2 * (R : ℝ) / (G : ℝ)) ^ 2 := by
        have hnn : 0 ≤ 63963136 * D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ) / (G : ℝ)) + 1) *
            ((L_G : ℝ) / ((D : ℝ) * (G : ℝ)) + 1) * (L_G : ℝ) * (H_G : ℝ) ^ 2 *
            ((L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + 2 * (R : ℝ) / (G : ℝ)) ^ 2 := by
          have hlog : 0 ≤ Real.log (2 * (R : ℝ) / (G : ℝ)) := by
            apply Real.log_nonneg; rw [one_le_div hGpos]
            have : G ≤ 2 * R := by omega
            exact_mod_cast this
          positivity
        linarith only [hnn]

end
end MaynardPascadi.Part1Type2S3

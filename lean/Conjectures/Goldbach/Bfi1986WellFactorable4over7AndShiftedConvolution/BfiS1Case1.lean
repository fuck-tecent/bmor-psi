import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Case1Slice

/-!
Layer 2D Part 3E-2 (`BfiS1Case1`):
Complete Case 1 (`X^(1/3 - ε/40) ≤ K₁ ≤ X^(3/7)`) bound `stage1S1TruncPerGCoprime_case1_bound`.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Bfi47Spec.Exc Bfi47Spec.Weighted Bfi47Spec.Watt Bfi47Spec.Sparse Bfi47Spec.Bilinear

noncomputable section

set_option maxHeartbeats 3200000 in
/-- Complete Case 1 (`X^(1/3 - ε/40) ≤ K₁ ≤ X^(3/7)`) bound for `stage1S1TruncPerGCoprime`! -/
theorem stage1S1TruncPerGCoprime_case1_bound {a : ℤ} {ε : ℝ}
    (ha : a ≠ 0) (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) :
    ∃ X₀ : ℝ, Real.exp 2000 ≤ X₀ ∧
      ∀ (X : ℕ), X₀ ≤ (X : ℝ) →
        ∀ (M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ),
          1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
          1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 2 * K₁ →
          (X : ℝ) ^ ((1 : ℝ) / 3 - ε / 40) ≤ (K₁ : ℝ) →
          (K₁ : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 7) →
          (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
          M₂ * K₂ ≤ X →
          1 ≤ D₁ → D₁ ≤ D₂ → D₂ ≤ 2 * D₁ →
          1 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
          (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) →
          (R₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ) →
          (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 5) ≤ ((D₁ * R₁ : ℕ) : ℝ) →
          ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) →
          ∀ (β : ℕ → ℂ) (γr : ℕ → ℝ),
            (∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ 1) →
            (∀ r, |γr r| ≤ 1) →
            let Dset := (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs)
            let Rset := (Finset.Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs)
            let Gset := (Finset.Icc 1 R₂).filter (fun g => Odd g ∧ Nat.Coprime g a.natAbs)
            ∀ g ∈ Gset,
              let L_g : ℝ := (D₁ : ℝ) * (R₁ : ℝ) ^ 2 / (g : ℝ)
              let H_g : ℕ := ⌊(8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊
              ‖stage1S1TruncPerGCoprime a M₁ g H_g Dset Rset γr K₁ K₂ β‖ ≤
                (1 / 128 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) / (g : ℝ) := by
  obtain ⟨C_in2, X₀_in2, hCin2_pos, _, hIn2_all⟩ := case1_in2_shell_bound ha hε hε_le
  obtain ⟨C_di, hCdi_pos, hDi⟩ := exists_dyadPartInv_C4_bound
  obtain ⟨C_m6, hCm6_pos, hCm6⟩ := exists_mellinSepInvS32_fourier_bound_N 6
  let N_bdy : ℕ := ⌈4000 / ε⌉₊
  obtain ⟨C_dec, hCdec_pos, hDec⟩ := schwartz_fourier_decay dispPhiS N_bdy
  obtain ⟨Cdiv, hCdiv_pos, hDiv⟩ := exists_divisors_card_le_rpow (η := ε / 200) (by positivity)
  let K_main : ℝ := 100000000000 * Real.pi * C_m6 * C_di * Real.sqrt (Cdiv * C_in2) + 1
  have hKmain_pos : 0 < K_main := by positivity
  have hev : ∀ᶠ x : ℝ in atTop,
      X₀_in2 ≤ x ∧ Real.exp 2000 ≤ x ∧
      (1000000 : ℝ) ≤ x ∧
      K_main * (Real.log x) ^ 4 ≤ (1 / 256 : ℝ) * x ^ (7 * ε / 100) ∧
      (100000 : ℝ) * C_dec * x ^ (10 : ℕ) ≤ (1 / 256 : ℝ) * x ^ (19 : ℕ) := by
    have h1 : ∀ᶠ x : ℝ in atTop, X₀_in2 ≤ x := eventually_ge_atTop _
    have h2 : ∀ᶠ x : ℝ in atTop, Real.exp 2000 ≤ x := eventually_ge_atTop _
    have h3 : ∀ᶠ x : ℝ in atTop, (1000000 : ℝ) ≤ x := eventually_ge_atTop _
    have h4 : ∀ᶠ x : ℝ in atTop, K_main * (Real.log x) ^ 4 ≤ (1 / 256 : ℝ) * x ^ (7 * ε / 100) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (show (0 : ℝ) < 7 * ε / 100 by positivity)).bound
        (show 0 < (1 / 256 : ℝ) / K_main by positivity)
      filter_upwards [ho, eventually_ge_atTop (Real.exp 2000)] with x hx hx2000
      have hlog_pos : 0 < Real.log x := by
        have : 2000 ≤ Real.log x := by rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hx2000
        linarith only [this]
      have hxpos : 0 < x := (Real.exp_pos 2000).trans_le hx2000
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _), Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)] at hx
      rw [show (Real.log x) ^ (4 : ℕ) = (Real.log x) ^ (4 : ℝ) from (Real.rpow_natCast _ 4).symm]
      calc K_main * (Real.log x) ^ (4 : ℝ) ≤ K_main * ((1 / 256 : ℝ) / K_main * x ^ (7 * ε / 100)) :=
            mul_le_mul_of_nonneg_left hx hKmain_pos.le
        _ = (1 / 256 : ℝ) * x ^ (7 * ε / 100) := by field_simp [hKmain_pos.ne']
    have h5 : ∀ᶠ x : ℝ in atTop, (100000 : ℝ) * C_dec * x ^ (10 : ℕ) ≤ (1 / 256 : ℝ) * x ^ (19 : ℕ) := by
      filter_upwards [eventually_ge_atTop (max 1 (256 * 100000 * C_dec))] with x hx
      have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
      have hxc : 256 * 100000 * C_dec ≤ x := (le_max_right _ _).trans hx
      calc (100000 : ℝ) * C_dec * x ^ (10 : ℕ) = (1 / 256 : ℝ) * (256 * 100000 * C_dec) * x ^ (10 : ℕ) := by ring
        _ ≤ (1 / 256 : ℝ) * x * x ^ (10 : ℕ) := by gcongr
        _ = (1 / 256 : ℝ) * x ^ (11 : ℕ) := by ring
        _ ≤ (1 / 256 : ℝ) * x ^ (19 : ℕ) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by decide)) (by norm_num)
    filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5 using ⟨hx1, hx2, hx3, hx4, hx5⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨max X₀ (Real.exp 2000), le_max_right _ _, ?_⟩
  intro X hX M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
    hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
    hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_lo hDR_hi
    β γr hβ1 hγr Dset Rset Gset g hg L_g H_g
  obtain ⟨hX_in2, hX_exp, hX_big, hLog4_dom, hBdy_dom⟩ := hX₀ (X : ℝ) ((le_max_left _ _).trans hX)
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2000) hX_exp
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith only [Real.add_one_le_exp (2000 : ℝ), hX_exp]
  have hlX_2000 : (2000 : ℝ) ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hX_exp
  have hlX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlX_2000]
  have hg1 : 1 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
  have hg2 : g ≤ R₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).2
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by positivity
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by positivity
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by positivity
  have hR₁_pos : (0 : ℝ) < (R₁ : ℝ) := by positivity
  have hg_pos : (0 : ℝ) < (g : ℝ) := by positivity
  have hLg_pos : 0 < L_g := by dsimp only [L_g]; positivity
  -- Degenerate cases: `H_g = 0` or `K₁ < D₁ * g` ⇒ `stage1S1TruncPerGCoprime = 0`!
  by_cases hHg0 : H_g = 0
  · have h0 : stage1S1TruncPerGCoprime a M₁ g H_g Dset Rset γr K₁ K₂ β = 0 := by
      unfold stage1S1TruncPerGCoprime; dsimp only; rw [hHg0]
      have hem : ({(0 : ℤ)} : Finset ℤ).filter (fun h : ℤ => h ≠ 0) = ∅ := by decide
      simp [hem]
    rw [h0, norm_zero]; positivity
  have hHg1 : 1 ≤ H_g := Nat.pos_of_ne_zero hHg0
  by_cases hDg_lt : K₁ < D₁ * g
  · have h0 : stage1S1TruncPerGCoprime a M₁ g H_g Dset Rset γr K₁ K₂ β = 0 := by
      unfold stage1S1TruncPerGCoprime; dsimp only
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r₁' _ => Finset.sum_eq_zero fun r₂' _ => ?_
      split_ifs
      · suffices hs : (∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
              if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                β k₁ * starRingEnd ℂ (β k₂) *
                  ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (fun h => h ≠ 0),
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)) *
                    s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * h)
              else 0) = 0 by rw [hs, mul_zero]
        refine Finset.sum_eq_zero fun k₁ hk₁ => Finset.sum_eq_zero fun k₂ hk₂ => ite_eq_right fun hc => ?_
        have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hk1I := Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1
        have hk2I := Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1
        rcases lt_or_gt_of_ne hc.1 with hlt | hgt
        · obtain ⟨q, hq⟩ : d * g ∣ k₂ - k₁ := (Nat.modEq_iff_dvd' hlt.le).mp hc.2.2.1
          have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq; omega
          have : D₁ * g ≤ k₂ - k₁ := (Nat.mul_le_mul_right g hd1).trans (hq ▸ Nat.le_mul_of_pos_right _ hq1)
          omega
        · obtain ⟨q, hq⟩ : d * g ∣ k₁ - k₂ := (Nat.modEq_iff_dvd' hgt.le).mp hc.2.2.1.symm
          have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq; omega
          have : D₁ * g ≤ k₁ - k₂ := (Nat.mul_le_mul_right g hd1).trans (hq ▸ Nat.le_mul_of_pos_right _ hq1)
          omega
      · rfl
    rw [h0, norm_zero]; positivity
  have hDg : D₁ * g ≤ K₁ := by omega
  -- Shared bounds on `Dset`, `R'set`, `L_H := Nat.log 2 H_g + 1`!
  set R'set : Finset ℕ := (Finset.Icc 1 (Rset.sup id)).filter fun r' => g * r' ∈ Rset
  have hDset_prop : ∀ d ∈ Dset, D₁ ≤ d ∧ d ≤ D₂ := fun d hd => Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
  have hDcard : (Dset.card : ℝ) ≤ 2 * (D₁ : ℝ) := by
    have : Dset.card ≤ 2 * D₁ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  have hR'set_prop : ∀ r' ∈ R'set, Odd r' ∧ (R₁ : ℝ) / (g : ℝ) ≤ (r' : ℝ) ∧ (r' : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) := fun r' hr' => by
    have hgr := (Finset.mem_filter.mp hr').2
    obtain ⟨hI, hodd, _⟩ := Finset.mem_filter.mp hgr
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hI
    refine ⟨hodd.of_dvd_nat (dvd_mul_left r' g), ?_, ?_⟩
    · rw [div_le_iff₀ hg_pos]
      have h0 : (R₁ : ℝ) ≤ (g : ℝ) * (r' : ℝ) := by exact_mod_cast h1
      linarith only [h0]
    · rw [le_div_iff₀ hg_pos]
      have h0 : (g : ℝ) * (r' : ℝ) ≤ 2 * (R₁ : ℝ) := by exact_mod_cast h2.trans hR₂
      linarith only [h0]
  have hR'card : (R'set.card : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) := by
    have hsub : R'set ⊆ Finset.Icc 1 ⌊2 * (R₁ : ℝ) / (g : ℝ)⌋₊ := fun r' hr' =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hr').1).1, Nat.le_floor (hR'set_prop r' hr').2.2⟩
    have hc : R'set.card ≤ ⌊2 * (R₁ : ℝ) / (g : ℝ)⌋₊ := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    exact (by exact_mod_cast hc : _ ≤ (⌊2 * (R₁ : ℝ) / (g : ℝ)⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  have hL_bds : ∀ d ∈ Dset, ∀ r₁' ∈ R'set, ∀ r₂' ∈ R'set,
      L_g ≤ ((d * g * r₁' * r₂' : ℕ) : ℝ) ∧ ((d * g * r₁' * r₂' : ℕ) : ℝ) ≤ 8 * L_g := fun d hd r₁' hr₁' r₂' hr₂' => by
    have hdI := hDset_prop d hd; have hr1I := hR'set_prop r₁' hr₁'; have hr2I := hR'set_prop r₂' hr₂'
    have hd1R : (D₁ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdI.1
    have hd2R : (d : ℝ) ≤ 2 * (D₁ : ℝ) := by exact_mod_cast hdI.2.trans hD₂
    push_cast; unfold L_g
    constructor
    · calc (D₁ : ℝ) * (R₁ : ℝ) ^ 2 / (g : ℝ) = (D₁ : ℝ) * (g : ℝ) * ((R₁ : ℝ) / (g : ℝ)) * ((R₁ : ℝ) / (g : ℝ)) := by
            field_simp [hg_pos.ne']
        _ ≤ (d : ℝ) * (g : ℝ) * (r₁' : ℝ) * (r₂' : ℝ) := by gcongr; exact hr1I.2.1; exact hr2I.2.1
    · calc (d : ℝ) * (g : ℝ) * (r₁' : ℝ) * (r₂' : ℝ)
          ≤ (2 * (D₁ : ℝ)) * (g : ℝ) * (2 * (R₁ : ℝ) / (g : ℝ)) * (2 * (R₁ : ℝ) / (g : ℝ)) := by gcongr; exact hr1I.2.2; exact hr2I.2.2
        _ = 8 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / (g : ℝ)) := by field_simp [hg_pos.ne']; ring
  set L_H : ℕ := Nat.log 2 H_g + 1
  have h2LH_le : (2 : ℝ) ^ L_H ≤ 16 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ))) * (X : ℝ) ^ (ε / 200) := by
    have h1 : 2 ^ L_H ≤ 2 * H_g := by
      unfold L_H; rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    have h2 : (H_g : ℝ) ≤ (8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200) := Nat.floor_le (by positivity)
    calc (2 : ℝ) ^ L_H ≤ 2 * (H_g : ℝ) := by exact_mod_cast h1
      _ ≤ 2 * ((8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 16 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ))) * (X : ℝ) ^ (ε / 200) := by dsimp only [L_g]; ring
  have hLH_log : ((L_H + 1 : ℕ) : ℝ) ≤ 8 * Real.log (X : ℝ) := by
    have hDR_2X : (D₁ : ℝ) * (R₁ : ℝ) ≤ 2 * (X : ℝ) := by
      have h1 : ((D₁ * R₁ : ℕ) : ℝ) ≤ ((D₂ * R₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hD hR
      have h2 := h1.trans (hDR_hi.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])).trans_eq (Real.rpow_one _)) (by norm_num)))
      push_cast at h2; exact h2
    have hR_2X : (R₁ : ℝ) ≤ 2 * (X : ℝ) := (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hD₁ : (1 : ℝ) ≤ (D₁ : ℝ))).trans hDR_2X
    have hHg_le : (H_g : ℝ) ≤ (X : ℝ) ^ (4 : ℕ) := by
      have hXeps : (X : ℝ) ^ (ε / 200) ≤ (X : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_le])).trans_eq (Real.rpow_one _)
      have h1 : (H_g : ℝ) ≤ 8 * ((D₁ : ℝ) * (R₁ : ℝ) * (R₁ : ℝ)) * (X : ℝ) ^ (ε / 200) := by
        have hfl := Nat.floor_le (a := (8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200)) (by positivity)
        refine hfl.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        dsimp only [L_g]; rw [show 8 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / (g : ℝ)) / (M₁ : ℝ) =
            8 * ((D₁ : ℝ) * (R₁ : ℝ) * (R₁ : ℝ)) / ((g : ℝ) * (M₁ : ℝ)) by ring]
        exact div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos hg1 hM₁)
      calc (H_g : ℝ) ≤ 8 * ((2 * (X : ℝ)) * (2 * (X : ℝ))) * (X : ℝ) :=
            h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hDR_2X hR_2X (by positivity) (by positivity)) (by norm_num)) hXeps (by positivity) (by positivity))
        _ = 32 * (X : ℝ) ^ (3 : ℕ) := by ring
        _ ≤ (X : ℝ) * (X : ℝ) ^ (3 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hX_big]) (by positivity)
        _ = (X : ℝ) ^ (4 : ℕ) := by ring
    have hp : (2 : ℝ) ^ Nat.log 2 H_g ≤ (X : ℝ) ^ (4 : ℕ) :=
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : H_g ≠ 0) : (2 : ℝ) ^ Nat.log 2 H_g ≤ (H_g : ℝ)).trans hHg_le
    have h1 := Real.log_le_log (by positivity) hp
    rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1
    have hln2 : (3 / 5 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    unfold L_H; push_cast; nlinarith only [h1, hln2, hlX_2000, Nat.cast_nonneg (α := ℝ) (Nat.log 2 H_g)]
  -- Step 1: Split `h ∈ (Icc (-H_g) H_g).filter (· ≠ 0)` into `s_h ∈ {1, -1}` and `sharp_Icc_eq_dyadPart_sub_boundary`!
  let S_smooth (s_h : ℤ) (k_h : ℕ) : ℂ :=
    ∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
      if r₁'.Coprime r₂' then
        let L : ℕ := d * g * r₁' * r₂'
        ((γr (g * r₁') * γr (g * r₂') * ((M₁ : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
              if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                let f' : ℤ := ((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)
                β k₁ * starRingEnd ℂ (β k₂) *
                  ∑ h ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_h⌋₊,
                    dyadPart k_h (h : ℝ) *
                    𝓕 (dispPhiS : ℝ → ℂ) (((s_h : ℝ) * (h : ℝ)) * (M₁ : ℝ) / (L : ℝ)) *
                    s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * f' * (s_h * (h : ℤ)))
              else 0
      else 0
  let S_bdy (s_h : ℤ) : ℂ :=
    ∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
      if r₁'.Coprime r₂' then
        let L : ℕ := d * g * r₁' * r₂'
        ((γr (g * r₁') * γr (g * r₂') * ((M₁ : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
              if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                let f' : ℤ := ((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)
                β k₁ * starRingEnd ℂ (β k₂) *
                  ∑ h ∈ Finset.Icc (H_g + 1) (2 * 2 ^ L_H),
                    (∑ k_h ∈ Finset.range (L_H + 1), dyadPart k_h (h : ℝ)) *
                    𝓕 (dispPhiS : ℝ → ℂ) (((s_h : ℝ) * (h : ℝ)) * (M₁ : ℝ) / (L : ℝ)) *
                    s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * f' * (s_h * (h : ℤ)))
              else 0
      else 0
  have hsplit_bdy :
      stage1S1TruncPerGCoprime a M₁ g H_g Dset Rset γr K₁ K₂ β =
        ((∑ k_h ∈ Finset.range (L_H + 1), S_smooth 1 k_h) + (∑ k_h ∈ Finset.range (L_H + 1), S_smooth (-1) k_h)) -
        (S_bdy 1 + S_bdy (-1)) := by
    unfold stage1S1TruncPerGCoprime
    dsimp only [S_smooth, S_bdy]
    have hpull_k : ∀ s_h : ℤ,
        (∑ k_h ∈ Finset.range (L_H + 1), S_smooth s_h k_h) - S_bdy s_h =
        ∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
          if r₁'.Coprime r₂' then
            let L : ℕ := d * g * r₁' * r₂'
            ((γr (g * r₁') * γr (g * r₂') * ((M₁ : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
              ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                  if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                    let f' : ℤ := ((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)
                    β k₁ * starRingEnd ℂ (β k₂) *
                      ∑ h ∈ Finset.Icc 1 H_g,
                        𝓕 (dispPhiS : ℝ → ℂ) (((s_h : ℝ) * (h : ℝ)) * (M₁ : ℝ) / (L : ℝ)) *
                        s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * f' * (s_h * (h : ℤ)))
                  else 0
          else 0 := fun s_h => by
      dsimp only [S_smooth, S_bdy]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := Finset.range (L_H + 1)) (t := R'set)]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r₁' _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r₂' _ => ?_
      by_cases hcop : r₁'.Coprime r₂'
      · simp_rw [ite_eq_left hcop, ← Finset.mul_sum, ← mul_sub]
        congr 1
        rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        by_cases hc : k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
        · simp_rw [ite_eq_left hc, ← Finset.mul_sum, ← mul_sub]
          congr 1
          have hsh := sharp_Icc_eq_dyadPart_sub_boundary hHg1 (fun h : ℕ =>
            𝓕 (dispPhiS : ℝ → ℂ) (((s_h : ℝ) * (h : ℝ)) * (M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)) *
            s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ))))
          rw [hsh]; refine congrArg₂ (· - ·) ?_ ?_
          · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
          · refine Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
        · simp_rw [ite_eq_right hc, Finset.sum_const_zero, sub_self]
      · simp_rw [ite_eq_right hcop, Finset.sum_const_zero, sub_self]
    have hre : ((∑ k_h ∈ Finset.range (L_H + 1), S_smooth 1 k_h) + (∑ k_h ∈ Finset.range (L_H + 1), S_smooth (-1) k_h)) -
        (S_bdy 1 + S_bdy (-1)) =
        ((∑ k_h ∈ Finset.range (L_H + 1), S_smooth 1 k_h) - S_bdy 1) +
        ((∑ k_h ∈ Finset.range (L_H + 1), S_smooth (-1) k_h) - S_bdy (-1)) := by ring
    rw [hre, hpull_k 1, hpull_k (-1), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r₁' _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r₂' _ => ?_
    by_cases hcop : r₁'.Coprime r₂'
    · rw [ite_eq_left hcop, ite_eq_left hcop, ite_eq_left hcop, ← mul_add, ← Finset.sum_add_distrib]
      refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun k₁ _ => ?_)
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k₂ _ => ?_
      by_cases hc : k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
      · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, ← mul_add]
        refine congrArg₂ (· * ·) rfl ?_
        have hIcc : (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (fun h : ℤ => h ≠ 0) =
            (Finset.Icc 1 H_g).image (fun h : ℕ => (h : ℤ)) ∪ (Finset.Icc 1 H_g).image (fun h : ℕ => -(h : ℤ)) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨⟨h1, h2⟩, hne⟩
            by_cases hp : 0 < z
            · exact Or.inl ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩
            · exact Or.inr ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩
          · rintro (⟨h, ⟨h1, h2⟩, rfl⟩ | ⟨h, ⟨h1, h2⟩, rfl⟩) <;> refine ⟨⟨by omega, by omega⟩, by omega⟩
        have hdisj : Disjoint ((Finset.Icc 1 H_g).image (fun h : ℕ => (h : ℤ)))
            ((Finset.Icc 1 H_g).image (fun h : ℕ => -(h : ℤ))) :=
          Finset.disjoint_left.mpr fun z h1 h2 => by
            obtain ⟨n₁, hn₁, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨n₂, hn₂, heq⟩ := Finset.mem_image.mp h2
            have := (Finset.mem_Icc.mp hn₁).1; have := (Finset.mem_Icc.mp hn₂).1; omega
        rw [hIcc, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => by exact_mod_cast h),
          Finset.sum_image (fun _ _ _ _ h => by have := neg_inj.mp h; exact_mod_cast this)]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun h _ => ?_
          refine congrArg₂ (· * ·) ?_ ?_
          · exact congrArg (𝓕 (dispPhiS : ℝ → ℂ)) (by push_cast; ring)
          · exact congrArg (s1InvPhaseBfi _ _) (by push_cast; ring)
        · refine Finset.sum_congr rfl fun h _ => ?_
          refine congrArg₂ (· * ·) ?_ ?_
          · exact congrArg (𝓕 (dispPhiS : ℝ → ℂ)) (by push_cast; ring)
          · exact congrArg (s1InvPhaseBfi _ _) (by push_cast; ring)
      · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc, add_zero]
    · rw [ite_eq_right hcop, ite_eq_right hcop, ite_eq_right hcop, add_zero]
  -- Step 2: Bound `‖S_bdy s_h‖ ≤ (1 / 512) * ((M₁ K₁² / D₁) / g) * X^(-ε/20)` (saving `X^(-10)`!)
  have hBdy_bd : ∀ s_h : ℤ, |s_h| = 1 →
      ‖S_bdy s_h‖ ≤ (1 / 512 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) / (g : ℝ) := by
    intro s_h hsh
    have hshR : |(s_h : ℝ)| = 1 := by exact_mod_cast hsh
    have hpt_h : ∀ d ∈ Dset, ∀ r₁' ∈ R'set, ∀ r₂' ∈ R'set, ∀ h ∈ Finset.Icc (H_g + 1) (2 * 2 ^ L_H),
        ‖𝓕 (dispPhiS : ℝ → ℂ) (((s_h : ℝ) * (h : ℝ)) * (M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ))‖ ≤
          C_dec * (X : ℝ) ^ (-20 : ℝ) := by
      intro d hd r₁' hr₁' r₂' hr₂' h hh
      have hL_hi := (hL_bds d hd r₁' hr₁' r₂' hr₂').2
      have hL_pos : (0 : ℝ) < ((d * g * r₁' * r₂' : ℕ) : ℝ) := lt_of_lt_of_le hLg_pos (hL_bds d hd r₁' hr₁' r₂' hr₂').1
      have hh_gt : (8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200) ≤ (h : ℝ) := by
        have h1 : (8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200) < (H_g : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (H_g : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hh).1
        linarith only [h1, h2]
      have harg_ge : (X : ℝ) ^ (ε / 200) ≤ |((s_h : ℝ) * (h : ℝ)) * (M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)| := by
        rw [abs_div, abs_mul, abs_mul, hshR, one_mul, abs_of_nonneg (Nat.cast_nonneg h), abs_of_pos hM₁_pos, abs_of_pos hL_pos]
        calc (X : ℝ) ^ (ε / 200) = ((8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200)) * (M₁ : ℝ) / (8 * L_g) := by
              field_simp [hM₁_pos.ne', hLg_pos.ne']
          _ ≤ (h : ℝ) * (M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hh_gt hM₁_pos.le) hL_pos hL_hi
      have hpow_ge : (X : ℝ) ^ (20 : ℝ) ≤ (1 + |((s_h : ℝ) * (h : ℝ)) * (M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)|) ^ N_bdy := by
        have hexp : (20 : ℝ) ≤ (ε / 200) * (N_bdy : ℝ) := by
          have h1 : 4000 / ε ≤ (N_bdy : ℝ) := Nat.le_ceil _
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ε / 200)
          have h3 : (ε / 200) * (4000 / ε) = 20 := by field_simp [hε.ne']; norm_num
          linarith only [h2, h3]
        calc (X : ℝ) ^ (20 : ℝ) ≤ (X : ℝ) ^ ((ε / 200) * (N_bdy : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX1 hexp
          _ = ((X : ℝ) ^ (ε / 200)) ^ N_bdy := by rw [Real.rpow_mul hXpos.le, Real.rpow_natCast]
          _ ≤ (1 + |((s_h : ℝ) * (h : ℝ)) * (M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)|) ^ N_bdy :=
              pow_le_pow_left₀ (by positivity) (by linarith only [harg_ge]) N_bdy
      calc ‖𝓕 (dispPhiS : ℝ → ℂ) (((s_h : ℝ) * (h : ℝ)) * (M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ))‖
          ≤ C_dec / (1 + |((s_h : ℝ) * (h : ℝ)) * (M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)|) ^ N_bdy := hDec _
        _ ≤ C_dec / (X : ℝ) ^ (20 : ℝ) := div_le_div_of_nonneg_left hCdec_pos.le (by positivity) hpow_ge
        _ = C_dec * (X : ℝ) ^ (-20 : ℝ) := by rw [div_eq_mul_inv, ← Real.rpow_neg hXpos.le]
    have hKcard : ((Finset.Icc K₁ K₂).card : ℝ) ≤ 2 * (K₁ : ℝ) := by
      have : (Finset.Icc K₁ K₂).card ≤ 2 * K₁ := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have hcard_bdy : ((Finset.Icc (H_g + 1) (2 * 2 ^ L_H)).card : ℝ) ≤
        32 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ))) * (X : ℝ) ^ (ε / 200) := by
      have hc : (Finset.Icc (H_g + 1) (2 * 2 ^ L_H)).card ≤ 2 * 2 ^ L_H := by rw [Nat.card_Icc]; omega
      calc ((Finset.Icc (H_g + 1) (2 * 2 ^ L_H)).card : ℝ) ≤ 2 * (2 : ℝ) ^ L_H := by exact_mod_cast hc
        _ ≤ 2 * (16 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ))) * (X : ℝ) ^ (ε / 200)) :=
            mul_le_mul_of_nonneg_left h2LH_le (by norm_num)
        _ = _ := by ring
    have hraw : ‖S_bdy s_h‖ ≤
        (Dset.card : ℝ) * (R'set.card : ℝ) ^ 2 * ((M₁ : ℝ) / L_g) * ((Finset.Icc K₁ K₂).card : ℝ) ^ 2 *
          ((Finset.Icc (H_g + 1) (2 * 2 ^ L_H)).card : ℝ) * (C_dec * (X : ℝ) ^ (-20 : ℝ)) := by
      dsimp only [S_bdy]
      calc _ ≤ ∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
              ((M₁ : ℝ) / L_g) * (((Finset.Icc K₁ K₂).card : ℝ) ^ 2 *
                (((Finset.Icc (H_g + 1) (2 * 2 ^ L_H)).card : ℝ) * (C_dec * (X : ℝ) ^ (-20 : ℝ)))) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁' hr₁' =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂' hr₂' => ?_)))
            split_ifs
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
                abs_of_pos (div_pos hM₁_pos (lt_of_lt_of_le hLg_pos (hL_bds d hd r₁' hr₁' r₂' hr₂').1))]
              have hpref : |γr (g * r₁')| * |γr (g * r₂')| * ((M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)) ≤ (M₁ : ℝ) / L_g := by
                have hγ1 : |γr (g * r₁')| * |γr (g * r₂')| ≤ 1 := (mul_le_mul (hγr _) (hγr _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
                exact (mul_le_of_le_one_left (by positivity) hγ1).trans
                  (div_le_div_of_nonneg_left hM₁_pos.le hLg_pos (hL_bds d hd r₁' hr₁' r₂' hr₂').1)
              refine mul_le_mul hpref ?_ (norm_nonneg _) (by positivity)
              calc ‖∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                      ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                        if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                          β k₁ * starRingEnd ℂ (β k₂) *
                            ∑ h ∈ Finset.Icc (H_g + 1) (2 * 2 ^ L_H),
                              (∑ k_h ∈ Finset.range (L_H + 1), dyadPart k_h (h : ℝ)) *
                              𝓕 (dispPhiS : ℝ → ℂ) (((s_h : ℝ) * (h : ℝ)) * (M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)) *
                              s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))
                        else 0‖
                  ≤ ∑ _k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                      ∑ _k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                        (((Finset.Icc (H_g + 1) (2 * 2 ^ L_H)).card : ℝ) * (C_dec * (X : ℝ) ^ (-20 : ℝ))) := by
                    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ hk₂ => ?_))
                    split_ifs
                    · rw [norm_mul, norm_mul, RCLike.norm_conj]
                      have hβ12 : ‖β k₁‖ * ‖β k₂‖ ≤ 1 :=
                        (mul_le_mul (hβ1 k₁ (Finset.mem_filter.mp hk₁).1) (hβ1 k₂ (Finset.mem_filter.mp hk₂).1)
                          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
                      refine (mul_le_of_le_one_left (norm_nonneg _) hβ12).trans ?_
                      calc ‖∑ h ∈ Finset.Icc (H_g + 1) (2 * 2 ^ L_H), _‖
                          ≤ ∑ _h ∈ Finset.Icc (H_g + 1) (2 * 2 ^ L_H), (C_dec * (X : ℝ) ^ (-20 : ℝ)) :=
                            (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => by
                              rw [norm_mul, norm_mul]
                              have hw1 := norm_dyadPart_sum_le_one (L := L_H) (x := (h : ℝ)) (by exact_mod_cast (by have := (Finset.mem_Icc.mp hh).1; omega : 1 ≤ h))
                              exact (mul_le_of_le_one_right (by positivity) (norm_s1InvPhaseBfi_le_one _ _ _)).trans
                                ((mul_le_of_le_one_left (norm_nonneg _) hw1).trans (hpt_h d hd r₁' hr₁' r₂' hr₂' h hh)))
                        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
                    · rw [norm_zero]; positivity
                _ ≤ ((Finset.Icc K₁ K₂).card : ℝ) ^ 2 *
                      (((Finset.Icc (H_g + 1) (2 * 2 ^ L_H)).card : ℝ) * (C_dec * (X : ℝ) ^ (-20 : ℝ))) := by
                    simp only [Finset.sum_const, nsmul_eq_mul]
                    have hc1 : (((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁')))).card : ℝ) ≤ ((Finset.Icc K₁ K₂).card : ℝ) := by
                      exact_mod_cast Finset.card_filter_le _ _
                    have hc2 : (((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂')))).card : ℝ) ≤ ((Finset.Icc K₁ K₂).card : ℝ) := by
                      exact_mod_cast Finset.card_filter_le _ _
                    rw [sq, mul_assoc]; gcongr
            · rw [norm_zero]; positivity
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    have hDR_2X : (D₁ : ℝ) * (R₁ : ℝ) ≤ 2 * (X : ℝ) := by
      have h1 : ((D₁ * R₁ : ℕ) : ℝ) ≤ ((D₂ * R₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hD hR
      have h2 := h1.trans (hDR_hi.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])).trans_eq (Real.rpow_one _)) (by norm_num)))
      push_cast at h2; exact h2
    have hR_2X : (R₁ : ℝ) ≤ 2 * (X : ℝ) := (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hD₁ : (1 : ℝ) ≤ (D₁ : ℝ))).trans hDR_2X
    have hD_2X : (D₁ : ℝ) ≤ 2 * (X : ℝ) := (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hR₁ : (1 : ℝ) ≤ (R₁ : ℝ))).trans hDR_2X
    have hXeps : (X : ℝ) ^ (ε / 200) ≤ (X : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_le])).trans_eq (Real.rpow_one _)
    have hcoeff_bdy : 1024 * ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2 / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200) * C_dec * (X : ℝ) ^ (-20 : ℝ) ≤
        (1 / 512 : ℝ) * (X : ℝ) ^ (-(ε / 20)) := by
      have hM1_ge : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁
      have hD2R2 : (D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2 / (M₁ : ℝ) ≤ 4 * (X : ℝ) ^ (2 : ℕ) := by
        calc (D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2 / (M₁ : ℝ) ≤ ((D₁ : ℝ) * (R₁ : ℝ)) ^ 2 :=
              (div_le_self (by positivity) hM1_ge).trans_eq (by ring)
          _ ≤ (2 * (X : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hDR_2X 2
          _ = 4 * (X : ℝ) ^ (2 : ℕ) := by ring
      have hX3_10 : (X : ℝ) ^ (3 : ℕ) ≤ (X : ℝ) ^ (10 : ℕ) := pow_le_pow_right₀ hX1 (by decide)
      calc _ ≤ 1024 * (4 * (X : ℝ) ^ (2 : ℕ)) * (X : ℝ) * C_dec * (X : ℝ) ^ (-20 : ℝ) := by gcongr
        _ = 4096 * C_dec * (X : ℝ) ^ (3 : ℕ) * (X : ℝ) ^ (-20 : ℝ) := by ring
        _ ≤ (100000 * C_dec * (X : ℝ) ^ (10 : ℕ)) * (X : ℝ) ^ (-20 : ℝ) := by
            have : (4096 : ℝ) * C_dec * (X : ℝ) ^ (3 : ℕ) ≤ 100000 * C_dec * (X : ℝ) ^ (10 : ℕ) := by
              gcongr; norm_num
            exact mul_le_mul_of_nonneg_right this (by positivity)
        _ ≤ ((1 / 256 : ℝ) * (X : ℝ) ^ (19 : ℕ)) * (X : ℝ) ^ (-20 : ℝ) := mul_le_mul_of_nonneg_right hBdy_dom (by positivity)
        _ = (1 / 256 : ℝ) * (X : ℝ) ^ (-1 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_natCast _ 19, ← Real.rpow_add hXpos]; norm_num
        _ ≤ (1 / 512 : ℝ) * (X : ℝ) ^ (-(ε / 20)) := by
            have hX2 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
              have h1 : (4 : ℝ) ≤ (X : ℝ) := by linarith only [hX_big]
              have h2 := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
              have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
                rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
              linarith only [h2, h4]
            calc (1 / 256 : ℝ) * (X : ℝ) ^ (-1 : ℝ) = (1 / 512 : ℝ) * (2 * (X : ℝ) ^ (-1 : ℝ)) := by ring
              _ ≤ (1 / 512 : ℝ) * ((X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ (-1 : ℝ)) := by gcongr
              _ = (1 / 512 : ℝ) * (X : ℝ) ^ (-(1 : ℝ) / 2) := by rw [← Real.rpow_add hXpos]; norm_num
              _ ≤ (1 / 512 : ℝ) * (X : ℝ) ^ (-(ε / 20)) :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_le])) (by norm_num)
    calc ‖S_bdy s_h‖
        ≤ (2 * (D₁ : ℝ)) * (2 * (R₁ : ℝ) / (g : ℝ)) ^ 2 * ((M₁ : ℝ) / L_g) * (2 * (K₁ : ℝ)) ^ 2 *
            (32 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ))) * (X : ℝ) ^ (ε / 200)) * (C_dec * (X : ℝ) ^ (-20 : ℝ)) :=
          hraw.trans (by gcongr)
      _ = (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ) / (g : ℝ)) *
            (1024 * ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2 / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200) * C_dec * (X : ℝ) ^ (-20 : ℝ)) * (1 / (g : ℝ)) := by
            dsimp only [L_g]; field_simp [hD₁_pos.ne', hR₁_pos.ne', hg_pos.ne', hM₁_pos.ne']; ring
      _ ≤ (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ) / (g : ℝ)) * ((1 / 512 : ℝ) * (X : ℝ) ^ (-(ε / 20))) * 1 := by
            gcongr; exact (div_le_one hg_pos).mpr (by exact_mod_cast hg1)
      _ = _ := by ring
  -- Step 3: Bound each smooth dyadic shell `S_smooth s_h k_h` via `mellinSep_h_L_identity` + `case1_fixed_slice_bound`!
  have hSmooth_bd : ∀ s_h : ℤ, |s_h| = 1 → ∀ k_h ∈ Finset.range (L_H + 1),
      ‖S_smooth s_h k_h‖ ≤
        (3000000000 * Real.pi * C_m6 * C_di * Real.sqrt (Cdiv * C_in2)) *
          (Real.log (X : ℝ)) ^ 3 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(3 * ε / 25)) / (g : ℝ) := by
    intro s_h hsh k_h hkh
    have hshR : |(s_h : ℝ)| = 1 := by exact_mod_cast hsh
    set B : ℝ := (2 : ℝ) ^ k_h
    have hB1 : 1 ≤ B := one_le_pow₀ (by norm_num)
    have hB_pos : 0 < B := by positivity
    have hB_hi : B ≤ 16 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ))) * (X : ℝ) ^ (ε / 200) := by
      have h1 : B ≤ (2 : ℝ) ^ L_H := by
        dsimp only [B]; exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkh))
      exact h1.trans h2LH_le
    set y₀ : ℝ := (s_h : ℝ) * (2 * B * (M₁ : ℝ) / L_g)
    -- Apply `mellinSep_h_L_identity` and pull `((2 * M₁ / L_g : ℝ) : ℂ) * ∫ u : ℝ, ...` outside ALL finite sums!
    let Integrand (u : ℝ) : ℂ :=
      𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u * crossCuspExp (u * Real.log 2) *
      ∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
        if r₁'.Coprime r₂' then
          ((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) *
          crossCuspExp (u * Real.log ((d : ℝ) / (D₁ : ℝ))) *
          crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) *
          crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ))) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
              if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                let f' : ℤ := ((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)
                β k₁ * starRingEnd ℂ (β k₂) *
                  ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    (dyadPartInv k_h (h : ℝ) * crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                    s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * f' * (s_h * (h : ℤ)))
              else 0
        else 0
    have hint_term : ∀ d ∈ Dset, ∀ r₁' ∈ R'set, ∀ r₂' ∈ R'set, ∀ k₁ ∈ Finset.Icc K₁ K₂, ∀ k₂ ∈ Finset.Icc K₁ K₂,
        ∀ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        Integrable (fun u : ℝ =>
          𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u *
            (crossCuspExp (u * Real.log 2) * crossCuspExp (u * Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g)) *
              crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
            (((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * (β k₁ * starRingEnd ℂ (β k₂)) * dyadPartInv k_h (h : ℝ) *
              s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ))))) := fun d _ r₁' _ r₂' _ k₁ _ k₂ _ h _ => by
      refine integrable_mellinSep_mul_unit y₀ ?_ (fun u => ?_) _
      · have hc (c : ℝ) : Continuous (fun u : ℝ => crossCuspExp (u * c)) := by
          unfold crossCuspExp; fun_prop
        have hc' (c : ℝ) : Continuous (fun u : ℝ => crossCuspExp (-u * c)) := by
          unfold crossCuspExp; fun_prop
        exact ((hc _).mul (hc _)).mul (hc' _)
      · rw [norm_mul, norm_mul, crossCuspExp_norm, crossCuspExp_norm, crossCuspExp_norm]; norm_num
    have hpull_int : S_smooth s_h k_h = ((2 * (M₁ : ℝ) / L_g : ℝ) : ℂ) * ∫ u : ℝ, Integrand u := by
      have hterm_eq : ∀ d ∈ Dset, ∀ r₁' ∈ R'set, ∀ r₂' ∈ R'set,
          (if r₁'.Coprime r₂' then
            let L : ℕ := d * g * r₁' * r₂'
            ((γr (g * r₁') * γr (g * r₂') * ((M₁ : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
              ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                  if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                    let f' : ℤ := ((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)
                    β k₁ * starRingEnd ℂ (β k₂) *
                      ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                        dyadPart k_h (h : ℝ) * 𝓕 (dispPhiS : ℝ → ℂ) (((s_h : ℝ) * (h : ℝ)) * (M₁ : ℝ) / (L : ℝ)) *
                        s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * f' * (s_h * (h : ℤ)))
                  else 0
          else 0) =
          ((2 * (M₁ : ℝ) / L_g : ℝ) : ℂ) * ∫ u : ℝ,
            𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u * crossCuspExp (u * Real.log 2) *
            if r₁'.Coprime r₂' then
              ((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) *
              crossCuspExp (u * Real.log ((d : ℝ) / (D₁ : ℝ))) *
              crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) *
              crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ))) *
              ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                  if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                    let f' : ℤ := ((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)
                    β k₁ * starRingEnd ℂ (β k₂) *
                      ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                        (dyadPartInv k_h (h : ℝ) * crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                        s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * f' * (s_h * (h : ℤ)))
                  else 0
            else 0 := by
        intro d hd r₁' hr₁' r₂' hr₂'
        by_cases hcop : r₁'.Coprime r₂'
        · rw [ite_eq_left hcop]
          have hLb := hL_bds d hd r₁' hr₁' r₂' hr₂'
          have hlog_L : Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g) =
              Real.log ((d : ℝ) / (D₁ : ℝ)) + Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ)) + Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ)) := by
            have hd1 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (hD₁.trans (hDset_prop d hd).1)
            have hgr1 : (0 : ℝ) < ((g * r₁' : ℕ) : ℝ) := by exact_mod_cast (hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁').2).1).1)
            have hgr2 : (0 : ℝ) < ((g * r₂' : ℕ) : ℝ) := by exact_mod_cast (hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂').2).1).1)
            have hrat : (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g) =
                ((d : ℝ) / (D₁ : ℝ)) * (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ)) * (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ)) := by
              dsimp only [L_g]; push_cast; field_simp [hD₁_pos.ne', hR₁_pos.ne', hg_pos.ne']
            rw [hrat, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
          have hexp_L : ∀ u : ℝ, crossCuspExp (u * Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g)) =
              crossCuspExp (u * Real.log ((d : ℝ) / (D₁ : ℝ))) *
              crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) *
              crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ))) := fun u => by
            unfold crossCuspExp; rw [hlog_L, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
          have h1 : ∀ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
              ∀ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
              ∀ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              ((γr (g * r₁') * γr (g * r₂') * ((M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)) : ℝ) : ℂ) *
                (β k₁ * starRingEnd ℂ (β k₂) * (dyadPart k_h (h : ℝ) *
                  𝓕 (dispPhiS : ℝ → ℂ) (((s_h : ℝ) * (h : ℝ)) * (M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)) *
                  s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ))))) =
              ((2 * (M₁ : ℝ) / L_g : ℝ) : ℂ) * ∫ u : ℝ,
                𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u *
                  (crossCuspExp (u * Real.log 2) * crossCuspExp (u * Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g)) *
                    crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                  (((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * (β k₁ * starRingEnd ℂ (β k₂)) * dyadPartInv k_h (h : ℝ) *
                    s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))) := by
            intro k₁ _ k₂ _ h hh
            have hmel := mellinSep_h_L_identity (M₁ := (M₁ : ℝ)) (L := ((d * g * r₁' * r₂' : ℕ) : ℝ)) (L_g := L_g)
              (k := k_h) (ε_h := (s_h : ℝ)) (h := h) hLg_pos hLb.1 hLb.2 hshR (Finset.mem_Icc.mp hh).1
            have hcoef : ((γr (g * r₁') * γr (g * r₂') * ((M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)) : ℝ) : ℂ) =
                ((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * (((M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ) : ℝ) : ℂ) := by
              push_cast; ring
            rw [hcoef]
            have hre : ((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * (((M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ) : ℝ) : ℂ) *
                (β k₁ * starRingEnd ℂ (β k₂) * (dyadPart k_h (h : ℝ) *
                  𝓕 (dispPhiS : ℝ → ℂ) (((s_h : ℝ) * (h : ℝ)) * (M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)) *
                  s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ))))) =
                ((((M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ) : ℝ) : ℂ) *
                  𝓕 (dispPhiS : ℝ → ℂ) ((s_h : ℝ) * (h : ℝ) * (M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)) * dyadPart k_h (h : ℝ)) *
                (((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * (β k₁ * starRingEnd ℂ (β k₂)) *
                  s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))) := by ring
            rw [hre, hmel, mul_assoc, ← integral_mul_const]
            congr 1; refine integral_congr_ae (Eventually.of_forall fun u => by ring)
          have hpull_k :
              (((γr (g * r₁') * γr (g * r₂') * ((M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)) : ℝ) : ℂ) *
                ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                  ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                    if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                      β k₁ * starRingEnd ℂ (β k₂) * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                        dyadPart k_h (h : ℝ) * 𝓕 (dispPhiS : ℝ → ℂ) (((s_h : ℝ) * (h : ℝ)) * (M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)) *
                        s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))
                    else 0) =
              ((2 * (M₁ : ℝ) / L_g : ℝ) : ℂ) *
                ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                  ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                    if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                      ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∫ u : ℝ,
                        𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u *
                          (crossCuspExp (u * Real.log 2) * crossCuspExp (u * Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g)) *
                            crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                          (((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * (β k₁ * starRingEnd ℂ (β k₂)) * dyadPartInv k_h (h : ℝ) *
                            s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ))))
                    else 0 := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
            by_cases hc : k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
            · rw [ite_eq_left hc, ite_eq_left hc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun h hh => (mul_assoc _ _ _).trans (h1 k₁ hk₁ k₂ hk₂ h hh)
            · rw [ite_eq_right hc, ite_eq_right hc, mul_zero, mul_zero]
          rw [hpull_k]; congr 1
          have hint_inner : ∀ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
              ∀ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
              Integrable (fun u : ℝ =>
                if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                  ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u *
                      (crossCuspExp (u * Real.log 2) * crossCuspExp (u * Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g)) *
                        crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                      (((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * (β k₁ * starRingEnd ℂ (β k₂)) * dyadPartInv k_h (h : ℝ) *
                        s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ))))
                else 0) := fun k₁ hk₁ k₂ hk₂ => by
            by_cases hc : k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
            · simp_rw [ite_eq_left hc]
              exact integrable_finset_sum_E _ fun h hh =>
                hint_term d hd r₁' hr₁' r₂' hr₂' k₁ (Finset.mem_filter.mp hk₁).1 k₂ (Finset.mem_filter.mp hk₂).1 h hh
            · simp_rw [ite_eq_right hc]; exact integrable_zero _ _ _
          have hpull_sum :
              (∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                  if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                    ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∫ u : ℝ,
                      𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u *
                        (crossCuspExp (u * Real.log 2) * crossCuspExp (u * Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g)) *
                          crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                        (((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * (β k₁ * starRingEnd ℂ (β k₂)) * dyadPartInv k_h (h : ℝ) *
                          s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ))))
                  else 0) =
              ∫ u : ℝ, ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                  if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                    ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                      𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u *
                        (crossCuspExp (u * Real.log 2) * crossCuspExp (u * Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g)) *
                          crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                        (((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * (β k₁ * starRingEnd ℂ (β k₂)) * dyadPartInv k_h (h : ℝ) *
                          s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ))))
                  else 0 := by
            rw [integral_finset_sum_E _ fun k₁ hk₁ => integrable_finset_sum_E _ fun k₂ hk₂ => hint_inner k₁ hk₁ k₂ hk₂]
            refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
            rw [integral_finset_sum_E _ fun k₂ hk₂ => hint_inner k₁ hk₁ k₂ hk₂]
            refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
            by_cases hc : k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
            · simp_rw [ite_eq_left hc]
              rw [integral_finset_sum_E _ fun h hh =>
                hint_term d hd r₁' hr₁' r₂' hr₂' k₁ (Finset.mem_filter.mp hk₁).1 k₂ (Finset.mem_filter.mp hk₂).1 h hh]
            · simp_rw [ite_eq_right hc, integral_zero]
          rw [hpull_sum]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          simp_rw [ite_eq_left hcop, hexp_L u, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          by_cases hc : k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
          · rw [ite_eq_left hc, ite_eq_left hc, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => by ring
          · rw [ite_eq_right hc, ite_eq_right hc, mul_zero, mul_zero]
        · simp_rw [ite_eq_right hcop, mul_zero, integral_zero, mul_zero]
      dsimp only [S_smooth]
      have hrew := Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun r₁' hr₁' => Finset.sum_congr rfl fun r₂' hr₂' =>
        hterm_eq d hd r₁' hr₁' r₂' hr₂'
      rw [hrew]; simp_rw [← Finset.mul_sum]; congr 1
      have hint_dr : ∀ d ∈ Dset, ∀ r₁' ∈ R'set, ∀ r₂' ∈ R'set, Integrable (fun u : ℝ =>
          𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u * crossCuspExp (u * Real.log 2) *
          if r₁'.Coprime r₂' then
            ((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) *
            crossCuspExp (u * Real.log ((d : ℝ) / (D₁ : ℝ))) *
            crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) *
            crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ))) *
            ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
              ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                  β k₁ * starRingEnd ℂ (β k₂) * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    (dyadPartInv k_h (h : ℝ) * crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                    s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))
                else 0
          else 0) := fun d hd r₁' hr₁' r₂' hr₂' => by
        by_cases hcop : r₁'.Coprime r₂'
        · have hlog_L : Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g) =
              Real.log ((d : ℝ) / (D₁ : ℝ)) + Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ)) + Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ)) := by
            have hd1 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (hD₁.trans (hDset_prop d hd).1)
            have hgr1 : (0 : ℝ) < ((g * r₁' : ℕ) : ℝ) := by exact_mod_cast (hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁').2).1).1)
            have hgr2 : (0 : ℝ) < ((g * r₂' : ℕ) : ℝ) := by exact_mod_cast (hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂').2).1).1)
            have hrat : (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g) =
                ((d : ℝ) / (D₁ : ℝ)) * (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ)) * (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ)) := by
              dsimp only [L_g]; push_cast; field_simp [hD₁_pos.ne', hR₁_pos.ne', hg_pos.ne']
            rw [hrat, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
          have hint_sum : Integrable (fun u : ℝ =>
              ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                  if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                    ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                      𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u *
                        (crossCuspExp (u * Real.log 2) * crossCuspExp (u * Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g)) *
                          crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                        (((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * (β k₁ * starRingEnd ℂ (β k₂)) * dyadPartInv k_h (h : ℝ) *
                          s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ))))
                  else 0) :=
            integrable_finset_sum_E _ fun k₁ hk₁ => integrable_finset_sum_E _ fun k₂ hk₂ => by
              by_cases hc : k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
              · simp_rw [ite_eq_left hc]
                exact integrable_finset_sum_E _ fun h hh =>
                  hint_term d hd r₁' hr₁' r₂' hr₂' k₁ (Finset.mem_filter.mp hk₁).1 k₂ (Finset.mem_filter.mp hk₂).1 h hh
              · simp_rw [ite_eq_right hc]; exact integrable_zero _ _ _
          refine hint_sum.congr (Eventually.of_forall fun u => ?_)
          have hexp : crossCuspExp (u * Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g)) =
              crossCuspExp (u * Real.log ((d : ℝ) / (D₁ : ℝ))) *
              crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) *
              crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ))) := by
            unfold crossCuspExp; rw [hlog_L, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
          symm; dsimp only
          rw [ite_eq_left hcop, hexp, ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
          by_cases hc : k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
          · rw [ite_eq_left hc, ite_eq_left hc, ← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => by ring
          · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
        · simp_rw [ite_eq_right hcop, mul_zero]; exact integrable_zero _ _ _
      symm
      have heq_I : Integrand = fun u => ∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
          𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u * crossCuspExp (u * Real.log 2) *
          if r₁'.Coprime r₂' then
            ((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) *
            crossCuspExp (u * Real.log ((d : ℝ) / (D₁ : ℝ))) *
            crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) *
            crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ))) *
            ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
              ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                  β k₁ * starRingEnd ℂ (β k₂) * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    (dyadPartInv k_h (h : ℝ) * crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                    s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))
                else 0
          else 0 := by ext u; dsimp only [Integrand]; simp_rw [Finset.mul_sum]
      rw [heq_I, integral_finset_sum_E _ fun d hd => integrable_finset_sum_E _ fun r₁' hr₁' =>
        integrable_finset_sum_E _ fun r₂' hr₂' => hint_dr d hd r₁' hr₁' r₂' hr₂']
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [integral_finset_sum_E _ fun r₁' hr₁' => integrable_finset_sum_E _ fun r₂' hr₂' => hint_dr d hd r₁' hr₁' r₂' hr₂']
      refine Finset.sum_congr rfl fun r₁' hr₁' => ?_
      rw [integral_finset_sum_E _ fun r₂' hr₂' => hint_dr d hd r₁' hr₁' r₂' hr₂']
    have hIntegrand_int : Integrable Integrand := by
      have heq : Integrand = fun u => ∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
          𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u * crossCuspExp (u * Real.log 2) *
          if r₁'.Coprime r₂' then
            ((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) *
            crossCuspExp (u * Real.log ((d : ℝ) / (D₁ : ℝ))) *
            crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) *
            crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ))) *
            ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
              ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                  β k₁ * starRingEnd ℂ (β k₂) * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    (dyadPartInv k_h (h : ℝ) * crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                    s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))
                else 0
          else 0 := by ext u; dsimp only [Integrand]; simp_rw [Finset.mul_sum]
      rw [heq]
      refine integrable_finset_sum_E _ fun d hd => integrable_finset_sum_E _ fun r₁' hr₁' =>
        integrable_finset_sum_E _ fun r₂' hr₂' => ?_
      by_cases hcop : r₁'.Coprime r₂'
      · have hlog_L : Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g) =
            Real.log ((d : ℝ) / (D₁ : ℝ)) + Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ)) + Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ)) := by
          have hd1 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (hD₁.trans (hDset_prop d hd).1)
          have hgr1 : (0 : ℝ) < ((g * r₁' : ℕ) : ℝ) := by exact_mod_cast (hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁').2).1).1)
          have hgr2 : (0 : ℝ) < ((g * r₂' : ℕ) : ℝ) := by exact_mod_cast (hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂').2).1).1)
          have hrat : (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g) =
              ((d : ℝ) / (D₁ : ℝ)) * (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ)) * (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ)) := by
            dsimp only [L_g]; push_cast; field_simp [hD₁_pos.ne', hR₁_pos.ne', hg_pos.ne']
          rw [hrat, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
        have h1 : (fun u : ℝ => 𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u * crossCuspExp (u * Real.log 2) *
            if r₁'.Coprime r₂' then
              ((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) *
                crossCuspExp (u * Real.log ((d : ℝ) / (D₁ : ℝ))) *
                crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) *
                crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ))) *
                ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                  β k₁ * starRingEnd ℂ (β k₂) * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    (dyadPartInv k_h (h : ℝ) * crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                    s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))
                else 0
            else 0) =
            fun u : ℝ => ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
              ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                  ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u *
                      (crossCuspExp (u * Real.log 2) * crossCuspExp (u * Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g)) *
                        crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                      (((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * (β k₁ * starRingEnd ℂ (β k₂)) * dyadPartInv k_h (h : ℝ) *
                        s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ))))
                else 0 := by
          ext u
          have hexp : crossCuspExp (u * Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g)) =
              crossCuspExp (u * Real.log ((d : ℝ) / (D₁ : ℝ))) *
              crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) *
              crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ))) := by
            unfold crossCuspExp; rw [hlog_L, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
          rw [ite_eq_left hcop, hexp, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
          by_cases hc : k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
          · rw [ite_eq_left hc, ite_eq_left hc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => by ring
          · rw [ite_eq_right hc, ite_eq_right hc, mul_zero, mul_zero]
        rw [h1]
        exact integrable_finset_sum_E _ fun k₁ hk₁ => integrable_finset_sum_E _ fun k₂ hk₂ => by
          by_cases hc : k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
          · simp_rw [ite_eq_left hc]
            exact integrable_finset_sum_E _ fun h hh =>
              hint_term d hd r₁' hr₁' r₂' hr₂' k₁ (Finset.mem_filter.mp hk₁).1 k₂ (Finset.mem_filter.mp hk₂).1 h hh
          · simp_rw [ite_eq_right hc]; exact integrable_zero _ _ _
      · simp_rw [ite_eq_right hcop, mul_zero]; exact integrable_zero _ _ _
    -- Pointwise bound on `‖Integrand u‖` via `(s_f, d₀, v_f)` fibering + `case1_fixed_slice_bound`!
    have hpt_u : ∀ u : ℝ,
        ‖Integrand u‖ ≤
          (C_m6 * (1 + u ^ 2)⁻¹) *
            (2 * 16 * Real.sqrt (Cdiv * C_in2) * (2000000 * C_di) * (4 * Real.log (X : ℝ)) * (4 * Real.log (X : ℝ)) *
              Real.log (X : ℝ) * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / (g : ℝ) ^ 2) * (X : ℝ) ^ (-(3 * ε / 25))) := by
      intro u
      let θ_d (d : ℕ) : ℂ := crossCuspExp (u * Real.log ((d : ℝ) / (D₁ : ℝ)))
      let θ_r2 (r₂' : ℕ) : ℂ := crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ)))
      let γ_u (r₁' : ℕ) : ℂ := (γr (g * r₁') : ℂ) * crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ)))
      let W_h (x : ℝ) : ℂ := if 0 < x then dyadPartInv k_h x * crossCuspExp (-u * Real.log (x / B)) else 0
      set Kw : ℝ := 2000000 * C_di * (1 + |u|) ^ 4
      obtain ⟨hWh_sm, hWh_supp, hWh_bd⟩ := smooth_mul_logExp_deriv_bound_C4 hB1 hCdi_pos.le
        (dyadPartInv_contDiff k_h) (fun x hx => dyadPartInv_eq_zero_of_not_mem hx) (fun m hm x => hDi k_h m hm x) (-u)
      have hWh_bd' : ∀ m ≤ 4, ∀ x, ‖iteratedDeriv m W_h x‖ ≤ Kw * B ^ (-(m : ℤ)) := fun m hm x => by
        simpa only [W_h, Kw, abs_neg] using hWh_bd m hm x
      -- Fiber the inner sum by `(s_f ∈ {1, -1}, d₀ ∈ Icc 1 D0max, v_f ∈ range (Nat.log 2 K₁ + 1))`!
      set D0max : ℕ := min (K₁ / (D₁ * g)) ⌊2 * (R₁ : ℝ) / (g : ℝ)⌋₊
      have hdecomp_u :
          (∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
            if r₁'.Coprime r₂' then
              ((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * θ_d d * crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) * θ_r2 r₂' *
              ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                  if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                    β k₁ * starRingEnd ℂ (β k₂) * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                      (dyadPartInv k_h (h : ℝ) * crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                      s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))
                  else 0
            else 0) =
          ∑ s_f ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ d₀ ∈ Finset.Icc 1 D0max, ∑ v_f ∈ Finset.range (Nat.log 2 K₁ + 1),
            ∑ t ∈ ((Dset ×ˢ R'set) ×ˢ (Finset.Icc K₁ K₂ ×ˢ Finset.Icc K₁ K₂)).filter (fun t =>
              let d := t.1.1; let r₂' := t.1.2; let k₁ := t.2.1; let k₂ := t.2.2
              k₁.Coprime (d * g) ∧ k₂.Coprime (d * (g * r₂')) ∧
              k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ ∧
              (if s_f = 1 then k₂ < k₁ else k₁ < k₂) ∧
              let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
              Nat.gcd f_nat r₂' = d₀ ∧ (f_nat / d₀).factorization 2 = v_f),
              let d := t.1.1; let r₂' := t.1.2; let k₁ := t.2.1; let k₂ := t.2.2
              let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
              let f_odd : ℕ := ordCompl[2] (f_nat / d₀)
              let c : ℕ := k₁ * (r₂' / d₀)
              (θ_d d * θ_r2 r₂' * (γr (g * r₂') : ℂ) * β k₁ * starRingEnd ℂ (β k₂)) *
                (∑ r₁' ∈ R'set.filter (fun r' => r'.Coprime d₀), γ_u r₁' *
                  ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                    s1InvPhaseBfi c (r₁' * k₂) ((s_f * s_h * a) * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))) := by
        -- First rewrite the LHS as a sum over `t = ((d, r₂'), (k₁, k₂))` with `r₁'` moved INSIDE!
        have hLHS_t :
            (∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
              if r₁'.Coprime r₂' then
                ((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * θ_d d * crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) * θ_r2 r₂' *
                ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                  ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                    if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                      β k₁ * starRingEnd ℂ (β k₂) * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                        (dyadPartInv k_h (h : ℝ) * crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                        s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))
                    else 0
              else 0) =
            ∑ t ∈ ((Dset ×ˢ R'set) ×ˢ (Finset.Icc K₁ K₂ ×ˢ Finset.Icc K₁ K₂)).filter (fun t =>
              t.2.1.Coprime (t.1.1 * g) ∧ t.2.2.Coprime (t.1.1 * (g * t.1.2)) ∧
              t.2.1 ≠ t.2.2 ∧ t.2.1.Coprime t.2.2 ∧ t.2.1 % (t.1.1 * g) = t.2.2 % (t.1.1 * g) ∧ Odd t.2.1 ∧ Odd t.2.2),
              (θ_d t.1.1 * θ_r2 t.1.2 * (γr (g * t.1.2) : ℂ) * β t.2.1 * starRingEnd ℂ (β t.2.2)) *
                ∑ r₁' ∈ R'set, γ_u r₁' * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                  s1InvPhaseBfi (t.2.1 * t.1.2) (r₁' * t.2.2)
                    (a * (((t.2.1 : ℤ) - (t.2.2 : ℤ)) / ((t.1.1 * g : ℕ) : ℤ)) * (s_h * (h : ℤ))) := by
          conv_rhs => rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₂' _ => ?_
          conv_rhs => rw [Finset.sum_product]
          have h1 : ∀ r₁' ∈ R'set,
              (if r₁'.Coprime r₂' then
                ((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * θ_d d * crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) * θ_r2 r₂' *
                ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                  ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                    if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                      β k₁ * starRingEnd ℂ (β k₂) * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                        (dyadPartInv k_h (h : ℝ) * crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                        s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))
                    else 0
              else 0) =
              ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂,
                if k₁.Coprime (d * g) ∧ k₂.Coprime (d * (g * r₂')) ∧ k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧
                    k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                  (θ_d d * θ_r2 r₂' * (γr (g * r₂') : ℂ) * β k₁ * starRingEnd ℂ (β k₂)) *
                    (γ_u r₁' * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                      s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ))))
                else 0 := fun r₁' _ => by
            simp_rw [Finset.sum_filter]
            by_cases hr_cop : r₁'.Coprime r₂'
            · rw [ite_eq_left hr_cop, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k₁ _ => ?_
              by_cases hk1_all : k₁.Coprime (d * (g * r₁'))
              · rw [ite_eq_left hk1_all, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k₂ _ => ?_
                by_cases hc : k₁.Coprime (d * g) ∧ k₂.Coprime (d * (g * r₂')) ∧ k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧
                    k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
                · rw [ite_eq_left hc, ite_eq_left hc.2.1, ite_eq_left hc.2.2]
                  have hW_eq : ∀ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) = dyadPartInv k_h (h : ℝ) * crossCuspExp (-u * Real.log ((h : ℝ) / B)) :=
                    fun h hh => by dsimp only [W_h]; rw [ite_eq_left (by exact_mod_cast (Finset.mem_Icc.mp hh).1)]
                  rw [Finset.sum_congr rfl fun h hh => by rw [← hW_eq h hh]]
                  dsimp only [γ_u]; push_cast; ring
                · rw [ite_eq_right hc]
                  split_ifs with h2 h3
                  · exact absurd ⟨hk1_all.coprime_dvd_right (by rw [← mul_assoc]; exact dvd_mul_right (d * g) r₁'), h2, h3⟩ hc
                  all_goals simp
              · rw [ite_eq_right hk1_all, mul_zero]
                symm; refine Finset.sum_eq_zero fun k₂ _ => ?_
                by_cases hc : k₁.Coprime (d * g) ∧ k₂.Coprime (d * (g * r₂')) ∧ k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧
                    k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
                · rw [ite_eq_left hc]
                  have hk1r : ¬ k₁.Coprime r₁' := fun h => hk1_all (by rw [← mul_assoc]; exact hc.1.mul_right h)
                  suffices hz : (∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                      s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))) = 0 by
                    rw [hz, mul_zero, mul_zero]
                  refine Finset.sum_eq_zero fun h _ => ?_
                  rw [s1InvPhaseBfi_eq_zero_of_not_coprime _ fun hcop_ph => hk1r (hcop_ph.coprime_dvd_left (dvd_mul_right r₁' k₂) |>.coprime_dvd_right (dvd_mul_right k₁ r₂')).symm, mul_zero]
                · rw [ite_eq_right hc]
            · rw [ite_eq_right hr_cop]
              symm; refine Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun k₂ _ => ?_
              split_ifs
              · suffices hz : (∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                    s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))) = 0 by
                  rw [hz, mul_zero, mul_zero]
                refine Finset.sum_eq_zero fun h _ => ?_
                rw [s1InvPhaseBfi_eq_zero_of_not_coprime _ fun hcop_ph => hr_cop (hcop_ph.coprime_dvd_left (dvd_mul_right r₁' k₂) |>.coprime_dvd_right (dvd_mul_left r₂' k₁)), mul_zero]
              · rfl
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₂ _ => ?_
          by_cases hc : k₁.Coprime (d * g) ∧ k₂.Coprime (d * (g * r₂')) ∧ k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧
              k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
          · simp_rw [ite_eq_left hc, ← Finset.mul_sum]
          · simp_rw [ite_eq_right hc, Finset.sum_const_zero]
        rw [hLHS_t]
        -- Now fiber `T_all` by `(s_f, d₀, v_f)` and apply `s1InvPhaseBfi_cancel_gcd` on `r₁' ∈ R'set.filter (·.Coprime d₀)`!
        set T_all := ((Dset ×ˢ R'set) ×ˢ (Finset.Icc K₁ K₂ ×ˢ Finset.Icc K₁ K₂)).filter (fun t =>
          t.2.1.Coprime (t.1.1 * g) ∧ t.2.2.Coprime (t.1.1 * (g * t.1.2)) ∧
          t.2.1 ≠ t.2.2 ∧ t.2.1.Coprime t.2.2 ∧ t.2.1 % (t.1.1 * g) = t.2.2 % (t.1.1 * g) ∧ Odd t.2.1 ∧ Odd t.2.2)
        let key (t : (ℕ × ℕ) × (ℕ × ℕ)) : (ℤ × ℕ) × ℕ :=
          let s_f : ℤ := if t.2.2 < t.2.1 then 1 else -1
          let f_nat : ℕ := (if t.2.2 < t.2.1 then t.2.1 - t.2.2 else t.2.2 - t.2.1) / (t.1.1 * g)
          let d₀ : ℕ := Nat.gcd f_nat t.1.2
          ((s_f, d₀), (f_nat / d₀).factorization 2)
        have hmaps_k : ∀ t ∈ T_all, key t ∈ (({(1 : ℤ), -1} : Finset ℤ) ×ˢ Finset.Icc 1 D0max) ×ˢ Finset.range (Nat.log 2 K₁ + 1) := by
          intro t ht
          obtain ⟨hmem, _, _, hne, _, hmod, _, _⟩ := Finset.mem_filter.mp ht
          obtain ⟨hDRm, hKm⟩ := Finset.mem_product.mp hmem
          have hdI := hDset_prop _ (Finset.mem_product.mp hDRm).1
          have hr2I := hR'set_prop _ (Finset.mem_product.mp hDRm).2
          have hk1I := Finset.mem_Icc.mp (Finset.mem_product.mp hKm).1
          have hk2I := Finset.mem_Icc.mp (Finset.mem_product.mp hKm).2
          set diff := if t.2.2 < t.2.1 then t.2.1 - t.2.2 else t.2.2 - t.2.1
          set f_nat := diff / (t.1.1 * g)
          have hdiff_pos : 1 ≤ diff := by dsimp only [diff]; split_ifs <;> omega
          have hdiff_le : diff ≤ K₁ := by dsimp only [diff]; split_ifs <;> omega
          have hdvd : t.1.1 * g ∣ diff := by
            dsimp only [diff]; split_ifs with hlt
            · exact (Nat.modEq_iff_dvd' hlt.le).mp hmod.symm
            · exact (Nat.modEq_iff_dvd' (by omega)).mp hmod
          have hmul : t.1.1 * g * f_nat = diff := Nat.mul_div_cancel' hdvd
          have hf_pos : 1 ≤ f_nat := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
          have hf_le : f_nat ≤ K₁ / (D₁ * g) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by
            calc f_nat * (D₁ * g) = D₁ * g * f_nat := mul_comm _ _
              _ ≤ t.1.1 * g * f_nat := Nat.mul_le_mul_right f_nat (Nat.mul_le_mul_right g hdI.1)
              _ = diff := hmul
              _ ≤ K₁ := hdiff_le)
          have hd0_pos : 1 ≤ Nat.gcd f_nat t.1.2 := Nat.gcd_pos_of_pos_left t.1.2 hf_pos
          have hr2_pos : 1 ≤ t.1.2 := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hr2I; exact Nat.not_odd_zero hr2I.1
          have hgcd_le_r2 : (Nat.gcd f_nat t.1.2 : ℝ) ≤ (t.1.2 : ℝ) := by
            exact_mod_cast Nat.le_of_dvd hr2_pos (Nat.gcd_dvd_right f_nat t.1.2)
          have hd0_le : Nat.gcd f_nat t.1.2 ≤ D0max := le_min ((Nat.le_of_dvd hf_pos (Nat.gcd_dvd_left _ _)).trans hf_le)
            (Nat.le_floor (hgcd_le_r2.trans hr2I.2.2))
          have hv_lt : (f_nat / Nat.gcd f_nat t.1.2).factorization 2 < Nat.log 2 K₁ + 1 := by
            have hf''_pos : 1 ≤ f_nat / Nat.gcd f_nat t.1.2 := Nat.div_pos (Nat.le_of_dvd hf_pos (Nat.gcd_dvd_left _ _)) hd0_pos
            have hf''_le : f_nat / Nat.gcd f_nat t.1.2 ≤ K₁ := (Nat.div_le_self _ _).trans (hf_le.trans (Nat.div_le_self _ _))
            have h2pow : 2 ^ (f_nat / Nat.gcd f_nat t.1.2).factorization 2 ≤ K₁ :=
              (Nat.le_of_dvd hf''_pos (Nat.ordProj_dvd _ 2)).trans hf''_le
            exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) h2pow)
          refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨by dsimp only [key]; split_ifs <;> simp,
            Finset.mem_Icc.mpr ⟨hd0_pos, hd0_le⟩⟩, Finset.mem_range.mpr hv_lt⟩
        rw [← Finset.sum_fiberwise_of_maps_to (t := (({(1 : ℤ), -1} : Finset ℤ) ×ˢ Finset.Icc 1 D0max) ×ˢ Finset.range (Nat.log 2 K₁ + 1))
          (g := key) hmaps_k, Finset.sum_product, Finset.sum_product]
        refine Finset.sum_congr rfl fun s_f hs_f => Finset.sum_congr rfl fun d₀ hd₀ => Finset.sum_congr rfl fun v_f _ => ?_
        have hsf_cases : s_f = 1 ∨ s_f = -1 := by simpa using hs_f
        have hfilt_eq : T_all.filter (fun t => key t = ((s_f, d₀), v_f)) =
            ((Dset ×ˢ R'set) ×ˢ (Finset.Icc K₁ K₂ ×ˢ Finset.Icc K₁ K₂)).filter (fun t =>
              let d := t.1.1; let r₂' := t.1.2; let k₁ := t.2.1; let k₂ := t.2.2
              k₁.Coprime (d * g) ∧ k₂.Coprime (d * (g * r₂')) ∧
              k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ ∧
              (if s_f = 1 then k₂ < k₁ else k₁ < k₂) ∧
              let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
              Nat.gcd f_nat r₂' = d₀ ∧ (f_nat / d₀).factorization 2 = v_f) := by
          ext t; simp only [T_all, key, Finset.mem_filter, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hm, h1, h2, hne, h3, h4, h5, h6⟩, ⟨hs, hgd⟩, hv⟩
            have hlt : if s_f = 1 then t.2.2 < t.2.1 else t.2.1 < t.2.2 := by
              rcases hsf_cases with rfl | rfl
              · rw [ite_eq_left rfl]
                by_contra h; rw [ite_eq_right h] at hs; exact absurd hs (by decide)
              · rw [ite_eq_right (by decide : (-1 : ℤ) ≠ 1)]
                have hnot : ¬ t.2.2 < t.2.1 := fun h => by rw [ite_eq_left h] at hs; exact absurd hs (by decide)
                omega
            have hdiff_eq : (if t.2.2 < t.2.1 then t.2.1 - t.2.2 else t.2.2 - t.2.1) =
                (if s_f = 1 then t.2.1 - t.2.2 else t.2.2 - t.2.1) := by
              rcases hsf_cases with rfl | rfl <;> split_ifs at hs hlt ⊢ <;> omega
            rw [hdiff_eq] at hgd hv; exact ⟨hm, h1, h2, hne, h3, h4, h5, h6, hlt, hgd, hgd ▸ hv⟩
          · rintro ⟨hm, h1, h2, hne, h3, h4, h5, h6, hlt, hgd, hv⟩
            have hs : (if t.2.2 < t.2.1 then (1 : ℤ) else -1) = s_f := by
              rcases hsf_cases with rfl | rfl <;> split_ifs at hlt ⊢ <;> omega
            have hdiff_eq : (if t.2.2 < t.2.1 then t.2.1 - t.2.2 else t.2.2 - t.2.1) =
                (if s_f = 1 then t.2.1 - t.2.2 else t.2.2 - t.2.1) := by
              rcases hsf_cases with rfl | rfl <;> split_ifs at hlt ⊢ <;> omega
            rw [hdiff_eq]; exact ⟨⟨hm, h1, h2, hne, h3, h4, h5, h6⟩, ⟨hs, hgd⟩, hgd.symm ▸ hv⟩
        rw [hfilt_eq]
        refine Finset.sum_congr rfl fun t ht => ?_
        congr 1
        obtain ⟨hmem, _, hk2c, hne, _, hmod, _, _, hlt, hgcd, hval2⟩ := Finset.mem_filter.mp ht
        set d := t.1.1; set r₂' := t.1.2; set k₁ := t.2.1; set k₂ := t.2.2
        set diff := if s_f = 1 then k₁ - k₂ else k₂ - k₁
        set f_nat := diff / (d * g)
        have hd01 : 1 ≤ d₀ := (Finset.mem_Icc.mp hd₀).1
        have hdvd_diff : d * g ∣ diff := by
          dsimp only [diff]; split_ifs at hlt ⊢
          · exact (Nat.modEq_iff_dvd' hlt.le).mp hmod.symm
          · exact (Nat.modEq_iff_dvd' hlt.le).mp hmod
        have hmul_f : d * g * f_nat = diff := Nat.mul_div_cancel' hdvd_diff
        have hd0_r2 : d₀ ∣ r₂' := hgcd ▸ Nat.gcd_dvd_right f_nat r₂'
        have hd0_f : d₀ ∣ f_nat := hgcd ▸ Nat.gcd_dvd_left f_nat r₂'
        have hf'_eq : ((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ) = s_f * (f_nat : ℤ) := by
          have hdg_ne : ((d * g : ℕ) : ℤ) ≠ 0 := by
            have hd1 := hD₁.trans (hDset_prop d (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).1).1
            exact_mod_cast (Nat.mul_pos hd1 hg1).ne'
          rcases hsf_cases with rfl | rfl
          · have hlt' : k₂ < k₁ := by simpa using hlt
            have hsub : (k₁ : ℤ) - (k₂ : ℤ) = (diff : ℤ) := by dsimp only [diff]; rw [ite_eq_left rfl, Nat.cast_sub hlt'.le]
            rw [hsub, ← hmul_f, Nat.cast_mul, Int.mul_ediv_cancel_left _ hdg_ne, one_mul]
          · have hlt' : k₁ < k₂ := by simpa using hlt
            have hsub : (k₁ : ℤ) - (k₂ : ℤ) = -((d * g : ℕ) : ℤ) * (f_nat : ℤ) := by
              have : (k₂ : ℤ) - (k₁ : ℤ) = ((d * g * f_nat : ℕ) : ℤ) := by
                rw [hmul_f]; dsimp only [diff]; rw [ite_eq_right (by decide : (-1 : ℤ) ≠ 1), Nat.cast_sub hlt'.le]
              rw [Nat.cast_mul] at this; linarith only [this]
            rw [hsub, neg_mul, Int.neg_ediv_of_dvd (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hdg_ne]; ring
        have h2eq : 2 ^ v_f * ordCompl[2] (f_nat / d₀) = f_nat / d₀ := by
          rw [← hval2]; exact Nat.ordProj_mul_ordCompl_eq_self (f_nat / d₀) 2
        have hfilt_r1 : (∑ r₁' ∈ R'set, γ_u r₁' * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
              s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))) =
            ∑ r₁' ∈ R'set.filter (fun r' => r'.Coprime d₀), γ_u r₁' * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
              s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ))) := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun r₁' hr₁' hnot => ?_
          have hnc : ¬ r₁'.Coprime d₀ := fun hc => hnot (Finset.mem_filter.mpr ⟨hr₁', hc⟩)
          suffices hz : (∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
              s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))) = 0 by
            rw [hz, mul_zero]
          refine Finset.sum_eq_zero fun h _ => ?_
          rw [s1InvPhaseBfi_eq_zero_of_not_coprime _ fun hcop_ph => hnc
            ((hcop_ph.coprime_dvd_left (dvd_mul_right r₁' k₂)).coprime_dvd_right (dvd_mul_of_dvd_right hd0_r2 k₁)), mul_zero]
        rw [hfilt_r1]
        refine Finset.sum_congr rfl fun r₁' hr₁' => ?_
        congr 1; refine Finset.sum_congr rfl fun h _ => ?_
        congr 1
        have hr1_cop_d0 : r₁'.Coprime d₀ := (Finset.mem_filter.mp hr₁').2
        have hk2_cop_d0 : k₂.Coprime d₀ := hk2c.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd0_r2 g) d)
        have hM'_pos : 1 ≤ k₁ * (r₂' / d₀) := Nat.mul_pos (hK₁.trans (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1).1)
          (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => by
            have := hR'set_prop r₂' (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).2
            rw [h0] at this; exact Nat.not_odd_zero this.1) hd0_r2) hd01)
        have hM_eq : k₁ * r₂' = d₀ * (k₁ * (r₂' / d₀)) := by
          have := Nat.mul_div_cancel' hd0_r2; calc k₁ * r₂' = k₁ * (d₀ * (r₂' / d₀)) := by rw [this]
            _ = d₀ * (k₁ * (r₂' / d₀)) := by ring
        have hnum_eq : a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)) =
            (d₀ : ℤ) * ((s_f * s_h * a) * (((2 : ℕ) ^ v_f * ordCompl[2] (f_nat / d₀) : ℕ) : ℤ) * (h : ℤ)) := by
          rw [hf'_eq, h2eq]
          have : (f_nat : ℤ) = (d₀ : ℤ) * ((f_nat / d₀ : ℕ) : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hd0_f).symm
          rw [this]; ring
        rw [hM_eq, hnum_eq]
        by_cases hcop' : (r₁' * k₂).Coprime (k₁ * (r₂' / d₀))
        · have hcop_full : (r₁' * k₂).Coprime (d₀ * (k₁ * (r₂' / d₀))) := (hr1_cop_d0.mul_left hk2_cop_d0).mul_right hcop'
          exact s1InvPhaseBfi_cancel_gcd hd01 hM'_pos hcop_full _
        · have hnot_full : ¬ (r₁' * k₂).Coprime (d₀ * (k₁ * (r₂' / d₀))) := fun hc => hcop' (hc.coprime_dvd_right (dvd_mul_left _ d₀))
          rw [s1InvPhaseBfi_eq_zero_of_not_coprime _ hnot_full, s1InvPhaseBfi_eq_zero_of_not_coprime _ hcop']
      -- Bound each `(s_f, d₀, v_f)` term using `case1_fixed_slice_bound`!
      have hslice_bd : ∀ s_f ∈ ({(1 : ℤ), -1} : Finset ℤ), ∀ d₀ ∈ Finset.Icc 1 D0max, ∀ v_f ∈ Finset.range (Nat.log 2 K₁ + 1),
          ‖∑ t ∈ ((Dset ×ˢ R'set) ×ˢ (Finset.Icc K₁ K₂ ×ˢ Finset.Icc K₁ K₂)).filter (fun t =>
              let d := t.1.1; let r₂' := t.1.2; let k₁ := t.2.1; let k₂ := t.2.2
              k₁.Coprime (d * g) ∧ k₂.Coprime (d * (g * r₂')) ∧
              k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ ∧
              (if s_f = 1 then k₂ < k₁ else k₁ < k₂) ∧
              let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
              Nat.gcd f_nat r₂' = d₀ ∧ (f_nat / d₀).factorization 2 = v_f),
            let d := t.1.1; let r₂' := t.1.2; let k₁ := t.2.1; let k₂ := t.2.2
            let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
            let f_odd : ℕ := ordCompl[2] (f_nat / d₀)
            let c : ℕ := k₁ * (r₂' / d₀)
            (θ_d d * θ_r2 r₂' * (γr (g * r₂') : ℂ) * β k₁ * starRingEnd ℂ (β k₂)) *
              (∑ r₁' ∈ R'set.filter (fun r' => r'.Coprime d₀), γ_u r₁' *
                ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                  s1InvPhaseBfi c (r₁' * k₂) ((s_f * s_h * a) * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ)))‖ ≤
          16 * Real.sqrt (Cdiv * C_in2) * Kw * Real.log (X : ℝ) *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(3 * ε / 25)) := by
        intro s_f hs_f d₀ hd₀ v_f _
        have hd01 : 1 ≤ d₀ := (Finset.mem_Icc.mp hd₀).1
        have hd0F : d₀ ≤ K₁ / (D₁ * g) := (Finset.mem_Icc.mp hd₀).2.trans (min_le_left _ _)
        have hd0R : (d₀ : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) :=
          (by exact_mod_cast (Finset.mem_Icc.mp hd₀).2.trans (min_le_right _ _) : (d₀ : ℝ) ≤ (⌊2 * (R₁ : ℝ) / (g : ℝ)⌋₊ : ℝ)).trans
            (Nat.floor_le (by positivity))
        have haeff_abs : (s_f * s_h * a).natAbs = a.natAbs := by
          have hsf1 : s_f.natAbs = 1 := by rcases (by simpa using hs_f : s_f = 1 ∨ s_f = -1) with rfl | rfl <;> decide
          have hsh1 : s_h.natAbs = 1 := by
            have : (s_h.natAbs : ℤ) = 1 := by rw [Int.natCast_natAbs, hsh]
            exact_mod_cast this
          rw [Int.natAbs_mul, Int.natAbs_mul, hsf1, hsh1, one_mul, one_mul]
        exact case1_fixed_slice_bound hX1 hX_big hlX_2000 hε hK₁ hK₂ hD₁ hR₁ hR hR_hi hK_hi hg1 hd01
          (by positivity) hCdiv_pos hCin2_pos hDiv hDset_prop hDcard hR'set_prop hβ1 hγr
          (fun d => by dsimp only [θ_d]; exact (crossCuspExp_norm _).le)
          (fun r₂' => by dsimp only [θ_r2]; exact (crossCuspExp_norm _).le)
          (fun C_s F' hCs_lo hCs_hi hF' hvF =>
            hIn2_all X hX_in2 M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
              hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_lo hDR_hi g d₀ v_f (s_f * s_h * a) C_s F' B Kw
              (R'set.filter (fun r' => r'.Coprime d₀)) γ_u W_h hg1 hg2 hDg hd01 hd0F hd0R haeff_abs
              hCs_lo hCs_hi hF' hvF hB1 hB_hi (by positivity)
              (fun r' hr' => hR'set_prop r' (Finset.mem_filter.mp hr').1)
              (fun r' _ => by dsimp only [γ_u]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, crossCuspExp_norm, mul_one]; exact hγr _)
              hWh_sm hWh_supp hWh_bd')
      have hsum_d0 : (∑ d₀ ∈ Finset.Icc 1 D0max, (1 / (d₀ : ℝ))) ≤ 4 * Real.log (X : ℝ) := by
        by_cases hD0 : D0max = 0
        · rw [hD0, show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty]; positivity
        · have h1 := sum_inv_Icc_le_one_add_log (Nat.pos_of_ne_zero hD0)
          have hD0_X : (D0max : ℝ) ≤ (X : ℝ) :=
            (by exact_mod_cast (min_le_left _ _).trans (Nat.div_le_self K₁ _) : (D0max : ℝ) ≤ (K₁ : ℝ)).trans
              (hK_hi.trans ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans_eq (Real.rpow_one _)))
          have hlg := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hD0) hD0_X
          linarith only [h1, hlg, hlX_2000]
      have hcard_vf : ((Nat.log 2 K₁ + 1 : ℕ) : ℝ) ≤ 4 * Real.log (X : ℝ) := by
        have hp : (2 : ℝ) ^ Nat.log 2 K₁ ≤ (X : ℝ) :=
          (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : K₁ ≠ 0) : (2 : ℝ) ^ Nat.log 2 K₁ ≤ (K₁ : ℝ)).trans
            (hK_hi.trans ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans_eq (Real.rpow_one _)))
        have h1 := Real.log_le_log (by positivity) hp
        rw [Real.log_pow] at h1
        have hln2 : (3 / 5 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
        push_cast; nlinarith only [h1, hln2, hlX_2000, Nat.cast_nonneg (α := ℝ) (Nat.log 2 K₁)]
      have hF_u : ‖𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u‖ * (1 + |u|) ^ 4 ≤ C_m6 * (1 + u ^ 2)⁻¹ := by
        have h1 := hCm6 y₀ u
        have hpos : 0 < 1 + |u| := by positivity
        calc ‖𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u‖ * (1 + |u|) ^ 4
            ≤ (C_m6 / (1 + |u|) ^ 6) * (1 + |u|) ^ 4 := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = C_m6 * ((1 + |u|) ^ 2)⁻¹ := by field_simp [hpos.ne']
          _ ≤ C_m6 * (1 + u ^ 2)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (one_add_sq_le_one_add_abs_sq u)) hCm6_pos.le
      dsimp only [Integrand]
      rw [norm_mul, norm_mul, crossCuspExp_norm, mul_one, hdecomp_u]
      have hinner_bd : ‖∑ s_f ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ d₀ ∈ Finset.Icc 1 D0max, ∑ v_f ∈ Finset.range (Nat.log 2 K₁ + 1),
          ∑ t ∈ ((Dset ×ˢ R'set) ×ˢ (Finset.Icc K₁ K₂ ×ˢ Finset.Icc K₁ K₂)).filter (fun t =>
              let d := t.1.1; let r₂' := t.1.2; let k₁ := t.2.1; let k₂ := t.2.2
              k₁.Coprime (d * g) ∧ k₂.Coprime (d * (g * r₂')) ∧
              k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ ∧
              (if s_f = 1 then k₂ < k₁ else k₁ < k₂) ∧
              let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
              Nat.gcd f_nat r₂' = d₀ ∧ (f_nat / d₀).factorization 2 = v_f),
            let d := t.1.1; let r₂' := t.1.2; let k₁ := t.2.1; let k₂ := t.2.2
            let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
            let f_odd : ℕ := ordCompl[2] (f_nat / d₀)
            let c : ℕ := k₁ * (r₂' / d₀)
            (θ_d d * θ_r2 r₂' * (γr (g * r₂') : ℂ) * β k₁ * starRingEnd ℂ (β k₂)) *
              (∑ r₁' ∈ R'set.filter (fun r' => r'.Coprime d₀), γ_u r₁' *
                ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                  s1InvPhaseBfi c (r₁' * k₂) ((s_f * s_h * a) * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ)))‖ ≤
          (1 + |u|) ^ 4 * (2 * 16 * Real.sqrt (Cdiv * C_in2) * (2000000 * C_di) * (4 * Real.log (X : ℝ)) * (4 * Real.log (X : ℝ)) *
            Real.log (X : ℝ) * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / (g : ℝ) ^ 2) * (X : ℝ) ^ (-(3 * ε / 25))) := by
        calc _ ≤ ∑ s_f ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ d₀ ∈ Finset.Icc 1 D0max, ∑ _v_f ∈ Finset.range (Nat.log 2 K₁ + 1),
                16 * Real.sqrt (Cdiv * C_in2) * Kw * Real.log (X : ℝ) *
                  (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(3 * ε / 25)) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun s_f hs_f => (norm_sum_le _ _).trans (Finset.sum_le_sum fun d₀ hd₀ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun v_f hv_f => hslice_bd s_f hs_f d₀ hd₀ v_f hv_f)))
          _ = 2 * ((Nat.log 2 K₁ + 1 : ℕ) : ℝ) * (∑ d₀ ∈ Finset.Icc 1 D0max, (1 / (d₀ : ℝ))) *
                (16 * Real.sqrt (Cdiv * C_in2) * Kw * Real.log (X : ℝ) * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / (g : ℝ) ^ 2) * (X : ℝ) ^ (-(3 * ε / 25))) := by
              have hcard2 : (({(1 : ℤ), -1} : Finset ℤ).card : ℝ) = 2 := by norm_num
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hcard2]
              rw [Finset.mul_sum]; symm; rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun d₀ _ => by ring
          _ ≤ 2 * (4 * Real.log (X : ℝ)) * (4 * Real.log (X : ℝ)) *
                (16 * Real.sqrt (Cdiv * C_in2) * Kw * Real.log (X : ℝ) * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / (g : ℝ) ^ 2) * (X : ℝ) ^ (-(3 * ε / 25))) := by gcongr
          _ = _ := by dsimp only [Kw]; ring
      calc ‖𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u‖ * ‖∑ s_f ∈ ({(1 : ℤ), -1} : Finset ℤ), _‖
          ≤ ‖𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u‖ * ((1 + |u|) ^ 4 *
              (2 * 16 * Real.sqrt (Cdiv * C_in2) * (2000000 * C_di) * (4 * Real.log (X : ℝ)) * (4 * Real.log (X : ℝ)) *
                Real.log (X : ℝ) * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / (g : ℝ) ^ 2) * (X : ℝ) ^ (-(3 * ε / 25)))) :=
            mul_le_mul_of_nonneg_left hinner_bd (norm_nonneg _)
        _ = (‖𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u‖ * (1 + |u|) ^ 4) *
              (2 * 16 * Real.sqrt (Cdiv * C_in2) * (2000000 * C_di) * (4 * Real.log (X : ℝ)) * (4 * Real.log (X : ℝ)) *
                Real.log (X : ℝ) * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / (g : ℝ) ^ 2) * (X : ℝ) ^ (-(3 * ε / 25))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hF_u (by positivity)
    -- Integrate `hpt_u` over `ℝ` (`∫ (1 + u^2)⁻¹ = π`) and multiply by `2 * M₁ / L_g`!
    set M_u : ℝ := C_m6 * (2 * 16 * Real.sqrt (Cdiv * C_in2) * (2000000 * C_di) * (4 * Real.log (X : ℝ)) * (4 * Real.log (X : ℝ)) *
        Real.log (X : ℝ) * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / (g : ℝ) ^ 2) * (X : ℝ) ^ (-(3 * ε / 25)))
    have hint_bd : ‖∫ u : ℝ, Integrand u‖ ≤ Real.pi * M_u := by
      calc ‖∫ u : ℝ, Integrand u‖ ≤ ∫ u : ℝ, ‖Integrand u‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ u : ℝ, M_u * (1 + u ^ 2)⁻¹ :=
            integral_mono hIntegrand_int.norm (integrable_inv_one_add_sq.const_mul M_u) fun u =>
              (hpt_u u).trans_eq (by dsimp only [M_u]; ring)
        _ = M_u * ∫ u : ℝ, (1 + u ^ 2)⁻¹ := integral_const_mul _ _
        _ = Real.pi * M_u := by rw [integral_univ_inv_one_add_sq]; ring
    rw [hpull_int, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (2 * (M₁ : ℝ) / L_g) * ‖∫ u : ℝ, Integrand u‖
        ≤ (2 * (M₁ : ℝ) / L_g) * (Real.pi * M_u) := mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = (2048000000 * Real.pi * C_m6 * C_di * Real.sqrt (Cdiv * C_in2)) *
            (Real.log (X : ℝ)) ^ 3 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(3 * ε / 25)) / (g : ℝ) := by
          dsimp only [M_u, L_g]; field_simp [hD₁_pos.ne', hR₁_pos.ne', hg_pos.ne']; norm_num
      _ ≤ _ := by gcongr; norm_num
  -- Step 4: Sum `hSmooth_bd` over `s_h ∈ {1, -1}` and `k_h ∈ range (L_H + 1)` + combine with `hBdy_bd`!
  have hMain_sum :
      ‖(∑ k_h ∈ Finset.range (L_H + 1), S_smooth 1 k_h) + (∑ k_h ∈ Finset.range (L_H + 1), S_smooth (-1) k_h)‖ ≤
      (1 / 256 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) / (g : ℝ) := by
    have h1 (s_h : ℤ) (hsh : |s_h| = 1) : ‖∑ k_h ∈ Finset.range (L_H + 1), S_smooth s_h k_h‖ ≤
        (8 * Real.log (X : ℝ)) * ((3000000000 * Real.pi * C_m6 * C_di * Real.sqrt (Cdiv * C_in2)) *
          (Real.log (X : ℝ)) ^ 3 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(3 * ε / 25)) / (g : ℝ)) := by
      calc ‖∑ k_h ∈ Finset.range (L_H + 1), S_smooth s_h k_h‖
          ≤ ∑ _k_h ∈ Finset.range (L_H + 1), ((3000000000 * Real.pi * C_m6 * C_di * Real.sqrt (Cdiv * C_in2)) *
              (Real.log (X : ℝ)) ^ 3 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(3 * ε / 25)) / (g : ℝ)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k_h hkh => hSmooth_bd s_h hsh k_h hkh)
        _ = ((L_H + 1 : ℕ) : ℝ) * ((3000000000 * Real.pi * C_m6 * C_di * Real.sqrt (Cdiv * C_in2)) *
              (Real.log (X : ℝ)) ^ 3 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(3 * ε / 25)) / (g : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hLH_log (by positivity)
    have hK_le : 2 * 8 * (3000000000 * Real.pi * C_m6 * C_di * Real.sqrt (Cdiv * C_in2)) ≤ K_main := by
      dsimp only [K_main]
      have hnn : 0 ≤ Real.pi * C_m6 * C_di * Real.sqrt (Cdiv * C_in2) := by positivity
      have h1 : 2 * 8 * (3000000000 * Real.pi * C_m6 * C_di * Real.sqrt (Cdiv * C_in2)) =
          48000000000 * (Real.pi * C_m6 * C_di * Real.sqrt (Cdiv * C_in2)) := by ring
      have h2 : 100000000000 * Real.pi * C_m6 * C_di * Real.sqrt (Cdiv * C_in2) =
          100000000000 * (Real.pi * C_m6 * C_di * Real.sqrt (Cdiv * C_in2)) := by ring
      linarith only [hnn, h1, h2]
    have hlog_save : K_main * (Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ (-(3 * ε / 25)) ≤ (1 / 256 : ℝ) * (X : ℝ) ^ (-(ε / 20)) := by
      calc _ ≤ ((1 / 256 : ℝ) * (X : ℝ) ^ (7 * ε / 100)) * (X : ℝ) ^ (-(3 * ε / 25)) :=
            mul_le_mul_of_nonneg_right hLog4_dom (by positivity)
        _ = (1 / 256 : ℝ) * (X : ℝ) ^ (7 * ε / 100 + -(3 * ε / 25)) := by rw [mul_assoc, ← Real.rpow_add hXpos]
        _ = (1 / 256 : ℝ) * (X : ℝ) ^ (-(ε / 20)) := by congr 2; ring
    calc ‖(∑ k_h ∈ Finset.range (L_H + 1), S_smooth 1 k_h) + (∑ k_h ∈ Finset.range (L_H + 1), S_smooth (-1) k_h)‖
        ≤ ‖∑ k_h ∈ Finset.range (L_H + 1), S_smooth 1 k_h‖ + ‖∑ k_h ∈ Finset.range (L_H + 1), S_smooth (-1) k_h‖ := norm_add_le _ _
      _ ≤ (2 * 8 * (3000000000 * Real.pi * C_m6 * C_di * Real.sqrt (Cdiv * C_in2))) * (Real.log (X : ℝ)) ^ 4 *
            (X : ℝ) ^ (-(3 * ε / 25)) * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (g : ℝ)) := by
          have hb1 := h1 1 (by norm_num); have hb2 := h1 (-1) (by norm_num)
          linarith only [hb1, hb2, show (8 * Real.log (X : ℝ)) * ((3000000000 * Real.pi * C_m6 * C_di * Real.sqrt (Cdiv * C_in2)) *
              (Real.log (X : ℝ)) ^ 3 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(3 * ε / 25)) / (g : ℝ)) +
            (8 * Real.log (X : ℝ)) * ((3000000000 * Real.pi * C_m6 * C_di * Real.sqrt (Cdiv * C_in2)) *
              (Real.log (X : ℝ)) ^ 3 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(3 * ε / 25)) / (g : ℝ)) =
            (2 * 8 * (3000000000 * Real.pi * C_m6 * C_di * Real.sqrt (Cdiv * C_in2))) * (Real.log (X : ℝ)) ^ 4 *
              (X : ℝ) ^ (-(3 * ε / 25)) * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (g : ℝ)) by ring]
      _ ≤ (K_main * (Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ (-(3 * ε / 25))) * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (g : ℝ)) := by gcongr
      _ ≤ ((1 / 256 : ℝ) * (X : ℝ) ^ (-(ε / 20))) * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (g : ℝ)) :=
          mul_le_mul_of_nonneg_right hlog_save (by positivity)
      _ = _ := by ring
  rw [hsplit_bdy]
  have hb1 := hBdy_bd 1 (by norm_num)
  have hb2 := hBdy_bd (-1) (by norm_num)
  have h128 : (1 / 128 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) / (g : ℝ) =
      (1 / 256 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) / (g : ℝ) +
      (1 / 512 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) / (g : ℝ) +
      (1 / 512 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) / (g : ℝ) := by ring
  calc ‖((∑ k_h ∈ Finset.range (L_H + 1), S_smooth 1 k_h) + (∑ k_h ∈ Finset.range (L_H + 1), S_smooth (-1) k_h)) -
          (S_bdy 1 + S_bdy (-1))‖
      ≤ ‖(∑ k_h ∈ Finset.range (L_H + 1), S_smooth 1 k_h) + (∑ k_h ∈ Finset.range (L_H + 1), S_smooth (-1) k_h)‖ +
          (‖S_bdy 1‖ + ‖S_bdy (-1)‖) := (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ _ := by linarith only [hMain_sum, hb1, hb2, h128]

end
end Bfi47

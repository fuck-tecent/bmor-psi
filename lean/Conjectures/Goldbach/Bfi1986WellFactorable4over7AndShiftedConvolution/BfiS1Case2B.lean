import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Case2BSlice

/-!
Layer 2D Part 5D-2 (`BfiS1Case2B`):
Complete Case 2B (`X^(49/100) ≤ K₁ ≤ 16 X^(1/2)`) bound `stage1S1TruncPerGCoprime_case2B_bound`.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Bfi47Spec.Exc Bfi47Spec.Weighted Bfi47Spec.Watt Bfi47Spec.Sparse Bfi47Spec.Bilinear

noncomputable section

/-- Elementary telescoping bound `∑_{n=1}^N 1 / √n ≤ 2 √N`. -/
private lemma sum_inv_sqrt_Icc_le (N : ℕ) :
    (∑ n ∈ Icc 1 N, (1 / Real.sqrt (n : ℝ))) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by ext x; simp; omega,
      sum_insert (by simp)]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
      have hsum_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by positivity
      have hdiff : Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) =
          1 / (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) := by
        rw [eq_div_iff hsum_pos.ne']
        have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (k : ℝ) ^ 2 = 1 := by
          rw [Real.sq_sqrt hk1.le, Real.sq_sqrt hk]; push_cast; ring
        linarith only [hsq, show (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) =
          Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (k : ℝ) ^ 2 by ring]
      rw [hdiff, mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hk1) hsum_pos]
      have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith only [])
      linarith only [hle]
    linarith only [ih, hstep]

set_option maxHeartbeats 3200000 in
/-- Complete Case 2B (`X^(49/100) ≤ K₁`, `K₂ ≤ 16 X^(1/2)`) bound for `stage1S1TruncPerGCoprime`! -/
theorem stage1S1TruncPerGCoprime_case2B_bound {a : ℤ} {ε : ℝ}
    (ha : a ≠ 0) (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) :
    ∃ X₀ : ℝ, Real.exp 2000 ≤ X₀ ∧
      ∀ (X : ℕ), X₀ ≤ (X : ℝ) →
        ∀ (M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ),
          1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
          1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 2 * K₁ →
          (X : ℝ) ^ ((49 : ℝ) / 100) ≤ (K₁ : ℝ) →
          (K₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) →
          (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
          M₂ * K₂ ≤ X →
          1 ≤ D₁ → D₁ ≤ D₂ → D₂ ≤ 2 * D₁ →
          1 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
          (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) →
          (R₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ) →
          (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 5) ≤ ((D₁ * R₁ : ℕ) : ℝ) →
          ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) →
          ∀ (β : ℕ → ℂ) (γr : ℕ → ℝ),
            (∀ k ∈ Icc K₁ K₂, ‖β k‖ ≤ 1) →
            (∀ r, |γr r| ≤ 1) →
            let Dset := (Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs)
            let Rset := (Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs)
            let Gset := (Icc 1 R₂).filter (fun g => Odd g ∧ Nat.Coprime g a.natAbs)
            ∀ g ∈ Gset,
              let L_g : ℝ := (D₁ : ℝ) * (R₁ : ℝ) ^ 2 / (g : ℝ)
              let H_g : ℕ := ⌊(8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊
              ‖stage1S1TruncPerGCoprime a M₁ g H_g Dset Rset γr K₁ K₂ β‖ ≤
                (1 / 128 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 100)) / (g : ℝ) := by
  obtain ⟨C_in2, X₀_in2, hCin2_pos, _, hIn2_all⟩ := case2B_in2_shell_bound ha hε hε_le
  obtain ⟨C_di, hCdi_pos, hDi⟩ := exists_dyadPartInv_C4_bound
  obtain ⟨C_m6, hCm6_pos, hCm6⟩ := exists_mellinSepInvS32_fourier_bound_N 6
  let N_bdy : ℕ := ⌈4000 / ε⌉₊
  obtain ⟨C_dec, hCdec_pos, hDec⟩ := schwartz_fourier_decay dispPhiS N_bdy
  obtain ⟨Cdiv, hCdiv_pos, hDiv⟩ := exists_divisors_card_le_rpow (η := ε / 200) (by positivity)
  let K_main : ℝ := 100000000000000 * Real.pi * C_m6 * C_di * Cdiv * Real.sqrt C_in2 + 1
  have hKmain_pos : 0 < K_main := by positivity
  have hev : ∀ᶠ x : ℝ in atTop,
      X₀_in2 ≤ x ∧ Real.exp 2000 ≤ x ∧
      (1000000 : ℝ) ≤ x ∧
      K_main * (Real.log x) ^ 4 ≤ (1 / 256 : ℝ) * x ^ (ε / 200) ∧
      (100000 : ℝ) * C_dec * x ^ (10 : ℕ) ≤ (1 / 256 : ℝ) * x ^ (19 : ℕ) := by
    have h1 : ∀ᶠ x : ℝ in atTop, X₀_in2 ≤ x := eventually_ge_atTop _
    have h2 : ∀ᶠ x : ℝ in atTop, Real.exp 2000 ≤ x := eventually_ge_atTop _
    have h3 : ∀ᶠ x : ℝ in atTop, (1000000 : ℝ) ≤ x := eventually_ge_atTop _
    have h4 : ∀ᶠ x : ℝ in atTop, K_main * (Real.log x) ^ 4 ≤ (1 / 256 : ℝ) * x ^ (ε / 200) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (show (0 : ℝ) < ε / 200 by positivity)).bound
        (show 0 < (1 / 256 : ℝ) / K_main by positivity)
      filter_upwards [ho, eventually_ge_atTop (Real.exp 2000)] with x hx hx2000
      have hlog_pos : 0 < Real.log x := by
        have : 2000 ≤ Real.log x := by rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hx2000
        linarith only [this]
      have hxpos : 0 < x := (Real.exp_pos 2000).trans_le hx2000
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _), Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)] at hx
      rw [show (Real.log x) ^ (4 : ℕ) = (Real.log x) ^ (4 : ℝ) from (Real.rpow_natCast _ 4).symm]
      calc K_main * (Real.log x) ^ (4 : ℝ) ≤ K_main * ((1 / 256 : ℝ) / K_main * x ^ (ε / 200)) :=
            mul_le_mul_of_nonneg_left hx hKmain_pos.le
        _ = (1 / 256 : ℝ) * x ^ (ε / 200) := by field_simp [hKmain_pos.ne']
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
  obtain ⟨hX_in2, hX_exp, hX_big, hLog5_dom, hBdy_dom⟩ := hX₀ (X : ℝ) ((le_max_left _ _).trans hX)
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2000) hX_exp
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith only [Real.add_one_le_exp (2000 : ℝ), hX_exp]
  have hlX_2000 : (2000 : ℝ) ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hX_exp
  have hlX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlX_2000]
  have hg1 : 1 ≤ g := (mem_Icc.mp (mem_filter.mp hg).1).1
  have hg2 : g ≤ R₂ := (mem_Icc.mp (mem_filter.mp hg).1).2
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by positivity
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by positivity
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by positivity
  have hR₁_pos : (0 : ℝ) < (R₁ : ℝ) := by positivity
  have hg_pos : (0 : ℝ) < (g : ℝ) := by positivity
  have hLg_pos : 0 < L_g := by dsimp only [L_g]; positivity
  -- Degenerate cases: `H_g = 0` or `K₁ < D₁ * g` ⇒ `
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
      refine sum_eq_zero fun d hd => sum_eq_zero fun r₁' _ => sum_eq_zero fun r₂' _ => ?_
      split_ifs
      · suffices hs : (∑ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
            ∑ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
              if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                β k₁ * starRingEnd ℂ (β k₂) *
                  ∑ h ∈ (Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (fun h => h ≠ 0),
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)) *
                    s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * h)
              else 0) = 0 by rw [hs, mul_zero]
        refine sum_eq_zero fun k₁ hk₁ => sum_eq_zero fun k₂ hk₂ => ite_eq_right fun hc => ?_
        have hd1 := (mem_Icc.mp (mem_filter.mp hd).1).1
        have hk1I := mem_Icc.mp (mem_filter.mp hk₁).1
        have hk2I := mem_Icc.mp (mem_filter.mp hk₂).1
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
  -- Shared bounds on `Dset`, `R'set`, `L_H := Nat.lo
  set R'set : Finset ℕ := (Icc 1 (Rset.sup id)).filter fun r' => g * r' ∈ Rset
  have hDset_prop : ∀ d ∈ Dset, D₁ ≤ d ∧ d ≤ D₂ := fun d hd => mem_Icc.mp (mem_filter.mp hd).1
  have hDcard : (Dset.card : ℝ) ≤ 2 * (D₁ : ℝ) := by
    have : Dset.card ≤ 2 * D₁ := (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  have hR'set_prop : ∀ r' ∈ R'set, Odd r' ∧ (R₁ : ℝ) / (g : ℝ) ≤ (r' : ℝ) ∧ (r' : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) := fun r' hr' => by
    have hgr := (mem_filter.mp hr').2
    obtain ⟨hI, hodd, _⟩ := mem_filter.mp hgr
    obtain ⟨h1, h2⟩ := mem_Icc.mp hI
    refine ⟨hodd.of_dvd_nat (dvd_mul_left r' g), ?_, ?_⟩
    · rw [div_le_iff₀ hg_pos]
      have h0 : (R₁ : ℝ) ≤ (g : ℝ) * (r' : ℝ) := by exact_mod_cast h1
      linarith only [h0]
    · rw [le_div_iff₀ hg_pos]
      have h0 : (g : ℝ) * (r' : ℝ) ≤ 2 * (R₁ : ℝ) := by exact_mod_cast h2.trans hR₂
      linarith only [h0]
  have hR'card : (R'set.card : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) := by
    have hsub : R'set ⊆ Icc 1 ⌊2 * (R₁ : ℝ) / (g : ℝ)⌋₊ := fun r' hr' =>
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hr').1).1, Nat.le_floor (hR'set_prop r' hr').2.2⟩
    have hc : R'set.card ≤ ⌊2 * (R₁ : ℝ) / (g : ℝ)⌋₊ := (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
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
  -- Step 1: Split `h ∈ (Icc (-H_g) H_g).filter (· ≠ 
  let S_smooth (s_h : ℤ) (k_h : ℕ) : ℂ :=
    ∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
      if r₁'.Coprime r₂' then
        let L : ℕ := d * g * r₁' * r₂'
        ((γr (g * r₁') * γr (g * r₂') * ((M₁ : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
          ∑ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
            ∑ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
              if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                let f' : ℤ := ((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)
                β k₁ * starRingEnd ℂ (β k₂) *
                  ∑ h ∈ Icc 1 ⌊2 * (2 : ℝ) ^ k_h⌋₊,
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
          ∑ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
            ∑ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
              if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                let f' : ℤ := ((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)
                β k₁ * starRingEnd ℂ (β k₂) *
                  ∑ h ∈ Icc (H_g + 1) (2 * 2 ^ L_H),
                    (∑ k_h ∈ range (L_H + 1), dyadPart k_h (h : ℝ)) *
                    𝓕 (dispPhiS : ℝ → ℂ) (((s_h : ℝ) * (h : ℝ)) * (M₁ : ℝ) / (L : ℝ)) *
                    s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * f' * (s_h * (h : ℤ)))
              else 0
      else 0
  have hsplit_bdy :
      stage1S1TruncPerGCoprime a M₁ g H_g Dset Rset γr K₁ K₂ β =
        ((∑ k_h ∈ range (L_H + 1), S_smooth 1 k_h) + (∑ k_h ∈ range (L_H + 1), S_smooth (-1) k_h)) -
        (S_bdy 1 + S_bdy (-1)) := by
    unfold stage1S1TruncPerGCoprime
    dsimp only [S_smooth, S_bdy]
    have hpull_k : ∀ s_h : ℤ,
        (∑ k_h ∈ range (L_H + 1), S_smooth s_h k_h) - S_bdy s_h =
        ∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
          if r₁'.Coprime r₂' then
            let L : ℕ := d * g * r₁' * r₂'
            ((γr (g * r₁') * γr (g * r₂') * ((M₁ : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
              ∑ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                ∑ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                  if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                    let f' : ℤ := ((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)
                    β k₁ * starRingEnd ℂ (β k₂) *
                      ∑ h ∈ Icc 1 H_g,
                        𝓕 (dispPhiS : ℝ → ℂ) (((s_h : ℝ) * (h : ℝ)) * (M₁ : ℝ) / (L : ℝ)) *
                        s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * f' * (s_h * (h : ℤ)))
                  else 0
          else 0 := fun s_h => by
      dsimp only [S_smooth, S_bdy]
      rw [sum_comm]
      simp_rw [sum_comm (s := range (L_H + 1)) (t := R'set)]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun r₁' _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun r₂' _ => ?_
      by_cases hcop : r₁'.Coprime r₂'
      · simp_rw [ite_eq_left hcop, ← mul_sum, ← mul_sub]
        congr 1
        rw [sum_comm, ← sum_sub_distrib]
        refine sum_congr rfl fun k₁ _ => ?_
        rw [sum_comm, ← sum_sub_distrib]
        refine sum_congr rfl fun k₂ _ => ?_
        by_cases hc : k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
        · simp_rw [ite_eq_left hc, ← mul_sum, ← mul_sub]
          congr 1
          have hsh := sharp_Icc_eq_dyadPart_sub_boundary hHg1 (fun h : ℕ =>
            𝓕 (dispPhiS : ℝ → ℂ) (((s_h : ℝ) * (h : ℝ)) * (M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)) *
            s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ))))
          rw [hsh]; refine congrArg₂ (· - ·) ?_ ?_
          · refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _
          · refine sum_congr rfl fun _ _ => mul_assoc _ _ _
        · simp_rw [ite_eq_right hc, sum_const_zero, sub_self]
      · simp_rw [ite_eq_right hcop, sum_const_zero, sub_self]
    have hre : ((∑ k_h ∈ range (L_H + 1), S_smooth 1 k_h) + (∑ k_h ∈ range (L_H + 1), S_smooth (-1) k_h)) -
        (S_bdy 1 + S_bdy (-1)) =
        ((∑ k_h ∈ range (L_H + 1), S_smooth 1 k_h) - S_bdy 1) +
        ((∑ k_h ∈ range (L_H + 1), S_smooth (-1) k_h) - S_bdy (-1)) := by ring
    rw [hre, hpull_k 1, hpull_k (-1), ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_add_distrib]; refine sum_congr rfl fun r₁' _ => ?_
    rw [← sum_add_distrib]; refine sum_congr rfl fun r₂' _ => ?_
    by_cases hcop : r₁'.Coprime r₂'
    · rw [ite_eq_left hcop, ite_eq_left hcop, ite_eq_left hcop, ← mul_add, ← sum_add_distrib]
      refine congrArg₂ (· * ·) rfl (sum_congr rfl fun k₁ _ => ?_)
      rw [← sum_add_distrib]; refine sum_congr rfl fun k₂ _ => ?_
      by_cases hc : k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
      · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, ← mul_add]
        refine congrArg₂ (· * ·) rfl ?_
        have hIcc : (Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (fun h : ℤ => h ≠ 0) =
            (Icc 1 H_g).image (fun h : ℕ => (h : ℤ)) ∪ (Icc 1 H_g).image (fun h : ℕ => -(h : ℤ)) := by
          ext z; simp only [mem_filter, mem_Icc, mem_union, mem_image]
          constructor
          · rintro ⟨⟨h1, h2⟩, hne⟩
            by_cases hp : 0 < z
            · exact Or.inl ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩
            · exact Or.inr ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩
          · rintro (⟨h, ⟨h1, h2⟩, rfl⟩ | ⟨h, ⟨h1, h2⟩, rfl⟩) <;> refine ⟨⟨by omega, by omega⟩, by omega⟩
        have hdisj : Disjoint ((Icc 1 H_g).image (fun h : ℕ => (h : ℤ)))
            ((Icc 1 H_g).image (fun h : ℕ => -(h : ℤ))) :=
          disjoint_left.mpr fun z h1 h2 => by
            obtain ⟨n₁, hn₁, rfl⟩ := mem_image.mp h1
            obtain ⟨n₂, hn₂, heq⟩ := mem_image.mp h2
            have := (mem_Icc.mp hn₁).1; have := (mem_Icc.mp hn₂).1; omega
        rw [hIcc, sum_union hdisj, sum_image (fun _ _ _ _ h => by exact_mod_cast h),
          sum_image (fun _ _ _ _ h => by have := neg_inj.mp h; exact_mod_cast this)]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine sum_congr rfl fun h _ => ?_
          refine congrArg₂ (· * ·) ?_ ?_
          · exact congrArg (𝓕 (dispPhiS : ℝ → ℂ)) (by push_cast; ring)
          · exact congrArg (s1InvPhaseBfi _ _) (by push_cast; ring)
        · refine sum_congr rfl fun h _ => ?_
          refine congrArg₂ (· * ·) ?_ ?_
          · exact congrArg (𝓕 (dispPhiS : ℝ → ℂ)) (by push_cast; ring)
          · exact congrArg (s1InvPhaseBfi _ _) (by push_cast; ring)
      · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc, add_zero]
    · rw [ite_eq_right hcop, ite_eq_right hcop, ite_eq_right hcop, add_zero]
  -- Step 2: Bound `‖S_bdy s_h‖ ≤ (1 / 512) * ((M₁ K₁
  have hBdy_bd : ∀ s_h : ℤ, |s_h| = 1 →
      ‖S_bdy s_h‖ ≤ (1 / 512 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) / (g : ℝ) := by
    intro s_h hsh
    have hshR : |(s_h : ℝ)| = 1 := by exact_mod_cast hsh
    have hpt_h : ∀ d ∈ Dset, ∀ r₁' ∈ R'set, ∀ r₂' ∈ R'set, ∀ h ∈ Icc (H_g + 1) (2 * 2 ^ L_H),
        ‖𝓕 (dispPhiS : ℝ → ℂ) (((s_h : ℝ) * (h : ℝ)) * (M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ))‖ ≤
          C_dec * (X : ℝ) ^ (-20 : ℝ) := by
      intro d hd r₁' hr₁' r₂' hr₂' h hh
      have hL_hi := (hL_bds d hd r₁' hr₁' r₂' hr₂').2
      have hL_pos : (0 : ℝ) < ((d * g * r₁' * r₂' : ℕ) : ℝ) := lt_of_lt_of_le hLg_pos (hL_bds d hd r₁' hr₁' r₂' hr₂').1
      have hh_gt : (8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200) ≤ (h : ℝ) := by
        have h1 : (8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200) < (H_g : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (H_g : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast (mem_Icc.mp hh).1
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
    have hKcard : ((Icc K₁ K₂).card : ℝ) ≤ 2 * (K₁ : ℝ) := by
      have : (Icc K₁ K₂).card ≤ 2 * K₁ := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have hcard_bdy : ((Icc (H_g + 1) (2 * 2 ^ L_H)).card : ℝ) ≤
        32 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ))) * (X : ℝ) ^ (ε / 200) := by
      have hc : (Icc (H_g + 1) (2 * 2 ^ L_H)).card ≤ 2 * 2 ^ L_H := by rw [Nat.card_Icc]; omega
      calc ((Icc (H_g + 1) (2 * 2 ^ L_H)).card : ℝ) ≤ 2 * (2 : ℝ) ^ L_H := by exact_mod_cast hc
        _ ≤ 2 * (16 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ))) * (X : ℝ) ^ (ε / 200)) :=
            mul_le_mul_of_nonneg_left h2LH_le (by norm_num)
        _ = _ := by ring
    have hraw : ‖S_bdy s_h‖ ≤
        (Dset.card : ℝ) * (R'set.card : ℝ) ^ 2 * ((M₁ : ℝ) / L_g) * ((Icc K₁ K₂).card : ℝ) ^ 2 *
          ((Icc (H_g + 1) (2 * 2 ^ L_H)).card : ℝ) * (C_dec * (X : ℝ) ^ (-20 : ℝ)) := by
      dsimp only [S_bdy]
      calc _ ≤ ∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
              ((M₁ : ℝ) / L_g) * (((Icc K₁ K₂).card : ℝ) ^ 2 *
                (((Icc (H_g + 1) (2 * 2 ^ L_H)).card : ℝ) * (C_dec * (X : ℝ) ^ (-20 : ℝ)))) := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => (norm_sum_le _ _).trans (sum_le_sum fun r₁' hr₁' =>
              (norm_sum_le _ _).trans (sum_le_sum fun r₂' hr₂' => ?_)))
            split_ifs
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
                abs_of_pos (div_pos hM₁_pos (lt_of_lt_of_le hLg_pos (hL_bds d hd r₁' hr₁' r₂' hr₂').1))]
              have hpref : |γr (g * r₁')| * |γr (g * r₂')| * ((M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)) ≤ (M₁ : ℝ) / L_g := by
                have hγ1 : |γr (g * r₁')| * |γr (g * r₂')| ≤ 1 := (mul_le_mul (hγr _) (hγr _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
                exact (mul_le_of_le_one_left (by positivity) hγ1).trans
                  (div_le_div_of_nonneg_left hM₁_pos.le hLg_pos (hL_bds d hd r₁' hr₁' r₂' hr₂').1)
              refine mul_le_mul hpref ?_ (norm_nonneg _) (by positivity)
              calc ‖∑ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                      ∑ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                        if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                          β k₁ * starRingEnd ℂ (β k₂) *
                            ∑ h ∈ Icc (H_g + 1) (2 * 2 ^ L_H),
                              (∑ k_h ∈ range (L_H + 1), dyadPart k_h (h : ℝ)) *
                              𝓕 (dispPhiS : ℝ → ℂ) (((s_h : ℝ) * (h : ℝ)) * (M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)) *
                              s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))
                        else 0‖
                  ≤ ∑ _k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                      ∑ _k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                        (((Icc (H_g + 1) (2 * 2 ^ L_H)).card : ℝ) * (C_dec * (X : ℝ) ^ (-20 : ℝ))) := by
                    refine (norm_sum_le _ _).trans (sum_le_sum fun k₁ hk₁ => (norm_sum_le _ _).trans (sum_le_sum fun k₂ hk₂ => ?_))
                    split_ifs
                    · rw [norm_mul, norm_mul, RCLike.norm_conj]
                      have hβ12 : ‖β k₁‖ * ‖β k₂‖ ≤ 1 :=
                        (mul_le_mul (hβ1 k₁ (mem_filter.mp hk₁).1) (hβ1 k₂ (mem_filter.mp hk₂).1)
                          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
                      refine (mul_le_of_le_one_left (norm_nonneg _) hβ12).trans ?_
                      calc ‖∑ h ∈ Icc (H_g + 1) (2 * 2 ^ L_H), _‖
                          ≤ ∑ _h ∈ Icc (H_g + 1) (2 * 2 ^ L_H), (C_dec * (X : ℝ) ^ (-20 : ℝ)) :=
                            (norm_sum_le _ _).trans (sum_le_sum fun h hh => by
                              rw [norm_mul, norm_mul]
                              have hw1 := norm_dyadPart_sum_le_one (L := L_H) (x := (h : ℝ)) (by exact_mod_cast (by have := (mem_Icc.mp hh).1; omega : 1 ≤ h))
                              exact (mul_le_of_le_one_right (by positivity) (norm_s1InvPhaseBfi_le_one _ _ _)).trans
                                ((mul_le_of_le_one_left (norm_nonneg _) hw1).trans (hpt_h d hd r₁' hr₁' r₂' hr₂' h hh)))
                        _ = _ := by rw [sum_const, nsmul_eq_mul]
                    · rw [norm_zero]; positivity
                _ ≤ ((Icc K₁ K₂).card : ℝ) ^ 2 *
                      (((Icc (H_g + 1) (2 * 2 ^ L_H)).card : ℝ) * (C_dec * (X : ℝ) ^ (-20 : ℝ))) := by
                    simp only [sum_const, nsmul_eq_mul]
                    have hc1 : (((Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁')))).card : ℝ) ≤ ((Icc K₁ K₂).card : ℝ) := by
                      exact_mod_cast card_filter_le _ _
                    have hc2 : (((Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂')))).card : ℝ) ≤ ((Icc K₁ K₂).card : ℝ) := by
                      exact_mod_cast card_filter_le _ _
                    rw [sq, mul_assoc]; gcongr
            · rw [norm_zero]; positivity
        _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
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
  -- Step 3: Bound each smooth dyadic shell `S_smooth
  have hSmooth_bd : ∀ s_h : ℤ, |s_h| = 1 → ∀ k_h ∈ range (L_H + 1),
      ‖S_smooth s_h k_h‖ ≤
        (1000000000000 * Real.pi * C_m6 * C_di * Cdiv * Real.sqrt C_in2) *
          (Real.log (X : ℝ)) ^ 3 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(3 * ε / 200)) / (g : ℝ) := by
    intro s_h hsh k_h hkh
    have hshR : |(s_h : ℝ)| = 1 := by exact_mod_cast hsh
    set B : ℝ := (2 : ℝ) ^ k_h
    have hB1 : 1 ≤ B := one_le_pow₀ (by norm_num)
    have hB_pos : 0 < B := by positivity
    have hB_hi : B ≤ 16 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ))) * (X : ℝ) ^ (ε / 200) := by
      have h1 : B ≤ (2 : ℝ) ^ L_H := by
        dsimp only [B]; exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.lt_succ_iff.mp (mem_range.mp hkh))
      exact h1.trans h2LH_le
    set y₀ : ℝ := (s_h : ℝ) * (2 * B * (M₁ : ℝ) / L_g)
    -- Apply `mellinSep_h_L_identity` and pull `((2 * M
    let Integrand (u : ℝ) : ℂ :=
      𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u * crossCuspExp (u * Real.log 2) *
      ∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
        if r₁'.Coprime r₂' then
          ((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) *
          crossCuspExp (u * Real.log ((d : ℝ) / (D₁ : ℝ))) *
          crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) *
          crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ))) *
          ∑ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
            ∑ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
              if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                let f' : ℤ := ((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)
                β k₁ * starRingEnd ℂ (β k₂) *
                  ∑ h ∈ Icc 1 ⌊2 * B⌋₊,
                    (dyadPartInv k_h (h : ℝ) * crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                    s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * f' * (s_h * (h : ℤ)))
              else 0
        else 0
    have hint_term : ∀ d ∈ Dset, ∀ r₁' ∈ R'set, ∀ r₂' ∈ R'set, ∀ k₁ ∈ Icc K₁ K₂, ∀ k₂ ∈ Icc K₁ K₂,
        ∀ h ∈ Icc 1 ⌊2 * B⌋₊,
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
              ∑ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                ∑ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                  if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                    let f' : ℤ := ((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)
                    β k₁ * starRingEnd ℂ (β k₂) *
                      ∑ h ∈ Icc 1 ⌊2 * B⌋₊,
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
              ∑ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                ∑ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                  if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                    let f' : ℤ := ((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)
                    β k₁ * starRingEnd ℂ (β k₂) *
                      ∑ h ∈ Icc 1 ⌊2 * B⌋₊,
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
            have hgr1 : (0 : ℝ) < ((g * r₁' : ℕ) : ℝ) := by exact_mod_cast (hR₁.trans (mem_Icc.mp (mem_filter.mp (mem_filter.mp hr₁').2).1).1)
            have hgr2 : (0 : ℝ) < ((g * r₂' : ℕ) : ℝ) := by exact_mod_cast (hR₁.trans (mem_Icc.mp (mem_filter.mp (mem_filter.mp hr₂').2).1).1)
            have hrat : (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g) =
                ((d : ℝ) / (D₁ : ℝ)) * (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ)) * (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ)) := by
              dsimp only [L_g]; push_cast; field_simp [hD₁_pos.ne', hR₁_pos.ne', hg_pos.ne']
            rw [hrat, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
          have hexp_L : ∀ u : ℝ, crossCuspExp (u * Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g)) =
              crossCuspExp (u * Real.log ((d : ℝ) / (D₁ : ℝ))) *
              crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) *
              crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ))) := fun u => by
            unfold crossCuspExp; rw [hlog_L, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
          have h1 : ∀ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
              ∀ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
              ∀ h ∈ Icc 1 ⌊2 * B⌋₊,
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
              (k := k_h) (ε_h := (s_h : ℝ)) (h := h) hLg_pos hLb.1 hLb.2 hshR (mem_Icc.mp hh).1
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
                ∑ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                  ∑ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                    if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                      β k₁ * starRingEnd ℂ (β k₂) * ∑ h ∈ Icc 1 ⌊2 * B⌋₊,
                        dyadPart k_h (h : ℝ) * 𝓕 (dispPhiS : ℝ → ℂ) (((s_h : ℝ) * (h : ℝ)) * (M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)) *
                        s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))
                    else 0) =
              ((2 * (M₁ : ℝ) / L_g : ℝ) : ℂ) *
                ∑ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                  ∑ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                    if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                      ∑ h ∈ Icc 1 ⌊2 * B⌋₊, ∫ u : ℝ,
                        𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u *
                          (crossCuspExp (u * Real.log 2) * crossCuspExp (u * Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g)) *
                            crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                          (((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * (β k₁ * starRingEnd ℂ (β k₂)) * dyadPartInv k_h (h : ℝ) *
                            s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ))))
                    else 0 := by
            rw [mul_sum, mul_sum]
            refine sum_congr rfl fun k₁ hk₁ => ?_
            rw [mul_sum, mul_sum]
            refine sum_congr rfl fun k₂ hk₂ => ?_
            by_cases hc : k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
            · rw [ite_eq_left hc, ite_eq_left hc, ← mul_assoc, mul_sum, mul_sum]
              refine sum_congr rfl fun h hh => (mul_assoc _ _ _).trans (h1 k₁ hk₁ k₂ hk₂ h hh)
            · rw [ite_eq_right hc, ite_eq_right hc, mul_zero, mul_zero]
          rw [hpull_k]; congr 1
          have hint_inner : ∀ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
              ∀ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
              Integrable (fun u : ℝ =>
                if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                  ∑ h ∈ Icc 1 ⌊2 * B⌋₊,
                    𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u *
                      (crossCuspExp (u * Real.log 2) * crossCuspExp (u * Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g)) *
                        crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                      (((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * (β k₁ * starRingEnd ℂ (β k₂)) * dyadPartInv k_h (h : ℝ) *
                        s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ))))
                else 0) := fun k₁ hk₁ k₂ hk₂ => by
            by_cases hc : k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
            · simp_rw [ite_eq_left hc]
              exact integrable_finset_sum_E _ fun h hh =>
                hint_term d hd r₁' hr₁' r₂' hr₂' k₁ (mem_filter.mp hk₁).1 k₂ (mem_filter.mp hk₂).1 h hh
            · simp_rw [ite_eq_right hc]; exact integrable_zero _ _ _
          have hpull_sum :
              (∑ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                ∑ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                  if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                    ∑ h ∈ Icc 1 ⌊2 * B⌋₊, ∫ u : ℝ,
                      𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u *
                        (crossCuspExp (u * Real.log 2) * crossCuspExp (u * Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g)) *
                          crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                        (((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * (β k₁ * starRingEnd ℂ (β k₂)) * dyadPartInv k_h (h : ℝ) *
                          s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ))))
                  else 0) =
              ∫ u : ℝ, ∑ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                ∑ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                  if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                    ∑ h ∈ Icc 1 ⌊2 * B⌋₊,
                      𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u *
                        (crossCuspExp (u * Real.log 2) * crossCuspExp (u * Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g)) *
                          crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                        (((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * (β k₁ * starRingEnd ℂ (β k₂)) * dyadPartInv k_h (h : ℝ) *
                          s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ))))
                  else 0 := by
            rw [integral_finset_sum_E _ fun k₁ hk₁ => integrable_finset_sum_E _ fun k₂ hk₂ => hint_inner k₁ hk₁ k₂ hk₂]
            refine sum_congr rfl fun k₁ hk₁ => ?_
            rw [integral_finset_sum_E _ fun k₂ hk₂ => hint_inner k₁ hk₁ k₂ hk₂]
            refine sum_congr rfl fun k₂ hk₂ => ?_
            by_cases hc : k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
            · simp_rw [ite_eq_left hc]
              rw [integral_finset_sum_E _ fun h hh =>
                hint_term d hd r₁' hr₁' r₂' hr₂' k₁ (mem_filter.mp hk₁).1 k₂ (mem_filter.mp hk₂).1 h hh]
            · simp_rw [ite_eq_right hc, integral_zero]
          rw [hpull_sum]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          simp_rw [ite_eq_left hcop, hexp_L u, mul_sum]
          refine sum_congr rfl fun k₁ _ => ?_
          refine sum_congr rfl fun k₂ _ => ?_
          by_cases hc : k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
          · rw [ite_eq_left hc, ite_eq_left hc, mul_sum, mul_sum]
            refine sum_congr rfl fun h _ => by ring
          · rw [ite_eq_right hc, ite_eq_right hc, mul_zero, mul_zero]
        · simp_rw [ite_eq_right hcop, mul_zero, integral_zero, mul_zero]
      dsimp only [S_smooth]
      have hrew := sum_congr rfl fun d hd => sum_congr rfl fun r₁' hr₁' => sum_congr rfl fun r₂' hr₂' =>
        hterm_eq d hd r₁' hr₁' r₂' hr₂'
      rw [hrew]; simp_rw [← mul_sum]; congr 1
      have hint_dr : ∀ d ∈ Dset, ∀ r₁' ∈ R'set, ∀ r₂' ∈ R'set, Integrable (fun u : ℝ =>
          𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u * crossCuspExp (u * Real.log 2) *
          if r₁'.Coprime r₂' then
            ((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) *
            crossCuspExp (u * Real.log ((d : ℝ) / (D₁ : ℝ))) *
            crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) *
            crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ))) *
            ∑ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
              ∑ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                  β k₁ * starRingEnd ℂ (β k₂) * ∑ h ∈ Icc 1 ⌊2 * B⌋₊,
                    (dyadPartInv k_h (h : ℝ) * crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                    s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))
                else 0
          else 0) := fun d hd r₁' hr₁' r₂' hr₂' => by
        by_cases hcop : r₁'.Coprime r₂'
        · have hlog_L : Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g) =
              Real.log ((d : ℝ) / (D₁ : ℝ)) + Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ)) + Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ)) := by
            have hd1 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (hD₁.trans (hDset_prop d hd).1)
            have hgr1 : (0 : ℝ) < ((g * r₁' : ℕ) : ℝ) := by exact_mod_cast (hR₁.trans (mem_Icc.mp (mem_filter.mp (mem_filter.mp hr₁').2).1).1)
            have hgr2 : (0 : ℝ) < ((g * r₂' : ℕ) : ℝ) := by exact_mod_cast (hR₁.trans (mem_Icc.mp (mem_filter.mp (mem_filter.mp hr₂').2).1).1)
            have hrat : (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g) =
                ((d : ℝ) / (D₁ : ℝ)) * (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ)) * (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ)) := by
              dsimp only [L_g]; push_cast; field_simp [hD₁_pos.ne', hR₁_pos.ne', hg_pos.ne']
            rw [hrat, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
          have hint_sum : Integrable (fun u : ℝ =>
              ∑ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                ∑ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                  if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                    ∑ h ∈ Icc 1 ⌊2 * B⌋₊,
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
                  hint_term d hd r₁' hr₁' r₂' hr₂' k₁ (mem_filter.mp hk₁).1 k₂ (mem_filter.mp hk₂).1 h hh
              · simp_rw [ite_eq_right hc]; exact integrable_zero _ _ _
          refine hint_sum.congr (Eventually.of_forall fun u => ?_)
          have hexp : crossCuspExp (u * Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g)) =
              crossCuspExp (u * Real.log ((d : ℝ) / (D₁ : ℝ))) *
              crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) *
              crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ))) := by
            unfold crossCuspExp; rw [hlog_L, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
          symm; dsimp only
          rw [ite_eq_left hcop, hexp, ← mul_assoc, mul_sum]
          refine sum_congr rfl fun k₁ _ => ?_
          rw [mul_sum]; refine sum_congr rfl fun k₂ _ => ?_
          by_cases hc : k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
          · rw [ite_eq_left hc, ite_eq_left hc, ← mul_assoc, mul_sum]
            refine sum_congr rfl fun h _ => by ring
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
            ∑ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
              ∑ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                  β k₁ * starRingEnd ℂ (β k₂) * ∑ h ∈ Icc 1 ⌊2 * B⌋₊,
                    (dyadPartInv k_h (h : ℝ) * crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                    s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))
                else 0
          else 0 := by ext u; dsimp only [Integrand]; simp_rw [mul_sum]
      rw [heq_I, integral_finset_sum_E _ fun d hd => integrable_finset_sum_E _ fun r₁' hr₁' =>
        integrable_finset_sum_E _ fun r₂' hr₂' => hint_dr d hd r₁' hr₁' r₂' hr₂']
      refine sum_congr rfl fun d hd => ?_
      rw [integral_finset_sum_E _ fun r₁' hr₁' => integrable_finset_sum_E _ fun r₂' hr₂' => hint_dr d hd r₁' hr₁' r₂' hr₂']
      refine sum_congr rfl fun r₁' hr₁' => ?_
      rw [integral_finset_sum_E _ fun r₂' hr₂' => hint_dr d hd r₁' hr₁' r₂' hr₂']
    have hIntegrand_int : Integrable Integrand := by
      have heq : Integrand = fun u => ∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
          𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u * crossCuspExp (u * Real.log 2) *
          if r₁'.Coprime r₂' then
            ((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) *
            crossCuspExp (u * Real.log ((d : ℝ) / (D₁ : ℝ))) *
            crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) *
            crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ))) *
            ∑ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
              ∑ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                  β k₁ * starRingEnd ℂ (β k₂) * ∑ h ∈ Icc 1 ⌊2 * B⌋₊,
                    (dyadPartInv k_h (h : ℝ) * crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                    s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))
                else 0
          else 0 := by ext u; dsimp only [Integrand]; simp_rw [mul_sum]
      rw [heq]
      refine integrable_finset_sum_E _ fun d hd => integrable_finset_sum_E _ fun r₁' hr₁' =>
        integrable_finset_sum_E _ fun r₂' hr₂' => ?_
      by_cases hcop : r₁'.Coprime r₂'
      · have hlog_L : Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g) =
            Real.log ((d : ℝ) / (D₁ : ℝ)) + Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ)) + Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ)) := by
          have hd1 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (hD₁.trans (hDset_prop d hd).1)
          have hgr1 : (0 : ℝ) < ((g * r₁' : ℕ) : ℝ) := by exact_mod_cast (hR₁.trans (mem_Icc.mp (mem_filter.mp (mem_filter.mp hr₁').2).1).1)
          have hgr2 : (0 : ℝ) < ((g * r₂' : ℕ) : ℝ) := by exact_mod_cast (hR₁.trans (mem_Icc.mp (mem_filter.mp (mem_filter.mp hr₂').2).1).1)
          have hrat : (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g) =
              ((d : ℝ) / (D₁ : ℝ)) * (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ)) * (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ)) := by
            dsimp only [L_g]; push_cast; field_simp [hD₁_pos.ne', hR₁_pos.ne', hg_pos.ne']
          rw [hrat, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
        have hint_rhs : Integrable (fun u : ℝ =>
            ∑ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
              ∑ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                  ∑ h ∈ Icc 1 ⌊2 * B⌋₊,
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
                hint_term d hd r₁' hr₁' r₂' hr₂' k₁ (mem_filter.mp hk₁).1 k₂ (mem_filter.mp hk₂).1 h hh
            · simp_rw [ite_eq_right hc]; exact integrable_zero _ _ _
        refine hint_rhs.congr (Filter.Eventually.of_forall fun u => ?_)
        symm; dsimp only
        have hexp : crossCuspExp (u * Real.log (((d * g * r₁' * r₂' : ℕ) : ℝ) / L_g)) =
            crossCuspExp (u * Real.log ((d : ℝ) / (D₁ : ℝ))) *
            crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) *
            crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ))) := by
          unfold crossCuspExp; rw [hlog_L, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        rw [ite_eq_left hcop, hexp, mul_sum, mul_sum]
        refine sum_congr rfl fun k₁ _ => ?_
        rw [mul_sum, mul_sum]; refine sum_congr rfl fun k₂ _ => ?_
        by_cases hc : k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
        · rw [ite_eq_left hc, ite_eq_left hc, mul_sum, mul_sum, mul_sum]
          refine sum_congr rfl fun h _ => by ring
        · rw [ite_eq_right hc, ite_eq_right hc, mul_zero, mul_zero]
      · simp_rw [ite_eq_right hcop, mul_zero]; exact integrable_zero _ _ _
    -- Pointwise bound on `‖Integrand u‖` via `(s_f, d₀
    have hpt_u : ∀ u : ℝ,
        ‖Integrand u‖ ≤
          (C_m6 * (1 + u ^ 2)⁻¹) *
            (2 * 4096 * Cdiv * Real.sqrt C_in2 * (2000000 * C_di) * (4 * Real.log (X : ℝ)) * (4 * Real.log (X : ℝ)) *
              Real.log (X : ℝ) * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / (g : ℝ) ^ 2) * (X : ℝ) ^ (-(3 * ε / 200))) := by
      intro u
      let θ_d (d : ℕ) : ℂ := crossCuspExp (u * Real.log ((d : ℝ) / (D₁ : ℝ)))
      let γ_u (d₀ : ℕ) (p : ℕ × ℕ) : ℂ :=
        ((γr (g * p.1) * γr (g * (d₀ * p.2)) : ℝ) : ℂ) *
        crossCuspExp (u * Real.log (((g * p.1 : ℕ) : ℝ) / (R₁ : ℝ))) *
        crossCuspExp (u * Real.log (((g * (d₀ * p.2) : ℕ) : ℝ) / (R₁ : ℝ)))
      let W_h (x : ℝ) : ℂ := if 0 < x then dyadPartInv k_h x * crossCuspExp (-u * Real.log (x / B)) else 0
      set Kw : ℝ := 2000000 * C_di * (1 + |u|) ^ 4
      obtain ⟨hWh_sm, hWh_supp, hWh_bd⟩ := smooth_mul_logExp_deriv_bound_C4 hB1 hCdi_pos.le
        (dyadPartInv_contDiff k_h) (fun x hx => dyadPartInv_eq_zero_of_not_mem hx) (fun m hm x => hDi k_h m hm x) (-u)
      have hWh_bd' : ∀ m ≤ 4, ∀ x, ‖iteratedDeriv m W_h x‖ ≤ Kw * B ^ (-(m : ℤ)) := fun m hm x => by
        simpa only [W_h, Kw, abs_neg] using hWh_bd m hm x
      set D0max : ℕ := min (K₁ / (D₁ * g)) ⌊2 * (R₁ : ℝ) / (g : ℝ)⌋₊
      have hdecomp_u :
          (∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
            if r₁'.Coprime r₂' then
              ((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * θ_d d *
              crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) *
              crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ))) *
              ∑ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                ∑ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                  if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                    β k₁ * starRingEnd ℂ (β k₂) * ∑ h ∈ Icc 1 ⌊2 * B⌋₊,
                      (dyadPartInv k_h (h : ℝ) * crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                      s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))
                  else 0
            else 0) =
          ∑ s_f ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ d₀ ∈ Icc 1 D0max, ∑ v_f ∈ range (Nat.log 2 K₁ + 1),
            ∑ t ∈ (Dset ×ˢ (Icc K₁ K₂ ×ˢ Icc K₁ K₂)).filter (fun t =>
              let d := t.1; let k₁ := t.2.1; let k₂ := t.2.2
              k₁.Coprime (d * g) ∧ k₂.Coprime (d * g) ∧
              k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ ∧
              (if s_f = 1 then k₂ < k₁ else k₁ < k₂) ∧
              let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
              d₀ ∣ f_nat ∧ (f_nat / d₀).factorization 2 = v_f),
              let d := t.1; let k₁ := t.2.1; let k₂ := t.2.2
              let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
              let f_odd : ℕ := ordCompl[2] (f_nat / d₀)
              let P_d0 : Finset (ℕ × ℕ) :=
                (R'set.filter (fun r₁' => r₁'.Coprime d₀) ×ˢ
                  (R'set.filter (fun r₂' => d₀ ∣ r₂')).image (fun r₂' => r₂' / d₀)).filter (fun p => p.1.Coprime p.2)
              (θ_d d * β k₁ * starRingEnd ℂ (β k₂)) *
                (∑ p ∈ P_d0,
                  if p.2.Coprime f_odd then
                    γ_u d₀ p * ∑ h ∈ Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                      s1InvPhaseBfi (k₁ * p.2) (p.1 * k₂) ((s_f * s_h * a) * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))
                  else 0) := by
        -- Step A: Move `(r₁', r₂')` inside `t = (d, (k₁, k
        set T_all := (Dset ×ˢ (Icc K₁ K₂ ×ˢ Icc K₁ K₂)).filter (fun t =>
          t.2.1.Coprime (t.1 * g) ∧ t.2.2.Coprime (t.1 * g) ∧
          t.2.1 ≠ t.2.2 ∧ t.2.1.Coprime t.2.2 ∧ t.2.1 % (t.1 * g) = t.2.2 % (t.1 * g) ∧ Odd t.2.1 ∧ Odd t.2.2)
        have hLHS_t :
            (∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
              if r₁'.Coprime r₂' then
                ((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * θ_d d *
                crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) *
                crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ))) *
                ∑ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                  ∑ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                    if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                      β k₁ * starRingEnd ℂ (β k₂) * ∑ h ∈ Icc 1 ⌊2 * B⌋₊,
                        (dyadPartInv k_h (h : ℝ) * crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                        s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))
                    else 0
              else 0) =
            ∑ t ∈ T_all, (θ_d t.1 * β t.2.1 * starRingEnd ℂ (β t.2.2)) *
              ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
                if r₁'.Coprime r₂' then
                  (((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) *
                    crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) *
                    crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ)))) *
                  ∑ h ∈ Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                    s1InvPhaseBfi (t.2.1 * r₂') (r₁' * t.2.2)
                      (a * (((t.2.1 : ℤ) - (t.2.2 : ℤ)) / ((t.1 * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))
                else 0 := by
          unfold T_all
          conv_rhs => rw [sum_filter, sum_product]
          refine sum_congr rfl fun d _ => ?_
          conv_rhs => rw [sum_product]
          have h1 : ∀ r₁' ∈ R'set, ∀ r₂' ∈ R'set,
              (if r₁'.Coprime r₂' then
                ((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * θ_d d *
                crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) *
                crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ))) *
                ∑ k₁ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                  ∑ k₂ ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                    if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                      β k₁ * starRingEnd ℂ (β k₂) * ∑ h ∈ Icc 1 ⌊2 * B⌋₊,
                        (dyadPartInv k_h (h : ℝ) * crossCuspExp (-u * Real.log ((h : ℝ) / B))) *
                        s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))
                    else 0
              else 0) =
              ∑ k₁ ∈ Icc K₁ K₂, ∑ k₂ ∈ Icc K₁ K₂,
                if k₁.Coprime (d * g) ∧ k₂.Coprime (d * g) ∧ k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧
                    k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
                  (θ_d d * β k₁ * starRingEnd ℂ (β k₂)) *
                    (if r₁'.Coprime r₂' then
                      (((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) *
                        crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) *
                        crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ)))) *
                      ∑ h ∈ Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                        s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))
                    else 0)
                else 0 := fun r₁' _ r₂' _ => by
            simp_rw [sum_filter]
            by_cases hr_cop : r₁'.Coprime r₂'
            · rw [ite_eq_left hr_cop, mul_sum]
              refine sum_congr rfl fun k₁ _ => ?_
              by_cases hk1_all : k₁.Coprime (d * (g * r₁'))
              · rw [ite_eq_left hk1_all, mul_sum]
                refine sum_congr rfl fun k₂ _ => ?_
                rw [ite_eq_left hr_cop]
                by_cases hc : k₁.Coprime (d * g) ∧ k₂.Coprime (d * g) ∧ k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧
                    k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
                · rw [ite_eq_left hc]
                  by_cases hk2r : k₂.Coprime r₂'
                  · have hk2_all : k₂.Coprime (d * (g * r₂')) := by rw [← mul_assoc]; exact hc.2.1.mul_right hk2r
                    rw [ite_eq_left hk2_all, ite_eq_left hc.2.2]
                    have hW_eq : ∀ h ∈ Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) = dyadPartInv k_h (h : ℝ) * crossCuspExp (-u * Real.log ((h : ℝ) / B)) :=
                      fun h hh => by dsimp only [W_h]; rw [ite_eq_left (by exact_mod_cast (mem_Icc.mp hh).1)]
                    rw [sum_congr rfl fun h hh => by rw [← hW_eq h hh]]; ring
                  · have hk2_not : ¬ k₂.Coprime (d * (g * r₂')) := fun h =>
                      hk2r (h.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left r₂' g) d))
                    rw [ite_eq_right hk2_not, mul_zero]
                    suffices hz : (∑ h ∈ Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                        s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))) = 0 by
                      rw [hz, mul_zero, mul_zero]
                    refine sum_eq_zero fun h _ => ?_
                    have hnc : ¬ (r₁' * k₂).Coprime (k₁ * r₂') := fun hcop_ph => hk2r
                      (hcop_ph.coprime_dvd_left (dvd_mul_left k₂ r₁') |>.coprime_dvd_right (dvd_mul_left r₂' k₁))
                    rw [s1InvPhaseBfi_eq_zero_of_not_coprime _ hnc, mul_zero]
                · rw [ite_eq_right hc]
                  split_ifs with h2 h3
                  · exact absurd ⟨hk1_all.coprime_dvd_right (by rw [← mul_assoc]; exact dvd_mul_right (d * g) r₁'),
                      h2.coprime_dvd_right (by rw [← mul_assoc]; exact dvd_mul_right (d * g) r₂'), h3⟩ hc
                  all_goals simp
              · rw [ite_eq_right hk1_all, mul_zero]
                symm; refine sum_eq_zero fun k₂ _ => ?_
                rw [ite_eq_left hr_cop]
                by_cases hc : k₁.Coprime (d * g) ∧ k₂.Coprime (d * g) ∧ k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧
                    k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
                · rw [ite_eq_left hc]
                  have hk1r : ¬ k₁.Coprime r₁' := fun h => hk1_all (by rw [← mul_assoc]; exact hc.1.mul_right h)
                  suffices hz : (∑ h ∈ Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                      s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * (((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))) = 0 by
                    rw [hz, mul_zero, mul_zero]
                  refine sum_eq_zero fun h _ => ?_
                  have hnc : ¬ (r₁' * k₂).Coprime (k₁ * r₂') := fun hcop_ph => hk1r
                    (hcop_ph.coprime_dvd_left (dvd_mul_right r₁' k₂) |>.coprime_dvd_right (dvd_mul_right k₁ r₂')).symm
                  rw [s1InvPhaseBfi_eq_zero_of_not_coprime _ hnc, mul_zero]
                · rw [ite_eq_right hc]
            · rw [ite_eq_right hr_cop]
              symm; refine sum_eq_zero fun k₁ _ => sum_eq_zero fun k₂ _ => by simp [hr_cop]
          rw [sum_congr rfl fun r₁' hr₁' => sum_congr rfl fun r₂' hr₂' => h1 r₁' hr₁' r₂' hr₂']
          rw [sum_comm]
          simp_rw [sum_comm (s := R'set) (t := Icc K₁ K₂)]
          refine sum_congr rfl fun k₁ _ => ?_
          rw [sum_comm]
          simp_rw [sum_comm (s := R'set) (t := Icc K₁ K₂)]
          refine sum_congr rfl fun k₂ _ => ?_
          by_cases hc : k₁.Coprime (d * g) ∧ k₂.Coprime (d * g) ∧ k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧
              k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
          · simp_rw [ite_eq_left hc, ← mul_sum]
            congr 1; exact Finset.sum_comm
          · simp_rw [ite_eq_right hc, sum_const_zero]
        rw [hLHS_t]
        -- Step B: For each `t ∈ T_all`, fiber `(r₁', r₂')`
        have hper_t : ∀ t ∈ T_all,
            (θ_d t.1 * β t.2.1 * starRingEnd ℂ (β t.2.2)) *
              (∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
                if r₁'.Coprime r₂' then
                  (((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) *
                    crossCuspExp (u * Real.log (((g * r₁' : ℕ) : ℝ) / (R₁ : ℝ))) *
                    crossCuspExp (u * Real.log (((g * r₂' : ℕ) : ℝ) / (R₁ : ℝ)))) *
                  ∑ h ∈ Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                    s1InvPhaseBfi (t.2.1 * r₂') (r₁' * t.2.2)
                      (a * (((t.2.1 : ℤ) - (t.2.2 : ℤ)) / ((t.1 * g : ℕ) : ℤ)) * (s_h * (h : ℤ)))
                else 0) =
            ∑ s_f ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ d₀ ∈ Icc 1 D0max, ∑ v_f ∈ range (Nat.log 2 K₁ + 1),
              if (if s_f = 1 then t.2.2 < t.2.1 else t.2.1 < t.2.2) ∧
                  let f_nat : ℕ := (if s_f = 1 then t.2.1 - t.2.2 else t.2.2 - t.2.1) / (t.1 * g)
                  d₀ ∣ f_nat ∧ (f_nat / d₀).factorization 2 = v_f then
                let f_nat : ℕ := (if s_f = 1 then t.2.1 - t.2.2 else t.2.2 - t.2.1) / (t.1 * g)
                let f_odd : ℕ := ordCompl[2] (f_nat / d₀)
                let P_d0 : Finset (ℕ × ℕ) :=
                  (R'set.filter (fun r₁' => r₁'.Coprime d₀) ×ˢ
                    (R'set.filter (fun r₂' => d₀ ∣ r₂')).image (fun r₂' => r₂' / d₀)).filter (fun p => p.1.Coprime p.2)
                (θ_d t.1 * β t.2.1 * starRingEnd ℂ (β t.2.2)) *
                  (∑ p ∈ P_d0,
                    if p.2.Coprime f_odd then
                      γ_u d₀ p * ∑ h ∈ Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                        s1InvPhaseBfi (t.2.1 * p.2) (p.1 * t.2.2) ((s_f * s_h * a) * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))
                    else 0)
              else 0 := by
          intro t ht
          obtain ⟨hmem, _, hk2c, hne, hcop12, hmod, _, _⟩ := mem_filter.mp ht
          obtain ⟨hdM, hKm⟩ := mem_product.mp hmem
          obtain ⟨hk1M, hk2M⟩ := mem_product.mp hKm
          have hdI := hDset_prop _ hdM
          have hk1I := mem_Icc.mp hk1M; have hk2I := mem_Icc.mp hk2M
          set s₀ : ℤ := if t.2.2 < t.2.1 then 1 else -1
          set diff : ℕ := if t.2.2 < t.2.1 then t.2.1 - t.2.2 else t.2.2 - t.2.1
          set f_nat : ℕ := diff / (t.1 * g)
          have hdiff_pos : 1 ≤ diff := by dsimp only [diff]; split_ifs <;> omega
          have hdiff_le : diff ≤ K₁ := by dsimp only [diff]; split_ifs <;> omega
          have hdvd_diff : t.1 * g ∣ diff := by
            dsimp only [diff]; split_ifs with hlt
            · exact (Nat.modEq_iff_dvd' hlt.le).mp hmod.symm
            · exact (Nat.modEq_iff_dvd' (by omega)).mp hmod
          have hmul_f : t.1 * g * f_nat = diff := Nat.mul_div_cancel' hdvd_diff
          have hf_pos : 1 ≤ f_nat := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul_f; omega
          have hf_le : f_nat ≤ K₁ / (D₁ * g) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by
            calc f_nat * (D₁ * g) = D₁ * g * f_nat := mul_comm _ _
              _ ≤ t.1 * g * f_nat := Nat.mul_le_mul_right f_nat (Nat.mul_le_mul_right g hdI.1)
              _ = diff := hmul_f
              _ ≤ K₁ := hdiff_le)
          have hf'_eq : ((t.2.1 : ℤ) - (t.2.2 : ℤ)) / ((t.1 * g : ℕ) : ℤ) = s₀ * (f_nat : ℤ) := by
            have hdg_ne : ((t.1 * g : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.mul_pos (hD₁.trans hdI.1) hg1).ne'
            by_cases hlt : t.2.2 < t.2.1
            · have hs0 : s₀ = 1 := if_pos hlt
              have hsub : (t.2.1 : ℤ) - (t.2.2 : ℤ) = (diff : ℤ) := by dsimp only [diff]; rw [if_pos hlt, Nat.cast_sub hlt.le]
              rw [hs0, hsub, ← hmul_f, Nat.cast_mul, Int.mul_ediv_cancel_left _ hdg_ne, one_mul]
            · have hs0 : s₀ = -1 := if_neg hlt
              have hlt' : t.2.1 < t.2.2 := by omega
              have hsub : (t.2.1 : ℤ) - (t.2.2 : ℤ) = -((t.1 * g : ℕ) : ℤ) * (f_nat : ℤ) := by
                have : (t.2.2 : ℤ) - (t.2.1 : ℤ) = ((t.1 * g * f_nat : ℕ) : ℤ) := by
                  rw [hmul_f]; dsimp only [diff]; rw [if_neg hlt, Nat.cast_sub hlt'.le]
                rw [Nat.cast_mul] at this; linarith only [this]
              rw [hs0, hsub, neg_mul, Int.neg_ediv_of_dvd (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hdg_ne]; ring
          -- Collapse the `s_f` sum to `s₀`, then fiber `r₂' 
          have hs_coll : ∀ F : ℤ → ℂ,
              (∑ s_f ∈ ({(1 : ℤ), -1} : Finset ℤ), if (if s_f = 1 then t.2.2 < t.2.1 else t.2.1 < t.2.2) then F s_f else 0) = F s₀ := by
            intro F; simp only [Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)]; dsimp only [s₀]
            by_cases hlt : t.2.2 < t.2.1
            · simp only [hlt, ↓reduceIte, show (-1 : ℤ) ≠ 1 by decide, show ¬(t.2.1 < t.2.2) by omega, add_zero]
            · simp only [hlt, ↓reduceIte, show (-1 : ℤ) ≠ 1 by decide, show t.2.1 < t.2.2 by omega, zero_add]
          have hRHS_s0 :
              (∑ s_f ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ d₀ ∈ Icc 1 D0max, ∑ v_f ∈ range (Nat.log 2 K₁ + 1),
                if (if s_f = 1 then t.2.2 < t.2.1 else t.2.1 < t.2.2) ∧
                    let f_nat' : ℕ := (if s_f = 1 then t.2.1 - t.2.2 else t.2.2 - t.2.1) / (t.1 * g)
                    d₀ ∣ f_nat' ∧ (f_nat' / d₀).factorization 2 = v_f then
                  let f_nat' : ℕ := (if s_f = 1 then t.2.1 - t.2.2 else t.2.2 - t.2.1) / (t.1 * g)
                  let f_odd : ℕ := ordCompl[2] (f_nat' / d₀)
                  let P_d0 : Finset (ℕ × ℕ) :=
                    (R'set.filter (fun r₁' => r₁'.Coprime d₀) ×ˢ
                      (R'set.filter (fun r₂' => d₀ ∣ r₂')).image (fun r₂' => r₂' / d₀)).filter (fun p => p.1.Coprime p.2)
                  (θ_d t.1 * β t.2.1 * starRingEnd ℂ (β t.2.2)) *
                    (∑ p ∈ P_d0,
                      if p.2.Coprime f_odd then
                        γ_u d₀ p * ∑ h ∈ Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                          s1InvPhaseBfi (t.2.1 * p.2) (p.1 * t.2.2) ((s_f * s_h * a) * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))
                      else 0)
                else 0) =
              ∑ d₀ ∈ Icc 1 D0max,
                if d₀ ∣ f_nat then
                  let v_f : ℕ := (f_nat / d₀).factorization 2
                  let f_odd : ℕ := ordCompl[2] (f_nat / d₀)
                  let P_d0 : Finset (ℕ × ℕ) :=
                    (R'set.filter (fun r₁' => r₁'.Coprime d₀) ×ˢ
                      (R'set.filter (fun r₂' => d₀ ∣ r₂')).image (fun r₂' => r₂' / d₀)).filter (fun p => p.1.Coprime p.2)
                  (θ_d t.1 * β t.2.1 * starRingEnd ℂ (β t.2.2)) *
                    (∑ p ∈ P_d0,
                      if p.2.Coprime f_odd then
                        γ_u d₀ p * ∑ h ∈ Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                          s1InvPhaseBfi (t.2.1 * p.2) (p.1 * t.2.2) ((s₀ * s_h * a) * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))
                      else 0)
                else 0 := by
            trans (∑ s_f ∈ ({(1 : ℤ), -1} : Finset ℤ), if (if s_f = 1 then t.2.2 < t.2.1 else t.2.1 < t.2.2) then
                  ∑ d₀ ∈ Icc 1 D0max, ∑ v_f ∈ range (Nat.log 2 K₁ + 1),
                    if let f_nat' : ℕ := (if s_f = 1 then t.2.1 - t.2.2 else t.2.2 - t.2.1) / (t.1 * g)
                       d₀ ∣ f_nat' ∧ (f_nat' / d₀).factorization 2 = v_f then
                      let f_nat' : ℕ := (if s_f = 1 then t.2.1 - t.2.2 else t.2.2 - t.2.1) / (t.1 * g)
                      let f_odd : ℕ := ordCompl[2] (f_nat' / d₀)
                      let P_d0 : Finset (ℕ × ℕ) :=
                        (R'set.filter (fun r₁' => r₁'.Coprime d₀) ×ˢ
                          (R'set.filter (fun r₂' => d₀ ∣ r₂')).image (fun r₂' => r₂' / d₀)).filter (fun p => p.1.Coprime p.2)
                      (θ_d t.1 * β t.2.1 * starRingEnd ℂ (β t.2.2)) *
                        (∑ p ∈ P_d0,
                          if p.2.Coprime f_odd then
                            γ_u d₀ p * ∑ h ∈ Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                              s1InvPhaseBfi (t.2.1 * p.2) (p.1 * t.2.2) ((s_f * s_h * a) * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))
                          else 0)
                    else 0
                else 0)
            · refine sum_congr rfl fun s_f _ => ?_
              by_cases hcond : if s_f = 1 then t.2.2 < t.2.1 else t.2.1 < t.2.2
              · rw [ite_eq_left hcond]; refine sum_congr rfl fun d₀ _ => sum_congr rfl fun v_f _ => by simp [hcond]
              · rw [ite_eq_right hcond]; exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by simp [hcond]
            rw [hs_coll]
            have hdiff_s0 : (if s₀ = 1 then t.2.1 - t.2.2 else t.2.2 - t.2.1) = diff := by
              dsimp only [s₀, diff]; by_cases hlt : t.2.2 < t.2.1 <;> simp [hlt]
            have hf_fold : (if s₀ = 1 then t.2.1 - t.2.2 else t.2.2 - t.2.1) / (t.1 * g) = f_nat := by
              rw [hdiff_s0]
            simp_rw [hf_fold]
            refine sum_congr rfl fun d₀ hd₀ => ?_
            by_cases hdvd : d₀ ∣ f_nat
            · rw [ite_eq_left hdvd]
              have hd01 : 1 ≤ d₀ := (mem_Icc.mp hd₀).1
              have hf''_pos : 1 ≤ f_nat / d₀ := Nat.div_pos (Nat.le_of_dvd hf_pos hdvd) hd01
              have hv_in : (f_nat / d₀).factorization 2 ∈ range (Nat.log 2 K₁ + 1) := by
                have hf''_le : f_nat / d₀ ≤ K₁ := (Nat.div_le_self _ _).trans (hf_le.trans (Nat.div_le_self _ _))
                have h2pow : 2 ^ (f_nat / d₀).factorization 2 ≤ K₁ := (Nat.le_of_dvd hf''_pos (Nat.ordProj_dvd _ 2)).trans hf''_le
                exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) h2pow))
              rw [Finset.sum_eq_single ((f_nat / d₀).factorization 2)]
              · simp only [hdvd, and_self, ↓reduceIte]
              · intro v_f _ hvne; simp only [hdvd, Ne.symm hvne, and_false, ↓reduceIte]
              · intro hnot; exact absurd hv_in hnot
            · rw [ite_eq_right hdvd]; exact sum_eq_zero fun _ _ => by simp only [hdvd, false_and, ↓reduceIte]
          rw [hRHS_s0]
          -- Now fiber `r₂' ∈ R'set` on the LHS by `d₀ = Nat.
          have hmaps_r2 : ∀ r₂' ∈ R'set, Nat.gcd f_nat r₂' ∈ Icc 1 D0max := fun r₂' hr₂' => by
            have hr2I := hR'set_prop r₂' hr₂'
            have hr2_pos : 1 ≤ r₂' := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hr2I; exact Nat.not_odd_zero hr2I.1
            refine mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left r₂' hf_pos, le_min
              ((Nat.le_of_dvd hf_pos (Nat.gcd_dvd_left _ _)).trans hf_le)
              (Nat.le_floor ((by exact_mod_cast Nat.le_of_dvd hr2_pos (Nat.gcd_dvd_right _ _) : _ ≤ (r₂' : ℝ)).trans hr2I.2.2))⟩
          rw [sum_comm, ← sum_fiberwise_of_maps_to (t := Icc 1 D0max) (g := fun r₂' => Nat.gcd f_nat r₂') hmaps_r2,
            mul_sum]
          refine sum_congr rfl fun d₀ hd₀ => ?_
          have hd01 : 1 ≤ d₀ := (mem_Icc.mp hd₀).1
          by_cases hdvd_f : d₀ ∣ f_nat
          · rw [ite_eq_left hdvd_f]; congr 1
            rw [sum_comm]
            set f_odd := ordCompl[2] (f_nat / d₀)
            have h2eq : 2 ^ (f_nat / d₀).factorization 2 * f_odd = f_nat / d₀ := Nat.ordProj_mul_ordCompl_eq_self (f_nat / d₀) 2
            have hk2_cop_d0 : t.2.2.Coprime d₀ := by
              rw [Nat.coprime_iff_gcd_eq_one]
              by_contra hne1
              obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
              have hpk2 : p ∣ t.2.2 := hpd.trans (Nat.gcd_dvd_left _ _)
              have hpf : p ∣ f_nat := (hpd.trans (Nat.gcd_dvd_right _ _)).trans hdvd_f
              have hpdiff : p ∣ diff := hmul_f ▸ dvd_mul_of_dvd_right hpf (t.1 * g)
              have hpk1 : p ∣ t.2.1 := by
                dsimp only [diff] at hpdiff; split_ifs at hpdiff with hlt
                · exact (Nat.dvd_sub_iff_left hlt.le hpk2).mp hpdiff
                · exact (Nat.dvd_sub_iff_right (by omega) hpk2).mp hpdiff
              have : p ∣ Nat.gcd t.2.1 t.2.2 := Nat.dvd_gcd hpk1 hpk2
              rw [hcop12.gcd_eq_one] at this; exact hp.not_dvd_one this
            -- Bijection between `(r₁', r₂') ∈ R'set × (R'set.f
            set P_d0 : Finset (ℕ × ℕ) :=
              (R'set.filter (fun r₁' => r₁'.Coprime d₀) ×ˢ
                (R'set.filter (fun r₂' => d₀ ∣ r₂')).image (fun r₂' => r₂' / d₀)).filter (fun p => p.1.Coprime p.2)
            conv_rhs => rw [sum_filter, sum_product]
            have hinj_div : Set.InjOn (fun r₂' : ℕ => r₂' / d₀) ↑(R'set.filter (fun r₂' => d₀ ∣ r₂')) := by
              intro a ha b hb heq
              have had : d₀ ∣ a := (mem_filter.mp ha).2
              have hbd : d₀ ∣ b := (mem_filter.mp hb).2
              dsimp only at heq
              rw [← Nat.mul_div_cancel' had, ← Nat.mul_div_cancel' hbd, heq]
            conv_rhs => arg 2; ext r₁'; rw [sum_image hinj_div]
            conv_rhs => rw [sum_filter]
            refine sum_congr rfl fun r₁' hr₁' => ?_
            by_cases hr1_d0 : r₁'.Coprime d₀
            · rw [ite_eq_left hr1_d0]
              conv_lhs => rw [sum_filter]
              conv_rhs => rw [sum_filter]
              refine sum_congr rfl fun r₂' hr₂' => ?_
              have hr2_odd : Odd r₂' := (hR'set_prop r₂' hr₂').1
              by_cases hgd : Nat.gcd f_nat r₂' = d₀
              · have hd0_r2 : d₀ ∣ r₂' := hgd ▸ Nat.gcd_dvd_right f_nat r₂'
                have hr2''_odd : Odd (r₂' / d₀) := hr2_odd.of_dvd_nat ⟨d₀, by rw [mul_comm, Nat.mul_div_cancel' hd0_r2]⟩
                have hcop_fodd : (r₂' / d₀).Coprime f_odd := by
                  have hcop_q : (f_nat / d₀).Coprime (r₂' / d₀) := hgd ▸ Nat.coprime_div_gcd_div_gcd (hgd.symm ▸ hd01)
                  exact (hcop_q.coprime_dvd_left ⟨2 ^ (f_nat / d₀).factorization 2, by rw [mul_comm]; exact h2eq.symm⟩).symm
                rw [ite_eq_left hgd, ite_eq_left hd0_r2, ite_eq_left hcop_fodd]
                have hcop_iff : r₁'.Coprime r₂' ↔ r₁'.Coprime (r₂' / d₀) := by
                  have hmul : d₀ * (r₂' / d₀) = r₂' := Nat.mul_div_cancel' hd0_r2
                  nth_rw 1 [← hmul]; rw [Nat.coprime_mul_iff_right]; exact ⟨fun h => h.2, fun h => ⟨hr1_d0, h⟩⟩
                by_cases hrc : r₁'.Coprime (r₂' / d₀)
                · rw [ite_eq_left (hcop_iff.mpr hrc), ite_eq_left hrc]
                  have hmul : d₀ * (r₂' / d₀) = r₂' := Nat.mul_div_cancel' hd0_r2
                  dsimp only [γ_u]; rw [hmul]; congr 1
                  refine sum_congr rfl fun h _ => ?_; congr 1
                  have hM'_pos : 1 ≤ t.2.1 * (r₂' / d₀) := Nat.mul_pos (hK₁.trans hk1I.1)
                    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hr2_odd; exact Nat.not_odd_zero hr2_odd) hd0_r2) hd01)
                  have hM_eq : t.2.1 * r₂' = d₀ * (t.2.1 * (r₂' / d₀)) := by
                    calc t.2.1 * r₂' = t.2.1 * (d₀ * (r₂' / d₀)) := by rw [hmul]
                      _ = d₀ * (t.2.1 * (r₂' / d₀)) := by ring
                  have hnum_eq : a * (((t.2.1 : ℤ) - (t.2.2 : ℤ)) / ((t.1 * g : ℕ) : ℤ)) * (s_h * (h : ℤ)) =
                      (d₀ : ℤ) * ((s₀ * s_h * a) * (((2 : ℕ) ^ (f_nat / d₀).factorization 2 * f_odd : ℕ) : ℤ) * (h : ℤ)) := by
                    rw [hf'_eq, h2eq]
                    have : (f_nat : ℤ) = (d₀ : ℤ) * ((f_nat / d₀ : ℕ) : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hdvd_f).symm
                    rw [this]; ring
                  rw [hM_eq, hnum_eq]
                  by_cases hcop' : (r₁' * t.2.2).Coprime (t.2.1 * (r₂' / d₀))
                  · exact s1InvPhaseBfi_cancel_gcd hd01 hM'_pos ((hr1_d0.mul_left hk2_cop_d0).mul_right hcop') _
                  · have hnot_full : ¬ (r₁' * t.2.2).Coprime (d₀ * (t.2.1 * (r₂' / d₀))) := fun hc => hcop' (hc.coprime_dvd_right (dvd_mul_left _ d₀))
                    rw [s1InvPhaseBfi_eq_zero_of_not_coprime _ hnot_full, s1InvPhaseBfi_eq_zero_of_not_coprime _ hcop']
                · rw [ite_eq_right (fun h => hrc (hcop_iff.mp h)), ite_eq_right hrc]
              · rw [ite_eq_right hgd]
                by_cases hd0_r2 : d₀ ∣ r₂'
                · rw [ite_eq_left hd0_r2]
                  have hnot_cop : ¬ (r₂' / d₀).Coprime f_odd := by
                    intro hcop_fodd
                    have hr2''_odd : Odd (r₂' / d₀) := hr2_odd.of_dvd_nat ⟨d₀, by rw [mul_comm, Nat.mul_div_cancel' hd0_r2]⟩
                    have hcop2 : (r₂' / d₀).Coprime (2 ^ (f_nat / d₀).factorization 2) :=
                      (Nat.coprime_two_right.mpr hr2''_odd).pow_right _
                    have hcop_q : (f_nat / d₀).Coprime (r₂' / d₀) := (h2eq ▸ (hcop2.mul_right hcop_fodd)).symm
                    have hgd' : Nat.gcd f_nat r₂' = d₀ := by
                      rw [← Nat.mul_div_cancel' hdvd_f, ← Nat.mul_div_cancel' hd0_r2, Nat.gcd_mul_left, hcop_q.gcd_eq_one, mul_one]
                    exact hgd hgd'
                  rw [ite_eq_right hnot_cop]; split_ifs <;> rfl
                · rw [ite_eq_right hd0_r2]
            · rw [ite_eq_right hr1_d0]
              refine sum_eq_zero fun r₂' hr₂' => ?_
              have hgd := (mem_filter.mp hr₂').2
              have hd0_r2 : d₀ ∣ r₂' := hgd ▸ Nat.gcd_dvd_right f_nat r₂'
              have hnc : ¬ r₁'.Coprime r₂' := fun hc => hr1_d0 (hc.coprime_dvd_right hd0_r2)
              rw [ite_eq_right hnc]
          · rw [ite_eq_right hdvd_f]
            suffices hz : (R'set.filter (fun r₂' => Nat.gcd f_nat r₂' = d₀)) = ∅ by simp [hz]
            ext r₂'; simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ hgd; exact hdvd_f (hgd ▸ Nat.gcd_dvd_left f_nat r₂')
        rw [sum_congr rfl hper_t, sum_comm]
        refine sum_congr rfl fun s_f _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun d₀ _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun v_f _ => ?_
        rw [← sum_filter]
        refine sum_congr ?_ fun t _ => rfl
        ext t; simp only [T_all, mem_filter, and_assoc]
      -- Bound each `(s_f, d₀, v_f)` term by fibering `f_
      have hR_2X : (R₁ : ℝ) ≤ 2 * (X : ℝ) := by
        have h1 : ((D₁ * R₁ : ℕ) : ℝ) ≤ ((D₂ * R₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hD hR
        have hDR : ((D₁ * R₁ : ℕ) : ℝ) ≤ 2 * (X : ℝ) := h1.trans (hDR_hi.trans (mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])).trans_eq (Real.rpow_one _)) (by norm_num)))
        push_cast at hDR
        exact (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hD₁ : (1 : ℝ) ≤ (D₁ : ℝ))).trans hDR
      have hK_X : (K₁ : ℝ) ≤ (X : ℝ) := by
        have h1 : K₁ ≤ M₂ * K₂ := hK.trans (Nat.le_mul_of_pos_left K₂ (by omega : 0 < M₂))
        exact_mod_cast h1.trans hMK_hi
      have hslice_bd : ∀ s_f ∈ ({(1 : ℤ), -1} : Finset ℤ), ∀ d₀ ∈ Icc 1 D0max, ∀ v_f ∈ range (Nat.log 2 K₁ + 1),
          ‖∑ t ∈ (Dset ×ˢ (Icc K₁ K₂ ×ˢ Icc K₁ K₂)).filter (fun t =>
              let d := t.1; let k₁ := t.2.1; let k₂ := t.2.2
              k₁.Coprime (d * g) ∧ k₂.Coprime (d * g) ∧
              k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ ∧
              (if s_f = 1 then k₂ < k₁ else k₁ < k₂) ∧
              let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
              d₀ ∣ f_nat ∧ (f_nat / d₀).factorization 2 = v_f),
            let d := t.1; let k₁ := t.2.1; let k₂ := t.2.2
            let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
            let f_odd : ℕ := ordCompl[2] (f_nat / d₀)
            let P_d0 : Finset (ℕ × ℕ) :=
              (R'set.filter (fun r₁' => r₁'.Coprime d₀) ×ˢ
                (R'set.filter (fun r₂' => d₀ ∣ r₂')).image (fun r₂' => r₂' / d₀)).filter (fun p => p.1.Coprime p.2)
            (θ_d d * β k₁ * starRingEnd ℂ (β k₂)) *
              (∑ p ∈ P_d0,
                if p.2.Coprime f_odd then
                  γ_u d₀ p * ∑ h ∈ Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                    s1InvPhaseBfi (k₁ * p.2) (p.1 * k₂) ((s_f * s_h * a) * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))
                else 0)‖ ≤
          4096 * Cdiv * Real.sqrt C_in2 * Kw * Real.log (X : ℝ) *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(3 * ε / 200)) := by
        intro s_f hs_f d₀ hd₀ v_f _
        have hd01 : 1 ≤ d₀ := (mem_Icc.mp hd₀).1
        have hd0_pos : (0 : ℝ) < (d₀ : ℝ) := by positivity
        have hd0F : d₀ ≤ K₁ / (D₁ * g) := (mem_Icc.mp hd₀).2.trans (min_le_left _ _)
        have hd0R : (d₀ : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) :=
          (by exact_mod_cast (mem_Icc.mp hd₀).2.trans (min_le_right _ _) : (d₀ : ℝ) ≤ (⌊2 * (R₁ : ℝ) / (g : ℝ)⌋₊ : ℝ)).trans
            (Nat.floor_le (by positivity))
        have haeff_abs : (s_f * s_h * a).natAbs = a.natAbs := by
          have hsf1 : s_f.natAbs = 1 := by rcases (by simpa using hs_f : s_f = 1 ∨ s_f = -1) with rfl | rfl <;> decide
          have hsh1 : s_h.natAbs = 1 := by
            have : (s_h.natAbs : ℤ) = 1 := by rw [Int.natCast_natAbs, hsh]
            exact_mod_cast this
          rw [Int.natAbs_mul, Int.natAbs_mul, hsf1, hsh1, one_mul, one_mul]
        set F_max : ℕ := K₁ / (D₁ * g * d₀ * 2 ^ v_f)
        set T_sv : Finset (ℕ × (ℕ × ℕ)) :=
          (Dset ×ˢ (Icc K₁ K₂ ×ˢ Icc K₁ K₂)).filter (fun t =>
            let d := t.1; let k₁ := t.2.1; let k₂ := t.2.2
            k₁.Coprime (d * g) ∧ k₂.Coprime (d * g) ∧
            k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ ∧
            (if s_f = 1 then k₂ < k₁ else k₁ < k₂) ∧
            let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
            d₀ ∣ f_nat ∧ (f_nat / d₀).factorization 2 = v_f)
        let fOddOf (t : ℕ × (ℕ × ℕ)) : ℕ :=
          ordCompl[2] (((if s_f = 1 then t.2.1 - t.2.2 else t.2.2 - t.2.1) / (t.1 * g)) / d₀)
        have hmaps_f : ∀ t ∈ T_sv, fOddOf t ∈ (Icc 1 F_max).filter Odd := fun t ht => by
          obtain ⟨hmem, _, _, _, _, hmod, _, _, hlt, hd0_f, hval2⟩ := mem_filter.mp ht
          obtain ⟨hdM, hKm⟩ := mem_product.mp hmem
          obtain ⟨hk1M, hk2M⟩ := mem_product.mp hKm
          have hdI := hDset_prop _ hdM
          have hk1I := mem_Icc.mp hk1M; have hk2I := mem_Icc.mp hk2M
          set diff : ℕ := if s_f = 1 then t.2.1 - t.2.2 else t.2.2 - t.2.1
          set f_nat : ℕ := diff / (t.1 * g)
          have hdiff_pos : 1 ≤ diff := by dsimp only [diff]; split_ifs at hlt ⊢ <;> omega
          have hdiff_le : diff ≤ K₁ := by dsimp only [diff]; split_ifs at hlt ⊢ <;> omega
          have hdvd_diff : t.1 * g ∣ diff := by
            dsimp only [diff]; split_ifs at hlt ⊢
            · exact (Nat.modEq_iff_dvd' hlt.le).mp hmod.symm
            · exact (Nat.modEq_iff_dvd' hlt.le).mp hmod
          have hmul_f : t.1 * g * f_nat = diff := Nat.mul_div_cancel' hdvd_diff
          have hf_pos : 1 ≤ f_nat := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul_f; omega
          have hf''_pos : 1 ≤ f_nat / d₀ := Nat.div_pos (Nat.le_of_dvd hf_pos hd0_f) hd01
          have h2eq : 2 ^ v_f * ordCompl[2] (f_nat / d₀) = f_nat / d₀ := by
            rw [← hval2]; exact Nat.ordProj_mul_ordCompl_eq_self (f_nat / d₀) 2
          have hfodd_odd : Odd (ordCompl[2] (f_nat / d₀)) := by
            rw [Nat.odd_iff]; have := Nat.not_dvd_ordCompl Nat.prime_two (by omega : f_nat / d₀ ≠ 0); omega
          have hfodd_pos : 1 ≤ ordCompl[2] (f_nat / d₀) := Nat.pos_of_ne_zero (Nat.ordCompl_pos 2 (by omega)).ne'
          have hfodd_le : ordCompl[2] (f_nat / d₀) ≤ F_max := by
            have hmul_all : D₁ * g * d₀ * 2 ^ v_f * ordCompl[2] (f_nat / d₀) ≤ K₁ := by
              calc D₁ * g * d₀ * 2 ^ v_f * ordCompl[2] (f_nat / d₀)
                  = D₁ * g * (d₀ * (2 ^ v_f * ordCompl[2] (f_nat / d₀))) := by ring
                _ = D₁ * g * f_nat := by rw [h2eq, Nat.mul_div_cancel' hd0_f]
                _ ≤ t.1 * g * f_nat := Nat.mul_le_mul_right f_nat (Nat.mul_le_mul_right g hdI.1)
                _ = diff := hmul_f
                _ ≤ K₁ := hdiff_le
            exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact hmul_all)
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hfodd_pos, hfodd_le⟩, hfodd_odd⟩
        rw [← sum_fiberwise_of_maps_to (t := (Icc 1 F_max).filter Odd) (g := fOddOf) hmaps_f]
        have hper_f : ∀ f_odd ∈ (Icc 1 F_max).filter Odd,
            ‖∑ t ∈ T_sv.filter (fun t => fOddOf t = f_odd),
              let d := t.1; let k₁ := t.2.1; let k₂ := t.2.2
              let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
              let f_o : ℕ := ordCompl[2] (f_nat / d₀)
              let P_d0 : Finset (ℕ × ℕ) :=
                (R'set.filter (fun r₁' => r₁'.Coprime d₀) ×ˢ
                  (R'set.filter (fun r₂' => d₀ ∣ r₂')).image (fun r₂' => r₂' / d₀)).filter (fun p => p.1.Coprime p.2)
              (θ_d d * β k₁ * starRingEnd ℂ (β k₂)) *
                (∑ p ∈ P_d0,
                  if p.2.Coprime f_o then
                    γ_u d₀ p * ∑ h ∈ Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                      s1InvPhaseBfi (k₁ * p.2) (p.1 * k₂) ((s_f * s_h * a) * (((2 : ℕ) ^ v_f * f_o : ℕ) : ℤ) * (h : ℤ))
                  else 0)‖ ≤
            2048 * Cdiv * Real.sqrt C_in2 * Kw * Real.log (X : ℝ) *
              (((K₁ : ℝ) * (R₁ : ℝ) ^ 2) / (g : ℝ)) *
              Real.sqrt (((D₁ : ℝ) * (K₁ : ℝ) * (2 : ℝ) ^ v_f) / ((g : ℝ) * (d₀ : ℝ))) *
              (1 / Real.sqrt (f_odd : ℝ)) * (X : ℝ) ^ (-(3 * ε / 200)) := by
          intro f_odd hf_odd
          obtain ⟨hfI, hfodd_odd⟩ := mem_filter.mp hf_odd
          have hfodd1 : 1 ≤ f_odd := (mem_Icc.mp hfI).1
          have hfodd_le_F : f_odd ≤ F_max := (mem_Icc.mp hfI).2
          have hvf_f : (2 : ℝ) ^ v_f * (f_odd : ℝ) ≤ 4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) := by
            have hmul : (D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ) * ((2 : ℝ) ^ v_f * (f_odd : ℝ)) ≤ (K₁ : ℝ) := by
              have hnat : f_odd * (D₁ * g * d₀ * 2 ^ v_f) ≤ K₁ :=
                (Nat.le_div_iff_mul_le (by positivity)).mp hfodd_le_F
              have hR : (f_odd : ℝ) * ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ) * (2 : ℝ) ^ v_f) ≤ (K₁ : ℝ) := by exact_mod_cast hnat
              linarith only [hR]
            have h1 : (2 : ℝ) ^ v_f * (f_odd : ℝ) ≤ (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) :=
              (le_div_iff₀ (by positivity)).mpr (by linarith only [hmul])
            have h4eq : 4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) = 4 * ((K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ))) := by ring
            linarith only [h1, h4eq, show (0 : ℝ) ≤ (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) by positivity]
          have hsum_eq :
              (∑ t ∈ T_sv.filter (fun t => fOddOf t = f_odd),
                let d := t.1; let k₁ := t.2.1; let k₂ := t.2.2
                let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
                let f_o : ℕ := ordCompl[2] (f_nat / d₀)
                let P_d0 : Finset (ℕ × ℕ) :=
                  (R'set.filter (fun r₁' => r₁'.Coprime d₀) ×ˢ
                    (R'set.filter (fun r₂' => d₀ ∣ r₂')).image (fun r₂' => r₂' / d₀)).filter (fun p => p.1.Coprime p.2)
                (θ_d d * β k₁ * starRingEnd ℂ (β k₂)) *
                  (∑ p ∈ P_d0,
                    if p.2.Coprime f_o then
                      γ_u d₀ p * ∑ h ∈ Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                        s1InvPhaseBfi (k₁ * p.2) (p.1 * k₂) ((s_f * s_h * a) * (((2 : ℕ) ^ v_f * f_o : ℕ) : ℤ) * (h : ℤ))
                    else 0)) =
              ∑ t ∈ (Dset ×ˢ (Icc K₁ K₂ ×ˢ Icc K₁ K₂)).filter (fun t =>
                  let d := t.1; let k₁ := t.2.1; let k₂ := t.2.2
                  k₁.Coprime (d * g) ∧ k₂.Coprime (d * g) ∧
                  k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ ∧
                  (if s_f = 1 then k₂ < k₁ else k₁ < k₂) ∧
                  let f_nat : ℕ := (if s_f = 1 then k₁ - k₂ else k₂ - k₁) / (d * g)
                  d₀ ∣ f_nat ∧ (f_nat / d₀).factorization 2 = v_f ∧ ordCompl[2] (f_nat / d₀) = f_odd),
                let d := t.1; let k₁ := t.2.1; let k₂ := t.2.2
                let P_d0 : Finset (ℕ × ℕ) :=
                  (R'set.filter (fun r₁' => r₁'.Coprime d₀) ×ˢ
                    (R'set.filter (fun r₂' => d₀ ∣ r₂')).image (fun r₂' => r₂' / d₀)).filter (fun p => p.1.Coprime p.2)
                (θ_d d * β k₁ * starRingEnd ℂ (β k₂)) *
                  (∑ p ∈ P_d0,
                    if p.2.Coprime f_odd then
                      γ_u d₀ p * ∑ h ∈ Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                        s1InvPhaseBfi (k₁ * p.2) (p.1 * k₂) ((s_f * s_h * a) * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))
                    else 0) := by
            refine sum_congr ?_ fun t ht => ?_
            · ext t; simp only [T_sv, fOddOf, mem_filter, and_assoc]
            · have heq_f : fOddOf t = f_odd := (mem_filter.mp ht).2.2.2.2.2.2.2.2.2.2.2
              dsimp only [fOddOf] at heq_f
              simp only [heq_f]
          rw [hsum_eq]
          exact case2B_fixed_slice_bound hX1 hX_big hlX_2000 hε hε_le hK₁ hK₂ hD₁ hR₁ hR_2X hg1 hd01 hfodd1
            (by positivity) hCdiv_pos hCin2_pos hDiv hDset_prop hDcard hR'set_prop hβ1
            (fun d => by dsimp only [θ_d]; exact (crossCuspExp_norm _).le)
            (fun A₁ A₂ S_blk hA₁_lo hA₁_hi hA₂_lo hA₂_hi hSblk hScross =>
              hIn2_all X hX_in2 M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
                hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_lo hDR_hi g d₀ v_f f_odd (s_f * s_h * a) A₁ A₂ B Kw
                S_blk (γ_u d₀) W_h hg1 hg2 hDg hd01 hd0F hd0R hfodd1 hfodd_odd hvf_f haeff_abs
                hA₁_lo hA₁_hi hA₂_lo hA₂_hi hB1 hB_hi (by positivity) hSblk hScross
                (fun p _ => by
                  dsimp only [γ_u]
                  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, crossCuspExp_norm, crossCuspExp_norm, mul_one, mul_one]
                  exact (mul_le_mul (hγr _) (hγr _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
                hWh_sm hWh_supp hWh_bd')
        have hsum_f : (∑ f_odd ∈ (Icc 1 F_max).filter Odd, (1 / Real.sqrt (f_odd : ℝ))) ≤
            2 * Real.sqrt ((K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ) * (2 : ℝ) ^ v_f)) := by
          have hsub : (∑ f_odd ∈ (Icc 1 F_max).filter Odd, (1 / Real.sqrt (f_odd : ℝ))) ≤
              ∑ f_odd ∈ Icc 1 F_max, (1 / Real.sqrt (f_odd : ℝ)) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
          have hdiv : (F_max : ℝ) ≤ (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ) * (2 : ℝ) ^ v_f) := by
            have := Nat.cast_div_le (α := ℝ) (m := K₁) (n := D₁ * g * d₀ * 2 ^ v_f); push_cast at this; exact this
          exact (hsub.trans (sum_inv_sqrt_Icc_le F_max)).trans
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) (by norm_num))
        have hsqrt_cancel :
            Real.sqrt (((D₁ : ℝ) * (K₁ : ℝ) * (2 : ℝ) ^ v_f) / ((g : ℝ) * (d₀ : ℝ))) *
              (2 * Real.sqrt ((K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ) * (2 : ℝ) ^ v_f))) =
            2 * ((K₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) := by
          have hmul :
              (((D₁ : ℝ) * (K₁ : ℝ) * (2 : ℝ) ^ v_f) / ((g : ℝ) * (d₀ : ℝ))) *
                ((K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ) * (2 : ℝ) ^ v_f)) =
              ((K₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) ^ 2 := by
            field_simp [hD₁_pos.ne', hg_pos.ne', hd0_pos.ne', (show (2 : ℝ) ^ v_f ≠ 0 by positivity)]
          calc Real.sqrt (((D₁ : ℝ) * (K₁ : ℝ) * (2 : ℝ) ^ v_f) / ((g : ℝ) * (d₀ : ℝ))) *
                (2 * Real.sqrt ((K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ) * (2 : ℝ) ^ v_f)))
              = 2 * (Real.sqrt (((D₁ : ℝ) * (K₁ : ℝ) * (2 : ℝ) ^ v_f) / ((g : ℝ) * (d₀ : ℝ))) *
                  Real.sqrt ((K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ) * (2 : ℝ) ^ v_f))) := by ring
            _ = 2 * Real.sqrt ((((D₁ : ℝ) * (K₁ : ℝ) * (2 : ℝ) ^ v_f) / ((g : ℝ) * (d₀ : ℝ))) *
                  ((K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ) * (2 : ℝ) ^ v_f))) := by
                rw [← Real.sqrt_mul (by positivity)]
            _ = 2 * Real.sqrt (((K₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) ^ 2) := by rw [hmul]
            _ = 2 * ((K₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) := by rw [Real.sqrt_sq (by positivity)]
        calc ‖∑ f_odd ∈ (Icc 1 F_max).filter Odd, _‖
            ≤ ∑ f_odd ∈ (Icc 1 F_max).filter Odd,
                (2048 * Cdiv * Real.sqrt C_in2 * Kw * Real.log (X : ℝ) *
                  (((K₁ : ℝ) * (R₁ : ℝ) ^ 2) / (g : ℝ)) *
                  Real.sqrt (((D₁ : ℝ) * (K₁ : ℝ) * (2 : ℝ) ^ v_f) / ((g : ℝ) * (d₀ : ℝ))) *
                  (1 / Real.sqrt (f_odd : ℝ)) * (X : ℝ) ^ (-(3 * ε / 200))) :=
              (norm_sum_le _ _).trans (sum_le_sum hper_f)
          _ = (2048 * Cdiv * Real.sqrt C_in2 * Kw * Real.log (X : ℝ) *
                (((K₁ : ℝ) * (R₁ : ℝ) ^ 2) / (g : ℝ)) * (X : ℝ) ^ (-(3 * ε / 200))) *
                (Real.sqrt (((D₁ : ℝ) * (K₁ : ℝ) * (2 : ℝ) ^ v_f) / ((g : ℝ) * (d₀ : ℝ))) *
                  ∑ f_odd ∈ (Icc 1 F_max).filter Odd, (1 / Real.sqrt (f_odd : ℝ))) := by
              rw [mul_sum, mul_sum]; refine sum_congr rfl fun _ _ => by ring
          _ ≤ (2048 * Cdiv * Real.sqrt C_in2 * Kw * Real.log (X : ℝ) *
                (((K₁ : ℝ) * (R₁ : ℝ) ^ 2) / (g : ℝ)) * (X : ℝ) ^ (-(3 * ε / 200))) *
                (Real.sqrt (((D₁ : ℝ) * (K₁ : ℝ) * (2 : ℝ) ^ v_f) / ((g : ℝ) * (d₀ : ℝ))) *
                  (2 * Real.sqrt ((K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ) * (2 : ℝ) ^ v_f)))) := by gcongr
          _ = (2048 * Cdiv * Real.sqrt C_in2 * Kw * Real.log (X : ℝ) *
                (((K₁ : ℝ) * (R₁ : ℝ) ^ 2) / (g : ℝ)) * (X : ℝ) ^ (-(3 * ε / 200))) *
                (2 * ((K₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)))) := by rw [hsqrt_cancel]
          _ = 4096 * Cdiv * Real.sqrt C_in2 * Kw * Real.log (X : ℝ) *
                (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(3 * ε / 200)) := by
              field_simp [hg_pos.ne', hd0_pos.ne']; ring
      have hsum_d0 : (∑ d₀ ∈ Icc 1 D0max, (1 / (d₀ : ℝ))) ≤ 4 * Real.log (X : ℝ) := by
        by_cases hD0 : D0max = 0
        · rw [hD0, show Icc 1 0 = ∅ by decide, Finset.sum_empty]; positivity
        · have h1 := sum_inv_Icc_le_one_add_log (Nat.pos_of_ne_zero hD0)
          have hD0_X : (D0max : ℝ) ≤ (X : ℝ) :=
            (by exact_mod_cast (min_le_left _ _).trans (Nat.div_le_self K₁ _) : (D0max : ℝ) ≤ (K₁ : ℝ)).trans hK_X
          have hlg := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hD0) hD0_X
          linarith only [h1, hlg, hlX_2000]
      have hcard_vf : ((Nat.log 2 K₁ + 1 : ℕ) : ℝ) ≤ 4 * Real.log (X : ℝ) := by
        have hp : (2 : ℝ) ^ Nat.log 2 K₁ ≤ (X : ℝ) :=
          (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : K₁ ≠ 0) : (2 : ℝ) ^ Nat.log 2 K₁ ≤ (K₁ : ℝ)).trans hK_X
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
      calc _ ≤ ‖𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u‖ * ((1 + |u|) ^ 4 *
              (2 * 4096 * Cdiv * Real.sqrt C_in2 * (2000000 * C_di) * (4 * Real.log (X : ℝ)) * (4 * Real.log (X : ℝ)) *
                Real.log (X : ℝ) * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / (g : ℝ) ^ 2) * (X : ℝ) ^ (-(3 * ε / 200)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc _ ≤ ∑ s_f ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ d₀ ∈ Icc 1 D0max, ∑ _v_f ∈ range (Nat.log 2 K₁ + 1),
                    4096 * Cdiv * Real.sqrt C_in2 * Kw * Real.log (X : ℝ) *
                      (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(3 * ε / 200)) :=
                  (norm_sum_le _ _).trans (sum_le_sum fun s_f hs_f => (norm_sum_le _ _).trans (sum_le_sum fun d₀ hd₀ =>
                    (norm_sum_le _ _).trans (sum_le_sum fun v_f hv_f => hslice_bd s_f hs_f d₀ hd₀ v_f hv_f)))
              _ = 2 * ((Nat.log 2 K₁ + 1 : ℕ) : ℝ) * (∑ d₀ ∈ Icc 1 D0max, (1 / (d₀ : ℝ))) *
                    (4096 * Cdiv * Real.sqrt C_in2 * Kw * Real.log (X : ℝ) * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / (g : ℝ) ^ 2) * (X : ℝ) ^ (-(3 * ε / 200))) := by
                  have hcard2 : (({(1 : ℤ), -1} : Finset ℤ).card : ℝ) = 2 := by norm_num
                  simp only [sum_const, card_range, nsmul_eq_mul, hcard2]
                  rw [mul_sum, mul_sum, sum_mul]; refine sum_congr rfl fun d₀ _ => by ring
              _ ≤ 2 * (4 * Real.log (X : ℝ)) * (4 * Real.log (X : ℝ)) *
                    (4096 * Cdiv * Real.sqrt C_in2 * Kw * Real.log (X : ℝ) * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / (g : ℝ) ^ 2) * (X : ℝ) ^ (-(3 * ε / 200))) := by gcongr
              _ = _ := by dsimp only [Kw]; ring
        _ = (‖𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u‖ * (1 + |u|) ^ 4) *
              (2 * 4096 * Cdiv * Real.sqrt C_in2 * (2000000 * C_di) * (4 * Real.log (X : ℝ)) * (4 * Real.log (X : ℝ)) *
                Real.log (X : ℝ) * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / (g : ℝ) ^ 2) * (X : ℝ) ^ (-(3 * ε / 200))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hF_u (by positivity)
    set M_u : ℝ := C_m6 * (2 * 4096 * Cdiv * Real.sqrt C_in2 * (2000000 * C_di) * (4 * Real.log (X : ℝ)) * (4 * Real.log (X : ℝ)) *
        Real.log (X : ℝ) * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / (g : ℝ) ^ 2) * (X : ℝ) ^ (-(3 * ε / 200)))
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
      _ = (524288000000 * Real.pi * C_m6 * C_di * Cdiv * Real.sqrt C_in2) *
            (Real.log (X : ℝ)) ^ 3 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(3 * ε / 200)) / (g : ℝ) := by
          dsimp only [M_u, L_g]; field_simp [hD₁_pos.ne', hR₁_pos.ne', hg_pos.ne']; norm_num
      _ ≤ _ := by gcongr; norm_num
  -- Step 4: Sum `hSmooth_bd` over `s_h ∈ {1, -1}` an
  have hMain_sum :
      ‖(∑ k_h ∈ range (L_H + 1), S_smooth 1 k_h) + (∑ k_h ∈ range (L_H + 1), S_smooth (-1) k_h)‖ ≤
      (1 / 256 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 100)) / (g : ℝ) := by
    have h1 (s_h : ℤ) (hsh : |s_h| = 1) : ‖∑ k_h ∈ range (L_H + 1), S_smooth s_h k_h‖ ≤
        (8 * Real.log (X : ℝ)) * ((1000000000000 * Real.pi * C_m6 * C_di * Cdiv * Real.sqrt C_in2) *
          (Real.log (X : ℝ)) ^ 3 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(3 * ε / 200)) / (g : ℝ)) := by
      calc ‖∑ k_h ∈ range (L_H + 1), S_smooth s_h k_h‖
          ≤ ∑ _k_h ∈ range (L_H + 1), ((1000000000000 * Real.pi * C_m6 * C_di * Cdiv * Real.sqrt C_in2) *
              (Real.log (X : ℝ)) ^ 3 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(3 * ε / 200)) / (g : ℝ)) :=
            (norm_sum_le _ _).trans (sum_le_sum fun k_h hkh => hSmooth_bd s_h hsh k_h hkh)
        _ = ((L_H + 1 : ℕ) : ℝ) * ((1000000000000 * Real.pi * C_m6 * C_di * Cdiv * Real.sqrt C_in2) *
              (Real.log (X : ℝ)) ^ 3 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(3 * ε / 200)) / (g : ℝ)) := by
            rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hLH_log (by positivity)
    have hK_le : 2 * 8 * (1000000000000 * Real.pi * C_m6 * C_di * Cdiv * Real.sqrt C_in2) ≤ K_main := by
      dsimp only [K_main]; have hnn : 0 ≤ Real.pi * C_m6 * C_di * Cdiv * Real.sqrt C_in2 := by positivity
      have h1 : 2 * 8 * (1000000000000 * Real.pi * C_m6 * C_di * Cdiv * Real.sqrt C_in2) =
          16000000000000 * (Real.pi * C_m6 * C_di * Cdiv * Real.sqrt C_in2) := by ring
      have h2 : 100000000000000 * Real.pi * C_m6 * C_di * Cdiv * Real.sqrt C_in2 =
          100000000000000 * (Real.pi * C_m6 * C_di * Cdiv * Real.sqrt C_in2) := by ring
      linarith only [hnn, h1, h2]
    have hlog_save : K_main * (Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ (-(3 * ε / 200)) ≤ (1 / 256 : ℝ) * (X : ℝ) ^ (-(ε / 100)) := by
      calc _ ≤ ((1 / 256 : ℝ) * (X : ℝ) ^ (ε / 200)) * (X : ℝ) ^ (-(3 * ε / 200)) :=
            mul_le_mul_of_nonneg_right hLog5_dom (by positivity)
        _ = (1 / 256 : ℝ) * (X : ℝ) ^ (ε / 200 + -(3 * ε / 200)) := by rw [mul_assoc, ← Real.rpow_add hXpos]
        _ = (1 / 256 : ℝ) * (X : ℝ) ^ (-(ε / 100)) := by congr 2; ring
    calc ‖(∑ k_h ∈ range (L_H + 1), S_smooth 1 k_h) + (∑ k_h ∈ range (L_H + 1), S_smooth (-1) k_h)‖
        ≤ ‖∑ k_h ∈ range (L_H + 1), S_smooth 1 k_h‖ + ‖∑ k_h ∈ range (L_H + 1), S_smooth (-1) k_h‖ := norm_add_le _ _
      _ ≤ (2 * 8 * (1000000000000 * Real.pi * C_m6 * C_di * Cdiv * Real.sqrt C_in2)) * (Real.log (X : ℝ)) ^ 4 *
            (X : ℝ) ^ (-(3 * ε / 200)) * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (g : ℝ)) := by
          have hb1 := h1 1 (by norm_num); have hb2 := h1 (-1) (by norm_num)
          linarith only [hb1, hb2, show (8 * Real.log (X : ℝ)) * ((1000000000000 * Real.pi * C_m6 * C_di * Cdiv * Real.sqrt C_in2) *
              (Real.log (X : ℝ)) ^ 3 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(3 * ε / 200)) / (g : ℝ)) +
            (8 * Real.log (X : ℝ)) * ((1000000000000 * Real.pi * C_m6 * C_di * Cdiv * Real.sqrt C_in2) *
              (Real.log (X : ℝ)) ^ 3 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(3 * ε / 200)) / (g : ℝ)) =
            (2 * 8 * (1000000000000 * Real.pi * C_m6 * C_di * Cdiv * Real.sqrt C_in2)) * (Real.log (X : ℝ)) ^ 4 *
              (X : ℝ) ^ (-(3 * ε / 200)) * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (g : ℝ)) by ring]
      _ ≤ (K_main * (Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ (-(3 * ε / 200))) * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (g : ℝ)) := by gcongr
      _ ≤ ((1 / 256 : ℝ) * (X : ℝ) ^ (-(ε / 100))) * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (g : ℝ)) :=
          mul_le_mul_of_nonneg_right hlog_save (by positivity)
      _ = _ := by ring
  have hX20_100 : (X : ℝ) ^ (-(ε / 20)) ≤ (X : ℝ) ^ (-(ε / 100)) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])
  rw [hsplit_bdy]
  have hb1 : ‖S_bdy 1‖ ≤ (1 / 512 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 100)) / (g : ℝ) :=
    (hBdy_bd 1 (by norm_num)).trans (by gcongr)
  have hb2 : ‖S_bdy (-1)‖ ≤ (1 / 512 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 100)) / (g : ℝ) :=
    (hBdy_bd (-1) (by norm_num)).trans (by gcongr)
  have h128 : (1 / 128 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 100)) / (g : ℝ) =
      (1 / 256 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 100)) / (g : ℝ) +
      (1 / 512 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 100)) / (g : ℝ) +
      (1 / 512 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 100)) / (g : ℝ) := by ring
  calc ‖((∑ k_h ∈ range (L_H + 1), S_smooth 1 k_h) + (∑ k_h ∈ range (L_H + 1), S_smooth (-1) k_h)) -
          (S_bdy 1 + S_bdy (-1))‖
      ≤ ‖(∑ k_h ∈ range (L_H + 1), S_smooth 1 k_h) + (∑ k_h ∈ range (L_H + 1), S_smooth (-1) k_h)‖ +
          (‖S_bdy 1‖ + ‖S_bdy (-1)‖) := (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ _ := by linarith only [hMain_sum, hb1, hb2, h128]

end
end Bfi47

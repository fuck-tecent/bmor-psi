import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Case2ACore
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Case2Prep

/-!
Layer 2D Part 4C (`BfiS1Case2ANz`):
Single positive-difference nonzero shell bound `case2A_in2_nonzero_pos_bound` for Case 2A
(`X^(3/7) ≤ K₁ ≤ X^(49/100)`), reducing directly to `case2A_kuz_shell_bound` via:
1. `kloostermanSum_mul_unit_right` moving `f` into slot 1,
2. `moebius_coprime_mul_split` factoring `1_{f.Coprime (k₁ * s_base p)}` into `(d₁, e_s)`,
3. `sum_h1_h2_eq_sum_dyad_bilDiffCoeff` grouping `(h₁, h₂)` into `bilDiffCoeff`,
4. `mellinSep_j_c_s_identity` separating `(j, k₁', s_base p)` via `mellinSepInvS32`!
-/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Bfi47Spec.Exc Bfi47Spec.Weighted Bfi47Spec.Watt Bfi47Spec.Sparse Bfi47Spec.Bilinear

noncomputable section

private theorem kloostermanSum_eq_of_mod_eq {M₁ M₂ r m n : ℕ} {ε : ℤ}
    (hM : M₁ = M₂) (h1 : r.Coprime M₁ ∧ M₁ ≠ 0) (h2 : r.Coprime M₂ ∧ M₂ ≠ 0) :
    letI : NeZero M₁ := ⟨h1.2⟩
    letI : NeZero M₂ := ⟨h2.2⟩
    kloostermanSum M₁ (m : ZMod M₁)
      ((↑(ZMod.unitOfCoprime r h1.1)⁻¹ : ZMod M₁) * ((ε : ZMod M₁) * (n : ZMod M₁))) =
    kloostermanSum M₂ (m : ZMod M₂)
      ((↑(ZMod.unitOfCoprime r h2.1)⁻¹ : ZMod M₂) * ((ε : ZMod M₂) * (n : ZMod M₂))) := by
  subst hM; rfl

set_option maxHeartbeats 1600000 in
/-- Single positive-difference nonzero shell bound for Case 2A (`X^(3/7) ≤ K₁ ≤ X^(49/100)`),
reused for BOTH positive and negative `p.1 * h₁ - p.2 * h₂` differences via `star_contDiff_and_iteratedDeriv`,
reducing directly to `case2A_kuz_shell_bound`! -/
theorem case2A_in2_nonzero_pos_bound {a : ℤ} {ε : ℝ}
    (ha : a ≠ 0) (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) :
    ∃ (C_nz X₀ : ℝ), 0 < C_nz ∧ Real.exp 2000 ≤ X₀ ∧
      ∀ (X : ℕ), X₀ ≤ (X : ℝ) →
        ∀ (M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ),
          1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
          1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 2 * K₁ →
          (X : ℝ) ^ ((3 : ℝ) / 7) ≤ (K₁ : ℝ) →
          (K₁ : ℝ) ≤ (X : ℝ) ^ ((49 : ℝ) / 100) →
          (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
          M₂ * K₂ ≤ X →
          1 ≤ D₁ → D₁ ≤ D₂ → D₂ ≤ 2 * D₁ →
          1 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
          (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) →
          (R₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ) →
          (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 5) ≤ ((D₁ * R₁ : ℕ) : ℝ) →
          ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) →
        ∀ (g d₀ g₁ g₂ v_a v_f a_odd U₀ k_j : ℕ) (s_a s_j : ℤ),
          1 ≤ g → g ≤ R₂ → D₁ * g ≤ K₁ →
          1 ≤ d₀ → d₀ ≤ K₁ / (D₁ * g) → (d₀ : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) →
          1 ≤ g₁ → Odd g₁ → (g₁ : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) →
          1 ≤ g₂ → Odd g₂ → (g₂ : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) →
          1 ≤ a_odd → a_odd ≤ a.natAbs → (2 : ℕ) ^ v_a * a_odd = a.natAbs →
          |s_a| = 1 → |s_j| = 1 →
          1 ≤ U₀ →
          (R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ)) ≤ (U₀ : ℝ) →
          (U₀ : ℝ) ≤ 16 * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ)) →
        ∀ (R₀ S₀_base S_ref F' B Kw : ℝ),
          1 ≤ R₀ →
          (R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (g₁ : ℝ)) ≤ R₀ →
          R₀ ≤ 16 * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (g₁ : ℝ)) →
          1 ≤ S₀_base →
          (R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) ≤ S₀_base →
          S₀_base ≤ 16 * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) →
          S₀_base ≤ S_ref → S_ref ≤ 2 * S₀_base →
          1 ≤ F' → (2 : ℝ) ^ v_f * F' ≤ 4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) →
          1 ≤ B → B ≤ 16 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ))) * (X : ℝ) ^ (ε / 200) →
          ((2 : ℝ) ^ k_j) ≤ 128 * ((R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))) * (X : ℝ) ^ (ε / 200) →
          0 ≤ Kw →
        ∀ (Pairs : Finset (ℕ × ℕ)) (r_f s_base : (ℕ × ℕ) → ℕ),
          (∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2 ∧
            Odd (r_f p) ∧ Odd (s_base p) ∧ (r_f p).Coprime (s_base p) ∧
            r_f p * s_base p = (g₁ * g₂) * p.1 * p.2 ∧
            R₀ ≤ (r_f p : ℝ) ∧ (r_f p : ℝ) ≤ 16 * R₀ ∧
            S_ref ≤ (s_base p : ℝ) ∧ (s_base p : ℝ) ≤ (3 / 2 : ℝ) * S_ref ∧
            (s_base p : ℝ) ≤ 16 * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))) →
        ∀ (w_p : (ℕ × ℕ) → ℂ), (∀ p ∈ Pairs, ‖w_p p‖ ≤ 1) →
        ∀ (W₁ W₂ : ℝ → ℂ),
          ContDiff ℝ 4 W₁ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0) →
          (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
          ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0) →
          (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ‖∑ k₁ ∈ Finset.Icc 1 (3 * K₁),
          ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
            ∑ p ∈ Pairs,
              if hcop : f.Coprime (k₁ * s_base p) ∧ (r_f p).Coprime (k₁ * s_base p) ∧ k₁ * s_base p ≠ 0 then
                letI : NeZero (k₁ * s_base p) := ⟨hcop.2.2⟩
                w_p p *
                ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                dispPhiTightS ((f : ℝ) / F') *
                (((K₁ : ℝ) / ((k₁ * s_base p : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((k₁ * s_base p : ℕ) : ℝ)) *
                  dyadPart k_j (j : ℝ) *
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    if a_odd * p.1 * h₁ > a_odd * p.2 * h₂ then
                      W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
                      kloostermanSum (k₁ * s_base p) ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * s_base p))
                        ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                            ((a_odd * p.1 * h₁ - a_odd * p.2 * h₂ : ℕ) : ℤ) : ℤ) : ZMod (k₁ * s_base p))) *
                          (↑(ZMod.unitOfCoprime (r_f p) hcop.2.1)⁻¹ : ZMod (k₁ * s_base p)))
                    else 0
              else 0‖ ≤
          C_nz * Kw ^ 2 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))) *
            (Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (-(ε / 2)) := by
  obtain ⟨C_c2a, X₀_c2a, hCc2a_pos, _, hC2a⟩ := case2A_kuz_shell_bound ha hε hε_le
  obtain ⟨C_sep2, hCsep2_pos, hSep2⟩ := exists_mellinSepInvS32_fourier_bound_N 2
  have ha_pos : 1 ≤ a.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha)
  let X₀ : ℝ := max X₀_c2a (max (Real.exp 2000) ((1024 * (a.natAbs : ℝ) + 1024) ^ (2 : ℕ)))
  refine ⟨4096 * C_c2a, X₀, by positivity, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro X hX M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
    hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
    hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_lo hDR_hi
    g d₀ g₁ g₂ v_a v_f a_odd U₀ k_j s_a s_j
    hg1 hg2 hDg hd01 hd0F hd0R hg1_1 hg1_odd hg1R hg2_1 hg2_odd hg2R
    haodd1 haodd_le hva_eq hsa hsj hU1 hU_lo hU_hi
    R₀ S₀_base S_ref F' B Kw hR₀1 hR₀_lo hR₀_hi hS₀1 hS₀_lo hS₀_hi hSref_lo hSref_hi
    hF' hvF hB1 hB_hi hMj_hi hKw
    Pairs r_f s_base hPairs w_p hwp W₁ W₂ hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd
  have hX_c2a : X₀_c2a ≤ (X : ℝ) := (le_max_left _ _).trans hX
  have hX_exp : Real.exp 2000 ≤ (X : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX_a : (1024 * (a.natAbs : ℝ) + 1024) ^ (2 : ℕ) ≤ (X : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2000) hX_exp
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith only [Real.add_one_le_exp (2000 : ℝ), hX_exp]
  have hlX_2000 : (2000 : ℝ) ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hX_exp
  have hlX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlX_2000]
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by positivity
  have hR₀_pos : 0 < R₀ := by linarith only [hR₀1]
  have hS₀_pos : 0 < S₀_base := by linarith only [hS₀1]
  have hSref_pos : 0 < S_ref := lt_of_lt_of_le hS₀_pos hSref_lo
  have hF'_pos : 0 < F' := by linarith only [hF']
  have hBpos : 0 < B := by linarith only [hB1]
  have hU_pos : (0 : ℝ) < (U₀ : ℝ) := by positivity
  set M_j : ℝ := (2 : ℝ) ^ k_j
  set y_j : ℝ := (s_j : ℝ) * (4 * M_j / S_ref)
  set K_n := (Finset.range (Nat.log 2 (16 * a_odd * ⌊2 * B⌋₊ * U₀ + 1) + 2)).filter
    (fun k : ℕ => (2 : ℝ) ^ k ≤ 16 * (a_odd : ℝ) * B * (U₀ : ℝ))
  set F_odd := (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd
  set DE_set := (F_odd ×ˢ F_odd).filter (fun de => de.1 * de.2 ≤ ⌊2 * F'⌋₊)
  -- Show `8 ≤ D₁` (in fact `D₁ ≥ X^(5/14)/16`), so `2 * F' ≤ K₁` and `1 ≤ K₁ / d₁`!
  have h2F_le_K₁ : 2 * F' ≤ (K₁ : ℝ) := by
    have hD1_ge8 : (8 : ℝ) ≤ (D₁ : ℝ) := by
      have hD1_lo : (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 5) / (16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ)) ≤ (D₁ : ℝ) := by
        have hR1_le : (R₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ) :=
          (by exact_mod_cast hR : (R₁ : ℝ) ≤ (R₂ : ℝ)).trans hR_hi
        have hDR : (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 5) ≤ (D₁ : ℝ) * (R₁ : ℝ) := by push_cast at hDR_lo; exact hDR_lo
        rw [div_le_iff₀ (by positivity)]
        exact hDR.trans (mul_le_mul_of_nonneg_left hR1_le (Nat.cast_nonneg D₁))
      have h8_le : (8 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 5) / (16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        refine rpow_le_of_log_le (by positivity) (by positivity) ?_
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by positivity) hK₁_pos.ne',
          Real.log_mul (by norm_num) (by positivity), Real.log_rpow hXpos, Real.log_rpow hXpos]
        have hK_log : (3 / 7 : ℝ) * Real.log (X : ℝ) ≤ Real.log (K₁ : ℝ) := by
          have := Real.log_le_log (by positivity) hK_lo; rwa [Real.log_rpow hXpos] at this
        have h128 : Real.log 8 + Real.log 16 ≤ 8 := by
          have : (128 : ℝ) ≤ Real.exp 8 := by
            have := Real.exp_one_gt_d9
            have h2 : (2.7 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith only [this]) 8
            rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith only [h2]
          rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
          rw [← Real.log_exp 8]; exact Real.log_le_log (by norm_num) this
        nlinarith only [hK_log, h128, hlX_2000, hε, hε_le]
      exact h8_le.trans hD1_lo
    have hF_le : F' ≤ 4 * (K₁ : ℝ) / (D₁ : ℝ) := by
      have h1 : F' ≤ 4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) :=
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans hvF
      refine h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
      have hg1R : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
      have hd01R : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd01
      have hgd1 : (1 : ℝ) ≤ (g : ℝ) * (d₀ : ℝ) := one_le_mul_of_one_le_of_one_le hg1R hd01R
      nlinarith only [hgd1, show (0 : ℝ) < (D₁ : ℝ) by positivity]
    have h2 : 8 * (K₁ : ℝ) / (D₁ : ℝ) ≤ (K₁ : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hD1_ge8, hK₁_pos]
    rw [show 8 * (K₁ : ℝ) / (D₁ : ℝ) = 2 * (4 * (K₁ : ℝ) / (D₁ : ℝ)) by ring] at h2
    linarith only [hF_le, h2]
  -- Exact decomposition into `∑ de ∈ DE_set, μ(de.1 * de.2) * ∑ k_n ∈ K_n, 6 * (K₁ √(16 R₀)) * ∫ ξ, ...`!
  have hdecomp :
      (∑ k₁ ∈ Finset.Icc 1 (3 * K₁),
        ∑ f ∈ F_odd,
          ∑ p ∈ Pairs,
            if hcop : f.Coprime (k₁ * s_base p) ∧ (r_f p).Coprime (k₁ * s_base p) ∧ k₁ * s_base p ≠ 0 then
              letI : NeZero (k₁ * s_base p) := ⟨hcop.2.2⟩
              w_p p *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              dispPhiTightS ((f : ℝ) / F') *
              (((K₁ : ℝ) / ((k₁ * s_base p : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((k₁ * s_base p : ℕ) : ℝ)) *
                dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * p.1 * h₁ > a_odd * p.2 * h₂ then
                    W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
                    kloostermanSum (k₁ * s_base p) ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * s_base p))
                      ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                          ((a_odd * p.1 * h₁ - a_odd * p.2 * h₂ : ℕ) : ℤ) : ℤ) : ZMod (k₁ * s_base p))) *
                        (↑(ZMod.unitOfCoprime (r_f p) hcop.2.1)⁻¹ : ZMod (k₁ * s_base p)))
                  else 0
            else 0) =
      ∑ de ∈ DE_set, ((ArithmeticFunction.moebius (de.1 * de.2) : ℤ) : ℂ) *
        ∑ k_n ∈ K_n,
          (6 : ℂ) * (((K₁ : ℝ) * Real.sqrt (16 * R₀) : ℝ) : ℂ) *
            ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
              (∑ p ∈ Pairs.filter (fun p => de.1.Coprime (r_f p) ∧ de.1.Coprime (s_base p) ∧ de.2 ∣ s_base p),
                (w_p p * (((Real.sqrt (r_f p : ℝ) / Real.sqrt (16 * R₀)) *
                    ((2 / 3 : ℝ) * ((s_base p : ℝ) / S_ref)) : ℝ) : ℂ) *
                  crossCuspExp (ξ * Real.log ((s_base p : ℝ) / S_ref))) *
                ∑ f₁ ∈ F_odd,
                ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
                ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
                  dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
                  (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                  bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                  geomDisp (r_f p) (de.1 * s_base p) (s_j * s_a) ((K₁ : ℝ) / (de.1 : ℝ)) (-ξ)
                    ((de.1 * de.2) * f₁ * j) (2 ^ (v_a + v_f) * n)) := by
    -- Step 1: Move `f` into slot 1, group `(h₁, h₂)` into `bilDiffCoeff`, and apply `moebius_coprime_mul_split`!
    let G (k₁ f : ℕ) (p : ℕ × ℕ) : ℂ :=
      if hcop : (r_f p).Coprime (k₁ * s_base p) ∧ k₁ * s_base p ≠ 0 then
        letI : NeZero (k₁ * s_base p) := ⟨hcop.2⟩
        w_p p *
        ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
        dispPhiTightS ((f : ℝ) / F') *
        (((K₁ : ℝ) / ((k₁ * s_base p : ℕ) : ℝ) : ℝ) : ℂ) *
        ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
          𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((k₁ * s_base p : ℕ) : ℝ)) *
          dyadPart k_j (j : ℝ) *
          ∑ k_n ∈ K_n, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
            bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
            kloostermanSum (k₁ * s_base p) ((f * j : ℕ) : ZMod (k₁ * s_base p))
              ((↑(ZMod.unitOfCoprime (r_f p) hcop.1)⁻¹ : ZMod (k₁ * s_base p)) *
                (((s_j * s_a : ℤ) : ZMod (k₁ * s_base p)) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod (k₁ * s_base p))))
      else 0
    have hstep1 :
        (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ f ∈ F_odd, ∑ p ∈ Pairs,
          if hcop : f.Coprime (k₁ * s_base p) ∧ (r_f p).Coprime (k₁ * s_base p) ∧ k₁ * s_base p ≠ 0 then
            letI : NeZero (k₁ * s_base p) := ⟨hcop.2.2⟩
            w_p p *
            ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
            dispPhiTightS ((f : ℝ) / F') *
            (((K₁ : ℝ) / ((k₁ * s_base p : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
              𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((k₁ * s_base p : ℕ) : ℝ)) *
              dyadPart k_j (j : ℝ) *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if a_odd * p.1 * h₁ > a_odd * p.2 * h₂ then
                  W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
                  kloostermanSum (k₁ * s_base p) ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * s_base p))
                    ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                        ((a_odd * p.1 * h₁ - a_odd * p.2 * h₂ : ℕ) : ℤ) : ℤ) : ZMod (k₁ * s_base p))) *
                      (↑(ZMod.unitOfCoprime (r_f p) hcop.2.1)⁻¹ : ZMod (k₁ * s_base p)))
                else 0
          else 0) =
        ∑ de ∈ DE_set, ((ArithmeticFunction.moebius (de.1 * de.2) : ℤ) : ℂ) *
          ∑ k₁' ∈ Finset.Icc 1 ⌊3 * ((K₁ : ℝ) / (de.1 : ℝ))⌋₊,
            ∑ f₁ ∈ F_odd,
              ∑ p ∈ Pairs.filter (fun p => de.1.Coprime (r_f p) ∧ de.1.Coprime (s_base p) ∧ de.2 ∣ s_base p),
                G (de.1 * k₁') (de.1 * de.2 * f₁) p := by
      have hterm_eq : ∀ k₁ ∈ Finset.Icc 1 (3 * K₁), ∀ f ∈ F_odd, ∀ p ∈ Pairs,
          (if hcop : f.Coprime (k₁ * s_base p) ∧ (r_f p).Coprime (k₁ * s_base p) ∧ k₁ * s_base p ≠ 0 then
            letI : NeZero (k₁ * s_base p) := ⟨hcop.2.2⟩
            w_p p *
            ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
            dispPhiTightS ((f : ℝ) / F') *
            (((K₁ : ℝ) / ((k₁ * s_base p : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
              𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((k₁ * s_base p : ℕ) : ℝ)) *
              dyadPart k_j (j : ℝ) *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if a_odd * p.1 * h₁ > a_odd * p.2 * h₂ then
                  W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
                  kloostermanSum (k₁ * s_base p) ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * s_base p))
                    ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                        ((a_odd * p.1 * h₁ - a_odd * p.2 * h₂ : ℕ) : ℤ) : ℤ) : ZMod (k₁ * s_base p))) *
                      (↑(ZMod.unitOfCoprime (r_f p) hcop.2.1)⁻¹ : ZMod (k₁ * s_base p)))
                else 0
          else 0) =
          (∑ de ∈ DE_set,
            if de.1 * de.2 ∣ f ∧ de.1 ∣ k₁ ∧ de.2 ∣ s_base p ∧ de.1.Coprime (s_base p) then
              ((ArithmeticFunction.moebius (de.1 * de.2) : ℤ) : ℂ)
            else 0) * G k₁ f p := by
        intro k₁ _ f hf p hp
        have hfI := Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1
        have hfOdd := (Finset.mem_filter.mp hf).2
        have hpr := hPairs p hp
        have hs_pos : 1 ≤ s_base p := by
          have : (1 : ℝ) ≤ (s_base p : ℝ) := hS₀1.trans (hSref_lo.trans hpr.2.2.2.2.2.2.2.2.2.2.2.1)
          exact_mod_cast this
        have hmoeb_eq :
            (if f.Coprime (k₁ * s_base p) then (1 : ℂ) else 0) =
            ∑ de ∈ DE_set,
              if de.1 * de.2 ∣ f ∧ de.1 ∣ k₁ ∧ de.2 ∣ s_base p ∧ de.1.Coprime (s_base p) then
                ((ArithmeticFunction.moebius (de.1 * de.2) : ℤ) : ℂ)
              else 0 := by
          rw [moebius_coprime_mul_split hfI.1 hs_pos, ← Finset.sum_product']
          have hsub_de : (f.divisors ×ˢ f.divisors).filter (fun de => de.1 * de.2 ∣ f) ⊆ DE_set := fun de hde => by
            obtain ⟨hP, hmul⟩ := Finset.mem_filter.mp hde
            obtain ⟨hd1, hd2⟩ := Finset.mem_product.mp hP
            have hd1_dvd : de.1 ∣ f := (Nat.mem_divisors.mp hd1).1
            have hd2_dvd : de.2 ∣ f := (Nat.mem_divisors.mp hd2).1
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, (Nat.le_of_dvd hfI.1 hmul).trans hfI.2⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd1_dvd hfI.1,
                (Nat.le_of_dvd hfI.1 hd1_dvd).trans hfI.2⟩, hfOdd.of_dvd_nat hd1_dvd⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd2_dvd hfI.1,
                (Nat.le_of_dvd hfI.1 hd2_dvd).trans hfI.2⟩, hfOdd.of_dvd_nat hd2_dvd⟩
          have h1 : (∑ de ∈ f.divisors ×ˢ f.divisors,
              if de.1 * de.2 ∣ f ∧ de.1 ∣ k₁ ∧ de.2 ∣ s_base p ∧ de.1.Coprime (s_base p) then
                ((ArithmeticFunction.moebius (de.1 * de.2) : ℤ) : ℂ) else 0) =
              ∑ de ∈ (f.divisors ×ˢ f.divisors).filter (fun de => de.1 * de.2 ∣ f),
                if de.1 * de.2 ∣ f ∧ de.1 ∣ k₁ ∧ de.2 ∣ s_base p ∧ de.1.Coprime (s_base p) then
                  ((ArithmeticFunction.moebius (de.1 * de.2) : ℤ) : ℂ) else 0 := by
            symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun de hde hnot =>
              ite_eq_right fun h => hnot (Finset.mem_filter.mpr ⟨hde, h.1⟩)
          rw [h1]
          exact Finset.sum_subset hsub_de fun de _ hnot => ite_eq_right fun h => by
            apply hnot
            have hd1_f : de.1 ∣ f := dvd_trans (dvd_mul_right de.1 de.2) h.1
            have hd2_f : de.2 ∣ f := dvd_trans (dvd_mul_left de.2 de.1) h.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd1_f, by omega⟩,
              Nat.mem_divisors.mpr ⟨hd2_f, by omega⟩⟩, h.1⟩
        rw [← hmoeb_eq]
        by_cases hfc : f.Coprime (k₁ * s_base p)
        · rw [ite_eq_left hfc, one_mul]
          dsimp only [G]
          by_cases hrc : (r_f p).Coprime (k₁ * s_base p) ∧ k₁ * s_base p ≠ 0
          · rw [dite_eq_left ⟨hfc, hrc⟩, dite_eq_left hrc]
            have : NeZero (k₁ * s_base p) := ⟨hrc.2⟩
            congr 1; refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            have hbil := sum_h1_h2_eq_sum_dyad_bilDiffCoeff hU1 haodd1 hB1 hpr.2.1 hpr.2.2.2.1 hW₁_supp hW₂_supp
              (fun n => kloostermanSum (k₁ * s_base p) ((f * j : ℕ) : ZMod (k₁ * s_base p))
                ((↑(ZMod.unitOfCoprime (r_f p) hrc.1)⁻¹ : ZMod (k₁ * s_base p)) *
                  (((s_j * s_a : ℤ) : ZMod (k₁ * s_base p)) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod (k₁ * s_base p)))))
            rw [← hbil]
            refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
            by_cases hlt : a_odd * p.2 * h₂ < a_odd * p.1 * h₁
            · rw [ite_eq_left hlt, ite_eq_left hlt]; congr 1
              set n₀ : ℕ := a_odd * p.1 * h₁ - a_odd * p.2 * h₂
              have hB_eq :
                  (((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) * (n₀ : ℤ) : ℤ) : ZMod (k₁ * s_base p)) *
                    (↑(ZMod.unitOfCoprime (r_f p) hrc.1)⁻¹ : ZMod (k₁ * s_base p))) =
                  (f : ZMod (k₁ * s_base p)) *
                    ((↑(ZMod.unitOfCoprime (r_f p) hrc.1)⁻¹ : ZMod (k₁ * s_base p)) *
                      ((s_a : ZMod (k₁ * s_base p)) * ((2 ^ (v_a + v_f) * n₀ : ℕ) : ZMod (k₁ * s_base p)))) := by
                push_cast; ring
              rw [hB_eq, kloostermanSum_mul_unit_right hfc]
              rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hsj with hs1 | hsm1
              · subst hs1; simp only [one_mul, Int.cast_natCast, Nat.cast_mul]
              · subst hsm1
                have h1 : (f : ZMod (k₁ * s_base p)) * ((-(1 : ℤ) * (j : ℤ) : ℤ) : ZMod (k₁ * s_base p)) =
                    -((f * j : ℕ) : ZMod (k₁ * s_base p)) := by push_cast; ring
                have h2 : -((↑(ZMod.unitOfCoprime (r_f p) hrc.1)⁻¹ : ZMod (k₁ * s_base p)) *
                    ((s_a : ZMod (k₁ * s_base p)) * ((2 ^ (v_a + v_f) * n₀ : ℕ) : ZMod (k₁ * s_base p)))) =
                    (↑(ZMod.unitOfCoprime (r_f p) hrc.1)⁻¹ : ZMod (k₁ * s_base p)) *
                    (((-(1 : ℤ) * s_a : ℤ) : ZMod (k₁ * s_base p)) * ((2 ^ (v_a + v_f) * n₀ : ℕ) : ZMod (k₁ * s_base p))) := by
                  push_cast; ring
                rw [h1, kloostermanSum_neg, h2]
            · rw [ite_eq_right hlt, ite_eq_right hlt]
          · rw [dite_eq_right (fun h => hrc h.2), dite_eq_right hrc]
        · rw [ite_eq_right hfc, zero_mul, dite_eq_right (fun h => hfc h.1)]
      rw [Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun f hf =>
        Finset.sum_congr rfl fun p hp => hterm_eq k₁ hk₁ f hf p hp]
      -- Pull `de ∈ DE_set` to the outside!
      have hpull_de :
          (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ f ∈ F_odd, ∑ p ∈ Pairs,
            (∑ de ∈ DE_set,
              if de.1 * de.2 ∣ f ∧ de.1 ∣ k₁ ∧ de.2 ∣ s_base p ∧ de.1.Coprime (s_base p) then
                ((ArithmeticFunction.moebius (de.1 * de.2) : ℤ) : ℂ) else 0) * G k₁ f p) =
          ∑ de ∈ DE_set, ((ArithmeticFunction.moebius (de.1 * de.2) : ℤ) : ℂ) *
            ∑ k₁ ∈ (Finset.Icc 1 (3 * K₁)).filter (de.1 ∣ ·),
              ∑ f ∈ F_odd.filter (de.1 * de.2 ∣ ·),
                ∑ p ∈ Pairs.filter (fun p => de.1.Coprime (s_base p) ∧ de.2 ∣ s_base p), G k₁ f p := by
        have h1 : ∀ k₁ f p,
            (∑ de ∈ DE_set,
              if de.1 * de.2 ∣ f ∧ de.1 ∣ k₁ ∧ de.2 ∣ s_base p ∧ de.1.Coprime (s_base p) then
                ((ArithmeticFunction.moebius (de.1 * de.2) : ℤ) : ℂ) else 0) * G k₁ f p =
            ∑ de ∈ DE_set,
              if de.1 * de.2 ∣ f ∧ de.1 ∣ k₁ ∧ de.2 ∣ s_base p ∧ de.1.Coprime (s_base p) then
                ((ArithmeticFunction.moebius (de.1 * de.2) : ℤ) : ℂ) * G k₁ f p else 0 := fun k₁ f p => by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun de _ => by split_ifs <;> simp
        simp_rw [h1]
        have s1 : ∀ k₁ f, (∑ p ∈ Pairs, ∑ de ∈ DE_set,
            if de.1 * de.2 ∣ f ∧ de.1 ∣ k₁ ∧ de.2 ∣ s_base p ∧ de.1.Coprime (s_base p) then
              ((ArithmeticFunction.moebius (de.1 * de.2) : ℤ) : ℂ) * G k₁ f p else 0) =
            ∑ de ∈ DE_set, ∑ p ∈ Pairs,
              if de.1 * de.2 ∣ f ∧ de.1 ∣ k₁ ∧ de.2 ∣ s_base p ∧ de.1.Coprime (s_base p) then
                ((ArithmeticFunction.moebius (de.1 * de.2) : ℤ) : ℂ) * G k₁ f p else 0 := fun _ _ => Finset.sum_comm
        simp_rw [s1]
        have s2 : ∀ k₁, (∑ f ∈ F_odd, ∑ de ∈ DE_set, ∑ p ∈ Pairs,
            if de.1 * de.2 ∣ f ∧ de.1 ∣ k₁ ∧ de.2 ∣ s_base p ∧ de.1.Coprime (s_base p) then
              ((ArithmeticFunction.moebius (de.1 * de.2) : ℤ) : ℂ) * G k₁ f p else 0) =
            ∑ de ∈ DE_set, ∑ f ∈ F_odd, ∑ p ∈ Pairs,
              if de.1 * de.2 ∣ f ∧ de.1 ∣ k₁ ∧ de.2 ∣ s_base p ∧ de.1.Coprime (s_base p) then
                ((ArithmeticFunction.moebius (de.1 * de.2) : ℤ) : ℂ) * G k₁ f p else 0 := fun _ => Finset.sum_comm
        simp_rw [s2]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun de _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter (s := Finset.Icc 1 (3 * K₁))]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        by_cases hk : de.1 ∣ k₁
        · rw [ite_eq_left hk, Finset.mul_sum, Finset.sum_filter (s := F_odd)]
          refine Finset.sum_congr rfl fun f _ => ?_
          by_cases hf : de.1 * de.2 ∣ f
          · rw [ite_eq_left hf, Finset.mul_sum, Finset.sum_filter (s := Pairs)]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hp : de.1.Coprime (s_base p) ∧ de.2 ∣ s_base p
            · rw [ite_eq_left ⟨hf, hk, hp.2, hp.1⟩, ite_eq_left hp]
            · rw [ite_eq_right (fun h => hp ⟨h.2.2.2, h.2.2.1⟩), ite_eq_right hp]
          · rw [ite_eq_right hf]
            exact Finset.sum_eq_zero fun p _ => ite_eq_right fun h => hf h.1
        · rw [ite_eq_right hk]
          exact Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun p _ => ite_eq_right fun h => hk h.2.1
      rw [hpull_de]
      refine Finset.sum_congr rfl fun de hde => ?_
      congr 1
      obtain ⟨hdeP, _⟩ := Finset.mem_filter.mp hde
      obtain ⟨hd1_m, hd2_m⟩ := Finset.mem_product.mp hdeP
      have hd1_1 : 1 ≤ de.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1_m).1).1
      have hd1_odd : Odd de.1 := (Finset.mem_filter.mp hd1_m).2
      have hd2_1 : 1 ≤ de.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd2_m).1).1
      have hd2_odd : Odd de.2 := (Finset.mem_filter.mp hd2_m).2
      have hd1_pos : (0 : ℝ) < (de.1 : ℝ) := by positivity
      -- Reindex `k₁ = de.1 * k₁'` (`k₁' ∈ Icc 1 ⌊3 * (K₁ / de.1)⌋₊`)!
      have hk_bij :
          (∑ k₁ ∈ (Finset.Icc 1 (3 * K₁)).filter (de.1 ∣ ·),
            ∑ f ∈ F_odd.filter (de.1 * de.2 ∣ ·),
              ∑ p ∈ Pairs.filter (fun p => de.1.Coprime (s_base p) ∧ de.2 ∣ s_base p), G k₁ f p) =
          ∑ k₁' ∈ Finset.Icc 1 ⌊3 * ((K₁ : ℝ) / (de.1 : ℝ))⌋₊,
            ∑ f ∈ F_odd.filter (de.1 * de.2 ∣ ·),
              ∑ p ∈ Pairs.filter (fun p => de.1.Coprime (s_base p) ∧ de.2 ∣ s_base p), G (de.1 * k₁') f p := by
        symm
        refine Finset.sum_bij (fun k₁' _ => de.1 * k₁') ?_ ?_ ?_ (fun _ _ => rfl)
        · intro k₁' hk'
          obtain ⟨hk'1, hk'2⟩ := Finset.mem_Icc.mp hk'
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1_1 hk'1, ?_⟩, dvd_mul_right de.1 k₁'⟩
          have h1 : (k₁' : ℝ) ≤ 3 * ((K₁ : ℝ) / (de.1 : ℝ)) :=
            (by exact_mod_cast hk'2 : (k₁' : ℝ) ≤ (⌊3 * ((K₁ : ℝ) / (de.1 : ℝ))⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
          have h2 : ((de.1 * k₁' : ℕ) : ℝ) ≤ ((3 * K₁ : ℕ) : ℝ) := by
            push_cast
            calc (de.1 : ℝ) * (k₁' : ℝ) ≤ (de.1 : ℝ) * (3 * ((K₁ : ℝ) / (de.1 : ℝ))) :=
                  mul_le_mul_of_nonneg_left h1 hd1_pos.le
              _ = 3 * (K₁ : ℝ) := by field_simp [hd1_pos.ne']
          exact_mod_cast h2
        · intro a _ b _ h; exact mul_left_cancel₀ (by omega : de.1 ≠ 0) h
        · intro k₁ hk₁
          obtain ⟨hkI, hdvd⟩ := Finset.mem_filter.mp hk₁
          obtain ⟨k₁', rfl⟩ := hdvd
          have hk'1 : 1 ≤ k₁' := by
            by_contra h; push Not at h
            have h0 : k₁' = 0 := by omega
            rw [h0, mul_zero] at hkI; simp at hkI
          refine ⟨k₁', Finset.mem_Icc.mpr ⟨hk'1, ?_⟩, rfl⟩
          have h1 : ((de.1 * k₁' : ℕ) : ℝ) ≤ 3 * (K₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hkI).2
          push_cast at h1
          exact Nat.le_floor (by rw [← mul_div_assoc, le_div_iff₀ hd1_pos]; linarith only [h1])
      rw [hk_bij]
      refine Finset.sum_congr rfl fun k₁' _ => ?_
      -- Reindex `f = (de.1 * de.2) * f₁` (`f₁ ∈ F_odd`, extra terms have `dispPhiTightS = 0`)!
      have hf_bij :
          (∑ f ∈ F_odd.filter (de.1 * de.2 ∣ ·),
            ∑ p ∈ Pairs.filter (fun p => de.1.Coprime (s_base p) ∧ de.2 ∣ s_base p), G (de.1 * k₁') f p) =
          ∑ f₁ ∈ F_odd,
            ∑ p ∈ Pairs.filter (fun p => de.1.Coprime (s_base p) ∧ de.2 ∣ s_base p), G (de.1 * k₁') (de.1 * de.2 * f₁) p := by
        have hsub_f1 : F_odd.filter (fun f₁ => de.1 * de.2 * f₁ ≤ ⌊2 * F'⌋₊) ⊆ F_odd := Finset.filter_subset _ _
        rw [← Finset.sum_subset hsub_f1]
        · symm
          refine Finset.sum_bij (fun f₁ _ => de.1 * de.2 * f₁) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro f₁ hf₁
            obtain ⟨hf₁m, hle⟩ := Finset.mem_filter.mp hf₁
            obtain ⟨hf₁I, hf₁o⟩ := Finset.mem_filter.mp hf₁m
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
              ⟨Nat.mul_pos (Nat.mul_pos hd1_1 hd2_1) (Finset.mem_Icc.mp hf₁I).1, hle⟩,
              (hd1_odd.mul hd2_odd).mul hf₁o⟩, dvd_mul_right (de.1 * de.2) f₁⟩
          · intro a _ b _ h; exact mul_left_cancel₀ (Nat.mul_pos hd1_1 hd2_1).ne' h
          · intro f hf
            obtain ⟨hfm, hdvd⟩ := Finset.mem_filter.mp hf
            obtain ⟨hfI, hfo⟩ := Finset.mem_filter.mp hfm
            obtain ⟨f₁, rfl⟩ := hdvd
            have hf₁_pos : 1 ≤ f₁ := by
              by_contra h; push Not at h
              have h0 : f₁ = 0 := by omega
              rw [h0, mul_zero] at hfI; simp at hfI
            refine ⟨f₁, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hf₁_pos,
              (Nat.le_mul_of_pos_left f₁ (Nat.mul_pos hd1_1 hd2_1)).trans (Finset.mem_Icc.mp hfI).2⟩,
              hfo.of_dvd_nat (dvd_mul_left f₁ (de.1 * de.2))⟩, (Finset.mem_Icc.mp hfI).2⟩, rfl⟩
        · intro f₁ hf₁ hnot
          have hgt : ⌊2 * F'⌋₊ < de.1 * de.2 * f₁ := by
            by_contra hle; push Not at hle; exact hnot (Finset.mem_filter.mpr ⟨hf₁, hle⟩)
          have h2F : 2 * F' < ((de.1 * de.2 * f₁ : ℕ) : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hgt)
          have hdisp0 : dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') = 0 := by
            rw [dispPhiTightS_apply, dispPhiTight_eq_zero_of_not_mem (fun hm => by
              have := (div_le_iff₀ hF'_pos).mp hm.2; linarith only [this, h2F]), Complex.ofReal_zero]
          refine Finset.sum_eq_zero fun p _ => ?_
          dsimp only [G]; split_ifs
          · rw [hdisp0, mul_zero, zero_mul, zero_mul]
          · rfl
      rw [hf_bij]
      refine Finset.sum_congr rfl fun f₁ _ => ?_
      -- Restrict `p` to `de.1.Coprime (r_f p)` (implied by `(r_f p).Coprime (de.1 * k₁' * s_base p)`)!
      have hsub_p : Pairs.filter (fun p => de.1.Coprime (r_f p) ∧ de.1.Coprime (s_base p) ∧ de.2 ∣ s_base p) ⊆
          Pairs.filter (fun p => de.1.Coprime (s_base p) ∧ de.2 ∣ s_base p) := fun p hp => by
        obtain ⟨hpP, _, hcs, hd2⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hpP, hcs, hd2⟩
      symm; refine Finset.sum_subset hsub_p fun p hp hnot => ?_
      obtain ⟨hpP, hcs, hd2⟩ := Finset.mem_filter.mp hp
      have hnc : ¬ ((r_f p).Coprime (de.1 * k₁' * s_base p) ∧ de.1 * k₁' * s_base p ≠ 0) := fun hc => by
        apply hnot; refine Finset.mem_filter.mpr ⟨hpP, ?_, hcs, hd2⟩
        exact (hc.1.coprime_dvd_right ⟨k₁' * s_base p, by ring⟩).symm
      dsimp only [G]; exact dite_eq_right hnc
    rw [hstep1]
    -- Step 2: Apply `mellinSep_j_c_s_identity`, pull `∫ ξ` outside finite sums, and match `geomDisp`!
    refine Finset.sum_congr rfl fun de hde => ?_
    congr 1
    obtain ⟨hdeP, _⟩ := Finset.mem_filter.mp hde
    obtain ⟨hd1_m, hd2_m⟩ := Finset.mem_product.mp hdeP
    have hd1_1 : 1 ≤ de.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1_m).1).1
    have hd1_pos : (0 : ℝ) < (de.1 : ℝ) := by positivity
    set C_arg : ℝ := (K₁ : ℝ) / (de.1 : ℝ)
    have hCarg_pos : 0 < C_arg := by unfold C_arg; positivity
    set Pairs_de := Pairs.filter (fun p => de.1.Coprime (r_f p) ∧ de.1.Coprime (s_base p) ∧ de.2 ∣ s_base p)
    let w_pξ (ξ : ℝ) (p : ℕ × ℕ) : ℂ :=
      w_p p * (((Real.sqrt (r_f p : ℝ) / Real.sqrt (16 * R₀)) *
          ((2 / 3 : ℝ) * ((s_base p : ℝ) / S_ref)) : ℝ) : ℂ) *
        crossCuspExp (ξ * Real.log ((s_base p : ℝ) / S_ref))
    have hpull_kn :
        (∑ k₁' ∈ Finset.Icc 1 ⌊3 * C_arg⌋₊,
          ∑ f₁ ∈ F_odd, ∑ p ∈ Pairs_de, G (de.1 * k₁') (de.1 * de.2 * f₁) p) =
        ∑ k_n ∈ K_n, ∑ p ∈ Pairs_de, ∑ f₁ ∈ F_odd,
          ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
            ∑ k₁' ∈ Finset.Icc 1 ⌊3 * C_arg⌋₊,
              if hcop : (r_f p).Coprime ((de.1 * s_base p) * k₁') ∧ (de.1 * s_base p) * k₁' ≠ 0 then
                letI : NeZero ((de.1 * s_base p) * k₁') := ⟨hcop.2⟩
                (6 : ℂ) * (((K₁ : ℝ) * Real.sqrt (16 * R₀) : ℝ) : ℂ) *
                  ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
                    (w_pξ ξ p *
                    dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
                    (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                    bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                    (dispPhiS ((k₁' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((k₁' : ℝ) / C_arg)) *
                      kloostermanSum ((de.1 * s_base p) * k₁') (((de.1 * de.2 * f₁ * j : ℕ) : ZMod ((de.1 * s_base p) * k₁')))
                        ((↑(ZMod.unitOfCoprime (r_f p) hcop.1)⁻¹ : ZMod ((de.1 * s_base p) * k₁')) *
                          (((s_j * s_a : ℤ) : ZMod ((de.1 * s_base p) * k₁')) *
                            ((2 ^ (v_a + v_f) * n : ℕ) : ZMod ((de.1 * s_base p) * k₁')))) /
                      ((((de.1 * s_base p) * k₁' : ℕ) : ℝ) * Real.sqrt (r_f p : ℝ))))
              else 0 := by
      have hterm_mellin : ∀ k₁' ∈ Finset.Icc 1 ⌊3 * C_arg⌋₊, ∀ f₁ ∈ F_odd, ∀ p ∈ Pairs_de,
          G (de.1 * k₁') (de.1 * de.2 * f₁) p =
          ∑ k_n ∈ K_n, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
            if hcop : (r_f p).Coprime ((de.1 * s_base p) * k₁') ∧ (de.1 * s_base p) * k₁' ≠ 0 then
              letI : NeZero ((de.1 * s_base p) * k₁') := ⟨hcop.2⟩
              (6 : ℂ) * (((K₁ : ℝ) * Real.sqrt (16 * R₀) : ℝ) : ℂ) *
                ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
                  (w_pξ ξ p *
                  dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
                  (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                  bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                  (dispPhiS ((k₁' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((k₁' : ℝ) / C_arg)) *
                    kloostermanSum ((de.1 * s_base p) * k₁') (((de.1 * de.2 * f₁ * j : ℕ) : ZMod ((de.1 * s_base p) * k₁')))
                      ((↑(ZMod.unitOfCoprime (r_f p) hcop.1)⁻¹ : ZMod ((de.1 * s_base p) * k₁')) *
                        (((s_j * s_a : ℤ) : ZMod ((de.1 * s_base p) * k₁')) *
                          ((2 ^ (v_a + v_f) * n : ℕ) : ZMod ((de.1 * s_base p) * k₁')))) /
                    ((((de.1 * s_base p) * k₁' : ℕ) : ℝ) * Real.sqrt (r_f p : ℝ))))
            else 0 := by
        intro k₁' hk₁' f₁ _ p hp
        have hk'1 : 1 ≤ k₁' := (Finset.mem_Icc.mp hk₁').1
        have hpP := (Finset.mem_filter.mp hp).1
        have hpr := hPairs p hpP
        have hmod_eq : (de.1 * k₁') * s_base p = (de.1 * s_base p) * k₁' := by ring
        dsimp only [G]
        by_cases hcop : (r_f p).Coprime ((de.1 * s_base p) * k₁') ∧ (de.1 * s_base p) * k₁' ≠ 0
        · have hcop' : (r_f p).Coprime ((de.1 * k₁') * s_base p) ∧ (de.1 * k₁') * s_base p ≠ 0 := by
            rwa [hmod_eq]
          rw [dite_eq_left hcop']
          have : NeZero ((de.1 * k₁') * s_base p) := ⟨hcop'.2⟩
          have : NeZero ((de.1 * s_base p) * k₁') := ⟨hcop.2⟩
          simp_rw [dite_eq_left hcop]
          -- Pull prefactors inside `∑ j, ∑ k_n, ∑ n` and swap `k_n` outside `j`!
          have hsw_j :
              (w_p p *
                ((((K₁ : ℝ) / ((de.1 * k₁' : ℕ) : ℝ) : ℝ) : ℂ) * dispPhiS (((de.1 * k₁' : ℕ) : ℝ) / (K₁ : ℝ))) *
                dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
                (((K₁ : ℝ) / (((de.1 * k₁') * s_base p : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
                  𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (((de.1 * k₁') * s_base p : ℕ) : ℝ)) *
                  dyadPart k_j (j : ℝ) *
                  ∑ k_n ∈ K_n, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
                    bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                    kloostermanSum ((de.1 * k₁') * s_base p) (((de.1 * de.2 * f₁ * j : ℕ) : ZMod ((de.1 * k₁') * s_base p)))
                      ((↑(ZMod.unitOfCoprime (r_f p) hcop'.1)⁻¹ : ZMod ((de.1 * k₁') * s_base p)) *
                        (((s_j * s_a : ℤ) : ZMod ((de.1 * k₁') * s_base p)) *
                          ((2 ^ (v_a + v_f) * n : ℕ) : ZMod ((de.1 * k₁') * s_base p))))) =
              ∑ k_n ∈ K_n, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
                ((3 / 2 : ℂ) * (w_p p * (((Real.sqrt (r_f p : ℝ) / Real.sqrt (16 * R₀)) *
                    ((2 / 3 : ℝ) * ((s_base p : ℝ) / S_ref)) : ℝ) : ℂ)) *
                  dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
                  bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                  (((K₁ : ℝ) * Real.sqrt (16 * R₀) : ℝ) : ℂ) *
                  (kloostermanSum ((de.1 * s_base p) * k₁') (((de.1 * de.2 * f₁ * j : ℕ) : ZMod ((de.1 * s_base p) * k₁')))
                      ((↑(ZMod.unitOfCoprime (r_f p) hcop.1)⁻¹ : ZMod ((de.1 * s_base p) * k₁')) *
                        (((s_j * s_a : ℤ) : ZMod ((de.1 * s_base p) * k₁')) *
                          ((2 ^ (v_a + v_f) * n : ℕ) : ZMod ((de.1 * s_base p) * k₁')))) /
                    ((((de.1 * s_base p) * k₁' : ℕ) : ℝ) * Real.sqrt (r_f p : ℝ)))) *
                ((((C_arg / (k₁' : ℝ)) * (S_ref / (s_base p : ℝ)) : ℝ) : ℂ) * dispPhiS ((k₁' : ℝ) / C_arg) *
                  𝓕 (dispPhiS : ℝ → ℂ) ((s_j : ℝ) * (j : ℝ) * C_arg / ((k₁' * s_base p : ℕ) : ℝ)) * dyadPart k_j (j : ℝ)) := by
            rw [Finset.mul_sum]
            have h1 : ∀ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
                (w_p p *
                  ((((K₁ : ℝ) / ((de.1 * k₁' : ℕ) : ℝ) : ℝ) : ℂ) * dispPhiS (((de.1 * k₁' : ℕ) : ℝ) / (K₁ : ℝ))) *
                  dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
                  (((K₁ : ℝ) / (((de.1 * k₁') * s_base p : ℕ) : ℝ) : ℝ) : ℂ) *
                  (𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (((de.1 * k₁') * s_base p : ℕ) : ℝ)) *
                    dyadPart k_j (j : ℝ) *
                    ∑ k_n ∈ K_n, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
                      bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                      kloostermanSum ((de.1 * k₁') * s_base p) (((de.1 * de.2 * f₁ * j : ℕ) : ZMod ((de.1 * k₁') * s_base p)))
                        ((↑(ZMod.unitOfCoprime (r_f p) hcop'.1)⁻¹ : ZMod ((de.1 * k₁') * s_base p)) *
                          (((s_j * s_a : ℤ) : ZMod ((de.1 * k₁') * s_base p)) *
                            ((2 ^ (v_a + v_f) * n : ℕ) : ZMod ((de.1 * k₁') * s_base p)))))) =
                ∑ k_n ∈ K_n, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
                  ((3 / 2 : ℂ) * (w_p p * (((Real.sqrt (r_f p : ℝ) / Real.sqrt (16 * R₀)) *
                      ((2 / 3 : ℝ) * ((s_base p : ℝ) / S_ref)) : ℝ) : ℂ)) *
                    dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
                    bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                    (((K₁ : ℝ) * Real.sqrt (16 * R₀) : ℝ) : ℂ) *
                    (kloostermanSum ((de.1 * s_base p) * k₁') (((de.1 * de.2 * f₁ * j : ℕ) : ZMod ((de.1 * s_base p) * k₁')))
                        ((↑(ZMod.unitOfCoprime (r_f p) hcop.1)⁻¹ : ZMod ((de.1 * s_base p) * k₁')) *
                          (((s_j * s_a : ℤ) : ZMod ((de.1 * s_base p) * k₁')) *
                            ((2 ^ (v_a + v_f) * n : ℕ) : ZMod ((de.1 * s_base p) * k₁')))) /
                      ((((de.1 * s_base p) * k₁' : ℕ) : ℝ) * Real.sqrt (r_f p : ℝ)))) *
                  ((((C_arg / (k₁' : ℝ)) * (S_ref / (s_base p : ℝ)) : ℝ) : ℂ) * dispPhiS ((k₁' : ℝ) / C_arg) *
                    𝓕 (dispPhiS : ℝ → ℂ) ((s_j : ℝ) * (j : ℝ) * C_arg / ((k₁' * s_base p : ℕ) : ℝ)) * dyadPart k_j (j : ℝ)) := by
              intro j _
              simp_rw [← mul_assoc, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k_n _ => Finset.sum_congr rfl fun n _ => ?_
              have hkl_eq := kloostermanSum_eq_of_mod_eq (r := r_f p) (m := de.1 * de.2 * f₁ * j)
                (n := 2 ^ (v_a + v_f) * n) (ε := s_j * s_a) hmod_eq hcop' hcop
              have harg_F : ((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (((de.1 * k₁') * s_base p : ℕ) : ℝ) =
                  (s_j : ℝ) * (j : ℝ) * C_arg / ((k₁' * s_base p : ℕ) : ℝ) := by
                unfold C_arg; push_cast; field_simp [hd1_pos.ne']
              have hrat_c : ((de.1 * k₁' : ℕ) : ℝ) / (K₁ : ℝ) = (k₁' : ℝ) / C_arg := by
                unfold C_arg; push_cast; field_simp [hd1_pos.ne', hK₁_pos.ne']
              have hsr1 : Real.sqrt (r_f p : ℝ) ≠ 0 :=
                (Real.sqrt_pos.mpr (lt_of_lt_of_le hR₀_pos hpr.2.2.2.2.2.2.2.2.2.1)).ne'
              have hsr2 : Real.sqrt (16 * R₀) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
              have hs_ne : (s_base p : ℝ) ≠ 0 := (lt_of_lt_of_le hSref_pos hpr.2.2.2.2.2.2.2.2.2.2.2.1).ne'
              have hmod_ne : (((de.1 * s_base p) * k₁' : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hcop.2
              have hreal_sc :
                  ((K₁ : ℝ) / ((de.1 * k₁' : ℕ) : ℝ)) * ((K₁ : ℝ) / (((de.1 * k₁') * s_base p : ℕ) : ℝ)) =
                  (3 / 2 : ℝ) * ((Real.sqrt (r_f p : ℝ) / Real.sqrt (16 * R₀)) * ((2 / 3 : ℝ) * ((s_base p : ℝ) / S_ref))) *
                    ((K₁ : ℝ) * Real.sqrt (16 * R₀)) *
                    (1 / ((((de.1 * s_base p) * k₁' : ℕ) : ℝ) * Real.sqrt (r_f p : ℝ))) *
                    ((C_arg / (k₁' : ℝ)) * (S_ref / (s_base p : ℝ))) := by
                rw [hmod_eq]; unfold C_arg; push_cast at hmod_ne ⊢
                field_simp [hd1_pos.ne', hK₁_pos.ne', hsr1, hsr2, hs_ne, hSref_pos.ne', hmod_ne,
                  (show (k₁' : ℝ) ≠ 0 by positivity)]
              have hC_sc :
                  (((K₁ : ℝ) / ((de.1 * k₁' : ℕ) : ℝ) : ℝ) : ℂ) * (((K₁ : ℝ) / (((de.1 * k₁') * s_base p : ℕ) : ℝ) : ℝ) : ℂ) =
                  (3 / 2 : ℂ) * (((Real.sqrt (r_f p : ℝ) / Real.sqrt (16 * R₀)) *
                      ((2 / 3 : ℝ) * ((s_base p : ℝ) / S_ref)) : ℝ) : ℂ) *
                    (((K₁ : ℝ) * Real.sqrt (16 * R₀) : ℝ) : ℂ) *
                    ((1 : ℂ) / ((((de.1 * s_base p) * k₁' : ℕ) : ℝ) * Real.sqrt (r_f p : ℝ))) *
                    (((C_arg / (k₁' : ℝ)) * (S_ref / (s_base p : ℝ)) : ℝ) : ℂ) := by
                have h := congrArg (Complex.ofReal) hreal_sc
                push_cast at h ⊢; exact h
              have hkl_eq' : kloostermanSum ((de.1 * k₁') * s_base p)
                    (((de.1 * de.2 * f₁ * j : ℕ) : ZMod ((de.1 * k₁') * s_base p)))
                    ((↑(ZMod.unitOfCoprime (r_f p) hcop'.1)⁻¹ : ZMod ((de.1 * k₁') * s_base p)) *
                      ((s_j * s_a : ℤ) : ZMod ((de.1 * k₁') * s_base p)) *
                      ((2 ^ (v_a + v_f) * n : ℕ) : ZMod ((de.1 * k₁') * s_base p))) =
                  kloostermanSum ((de.1 * s_base p) * k₁')
                    (((de.1 * de.2 * f₁ * j : ℕ) : ZMod ((de.1 * s_base p) * k₁')))
                    ((↑(ZMod.unitOfCoprime (r_f p) hcop.1)⁻¹ : ZMod ((de.1 * s_base p) * k₁')) *
                      ((s_j * s_a : ℤ) : ZMod ((de.1 * s_base p) * k₁')) *
                      ((2 ^ (v_a + v_f) * n : ℕ) : ZMod ((de.1 * s_base p) * k₁'))) := by
                simpa only [mul_assoc] using hkl_eq
              rw [hkl_eq', harg_F, hrat_c]
              calc _ = ((((K₁ : ℝ) / ((de.1 * k₁' : ℕ) : ℝ) : ℝ) : ℂ) * (((K₁ : ℝ) / (((de.1 * k₁') * s_base p : ℕ) : ℝ) : ℝ) : ℂ)) *
                    (w_p p * dispPhiS ((k₁' : ℝ) / C_arg) * dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
                      𝓕 (dispPhiS : ℝ → ℂ) ((s_j : ℝ) * (j : ℝ) * C_arg / ((k₁' * s_base p : ℕ) : ℝ)) *
                      dyadPart k_j (j : ℝ) *
                      bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                      kloostermanSum ((de.1 * s_base p) * k₁') (((de.1 * de.2 * f₁ * j : ℕ) : ZMod ((de.1 * s_base p) * k₁')))
                        ((↑(ZMod.unitOfCoprime (r_f p) hcop.1)⁻¹ : ZMod ((de.1 * s_base p) * k₁')) *
                          ((s_j * s_a : ℤ) : ZMod ((de.1 * s_base p) * k₁')) *
                          ((2 ^ (v_a + v_f) * n : ℕ) : ZMod ((de.1 * s_base p) * k₁')))) := by ring
                _ = _ := by rw [hC_sc]; ring
            rw [Finset.sum_congr rfl h1]; exact Finset.sum_comm
          rw [hsw_j]
          refine Finset.sum_congr rfl fun k_n _ => Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun n _ => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hm := mellinSep_j_c_s_identity (A_scale := C_arg) (C_s := C_arg) (S_ref := S_ref)
            (k_j := k_j) (j := j) (c := k₁') (s := s_base p) (ε_j := (s_j : ℝ))
            hCarg_pos hSref_pos hj1 hk'1 hpr.2.2.2.2.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hy_eq : (s_j : ℝ) * (4 * M_j * C_arg / (C_arg * S_ref)) = y_j := by
            unfold y_j; field_simp [hCarg_pos.ne', hSref_pos.ne']
          dsimp only at hm; rw [hy_eq] at hm
          rw [hm, ← mul_assoc, ← integral_const_mul, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          dsimp only [w_pξ, y_j, M_j]; rw [neg_neg]; ring
        · have hcop' : ¬ ((r_f p).Coprime ((de.1 * k₁') * s_base p) ∧ (de.1 * k₁') * s_base p ≠ 0) := by
            rwa [hmod_eq]
          rw [dite_eq_right hcop']
          exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => dite_eq_right hcop).symm
      rw [Finset.sum_congr rfl fun k₁' hk₁' => Finset.sum_congr rfl fun f₁ hf₁ =>
        Finset.sum_congr rfl fun p hp => hterm_mellin k₁' hk₁' f₁ hf₁ p hp]
      let T (k_n : ℕ) (p : ℕ × ℕ) (f₁ j n k₁' : ℕ) : ℂ :=
        if hcop : (r_f p).Coprime ((de.1 * s_base p) * k₁') ∧ (de.1 * s_base p) * k₁' ≠ 0 then
          letI : NeZero ((de.1 * s_base p) * k₁') := ⟨hcop.2⟩
          (6 : ℂ) * (((K₁ : ℝ) * Real.sqrt (16 * R₀) : ℝ) : ℂ) *
            ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
              (w_pξ ξ p *
              dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
              (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
              bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
              (dispPhiS ((k₁' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((k₁' : ℝ) / C_arg)) *
                kloostermanSum ((de.1 * s_base p) * k₁') (((de.1 * de.2 * f₁ * j : ℕ) : ZMod ((de.1 * s_base p) * k₁')))
                  ((↑(ZMod.unitOfCoprime (r_f p) hcop.1)⁻¹ : ZMod ((de.1 * s_base p) * k₁')) *
                    (((s_j * s_a : ℤ) : ZMod ((de.1 * s_base p) * k₁')) *
                      ((2 ^ (v_a + v_f) * n : ℕ) : ZMod ((de.1 * s_base p) * k₁')))) /
                ((((de.1 * s_base p) * k₁' : ℕ) : ℝ) * Real.sqrt (r_f p : ℝ))))
        else 0
      change (∑ k₁' ∈ Finset.Icc 1 ⌊3 * C_arg⌋₊, ∑ f₁ ∈ F_odd, ∑ p ∈ Pairs_de,
        ∑ k_n ∈ K_n, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊, T k_n p f₁ j n k₁') =
        ∑ k_n ∈ K_n, ∑ p ∈ Pairs_de, ∑ f₁ ∈ F_odd, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
          ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊, ∑ k₁' ∈ Finset.Icc 1 ⌊3 * C_arg⌋₊, T k_n p f₁ j n k₁'
      have s1 : ∀ k₁' f₁, (∑ p ∈ Pairs_de, ∑ k_n ∈ K_n, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
          ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊, T k_n p f₁ j n k₁') =
          ∑ k_n ∈ K_n, ∑ p ∈ Pairs_de, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
            ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊, T k_n p f₁ j n k₁' := fun _ _ => Finset.sum_comm
      simp_rw [s1]
      have s2 : ∀ k₁', (∑ f₁ ∈ F_odd, ∑ k_n ∈ K_n, ∑ p ∈ Pairs_de,
          ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊, T k_n p f₁ j n k₁') =
          ∑ k_n ∈ K_n, ∑ p ∈ Pairs_de, ∑ f₁ ∈ F_odd,
            ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊, T k_n p f₁ j n k₁' := fun k₁' => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [s2]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hpull_kn]
    refine Finset.sum_congr rfl fun k_n _ => ?_
    -- Pull `(6 : ℂ) * (K₁ √(16 R₀))` and `∫ ξ` outside `(p, f₁, j, n, k₁')`!
    have hint_term : ∀ p ∈ Pairs_de, ∀ f₁ ∈ F_odd, ∀ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
        ∀ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊, ∀ k₁' ∈ Finset.Icc 1 ⌊3 * C_arg⌋₊,
          Integrable (fun ξ : ℝ =>
            if hcop : (r_f p).Coprime ((de.1 * s_base p) * k₁') ∧ (de.1 * s_base p) * k₁' ≠ 0 then
              letI : NeZero ((de.1 * s_base p) * k₁') := ⟨hcop.2⟩
              𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
                (w_pξ ξ p *
                dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
                (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                (dispPhiS ((k₁' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((k₁' : ℝ) / C_arg)) *
                  kloostermanSum ((de.1 * s_base p) * k₁') (((de.1 * de.2 * f₁ * j : ℕ) : ZMod ((de.1 * s_base p) * k₁')))
                    ((↑(ZMod.unitOfCoprime (r_f p) hcop.1)⁻¹ : ZMod ((de.1 * s_base p) * k₁')) *
                      (((s_j * s_a : ℤ) : ZMod ((de.1 * s_base p) * k₁')) *
                        ((2 ^ (v_a + v_f) * n : ℕ) : ZMod ((de.1 * s_base p) * k₁')))) /
                  ((((de.1 * s_base p) * k₁' : ℕ) : ℝ) * Real.sqrt (r_f p : ℝ))))
            else 0) := by
      intro p _ f₁ _ j _ n _ k₁' _
      by_cases hcop : (r_f p).Coprime ((de.1 * s_base p) * k₁') ∧ (de.1 * s_base p) * k₁' ≠ 0
      · simp_rw [dite_eq_left hcop]
        have : NeZero ((de.1 * s_base p) * k₁') := ⟨hcop.2⟩
        let constA : ℂ :=
          w_p p * (((Real.sqrt (r_f p : ℝ) / Real.sqrt (16 * R₀)) *
            ((2 / 3 : ℝ) * ((s_base p : ℝ) / S_ref)) : ℝ) : ℂ) *
          dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') * dyadPartInv k_j (j : ℝ) *
          bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
          (dispPhiS ((k₁' : ℝ) / C_arg) *
            kloostermanSum ((de.1 * s_base p) * k₁') (((de.1 * de.2 * f₁ * j : ℕ) : ZMod ((de.1 * s_base p) * k₁')))
              ((↑(ZMod.unitOfCoprime (r_f p) hcop.1)⁻¹ : ZMod ((de.1 * s_base p) * k₁')) *
                (((s_j * s_a : ℤ) : ZMod ((de.1 * s_base p) * k₁')) *
                  ((2 ^ (v_a + v_f) * n : ℕ) : ZMod ((de.1 * s_base p) * k₁')))) /
            ((((de.1 * s_base p) * k₁' : ℕ) : ℝ) * Real.sqrt (r_f p : ℝ)))
        have hcont : Continuous (fun ξ : ℝ =>
            𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
              (w_pξ ξ p *
              dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
              (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
              bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
              (dispPhiS ((k₁' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((k₁' : ℝ) / C_arg)) *
                kloostermanSum ((de.1 * s_base p) * k₁') (((de.1 * de.2 * f₁ * j : ℕ) : ZMod ((de.1 * s_base p) * k₁')))
                  ((↑(ZMod.unitOfCoprime (r_f p) hcop.1)⁻¹ : ZMod ((de.1 * s_base p) * k₁')) *
                    (((s_j * s_a : ℤ) : ZMod ((de.1 * s_base p) * k₁')) *
                      ((2 ^ (v_a + v_f) * n : ℕ) : ZMod ((de.1 * s_base p) * k₁')))) /
                ((((de.1 * s_base p) * k₁' : ℕ) : ℝ) * Real.sqrt (r_f p : ℝ))))) := by
          have hcF : Continuous (fun ξ : ℝ => 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ) := by
            have heq : (fun ξ : ℝ => 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ) = (𝓕 (mellinSepInvS32 y_j) : 𝓢(ℝ, ℂ)) :=
              funext fun ξ => (SchwartzMap.fourier_coe (mellinSepInvS32 y_j)).symm ▸ rfl
            rw [heq]; exact (𝓕 (mellinSepInvS32 y_j)).continuous
          have hc1 : Continuous (fun ξ : ℝ => crossCuspExp (ξ * Real.log 4)) := by unfold crossCuspExp; fun_prop
          have hc_w : Continuous (fun ξ : ℝ => w_pξ ξ p) := by unfold w_pξ crossCuspExp; fun_prop
          have hc2 : Continuous (fun ξ : ℝ => crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) := by unfold crossCuspExp; fun_prop
          have hc3 : Continuous (fun ξ : ℝ => crossCuspExp (-(-ξ) * Real.log ((k₁' : ℝ) / C_arg))) := by unfold crossCuspExp; fun_prop
          exact (hcF.mul hc1).mul ((((hc_w.mul continuous_const).mul (continuous_const.mul hc2)).mul continuous_const).mul
            (((continuous_const.mul hc3).mul continuous_const).div_const _))
        refine (integrable_inv_one_add_sq.const_mul (2 * C_sep2 * ‖constA‖)).mono' hcont.aestronglyMeasurable
          (Eventually.of_forall fun ξ => ?_)
        have heq_norm :
            ‖𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
              (w_pξ ξ p *
              dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
              (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
              bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
              (dispPhiS ((k₁' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((k₁' : ℝ) / C_arg)) *
                kloostermanSum ((de.1 * s_base p) * k₁') (((de.1 * de.2 * f₁ * j : ℕ) : ZMod ((de.1 * s_base p) * k₁')))
                  ((↑(ZMod.unitOfCoprime (r_f p) hcop.1)⁻¹ : ZMod ((de.1 * s_base p) * k₁')) *
                    (((s_j * s_a : ℤ) : ZMod ((de.1 * s_base p) * k₁')) *
                      ((2 ^ (v_a + v_f) * n : ℕ) : ZMod ((de.1 * s_base p) * k₁')))) /
                ((((de.1 * s_base p) * k₁' : ℕ) : ℝ) * Real.sqrt (r_f p : ℝ))))‖ =
            ‖𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ‖ * ‖constA‖ := by
          have hmul :
              𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
                (w_pξ ξ p *
                dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
                (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                (dispPhiS ((k₁' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((k₁' : ℝ) / C_arg)) *
                  kloostermanSum ((de.1 * s_base p) * k₁') (((de.1 * de.2 * f₁ * j : ℕ) : ZMod ((de.1 * s_base p) * k₁')))
                    ((↑(ZMod.unitOfCoprime (r_f p) hcop.1)⁻¹ : ZMod ((de.1 * s_base p) * k₁')) *
                      (((s_j * s_a : ℤ) : ZMod ((de.1 * s_base p) * k₁')) *
                        ((2 ^ (v_a + v_f) * n : ℕ) : ZMod ((de.1 * s_base p) * k₁')))) /
                  ((((de.1 * s_base p) * k₁' : ℕ) : ℝ) * Real.sqrt (r_f p : ℝ)))) =
              𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * constA *
                (crossCuspExp (ξ * Real.log 4) * crossCuspExp (ξ * Real.log ((s_base p : ℝ) / S_ref)) *
                  crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j)) *
                  crossCuspExp (-(-ξ) * Real.log ((k₁' : ℝ) / C_arg))) := by
            dsimp only [w_pξ, constA]; ring
          have hcr : ‖crossCuspExp (ξ * Real.log 4) * crossCuspExp (ξ * Real.log ((s_base p : ℝ) / S_ref)) *
              crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j)) *
              crossCuspExp (-(-ξ) * Real.log ((k₁' : ℝ) / C_arg))‖ = 1 := by
            rw [norm_mul, norm_mul, norm_mul, crossCuspExp_norm, crossCuspExp_norm, crossCuspExp_norm,
              crossCuspExp_norm, mul_one, mul_one, mul_one]
          rw [hmul, norm_mul, norm_mul, hcr, mul_one]
        rw [heq_norm]
        have hsq : 1 + ξ ^ 2 ≤ 2 * (1 + |ξ|) ^ 2 := by
          have := sq_abs ξ; nlinarith only [this, abs_nonneg ξ]
        have h1 : ‖𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ‖ ≤ 2 * C_sep2 * (1 + ξ ^ 2)⁻¹ := by
          calc _ ≤ C_sep2 / (1 + |ξ|) ^ 2 := hSep2 y_j ξ
            _ ≤ C_sep2 / ((1 + ξ ^ 2) / 2) := div_le_div_of_nonneg_left hCsep2_pos.le (by positivity) (by linarith only [hsq])
            _ = 2 * C_sep2 * (1 + ξ ^ 2)⁻¹ := by rw [div_div_eq_mul_div, div_eq_mul_inv]; ring
        calc _ ≤ (2 * C_sep2 * (1 + ξ ^ 2)⁻¹) * ‖constA‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = 2 * C_sep2 * ‖constA‖ * (1 + ξ ^ 2)⁻¹ := by ring
      · simp_rw [dite_eq_right hcop]; exact integrable_zero _ _ _
    have hpull_c : ∀ p ∈ Pairs_de, ∀ f₁ ∈ F_odd, ∀ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
        ∀ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
          (∑ k₁' ∈ Finset.Icc 1 ⌊3 * C_arg⌋₊,
            if hcop : (r_f p).Coprime ((de.1 * s_base p) * k₁') ∧ (de.1 * s_base p) * k₁' ≠ 0 then
              letI : NeZero ((de.1 * s_base p) * k₁') := ⟨hcop.2⟩
              (6 : ℂ) * (((K₁ : ℝ) * Real.sqrt (16 * R₀) : ℝ) : ℂ) *
                ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
                  (w_pξ ξ p *
                  dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
                  (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                  bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                  (dispPhiS ((k₁' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((k₁' : ℝ) / C_arg)) *
                    kloostermanSum ((de.1 * s_base p) * k₁') (((de.1 * de.2 * f₁ * j : ℕ) : ZMod ((de.1 * s_base p) * k₁')))
                      ((↑(ZMod.unitOfCoprime (r_f p) hcop.1)⁻¹ : ZMod ((de.1 * s_base p) * k₁')) *
                        (((s_j * s_a : ℤ) : ZMod ((de.1 * s_base p) * k₁')) *
                          ((2 ^ (v_a + v_f) * n : ℕ) : ZMod ((de.1 * s_base p) * k₁')))) /
                    ((((de.1 * s_base p) * k₁' : ℕ) : ℝ) * Real.sqrt (r_f p : ℝ))))
            else 0) =
          (6 : ℂ) * (((K₁ : ℝ) * Real.sqrt (16 * R₀) : ℝ) : ℂ) *
            ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
              (w_pξ ξ p *
              dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
              (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
              bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
              geomDisp (r_f p) (de.1 * s_base p) (s_j * s_a) C_arg (-ξ) ((de.1 * de.2) * f₁ * j) (2 ^ (v_a + v_f) * n)) := by
      intro p hp f₁ hf₁ j hj n hn
      have h1 : ∀ k₁' ∈ Finset.Icc 1 ⌊3 * C_arg⌋₊,
          (if hcop : (r_f p).Coprime ((de.1 * s_base p) * k₁') ∧ (de.1 * s_base p) * k₁' ≠ 0 then
            letI : NeZero ((de.1 * s_base p) * k₁') := ⟨hcop.2⟩
            (6 : ℂ) * (((K₁ : ℝ) * Real.sqrt (16 * R₀) : ℝ) : ℂ) *
              ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
                (w_pξ ξ p *
                dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
                (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                (dispPhiS ((k₁' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((k₁' : ℝ) / C_arg)) *
                  kloostermanSum ((de.1 * s_base p) * k₁') (((de.1 * de.2 * f₁ * j : ℕ) : ZMod ((de.1 * s_base p) * k₁')))
                    ((↑(ZMod.unitOfCoprime (r_f p) hcop.1)⁻¹ : ZMod ((de.1 * s_base p) * k₁')) *
                      (((s_j * s_a : ℤ) : ZMod ((de.1 * s_base p) * k₁')) *
                        ((2 ^ (v_a + v_f) * n : ℕ) : ZMod ((de.1 * s_base p) * k₁')))) /
                  ((((de.1 * s_base p) * k₁' : ℕ) : ℝ) * Real.sqrt (r_f p : ℝ))))
          else 0) =
          (6 : ℂ) * (((K₁ : ℝ) * Real.sqrt (16 * R₀) : ℝ) : ℂ) *
            ∫ ξ : ℝ, if hcop : (r_f p).Coprime ((de.1 * s_base p) * k₁') ∧ (de.1 * s_base p) * k₁' ≠ 0 then
              letI : NeZero ((de.1 * s_base p) * k₁') := ⟨hcop.2⟩
              𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
                (w_pξ ξ p *
                dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
                (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                (dispPhiS ((k₁' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((k₁' : ℝ) / C_arg)) *
                  kloostermanSum ((de.1 * s_base p) * k₁') (((de.1 * de.2 * f₁ * j : ℕ) : ZMod ((de.1 * s_base p) * k₁')))
                    ((↑(ZMod.unitOfCoprime (r_f p) hcop.1)⁻¹ : ZMod ((de.1 * s_base p) * k₁')) *
                      (((s_j * s_a : ℤ) : ZMod ((de.1 * s_base p) * k₁')) *
                        ((2 ^ (v_a + v_f) * n : ℕ) : ZMod ((de.1 * s_base p) * k₁')))) /
                  ((((de.1 * s_base p) * k₁' : ℕ) : ℝ) * Real.sqrt (r_f p : ℝ))))
            else 0 := fun k₁' _ => by
        by_cases hcop : (r_f p).Coprime ((de.1 * s_base p) * k₁') ∧ (de.1 * s_base p) * k₁' ≠ 0
        · simp_rw [dite_eq_left hcop]
        · simp_rw [dite_eq_right hcop, integral_zero, mul_zero]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum,
        ← integral_finset_sum_E _ (fun k₁' hk₁' => hint_term p hp f₁ hf₁ j hj n hn k₁' hk₁')]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      unfold geomDisp; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁' _ => ?_
      by_cases hcop : (r_f p).Coprime ((de.1 * s_base p) * k₁') ∧ (de.1 * s_base p) * k₁' ≠ 0
      · rw [dite_eq_left hcop, dite_eq_left hcop]; simp only [Complex.ofReal_mul]
      · rw [dite_eq_right hcop, dite_eq_right hcop, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun f₁ hf₁ =>
      Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun n hn => hpull_c p hp f₁ hf₁ j hj n hn]
    have hint_p : ∀ p ∈ Pairs_de, ∀ f₁ ∈ F_odd, ∀ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
        ∀ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
          Integrable (fun ξ : ℝ =>
            𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
              (w_pξ ξ p *
              dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
              (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
              bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
              geomDisp (r_f p) (de.1 * s_base p) (s_j * s_a) C_arg (-ξ) ((de.1 * de.2) * f₁ * j) (2 ^ (v_a + v_f) * n))) := by
      intro p hp f₁ hf₁ j hj n hn
      have heq : (fun ξ : ℝ =>
          𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
            (w_pξ ξ p *
            dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
            (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
            bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
            geomDisp (r_f p) (de.1 * s_base p) (s_j * s_a) C_arg (-ξ) ((de.1 * de.2) * f₁ * j) (2 ^ (v_a + v_f) * n))) =
          fun ξ => ∑ k₁' ∈ Finset.Icc 1 ⌊3 * C_arg⌋₊,
            if hcop : (r_f p).Coprime ((de.1 * s_base p) * k₁') ∧ (de.1 * s_base p) * k₁' ≠ 0 then
              letI : NeZero ((de.1 * s_base p) * k₁') := ⟨hcop.2⟩
              𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
                (w_pξ ξ p *
                dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
                (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                (dispPhiS ((k₁' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((k₁' : ℝ) / C_arg)) *
                  kloostermanSum ((de.1 * s_base p) * k₁') (((de.1 * de.2 * f₁ * j : ℕ) : ZMod ((de.1 * s_base p) * k₁')))
                    ((↑(ZMod.unitOfCoprime (r_f p) hcop.1)⁻¹ : ZMod ((de.1 * s_base p) * k₁')) *
                      (((s_j * s_a : ℤ) : ZMod ((de.1 * s_base p) * k₁')) *
                        ((2 ^ (v_a + v_f) * n : ℕ) : ZMod ((de.1 * s_base p) * k₁')))) /
                  ((((de.1 * s_base p) * k₁' : ℕ) : ℝ) * Real.sqrt (r_f p : ℝ))))
            else 0 := by
        funext ξ; unfold geomDisp; simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₁' _ => ?_
        by_cases hcop : (r_f p).Coprime ((de.1 * s_base p) * k₁') ∧ (de.1 * s_base p) * k₁' ≠ 0
        · rw [dite_eq_left hcop, dite_eq_left hcop]; simp only [Complex.ofReal_mul]
        · rw [dite_eq_right hcop, dite_eq_right hcop, mul_zero, mul_zero]
      rw [heq]
      exact integrable_finset_sum_E _ (fun k₁' hk₁' => hint_term p hp f₁ hf₁ j hj n hn k₁' hk₁')
    simp_rw [← Finset.mul_sum]
    congr 1
    have hswap_in : ∀ p ∈ Pairs_de,
        (∑ f₁ ∈ F_odd, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
          ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
            (w_pξ ξ p *
            dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
            (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
            bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
            geomDisp (r_f p) (de.1 * s_base p) (s_j * s_a) C_arg (-ξ) ((de.1 * de.2) * f₁ * j) (2 ^ (v_a + v_f) * n))) =
        ∫ ξ : ℝ, ∑ f₁ ∈ F_odd, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
          𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
            (w_pξ ξ p *
            dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
            (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
            bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
            geomDisp (r_f p) (de.1 * s_base p) (s_j * s_a) C_arg (-ξ) ((de.1 * de.2) * f₁ * j) (2 ^ (v_a + v_f) * n)) := by
      intro p hp
      rw [integral_finset_sum_E _ fun f₁ hf₁ => integrable_finset_sum_E _ fun j hj =>
        integrable_finset_sum_E _ fun n hn => hint_p p hp f₁ hf₁ j hj n hn]
      refine Finset.sum_congr rfl fun f₁ hf₁ => ?_
      rw [integral_finset_sum_E _ fun j hj => integrable_finset_sum_E _ fun n hn => hint_p p hp f₁ hf₁ j hj n hn]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact (integral_finset_sum_E _ fun n hn => hint_p p hp f₁ hf₁ j hj n hn).symm
    rw [Finset.sum_congr rfl hswap_in]
    rw [← integral_finset_sum_E _ fun p hp => integrable_finset_sum_E _ fun f₁ hf₁ =>
      integrable_finset_sum_E _ fun j hj => integrable_finset_sum_E _ fun n hn => hint_p p hp f₁ hf₁ j hj n hn]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f₁ _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => ?_
    dsimp only [w_pξ]; ring
  rw [hdecomp]
  -- Step 3: Cardinality & harmonic sum bounds (`K_n`, `∑ 1/d₁`, `∑ 1/e_s`) and `case2A_kuz_shell_bound`!
  have hKn_card : (K_n.card : ℝ) ≤ 20 * Real.log (X : ℝ) := by
    have h1 : K_n.card ≤ Nat.log 2 (16 * a_odd * ⌊2 * B⌋₊ * U₀ + 1) + 2 :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have harg_le : (16 * a_odd * ⌊2 * B⌋₊ * U₀ + 1 : ℝ) ≤ (X : ℝ) ^ (8 : ℕ) := by
      have ha_leX : (a_odd : ℝ) ≤ (X : ℝ) := by
        have h1a : (a_odd : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast haodd_le
        have h2a : (1024 * (a.natAbs : ℝ) + 1024 : ℝ) ≤ (X : ℝ) := by nlinarith only [hX_a, hX1]
        linarith only [h1a, h2a]
      have hD_leX : (D₁ : ℝ) ≤ (X : ℝ) := by
        have hK_leX : K₁ ≤ X := hK.trans ((Nat.le_mul_of_pos_left K₂ (by omega : 0 < M₂)).trans hMK_hi)
        have hD2_leK : D₂ ≤ K₁ := by
          have hX1e : (1 : ℝ) ≤ (X : ℝ) ^ (ε / 10) := Real.one_le_rpow hX1 (by positivity)
          have hle : (D₂ : ℝ) ≤ (K₁ : ℝ) := hD_hi.trans (div_le_self (Nat.cast_nonneg _) hX1e)
          exact_mod_cast hle
        exact_mod_cast (hD.trans (hD2_leK.trans hK_leX))
      have hR_leX : (R₁ : ℝ) ≤ (X : ℝ) := by
        have h1r : ((D₁ * R₁ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) :=
          (by exact_mod_cast Nat.mul_le_mul hD hR : ((D₁ * R₁ : ℕ) : ℝ) ≤ ((D₂ * R₂ : ℕ) : ℝ)).trans hDR_hi
        have h2r : 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) ≤ (X : ℝ) := by
          refine rpow_le_of_log_le (by positivity) hXpos ?_
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hXpos]
          have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
          nlinarith only [hlog2, hlX_2000, hε]
        have hR1_le : (R₁ : ℝ) ≤ ((D₁ * R₁ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left R₁ hD₁
        exact hR1_le.trans (h1r.trans h2r)
      have hB_le : B ≤ 16 * (X : ℝ) ^ (4 : ℕ) := by
        have hXe : (X : ℝ) ^ (ε / 200) ≤ (X : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε, hε_le])).trans_eq (Real.rpow_one _)
        have hdiv : (D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ)) ≤ (X : ℝ) ^ (3 : ℕ) := by
          refine (div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos hg1 hM₁)).trans ?_
          calc (D₁ : ℝ) * (R₁ : ℝ) ^ 2 ≤ (X : ℝ) * (X : ℝ) ^ 2 := by gcongr
            _ = (X : ℝ) ^ (3 : ℕ) := by ring
        calc B ≤ 16 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ))) * (X : ℝ) ^ (ε / 200) := hB_hi
          _ ≤ 16 * (X : ℝ) ^ (3 : ℕ) * (X : ℝ) := by gcongr
          _ = 16 * (X : ℝ) ^ (4 : ℕ) := by ring
      have hU_le : (U₀ : ℝ) ≤ 16 * (X : ℝ) ^ (2 : ℕ) := by
        refine hU_hi.trans ?_
        have hden : (1 : ℝ) ≤ (g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ) := by
          have : 1 ≤ g * g * d₀ * g₁ * g₂ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg1 hg1) hd01) hg1_1) hg2_1
          exact_mod_cast (by simpa [sq, mul_assoc] using this : 1 ≤ g ^ 2 * d₀ * g₁ * g₂)
        have hdiv : (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ)) ≤ (X : ℝ) ^ (2 : ℕ) :=
          (div_le_self (by positivity) hden).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_leX 2)
        calc 16 * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))
            = 16 * ((R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))) := by ring
          _ ≤ 16 * (X : ℝ) ^ (2 : ℕ) := by gcongr
      have hflB : (⌊2 * B⌋₊ : ℝ) ≤ 32 * (X : ℝ) ^ (4 : ℕ) :=
        (Nat.floor_le (by positivity)).trans (by linarith only [hB_le])
      have hX_big : (10000 : ℝ) ≤ (X : ℝ) := by
        have : (1024 : ℝ) * 1 + 1024 ≤ 1024 * (a.natAbs : ℝ) + 1024 := by
          have : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast ha_pos
          linarith only [this]
        nlinarith only [hX_a, this]
      calc (16 * (a_odd : ℝ) * (⌊2 * B⌋₊ : ℝ) * (U₀ : ℝ) + 1)
          ≤ 16 * (X : ℝ) * (32 * (X : ℝ) ^ (4 : ℕ)) * (16 * (X : ℝ) ^ (2 : ℕ)) + (X : ℝ) ^ (7 : ℕ) := by
            have h1x : (1 : ℝ) ≤ (X : ℝ) ^ (7 : ℕ) := one_le_pow₀ hX1
            have hmul : 16 * (a_odd : ℝ) * (⌊2 * B⌋₊ : ℝ) * (U₀ : ℝ) ≤
                16 * (X : ℝ) * (32 * (X : ℝ) ^ (4 : ℕ)) * (16 * (X : ℝ) ^ (2 : ℕ)) := by gcongr
            linarith only [hmul, h1x]
        _ = 8193 * (X : ℝ) ^ (7 : ℕ) := by ring
        _ ≤ (X : ℝ) * (X : ℝ) ^ (7 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hX_big]) (by positivity)
        _ = (X : ℝ) ^ (8 : ℕ) := by ring
    have hpow : (2 : ℝ) ^ Nat.log 2 (16 * a_odd * ⌊2 * B⌋₊ * U₀ + 1) ≤ (X : ℝ) ^ (8 : ℕ) :=
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) :
          (2 : ℝ) ^ Nat.log 2 (16 * a_odd * ⌊2 * B⌋₊ * U₀ + 1) ≤ ((16 * a_odd * ⌊2 * B⌋₊ * U₀ + 1 : ℕ) : ℝ)).trans
        (by push_cast; exact harg_le)
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg; push_cast at hlg
    have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hlog_bd : (Nat.log 2 (16 * a_odd * ⌊2 * B⌋₊ * U₀ + 1) : ℝ) ≤ 16 * Real.log (X : ℝ) := by
      nlinarith only [hlg, hln2, Nat.cast_nonneg (α := ℝ) (Nat.log 2 (16 * a_odd * ⌊2 * B⌋₊ * U₀ + 1))]
    have h1R : (K_n.card : ℝ) ≤ (Nat.log 2 (16 * a_odd * ⌊2 * B⌋₊ * U₀ + 1) : ℝ) + 2 := by exact_mod_cast h1
    linarith only [h1R, hlog_bd, hlX_2000]
  have hF_harm : ∑ d ∈ F_odd, (1 / (d : ℝ)) ≤ 4 * Real.log (X : ℝ) := by
    have hfl_ge1 : 1 ≤ ⌊2 * F'⌋₊ := Nat.le_floor (by push_cast; linarith only [hF'])
    have hsub : F_odd ⊆ Finset.Icc 1 ⌊2 * F'⌋₊ := Finset.filter_subset _ _
    have h1 : ∑ d ∈ F_odd, (1 / (d : ℝ)) ≤ 1 + Real.log (⌊2 * F'⌋₊ : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (sum_inv_Icc_le_one_add_log hfl_ge1)
    have h2F_le : (⌊2 * F'⌋₊ : ℝ) ≤ (X : ℝ) := by
      have hK_leX : (K₁ : ℝ) ≤ (X : ℝ) := by exact_mod_cast (hK.trans ((Nat.le_mul_of_pos_left K₂ (by omega : 0 < M₂)).trans hMK_hi))
      exact (Nat.floor_le (by positivity)).trans (h2F_le_K₁.trans hK_leX)
    have hlg : Real.log (⌊2 * F'⌋₊ : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log (by exact_mod_cast hfl_ge1) h2F_le
    linarith only [h1, hlg, hlX_2000]
  have hDE_harm : ∑ de ∈ DE_set, (1 / ((de.1 : ℝ) * (de.2 : ℝ))) ≤ 16 * (Real.log (X : ℝ)) ^ 2 := by
    have hsub : DE_set ⊆ F_odd ×ˢ F_odd := Finset.filter_subset _ _
    calc (∑ de ∈ DE_set, (1 / ((de.1 : ℝ) * (de.2 : ℝ))))
        ≤ ∑ de ∈ F_odd ×ˢ F_odd, (1 / ((de.1 : ℝ) * (de.2 : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (∑ d₁ ∈ F_odd, (1 / (d₁ : ℝ))) * (∑ e_s ∈ F_odd, (1 / (e_s : ℝ))) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e_s _ => by ring
      _ ≤ (4 * Real.log (X : ℝ)) * (4 * Real.log (X : ℝ)) :=
          mul_le_mul hF_harm hF_harm (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 16 * (Real.log (X : ℝ)) ^ 2 := by ring
  -- Per-`(de, k_n)` bound via `case2A_kuz_shell_bound`!
  have hper_de_kn : ∀ de ∈ DE_set, ∀ k_n ∈ K_n,
      ‖(6 : ℂ) * (((K₁ : ℝ) * Real.sqrt (16 * R₀) : ℝ) : ℂ) *
        ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
          (∑ p ∈ Pairs.filter (fun p => de.1.Coprime (r_f p) ∧ de.1.Coprime (s_base p) ∧ de.2 ∣ s_base p),
            (w_p p * (((Real.sqrt (r_f p : ℝ) / Real.sqrt (16 * R₀)) *
                ((2 / 3 : ℝ) * ((s_base p : ℝ) / S_ref)) : ℝ) : ℂ) *
              crossCuspExp (ξ * Real.log ((s_base p : ℝ) / S_ref))) *
            ∑ f₁ ∈ F_odd,
            ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
            ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
              dispPhiTightS (((de.1 * de.2 * f₁ : ℕ) : ℝ) / F') *
              (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
              bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
              geomDisp (r_f p) (de.1 * s_base p) (s_j * s_a) ((K₁ : ℝ) / (de.1 : ℝ)) (-ξ)
                ((de.1 * de.2) * f₁ * j) (2 ^ (v_a + v_f) * n))‖ ≤
      6 * C_c2a * Kw ^ 2 *
        (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))) *
        (X : ℝ) ^ (-(ε / 2)) * (1 / ((de.1 : ℝ) * (de.2 : ℝ))) := by
    intro de hde k_n hkn
    set Pairs_de := Pairs.filter (fun p => de.1.Coprime (r_f p) ∧ de.1.Coprime (s_base p) ∧ de.2 ∣ s_base p)
    by_cases hne : Pairs_de.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      obtain ⟨hdeP, hde_le⟩ := Finset.mem_filter.mp hde
      obtain ⟨hd1_m, hd2_m⟩ := Finset.mem_product.mp hdeP
      have hd1_1 : 1 ≤ de.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1_m).1).1
      have hd1_odd : Odd de.1 := (Finset.mem_filter.mp hd1_m).2
      have hd2_1 : 1 ≤ de.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd2_m).1).1
      have hd2_odd : Odd de.2 := (Finset.mem_filter.mp hd2_m).2
      have hde_2F : ((de.1 * de.2 : ℕ) : ℝ) ≤ 2 * F' :=
        (by exact_mod_cast hde_le : ((de.1 * de.2 : ℕ) : ℝ) ≤ (⌊2 * F'⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
      have hp₀P := (Finset.mem_filter.mp hp₀).1
      have hp₀_dvd : de.2 ∣ s_base p₀ := (Finset.mem_filter.mp hp₀).2.2.2
      have hp₀_s_pos : 1 ≤ s_base p₀ := by
        have : (1 : ℝ) ≤ (s_base p₀ : ℝ) := hS₀1.trans (hSref_lo.trans (hPairs p₀ hp₀P).2.2.2.2.2.2.2.2.2.2.2.1)
        exact_mod_cast this
      have hes_hi : (de.2 : ℝ) ≤ 16 * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) :=
        (by exact_mod_cast Nat.le_of_dvd hp₀_s_pos hp₀_dvd : (de.2 : ℝ) ≤ (s_base p₀ : ℝ)).trans
          (hPairs p₀ hp₀P).2.2.2.2.2.2.2.2.2.2.2.2.2
      have hN0_hi : (2 : ℝ) ^ k_n ≤ 16 * (a_odd : ℝ) * B * (U₀ : ℝ) := (Finset.mem_filter.mp hkn).2
      set S₀ : ℝ := (de.1 : ℝ) * S₀_base
      have hS₀_ge1 : 1 ≤ S₀ := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd1_1) hS₀1
      have hS₀_lo' : (de.1 : ℝ) * (R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) ≤ S₀ := by
        unfold S₀
        calc (de.1 : ℝ) * (R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))
            = (de.1 : ℝ) * ((R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))) := by ring
          _ ≤ (de.1 : ℝ) * S₀_base := mul_le_mul_of_nonneg_left hS₀_lo (Nat.cast_nonneg _)
      have hS₀_hi' : S₀ ≤ 16 * (de.1 : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) := by
        unfold S₀
        calc (de.1 : ℝ) * S₀_base ≤ (de.1 : ℝ) * (16 * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))) :=
              mul_le_mul_of_nonneg_left hS₀_hi (Nat.cast_nonneg _)
          _ = 16 * (de.1 : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) := by ring
      let w_pξ (ξ : ℝ) (p : ℕ × ℕ) : ℂ :=
        w_p p * (((Real.sqrt (r_f p : ℝ) / Real.sqrt (16 * R₀)) *
            ((2 / 3 : ℝ) * ((s_base p : ℝ) / S_ref)) : ℝ) : ℂ) *
          crossCuspExp (ξ * Real.log ((s_base p : ℝ) / S_ref))
      have hwp_cont : ∀ p ∈ Pairs_de, Continuous (fun ξ => w_pξ ξ p) := fun p _ => by
        unfold w_pξ crossCuspExp; fun_prop
      have hwp_bd : ∀ ξ, ∀ p ∈ Pairs_de, ‖w_pξ ξ p‖ ≤ 1 := fun ξ p hp => by
        have hpP := (Finset.mem_filter.mp hp).1
        have hpr := hPairs p hpP
        dsimp only [w_pξ]
        rw [norm_mul, norm_mul, crossCuspExp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        have h1 : Real.sqrt (r_f p : ℝ) / Real.sqrt (16 * R₀) ≤ 1 :=
          (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr (Real.sqrt_le_sqrt hpr.2.2.2.2.2.2.2.2.2.2.1)
        have h2 : (2 / 3 : ℝ) * ((s_base p : ℝ) / S_ref) ≤ 1 := by
          have hs_rat : (s_base p : ℝ) / S_ref ≤ (3 / 2 : ℝ) := (div_le_iff₀ hSref_pos).mpr hpr.2.2.2.2.2.2.2.2.2.2.2.2.1
          linarith only [hs_rat]
        have h12 : (Real.sqrt (r_f p : ℝ) / Real.sqrt (16 * R₀)) * ((2 / 3 : ℝ) * ((s_base p : ℝ) / S_ref)) ≤ 1 :=
          (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1)
        exact (mul_le_mul (hwp p hpP) h12 (by positivity) zero_le_one).trans_eq (one_mul 1)
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hbd := hC2a X hX_c2a M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
        hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
        hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_lo hDR_hi
        g d₀ g₁ g₂ de.1 de.2 v_a v_f a_odd U₀ k_j
        hg1 hg2 hDg hd01 hd0F hd0R hg1_1 hg1_odd hg1R hg2_1 hg2_odd hg2R
        hd1_1 hd1_odd hd2_1 hd2_odd hes_hi
        haodd1 haodd_le hva_eq hU1 hU_lo hU_hi
        R₀ S₀ F' B ((2 : ℝ) ^ k_n) y_j Kw
        hR₀1 hR₀_lo hR₀_hi hS₀_ge1 hS₀_lo' hS₀_hi' hF' hde_2F hvF hB1 hB_hi hMj_hi
        (one_le_pow₀ (by norm_num)) hN0_hi hKw
        Pairs_de r_f (fun p => de.1 * s_base p)
        (fun p hp => by
          obtain ⟨hpP, hcr, _, _⟩ := Finset.mem_filter.mp hp
          have hpr := hPairs p hpP
          refine ⟨hpr.1, hpr.2.1, hpr.2.2.1, hpr.2.2.2.1, hpr.2.2.2.2.1,
            hpr.2.2.2.2.2.1, hd1_odd.mul hpr.2.2.2.2.2.2.1,
            hcr.symm.mul_right hpr.2.2.2.2.2.2.2.1,
            by rw [show r_f p * (de.1 * s_base p) = de.1 * (r_f p * s_base p) by ring, hpr.2.2.2.2.2.2.2.2.1]; ring,
            hpr.2.2.2.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
          · push_cast; unfold S₀
            exact mul_le_mul_of_nonneg_left (hSref_lo.trans hpr.2.2.2.2.2.2.2.2.2.2.2.1) (Nat.cast_nonneg _)
          · push_cast; unfold S₀
            have hs_le : (s_base p : ℝ) ≤ 16 * S₀_base := by
              linarith only [hpr.2.2.2.2.2.2.2.2.2.2.2.2.1, hSref_hi, hS₀_pos]
            calc (de.1 : ℝ) * (s_base p : ℝ) ≤ (de.1 : ℝ) * (16 * S₀_base) := mul_le_mul_of_nonneg_left hs_le (Nat.cast_nonneg _)
              _ = 16 * ((de.1 : ℝ) * S₀_base) := by ring)
        (fun p hp => by
          obtain ⟨hpP, _, _, hd2⟩ := Finset.mem_filter.mp hp
          have hmul := (hPairs p hpP).2.2.2.2.2.2.2.2.1
          have h1 : de.1 * de.2 ∣ de.1 * s_base p := mul_dvd_mul_left de.1 hd2
          have h2 : de.1 * s_base p ∣ r_f p * (de.1 * s_base p) := dvd_mul_left _ _
          have heq : r_f p * (de.1 * s_base p) = de.1 * g₁ * g₂ * p.1 * p.2 := by
            rw [show r_f p * (de.1 * s_base p) = de.1 * (r_f p * s_base p) by ring, hmul]; ring
          exact heq ▸ dvd_trans h1 h2)
        (fun _ => s_j * s_a) (fun _ _ => by rw [abs_mul, hsj, hsa, mul_one])
        w_pξ hwp_cont hwp_bd W₁ W₂ hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd
      dsimp only [w_pξ] at hbd
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hbd (by norm_num : (0 : ℝ) ≤ 6)).trans_eq (by ring)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.sum_empty, mul_zero, integral_zero, norm_zero]
      positivity
  calc ‖∑ de ∈ DE_set, ((ArithmeticFunction.moebius (de.1 * de.2) : ℤ) : ℂ) * ∑ k_n ∈ K_n, _‖
      ≤ ∑ de ∈ DE_set, ∑ k_n ∈ K_n,
          6 * C_c2a * Kw ^ 2 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))) *
            (X : ℝ) ^ (-(ε / 2)) * (1 / ((de.1 : ℝ) * (de.2 : ℝ))) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun de hde => ?_)
        rw [norm_mul]
        have hμ : ‖((ArithmeticFunction.moebius (de.1 * de.2) : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          have : |(ArithmeticFunction.moebius (de.1 * de.2) : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
          exact_mod_cast this
        refine (mul_le_mul_of_nonneg_right hμ (norm_nonneg _)).trans ?_
        rw [one_mul]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k_n hkn => hper_de_kn de hde k_n hkn)
    _ = (K_n.card : ℝ) * (∑ de ∈ DE_set, (1 / ((de.1 : ℝ) * (de.2 : ℝ)))) *
          (6 * C_c2a * Kw ^ 2 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))) *
            (X : ℝ) ^ (-(ε / 2))) := by
        simp_rw [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun de _ => by ring
    _ ≤ (20 * Real.log (X : ℝ)) * (16 * (Real.log (X : ℝ)) ^ 2) *
          (6 * C_c2a * Kw ^ 2 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))) *
            (X : ℝ) ^ (-(ε / 2))) := by gcongr
    _ ≤ (4096 * C_c2a) * Kw ^ 2 *
          (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))) *
          (Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (-(ε / 2)) := by
        have hfac : 0 ≤ C_c2a * Kw ^ 2 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))) *
            (Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (-(ε / 2)) := by positivity
        nlinarith only [hfac]

end
end Bfi47

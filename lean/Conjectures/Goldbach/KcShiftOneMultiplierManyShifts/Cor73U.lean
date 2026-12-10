import Mathlib
import Main
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Assemble
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.UnifDefs

/-!
# Uniform-in-shift sharp Proposition 7.1 and Corollary 7.3

Proves:
* `KcShiftUnif.prop71SharpU_of_blocks`: uniform Proposition 7.1 from `VaughanRoughStmt`,
  `LhsUStmt`, `TypeIIPartUStmt`, and `TypeIPartUStmt`.
* `KcShiftUnif.cor73SharpU_of_prop71`: uniform Corollary 7.3 from `Prop71UStmt`, using the
  uniform bound `|Ser N| ≤ 4 * L` (for `|N| ≤ L^β ≤ L`) so the auxiliary error
  `(40 + 128 * 2^k * L) * x^(7/8) ≤ x * L^(-A)` is absorbed with a shift-independent constant
  `4 * Cw + 1`.
-/

noncomputable section

open scoped BigOperators
open Finset Filter

namespace KcShiftUnif

open KcShiftP71 KcShiftSharp

/-! ## Uniform Proposition 7.1 assembly -/

private lemma B071S_perturb_le {β θ₂ ζ ι ϱ C E ε : ℝ} {k : ℕ}
    (hHU : Hyp71U β θ₂ ζ ι ϱ C E k)
    (hε0 : 0 < ε) (hεC : ε < C)
    (hεF1 : (1 / 5 : ℝ) * ε < ι * (k : ℝ) - 2 * (E + 4 * C - 2 * ζ))
    (hεF2 : (1 / 10 : ℝ) * ε < ι * (k : ℝ) - ϱ - (E + 4 * C - 2 * ζ)) :
    B071S θ₂ (ζ - (21 / 20 : ℝ) * ε) ι ϱ (C - ε) (E + 2 * ε) k ≤
      B071S θ₂ ζ ι ϱ C E k := by
  obtain ⟨hH, _, _, _, _, _, _⟩ := hHU
  obtain ⟨hθ, _, _, _, hι, hιϱ, hϱ, hC, hE, hF, hk, h2F, hFϱ⟩ := hH
  set C₀ : ℝ := C - ε with hC₀def
  set E₀ : ℝ := E + 2 * ε with hE₀def
  set ζ₀ : ℝ := ζ - (21 / 20 : ℝ) * ε with hζ₀def
  set F : ℝ := E + 4 * C - 2 * ζ with hFdef
  set F₀ : ℝ := E₀ + 4 * C₀ - 2 * ζ₀ with hF₀def
  have hFpar : KcShiftTII.Fpar C E ζ ζ = F := by unfold KcShiftTII.Fpar; rw [hFdef]; ring
  have hFpar₀ : KcShiftTII.Fpar C₀ E₀ ζ₀ ζ₀ = F₀ := by unfold KcShiftTII.Fpar; rw [hF₀def]; ring
  have hF₀eq : F₀ = F + (1 / 10 : ℝ) * ε := by rw [hF₀def, hFdef, hC₀def, hE₀def, hζ₀def]; ring
  have ht_le : tparS C₀ E₀ ζ₀ ζ₀ ι ϱ k ≤ tparS C E ζ ζ ι ϱ k + (1 / 10 : ℝ) * ε := by
    unfold tparS
    rw [hFpar, hFpar₀, hF₀eq]
    have hmin_le :
        min (1 : ℝ) ((1 / 2) * min ((1 / 2) * (ι * (k : ℝ)) - (F + (1 / 10 : ℝ) * ε))
          (ι * (k : ℝ) - ϱ - (F + (1 / 10 : ℝ) * ε))) ≤
        min (1 : ℝ) ((1 / 2) * min ((1 / 2) * (ι * (k : ℝ)) - F) (ι * (k : ℝ) - ϱ - F)) := by
      apply min_le_min_left
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact min_le_min (by linarith) (by linarith)
    linarith
  have hA0_le : A0parS C₀ E₀ ζ₀ ζ₀ ι ϱ k ≤ A0parS C E ζ ζ ι ϱ k + (1 / 10 : ℝ) * ε := by
    unfold A0parS; linarith
  have hA2_le : A2parS C₀ E₀ ζ₀ ζ₀ ι ϱ k ≤ A2parS C E ζ ζ ι ϱ k := by
    unfold A2parS
    have hCE : E₀ + 4 * C₀ = E + 4 * C - 2 * ε := by rw [hE₀def, hC₀def]; ring
    linarith
  have hF₀pos : 0 < F₀ := by linarith
  have ht₀pos : 0 < tparS C₀ E₀ ζ₀ ζ₀ ι ϱ k := by
    unfold tparS
    rw [hFpar₀]
    have hmin_pos : 0 < min (1 : ℝ) ((1 / 2) * min ((1 / 2) * (ι * (k : ℝ)) - F₀)
        (ι * (k : ℝ) - ϱ - F₀)) :=
      lt_min one_pos (mul_pos (by norm_num) (lt_min (by linarith [hεF1]) (by linarith [hεF2])))
    linarith
  have hA0₀eq : A0parS C₀ E₀ ζ₀ ζ₀ ι ϱ k = tparS C₀ E₀ ζ₀ ζ₀ ι ϱ k + 1 := rfl
  have hA2₀eq : A2parS C₀ E₀ ζ₀ ζ₀ ι ϱ k =
      (E₀ + 11 * A0parS C₀ E₀ ζ₀ ζ₀ ι ϱ k + 4 * C₀ + 5) / 2 := by
    unfold A2parS; ring
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hι1 : ι < 1 := by linarith
  have hϱ1 : ϱ < 1 := by linarith
  have hki : 2 * (k : ℝ) * ι ≤ 2 * (k : ℝ) := by nlinarith
  have hkϱι : (k : ℝ) * (ϱ + ι) ≤ 2 * (k : ℝ) := by nlinarith
  have hC₀pos : 0 < C₀ := by linarith
  have hE₀pos : 0 < E₀ := by linarith
  have hdiv : ∀ y : ℝ, 600 * y / (1 / 11 : ℝ) ^ 3 = 798600 * y := fun y => by ring
  have hterm3_le : 600 * (4 * A2parS C₀ E₀ ζ₀ ζ₀ ι ϱ k + 2 * (k : ℝ) + 3) / (1 / 11 : ℝ) ^ 3 ≤
      600 * (4 * A2parS C E ζ ζ ι ϱ k + 2 * (k : ℝ) + 3) / (1 / 11 : ℝ) ^ 3 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith
  have hterm1_le :
      50 * (2 * (k : ℝ) * ι + (E₀ + 1) + 4 * C₀ + 3 * A0parS C₀ E₀ ζ₀ ζ₀ ι ϱ k + 3) ≤
        600 * (4 * A2parS C₀ E₀ ζ₀ ζ₀ ι ϱ k + 2 * (k : ℝ) + 3) / (1 / 11 : ℝ) ^ 3 := by
    rw [hdiv, hA2₀eq]
    linarith
  have hterm2_le :
      200 * (2 * tparS C₀ E₀ ζ₀ ζ₀ ι ϱ k +
          2 * (1 + 3 * A0parS C₀ E₀ ζ₀ ζ₀ ι ϱ k + 2 * (k : ℝ)) +
          (k : ℝ) * (ϱ + ι) + 20 * A0parS C₀ E₀ ζ₀ ζ₀ ι ϱ k + 20) ≤
        600 * (4 * A2parS C₀ E₀ ζ₀ ζ₀ ι ϱ k + 2 * (k : ℝ) + 3) / (1 / 11 : ℝ) ^ 3 := by
    rw [hdiv, hA2₀eq]
    linarith
  simp only [B071S, B0parS]
  exact le_trans (max_le (max_le hterm1_le hterm2_le) le_rfl)
    (le_trans hterm3_le (le_max_right _ _))

private lemma exists_perturb_params {β θ₂ ζ ι ϱ C E : ℝ} {k : ℕ}
    (hHU : Hyp71U β θ₂ ζ ι ϱ C E k) :
    ∃ (ζ₀ C₀ E₀ ζ' : ℝ),
      Hyp71U β θ₂ ζ₀ ι ϱ C₀ E₀ k ∧
      max (1 / 2) (max θ₂ ζ₀) < ζ' ∧
      ζ' < 1 ∧
      θ₂ < ζ' ∧
      β < ζ' ∧
      3 / 2 ≤ E₀ + 4 * C₀ - 2 * ζ' ∧
      3 / 2 - C₀ - E₀ / 2 = 3 / 2 - C - E / 2 ∧
      B071S θ₂ ζ₀ ι ϱ C₀ E₀ k ≤ B071S θ₂ ζ ι ϱ C E k := by
  have hHU' := hHU
  obtain ⟨hH, hβ0, hβ1, hβζ, hζh, hF32, hnt⟩ := hHU'
  obtain ⟨hθ, hθ', hθζ, hζ, hι, hιϱ, hϱ, hC, hE, hF, hk, h2F, hFϱ⟩ := hH
  set F : ℝ := E + 4 * C - 2 * ζ with hFdef
  set gapZ : ℝ := ζ - max (1 / 2) (max θ₂ β) with hgapZ
  have hgapZ_eq : gapZ = ζ - max (1 / 2) (max θ₂ β) := rfl
  have hgapZ_pos : 0 < gapZ := by
    rw [hgapZ]; exact sub_pos.mpr (max_lt hζh (max_lt hθζ hβζ))
  set gapF : ℝ := min ((1 / 2) * (ι * (k : ℝ)) - F) (ι * (k : ℝ) - ϱ - F) with hgapF
  have hgapF_pos : 0 < gapF := by
    rw [hgapF]; exact lt_min (by linarith) (by linarith)
  set ε : ℝ := min (C / 2) (min (gapZ / 4) (gapF / 4)) with hεdef
  have hε0 : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hεC2 : ε ≤ C / 2 := min_le_left _ _
  have hεZ : ε ≤ gapZ / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hεF : ε ≤ gapF / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hεF1_le : ε ≤ ((1 / 2) * (ι * (k : ℝ)) - F) / 4 :=
    le_trans hεF (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hεF2_le : ε ≤ (ι * (k : ℝ) - ϱ - F) / 4 :=
    le_trans hεF (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  set C₀ : ℝ := C - ε with hC₀def
  set E₀ : ℝ := E + 2 * ε with hE₀def
  set ζ' : ℝ := ζ - ε with hζ'def
  set ζ₀ : ℝ := ζ - (21 / 20 : ℝ) * ε with hζ₀def
  have hζ₀_gt_max : max (1 / 2) (max θ₂ β) < ζ₀ := by
    rw [hζ₀def]; linarith
  have hζ₀h : 1 / 2 < ζ₀ := lt_of_le_of_lt (le_max_left _ _) hζ₀_gt_max
  have hθζ₀ : θ₂ < ζ₀ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hζ₀_gt_max
  have hβζ₀ : β < ζ₀ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hζ₀_gt_max
  have hζ₀ζ' : ζ₀ < ζ' := by rw [hζ₀def, hζ'def]; linarith
  have hζ'ζ : ζ' < ζ := by rw [hζ'def]; linarith
  have hζ₀1 : ζ₀ < 1 := by linarith
  have hζ'1 : ζ' < 1 := by linarith
  have hθζ' : θ₂ < ζ' := lt_trans hθζ₀ hζ₀ζ'
  have hβζ' : β < ζ' := lt_trans hβζ₀ hζ₀ζ'
  have hζ'max : max (1 / 2) (max θ₂ ζ₀) < ζ' :=
    max_lt (lt_trans hζ₀h hζ₀ζ') (max_lt hθζ' hζ₀ζ')
  have hF₀eq : E₀ + 4 * C₀ - 2 * ζ₀ = F + (1 / 10 : ℝ) * ε := by
    rw [hE₀def, hC₀def, hζ₀def, hFdef]; ring
  have hF'eq : E₀ + 4 * C₀ - 2 * ζ' = F := by
    rw [hE₀def, hC₀def, hζ'def, hFdef]; ring
  have hexp_eq : 3 / 2 - C₀ - E₀ / 2 = 3 / 2 - C - E / 2 := by
    rw [hC₀def, hE₀def]; ring
  have hHU₀ : Hyp71U β θ₂ ζ₀ ι ϱ C₀ E₀ k :=
    ⟨⟨hθ, hθ', hθζ₀, hζ₀1, hι, hιϱ, hϱ, by linarith, by linarith, by linarith, hk,
      by linarith, by linarith⟩,
     hβ0, hβ1, hβζ₀, hζ₀h, by linarith, by linarith⟩
  have hB0_le : B071S θ₂ ζ₀ ι ϱ C₀ E₀ k ≤ B071S θ₂ ζ ι ϱ C E k :=
    B071S_perturb_le hHU hε0 (by linarith) (by linarith) (by linarith)
  exact ⟨ζ₀, C₀, E₀, ζ', hHU₀, hζ'max, hζ'1, hθζ', hβζ', by linarith, hexp_eq, hB0_le⟩

set_option maxHeartbeats 1600000 in
theorem prop71SharpU_of_blocks (hVR : VaughanRoughStmt) (hL : LhsUStmt) (hII : TypeIIPartUStmt)
    (hI : TypeIPartUStmt) : Prop71UStmt := by
  intro β θ₂ ζ ι ϱ C E k hHU B₀ A hA
  have hHU' := hHU
  obtain ⟨hH, hβ0, hβ1, hβζ, hζh, hF32, hnt⟩ := hHU'
  have hH' := hH
  obtain ⟨hθ, hθ', hθζ, hζ, hι, hιϱ, hϱ, hC, hE, hF, hk, h2F, hFϱ⟩ := hH'
  have hB2 : 2 ≤ B₀ := by
    have hP_tmp : ParamHypS θ₂ ζ ι ϱ (1 / 11) C E ζ k :=
      ⟨hθ, hθ', hθζ, hζ, hζh, hι, hιϱ, hϱ, by norm_num, by norm_num, hC, hE, Or.inr rfl,
        by unfold KcShiftTII.Fpar; linarith, hk, by unfold KcShiftTII.Fpar; linarith,
        by unfold KcShiftTII.Fpar; linarith⟩
    exact (paramHypS_facts hP_tmp).2.2.2.2.2.2.2.2.2.2
  obtain ⟨Cm, hCm, hM⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  set c := Real.log 2 + 2 * Cm / Real.log 2 with hc
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  set cK := c ^ k with hcK
  have hcK0 : 0 ≤ cK := pow_nonneg hc0 k
  have common : ∀ x : ℝ, Real.exp (Real.exp 1) ≤ x → ∀ lam : ℕ → ℝ,
      Fam71 x k lam B₀ θ₂ →
      1 ≤ Real.log x ∧ 1 ≤ Real.log (Real.log x) ∧ 3 ≤ Scl71 k lam ∧
        0 ≤ Vmass71 k lam ∧ Vmass71 k lam ≤ cK := by
    intro x hxe lam hfam
    obtain ⟨hl1, _, hsep⟩ := hfam
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
    have h1 : Real.exp 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxe
    have hLx : 1 ≤ Real.log x := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlx : 1 ≤ Real.log (Real.log x) := by
      rw [Real.le_log_iff_exp_le (by linarith)]; exact h1
    have hlam1 : 2 ≤ lam 1 := by nlinarith
    have hadm : KcShiftP71.TypeI.Adm k lam := ⟨by linarith, hsep⟩
    have hlamI : ∀ i : Fin k, Real.log 2 ≤ lam ((i : ℕ) + 1) := by
      intro i
      have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
      · rw [h0]; linarith
      · have := KcShiftP71.TypeI.lam_mono hadm 1 ((i : ℕ) + 1) le_rfl (by omega) (by omega)
        linarith
    have hsum : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := by
      refine Finset.sum_nonneg (fun i hi => ?_)
      have hi' := Finset.mem_Icc.mp hi
      exact (KcShiftP71.TypeI.lam_pos hadm i hi'.1 hi'.2).le
    refine ⟨hLx, hlx, ?_, ?_, Vmass_le Cm hCm hM k lam hlamI⟩
    · unfold Scl71
      have : 0 ≤ (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 := div_nonneg hsum hl2.le
      linarith
    · unfold Vmass71
      exact Finset.prod_nonneg (fun i _ => Finset.sum_nonneg (fun ℓ _ => by positivity))
  obtain ⟨ζ₀, C₀, E₀, ζ', hHU₀, hζ'max, hζ'1, hθζ', hβζ', hF'32, hexp_eq, hB0_le⟩ :=
    exists_perturb_params hHU
  obtain ⟨C₂, hC₂, x₂, hx₂, H2⟩ := hII β θ₂ ζ₀ ι ϱ C₀ E₀ ζ' k hHU₀ hζ'max hζ'1 hF'32
  obtain ⟨C₁, hC₁, x₁, hx₁, H1⟩ := hI β θ₂ ζ' k hβ0 hβ1 hβζ' hθ hθ' hθζ' hζ'1 hk B₀ hB2 A hA
  obtain ⟨xL, hxL, HL⟩ := hL β θ₂ ζ' k hβ0 hβ1 hθ hθζ' hζ'1 hk B₀ hB2
  obtain ⟨x₃, hx₃, H3⟩ := eventually_pow_le A hA
  refine ⟨cK * C₂ + cK * C₁ + 1, by positivity,
    max (max (max x₁ x₂) (max xL x₃)) (Real.exp (Real.exp 1)),
    le_trans hx₁ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro x hx L N hN hNe hNbd lam h1 h2 h3 W hW1 hW2 u v huv
  have hfam : Fam71 x k lam B₀ θ₂ := ⟨h1, h2, h3⟩
  have hWJ : WJ71 x k lam W u v := ⟨hW1, hW2, huv⟩
  have hxe : Real.exp (Real.exp 1) ≤ x := le_trans (le_max_right _ _) hx
  have hxm := le_trans (le_max_left _ _) hx
  have hx1' : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxm
  have hx2' : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxm
  have hxL' : xL ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxm
  have hx3' : x₃ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxm
  obtain ⟨hLx, hlx, hScl, hV0, hVK⟩ := common x hxe lam hfam
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hX1 : 0 ≤ Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x) := by
    have : 0 ≤ Real.log x ^ (3 / 2 - C - E / 2) := Real.rpow_nonneg (by linarith) _
    have : 0 ≤ Scl71 k lam := by linarith
    positivity
  have hX2 : 0 ≤ x * Real.log x ^ (-A) := by
    have : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (by linarith) _
    positivity
  by_cases hVz : Vmass71 k lam = 0
  · obtain ⟨e1, e2⟩ := lhs_main_zero_of_V x N k lam W u v hVz
    rw [e1, e2, sub_zero, abs_zero]
    positivity
  have hVpos : 0 < Vmass71 k lam := lt_of_le_of_ne hV0 (Ne.symm hVz)
  set V := Vmass71 k lam with hVdef
  set z := Real.exp (Real.log x ^ ζ') with hz
  set Fn := F71 x N k lam W u v with hFn
  have hx1 : (1 : ℝ) < x := by
    linarith [Real.add_one_le_exp (1 : ℝ), Real.add_one_le_exp (Real.exp 1)]
  have hU1 : (1 : ℝ) ≤ x ^ (1 / 10 : ℝ) := Real.one_le_rpow hx1.le (by norm_num)
  have hS := hVR (Nat.floor x) z (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ)) hU1 hU1 Fn
    (F71_support x hx1 N k lam W u v huv)
  have hfam₀ : Fam71 x k lam (B071S θ₂ ζ₀ ι ϱ C₀ E₀ k) θ₂ :=
    ⟨le_trans (mul_le_mul_of_nonneg_right hB0_le (by linarith)) hfam.1, hfam.2.1, hfam.2.2⟩
  have hLb := HL x hxL' N hN hNe hNbd lam hfam W u v hWJ
  have h1b := H1 x hx1' N hN hNe hNbd lam hfam W u v hWJ
  have h2b := H2 x hx2' N hN hNe hNbd lam hfam₀ W u v hWJ
  rw [hexp_eq] at h2b
  have h3b := H3 x hx3'
  set S := ∑ n ∈ Finset.Icc 1 (Nat.floor x), ArithmeticFunction.vonMangoldt n * Rz z n * Fn n
  set a1 := V * S - lhs71 x N k lam W u v
  set b1 := T1 (Nat.floor x) z (x ^ (1 / 10 : ℝ)) Fn -
    T2 (Nat.floor x) z (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ)) Fn - (1 / V) * main71 x N k lam W u v
  set c1 := T3 (Nat.floor x) z (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ)) Fn
  have hdec : lhs71 x N k lam W u v - main71 x N k lam W u v = -a1 + V * b1 + V * c1 := by
    have hVV : V * (1 / V) = 1 := by field_simp
    simp only [a1, b1, c1]
    rw [hS]
    linear_combination (main71 x N k lam W u v) * hVV
  rw [hdec]
  have ha : |a1| ≤ x * Real.log x ^ (-A) := le_trans hLb h3b
  have hb : V * |b1| ≤ cK * (C₁ * x * Real.log x ^ (-A)) :=
    mul_le_mul hVK h1b (abs_nonneg _) hcK0
  have hc' : V * |c1| ≤ cK * (C₂ * Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) *
      Real.log (Real.log x)) := mul_le_mul hVK h2b (abs_nonneg _) hcK0
  calc |-a1 + V * b1 + V * c1| ≤ |a1| + V * |b1| + V * |c1| := by
        have e1 := abs_add_le (-a1 + V * b1) (V * c1)
        have e2 := abs_add_le (-a1) (V * b1)
        rw [abs_neg] at e2
        rw [abs_mul, abs_of_pos hVpos] at e1 e2
        linarith
    _ ≤ (cK * C₂ + cK * C₁ + 1) *
        (Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x) +
          x * Real.log x ^ (-A)) := by
      nlinarith [mul_nonneg hcK0 hC₂.le, mul_nonneg hcK0 hC₁.le]

/-! ## Uniform Corollary 7.3 from uniform Proposition 7.1 -/

private theorem sum_abs_of_subset_sums {ι : Type*} (s : Finset ι) (e : ι → ℝ) (B : ℝ)
    (h : ∀ t ⊆ s, |∑ i ∈ t, e i| ≤ B) :
    ∑ i ∈ s, |e i| ≤ 2 * B := by
  classical
  let pos := s.filter (fun i => 0 ≤ e i)
  let neg := s.filter (fun i => ¬ 0 ≤ e i)
  have hsplit : pos ∪ neg = s := by
    ext i
    simp only [pos, neg, mem_union, mem_filter]
    tauto
  have hdis : Disjoint pos neg := by
    refine Finset.disjoint_left.mpr ?_
    intro i hp hn
    exact (mem_filter.mp hn).2 (mem_filter.mp hp).2
  calc
    _ = (∑ i ∈ pos, e i) - ∑ i ∈ neg, e i := by
      rw [← hsplit, sum_union hdis, sub_eq_add_neg, ← sum_neg_distrib]
      congr 1
      · exact sum_congr rfl fun i hi => abs_of_nonneg (mem_filter.mp hi).2
      · exact sum_congr rfl fun i hi => abs_of_nonpos (le_of_not_ge (mem_filter.mp hi).2)
    _ ≤ 2 * B := by
      have hpos := (abs_le.mp (h pos (filter_subset _ _))).2
      have hneg := (abs_le.mp (h neg (filter_subset _ _))).1
      linarith

private noncomputable def theta (y : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ)

private noncomputable def intervalTheta (Y l r : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (⌊Y⌋₊ + 1),
    if q.Prime ∧ l ≤ (q : ℝ) ∧ (q : ℝ) ≤ r then Real.log (q : ℝ) else 0

private theorem interval_theta_bounds {Y l r : ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ Y) :
    0 ≤ intervalTheta Y l r - (theta r - theta l) ∧
      intervalTheta Y l r - (theta r - theta l) ≤ Real.log (max Y 1) := by
  classical
  let T (y : ℝ) := (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime
  let J := (Finset.range (⌊Y⌋₊ + 1)).filter
    (fun q : ℕ => q.Prime ∧ l ≤ (q : ℝ) ∧ (q : ℝ) ≤ r)
  let E := J.filter (fun q : ℕ => (q : ℝ) = l)
  have hsub : T l ⊆ T r := by
    intro q hq
    obtain ⟨hrange, hp⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hrange).1,
      (mem_Icc.mp hrange).2.trans (Nat.floor_mono hlr)⟩, hp⟩
  have hd : Disjoint (T r \ T l) E := by
    refine Finset.disjoint_left.mpr ?_
    intro q hq he
    obtain ⟨hqJ, hql⟩ := mem_filter.mp he
    have hp := (mem_filter.mp hqJ).2.1
    apply (mem_sdiff.mp hq).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_floor hql.le⟩, hp⟩
  have hu : (T r \ T l) ∪ E = J := by
    ext q
    constructor
    · intro hq
      rcases mem_union.mp hq with hq | he
      · obtain ⟨ht, hnt⟩ := mem_sdiff.mp hq
        obtain ⟨hrr, hp⟩ := mem_filter.mp ht
        have hqr : (q : ℝ) ≤ r := (Nat.le_floor_iff (hl.trans hlr)).mp
          (mem_Icc.mp hrr).2
        have hql : l < (q : ℝ) := by
          by_contra! hh
          exact hnt (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_floor hh⟩, hp⟩)
        exact mem_filter.mpr ⟨mem_range_succ_iff.mpr (Nat.le_floor (hqr.trans hr)),
          hp, hql.le, hqr⟩
      · exact (mem_filter.mp he).1
    · intro hq
      obtain ⟨_, hp, hql, hqr⟩ := mem_filter.mp hq
      rcases lt_or_eq_of_le hql with hlt | he
      · apply mem_union_left
        apply Finset.mem_sdiff.mpr
        refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_floor hqr⟩, hp⟩, ?_⟩
        intro hb
        exact (not_le_of_gt hlt) ((Nat.le_floor_iff hl).mp (mem_Icc.mp (mem_filter.mp hb).1).2)
      · exact mem_union_right _ (mem_filter.mpr ⟨hq, he.symm⟩)
  have hdecomp : intervalTheta Y l r - (theta r - theta l) =
      ∑ q ∈ E, Real.log (q : ℝ) := by
    unfold intervalTheta theta
    rw [← sum_filter]
    change (∑ q ∈ J, Real.log (q : ℝ)) -
      ((∑ q ∈ T r, Real.log (q : ℝ)) - ∑ q ∈ T l, Real.log (q : ℝ)) = _
    rw [← hu, sum_union hd]
    linarith [Finset.sum_sdiff (f := fun q : ℕ => Real.log (q : ℝ)) hsub]
  rw [hdecomp]
  have hlog (q : ℕ) (hq : q ∈ E) : 0 ≤ Real.log (q : ℝ) ∧
      Real.log (q : ℝ) ≤ Real.log (max Y 1) := by
    obtain ⟨_, hprime, _, hqr⟩ := mem_filter.mp (mem_filter.mp hq).1
    have h2 : (1 : ℝ) < q := by exact_mod_cast hprime.one_lt
    exact ⟨Real.log_nonneg h2.le, Real.log_le_log (by linarith)
      ((hqr.trans hr).trans (le_max_left _ _))⟩
  have hcard : E.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro q hq p hp
    have hq' := (mem_filter.mp hq).2
    have hp' := (mem_filter.mp hp).2
    exact_mod_cast hq'.trans hp'.symm
  refine ⟨Finset.sum_nonneg (fun q hq => (hlog q hq).1), ?_⟩
  calc
    _ ≤ ∑ _q ∈ E, Real.log (max Y 1) := sum_le_sum fun q hq => (hlog q hq).2
    _ = (E.card : ℝ) * Real.log (max Y 1) := by simp
    _ ≤ _ := by
      have hℝ : (E.card : ℝ) ≤ 1 := by exact_mod_cast hcard
      simpa using mul_le_mul_of_nonneg_right hℝ (Real.log_nonneg (le_max_right _ _))

private theorem interval_theta_error {Y l r E : ℝ} (hY : 1 ≤ Y)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ Y)
    (hel : |theta l - l| ≤ E) (her : |theta r - r| ≤ E) :
    |intervalTheta Y l r - (r - l)| ≤ Real.log Y + 2 * E := by
  obtain ⟨hz, hb⟩ := interval_theta_bounds hl hlr hr
  rw [max_eq_left hY] at hb
  calc
    _ = |(intervalTheta Y l r - (theta r - theta l)) +
        ((theta r - r) - (theta l - l))| := by congr 1; ring
    _ ≤ |intervalTheta Y l r - (theta r - theta l)| +
        |(theta r - r) - (theta l - l)| := abs_add_le _ _
    _ ≤ Real.log Y + 2 * E := by
      rw [abs_of_nonneg hz]
      have hsplit : |(theta r - r) - (theta l - l)| ≤ |theta r - r| + |theta l - l| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (theta r - r) (-(theta l - l))
      linarith

private noncomputable def windowWeight (Y t : ℝ) : ℝ :=
  Real.log (max 1 (min Y t)) / Real.log Y

private theorem windowWeight_bounds {Y : ℝ} (hY : 1 < Y) (t : ℝ) :
    0 ≤ windowWeight Y t ∧ windowWeight Y t ≤ 1 := by
  unfold windowWeight
  have hlog := Real.log_pos hY
  refine ⟨div_nonneg (Real.log_nonneg (le_max_left _ _)) hlog.le,
    (div_le_iff₀ hlog).mpr ?_⟩
  rw [one_mul]
  exact Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
    (max_le hY.le (min_le_left _ _))

private theorem windowWeight_mono {Y : ℝ} (hY : 1 < Y) :
    Monotone (windowWeight Y) := by
  intro s t hst
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg hY.le)
  exact Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
    (max_le_max le_rfl (min_le_min le_rfl hst))

private theorem unnormalize_sum {Y : ℝ} (hY : 1 < Y)
    (Q : Finset ℕ) (hit : ℕ → Prop) [DecidablePred hit] (f : ℕ → ℝ)
    (hQ : ∀ q ∈ Q, hit q → 1 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Y) :
    Real.log Y * (∑ q ∈ Q, if hit q then f q * windowWeight Y (q : ℝ) else 0) =
      ∑ q ∈ Q, if hit q then f q * Real.log (q : ℝ) else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hitq : hit q
  · obtain ⟨h₁, h₂⟩ := hQ q hq hitq
    simp only [ite_eq_left hitq, windowWeight, min_eq_right h₂, max_eq_right h₁]
    field_simp [(Real.log_pos hY).ne']
  · simp [hitq]

private theorem shifted_theta_eq {Y u v : ℝ} {a : ℕ} {N : ℤ}
    (ha : 0 < a) :
    (∑ q ∈ Finset.range (⌊Y⌋₊ + 1),
      if (q.Prime ∧ u ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧
        (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v) then Real.log (q : ℝ) else 0) =
      intervalTheta Y ((u - N) / a) ((v - N) / a) := by
  unfold intervalTheta
  apply Finset.sum_congr rfl
  intro q _
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hlo : (u - (N : ℝ)) / (a : ℝ) ≤ (q : ℝ) ↔
      u ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) := by
    rw [div_le_iff₀ ha', mul_comm (q : ℝ) (a : ℝ), sub_le_iff_le_add]
  have hhi : (q : ℝ) ≤ (v - (N : ℝ)) / (a : ℝ) ↔
      (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v := by
    rw [le_div_iff₀ ha', mul_comm (q : ℝ) (a : ℝ), le_sub_iff_add_le]
  simp only [hlo, hhi]

private noncomputable def windowSum (Q : Finset ℕ) (w : ℕ → ℝ) (u v : ℝ) : ℝ :=
  ∑ p ∈ Q, if u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v then w p else 0

private theorem cutoff_bound (Q : Finset ℕ) (w : ℕ → ℝ) {u v b D : ℝ}
    (hD : 0 ≤ D) (hw : ∀ p ∈ Q, 0 ≤ w p ∧ w p ≤ D) :
    |windowSum Q w u v - windowSum Q w (max b u) (max b v)|
      ≤ ((⌊b⌋₊ : ℝ) + 1) * D := by
  classical
  unfold windowSum
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hpoint (p : ℕ) (hp : p ∈ Q) :
      |(if u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v then w p else 0) -
       (if max b u ≤ (p : ℝ) ∧ (p : ℝ) ≤ max b v then w p else 0)| ≤
        if (p : ℝ) ≤ b then D else 0 := by
    by_cases hle : (p : ℝ) ≤ b
    · rw [ite_eq_left hle]
      have hw' := hw p hp
      split_ifs <;> simp_all only [sub_self, abs_zero, sub_zero, zero_sub, abs_neg,
        abs_of_nonneg]
    · have hbp := lt_of_not_ge hle
      simp [max_le_iff, le_max_iff, hbp.le, hle]
  refine (sum_le_sum hpoint).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hc : (Q.filter (fun p : ℕ => (p : ℝ) ≤ b)).card ≤ ⌊b⌋₊ + 1 := by
    rw [← card_range (⌊b⌋₊ + 1)]
    apply card_le_card
    intro p hp
    exact mem_range_succ_iff.mpr (Nat.le_floor (mem_filter.mp hp).2)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hD

private theorem interval_length_cutoff {u v b : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hb : 0 ≤ b) :
    |(v - u) - (max b v - max b u)| ≤ b := by
  rcases le_or_gt b u with h₁ | h₁
  · simp [max_eq_right h₁, max_eq_right (h₁.trans huv), hb]
  · rw [max_eq_left h₁.le]
    rcases le_or_gt b v with h₂ | h₂
    · rw [max_eq_right h₂, abs_le]
      constructor <;> linarith
    · rw [max_eq_left h₂.le, abs_le]
      constructor <;> linarith

private theorem noninteger_point {b x : ℝ} (hgap : b + 2 ≤ x) :
    ∃ t : ℝ, b ≤ t ∧ t ≤ x ∧ ∀ n : ℤ, (n : ℝ) ≠ t := by
  let t : ℝ := (⌊x⌋ : ℝ) - 1 / 2
  refine ⟨t, ?_, ?_, ?_⟩
  · have hx := Int.lt_floor_add_one x
    dsimp [t]
    linarith
  · exact (sub_le_self _ (by norm_num)).trans (Int.floor_le x)
  · intro n hn
    have hi : ((2 * n + 1 : ℤ) : ℝ) = ((2 * ⌊x⌋ : ℤ) : ℝ) := by
      push_cast
      dsimp [t] at hn
      linarith
    have hz : (2 * n + 1 : ℤ) = 2 * ⌊x⌋ := by exact_mod_cast hi
    omega

private theorem sum_abs_from_cutoff {ι : Type*} (s : Finset ι)
    (err : ι → ℝ → ℝ → ℝ) (loss : ι → ℝ) {u v : ι → ℝ} {b x B : ℝ}
    (hgap : b + 2 ≤ x) (hx : ∀ a ∈ s, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x)
    (hzero : ∀ a ∈ s, ∀ t : ℝ, (∀ n : ℤ, (n : ℝ) ≠ t) → err a t t = 0)
    (hcut : ∀ a ∈ s, |err a (u a) (v a) - err a (max b (u a)) (max b (v a))| ≤ loss a)
    (hsigned : ∀ u' v' : ι → ℝ, (∀ a ∈ s, b ≤ u' a ∧ u' a ≤ v' a ∧ v' a ≤ x) →
      |∑ a ∈ s, err a (u' a) (v' a)| ≤ B) :
    ∑ a ∈ s, |err a (u a) (v a)| ≤ 2 * B + ∑ a ∈ s, loss a := by
  classical
  obtain ⟨t, hbt, htx, hnt⟩ := noninteger_point hgap
  let e (a : ι) := err a (max b (u a)) (max b (v a))
  have hsub (T : Finset ι) (hTs : T ⊆ s) : |∑ a ∈ T, e a| ≤ B := by
    let u' (a : ι) := if a ∈ T then max b (u a) else t
    let v' (a : ι) := if a ∈ T then max b (v a) else t
    have hw : ∀ a ∈ s, b ≤ u' a ∧ u' a ≤ v' a ∧ v' a ≤ x := by
      intro a ha
      by_cases hm : a ∈ T
      · simp only [u', v', ite_eq_left hm]
        exact ⟨le_max_left _ _, max_le_max le_rfl (hx a ha).2.1,
          max_le (by linarith) (hx a ha).2.2⟩
      · simpa [u', v', hm] using And.intro hbt htx
    have hT : s.filter (fun a => a ∈ T) = T := by
      ext a
      simp only [mem_filter]
      exact ⟨And.right, fun h => ⟨hTs h, h⟩⟩
    have hid : (∑ a ∈ s, err a (u' a) (v' a)) = ∑ a ∈ T, e a := by
      rw [← hT, sum_filter]
      apply sum_congr rfl
      intro a ha
      by_cases hm : a ∈ T
      · simp [u', v', e, hm]
      · simp [u', v', hm, hzero a ha t hnt]
    simpa only [hid] using hsigned u' v' hw
  have habs := sum_abs_of_subset_sums s e B hsub
  calc
    _ ≤ ∑ a ∈ s, (|e a| + loss a) := sum_le_sum fun a ha => by
      have hsplit := abs_add_le (err a (u a) (v a) - e a) (e a)
      rw [sub_add_cancel] at hsplit
      exact hsplit.trans (by linarith [hcut a ha])
    _ ≤ _ := by rw [sum_add_distrib]; linarith

private theorem sum_window_growth {k : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (lam : ℕ → ℝ) (hkM : lam k ≤ M)
    (hstep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    (∑ i ∈ Finset.Icc 1 k, lam i) ≤ (k : ℝ) * M := by
  have hb (i : ℕ) (hi : i ≤ k) : 1 ≤ i → lam i ≤ M := by
    induction hi using Nat.decreasingInduction with
    | self => exact fun _ => hkM
    | of_succ j hj ih =>
      intro hi1
      have hstep' := hstep j hi1 hj
      have hv := ih (by omega)
      linarith
  calc
    _ ≤ ∑ _i ∈ Finset.Icc 1 k, M := sum_le_sum fun i hi =>
      hb i (mem_Icc.mp hi).2 (mem_Icc.mp hi).1
    _ = _ := by simp [Nat.card_Icc]

private noncomputable def primePairCoeff (Y : ℝ) (N : ℤ) (a p : ℕ) : ℝ :=
  ∑ q ∈ Finset.range (⌊Y⌋₊ + 1),
    if p.Prime ∧ q.Prime ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)
    then Real.log (p : ℝ) * Real.log (q : ℝ) else 0

private theorem primePairCoeff_bounds {Y : ℝ} (hY : 1 ≤ Y) (N : ℤ) {a p : ℕ}
    (ha : 0 < a) (hpY : (p : ℝ) ≤ Y) :
    0 ≤ primePairCoeff Y N a p ∧ primePairCoeff Y N a p ≤ (Real.log Y) ^ 2 := by
  classical
  let T := (Finset.range (⌊Y⌋₊ + 1)).filter (fun q : ℕ =>
    p.Prime ∧ q.Prime ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
  have hT : T.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro q hq r hr
    have hq' := (mem_filter.mp hq).2.2.2
    have hr' := (mem_filter.mp hr).2.2.2
    have he := mul_left_cancel₀ (show (a : ℤ) ≠ 0 by exact_mod_cast ha.ne')
      (hq'.symm.trans hr')
    exact_mod_cast he
  have hnorm (q : ℕ) (hq : q ∈ T) :
      0 ≤ Real.log (p : ℝ) * Real.log (q : ℝ) ∧
        Real.log (p : ℝ) * Real.log (q : ℝ) ≤ (Real.log Y) ^ 2 := by
    obtain ⟨hqr, hprime, qprime, _⟩ := mem_filter.mp hq
    have hp : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast qprime.one_lt.le
    have hqY := ((Nat.le_floor_iff (zero_le_one.trans hY)).mp (mem_range_succ_iff.mp hqr))
    have hq0 := Real.log_nonneg hq1
    refine ⟨mul_nonneg (Real.log_nonneg hp) hq0, ?_⟩
    rw [pow_two]
    exact mul_le_mul (Real.log_le_log (zero_lt_one.trans_le hp) hpY)
      (Real.log_le_log (zero_lt_one.trans_le hq1) hqY) hq0 (Real.log_nonneg hY)
  unfold primePairCoeff
  rw [← sum_filter]
  change 0 ≤ (∑ q ∈ T, _) ∧ (∑ q ∈ T, _) ≤ _
  refine ⟨sum_nonneg fun q hq => (hnorm q hq).1, ?_⟩
  calc
    _ ≤ ∑ _q ∈ T, (Real.log Y) ^ 2 := sum_le_sum fun q hq => (hnorm q hq).2
    _ = (T.card : ℝ) * (Real.log Y) ^ 2 := by simp
    _ ≤ _ := by
      have hc : (T.card : ℝ) ≤ 1 := by exact_mod_cast hT
      simpa using mul_le_mul_of_nonneg_right hc (sq_nonneg (Real.log Y))

private theorem primePair_as_window (Y : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) :
    (∑ p ∈ Finset.range (⌊Y⌋₊ + 1), ∑ q ∈ Finset.range (⌊Y⌋₊ + 1),
      if p.Prime ∧ q.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧
        (p : ℤ) - N = (a : ℤ) * (q : ℤ)
      then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) =
      windowSum (Finset.range (⌊Y⌋₊ + 1)) (primePairCoeff Y N a) u v := by
  classical
  unfold windowSum primePairCoeff
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v
  · simp [h.1, h.2]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro q _
    apply ite_eq_right
    intro hh
    exact h ⟨hh.2.2.1, hh.2.2.2.1⟩

private theorem primePair_zero_at_noninteger (Y t : ℝ) (N : ℤ) (a : ℕ)
    (ht : ∀ n : ℤ, (n : ℝ) ≠ t) :
    windowSum (Finset.range (⌊Y⌋₊ + 1)) (primePairCoeff Y N a) t t = 0 := by
  unfold windowSum
  apply sum_eq_zero
  intro p _
  apply ite_eq_right
  intro h
  exact ht p (by exact_mod_cast le_antisymm h.2 h.1)

private theorem pair_weights_scale {Y : ℝ} (hY : 1 < Y) (N : ℤ) (a : ℕ)
    (u v : ℝ) :
    Real.log Y * (∑ p ∈ Finset.range (⌊Y⌋₊ + 1), ∑ q ∈ Finset.range (⌊Y⌋₊ + 1),
      if p.Prime ∧ q.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧
        (p : ℤ) - N = (a : ℤ) * (q : ℤ)
      then Real.log (p : ℝ) * windowWeight Y (q : ℝ) else 0) =
      windowSum (Finset.range (⌊Y⌋₊ + 1)) (primePairCoeff Y N a) u v := by
  classical
  rw [← primePair_as_window, Finset.mul_sum]
  apply sum_congr rfl
  intro p _
  apply unnormalize_sum hY
  intro q hq hp
  exact ⟨by exact_mod_cast hp.2.1.one_lt.le,
    (Nat.le_floor_iff (by linarith)).mp (mem_range_succ_iff.mp hq)⟩

private theorem prime_weights_scale {Y : ℝ} (hY : 1 < Y) (N : ℤ) {a : ℕ}
    (ha : 0 < a) (u v : ℝ) :
    Real.log Y * (∑ q ∈ Finset.range (⌊Y⌋₊ + 1),
      if q.Prime ∧ u ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v
      then windowWeight Y (q : ℝ) else 0) =
      intervalTheta Y ((u - N) / a) ((v - N) / a) := by
  classical
  rw [← shifted_theta_eq ha]
  have h := unnormalize_sum hY (Finset.range (⌊Y⌋₊ + 1))
    (fun q => q.Prime ∧ u ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v)
    (fun _ => 1)
    (fun q hq hp => ⟨by exact_mod_cast hp.1.one_lt.le,
      (Nat.le_floor_iff (by linarith)).mp (mem_range_succ_iff.mp hq)⟩)
  simpa only [one_mul] using h

private noncomputable def pairCount (Y : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) : ℝ :=
  windowSum (Finset.range (⌊Y⌋₊ + 1)) (primePairCoeff Y N a) u v

private noncomputable def pairedTheta (Y : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) : ℝ :=
  intervalTheta Y ((u - N) / a) ((v - N) / a)

private theorem abs_error_of_scaled_estimate (s : Finset ℕ) (N : ℤ) (S : ℕ → ℝ)
    {Y b x M Z R : ℝ} (hY : 1 ≤ Y) (hb : 0 ≤ b) (hgap : b + 2 ≤ x)
    (ha : ∀ a ∈ s, 0 < a) (hS : ∀ a ∈ s, |S a| ≤ M)
    (hpoint : ∀ a ∈ s, ∀ u v : ℝ, b ≤ u → u ≤ v → v ≤ x →
      0 ≤ (u - N) / a ∧ (v - N) / a ≤ Y ∧
      |theta ((u - N) / a) - (u - N) / a| ≤ Z ∧ |theta ((v - N) / a) - (v - N) / a| ≤ Z)
    (hscaled : ∀ u v : ℕ → ℝ, (∀ a ∈ s, b ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
      |∑ a ∈ s, (pairCount Y N a (u a) (v a) - S a * pairedTheta Y N a (u a) (v a))| ≤ R) :
    ∀ u v : ℕ → ℝ, (∀ a ∈ s, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
      (∑ a ∈ s, |pairCount Y N a (u a) (v a) - S a * (v a - u a) / (a : ℝ)|) ≤
        2 * (R + (s.card : ℝ) * (M * (Real.log Y + 2 * Z))) +
          (s.card : ℝ) * (((⌊b⌋₊ : ℝ) + 1) * (Real.log Y) ^ 2 + M * b) := by
  intro u v huv
  let err (a : ℕ) (u v : ℝ) := pairCount Y N a u v - S a * (v - u) / (a : ℝ)
  let loss := ((⌊b⌋₊ : ℝ) + 1) * (Real.log Y) ^ 2 + M * b
  let R' := R + (s.card : ℝ) * (M * (Real.log Y + 2 * Z))
  have hzero : ∀ a ∈ s, ∀ t : ℝ, (∀ n : ℤ, (n : ℝ) ≠ t) → err a t t = 0 := by
    intro a _ t ht
    simp [err, pairCount, primePair_zero_at_noninteger Y t N a ht]
  have hcut : ∀ a ∈ s, |err a (u a) (v a) - err a (max b (u a)) (max b (v a))| ≤ loss := by
    intro a ha'
    let d := (v a - u a) - (max b (v a) - max b (u a))
    let w := pairCount Y N a (u a) (v a) - pairCount Y N a (max b (u a)) (max b (v a))
    have hyd : |d| ≤ b := interval_length_cutoff (huv a ha').1 (huv a ha').2.1 hb
    have hyw : |w| ≤ ((⌊b⌋₊ : ℝ) + 1) * (Real.log Y) ^ 2 := by
      apply cutoff_bound _ _ (sq_nonneg _)
      intro p hp
      exact primePairCoeff_bounds hY N (ha a ha')
        ((Nat.le_floor_iff (by linarith)).mp (mem_range_succ_iff.mp hp))
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha a ha'
    have hs : |S a * d / (a : ℝ)| ≤ M * b := by
      rw [abs_div, abs_mul, abs_of_nonneg (zero_le_one.trans ha1)]
      calc
        _ ≤ |S a| * |d| := div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ha1
        _ ≤ M * b := mul_le_mul (hS a ha') hyd (abs_nonneg _) ((abs_nonneg _).trans (hS a ha'))
    have hid : err a (u a) (v a) - err a (max b (u a)) (max b (v a)) =
        w - S a * d / (a : ℝ) := by dsimp [err, w, d]; ring
    rw [hid]
    have htri : |w - S a * d / (a : ℝ)| ≤ |w| + |S a * d / (a : ℝ)| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le w (-(S a * d / (a : ℝ)))
    exact htri.trans (add_le_add hyw hs)
  have hsigned : ∀ u' v' : ℕ → ℝ, (∀ a ∈ s, b ≤ u' a ∧ u' a ≤ v' a ∧ v' a ≤ x) →
      |∑ a ∈ s, err a (u' a) (v' a)| ≤ R' := by
    intro u' v' hu'
    let eW (a : ℕ) := pairCount Y N a (u' a) (v' a) - S a * pairedTheta Y N a (u' a) (v' a)
    let eT (a : ℕ) := S a * (pairedTheta Y N a (u' a) (v' a) - (v' a - u' a) / (a : ℝ))
    have hsum : (∑ a ∈ s, err a (u' a) (v' a)) = (∑ a ∈ s, eW a) + ∑ a ∈ s, eT a := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      dsimp [err, eW, eT]
      ring
    have hT : |∑ a ∈ s, eT a| ≤ (s.card : ℝ) * (M * (Real.log Y + 2 * Z)) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _a ∈ s, M * (Real.log Y + 2 * Z) := sum_le_sum fun a ha' => by
          obtain ⟨hlo, hhi, hx1, hx2⟩ :=
            hpoint a ha' (u' a) (v' a) (hu' a ha').1 (hu' a ha').2.1 (hu' a ha').2.2
          have hdiv : (u' a - (N : ℝ)) / (a : ℝ) ≤ (v' a - (N : ℝ)) / (a : ℝ) :=
            div_le_div_of_nonneg_right (by linarith [(hu' a ha').2.1]) (Nat.cast_nonneg _)
          have hid : (v' a - (N : ℝ)) / (a : ℝ) - (u' a - (N : ℝ)) / (a : ℝ) =
              (v' a - u' a) / (a : ℝ) := by ring
          have h := interval_theta_error hY hlo hdiv hhi hx1 hx2
          rw [hid] at h
          dsimp [eT, pairedTheta]
          rw [abs_mul]
          exact mul_le_mul (hS a ha') h (abs_nonneg _) ((abs_nonneg _).trans (hS a ha'))
        _ = _ := by simp
    rw [hsum]
    exact (abs_add_le _ _).trans (add_le_add (hscaled u' v' hu') hT)
  have h := sum_abs_from_cutoff s err (fun _ => loss) hgap huv hzero hcut hsigned
  simpa [err, R', loss, mul_add] using h

private theorem log_sq_eventually (r d : ℝ) (hr : 0 < r) (hd : 0 < d) :
    ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ 2 ≤ d * x ^ r := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop 2 hr).bound hd,
    Filter.eventually_ge_atTop (1 : ℝ)] with x hx h1
  simpa only [Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log x)),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h1) _)] using hx

private theorem eventually_theta_power
    (hEstimate : ∀ y : ℝ, (73.2 : ℝ) ≤ y → |theta y - y| ≤
      Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) + Real.log 4 * Real.sqrt y +
      2 * y ^ (1 / 3 : ℝ) * Real.log y) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ y : ℝ, T ≤ y → |theta y - y| ≤ y ^ (3 / 4 : ℝ) := by
  have hlog := log_sq_eventually (1 / 4) (1 / 10) (by norm_num) (by norm_num)
  have ht : ∀ᶠ y : ℝ in Filter.atTop, (73.2 : ℝ) ≤ y ∧ |theta y - y| ≤ y ^ (3 / 4 : ℝ) := by
    filter_upwards [hlog, Filter.eventually_ge_atTop (73.2 : ℝ),
      Filter.eventually_ge_atTop (Real.exp 1)] with y hpow h73 hexp
    have h1 : 1 ≤ y := by linarith
    have hy : 0 < y := by linarith
    have hL : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy).mpr hexp
    have hL2 : 1 ≤ (Real.log y) ^ 2 := by nlinarith
    have hLy : Real.log y ≤ (Real.log y) ^ 2 := by nlinarith
    have hlog4 : Real.log 4 ≤ 3 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      norm_num at h
      exact h
    have h13 : y ^ (1 / 3 : ℝ) ≤ Real.sqrt y := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    have hpi : (1 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
    let J := Real.sqrt y * (Real.log y) ^ 2
    have hb₁ : J / (8 * Real.pi) ≤ J := div_le_self (by dsimp [J]; positivity) hpi
    have hb₂ : Real.log 4 * Real.sqrt y ≤ 3 * J := by
      have hb := mul_le_mul hlog4 (show Real.sqrt y ≤ J by
        dsimp [J]
        exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hL2)
        (Real.sqrt_nonneg _) (by norm_num)
      exact hb
    have hb₃ : 2 * y ^ (1 / 3 : ℝ) * Real.log y ≤ 2 * J := by
      dsimp [J]
      calc
        _ = 2 * (y ^ (1 / 3 : ℝ) * Real.log y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul h13 hLy (by linarith) (Real.sqrt_nonneg _)) (by norm_num)
    refine ⟨h73, (hEstimate y h73).trans ?_⟩
    have hle : 6 * J ≤ y ^ (3 / 4 : ℝ) := by
      calc
        _ ≤ 10 * J := mul_le_mul_of_nonneg_right (by norm_num) (by dsimp [J]; positivity)
        _ ≤ Real.sqrt y * y ^ (1 / 4 : ℝ) := by
          dsimp [J]
          calc
            _ = Real.sqrt y * (10 * (Real.log y) ^ 2) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
        _ = _ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num]
    dsimp [J] at hb₁ hb₂ hb₃ hle
    linarith
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp ht
  exact ⟨max 1 T, le_max_left _ _, fun y hy => (hT y ((le_max_right _ _).trans hy)).2⟩

private theorem local_prime_factor_bound (p : ℕ) :
    0 ≤ (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ∧
    (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ≤ 2 := by
  split_ifs with hp
  · have hp' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    refine ⟨div_nonneg (by linarith) (by linarith), (div_le_iff₀ (by linarith)).mpr ?_⟩
    linarith
  · norm_num

private theorem factor_product_bound (a k : ℕ) (hc : a.primeFactors.card = k) (S : ℝ) :
    |S * ∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1|
      ≤ |S| * (2 : ℝ) ^ k := by
  rw [abs_mul, abs_of_nonneg (prod_nonneg fun p _ => (local_prime_factor_bound p).1)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ ∏ _p ∈ a.primeFactors, (2 : ℝ) :=
      prod_le_prod₀ (fun p _ => (local_prime_factor_bound p).1)
        (fun p _ => (local_prime_factor_bound p).2)
    _ = _ := by rw [prod_const, hc]

private theorem power_mul_log_absorbed (A K : ℝ) (hK : 0 < K) :
    ∀ᶠ x : ℝ in Filter.atTop, K * Real.log x * x ^ (7 / 8 : ℝ) ≤ x * Real.log x ^ (-A) := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop (A + 1) (show (0 : ℝ) < 1 / 8 by norm_num)).bound
      (show (0 : ℝ) < 1 / K by positivity),
    Filter.eventually_gt_atTop (Real.exp 1)] with x h hx_exp
  have hx1 : (1 : ℝ) < x := lt_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hx_exp
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hl1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx_exp.le
  have hl : 0 < Real.log x := zero_lt_one.trans_le hl1
  have hbound : Real.log x ^ (A + 1) ≤ (1 / K) * x ^ (1 / 8 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl.le _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _)] using h
  have hp : K * Real.log x ^ (A + 1) ≤ x ^ (1 / 8 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hbound hK.le
    have hKeq : K * ((1 / K) * x ^ (1 / 8 : ℝ)) = x ^ (1 / 8 : ℝ) := by field_simp [hK.ne']
    linarith
  have hpow : Real.log x ^ (A + 1) = Real.log x * Real.log x ^ A := by
    rw [Real.rpow_add hl, Real.rpow_one, mul_comm]
  rw [hpow] at hp
  rw [Real.rpow_neg hl.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hl A)]
  calc K * Real.log x * x ^ (7 / 8 : ℝ) * Real.log x ^ A
      = x ^ (7 / 8 : ℝ) * (K * (Real.log x * Real.log x ^ A)) := by ring
    _ ≤ x ^ (7 / 8 : ℝ) * x ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hx0.le _)
    _ = x := by
        rw [← Real.rpow_add hx0, show (7 / 8 : ℝ) + 1 / 8 = 1 by norm_num, Real.rpow_one]

private theorem eventually_parameters_unif (k : ℕ) {θ : ℝ} (hθ : θ ≤ 1 / 2) (T A : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop,
      3 ≤ x ∧ 1 ≤ Real.log x ∧ 2 * (k : ℝ) * (Real.log x) ^ θ ≤ Real.log x / 16 ∧
      (Real.log x) ^ 2 ≤ x ^ (1 / 16 : ℝ) ∧ 6 ≤ x ^ (1 / 4 : ℝ) ∧
      T ≤ x ^ (1 / 2 : ℝ) ∧
      (40 + 128 * (2 : ℝ) ^ k * Real.log x) * x ^ (7 / 8 : ℝ) ≤ x * Real.log x ^ (-A) := by
  have hg : ∀ᶠ x : ℝ in Filter.atTop, max 1 ((32 * (k : ℝ)) ^ 2) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop _)
  have hq : ∀ᶠ x : ℝ in Filter.atTop, 6 ≤ x ^ (1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually (Filter.eventually_ge_atTop _)
  have hh : ∀ᶠ x : ℝ in Filter.atTop, T ≤ x ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually (Filter.eventually_ge_atTop _)
  have hKpos : (0 : ℝ) < 40 + 128 * (2 : ℝ) ^ k := by positivity
  filter_upwards [Filter.eventually_ge_atTop (3 : ℝ), hg,
    log_sq_eventually (1 / 16) 1 (by norm_num) (by norm_num), hq, hh,
    power_mul_log_absorbed A (40 + 128 * (2 : ℝ) ^ k) hKpos]
    with x hx hL hL2 hquarter hhalf htail
  have h1 := (le_max_left _ _).trans hL
  have hk2 := (le_max_right _ _).trans hL
  have hkS : 32 * (k : ℝ) ≤ Real.sqrt (Real.log x) := Real.le_sqrt_of_sq_le hk2
  have hs : (Real.log x) ^ θ ≤ Real.sqrt (Real.log x) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h1 hθ
  have htail' : (40 + 128 * (2 : ℝ) ^ k * Real.log x) * x ^ (7 / 8 : ℝ) ≤
      x * Real.log x ^ (-A) := by
    have hcoef : 40 + 128 * (2 : ℝ) ^ k * Real.log x ≤
        (40 + 128 * (2 : ℝ) ^ k) * Real.log x := by nlinarith
    exact (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (by linarith) _)).trans htail
  refine ⟨hx, h1, ?_, by simpa only [one_mul] using hL2, hquarter, hhalf, htail'⟩
  calc
    _ ≤ 2 * (k : ℝ) * Real.sqrt (Real.log x) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (32 * (k : ℝ)) * Real.sqrt (Real.log x) / 16 := by ring
    _ ≤ Real.sqrt (Real.log x) * Real.sqrt (Real.log x) / 16 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkS (Real.sqrt_nonneg _)) (by norm_num)
    _ = _ := by rw [← pow_two, Real.sq_sqrt (by linarith)]

private theorem family_size {s : Finset ℕ} {x G : ℝ} (hx : 1 ≤ x)
    (hG : 2 * G ≤ Real.log x / 16)
    (hs : s ⊆ Finset.Icc 1 ⌈Real.exp (2 * G)⌉₊) :
    (s.card : ℝ) ≤ 2 * x ^ (1 / 16 : ℝ) ∧ ∀ a ∈ s, 0 < a ∧ (a : ℝ) ≤ 2 * x ^ (1 / 16 : ℝ) := by
  have hE : Real.exp (2 * G) ≤ x ^ (1 / 16 : ℝ) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hx)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hc : (⌈Real.exp (2 * G)⌉₊ : ℝ) ≤ 2 * x ^ (1 / 16 : ℝ) := by
    have he := Nat.ceil_lt_add_one (Real.exp_nonneg (2 * G))
    linarith [Real.one_le_rpow hx (show (0 : ℝ) ≤ 1 / 16 by norm_num)]
  have hcard := card_le_card hs
  rw [Nat.card_Icc] at hcard
  have hcard' : s.card ≤ ⌈Real.exp (2 * G)⌉₊ := by omega
  exact ⟨(show (s.card : ℝ) ≤ ⌈Real.exp (2 * G)⌉₊ from by exact_mod_cast hcard').trans hc,
    fun a ha => ⟨(mem_Icc.mp (hs ha)).1,
      (show (a : ℝ) ≤ ⌈Real.exp (2 * G)⌉₊ from by exact_mod_cast (mem_Icc.mp (hs ha)).2).trans hc⟩⟩

private theorem interval_arguments {x T : ℝ} {N : ℤ} {a : ℕ} (hx : 1 ≤ x) (hT : 1 ≤ T)
    (hsize : max T (N.natAbs : ℝ) ≤ x ^ (1 / 2 : ℝ)) (ha : 0 < a)
    (haU : (a : ℝ) ≤ 2 * x ^ (1 / 16 : ℝ))
    (hθ : ∀ y : ℝ, T ≤ y → |theta y - y| ≤ y ^ (3 / 4 : ℝ))
    {u v : ℝ} (hu : 4 * x ^ (3 / 4 : ℝ) ≤ u) (huv : u ≤ v) (hv : v ≤ x) :
    0 ≤ (u - N) / a ∧ (v - N) / a ≤ x + N.natAbs ∧
    |theta ((u - N) / a) - (u - N) / a| ≤ 2 * x ^ (3 / 4 : ℝ) ∧
    |theta ((v - N) / a) - (v - N) / a| ≤ 2 * x ^ (3 / 4 : ℝ) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < a := by linarith
  have hN := (le_max_right _ _).trans hsize
  have hTN := (le_max_left _ _).trans hsize
  have habs : |(N : ℝ)| = N.natAbs := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hN_hi : (N : ℝ) ≤ N.natAbs := by rw [← habs]; exact le_abs_self _
  have hN_lo : -(N : ℝ) ≤ N.natAbs := by rw [← habs]; exact neg_le_abs _
  have hTlo : T ≤ (u - (N : ℝ)) / (a : ℝ) := by
    apply (le_div_iff₀ ha0).mpr
    calc
      _ ≤ x ^ (1 / 2 : ℝ) * (2 * x ^ (1 / 16 : ℝ)) := mul_le_mul hTN haU ha0.le (by linarith)
      _ = 2 * x ^ (9 / 16 : ℝ) := by
        rw [mul_left_comm, ← Real.rpow_add hx0, show (1 / 2 : ℝ) + 1 / 16 = 9 / 16 by norm_num]
      _ ≤ 2 * x ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) (by norm_num)
      _ ≤ _ := by
        have hp : x ^ (1 / 2 : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
        linarith
  have hd : (u - (N : ℝ)) / (a : ℝ) ≤ (v - (N : ℝ)) / (a : ℝ) :=
    div_le_div_of_nonneg_right (sub_le_sub_right huv _) ha0.le
  have hhi : (v - (N : ℝ)) / (a : ℝ) ≤ x + (N.natAbs : ℝ) := by
    apply (div_le_iff₀ ha0).mpr
    exact (show v - (N : ℝ) ≤ x + (N.natAbs : ℝ) by linarith).trans
      (le_mul_of_one_le_right (by positivity) ha1)
  have hbnd : (x + (N.natAbs : ℝ)) ^ (3 / 4 : ℝ) ≤ 2 * x ^ (3 / 4 : ℝ) := by
    have hp : x ^ (1 / 2 : ℝ) ≤ x := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx
        (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    calc
      _ ≤ (2 * x) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ (3 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ _ := by
        have h2 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
          simpa only [Real.rpow_one] using
            (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
              (show (3 / 4 : ℝ) ≤ 1 by norm_num))
        exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le _)
  have ht0 : 0 ≤ T := by linarith
  refine ⟨ht0.trans hTlo, hhi, (hθ _ hTlo).trans ?_, (hθ _ (hTlo.trans hd)).trans ?_⟩
  · exact (Real.rpow_le_rpow (ht0.trans hTlo) (hd.trans hhi) (by norm_num)).trans hbnd
  · exact (Real.rpow_le_rpow ((ht0.trans hTlo).trans hd) hhi (by norm_num)).trans hbnd

private noncomputable def weightedPairs (Y : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (⌊Y⌋₊ + 1), ∑ q ∈ Finset.range (⌊Y⌋₊ + 1),
    if p.Prime ∧ q.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧
      (p : ℤ) - N = (a : ℤ) * (q : ℤ)
    then Real.log (p : ℝ) * windowWeight Y (q : ℝ) else 0

private noncomputable def weightedMain (Y : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (⌊Y⌋₊ + 1),
    if q.Prime ∧ u ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v
    then windowWeight Y (q : ℝ) else 0

private theorem scaled_estimate {s : Finset ℕ} {Y : ℝ} (hY : 1 < Y) (N : ℤ)
    (S u v : ℕ → ℝ) {G : ℝ} (ha : ∀ a ∈ s, 0 < a)
    (h : |(∑ a ∈ s, weightedPairs Y N a (u a) (v a)) -
      ∑ a ∈ s, S a * weightedMain Y N a (u a) (v a)| ≤ G) :
    |∑ a ∈ s, (pairCount Y N a (u a) (v a) - S a * pairedTheta Y N a (u a) (v a))|
      ≤ Real.log Y * G := by
  have hid : Real.log Y * ((∑ a ∈ s, weightedPairs Y N a (u a) (v a)) -
      ∑ a ∈ s, S a * weightedMain Y N a (u a) (v a)) =
      ∑ a ∈ s, (pairCount Y N a (u a) (v a) - S a * pairedTheta Y N a (u a) (v a)) := by
    rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro a ha'
    have hleft := pair_weights_scale hY N a (u a) (v a)
    have hright := prime_weights_scale hY N (ha a ha') (u a) (v a)
    change Real.log Y * weightedPairs Y N a (u a) (v a) = _ at hleft
    change Real.log Y * weightedMain Y N a (u a) (v a) = _ at hright
    rw [hleft, mul_left_comm (Real.log Y), hright]
    rfl
  rw [← hid, abs_mul, abs_of_nonneg (Real.log_pos hY).le]
  exact mul_le_mul_of_nonneg_left h (Real.log_pos hY).le

private theorem log_scale_budget {x Y L S e A C : ℝ} (hx : 0 ≤ x) (hL : 1 ≤ L)
    (hS : 0 ≤ S) (hC : 0 ≤ C) (hlogY : Real.log Y ≤ 2 * L) :
    Real.log Y * (C * (S * x * L ^ (e - 1) * Real.log L + x * L ^ (-(A + 1)))) ≤
      2 * C * (S * x * L ^ e * Real.log L + x * L ^ (-A)) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hlogL := Real.log_nonneg hL
  have hpow (z : ℝ) : L * L ^ z = L ^ (1 + z) := by
    rw [Real.rpow_add hL0, Real.rpow_one]
  calc
    _ ≤ (2 * L) * (C * (S * x * L ^ (e - 1) * Real.log L + x * L ^ (-(A + 1)))) :=
      mul_le_mul_of_nonneg_right hlogY (by positivity)
    _ = (2 * C) * (S * x * (L * L ^ (e - 1)) * Real.log L + x * (L * L ^ (-(A + 1)))) := by ring
    _ = _ := by
      rw [hpow, hpow, show (1 : ℝ) + (e - 1) = e by ring, show (1 : ℝ) + (-(A + 1)) = -A by ring]

private theorem auxiliary_error_budget {x Y n M : ℝ} (hx : 1 ≤ x) (hY : 1 ≤ Y)
    (hL : 1 ≤ Real.log x) (hlogY : Real.log Y ≤ 2 * Real.log x)
    (hL2 : (Real.log x) ^ 2 ≤ x ^ (1 / 16 : ℝ))
    (hn0 : 0 ≤ n) (hn : n ≤ 2 * x ^ (1 / 16 : ℝ)) (hM : 0 ≤ M) :
    2 * (n * (M * (Real.log Y + 2 * (2 * x ^ (3 / 4 : ℝ))))) +
      n * (((⌊4 * x ^ (3 / 4 : ℝ)⌋₊ : ℝ) + 1) * (Real.log Y) ^ 2 + M * (4 * x ^ (3 / 4 : ℝ)))
      ≤ (40 + 32 * M) * x ^ (7 / 8 : ℝ) := by
  let X := x ^ (1 / 16 : ℝ)
  let V := x ^ (3 / 4 : ℝ)
  have hX : 1 ≤ X := Real.one_le_rpow hx (by norm_num)
  have hV : 1 ≤ V := Real.one_le_rpow hx (by norm_num)
  have hXV : X ≤ V := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hV0 : 0 ≤ V := zero_le_one.trans hV
  have hL_le : Real.log x ≤ X := by
    exact (show Real.log x ≤ (Real.log x) ^ 2 by nlinarith).trans hL2
  have hlog : Real.log Y ≤ 2 * V := by linarith
  have hlog0 := Real.log_nonneg hY
  have hlogSq : (Real.log Y) ^ 2 ≤ 4 * X := by
    calc
      _ ≤ (2 * Real.log x) ^ 2 := pow_le_pow_left₀ hlog0 hlogY _
      _ = 4 * (Real.log x) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL2 (by norm_num)
  have hceil : (⌊4 * V⌋₊ : ℝ) + 1 ≤ 5 * V := by
    linarith [Nat.floor_le (show 0 ≤ 4 * V by positivity)]
  have hshort : ((⌊4 * V⌋₊ : ℝ) + 1) * (Real.log Y) ^ 2 ≤ 20 * (V * X) := by
    calc
      _ ≤ (5 * V) * (4 * X) := mul_le_mul hceil hlogSq (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hvx : V ≤ V * X := le_mul_of_one_le_right hV0 hX
  have ht : M * (Real.log Y + 2 * (2 * V)) ≤ (6 * M) * (V * X) := by
    calc
      _ ≤ M * (6 * V) := mul_le_mul_of_nonneg_left (by linarith) hM
      _ = (6 * M) * V := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hvx (by positivity)
  have hm : M * (4 * V) ≤ (4 * M) * (V * X) := by
    rw [← mul_assoc, mul_comm M 4]
    exact mul_le_mul_of_nonneg_left hvx (by positivity)
  have hId : X * (V * X) = x ^ (7 / 8 : ℝ) := by
    dsimp [X, V]
    rw [← Real.rpow_add (zero_lt_one.trans_le hx), ← Real.rpow_add (zero_lt_one.trans_le hx)]
    congr 1; norm_num
  change 2 * (n * (M * (Real.log Y + 2 * (2 * V)))) +
    n * (((⌊4 * V⌋₊ : ℝ) + 1) * (Real.log Y) ^ 2 + M * (4 * V)) ≤ _
  calc
    _ ≤ 2 * (n * ((6 * M) * (V * X))) + n * (20 * (V * X) + (4 * M) * (V * X)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hn0) (by norm_num))
        (mul_le_mul_of_nonneg_left (add_le_add hshort hm) hn0)
    _ = n * ((20 + 16 * M) * (V * X)) := by ring
    _ ≤ (2 * X) * ((20 + 16 * M) * (V * X)) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = (40 + 32 * M) * (X * (V * X)) := by ring
    _ = _ := by rw [hId]

private theorem theta_input (y : ℝ) (hy : (73.2 : ℝ) ≤ y) : |theta y - y| ≤
    Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) + Real.log 4 * Real.sqrt y +
      2 * y ^ (1 / 3 : ℝ) * Real.log y := by
  have hz (z : ℂ) (hz : 1 / 2 < z.re) (hz₁ : z ≠ 1) : riemannZeta z ≠ 0 := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      (LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) z hz (Or.inr hz₁))
  let ψ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n
  have hψ : |ψ - y| ≤ Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) :=
    Conjectures.Goldbach.RhSchoenfeldPsi hz y hy
  have hpow := Conjectures.Goldbach.ExplicitPsiSubTheta y (by linarith)
  change 0 ≤ ψ - theta y ∧ ψ - theta y ≤ Real.log 4 * Real.sqrt y + 2 * y ^ (1 / 3 : ℝ) * Real.log y at hpow
  have hgap : |theta y - ψ| ≤ Real.log 4 * Real.sqrt y + 2 * y ^ (1 / 3 : ℝ) * Real.log y := by
    rw [abs_of_nonpos (show theta y - ψ ≤ 0 by linarith [hpow.1])]
    linarith only [hpow.2]
  exact (abs_sub_le (theta y) ψ y).trans (by linarith only [hgap, hψ])

set_option maxHeartbeats 2000000 in
theorem cor73SharpU_of_prop71 (hp71 : Prop71UStmt) : Cor73UStmt := by
  classical
  intro β θ₂ ζ ι ϱ C E k hHU B₀ A hA
  have hHU' := hHU
  obtain ⟨hH, hβ0, hβ1, hβζ, hζh, _, _⟩ := hHU'
  obtain ⟨hθ₂, hθ₂half, hζ₀, hζ₁, hi, hρ₀, hρ₁, hC, hE, hF, hk, h2F, hFρ⟩ := hH
  obtain ⟨Cw, hCw, xw, hxw, hw⟩ := hp71 β θ₂ ζ ι ϱ C E k hHU (A + 1) (by linarith)
  obtain ⟨T, hT, hTheta⟩ := eventually_theta_power theta_input
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp
    (eventually_parameters_unif k hθ₂half.le T A)
  refine ⟨4 * Cw + 1, by linarith, max xw x₁, hxw.trans (le_max_left _ _), ?_⟩
  intro x hx L Rw N hN hEven hNbd windows hWindow1 hWindowk hWindowstep u v huv
  have hxw' := (le_max_left xw x₁).trans hx
  obtain ⟨hx3, hL, hWindowbound, hL2, hquarter, hhalf, htail⟩ :=
    hx₁ x ((le_max_right xw x₁).trans hx)
  change 1 ≤ L at hL
  change 2 * (k : ℝ) * L ^ θ₂ ≤ L / 16 at hWindowbound
  change L ^ 2 ≤ x ^ (1 / 16 : ℝ) at hL2
  change (40 + 128 * (2 : ℝ) ^ k * L) * x ^ (7 / 8 : ℝ) ≤ x * L ^ (-A) at htail
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hNleL : (N.natAbs : ℝ) ≤ L := by
    calc (N.natAbs : ℝ) ≤ L ^ β := hNbd
      _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hβ1.le
      _ = L := Real.rpow_one L
  have hL_le_half : L ≤ x ^ (1 / 2 : ℝ) := by
    have hL_sq : L ≤ L ^ 2 := by nlinarith
    have h16_half : x ^ (1 / 16 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    linarith
  have hhalfN : max T (N.natAbs : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
    max_le hhalf (hNleL.trans hL_le_half)
  let Y := x + (N.natAbs : ℝ)
  let b := 4 * x ^ (3 / 4 : ℝ)
  let B := Scl71 k windows * x * L ^ (5 / 2 - C - E / 2) * Real.log L + x * L ^ (-A)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hb2 : b + 2 ≤ x := by
    have hp : x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
      rw [← Real.rpow_add hx0, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
    have h6 : 6 * x ^ (3 / 4 : ℝ) ≤ x := by
      calc
        _ = x ^ (3 / 4 : ℝ) * 6 := mul_comm _ _
        _ ≤ x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hquarter (Real.rpow_nonneg hx0.le _)
        _ = _ := hp
    have h1 : 1 ≤ x ^ (3 / 4 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    dsimp [b]
    linarith
  have hY : 1 < Y := by dsimp [Y]; linarith [Nat.cast_nonneg (α := ℝ) N.natAbs]
  have hlogY : Real.log Y ≤ 2 * L := by
    have hp : x ^ (1 / 2 : ℝ) ≤ x := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hx1 (show (1 / 2 : ℝ) ≤ 1 by norm_num))
    have hN' := (le_max_right T (N.natAbs : ℝ)).trans hhalfN
    have hy : Y ≤ x ^ 2 := by dsimp [Y]; nlinarith
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      (Real.log_le_log (zero_lt_one.trans hY) hy)
  have hsum := sum_window_growth (Real.rpow_nonneg (zero_le_one.trans hL) θ₂) windows
    hWindowk hWindowstep
  have hsum' : 2 * (∑ i ∈ Finset.Icc 1 k, windows i) ≤ Real.log x / 16 := by linarith
  have hs : Aset71 k windows ⊆ Finset.Icc 1 ⌈Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, windows i)⌉₊ :=
    Finset.filter_subset _ _
  obtain ⟨hcard, ha⟩ := family_size hx1 hsum' hs
  let Mx := (4 * L) * (2 : ℝ) ^ k
  have hMx : 0 ≤ Mx := by dsimp [Mx]; positivity
  have hSer_le : |Ser N| ≤ 4 * L := by
    rw [abs_of_nonneg (ser_nonneg N)]
    have hlin := ser_le_linear N
    linarith
  have hS : ∀ a ∈ Aset71 k windows, |Sa N a| ≤ Mx := by
    intro a ha'
    have hacard : a.primeFactors.card = k := (Finset.mem_filter.mp ha').2.2.1
    exact (factor_product_bound a k hacard (Ser N)).trans
      (mul_le_mul_of_nonneg_right hSer_le (by positivity))
  have hB₀ : 0 ≤ B₀ := by
    have hP_tmp : ParamHypS θ₂ ζ ι ϱ (1 / 11) C E ζ k :=
      ⟨hθ₂, hθ₂half, hζ₀, hζ₁, hζh, hi, hρ₀, hρ₁, by norm_num, by norm_num, hC, hE, Or.inr rfl,
        by unfold KcShiftTII.Fpar; linarith, hk, by unfold KcShiftTII.Fpar; linarith,
        by unfold KcShiftTII.Fpar; linarith⟩
    have hB2 : 2 ≤ B₀ := (paramHypS_facts hP_tmp).2.2.2.2.2.2.2.2.2.2
    linarith
  have hstart : 0 ≤ windows 1 :=
    (mul_nonneg hB₀ (Real.log_nonneg hL)).trans hWindow1
  have hWindownonneg (i : ℕ) : 1 ≤ i → i ≤ k → 0 ≤ windows i := by
    induction i with
    | zero => omega
    | succ i ih =>
      intro _ hi'
      by_cases hi0 : i = 0
      · simpa [hi0] using hstart
      · exact (mul_nonneg (by norm_num) (ih (by omega) (by omega))).trans
          (hWindowstep i (by omega) (by omega))
  have hScl : 0 ≤ Scl71 k windows := by
    unfold Scl71
    have hn : 0 ≤ ∑ i ∈ Finset.Icc 1 k, windows i := sum_nonneg fun i hi' =>
      hWindownonneg i (mem_Icc.mp hi').1 (mem_Icc.mp hi').2
    positivity
  have hBtail : x * L ^ (-A) ≤ B := by
    dsimp [B]
    have hLogL := Real.log_nonneg hL
    have hn : 0 ≤ Scl71 k windows * x * L ^ (5 / 2 - C - E / 2) * Real.log L := by positivity
    linarith
  have hscaled : ∀ u' v' : ℕ → ℝ, (∀ a ∈ Aset71 k windows, b ≤ u' a ∧ u' a ≤ v' a ∧ v' a ≤ x) →
      |∑ a ∈ Aset71 k windows, (pairCount Y N a (u' a) (v' a) -
        Sa N a * pairedTheta Y N a (u' a) (v' a))| ≤ 2 * Cw * B := by
    intro u' v' huv'
    have h := hw x hxw' N hN hEven hNbd windows hWindow1 hWindowk hWindowstep (windowWeight Y)
      (windowWeight_bounds hY) (fun _ _ h => windowWeight_mono hY h) u' v' huv'
    change |(∑ a ∈ Aset71 k windows, weightedPairs Y N a (u' a) (v' a)) -
      ∑ a ∈ Aset71 k windows, Sa N a * weightedMain Y N a (u' a) (v' a)| ≤
        Cw * (Scl71 k windows * x * L ^ (3 / 2 - C - E / 2) * Real.log L + x * L ^ (-(A + 1))) at h
    have hsc := scaled_estimate hY N (Sa N) u' v' (fun a ha' => (ha a ha').1) h
    have hB' := log_scale_budget (e := (5 / 2 - C - E / 2 : ℝ)) (A := A)
      hx0.le hL hScl hCw.le hlogY
    rw [show (5 / 2 - C - E / 2 : ℝ) - 1 = 3 / 2 - C - E / 2 by ring] at hB'
    exact hsc.trans hB'
  have haux := auxiliary_error_budget hx1 hY.le hL hlogY hL2
    (Nat.cast_nonneg (α := ℝ) (Aset71 k windows).card) hcard hMx
  have haux_eq : (40 + 32 * Mx) * x ^ (7 / 8 : ℝ) =
      (40 + 128 * (2 : ℝ) ^ k * L) * x ^ (7 / 8 : ℝ) := by
    dsimp [Mx]; ring
  have hu := abs_error_of_scaled_estimate (Aset71 k windows) N (Sa N) hY.le hb hb2
    (fun a ha' => (ha a ha').1) hS
    (fun a ha' _ _ => interval_arguments hx1 hT hhalfN (ha a ha').1 (ha a ha').2 hTheta)
    hscaled u v huv
  have hRw (a : ℕ) (r s : ℝ) : Rw x N a r s = pairCount Y N a r s :=
    primePair_as_window Y N a r s
  calc
    _ = ∑ a ∈ Aset71 k windows, |pairCount Y N a (u a) (v a) - Sa N a * (v a - u a) / (a : ℝ)| := by
      simp only [hRw]
    _ ≤ _ := hu
    _ ≤ 4 * Cw * B + (40 + 32 * Mx) * x ^ (7 / 8 : ℝ) := by
      dsimp [b] at hu ⊢
      linarith
    _ ≤ 4 * Cw * B + B := by
      rw [haux_eq]
      linarith [htail, hBtail]
    _ = (4 * Cw + 1) * B := by ring

end KcShiftUnif

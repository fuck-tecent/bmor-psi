import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1Type2S1
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1Type2S3

/-!
`Part1Type2`: Unified uniform-in-`a` Part 1 Type II bilinear AP dispersion theorem
(`part1_type2_uniform_bound`), combining:
- Stage 1 (`Part1Type2S1.part1_type2_stage1_bound`),
- Stage 2 large-`G` tail (`Part1Type2S2.part1_type2_stage2_largeG_bound`),
- Stage 2 CS + 1D Poisson + `ℓ = 0` (`Part1Type2S2.part1_type2_stage2_bound`),
- Stage 3 CS + 2D Poisson + `V ≠ 0`/`V = 0` (`Part1Type2S3.part1_type2_stage3_bound`),
and eliminating the dyadic parameter `G = 2^j` via `G ≥ 1` monotonicity.
-/

namespace MaynardPascadi.Part1Type2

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
open MaynardPascadi.Part1Type2S3

noncomputable section

/-- Complete uniform-in-`a` Part 1 Type II bilinear dispersion bound with `G, H_G, L_G`
fully eliminated in terms of `H_0 = 16 D R² T / M` and `L_0 = 8 D R T / N`. -/
theorem part1_type2_uniform_bound (K_dec : ℕ) (hKdec : 2 ≤ K_dec) :
    ∃ C_T2 : ℝ, 0 < C_T2 ∧
      ∀ {D R P₀ F₀ : ℕ} {M N T_trunc D_q D_V E_grh : ℝ}
        {D_set M_set N_set : Finset ℕ} {R_set : ℕ → Finset ℕ}
        {α β : ℕ → ℂ} {a : ℕ → ℕ → ℤ} {c : ℕ → ℕ → ℂ},
        1 ≤ D → 1 ≤ R → 2 ≤ P₀ → 1 ≤ F₀ →
        1 ≤ M → 1 ≤ N → 1 ≤ T_trunc → 1 ≤ D_q → 1 ≤ D_V → 0 ≤ E_grh →
        32 * (D : ℝ) * (R : ℝ) / M * T_trunc ≤ 1 →
        N < (D : ℝ) * (R : ℝ) →
        D_set ⊆ Finset.Icc D (2 * D) →
        (∀ d ∈ D_set, R_set d ⊆ (Finset.Icc R (2 * R)).filter (fun r : ℕ => Squarefree r ∧ d.Coprime r)) →
        (∀ d ∈ D_set, (d.divisors.card : ℝ) ≤ D_q) →
        (∀ d ∈ D_set, ∀ r ∈ R_set d, (r.divisors.card : ℝ) ≤ D_q) →
        (∀ d ∈ D_set, ∀ r ∈ R_set d, (a d r).natAbs.Coprime (d * r) ∧ ‖c d r‖ ≤ 1) →
        (∀ m ∈ M_set, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧ ‖α m‖ ≤ 1) →
        (∀ n ∈ N_set, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ ‖β n‖ ≤ 1) →
        (∀ n ∈ N_set, ∀ p ∈ n.primeFactors, P₀ ≤ p) →
        (∀ f ∈ Finset.Icc 2 F₀, ∀ ψ : DirichletCharacter ℂ f, ψ.IsPrimitive →
          ‖∑ n ∈ N_set, β n * ψ (n : ZMod f)‖ ≤ E_grh) →
        (∀ m : ℕ, 1 ≤ m → m ≤ 64 * R ^ 2 * (⌈8 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc⌉₊ + 1) →
          (m.divisors.card : ℝ) ≤ D_V) →
        let H_0 : ℝ := 16 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc
        let L_0 : ℝ := 8 * (D : ℝ) * (R : ℝ) / N * T_trunc
        let J_R : ℝ := ((Nat.log 2 (2 * R) + 1 : ℕ) : ℝ)
        let S3_core : ℝ :=
          (N ^ 3 / ((D : ℝ) * (R : ℝ) ^ 2)) * (2 * N / (D : ℝ) + 1) *
            (N ^ 2 *
              (D_q ^ 10 * D_V ^ 2 / Real.sqrt (D : ℝ) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
                (H_0 * L_0 * Real.sqrt (2 * (R : ℝ)) + H_0 + 2 * (R : ℝ)) ^ 2 +
               D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ)) + 1) * (L_0 / (D : ℝ) + 1) *
                L_0 * H_0 ^ 2 * (L_0 * Real.sqrt (2 * (R : ℝ)) + 2 * (R : ℝ)) ^ 2) +
             (D : ℝ) ^ 2 * (R : ℝ) ^ 5 * H_0 ^ 4 * L_0 ^ 2 *
               (N / (D : ℝ) + L_0 * N / (D : ℝ) + 1) * T_trunc⁻¹ ^ (K_dec - 1))
        ‖∑ d ∈ D_set, ∑ r ∈ R_set d, c d r * bilApDiscType2 M_set N_set α β (d * r) (a d r)‖ ^ 2 ≤
          C_T2 * (D : ℝ) * M *
            (N ^ 2 * D_q ^ 7 / (D : ℝ) +
             (R : ℝ) * N ^ 2 * D_q ^ 3 +
             M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (P₀ : ℝ)) +
             M * N * D_q ^ 2 / (P₀ : ℝ) +
             M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * (E_grh ^ 2 + D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) +
             M * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (F₀ : ℝ)) +
             M * D_q ^ 6 * N * J_R +
             (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
             J_R * (M * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
               Real.sqrt ((M ^ 2 * N / ((D : ℝ) * (R : ℝ))) *
                 (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
                  (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
                  Real.sqrt S3_core)))) := by
  obtain ⟨C_S1, hC_S1, hS1⟩ := part1_type2_stage1_bound K_dec hKdec
  obtain ⟨C_lg, hC_lg, hLG_bd⟩ := part1_type2_stage2_largeG_bound K_dec hKdec
  obtain ⟨C_S2, hC_S2, hS2⟩ := part1_type2_stage2_bound K_dec hKdec
  obtain ⟨C_S3, hC_S3, hS3⟩ := part1_type2_stage3_bound K_dec hKdec
  set C_osc : ℝ := Real.sqrt (C_S2 * max 1 (Real.sqrt C_S3))
  set C_T2 : ℝ := 4 * max C_S1 (max C_lg C_osc)
  refine ⟨C_T2, by positivity, ?_⟩
  intro D R P₀ F₀ M N T_trunc D_q D_V E_grh D_set M_set N_set R_set α β a c
    hD hR hP0 hF0 hM hN hT hDq hDV hEgrh hDR_M hN_lt_DR
    hDsub hRsub hτD hτR hac hMset hNset hNrough hβ_grh hτ_V
  dsimp only
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hMpos : (0 : ℝ) < M := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hTpos : (0 : ℝ) < T_trunc := by linarith
  have hlog2R_nn : 0 ≤ Real.log (2 * (R : ℝ)) := by
    apply Real.log_nonneg
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith only [hR1]
  set H_0 : ℝ := 16 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc
  set L_0 : ℝ := 8 * (D : ℝ) * (R : ℝ) / N * T_trunc
  set J_R_nat : ℕ := Nat.log 2 (2 * R) + 1
  set H_of : ℕ → ℕ := fun j => max 1 ⌈8 * (D : ℝ) * (R : ℝ) ^ 2 / (((2 ^ j : ℕ) : ℝ) * M) * T_trunc⌉₊
  set L_G : ℕ := max 1 ⌈4 * (D : ℝ) * (R : ℝ) / N * T_trunc⌉₊
  -- Properties of `L_G`
  have hLG1 : 1 ≤ L_G := le_max_left _ _
  have hLG_lo : 4 * (D : ℝ) * (R : ℝ) / N * T_trunc ≤ (L_G : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hLG_hi : (L_G : ℝ) ≤ L_0 := by
    have h4lt : (4 : ℝ) < 4 * (D : ℝ) * (R : ℝ) / N * T_trunc := by
      have h1 : (1 : ℝ) < (D : ℝ) * (R : ℝ) / N := (one_lt_div hNpos).mpr hN_lt_DR
      have h2 : 4 * (D : ℝ) * (R : ℝ) / N * T_trunc = 4 * ((D : ℝ) * (R : ℝ) / N) * T_trunc := by ring
      rw [h2]; nlinarith only [h1, hT]
    have hceil_ge : 1 ≤ ⌈4 * (D : ℝ) * (R : ℝ) / N * T_trunc⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hle := Nat.le_ceil (4 * (D : ℝ) * (R : ℝ) / N * T_trunc)
      rw [h0, Nat.cast_zero] at hle; linarith only [hle, h4lt])
    have hLG_eq : L_G = ⌈4 * (D : ℝ) * (R : ℝ) / N * T_trunc⌉₊ := max_eq_right hceil_ge
    rw [hLG_eq]
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * (D : ℝ) * (R : ℝ) / N * T_trunc)
    have hL0 : L_0 = 2 * (4 * (D : ℝ) * (R : ℝ) / N * T_trunc) := by dsimp only [L_0]; ring
    linarith only [hlt, h4lt, hL0]
  -- Properties of `H_of` for Stage 1
  have hHof : ∀ j ∈ Finset.range J_R_nat,
      1 ≤ H_of j ∧ 8 * (D : ℝ) * (R : ℝ) ^ 2 / (((2 ^ j : ℕ) : ℝ) * M) * T_trunc ≤ (H_of j : ℝ) := fun j _ =>
    ⟨le_max_left _ _, (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))⟩
  -- Apply Stage 1
  have h1_stage := hS1 hD hR hP0 hF0 hM hN hT hDq hEgrh hDsub hRsub hτD hτR hac hMset hNset hNrough hβ_grh hHof
  set S3_core : ℝ :=
    (N ^ 3 / ((D : ℝ) * (R : ℝ) ^ 2)) * (2 * N / (D : ℝ) + 1) *
      (N ^ 2 *
        (D_q ^ 10 * D_V ^ 2 / Real.sqrt (D : ℝ) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
          (H_0 * L_0 * Real.sqrt (2 * (R : ℝ)) + H_0 + 2 * (R : ℝ)) ^ 2 +
         D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ)) + 1) * (L_0 / (D : ℝ) + 1) *
          L_0 * H_0 ^ 2 * (L_0 * Real.sqrt (2 * (R : ℝ)) + 2 * (R : ℝ)) ^ 2) +
       (D : ℝ) ^ 2 * (R : ℝ) ^ 5 * H_0 ^ 4 * L_0 ^ 2 *
         (N / (D : ℝ) + L_0 * N / (D : ℝ) + 1) * T_trunc⁻¹ ^ (K_dec - 1))
  set B_osc : ℝ :=
    C_lg * (M * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) +
    C_osc * Real.sqrt ((M ^ 2 * N / ((D : ℝ) * (R : ℝ))) *
      (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
       (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
       Real.sqrt S3_core))
  -- Uniform per-`j` bound on `‖type2S1OscBlock ... (2 ^ j) (H_of j)‖ ≤ B_osc`!
  have hper_j : ∀ j ∈ Finset.range J_R_nat,
      ‖type2S1OscBlock D_set N_set R_set β a c M (2 ^ j) (H_of j)‖ ≤ B_osc := by
    intro j hj
    set G : ℕ := 2 ^ j
    have hG1 : 1 ≤ G := Nat.one_le_pow j 2 (by norm_num)
    have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG1
    have hG_ge1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG1
    by_cases hGbig : 8 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc ≤ (G : ℝ)
    · -- Case A: Large `G` ⇒ `H_of j = 1` ⇒ direct Schwartz decay!
      have harg_le1 : 8 * (D : ℝ) * (R : ℝ) ^ 2 / ((G : ℝ) * M) * T_trunc ≤ 1 := by
        have h1 : 8 * (D : ℝ) * (R : ℝ) ^ 2 / ((G : ℝ) * M) * T_trunc =
            (8 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc) / (G : ℝ) := by ring
        rw [h1, div_le_one hGpos]; exact hGbig
      have hceil_le1 : ⌈8 * (D : ℝ) * (R : ℝ) ^ 2 / ((G : ℝ) * M) * T_trunc⌉₊ ≤ 1 :=
        Nat.ceil_le.mpr (by simpa using harg_le1)
      have hHof_eq1 : H_of j = 1 := max_eq_left hceil_le1
      rw [hHof_eq1]
      have hbd := hLG_bd hD hR hG1 hM hN hT hGbig hDsub hRsub hac hNset
      have hTpow : T_trunc⁻¹ ^ K_dec ≤ T_trunc⁻¹ ^ (K_dec - 1) := by
        have hinv_le1 : T_trunc⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT
        have h1 : K_dec = (K_dec - 1) + 1 := by omega
        rw [h1, pow_succ]
        exact (mul_le_mul_of_nonneg_left hinv_le1 (by positivity)).trans_eq (mul_one _)
      have h1 : C_lg * M * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ K_dec ≤
          C_lg * (M * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := by
        have := mul_le_mul_of_nonneg_left hTpow (by positivity : 0 ≤ C_lg * M * (R : ℝ) * N ^ 2)
        linarith only [this]
      have h2 : 0 ≤ C_osc * Real.sqrt ((M ^ 2 * N / ((D : ℝ) * (R : ℝ))) *
          (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
           (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
           Real.sqrt S3_core)) := by positivity
      linarith only [hbd, h1, h2]
    · -- Case B: Active `G < 8 D R² T / M` ⇒ Stage 2 + Stage 3!
      push Not at hGbig
      have harg_gt1 : 1 < 8 * (D : ℝ) * (R : ℝ) ^ 2 / ((G : ℝ) * M) * T_trunc := by
        have h1 : 8 * (D : ℝ) * (R : ℝ) ^ 2 / ((G : ℝ) * M) * T_trunc =
            (8 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc) / (G : ℝ) := by ring
        rw [h1, one_lt_div hGpos]; exact hGbig
      have hceil_ge1 : 1 ≤ ⌈8 * (D : ℝ) * (R : ℝ) ^ 2 / ((G : ℝ) * M) * T_trunc⌉₊ :=
        Nat.one_le_iff_ne_zero.mpr (by
          intro h0
          have hle := Nat.le_ceil (8 * (D : ℝ) * (R : ℝ) ^ 2 / ((G : ℝ) * M) * T_trunc)
          rw [h0, Nat.cast_zero] at hle; linarith)
      have hHof_eq : H_of j = ⌈8 * (D : ℝ) * (R : ℝ) ^ 2 / ((G : ℝ) * M) * T_trunc⌉₊ :=
        max_eq_right hceil_ge1
      have hHG_le : (H_of j : ℝ) ≤ H_0 / (G : ℝ) := by
        rw [hHof_eq]
        have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * (D : ℝ) * (R : ℝ) ^ 2 / ((G : ℝ) * M) * T_trunc)
        have hH0G : H_0 / (G : ℝ) = 2 * (8 * (D : ℝ) * (R : ℝ) ^ 2 / ((G : ℝ) * M) * T_trunc) := by
          dsimp only [H_0]; ring
        linarith
      have h2GH_le_R : 2 * G * H_of j ≤ R := by
        have hR_le : ((2 * G * H_of j : ℕ) : ℝ) ≤ (R : ℝ) := by
          push_cast
          calc 2 * (G : ℝ) * (H_of j : ℝ) ≤ 2 * (G : ℝ) * (H_0 / (G : ℝ)) :=
                mul_le_mul_of_nonneg_left hHG_le (by positivity)
            _ = (32 * (D : ℝ) * (R : ℝ) / M * T_trunc) * (R : ℝ) := by
                dsimp only [H_0]; field_simp [hGpos.ne', hMpos.ne']; ring
            _ ≤ 1 * (R : ℝ) := mul_le_mul_of_nonneg_right hDR_M hRpos.le
            _ = (R : ℝ) := one_mul _
        exact_mod_cast hR_le
      have h2G_le_R : 2 * G ≤ R := (Nat.le_mul_of_pos_right _ (hHof j hj).1).trans h2GH_le_R
      have hHG_le_H0 : (H_of j : ℝ) ≤ H_0 :=
        hHG_le.trans (div_le_self (by positivity) hG_ge1)
      -- Check `hτ_V` for Stage 3
      have hτ_V_G : ∀ m : ℕ, 1 ≤ m → m ≤ 16 * (2 * R / G) ^ 2 * H_of j → (m.divisors.card : ℝ) ≤ D_V := by
        intro m hm1 hmle
        refine hτ_V m hm1 (hmle.trans ?_)
        have h1 : (2 * R / G) ^ 2 ≤ 4 * R ^ 2 := by
          calc (2 * R / G) ^ 2 ≤ (2 * R) ^ 2 := Nat.pow_le_pow_left (Nat.div_le_self _ _) 2
            _ = 4 * R ^ 2 := by ring
        have h2 : H_of j ≤ ⌈8 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc⌉₊ + 1 := by
          rw [hHof_eq]
          have hle : 8 * (D : ℝ) * (R : ℝ) ^ 2 / ((G : ℝ) * M) * T_trunc ≤ 8 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc := by
            have hdiv : 8 * (D : ℝ) * (R : ℝ) ^ 2 / ((G : ℝ) * M) * T_trunc =
                (8 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc) / (G : ℝ) := by ring
            rw [hdiv]; exact div_le_self (by positivity) hG_ge1
          exact (Nat.ceil_mono hle).trans (Nat.le_succ _)
        calc 16 * (2 * R / G) ^ 2 * H_of j
            ≤ 16 * (4 * R ^ 2) * (⌈8 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc⌉₊ + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 16 h1) h2
          _ = 64 * R ^ 2 * (⌈8 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc⌉₊ + 1) := by ring
      -- Apply Stage 3 and eliminate `G` via `G * (2 N / (D G) + 1) / G² ≤ 2 N / D + 1`!
      have hS3_bd := hS3 hD hR hG1 (hHof j hj).1 hLG1 hM hN hT hDq hDV h2GH_le_R hLG_lo
        hDsub hRsub hτD hτR hac hNset hτ_V_G
      have hG_cancel : (G : ℝ) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1) * (1 / (G : ℝ) ^ 2) ≤ 2 * N / (D : ℝ) + 1 := by
        have h1 : (G : ℝ) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1) * (1 / (G : ℝ) ^ 2) =
            2 * N / ((D : ℝ) * (G : ℝ) ^ 2) + 1 / (G : ℝ) := by field_simp [hDpos.ne', hGpos.ne']
        rw [h1]
        have hGsq : (1 : ℝ) ≤ (G : ℝ) ^ 2 := by nlinarith only [hG_ge1]
        exact add_le_add
          (div_le_div_of_nonneg_left (by positivity) hDpos (by nlinarith only [hDpos, hGsq]))
          (div_le_self zero_le_one hG_ge1)
      have hS3_elim : ‖type2S2OscBlock D_set N_set R_set β a c M N G (H_of j) L_G‖ ^ 2 ≤ C_S3 * S3_core := by
        refine hS3_bd.trans ?_
        -- Pull `1 / G²` out of each of the 3 inner terms!
        have hG2_pos : (0 : ℝ) < (G : ℝ) ^ 2 := by positivity
        have hRdiv : (R : ℝ) / (G : ℝ) ≤ (R : ℝ) := div_le_self hRpos.le hG_ge1
        have h2Rdiv : 2 * (R : ℝ) / (G : ℝ) ≤ 2 * (R : ℝ) := div_le_self (by positivity) hG_ge1
        have hsq2R : Real.sqrt (2 * (R : ℝ) / (G : ℝ)) ≤ Real.sqrt (2 * (R : ℝ)) := Real.sqrt_le_sqrt h2Rdiv
        have hsqDG : Real.sqrt (D : ℝ) ≤ Real.sqrt ((D : ℝ) * (G : ℝ)) :=
          Real.sqrt_le_sqrt (by nlinarith only [hDpos, hG_ge1])
        have hlogG : Real.log (2 * (R : ℝ) / (G : ℝ)) ≤ Real.log (2 * (R : ℝ)) :=
          Real.log_le_log (by positivity) h2Rdiv
        have hlogG_nn : 0 ≤ Real.log (2 * (R : ℝ) / (G : ℝ)) := by
          apply Real.log_nonneg; rw [one_le_div hGpos]; exact_mod_cast (show G ≤ 2 * R by omega)
        have hHG2_le : (H_of j : ℝ) ^ 2 ≤ (1 / (G : ℝ) ^ 2) * H_0 ^ 2 := by
          calc (H_of j : ℝ) ^ 2 ≤ (H_0 / (G : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hHG_le 2
            _ = (1 / (G : ℝ) ^ 2) * H_0 ^ 2 := by ring
        have hHG4_le : (H_of j : ℝ) ^ 4 ≤ (1 / (G : ℝ) ^ 2) * H_0 ^ 4 := by
          have h1 : (H_of j : ℝ) ^ 4 ≤ (H_0 / (G : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hHG_le 4
          have h2 : (1 / (G : ℝ) ^ 4) ≤ 1 / (G : ℝ) ^ 2 :=
            one_div_le_one_div_of_le hG2_pos (pow_le_pow_right₀ hG_ge1 (by norm_num))
          calc (H_of j : ℝ) ^ 4 ≤ (1 / (G : ℝ) ^ 4) * H_0 ^ 4 := by linarith only [h1, (show (H_0 / (G : ℝ)) ^ 4 = (1 / (G : ℝ) ^ 4) * H_0 ^ 4 by ring)]
            _ ≤ (1 / (G : ℝ) ^ 2) * H_0 ^ 4 := mul_le_mul_of_nonneg_right h2 (by positivity)
        have hT1 : D_q ^ 10 * D_V ^ 2 / Real.sqrt ((D : ℝ) * (G : ℝ)) * ((R : ℝ) / (G : ℝ)) * (L_G : ℝ) ^ 2 * (H_of j : ℝ) ^ 2 *
              ((H_of j : ℝ) * (L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + (H_of j : ℝ) + 2 * (R : ℝ) / (G : ℝ)) ^ 2 ≤
            (1 / (G : ℝ) ^ 2) * (D_q ^ 10 * D_V ^ 2 / Real.sqrt (D : ℝ) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
              (H_0 * L_0 * Real.sqrt (2 * (R : ℝ)) + H_0 + 2 * (R : ℝ)) ^ 2) := by
          have hb1 : (H_of j : ℝ) * (L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + (H_of j : ℝ) + 2 * (R : ℝ) / (G : ℝ) ≤
              H_0 * L_0 * Real.sqrt (2 * (R : ℝ)) + H_0 + 2 * (R : ℝ) := by
            have hmul := mul_le_mul (mul_le_mul hHG_le_H0 hLG_hi (Nat.cast_nonneg _) (by positivity)) hsq2R
              (Real.sqrt_nonneg _) (by positivity)
            linarith only [hmul, hHG_le_H0, h2Rdiv]
          have hsq_b := pow_le_pow_left₀ (by positivity) hb1 2
          have hL2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hLG_hi 2
          have hinv_dg : D_q ^ 10 * D_V ^ 2 / Real.sqrt ((D : ℝ) * (G : ℝ)) ≤ D_q ^ 10 * D_V ^ 2 / Real.sqrt (D : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hDpos) hsqDG
          calc _ ≤ D_q ^ 10 * D_V ^ 2 / Real.sqrt (D : ℝ) * (R : ℝ) * L_0 ^ 2 * ((1 / (G : ℝ) ^ 2) * H_0 ^ 2) *
                (H_0 * L_0 * Real.sqrt (2 * (R : ℝ)) + H_0 + 2 * (R : ℝ)) ^ 2 := by
                refine mul_le_mul ?_ hsq_b (by positivity) (by positivity)
                refine mul_le_mul ?_ hHG2_le (by positivity) (by positivity)
                refine mul_le_mul ?_ hL2 (by positivity) (by positivity)
                exact mul_le_mul hinv_dg hRdiv (by positivity) (by positivity)
            _ = _ := by ring
        have hT2 : D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ) / (G : ℝ)) + 1) * ((L_G : ℝ) / ((D : ℝ) * (G : ℝ)) + 1) *
              (L_G : ℝ) * (H_of j : ℝ) ^ 2 * ((L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + 2 * (R : ℝ) / (G : ℝ)) ^ 2 ≤
            (1 / (G : ℝ) ^ 2) * (D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ)) + 1) * (L_0 / (D : ℝ) + 1) *
              L_0 * H_0 ^ 2 * (L_0 * Real.sqrt (2 * (R : ℝ)) + 2 * (R : ℝ)) ^ 2) := by
          have hb2 : (L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + 2 * (R : ℝ) / (G : ℝ) ≤
              L_0 * Real.sqrt (2 * (R : ℝ)) + 2 * (R : ℝ) := by
            have hmul := mul_le_mul hLG_hi hsq2R (Real.sqrt_nonneg _) (by positivity)
            linarith only [hmul, h2Rdiv]
          have hsq_b := pow_le_pow_left₀ (by positivity) hb2 2
          have hLDG : (L_G : ℝ) / ((D : ℝ) * (G : ℝ)) + 1 ≤ L_0 / (D : ℝ) + 1 := by
            exact add_le_add (div_le_div₀ (by positivity) hLG_hi hDpos (by nlinarith only [hDpos, hG_ge1])) le_rfl
          calc _ ≤ D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ)) + 1) * (L_0 / (D : ℝ) + 1) *
                L_0 * ((1 / (G : ℝ) ^ 2) * H_0 ^ 2) * (L_0 * Real.sqrt (2 * (R : ℝ)) + 2 * (R : ℝ)) ^ 2 := by
                refine mul_le_mul ?_ hsq_b (by positivity) (by positivity)
                refine mul_le_mul ?_ hHG2_le (by positivity) (by positivity)
                refine mul_le_mul ?_ hLG_hi (Nat.cast_nonneg _) (by positivity)
                refine mul_le_mul ?_ hLDG (by positivity) (by positivity)
                exact mul_le_mul_of_nonneg_left (by linarith only [hlogG]) (by positivity)
            _ = _ := by ring
        have hT3 : (D : ℝ) ^ 2 * (R : ℝ) ^ 5 / (G : ℝ) ^ 3 * (H_of j : ℝ) ^ 4 * (L_G : ℝ) ^ 2 *
              (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1) ≤
            (1 / (G : ℝ) ^ 2) * ((D : ℝ) ^ 2 * (R : ℝ) ^ 5 * H_0 ^ 4 * L_0 ^ 2 *
              (N / (D : ℝ) + L_0 * N / (D : ℝ) + 1) * T_trunc⁻¹ ^ (K_dec - 1)) := by
          have hG3 : (1 : ℝ) ≤ (G : ℝ) ^ 3 := by nlinarith only [hG_ge1, hG2_pos]
          have hR5 : (D : ℝ) ^ 2 * (R : ℝ) ^ 5 / (G : ℝ) ^ 3 ≤ (D : ℝ) ^ 2 * (R : ℝ) ^ 5 :=
            div_le_self (by positivity) hG3
          have hL2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hLG_hi 2
          have hbr : N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1 ≤
              N / (D : ℝ) + L_0 * N / (D : ℝ) + 1 := by
            exact add_le_add (add_le_add (div_le_div_of_nonneg_left hNpos.le hDpos (by nlinarith only [hDpos, hG_ge1]))
              (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hLG_hi hNpos.le) hDpos (by nlinarith only [hDpos, hG_ge1]))) le_rfl
          calc _ ≤ (D : ℝ) ^ 2 * (R : ℝ) ^ 5 * ((1 / (G : ℝ) ^ 2) * H_0 ^ 4) * L_0 ^ 2 *
                (N / (D : ℝ) + L_0 * N / (D : ℝ) + 1) * T_trunc⁻¹ ^ (K_dec - 1) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                refine mul_le_mul ?_ hbr (by positivity) (by positivity)
                refine mul_le_mul ?_ hL2 (by positivity) (by positivity)
                exact mul_le_mul hR5 hHG4_le (by positivity) (by positivity)
            _ = _ := by ring
        set inner0 : ℝ :=
          N ^ 2 *
            (D_q ^ 10 * D_V ^ 2 / Real.sqrt (D : ℝ) * (R : ℝ) * L_0 ^ 2 * H_0 ^ 2 *
              (H_0 * L_0 * Real.sqrt (2 * (R : ℝ)) + H_0 + 2 * (R : ℝ)) ^ 2 +
             D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ)) + 1) * (L_0 / (D : ℝ) + 1) *
              L_0 * H_0 ^ 2 * (L_0 * Real.sqrt (2 * (R : ℝ)) + 2 * (R : ℝ)) ^ 2) +
          (D : ℝ) ^ 2 * (R : ℝ) ^ 5 * H_0 ^ 4 * L_0 ^ 2 *
            (N / (D : ℝ) + L_0 * N / (D : ℝ) + 1) * T_trunc⁻¹ ^ (K_dec - 1)
        have hinner_le : N ^ 2 *
              (D_q ^ 10 * D_V ^ 2 / Real.sqrt ((D : ℝ) * (G : ℝ)) * ((R : ℝ) / (G : ℝ)) * (L_G : ℝ) ^ 2 * (H_of j : ℝ) ^ 2 *
                ((H_of j : ℝ) * (L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + (H_of j : ℝ) + 2 * (R : ℝ) / (G : ℝ)) ^ 2 +
               D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ) / (G : ℝ)) + 1) * ((L_G : ℝ) / ((D : ℝ) * (G : ℝ)) + 1) *
                (L_G : ℝ) * (H_of j : ℝ) ^ 2 * ((L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + 2 * (R : ℝ) / (G : ℝ)) ^ 2) +
            (D : ℝ) ^ 2 * (R : ℝ) ^ 5 / (G : ℝ) ^ 3 * (H_of j : ℝ) ^ 4 * (L_G : ℝ) ^ 2 *
              (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1) ≤
            (1 / (G : ℝ) ^ 2) * inner0 := by
          have h12 := add_le_add hT1 hT2
          have hmul := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ N ^ 2)
          have h123 := add_le_add hmul hT3
          dsimp only [inner0]; linarith only [h123]
        calc C_S3 * ((G : ℝ) * N ^ 3 / ((D : ℝ) * (R : ℝ) ^ 2)) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1) * _
            ≤ C_S3 * ((G : ℝ) * N ^ 3 / ((D : ℝ) * (R : ℝ) ^ 2)) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1) *
                ((1 / (G : ℝ) ^ 2) * inner0) := mul_le_mul_of_nonneg_left hinner_le (by positivity)
          _ = C_S3 * (N ^ 3 / ((D : ℝ) * (R : ℝ) ^ 2)) *
                ((G : ℝ) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1) * (1 / (G : ℝ) ^ 2)) * inner0 := by ring
          _ ≤ C_S3 * (N ^ 3 / ((D : ℝ) * (R : ℝ) ^ 2)) * (2 * N / (D : ℝ) + 1) * inner0 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG_cancel (by positivity)) (by positivity)
          _ = C_S3 * S3_core := by dsimp only [S3_core, inner0]; ring
      have hS3_norm : ‖type2S2OscBlock D_set N_set R_set β a c M N G (H_of j) L_G‖ ≤
          Real.sqrt C_S3 * Real.sqrt S3_core := by
        rw [← Real.sqrt_mul hC_S3.le]
        calc ‖type2S2OscBlock D_set N_set R_set β a c M N G (H_of j) L_G‖
            = Real.sqrt (‖type2S2OscBlock D_set N_set R_set β a c M N G (H_of j) L_G‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (C_S3 * S3_core) := Real.sqrt_le_sqrt hS3_elim
      -- Apply Stage 2 and eliminate `G` via `H_of j ≤ H_0` and `1 ≤ G`!
      have hS2_bd := hS2 hD hR hG1 (hHof j hj).1 hLG1 hM hN hT h2GH_le_R hN_lt_DR hLG_lo hDsub hRsub hac hNset
      have hS2_elim : ‖type2S1OscBlock D_set N_set R_set β a c M G (H_of j)‖ ^ 2 ≤
          C_osc ^ 2 * ((M ^ 2 * N / ((D : ℝ) * (R : ℝ))) *
            (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
             (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
             Real.sqrt S3_core)) := by
        have hCosc_sq : C_osc ^ 2 = C_S2 * max 1 (Real.sqrt C_S3) := Real.sq_sqrt (by positivity)
        rw [hCosc_sq]
        have h1 : N ^ 2 * (H_of j : ℝ) ^ 2 ≤ N ^ 2 * H_0 ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hHG_le_H0 2) (by positivity)
        have h2 : (H_of j : ℝ) * N ^ 3 / ((D : ℝ) * (G : ℝ)) ≤ H_0 * N ^ 3 / (D : ℝ) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hHG_le_H0 (by positivity)) hDpos (by nlinarith only [hDpos, hG_ge1])
        have h3 : (D : ℝ) * (R : ℝ) ^ 2 / (G : ℝ) * N ^ 2 * (H_of j : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) ≤
            (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) hHG_le_H0 2) (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) hG_ge1) (by positivity)
        have hsum_in : N ^ 2 * (H_of j : ℝ) ^ 2 + (H_of j : ℝ) * N ^ 3 / ((D : ℝ) * (G : ℝ)) +
              (D : ℝ) * (R : ℝ) ^ 2 / (G : ℝ) * N ^ 2 * (H_of j : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
              ‖type2S2OscBlock D_set N_set R_set β a c M N G (H_of j) L_G‖ ≤
            max 1 (Real.sqrt C_S3) *
              (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
               (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
               Real.sqrt S3_core) := by
          have hle1 : (1 : ℝ) ≤ max 1 (Real.sqrt C_S3) := le_max_left _ _
          have hle2 : Real.sqrt C_S3 ≤ max 1 (Real.sqrt C_S3) := le_max_right _ _
          have hm1 : N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
              (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) ≤
              max 1 (Real.sqrt C_S3) * (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
                (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := by
            have := mul_le_mul_of_nonneg_right hle1 (by positivity : 0 ≤ N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
              (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1))
            linarith only [this]
          have hm2 : Real.sqrt C_S3 * Real.sqrt S3_core ≤ max 1 (Real.sqrt C_S3) * Real.sqrt S3_core :=
            mul_le_mul_of_nonneg_right hle2 (Real.sqrt_nonneg _)
          linarith only [h1, h2, h3, hS3_norm, hm1, hm2]
        calc ‖type2S1OscBlock D_set N_set R_set β a c M G (H_of j)‖ ^ 2
            ≤ C_S2 * (M ^ 2 * N / ((D : ℝ) * (R : ℝ))) * _ := hS2_bd
          _ ≤ C_S2 * (M ^ 2 * N / ((D : ℝ) * (R : ℝ))) *
                (max 1 (Real.sqrt C_S3) *
                  (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
                   (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
                   Real.sqrt S3_core)) := mul_le_mul_of_nonneg_left hsum_in (by positivity)
          _ = _ := by ring
      have hS2_norm : ‖type2S1OscBlock D_set N_set R_set β a c M G (H_of j)‖ ≤
          C_osc * Real.sqrt ((M ^ 2 * N / ((D : ℝ) * (R : ℝ))) *
            (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
             (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
             Real.sqrt S3_core)) := by
        calc ‖type2S1OscBlock D_set N_set R_set β a c M G (H_of j)‖
            = Real.sqrt (‖type2S1OscBlock D_set N_set R_set β a c M G (H_of j)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (C_osc ^ 2 * _) := Real.sqrt_le_sqrt hS2_elim
          _ = C_osc * Real.sqrt _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hnn : 0 ≤ C_lg * (M * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := by positivity
      linarith only [hS2_norm, hnn]
  -- Sum `hper_j` over `j ∈ Finset.range J_R_nat` and plug into Stage 1!
  have hsum_j : (∑ j ∈ Finset.range J_R_nat, ‖type2S1OscBlock D_set N_set R_set β a c M (2 ^ j) (H_of j)‖) ≤
      (J_R_nat : ℝ) * B_osc := by
    calc _ ≤ ∑ _j ∈ Finset.range J_R_nat, B_osc := Finset.sum_le_sum hper_j
      _ = (J_R_nat : ℝ) * B_osc := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  set M_all : ℝ := max C_S1 (max C_lg C_osc)
  have hB_le : B_osc ≤ M_all * (M * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
      Real.sqrt ((M ^ 2 * N / ((D : ℝ) * (R : ℝ))) *
        (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
         (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
         Real.sqrt S3_core))) := by
    have h1 : C_lg ≤ M_all := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : C_osc ≤ M_all := le_trans (le_max_right _ _) (le_max_right _ _)
    have hm1 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ M * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1))
    have hm2 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg ((M ^ 2 * N / ((D : ℝ) * (R : ℝ))) *
      (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
       (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
       Real.sqrt S3_core)))
    dsimp only [B_osc]; linarith only [hm1, hm2]
  set E_S1 : ℝ := N ^ 2 * D_q ^ 7 / (D : ℝ) + (R : ℝ) * N ^ 2 * D_q ^ 3 +
    M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (P₀ : ℝ)) + M * N * D_q ^ 2 / (P₀ : ℝ) +
    M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * (E_grh ^ 2 + D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) +
    M * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (F₀ : ℝ)) + M * D_q ^ 6 * N * (J_R_nat : ℝ) +
    (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)
  have hE1_nn : 0 ≤ E_S1 := by
    have hP0pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast (show 0 < P₀ by omega)
    positivity
  have hCS1_le : C_S1 * E_S1 ≤ M_all * E_S1 := mul_le_mul_of_nonneg_right (le_max_left _ _) hE1_nn
  have htot_in : C_S1 * E_S1 + ∑ j ∈ Finset.range J_R_nat, ‖type2S1OscBlock D_set N_set R_set β a c M (2 ^ j) (H_of j)‖ ≤
      M_all * (E_S1 + (J_R_nat : ℝ) * (M * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
        Real.sqrt ((M ^ 2 * N / ((D : ℝ) * (R : ℝ))) *
          (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
           (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
           Real.sqrt S3_core)))) := by
    have h2 := mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg J_R_nat)
    linarith only [hCS1_le, hsum_j, h2]
  calc ‖∑ d ∈ D_set, ∑ r ∈ R_set d, c d r * bilApDiscType2 M_set N_set α β (d * r) (a d r)‖ ^ 2
      ≤ 4 * (D : ℝ) * M * (C_S1 * E_S1 +
          ∑ j ∈ Finset.range J_R_nat, ‖type2S1OscBlock D_set N_set R_set β a c M (2 ^ j) (H_of j)‖) := h1_stage
    _ ≤ 4 * (D : ℝ) * M * (M_all * (E_S1 + (J_R_nat : ℝ) * (M * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
          Real.sqrt ((M ^ 2 * N / ((D : ℝ) * (R : ℝ))) *
            (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
             (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
             Real.sqrt S3_core))))) := mul_le_mul_of_nonneg_left htot_in (by positivity)
    _ = C_T2 * (D : ℝ) * M * (E_S1 + (J_R_nat : ℝ) * (M * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
          Real.sqrt ((M ^ 2 * N / ((D : ℝ) * (R : ℝ))) *
            (N ^ 2 * H_0 ^ 2 + H_0 * N ^ 3 / (D : ℝ) +
             (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * H_0 ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
             Real.sqrt S3_core)))) := by dsimp only [C_T2, M_all]; ring

end
end MaynardPascadi.Part1Type2

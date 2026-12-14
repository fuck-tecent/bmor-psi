import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.TypeILargeModuliCoprime
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.GeneralTypeIDifference

/-!
# Module 7I: Large-Moduli General Type I Comparison Difference up to D <= N^(2 - delta)

Integrates Module 4E (TypeILargeModuliCoprime.lean) into Module 7H's general-modulus
Type I comparison framework, upgrading the Type I level of distribution from D <= N^(1 - alpha)
to the full Heath-Brown (2001) range D <= N^(2 - delta) (equivalently D <= X^(2/3 - delta/3)):

1. Per-modulus decomposition lemma abs_typeI_diff_general_split_le separating the
   coprimeCubicDivSet error from the smoothCompTypeISum error.
2. Summed general-modulus large-moduli bound sum_abs_typeI_diff_general_large_moduli
   over all squarefree d in [1, D] for D <= N^(2 - delta).
3. Power-saving o(N^2 / (log N + 2)^k) convergence for arbitrary log powers k:
   - tendsto_typeI_diff_general_large_moduli_log_div_sq_zero (all squarefree d <= D(N)),
   - tendsto_typeI_diff_smooth_large_moduli_log_div_sq_zero (smooth d | primorial Y),
   - abs_weighted_typeI_diff_sub_discrepancy_large_moduli (general bounded weights alpha(d)).
-/

namespace HeathBrown2001

open Finset Filter Topology

/-! ## Section 1: Per-Modulus Split and Summed Large-Moduli Type I Difference -/

/-- Per-modulus triangle-inequality split separating the cubic Type I error from the
    smooth comparison Type I error for any squarefree Q and squarefree d. -/
lemma abs_typeI_diff_general_split_le {N X Q d : ℕ} (hX : 1 ≤ X)
    (hQ : Squarefree Q) (hd : Squarefree d) :
    |((coprimeCubicDivSet N d).card : ℝ) - compScale N X Q * smoothCompTypeISum X Q d -
        typeIMainDiscrepancy Q d * (N : ℝ) ^ 2| ≤
      |((coprimeCubicDivSet N d).card : ℝ) - coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2| +
        compScale N X Q *
          ((5 : ℝ) ^ Q.primeFactors.card + ∏ p ∈ Q.primeFactors, compEulerFactor p) := by
  have hE_pos : 0 < ∏ p ∈ Q.primeFactors, compEulerFactor p :=
    Finset.prod_pos (fun p _ => compEulerFactor_pos p)
  set d₁ : ℕ := Nat.gcd d Q
  set d₂ : ℕ := d / d₁
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd.ne_zero
  have hd₁_pos : 1 ≤ d₁ := Nat.gcd_pos_of_pos_left Q hd_pos
  have hd₂_pos : 1 ≤ d₂ := Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left d Q)) hd₁_pos
  have hd_eq : d₁ * d₂ = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d Q)
  have hcop : Nat.Coprime d₁ d₂ :=
    (coprime_div_gcd_of_squarefree (Q := Q) hd).coprime_dvd_left (Nat.gcd_dvd_right d Q)
  have hdens_mul : typeIDensity d = typeIDensity d₁ * typeIDensity d₂ := by
    rw [← hd_eq]
    exact typeIDensity_mul_of_coprime (by omega) (by omega) hcop
  have hB := abs_smoothCompTypeISum_general_le (X := X) hQ hd
  have hX_ne : (X : ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
  have hE_ne : (∏ p ∈ Q.primeFactors, compEulerFactor p) ≠ 0 := hE_pos.ne'
  have hmain_B : compScale N X Q *
      (((X : ℝ) / (d₂ : ℝ)) * (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d₁) =
      coprimeLatticeDensity 1 * typeIDensity d₁ * (1 / (d₂ : ℝ)) * (N : ℝ) ^ 2 := by
    unfold compScale
    field_simp [hX_ne, hE_ne]
  have hmain_diff : coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2 -
      coprimeLatticeDensity 1 * typeIDensity d₁ * (1 / (d₂ : ℝ)) * (N : ℝ) ^ 2 =
      typeIMainDiscrepancy Q d * (N : ℝ) ^ 2 := by
    unfold typeIMainDiscrepancy
    rw [hdens_mul]
    ring
  have hsplit : ((coprimeCubicDivSet N d).card : ℝ) - compScale N X Q * smoothCompTypeISum X Q d -
      typeIMainDiscrepancy Q d * (N : ℝ) ^ 2 =
      (((coprimeCubicDivSet N d).card : ℝ) - coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2) -
      compScale N X Q * (smoothCompTypeISum X Q d -
        ((X : ℝ) / (d₂ : ℝ)) * (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d₁) := by
    rw [mul_sub, hmain_B, ← hmain_diff]
    ring
  rw [hsplit]
  have htri := abs_sub
    (((coprimeCubicDivSet N d).card : ℝ) - coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2)
    (compScale N X Q * (smoothCompTypeISum X Q d -
      ((X : ℝ) / (d₂ : ℝ)) * (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d₁))
  rw [abs_mul, abs_of_nonneg (compScale_nonneg N X Q)] at htri
  have hB' := mul_le_mul_of_nonneg_left hB (compScale_nonneg N X Q)
  have hdens_le : (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d₁ ≤
      ∏ p ∈ Q.primeFactors, compEulerFactor p := by
    simpa using mul_le_mul_of_nonneg_left
      (typeIDensity_le_one (hQ.squarefree_of_dvd (Nat.gcd_dvd_right d Q))) hE_pos.le
  have hB'' : compScale N X Q *
      ((5 : ℝ) ^ Q.primeFactors.card +
        (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d₁) ≤
      compScale N X Q *
        ((5 : ℝ) ^ Q.primeFactors.card + ∏ p ∈ Q.primeFactors, compEulerFactor p) :=
    mul_le_mul_of_nonneg_left (by linarith) (compScale_nonneg N X Q)
  linarith

/-- Summed general-modulus large-moduli Type I difference bound up to D <= N^(2 - delta):
    for every 0 < delta < 1, there exist C > 0 and theta > 0 such that for all N >= 2,
    X >= 1, 1 <= D <= N^(2 - delta), and squarefree Q,
      sum_{d <= D, sqf} |#(coprimeCubicDivSet N d) - compScale * smoothCompTypeISum - disc * N^2|
        <= C * N^(2 - theta) + D * compScale * (5^omega(Q) + prod_{p | Q} compEulerFactor p). -/
theorem sum_abs_typeI_diff_general_large_moduli {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (C θ : ℝ), 0 < C ∧ 0 < θ ∧ ∀ (N X Q D : ℕ), 2 ≤ N → 1 ≤ X → 1 ≤ D →
      Squarefree Q → (D : ℝ) ≤ (N : ℝ) ^ (2 - δ) →
      (∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
        |((coprimeCubicDivSet N d).card : ℝ) - compScale N X Q * smoothCompTypeISum X Q d -
          typeIMainDiscrepancy Q d * (N : ℝ) ^ 2|) ≤
        C * (N : ℝ) ^ (2 - θ) +
          (D : ℝ) * (compScale N X Q *
            ((5 : ℝ) ^ Q.primeFactors.card + ∏ p ∈ Q.primeFactors, compEulerFactor p)) := by
  obtain ⟨C, θ, hC_pos, hθ_pos, hmain⟩ :=
    sum_abs_coprimeCubicDivSet_sub_main_power_saving hδ0 hδ1
  refine ⟨C, θ, hC_pos, hθ_pos, fun N X Q D hN hX hD hQ hD_le => ?_⟩
  have hE_pos : 0 < ∏ p ∈ Q.primeFactors, compEulerFactor p :=
    Finset.prod_pos (fun p _ => compEulerFactor_pos p)
  have h1 := Finset.sum_le_sum (s := (Finset.Icc 1 D).filter Squarefree) (fun d hd =>
    abs_typeI_diff_general_split_le (N := N) hX hQ (Finset.mem_filter.mp hd).2)
  rw [Finset.sum_add_distrib] at h1
  have hA := hmain N D hN hD hD_le
  have hB : ∑ _d ∈ (Finset.Icc 1 D).filter Squarefree,
        compScale N X Q *
          ((5 : ℝ) ^ Q.primeFactors.card + ∏ p ∈ Q.primeFactors, compEulerFactor p) ≤
      (D : ℝ) * (compScale N X Q *
        ((5 : ℝ) ^ Q.primeFactors.card + ∏ p ∈ Q.primeFactors, compEulerFactor p)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.Icc 1 D).filter Squarefree).card : ℝ) ≤ (D : ℝ) := by
      have hle : ((Finset.Icc 1 D).filter Squarefree).card ≤ (Finset.Icc 1 D).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at hle
      exact_mod_cast hle
    exact mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (compScale_nonneg N X Q) (by positivity))
  linarith

/-! ## Section 2: Power-Saving Asymptotics at X = 3 * N^3 up to D <= N^(2 - delta) -/

/-- Nonnegativity of mainTermConst Y for all Y. -/
lemma mainTermConst_nonneg (Y : ℕ) : 0 ≤ mainTermConst Y := by
  unfold mainTermConst
  have h1 : 0 ≤ coprimeLatticeDensity 1 := coprimeLatticeDensity_one_pos.le
  have h2 : 0 < ∏ p ∈ primeSet Y, (1 - 1 / (p : ℝ) ^ 2) := prod_one_sub_inv_sq_pos Y
  have h3 : 0 ≤ ∏ p ∈ primeSet Y, localFactor p :=
    Finset.prod_nonneg (fun p hp => by
      have hcomp : localFactor p = (1 - 1 / (p : ℝ) ^ 2) * (compEulerFactor p)⁻¹ :=
        (localFactor_eq_coprime_mul_inv_compEulerFactor (Finset.mem_filter.mp hp).2).symm
      rw [hcomp]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have h1p : 0 ≤ 1 - 1 / (p : ℝ) ^ 2 := by
        have : 1 / (p : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
        linarith
      exact mul_nonneg h1p (inv_nonneg.mpr (compEulerFactor_pos p).le))
  positivity

/-- Explicit power-saving bound at X = 3 * N^3 and Q = primorial Y for D <= N^(2 - delta). -/
theorem sum_abs_typeI_diff_general_large_moduli_power_saving (Y : ℕ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (C θ : ℝ), 0 < C ∧ 0 < θ ∧ ∀ (N D : ℕ), 2 ≤ N → 1 ≤ D →
      (D : ℝ) ≤ (N : ℝ) ^ (2 - δ) →
      (∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
        |((coprimeCubicDivSet N d).card : ℝ) -
          compScale N (3 * N ^ 3) (primorial Y) * smoothCompTypeISum (3 * N ^ 3) (primorial Y) d -
          typeIMainDiscrepancy (primorial Y) d * (N : ℝ) ^ 2|) ≤
        C * (N : ℝ) ^ (2 - θ) := by
  obtain ⟨C₀, θ₀, hC₀_pos, hθ₀_pos, hmain⟩ :=
    sum_abs_typeI_diff_general_large_moduli hδ0 hδ1
  set Q : ℕ := primorial Y
  have hQ : Squarefree Q := squarefree_primorial Y
  have hE_pos : 0 < ∏ p ∈ Q.primeFactors, compEulerFactor p :=
    Finset.prod_pos (fun p _ => compEulerFactor_pos p)
  set K_Q : ℝ := (5 : ℝ) ^ Q.primeFactors.card + ∏ p ∈ Q.primeFactors, compEulerFactor p
  have hK_nn : 0 ≤ K_Q := by positivity
  set C_Q : ℝ := mainTermConst Y * K_Q
  have hC_Q_nn : 0 ≤ C_Q := mul_nonneg (mainTermConst_nonneg Y) hK_nn
  refine ⟨C₀ + C_Q, min θ₀ 1, by positivity, lt_min hθ₀_pos (by norm_num),
    fun N D hN hD hD_le => ?_⟩
  have hX1 : 1 ≤ 3 * N ^ 3 := by
    have : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N (by omega)
    omega
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hbound := hmain N (3 * N ^ 3) Q D hN hX1 hD hQ hD_le
  -- Bound Term 1: C₀ * N^(2 - θ₀) <= C₀ * N^(2 - min θ₀ 1).
  have hT1 : C₀ * (N : ℝ) ^ (2 - θ₀) ≤ C₀ * (N : ℝ) ^ (2 - min θ₀ 1) := by
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 ?_) hC₀_pos.le
    linarith [min_le_left θ₀ 1]
  -- Bound Term 2: D * compScale N (3 * N^3) Q * K_Q <= C_Q * N^(1 - δ) <= C_Q * N^(2 - min θ₀ 1).
  have hT2 : (D : ℝ) * (compScale N (3 * N ^ 3) Q * K_Q) ≤ C_Q * (N : ℝ) ^ (2 - min θ₀ 1) := by
    have hscale := compScale_mul_X_eq N (3 * N ^ 3) Y hX1
    have hX_pos : (0 : ℝ) < ((3 * N ^ 3 : ℕ) : ℝ) := by exact_mod_cast hX1
    have hcs : compScale N (3 * N ^ 3) Q =
        mainTermConst Y * (N : ℝ) ^ 2 / ((3 * N ^ 3 : ℕ) : ℝ) := by
      rw [eq_div_iff hX_pos.ne']
      exact hscale
    have hcs_le : compScale N (3 * N ^ 3) Q ≤ mainTermConst Y / (N : ℝ) := by
      rw [hcs, div_le_div_iff₀ hX_pos hN_pos]
      have hcast : ((3 * N ^ 3 : ℕ) : ℝ) = 3 * (N : ℝ) ^ 3 := by push_cast; ring
      rw [hcast]
      have hM_nn := mainTermConst_nonneg Y
      nlinarith [sq_nonneg (N : ℝ)]
    have hpow : (N : ℝ) ^ (2 - δ) / (N : ℝ) = (N : ℝ) ^ (1 - δ) := by
      calc (N : ℝ) ^ (2 - δ) / (N : ℝ)
          = (N : ℝ) ^ (2 - δ) / (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((2 - δ) - 1) := (Real.rpow_sub hN_pos (2 - δ) 1).symm
        _ = (N : ℝ) ^ (1 - δ) := by congr 1; ring
    calc (D : ℝ) * (compScale N (3 * N ^ 3) Q * K_Q)
        ≤ (N : ℝ) ^ (2 - δ) * ((mainTermConst Y / (N : ℝ)) * K_Q) := by
          refine mul_le_mul hD_le (mul_le_mul_of_nonneg_right hcs_le hK_nn)
            (mul_nonneg (compScale_nonneg _ _ _) hK_nn) (by positivity)
      _ = C_Q * ((N : ℝ) ^ (2 - δ) / (N : ℝ)) := by dsimp [C_Q]; ring
      _ = C_Q * (N : ℝ) ^ (1 - δ) := by rw [hpow]
      _ ≤ C_Q * (N : ℝ) ^ (2 - min θ₀ 1) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 ?_) hC_Q_nn
          linarith [min_le_right θ₀ 1]
  linarith [show (C₀ + C_Q) * (N : ℝ) ^ (2 - min θ₀ 1) =
      C₀ * (N : ℝ) ^ (2 - min θ₀ 1) + C_Q * (N : ℝ) ^ (2 - min θ₀ 1) by ring]

/-- Weighted general-modulus large-moduli Type I comparison bound for any bounded weight alpha(d)
    (such as moebius d with B = 1) up to D <= N^(2 - delta). -/
theorem abs_weighted_typeI_diff_sub_discrepancy_large_moduli (Y : ℕ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (C θ : ℝ), 0 < C ∧ 0 < θ ∧ ∀ (N D : ℕ) (α : ℕ → ℝ) (B : ℝ),
      2 ≤ N → 1 ≤ D → (D : ℝ) ≤ (N : ℝ) ^ (2 - δ) → 0 ≤ B →
      (∀ d ∈ (Finset.Icc 1 D).filter Squarefree, |α d| ≤ B) →
      |(∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
          α d * (((coprimeCubicDivSet N d).card : ℝ) -
            compScale N (3 * N ^ 3) (primorial Y) *
              smoothCompTypeISum (3 * N ^ 3) (primorial Y) d)) -
        (N : ℝ) ^ 2 * (∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
          α d * typeIMainDiscrepancy (primorial Y) d)| ≤
        B * C * (N : ℝ) ^ (2 - θ) := by
  obtain ⟨C, θ, hC_pos, hθ_pos, hmain⟩ :=
    sum_abs_typeI_diff_general_large_moduli_power_saving Y hδ0 hδ1
  refine ⟨C, θ, hC_pos, hθ_pos, fun N D α B hN hD hD_le hB hα => ?_⟩
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hrew : ∀ d ∈ (Finset.Icc 1 D).filter Squarefree,
      α d * (((coprimeCubicDivSet N d).card : ℝ) -
          compScale N (3 * N ^ 3) (primorial Y) *
            smoothCompTypeISum (3 * N ^ 3) (primorial Y) d) -
        (N : ℝ) ^ 2 * (α d * typeIMainDiscrepancy (primorial Y) d) =
      α d * (((coprimeCubicDivSet N d).card : ℝ) -
        compScale N (3 * N ^ 3) (primorial Y) *
          smoothCompTypeISum (3 * N ^ 3) (primorial Y) d -
        typeIMainDiscrepancy (primorial Y) d * (N : ℝ) ^ 2) := fun _ _ => by ring
  rw [Finset.sum_congr rfl hrew]
  calc |∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
          α d * (((coprimeCubicDivSet N d).card : ℝ) -
            compScale N (3 * N ^ 3) (primorial Y) *
              smoothCompTypeISum (3 * N ^ 3) (primorial Y) d -
            typeIMainDiscrepancy (primorial Y) d * (N : ℝ) ^ 2)|
      ≤ ∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
          |α d * (((coprimeCubicDivSet N d).card : ℝ) -
            compScale N (3 * N ^ 3) (primorial Y) *
              smoothCompTypeISum (3 * N ^ 3) (primorial Y) d -
            typeIMainDiscrepancy (primorial Y) d * (N : ℝ) ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
          B * |((coprimeCubicDivSet N d).card : ℝ) -
            compScale N (3 * N ^ 3) (primorial Y) *
              smoothCompTypeISum (3 * N ^ 3) (primorial Y) d -
            typeIMainDiscrepancy (primorial Y) d * (N : ℝ) ^ 2| := by
        refine Finset.sum_le_sum (fun d hd => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hα d hd) (abs_nonneg _)
    _ = B * ∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
          |((coprimeCubicDivSet N d).card : ℝ) -
            compScale N (3 * N ^ 3) (primorial Y) *
              smoothCompTypeISum (3 * N ^ 3) (primorial Y) d -
            typeIMainDiscrepancy (primorial Y) d * (N : ℝ) ^ 2| := (Finset.mul_sum _ _ _).symm
    _ ≤ B * (C * (N : ℝ) ^ (2 - θ)) := mul_le_mul_of_nonneg_left (hmain N D hN hD hD_le) hB
    _ = B * C * (N : ℝ) ^ (2 - θ) := by ring

/-- Upgraded large-moduli o(N^2 / (log N + 2)^k) convergence for ALL squarefree moduli
    d <= D(N) <= N^(2 - delta), extending GeneralTypeIDifference from N^(1 - alpha) to N^(2 - delta). -/
theorem tendsto_typeI_diff_general_large_moduli_log_div_sq_zero (Y k : ℕ)
    {D : ℕ → ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hD_pos : ∀ N : ℕ, 3 ≤ N → 1 ≤ D N)
    (hD_le : ∀ N : ℕ, 3 ≤ N → (D N : ℝ) ≤ (N : ℝ) ^ (2 - δ)) :
    Tendsto
      (fun N : ℕ =>
        ((Real.log (N : ℝ) + 2) ^ k *
          ∑ d ∈ (Finset.Icc 1 (D N)).filter Squarefree,
            |((coprimeCubicDivSet N d).card : ℝ) -
              compScale N (3 * N ^ 3) (primorial Y) *
                smoothCompTypeISum (3 * N ^ 3) (primorial Y) d -
              typeIMainDiscrepancy (primorial Y) d * (N : ℝ) ^ 2|) / (N : ℝ) ^ 2)
      atTop (nhds 0) := by
  obtain ⟨C, θ, hC_pos, hθ_pos, hmain⟩ :=
    sum_abs_typeI_diff_general_large_moduli_power_saving Y hδ0 hδ1
  refine tendsto_div_sq_of_power_saving (C := C) (α := θ) (k := k) hθ_pos ?_
  intro N hN
  have hlog_nn : 0 ≤ Real.log (N : ℝ) + 2 := by
    have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    linarith
  have hsum_nn : 0 ≤ ∑ d ∈ (Finset.Icc 1 (D N)).filter Squarefree,
      |((coprimeCubicDivSet N d).card : ℝ) -
        compScale N (3 * N ^ 3) (primorial Y) *
          smoothCompTypeISum (3 * N ^ 3) (primorial Y) d -
        typeIMainDiscrepancy (primorial Y) d * (N : ℝ) ^ 2| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg hlog_nn k) hsum_nn)]
  have h1 := hmain N (D N) (by omega) (hD_pos N hN) (hD_le N hN)
  have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hlog_nn k)
  linarith [show (Real.log (N : ℝ) + 2) ^ k * (C * (N : ℝ) ^ (2 - θ)) =
      C * (N : ℝ) ^ (2 - θ) * (Real.log (N : ℝ) + 2) ^ k by ring]

/-- Smooth-modulus specialization (d | primorial Y, where typeIMainDiscrepancy = 0 identically)
    up to D(N) <= N^(2 - delta). -/
theorem tendsto_typeI_diff_smooth_large_moduli_log_div_sq_zero (Y k : ℕ)
    {D : ℕ → ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hD_pos : ∀ N : ℕ, 3 ≤ N → 1 ≤ D N)
    (hD_le : ∀ N : ℕ, 3 ≤ N → (D N : ℝ) ≤ (N : ℝ) ^ (2 - δ)) :
    Tendsto
      (fun N : ℕ =>
        ((Real.log (N : ℝ) + 2) ^ k *
          ∑ d ∈ (Finset.Icc 1 (D N)).filter (fun d => d ∣ primorial Y),
            |((coprimeCubicDivSet N d).card : ℝ) -
              compScale N (3 * N ^ 3) (primorial Y) *
                smoothCompTypeISum (3 * N ^ 3) (primorial Y) d|) / (N : ℝ) ^ 2)
      atTop (nhds 0) := by
  have hgen := tendsto_typeI_diff_general_large_moduli_log_div_sq_zero Y k hδ0 hδ1 hD_pos hD_le
  refine squeeze_zero' ?_ ?_ hgen
  · filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hlog_nn : 0 ≤ Real.log (N : ℝ) + 2 := by
      have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
      linarith
    exact div_nonneg (mul_nonneg (pow_nonneg hlog_nn k)
      (Finset.sum_nonneg (fun _ _ => abs_nonneg _))) (sq_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hlog_nn : 0 ≤ Real.log (N : ℝ) + 2 := by
      have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
      linarith
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlog_nn k))
      (sq_nonneg _)
    have hsub : (Finset.Icc 1 (D N)).filter (fun d => d ∣ primorial Y) ⊆
        (Finset.Icc 1 (D N)).filter Squarefree := by
      intro d hd
      have hmem := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨hmem.1, (squarefree_primorial Y).squarefree_of_dvd hmem.2⟩
    have hcongr : ∑ d ∈ (Finset.Icc 1 (D N)).filter (fun d => d ∣ primorial Y),
        |((coprimeCubicDivSet N d).card : ℝ) -
          compScale N (3 * N ^ 3) (primorial Y) *
            smoothCompTypeISum (3 * N ^ 3) (primorial Y) d| =
        ∑ d ∈ (Finset.Icc 1 (D N)).filter (fun d => d ∣ primorial Y),
          |((coprimeCubicDivSet N d).card : ℝ) -
            compScale N (3 * N ^ 3) (primorial Y) *
              smoothCompTypeISum (3 * N ^ 3) (primorial Y) d -
            typeIMainDiscrepancy (primorial Y) d * (N : ℝ) ^ 2| := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have hmem := Finset.mem_filter.mp hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hmem.1).1
      rw [typeIMainDiscrepancy_eq_zero_of_dvd hd1 hmem.2, zero_mul, sub_zero]
    rw [hcongr]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)

end HeathBrown2001

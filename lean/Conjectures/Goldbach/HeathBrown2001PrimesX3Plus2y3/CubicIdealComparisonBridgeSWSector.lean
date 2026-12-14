import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicIdealComparisonBridgeSWDisc

/-!
# Ideal Comparison Bridge (Part 5): Siegel-Walfisz Short-Sector Prime Ideal Asymptotic

Combines the Fejer majorants/minorants, phase approximation, and full ray-class character
orthogonality from `CubicIdealComparisonBridgeSWDisc` with `QuantPITBoundsSW` to prove:
1. `norm_fejerPhaseApprox_le_one`: uniform pointwise bound `‖fejerPhaseApprox K θ u‖ <= 1`.
2. `norm_sum_fejer_smoothed_nontrivial_clean`: bound on the 2D Fejer-smoothed prime sum over
   `Pint` for nontrivial `χ` with NO `K^3` factor on `Pbd.card`.
3. `norm_smoothed_ray_sector_sub_le`: character-orthogonality evaluation of the 2D Fejer-smoothed
   prime ideal sum over `Pint` restricted to `cubicCongr M π r`.
4. `sw_short_sector_prime_ideal_asymptotic`: uniform Siegel-Walfisz prime ideal asymptotic in
   arbitrary short Minkowski sectors `(N(π) in (X, X + Δ], u(π) in [a, b], v(π) in [c, d])`
   and unit residue classes `π == r (mod M)` for `1 <= M <= (log X)^A`, saving `(log X)^(-D)`
   for arbitrary `A, D : ℕ`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators
open scoped Classical

noncomputable section

lemma norm_fejerPhaseApprox_le_one {K : ℕ} (hK : 1 ≤ K) (θ u : ℝ) :
    ‖fejerPhaseApprox K θ u‖ ≤ 1 := by
  rw [fejerPhaseApprox_eq_integral hK]
  have hcont_ker : Continuous (fun t : ℝ => fejerKernel K (u - t)) := by
    have hfn : (fun t : ℝ => fejerKernel K (u - t)) =
        fun t : ℝ => ‖∑ k ∈ Finset.range K, eTor ((k : ℝ) * (u - t))‖ ^ 2 / (K : ℝ) := by
      ext t; unfold fejerKernel; simp [show K ≠ 0 by omega]
    rw [hfn]; unfold eTor; fun_prop
  have hcont_f : Continuous (fun t : ℝ => ((fejerKernel K (u - t) : ℝ) : ℂ) * eTor (-θ * t)) :=
    (Complex.continuous_ofReal.comp hcont_ker).mul (by unfold eTor; fun_prop)
  have h1 : ‖∫ t in (0 : ℝ)..1, ((fejerKernel K (u - t) : ℝ) : ℂ) * eTor (-θ * t)‖ ≤
      ∫ t in (0 : ℝ)..1, ‖((fejerKernel K (u - t) : ℝ) : ℂ) * eTor (-θ * t)‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by norm_num)
  have h2 : (∫ t in (0 : ℝ)..1, ‖((fejerKernel K (u - t) : ℝ) : ℂ) * eTor (-θ * t)‖) =
      ∫ t in (0 : ℝ)..1, fejerKernel K (u - t) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerKernel_nonneg K _), norm_eTor, mul_one]
  have h3 : ∫ t in (0 : ℝ)..1, fejerKernel K (u - t) ≤ 1 :=
    fejerIntervalReal_le_one hK (a := 0) (b := 1) (by norm_num) (by norm_num) u
  linarith

/-- Clean bound on the 2D Fejer-smoothed prime sum over `Pint` for any nontrivial character `χ`,
    with coefficient `1` (instead of `(2*K)^3`) on `Pbd.card`. -/
lemma norm_sum_fejer_smoothed_nontrivial_clean {M K : ℕ} (hK : 1 ≤ K)
    {χ : RayChar M} {X Δ δ a b c d Bnt : ℝ}
    (hX : 0 ≤ X) (hΔ : 0 ≤ Δ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hab : a ≤ b) (hba : b - a ≤ 1) (hcd : c ≤ d) (hdc : d - c ≤ 1)
    (hBnt_nn : 0 ≤ Bnt)
    (hBnt : ∀ j k : ℤ, |j| ≤ 2 * (K : ℤ) → |k| ≤ (K : ℤ) →
      ‖rayPi χ j k (X + Δ) - rayPi χ j k X‖ ≤ Bnt) :
    let Pint := (primeFundDomainIoc X Δ).filter (fun π => δ ≤ torusU π ∧ torusU π ≤ 1 - δ)
    let Pbd := (primeFundDomainIoc X Δ).filter (fun π => ¬ (δ ≤ torusU π ∧ torusU π ≤ 1 - δ))
    ‖∑ π ∈ Pint,
      χ.val π * ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
        ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)‖ ≤
      (2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) * ((primeFundDomainIoc X Δ).card : ℝ) +
      (Pbd.card : ℝ) + ((2 * (K : ℝ)) ^ 3) * Bnt := by
  intro Pint Pbd
  set θ := thetaOf χ
  have hθ : 0 ≤ θ ∧ θ < 1 := thetaOf_mem_Ico χ
  set S_full : ℂ := ∑ π ∈ primeFundDomainIoc X Δ,
      χ.val π * (eTor (θ * torusU π) * fejerPhaseApprox K θ (torusU π)) *
        ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
        ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)
  set S_int : ℂ := ∑ π ∈ Pint,
      χ.val π * (eTor (θ * torusU π) * fejerPhaseApprox K θ (torusU π)) *
        ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
        ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)
  set S_bd : ℂ := ∑ π ∈ Pbd,
      χ.val π * (eTor (θ * torusU π) * fejerPhaseApprox K θ (torusU π)) *
        ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
        ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)
  have hpart : S_full = S_int + S_bd :=
    (Finset.sum_filter_add_sum_filter_not (primeFundDomainIoc X Δ)
      (fun π => δ ≤ torusU π ∧ torusU π ≤ 1 - δ) _).symm
  -- 1. Pointwise approximation error on `Pint`.
  have hdiff :
      ‖(∑ π ∈ Pint,
        χ.val π * ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
          ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)) - S_int‖ ≤
      (2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) * ((primeFundDomainIoc X Δ).card : ℝ) := by
    dsimp only [S_int]
    rw [← Finset.sum_sub_distrib]
    refine le_trans (norm_sum_le _ _) ?_
    have hpt : ∀ π ∈ Pint,
        ‖χ.val π * ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
            ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ) -
          χ.val π * (eTor (θ * torusU π) * fejerPhaseApprox K θ (torusU π)) *
            ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
            ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)‖ ≤
        2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2) := by
      intro π hπ
      have hu := (Finset.mem_filter.mp hπ).2
      have hfac : χ.val π * ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
            ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ) -
          χ.val π * (eTor (θ * torusU π) * fejerPhaseApprox K θ (torusU π)) *
            ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
            ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ) =
          χ.val π * ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
            ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ) *
            (eTor (θ * torusU π) * (eTor (-θ * torusU π) - fejerPhaseApprox K θ (torusU π))) := by
        have h1 : eTor (θ * torusU π) * eTor (-θ * torusU π) = 1 := by
          rw [← eTor_add, show θ * torusU π + -θ * torusU π = 0 by ring, eTor_zero]
        linear_combination
          -(χ.val π * ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
            ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)) * h1
      rw [hfac, norm_mul, norm_mul, norm_mul, norm_mul, norm_eTor, one_mul, norm_sub_rev]
      have hχ1 : ‖χ.val π‖ ≤ 1 := by
        by_cases hcop : Nat.Coprime π.norm.natAbs M
        · exact (χ.norm_eq_one_of_coprime π hcop).le
        · rw [χ.eq_zero_of_not_coprime π hcop, norm_zero]; norm_num
      have hf1 : ‖((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (fejerIntervalReal_nonneg K hab _)]
        exact fejerIntervalReal_le_one hK hab hba _
      have hf2 : ‖((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (fejerIntervalReal_nonneg K hcd _)]
        exact fejerIntervalReal_le_one hK hcd hdc _
      have hph := norm_fejerPhaseApprox_sub_le hK hθ.1 hθ.2.le hδ0 hδ1 hu.1 hu.2
      have h12 : ‖χ.val π‖ * ‖((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ)‖ ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul hχ1 hf1 (norm_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
      have hprod1 : ‖χ.val π‖ * ‖((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ)‖ *
          ‖((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)‖ ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul h12 hf2 (norm_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
      calc _ ≤ 1 * (2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) :=
            mul_le_mul hprod1 hph (norm_nonneg _) (by norm_num)
        _ = 2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2) := one_mul _
    calc ∑ π ∈ Pint, ‖_‖
        ≤ ∑ _π ∈ Pint, (2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) := Finset.sum_le_sum hpt
      _ = (Pint.card : ℝ) * (2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((primeFundDomainIoc X Δ).card : ℝ) * (2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
      _ = (2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) * ((primeFundDomainIoc X Δ).card : ℝ) := mul_comm _ _
  -- 2. Boundary sum `‖S_bd‖ ≤ Pbd.card` via `norm_fejerPhaseApprox_le_one`.
  have hSbd : ‖S_bd‖ ≤ (Pbd.card : ℝ) := by
    dsimp only [S_bd]
    refine le_trans (norm_sum_le _ _) ?_
    calc ∑ π ∈ Pbd, ‖χ.val π * (eTor (θ * torusU π) * fejerPhaseApprox K θ (torusU π)) *
            ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
            ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)‖
        ≤ ∑ _π ∈ Pbd, (1 : ℝ) := Finset.sum_le_sum fun π _ => by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_eTor, one_mul,
            Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (fejerIntervalReal_nonneg K hab _),
            Real.norm_of_nonneg (fejerIntervalReal_nonneg K hcd _)]
          have hχ1 : ‖χ.val π‖ ≤ 1 := by
            by_cases hcop : Nat.Coprime π.norm.natAbs M
            · exact (χ.norm_eq_one_of_coprime π hcop).le
            · rw [χ.eq_zero_of_not_coprime π hcop, norm_zero]; norm_num
          have hp1 : ‖fejerPhaseApprox K θ (torusU π)‖ ≤ 1 := norm_fejerPhaseApprox_le_one hK θ _
          have hf1 : fejerIntervalReal K a b (torusU π) ≤ 1 := fejerIntervalReal_le_one hK hab hba _
          have hf2 : fejerIntervalReal K c d (torusV π) ≤ 1 := fejerIntervalReal_le_one hK hcd hdc _
          have h12 : ‖χ.val π‖ * ‖fejerPhaseApprox K θ (torusU π)‖ ≤ 1 := by
            calc _ ≤ 1 * 1 := mul_le_mul hχ1 hp1 (norm_nonneg _) (by norm_num)
              _ = 1 := one_mul 1
          have h123 : ‖χ.val π‖ * ‖fejerPhaseApprox K θ (torusU π)‖ * fejerIntervalReal K a b (torusU π) ≤ 1 := by
            calc _ ≤ 1 * 1 := mul_le_mul h12 hf1 (fejerIntervalReal_nonneg K hab _) (by norm_num)
              _ = 1 := one_mul 1
          calc _ ≤ 1 * 1 := mul_le_mul h123 hf2 (fejerIntervalReal_nonneg K hcd _) (by norm_num)
            _ = 1 := one_mul 1
      _ = (Pbd.card : ℝ) := by simp
  -- 3. Full sum `S_full` expands cleanly over `(-K, K)^3` with ZERO boundary error.
  set I := Finset.Ioo (-(K : ℤ)) (K : ℤ)
  have hI_card : (I.card : ℝ) ≤ 2 * (K : ℝ) := by
    have hnat : I.card = 2 * K - 1 := by dsimp only [I]; rw [Int.card_Ioo]; omega
    exact_mod_cast (show I.card ≤ 2 * K by omega)
  have hSfull_eq : S_full =
      ∑ j₁ ∈ I, ∑ j₂ ∈ I, ∑ k ∈ I,
        fejerPhaseCoeff K θ j₁ * fejerIntervalCoeff K a b j₂ * fejerIntervalCoeff K c d k *
          (rayPi χ (j₁ + j₂) k (X + Δ) - rayPi χ (j₁ + j₂) k X) := by
    have hexpand : ∀ π ∈ primeFundDomainIoc X Δ,
        χ.val π * (eTor (θ * torusU π) * fejerPhaseApprox K θ (torusU π)) *
          ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
          ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ) =
        ∑ j₁ ∈ I, ∑ j₂ ∈ I, ∑ k ∈ I,
          fejerPhaseCoeff K θ j₁ * fejerIntervalCoeff K a b j₂ * fejerIntervalCoeff K c d k *
            rayGrossenchar χ (j₁ + j₂) k π := by
      intro π hπ
      have hfd : inFundDomain π := (mem_primeFundDomainIoc_iff.mp hπ).1.1
      rw [← fejerInterval_eq_ofReal_fejerIntervalReal hK,
          ← fejerInterval_eq_ofReal_fejerIntervalReal hK]
      unfold fejerPhaseApprox
      calc χ.val π * (eTor (θ * torusU π) * ∑ j₁ ∈ I, fejerPhaseCoeff K θ j₁ * eTor ((j₁ : ℝ) * torusU π)) *
              (∑ j₂ ∈ I, fejerIntervalCoeff K a b j₂ * eTor ((j₂ : ℝ) * torusU π)) *
              (∑ k ∈ I, fejerIntervalCoeff K c d k * eTor ((k : ℝ) * torusV π))
          = (∑ j₁ ∈ I, χ.val π * eTor (θ * torusU π) * (fejerPhaseCoeff K θ j₁ * eTor ((j₁ : ℝ) * torusU π))) *
              (∑ j₂ ∈ I, fejerIntervalCoeff K a b j₂ * eTor ((j₂ : ℝ) * torusU π)) *
              (∑ k ∈ I, fejerIntervalCoeff K c d k * eTor ((k : ℝ) * torusV π)) := by
            congr 2; rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₁ _ => by ring
        _ = ∑ j₁ ∈ I, ∑ j₂ ∈ I, ∑ k ∈ I,
              (χ.val π * eTor (θ * torusU π) * (fejerPhaseCoeff K θ j₁ * eTor ((j₁ : ℝ) * torusU π))) *
                (fejerIntervalCoeff K a b j₂ * eTor ((j₂ : ℝ) * torusU π)) *
                (fejerIntervalCoeff K c d k * eTor ((k : ℝ) * torusV π)) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            have h1 : (χ.val π * eTor (θ * torusU π) * (fejerPhaseCoeff K θ j₁ * eTor ((j₁ : ℝ) * torusU π)) *
                ∑ j₂ ∈ I, fejerIntervalCoeff K a b j₂ * eTor ((j₂ : ℝ) * torusU π)) =
                ∑ j₂ ∈ I, χ.val π * eTor (θ * torusU π) * (fejerPhaseCoeff K θ j₁ * eTor ((j₁ : ℝ) * torusU π)) *
                  (fejerIntervalCoeff K a b j₂ * eTor ((j₂ : ℝ) * torusU π)) := Finset.mul_sum _ _ _
            rw [h1, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₂ _ => Finset.mul_sum _ _ _
        _ = ∑ j₁ ∈ I, ∑ j₂ ∈ I, ∑ k ∈ I,
              fejerPhaseCoeff K θ j₁ * fejerIntervalCoeff K a b j₂ * fejerIntervalCoeff K c d k *
                rayGrossenchar χ (j₁ + j₂) k π := by
            refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun k _ => ?_
            rw [rayGrossenchar_eq_eTor χ (j₁ + j₂) k (ne_zero_of_inFundDomain hfd) hfd.1]
            have hadd : (((j₁ + j₂ : ℤ) : ℝ) * torusU π) = (j₁ : ℝ) * torusU π + (j₂ : ℝ) * torusU π := by
              push_cast; ring
            rw [hadd, eTor_add]
            dsimp only [θ]
            ring
    dsimp only [S_full]
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, rayPi_sub_eq_sum_primeFundDomainIoc χ (j₁ + j₂) k hX hΔ]
  have hSfull : ‖S_full‖ ≤ ((2 * (K : ℝ)) ^ 3) * Bnt := by
    rw [hSfull_eq]
    have hinner : ∀ j₁ ∈ I, ∀ j₂ ∈ I, ∀ k ∈ I,
        ‖fejerPhaseCoeff K θ j₁ * fejerIntervalCoeff K a b j₂ * fejerIntervalCoeff K c d k *
          (rayPi χ (j₁ + j₂) k (X + Δ) - rayPi χ (j₁ + j₂) k X)‖ ≤ Bnt := by
      intro j₁ hj₁ j₂ hj₂ k hk
      rw [norm_mul, norm_mul, norm_mul]
      have hc1 : ‖fejerPhaseCoeff K θ j₁‖ ≤ 1 := norm_fejerPhaseCoeff_le hK θ hj₁
      have hc2 : ‖fejerIntervalCoeff K a b j₂‖ ≤ 1 := norm_fejerIntervalCoeff_le_one hK hab hba hj₂
      have hc3 : ‖fejerIntervalCoeff K c d k‖ ≤ 1 := norm_fejerIntervalCoeff_le_one hK hcd hdc hk
      have h12 : ‖fejerPhaseCoeff K θ j₁‖ * ‖fejerIntervalCoeff K a b j₂‖ ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul hc1 hc2 (norm_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
      have h123 : ‖fejerPhaseCoeff K θ j₁‖ * ‖fejerIntervalCoeff K a b j₂‖ *
          ‖fejerIntervalCoeff K c d k‖ ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul h12 hc3 (norm_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
      have hj12 : |j₁ + j₂| ≤ 2 * (K : ℤ) := by
        have h1 := abs_lt.mpr (Finset.mem_Ioo.mp hj₁)
        have h2 := abs_lt.mpr (Finset.mem_Ioo.mp hj₂)
        exact le_trans (abs_add_le j₁ j₂) (by omega)
      have hk_le : |k| ≤ (K : ℤ) := (abs_lt.mpr (Finset.mem_Ioo.mp hk)).le
      have hb := hBnt (j₁ + j₂) k hj12 hk_le
      calc _ ≤ 1 * Bnt := mul_le_mul h123 hb (norm_nonneg _) (by norm_num)
        _ = Bnt := one_mul _
    calc ‖∑ j₁ ∈ I, ∑ j₂ ∈ I, ∑ k ∈ I, _‖
        ≤ ∑ j₁ ∈ I, ‖∑ j₂ ∈ I, ∑ k ∈ I, _‖ := norm_sum_le _ _
      _ ≤ ∑ j₁ ∈ I, ∑ j₂ ∈ I, ‖∑ k ∈ I, _‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ ≤ ∑ j₁ ∈ I, ∑ j₂ ∈ I, ∑ k ∈ I, ‖_‖ := Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ ≤ ∑ _j₁ ∈ I, ∑ _j₂ ∈ I, ∑ _k ∈ I, Bnt :=
          Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ => Finset.sum_le_sum fun k hk => hinner j₁ hj₁ j₂ hj₂ k hk
      _ = (I.card : ℝ) ^ 3 * Bnt := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((2 * (K : ℝ)) ^ 3) * Bnt :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hI_card 3) hBnt_nn
  have hre : (∑ π ∈ Pint,
      χ.val π * ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
        ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)) =
      ((∑ π ∈ Pint,
        χ.val π * ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
          ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)) - S_int) + (S_full - S_bd) := by
    linear_combination -hpart
  rw [hre]
  have htri : ‖((∑ π ∈ Pint,
      χ.val π * ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
        ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)) - S_int) + (S_full - S_bd)‖ ≤
      ‖(∑ π ∈ Pint,
        χ.val π * ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
          ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)) - S_int‖ + ‖S_full‖ + ‖S_bd‖ :=
    le_trans (norm_add_le _ _) (by linarith [norm_sub_le S_full S_bd])
  linarith

/-- Character-orthogonality evaluation of the 2D Fejer-smoothed prime sum over `Pint`
    restricted to `cubicCongr M π r`, with NO `K^3` factor on `Pbd.card`. -/
lemma norm_smoothed_ray_sector_sub_le {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K)
    {r : CubicInt} (hr : r ∈ cubicUnitResidues M)
    {X Δ δ a' b' c' d' Bnt Btr : ℝ}
    (hX : 0 ≤ X) (hΔ : 0 ≤ Δ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hab : a' ≤ b') (hba : b' - a' ≤ 1) (hcd : c' ≤ d') (hdc : d' - c' ≤ 1)
    (hBnt_nn : 0 ≤ Bnt) (hBtr_nn : 0 ≤ Btr)
    (hBnt : ∀ (χ : RayChar M) (j k : ℤ), (χ.isNontrivial ∨ (j, k) ≠ (0, 0)) →
      |j| ≤ 2 * (K : ℤ) → |k| ≤ (K : ℤ) →
      ‖rayPi χ j k (X + Δ) - rayPi χ j k X‖ ≤ Bnt)
    (hBtr : ∀ (χ : RayChar M), ¬ χ.isNontrivial →
      ‖rayPi χ 0 0 (X + Δ) - rayPi χ 0 0 X - ((Δ / Real.log X : ℝ) : ℂ)‖ ≤ Btr) :
    let Pint := (primeFundDomainIoc X Δ).filter (fun π => δ ≤ torusU π ∧ torusU π ≤ 1 - δ)
    let Pbd := (primeFundDomainIoc X Δ).filter (fun π => ¬ (δ ≤ torusU π ∧ torusU π ≤ 1 - δ))
    |(∑ π ∈ Pint.filter (fun π => cubicCongr M π r),
        fejerIntervalReal K a' b' (torusU π) * fejerIntervalReal K c' d' (torusV π)) -
      ((b' - a') * (d' - c') / ((cubicUnitResidues M).card : ℝ)) * (Δ / Real.log X)| ≤
      Btr + (2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) * ((primeFundDomainIoc X Δ).card : ℝ) +
      ((2 * (K : ℝ)) ^ 3 + (2 * (K : ℝ)) ^ 2) * Bnt + 2 * (Pbd.card : ℝ) := by
  intro Pint Pbd
  obtain ⟨ι, hιfin, hιdec, χ, i₀, hcard, htriv0, hnt, horth⟩ := exists_rayChar_orthogonality hM
  let _ : Fintype ι := hιfin
  let _ : DecidableEq ι := hιdec
  have hphi_pos_nat : 0 < (cubicUnitResidues M).card := Finset.card_pos.mpr ⟨r, hr⟩
  have hphi_pos : (0 : ℝ) < ((cubicUnitResidues M).card : ℝ) := by exact_mod_cast hphi_pos_nat
  have hphi_ne_C : (((cubicUnitResidues M).card : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hphi_pos.ne'
  set Φ : CubicInt → ℂ := fun π =>
    ((fejerIntervalReal K a' b' (torusU π) : ℝ) : ℂ) *
      ((fejerIntervalReal K c' d' (torusV π) : ℝ) : ℂ)
  have hsum_orth :
      (((∑ π ∈ Pint.filter (fun π => cubicCongr M π r),
          fejerIntervalReal K a' b' (torusU π) * fejerIntervalReal K c' d' (torusV π) : ℝ) : ℂ)) =
      ((((cubicUnitResidues M).card : ℝ) : ℂ)⁻¹) *
        ∑ i : ι, star ((χ i).val r) * ∑ π ∈ Pint, (χ i).val π * Φ π := by
    have hmul : (((cubicUnitResidues M).card : ℝ) : ℂ) *
        (((∑ π ∈ Pint.filter (fun π => cubicCongr M π r),
            fejerIntervalReal K a' b' (torusU π) * fejerIntervalReal K c' d' (torusV π) : ℝ) : ℂ)) =
        ∑ i : ι, star ((χ i).val r) * ∑ π ∈ Pint, (χ i).val π * Φ π := by
      have h1 : ∑ i : ι, star ((χ i).val r) * ∑ π ∈ Pint, (χ i).val π * Φ π =
          ∑ π ∈ Pint, (∑ i : ι, star ((χ i).val r) * (χ i).val π) * Φ π := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      have h2 : ∀ π ∈ Pint, (∑ i : ι, star ((χ i).val r) * (χ i).val π) * Φ π =
          if cubicCongr M π r then (((cubicUnitResidues M).card : ℝ) : ℂ) * Φ π else 0 := by
        intro π _
        rw [horth r hr π]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl h2, ← Finset.sum_filter, ← Finset.mul_sum]
      congr 1; push_cast; rfl
    rw [← hmul, inv_mul_cancel_left₀ hphi_ne_C]
  have hsplit_i0 :
      (∑ i : ι, star ((χ i).val r) * ∑ π ∈ Pint, (χ i).val π * Φ π) =
      star ((χ i₀).val r) * (∑ π ∈ Pint, (χ i₀).val π * Φ π) +
      ∑ i ∈ Finset.univ.erase i₀, star ((χ i).val r) * ∑ π ∈ Pint, (χ i).val π * Φ π :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
  have hχ0_r : (χ i₀).val r = 1 := by
    by_contra hne; exact htriv0 ⟨r, hr, hne⟩
  have htriv_bd :
      ‖(∑ π ∈ Pint, (χ i₀).val π * Φ π) -
        (((b' - a') * (d' - c') : ℝ) : ℂ) * ((Δ / Real.log X : ℝ) : ℂ)‖ ≤
      Btr + ((2 * (K : ℝ)) ^ 2) * Bnt + (Pbd.card : ℝ) := by
    have hpart : (∑ π ∈ Pint, (χ i₀).val π * Φ π) =
        (∑ π ∈ primeFundDomainIoc X Δ, (χ i₀).val π * Φ π) -
        (∑ π ∈ Pbd, (χ i₀).val π * Φ π) := by
      have hp := Finset.sum_filter_add_sum_filter_not (primeFundDomainIoc X Δ)
        (fun π => δ ≤ torusU π ∧ torusU π ≤ 1 - δ) (fun π => (χ i₀).val π * Φ π)
      linear_combination hp
    rw [hpart]
    have hfull := sum_fejer_smoothed_trivial hM hK htriv0 hX hΔ (a := a') (b := b') (c := c') (d := d')
    have hfull' : (∑ π ∈ primeFundDomainIoc X Δ, (χ i₀).val π * Φ π) =
        (((b' - a') * (d' - c') : ℝ) : ℂ) * (rayPi (χ i₀) 0 0 (X + Δ) - rayPi (χ i₀) 0 0 X) +
        ∑ p ∈ (Finset.Ioo (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Ioo (-(K : ℤ)) (K : ℤ)).filter (fun p => p ≠ (0, 0)),
          fejerIntervalCoeff K a' b' p.1 * fejerIntervalCoeff K c' d' p.2 *
            (rayPi (χ i₀) p.1 p.2 (X + Δ) - rayPi (χ i₀) p.1 p.2 X) := by
      simpa [Φ, mul_assoc] using hfull
    rw [hfull']
    have hrearr :
        ((((b' - a') * (d' - c') : ℝ) : ℂ) * (rayPi (χ i₀) 0 0 (X + Δ) - rayPi (χ i₀) 0 0 X) +
          ∑ p ∈ (Finset.Ioo (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Ioo (-(K : ℤ)) (K : ℤ)).filter (fun p => p ≠ (0, 0)),
            fejerIntervalCoeff K a' b' p.1 * fejerIntervalCoeff K c' d' p.2 *
              (rayPi (χ i₀) p.1 p.2 (X + Δ) - rayPi (χ i₀) p.1 p.2 X)) -
        (∑ π ∈ Pbd, (χ i₀).val π * Φ π) -
        (((b' - a') * (d' - c') : ℝ) : ℂ) * ((Δ / Real.log X : ℝ) : ℂ) =
        (((b' - a') * (d' - c') : ℝ) : ℂ) *
          (rayPi (χ i₀) 0 0 (X + Δ) - rayPi (χ i₀) 0 0 X - ((Δ / Real.log X : ℝ) : ℂ)) +
        (∑ p ∈ (Finset.Ioo (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Ioo (-(K : ℤ)) (K : ℤ)).filter (fun p => p ≠ (0, 0)),
          fejerIntervalCoeff K a' b' p.1 * fejerIntervalCoeff K c' d' p.2 *
            (rayPi (χ i₀) p.1 p.2 (X + Δ) - rayPi (χ i₀) p.1 p.2 X)) -
        (∑ π ∈ Pbd, (χ i₀).val π * Φ π) := by ring
    rw [hrearr]
    have h1 : ‖(((b' - a') * (d' - c') : ℝ) : ℂ) *
        (rayPi (χ i₀) 0 0 (X + Δ) - rayPi (χ i₀) 0 0 X - ((Δ / Real.log X : ℝ) : ℂ))‖ ≤ Btr := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by linarith) (by linarith))]
      have hprod_le : (b' - a') * (d' - c') ≤ 1 := by nlinarith
      calc _ ≤ 1 * Btr := mul_le_mul hprod_le (hBtr (χ i₀) htriv0) (norm_nonneg _) (by norm_num)
        _ = Btr := one_mul _
    have h2 : ‖∑ p ∈ (Finset.Ioo (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Ioo (-(K : ℤ)) (K : ℤ)).filter (fun p => p ≠ (0, 0)),
          fejerIntervalCoeff K a' b' p.1 * fejerIntervalCoeff K c' d' p.2 *
            (rayPi (χ i₀) p.1 p.2 (X + Δ) - rayPi (χ i₀) p.1 p.2 X)‖ ≤
        ((2 * (K : ℝ)) ^ 2) * Bnt := by
      refine le_trans (norm_sum_le _ _) ?_
      have hpt : ∀ p ∈ (Finset.Ioo (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Ioo (-(K : ℤ)) (K : ℤ)).filter (fun p => p ≠ (0, 0)),
          ‖fejerIntervalCoeff K a' b' p.1 * fejerIntervalCoeff K c' d' p.2 *
            (rayPi (χ i₀) p.1 p.2 (X + Δ) - rayPi (χ i₀) p.1 p.2 X)‖ ≤ Bnt := by
        intro p hp
        have hp1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have hp2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        have hp0 := (Finset.mem_filter.mp hp).2
        rw [norm_mul, norm_mul]
        have hc1 := norm_fejerIntervalCoeff_le_one hK hab hba hp1
        have hc2 := norm_fejerIntervalCoeff_le_one hK hcd hdc hp2
        have hb := hBnt (χ i₀) p.1 p.2 (Or.inr hp0)
          (le_trans (abs_lt.mpr (Finset.mem_Ioo.mp hp1)).le (by omega))
          (abs_lt.mpr (Finset.mem_Ioo.mp hp2)).le
        have h12 : ‖fejerIntervalCoeff K a' b' p.1‖ * ‖fejerIntervalCoeff K c' d' p.2‖ ≤ 1 := by
          calc _ ≤ 1 * 1 := mul_le_mul hc1 hc2 (norm_nonneg _) (by norm_num)
            _ = 1 := one_mul 1
        calc _ ≤ 1 * Bnt := mul_le_mul h12 hb (norm_nonneg _) (by norm_num)
          _ = Bnt := one_mul _
      have hcard_le : (((Finset.Ioo (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Ioo (-(K : ℤ)) (K : ℤ)).filter
            (fun p => p ≠ (0, 0))).card : ℝ) ≤ (2 * (K : ℝ)) ^ 2 := by
        have hsub := Finset.card_filter_le (Finset.Ioo (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Ioo (-(K : ℤ)) (K : ℤ))
          (fun p => p ≠ (0, 0))
        have hI : (Finset.Ioo (-(K : ℤ)) (K : ℤ)).card ≤ 2 * K := by rw [Int.card_Ioo]; omega
        have hprod : (Finset.Ioo (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Ioo (-(K : ℤ)) (K : ℤ)).card ≤ (2 * K) ^ 2 := by
          rw [Finset.card_product, sq]; exact Nat.mul_le_mul hI hI
        exact_mod_cast le_trans hsub hprod
      calc ∑ p ∈ _, ‖_‖ ≤ ∑ _p ∈ _, Bnt := Finset.sum_le_sum hpt
        _ = _ * Bnt := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 * (K : ℝ)) ^ 2) * Bnt := mul_le_mul_of_nonneg_right hcard_le hBnt_nn
    have h3 : ‖∑ π ∈ Pbd, (χ i₀).val π * Φ π‖ ≤ (Pbd.card : ℝ) := by
      refine le_trans (norm_sum_le _ _) ?_
      calc ∑ π ∈ Pbd, ‖(χ i₀).val π * Φ π‖
          ≤ ∑ _π ∈ Pbd, (1 : ℝ) := Finset.sum_le_sum fun π _ => by
            dsimp only [Φ]
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (fejerIntervalReal_nonneg K hab _),
              Real.norm_of_nonneg (fejerIntervalReal_nonneg K hcd _)]
            have hχ1 : ‖(χ i₀).val π‖ ≤ 1 := by
              by_cases hcop : Nat.Coprime π.norm.natAbs M
              · exact ((χ i₀).norm_eq_one_of_coprime π hcop).le
              · rw [(χ i₀).eq_zero_of_not_coprime π hcop, norm_zero]; norm_num
            have hf1 := fejerIntervalReal_le_one hK hab hba (torusU π)
            have hf2 := fejerIntervalReal_le_one hK hcd hdc (torusV π)
            have h12 : ‖(χ i₀).val π‖ * fejerIntervalReal K a' b' (torusU π) ≤ 1 := by
              calc _ ≤ 1 * 1 := mul_le_mul hχ1 hf1 (fejerIntervalReal_nonneg K hab _) (by norm_num)
                _ = 1 := one_mul 1
            rw [← mul_assoc]
            calc _ ≤ 1 * 1 := mul_le_mul h12 hf2 (fejerIntervalReal_nonneg K hcd _) (by norm_num)
              _ = 1 := one_mul 1
        _ = (Pbd.card : ℝ) := by simp
    refine le_trans (le_trans (norm_sub_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) ?_
    linarith
  have hnt_bd : ∀ i ∈ Finset.univ.erase i₀,
      ‖star ((χ i).val r) * ∑ π ∈ Pint, (χ i).val π * Φ π‖ ≤
        (2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) * ((primeFundDomainIoc X Δ).card : ℝ) +
        (Pbd.card : ℝ) + ((2 * (K : ℝ)) ^ 3) * Bnt := by
    intro i hi
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    rw [norm_mul, norm_star]
    have hr1 : ‖(χ i).val r‖ = 1 := (χ i).norm_eq_one_of_coprime r (Finset.mem_filter.mp hr).2
    rw [hr1, one_mul]
    have hbi := norm_sum_fejer_smoothed_nontrivial_clean hK hX hΔ hδ0 hδ1 hab hba hcd hdc hBnt_nn
      (χ := χ i) (fun j k hj hk => hBnt (χ i) j k (Or.inl (hnt i hne)) hj hk)
    simpa only [Φ, mul_assoc] using hbi
  have hdiff_C :
      (((∑ π ∈ Pint.filter (fun π => cubicCongr M π r),
          fejerIntervalReal K a' b' (torusU π) * fejerIntervalReal K c' d' (torusV π)) -
        ((b' - a') * (d' - c') / ((cubicUnitResidues M).card : ℝ)) * (Δ / Real.log X) : ℝ) : ℂ) =
      ((((cubicUnitResidues M).card : ℝ) : ℂ)⁻¹) *
        (((∑ π ∈ Pint, (χ i₀).val π * Φ π) -
          (((b' - a') * (d' - c') : ℝ) : ℂ) * ((Δ / Real.log X : ℝ) : ℂ)) +
        ∑ i ∈ Finset.univ.erase i₀, star ((χ i).val r) * ∑ π ∈ Pint, (χ i).val π * Φ π) := by
    rw [Complex.ofReal_sub, hsum_orth, hsplit_i0, hχ0_r, star_one, one_mul]
    push_cast; ring
  have habs_eq :
      |(∑ π ∈ Pint.filter (fun π => cubicCongr M π r),
          fejerIntervalReal K a' b' (torusU π) * fejerIntervalReal K c' d' (torusV π)) -
        ((b' - a') * (d' - c') / ((cubicUnitResidues M).card : ℝ)) * (Δ / Real.log X)| =
      ‖(((∑ π ∈ Pint.filter (fun π => cubicCongr M π r),
          fejerIntervalReal K a' b' (torusU π) * fejerIntervalReal K c' d' (torusV π)) -
        ((b' - a') * (d' - c') / ((cubicUnitResidues M).card : ℝ)) * (Δ / Real.log X) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs_eq, hdiff_C, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hphi_pos.le]
  have hnt_sum :
      ‖∑ i ∈ Finset.univ.erase i₀, star ((χ i).val r) * ∑ π ∈ Pint, (χ i).val π * Φ π‖ ≤
      ((cubicUnitResidues M).card : ℝ) *
        ((2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) * ((primeFundDomainIoc X Δ).card : ℝ) +
          (Pbd.card : ℝ) + ((2 * (K : ℝ)) ^ 3) * Bnt) := by
    refine le_trans (norm_sum_le _ _) ?_
    have hcard_erase : ((Finset.univ.erase i₀).card : ℝ) ≤ ((cubicUnitResidues M).card : ℝ) := by
      have h1 : (Finset.univ.erase i₀).card ≤ (Finset.univ : Finset ι).card := Finset.card_erase_le
      have h2 : (Finset.univ : Finset ι).card = (cubicUnitResidues M).card := hcard
      exact_mod_cast le_trans h1 h2.le
    have hnn : 0 ≤ (2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) * ((primeFundDomainIoc X Δ).card : ℝ) +
        (Pbd.card : ℝ) + ((2 * (K : ℝ)) ^ 3) * Bnt := by positivity
    calc ∑ i ∈ Finset.univ.erase i₀, ‖_‖
        ≤ ∑ _i ∈ Finset.univ.erase i₀, _ := Finset.sum_le_sum hnt_bd
      _ = ((Finset.univ.erase i₀).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((cubicUnitResidues M).card : ℝ) * _ := mul_le_mul_of_nonneg_right hcard_erase hnn
  have hphi_ge1 : (1 : ℝ) ≤ ((cubicUnitResidues M).card : ℝ) := by exact_mod_cast hphi_pos_nat
  have hinv_le1 : (((cubicUnitResidues M).card : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hphi_ge1
  have htriv_nn : 0 ≤ Btr + ((2 * (K : ℝ)) ^ 2) * Bnt + (Pbd.card : ℝ) := by positivity
  calc (((cubicUnitResidues M).card : ℝ))⁻¹ *
          ‖((∑ π ∈ Pint, (χ i₀).val π * Φ π) -
            (((b' - a') * (d' - c') : ℝ) : ℂ) * ((Δ / Real.log X : ℝ) : ℂ)) +
            ∑ i ∈ Finset.univ.erase i₀, star ((χ i).val r) * ∑ π ∈ Pint, (χ i).val π * Φ π‖
      ≤ (((cubicUnitResidues M).card : ℝ))⁻¹ *
          ((Btr + ((2 * (K : ℝ)) ^ 2) * Bnt + (Pbd.card : ℝ)) +
            ((cubicUnitResidues M).card : ℝ) *
              ((2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) * ((primeFundDomainIoc X Δ).card : ℝ) +
                (Pbd.card : ℝ) + ((2 * (K : ℝ)) ^ 3) * Bnt)) :=
        mul_le_mul_of_nonneg_left (le_trans (norm_add_le _ _) (add_le_add htriv_bd hnt_sum))
          (inv_nonneg.mpr hphi_pos.le)
    _ = (((cubicUnitResidues M).card : ℝ))⁻¹ * (Btr + ((2 * (K : ℝ)) ^ 2) * Bnt + (Pbd.card : ℝ)) +
          ((2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) * ((primeFundDomainIoc X Δ).card : ℝ) +
            (Pbd.card : ℝ) + ((2 * (K : ℝ)) ^ 3) * Bnt) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hphi_pos.ne', one_mul]
    _ ≤ 1 * (Btr + ((2 * (K : ℝ)) ^ 2) * Bnt + (Pbd.card : ℝ)) +
          ((2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) * ((primeFundDomainIoc X Δ).card : ℝ) +
            (Pbd.card : ℝ) + ((2 * (K : ℝ)) ^ 3) * Bnt) :=
        (add_le_add (mul_le_mul_of_nonneg_right hinv_le1 htriv_nn) le_rfl)
    _ = Btr + (2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) * ((primeFundDomainIoc X Δ).card : ℝ) +
          ((2 * (K : ℝ)) ^ 3 + (2 * (K : ℝ)) ^ 2) * Bnt + 2 * (Pbd.card : ℝ) := by ring

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- **Siegel-Walfisz Short-Sector Prime Ideal Asymptotic**:
    Under `QuantPITBoundsSW`, for every `A, D : ℕ`, there exist `C > 0` and `X₀ >= 16` such that
    uniformly over `X >= X₀`, `1 <= M <= (log X)^A`, `r in cubicUnitResidues M`, `0 <= Δ <= X`,
    and short torus rectangles `0 <= a <= b <= 1` (`b - a <= 1/2`), `c <= d` (`d - c <= 1/2`),
    the count of canonical prime ideals `π in primeFundDomainIoc X Δ` with `π == r (mod M)`,
    `torusU π in [a, b]`, and `inMod1Interval c d (torusV π)` equals
      `((b - a) * (d - c) / (cubicUnitResidues M).card) * (Δ / log X)`
    up to `C * (X / (log X)^D + Δ^2 / (X * (log X)^2))`. -/
theorem sw_short_sector_prime_ideal_asymptotic (hq : QuantPITBoundsSW) (A D : ℕ) :
    ∃ (C X₀ : ℝ), 0 < C ∧ 16 ≤ X₀ ∧
      ∀ {M : ℕ}, 1 ≤ M → ∀ {r : CubicInt}, r ∈ cubicUnitResidues M →
        ∀ {X Δ a b c d : ℝ},
          X₀ ≤ X → (M : ℝ) ≤ (Real.log X) ^ A →
          0 ≤ Δ → Δ ≤ X →
          0 ≤ a → a ≤ b → b ≤ 1 → b - a ≤ 1 / 2 →
          c ≤ d → d - c ≤ 1 / 2 →
          |((((primeFundDomainIoc X Δ).filter (fun π =>
              cubicCongr M π r ∧ a ≤ torusU π ∧ torusU π ≤ b ∧
              inMod1Interval c d (torusV π))).card : ℝ) -
            ((b - a) * (d - c) / ((cubicUnitResidues M).card : ℝ)) * (Δ / Real.log X))| ≤
            C * (X / (Real.log X) ^ D + Δ ^ 2 / (X * (Real.log X) ^ 2)) := by
  set A' : ℕ := max A (3 * D + 20)
  set B' : ℕ := 16 * D + 80
  obtain ⟨Cnt, Xnt, hCnt_pos, hXnt16, hnt_sw⟩ := hq.rayPi_nontrivial_sw A' B'
  obtain ⟨Ctr, Xtr, hCtr_pos, hXtr16, htr_sw⟩ := hq.rayPi_short_trivial_sw A' B'
  set X₀ : ℝ := max (max Xnt Xtr) (Real.exp 10)
  have hX₀16 : 16 ≤ X₀ := le_trans hXnt16 (le_trans (le_max_left _ _) (le_max_left _ _))
  set C : ℝ := 100 * (1 + Cnt + Ctr) * (1 + 2 * Ctr)
  refine ⟨C, X₀, by positivity, hX₀16, ?_⟩
  intro M hM r hr X Δ a b c d hX hM_le hΔ0 hΔX ha0 hab hb1 hba hcd hdc
  have hX_nt : Xnt ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX_tr : Xtr ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX_exp10 : Real.exp 10 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : 0 < X := by linarith [le_trans hX₀16 hX]
  set L : ℝ := Real.log X
  have hL10 : 10 ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos 10) hX_exp10
    rwa [Real.log_exp] at h1
  have hLpos : 0 < L := by linarith
  have hLge1 : 1 ≤ L := by linarith
  set δ : ℝ := 1 / (8 * L ^ D)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 8 := by
    dsimp only [δ]
    have hpow : (1 : ℝ) ≤ L ^ D := one_le_pow₀ hLge1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set K : ℕ := ⌈1 / δ ^ 3⌉₊ + 1
  have hK1 : 1 ≤ K := by omega
  have hK_ge : 1 / δ ^ 3 ≤ (K : ℝ) := by
    have := Nat.le_ceil (1 / δ ^ 3)
    have hnat : (⌈1 / δ ^ 3⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show ⌈1 / δ ^ 3⌉₊ ≤ K by omega)
    linarith
  have hK_le : (K : ℝ) ≤ 1024 * L ^ (3 * D) := by
    have hceil : (⌈1 / δ ^ 3⌉₊ : ℝ) < 1 / δ ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hδ3 : 1 / δ ^ 3 = 512 * L ^ (3 * D) := by
      dsimp only [δ]
      rw [div_pow, one_pow, one_div_div, mul_pow, ← pow_mul]
      norm_num; ring_nf
    have hpow : (1 : ℝ) ≤ L ^ (3 * D) := one_le_pow₀ hLge1
    have hK_eq : (K : ℝ) = (⌈1 / δ ^ 3⌉₊ : ℝ) + 1 := by exact_mod_cast rfl
    linarith
  have h2K_small : 2 * (K : ℝ) ≤ L ^ (3 * D + 4) := by
    have h1 : (2048 : ℝ) ≤ L ^ 4 := by
      have : (10 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL10 4
      linarith [show (10 : ℝ) ^ 4 = 10000 by norm_num]
    calc 2 * (K : ℝ) ≤ 2048 * L ^ (3 * D) := by linarith
      _ ≤ L ^ 4 * L ^ (3 * D) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = L ^ (3 * D + 4) := by rw [← pow_add]; congr 1; omega
  have h2K_le_pow : 2 * (K : ℝ) ≤ L ^ A' :=
    le_trans h2K_small (pow_le_pow_right₀ hLge1 (le_trans (by omega) (le_max_right A (3 * D + 20))))
  have hM_le' : (M : ℝ) ≤ L ^ A' :=
    le_trans hM_le (pow_le_pow_right₀ hLge1 (le_max_left A (3 * D + 20)))
  have h1_le_pow : (1 : ℝ) ≤ L ^ A' := one_le_pow₀ hLge1
  have hinvK : 1 / (2 * (K : ℝ) * δ ^ 2) ≤ δ / 2 := by
    have hmul : 1 ≤ (K : ℝ) * δ ^ 3 := (div_le_iff₀ (by positivity)).mp hK_ge
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hinvK4 : 1 / (4 * (K : ℝ) * δ ^ 2) ≤ δ / 4 := by
    rw [show 1 / (4 * (K : ℝ) * δ ^ 2) = (1 / (2 * (K : ℝ) * δ ^ 2)) / 2 by ring]
    linarith
  set Bnt : ℝ := 3 * Cnt * X / L ^ B'
  have hBnt_nn : 0 ≤ Bnt := by positivity
  have hBnt_all : ∀ {M₁ : ℕ}, 1 ≤ M₁ → (M₁ : ℝ) ≤ L ^ A' →
      ∀ (χ : RayChar M₁) (j k : ℤ), (χ.isNontrivial ∨ (j, k) ≠ (0, 0)) →
      |j| ≤ 2 * (K : ℤ) → |k| ≤ (K : ℤ) →
      ‖rayPi χ j k (X + Δ) - rayPi χ j k X‖ ≤ Bnt := by
    intro M₁ hM₁ hM₁_le χ j k hnt_jk hj hk
    have hlog_ge : L ≤ Real.log (X + Δ) := Real.log_le_log hXpos (by linarith)
    have hlog_pow : L ^ A' ≤ (Real.log (X + Δ)) ^ A' := pow_le_pow_left₀ hLpos.le hlog_ge A'
    have hlog_powB : L ^ B' ≤ (Real.log (X + Δ)) ^ B' := pow_le_pow_left₀ hLpos.le hlog_ge B'
    have hjR : |(j : ℝ)| ≤ L ^ A' := by
      have hj1 : |(j : ℝ)| ≤ 2 * (K : ℝ) := by exact_mod_cast hj
      exact le_trans hj1 h2K_le_pow
    have hkR : |(k : ℝ)| ≤ L ^ A' := by
      have hk1 : |(k : ℝ)| ≤ (K : ℝ) := by exact_mod_cast hk
      have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      linarith only [hk1, h2K_le_pow, hKnn]
    have h1 := hnt_sw hM₁ χ j k (X + Δ) hnt_jk (by linarith)
      (le_trans hM₁_le hlog_pow) (le_trans hjR hlog_pow) (le_trans hkR hlog_pow)
    have h2 := hnt_sw hM₁ χ j k X hnt_jk hX_nt hM₁_le hjR hkR
    have h1' : ‖rayPi χ j k (X + Δ)‖ ≤ 2 * Cnt * X / L ^ B' := by
      calc ‖rayPi χ j k (X + Δ)‖ ≤ Cnt * (X + Δ) / (Real.log (X + Δ)) ^ B' := h1
        _ ≤ Cnt * (2 * X) / L ^ B' := div_le_div₀ (by positivity) (by nlinarith) (by positivity) hlog_powB
        _ = 2 * Cnt * X / L ^ B' := by ring
    calc ‖rayPi χ j k (X + Δ) - rayPi χ j k X‖
        ≤ ‖rayPi χ j k (X + Δ)‖ + ‖rayPi χ j k X‖ := norm_sub_le _ _
      _ ≤ 2 * Cnt * X / L ^ B' + Cnt * X / L ^ B' := add_le_add h1' h2
      _ = Bnt := by dsimp only [Bnt]; ring
  set Btr : ℝ := Ctr * (X / L ^ B' + Δ ^ 2 / (X * L ^ 2))
  have hBtr_nn : 0 ≤ Btr := by positivity
  have hBtr_all : ∀ (χ : RayChar M), ¬ χ.isNontrivial →
      ‖rayPi χ 0 0 (X + Δ) - rayPi χ 0 0 X - ((Δ / L : ℝ) : ℂ)‖ ≤ Btr :=
    fun χ htriv => htr_sw hM χ X Δ htriv hX_tr hM_le' hΔ0 hΔX
  have hcard_all : ((primeFundDomainIoc X Δ).card : ℝ) ≤ (1 + 2 * Ctr) * X := by
    have htriv1 : ¬ (RayChar.trivial 1).isNontrivial := by
      intro ⟨r₁, _, hne⟩; apply hne; unfold RayChar.trivial; simp
    have h1 := htr_sw le_rfl (RayChar.trivial 1) X Δ htriv1 hX_tr h1_le_pow hΔ0 hΔX
    have hsum1 : rayPi (RayChar.trivial 1) 0 0 (X + Δ) - rayPi (RayChar.trivial 1) 0 0 X =
        ((primeFundDomainIoc X Δ).card : ℂ) := by
      rw [rayPi_sub_eq_sum_primeFundDomainIoc _ 0 0 hXpos.le hΔ0]
      have hconst : ∀ π ∈ primeFundDomainIoc X Δ, rayGrossenchar (RayChar.trivial 1) 0 0 π = 1 := fun π hπ => by
        have hfd : inFundDomain π := (mem_primeFundDomainIoc_iff.mp hπ).1.1
        rw [rayGrossenchar_eq_eTor _ 0 0 (ne_zero_of_inFundDomain hfd) hfd.1]
        have hval1 : (RayChar.trivial 1).val π = 1 := by unfold RayChar.trivial; simp
        have hθ1 : thetaOf (RayChar.trivial 1) = 0 := thetaOf_eq_zero_of_not_isNontrivial le_rfl htriv1
        simp [hval1, hθ1, eTor_zero]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum1] at h1
    have hreal : |((primeFundDomainIoc X Δ).card : ℝ) - Δ / L| ≤ Btr := by
      have : ‖((primeFundDomainIoc X Δ).card : ℂ) - ((Δ / L : ℝ) : ℂ)‖ =
          |((primeFundDomainIoc X Δ).card : ℝ) - Δ / L| := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rwa [← this]
    have hle1 : Δ / L ≤ X := le_trans (div_le_div₀ hXpos.le hΔX zero_lt_one hLge1) (by rw [div_one])
    have hle2 : X / L ^ B' ≤ X := div_le_self hXpos.le (one_le_pow₀ hLge1)
    have hle3 : Δ ^ 2 / (X * L ^ 2) ≤ X := by
      calc Δ ^ 2 / (X * L ^ 2) ≤ X ^ 2 / X :=
            div_le_div₀ (by positivity) (pow_le_pow_left₀ hΔ0 hΔX 2) hXpos
              (le_mul_of_one_le_right hXpos.le (one_le_pow₀ hLge1))
        _ = X := by field_simp [hXpos.ne']
    have hup := (abs_sub_le_iff.mp hreal).1
    dsimp only [Btr] at hup
    nlinarith
  have hK3_Bnt : (2 * (K : ℝ)) ^ 3 * Bnt ≤ Cnt * X / L ^ D := by
    have h3_small : (2 * (K : ℝ)) ^ 3 ≤ L ^ (9 * D + 12) := by
      calc (2 * (K : ℝ)) ^ 3 ≤ (L ^ (3 * D + 4)) ^ 3 := pow_le_pow_left₀ (by positivity) h2K_small 3
        _ = L ^ (9 * D + 12) := by rw [← pow_mul]; congr 1; ring
    have h3_L : 3 * L ^ (9 * D + 12) * L ^ D ≤ L ^ B' := by
      calc 3 * L ^ (9 * D + 12) * L ^ D
          ≤ L * L ^ (9 * D + 12) * L ^ D := by
            have : (0 : ℝ) ≤ L ^ (9 * D + 12) * L ^ D := by positivity
            nlinarith
        _ = L ^ (10 * D + 13) := by rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega
        _ ≤ L ^ B' := pow_le_pow_right₀ hLge1 (by omega)
    dsimp only [Bnt]
    calc (2 * (K : ℝ)) ^ 3 * (3 * Cnt * X / L ^ B')
        = Cnt * X * (3 * (2 * (K : ℝ)) ^ 3) / L ^ B' := by ring
      _ ≤ Cnt * X * (3 * L ^ (9 * D + 12)) / L ^ B' := by gcongr
      _ ≤ Cnt * X / L ^ D := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc Cnt * X * (3 * L ^ (9 * D + 12)) * L ^ D
              = Cnt * X * (3 * L ^ (9 * D + 12) * L ^ D) := by ring
            _ ≤ Cnt * X * L ^ B' := mul_le_mul_of_nonneg_left h3_L (by positivity)
  have hK2_Bnt : (2 * (K : ℝ)) ^ 2 * Bnt ≤ Cnt * X / L ^ D := by
    have h2K1 : (1 : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (show 1 ≤ 2 * K by omega)
    have : (2 * (K : ℝ)) ^ 2 ≤ (2 * (K : ℝ)) ^ 3 := by nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right this hBnt_nn) hK3_Bnt
  have h2K_Bnt : 2 * (K : ℝ) * Bnt ≤ Cnt * X / L ^ D := by
    have h2K1 : (1 : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (show 1 ≤ 2 * K by omega)
    have : 2 * (K : ℝ) ≤ (2 * (K : ℝ)) ^ 3 := by nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right this hBnt_nn) hK3_Bnt
  have hBtr_le : Btr ≤ Ctr * (X / L ^ D + Δ ^ 2 / (X * L ^ 2)) := by
    dsimp only [Btr]
    have hpow : L ^ D ≤ L ^ B' := pow_le_pow_right₀ hLge1 (by omega)
    have hdiv : X / L ^ B' ≤ X / L ^ D := div_le_div_of_nonneg_left hXpos.le (by positivity) hpow
    nlinarith
  set Pint := (primeFundDomainIoc X Δ).filter (fun π => δ ≤ torusU π ∧ torusU π ≤ 1 - δ)
  set Pbd := (primeFundDomainIoc X Δ).filter (fun π => ¬ (δ ≤ torusU π ∧ torusU π ≤ 1 - δ))
  have hPbd_card : (Pbd.card : ℝ) ≤ (5 * δ * (1 + 2 * Ctr) + Cnt / L ^ D) * X := by
    have hbd := card_boundary_strip_primeFundDomainIoc_le hK1 hXpos.le hΔ0 hδ0 hδ1 (Bnt := Bnt)
      fun j hj0 hj => hBnt_all le_rfl h1_le_pow (RayChar.trivial 1) j 0
        (Or.inr (by intro h; exact hj0 (congrArg Prod.fst h))) (le_trans hj (by omega)) (by simp)
    have h1 : (4 * δ + 1 / (4 * (K : ℝ) * δ ^ 2)) * ((primeFundDomainIoc X Δ).card : ℝ) ≤
        5 * δ * ((1 + 2 * Ctr) * X) :=
      mul_le_mul (by linarith) hcard_all (Nat.cast_nonneg _) (by positivity)
    linarith [show Cnt * X / L ^ D = (Cnt / L ^ D) * X by ring]
  -- Shared error bound `E_sm` for any smoothed sector evaluation.
  set E_sm : ℝ := Btr + (2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) * ((primeFundDomainIoc X Δ).card : ℝ) +
      ((2 * (K : ℝ)) ^ 3 + (2 * (K : ℝ)) ^ 2) * Bnt + 2 * (Pbd.card : ℝ)
  have hE_sm_le : E_sm ≤ 25 * (1 + Cnt + Ctr) * (1 + 2 * Ctr) * (X / L ^ D + Δ ^ 2 / (X * L ^ 2)) := by
    have hpi_le : Real.pi < 4 := Real.pi_lt_four
    have h1 : (2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) * ((primeFundDomainIoc X Δ).card : ℝ) ≤
        9 * δ * ((1 + 2 * Ctr) * X) :=
      mul_le_mul (by nlinarith) hcard_all (Nat.cast_nonneg _) (by positivity)
    have hδX : δ * X = (1 / 8) * (X / L ^ D) := by dsimp only [δ]; ring
    have h2 : ((2 * (K : ℝ)) ^ 3 + (2 * (K : ℝ)) ^ 2) * Bnt ≤ 2 * Cnt * (X / L ^ D) := by
      have : ((2 * (K : ℝ)) ^ 3 + (2 * (K : ℝ)) ^ 2) * Bnt =
          (2 * (K : ℝ)) ^ 3 * Bnt + (2 * (K : ℝ)) ^ 2 * Bnt := by ring
      rw [this]
      linarith [show Cnt * X / L ^ D = Cnt * (X / L ^ D) by ring]
    have h3 : 2 * (Pbd.card : ℝ) ≤ (10 / 8 * (1 + 2 * Ctr) + 2 * Cnt) * (X / L ^ D) := by
      have hmul : 2 * ((5 * δ * (1 + 2 * Ctr) + Cnt / L ^ D) * X) =
          10 * (1 + 2 * Ctr) * (δ * X) + 2 * Cnt * (X / L ^ D) := by ring
      rw [hδX] at hmul
      linarith
    have hnn_X : 0 ≤ X / L ^ D := by positivity
    have hnn_D : 0 ≤ Δ ^ 2 / (X * L ^ 2) := by positivity
    dsimp only [E_sm]
    have h1' : 9 * δ * ((1 + 2 * Ctr) * X) = (9 / 8) * (1 + 2 * Ctr) * (X / L ^ D) := by
      have := hδX; linear_combination 9 * (1 + 2 * Ctr) * this
    have hCtr_le : Ctr ≤ (1 + Cnt + Ctr) * (1 + 2 * Ctr) := by nlinarith
    have hCnt_le : Cnt ≤ (1 + Cnt + Ctr) * (1 + 2 * Ctr) := by nlinarith
    have h12_le : 1 + 2 * Ctr ≤ (1 + Cnt + Ctr) * (1 + 2 * Ctr) := by nlinarith
    nlinarith
  -- Target sector set `S_sec`.
  set S_sec := (primeFundDomainIoc X Δ).filter (fun π =>
      cubicCongr M π r ∧ a ≤ torusU π ∧ torusU π ≤ b ∧ inMod1Interval c d (torusV π))
  set S_int := Pint.filter (fun π =>
      cubicCongr M π r ∧ a ≤ torusU π ∧ torusU π ≤ b ∧ inMod1Interval c d (torusV π))
  have hS_split : (S_int.card : ℝ) ≤ (S_sec.card : ℝ) ∧ (S_sec.card : ℝ) ≤ (S_int.card : ℝ) + (Pbd.card : ℝ) := by
    have hsub : S_int ⊆ S_sec := by
      intro π hπ
      simp only [S_int, Pint, S_sec, Finset.mem_filter] at hπ ⊢
      exact ⟨hπ.1.1, hπ.2⟩
    have hdiff_sub : S_sec \ S_int ⊆ Pbd := by
      intro π hπ
      simp only [Finset.mem_sdiff, S_sec, S_int, Pint, Pbd, Finset.mem_filter] at hπ ⊢
      refine ⟨hπ.1.1, fun hu => hπ.2 ⟨⟨hπ.1.1, hu⟩, hπ.1.2⟩⟩
    have hcard_sdiff : S_sec.card ≤ S_int.card + Pbd.card := by
      have h1 : S_sec.card = (S_sec \ S_int).card + S_int.card := by
        rw [Finset.card_sdiff_add_card_eq_card hsub]
      have h2 := Finset.card_le_card hdiff_sub
      omega
    exact ⟨by exact_mod_cast Finset.card_le_card hsub, by exact_mod_cast hcard_sdiff⟩
  have hphi_ge1 : (1 : ℝ) ≤ ((cubicUnitResidues M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨r, hr⟩
  have hΔL_le_X : Δ / L ≤ X :=
    le_trans (div_le_div₀ hXpos.le hΔX zero_lt_one hLge1) (by rw [div_one])
  have hδX : δ * X = (1 / 8) * (X / L ^ D) := by dsimp only [δ]; ring
  -- **UPPER BOUND** on `S_sec.card`.
  have h_upper : (S_sec.card : ℝ) -
      ((b - a) * (d - c) / ((cubicUnitResidues M).card : ℝ)) * (Δ / L) ≤
      C * (X / L ^ D + Δ ^ 2 / (X * L ^ 2)) := by
    have hpt_maj : ∀ π ∈ S_int,
        1 ≤ fejerIntervalReal K (a - δ) (b + δ) (torusU π) *
            fejerIntervalReal K (c - δ) (d + δ) (torusV π) + δ := by
      intro π hπ
      have hmem := (Finset.mem_filter.mp hπ).2
      have hm1 := one_le_fejerInterval_majorant hK1 hδ0 (by linarith) hab (by linarith)
        ⟨0, by simpa using hmem.2.1, by simpa using hmem.2.2.1⟩
      have hm2 := one_le_fejerInterval_majorant hK1 hδ0 (by linarith) hcd (by linarith) hmem.2.2.2
      change 1 ≤ fejerIntervalReal K (a - δ) (b + δ) (torusU π) + 1 / (4 * (K : ℝ) * δ ^ 2) at hm1
      change 1 ≤ fejerIntervalReal K (c - δ) (d + δ) (torusV π) + 1 / (4 * (K : ℝ) * δ ^ 2) at hm2
      have hf1_nn := fejerIntervalReal_nonneg K (a := a - δ) (b := b + δ) (by linarith) (torusU π)
      have hf2_le := fejerIntervalReal_le_one hK1 (a := c - δ) (b := d + δ) (by linarith) (by linarith) (torusV π)
      have hf1_le := fejerIntervalReal_le_one hK1 (a := a - δ) (b := b + δ) (by linarith) (by linarith) (torusU π)
      nlinarith
    have hsum_maj : (S_int.card : ℝ) ≤
        (∑ π ∈ Pint.filter (fun π => cubicCongr M π r),
          fejerIntervalReal K (a - δ) (b + δ) (torusU π) *
            fejerIntervalReal K (c - δ) (d + δ) (torusV π)) +
        δ * ((primeFundDomainIoc X Δ).card : ℝ) := by
      have h1 : (S_int.card : ℝ) ≤
          ∑ π ∈ S_int, (fejerIntervalReal K (a - δ) (b + δ) (torusU π) *
            fejerIntervalReal K (c - δ) (d + δ) (torusV π) + δ) := by
        calc (S_int.card : ℝ) = ∑ _π ∈ S_int, (1 : ℝ) := by simp
          _ ≤ _ := Finset.sum_le_sum hpt_maj
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
      have hsub : S_int ⊆ Pint.filter (fun π => cubicCongr M π r) := by
        intro π hπ
        simp only [S_int, Finset.mem_filter] at hπ ⊢
        exact ⟨hπ.1, hπ.2.1⟩
      have h2 : ∑ π ∈ S_int, fejerIntervalReal K (a - δ) (b + δ) (torusU π) *
            fejerIntervalReal K (c - δ) (d + δ) (torusV π) ≤
          ∑ π ∈ Pint.filter (fun π => cubicCongr M π r),
            fejerIntervalReal K (a - δ) (b + δ) (torusU π) *
              fejerIntervalReal K (c - δ) (d + δ) (torusV π) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun π _ _ =>
          mul_nonneg (fejerIntervalReal_nonneg K (by linarith) _) (fejerIntervalReal_nonneg K (by linarith) _)
      have h3 : (S_int.card : ℝ) * δ ≤ δ * ((primeFundDomainIoc X Δ).card : ℝ) := by
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ hδ0.le
        exact_mod_cast le_trans (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
      linarith
    have hsm := norm_smoothed_ray_sector_sub_le hM hK1 hr hXpos.le hΔ0 hδ0 (by linarith)
      (a' := a - δ) (b' := b + δ) (c' := c - δ) (d' := d + δ)
      (by linarith) (by linarith) (by linarith) (by linarith) hBnt_nn hBtr_nn
      (fun χ j k hnt hj hk => hBnt_all hM hM_le' χ j k hnt hj hk) hBtr_all
    have hsm_up := (abs_sub_le_iff.mp hsm).1
    have hmain_diff :
        (((b + δ) - (a - δ)) * ((d + δ) - (c - δ)) / ((cubicUnitResidues M).card : ℝ)) * (Δ / L) -
        ((b - a) * (d - c) / ((cubicUnitResidues M).card : ℝ)) * (Δ / L) ≤ 3 * δ * X := by
      have hnum : ((b + δ) - (a - δ)) * ((d + δ) - (c - δ)) - (b - a) * (d - c) =
          2 * δ * (b - a + (d - c) + 2 * δ) := by ring
      have hfac : b - a + (d - c) + 2 * δ ≤ 3 / 2 := by linarith
      have hdiff_le : ((b + δ) - (a - δ)) * ((d + δ) - (c - δ)) - (b - a) * (d - c) ≤ 3 * δ := by
        rw [hnum]; nlinarith only [hfac, hδ0]
      have hdiv_le : (((b + δ) - (a - δ)) * ((d + δ) - (c - δ)) - (b - a) * (d - c)) /
          ((cubicUnitResidues M).card : ℝ) ≤ 3 * δ :=
        le_trans (div_le_self (by rw [hnum]; nlinarith only [hab, hcd, hδ0]) hphi_ge1) hdiff_le
      calc (((b + δ) - (a - δ)) * ((d + δ) - (c - δ)) / ((cubicUnitResidues M).card : ℝ)) * (Δ / L) -
            ((b - a) * (d - c) / ((cubicUnitResidues M).card : ℝ)) * (Δ / L)
          = ((((b + δ) - (a - δ)) * ((d + δ) - (c - δ)) - (b - a) * (d - c)) /
              ((cubicUnitResidues M).card : ℝ)) * (Δ / L) := by ring
        _ ≤ (3 * δ) * X := mul_le_mul hdiv_le hΔL_le_X (by positivity) (by positivity)
        _ = 3 * δ * X := by ring
    have hnn_X : 0 ≤ X / L ^ D := by positivity
    have hnn_D : 0 ≤ Δ ^ 2 / (X * L ^ 2) := by positivity
    have h12_le : 1 + 2 * Ctr ≤ (1 + Cnt + Ctr) * (1 + 2 * Ctr) := by nlinarith only [hCnt_pos, hCtr_pos]
    have hCnt_le : Cnt ≤ (1 + Cnt + Ctr) * (1 + 2 * Ctr) := by nlinarith only [hCnt_pos, hCtr_pos]
    have h1_le : (1 : ℝ) ≤ (1 + Cnt + Ctr) * (1 + 2 * Ctr) := by nlinarith only [hCnt_pos, hCtr_pos]
    have hδ_card : δ * ((primeFundDomainIoc X Δ).card : ℝ) ≤ (1 + 2 * Ctr) * (X / L ^ D) := by
      calc δ * ((primeFundDomainIoc X Δ).card : ℝ) ≤ δ * ((1 + 2 * Ctr) * X) :=
            mul_le_mul_of_nonneg_left hcard_all hδ0.le
        _ = (1 + 2 * Ctr) * (δ * X) := by ring
        _ = (1 / 8) * (1 + 2 * Ctr) * (X / L ^ D) := by rw [hδX]; ring
        _ ≤ (1 + 2 * Ctr) * (X / L ^ D) := by nlinarith only [hCtr_pos, hnn_X]
    have hPbd_le : (Pbd.card : ℝ) ≤ ((1 + 2 * Ctr) + Cnt) * (X / L ^ D) := by
      have htmp : (5 * δ * (1 + 2 * Ctr) + Cnt / L ^ D) * X =
          (5 / 8) * (1 + 2 * Ctr) * (X / L ^ D) + Cnt * (X / L ^ D) := by
        have := hδX; linear_combination 5 * (1 + 2 * Ctr) * this
      nlinarith only [hPbd_card, htmp, hCtr_pos, hnn_X]
    have hsm_up' : (∑ π ∈ Pint.filter (fun π => cubicCongr M π r),
          fejerIntervalReal K (a - δ) (b + δ) (torusU π) *
            fejerIntervalReal K (c - δ) (d + δ) (torusV π)) -
        (((b + δ) - (a - δ)) * ((d + δ) - (c - δ)) / ((cubicUnitResidues M).card : ℝ)) * (Δ / L) ≤ E_sm := by
      simpa only [Pint, Pbd, E_sm, L] using hsm_up
    have hK_fac : (1 + 2 * Ctr) * (X / L ^ D) ≤ (1 + Cnt + Ctr) * (1 + 2 * Ctr) * (X / L ^ D) :=
      mul_le_mul_of_nonneg_right h12_le hnn_X
    have hCnt_fac : Cnt * (X / L ^ D) ≤ (1 + Cnt + Ctr) * (1 + 2 * Ctr) * (X / L ^ D) :=
      mul_le_mul_of_nonneg_right hCnt_le hnn_X
    have h1_fac : (X / L ^ D) ≤ (1 + Cnt + Ctr) * (1 + 2 * Ctr) * (X / L ^ D) := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right h1_le hnn_X
    have hD_fac : (0 : ℝ) ≤ (1 + Cnt + Ctr) * (1 + 2 * Ctr) * (Δ ^ 2 / (X * L ^ 2)) := by positivity
    dsimp only [C]
    have hE_sm_le' : E_sm ≤ 25 * (1 + Cnt + Ctr) * (1 + 2 * Ctr) * (X / L ^ D) +
        25 * (1 + Cnt + Ctr) * (1 + 2 * Ctr) * (Δ ^ 2 / (X * L ^ 2)) := by
      simpa only [mul_add] using hE_sm_le
    rw [mul_add]
    linarith only [hS_split.2, hsum_maj, hsm_up', hE_sm_le', hmain_diff, hδ_card, hPbd_le, hδX,
      hK_fac, hCnt_fac, h1_fac, hD_fac]
  -- **LOWER BOUND** on `S_sec.card`.
  have h_lower : ((b - a) * (d - c) / ((cubicUnitResidues M).card : ℝ)) * (Δ / L) - (S_sec.card : ℝ) ≤
      C * (X / L ^ D + Δ ^ 2 / (X * L ^ 2)) := by
    by_cases hthin : b - a ≤ 2 * δ ∨ d - c ≤ 2 * δ
    · have hprod_le : (b - a) * (d - c) ≤ 2 * δ := by
        rcases hthin with h1 | h2
        · nlinarith only [h1, hab, hcd, hdc]
        · nlinarith only [h2, hab, hcd, hba]
      have hmain_le : ((b - a) * (d - c) / ((cubicUnitResidues M).card : ℝ)) * (Δ / L) ≤ 2 * δ * X := by
        have hdiv : (b - a) * (d - c) / ((cubicUnitResidues M).card : ℝ) ≤ 2 * δ :=
          le_trans (div_le_self (mul_nonneg (by linarith only [hab]) (by linarith only [hcd])) hphi_ge1) hprod_le
        calc _ ≤ (2 * δ) * X := mul_le_mul hdiv hΔL_le_X (by positivity) (by positivity)
          _ = 2 * δ * X := by ring
      have h1_le : (1 : ℝ) ≤ (1 + Cnt + Ctr) * (1 + 2 * Ctr) := by nlinarith only [hCnt_pos, hCtr_pos]
      have hnn_X : 0 ≤ X / L ^ D := by positivity
      have hnn_D : 0 ≤ Δ ^ 2 / (X * L ^ 2) := by positivity
      have h1_fac : (X / L ^ D) ≤ (1 + Cnt + Ctr) * (1 + 2 * Ctr) * (X / L ^ D) := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right h1_le hnn_X
      have hD_fac : (0 : ℝ) ≤ (1 + Cnt + Ctr) * (1 + 2 * Ctr) * (Δ ^ 2 / (X * L ^ 2)) := by positivity
      have hSn : (0 : ℝ) ≤ (S_sec.card : ℝ) := Nat.cast_nonneg _
      have h2δX : 2 * δ * X = (1 / 4) * (X / L ^ D) := by
        have : 2 * δ * X = 2 * (δ * X) := by ring
        linarith only [this, hδX]
      dsimp only [C]
      rw [show 100 * (1 + Cnt + Ctr) * (1 + 2 * Ctr) * (X / L ^ D + Δ ^ 2 / (X * L ^ 2)) =
        100 * ((1 + Cnt + Ctr) * (1 + 2 * Ctr) * (X / L ^ D)) +
        100 * ((1 + Cnt + Ctr) * (1 + 2 * Ctr) * (Δ ^ 2 / (X * L ^ 2))) by ring]
      linarith only [hmain_le, h2δX, h1_fac, hD_fac, hSn, hnn_X]
    · push Not at hthin
      have hba_gt : 2 * δ < b - a := hthin.1
      have hdc_gt : 2 * δ < d - c := hthin.2
      -- On `Pint ∩ {π == r (mod M)}`: `Φ⁻_u * Φ⁻_v ≤ 1_{π ∈ S_int} + δ / 4`.
      have hsum_min :
          (∑ π ∈ Pint.filter (fun π => cubicCongr M π r),
            fejerIntervalReal K (a + δ) (b - δ) (torusU π) *
              fejerIntervalReal K (c + δ) (d - δ) (torusV π)) ≤
          (S_int.card : ℝ) + δ * ((primeFundDomainIoc X Δ).card : ℝ) := by
        have hpt : ∀ π ∈ Pint.filter (fun π => cubicCongr M π r),
            fejerIntervalReal K (a + δ) (b - δ) (torusU π) *
              fejerIntervalReal K (c + δ) (d - δ) (torusV π) ≤
            (if π ∈ S_int then (1 : ℝ) else 0) + δ := by
          intro π hπ
          have hπ_int : π ∈ Pint := (Finset.mem_filter.mp hπ).1
          have hπ_congr : cubicCongr M π r := (Finset.mem_filter.mp hπ).2
          have hu_int := (Finset.mem_filter.mp hπ_int).2
          have hf1_nn := fejerIntervalReal_nonneg K (a := a + δ) (b := b - δ) (by linarith) (torusU π)
          have hf2_nn := fejerIntervalReal_nonneg K (a := c + δ) (b := d - δ) (by linarith) (torusV π)
          have hf1_le := fejerIntervalReal_le_one hK1 (a := a + δ) (b := b - δ) (by linarith) (by linarith) (torusU π)
          have hf2_le := fejerIntervalReal_le_one hK1 (a := c + δ) (b := d - δ) (by linarith) (by linarith) (torusV π)
          by_cases hin : π ∈ S_int
          · rw [ite_eq_left hin]; nlinarith only [hf1_nn, hf2_nn, hf1_le, hf2_le, hδ0]
          · rw [ite_eq_right hin, zero_add]
            have hnot_and : ¬ (a ≤ torusU π ∧ torusU π ≤ b ∧ inMod1Interval c d (torusV π)) := by
              intro h; exact hin (Finset.mem_filter.mpr ⟨hπ_int, hπ_congr, h⟩)
            by_cases hu_in : a ≤ torusU π ∧ torusU π ≤ b
            · have hv_out : ∀ m : ℤ, ¬ (c ≤ torusV π - (m : ℝ) ∧ torusV π - (m : ℝ) ≤ d) := by
                intro m hm; exact hnot_and ⟨hu_in.1, hu_in.2, ⟨m, hm⟩⟩
              have hmin := fejerInterval_minorant_le hK1 hδ0 (by linarith only [hdc_gt]) (by linarith only [hdc, hδ0]) hv_out
              change fejerIntervalReal K (c + δ) (d - δ) (torusV π) ≤ 1 / (4 * (K : ℝ) * δ ^ 2) at hmin
              nlinarith only [hf1_nn, hf1_le, hf2_nn, hmin, hinvK4, hδ0]
            · have hu_out : ∀ m : ℤ, ¬ (a ≤ torusU π - (m : ℝ) ∧ torusU π - (m : ℝ) ≤ b) := by
                intro m hm
                have hm0 : m = 0 := by
                  rcases lt_trichotomy m 0 with hlt | rfl | hgt
                  · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
                    linarith only [hu_int.1, hm.2, this, hb1, hδ0]
                  · rfl
                  · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
                    linarith only [hu_int.2, hm.1, this, ha0, hδ0]
                subst hm0
                simp only [Int.cast_zero, sub_zero] at hm
                exact hu_in hm
              have hmin := fejerInterval_minorant_le hK1 hδ0 (by linarith only [hba_gt]) (by linarith only [hba, hδ0]) hu_out
              change fejerIntervalReal K (a + δ) (b - δ) (torusU π) ≤ 1 / (4 * (K : ℝ) * δ ^ 2) at hmin
              nlinarith only [hf2_nn, hf2_le, hf1_nn, hmin, hinvK4, hδ0]
        have h1 := Finset.sum_le_sum hpt
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
        have hsub : S_int ⊆ Pint.filter (fun π => cubicCongr M π r) := by
          intro π hπ
          simp only [S_int, Finset.mem_filter] at hπ ⊢
          exact ⟨hπ.1, hπ.2.1⟩
        have hcard_eq : (∑ π ∈ Pint.filter (fun π => cubicCongr M π r), if π ∈ S_int then (1 : ℝ) else 0) =
            (S_int.card : ℝ) := by
          rw [← Finset.sum_filter]
          have hfeq : (Pint.filter (fun π => cubicCongr M π r)).filter (fun π => π ∈ S_int) = S_int := by
            ext π; simp only [Finset.mem_filter, and_iff_right_iff_imp]; intro h
            exact Finset.mem_filter.mp (hsub h)
          rw [hfeq]; simp
        have hcard_le : ((Pint.filter (fun π => cubicCongr M π r)).card : ℝ) * δ ≤
            δ * ((primeFundDomainIoc X Δ).card : ℝ) := by
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ hδ0.le
          exact_mod_cast le_trans (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
        linarith
      have hsm := norm_smoothed_ray_sector_sub_le hM hK1 hr hXpos.le hΔ0 hδ0 (by linarith)
        (a' := a + δ) (b' := b - δ) (c' := c + δ) (d' := d - δ)
        (by linarith) (by linarith) (by linarith) (by linarith) hBnt_nn hBtr_nn
        (fun χ j k hnt hj hk => hBnt_all hM hM_le' χ j k hnt hj hk) hBtr_all
      have hsm_lo := (abs_sub_le_iff.mp hsm).2
      have hmain_diff :
          ((b - a) * (d - c) / ((cubicUnitResidues M).card : ℝ)) * (Δ / L) -
          (((b - δ) - (a + δ)) * ((d - δ) - (c + δ)) / ((cubicUnitResidues M).card : ℝ)) * (Δ / L) ≤ 2 * δ * X := by
        have hnum : (b - a) * (d - c) - ((b - δ) - (a + δ)) * ((d - δ) - (c + δ)) =
            2 * δ * (b - a + (d - c) - 2 * δ) := by ring
        have hdiff_le : (b - a) * (d - c) - ((b - δ) - (a + δ)) * ((d - δ) - (c + δ)) ≤ 2 * δ := by
          rw [hnum]; nlinarith only [hba, hdc, hδ0]
        have hdiv_le : ((b - a) * (d - c) - ((b - δ) - (a + δ)) * ((d - δ) - (c + δ))) /
            ((cubicUnitResidues M).card : ℝ) ≤ 2 * δ :=
          le_trans (div_le_self (by rw [hnum]; nlinarith only [hba_gt, hdc_gt, hδ0]) hphi_ge1) hdiff_le
        calc _ = (((b - a) * (d - c) - ((b - δ) - (a + δ)) * ((d - δ) - (c + δ))) /
                ((cubicUnitResidues M).card : ℝ)) * (Δ / L) := by ring
          _ ≤ (2 * δ) * X := mul_le_mul hdiv_le hΔL_le_X (by positivity) (by positivity)
          _ = 2 * δ * X := by ring
      have hnn_X : 0 ≤ X / L ^ D := by positivity
      have hnn_D : 0 ≤ Δ ^ 2 / (X * L ^ 2) := by positivity
      have h12_le : 1 + 2 * Ctr ≤ (1 + Cnt + Ctr) * (1 + 2 * Ctr) := by nlinarith only [hCnt_pos, hCtr_pos]
      have h1_le : (1 : ℝ) ≤ (1 + Cnt + Ctr) * (1 + 2 * Ctr) := by nlinarith only [hCnt_pos, hCtr_pos]
      have hδ_card : δ * ((primeFundDomainIoc X Δ).card : ℝ) ≤ (1 + 2 * Ctr) * (X / L ^ D) := by
        calc δ * ((primeFundDomainIoc X Δ).card : ℝ) ≤ δ * ((1 + 2 * Ctr) * X) :=
              mul_le_mul_of_nonneg_left hcard_all hδ0.le
          _ = (1 / 8) * (1 + 2 * Ctr) * (X / L ^ D) := by
              have := hδX; linear_combination (1 + 2 * Ctr) * this
          _ ≤ (1 + 2 * Ctr) * (X / L ^ D) := by nlinarith only [hCtr_pos, hnn_X]
      have hsm_lo' : (((b - δ) - (a + δ)) * ((d - δ) - (c + δ)) / ((cubicUnitResidues M).card : ℝ)) * (Δ / L) -
          (∑ π ∈ Pint.filter (fun π => cubicCongr M π r),
            fejerIntervalReal K (a + δ) (b - δ) (torusU π) *
              fejerIntervalReal K (c + δ) (d - δ) (torusV π)) ≤ E_sm := by
        simpa only [Pint, Pbd, E_sm, L] using hsm_lo
      have hK_fac : (1 + 2 * Ctr) * (X / L ^ D) ≤ (1 + Cnt + Ctr) * (1 + 2 * Ctr) * (X / L ^ D) :=
        mul_le_mul_of_nonneg_right h12_le hnn_X
      have h1_fac : (X / L ^ D) ≤ (1 + Cnt + Ctr) * (1 + 2 * Ctr) * (X / L ^ D) := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right h1_le hnn_X
      have hD_fac : (0 : ℝ) ≤ (1 + Cnt + Ctr) * (1 + 2 * Ctr) * (Δ ^ 2 / (X * L ^ 2)) := by positivity
      have h2δX : 2 * δ * X = (1 / 4) * (X / L ^ D) := by
        have : 2 * δ * X = 2 * (δ * X) := by ring
        linarith only [this, hδX]
      dsimp only [C]
      have hE_sm_le' : E_sm ≤ 25 * ((1 + Cnt + Ctr) * (1 + 2 * Ctr) * (X / L ^ D)) +
          25 * ((1 + Cnt + Ctr) * (1 + 2 * Ctr) * (Δ ^ 2 / (X * L ^ 2))) := by
        calc E_sm ≤ 25 * (1 + Cnt + Ctr) * (1 + 2 * Ctr) * (X / L ^ D + Δ ^ 2 / (X * L ^ 2)) := hE_sm_le
          _ = _ := by ring
      rw [show 100 * (1 + Cnt + Ctr) * (1 + 2 * Ctr) * (X / L ^ D + Δ ^ 2 / (X * L ^ 2)) =
        100 * ((1 + Cnt + Ctr) * (1 + 2 * Ctr) * (X / L ^ D)) +
        100 * ((1 + Cnt + Ctr) * (1 + 2 * Ctr) * (Δ ^ 2 / (X * L ^ 2))) by ring]
      linarith only [hS_split.1, hsum_min, hsm_lo', hE_sm_le', hmain_diff, hδ_card, h2δX,
        hK_fac, h1_fac, hD_fac, hnn_X]
  exact abs_sub_le_iff.mpr ⟨h_upper, h_lower⟩

end

end HeathBrown2001

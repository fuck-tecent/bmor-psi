import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIJacobiFejerFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.QuadLargeSieveFIBase

/-!
# Fejér-Schur L2 Bounds and Jacobi L2 Lifts to `[-L, L]`

Core harmonic primitives for `RoughFIJacobiDual`:
1. `fejer_l2_schur_1d` and `fejer_l2_schur_2d`: 1D and 2D finite Fejér-weighted Schur L2 bounds.
2. `jacobi_l2_polya_vinogradov_Icc`: self-contained Pólya–Vinogradov L2 bound over `a ∈ [-L, L]`
   and `g ∈ oddSqf G` with divisor count `≤ T_τ`.
3. `quadSieveBound_reciprocity_flip`, `jacobi_l2_quadSieve_Icc`, and `jacobi_l2_quadSieve_linear_Icc`:
   lifting `QuadSieveBound` from `oddSqf` to all integers `a ∈ [-L, L]` via `a = ± 2^e s² m`.
-/

open scoped BigOperators Classical

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

section FejerSchur

private lemma fejerKernel_neg (L : ℕ) (θ : ℝ) : fejerKernel L (-θ) = fejerKernel L θ := by
  unfold fejerKernel
  have hconj : (∑ k ∈ Finset.range L, eExp ((k : ℝ) * (-θ))) =
      starRingEnd ℂ (∑ k ∈ Finset.range L, eExp ((k : ℝ) * θ)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← eExp_neg]; congr 1; ring
  have hnorm : ‖∑ k ∈ Finset.range L, eExp ((k : ℝ) * (-θ))‖ =
      ‖∑ k ∈ Finset.range L, eExp ((k : ℝ) * θ)‖ := by
    rw [hconj, Complex.norm_conj]
  rw [hnorm]

private lemma fejerKernel_sub_comm (L : ℕ) (θ₁ θ₂ : ℝ) :
    fejerKernel L (θ₁ - θ₂) = fejerKernel L (θ₂ - θ₁) := by
  have : θ₁ - θ₂ = -(θ₂ - θ₁) := by ring
  rw [this, fejerKernel_neg]

/-- 1D finite Fejér-weighted Schur L2 bound over `n ∈ Finset.Icc (-L) L`. -/
theorem fejer_l2_schur_1d {ι : Type*} (S : Finset ι) (a : ι → ℂ) (θ : ι → ℝ) (L : ℕ) :
    let L_f : ℕ := 2 * L + 2
    (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖∑ i ∈ S, a i * eExp ((n : ℝ) * θ i)‖ ^ 2) ≤
      2 * ∑ i ∈ S, ‖a i‖ ^ 2 * ∑ j ∈ S, fejerKernel L_f (θ i - θ j) := by
  dsimp only
  set L_f : ℕ := 2 * L + 2
  have hLf_pos : 0 < L_f := by omega
  have hLfR : (0 : ℝ) < (L_f : ℝ) := by exact_mod_cast hLf_pos
  have hsub : Finset.Icc (-(L : ℤ)) (L : ℤ) ⊆ Finset.Icc (-(L_f : ℤ) + 1) ((L_f : ℤ) - 1) := by
    intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  have hwt_ge : ∀ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      (1 : ℝ) ≤ 2 * (1 - (|n| : ℝ) / (L_f : ℝ)) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have habs : (|n| : ℝ) ≤ (L : ℝ) := by exact_mod_cast (abs_le.mpr hn)
    have hdiv : (|n| : ℝ) / (L_f : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hLfR]
      have : (L_f : ℝ) = 2 * (L : ℝ) + 2 := by exact_mod_cast rfl
      linarith
    linarith
  have hwt_nn : ∀ n ∈ Finset.Icc (-(L_f : ℤ) + 1) ((L_f : ℤ) - 1),
      0 ≤ (1 : ℝ) - (|n| : ℝ) / (L_f : ℝ) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have habs : (|n| : ℝ) ≤ (L_f : ℝ) := by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩)
    linarith [(div_le_one hLfR).mpr habs]
  have hdom : (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖∑ i ∈ S, a i * eExp ((n : ℝ) * θ i)‖ ^ 2) ≤
      2 * ∑ n ∈ Finset.Icc (-(L_f : ℤ) + 1) ((L_f : ℤ) - 1),
        (1 - (|n| : ℝ) / (L_f : ℝ)) * ‖∑ i ∈ S, a i * eExp ((n : ℝ) * θ i)‖ ^ 2 := by
    rw [Finset.mul_sum]
    calc (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖∑ i ∈ S, a i * eExp ((n : ℝ) * θ i)‖ ^ 2)
        ≤ ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            2 * ((1 - (|n| : ℝ) / (L_f : ℝ)) * ‖∑ i ∈ S, a i * eExp ((n : ℝ) * θ i)‖ ^ 2) := by
          refine Finset.sum_le_sum fun n hn => ?_
          calc ‖∑ i ∈ S, a i * eExp ((n : ℝ) * θ i)‖ ^ 2
              = 1 * ‖∑ i ∈ S, a i * eExp ((n : ℝ) * θ i)‖ ^ 2 := (one_mul _).symm
            _ ≤ (2 * (1 - (|n| : ℝ) / (L_f : ℝ))) * ‖∑ i ∈ S, a i * eExp ((n : ℝ) * θ i)‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (hwt_ge n hn) (sq_nonneg _)
            _ = _ := by ring
      _ ≤ ∑ n ∈ Finset.Icc (-(L_f : ℤ) + 1) ((L_f : ℤ) - 1),
            2 * ((1 - (|n| : ℝ) / (L_f : ℝ)) * ‖∑ i ∈ S, a i * eExp ((n : ℝ) * θ i)‖ ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => by
            have := hwt_nn n hn; positivity)
  have hexp : (∑ n ∈ Finset.Icc (-(L_f : ℤ) + 1) ((L_f : ℤ) - 1),
        (1 - (|n| : ℝ) / (L_f : ℝ)) * ‖∑ i ∈ S, a i * eExp ((n : ℝ) * θ i)‖ ^ 2) =
      (∑ i ∈ S, ∑ j ∈ S, a i * starRingEnd ℂ (a j) * (fejerKernel L_f (θ i - θ j) : ℂ)).re := by
    have hC : ((∑ n ∈ Finset.Icc (-(L_f : ℤ) + 1) ((L_f : ℤ) - 1),
          (1 - (|n| : ℝ) / (L_f : ℝ)) * ‖∑ i ∈ S, a i * eExp ((n : ℝ) * θ i)‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ S, ∑ j ∈ S, a i * starRingEnd ℂ (a j) * (fejerKernel L_f (θ i - θ j) : ℂ) := by
      have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_sum]
      have h1 : ∀ n ∈ Finset.Icc (-(L_f : ℤ) + 1) ((L_f : ℤ) - 1),
          (((1 - (|n| : ℝ) / (L_f : ℝ)) * ‖∑ i ∈ S, a i * eExp ((n : ℝ) * θ i)‖ ^ 2 : ℝ) : ℂ) =
          ∑ i ∈ S, ∑ j ∈ S,
            (a i * starRingEnd ℂ (a j)) *
              (((1 : ℝ) - (|n| : ℝ) / (L_f : ℝ) : ℝ) : ℂ) * eExp ((n : ℝ) * (θ i - θ j)) := by
        intro n _
        rw [Complex.ofReal_mul, hnorm, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, ← eExp_neg]
        have he : eExp ((n : ℝ) * θ i) * eExp (-((n : ℝ) * θ j)) = eExp ((n : ℝ) * (θ i - θ j)) := by
          rw [← eExp_add]; congr 1; ring
        linear_combination (((1 : ℝ) - (|n| : ℝ) / (L_f : ℝ) : ℝ) : ℂ) * (a i * starRingEnd ℂ (a j)) * he
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fejerKernel_eq_sum hLf_pos (θ i - θ j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re] at hre
    exact hre
  have hschur : (∑ i ∈ S, ∑ j ∈ S, a i * starRingEnd ℂ (a j) * (fejerKernel L_f (θ i - θ j) : ℂ)).re ≤
      ∑ i ∈ S, ‖a i‖ ^ 2 * ∑ j ∈ S, fejerKernel L_f (θ i - θ j) := by
    rw [Complex.re_sum]
    have hstep1 : (∑ i ∈ S, (∑ j ∈ S, a i * starRingEnd ℂ (a j) * (fejerKernel L_f (θ i - θ j) : ℂ)).re) ≤
        ∑ i ∈ S, ∑ j ∈ S, ((‖a i‖ ^ 2 + ‖a j‖ ^ 2) / 2) * fejerKernel L_f (θ i - θ j) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hre_mul : (a i * starRingEnd ℂ (a j) * (fejerKernel L_f (θ i - θ j) : ℂ)).re =
          (a i * starRingEnd ℂ (a j)).re * fejerKernel L_f (θ i - θ j) := by
        simp [Complex.mul_re]
      rw [hre_mul]
      refine mul_le_mul_of_nonneg_right ?_ (fejerKernel_nonneg L_f _)
      have h1 : (a i * starRingEnd ℂ (a j)).re ≤ ‖a i * starRingEnd ℂ (a j)‖ := Complex.re_le_norm _
      rw [norm_mul, Complex.norm_conj] at h1
      nlinarith [sq_nonneg (‖a i‖ - ‖a j‖)]
    refine hstep1.trans (le_of_eq ?_)
    have hsplit : (∑ i ∈ S, ∑ j ∈ S, ((‖a i‖ ^ 2 + ‖a j‖ ^ 2) / 2) * fejerKernel L_f (θ i - θ j)) =
        (1 / 2) * (∑ i ∈ S, ∑ j ∈ S, ‖a i‖ ^ 2 * fejerKernel L_f (θ i - θ j)) +
        (1 / 2) * (∑ i ∈ S, ∑ j ∈ S, ‖a j‖ ^ 2 * fejerKernel L_f (θ i - θ j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hsymm : (∑ i ∈ S, ∑ j ∈ S, ‖a j‖ ^ 2 * fejerKernel L_f (θ i - θ j)) =
        ∑ i ∈ S, ∑ j ∈ S, ‖a i‖ ^ 2 * fejerKernel L_f (θ i - θ j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [fejerKernel_sub_comm]
    rw [hsplit, hsymm]
    have hfac : (∑ i ∈ S, ∑ j ∈ S, ‖a i‖ ^ 2 * fejerKernel L_f (θ i - θ j)) =
        ∑ i ∈ S, ‖a i‖ ^ 2 * ∑ j ∈ S, fejerKernel L_f (θ i - θ j) :=
      Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    linarith [hfac]
  linarith [hdom, hexp, hschur]

/-- 2D finite Fejér-weighted Schur L2 bound over `(n₁, n₂) ∈ Finset.Icc (-L) L × Finset.Icc (-L) L`. -/
theorem fejer_l2_schur_2d {ι : Type*} (S : Finset ι) (a : ι → ℂ) (θ φ : ι → ℝ) (L : ℕ) :
    let L_f : ℕ := 2 * L + 2
    (∑ n₁ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∑ n₂ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        ‖∑ i ∈ S, a i * eExp ((n₁ : ℝ) * θ i + (n₂ : ℝ) * φ i)‖ ^ 2) ≤
      4 * ∑ i ∈ S, ‖a i‖ ^ 2 * ∑ j ∈ S, fejerKernel L_f (θ i - θ j) * fejerKernel L_f (φ i - φ j) := by
  dsimp only
  set L_f : ℕ := 2 * L + 2
  have hLf_pos : 0 < L_f := by omega
  have hLfR : (0 : ℝ) < (L_f : ℝ) := by exact_mod_cast hLf_pos
  set I := Finset.Icc (-(L : ℤ)) (L : ℤ)
  set I_f := Finset.Icc (-(L_f : ℤ) + 1) ((L_f : ℤ) - 1)
  have hsub : I ⊆ I_f := by
    intro n hn; simp only [I, I_f, Finset.mem_Icc] at hn ⊢; omega
  have hwt_ge : ∀ n ∈ I, (1 : ℝ) ≤ 2 * (1 - (|n| : ℝ) / (L_f : ℝ)) := by
    intro n hn; simp only [I, Finset.mem_Icc] at hn
    have habs : (|n| : ℝ) ≤ (L : ℝ) := by exact_mod_cast (abs_le.mpr hn)
    have hdiv : (|n| : ℝ) / (L_f : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hLfR]
      have : (L_f : ℝ) = 2 * (L : ℝ) + 2 := by exact_mod_cast rfl
      linarith
    linarith
  have hwt_nn : ∀ n ∈ I_f, 0 ≤ (1 : ℝ) - (|n| : ℝ) / (L_f : ℝ) := by
    intro n hn; simp only [I_f, Finset.mem_Icc] at hn
    have habs : (|n| : ℝ) ≤ (L_f : ℝ) := by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩)
    linarith [(div_le_one hLfR).mpr habs]
  have hdom : (∑ n₁ ∈ I, ∑ n₂ ∈ I, ‖∑ i ∈ S, a i * eExp ((n₁ : ℝ) * θ i + (n₂ : ℝ) * φ i)‖ ^ 2) ≤
      4 * ∑ n₁ ∈ I_f, ∑ n₂ ∈ I_f,
        (1 - (|n₁| : ℝ) / (L_f : ℝ)) * (1 - (|n₂| : ℝ) / (L_f : ℝ)) *
          ‖∑ i ∈ S, a i * eExp ((n₁ : ℝ) * θ i + (n₂ : ℝ) * φ i)‖ ^ 2 := by
    rw [Finset.mul_sum]
    have h1 : (∑ n₁ ∈ I, ∑ n₂ ∈ I, ‖∑ i ∈ S, a i * eExp ((n₁ : ℝ) * θ i + (n₂ : ℝ) * φ i)‖ ^ 2) ≤
        ∑ n₁ ∈ I, 4 * ∑ n₂ ∈ I_f,
          (1 - (|n₁| : ℝ) / (L_f : ℝ)) * (1 - (|n₂| : ℝ) / (L_f : ℝ)) *
            ‖∑ i ∈ S, a i * eExp ((n₁ : ℝ) * θ i + (n₂ : ℝ) * φ i)‖ ^ 2 := by
      refine Finset.sum_le_sum fun n₁ hn₁ => ?_
      rw [Finset.mul_sum]
      calc (∑ n₂ ∈ I, ‖∑ i ∈ S, a i * eExp ((n₁ : ℝ) * θ i + (n₂ : ℝ) * φ i)‖ ^ 2)
          ≤ ∑ n₂ ∈ I, 4 * ((1 - (|n₁| : ℝ) / (L_f : ℝ)) * (1 - (|n₂| : ℝ) / (L_f : ℝ)) *
              ‖∑ i ∈ S, a i * eExp ((n₁ : ℝ) * θ i + (n₂ : ℝ) * φ i)‖ ^ 2) := by
            refine Finset.sum_le_sum fun n₂ hn₂ => ?_
            have hw1 := hwt_ge n₁ hn₁
            have hw2 := hwt_ge n₂ hn₂
            have hprod : (1 : ℝ) ≤ 4 * ((1 - (|n₁| : ℝ) / (L_f : ℝ)) * (1 - (|n₂| : ℝ) / (L_f : ℝ))) := by
              nlinarith [hwt_nn n₁ (hsub hn₁), hwt_nn n₂ (hsub hn₂)]
            calc ‖∑ i ∈ S, a i * eExp ((n₁ : ℝ) * θ i + (n₂ : ℝ) * φ i)‖ ^ 2
                = 1 * ‖∑ i ∈ S, a i * eExp ((n₁ : ℝ) * θ i + (n₂ : ℝ) * φ i)‖ ^ 2 := (one_mul _).symm
              _ ≤ (4 * ((1 - (|n₁| : ℝ) / (L_f : ℝ)) * (1 - (|n₂| : ℝ) / (L_f : ℝ)))) *
                    ‖∑ i ∈ S, a i * eExp ((n₁ : ℝ) * θ i + (n₂ : ℝ) * φ i)‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
              _ = _ := by ring
        _ ≤ ∑ n₂ ∈ I_f, 4 * ((1 - (|n₁| : ℝ) / (L_f : ℝ)) * (1 - (|n₂| : ℝ) / (L_f : ℝ)) *
              ‖∑ i ∈ S, a i * eExp ((n₁ : ℝ) * θ i + (n₂ : ℝ) * φ i)‖ ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n₂ hn₂ _ => by
              have := hwt_nn n₁ (hsub hn₁); have := hwt_nn n₂ hn₂; positivity)
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n₁ hn₁ _ =>
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun n₂ hn₂ => by
        have := hwt_nn n₁ hn₁; have := hwt_nn n₂ hn₂; positivity)))
  have hexp : (∑ n₁ ∈ I_f, ∑ n₂ ∈ I_f,
        (1 - (|n₁| : ℝ) / (L_f : ℝ)) * (1 - (|n₂| : ℝ) / (L_f : ℝ)) *
          ‖∑ i ∈ S, a i * eExp ((n₁ : ℝ) * θ i + (n₂ : ℝ) * φ i)‖ ^ 2) =
      (∑ i ∈ S, ∑ j ∈ S, a i * starRingEnd ℂ (a j) *
        ((fejerKernel L_f (θ i - θ j) * fejerKernel L_f (φ i - φ j) : ℝ) : ℂ)).re := by
    have hC : ((∑ n₁ ∈ I_f, ∑ n₂ ∈ I_f,
          (1 - (|n₁| : ℝ) / (L_f : ℝ)) * (1 - (|n₂| : ℝ) / (L_f : ℝ)) *
            ‖∑ i ∈ S, a i * eExp ((n₁ : ℝ) * θ i + (n₂ : ℝ) * φ i)‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ S, ∑ j ∈ S, a i * starRingEnd ℂ (a j) *
          ((fejerKernel L_f (θ i - θ j) * fejerKernel L_f (φ i - φ j) : ℝ) : ℂ) := by
      have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_sum]
      have h1 : ∀ n₁ ∈ I_f,
          ((∑ n₂ ∈ I_f, (1 - (|n₁| : ℝ) / (L_f : ℝ)) * (1 - (|n₂| : ℝ) / (L_f : ℝ)) *
              ‖∑ i ∈ S, a i * eExp ((n₁ : ℝ) * θ i + (n₂ : ℝ) * φ i)‖ ^ 2 : ℝ) : ℂ) =
          ∑ n₂ ∈ I_f, ∑ i ∈ S, ∑ j ∈ S,
            (a i * starRingEnd ℂ (a j)) *
              ((((1 : ℝ) - (|n₁| : ℝ) / (L_f : ℝ) : ℝ) : ℂ) * eExp ((n₁ : ℝ) * (θ i - θ j))) *
              ((((1 : ℝ) - (|n₂| : ℝ) / (L_f : ℝ) : ℝ) : ℂ) * eExp ((n₂ : ℝ) * (φ i - φ j))) := by
        intro n₁ _
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun n₂ _ => ?_
        rw [Complex.ofReal_mul, Complex.ofReal_mul, hnorm, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, ← eExp_neg]
        have he : eExp ((n₁ : ℝ) * θ i + (n₂ : ℝ) * φ i) * eExp (-((n₁ : ℝ) * θ j + (n₂ : ℝ) * φ j)) =
            eExp ((n₁ : ℝ) * (θ i - θ j)) * eExp ((n₂ : ℝ) * (φ i - φ j)) := by
          rw [← eExp_add, ← eExp_add]; congr 1; ring
        linear_combination (((1 : ℝ) - (|n₁| : ℝ) / (L_f : ℝ) : ℝ) : ℂ) *
          (((1 : ℝ) - (|n₂| : ℝ) / (L_f : ℝ) : ℝ) : ℂ) * (a i * starRingEnd ℂ (a j)) * he
      rw [Finset.sum_congr rfl h1]
      have hswap : (∑ n₁ ∈ I_f, ∑ n₂ ∈ I_f, ∑ i ∈ S, ∑ j ∈ S,
            (a i * starRingEnd ℂ (a j)) *
              ((((1 : ℝ) - (|n₁| : ℝ) / (L_f : ℝ) : ℝ) : ℂ) * eExp ((n₁ : ℝ) * (θ i - θ j))) *
              ((((1 : ℝ) - (|n₂| : ℝ) / (L_f : ℝ) : ℝ) : ℂ) * eExp ((n₂ : ℝ) * (φ i - φ j)))) =
          ∑ i ∈ S, ∑ j ∈ S, ∑ n₁ ∈ I_f, ∑ n₂ ∈ I_f,
            (a i * starRingEnd ℂ (a j)) *
              ((((1 : ℝ) - (|n₁| : ℝ) / (L_f : ℝ) : ℝ) : ℂ) * eExp ((n₁ : ℝ) * (θ i - θ j))) *
              ((((1 : ℝ) - (|n₂| : ℝ) / (L_f : ℝ) : ℝ) : ℂ) * eExp ((n₂ : ℝ) * (φ i - φ j))) := by
        let G : ℤ → ℤ → ι → ι → ℂ := fun n₁ n₂ i j =>
          (a i * starRingEnd ℂ (a j)) *
            ((((1 : ℝ) - (|n₁| : ℝ) / (L_f : ℝ) : ℝ) : ℂ) * eExp ((n₁ : ℝ) * (θ i - θ j))) *
            ((((1 : ℝ) - (|n₂| : ℝ) / (L_f : ℝ) : ℝ) : ℂ) * eExp ((n₂ : ℝ) * (φ i - φ j)))
        calc (∑ n₁ ∈ I_f, ∑ n₂ ∈ I_f, ∑ i ∈ S, ∑ j ∈ S, G n₁ n₂ i j)
            = ∑ n₁ ∈ I_f, ∑ i ∈ S, ∑ j ∈ S, ∑ n₂ ∈ I_f, G n₁ n₂ i j := by
              refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i ∈ S, ∑ n₁ ∈ I_f, ∑ j ∈ S, ∑ n₂ ∈ I_f, G n₁ n₂ i j := Finset.sum_comm
          _ = ∑ i ∈ S, ∑ j ∈ S, ∑ n₁ ∈ I_f, ∑ n₂ ∈ I_f, G n₁ n₂ i j :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.ofReal_mul, fejerKernel_eq_sum hLf_pos (θ i - θ j), fejerKernel_eq_sum hLf_pos (φ i - φ j)]
      calc (∑ n₁ ∈ I_f, ∑ n₂ ∈ I_f,
              a i * starRingEnd ℂ (a j) *
                ((((1 : ℝ) - (|n₁| : ℝ) / (L_f : ℝ) : ℝ) : ℂ) * eExp ((n₁ : ℝ) * (θ i - θ j))) *
                ((((1 : ℝ) - (|n₂| : ℝ) / (L_f : ℝ) : ℝ) : ℂ) * eExp ((n₂ : ℝ) * (φ i - φ j))))
          = ∑ n₁ ∈ I_f,
              (a i * starRingEnd ℂ (a j) *
                ((((1 : ℝ) - (|n₁| : ℝ) / (L_f : ℝ) : ℝ) : ℂ) * eExp ((n₁ : ℝ) * (θ i - θ j)))) *
              (∑ n₂ ∈ I_f, (((1 : ℝ) - (|n₂| : ℝ) / (L_f : ℝ) : ℝ) : ℂ) * eExp ((n₂ : ℝ) * (φ i - φ j))) :=
            Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        _ = (∑ n₁ ∈ I_f, a i * starRingEnd ℂ (a j) *
              ((((1 : ℝ) - (|n₁| : ℝ) / (L_f : ℝ) : ℝ) : ℂ) * eExp ((n₁ : ℝ) * (θ i - θ j)))) *
            (∑ n₂ ∈ I_f, (((1 : ℝ) - (|n₂| : ℝ) / (L_f : ℝ) : ℝ) : ℂ) * eExp ((n₂ : ℝ) * (φ i - φ j))) :=
            (Finset.sum_mul _ _ _).symm
        _ = (a i * starRingEnd ℂ (a j)) *
            ((∑ n₁ ∈ I_f, (((1 : ℝ) - (|n₁| : ℝ) / (L_f : ℝ) : ℝ) : ℂ) * eExp ((n₁ : ℝ) * (θ i - θ j))) *
            (∑ n₂ ∈ I_f, (((1 : ℝ) - (|n₂| : ℝ) / (L_f : ℝ) : ℝ) : ℂ) * eExp ((n₂ : ℝ) * (φ i - φ j)))) := by
            rw [← Finset.mul_sum, mul_assoc]
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re] at hre
    exact hre
  have hschur : (∑ i ∈ S, ∑ j ∈ S, a i * starRingEnd ℂ (a j) *
        ((fejerKernel L_f (θ i - θ j) * fejerKernel L_f (φ i - φ j) : ℝ) : ℂ)).re ≤
      ∑ i ∈ S, ‖a i‖ ^ 2 * ∑ j ∈ S, fejerKernel L_f (θ i - θ j) * fejerKernel L_f (φ i - φ j) := by
    rw [Complex.re_sum]
    have hstep1 : (∑ i ∈ S, (∑ j ∈ S, a i * starRingEnd ℂ (a j) *
          ((fejerKernel L_f (θ i - θ j) * fejerKernel L_f (φ i - φ j) : ℝ) : ℂ)).re) ≤
        ∑ i ∈ S, ∑ j ∈ S, ((‖a i‖ ^ 2 + ‖a j‖ ^ 2) / 2) *
          (fejerKernel L_f (θ i - θ j) * fejerKernel L_f (φ i - φ j)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hre_mul : (a i * starRingEnd ℂ (a j) *
            ((fejerKernel L_f (θ i - θ j) * fejerKernel L_f (φ i - φ j) : ℝ) : ℂ)).re =
          (a i * starRingEnd ℂ (a j)).re * (fejerKernel L_f (θ i - θ j) * fejerKernel L_f (φ i - φ j)) := by
        simp [Complex.mul_re]
      rw [hre_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (fejerKernel_nonneg _ _) (fejerKernel_nonneg _ _))
      have h1 : (a i * starRingEnd ℂ (a j)).re ≤ ‖a i * starRingEnd ℂ (a j)‖ := Complex.re_le_norm _
      rw [norm_mul, Complex.norm_conj] at h1
      nlinarith [sq_nonneg (‖a i‖ - ‖a j‖)]
    refine hstep1.trans (le_of_eq ?_)
    have hsplit : (∑ i ∈ S, ∑ j ∈ S, ((‖a i‖ ^ 2 + ‖a j‖ ^ 2) / 2) *
          (fejerKernel L_f (θ i - θ j) * fejerKernel L_f (φ i - φ j))) =
        (1 / 2) * (∑ i ∈ S, ∑ j ∈ S, ‖a i‖ ^ 2 * (fejerKernel L_f (θ i - θ j) * fejerKernel L_f (φ i - φ j))) +
        (1 / 2) * (∑ i ∈ S, ∑ j ∈ S, ‖a j‖ ^ 2 * (fejerKernel L_f (θ i - θ j) * fejerKernel L_f (φ i - φ j))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hsymm : (∑ i ∈ S, ∑ j ∈ S, ‖a j‖ ^ 2 * (fejerKernel L_f (θ i - θ j) * fejerKernel L_f (φ i - φ j))) =
        ∑ i ∈ S, ∑ j ∈ S, ‖a i‖ ^ 2 * (fejerKernel L_f (θ i - θ j) * fejerKernel L_f (φ i - φ j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [fejerKernel_sub_comm L_f (θ j), fejerKernel_sub_comm L_f (φ j)]
    rw [hsplit, hsymm]
    have hfac : (∑ i ∈ S, ∑ j ∈ S, ‖a i‖ ^ 2 * (fejerKernel L_f (θ i - θ j) * fejerKernel L_f (φ i - φ j))) =
        ∑ i ∈ S, ‖a i‖ ^ 2 * ∑ j ∈ S, fejerKernel L_f (θ i - θ j) * fejerKernel L_f (φ i - φ j) :=
      Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    linarith [hfac]
  linarith [hdom, hexp, hschur]

end FejerSchur

section JacobiIccLift

private lemma divisors_mul_card_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.divisors (a * b)).card ≤ (Nat.divisors a).card * (Nat.divisors b).card := by
  have hsub : Nat.divisors (a * b) ⊆ (Nat.divisors a ×ˢ Nat.divisors b).image (fun p => p.1 * p.2) := by
    intro d hd
    have hdab : d ∣ a * b := (Nat.mem_divisors.mp hd).1
    obtain ⟨d₁, d₂, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hdab
    exact Finset.mem_image.mpr ⟨(d₁, d₂),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd1, ha⟩, Nat.mem_divisors.mpr ⟨hd2, hb⟩⟩, rfl⟩
  calc (Nat.divisors (a * b)).card
      ≤ ((Nat.divisors a ×ˢ Nat.divisors b).image (fun p => p.1 * p.2)).card := Finset.card_le_card hsub
    _ ≤ (Nat.divisors a ×ˢ Nat.divisors b).card := Finset.card_image_le
    _ = (Nat.divisors a).card * (Nat.divisors b).card := Finset.card_product _ _

private lemma not_isSquare_mul_of_oddSqf_ne {g₁ g₂ : ℕ}
    (hg₁ : Squarefree g₁) (hg₂ : Squarefree g₂) (h1 : 1 ≤ g₁) (h2 : 1 ≤ g₂) (hne : g₁ ≠ g₂) :
    ¬ IsSquare (g₁ * g₂) := by
  rintro ⟨k, hk⟩
  have hsq : g₁ * g₂ = k ^ 2 := by rw [sq]; exact hk
  have hdvd_of : ∀ {x y : ℕ}, Squarefree x → 1 ≤ x → 1 ≤ y → x * y = k ^ 2 → x ∣ y := by
    intro x y hx hx1 hy1 hxy
    by_contra hnd
    set c := Nat.gcd x y
    set u := x / c
    have hu1 : u ≠ 1 := by
      intro h1u
      have hmul : c * u = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
      rw [h1u, mul_one] at hmul
      exact hnd (hmul ▸ Nat.gcd_dvd_right x y)
    obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd hu1
    have hpx : p ∣ x := dvd_trans hpu (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x y))
    have hnot_py : ¬ p ∣ y := by
      intro hpy
      have hpc : p ∣ c := Nat.dvd_gcd hpx hpy
      have hp2 : p * p ∣ x := by
        have hmul : c * u = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
        rw [← hmul]; exact mul_dvd_mul hpc hpu
      exact hp.not_isUnit (hx p hp2)
    have hpk : p ∣ k := hp.dvd_of_dvd_pow (hxy ▸ dvd_mul_of_dvd_left hpx y)
    rcases hpk with ⟨k', rfl⟩
    have hp2_prod : p * p ∣ x * y := ⟨k' * k', by linarith⟩
    have hp2_x : p * p ∣ x :=
      ((hp.coprime_iff_not_dvd.mpr hnot_py).mul_left (hp.coprime_iff_not_dvd.mpr hnot_py)).dvd_of_dvd_mul_right hp2_prod
    exact hp.not_isUnit (hx p hp2_x)
  exact hne (Nat.dvd_antisymm (hdvd_of hg₁ h1 h2 hsq) (hdvd_of hg₂ h2 h1 (by rw [mul_comm]; exact hsq)))

/-- **Self-contained Pólya–Vinogradov L2 bound** for `a ∈ Finset.Icc (-L) L` and `g ∈ oddSqf G`
when `f` is supported on `g` with `g.divisors.card ≤ T_τ`:
`∑_{a ∈ [-L, L]} ‖∑_{g ∈ oddSqf G} f g * (a / g)‖² ≤ (2 L + 1 + 4 T_τ² G² (log (G²) + 2)) * ∑ |f g|²`. -/
theorem jacobi_l2_polya_vinogradov_Icc {L G T_τ : ℕ} (hG : 1 ≤ G) (f : ℕ → ℂ)
    (hsupp : ∀ g ∈ oddSqf G, T_τ < (Nat.divisors g).card → f g = 0) :
    (∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖∑ g ∈ oddSqf G, f g * (jacobiSym a g : ℂ)‖ ^ 2) ≤
      ((2 * (L : ℝ) + 1) + 4 * (T_τ : ℝ) ^ 2 * (G : ℝ) ^ 2 * (Real.log ((G : ℝ) ^ 2) + 2)) *
        ∑ g ∈ oddSqf G, ‖f g‖ ^ 2 := by
  have hGpos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (by omega : 0 < G)
  have hlog_nn : 0 ≤ Real.log ((G : ℝ) ^ 2) := Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ G by exact_mod_cast hG])
  have hexp : (∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖∑ g ∈ oddSqf G, f g * (jacobiSym a g : ℂ)‖ ^ 2) =
      (∑ g₁ ∈ oddSqf G, ∑ g₂ ∈ oddSqf G,
        f g₁ * starRingEnd ℂ (f g₂) *
          (∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (jacobiSym a (g₁ * g₂) : ℂ))).re := by
    have hC : ((∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖∑ g ∈ oddSqf G, f g * (jacobiSym a g : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ g₁ ∈ oddSqf G, ∑ g₂ ∈ oddSqf G,
          f g₁ * starRingEnd ℂ (f g₂) *
            (∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (jacobiSym a (g₁ * g₂) : ℂ)) := by
      have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_sum]
      have h1 : ∀ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          ((‖∑ g ∈ oddSqf G, f g * (jacobiSym a g : ℂ)‖ ^ 2 : ℝ) : ℂ) =
          ∑ g₁ ∈ oddSqf G, ∑ g₂ ∈ oddSqf G,
            f g₁ * starRingEnd ℂ (f g₂) * (jacobiSym a (g₁ * g₂) : ℂ) := by
        intro a _
        rw [hnorm, map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun g₁ hg₁ => Finset.sum_congr rfl fun g₂ hg₂ => ?_
        have h1g := (mem_oddSqf_iff.mp hg₁).1
        have h2g := (mem_oddSqf_iff.mp hg₂).1
        rw [map_mul, map_intCast, jacobiSym.mul_right' a (by omega) (by omega), Int.cast_mul]
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g₂ _ => (Finset.mul_sum _ _ _).symm
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re] at hre
    exact hre
  rw [hexp]
  have hdiag : ∀ g ∈ oddSqf G,
      ‖∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (jacobiSym a (g * g) : ℂ)‖ ≤ 2 * (L : ℝ) + 1 := by
    intro g _
    calc ‖∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (jacobiSym a (g * g) : ℂ)‖
        ≤ ∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖(jacobiSym a (g * g) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 : ℝ) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rcases jacobiSym.trichotomy a (g * g) with h | h | h <;> simp [h]
      _ = ((Finset.Icc (-(L : ℤ)) (L : ℤ)).card : ℝ) := by simp
      _ = 2 * (L : ℝ) + 1 := by
          have hcard : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by rw [Int.card_Icc]; omega
          rw [hcard]; push_cast; ring
  have hoff : ∀ g₁ ∈ oddSqf G, ∀ g₂ ∈ oddSqf G, g₁ ≠ g₂ →
      (Nat.divisors g₁).card ≤ T_τ → (Nat.divisors g₂).card ≤ T_τ →
      ‖∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (jacobiSym a (g₁ * g₂) : ℂ)‖ ≤
        4 * (T_τ : ℝ) ^ 2 * (G : ℝ) * (Real.log ((G : ℝ) ^ 2) + 2) := by
    intro g₁ hg₁ g₂ hg₂ hne htau1 htau2
    rcases mem_oddSqf_iff.mp hg₁ with ⟨hg1_lo, hg1_hi, hg1_odd, hg1_sqf⟩
    rcases mem_oddSqf_iff.mp hg₂ with ⟨hg2_lo, hg2_hi, hg2_odd, hg2_sqf⟩
    set m := g₁ * g₂
    have hm_odd : Odd m := hg1_odd.mul hg2_odd
    have hm_pos : 1 ≤ m := Nat.mul_pos (by omega) (by omega)
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by omega
      have hboth : g₁ = 1 ∧ g₂ = 1 := mul_eq_one.mp hm1
      exact hne (hboth.1.trans hboth.2.symm)
    have hm_nsq : ¬ IsSquare m := not_isSquare_mul_of_oddSqf_ne hg1_sqf hg2_sqf hg1_lo hg2_lo hne
    have hm_le : (m : ℝ) ≤ (G : ℝ) ^ 2 := by
      have : g₁ * g₂ ≤ G * G := Nat.mul_le_mul hg1_hi hg2_hi
      have : (m : ℝ) ≤ (G : ℝ) * (G : ℝ) := by exact_mod_cast this
      linarith [sq (G : ℝ)]
    have htau_m : ((Nat.divisors m).card : ℝ) ≤ (T_τ : ℝ) ^ 2 := by
      have h1 : (Nat.divisors m).card ≤ (Nat.divisors g₁).card * (Nat.divisors g₂).card :=
        divisors_mul_card_le (by omega) (by omega)
      have h2 : (Nat.divisors g₁).card * (Nat.divisors g₂).card ≤ T_τ * T_τ :=
        Nat.mul_le_mul htau1 htau2
      have h3 : ((Nat.divisors m).card : ℝ) ≤ (T_τ : ℝ) * (T_τ : ℝ) := by exact_mod_cast (h1.trans h2)
      linarith [sq (T_τ : ℝ)]
    have hsplit : (∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (jacobiSym a m : ℂ)) =
        (∑ n ∈ Finset.Icc 1 L, (jacobiSym (n : ℤ) m : ℂ)) +
        (jacobiSym (-1 : ℤ) m : ℂ) * (∑ n ∈ Finset.Icc 1 L, (jacobiSym (n : ℤ) m : ℂ)) := by
      have hset : Finset.Icc (-(L : ℤ)) (L : ℤ) =
          insert 0 ((Finset.Icc 1 L).image (fun n : ℕ => (n : ℤ)) ∪
            (Finset.Icc 1 L).image (fun n : ℕ => -(n : ℤ))) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        constructor
        · intro ha
          by_cases h0 : a = 0
          · left; exact h0
          · right
            by_cases hp : 0 < a
            · left; exact ⟨a.toNat, ⟨by omega, by omega⟩, by omega⟩
            · right; exact ⟨(-a).toNat, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;> omega
      rw [hset, Finset.sum_insert]
      · have h0 : jacobiSym 0 m = 0 := jacobiSym.zero_left (by omega : 1 < m)
        rw [h0, Int.cast_zero, zero_add]
        have hdj : Disjoint ((Finset.Icc 1 L).image (fun n : ℕ => (n : ℤ)))
            ((Finset.Icc 1 L).image (fun n : ℕ => -(n : ℤ))) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨n₁, hn₁, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨n₂, hn₂, hEq⟩
          simp only [Finset.mem_Icc] at hn₁ hn₂; omega
        rw [Finset.sum_union hdj]
        have hp_sum : (∑ a ∈ (Finset.Icc 1 L).image (fun n : ℕ => (n : ℤ)), (jacobiSym a m : ℂ)) =
            ∑ n ∈ Finset.Icc 1 L, (jacobiSym (n : ℤ) m : ℂ) :=
          Finset.sum_image (fun _ _ _ _ h => Int.ofNat.inj h)
        have hn_sum : (∑ a ∈ (Finset.Icc 1 L).image (fun n : ℕ => -(n : ℤ)), (jacobiSym a m : ℂ)) =
            (jacobiSym (-1 : ℤ) m : ℂ) * ∑ n ∈ Finset.Icc 1 L, (jacobiSym (n : ℤ) m : ℂ) := by
          rw [Finset.sum_image (fun _ _ _ _ h => by omega), Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          have : -(n : ℤ) = (-1 : ℤ) * (n : ℤ) := by ring
          rw [this, jacobiSym.mul_left, Int.cast_mul]
        rw [hp_sum, hn_sum]
      · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
        rintro (⟨n, hn, h0⟩ | ⟨n, hn, h0⟩) <;> omega
    have hpv := polya_vinogradov_jacobi_Icc hm_odd hm_ge2 hm_nsq 0 L
    simp only [zero_add] at hpv
    have hnorm_pos : ‖∑ n ∈ Finset.Icc 1 L, (jacobiSym (n : ℤ) m : ℂ)‖ ≤
        ((Nat.divisors m).card : ℝ) * Real.sqrt (m : ℝ) * (Real.log (m : ℝ) + 1) := by
      have h1 : ‖∑ n ∈ Finset.Icc 1 L, (jacobiSym (n : ℤ) m : ℂ)‖ =
          ‖((∑ n ∈ Finset.Icc 1 L, (jacobiSym (n : ℤ) m : ℝ) : ℝ) : ℂ)‖ := by
        congr 1; push_cast; rfl
      rw [h1, Complex.norm_real]
      exact hpv
    have hsq_le : Real.sqrt (m : ℝ) ≤ (G : ℝ) := by
      calc Real.sqrt (m : ℝ) ≤ Real.sqrt ((G : ℝ) ^ 2) := Real.sqrt_le_sqrt hm_le
        _ = (G : ℝ) := Real.sqrt_sq hGpos.le
    have hlog_le : Real.log (m : ℝ) ≤ Real.log ((G : ℝ) ^ 2) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) hm_le
    have hlog_m_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm_pos)
    have hpos_bd : ‖∑ n ∈ Finset.Icc 1 L, (jacobiSym (n : ℤ) m : ℂ)‖ ≤
        (T_τ : ℝ) ^ 2 * (G : ℝ) * (Real.log ((G : ℝ) ^ 2) + 2) := by
      refine hnorm_pos.trans ?_
      have h1 : ((Nat.divisors m).card : ℝ) * Real.sqrt (m : ℝ) ≤ (T_τ : ℝ) ^ 2 * (G : ℝ) :=
        mul_le_mul htau_m hsq_le (Real.sqrt_nonneg _) (by positivity)
      have h2 : Real.log (m : ℝ) + 1 ≤ Real.log ((G : ℝ) ^ 2) + 2 := by linarith
      exact mul_le_mul h1 h2 (by linarith) (by positivity)
    have hm1_le : ‖(jacobiSym (-1 : ℤ) m : ℂ)‖ ≤ 1 := by
      rcases jacobiSym.trichotomy (-1 : ℤ) m with h | h | h <;> simp [h]
    rw [hsplit]
    calc ‖(∑ n ∈ Finset.Icc 1 L, (jacobiSym (n : ℤ) m : ℂ)) +
            (jacobiSym (-1 : ℤ) m : ℂ) * (∑ n ∈ Finset.Icc 1 L, (jacobiSym (n : ℤ) m : ℂ))‖
        ≤ ‖∑ n ∈ Finset.Icc 1 L, (jacobiSym (n : ℤ) m : ℂ)‖ +
          ‖(jacobiSym (-1 : ℤ) m : ℂ)‖ * ‖∑ n ∈ Finset.Icc 1 L, (jacobiSym (n : ℤ) m : ℂ)‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ 2 * ‖∑ n ∈ Finset.Icc 1 L, (jacobiSym (n : ℤ) m : ℂ)‖ := by
          nlinarith [norm_nonneg (∑ n ∈ Finset.Icc 1 L, (jacobiSym (n : ℤ) m : ℂ))]
      _ ≤ 2 * ((T_τ : ℝ) ^ 2 * (G : ℝ) * (Real.log ((G : ℝ) ^ 2) + 2)) := by linarith
      _ ≤ 4 * (T_τ : ℝ) ^ 2 * (G : ℝ) * (Real.log ((G : ℝ) ^ 2) + 2) := by
          have : 0 ≤ (T_τ : ℝ) ^ 2 * (G : ℝ) * (Real.log ((G : ℝ) ^ 2) + 2) := by positivity
          linarith
  have hcard_le : ((oddSqf G).card : ℝ) ≤ (G : ℝ) := by
    have : (oddSqf G).card ≤ G := (Finset.card_le_card (oddSqf_subset_Icc G)).trans (by simp)
    exact_mod_cast this
  have hcs_f : (∑ g ∈ oddSqf G, ‖f g‖) ^ 2 ≤ (G : ℝ) * ∑ g ∈ oddSqf G, ‖f g‖ ^ 2 := by
    calc (∑ g ∈ oddSqf G, ‖f g‖) ^ 2
        = (∑ g ∈ oddSqf G, (1 : ℝ) * ‖f g‖) ^ 2 := by simp
      _ ≤ (∑ _g ∈ oddSqf G, (1 : ℝ) ^ 2) * (∑ g ∈ oddSqf G, ‖f g‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = ((oddSqf G).card : ℝ) * ∑ g ∈ oddSqf G, ‖f g‖ ^ 2 := by simp
      _ ≤ (G : ℝ) * ∑ g ∈ oddSqf G, ‖f g‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc (∑ g₁ ∈ oddSqf G, ∑ g₂ ∈ oddSqf G,
          f g₁ * starRingEnd ℂ (f g₂) *
            (∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (jacobiSym a (g₁ * g₂) : ℂ))).re
      ≤ ∑ g₁ ∈ oddSqf G, ∑ g₂ ∈ oddSqf G,
          ‖f g₁‖ * ‖f g₂‖ * ‖∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (jacobiSym a (g₁ * g₂) : ℂ)‖ := by
        rw [Complex.re_sum]
        refine Finset.sum_le_sum fun g₁ _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_le_sum fun g₂ _ => ?_
        refine (Complex.re_le_norm _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, Complex.norm_conj]
    _ ≤ ∑ g₁ ∈ oddSqf G, ∑ g₂ ∈ oddSqf G,
          ((if g₁ = g₂ then (2 * (L : ℝ) + 1) * ‖f g₁‖ ^ 2 else 0) +
            4 * (T_τ : ℝ) ^ 2 * (G : ℝ) * (Real.log ((G : ℝ) ^ 2) + 2) * (‖f g₁‖ * ‖f g₂‖)) := by
        refine Finset.sum_le_sum fun g₁ hg₁ => Finset.sum_le_sum fun g₂ hg₂ => ?_
        by_cases heq : g₁ = g₂
        · subst heq
          rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
          have hd := hdiag g₁ hg₁
          have hnn : 0 ≤ 4 * (T_τ : ℝ) ^ 2 * (G : ℝ) * (Real.log ((G : ℝ) ^ 2) + 2) * (‖f g₁‖ * ‖f g₁‖) := by positivity
          nlinarith [sq_nonneg ‖f g₁‖]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h heq), zero_add]
          by_cases ht1 : (Nat.divisors g₁).card ≤ T_τ
          · by_cases ht2 : (Nat.divisors g₂).card ≤ T_τ
            · have ho := hoff g₁ hg₁ g₂ hg₂ heq ht1 ht2
              have hnn : 0 ≤ ‖f g₁‖ * ‖f g₂‖ := by positivity
              nlinarith
            · have hf2 : f g₂ = 0 := hsupp g₂ hg₂ (by omega)
              simp [hf2]
          · have hf1 : f g₁ = 0 := hsupp g₁ hg₁ (by omega)
            simp [hf1]
    _ = (2 * (L : ℝ) + 1) * (∑ g ∈ oddSqf G, ‖f g‖ ^ 2) +
        4 * (T_τ : ℝ) ^ 2 * (G : ℝ) * (Real.log ((G : ℝ) ^ 2) + 2) * (∑ g ∈ oddSqf G, ‖f g‖) ^ 2 := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g₁ hg₁ => ?_
          rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr (fun h => absurd hg₁ h)]
        · symm
          rw [sq (∑ g ∈ oddSqf G, ‖f g‖), Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g₁ _ => ?_
          rw [Finset.mul_sum]
    _ ≤ (2 * (L : ℝ) + 1) * (∑ g ∈ oddSqf G, ‖f g‖ ^ 2) +
        4 * (T_τ : ℝ) ^ 2 * (G : ℝ) * (Real.log ((G : ℝ) ^ 2) + 2) * ((G : ℝ) * ∑ g ∈ oddSqf G, ‖f g‖ ^ 2) := by
        have hcoeff : 0 ≤ 4 * (T_τ : ℝ) ^ 2 * (G : ℝ) * (Real.log ((G : ℝ) ^ 2) + 2) := by positivity
        nlinarith [hcs_f]
    _ = _ := by ring

/-- Flip `(m / g)` vs `(g / m)` in `QuadSieveBound` at a factor of `2` via quadratic reciprocity mod 4. -/
lemma quadSieveBound_reciprocity_flip {M N : ℕ} {B : ℝ} (_hB : 0 ≤ B)
    (hQ : QuadSieveBound M N B) (f : ℕ → ℂ) :
    (∑ m ∈ oddSqf M, ‖∑ n ∈ oddSqf N, f n * (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2) ≤
      2 * B * ∑ n ∈ oddSqf N, ‖f n‖ ^ 2 := by
  set f1 : ℕ → ℂ := fun n => if n % 4 = 1 then f n else 0
  set f3 : ℕ → ℂ := fun n => if n % 4 = 3 then f n else 0
  have hsplit : ∀ m ∈ oddSqf M,
      (∑ n ∈ oddSqf N, f n * (jacobiSym (m : ℤ) n : ℂ)) =
      (∑ n ∈ oddSqf N, f1 n * (jacobiSym (n : ℤ) m : ℂ)) +
      (if m % 4 = 1 then (1 : ℂ) else -1) * (∑ n ∈ oddSqf N, f3 n * (jacobiSym (n : ℤ) m : ℂ)) := by
    intro m hm
    have hm_odd := (mem_oddSqf_iff.mp hm).2.2.1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_odd := (mem_oddSqf_iff.mp hn).2.2.1
    have hrec := jacobiSym_reciprocity_mod4 hm_odd hn_odd
    rcases hm_odd with ⟨km, rfl⟩
    rcases hn_odd with ⟨kn, rfl⟩
    have hm4 : (2 * km + 1) % 4 = 1 ∨ (2 * km + 1) % 4 = 3 := by omega
    have hn4 : (2 * kn + 1) % 4 = 1 ∨ (2 * kn + 1) % 4 = 3 := by omega
    rcases hn4 with hn1 | hn3
    · have hneq : (2 * kn + 1) % 4 ≠ 3 := by omega
      dsimp only [f1, f3]
      rw [ite_eq_left_iff.mpr (fun h => absurd hn1 h), ite_eq_right_iff.mpr (fun h => absurd h hneq),
        zero_mul, mul_zero, add_zero]
      have h1 : jacobiSym ((2 * kn + 1 : ℕ) : ℤ) (2 * km + 1) = jacobiSym ((2 * km + 1 : ℕ) : ℤ) (2 * kn + 1) := by
        simpa [hn1] using hrec
      rw [h1]
    · have hneq : (2 * kn + 1) % 4 ≠ 1 := by omega
      dsimp only [f1, f3]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hneq), ite_eq_left_iff.mpr (fun h => absurd hn3 h),
        zero_mul, zero_add]
      rcases hm4 with hm1 | hm3
      · rw [ite_eq_left_iff.mpr (fun h => absurd hm1 h), one_mul]
        have h1 : jacobiSym ((2 * kn + 1 : ℕ) : ℤ) (2 * km + 1) = jacobiSym ((2 * km + 1 : ℕ) : ℤ) (2 * kn + 1) := by
          simpa [hm1] using hrec
        rw [h1]
      · have hmneq : (2 * km + 1) % 4 ≠ 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hmneq)]
        have h1 : jacobiSym ((2 * kn + 1 : ℕ) : ℤ) (2 * km + 1) = -jacobiSym ((2 * km + 1 : ℕ) : ℤ) (2 * kn + 1) := by
          simpa [hm3, hn3] using hrec
        rw [h1, Int.cast_neg]; ring
  have hnorm_le : ∀ m ∈ oddSqf M,
      ‖∑ n ∈ oddSqf N, f n * (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2 ≤
      2 * ‖∑ n ∈ oddSqf N, f1 n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 +
      2 * ‖∑ n ∈ oddSqf N, f3 n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 := by
    intro m hm
    rw [hsplit m hm]
    set u := ∑ n ∈ oddSqf N, f1 n * (jacobiSym (n : ℤ) m : ℂ)
    set v := ∑ n ∈ oddSqf N, f3 n * (jacobiSym (n : ℤ) m : ℂ)
    have hsign : ‖if m % 4 = 1 then (1 : ℂ) else -1‖ = 1 := by split_ifs <;> simp
    have h1 : ‖u + (if m % 4 = 1 then (1 : ℂ) else -1) * v‖ ≤ ‖u‖ + ‖v‖ := by
      calc _ ≤ ‖u‖ + ‖(if m % 4 = 1 then (1 : ℂ) else -1) * v‖ := norm_add_le _ _
        _ = ‖u‖ + ‖v‖ := by rw [norm_mul, hsign, one_mul]
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg u, norm_nonneg v, norm_nonneg (u + (if m % 4 = 1 then (1 : ℂ) else -1) * v)]
  have hsum_f : (∑ n ∈ oddSqf N, ‖f1 n‖ ^ 2) + (∑ n ∈ oddSqf N, ‖f3 n‖ ^ 2) = ∑ n ∈ oddSqf N, ‖f n‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rcases (mem_oddSqf_iff.mp hn).2.2.1 with ⟨kn, rfl⟩
    dsimp only [f1, f3]
    by_cases h1 : (2 * kn + 1) % 4 = 1
    · have h3 : (2 * kn + 1) % 4 ≠ 3 := by omega
      simp [h1]
    · have h3 : (2 * kn + 1) % 4 = 3 := by omega
      simp [h3]
  have hQ1 := hQ f1
  have hQ3 := hQ f3
  calc (∑ m ∈ oddSqf M, ‖∑ n ∈ oddSqf N, f n * (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2)
      ≤ ∑ m ∈ oddSqf M, (2 * ‖∑ n ∈ oddSqf N, f1 n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 +
          2 * ‖∑ n ∈ oddSqf N, f3 n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2) := Finset.sum_le_sum hnorm_le
    _ = 2 * (∑ m ∈ oddSqf M, ‖∑ n ∈ oddSqf N, f1 n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2) +
        2 * (∑ m ∈ oddSqf M, ‖∑ n ∈ oddSqf N, f3 n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (B * ∑ n ∈ oddSqf N, ‖f1 n‖ ^ 2) + 2 * (B * ∑ n ∈ oddSqf N, ‖f3 n‖ ^ 2) := by linarith
    _ = 2 * B * ((∑ n ∈ oddSqf N, ‖f1 n‖ ^ 2) + (∑ n ∈ oddSqf N, ‖f3 n‖ ^ 2)) := by ring
    _ = 2 * B * ∑ n ∈ oddSqf N, ‖f n‖ ^ 2 := by rw [hsum_f]

private lemma exists_two_pow_sq_oddSqf {n : ℕ} (hn : 1 ≤ n) :
    ∃ e s m : ℕ, 1 ≤ s ∧ Odd s ∧ 1 ≤ m ∧ Odd m ∧ Squarefree m ∧ n = 2 ^ e * s ^ 2 * m := by
  set e := n.factorization 2
  set u := n / 2 ^ e
  have hdvd2 : 2 ^ e ∣ n := Nat.ordProj_dvd n 2
  have hu_eq : n = 2 ^ e * u := (Nat.mul_div_cancel' hdvd2).symm
  have hu_pos : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd2) (pow_pos (by norm_num) e)
  have hu_odd : Odd u := by
    have hnd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    rw [Nat.odd_iff]; omega
  obtain ⟨m, s, hm_pos, hs_pos, hms, hm_sqf⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < u)
  have hu_eq2 : u = s ^ 2 * m := hms.symm
  have hs_odd : Odd s := by
    have h1 : Odd (s * s) := by rw [← sq]; exact hu_odd.of_dvd_nat ⟨m, hu_eq2⟩
    exact h1.of_dvd_nat (dvd_mul_right s s)
  have hm_odd : Odd m := hu_odd.of_dvd_nat ⟨s ^ 2, by rw [mul_comm]; exact hu_eq2⟩
  exact ⟨e, s, m, hs_pos, hs_odd, hm_pos, hm_odd, hm_sqf, by rw [hu_eq, hu_eq2, mul_assoc]⟩

/-- **Lifting `QuadSieveBound` from `oddSqf` to all integers `a ∈ Finset.Icc (-L) L`**:
if `∀ M ≤ L, QuadSieveBound M G (B M)` with `0 ≤ B M`, then
`∑_{a ∈ [-L, L]} ‖∑_{g ∈ oddSqf G} f g * (a / g)‖²`
`≤ (1 + 4 * ∑_{e ≤ log₂ L} ∑_{s ∈ oddPos (√L)} B (L / (2^e * s²))) * ∑_{g ∈ oddSqf G} ‖f g‖²`. -/
theorem jacobi_l2_quadSieve_Icc {L G : ℕ} (hG : 1 ≤ G) {B : ℕ → ℝ}
    (hB_nn : ∀ M ≤ L, 0 ≤ B M) (hQLS : ∀ M ≤ L, QuadSieveBound M G (B M)) (f : ℕ → ℂ) :
    (∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖∑ g ∈ oddSqf G, f g * (jacobiSym a g : ℂ)‖ ^ 2) ≤
      (1 + 4 * ∑ e ∈ Finset.range (Nat.log 2 L + 1), ∑ s ∈ oddPos (Nat.sqrt L),
          B (L / (2 ^ e * s ^ 2))) * ∑ g ∈ oddSqf G, ‖f g‖ ^ 2 := by
  have hnorm_sum_nn : 0 ≤ ∑ g ∈ oddSqf G, ‖f g‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsplit : (∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖∑ g ∈ oddSqf G, f g * (jacobiSym a g : ℂ)‖ ^ 2) =
      ‖∑ g ∈ oddSqf G, f g * (jacobiSym 0 g : ℂ)‖ ^ 2 +
      (∑ n ∈ Finset.Icc 1 L, ‖∑ g ∈ oddSqf G, f g * (jacobiSym (n : ℤ) g : ℂ)‖ ^ 2) +
      (∑ n ∈ Finset.Icc 1 L, ‖∑ g ∈ oddSqf G, (f g * (jacobiSym (-1 : ℤ) g : ℂ)) * (jacobiSym (n : ℤ) g : ℂ)‖ ^ 2) := by
    have hset : Finset.Icc (-(L : ℤ)) (L : ℤ) =
        insert 0 ((Finset.Icc 1 L).image (fun n : ℕ => (n : ℤ)) ∪
          (Finset.Icc 1 L).image (fun n : ℕ => -(n : ℤ))) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ha
        by_cases h0 : a = 0
        · left; exact h0
        · right
          by_cases hp : 0 < a
          · left; exact ⟨a.toNat, ⟨by omega, by omega⟩, by omega⟩
          · right; exact ⟨(-a).toNat, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;> omega
    rw [hset, Finset.sum_insert]
    · have hdj : Disjoint ((Finset.Icc 1 L).image (fun n : ℕ => (n : ℤ)))
          ((Finset.Icc 1 L).image (fun n : ℕ => -(n : ℤ))) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨n₁, hn₁, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨n₂, hn₂, hEq⟩
        simp only [Finset.mem_Icc] at hn₁ hn₂; omega
      rw [Finset.sum_union hdj, add_assoc]
      congr 1
      rw [Finset.sum_image (fun _ _ _ _ h => Int.natCast_inj.mp h),
        Finset.sum_image (fun _ _ _ _ h => by omega)]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 1; congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      have : -(n : ℤ) = (-1 : ℤ) * (n : ℤ) := by ring
      rw [this, jacobiSym.mul_left, Int.cast_mul]; ring
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      rintro (⟨n, hn, h0⟩ | ⟨n, hn, h0⟩) <;> omega
  have h0_le : ‖∑ g ∈ oddSqf G, f g * (jacobiSym 0 g : ℂ)‖ ^ 2 ≤ ∑ g ∈ oddSqf G, ‖f g‖ ^ 2 := by
    have h1mem : 1 ∈ oddSqf G := mem_oddSqf_iff.mpr ⟨le_rfl, hG, odd_one, squarefree_one⟩
    have hsum0 : (∑ g ∈ oddSqf G, f g * (jacobiSym 0 g : ℂ)) = f 1 := by
      rw [← Finset.add_sum_erase _ _ h1mem]
      have hrest : (∑ g ∈ (oddSqf G).erase 1, f g * (jacobiSym 0 g : ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun g hg => ?_
        have hne1 : g ≠ 1 := (Finset.mem_erase.mp hg).1
        have hg1 := (mem_oddSqf_iff.mp (Finset.mem_erase.mp hg).2).1
        rw [jacobiSym.zero_left (by omega : 1 < g), Int.cast_zero, mul_zero]
      rw [hrest, add_zero, jacobiSym.one_right, Int.cast_one, mul_one]
    rw [hsum0]
    exact Finset.single_le_sum (f := fun g => ‖f g‖ ^ 2) (fun _ _ => sq_nonneg _) h1mem
  have hpos_bound : ∀ f' : ℕ → ℂ,
      (∑ n ∈ Finset.Icc 1 L, ‖∑ g ∈ oddSqf G, f' g * (jacobiSym (n : ℤ) g : ℂ)‖ ^ 2) ≤
      (2 * ∑ e ∈ Finset.range (Nat.log 2 L + 1), ∑ s ∈ oddPos (Nat.sqrt L),
          B (L / (2 ^ e * s ^ 2))) * ∑ g ∈ oddSqf G, ‖f' g‖ ^ 2 := by
    intro f'
    have hcover : (∑ n ∈ Finset.Icc 1 L, ‖∑ g ∈ oddSqf G, f' g * (jacobiSym (n : ℤ) g : ℂ)‖ ^ 2) ≤
        ∑ e ∈ Finset.range (Nat.log 2 L + 1), ∑ s ∈ oddPos (Nat.sqrt L),
          ∑ m ∈ oddSqf (L / (2 ^ e * s ^ 2)),
            ‖∑ g ∈ oddSqf G, f' g * (jacobiSym (((2 ^ e * s ^ 2 * m : ℕ) : ℤ)) g : ℂ)‖ ^ 2 := by
      set T := ((Finset.range (Nat.log 2 L + 1) ×ˢ oddPos (Nat.sqrt L)).sigma
        (fun es => oddSqf (L / (2 ^ es.1 * es.2 ^ 2))))
      have hT_eq : (∑ e ∈ Finset.range (Nat.log 2 L + 1), ∑ s ∈ oddPos (Nat.sqrt L),
            ∑ m ∈ oddSqf (L / (2 ^ e * s ^ 2)),
              ‖∑ g ∈ oddSqf G, f' g * (jacobiSym (((2 ^ e * s ^ 2 * m : ℕ) : ℤ)) g : ℂ)‖ ^ 2) =
          ∑ x ∈ T, ‖∑ g ∈ oddSqf G, f' g * (jacobiSym (((2 ^ x.1.1 * x.1.2 ^ 2 * x.2 : ℕ) : ℤ)) g : ℂ)‖ ^ 2 := by
        dsimp only [T]
        rw [Finset.sum_sigma, Finset.sum_product]
      rw [hT_eq]
      set φ : Sigma (fun _ : ℕ × ℕ => ℕ) → ℕ := fun x => 2 ^ x.1.1 * x.1.2 ^ 2 * x.2
      have hsurj : ∀ n ∈ Finset.Icc 1 L, ∃ x ∈ T, φ x = n := by
        intro n hn
        rcases Finset.mem_Icc.mp hn with ⟨hn1, hnL⟩
        obtain ⟨e, s, m, hs1, hs_odd, hm1, hm_odd, hm_sqf, hneq⟩ := exists_two_pow_sq_oddSqf hn1
        have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
        have h2e1 : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by norm_num)
        have he_le : 2 ^ e ≤ L := by
          have h1 : 2 ^ e * 1 ≤ 2 ^ e * s ^ 2 := Nat.mul_le_mul_left _ hs2
          have h2 : 2 ^ e * s ^ 2 * 1 ≤ 2 ^ e * s ^ 2 * m := Nat.mul_le_mul_left _ hm1
          omega
        have he_mem : e ∈ Finset.range (Nat.log 2 L + 1) := by
          rw [Finset.mem_range]
          have : e ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by norm_num) he_le
          omega
        have hs_le : s ^ 2 ≤ L := by
          have h1 : 1 * s ^ 2 ≤ 2 ^ e * s ^ 2 := Nat.mul_le_mul_right _ h2e1
          have h2 : 2 ^ e * s ^ 2 * 1 ≤ 2 ^ e * s ^ 2 * m := Nat.mul_le_mul_left _ hm1
          omega
        have hs_mem : s ∈ oddPos (Nat.sqrt L) :=
          mem_oddPos_iff.mpr ⟨hs1, Nat.le_sqrt.mpr (by rw [← sq]; exact hs_le), hs_odd⟩
        have hm_le : m ≤ L / (2 ^ e * s ^ 2) := by
          refine (Nat.le_div_iff_mul_le (Nat.mul_pos (pow_pos (by norm_num) e) (pow_pos (by omega) 2))).mpr ?_
          rw [mul_comm]; omega
        have hm_mem : m ∈ oddSqf (L / (2 ^ e * s ^ 2)) :=
          mem_oddSqf_iff.mpr ⟨hm1, hm_le, hm_odd, hm_sqf⟩
        exact ⟨⟨(e, s), m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨he_mem, hs_mem⟩, hm_mem⟩, hneq.symm⟩
      choose pre hpre_mem hpre_eq using hsurj
      set S_img := (Finset.Icc 1 L).attach.image (fun n => pre n.1 n.2)
      have hS_sub : S_img ⊆ T := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩; exact hpre_mem n.1 n.2
      have hsum_img : (∑ n ∈ Finset.Icc 1 L, ‖∑ g ∈ oddSqf G, f' g * (jacobiSym (n : ℤ) g : ℂ)‖ ^ 2) =
          ∑ x ∈ S_img, ‖∑ g ∈ oddSqf G, f' g * (jacobiSym ((φ x : ℕ) : ℤ) g : ℂ)‖ ^ 2 := by
        rw [← Finset.sum_attach (Finset.Icc 1 L)]
        symm
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun n _ => by rw [hpre_eq n.1 n.2]
        · intro a _ b _ heq
          have := congrArg φ heq
          rw [hpre_eq a.1 a.2, hpre_eq b.1 b.2] at this
          exact Subtype.ext this
      rw [hsum_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => sq_nonneg _)
    refine hcover.trans ?_
    rw [Finset.mul_sum (Finset.range (Nat.log 2 L + 1)), Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [Finset.mul_sum (oddPos (Nat.sqrt L)), Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    set M_es := L / (2 ^ e * s ^ 2)
    have hM_le : M_es ≤ L := Nat.div_le_self L _
    set f_es : ℕ → ℂ := fun g => f' g * (jacobiSym (((2 ^ e * s ^ 2 : ℕ) : ℤ)) g : ℂ)
    have heq_es : (∑ m ∈ oddSqf M_es, ‖∑ g ∈ oddSqf G, f' g * (jacobiSym (((2 ^ e * s ^ 2 * m : ℕ) : ℤ)) g : ℂ)‖ ^ 2) =
        ∑ m ∈ oddSqf M_es, ‖∑ g ∈ oddSqf G, f_es g * (jacobiSym (m : ℤ) g : ℂ)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1; congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      dsimp only [f_es]
      rw [Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]; ring
    rw [heq_es]
    have hflip := quadSieveBound_reciprocity_flip (hB_nn M_es hM_le) (hQLS M_es hM_le) f_es
    have hnorm_fes : (∑ g ∈ oddSqf G, ‖f_es g‖ ^ 2) ≤ ∑ g ∈ oddSqf G, ‖f' g‖ ^ 2 := by
      refine Finset.sum_le_sum fun g _ => ?_
      dsimp only [f_es]; rw [norm_mul, mul_pow]
      have hj : ‖(jacobiSym (((2 ^ e * s ^ 2 : ℕ) : ℤ)) g : ℂ)‖ ^ 2 ≤ 1 := by
        rcases jacobiSym.trichotomy (((2 ^ e * s ^ 2 : ℕ) : ℤ)) g with h | h | h <;> (rw [h]; simp)
      nlinarith [sq_nonneg ‖f' g‖]
    calc _ ≤ 2 * B M_es * ∑ g ∈ oddSqf G, ‖f_es g‖ ^ 2 := hflip
      _ ≤ 2 * B M_es * ∑ g ∈ oddSqf G, ‖f' g‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hnorm_fes (mul_nonneg (by norm_num) (hB_nn M_es hM_le))
  have h1 := hpos_bound f
  have h2 := hpos_bound (fun g => f g * (jacobiSym (-1 : ℤ) g : ℂ))
  have hnorm_neg : (∑ g ∈ oddSqf G, ‖f g * (jacobiSym (-1 : ℤ) g : ℂ)‖ ^ 2) ≤ ∑ g ∈ oddSqf G, ‖f g‖ ^ 2 := by
    refine Finset.sum_le_sum fun g _ => ?_
    rw [norm_mul, mul_pow]
    have hj : ‖(jacobiSym (-1 : ℤ) g : ℂ)‖ ^ 2 ≤ 1 := by
      rcases jacobiSym.trichotomy (-1 : ℤ) g with h | h | h <;> simp [h]
    nlinarith [sq_nonneg ‖f g‖]
  have hsum_B_nn : 0 ≤ ∑ e ∈ Finset.range (Nat.log 2 L + 1), ∑ s ∈ oddPos (Nat.sqrt L),
      B (L / (2 ^ e * s ^ 2)) :=
    Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun s _ => hB_nn _ (Nat.div_le_self L _)
  have h2' : (∑ n ∈ Finset.Icc 1 L, ‖∑ g ∈ oddSqf G, (f g * (jacobiSym (-1 : ℤ) g : ℂ)) * (jacobiSym (n : ℤ) g : ℂ)‖ ^ 2) ≤
      (2 * ∑ e ∈ Finset.range (Nat.log 2 L + 1), ∑ s ∈ oddPos (Nat.sqrt L),
          B (L / (2 ^ e * s ^ 2))) * ∑ g ∈ oddSqf G, ‖f g‖ ^ 2 :=
    h2.trans (mul_le_mul_of_nonneg_left hnorm_neg (by positivity))
  rw [hsplit]
  linarith [h0_le, h1, h2']

/-- Explicit evaluation of `jacobi_l2_quadSieve_Icc` when `B M = C * (M + G) * K`:
`1 + 4 * ∑_{e, s} B(L / (2^e s²)) ≤ 1 + 4 * C * K * (4 * L + (Nat.log 2 L + 1) * √L * G)`. -/
theorem jacobi_l2_quadSieve_linear_Icc {L G : ℕ} (hG : 1 ≤ G) {C K : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hQLS : ∀ M ≤ L, QuadSieveBound M G (C * ((M : ℝ) + (G : ℝ)) * K)) (f : ℕ → ℂ) :
    (∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖∑ g ∈ oddSqf G, f g * (jacobiSym a g : ℂ)‖ ^ 2) ≤
      (1 + 4 * C * K * (4 * (L : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (G : ℝ))) *
        ∑ g ∈ oddSqf G, ‖f g‖ ^ 2 := by
  have hmain := jacobi_l2_quadSieve_Icc hG (B := fun M => C * ((M : ℝ) + (G : ℝ)) * K)
    (fun M _ => by positivity) hQLS f
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  set E := Nat.log 2 L + 1
  set S := oddPos (Nat.sqrt L)
  have hsum_le : (∑ e ∈ Finset.range E, ∑ s ∈ S,
        C * (((L / (2 ^ e * s ^ 2) : ℕ) : ℝ) + (G : ℝ)) * K) ≤
      C * K * (4 * (L : ℝ) + (E : ℝ) * Real.sqrt (L : ℝ) * (G : ℝ)) := by
    have hfac : (∑ e ∈ Finset.range E, ∑ s ∈ S,
          C * (((L / (2 ^ e * s ^ 2) : ℕ) : ℝ) + (G : ℝ)) * K) =
        C * K * ((∑ e ∈ Finset.range E, ∑ s ∈ S, ((L / (2 ^ e * s ^ 2) : ℕ) : ℝ)) +
          (∑ _e ∈ Finset.range E, ∑ _s ∈ S, (G : ℝ))) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hfac]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · have h1 : ∀ e ∈ Finset.range E, ∀ s ∈ S,
          ((L / (2 ^ e * s ^ 2) : ℕ) : ℝ) ≤ (L : ℝ) * ((1 / 2 : ℝ) ^ e) * (1 / ((s : ℝ) ^ 2)) := by
        intro e _ s hs
        have hs1 : 1 ≤ s := (mem_oddPos_iff.mp hs).1
        have hden : (0 : ℝ) < ((2 ^ e * s ^ 2 : ℕ) : ℝ) := by positivity
        have hle : ((L / (2 ^ e * s ^ 2) : ℕ) : ℝ) ≤ (L : ℝ) / ((2 ^ e * s ^ 2 : ℕ) : ℝ) := by
          rw [le_div_iff₀ hden]; exact_mod_cast Nat.div_mul_le_self L (2 ^ e * s ^ 2)
        refine hle.trans (le_of_eq ?_)
        push_cast; rw [one_div_pow]; ring
      have hsum2 : (∑ s ∈ S, (1 : ℝ) / ((s : ℝ) ^ 2)) ≤ 2 := by
        have hsub : S ⊆ Finset.Icc 1 (Nat.sqrt L) := fun s hs => by
          have := mem_oddPos_iff.mp hs; exact Finset.mem_Icc.mpr ⟨this.1, this.2.1⟩
        calc _ ≤ ∑ s ∈ Finset.Icc 1 (Nat.sqrt L), (1 : ℝ) / ((s : ℝ) ^ 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ ≤ 2 := by simpa using sum_inv_sq_le_two (Nat.sqrt L)
      have hgeom : (∑ e ∈ Finset.range E, (1 / 2 : ℝ) ^ e) ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ E := by positivity
        have hnum : ((1 / 2 : ℝ) ^ E - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ E) := by ring
        rw [hnum]; linarith
      have hprod_eq : (∑ e ∈ Finset.range E, ∑ s ∈ S, (L : ℝ) * ((1 / 2 : ℝ) ^ e) * (1 / ((s : ℝ) ^ 2))) =
          (L : ℝ) * (∑ e ∈ Finset.range E, (1 / 2 : ℝ) ^ e) * (∑ s ∈ S, (1 : ℝ) / ((s : ℝ) ^ 2)) := by
        rw [Finset.mul_sum (Finset.range E), Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
      calc (∑ e ∈ Finset.range E, ∑ s ∈ S, ((L / (2 ^ e * s ^ 2) : ℕ) : ℝ))
          ≤ ∑ e ∈ Finset.range E, ∑ s ∈ S, (L : ℝ) * ((1 / 2 : ℝ) ^ e) * (1 / ((s : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun e he => Finset.sum_le_sum fun s hs => h1 e he s hs
        _ = (L : ℝ) * (∑ e ∈ Finset.range E, (1 / 2 : ℝ) ^ e) * (∑ s ∈ S, (1 : ℝ) / ((s : ℝ) ^ 2)) := hprod_eq
        _ ≤ (L : ℝ) * 2 * 2 := by
            have h1' : (L : ℝ) * (∑ e ∈ Finset.range E, (1 / 2 : ℝ) ^ e) ≤ (L : ℝ) * 2 :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
            exact mul_le_mul h1' hsum2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 4 * (L : ℝ) := by ring
    · have hcard_s : (S.card : ℝ) ≤ Real.sqrt (L : ℝ) := by
        have hsub : S ⊆ Finset.Icc 1 (Nat.sqrt L) := fun s hs => by
          have := mem_oddPos_iff.mp hs; exact Finset.mem_Icc.mpr ⟨this.1, this.2.1⟩
        have hc : S.card ≤ Nat.sqrt L := (Finset.card_le_card hsub).trans (by simp)
        have hsq : ((Nat.sqrt L : ℕ) : ℝ) ≤ Real.sqrt (L : ℝ) := by
          rw [Real.le_sqrt (by positivity) (by positivity), sq]
          exact_mod_cast Nat.sqrt_le L
        exact le_trans (by exact_mod_cast hc) hsq
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
      have : (E : ℝ) * ((S.card : ℝ) * (G : ℝ)) ≤ (E : ℝ) * (Real.sqrt (L : ℝ) * (G : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_s (by positivity)) (by positivity)
      linarith
  linarith

end JacobiIccLift

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

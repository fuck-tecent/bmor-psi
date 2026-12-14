import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart023
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart025
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart026

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Reduction.Numerator -/
section HarperUnit117
open MeasureTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℂ} {μ : Measure Ω}

lemma exp_le_inv_one_sub {u : ℝ} (h1 : u < 1) : Real.exp u ≤ (1 - u)⁻¹ := by
  have hpos : (0 : ℝ) < 1 - u := by linarith
  have hkey : (1 - u) * Real.exp u ≤ 1 := by
    have h : (1 : ℝ) - u ≤ (Real.exp u)⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-u)]
    calc (1 - u) * Real.exp u ≤ (Real.exp u)⁻¹ * Real.exp u :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos u).le
      _ = 1 := inv_mul_cancel₀ (Real.exp_pos u).ne'
  rw [inv_eq_one_div, le_div_iff₀ hpos, mul_comm]
  exact hkey

theorem exp_sum_le_integral_norm_randomEulerProduct_sq (hX : IsSteinhausPrimeValues X μ) (y : ℕ)
    {s : ℂ} (hs : 0 < s.re) :
    Real.exp (∑ p ∈ Nat.primesBelow y, (p : ℝ) ^ (-2 * s.re))
      ≤ ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) y s ω‖ ^ 2 ∂μ := by
  have hf : IsSteinhausRMF (fun ω => compMultExtension fun p => X p ω) μ := hX.isSteinhausRMF
  rw [hf.integral_norm_randomEulerProduct_sq' y hs, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) fun p hp => ?_
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primesBelow hp).two_le
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  exact exp_le_inv_one_sub (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))

private lemma exp_neg_four_le : Real.exp (-(4 : ℝ)) ≤ 1 / 50 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hrw : Real.exp (4 : ℝ) = Real.exp 1 ^ (4 : ℕ) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hsq : Real.exp 1 ^ (4 : ℕ) = (Real.exp 1 ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
  have h2 : (7.29 : ℝ) ≤ Real.exp 1 ^ (2 : ℕ) := by nlinarith
  have hge : (50 : ℝ) ≤ Real.exp 4 := by
    rw [hrw, hsq]; nlinarith
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 50) hge
  rw [Real.exp_neg, inv_eq_one_div]
  exact h

theorem le_sum_rpow_primesIco_of_drop {θ σ : ℝ} {n d : ℕ} (hθ : (3 : ℝ) ≤ θ) (hd : d ≤ n)
    (hσ0 : 0 ≤ σ) (hσ : |σ| * Real.log (blockScale θ (n + 1)) ≤ Real.exp d) :
    ((n : ℝ) - (d : ℝ)) - 63
      ≤ ∑ p ∈ primesIco (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (n - d)⌋₊ + 1),
          (p : ℝ) ^ (-1 - 2 * σ) := by
  have hdrop := sigma_le_one_of_drop (θ := θ) (σ := σ) (K := Real.exp d) (n := n) (r := d)
    le_rfl hd hσ
  have hmain := abs_sum_primesIco_rpow_sub_le_of_le (θ := θ) (σ := σ) (K := 1)
    (n := n - d) (j := n - d) hθ (by omega) zero_le_one hσ0 hdrop
  rw [Nat.cast_sub hd] at hmain
  have hb := abs_le.1 hmain
  have hexp : Real.exp (-(1 + θ)) ≤ Real.exp (-(4 : ℝ)) := Real.exp_le_exp.2 (by linarith)
  have he2 : Real.exp 2 ≤ 7.4 := by
    have hrw : Real.exp 2 = Real.exp 1 ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; ring_nf
    rw [hrw]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 : ℝ)]
  have herr : 45 * √(1 : ℝ) + 120 * Real.exp 2 * Real.exp (-(1 + θ)) ≤ 63 := by
    rw [Real.sqrt_one]
    nlinarith [exp_neg_four_le, Real.exp_pos (-(1 + θ)), Real.exp_pos (2 : ℝ)]
  linarith [hb.1]

theorem le_integral_normSq_of_drop (hX : IsSteinhausPrimeValues X μ) {θ σ : ℝ} {n d y : ℕ}
    (hθ : (3 : ℝ) ≤ θ) (hd : d ≤ n) (hσ0 : 0 ≤ σ)
    (hσ : |σ| * Real.log (blockScale θ (n + 1)) ≤ Real.exp d)
    (hy : ⌊blockScale θ (n - d)⌋₊ + 1 ≤ y) :
    Real.exp (((n : ℝ) - (d : ℝ)) - 63)
      ≤ ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) y
          (shiftLine σ 0) ω‖ ^ 2 ∂μ := by
  have hre : (shiftLine σ 0).re = 1 / 2 + σ := re_shiftLine σ 0
  have hspos : (0 : ℝ) < (shiftLine σ 0).re := by rw [hre]; linarith
  refine le_trans (Real.exp_le_exp.2 ?_)
    (exp_sum_le_integral_norm_randomEulerProduct_sq hX y hspos)
  
  have hsub : primesIco (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (n - d)⌋₊ + 1)
      ⊆ Nat.primesBelow y := by
    intro p hp
    rw [mem_primesIco] at hp
    exact Nat.mem_primesBelow.2 ⟨by omega, hp.1⟩
  have hterm : ∀ p ∈ Nat.primesBelow y, (0 : ℝ) ≤ (p : ℝ) ^ (-2 * (shiftLine σ 0).re) :=
    fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hterm p hp
  have hcongr : ∀ p ∈ primesIco (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (n - d)⌋₊ + 1),
      (p : ℝ) ^ (-2 * (shiftLine σ 0).re) = (p : ℝ) ^ (-1 - 2 * σ) := by
    intro p _
    rw [hre, rpow_neg_two_half_add]
  rw [Finset.sum_congr rfl hcongr] at hle
  exact le_trans (le_sum_rpow_primesIco_of_drop hθ hd hσ0 hσ) hle

theorem le_integral_restricted_normSq_numerator_of_top.{u} {D₀ : ℕ} {a₀ α : ℝ}
    (hD : 4 ≤ D₀) (hα : 0 < α) (H :
      ∀ D : ℕ, D₀ ≤ D → ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (x σ η a : ℝ) (T : Set ℝ) (hf : ℕ → ℝ),
          x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ → |σ| * Real.log x ≤ η → a₀ ≤ a →
          MeasurableSet T → volume T ≠ ⊤ →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
            (volume T).toReal * (α * min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ))))
                * ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                    (⌊x⌋₊ + 1) (shiftLine σ 0) ω‖ ^ 2 ∂ν
              ≤ ∫ ω, (∫ t in T, Set.indicator (barrierEvent
                    (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                      localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y ((p : Nat.Primes) : ℕ) ω))
                    (harperBlockCount D x - d)
                    (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))
                  (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                    (⌊x⌋₊ + 1) (shiftLine σ t) ω‖ ^ 2) ω) ∂ν) :
    ∀ D : ℕ, D₀ ≤ D → ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
    ∀ (Ω' : Type u) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
      IsSteinhausPrimeValues Y ν →
      ∀ (x σ η a : ℝ) (T : Set ℝ) (hf : ℕ → ℝ),
        x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ → |σ| * Real.log x ≤ η → max a₀ 0 ≤ a →
        MeasurableSet T → volume T ≠ ⊤ →
        (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
          (volume T).toReal
              * (α * min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ))))
              * Real.exp (((harperBlockCount D x - d : ℕ) : ℝ) - 63)
            ≤ ∫ ω, (∫ t in T, Set.indicator (barrierEvent
                  (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                    localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y ((p : Nat.Primes) : ℕ) ω))
                  (harperBlockCount D x - d)
                  (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))
                (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                  (⌊x⌋₊ + 1) (shiftLine σ t) ω‖ ^ 2) ω) ∂ν := by
  intro D hDD d E₀ hE₀ hEd
  obtain ⟨x₁, H⟩ := H D hDD d E₀ hE₀ hEd
  obtain ⟨x₂, hx₂⟩ := exists_harperThreshold_of_blockCount D d
  refine ⟨max x₁ x₂, ?_⟩
  intro Ω' _ Y ν hY x σ η a T hf hx hσ0 hη0 hηE hσ ha hT hTfin hhf
  have hxx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hxx₂ : x₂ ≤ x := le_trans (le_max_right _ _) hx
  have haa₀ : a₀ ≤ a := le_trans (le_max_left _ _) ha
  have ha0 : (0 : ℝ) ≤ a := le_trans (le_max_right _ _) ha
  obtain ⟨hx1, hDlog, hcount⟩ := hx₂ x hxx₂
  refine le_trans ?_ (H Ω' Y ν hY x σ η a T hf hxx₁ hσ0 hη0 hηE hσ haa₀ hT hTfin hhf)
  
  have hθ3 : (3 : ℝ) ≤ harperOffset D x := by
    have hsub := sub_one_le_harperOffset D x
    have hD4 : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_trans hD hDD
    linarith
  
  have hσtop : |σ| * Real.log (blockScale (harperOffset D x)
      (harperBlockCount D x + 1)) ≤ Real.exp d := by
    rw [log_blockScale_harperOffset_top hx1 hDlog]
    exact le_trans (le_trans hσ hηE) hEd
  
  have hxeq : blockScale (harperOffset D x) (harperBlockCount D x + 1) = x :=
    blockScale_harperOffset_top hx1 hDlog
  have hy : ⌊blockScale (harperOffset D x) (harperBlockCount D x - d)⌋₊ + 1 ≤ ⌊x⌋₊ + 1 := by
    have hmono := blockScale_mono (harperOffset D x)
      (show harperBlockCount D x - d ≤ harperBlockCount D x + 1 by omega)
    rw [hxeq] at hmono
    exact Nat.succ_le_succ (Nat.floor_mono hmono)
  have heuler := le_integral_normSq_of_drop hY (θ := harperOffset D x)
    (n := harperBlockCount D x) (d := d) (y := ⌊x⌋₊ + 1) hθ3 hcount hσ0 hσtop hy
  rw [← Nat.cast_sub hcount] at heuler
  have hC0 : (0 : ℝ) ≤ (volume T).toReal
      * (α * min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ)))) := by
    refine mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hα.le ?_)
    exact le_min zero_le_one (div_nonneg ha0 (Real.sqrt_nonneg _))
  exact mul_le_mul_of_nonneg_left heuler hC0

theorem exists_le_integral_restricted_normSq_numerator :
    ∃ (D₀ : ℕ) (a₀ α : ℝ), 4 ≤ D₀ ∧ 0 < α ∧
      ∀ D : ℕ, D₀ ≤ D → ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (x σ η a : ℝ) (T : Set ℝ) (hf : ℕ → ℝ),
          x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ → |σ| * Real.log x ≤ η → a₀ ≤ a →
          MeasurableSet T → volume T ≠ ⊤ →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
            (volume T).toReal
                * (α * min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ))))
                * Real.exp (((harperBlockCount D x - d : ℕ) : ℝ) - 63)
              ≤ ∫ ω, (∫ t in T, Set.indicator (barrierEvent
                    (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                      localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y ((p : Nat.Primes) : ℕ) ω))
                    (harperBlockCount D x - d)
                    (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))
                  (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                    (⌊x⌋₊ + 1) (shiftLine σ t) ω‖ ^ 2) ω) ∂ν := by
  obtain ⟨D₀, a₀, α, hD, hα, H⟩ := exists_le_integral_restricted_normSq_of_top
  exact ⟨D₀, max a₀ 0, α, hD, hα,
    le_integral_restricted_normSq_numerator_of_top hD hα H⟩

end RMF
end HarperUnit117

/- Source: RMF.Probability.ChaosMoment -/
section HarperUnit118
open MeasureTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in

lemma indicator_one_mul (B : Set Ω) (u : Ω → ℝ) :
    (fun ω => Set.indicator B (fun _ => (1 : ℝ)) ω * u ω) = Set.indicator B u := by
  funext ω
  by_cases hω : ω ∈ B
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, one_mul]
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]

omit [MeasurableSpace Ω] in

lemma indicator_one_mul_rpow {B : Set Ω} {u : Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (ω : Ω) :
    (Set.indicator B (fun _ => (1 : ℝ)) ω * u ω) ^ q
      = Set.indicator B (fun _ => (1 : ℝ)) ω * u ω ^ q := by
  by_cases hω : ω ∈ B
  · rw [Set.indicator_of_mem hω, one_mul, one_mul]
  · rw [Set.indicator_of_notMem hω, zero_mul, zero_mul, Real.zero_rpow hq0.ne']

theorem integral_rpow_le_of_decomposition {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {R : ℕ → Ω → ℝ} {B : ℕ → Set Ω}
    (hZ0 : ∀ ω, 0 ≤ Z ω) (hR0 : ∀ j ω, 0 ≤ R j ω)
    (hZi : Integrable Z μ) (hRi : ∀ j, Integrable (R j) μ)
    (hB : ∀ j, MeasurableSet (B j)) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (r m : ℕ)
    (hpt : ∀ ω, Z ω ≤ R r ω + (∑ j ∈ Finset.Ico r m,
        Set.indicator (B j) (fun _ => (1 : ℝ)) ω * R (j + 1) ω)
      + Set.indicator (B m) (fun _ => (1 : ℝ)) ω * Z ω) :
    (∫ ω, Z ω ^ q ∂μ)
      ≤ (∫ ω, R r ω ∂μ) ^ q
        + (∑ j ∈ Finset.Ico r m, μ.real (B j) ^ (1 - q) * (∫ ω, R (j + 1) ω ∂μ) ^ q)
        + μ.real (B m) ^ (1 - q) * (∫ ω, Z ω ∂μ) ^ q := by
  have hi0 : ∀ (C : Set Ω) (ω : Ω), (0 : ℝ) ≤ Set.indicator C (fun _ => (1 : ℝ)) ω :=
    fun C ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  
  have hZq : Integrable (fun ω => Z ω ^ q) μ :=
    integrable_rpow_of_integrable hZi (Filter.Eventually.of_forall hZ0) hq0.le hq1.le
  have hRq : ∀ j, Integrable (fun ω => R j ω ^ q) μ := fun j =>
    integrable_rpow_of_integrable (hRi j) (Filter.Eventually.of_forall (hR0 j)) hq0.le hq1.le
  have hIRq : ∀ j, Integrable
      (fun ω => Set.indicator (B j) (fun _ => (1 : ℝ)) ω * R (j + 1) ω ^ q) μ := by
    intro j
    rw [indicator_one_mul]
    exact (hRq (j + 1)).indicator (hB j)
  have hIZq : Integrable
      (fun ω => Set.indicator (B m) (fun _ => (1 : ℝ)) ω * Z ω ^ q) μ := by
    rw [indicator_one_mul]
    exact hZq.indicator (hB m)
  have hSum : Integrable (fun ω => ∑ j ∈ Finset.Ico r m,
      Set.indicator (B j) (fun _ => (1 : ℝ)) ω * R (j + 1) ω ^ q) μ :=
    integrable_finsetSum _ fun j _ => hIRq j
  
  have hptq : ∀ ω, Z ω ^ q ≤ R r ω ^ q
      + (∑ j ∈ Finset.Ico r m,
          Set.indicator (B j) (fun _ => (1 : ℝ)) ω * R (j + 1) ω ^ q)
      + Set.indicator (B m) (fun _ => (1 : ℝ)) ω * Z ω ^ q := by
    intro ω
    have hb0 : (0 : ℝ) ≤ ∑ j ∈ Finset.Ico r m,
        Set.indicator (B j) (fun _ => (1 : ℝ)) ω * R (j + 1) ω :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hi0 _ ω) (hR0 _ ω)
    have hc0 : (0 : ℝ) ≤ Set.indicator (B m) (fun _ => (1 : ℝ)) ω * Z ω :=
      mul_nonneg (hi0 _ ω) (hZ0 ω)
    have hab0 : (0 : ℝ) ≤ R r ω + ∑ j ∈ Finset.Ico r m,
        Set.indicator (B j) (fun _ => (1 : ℝ)) ω * R (j + 1) ω := by
      linarith [hR0 r ω]
    have h1 : Z ω ^ q ≤ (R r ω + (∑ j ∈ Finset.Ico r m,
        Set.indicator (B j) (fun _ => (1 : ℝ)) ω * R (j + 1) ω)
      + Set.indicator (B m) (fun _ => (1 : ℝ)) ω * Z ω) ^ q :=
      Real.rpow_le_rpow (hZ0 ω) (hpt ω) hq0.le
    have h2 := Real.rpow_add_le_add_rpow hab0 hc0 hq0.le hq1.le
    have h3 := Real.rpow_add_le_add_rpow (hR0 r ω) hb0 hq0.le hq1.le
    have h4 : (∑ j ∈ Finset.Ico r m,
        Set.indicator (B j) (fun _ => (1 : ℝ)) ω * R (j + 1) ω) ^ q
        ≤ ∑ j ∈ Finset.Ico r m,
          (Set.indicator (B j) (fun _ => (1 : ℝ)) ω * R (j + 1) ω) ^ q :=
      rpow_sum_le_sum_rpow _ (fun j => mul_nonneg (hi0 _ ω) (hR0 _ ω)) hq0 hq1.le
    have h5 : (∑ j ∈ Finset.Ico r m,
        (Set.indicator (B j) (fun _ => (1 : ℝ)) ω * R (j + 1) ω) ^ q)
        = ∑ j ∈ Finset.Ico r m,
          Set.indicator (B j) (fun _ => (1 : ℝ)) ω * R (j + 1) ω ^ q :=
      Finset.sum_congr rfl fun j _ => indicator_one_mul_rpow hq0 ω
    have h6 : (Set.indicator (B m) (fun _ => (1 : ℝ)) ω * Z ω) ^ q
        = Set.indicator (B m) (fun _ => (1 : ℝ)) ω * Z ω ^ q :=
      indicator_one_mul_rpow hq0 ω
    rw [h5] at h4
    rw [h6] at h2
    linarith
  
  have hAB : Integrable (fun ω => R r ω ^ q + ∑ j ∈ Finset.Ico r m,
      Set.indicator (B j) (fun _ => (1 : ℝ)) ω * R (j + 1) ω ^ q) μ := (hRq r).add hSum
  have hmono := integral_mono hZq (((hRq r).add hSum).add hIZq) hptq
  simp only [Pi.add_apply] at hmono
  have hs1 : (∫ ω, R r ω ^ q + (∑ j ∈ Finset.Ico r m,
        Set.indicator (B j) (fun _ => (1 : ℝ)) ω * R (j + 1) ω ^ q)
      + Set.indicator (B m) (fun _ => (1 : ℝ)) ω * Z ω ^ q ∂μ)
      = (∫ ω, R r ω ^ q + (∑ j ∈ Finset.Ico r m,
          Set.indicator (B j) (fun _ => (1 : ℝ)) ω * R (j + 1) ω ^ q) ∂μ)
        + ∫ ω, Set.indicator (B m) (fun _ => (1 : ℝ)) ω * Z ω ^ q ∂μ :=
    integral_add hAB hIZq
  have hs2 : (∫ ω, R r ω ^ q + (∑ j ∈ Finset.Ico r m,
        Set.indicator (B j) (fun _ => (1 : ℝ)) ω * R (j + 1) ω ^ q) ∂μ)
      = (∫ ω, R r ω ^ q ∂μ)
        + ∫ ω, (∑ j ∈ Finset.Ico r m,
            Set.indicator (B j) (fun _ => (1 : ℝ)) ω * R (j + 1) ω ^ q) ∂μ :=
    integral_add (hRq r) hSum
  have hs3 : (∫ ω, (∑ j ∈ Finset.Ico r m,
        Set.indicator (B j) (fun _ => (1 : ℝ)) ω * R (j + 1) ω ^ q) ∂μ)
      = ∑ j ∈ Finset.Ico r m,
          ∫ ω, Set.indicator (B j) (fun _ => (1 : ℝ)) ω * R (j + 1) ω ^ q ∂μ :=
    integral_finsetSum _ fun j _ => hIRq j
  rw [hs1, hs2, hs3] at hmono
  have hJr : (∫ ω, R r ω ^ q ∂μ) ≤ (∫ ω, R r ω ∂μ) ^ q :=
    integral_rpow_le_rpow_integral hq0.le hq1.le
      (Filter.Eventually.of_forall fun ω => hR0 r ω) (hRi r) (hRq r)
  have hHj : ∀ j ∈ Finset.Ico r m,
      (∫ ω, Set.indicator (B j) (fun _ => (1 : ℝ)) ω * R (j + 1) ω ^ q ∂μ)
        ≤ μ.real (B j) ^ (1 - q) * (∫ ω, R (j + 1) ω ∂μ) ^ q := fun j _ =>
    integral_indicator_mul_rpow_le (Filter.Eventually.of_forall (hR0 (j + 1))) (hRi (j + 1))
      (hB j) hq0 hq1
  have hHm : (∫ ω, Set.indicator (B m) (fun _ => (1 : ℝ)) ω * Z ω ^ q ∂μ)
      ≤ μ.real (B m) ^ (1 - q) * (∫ ω, Z ω ∂μ) ^ q :=
    integral_indicator_mul_rpow_le (Filter.Eventually.of_forall hZ0) hZi (hB m) hq0 hq1
  have hSj := Finset.sum_le_sum hHj
  linarith

def harperGood {Ω' : Type*} (Y : ℕ → Ω' → ℂ) (D : ℕ) (x a h : ℝ) : Set Ω' :=
  {ω | ∀ j, ⌈a / 4⌉₊ ≤ j → j ≤ harperBlockCount D x →
    walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
      localLog (((p : ℕ) : ℂ) ^ (-(shiftLine 0 h))) (Y ((p : Nat.Primes) : ℕ) ω)) j ω
      ∈ Set.Icc (-a - blockSlope 125 * (j : ℝ)) (a + (j : ℝ) + 2 * Real.log j)}

def harperGoodSlope {Ω' : Type*} (Y : ℕ → Ω' → ℂ) (c : ℝ) (D : ℕ) (x δ a t : ℝ) : Set Ω' :=
  {ω | ∀ j, ⌈a / 4⌉₊ ≤ j → j ≤ harperBlockCount D x →
    walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
      localLog (((p : ℕ) : ℂ) ^ (-(shiftLine δ t))) (Y ((p : Nat.Primes) : ℕ) ω)) j ω
      ∈ Set.Icc (-a - c * (j : ℝ)) (a + (j : ℝ) + 2 * Real.log j)}

lemma mem_harperGoodSlope {Ω' : Type*} {Y : ℕ → Ω' → ℂ} {c : ℝ} {D : ℕ} {x δ a t : ℝ}
    {ω : Ω'} :
    ω ∈ harperGoodSlope Y c D x δ a t ↔ ∀ j, ⌈a / 4⌉₊ ≤ j → j ≤ harperBlockCount D x →
      walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
        localLog (((p : ℕ) : ℂ) ^ (-(shiftLine δ t))) (Y ((p : Nat.Primes) : ℕ) ω)) j ω
        ∈ Set.Icc (-a - c * (j : ℝ)) (a + (j : ℝ) + 2 * Real.log j) := Iff.rfl

lemma measurableSet_harperGoodSlope {Ω' : Type*} [MeasurableSpace Ω'] {Y : ℕ → Ω' → ℂ}
    {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (c : ℝ) (D : ℕ) (x δ a t : ℝ) :
    MeasurableSet (harperGoodSlope Y c D x δ a t) :=
  measurableSet_freeStartBarrier (fun _ => Finset.measurable_sum _ fun p _ =>
    (measurable_localLog _).comp (hY.measurable ((p : Nat.Primes) : ℕ) p.2)) _ _ _ _

lemma measurableSet_harperGoodSlope_uncurry {Ω' : Type*} [MeasurableSpace Ω'] {Y : ℕ → Ω' → ℂ}
    {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (c : ℝ) (D : ℕ) (x δ a : ℝ) :
    MeasurableSet {q : Ω' × ℝ | q.1 ∈ harperGoodSlope Y c D x δ a q.2} :=
  measurableSet_freeStartBarrier_uncurry
    (fun p => hY.measurable ((p : Nat.Primes) : ℕ) p.2) δ _ _ _ _ _

def harperGoodRange {Ω' : Type*} (Y : ℕ → Ω' → ℂ) (c : ℝ) (D : ℕ) (x δ a : ℝ) (t : ℕ)
    (h : ℝ) : Set Ω' :=
  {ω | ∀ j, ⌈a / 4⌉₊ ≤ j → j ≤ t →
    walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
      localLog (((p : ℕ) : ℂ) ^ (-(shiftLine δ h))) (Y ((p : Nat.Primes) : ℕ) ω)) j ω
      ∈ Set.Icc (-a - c * (j : ℝ)) (a + (j : ℝ) + 2 * Real.log j)}

lemma mem_harperGoodRange {Ω' : Type*} {Y : ℕ → Ω' → ℂ} {c : ℝ} {D : ℕ} {x δ a : ℝ} {t : ℕ}
    {h : ℝ} {ω : Ω'} :
    ω ∈ harperGoodRange Y c D x δ a t h ↔ ∀ j, ⌈a / 4⌉₊ ≤ j → j ≤ t →
      walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
        localLog (((p : ℕ) : ℂ) ^ (-(shiftLine δ h))) (Y ((p : Nat.Primes) : ℕ) ω)) j ω
        ∈ Set.Icc (-a - c * (j : ℝ)) (a + (j : ℝ) + 2 * Real.log j) := Iff.rfl

lemma measurableSet_harperGoodRange {Ω' : Type*} [MeasurableSpace Ω'] {Y : ℕ → Ω' → ℂ}
    {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (c : ℝ) (D : ℕ) (x δ a : ℝ) (t : ℕ)
    (h : ℝ) : MeasurableSet (harperGoodRange Y c D x δ a t h) :=
  measurableSet_freeStartBarrier (fun _ => Finset.measurable_sum _ fun p _ =>
    (measurable_localLog _).comp (hY.measurable ((p : Nat.Primes) : ℕ) p.2)) _ _ _ _

lemma measurableSet_harperGoodRange_uncurry {Ω' : Type*} [MeasurableSpace Ω'] {Y : ℕ → Ω' → ℂ}
    {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (c : ℝ) (D : ℕ) (x δ a : ℝ) (t : ℕ) :
    MeasurableSet {q : Ω' × ℝ | q.1 ∈ harperGoodRange Y c D x δ a t q.2} :=
  measurableSet_freeStartBarrier_uncurry
    (fun p => hY.measurable ((p : Nat.Primes) : ℕ) p.2) δ _ _ _ _ _

theorem exists_const_harperGood_bounds_of_scale (E₀ : ℝ) (hE₀ : 0 ≤ E₀) :
    ∃ (D n₀ : ℕ) (x₀ a₀ C : ℝ), 4 ≤ D ∧ 0 < C ∧
      ∀ (Y : ℕ → Ω → ℂ) (ν : Measure Ω), IsSteinhausPrimeValues Y ν →
        ∀ x δ η a : ℝ, x₀ ≤ x → 0 ≤ δ → 0 ≤ η → η ≤ E₀ →
          |δ| * Real.log x ≤ η → a₀ ≤ a →
          ν.real {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1,
              ω ∉ harperGoodSlope Y (blockSlopeOf E₀ 125) D x δ a h}
              ≤ C * Real.exp (-(2 * a)) ∧
            (⌈a / 4⌉₊ ≤ harperBlockCount D x → n₀ ≤ harperBlockCount D x - ⌈a / 4⌉₊ →
              (∫ ω, restrictedChaosUnitShift
                  (fun ω => compMultExtension fun p => Y p ω) x δ
                  (harperGoodSlope Y (blockSlopeOf E₀ 125) D x δ a) ω ∂ν)
                ≤ C * min 1 (a / Real.sqrt ((harperBlockCount D x : ℝ) - ⌈a / 4⌉₊))) := by
  obtain ⟨D, n₀, x₀, a₀, C₁, hD, hC₁, H₁⟩ :=
    exists_const_integral_restrictedChaosUnitShift_le_of_le E₀ hE₀
  obtain ⟨Clog, hClog, hlogsum⟩ := exists_const_sum_primesIco_rpow_log_le
  obtain ⟨x₂, hx₂⟩ := exists_harperThreshold_of_blockCount D n₀
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : ℝ, Δ = 1 + 45 * √E₀ + 120 * Real.exp 2 + Clog := ⟨_, rfl⟩
  have hΔ1 : (1 : ℝ) ≤ Δ := by
    rw [hΔdef]
    have := Real.exp_pos (2 : ℝ)
    linarith [Real.sqrt_nonneg E₀]
  obtain ⟨C₂, hC₂, H₂⟩ :=
    IsSteinhausPrimeValues.exists_const_measure_exists_barrier_le_of_le (Ω := Ω) Δ hΔ1
  have hζ40 : (0 : ℝ) ≤ ∑' i : ℕ, (i : ℝ) ^ (-4 : ℝ) :=
    tsum_nonneg fun i => Real.rpow_nonneg (Nat.cast_nonneg i) _
  refine ⟨D, n₀, max x₀ x₂, max (max a₀ 1) (4 * C₂),
    max C₁ (C₂ * Real.exp D * ∑' i : ℕ, (i : ℝ) ^ (-4 : ℝ)),
    hD, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro Y ν hY x δ η a hx hδ0 hη0 hηE hδx ha
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hxx₂ : x₂ ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hx1, hDlog, hcount⟩ := hx₂ x hxx₂
  have hD4 : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hϑ3 : (3 : ℝ) ≤ harperOffset D x := by linarith [sub_one_le_harperOffset D x]
  have hδtop : |δ| * Real.log (blockScale (harperOffset D x)
      (harperBlockCount D x + 1)) ≤ η := by
    rw [log_blockScale_harperOffset_top hx1 hDlog]
    exact hδx
  have hClogΔ : Clog ≤ Δ := by
    rw [hΔdef]
    linarith [Real.exp_pos (2 : ℝ), Real.sqrt_nonneg E₀]
  have hps : ∀ j, j ≤ harperBlockCount D x →
      |(∑ p ∈ primesIco (⌊blockScale (harperOffset D x) 0⌋₊ + 1)
          (⌊blockScale (harperOffset D x) j⌋₊ + 1), (p : ℝ) ^ (-2 * (1 / 2 + δ))) - (j : ℝ)|
        ≤ 45 * √η + 120 * Real.exp 2 * Real.exp (-(1 + harperOffset D x)) := fun j hj =>
    abs_sum_primesIco_rpow_sub_le_of_le' hϑ3 (by omega) hη0 hδ0 hδtop
  have hpsΔ : ∀ j, j ≤ harperBlockCount D x →
      |(∑ p ∈ primesIco (⌊blockScale (harperOffset D x) 0⌋₊ + 1)
          (⌊blockScale (harperOffset D x) j⌋₊ + 1), (p : ℝ) ^ (-2 * (1 / 2 + δ))) - (j : ℝ)|
        ≤ Δ := by
    intro j hj
    refine le_trans (hps j hj) ?_
    have h1 : Real.exp (-(1 + harperOffset D x)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    have h2 : (0 : ℝ) < Real.exp 2 := Real.exp_pos _
    have hsq : √η ≤ √E₀ := Real.sqrt_le_sqrt hηE
    rw [hΔdef]
    nlinarith [hClog]
  have ha₀ : a₀ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have ha1 : (1 : ℝ) ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have haC₂ : 4 * C₂ ≤ a := le_trans (le_max_right _ _) ha
  have ha4 : (0 : ℝ) ≤ a / 4 := by linarith
  have hr1 : 1 ≤ ⌈a / 4⌉₊ := Nat.ceil_pos.2 (by linarith)
  have hrge : a / 4 ≤ (⌈a / 4⌉₊ : ℝ) := Nat.le_ceil _
  have hra : ((⌈a / 4⌉₊ : ℕ) : ℝ) ≤ a / 4 + 1 := (Nat.ceil_lt_add_one ha4).le
  have hCr : C₂ ≤ ((⌈a / 4⌉₊ : ℕ) : ℝ) := by linarith
  have h4 : ∀ j, ⌈a / 4⌉₊ ≤ j → j ≤ harperBlockCount D x → a ≤ 4 * (j : ℝ) := by
    intro j hj _
    have : ((⌈a / 4⌉₊ : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hlog : ∀ j, ⌈a / 4⌉₊ ≤ j → (0 : ℝ) ≤ Real.log j := by
    intro j hj
    exact Real.log_nonneg (by exact_mod_cast le_trans hr1 hj)
  refine ⟨?_, ?_⟩
  · 
    have hϑ : (1 : ℝ) ≤ harperOffset D x := by
      have hD2 : (2 : ℕ) ≤ D := by omega
      have hD' : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
      linarith [sub_one_le_harperOffset D x]
    have hbar := H₂ Y ν hY (harperOffset D x) a (blockSlopeOf E₀ 125) δ ⌈a / 4⌉₊
      (harperBlockCount D x) (fun j => 2 * Real.log j) hϑ (by linarith)
      (twenty_le_blockSlopeOf E₀ 125) hδ0 hCr (fun j hj _ => by linarith [hlog j hj])
      (fun j hj _ => two_log_le_self (le_trans hr1 hj)) h4
      (fun j _ hjn => by linarith [(abs_le.1 (hpsΔ j hjn)).2])
      (fun j _ hjn => by linarith [(abs_le.1 (hpsΔ j hjn)).1])
      (fun j _ _ => le_trans (hlogsum (harperOffset D x) δ hϑ hδ0 _) (by linarith))
    have hset : {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1,
        ω ∉ harperGoodSlope Y (blockSlopeOf E₀ 125) D x δ a h}
        = {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1, ¬ ∀ j, ⌈a / 4⌉₊ ≤ j → j ≤ harperBlockCount D x →
            walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
              localLog (((p : ℕ) : ℂ) ^ (-(heightLine (1 / 2 + δ) h))) (Y (p : ℕ) ω)) j ω
              ∈ Set.Icc (-a - blockSlopeOf E₀ 125 * (j : ℝ))
                (a + (j : ℝ) + (fun j => 2 * Real.log j) j)} := by
      ext ω
      simp only [Set.mem_setOf_eq, mem_harperGoodSlope, heightLine_eq_shiftLine]
    rw [hset]
    refine le_trans hbar ?_
    have hsum := sum_exp_neg_envelope_le (r := ⌈a / 4⌉₊) (n := harperBlockCount D x) hr1
    have hexpϑ : Real.exp (harperOffset D x) ≤ Real.exp D :=
      Real.exp_le_exp.2 (harperOffset_lt_natCast D x).le
    have h2 : (0 : ℝ) ≤ ∑ j ∈ Finset.Icc ⌈a / 4⌉₊ (harperBlockCount D x),
        Real.exp (-(2 * (2 * Real.log j))) :=
      Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
    have hA : C₂ * Real.exp (harperOffset D x) * Real.exp (-(2 * a))
        ≤ C₂ * Real.exp D * Real.exp (-(2 * a)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexpϑ hC₂.le)
        (Real.exp_pos _).le
    calc C₂ * Real.exp (harperOffset D x) * Real.exp (-(2 * a))
          * ∑ j ∈ Finset.Icc ⌈a / 4⌉₊ (harperBlockCount D x),
              Real.exp (-(2 * (2 * Real.log j)))
        ≤ C₂ * Real.exp D * Real.exp (-(2 * a)) * ∑' i : ℕ, (i : ℝ) ^ (-4 : ℝ) :=
          mul_le_mul hA hsum h2 (by positivity)
      _ = C₂ * Real.exp D * (∑' i : ℕ, (i : ℝ) ^ (-4 : ℝ)) * Real.exp (-(2 * a)) := by ring
      _ ≤ max C₁ (C₂ * Real.exp D * ∑' i : ℕ, (i : ℝ) ^ (-4 : ℝ)) * Real.exp (-(2 * a)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · 
    intro hrn hn₀
    have hmin0 : (0 : ℝ) ≤ min 1 (a / Real.sqrt ((harperBlockCount D x : ℝ) - ⌈a / 4⌉₊)) :=
      le_min zero_le_one (div_nonneg (by linarith) (Real.sqrt_nonneg _))
    have hchaos := H₁ Ω Y ν hY x δ η a ⌈a / 4⌉₊ (fun j => 2 * Real.log j) hxx₀ hδ0 hη0
      hηE hδx ha₀ ha1 hr1 hrn hra hn₀ (fun j hj1 _ => by
        have h0 : (0 : ℝ) ≤ Real.log j := Real.log_nonneg (by exact_mod_cast hj1)
        rw [abs_of_nonneg (by linarith)]
        linarith)
    exact le_trans hchaos (mul_le_mul_of_nonneg_right (le_max_left _ _) hmin0)

noncomputable def harperGoodTopLevel (a₀ C₂ : ℝ) : ℝ := max (max a₀ 1) (4 * C₂)

noncomputable def harperGoodTopConst (C₁ C₂ : ℝ) (D : ℕ) : ℝ :=
  max C₁ (C₂ * Real.exp D * ∑' i : ℕ, (i : ℝ) ^ (-4 : ℝ))

theorem le_const_harperGood_bounds_of_restricted_of {D n₀ : ℕ} {a₀ C₁ Clog Δ C₂ L : ℝ}
    (hD : 4 ≤ D) (hClog : 0 < Clog)
    (hΔdef : Δ = 1 + 45 + 120 * Real.exp 2 + Clog) (hC₂ : 0 < C₂)
    (H₁ :
      ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
      ∀ (Y : ℕ → Ω → ℂ) (ν : Measure Ω),
        IsSteinhausPrimeValues Y ν →
        ∀ (x σ η a : ℝ) (r : ℕ) (hf : ℕ → ℝ),
          x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ → |σ| * Real.log x ≤ η →
          a₀ ≤ a → 1 ≤ a →
          1 ≤ r → r ≤ harperBlockCount D x → (r : ℝ) ≤ a / 4 + 1 →
          2 * d ≤ harperBlockCount D x - r → n₀ ≤ harperBlockCount D x - r - d →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
            (∫ ω, restrictedChaosUnitShift
                (fun ω => compMultExtension fun p => Y p ω) x σ
                (fun t => {ω | ∀ j, r ≤ j → j ≤ harperBlockCount D x - d →
                  walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                    localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t)))
                      (Y ((p : Nat.Primes) : ℕ) ω)) j ω
                    ∈ Set.Icc (-a - blockSlope 125 * (j : ℝ))
                        (a + (j : ℝ) + hf j)}) ω ∂ν)
              ≤ C₁ * min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ) - r)))
    (hlogsum :
      ∀ (ϑ δ : ℝ), 1 ≤ ϑ → 0 ≤ δ → ∀ j : ℕ,
      (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
          (p : ℝ) ^ (-2 * (1 / 2 + δ)) * Real.log p)
        ≤ Real.exp ((j : ℝ) + ϑ) + Clog)
    (H₂ :
      ∀ (X : ℕ → Ω → ℂ) (μ : Measure Ω), IsSteinhausPrimeValues X μ →
      ∀ (ϑ A c δ : ℝ) (r n : ℕ) (b : ℕ → ℝ), 1 ≤ ϑ → (D : ℝ) - 1 ≤ ϑ → 0 ≤ A → 20 ≤ c →
        0 ≤ δ → L ≤ (r : ℝ) →
        (∀ j, r ≤ j → j ≤ n → 0 ≤ b j) →
        (∀ j, r ≤ j → j ≤ n → b j ≤ (j : ℝ)) →
        (∀ j, r ≤ j → j ≤ n → A ≤ 4 * (j : ℝ)) →
        (∀ j, r ≤ j → j ≤ n →
          (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ))) ≤ (j : ℝ) + Δ) →
        (∀ j, r ≤ j → j ≤ n → (j : ℝ) - Δ ≤
          ∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ))) →
        (∀ j, r ≤ j → j ≤ n →
          (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ)) * Real.log p) ≤ Real.exp ((j : ℝ) + ϑ) + Δ) →
          μ.real {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1, ¬ ∀ j, r ≤ j → j ≤ n →
              walk (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
          localLog (((p : ℕ) : ℂ) ^ (-(heightLine (1 / 2 + δ) h))) (X (p : ℕ) ω)) j ω
                ∈ Set.Icc (-A - c * (j : ℝ)) (A + (j : ℝ) + b j)}
            ≤ C₂ * Real.exp ϑ * Real.exp (-(2 * A))
              * ∑ j ∈ Finset.Icc r n, Real.exp (-(2 * b j))) :
    ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
    ∀ (Y : ℕ → Ω → ℂ) (ν : Measure Ω), IsSteinhausPrimeValues Y ν →
      ∀ (x δ η a : ℝ) (t : ℕ), t = harperBlockCount D x - d →
        x₀ ≤ x → 0 ≤ δ → 0 ≤ η → η ≤ E₀ →
        |δ| * Real.log x ≤ η → harperGoodTopLevel a₀ L ≤ a →
        ν.real {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1,
            ω ∉ harperGoodRange Y (blockSlope 125) D x δ a t h}
            ≤ harperGoodTopConst C₁ C₂ D * Real.exp (-(2 * a)) ∧
          (⌈a / 4⌉₊ ≤ harperBlockCount D x → 2 * d ≤ harperBlockCount D x - ⌈a / 4⌉₊ →
            n₀ ≤ harperBlockCount D x - ⌈a / 4⌉₊ - d →
            (∫ ω, restrictedChaosUnitShift
                (fun ω => compMultExtension fun p => Y p ω) x δ
                (harperGoodRange Y (blockSlope 125) D x δ a t) ω ∂ν)
              ≤ harperGoodTopConst C₁ C₂ D * min 1 (a / Real.sqrt ((t : ℝ) - ⌈a / 4⌉₊))) := by
  have hΔ1 : (1 : ℝ) ≤ Δ := by
    rw [hΔdef]
    have := Real.exp_pos (2 : ℝ)
    linarith
  have hζ40 : (0 : ℝ) ≤ ∑' i : ℕ, (i : ℝ) ^ (-4 : ℝ) :=
    tsum_nonneg fun i => Real.rpow_nonneg (Nat.cast_nonneg i) _
  rw [harperGoodTopLevel, harperGoodTopConst]
  intro d E₀ hE₀ hEd
  obtain ⟨x₀, H₁⟩ := H₁ d E₀ hE₀ hEd
  obtain ⟨x₂, hx₂⟩ := exists_harperThreshold_of_blockCount D (max n₀ (2 * d))
  
  have hKd : max E₀ 1 ≤ Real.exp d := max_le hEd (Real.one_le_exp (Nat.cast_nonneg d))
  refine ⟨max x₀ x₂, ?_⟩
  intro Y ν hY x δ η a t ht hx hδ0 hη0 hηE hδx ha
  subst ht
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hxx₂ : x₂ ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hx1, hDlog, hcount⟩ := hx₂ x hxx₂
  have hdn : 2 * d ≤ harperBlockCount D x := le_trans (le_max_right _ _) hcount
  have hD4 : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hϑ3 : (3 : ℝ) ≤ harperOffset D x := by linarith [sub_one_le_harperOffset D x]
  
  have hδE : |δ| * Real.log (blockScale (harperOffset D x) (harperBlockCount D x + 1))
      ≤ max E₀ 1 := by
    rw [log_blockScale_harperOffset_top hx1 hDlog]
    exact le_trans (le_trans hδx hηE) (le_max_left _ _)
  have hδtop : |δ| * Real.log (blockScale (harperOffset D x) (harperBlockCount D x - d + 1)) ≤ 1 :=
    sigma_le_one_of_drop hKd (by omega) hδE
  have hClogΔ : Clog ≤ Δ := by
    rw [hΔdef]
    linarith [Real.exp_pos (2 : ℝ)]
  have hpsΔ : ∀ j, j ≤ harperBlockCount D x - d →
      |(∑ p ∈ primesIco (⌊blockScale (harperOffset D x) 0⌋₊ + 1)
          (⌊blockScale (harperOffset D x) j⌋₊ + 1), (p : ℝ) ^ (-2 * (1 / 2 + δ))) - (j : ℝ)|
        ≤ Δ := by
    intro j hj
    refine le_trans (abs_sum_primesIco_rpow_sub_le_of_le' hϑ3 (by omega) zero_le_one hδ0
      hδtop) ?_
    have h1 : Real.exp (-(1 + harperOffset D x)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    have h2 : (0 : ℝ) < Real.exp 2 := Real.exp_pos _
    rw [hΔdef, Real.sqrt_one]
    nlinarith [hClog]
  have ha₀ : a₀ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have ha1 : (1 : ℝ) ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have haC₂ : 4 * L ≤ a := le_trans (le_max_right _ _) ha
  have ha4 : (0 : ℝ) ≤ a / 4 := by linarith
  have hr1 : 1 ≤ ⌈a / 4⌉₊ := Nat.ceil_pos.2 (by linarith)
  have hrge : a / 4 ≤ (⌈a / 4⌉₊ : ℝ) := Nat.le_ceil _
  have hra : ((⌈a / 4⌉₊ : ℕ) : ℝ) ≤ a / 4 + 1 := (Nat.ceil_lt_add_one ha4).le
  have hCr : L ≤ ((⌈a / 4⌉₊ : ℕ) : ℝ) := by linarith
  have h4 : ∀ j, ⌈a / 4⌉₊ ≤ j → j ≤ harperBlockCount D x - d → a ≤ 4 * (j : ℝ) := by
    intro j hj _
    have : ((⌈a / 4⌉₊ : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hlog : ∀ j, ⌈a / 4⌉₊ ≤ j → (0 : ℝ) ≤ Real.log j := by
    intro j hj
    exact Real.log_nonneg (by exact_mod_cast le_trans hr1 hj)
  refine ⟨?_, ?_⟩
  · 
    have hϑ : (1 : ℝ) ≤ harperOffset D x := by linarith
    have hbar := H₂ Y ν hY (harperOffset D x) a (blockSlope 125) δ ⌈a / 4⌉₊
      (harperBlockCount D x - d) (fun j => 2 * Real.log j) hϑ (sub_one_le_harperOffset D x)
      (by linarith)
      (twenty_le_blockSlope 125) hδ0 hCr (fun j hj _ => by linarith [hlog j hj])
      (fun j hj _ => two_log_le_self (le_trans hr1 hj)) h4
      (fun j _ hjn => by linarith [(abs_le.1 (hpsΔ j hjn)).2])
      (fun j _ hjn => by linarith [(abs_le.1 (hpsΔ j hjn)).1])
      (fun j _ _ => le_trans (hlogsum (harperOffset D x) δ hϑ hδ0 _) (by linarith))
    have hset : {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1,
        ω ∉ harperGoodRange Y (blockSlope 125) D x δ a (harperBlockCount D x - d) h}
        = {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1, ¬ ∀ j, ⌈a / 4⌉₊ ≤ j → j ≤ harperBlockCount D x - d →
            walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
              localLog (((p : ℕ) : ℂ) ^ (-(heightLine (1 / 2 + δ) h))) (Y (p : ℕ) ω)) j ω
              ∈ Set.Icc (-a - blockSlope 125 * (j : ℝ))
                (a + (j : ℝ) + (fun j => 2 * Real.log j) j)} := by
      ext ω
      simp only [Set.mem_setOf_eq, mem_harperGoodRange, heightLine_eq_shiftLine]
    rw [hset]
    refine le_trans hbar ?_
    have hsum := sum_exp_neg_envelope_le (r := ⌈a / 4⌉₊) (n := harperBlockCount D x - d) hr1
    have hexpϑ : Real.exp (harperOffset D x) ≤ Real.exp D :=
      Real.exp_le_exp.2 (harperOffset_lt_natCast D x).le
    have h2 : (0 : ℝ) ≤ ∑ j ∈ Finset.Icc ⌈a / 4⌉₊ (harperBlockCount D x - d),
        Real.exp (-(2 * (2 * Real.log j))) :=
      Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
    have hA : C₂ * Real.exp (harperOffset D x) * Real.exp (-(2 * a))
        ≤ C₂ * Real.exp D * Real.exp (-(2 * a)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexpϑ hC₂.le)
        (Real.exp_pos _).le
    calc C₂ * Real.exp (harperOffset D x) * Real.exp (-(2 * a))
          * ∑ j ∈ Finset.Icc ⌈a / 4⌉₊ (harperBlockCount D x - d),
              Real.exp (-(2 * (2 * Real.log j)))
        ≤ C₂ * Real.exp D * Real.exp (-(2 * a)) * ∑' i : ℕ, (i : ℝ) ^ (-4 : ℝ) :=
          mul_le_mul hA hsum h2 (by positivity)
      _ = C₂ * Real.exp D * (∑' i : ℕ, (i : ℝ) ^ (-4 : ℝ)) * Real.exp (-(2 * a)) := by ring
      _ ≤ max C₁ (C₂ * Real.exp D * ∑' i : ℕ, (i : ℝ) ^ (-4 : ℝ)) * Real.exp (-(2 * a)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · 
    intro hrn hdr hn₀
    have hmin0 : (0 : ℝ)
        ≤ min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ) - ⌈a / 4⌉₊)) :=
      le_min zero_le_one (div_nonneg (by linarith) (Real.sqrt_nonneg _))
    have hchaos := H₁ Y ν hY x δ η a ⌈a / 4⌉₊ (fun j => 2 * Real.log j) hxx₀ hδ0 hη0
      hηE hδx ha₀ ha1 hr1 hrn hra hdr hn₀ (fun j hj1 _ => by
        have h0 : (0 : ℝ) ≤ Real.log j := Real.log_nonneg (by exact_mod_cast hj1)
        rw [abs_of_nonneg (by linarith)]
        linarith)
    exact le_trans hchaos (mul_le_mul_of_nonneg_right (le_max_left _ _) hmin0)

theorem le_const_harperGood_bounds_of_restricted {D n₀ : ℕ} {a₀ C₁ Clog Δ C₂ : ℝ}
    (hD : 4 ≤ D) (hClog : 0 < Clog)
    (hΔdef : Δ = 1 + 45 + 120 * Real.exp 2 + Clog) (hC₂ : 0 < C₂)
    (H₁ :
      ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
      ∀ (Y : ℕ → Ω → ℂ) (ν : Measure Ω),
        IsSteinhausPrimeValues Y ν →
        ∀ (x σ η a : ℝ) (r : ℕ) (hf : ℕ → ℝ),
          x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ → |σ| * Real.log x ≤ η →
          a₀ ≤ a → 1 ≤ a →
          1 ≤ r → r ≤ harperBlockCount D x → (r : ℝ) ≤ a / 4 + 1 →
          2 * d ≤ harperBlockCount D x - r → n₀ ≤ harperBlockCount D x - r - d →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
            (∫ ω, restrictedChaosUnitShift
                (fun ω => compMultExtension fun p => Y p ω) x σ
                (fun t => {ω | ∀ j, r ≤ j → j ≤ harperBlockCount D x - d →
                  walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                    localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t)))
                      (Y ((p : Nat.Primes) : ℕ) ω)) j ω
                    ∈ Set.Icc (-a - blockSlope 125 * (j : ℝ))
                        (a + (j : ℝ) + hf j)}) ω ∂ν)
              ≤ C₁ * min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ) - r)))
    (hlogsum :
      ∀ (ϑ δ : ℝ), 1 ≤ ϑ → 0 ≤ δ → ∀ j : ℕ,
      (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
          (p : ℝ) ^ (-2 * (1 / 2 + δ)) * Real.log p)
        ≤ Real.exp ((j : ℝ) + ϑ) + Clog)
    (H₂ :
      ∀ (X : ℕ → Ω → ℂ) (μ : Measure Ω), IsSteinhausPrimeValues X μ →
      ∀ (ϑ A c δ : ℝ) (r n : ℕ) (b : ℕ → ℝ), 1 ≤ ϑ → 0 ≤ A → 20 ≤ c → 0 ≤ δ → C₂ ≤ (r : ℝ) →
        (∀ j, r ≤ j → j ≤ n → 0 ≤ b j) →
        (∀ j, r ≤ j → j ≤ n → b j ≤ (j : ℝ)) →
        (∀ j, r ≤ j → j ≤ n → A ≤ 4 * (j : ℝ)) →
        (∀ j, r ≤ j → j ≤ n →
          (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ))) ≤ (j : ℝ) + Δ) →
        (∀ j, r ≤ j → j ≤ n → (j : ℝ) - Δ ≤
          ∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ))) →
        (∀ j, r ≤ j → j ≤ n →
          (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ)) * Real.log p) ≤ Real.exp ((j : ℝ) + ϑ) + Δ) →
          μ.real {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1, ¬ ∀ j, r ≤ j → j ≤ n →
              walk (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
          localLog (((p : ℕ) : ℂ) ^ (-(heightLine (1 / 2 + δ) h))) (X (p : ℕ) ω)) j ω
                ∈ Set.Icc (-A - c * (j : ℝ)) (A + (j : ℝ) + b j)}
            ≤ C₂ * Real.exp ϑ * Real.exp (-(2 * A))
              * ∑ j ∈ Finset.Icc r n, Real.exp (-(2 * b j))) :
    ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
    ∀ (Y : ℕ → Ω → ℂ) (ν : Measure Ω), IsSteinhausPrimeValues Y ν →
      ∀ (x δ η a : ℝ) (t : ℕ), t = harperBlockCount D x - d →
        x₀ ≤ x → 0 ≤ δ → 0 ≤ η → η ≤ E₀ →
        |δ| * Real.log x ≤ η → harperGoodTopLevel a₀ C₂ ≤ a →
        ν.real {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1,
            ω ∉ harperGoodRange Y (blockSlope 125) D x δ a t h}
            ≤ harperGoodTopConst C₁ C₂ D * Real.exp (-(2 * a)) ∧
          (⌈a / 4⌉₊ ≤ harperBlockCount D x → 2 * d ≤ harperBlockCount D x - ⌈a / 4⌉₊ →
            n₀ ≤ harperBlockCount D x - ⌈a / 4⌉₊ - d →
            (∫ ω, restrictedChaosUnitShift
                (fun ω => compMultExtension fun p => Y p ω) x δ
                (harperGoodRange Y (blockSlope 125) D x δ a t) ω ∂ν)
              ≤ harperGoodTopConst C₁ C₂ D * min 1 (a / Real.sqrt ((t : ℝ) - ⌈a / 4⌉₊))) :=
  le_const_harperGood_bounds_of_restricted_of (L := C₂) hD hClog hΔdef hC₂ H₁ hlogsum
    (fun X μ hX ϑ A c δ r n b hϑ _ => H₂ X μ hX ϑ A c δ r n b hϑ)

theorem exists_const_harperGood_bounds_of_top :
    ∃ (D n₀ : ℕ) (a₀ C : ℝ), 4 ≤ D ∧ 0 < C ∧
      ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
      ∀ (Y : ℕ → Ω → ℂ) (ν : Measure Ω), IsSteinhausPrimeValues Y ν →
        ∀ (x δ η a : ℝ) (t : ℕ), t = harperBlockCount D x - d →
          x₀ ≤ x → 0 ≤ δ → 0 ≤ η → η ≤ E₀ →
          |δ| * Real.log x ≤ η → a₀ ≤ a →
          ν.real {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1,
              ω ∉ harperGoodRange Y (blockSlope 125) D x δ a t h}
              ≤ C * Real.exp (-(2 * a)) ∧
            (⌈a / 4⌉₊ ≤ harperBlockCount D x → 2 * d ≤ harperBlockCount D x - ⌈a / 4⌉₊ →
              n₀ ≤ harperBlockCount D x - ⌈a / 4⌉₊ - d →
              (∫ ω, restrictedChaosUnitShift
                  (fun ω => compMultExtension fun p => Y p ω) x δ
                  (harperGoodRange Y (blockSlope 125) D x δ a t) ω ∂ν)
                ≤ C * min 1 (a / Real.sqrt ((t : ℝ) - ⌈a / 4⌉₊))) := by
  obtain ⟨D, n₀, a₀, C₁, hD, hC₁, H₁⟩ :=
    exists_const_integral_restrictedChaosUnitShift_le_of_top
  obtain ⟨Clog, hClog, hlogsum⟩ := exists_const_sum_primesIco_rpow_log_le
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : ℝ, Δ = 1 + 45 + 120 * Real.exp 2 + Clog := ⟨_, rfl⟩
  have hΔ1 : (1 : ℝ) ≤ Δ := by
    rw [hΔdef]
    have := Real.exp_pos (2 : ℝ)
    linarith
  obtain ⟨C₂, hC₂, H₂⟩ :=
    IsSteinhausPrimeValues.exists_const_measure_exists_barrier_le_of_le (Ω := Ω) Δ hΔ1
  exact ⟨D, n₀, harperGoodTopLevel a₀ C₂, harperGoodTopConst C₁ C₂ D, hD,
    lt_of_lt_of_le hC₁ (le_max_left _ _),
    le_const_harperGood_bounds_of_restricted hD hClog hΔdef hC₂
      (fun d E₀ hE₀ hEd => (H₁ d E₀ hE₀ hEd).imp fun _ h => h Ω) hlogsum H₂⟩

lemma level_le_three_sqrt {q st A₀ jr Kr u : ℝ} (h1q : 0 < 1 - q) (hA₀st : A₀ ≤ st)
    (hL2 : 2 ≤ (1 - q) * st) (hj₀ : jr ≤ A₀ * (1 - q) + 1)
    (hK : Kr ≤ jr + ((1 - q) * st + 1)) (hu : u ≤ Kr) :
    u / (1 - q) ≤ 3 * st := by
  rw [div_le_iff₀ h1q]
  nlinarith [mul_le_mul_of_nonneg_right hA₀st h1q.le]

lemma start_le_half {lev st T r : ℝ} (hlev0 : 0 ≤ lev) (hlev : lev ≤ 3 * st)
    (hst3 : 3 ≤ st) (hsts : st ^ 2 = T) (hr : r ≤ lev / 4 + 1) :
    r ≤ T / 2 := by
  nlinarith

lemma min_one_div_sqrt_sub_le {a st T r : ℝ} (ha0 : 0 ≤ a) (hst : 0 < st) (hsts : st ^ 2 = T)
    (hr : r ≤ T / 2) : min 1 (a / Real.sqrt (T - r)) ≤ 2 * a / st := by
  refine le_trans (min_le_right _ _) ?_
  have hT0 : (0 : ℝ) ≤ T := by nlinarith
  have hhalf : st / 2 ≤ Real.sqrt (T - r) := by
    refine (Real.le_sqrt (by positivity) (by linarith)).2 ?_
    nlinarith
  have h2 : a / Real.sqrt (T - r) ≤ a / (st / 2) :=
    div_le_div_of_nonneg_left ha0 (by positivity) hhalf
  have h3 : a / (st / 2) = 2 * a / st := by
    field_simp
  rwa [h3] at h2

structure GoodFamily {Ω : Type*} [MeasurableSpace Ω] (Y : ℕ → Ω → ℂ) (ν : Measure Ω)
    (x σ : ℝ) (t n₀ : ℕ) (a₀ C₂ : ℝ) where
  
  set : ℝ → ℝ → Set Ω
  measurableSet : ∀ a h, MeasurableSet (set a h)
  measurableSet_uncurry : ∀ a, MeasurableSet {p : Ω × ℝ | p.1 ∈ set a p.2}
  
  measure_bad_le : ∀ a, a₀ ≤ a →
    ν.real {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1, ω ∉ set a h} ≤ C₂ * Real.exp (-(2 * a))
  
  integral_restricted_le : ∀ a, a₀ ≤ a → 2 * ⌈a / 4⌉₊ ≤ t → n₀ ≤ t - ⌈a / 4⌉₊ →
    (∫ ω, restrictedChaosUnitShift
        (fun ω => compMultExtension fun p => Y p ω) x σ (set a) ω ∂ν)
      ≤ C₂ * min 1 (a / Real.sqrt ((t : ℝ) - ⌈a / 4⌉₊))

set_option maxHeartbeats 1000000 in

theorem integral_rpow_le_of_goodSets {ν : Measure Ω} [IsProbabilityMeasure ν]
    {Z : Ω → ℝ} {Rst : (ℝ → Set Ω) → Ω → ℝ} {win : Set ℝ}
    {q : ℝ} {t n₀ : ℕ} {a₀ C₁ C₂ : ℝ}
    (hZ0' : ∀ ω, 0 ≤ Z ω) (hZi' : Integrable Z ν)
    (hR0' : ∀ (S : ℝ → Set Ω) (ω : Ω), 0 ≤ Rst S ω)
    (hRi' : ∀ S : ℝ → Set Ω, (∀ h, MeasurableSet (S h)) →
      MeasurableSet {p : Ω × ℝ | p.1 ∈ S p.2} → Integrable (Rst S) ν)
    (hdec : ∀ (S : ℕ → ℝ → Set Ω) (ω : Ω) (r m : ℕ), r ≤ m →
      Z ω ≤ Rst (S r) ω
        + (∑ j ∈ Finset.Ico r m,
            Set.indicator {ω | ∃ h ∈ win, ω ∉ S j h} (fun _ => (1 : ℝ)) ω * Rst (S (j + 1)) ω)
        + Set.indicator {ω | ∃ h ∈ win, ω ∉ S m h} (fun _ => (1 : ℝ)) ω * Z ω)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hZmean : (∫ ω, Z ω ∂ν) ≤ C₁)
    (hT1 : 2 * n₀ ≤ t) (hT2 : ⌈max a₀ 3⌉₊ ^ 2 ≤ t)
    (Gset : ℝ → ℝ → Set Ω)
    (Gmeas : ∀ a h, MeasurableSet (Gset a h))
    (Gunc : ∀ a, MeasurableSet {p : Ω × ℝ | p.1 ∈ Gset a p.2})
    (Gbad : ∀ a, a₀ ≤ a → ν.real {ω | ∃ h ∈ win, ω ∉ Gset a h} ≤ C₂ * Real.exp (-(2 * a)))
    (Gint : ∀ a, a₀ ≤ a → 2 * ⌈a / 4⌉₊ ≤ t → n₀ ≤ t - ⌈a / 4⌉₊ →
      (∫ ω, Rst (Gset a) ω ∂ν) ≤ C₂ * min 1 (a / Real.sqrt ((t : ℝ) - ⌈a / 4⌉₊))) :
    (∫ ω, Z ω ^ q ∂ν)
      ≤ 3 * (max 1 C₁ + max 1 (2 * C₂ * (max a₀ 3 + 1))
          + 2 * (max 1 (2 * C₂) * max 1 (2 * C₂)) + max 1 (2 * C₂) * max 1 C₁)
        * (1 + (1 - q) * Real.sqrt (t : ℝ)) ^ (-q) := by
  have hKz1 : (1 : ℝ) ≤ max 1 C₁ := le_max_left _ _
  have hKb1 : (1 : ℝ) ≤ max 1 (2 * C₂) := le_max_left _ _
  have hKj1 : (1 : ℝ) ≤ max 1 (2 * C₂ * (max a₀ 3 + 1)) := le_max_left _ _
  obtain ⟨ZZ, hZZ⟩ : ∃ ZZ : Ω → ℝ,
      ZZ = Z :=
    ⟨_, rfl⟩
  rw [← hZZ]
  have hZ0 : ∀ ω, 0 ≤ ZZ ω := by
    rw [hZZ]; exact hZ0'
  have hZi : Integrable ZZ ν := by
    rw [hZZ]; exact hZi'
  have hZmean0 : (0 : ℝ) ≤ ∫ ω, ZZ ω ∂ν := integral_nonneg hZ0
  have hZmean : (∫ ω, ZZ ω ∂ν) ≤ C₁ := by
    rw [hZZ]; exact hZmean
  have hZpow : (∫ ω, ZZ ω ∂ν) ^ q ≤ max 1 C₁ :=
    le_trans (Real.rpow_le_rpow hZmean0 hZmean hq0) (rpow_le_max_one hC₁ hq0 hq1)
  have hjensen : (∫ ω, ZZ ω ^ q ∂ν) ≤ max 1 C₁ := by
    have hZqi := integrable_rpow_of_integrable hZi (Filter.Eventually.of_forall hZ0) hq0 hq1
    exact le_trans (integral_rpow_le_rpow_integral hq0 hq1
      (Filter.Eventually.of_forall hZ0) hZi hZqi) hZpow
  set st : ℝ := Real.sqrt (t : ℝ) with hstdef
  have hst0 : (0 : ℝ) ≤ st := Real.sqrt_nonneg _
  
  rcases eq_or_lt_of_le hq0 with rfl | hq0'
  · have h1 : (∫ ω, ZZ ω ^ (0 : ℝ) ∂ν) = 1 := by simp
    rw [h1, neg_zero, Real.rpow_zero, mul_one]
    nlinarith
  
  rcases lt_or_ge ((1 - q) * st) 2 with hLsmall | hL2
  · have htar : (1 : ℝ) / 3 ≤ (1 + (1 - q) * st) ^ (-q) :=
      one_third_le_target hq0 hq1 hLsmall
    have hKbb : (0 : ℝ) ≤ max 1 (2 * C₂) * max 1 (2 * C₂) :=
      mul_nonneg (by linarith) (by linarith)
    have hKbz : (0 : ℝ) ≤ max 1 (2 * C₂) * max 1 C₁ :=
      mul_nonneg (by linarith) (by linarith)
    have hC0 : (0 : ℝ) < 3 * (max 1 C₁ + max 1 (2 * C₂ * (max a₀ 3 + 1))
        + 2 * (max 1 (2 * C₂) * max 1 (2 * C₂)) + max 1 (2 * C₂) * max 1 C₁) := by
      linarith
    linarith [mul_le_mul_of_nonneg_left htar hC0.le, hjensen]
  
  have h1q : (0 : ℝ) < 1 - q := by
    rcases le_or_gt (1 - q) 0 with h | h
    · exact absurd hL2 (by nlinarith [mul_nonneg (neg_nonneg.2 h) hst0])
    · exact h
  have hq1' : q < 1 := by linarith
  have hL0 : (0 : ℝ) < (1 - q) * st := by linarith
  have hA₀3 : (3 : ℝ) ≤ max a₀ 3 := le_max_right _ _
  have hA₀a : a₀ ≤ max a₀ 3 := le_max_left _ _
  have hA₀st : max a₀ 3 ≤ st := by
    rw [hstdef]
    refine (Real.le_sqrt (by linarith) (Nat.cast_nonneg t)).2 ?_
    have h1 : max a₀ 3 ≤ ((⌈max a₀ 3⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈max a₀ 3⌉₊ ^ 2 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hT2
    push_cast at h2
    have h3 : (0 : ℝ) ≤ max a₀ 3 := by linarith
    nlinarith [h1, h2, h3]
  have hst3 : (3 : ℝ) ≤ st := le_trans hA₀3 hA₀st
  have hsts : st ^ 2 = (t : ℝ) := Real.sq_sqrt (Nat.cast_nonneg t)
  have hn₀st : (n₀ : ℝ) ≤ (t : ℝ) / 2 := by
    have h : ((2 * n₀ : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hT1
    push_cast at h
    linarith
  
  set j₀ : ℕ := ⌈max a₀ 3 * (1 - q)⌉₊ with hj₀def
  set KK : ℕ := j₀ + ⌈(1 - q) * st⌉₊ with hKKdef
  set lev : ℕ → ℝ := fun j => (j : ℝ) / (1 - q) with hlevdef
  have hlev0 : ∀ j : ℕ, 0 ≤ lev j := fun j => div_nonneg (Nat.cast_nonneg j) h1q.le
  have hlevmul : ∀ j : ℕ, lev j * (1 - q) = (j : ℝ) := fun j => div_mul_cancel₀ _ h1q.ne'
  have hj₀ge : max a₀ 3 * (1 - q) ≤ (j₀ : ℝ) := Nat.le_ceil _
  have hA₀0 : (0 : ℝ) ≤ max a₀ 3 := by linarith
  have hj₀lt : ((j₀ : ℕ) : ℝ) ≤ max a₀ 3 * (1 - q) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hA₀0 h1q.le)).le
  have hj₀one : ((j₀ : ℕ) : ℝ) ≤ max a₀ 3 + 1 := by
    have h := mul_le_mul_of_nonneg_left (show 1 - q ≤ 1 by linarith) hA₀0
    rw [mul_one] at h
    linarith
  have hKlt : ((KK : ℕ) : ℝ) ≤ ((j₀ : ℕ) : ℝ) + ((1 - q) * st + 1) := by
    rw [hKKdef]
    push_cast
    linarith [(Nat.ceil_lt_add_one hL0.le).le]
  have hKge : (1 - q) * st ≤ ((KK : ℕ) : ℝ) := by
    rw [hKKdef]
    push_cast
    linarith [Nat.le_ceil ((1 - q) * st), Nat.cast_nonneg (α := ℝ) j₀]
  have hlevK : ∀ j : ℕ, j ≤ KK → lev j ≤ 3 * st := fun j hj =>
    level_le_three_sqrt h1q hA₀st hL2 hj₀lt hKlt (by exact_mod_cast hj)
  have hrhalf : ∀ j : ℕ, j ≤ KK → ((⌈lev j / 4⌉₊ : ℕ) : ℝ) ≤ (t : ℝ) / 2 := fun j hj =>
    start_le_half (hlev0 j) (hlevK j hj) hst3 hsts
      (Nat.ceil_lt_add_one (by linarith [hlev0 j])).le
  have hrtwo : ∀ j : ℕ, j ≤ KK → 2 * ⌈lev j / 4⌉₊ ≤ t := by
    intro j hj
    have hc : ((2 * ⌈lev j / 4⌉₊ : ℕ) : ℝ) ≤ (t : ℝ) := by
      push_cast
      linarith [hrhalf j hj]
    exact_mod_cast hc
  have hrn : ∀ j : ℕ, j ≤ KK → ⌈lev j / 4⌉₊ ≤ t := by
    intro j hj
    have hc : ((⌈lev j / 4⌉₊ : ℕ) : ℝ) ≤ (t : ℝ) := by
      linarith [hrhalf j hj, Nat.cast_nonneg (α := ℝ) t]
    exact_mod_cast hc
  have hn₀K : ∀ j : ℕ, j ≤ KK → n₀ ≤ t - ⌈lev j / 4⌉₊ := by
    intro j hj
    refine Nat.le_sub_of_add_le ?_
    have hc : ((n₀ + ⌈lev j / 4⌉₊ : ℕ) : ℝ) ≤ (t : ℝ) := by
      push_cast
      linarith [hrhalf j hj, hn₀st]
    exact_mod_cast hc
  have ha₀lev : ∀ j : ℕ, j₀ ≤ j → a₀ ≤ lev j := by
    intro j hj
    have h2 : ((j₀ : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    rw [hlevdef, le_div_iff₀ h1q]
    linarith [mul_le_mul_of_nonneg_right hA₀a h1q.le, hj₀ge, h2]
  
  obtain ⟨RR, hRR⟩ : ∃ RR : ℕ → Ω → ℝ, RR = fun j =>
      Rst (Gset (lev j)) := ⟨_, rfl⟩
  have hR0 : ∀ (j : ℕ) (ω : Ω), 0 ≤ RR j ω := by
    rw [hRR]; exact fun j ω => hR0' _ ω
  have hRi : ∀ j : ℕ, Integrable (RR j) ν := by
    rw [hRR]
    exact fun j => hRi' _ (fun h => Gmeas (lev j) h) (Gunc (lev j))
  have hRmean0 : ∀ j : ℕ, (0 : ℝ) ≤ ∫ ω, RR j ω ∂ν := fun j => integral_nonneg (hR0 j)
  have hRle : ∀ j : ℕ, j₀ ≤ j → j ≤ KK →
      (∫ ω, RR j ω ∂ν) ≤ 2 * C₂ * (lev j) / st := by
    intro j hj1 hj2
    have hb := Gint (lev j) (ha₀lev j hj1)
      (hrtwo j hj2) (hn₀K j hj2)
    rw [hRR]
    refine le_trans hb ?_
    have hmin := min_one_div_sqrt_sub_le (hlev0 j) (by linarith : (0 : ℝ) < st) hsts
      (hrhalf j hj2)
    have h2 : C₂ * min 1 (lev j / Real.sqrt ((t : ℝ) - ((⌈lev j / 4⌉₊ : ℕ) : ℝ)))
        ≤ C₂ * (2 * lev j / st) := mul_le_mul_of_nonneg_left hmin hC₂.le
    calc C₂ * min 1 (lev j / Real.sqrt ((t : ℝ) - ((⌈lev j / 4⌉₊ : ℕ) : ℝ)))
        ≤ C₂ * (2 * lev j / st) := h2
      _ = 2 * C₂ * lev j / st := by ring
  
  choose B hBsub hBmeas hBmeasure using fun j : ℕ => exists_measurable_superset ν
    {ω | ∃ h ∈ win, ω ∉ Gset (lev j) h}
  have hBreal : ∀ j : ℕ, ν.real (B j)
      = ν.real {ω | ∃ h ∈ win,
        ω ∉ Gset (lev j) h} := by
    intro j
    rw [measureReal_def, measureReal_def, hBmeasure j]
  
  have hpt : ∀ ω, ZZ ω ≤ RR j₀ ω
      + (∑ j ∈ Finset.Ico j₀ KK,
          Set.indicator (B j) (fun _ => (1 : ℝ)) ω * RR (j + 1) ω)
      + Set.indicator (B KK) (fun _ => (1 : ℝ)) ω * ZZ ω := by
    intro ω
    rw [hZZ, hRR]
    refine le_trans (hdec (fun j => Gset (lev j)) ω j₀ KK (Nat.le_add_right _ _)) ?_
    have hstep : ∀ (j : ℕ) (u : ℝ), 0 ≤ u →
        Set.indicator {ω | ∃ h ∈ win,
            ω ∉ Gset (lev j) h}
            (fun _ => (1 : ℝ)) ω * u
          ≤ Set.indicator (B j) (fun _ => (1 : ℝ)) ω * u := by
      intro j u hu
      refine mul_le_mul_of_nonneg_right ?_ hu
      by_cases hm : ω ∈ {ω | ∃ h ∈ win,
          ω ∉ Gset (lev j) h}
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hBsub j hm)]
      · rw [Set.indicator_of_notMem hm]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
    have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.Ico j₀ KK) =>
      hstep j _ (by simpa [hRR] using hR0 (j + 1) ω))
    have htail := hstep KK _ (by simpa [hZZ] using hZ0 ω)
    linarith
  have hmain := integral_rpow_le_of_decomposition hZ0 hR0 hZi hRi hBmeas hq0' hq1' j₀ KK hpt
  
  have hpow : ∀ e u v : ℝ, 0 ≤ e → e ≤ 1 → 0 ≤ u → u ≤ v → 0 < v → u ^ e ≤ max 1 v :=
    fun e u v he0 he1 hu huv hv =>
      le_trans (Real.rpow_le_rpow hu huv he0) (rpow_le_max_one hv he0 he1)
  have hdiv : ∀ u : ℝ, 0 ≤ u → (u / ((1 - q) * st)) ^ q
      = u ^ q * ((1 - q) * st) ^ (-q) := by
    intro u hu
    rw [div_eq_mul_inv, Real.mul_rpow hu (inv_nonneg.2 hL0.le), Real.inv_rpow hL0.le,
      ← Real.rpow_neg hL0.le]
  have hM0 : (0 : ℝ) ≤ ((1 - q) * st) ^ (-q) := Real.rpow_nonneg hL0.le _
  
  have hfirst : (∫ ω, RR j₀ ω ∂ν) ^ q
      ≤ max 1 (2 * C₂ * (max a₀ 3 + 1)) * ((1 - q) * st) ^ (-q) := by
    have h1 : (∫ ω, RR j₀ ω ∂ν) ≤ (2 * C₂ * (j₀ : ℝ)) / ((1 - q) * st) := by
      have h := hRle j₀ le_rfl (Nat.le_add_right _ _)
      rw [hlevdef] at h
      calc (∫ ω, RR j₀ ω ∂ν) ≤ 2 * C₂ * ((j₀ : ℝ) / (1 - q)) / st := h
        _ = (2 * C₂ * (j₀ : ℝ)) / ((1 - q) * st) := by field_simp
    have h2 : (∫ ω, RR j₀ ω ∂ν) ^ q ≤ ((2 * C₂ * (j₀ : ℝ)) / ((1 - q) * st)) ^ q :=
      Real.rpow_le_rpow (hRmean0 j₀) h1 hq0
    rw [hdiv _ (by positivity)] at h2
    refine le_trans h2 (mul_le_mul_of_nonneg_right ?_ hM0)
    have hC2' : (0 : ℝ) ≤ 2 * C₂ := by linarith
    have hvpos : (0 : ℝ) < 2 * C₂ * (max a₀ 3 + 1) :=
      mul_pos (by linarith) (by linarith)
    exact hpow q _ _ hq0 hq1 (by positivity) (mul_le_mul_of_nonneg_left hj₀one hC2') hvpos
  
  have hbadpow : ∀ j : ℕ, j₀ ≤ j →
      ν.real (B j) ^ (1 - q) ≤ max 1 (2 * C₂) * Real.exp (-2 * (j : ℝ)) := by
    intro j hj
    have h0 : (0 : ℝ) ≤ ν.real (B j) := measureReal_nonneg
    have h1 : ν.real (B j) ≤ C₂ * Real.exp (-(2 * lev j)) := by
      rw [hBreal j]
      exact Gbad (lev j) (ha₀lev j hj)
    have h2 : ν.real (B j) ^ (1 - q) ≤ (C₂ * Real.exp (-(2 * lev j))) ^ (1 - q) :=
      Real.rpow_le_rpow h0 h1 (by linarith)
    have h3 : (C₂ * Real.exp (-(2 * lev j))) ^ (1 - q)
        = C₂ ^ (1 - q) * Real.exp (-2 * (j : ℝ)) := by
      rw [Real.mul_rpow hC₂.le (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2
      rw [← hlevmul j]
      ring
    have h4 : C₂ ^ (1 - q) ≤ max 1 (2 * C₂) :=
      hpow (1 - q) C₂ (2 * C₂) h1q.le (by linarith) hC₂.le (by linarith) (by linarith)
    rw [h3] at h2
    exact le_trans h2 (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le)
  have hstepbd : ∀ j : ℕ, j₀ ≤ j → j < KK → (∫ ω, RR (j + 1) ω ∂ν) ^ q
      ≤ max 1 (2 * C₂) * (((j : ℝ) + 1) ^ q * ((1 - q) * st) ^ (-q)) := by
    intro j hj1 hj2
    have h1 : (∫ ω, RR (j + 1) ω ∂ν) ≤ (2 * C₂ * ((j : ℝ) + 1)) / ((1 - q) * st) := by
      have h := hRle (j + 1) (by omega) (by omega)
      rw [hlevdef] at h
      push_cast at h
      calc (∫ ω, RR (j + 1) ω ∂ν) ≤ 2 * C₂ * (((j : ℝ) + 1) / (1 - q)) / st := h
        _ = (2 * C₂ * ((j : ℝ) + 1)) / ((1 - q) * st) := by field_simp
    have h2 : (∫ ω, RR (j + 1) ω ∂ν) ^ q
        ≤ ((2 * C₂ * ((j : ℝ) + 1)) / ((1 - q) * st)) ^ q :=
      Real.rpow_le_rpow (hRmean0 (j + 1)) h1 hq0
    rw [hdiv _ (by positivity), Real.mul_rpow (by positivity) (by positivity)] at h2
    refine le_trans h2 ?_
    have hk : (2 * C₂) ^ q ≤ max 1 (2 * C₂) :=
      rpow_le_max_one (by linarith) hq0 hq1
    have hp1 : (0 : ℝ) ≤ ((j : ℝ) + 1) ^ q := Real.rpow_nonneg (by positivity) _
    calc (2 * C₂) ^ q * ((j : ℝ) + 1) ^ q * ((1 - q) * st) ^ (-q)
        = (2 * C₂) ^ q * (((j : ℝ) + 1) ^ q * ((1 - q) * st) ^ (-q)) := by ring
      _ ≤ max 1 (2 * C₂) * (((j : ℝ) + 1) ^ q * ((1 - q) * st) ^ (-q)) :=
          mul_le_mul_of_nonneg_right hk (mul_nonneg hp1 hM0)
  have hKbb0 : (0 : ℝ)
      ≤ max 1 (2 * C₂) * max 1 (2 * C₂) * ((1 - q) * st) ^ (-q) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hM0
  have hsumbd : (∑ j ∈ Finset.Ico j₀ KK, ν.real (B j) ^ (1 - q) * (∫ ω, RR (j + 1) ω ∂ν) ^ q)
      ≤ 2 * (max 1 (2 * C₂) * max 1 (2 * C₂) * ((1 - q) * st) ^ (-q)) := by
    have hterm : ∀ j ∈ Finset.Ico j₀ KK,
        ν.real (B j) ^ (1 - q) * (∫ ω, RR (j + 1) ω ∂ν) ^ q
          ≤ (max 1 (2 * C₂) * max 1 (2 * C₂) * ((1 - q) * st) ^ (-q))
              * (Real.exp (-2 * (j : ℝ)) * ((j : ℝ) + 1) ^ q) := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
      have hA := hbadpow j hj1
      have hB := hstepbd j hj1 hj2
      have h0 : (0 : ℝ) ≤ ν.real (B j) ^ (1 - q) := Real.rpow_nonneg measureReal_nonneg _
      have h1 : (0 : ℝ) ≤ (∫ ω, RR (j + 1) ω ∂ν) ^ q :=
        Real.rpow_nonneg (hRmean0 (j + 1)) _
      have hprod := mul_le_mul hA hB h1 (by positivity)
      calc ν.real (B j) ^ (1 - q) * (∫ ω, RR (j + 1) ω ∂ν) ^ q
          ≤ (max 1 (2 * C₂) * Real.exp (-2 * (j : ℝ)))
              * (max 1 (2 * C₂) * (((j : ℝ) + 1) ^ q * ((1 - q) * st) ^ (-q))) := hprod
        _ = (max 1 (2 * C₂) * max 1 (2 * C₂) * ((1 - q) * st) ^ (-q))
              * (Real.exp (-2 * (j : ℝ)) * ((j : ℝ) + 1) ^ q) := by ring
    have h1 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at h1
    have h2 := sum_exp_mul_rpow_le hq1 (Finset.Ico j₀ KK)
    refine le_trans h1 ?_
    have h3 := mul_le_mul_of_nonneg_left h2 hKbb0
    linarith
  
  have htailbd : ν.real (B KK) ^ (1 - q) * (∫ ω, ZZ ω ∂ν) ^ q
      ≤ max 1 (2 * C₂) * max 1 C₁ * ((1 - q) * st) ^ (-q) := by
    have hA : ν.real (B KK) ^ (1 - q) ≤ max 1 (2 * C₂) * Real.exp (-2 * (KK : ℝ)) :=
      hbadpow KK (Nat.le_add_right _ _)
    have hexp : Real.exp (-2 * (KK : ℝ)) ≤ ((1 - q) * st) ^ (-q) := by
      refine le_trans (Real.exp_le_exp.2 ?_) (exp_neg_two_mul_le_rpow_neg hL2 hq1)
      linarith [hKge]
    have h0 : (0 : ℝ) ≤ ν.real (B KK) ^ (1 - q) := Real.rpow_nonneg measureReal_nonneg _
    have h1 : (0 : ℝ) ≤ (∫ ω, ZZ ω ∂ν) ^ q := Real.rpow_nonneg hZmean0 _
    have hprod := mul_le_mul hA hZpow h1 (by positivity)
    calc ν.real (B KK) ^ (1 - q) * (∫ ω, ZZ ω ∂ν) ^ q
        ≤ max 1 (2 * C₂) * Real.exp (-2 * (KK : ℝ)) * max 1 C₁ := hprod
      _ ≤ max 1 (2 * C₂) * ((1 - q) * st) ^ (-q) * max 1 C₁ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp (by linarith)) (by linarith)
      _ = max 1 (2 * C₂) * max 1 C₁ * ((1 - q) * st) ^ (-q) := by ring
  
  have hMtar : ((1 - q) * st) ^ (-q) ≤ 3 / 2 * (1 + (1 - q) * st) ^ (-q) :=
    rpow_neg_le_target hL2 hq0 hq1
  have htar0 : (0 : ℝ) ≤ (1 + (1 - q) * st) ^ (-q) :=
    Real.rpow_nonneg (by linarith) _
  have hKbb : (0 : ℝ) ≤ max 1 (2 * C₂) * max 1 (2 * C₂) :=
    mul_nonneg (by linarith) (by linarith)
  have hKbz : (0 : ℝ) ≤ max 1 (2 * C₂) * max 1 C₁ :=
    mul_nonneg (by linarith) (by linarith)
  have hX0 : (0 : ℝ) ≤ max 1 (2 * C₂ * (max a₀ 3 + 1))
      + 2 * (max 1 (2 * C₂) * max 1 (2 * C₂)) + max 1 (2 * C₂) * max 1 C₁ := by
    linarith
  calc (∫ ω, ZZ ω ^ q ∂ν)
      ≤ (∫ ω, RR j₀ ω ∂ν) ^ q
        + (∑ j ∈ Finset.Ico j₀ KK, ν.real (B j) ^ (1 - q) * (∫ ω, RR (j + 1) ω ∂ν) ^ q)
        + ν.real (B KK) ^ (1 - q) * (∫ ω, ZZ ω ∂ν) ^ q := hmain
    _ ≤ (max 1 (2 * C₂ * (max a₀ 3 + 1))
          + 2 * (max 1 (2 * C₂) * max 1 (2 * C₂)) + max 1 (2 * C₂) * max 1 C₁)
        * ((1 - q) * st) ^ (-q) := by linarith [hfirst, hsumbd, htailbd]
    _ ≤ (max 1 (2 * C₂ * (max a₀ 3 + 1))
          + 2 * (max 1 (2 * C₂) * max 1 (2 * C₂)) + max 1 (2 * C₂) * max 1 C₁)
        * (3 / 2 * (1 + (1 - q) * st) ^ (-q)) := mul_le_mul_of_nonneg_left hMtar hX0
    _ = (3 / 2 * (max 1 (2 * C₂ * (max a₀ 3 + 1))
          + 2 * (max 1 (2 * C₂) * max 1 (2 * C₂)) + max 1 (2 * C₂) * max 1 C₁))
        * (1 + (1 - q) * st) ^ (-q) := by ring
    _ ≤ 3 * (max 1 C₁ + max 1 (2 * C₂ * (max a₀ 3 + 1))
          + 2 * (max 1 (2 * C₂) * max 1 (2 * C₂)) + max 1 (2 * C₂) * max 1 C₁)
        * (1 + (1 - q) * st) ^ (-q) :=
        mul_le_mul_of_nonneg_right (by linarith) htar0

theorem integral_rpow_le_of_goodFamily {Y : ℕ → Ω → ℂ} {ν : Measure Ω}
    (hY : IsSteinhausPrimeValues Y ν) {x σ q : ℝ} {t n₀ : ℕ} {a₀ C₁ C₂ : ℝ}
    (hx2 : (2 : ℝ) ≤ x) (hxgt1 : (1 : ℝ) < x) (_hσ0 : 0 ≤ σ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hZmean : (∫ ω, chaosUnitShift
        (fun ω => compMultExtension fun p => Y p ω) x σ ω ∂ν) ≤ C₁)
    (hT1 : 2 * n₀ ≤ t) (hT2 : ⌈max a₀ 3⌉₊ ^ 2 ≤ t)
    (G : GoodFamily Y ν x σ t n₀ a₀ C₂) :
    (∫ ω, chaosUnitShift
        (fun ω => compMultExtension fun p => Y p ω) x σ ω ^ q ∂ν)
      ≤ 3 * (max 1 C₁ + max 1 (2 * C₂ * (max a₀ 3 + 1))
          + 2 * (max 1 (2 * C₂) * max 1 (2 * C₂)) + max 1 (2 * C₂) * max 1 C₁)
        * (1 + (1 - q) * Real.sqrt (t : ℝ)) ^ (-q) := by
  haveI := hY.isProbabilityMeasure
  exact integral_rpow_le_of_goodSets
    (Z := chaosUnitShift (fun ω => compMultExtension fun p => Y p ω) x σ)
    (Rst := fun S => restrictedChaosUnitShift
      (fun ω => compMultExtension fun p => Y p ω) x σ S)
    (win := Set.Ico (0 : ℝ) 1)
    (fun ω => chaosUnitShift_nonneg hx2 ω)
    (integrable_chaosUnitShift hY x σ (by linarith))
    (fun S ω => restrictedChaosUnitShift_nonneg hxgt1 σ S ω)
    (fun S hm hu => integrable_restrictedChaosUnitShift hY x σ (by linarith) S hm hu)
    (fun S ω r m hrm => chaosUnitShift_le_decomposition hxgt1 σ S ω r m hrm)
    hq0 hq1 hC₁ hC₂ hZmean hT1 hT2
    G.set G.measurableSet G.measurableSet_uncurry G.measure_bad_le G.integral_restricted_le

theorem exists_const_integral_chaosUnitShift_rpow_le (E₀ : ℝ) (hE₀ : 0 ≤ E₀) :
    ∃ (D : ℕ) (x₀ C : ℝ), 0 < C ∧
      ∀ (Y : ℕ → Ω → ℂ) (ν : Measure Ω), IsSteinhausPrimeValues Y ν →
        ∀ x σ η q : ℝ, x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
          |σ| * Real.log x ≤ η → 0 ≤ q → q ≤ 1 →
          (∫ ω, chaosUnitShift
              (fun ω => compMultExtension fun p => Y p ω) x σ ω ^ q ∂ν)
            ≤ C * (1 + (1 - q) * Real.sqrt (harperBlockCount D x : ℝ)) ^ (-q) := by
  obtain ⟨D, n₀, x₁, a₀, C₂, -, hC₂, H₂⟩ :=
    exists_const_harperGood_bounds_of_scale (Ω := Ω) E₀ hE₀
  obtain ⟨C₁, hC₁, H₁⟩ := exists_const_integral_chaosUnitShift_le
  obtain ⟨x₂, hx₂⟩ :=
    exists_harperThreshold_of_blockCount D (max (2 * n₀) (⌈max a₀ 3⌉₊ ^ 2))
  refine ⟨D, max (max x₁ x₂) 2,
    3 * (max 1 C₁ + max 1 (2 * C₂ * (max a₀ 3 + 1))
      + 2 * (max 1 (2 * C₂) * max 1 (2 * C₂)) + max 1 (2 * C₂) * max 1 C₁),
    by positivity, ?_⟩
  intro Y ν hY x σ η q hx hσ0 hη0 hηE hσ hq0 hq1
  have hxa : max x₁ x₂ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hxa
  obtain ⟨hxgt1, hDlog, hcount⟩ := hx₂ x (le_trans (le_max_right _ _) hxa)
  exact integral_rpow_le_of_goodFamily hY hx2 hxgt1 hσ0 hq0 hq1 hC₁ hC₂
    (H₁ Ω Y ν hY x σ hx2 hσ0)
    (le_trans (le_max_left _ _) hcount) (le_trans (le_max_right _ _) hcount)
    { set := fun a => harperGoodSlope Y (blockSlopeOf E₀ 125) D x σ a
      measurableSet := fun a h => measurableSet_harperGoodSlope hY _ D x σ a h
      measurableSet_uncurry := fun a =>
        measurableSet_harperGoodSlope_uncurry hY _ D x σ a
      measure_bad_le := fun a ha =>
        (H₂ Y ν hY x σ η a hxx₁ hσ0 hη0 hηE hσ ha).1
      integral_restricted_le := fun a ha h2 h3 =>
        (H₂ Y ν hY x σ η a hxx₁ hσ0 hη0 hηE hσ ha).2 (by omega) h3 }

theorem exists_const_integral_chaosUnit_rpow_le :
    ∃ (D : ℕ) (x₀ C : ℝ), 0 < C ∧
      ∀ (Y : ℕ → Ω → ℂ) (ν : Measure Ω), IsSteinhausPrimeValues Y ν →
        ∀ x q : ℝ, x₀ ≤ x → 0 ≤ q → q ≤ 1 →
          (∫ ω, chaosUnit (fun ω => compMultExtension fun p => Y p ω) x ω ^ q ∂ν)
            ≤ C * (1 + (1 - q) * Real.sqrt (harperBlockCount D x : ℝ)) ^ (-q) := by
  obtain ⟨D, x₀, C, hC, H⟩ :=
    exists_const_integral_chaosUnitShift_rpow_le (Ω := Ω) 0 le_rfl
  refine ⟨D, x₀, C, hC, ?_⟩
  intro Y ν hY x q hx hq0 hq1
  have hz : |(0 : ℝ)| * Real.log x ≤ 0 := by simp
  have h := H Y ν hY x 0 0 q hx le_rfl le_rfl le_rfl hz hq0 hq1
  have heq : ∀ ω, chaosUnitShift
      (fun ω => compMultExtension fun p => Y p ω) x 0 ω
      = chaosUnit (fun ω => compMultExtension fun p => Y p ω) x ω :=
    fun ω => chaosUnitShift_zero _ _ _
  simp_rw [heq] at h
  exact h

noncomputable def chaosUnitShiftRpowConst (C₁ C₂ a₀ : ℝ) : ℝ :=
  3 * (max 1 C₁ + max 1 (2 * C₂ * (max a₀ 3 + 1))
    + 2 * (max 1 (2 * C₂) * max 1 (2 * C₂)) + max 1 (2 * C₂) * max 1 C₁)

theorem le_const_integral_chaosUnitShift_rpow_of_good {D n₀ : ℕ} {a₀ C₂ C₁ : ℝ}
    (hC₂ : 0 < C₂) (hC₁ : 0 < C₁)
    (H₂ :
      ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
      ∀ (Y : ℕ → Ω → ℂ) (ν : Measure Ω), IsSteinhausPrimeValues Y ν →
        ∀ (x δ η a : ℝ) (t : ℕ), t = harperBlockCount D x - d →
          x₀ ≤ x → 0 ≤ δ → 0 ≤ η → η ≤ E₀ →
          |δ| * Real.log x ≤ η → a₀ ≤ a →
          ν.real {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1,
              ω ∉ harperGoodRange Y (blockSlope 125) D x δ a t h}
              ≤ C₂ * Real.exp (-(2 * a)) ∧
            (⌈a / 4⌉₊ ≤ harperBlockCount D x → 2 * d ≤ harperBlockCount D x - ⌈a / 4⌉₊ →
              n₀ ≤ harperBlockCount D x - ⌈a / 4⌉₊ - d →
              (∫ ω, restrictedChaosUnitShift
                  (fun ω => compMultExtension fun p => Y p ω) x δ
                  (harperGoodRange Y (blockSlope 125) D x δ a t) ω ∂ν)
                ≤ C₂ * min 1 (a / Real.sqrt ((t : ℝ) - ⌈a / 4⌉₊))))
    (H₁ :
      ∀ (Y : ℕ → Ω → ℂ) (ν : Measure Ω),
      IsSteinhausPrimeValues Y ν → ∀ x σ : ℝ, 2 ≤ x → 0 ≤ σ →
        (∫ ω, chaosUnitShift (fun ω => compMultExtension fun p => Y p ω) x σ ω ∂ν)
          ≤ C₁) :
    ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
    ∀ (Y : ℕ → Ω → ℂ) (ν : Measure Ω), IsSteinhausPrimeValues Y ν →
      ∀ x σ η q : ℝ, x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
        |σ| * Real.log x ≤ η → 0 ≤ q → q ≤ 1 →
        (∫ ω, chaosUnitShift
            (fun ω => compMultExtension fun p => Y p ω) x σ ω ^ q ∂ν)
          ≤ chaosUnitShiftRpowConst C₁ C₂ a₀
              * (1 + (1 - q) * Real.sqrt ((harperBlockCount D x - d : ℕ) : ℝ)) ^ (-q) := by
  intro d E₀ hE₀ hEd
  obtain ⟨x₁, H₂⟩ := H₂ d E₀ hE₀ hEd
  obtain ⟨x₂, hx₂⟩ :=
    exists_harperThreshold_of_blockCount D
      (max (max (2 * n₀ + d) (⌈max a₀ 3⌉₊ ^ 2 + d)) (4 * d))
  refine ⟨max (max x₁ x₂) 2, ?_⟩
  intro Y ν hY x σ η q hx hσ0 hη0 hηE hσ hq0 hq1
  have hxa : max x₁ x₂ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hxa
  obtain ⟨hxgt1, hDlog, hcount⟩ := hx₂ x (le_trans (le_max_right _ _) hxa)
  have hdd : 4 * d ≤ harperBlockCount D x := le_trans (le_max_right _ _) hcount
  have hcl : max (2 * n₀ + d) (⌈max a₀ 3⌉₊ ^ 2 + d) ≤ harperBlockCount D x :=
    le_trans (le_max_left _ _) hcount
  have hcl1 : 2 * n₀ + d ≤ harperBlockCount D x := le_trans (le_max_left _ _) hcl
  have hcl2 : ⌈max a₀ 3⌉₊ ^ 2 + d ≤ harperBlockCount D x :=
    le_trans (le_max_right _ _) hcl
  exact integral_rpow_le_of_goodFamily hY hx2 hxgt1 hσ0 hq0 hq1 hC₁ hC₂
    (H₁ Y ν hY x σ hx2 hσ0)
    (Nat.le_sub_of_add_le hcl1) (Nat.le_sub_of_add_le hcl2)
    { set := fun a =>
        harperGoodRange Y (blockSlope 125) D x σ a (harperBlockCount D x - d)
      measurableSet := fun a h => measurableSet_harperGoodRange hY _ D x σ a _ h
      measurableSet_uncurry := fun a =>
        measurableSet_harperGoodRange_uncurry hY _ D x σ a _
      measure_bad_le := fun a ha =>
        (H₂ Y ν hY x σ η a _ rfl hxx₁ hσ0 hη0 hηE hσ ha).1
      integral_restricted_le := fun a ha h2 h3 =>
        (H₂ Y ν hY x σ η a _ rfl hxx₁ hσ0 hη0 hηE hσ ha).2
          (by omega) (by omega) (by omega) }

set_option maxHeartbeats 400000 in

theorem exists_const_integral_chaosUnitShift_rpow_le_of_top :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧
      ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
      ∀ (Y : ℕ → Ω → ℂ) (ν : Measure Ω), IsSteinhausPrimeValues Y ν →
        ∀ x σ η q : ℝ, x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
          |σ| * Real.log x ≤ η → 0 ≤ q → q ≤ 1 →
          (∫ ω, chaosUnitShift
              (fun ω => compMultExtension fun p => Y p ω) x σ ω ^ q ∂ν)
            ≤ C * (1 + (1 - q) * Real.sqrt ((harperBlockCount D x - d : ℕ) : ℝ)) ^ (-q) := by
  obtain ⟨D, n₀, a₀, C₂, -, hC₂, H₂⟩ :=
    exists_const_harperGood_bounds_of_top (Ω := Ω)
  obtain ⟨C₁, hC₁, H₁⟩ := exists_const_integral_chaosUnitShift_le
  refine ⟨D, chaosUnitShiftRpowConst C₁ C₂ a₀, ?_,
    le_const_integral_chaosUnitShift_rpow_of_good hC₂ hC₁ H₂ (H₁ Ω)⟩
  rw [chaosUnitShiftRpowConst]
  positivity

end RMF
end HarperUnit118

/- Source: RMF.Probability.RademacherBarrier -/
section HarperUnit119
open MeasureTheory ProbabilityTheory

namespace RMF

lemma barrier_upper_exponent_two_le {a τ A b C₁ : ℝ} (hale : a ≤ τ + C₁) :
    τ + (a - 2 * (A + τ + b)) ≤ C₁ - 2 * A - 2 * b := by
  linarith only [hale]

lemma barrier_lower_exponent_two_le {a τ A b C₁ : ℝ} (hC₁ : 1 ≤ C₁) (hτ8 : 8 * C₁ ≤ τ)
    (hale : a ≤ τ + C₁) (hA : A ≤ 4 * τ) (hb : b ≤ τ) :
    τ + (a - 2 * (20 * τ - 4 * a)) ≤ C₁ - 2 * A - 2 * b := by
  linarith only [hC₁, hτ8, hale, hA, hb]

theorem IsRademacherRMF.exists_const_measureReal_index_le_of_le_signed {Ω : Type*}
    [MeasurableSpace Ω] (Δ : ℝ) (hΔ : 1 ≤ Δ) :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
      ∀ (ϑ A b c δ h₀ w : ℝ) (j : ℕ), 1 ≤ ϑ → 0 ≤ A → 0 ≤ b → 20 ≤ c → -(1 / 12) ≤ δ →
        (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ))) ≤ (j : ℝ) + Δ →
        (j : ℝ) - Δ ≤ ∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ)) →
        (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ)) * Real.log p)
            ≤ Real.exp 2 * Real.exp ((j : ℝ) + ϑ) + Δ →
        C ≤ (j : ℝ) → A ≤ 4 * (j : ℝ) → b ≤ (j : ℝ) →
        Real.exp (-((j : ℝ) + ϑ)) ≤ w →
          μ.real {ω | ∃ h ∈ Set.Ico h₀ (h₀ + w),
              Real.log ‖randomEulerProductIco f (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1)
                  (heightLine (1 / 2 + δ) h) ω‖
                ∉ Set.Icc (-A - c * (j : ℝ)) (A + (j : ℝ) + b)}
            ≤ C * w * Real.exp ϑ * Real.exp (-(2 * A)) * Real.exp (-(2 * b)) := by
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = Δ + 40 := ⟨_, rfl⟩
  have hΛ1 : (1 : ℝ) ≤ Λ := by rw [hΛdef]; linarith
  obtain ⟨Cu, hCu, Hu⟩ := IsRademacherRMF.exists_measure_exists_gt_le
    (Ω := Ω) (σ₀ := 5 / 12) (Λ := Λ) (by norm_num) hΛ1
  obtain ⟨Cl, hCl, Hl⟩ := IsRademacherRMF.exists_measure_exists_lt_le
    (Ω := Ω) (σ₀ := 5 / 12) (Λ := Λ) (by norm_num) hΛ1
  refine ⟨max (8 * Δ) (2 * (Cu + Cl) * Real.exp Δ), ?_, ?_⟩
  · exact lt_of_lt_of_le (by linarith : (0 : ℝ) < 8 * Δ) (le_max_left _ _)
  intro f μ hf ϑ A b c δ h₀ w j hϑ hA0 hb0 hc hδ0 hupA hlowA hP hτC hA hb hw
  have hδσ : (5 : ℝ) / 12 ≤ 1 / 2 + δ := by linarith
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  have hf : IsRademacherRMF (fun ω => squarefreeExtension fun p => X p ω) μ := hX.isRademacherRMF
  haveI := hX.isProbabilityMeasure
  set τ := (j : ℝ) with hτdef
  have hτ8 : 8 * Δ ≤ τ := le_trans (le_max_left _ _) hτC
  have hτ0 : (0 : ℝ) < τ := by linarith
  set a := ∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
    (p : ℝ) ^ (-2 * (1 / 2 + δ)) with hadef
  clear_value τ a
  have hale : a ≤ τ + Δ := by linarith
  have hage : τ - Δ ≤ a := by linarith
  have ha1 : (1 : ℝ) ≤ a := by linarith
  
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = Real.exp (-(τ + ϑ)) := ⟨_, rfl⟩
  have hρ0 : (0 : ℝ) < ρ := by rw [hρdef]; exact Real.exp_pos _
  have hρinv : Real.exp (τ + ϑ) * ρ = 1 := by
    rw [hρdef, ← Real.exp_add]
    simp
  
  have hw0 : (0 : ℝ) < w := lt_of_lt_of_le (Real.exp_pos _) hw
  have hwE : (1 : ℝ) ≤ w * Real.exp (τ + ϑ) := by
    have h := mul_le_mul_of_nonneg_right hw (Real.exp_pos (τ + ϑ)).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈w * Real.exp (τ + ϑ)⌉₊ := ⟨_, rfl⟩
  have hNge : w * Real.exp (τ + ϑ) ≤ (N : ℝ) := by rw [hNdef]; exact Nat.le_ceil _
  have hNle : (N : ℝ) ≤ 2 * (w * Real.exp (τ + ϑ)) := by
    rw [hNdef]
    have hce := Nat.ceil_lt_add_one (by linarith only [hwE] : (0 : ℝ) ≤ w * Real.exp (τ + ϑ))
    linarith only [hce, hwE]
  have hNρ : w ≤ (N : ℝ) * ρ := by
    have h := mul_le_mul_of_nonneg_right hNge hρ0.le
    have he : w * Real.exp (τ + ϑ) * ρ = w := by rw [mul_assoc, hρinv, mul_one]
    linarith only [h, he]
  
  have hrP : ρ * (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
      (p : ℝ) ^ (-2 * (1 / 2 + δ)) * Real.log p) ≤ Λ := by
    have h1 := mul_le_mul_of_nonneg_left hP hρ0.le
    have h2 : ρ * (Real.exp 2 * Real.exp (τ + ϑ) + Δ) = Real.exp 2 + ρ * Δ := by
      rw [mul_add, show ρ * (Real.exp 2 * Real.exp (τ + ϑ))
        = Real.exp 2 * (Real.exp (τ + ϑ) * ρ) by ring, hρinv, mul_one]
    have he2 : Real.exp 2 ≤ 8 := by
      have h1 := Real.exp_one_lt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 : ℝ)]
    have hρ1 : ρ ≤ 1 := by
      rw [hρdef, Real.exp_le_one_iff]
      linarith
    have h3 : ρ * Δ ≤ Δ := by nlinarith only [hρ1, hρ0, hΔ]
    rw [hΛdef]
    linarith
  have h41 : (41 : ℝ) ≤ Λ := by rw [hΛdef]; linarith
  have h78 : 7 * τ / 8 ≤ a := by linarith
  have hbig : (41 : ℝ) * (7 * τ / 8) ≤ Λ * a :=
    mul_le_mul h41 h78 (by linarith) (by linarith)
  have hVΛ : A + τ + b ≤ Λ * a := by linarith
  have hWΛ : 20 * τ - 4 * a ≤ Λ * a := by linarith
  have hW0 : (0 : ℝ) ≤ 20 * τ - 4 * a := by linarith
  have hV0 : (0 : ℝ) ≤ A + τ + b := by linarith
  have ha1' : (1 : ℝ) ≤ ∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
      (p : ℝ) ^ (-2 * (1 / 2 + δ)) := hadef ▸ ha1
  have hVΛ' : A + τ + b ≤ Λ * (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
      (p : ℝ) ^ (-2 * (1 / 2 + δ))) := hadef ▸ hVΛ
  have hWΛ' : 20 * τ - 4 * (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
        (p : ℝ) ^ (-2 * (1 / 2 + δ)))
      ≤ Λ * (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
        (p : ℝ) ^ (-2 * (1 / 2 + δ))) := hadef ▸ hWΛ
  have hW0' : (0 : ℝ) ≤ 20 * τ
      - 4 * (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
      (p : ℝ) ^ (-2 * (1 / 2 + δ))) := hadef ▸ hW0
  
  have hexpU : Real.exp (τ + ϑ) * Real.exp (a - 2 * (A + τ + b))
      ≤ Real.exp ϑ * (Real.exp Δ * (Real.exp (-(2 * A)) * Real.exp (-(2 * b)))) := by
    have hkey := barrier_upper_exponent_two_le (τ := τ) (A := A) (b := b) (a := a) (C₁ := Δ) hale
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [hkey])
  have hexpL : Real.exp (τ + ϑ) * Real.exp (a - 2 * (20 * τ - 4 * a))
      ≤ Real.exp ϑ * (Real.exp Δ * (Real.exp (-(2 * A)) * Real.exp (-(2 * b)))) := by
    have hkey := barrier_lower_exponent_two_le (τ := τ) (A := A) (b := b) (a := a) (C₁ := Δ)
      hΔ hτ8 hale hA hb
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [hkey])
  
  obtain ⟨Eup, hEup⟩ : ∃ E : ℕ → Set Ω, E = fun k : ℕ =>
      {ω | ∃ h ∈ Set.Ico (h₀ + (k : ℝ) * ρ) (h₀ + (k : ℝ) * ρ + ρ),
        A + τ + b < Real.log ‖randomEulerProductIco
          (fun ω => squarefreeExtension fun p => X p ω) (⌊blockScale ϑ 0⌋₊ + 1)
          (⌊blockScale ϑ j⌋₊ + 1) (heightLine (1 / 2 + δ) h) ω‖} := ⟨_, rfl⟩
  obtain ⟨Elo, hElo⟩ : ∃ E : ℕ → Set Ω, E = fun k : ℕ =>
      {ω | ∃ h ∈ Set.Ico (h₀ + (k : ℝ) * ρ) (h₀ + (k : ℝ) * ρ + ρ),
        20 * τ - 4 * a + 4 * a < -Real.log ‖randomEulerProductIco
          (fun ω => squarefreeExtension fun p => X p ω) (⌊blockScale ϑ 0⌋₊ + 1)
          (⌊blockScale ϑ j⌋₊ + 1) (heightLine (1 / 2 + δ) h) ω‖} := ⟨_, rfl⟩
  have hboundU : μ.real (⋃ k ∈ Finset.range N, Eup k)
      ≤ (N : ℝ) * (Cu * Real.exp (a - 2 * (A + τ + b))) := by
    refine le_trans (measureReal_biUnion_finset_le _ _) ?_
    have hterm : ∀ k ∈ Finset.range N,
        μ.real (Eup k) ≤ Cu * Real.exp (a - 2 * (A + τ + b)) := by
      intro k _
      have h := Hu _ μ hf (1 / 2 + δ) (A + τ + b) ρ (h₀ + (k : ℝ) * ρ)
        (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1) hδσ hρ0 hV0 ha1' hVΛ' hrP
      rw [← hadef] at h
      simp only [hEup]
      exact h
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hboundL : μ.real (⋃ k ∈ Finset.range N, Elo k)
      ≤ (N : ℝ) * (Cl * Real.exp (a - 2 * (20 * τ - 4 * a))) := by
    refine le_trans (measureReal_biUnion_finset_le _ _) ?_
    have hterm : ∀ k ∈ Finset.range N,
        μ.real (Elo k) ≤ Cl * Real.exp (a - 2 * (20 * τ - 4 * a)) := by
      intro k _
      have h := Hl _ μ hf (1 / 2 + δ)
        (20 * τ - 4 * (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
          (p : ℝ) ^ (-2 * (1 / 2 + δ)))) ρ (h₀ + (k : ℝ) * ρ) (⌊blockScale ϑ 0⌋₊ + 1)
        (⌊blockScale ϑ j⌋₊ + 1) hδσ hρ0 hW0' ha1' hWΛ' hrP
      rw [← hadef] at h
      simp only [hElo]
      exact h
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  
  have hsub : {ω | ∃ h ∈ Set.Ico h₀ (h₀ + w),
      Real.log ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω)
          (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1) (heightLine (1 / 2 + δ) h) ω‖
        ∉ Set.Icc (-A - c * τ) (A + τ + b)}
      ⊆ (⋃ k ∈ Finset.range N, Eup k) ∪ (⋃ k ∈ Finset.range N, Elo k) := by
    rintro ω ⟨h, hh, hnot⟩
    simp only [Set.mem_Ico] at hh
    obtain ⟨k, hkN, hk⟩ := exists_lt_mem_Ico_of_lt (h := h - h₀) hρ0
      (by linarith only [hh.1]) (by linarith only [hh.2]) hNρ
    simp only [Set.mem_Ico] at hk
    have hk' : h ∈ Set.Ico (h₀ + (k : ℝ) * ρ) (h₀ + (k : ℝ) * ρ + ρ) := by
      simp only [Set.mem_Ico]
      exact ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with hlt | hgt
    · refine Or.inr (Set.mem_biUnion (Finset.mem_range.2 hkN) ?_)
      simp only [hElo]
      have hct : 20 * τ ≤ c * τ := mul_le_mul_of_nonneg_right hc hτ0.le
      exact ⟨h, hk', by linarith only [hlt, hct, hA0]⟩
    · refine Or.inl (Set.mem_biUnion (Finset.mem_range.2 hkN) ?_)
      simp only [hEup]
      exact ⟨h, hk', hgt⟩
  refine le_trans (measureReal_mono hsub (measure_ne_top _ _)) ?_
  refine le_trans (measureReal_union_le _ _) ?_
  have hU : (N : ℝ) * (Cu * Real.exp (a - 2 * (A + τ + b)))
      ≤ 2 * Cu * (w * (Real.exp ϑ * (Real.exp Δ
        * (Real.exp (-(2 * A)) * Real.exp (-(2 * b)))))) := by
    have h1 : (N : ℝ) * Real.exp (a - 2 * (A + τ + b))
        ≤ 2 * (w * (Real.exp (τ + ϑ) * Real.exp (a - 2 * (A + τ + b)))) := by
      have h := mul_le_mul_of_nonneg_right hNle (Real.exp_pos (a - 2 * (A + τ + b))).le
      linarith only [h]
    calc (N : ℝ) * (Cu * Real.exp (a - 2 * (A + τ + b)))
        = Cu * ((N : ℝ) * Real.exp (a - 2 * (A + τ + b))) := by ring
      _ ≤ Cu * (2 * (w * (Real.exp (τ + ϑ) * Real.exp (a - 2 * (A + τ + b))))) :=
          mul_le_mul_of_nonneg_left h1 hCu.le
      _ ≤ Cu * (2 * (w * (Real.exp ϑ * (Real.exp Δ
            * (Real.exp (-(2 * A)) * Real.exp (-(2 * b))))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexpU hw0.le) (by norm_num)) hCu.le
      _ = 2 * Cu * (w * (Real.exp ϑ * (Real.exp Δ
            * (Real.exp (-(2 * A)) * Real.exp (-(2 * b)))))) := by ring
  have hL : (N : ℝ) * (Cl * Real.exp (a - 2 * (20 * τ - 4 * a)))
      ≤ 2 * Cl * (w * (Real.exp ϑ * (Real.exp Δ
        * (Real.exp (-(2 * A)) * Real.exp (-(2 * b)))))) := by
    have h1 : (N : ℝ) * Real.exp (a - 2 * (20 * τ - 4 * a))
        ≤ 2 * (w * (Real.exp (τ + ϑ) * Real.exp (a - 2 * (20 * τ - 4 * a)))) := by
      have h := mul_le_mul_of_nonneg_right hNle (Real.exp_pos (a - 2 * (20 * τ - 4 * a))).le
      linarith only [h]
    calc (N : ℝ) * (Cl * Real.exp (a - 2 * (20 * τ - 4 * a)))
        = Cl * ((N : ℝ) * Real.exp (a - 2 * (20 * τ - 4 * a))) := by ring
      _ ≤ Cl * (2 * (w * (Real.exp (τ + ϑ) * Real.exp (a - 2 * (20 * τ - 4 * a))))) :=
          mul_le_mul_of_nonneg_left h1 hCl.le
      _ ≤ Cl * (2 * (w * (Real.exp ϑ * (Real.exp Δ
            * (Real.exp (-(2 * A)) * Real.exp (-(2 * b))))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexpL hw0.le) (by norm_num)) hCl.le
      _ = 2 * Cl * (w * (Real.exp ϑ * (Real.exp Δ
            * (Real.exp (-(2 * A)) * Real.exp (-(2 * b)))))) := by ring
  have hmax : 2 * (Cu + Cl) * Real.exp Δ
      ≤ max (8 * Δ) (2 * (Cu + Cl) * Real.exp Δ) := le_max_right _ _

  have hProd : (0 : ℝ) ≤ w * (Real.exp ϑ * (Real.exp (-(2 * A)) * Real.exp (-(2 * b)))) :=
    (mul_pos hw0 (by positivity)).le
  have hcoef : (2 * Cu + 2 * Cl) * Real.exp Δ
      ≤ max (8 * Δ) (2 * (Cu + Cl) * Real.exp Δ) := by linarith only [hmax]
  have hkey : 2 * Cu * (w * (Real.exp ϑ * (Real.exp Δ
        * (Real.exp (-(2 * A)) * Real.exp (-(2 * b))))))
      + 2 * Cl * (w * (Real.exp ϑ * (Real.exp Δ
        * (Real.exp (-(2 * A)) * Real.exp (-(2 * b))))))
      ≤ max (8 * Δ) (2 * (Cu + Cl) * Real.exp Δ) * w * Real.exp ϑ * Real.exp (-(2 * A))
        * Real.exp (-(2 * b)) := by
    have h := mul_le_mul_of_nonneg_right hcoef hProd
    linarith only [h]
  linarith only [hboundU, hboundL, hU, hL, hkey]

theorem IsRademacherRMF.exists_const_measure_exists_barrier_le_of_le_signed {Ω : Type*}
    [MeasurableSpace Ω] (Δ : ℝ) (hΔ : 1 ≤ Δ) :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
      ∀ (ϑ A c δ h₀ w : ℝ) (r n : ℕ) (b : ℕ → ℝ), 1 ≤ ϑ → 0 ≤ A → 20 ≤ c → -(1 / 12) ≤ δ →
        C ≤ (r : ℝ) →
        (∀ j, r ≤ j → j ≤ n → 0 ≤ b j) →
        (∀ j, r ≤ j → j ≤ n → b j ≤ (j : ℝ)) →
        (∀ j, r ≤ j → j ≤ n → A ≤ 4 * (j : ℝ)) →
        (∀ j, r ≤ j → j ≤ n →
          (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ))) ≤ (j : ℝ) + Δ) →
        (∀ j, r ≤ j → j ≤ n → (j : ℝ) - Δ ≤
          ∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ))) →
        (∀ j, r ≤ j → j ≤ n →
          (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ)) * Real.log p)
            ≤ Real.exp 2 * Real.exp ((j : ℝ) + ϑ) + Δ) →
        Real.exp (-((r : ℝ) + ϑ)) ≤ w →
          μ.real {ω | ∃ h ∈ Set.Ico h₀ (h₀ + w), ¬ ∀ j, r ≤ j → j ≤ n →
              Real.log ‖randomEulerProductIco f (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1)
                  (heightLine (1 / 2 + δ) h) ω‖
                ∈ Set.Icc (-A - c * (j : ℝ)) (A + (j : ℝ) + b j)}
            ≤ C * w * Real.exp ϑ * Real.exp (-(2 * A))
              * ∑ j ∈ Finset.Icc r n, Real.exp (-(2 * b j)) := by
  obtain ⟨C₂, hC₂, H⟩ := IsRademacherRMF.exists_const_measureReal_index_le_of_le_signed
    (Ω := Ω) Δ hΔ
  refine ⟨C₂, hC₂, ?_⟩
  intro f μ hf ϑ A c δ h₀ w r n b hϑ hA0 hc hδ0 hC₂r hb0 hble h4 hup hlow hlogP hw
  haveI : IsProbabilityMeasure μ := by
    obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
    exact hX.isProbabilityMeasure
  obtain ⟨E, hE⟩ : ∃ E : ℕ → Set Ω, E = fun j : ℕ =>
      {ω | ∃ h ∈ Set.Ico h₀ (h₀ + w),
        Real.log ‖randomEulerProductIco f (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1)
            (heightLine (1 / 2 + δ) h) ω‖
          ∉ Set.Icc (-A - c * (j : ℝ)) (A + (j : ℝ) + b j)} := ⟨_, rfl⟩
  have hsub : {ω | ∃ h ∈ Set.Ico h₀ (h₀ + w), ¬ ∀ j, r ≤ j → j ≤ n →
      Real.log ‖randomEulerProductIco f (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1)
          (heightLine (1 / 2 + δ) h) ω‖
        ∈ Set.Icc (-A - c * (j : ℝ)) (A + (j : ℝ) + b j)}
      ⊆ ⋃ j ∈ Finset.Icc r n, E j := by
    rintro ω ⟨h, hh, hnot⟩
    push Not at hnot
    obtain ⟨j, hjr, hjn, hj⟩ := hnot
    refine Set.mem_biUnion (Finset.mem_Icc.2 ⟨hjr, hjn⟩) ?_
    simp only [hE]
    exact ⟨h, hh, hj⟩
  have hlast : ∑ j ∈ Finset.Icc r n,
        C₂ * w * Real.exp ϑ * Real.exp (-(2 * A)) * Real.exp (-(2 * b j))
      = C₂ * w * Real.exp ϑ * Real.exp (-(2 * A))
        * ∑ j ∈ Finset.Icc r n, Real.exp (-(2 * b j)) := by
    rw [Finset.mul_sum]
  refine le_trans (measureReal_mono hsub (measure_ne_top _ _)) ?_
  refine le_trans (measureReal_biUnion_finset_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) (le_of_eq hlast)
  obtain ⟨hjr, hjn⟩ := Finset.mem_Icc.1 hj
  have hjR : (r : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjr
  simp only [hE]
  have hwj : Real.exp (-((j : ℝ) + ϑ)) ≤ w :=
    le_trans (Real.exp_le_exp.2 (by linarith only [hjR])) hw
  exact H f μ hf ϑ A (b j) c δ h₀ w j hϑ hA0 (hb0 j hjr hjn) hc hδ0
    (hup j hjr hjn) (hlow j hjr hjn) (hlogP j hjr hjn) (by linarith only [hC₂r, hjR])
    (h4 j hjr hjn) (hble j hjr hjn) hwj

theorem walk_blockSum_eq_sum_primesIco_of_summand {Ω : Type*} (ϑ : ℝ) (F : ℕ → Ω → ℝ)
    (j : ℕ) (ω : Ω) :
    walk (fun m ω => ∑ p ∈ primeBlockSub ϑ m, F (p : ℕ) ω) j ω
      = ∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1), F p ω := by
  classical
  have h1 : walk (fun m ω => ∑ p ∈ primeBlockSub ϑ m, F (p : ℕ) ω) j ω
      = ∑ p ∈ primesBelowSub (⌊blockScale ϑ j⌋₊ + 1) \ primesBelowSub (⌊blockScale ϑ 0⌋₊ + 1),
          F (p : ℕ) ω := by
    rw [walk_apply, ← biUnion_primeBlockSub_eq_sdiff ϑ j]
    refine (Finset.sum_biUnion ?_).symm
    intro a _ b _ hab
    exact pairwise_disjoint_primeBlockSub ϑ hab
  rw [h1, primesBelowSub_sdiff]
  exact sum_primesIcoSub _ _ fun p => F p ω

theorem IsRademacherPrimeValues.exists_const_measure_exists_barrier_le_of_le_signed {Ω : Type*}
    [MeasurableSpace Ω] (Δ : ℝ) (hΔ : 1 ≤ Δ) :
    ∃ C > 0, ∀ (X : ℕ → Ω → ℂ) (μ : Measure Ω), IsRademacherPrimeValues X μ →
      ∀ (ϑ A c δ h₀ w : ℝ) (r n : ℕ) (b : ℕ → ℝ), 1 ≤ ϑ → 0 ≤ A → 20 ≤ c → -(1 / 12) ≤ δ →
        C ≤ (r : ℝ) →
        (∀ j, r ≤ j → j ≤ n → 0 ≤ b j) →
        (∀ j, r ≤ j → j ≤ n → b j ≤ (j : ℝ)) →
        (∀ j, r ≤ j → j ≤ n → A ≤ 4 * (j : ℝ)) →
        (∀ j, r ≤ j → j ≤ n →
          (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ))) ≤ (j : ℝ) + Δ) →
        (∀ j, r ≤ j → j ≤ n → (j : ℝ) - Δ ≤
          ∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ))) →
        (∀ j, r ≤ j → j ≤ n →
          (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ)) * Real.log p)
            ≤ Real.exp 2 * Real.exp ((j : ℝ) + ϑ) + Δ) →
        Real.exp (-((r : ℝ) + ϑ)) ≤ w →
          μ.real {ω | ∃ h ∈ Set.Ico h₀ (h₀ + w), ¬ ∀ j, r ≤ j → j ≤ n →
              walk (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                localLogAdd (((p : ℕ) : ℂ) ^ (-(heightLine (1 / 2 + δ) h))) (X (p : ℕ) ω)) j ω
                ∈ Set.Icc (-A - c * (j : ℝ)) (A + (j : ℝ) + b j)}
            ≤ C * w * Real.exp ϑ * Real.exp (-(2 * A))
              * ∑ j ∈ Finset.Icc r n, Real.exp (-(2 * b j)) := by
  obtain ⟨C, hC, H⟩ := IsRademacherRMF.exists_const_measure_exists_barrier_le_of_le_signed
    (Ω := Ω) Δ hΔ
  refine ⟨C, hC, ?_⟩
  intro X μ hX ϑ A c δ h₀ w r n b hϑ hA0 hc hδ0 hCr hb0 hble h4 hup hlow hlogP hw
  haveI := hX.isProbabilityMeasure
  have hf : IsRademacherRMF (fun ω => squarefreeExtension fun p => X p ω) μ := hX.isRademacherRMF
  obtain ⟨G, hGdef⟩ : ∃ G : Set Ω, G =
      {ω | ∀ p ∈ Nat.primesBelow (⌊blockScale ϑ n⌋₊ + 1), ‖X p ω‖ ≤ 1} := ⟨_, rfl⟩
  have hGnull : μ Gᶜ = 0 := by
    have h := ae_forall_norm_le_one hX norm_le_one_rademacherLaw (⌊blockScale ϑ n⌋₊ + 1)
    rw [ae_iff] at h
    rw [hGdef, Set.compl_setOf]
    exact h
  have hwalk : ∀ ω ∈ G, ∀ (h : ℝ) (j : ℕ), j ≤ n →
      walk (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
          localLogAdd (((p : ℕ) : ℂ) ^ (-(heightLine (1 / 2 + δ) h))) (X (p : ℕ) ω)) j ω
        = Real.log ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω)
              (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1)
              (heightLine (1 / 2 + δ) h) ω‖ := by
    intro ω hωG h j hjn
    rw [hGdef] at hωG
    have hjm : ⌊blockScale ϑ j⌋₊ ≤ ⌊blockScale ϑ n⌋₊ :=
      Nat.floor_le_floor (blockScale_mono ϑ hjn)
    have hsub : ∀ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
        ‖X p ω‖ ≤ 1 := by
      intro p hp
      obtain ⟨hpp, -, hp2⟩ := mem_primesIco.1 hp
      exact hωG p (Nat.mem_primesBelow.2 ⟨by omega, hpp⟩)
    rw [walk_blockSum_eq_sum_primesIco_of_summand ϑ
      (fun p ω => localLogAdd ((p : ℂ) ^ (-(heightLine (1 / 2 + δ) h))) (X p ω)) j ω]
    exact (log_norm_randomEulerProductIco_sqfree_eq
      (by rw [re_heightLine]; linarith) hsub).symm
  have hset : G ∩ {ω | ∃ h ∈ Set.Ico h₀ (h₀ + w), ¬ ∀ j, r ≤ j → j ≤ n →
        walk (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
          localLogAdd (((p : ℕ) : ℂ) ^ (-(heightLine (1 / 2 + δ) h))) (X (p : ℕ) ω)) j ω
          ∈ Set.Icc (-A - c * (j : ℝ)) (A + (j : ℝ) + b j)}
      = G ∩ {ω | ∃ h ∈ Set.Ico h₀ (h₀ + w), ¬ ∀ j, r ≤ j → j ≤ n →
        Real.log ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω)
              (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1)
              (heightLine (1 / 2 + δ) h) ω‖
          ∈ Set.Icc (-A - c * (j : ℝ)) (A + (j : ℝ) + b j)} := by
    ext ω
    constructor
    · rintro ⟨hωG, h, hh, hnot⟩
      exact ⟨hωG, h, hh, fun hall => hnot fun j hjr hjn => by
        rw [hwalk ω hωG h j hjn]; exact hall j hjr hjn⟩
    · rintro ⟨hωG, h, hh, hnot⟩
      exact ⟨hωG, h, hh, fun hall => hnot fun j hjr hjn => by
        rw [← hwalk ω hωG h j hjn]; exact hall j hjr hjn⟩
  calc μ.real {ω | ∃ h ∈ Set.Ico h₀ (h₀ + w), ¬ ∀ j, r ≤ j → j ≤ n →
        walk (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
          localLogAdd (((p : ℕ) : ℂ) ^ (-(heightLine (1 / 2 + δ) h))) (X (p : ℕ) ω)) j ω
          ∈ Set.Icc (-A - c * (j : ℝ)) (A + (j : ℝ) + b j)}
      = μ.real {ω | ∃ h ∈ Set.Ico h₀ (h₀ + w), ¬ ∀ j, r ≤ j → j ≤ n →
          Real.log ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω)
              (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1)
              (heightLine (1 / 2 + δ) h) ω‖
            ∈ Set.Icc (-A - c * (j : ℝ)) (A + (j : ℝ) + b j)} := by
        unfold MeasureTheory.Measure.real
        rw [measure_eq_measure_inter_of_compl_null hGnull _, hset,
          ← measure_eq_measure_inter_of_compl_null hGnull _]
    _ ≤ C * w * Real.exp ϑ * Real.exp (-(2 * A))
          * ∑ j ∈ Finset.Icc r n, Real.exp (-(2 * b j)) :=
        H _ μ hf ϑ A c δ h₀ w r n b hϑ hA0 hc hδ0 hCr hb0 hble h4 hup hlow hlogP hw

theorem IsRademacherPrimeValues.exists_const_measure_exists_barrier_le_of_le {Ω : Type*}
    [MeasurableSpace Ω] (Δ : ℝ) (hΔ : 1 ≤ Δ) :
    ∃ C > 0, ∀ (X : ℕ → Ω → ℂ) (μ : Measure Ω), IsRademacherPrimeValues X μ →
      ∀ (ϑ A c δ h₀ w : ℝ) (r n : ℕ) (b : ℕ → ℝ), 1 ≤ ϑ → 0 ≤ A → 20 ≤ c → 0 ≤ δ →
        C ≤ (r : ℝ) →
        (∀ j, r ≤ j → j ≤ n → 0 ≤ b j) →
        (∀ j, r ≤ j → j ≤ n → b j ≤ (j : ℝ)) →
        (∀ j, r ≤ j → j ≤ n → A ≤ 4 * (j : ℝ)) →
        (∀ j, r ≤ j → j ≤ n →
          (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ))) ≤ (j : ℝ) + Δ) →
        (∀ j, r ≤ j → j ≤ n → (j : ℝ) - Δ ≤
          ∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ))) →
        (∀ j, r ≤ j → j ≤ n →
          (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ)) * Real.log p) ≤ Real.exp ((j : ℝ) + ϑ) + Δ) →
        Real.exp (-((r : ℝ) + ϑ)) ≤ w →
          μ.real {ω | ∃ h ∈ Set.Ico h₀ (h₀ + w), ¬ ∀ j, r ≤ j → j ≤ n →
              walk (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                localLogAdd (((p : ℕ) : ℂ) ^ (-(heightLine (1 / 2 + δ) h))) (X (p : ℕ) ω)) j ω
                ∈ Set.Icc (-A - c * (j : ℝ)) (A + (j : ℝ) + b j)}
            ≤ C * w * Real.exp ϑ * Real.exp (-(2 * A))
              * ∑ j ∈ Finset.Icc r n, Real.exp (-(2 * b j)) := by
  obtain ⟨C, hC, H⟩ := IsRademacherPrimeValues.exists_const_measure_exists_barrier_le_of_le_signed
    (Ω := Ω) Δ hΔ
  refine ⟨C, hC, ?_⟩
  intro X μ hX ϑ A c δ h₀ w r n b hϑ hA0 hc hδ0 hCr hb0 hble h4 hup hlow hlogP hw
  exact H X μ hX ϑ A c δ h₀ w r n b hϑ hA0 hc (by linarith) hCr hb0 hble h4 hup hlow
    (fun j hjr hjn => le_trans (hlogP j hjr hjn)
      (by nlinarith [Real.add_one_le_exp (2 : ℝ), Real.exp_pos ((j : ℝ) + ϑ)])) hw

end RMF
end HarperUnit119

/- Source: RMF.Probability.RademacherRealness -/
section HarperUnit120
open MeasureTheory ProbabilityTheory

namespace RMF

variable {Ω : Type*}

lemma conj_eq_rademacherLaw : ∀ᵐ z ∂rademacherLaw, (starRingEnd ℂ) z = z := by
  rw [ae_iff]
  simp only [rademacherLaw, Measure.smul_apply, Measure.coe_add, Pi.add_apply, smul_eq_mul]
  simp

lemma ae_forall_conj_eq_primesIco [MeasurableSpace Ω] {X : ℕ → Ω → ℂ} {ν : Measure ℂ}
    {μ : Measure Ω} (hX : IsIIDPrimeValues X ν μ)
    (hν : ∀ᵐ z ∂ν, (starRingEnd ℂ) z = z) (y₀ y₁ : ℕ) :
    ∀ᵐ ω ∂μ, ∀ p ∈ primesIco y₀ y₁, (starRingEnd ℂ) (X p ω) = X p ω := by
  refine (Filter.eventually_all_finset _).2 fun p hp => ?_
  have hmeasP : Measurable fun z : ℂ => (starRingEnd ℂ) z = z :=
    measurableSet_setOf.1
      (measurableSet_eq_fun (RCLike.continuous_conj (K := ℂ)).measurable measurable_id)
  exact ((hX.hasLaw p (prime_of_mem_primesIco hp)).ae_iff hmeasP).2 hν

lemma randomEulerProductIco_sqfree_conj {X : ℕ → Ω → ℂ} {y₀ y₁ : ℕ} {s : ℂ} {ω : Ω}
    (hω : ∀ p ∈ primesIco y₀ y₁, (starRingEnd ℂ) (X p ω) = X p ω) :
    randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y₁
        ((starRingEnd ℂ) s) ω
      = (starRingEnd ℂ) (randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω)
          y₀ y₁ s ω) := by
  rw [randomEulerProductIco_sqfree_eq, randomEulerProductIco_sqfree_eq, map_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [map_add, map_one, map_mul, hω p hp,
    conj_natCast_cpow_neg (prime_of_mem_primesIco hp).pos s]

lemma norm_randomEulerProductIco_sqfree_heightLine_neg {X : ℕ → Ω → ℂ} {y₀ y₁ : ℕ} {σ h : ℝ}
    {ω : Ω} (hω : ∀ p ∈ primesIco y₀ y₁, (starRingEnd ℂ) (X p ω) = X p ω) :
    ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y₁
        (heightLine σ (-h)) ω‖
      = ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y₁
          (heightLine σ h) ω‖ := by
  have hc : heightLine σ (-h) = (starRingEnd ℂ) (heightLine σ h) := by
    rw [heightLine, heightLine]
    apply Complex.ext <;> simp
  rw [hc, randomEulerProductIco_sqfree_conj hω, RCLike.norm_conj]

end RMF
end HarperUnit120

import Mathlib
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalDigitalFourier
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalLatticeAndIncidence

/- Adapted from the Apache-2.0 code contributed by helixnow to goldbach-proofs,
   revision ed105857729e11b563f6f2424f40f6352bbed63d.
   DecimalTypeIIDecorrelation and DecimalTypeIIBoxCore, geometric reduction only.
   We use only the lattice and phase dependencies, change the namespace and
   replace the decimal scale with a free integer Y and a logarithmic bound. -/

namespace LargeBaseDigits.Slice
open Maynard2019PrimesMissingDecimalDigit
open scoped BigOperators

section GeometricSeriesBound

/-- Trivial length bound for `∑ m ∈ Finset.Icc M₁ M₂, e (m * θ)`. -/
lemma norm_sum_e_Icc_le_card (M₁ M₂ : ℕ) (θ : ℝ) :
    ‖∑ m ∈ Finset.Icc M₁ M₂, e ((m : ℝ) * θ)‖ ≤ ((Finset.Icc M₁ M₂).card : ℝ) := by
  calc ‖∑ m ∈ Finset.Icc M₁ M₂, e ((m : ℝ) * θ)‖
      ≤ ∑ m ∈ Finset.Icc M₁ M₂, ‖e ((m : ℝ) * θ)‖ := norm_sum_le _ _
    _ = ∑ _m ∈ Finset.Icc M₁ M₂, (1 : ℝ) := by
        refine Finset.sum_congr rfl (fun m _ => norm_e _)
    _ = ((Finset.Icc M₁ M₂).card : ℝ) := by simp

/-- Lower bound `‖1 - e θ‖ ≥ 4 * distInt θ` via `|sin (π * θ)| ≥ 2 * distInt θ`. -/
lemma four_mul_distInt_le_norm_one_sub_e (θ : ℝ) :
    4 * distInt θ ≤ ‖(1 : ℂ) - e θ‖ := by
  have hnorm : ‖(1 : ℂ) - e θ‖ = 2 * |Real.sin (Real.pi * θ)| := by
    have hfac : (1 : ℂ) - e θ = e (θ / 2) * (e (-(θ / 2)) - e (θ / 2)) := by
      unfold e
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : 2 * Real.pi * Complex.I * (θ / 2 : ℝ) +
          2 * Real.pi * Complex.I * (-(θ / 2) : ℝ) = 0 := by push_cast; ring
      have h2 : 2 * Real.pi * Complex.I * (θ / 2 : ℝ) +
          2 * Real.pi * Complex.I * (θ / 2 : ℝ) = 2 * Real.pi * Complex.I * (θ : ℂ) := by
        push_cast; ring
      rw [h1, Complex.exp_zero, h2]
    have hdiff : e (-(θ / 2)) - e (θ / 2) = -2 * Complex.I * (Real.sin (Real.pi * θ) : ℂ) := by
      unfold e
      have harg1 : 2 * Real.pi * Complex.I * (-(θ / 2) : ℝ) = -(Real.pi * θ : ℂ) * Complex.I := by
        push_cast; ring
      have harg2 : 2 * Real.pi * Complex.I * (θ / 2 : ℝ) = (Real.pi * θ : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg1, harg2]
      have hsinC : (Real.sin (Real.pi * θ) : ℂ) = Complex.sin (Real.pi * θ : ℂ) := by
        rw [Complex.ofReal_sin]; push_cast; rfl
      rw [hsinC, Complex.sin]
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      field_simp [h2I]
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [hfac, norm_mul, norm_e, one_mul, hdiff, norm_mul, norm_mul, norm_neg,
        Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  let m : ℤ := round θ
  have hm : |θ - (m : ℝ)| = distInt θ := rfl
  have hsin_eq : |Real.sin (Real.pi * θ)| = |Real.sin (Real.pi * (θ - (m : ℝ)))| := by
    have hrew : Real.pi * θ = Real.pi * (θ - (m : ℝ)) + (m : ℤ) * Real.pi := by ring
    rw [hrew, Real.sin_add_int_mul_pi]
    simp [abs_mul]
  rw [hsin_eq]
  have habs_le : |θ - (m : ℝ)| ≤ 1 / 2 := by
    rw [hm]; exact distInt_le_half θ
  have harg_le : |Real.pi * (θ - (m : ℝ))| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have harg_nn : 0 ≤ |Real.pi * (θ - (m : ℝ))| := abs_nonneg _
  have hsin_abs : |Real.sin (Real.pi * (θ - (m : ℝ)))| = Real.sin |Real.pi * (θ - (m : ℝ))| := by
    have hbd := abs_le.mp harg_le
    rcases le_or_gt 0 (Real.pi * (θ - (m : ℝ))) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos]))]
    · rw [abs_of_neg h, Real.sin_neg]
      have hneg_nn : 0 ≤ -(Real.pi * (θ - (m : ℝ))) := by linarith
      have hsin_nn : 0 ≤ Real.sin (-(Real.pi * (θ - (m : ℝ)))) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hneg_nn (by linarith [Real.pi_pos])
      rw [Real.sin_neg] at hsin_nn
      exact abs_of_nonpos (by linarith)
  rw [hsin_abs]
  have hmul_le := Real.mul_le_sin harg_nn harg_le
  have hsimp : (2 / Real.pi) * |Real.pi * (θ - (m : ℝ))| = 2 * distInt θ := by
    rw [abs_mul, abs_of_pos Real.pi_pos, hm]
    field_simp [Real.pi_ne_zero]
  linarith

/-- Geometric series bound for `∑ m ∈ Finset.Icc M₁ M₂, e (m * θ)` when `0 < distInt θ`. -/
lemma norm_sum_e_Icc_le_inv_distInt {M₁ M₂ : ℕ} {θ : ℝ} (hM : M₁ ≤ M₂) (hdist : 0 < distInt θ) :
    ‖∑ m ∈ Finset.Icc M₁ M₂, e ((m : ℝ) * θ)‖ ≤ 1 / (2 * distInt θ) := by
  have h1sub : 0 < ‖(1 : ℂ) - e θ‖ := lt_of_lt_of_le (by linarith) (four_mul_distInt_le_norm_one_sub_e θ)
  have hne : e θ ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at h1sub; exact lt_irrefl _ h1sub
  have hsum : ∑ m ∈ Finset.Icc M₁ M₂, e ((m : ℝ) * θ) =
      e ((M₁ : ℝ) * θ) * ∑ j ∈ Finset.range (M₂ - M₁ + 1), (e θ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m - M₁) ?_ ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
      exact Finset.mem_range.mpr (by omega)
    · intro m₁ hm₁ m₂ hm₂ h
      have h1 := (Finset.mem_Icc.mp hm₁).1
      have h2 := (Finset.mem_Icc.mp hm₂).1
      omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact ⟨M₁ + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      have h1 := (Finset.mem_Icc.mp hm).1
      unfold e
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      have hm_eq : (m : ℝ) = (M₁ : ℝ) + ((m - M₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : m = M₁ + (m - M₁))
      rw [hm_eq]; push_cast; ring
  rw [hsum, norm_mul, norm_e, one_mul, geom_sum_eq hne]
  have hnum : ‖(e θ) ^ (M₂ - M₁ + 1) - 1‖ ≤ 2 := by
    calc ‖(e θ) ^ (M₂ - M₁ + 1) - 1‖
        ≤ ‖(e θ) ^ (M₂ - M₁ + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, norm_e, one_pow, norm_one]
      _ = 2 := by norm_num
  have hden : ‖e θ - 1‖ = ‖(1 : ℂ) - e θ‖ := norm_sub_rev _ _
  rw [norm_div, hden]
  calc ‖(e θ) ^ (M₂ - M₁ + 1) - 1‖ / ‖(1 : ℂ) - e θ‖
      ≤ 2 / ‖(1 : ℂ) - e θ‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ ≤ 2 / (4 * distInt θ) := div_le_div_of_nonneg_left (by norm_num) (by linarith)
        (four_mul_distInt_le_norm_one_sub_e θ)
    _ = 1 / (2 * distInt θ) := by ring

end GeometricSeriesBound

section BilinearCauchySchwarz

/-- Kernel `min (L : ℝ) (1 / (2 * distInt θ))` (returning `L` when `distInt θ = 0`). -/
noncomputable def dirichletKernelBound (L : ℕ) (θ : ℝ) : ℝ :=
  if distInt θ = 0 then (L : ℝ) else min (L : ℝ) (1 / (2 * distInt θ))

lemma dirichletKernelBound_nonneg (L : ℕ) (θ : ℝ) : 0 ≤ dirichletKernelBound L θ := by
  unfold dirichletKernelBound
  split_ifs with h
  · positivity
  · exact le_min (by positivity) (by
      have := distInt_nonneg θ
      positivity)

lemma norm_sum_e_Icc_le_kernel {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (θ : ℝ) :
    ‖∑ m ∈ Finset.Icc M₁ M₂, e ((m : ℝ) * θ)‖ ≤ dirichletKernelBound (M₂ - M₁ + 1) θ := by
  have hcard : (Finset.Icc M₁ M₂).card = M₂ - M₁ + 1 := by rw [Nat.card_Icc]; omega
  have htriv : ‖∑ m ∈ Finset.Icc M₁ M₂, e ((m : ℝ) * θ)‖ ≤ ((M₂ - M₁ + 1 : ℕ) : ℝ) := by
    simpa [hcard] using norm_sum_e_Icc_le_card M₁ M₂ θ
  unfold dirichletKernelBound
  split_ifs with h
  · exact htriv
  · have hpos : 0 < distInt θ := lt_of_le_of_ne (distInt_nonneg θ) (Ne.symm h)
    exact le_min htriv (norm_sum_e_Icc_le_inv_distInt hM hpos)

/-- **Cauchy-Schwarz bilinear reduction on a box `Icc M₁ M₂ × I_N`** (Maynard Section 11):
Eliminates `α_m` (`‖α m‖ ≤ 1`) and `m ∈ Icc M₁ M₂` to obtain a double sum over
`(a₁, a₂) ∈ E' × E'` and `(n₁, n₂) ∈ I_N × I_N` weighted by `dirichletKernelBound`. -/
theorem bilinear_cauchy_schwarz_box {X M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (E' I_N : Finset ℕ) (c α β : ℕ → ℂ)
    (hα : ∀ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ≤ 1)
    (hβ : ∀ n ∈ I_N, ‖β n‖ ≤ 1) :
    ‖∑ a ∈ E', c a * ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ I_N,
        α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / (X : ℝ)))‖ ^ 2 ≤
      (((M₂ - M₁ + 1 : ℕ) : ℝ)) *
        ∑ a₁ ∈ E', ∑ a₂ ∈ E', ‖c a₁‖ * ‖c a₂‖ *
          ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
            dirichletKernelBound (M₂ - M₁ + 1)
              (((a₂ : ℝ) * (n₂ : ℝ) - (a₁ : ℝ) * (n₁ : ℝ)) / (X : ℝ)) := by
  set I_M := Finset.Icc M₁ M₂
  have hcard : (I_M.card : ℝ) = ((M₂ - M₁ + 1 : ℕ) : ℝ) := by
    dsimp [I_M]; rw [Nat.card_Icc]; congr 1; omega
  -- Swap sum so m is outermost
  have hswap :
      ∑ a ∈ E', c a * ∑ m ∈ I_M, ∑ n ∈ I_N,
          α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / (X : ℝ))) =
      ∑ m ∈ I_M, α m *
        ∑ a ∈ E', c a * ∑ n ∈ I_N, β n * e (-(((a * (m * n) : ℕ) : ℝ) / (X : ℝ))) := by
    have h1 : ∀ a ∈ E',
        c a * ∑ m ∈ I_M, ∑ n ∈ I_N, α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / (X : ℝ))) =
        ∑ m ∈ I_M, α m * (c a * ∑ n ∈ I_N, β n * e (-(((a * (m * n) : ℕ) : ℝ) / (X : ℝ)))) := by
      intro a _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n _ => by ring)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← Finset.mul_sum]
  rw [hswap]
  let G : ℕ → ℂ := fun m =>
    ∑ a ∈ E', c a * ∑ n ∈ I_N, β n * e (-(((a * (m * n) : ℕ) : ℝ) / (X : ℝ)))
  have hcs : ‖∑ m ∈ I_M, α m * G m‖ ^ 2 ≤ (I_M.card : ℝ) * ∑ m ∈ I_M, ‖G m‖ ^ 2 := by
    have h1 : ‖∑ m ∈ I_M, α m * G m‖ ≤ ∑ m ∈ I_M, 1 * ‖G m‖ := by
      calc ‖∑ m ∈ I_M, α m * G m‖
          ≤ ∑ m ∈ I_M, ‖α m * G m‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ I_M, 1 * ‖G m‖ := by
            refine Finset.sum_le_sum (fun m hm => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hα m hm) (norm_nonneg _)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq I_M (fun _ => (1 : ℝ)) (fun m => ‖G m‖)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  refine hcs.trans ?_
  rw [hcard]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- Expand ∑ m ∈ I_M, ‖G m‖^2 into quadruple sum over (a₁, a₂, n₁, n₂)
  have hexpC :
      ((∑ m ∈ I_M, ‖G m‖ ^ 2 : ℝ) : ℂ) =
      ∑ a₁ ∈ E', ∑ a₂ ∈ E', c a₁ * starRingEnd ℂ (c a₂) *
        ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N, β n₁ * starRingEnd ℂ (β n₂) *
          ∑ m ∈ I_M, e ((m : ℝ) * (((a₂ : ℝ) * (n₂ : ℝ) - (a₁ : ℝ) * (n₁ : ℝ)) / (X : ℝ))) := by
    push_cast
    have hsq : ∀ m ∈ I_M, (‖G m‖ : ℂ) ^ 2 = G m * starRingEnd ℂ (G m) := by
      intro m _; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [Finset.sum_congr rfl hsq]
    have hterm : ∀ m ∈ I_M,
        G m * starRingEnd ℂ (G m) =
        ∑ a₁ ∈ E', ∑ a₂ ∈ E', c a₁ * starRingEnd ℂ (c a₂) *
          ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N, β n₁ * starRingEnd ℂ (β n₂) *
            e ((m : ℝ) * (((a₂ : ℝ) * (n₂ : ℝ) - (a₁ : ℝ) * (n₁ : ℝ)) / (X : ℝ))) := by
      intro m _
      dsimp only [G]
      rw [map_sum]
      have hconj : ∀ a₂ : ℕ,
          starRingEnd ℂ (c a₂ * ∑ n₂ ∈ I_N, β n₂ * e (-(((a₂ * (m * n₂) : ℕ) : ℝ) / (X : ℝ)))) =
          starRingEnd ℂ (c a₂) * ∑ n₂ ∈ I_N, starRingEnd ℂ (β n₂) *
            e (((a₂ * (m * n₂) : ℕ) : ℝ) / (X : ℝ)) := by
        intro a₂
        rw [map_mul, map_sum]
        refine congrArg (starRingEnd ℂ (c a₂) * ·) (Finset.sum_congr rfl (fun n₂ _ => ?_))
        rw [map_mul]
        refine congrArg (starRingEnd ℂ (β n₂) * ·) ?_
        unfold e
        rw [← Complex.exp_conj]
        refine congrArg Complex.exp ?_
        simp [Complex.conj_I, map_ofNat]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a₁ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a₂ _ => ?_)
      rw [hconj a₂]
      have hpull :
          c a₁ * (∑ n₁ ∈ I_N, β n₁ * e (-(((a₁ * (m * n₁) : ℕ) : ℝ) / (X : ℝ)))) *
            (starRingEnd ℂ (c a₂) *
              ∑ n₂ ∈ I_N, starRingEnd ℂ (β n₂) * e (((a₂ * (m * n₂) : ℕ) : ℝ) / (X : ℝ))) =
          c a₁ * starRingEnd ℂ (c a₂) *
            ((∑ n₁ ∈ I_N, β n₁ * e (-(((a₁ * (m * n₁) : ℕ) : ℝ) / (X : ℝ)))) *
             (∑ n₂ ∈ I_N, starRingEnd ℂ (β n₂) * e (((a₂ * (m * n₂) : ℕ) : ℝ) / (X : ℝ)))) := by
        ring
      rw [hpull]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun n₁ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n₂ _ => ?_)
      have hexp : e (-(((a₁ * (m * n₁) : ℕ) : ℝ) / (X : ℝ))) *
          e (((a₂ * (m * n₂) : ℕ) : ℝ) / (X : ℝ)) =
          e ((m : ℝ) * (((a₂ : ℝ) * (n₂ : ℝ) - (a₁ : ℝ) * (n₁ : ℝ)) / (X : ℝ))) := by
        unfold e
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc β n₁ * e (-(((a₁ * (m * n₁) : ℕ) : ℝ) / (X : ℝ))) *
            (starRingEnd ℂ (β n₂) * e (((a₂ * (m * n₂) : ℕ) : ℝ) / (X : ℝ)))
          = β n₁ * starRingEnd ℂ (β n₂) *
              (e (-(((a₁ * (m * n₁) : ℕ) : ℝ) / (X : ℝ))) *
               e (((a₂ * (m * n₂) : ℕ) : ℝ) / (X : ℝ))) := by ring
        _ = β n₁ * starRingEnd ℂ (β n₂) *
              e ((m : ℝ) * (((a₂ : ℝ) * (n₂ : ℝ) - (a₁ : ℝ) * (n₁ : ℝ)) / (X : ℝ))) := by
            rw [hexp]
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a₂ _ => ?_)
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun n₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun n₂ _ => ?_)
    rw [← Finset.mul_sum]
  have hnorm_eq : ∑ m ∈ I_M, ‖G m‖ ^ 2 = ‖((∑ m ∈ I_M, ‖G m‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [hnorm_eq, hexpC]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₁ _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₂ _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ hn₁ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ hn₂ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj]
  have hβ12 : ‖β n₁‖ * ‖β n₂‖ ≤ 1 :=
    (mul_le_mul (hβ n₁ hn₁) (hβ n₂ hn₂) (norm_nonneg _) zero_le_one).trans (by norm_num)
  calc ‖β n₁‖ * ‖β n₂‖ * ‖∑ m ∈ I_M, e ((m : ℝ) * (((a₂ : ℝ) * (n₂ : ℝ) - (a₁ : ℝ) * (n₁ : ℝ)) / (X : ℝ)))‖
      ≤ 1 * ‖∑ m ∈ I_M, e ((m : ℝ) * (((a₂ : ℝ) * (n₂ : ℝ) - (a₁ : ℝ) * (n₁ : ℝ)) / (X : ℝ)))‖ :=
        mul_le_mul_of_nonneg_right hβ12 (norm_nonneg _)
    _ = ‖∑ m ∈ I_M, e ((m : ℝ) * (((a₂ : ℝ) * (n₂ : ℝ) - (a₁ : ℝ) * (n₁ : ℝ)) / (X : ℝ)))‖ := one_mul _
    _ ≤ dirichletKernelBound (M₂ - M₁ + 1) (((a₂ : ℝ) * (n₂ : ℝ) - (a₁ : ℝ) * (n₁ : ℝ)) / (X : ℝ)) :=
        norm_sum_e_Icc_le_kernel hM _

end BilinearCauchySchwarz

section LatticeDichotomy

/-- Rank-2 bad set `B₁(X, N, K)` of pairs `(a₁, a₂) ∈ E' × E'` admitting a simultaneous
rational approximation `q ≤ 100 * X / (N * K)` within `100 / (N * K * q)`. -/
noncomputable def simulApproxPairs (X : ℕ) (N K : ℝ) (E' : Finset ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (E' ×ˢ E').filter (fun p =>
    ∃ (q : ℕ) (b₁ b₂ : ℤ),
      1 ≤ q ∧ (q : ℝ) ≤ 100 * (X : ℝ) / (N * K) ∧
      |(p.1 : ℝ) / (X : ℝ) - (b₁ : ℝ) / (q : ℝ)| ≤ 100 / (N * K * (q : ℝ)) ∧
      |(p.2 : ℝ) / (X : ℝ) - (b₂ : ℝ) / (q : ℝ)| ≤ 100 / (N * K * (q : ℝ)))

/-- Helper: every vector `u` with `icross3 u0 u = 0` (`u0 ≠ 0`) is an integer multiple of the
primitive reduction `v0 = u0 / gcd(u0)`! -/
private lemma collinear_eq_smul_primitive (u0 u : IVec3) (hu0 : u0 ≠ (0, 0, 0))
    (hcr : icross3 u0 u = (0, 0, 0)) :
    let g : ℤ := (Nat.gcd u0.1.natAbs (Nat.gcd u0.2.1.natAbs u0.2.2.natAbs) : ℤ)
    let v0 : IVec3 := (u0.1 / g, u0.2.1 / g, u0.2.2 / g)
    v0 ≠ (0, 0, 0) ∧ ∃ m : ℤ, u = (m * v0.1, m * v0.2.1, m * v0.2.2) := by
  intro g v0
  have hg_nat_pos : 0 < Nat.gcd u0.1.natAbs (Nat.gcd u0.2.1.natAbs u0.2.2.natAbs) := by
    by_contra h0
    have heq0 : Nat.gcd u0.1.natAbs (Nat.gcd u0.2.1.natAbs u0.2.2.natAbs) = 0 := by omega
    have h1 : u0.1.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp heq0).1
    have h23 : Nat.gcd u0.2.1.natAbs u0.2.2.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp heq0).2
    have h2 : u0.2.1.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h23).1
    have h3 : u0.2.2.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h23).2
    have hz1 : u0.1 = 0 := Int.natAbs_eq_zero.mp h1
    have hz2 : u0.2.1 = 0 := Int.natAbs_eq_zero.mp h2
    have hz3 : u0.2.2 = 0 := Int.natAbs_eq_zero.mp h3
    exact hu0 (Prod.ext hz1 (Prod.ext hz2 hz3))
  have hg_pos : (0 : ℤ) < g := by dsimp [g]; exact_mod_cast hg_nat_pos
  have hg_dvd1 : g ∣ u0.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hg_dvd2 : g ∣ u0.2.1 :=
    Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hg_dvd3 : g ∣ u0.2.2 :=
    Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  have hu0_eq1 : g * v0.1 = u0.1 := Int.mul_ediv_cancel' hg_dvd1
  have hu0_eq2 : g * v0.2.1 = u0.2.1 := Int.mul_ediv_cancel' hg_dvd2
  have hu0_eq3 : g * v0.2.2 = u0.2.2 := Int.mul_ediv_cancel' hg_dvd3
  have hv0_ne : v0 ≠ (0, 0, 0) := by
    intro h0
    have h1 : v0.1 = 0 := congrArg Prod.fst h0
    have h2 : v0.2.1 = 0 := congrArg (fun x => x.2.1) h0
    have h3 : v0.2.2 = 0 := congrArg (fun x => x.2.2) h0
    rw [h1, mul_zero] at hu0_eq1
    rw [h2, mul_zero] at hu0_eq2
    rw [h3, mul_zero] at hu0_eq3
    exact hu0 (Prod.ext hu0_eq1.symm (Prod.ext hu0_eq2.symm hu0_eq3.symm))
  refine ⟨hv0_ne, ?_⟩
  -- Primitive gcd of v0 is 1
  have hv_gcd : Nat.gcd v0.1.natAbs (Nat.gcd v0.2.1.natAbs v0.2.2.natAbs) = 1 := by
    set d := Nat.gcd v0.1.natAbs (Nat.gcd v0.2.1.natAbs v0.2.2.natAbs)
    have hd1 : d ∣ v0.1.natAbs := Nat.gcd_dvd_left _ _
    have hd2 : d ∣ v0.2.1.natAbs := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hd3 : d ∣ v0.2.2.natAbs := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    set gn := Nat.gcd u0.1.natAbs (Nat.gcd u0.2.1.natAbs u0.2.2.natAbs)
    have hmul1 : gn * d ∣ u0.1.natAbs := by
      have : u0.1.natAbs = gn * v0.1.natAbs := by
        have := congrArg Int.natAbs hu0_eq1; simpa [Int.natAbs_mul, g, gn] using this.symm
      rw [this]; exact Nat.mul_dvd_mul_left gn hd1
    have hmul2 : gn * d ∣ u0.2.1.natAbs := by
      have : u0.2.1.natAbs = gn * v0.2.1.natAbs := by
        have := congrArg Int.natAbs hu0_eq2; simpa [Int.natAbs_mul, g, gn] using this.symm
      rw [this]; exact Nat.mul_dvd_mul_left gn hd2
    have hmul3 : gn * d ∣ u0.2.2.natAbs := by
      have : u0.2.2.natAbs = gn * v0.2.2.natAbs := by
        have := congrArg Int.natAbs hu0_eq3; simpa [Int.natAbs_mul, g, gn] using this.symm
      rw [this]; exact Nat.mul_dvd_mul_left gn hd3
    have hgdvd : gn * d ∣ gn := Nat.dvd_gcd hmul1 (Nat.dvd_gcd hmul2 hmul3)
    have hdle : gn * d ≤ gn := Nat.le_of_dvd hg_nat_pos hgdvd
    have hdpos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have h1 : v0.1 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hd0).1
      have h23 := (Nat.gcd_eq_zero_iff.mp hd0).2
      have h2 : v0.2.1 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h23).1
      have h3 : v0.2.2 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h23).2
      exact hv0_ne (Prod.ext h1 (Prod.ext h2 h3))
    nlinarith
  -- From icross3 u0 u = 0 and g > 0, we get icross3 v0 u = 0
  have hcrv : v0.2.1 * u.2.2 = v0.2.2 * u.2.1 ∧
      v0.2.2 * u.1 = v0.1 * u.2.2 ∧ v0.1 * u.2.1 = v0.2.1 * u.1 := by
    simp only [icross3, Prod.mk.injEq] at hcr
    rw [← hu0_eq1, ← hu0_eq2, ← hu0_eq3] at hcr
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  -- Bezout linear combination: c1*v0.1 + c2*v0.2.1 + c3*v0.2.2 = 1
  have hbez : ∃ c1 c2 c3 : ℤ, c1 * v0.1 + c2 * v0.2.1 + c3 * v0.2.2 = 1 := by
    set g23 := Nat.gcd v0.2.1.natAbs v0.2.2.natAbs
    have h1 := Nat.gcd_eq_gcd_ab v0.1.natAbs g23
    have h2 := Nat.gcd_eq_gcd_ab v0.2.1.natAbs v0.2.2.natAbs
    rw [hv_gcd] at h1
    have habs1 : (v0.1.natAbs : ℤ) = (if 0 ≤ v0.1 then 1 else -1) * v0.1 := by
      split_ifs with h <;> [simp [Int.natAbs_of_nonneg h]; omega]
    have habs2 : (v0.2.1.natAbs : ℤ) = (if 0 ≤ v0.2.1 then 1 else -1) * v0.2.1 := by
      split_ifs with h <;> [simp [Int.natAbs_of_nonneg h]; omega]
    have habs3 : (v0.2.2.natAbs : ℤ) = (if 0 ≤ v0.2.2 then 1 else -1) * v0.2.2 := by
      split_ifs with h <;> [simp [Int.natAbs_of_nonneg h]; omega]
    refine ⟨Nat.gcdA v0.1.natAbs g23 * (if 0 ≤ v0.1 then 1 else -1),
      Nat.gcdB v0.1.natAbs g23 * Nat.gcdA v0.2.1.natAbs v0.2.2.natAbs * (if 0 ≤ v0.2.1 then 1 else -1),
      Nat.gcdB v0.1.natAbs g23 * Nat.gcdB v0.2.1.natAbs v0.2.2.natAbs * (if 0 ≤ v0.2.2 then 1 else -1), ?_⟩
    have hcomb : (1 : ℤ) = (v0.1.natAbs : ℤ) * Nat.gcdA v0.1.natAbs g23 +
        ((v0.2.1.natAbs : ℤ) * Nat.gcdA v0.2.1.natAbs v0.2.2.natAbs +
         (v0.2.2.natAbs : ℤ) * Nat.gcdB v0.2.1.natAbs v0.2.2.natAbs) * Nat.gcdB v0.1.natAbs g23 := by
      rw [← h2]; exact_mod_cast h1
    rw [habs1, habs2, habs3] at hcomb
    linarith
  rcases hbez with ⟨c1, c2, c3, hc⟩
  refine ⟨c1 * u.1 + c2 * u.2.1 + c3 * u.2.2, ?_⟩
  ext
  · have : (c1 * u.1 + c2 * u.2.1 + c3 * u.2.2) * v0.1 =
        (c1 * v0.1 + c2 * v0.2.1 + c3 * v0.2.2) * u.1 := by
      linear_combination c2 * hcrv.2.2 + c3 * hcrv.2.1.symm
    rw [hc, one_mul] at this; exact this.symm
  · have : (c1 * u.1 + c2 * u.2.1 + c3 * u.2.2) * v0.2.1 =
        (c1 * v0.1 + c2 * v0.2.1 + c3 * v0.2.2) * u.2.1 := by
      linear_combination c1 * hcrv.2.2.symm + c3 * hcrv.1
    rw [hc, one_mul] at this; exact this.symm
  · have : (c1 * u.1 + c2 * u.2.1 + c3 * u.2.2) * v0.2.2 =
        (c1 * v0.1 + c2 * v0.2.1 + c3 * v0.2.2) * u.2.2 := by
      linear_combination c1 * hcrv.2.1 + c2 * hcrv.1.symm
    rw [hc, one_mul] at this; exact this.symm

/-- **Unified Lattice Dichotomy (Maynard Lemmas 13.2 + 14.1 + 15.1)**:
For any pair `(a₁, a₂) ∈ E' × E'` (`a₁, a₂ < X`) and any finite set `S ⊆ ℤ³` of lattice
solutions with `norm3 u ≤ N` and `|u.1 * a₁ + u.2.1 * a₂ + u.2.2 * X| ≤ delta * X`:
if `2 * delta * K * N^2 ≤ #S` (with `K ≥ 800`, `200 < N * K`, `N / X ≤ delta ≤ N`),
then `(a₁, a₂)` lies in `lineConcentratedPairs X N delta K E' ∪ simulApproxPairs X N K E'`. -/
theorem pair_solutions_dichotomy {X : ℕ} {N delta K : ℝ} {E' : Finset ℕ} {a₁ a₂ : ℕ}
    (hX : 1 ≤ X) (hN : 1 ≤ N) (hd : N / (X : ℝ) ≤ delta) (hdN : delta ≤ N)
    (hK : 800 ≤ K) (hNK : 200 < N * K)
    (ha₁ : a₁ ∈ E') (ha₂ : a₂ ∈ E') (ha₁X : a₁ < X) (ha₂X : a₂ < X)
    (S : Finset IVec3)
    (hS : ∀ u ∈ S, norm3 (toVec3 u) ≤ N ∧
      |(u.1 : ℝ) * (a₁ : ℝ) + (u.2.1 : ℝ) * (a₂ : ℝ) + (u.2.2 : ℝ) * (X : ℝ)| ≤ delta * (X : ℝ))
    (hcard : 2 * delta * K * N ^ 2 ≤ (S.card : ℝ)) :
    (a₁, a₂) ∈ lineConcentratedPairs X N delta K E' ∪ simulApproxPairs X N K E' := by
  classical
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hNpos : (0 : ℝ) < N := by linarith
  have hd_pos : 0 < delta := lt_of_lt_of_le (div_pos hNpos hXpos) hd
  let v_raw : Vec3 := ((a₁ : ℝ), (a₂ : ℝ), (X : ℝ))
  have hv_ge : (X : ℝ) ≤ norm3 v_raw := by
    have hsq : (X : ℝ) ^ 2 ≤ normSq3 v_raw := by
      simp only [normSq3, v_raw]; nlinarith [sq_nonneg (a₁ : ℝ), sq_nonneg (a₂ : ℝ)]
    rw [← Real.sqrt_sq hXpos.le]; exact Real.sqrt_le_sqrt hsq
  have hv_pos : 0 < norm3 v_raw := lt_of_lt_of_le hXpos hv_ge
  let t : Vec3 := smul3 (1 / norm3 v_raw) v_raw
  have ht : normSq3 t = 1 := by
    dsimp [t]
    rw [normSq3_smul, one_div, inv_pow, norm3_sq]
    have hne : normSq3 v_raw ≠ 0 := by rw [← norm3_sq]; exact pow_ne_zero 2 hv_pos.ne'
    field_simp [hne]
  have hS_t : ∀ u ∈ S, norm3 (toVec3 u) ≤ N ∧ |dot3 (toVec3 u) t| ≤ delta := by
    intro u hu
    refine ⟨(hS u hu).1, ?_⟩
    have hdot : dot3 (toVec3 u) t =
        ((u.1 : ℝ) * (a₁ : ℝ) + (u.2.1 : ℝ) * (a₂ : ℝ) + (u.2.2 : ℝ) * (X : ℝ)) / norm3 v_raw := by
      dsimp [t, v_raw, dot3, smul3, toVec3]; ring
    rw [hdot, abs_div, abs_of_pos hv_pos]
    calc |(u.1 : ℝ) * (a₁ : ℝ) + (u.2.1 : ℝ) * (a₂ : ℝ) + (u.2.2 : ℝ) * (X : ℝ)| / norm3 v_raw
        ≤ (delta * (X : ℝ)) / (X : ℝ) :=
          div_le_div₀ (by positivity) (hS u hu).2 hXpos hv_ge
      _ = delta := mul_div_cancel_right₀ delta hXpos.ne'
  obtain ⟨u1, u2, hfilt_card, hrank1, hrank2⟩ :=
    geometry_of_numbers_3d t ht hN hd_pos hdN (by linarith : 800 ≤ 2 * K) S hS_t
      (by linarith)
  by_cases hcr : icross3 u1 u2 = (0, 0, 0)
  · -- Rank 1: all vectors in S are collinear -> lineConcentratedPairs
    refine Finset.mem_union_left _ ?_
    have hall_cr := hrank1 hcr
    unfold lineConcentratedPairs
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha₁, ha₂⟩, ?_⟩
    by_cases hnz : ∃ u0 ∈ S, u0 ≠ (0, 0, 0)
    · rcases hnz with ⟨u0, hu0_S, hu0_ne⟩
      set gn : ℕ := Nat.gcd u0.1.natAbs (Nat.gcd u0.2.1.natAbs u0.2.2.natAbs)
      have hg_pos : 0 < gn := by
        by_contra h0
        have hg0 : gn = 0 := by omega
        have h1 : u0.1 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg0).1
        have h23 := (Nat.gcd_eq_zero_iff.mp hg0).2
        have h2 : u0.2.1 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h23).1
        have h3 : u0.2.2 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h23).2
        exact hu0_ne (Prod.ext h1 (Prod.ext h2 h3))
      set v0 : IVec3 := (u0.1 / (gn : ℤ), u0.2.1 / (gn : ℤ), u0.2.2 / (gn : ℤ))
      have hv0_ne : v0 ≠ (0, 0, 0) := by
        intro h0
        have h1 : (gn : ℤ) ∣ u0.1 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
        have h2 : (gn : ℤ) ∣ u0.2.1 :=
          Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        have h3 : (gn : ℤ) ∣ u0.2.2 :=
          Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
        simp only [v0, Prod.mk.injEq] at h0
        have hu1 : u0.1 = 0 := by rw [← Int.mul_ediv_cancel' h1, h0.1, mul_zero]
        have hu2 : u0.2.1 = 0 := by rw [← Int.mul_ediv_cancel' h2, h0.2.1, mul_zero]
        have hu3 : u0.2.2 = 0 := by rw [← Int.mul_ediv_cancel' h3, h0.2.2, mul_zero]
        exact hu0_ne (Prod.ext hu1 (Prod.ext hu2 hu3))
      have hmult : ∀ u ∈ S, ∃ m : ℤ, u = (m * v0.1, m * v0.2.1, m * v0.2.2) := fun u hu =>
        (collinear_eq_smul_primitive u0 u hu0_ne (hall_cr u0 hu0_S u hu)).2
      let f : IVec3 → ℤ := fun u =>
        if hu : u ∈ S then Classical.choose (hmult u hu) else 0
      let Mset : Finset ℤ := S.image f
      have hf_eq : ∀ u (hu : u ∈ S), u = (f u * v0.1, f u * v0.2.1, f u * v0.2.2) := by
        intro u hu
        dsimp only [f]; simp only [hu, ↓reduceDIte]
        exact Classical.choose_spec (hmult u hu)
      have hf_inj : Set.InjOn f (S : Set IVec3) := by
        intro u1 hu1 u2 hu2 hfeq
        have he1 := hf_eq u1 hu1
        have he2 := hf_eq u2 hu2
        rw [hfeq] at he1
        exact he1.trans he2.symm
      refine ⟨v0, Mset, hv0_ne, ?_, ?_⟩
      · intro m hm
        rcases Finset.mem_image.mp hm with ⟨u, huS, rfl⟩
        have hueq := hf_eq u huS
        have hvec : smul3 (f u : ℝ) (toVec3 v0) = toVec3 u := by
          conv_rhs => rw [hueq]
          dsimp [smul3, toVec3]; push_cast; rfl
        have hlin : (f u : ℝ) * ((v0.1 : ℝ) * (a₁ : ℝ) + (v0.2.1 : ℝ) * (a₂ : ℝ) +
            (v0.2.2 : ℝ) * (X : ℝ)) =
            (u.1 : ℝ) * (a₁ : ℝ) + (u.2.1 : ℝ) * (a₂ : ℝ) + (u.2.2 : ℝ) * (X : ℝ) := by
          conv_rhs => rw [hueq]
          push_cast; ring
        rw [hvec, hlin]
        exact hS u huS
      · have hcard_eq : Mset.card = S.card := Finset.card_image_of_injOn hf_inj
        rw [hcard_eq]
        nlinarith [sq_nonneg N]
    · -- Every u ∈ S is (0, 0, 0), so S.card ≤ 1 and delta * N^2 * K ≤ 1/2 ≤ 1
      have hS_sub : S ⊆ {(0, 0, 0)} := by
        intro u hu
        rw [Finset.mem_singleton]
        by_contra hne
        exact hnz ⟨u, hu, hne⟩
      have hS_le1 : S.card ≤ 1 := (Finset.card_le_card hS_sub).trans (by simp)
      refine ⟨(1, 0, 0), {0}, by decide, ?_, ?_⟩
      · intro m hm
        rw [Finset.mem_singleton.mp hm]
        refine ⟨?_, ?_⟩
        · have : smul3 ((0 : ℤ) : ℝ) (toVec3 (1, 0, 0)) = (0, 0, 0) := by
            simp [smul3, toVec3]
          rw [this, norm3, normSq3]; simp; linarith
        · simp; positivity
      · simp only [Finset.card_singleton, Nat.cast_one]
        have hS_le1R : (S.card : ℝ) ≤ 1 := by exact_mod_cast hS_le1
        nlinarith [sq_nonneg N]
  · -- Rank 2: simultaneous rational approximation -> simulApproxPairs
    refine Finset.mem_union_right _ ?_
    obtain ⟨hu1_le, hu2_le, hbasis⟩ := hrank2 hcr
    have hsim := lattice_simultaneous_approx (X := (X : ℝ)) (N := N) (delta := delta) (K := K)
      (a1 := (a₁ : ℤ)) (a2 := (a₂ : ℤ))
      (by exact_mod_cast hX) hN hd hdN (by linarith) hNK
      (by positivity) (by exact_mod_cast ha₁X.le)
      (by positivity) (by exact_mod_cast ha₂X.le)
      u1 u2 hcr hbasis (S.filter (fun u => idet3 u1 u2 u = 0))
      (fun u hu => by
        rcases Finset.mem_filter.mp hu with ⟨huS, hdet⟩
        exact ⟨hdet, (hS u huS).1, by simpa using (hS u huS).2⟩)
      (by linarith)
      hu1_le hu2_le
    unfold simulApproxPairs
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha₁, ha₂⟩, ?_⟩
    simpa using hsim

end LatticeDichotomy

/-- When `3 * X / (N^2 * K) < 1`, `lineConcentratedPairs X N delta K E'` is empty because
every nonzero integer vector `(v₁, v₂, v₃, v₄)` has `max |vᵢ| ≥ 1`. -/
lemma lineConcentratedPairs_eq_empty_of_lt_one {X : ℕ} {N delta K : ℝ} {E' : Finset ℕ}
    (hX : 1 ≤ X) (hN : 1 ≤ N) (hd : N / (X : ℝ) ≤ delta) (hK : 1 ≤ K)
    (h3 : 3 ≤ delta * N ^ 2 * K) (hlt : 3 * (X : ℝ) / (N ^ 2 * K) < 1) :
    lineConcentratedPairs X N delta K E' = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hpf := Finset.mem_filter.mp hp
  obtain ⟨v0, Mset, hv0, hM, hcard⟩ := hpf.2
  have hX_R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  obtain ⟨v1, v2, v3, v4, hnz, hv1, hv2, hv3, hv4, _⟩ :=
    line_low_height_plane (X := (X : ℝ)) (N := N) (delta := delta) (K := K)
      (a1 := (p.1 : ℤ)) (a2 := (p.2 : ℤ)) (Xint := (X : ℤ))
      (by simp) hX_R hN hd hK h3 v0 hv0 Mset (fun m hm => by simpa using hM m hm) hcard
  have hz : ∀ v : ℤ, |(v : ℝ)| < 1 → v = 0 := by
    intro v hv
    have h1 : |v| < 1 := by exact_mod_cast hv
    exact Int.abs_lt_one_iff.mp h1
  rcases hnz with h | h | h | h
  · exact h (hz v1 (hv1.trans_lt hlt))
  · exact h (hz v2 (hv2.trans_lt hlt))
  · exact h (hz v3 (hv3.trans_lt hlt))
  · exact h (hz v4 (hv4.trans_lt hlt))

lemma sum_biUnion_le_sum_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (g : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ T.biUnion g, f b ≤ ∑ a ∈ T, ∑ b ∈ g a, f b := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun := Finset.sum_union_inter (s₁ := g a) (s₂ := T.biUnion g) (f := f)
    have hinter : 0 ≤ ∑ b ∈ g a ∩ T.biUnion g, f b := Finset.sum_nonneg fun b _ => hf b
    linarith only [hun, hinter, ih]

section SliceReduction

/-- Helper: map solutions `(n₁, n₂) ∈ I_N × I_N` of `distInt((a₂*n₂ - a₁*n₁)/X) ≤ delta`
into `lineConcentratedPairs ∪ simulApproxPairs`. -/
private lemma bad_pair_mem_dichotomy {X N_max : ℕ} {delta K : ℝ}
    (hX1 : 1 ≤ X) (hNmax : 4 ≤ N_max)
    (hNX_le : (3 * (N_max : ℝ)) / (X : ℝ) ≤ delta) (hdelta_le : delta ≤ 3 * (N_max : ℝ))
    (hK_ge_800 : 800 ≤ K) (hNK_gt : 200 < (3 * (N_max : ℝ)) * K)
    (E' I_N : Finset ℕ) (hE'_sub : E' ⊆ Finset.range X)
    (hI_N : ∀ n ∈ I_N, 1 ≤ n ∧ n ≤ N_max)
    {p : ℕ × ℕ} (ha1E : p.1 ∈ E') (ha2E : p.2 ∈ E')
    (hsol_card : 2 * delta * K * (3 * (N_max : ℝ)) ^ 2 ≤
      (((I_N ×ˢ I_N).filter (fun q =>
        distInt (((p.2 : ℝ) * (q.2 : ℝ) - (p.1 : ℝ) * (q.1 : ℝ)) / (X : ℝ)) ≤ delta)).card : ℝ)) :
    p ∈ lineConcentratedPairs X (3 * (N_max : ℝ)) delta K E' ∪
      simulApproxPairs X (3 * (N_max : ℝ)) K E' := by
  classical
  set N : ℝ := 3 * (N_max : ℝ)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hN1 : 1 ≤ N := by
    have h4 : (4 : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast hNmax
    dsimp [N]; linarith
  have ha1X : p.1 < X := Finset.mem_range.mp (hE'_sub ha1E)
  have ha2X : p.2 < X := Finset.mem_range.mp (hE'_sub ha2E)
  set Sol : Finset (ℕ × ℕ) := (I_N ×ˢ I_N).filter (fun q =>
    distInt (((p.2 : ℝ) * (q.2 : ℝ) - (p.1 : ℝ) * (q.1 : ℝ)) / (X : ℝ)) ≤ delta)
  let toU : ℕ × ℕ → IVec3 := fun q =>
    ((q.1 : ℤ), -(q.2 : ℤ), -round ((((q.1 : ℝ) * (p.1 : ℝ) - (q.2 : ℝ) * (p.2 : ℝ)) / (X : ℝ))))
  have htoU_inj : Set.InjOn toU (Sol : Set (ℕ × ℕ)) := by
    intro q₁ _ q₂ _ heq
    dsimp [toU] at heq
    have h1 : (q₁.1 : ℤ) = (q₂.1 : ℤ) := congrArg Prod.fst heq
    have h2 : -(q₁.2 : ℤ) = -(q₂.2 : ℤ) := congrArg (fun x => x.2.1) heq
    exact Prod.ext (by omega) (by omega)
  set S_lat : Finset IVec3 := Sol.image toU
  have hS_lat_card : (S_lat.card : ℝ) = (Sol.card : ℝ) := by
    exact_mod_cast Finset.card_image_of_injOn htoU_inj
  have hS_lat_spec : ∀ u ∈ S_lat, norm3 (toVec3 u) ≤ N ∧
      |(u.1 : ℝ) * (p.1 : ℝ) + (u.2.1 : ℝ) * (p.2 : ℝ) + (u.2.2 : ℝ) * (X : ℝ)| ≤ delta * (X : ℝ) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨q, hq, rfl⟩
    rcases Finset.mem_filter.mp hq with ⟨hq_prod, hq_dist⟩
    rcases Finset.mem_product.mp hq_prod with ⟨hn1, hn2⟩
    have hn1_le : (q.1 : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast (hI_N q.1 hn1).2
    have hn2_le : (q.2 : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast (hI_N q.2 hn2).2
    set θ : ℝ := ((q.1 : ℝ) * (p.1 : ℝ) - (q.2 : ℝ) * (p.2 : ℝ)) / (X : ℝ)
    have hdist_θ : distInt θ ≤ delta := by
      have hneg : θ = -(((p.2 : ℝ) * (q.2 : ℝ) - (p.1 : ℝ) * (q.1 : ℝ)) / (X : ℝ)) := by
        dsimp [θ]; ring
      rw [hneg, distInt_neg]; exact hq_dist
    have hlin : |((q.1 : ℝ) * (p.1 : ℝ) + (-(q.2 : ℝ)) * (p.2 : ℝ) +
          (-(round θ : ℝ)) * (X : ℝ))| ≤ delta * (X : ℝ) := by
      have hrew : (q.1 : ℝ) * (p.1 : ℝ) + (-(q.2 : ℝ)) * (p.2 : ℝ) + (-(round θ : ℝ)) * (X : ℝ) =
          (X : ℝ) * (θ - (round θ : ℝ)) := by dsimp [θ]; field_simp [hXpos.ne']; ring
      rw [hrew, abs_mul, abs_of_pos hXpos]
      exact (mul_le_mul_of_nonneg_left hdist_θ hXpos.le).trans_eq (mul_comm _ _)
    refine ⟨?_, by simpa [toU] using hlin⟩
    have hθ_abs : |θ| ≤ (N_max : ℝ) := by
      dsimp [θ]; rw [abs_div, abs_of_pos hXpos, div_le_iff₀ hXpos]
      have ha1R : (p.1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast ha1X.le
      have ha2R : (p.2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast ha2X.le
      have h1 : (q.1 : ℝ) * (p.1 : ℝ) ≤ (N_max : ℝ) * (X : ℝ) :=
        mul_le_mul hn1_le ha1R (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h2 : (q.2 : ℝ) * (p.2 : ℝ) ≤ (N_max : ℝ) * (X : ℝ) :=
        mul_le_mul hn2_le ha2R (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [abs_le]; constructor <;> nlinarith only [h1, h2, Nat.cast_nonneg (α := ℝ) q.1,
        Nat.cast_nonneg (α := ℝ) q.2, Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
    have hround_abs : |(round θ : ℝ)| ≤ (N_max : ℝ) + 1 := by
      have h1 := abs_sub_round θ
      have h2 := abs_add_le ((round θ : ℝ) - θ) θ
      rw [sub_add_cancel, abs_sub_comm] at h2
      linarith
    have hsq : normSq3 (toVec3 (toU q)) ≤ N ^ 2 := by
      dsimp [normSq3, toVec3, toU, N]
      push_cast
      have h1 : (q.1 : ℝ) ^ 2 ≤ (N_max : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn1_le 2
      have h2 : (-(q.2 : ℝ)) ^ 2 ≤ (N_max : ℝ) ^ 2 := by rw [neg_sq]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hn2_le 2
      have h3 : (-(round θ : ℝ)) ^ 2 ≤ ((N_max : ℝ) + 1) ^ 2 := by
        rw [neg_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hround_abs 2
      have hN4 : (4 : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast hNmax
      nlinarith only [h1, h2, h3, hN4]
    unfold norm3
    calc Real.sqrt (normSq3 (toVec3 (toU q))) ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt hsq
      _ = N := Real.sqrt_sq hNpos.le
  exact pair_solutions_dichotomy hX1 hN1 hNX_le hdelta_le hK_ge_800 hNK_gt
    ha1E ha2E ha1X ha2X S_lat hS_lat_spec (by rw [hS_lat_card]; exact hsol_card)

/-- Helper: Cauchy-Schwarz + dyadic `delta` pigeonhole producing `delta ∈ [12/L, 12]`
with `((#E' * S₀)^2) / (4 * k) ≤ L * (12 / delta) * ∑ p ∈ E' × E', #(Sol p delta)`. -/
private lemma slice_dyadic_delta_exists {Y k M₁ M₂ N_max : ℕ} (hk : 3 ≤ k) (hY : 1 ≤ Y) (hYk : 4 * Y < 2 ^ (4*k)) (hM : M₁ ≤ M₂)
    (hNmax : 4 ≤ N_max)
    (hprod_box : ((M₂ - M₁ + 1 : ℕ) : ℝ) * (N_max : ℝ) ≤ 4 * ((Y : ℕ) : ℝ))
    (E' I_N : Finset ℕ) (α β : ℕ → ℂ)
    (hα : ∀ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ≤ 1) (hβ : ∀ n ∈ I_N, ‖β n‖ ≤ 1)
    {S₀ : ℝ} (hS₀_pos : 0 < S₀)
    (hS_lo : ∀ a ∈ E', S₀ ≤ ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ I_N,
        α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / ((Y : ℕ) : ℝ)))‖) :
    let X : ℕ := Y
    let L : ℕ := M₂ - M₁ + 1
    ∃ delta : ℝ,
      12 / (L : ℝ) ≤ delta ∧ delta ≤ 12 ∧
      ((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ)) ≤
        (L : ℝ) * (12 / delta) *
          ∑ p ∈ E' ×ˢ E',
            (((I_N ×ˢ I_N).filter (fun q =>
              distInt (((p.2 : ℝ) * (q.2 : ℝ) - (p.1 : ℝ) * (q.1 : ℝ)) / (X : ℝ)) ≤ delta)).card : ℝ) := by
  classical
  intro X L
  have hX1 : 1 ≤ X := hY
  have hL1 : 1 ≤ L := by dsimp [L]; omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  let Sfn : ℕ → ℂ := fun a =>
    ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ I_N, α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / (X : ℝ)))
  let c : ℕ → ℂ := fun a => if Sfn a = 0 then 0 else starRingEnd ℂ (Sfn a) / (‖Sfn a‖ : ℂ)
  have hc_norm : ∀ a ∈ E', ‖c a‖ = 1 := by
    intro a ha
    have hpos : 0 < ‖Sfn a‖ := lt_of_lt_of_le hS₀_pos (hS_lo a ha)
    have hnz : Sfn a ≠ 0 := norm_pos_iff.mp hpos
    dsimp [c]; simp only [hnz, ↓reduceIte, norm_div, RCLike.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hpos, div_self hpos.ne']
  have hcs_lhs : ((E'.card : ℝ) * S₀) ^ 2 ≤ ‖∑ a ∈ E', c a * Sfn a‖ ^ 2 := by
    have hsum_eq : ∑ a ∈ E', c a * Sfn a = ((∑ a ∈ E', ‖Sfn a‖ : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun a ha => ?_
      have hpos : 0 < ‖Sfn a‖ := lt_of_lt_of_le hS₀_pos (hS_lo a ha)
      have hnz : Sfn a ≠ 0 := norm_pos_iff.mp hpos
      dsimp [c]; simp only [hnz, ↓reduceIte]
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq]
      have hneC : (‖Sfn a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      field_simp [hneC]
    rw [hsum_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    have hge : (E'.card : ℝ) * S₀ ≤ ∑ a ∈ E', ‖Sfn a‖ := by
      calc (E'.card : ℝ) * S₀ = ∑ _a ∈ E', S₀ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ E', ‖Sfn a‖ := Finset.sum_le_sum hS_lo
    exact pow_le_pow_left₀ (by positivity) hge 2
  have hbcs := bilinear_cauchy_schwarz_box (X := X) hM E' I_N c α β hα hβ
  have hcs_clean :
      ((E'.card : ℝ) * S₀) ^ 2 ≤
        (L : ℝ) * ∑ p ∈ E' ×ˢ E',
          ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
            dirichletKernelBound L (((p.2 : ℝ) * (n₂ : ℝ) - (p.1 : ℝ) * (n₁ : ℝ)) / (X : ℝ)) := by
    refine hcs_lhs.trans (hbcs.trans_eq ?_)
    congr 1
    symm
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a₁ ha₁ => Finset.sum_congr rfl fun a₂ ha₂ => ?_
    rw [hc_norm a₁ ha₁, hc_norm a₂ ha₂, one_mul, one_mul]
  set Jd : ℕ := Nat.log 2 L + 1
  have hJd_pos : 1 ≤ Jd := by dsimp [Jd]; omega
  have hL_lt_2 : L < 2 ^ (4 * k) := by
    have h1 : L ≤ 4 * X := by
      have hN1 : (1 : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast (show 1 ≤ N_max by omega)
      have hLR : (L : ℝ) ≤ 4 * (X : ℝ) := by nlinarith only [hprod_box, hN1, hLpos]
      exact_mod_cast hLR
    exact lt_of_le_of_lt h1 hYk
  have hJd_le_4k : Jd ≤ 4 * k := by
    have hlog : Nat.log 2 L < 4 * k := Nat.log_lt_of_lt_pow (by omega) hL_lt_2
    dsimp [Jd]; omega
  let δfn : ℕ → ℝ := fun j => (2 : ℝ) ^ j * (12 / (L : ℝ))
  let Sol : ℕ × ℕ → ℝ → Finset (ℕ × ℕ) := fun p d =>
    (I_N ×ˢ I_N).filter (fun q =>
      distInt (((p.2 : ℝ) * (q.2 : ℝ) - (p.1 : ℝ) * (q.1 : ℝ)) / (X : ℝ)) ≤ d)
  have hkern_pt : ∀ θ : ℝ,
      dirichletKernelBound L θ ≤
        ∑ j ∈ Finset.range Jd, if distInt θ ≤ δfn j then 12 / δfn j else 0 := by
    intro θ
    have hterm_nn : ∀ j, 0 ≤ (if distInt θ ≤ δfn j then 12 / δfn j else 0) := fun j => by
      split_ifs
      · dsimp [δfn]; positivity
      · exact le_rfl
    by_cases h0 : distInt θ ≤ δfn 0
    · have hval : 12 / δfn 0 = (L : ℝ) := by dsimp [δfn]; field_simp [hLpos.ne']
      have hdk : dirichletKernelBound L θ ≤ (L : ℝ) := by
        unfold dirichletKernelBound
        split_ifs
        · exact le_rfl
        · exact min_le_left _ _
      calc dirichletKernelBound L θ ≤ (L : ℝ) := hdk
        _ = if distInt θ ≤ δfn 0 then 12 / δfn 0 else 0 := by simp only [h0, ↓reduceIte, hval]
        _ ≤ ∑ j ∈ Finset.range Jd, if distInt θ ≤ δfn j then 12 / δfn j else 0 :=
            Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_range.mpr hJd_pos)
    · push Not at h0
      have hd_pos : 0 < distInt θ := lt_trans (by dsimp [δfn]; positivity) h0
      have htop : distInt θ ≤ δfn (Jd - 1) := by
        have h1 : (L : ℝ) < 2 * (2 : ℝ) ^ (Jd - 1) := by
          have hlt : L < 2 ^ Jd := Nat.lt_pow_succ_log_self (by norm_num) L
          have hpow : (2 : ℕ) ^ Jd = 2 * 2 ^ (Jd - 1) := by
            conv_lhs => rw [show Jd = (Jd - 1) + 1 by omega, pow_succ, mul_comm]
          rw [hpow] at hlt; exact_mod_cast hlt
        have h6 : (6 : ℝ) ≤ δfn (Jd - 1) := by
          dsimp [δfn]; rw [mul_div_assoc', le_div_iff₀ hLpos]; linarith
        linarith [distInt_le_half θ]
      have hex : ∃ j, j < Jd ∧ distInt θ ≤ δfn j := ⟨Jd - 1, by omega, htop⟩
      let j₀ := Nat.find hex
      have hj₀_spec : j₀ < Jd ∧ distInt θ ≤ δfn j₀ := Nat.find_spec hex
      have hj₀_pos : 1 ≤ j₀ := by
        by_contra h1
        have hz : j₀ = 0 := by omega
        rw [hz] at hj₀_spec
        linarith [hj₀_spec.2, h0]
      have hj₀_prev : δfn (j₀ - 1) < distInt θ := by
        have hnot := Nat.find_min hex (show j₀ - 1 < j₀ by omega)
        push Not at hnot; exact hnot (by omega)
      have hdk : dirichletKernelBound L θ ≤ 12 / δfn j₀ := by
        unfold dirichletKernelBound
        simp only [hd_pos.ne', ↓reduceIte]
        refine (min_le_right _ _).trans ?_
        have h2prev : δfn j₀ = 2 * δfn (j₀ - 1) := by
          dsimp [δfn]; conv_lhs => rw [show j₀ = (j₀ - 1) + 1 by omega, pow_succ]
          ring
        rw [h2prev]
        have hprev_pos : 0 < δfn (j₀ - 1) := by dsimp [δfn]; positivity
        calc 1 / (2 * distInt θ) ≤ 1 / (2 * δfn (j₀ - 1)) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
          _ ≤ 12 / (2 * δfn (j₀ - 1)) :=
              div_le_div_of_nonneg_right (by norm_num) (by positivity)
      calc dirichletKernelBound L θ ≤ 12 / δfn j₀ := hdk
        _ = if distInt θ ≤ δfn j₀ then 12 / δfn j₀ else 0 := by simp only [hj₀_spec.2, ↓reduceIte]
        _ ≤ ∑ j ∈ Finset.range Jd, if distInt θ ≤ δfn j then 12 / δfn j else 0 :=
            Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_range.mpr hj₀_spec.1)
  have hsum_j :
      ((E'.card : ℝ) * S₀) ^ 2 ≤
        ∑ j ∈ Finset.range Jd, (L : ℝ) * (12 / δfn j) * ∑ p ∈ E' ×ˢ E', ((Sol p (δfn j)).card : ℝ) := by
    refine hcs_clean.trans ?_
    have hinner : ∀ p ∈ E' ×ˢ E',
        ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
          dirichletKernelBound L (((p.2 : ℝ) * (n₂ : ℝ) - (p.1 : ℝ) * (n₁ : ℝ)) / (X : ℝ)) ≤
        ∑ j ∈ Finset.range Jd, (12 / δfn j) * ((Sol p (δfn j)).card : ℝ) := by
      intro p _
      rw [← Finset.sum_product']
      calc ∑ q ∈ I_N ×ˢ I_N,
            dirichletKernelBound L (((p.2 : ℝ) * (q.2 : ℝ) - (p.1 : ℝ) * (q.1 : ℝ)) / (X : ℝ))
          ≤ ∑ q ∈ I_N ×ˢ I_N, ∑ j ∈ Finset.range Jd,
              if distInt (((p.2 : ℝ) * (q.2 : ℝ) - (p.1 : ℝ) * (q.1 : ℝ)) / (X : ℝ)) ≤ δfn j
              then 12 / δfn j else 0 := Finset.sum_le_sum fun q _ => hkern_pt _
        _ = ∑ j ∈ Finset.range Jd, ∑ q ∈ I_N ×ˢ I_N,
              if distInt (((p.2 : ℝ) * (q.2 : ℝ) - (p.1 : ℝ) * (q.1 : ℝ)) / (X : ℝ)) ≤ δfn j
              then 12 / δfn j else 0 := Finset.sum_comm
        _ = ∑ j ∈ Finset.range Jd, (12 / δfn j) * ((Sol p (δfn j)).card : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    calc (L : ℝ) * ∑ p ∈ E' ×ˢ E', ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
          dirichletKernelBound L (((p.2 : ℝ) * (n₂ : ℝ) - (p.1 : ℝ) * (n₁ : ℝ)) / (X : ℝ))
        ≤ (L : ℝ) * ∑ p ∈ E' ×ˢ E', ∑ j ∈ Finset.range Jd, (12 / δfn j) * ((Sol p (δfn j)).card : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) hLpos.le
      _ = ∑ j ∈ Finset.range Jd, (L : ℝ) * (12 / δfn j) * ∑ p ∈ E' ×ˢ E', ((Sol p (δfn j)).card : ℝ) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, mul_assoc]
  have hex_j : ∃ j₀ ∈ Finset.range Jd,
      ((E'.card : ℝ) * S₀) ^ 2 / (Jd : ℝ) ≤
        (L : ℝ) * (12 / δfn j₀) * ∑ p ∈ E' ×ˢ E', ((Sol p (δfn j₀)).card : ℝ) := by
    by_contra hnone; push Not at hnone
    have hlt : ∑ j ∈ Finset.range Jd, (L : ℝ) * (12 / δfn j) * ∑ p ∈ E' ×ˢ E', ((Sol p (δfn j)).card : ℝ) <
        ∑ _j ∈ Finset.range Jd, ((E'.card : ℝ) * S₀) ^ 2 / (Jd : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hnone
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ (by exact_mod_cast (show Jd ≠ 0 by omega) : (Jd : ℝ) ≠ 0)] at hlt
    linarith
  rcases hex_j with ⟨j₀, hj₀, hδ_sum⟩
  set delta : ℝ := δfn j₀
  have hdelta_lo : 12 / (L : ℝ) ≤ delta := by
    dsimp [delta, δfn]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j₀ := one_le_pow₀ (by norm_num)
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 12) hLpos]
  have hdelta_hi : delta ≤ 12 := by
    dsimp [delta, δfn]
    have hj_le : j₀ ≤ Nat.log 2 L := by have := Finset.mem_range.mp hj₀; dsimp [Jd] at this; omega
    have h2j : (2 : ℝ) ^ j₀ ≤ (L : ℝ) := by
      have : 2 ^ j₀ ≤ L := le_trans (Nat.pow_le_pow_right (by norm_num) hj_le) (Nat.pow_log_le_self 2 (by omega))
      exact_mod_cast this
    rw [mul_div_assoc', div_le_iff₀ hLpos]; linarith
  have hJd_R : (Jd : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hJd_le_4k
  have hJd_posR : (0 : ℝ) < (Jd : ℝ) := by exact_mod_cast hJd_pos
  have hdiv : ((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ)) ≤ ((E'.card : ℝ) * S₀) ^ 2 / (Jd : ℝ) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hJd_posR hJd_R
  exact ⟨delta, hdelta_lo, hdelta_hi, hdiv.trans hδ_sum⟩

/-- **Cauchy-Schwarz + dyadic `(delta, K)` pigeonhole + lattice dichotomy on a slice `E'`**:
If every `a ∈ E'` has `S₀ ≤ ‖S a‖`, then there exist `delta ∈ [12 / L_out, 12]` and `K ≥ K₀`
such that `#(B₂) + #(B₁) ≥ (#E' * S₀)^2 / (4000 * k^2 * L_out * N^2 * K)`. -/
lemma slice_bad_K_exists {Y k M₁ M₂ N_max : ℕ} (hk : 3 ≤ k) (hY : 1 ≤ Y) (hYk : 4 * Y < 2 ^ (4*k)) (hM : M₁ ≤ M₂)
    (hNmax : 4 ≤ N_max)
    (hprod_box : ((M₂ - M₁ + 1 : ℕ) : ℝ) * (N_max : ℝ) ≤ 4 * ((Y : ℕ) : ℝ))
    (E' I_N : Finset ℕ) (hE'_sub : E' ⊆ Finset.range (Y)) (_hE'_ne : E'.Nonempty)
    (hI_N : ∀ n ∈ I_N, 1 ≤ n ∧ n ≤ N_max)
    (α β : ℕ → ℂ) (hα : ∀ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ≤ 1) (hβ : ∀ n ∈ I_N, ‖β n‖ ≤ 1)
    {S₀ : ℝ} (hS₀_pos : 0 < S₀)
    (hS_lo : ∀ a ∈ E', S₀ ≤ ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ I_N,
        α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / ((Y : ℕ) : ℝ)))‖)
    (hK₀_ge : 800 ≤ S₀ ^ 2 / (4000 * (k : ℝ) * ((M₂ - M₁ + 1 : ℕ) : ℝ) * (3 * (N_max : ℝ)) ^ 2))
    (h3_ge : 3 ≤ (12 / ((M₂ - M₁ + 1 : ℕ) : ℝ)) * (3 * (N_max : ℝ)) ^ 2 *
        (S₀ ^ 2 / (4000 * (k : ℝ) * ((M₂ - M₁ + 1 : ℕ) : ℝ) * (3 * (N_max : ℝ)) ^ 2))) :
    let X : ℕ := Y
    let L : ℕ := M₂ - M₁ + 1
    let N : ℝ := 3 * (N_max : ℝ)
    let K₀ : ℝ := S₀ ^ 2 / (4000 * (k : ℝ) * (L : ℝ) * N ^ 2)
    ∃ (delta K : ℝ),
      12 / (L : ℝ) ≤ delta ∧ delta ≤ 12 ∧
      N / (X : ℝ) ≤ delta ∧ delta ≤ N ∧
      K₀ ≤ K ∧ 800 ≤ K ∧ 200 < N * K ∧ 3 ≤ delta * N ^ 2 * K ∧
      ((E'.card : ℝ) * S₀) ^ 2 / (4000 * (k : ℝ) ^ 2 * (L : ℝ) * N ^ 2 * K) ≤
        ((lineConcentratedPairs X N delta K E').card : ℝ) +
        ((simulApproxPairs X N K E').card : ℝ) := by
  classical
  intro X L N K₀
  have hX1 : 1 ≤ X := hY
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hL1 : 1 ≤ L := by dsimp [L]; omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hN_ge12 : 12 ≤ N := by
    have h4 : (4 : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast hNmax
    dsimp [N]; linarith
  have hK₀_pos : 0 < K₀ := by linarith
  have hNX_le : N / (X : ℝ) ≤ 12 / (L : ℝ) := by
    rw [div_le_div_iff₀ hXpos hLpos]; dsimp [N]; linarith
  have hL_lt_2 : L < 2 ^ (4 * k) := by
    have h1 : L ≤ 4 * X := by
      have hN1 : (1 : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast (show 1 ≤ N_max by omega)
      have hLR : (L : ℝ) ≤ 4 * (X : ℝ) := by nlinarith only [hprod_box, hN1, hLpos]
      exact_mod_cast hLR
    exact lt_of_le_of_lt h1 hYk
  obtain ⟨delta, hdelta_lo, hdelta_hi, hδ_sum⟩ :=
    slice_dyadic_delta_exists hk hY hYk hM hNmax hprod_box E' I_N α β hα hβ hS₀_pos hS_lo
  have hdelta_pos : 0 < delta := lt_of_lt_of_le (by positivity) hdelta_lo
  let Sol : ℕ × ℕ → ℝ → Finset (ℕ × ℕ) := fun p d =>
    (I_N ×ˢ I_N).filter (fun q =>
      distInt (((p.2 : ℝ) * (q.2 : ℝ) - (p.1 : ℝ) * (q.1 : ℝ)) / (X : ℝ)) ≤ d)
  set Bad := (E' ×ˢ E').filter (fun p => 2 * delta * K₀ * N ^ 2 ≤ ((Sol p delta).card : ℝ))
  have hgood_le :
      (L : ℝ) * (12 / delta) * ∑ p ∈ (E' ×ˢ E').filter (fun p => ¬ (2 * delta * K₀ * N ^ 2 ≤ ((Sol p delta).card : ℝ))),
          ((Sol p delta).card : ℝ) ≤
        (1 / 2 : ℝ) * (((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ))) := by
    have h1 : ∑ p ∈ (E' ×ˢ E').filter (fun p => ¬ (2 * delta * K₀ * N ^ 2 ≤ ((Sol p delta).card : ℝ))),
          ((Sol p delta).card : ℝ) ≤
        ((E'.card : ℝ) ^ 2) * (2 * delta * K₀ * N ^ 2) := by
      calc ∑ p ∈ (E' ×ˢ E').filter (fun p => ¬ (2 * delta * K₀ * N ^ 2 ≤ ((Sol p delta).card : ℝ))),
            ((Sol p delta).card : ℝ)
          ≤ ∑ _p ∈ (E' ×ˢ E').filter (fun p => ¬ (2 * delta * K₀ * N ^ 2 ≤ ((Sol p delta).card : ℝ))),
              (2 * delta * K₀ * N ^ 2) :=
            Finset.sum_le_sum fun p hp => (not_le.mp (Finset.mem_filter.mp hp).2).le
        _ = ((((E' ×ˢ E').filter (fun p => ¬ (2 * delta * K₀ * N ^ 2 ≤ ((Sol p delta).card : ℝ)))).card : ℝ)) *
              (2 * delta * K₀ * N ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((E' ×ˢ E').card : ℝ) * (2 * delta * K₀ * N ^ 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
        _ = (E'.card : ℝ) ^ 2 * (2 * delta * K₀ * N ^ 2) := by
            rw [Finset.card_product, Nat.cast_mul, ← sq]
    have hk_posR : (0 : ℝ) < (k : ℝ) := by positivity
    calc (L : ℝ) * (12 / delta) *
          ∑ p ∈ (E' ×ˢ E').filter (fun p => ¬ (2 * delta * K₀ * N ^ 2 ≤ ((Sol p delta).card : ℝ))),
            ((Sol p delta).card : ℝ)
        ≤ (L : ℝ) * (12 / delta) * ((E'.card : ℝ) ^ 2 * (2 * delta * K₀ * N ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 24 * (L : ℝ) * N ^ 2 * K₀ * (E'.card : ℝ) ^ 2 := by field_simp [hdelta_pos.ne']; ring
      _ = (24 / 4000 : ℝ) * (((E'.card : ℝ) * S₀) ^ 2 / (k : ℝ)) := by
          dsimp [K₀]; field_simp [hk_posR.ne', hLpos.ne', (pow_ne_zero 2 hNpos.ne')]
      _ ≤ (1 / 2 : ℝ) * (((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ))) := by
          have hrew : (24 / 4000 : ℝ) * (((E'.card : ℝ) * S₀) ^ 2 / (k : ℝ)) =
              (96 / 4000 : ℝ) * (((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ))) := by ring
          rw [hrew]
          have hnn : 0 ≤ ((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ)) := by positivity
          linarith
  have hbad_sum :
      (1 / 2 : ℝ) * (((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ))) ≤
        (L : ℝ) * (12 / delta) * ∑ p ∈ Bad, ((Sol p delta).card : ℝ) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (E' ×ˢ E')
      (fun p => 2 * delta * K₀ * N ^ 2 ≤ ((Sol p delta).card : ℝ)) (f := fun p => ((Sol p delta).card : ℝ))
    have hmul : (L : ℝ) * (12 / delta) * ∑ p ∈ Bad, ((Sol p delta).card : ℝ) +
        (L : ℝ) * (12 / delta) *
          ∑ p ∈ (E' ×ˢ E').filter (fun p => ¬ (2 * delta * K₀ * N ^ 2 ≤ ((Sol p delta).card : ℝ))),
            ((Sol p delta).card : ℝ) =
        (L : ℝ) * (12 / delta) * ∑ p ∈ E' ×ˢ E', ((Sol p delta).card : ℝ) := by
      rw [← mul_add, hsplit]
    linarith only [hδ_sum, hgood_le, hmul]
  let BadSlice : ℕ → Finset (ℕ × ℕ) := fun r =>
    Bad.filter (fun p =>
      2 * delta * ((2 : ℝ) ^ r * K₀) * N ^ 2 ≤ ((Sol p delta).card : ℝ) ∧
      ((Sol p delta).card : ℝ) < 4 * delta * ((2 : ℝ) ^ r * K₀) * N ^ 2)
  have hbad_cover : Bad ⊆ (Finset.range (4 * k)).biUnion BadSlice := by
    intro p hp
    have hlo : 2 * delta * K₀ * N ^ 2 ≤ ((Sol p delta).card : ℝ) := (Finset.mem_filter.mp hp).2
    have hsol_le : ((Sol p delta).card : ℝ) ≤ (N_max : ℝ) ^ 2 := by
      have hsub : Sol p delta ⊆ I_N ×ˢ I_N := Finset.filter_subset _ _
      have hI_card : I_N.card ≤ N_max := by
        have hsub2 : I_N ⊆ Finset.Icc 1 N_max := fun n hn => Finset.mem_Icc.mpr (hI_N n hn)
        calc I_N.card ≤ (Finset.Icc 1 N_max).card := Finset.card_le_card hsub2
          _ = N_max := by rw [Nat.card_Icc]; omega
      have hnat : (Sol p delta).card ≤ N_max * N_max := by
        calc (Sol p delta).card ≤ (I_N ×ˢ I_N).card := Finset.card_le_card hsub
          _ = I_N.card * I_N.card := Finset.card_product _ _
          _ ≤ N_max * N_max := Nat.mul_le_mul hI_card hI_card
      rw [sq]; exact_mod_cast hnat
    set ratio : ℝ := ((Sol p delta).card : ℝ) / (2 * delta * K₀ * N ^ 2)
    have hrat_ge1 : 1 ≤ ratio := (one_le_div (by positivity)).mpr hlo
    have hrat_lt : ratio < (L : ℝ) := by
      dsimp [ratio]; rw [div_lt_iff₀ (by positivity)]
      have h1 : (N_max : ℝ) ^ 2 ≤ N ^ 2 := by dsimp [N]; nlinarith
      have h2 : 12 / (L : ℝ) * (L : ℝ) = 12 := div_mul_cancel₀ 12 hLpos.ne'
      have h3 : 24 * K₀ * N ^ 2 ≤ 2 * delta * K₀ * N ^ 2 * (L : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hdelta_lo hLpos.le
        rw [h2] at hmul
        have hnn : 0 ≤ 2 * K₀ * N ^ 2 := by positivity
        nlinarith only [hmul, hnn]
      nlinarith only [hsol_le, h1, h3, hK₀_ge, hNpos]
    set m_rat : ℕ := Nat.floor ratio
    have hm_ge1 : 1 ≤ m_rat := Nat.le_floor hrat_ge1
    set r : ℕ := Nat.log 2 m_rat
    have hr_lt : r < 4 * k := by
      have hm_lt : m_rat < 2 ^ (4 * k) := by
        have h1 : (m_rat : ℝ) ≤ ratio := Nat.floor_le (by positivity)
        have h2 : (m_rat : ℝ) < (L : ℝ) := lt_of_le_of_lt h1 hrat_lt
        have h3 : m_rat < L := by exact_mod_cast h2
        exact lt_trans h3 hL_lt_2
      exact Nat.log_lt_of_lt_pow (by omega) hm_lt
    have h2r_le : (2 : ℝ) ^ r ≤ ratio := by
      have h1 : 2 ^ r ≤ m_rat := Nat.pow_log_le_self 2 (by omega)
      have h2 : (2 : ℝ) ^ r ≤ (m_rat : ℝ) := by exact_mod_cast h1
      exact h2.trans (Nat.floor_le (by positivity))
    have hrat_lt_2r1 : ratio < 2 * (2 : ℝ) ^ r := by
      have h1 : m_rat + 1 ≤ 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) m_rat
      have h2 : (m_rat : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ r := by
        have hR : ((m_rat + 1 : ℕ) : ℝ) ≤ ((2 ^ (r + 1) : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at hR; rw [pow_succ] at hR; linarith
      exact lt_of_lt_of_le (Nat.lt_floor_add_one ratio) h2
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr_lt, Finset.mem_filter.mpr ⟨hp, ?_, ?_⟩⟩
    · have := (le_div_iff₀ (by positivity : 0 < 2 * delta * K₀ * N ^ 2)).mp h2r_le
      linarith
    · have := (div_lt_iff₀ (by positivity : 0 < 2 * delta * K₀ * N ^ 2)).mp hrat_lt_2r1
      linarith
  have hsum_r :
      (1 / 2 : ℝ) * (((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ))) ≤
        ∑ r ∈ Finset.range (4 * k),
          (L : ℝ) * (12 / delta) * ((BadSlice r).card : ℝ) * (4 * delta * ((2 : ℝ) ^ r * K₀) * N ^ 2) := by
    refine hbad_sum.trans ?_
    have h1 : ∑ p ∈ Bad, ((Sol p delta).card : ℝ) ≤
        ∑ r ∈ Finset.range (4 * k), ∑ p ∈ BadSlice r, ((Sol p delta).card : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hbad_cover (fun _ _ _ => Nat.cast_nonneg _)).trans
        (sum_biUnion_le_sum_sum _ BadSlice _ (fun _ => Nat.cast_nonneg _))
    calc (L : ℝ) * (12 / delta) * ∑ p ∈ Bad, ((Sol p delta).card : ℝ)
        ≤ (L : ℝ) * (12 / delta) * ∑ r ∈ Finset.range (4 * k), ∑ p ∈ BadSlice r, ((Sol p delta).card : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ∑ r ∈ Finset.range (4 * k), (L : ℝ) * (12 / delta) * ∑ p ∈ BadSlice r, ((Sol p delta).card : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ r ∈ Finset.range (4 * k),
            (L : ℝ) * (12 / delta) * ((BadSlice r).card : ℝ) * (4 * delta * ((2 : ℝ) ^ r * K₀) * N ^ 2) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hbr : ∑ p ∈ BadSlice r, ((Sol p delta).card : ℝ) ≤
              ((BadSlice r).card : ℝ) * (4 * delta * ((2 : ℝ) ^ r * K₀) * N ^ 2) := by
            calc ∑ p ∈ BadSlice r, ((Sol p delta).card : ℝ)
                ≤ ∑ _p ∈ BadSlice r, (4 * delta * ((2 : ℝ) ^ r * K₀) * N ^ 2) :=
                  Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2.2.le
              _ = ((BadSlice r).card : ℝ) * (4 * delta * ((2 : ℝ) ^ r * K₀) * N ^ 2) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
          calc (L : ℝ) * (12 / delta) * ∑ p ∈ BadSlice r, ((Sol p delta).card : ℝ)
              ≤ (L : ℝ) * (12 / delta) * (((BadSlice r).card : ℝ) * (4 * delta * ((2 : ℝ) ^ r * K₀) * N ^ 2)) :=
                mul_le_mul_of_nonneg_left hbr (by positivity)
            _ = (L : ℝ) * (12 / delta) * ((BadSlice r).card : ℝ) * (4 * delta * ((2 : ℝ) ^ r * K₀) * N ^ 2) := by ring
  have hex_r : ∃ r₀ ∈ Finset.range (4 * k),
      (1 / 2 : ℝ) * (((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ))) / ((4 * k : ℕ) : ℝ) ≤
        (L : ℝ) * (12 / delta) * ((BadSlice r₀).card : ℝ) * (4 * delta * ((2 : ℝ) ^ r₀ * K₀) * N ^ 2) := by
    by_contra hnone; push Not at hnone
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hnone
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ (by exact_mod_cast (show 4 * k ≠ 0 by omega) : ((4 * k : ℕ) : ℝ) ≠ 0)] at hlt
    exact absurd hlt (not_lt.mpr hsum_r)
  rcases hex_r with ⟨r₀, _, hr₀_bd⟩
  set K : ℝ := (2 : ℝ) ^ r₀ * K₀
  have hK_ge_K₀ : K₀ ≤ K := by
    dsimp [K]; have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r₀ := one_le_pow₀ (by norm_num)
    nlinarith only [h1, hK₀_pos]
  have hK_ge_800 : 800 ≤ K := le_trans hK₀_ge hK_ge_K₀
  have hNK_gt : 200 < N * K := by nlinarith only [hN_ge12, hK_ge_800]
  have h3_K : 3 ≤ delta * N ^ 2 * K := by
    have h1 : (12 / (L : ℝ)) * N ^ 2 * K₀ ≤ delta * N ^ 2 * K :=
      mul_le_mul (mul_le_mul_of_nonneg_right hdelta_lo (sq_nonneg N)) hK_ge_K₀ hK₀_pos.le (by positivity)
    exact le_trans h3_ge h1
  have hsub_dich : BadSlice r₀ ⊆ lineConcentratedPairs X N delta K E' ∪ simulApproxPairs X N K E' := by
    intro p hp
    have hp_bad := (Finset.mem_filter.mp hp).1
    have hp_prod := (Finset.mem_filter.mp hp_bad).1
    rcases Finset.mem_product.mp hp_prod with ⟨ha1E, ha2E⟩
    have hsol_card : 2 * delta * K * N ^ 2 ≤ ((Sol p delta).card : ℝ) := (Finset.mem_filter.mp hp).2.1
    exact bad_pair_mem_dichotomy hX1 hNmax (hNX_le.trans hdelta_lo) (hdelta_hi.trans hN_ge12)
      hK_ge_800 hNK_gt E' I_N hE'_sub hI_N ha1E ha2E hsol_card
  have hcard_union : ((BadSlice r₀).card : ℝ) ≤
      ((lineConcentratedPairs X N delta K E').card : ℝ) +
      ((simulApproxPairs X N K E').card : ℝ) := by
    have hnat : (BadSlice r₀).card ≤
        (lineConcentratedPairs X N delta K E').card + (simulApproxPairs X N K E').card :=
      (Finset.card_le_card hsub_dich).trans (Finset.card_union_le _ _)
    exact_mod_cast hnat
  have hbad_lb : ((E'.card : ℝ) * S₀) ^ 2 / (4000 * (k : ℝ) ^ 2 * (L : ℝ) * N ^ 2 * K) ≤
      ((BadSlice r₀).card : ℝ) := by
    have hr₀_clean :
        (1 / 2 : ℝ) * (((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ))) / ((4 * k : ℕ) : ℝ) ≤
          48 * (L : ℝ) * N ^ 2 * K * ((BadSlice r₀).card : ℝ) := by
      have heq : (L : ℝ) * (12 / delta) * ((BadSlice r₀).card : ℝ) * (4 * delta * K * N ^ 2) =
          48 * (L : ℝ) * N ^ 2 * K * ((BadSlice r₀).card : ℝ) := by
        have h12 : (12 / delta) * delta = 12 := div_mul_cancel₀ 12 hdelta_pos.ne'
        calc (L : ℝ) * (12 / delta) * ((BadSlice r₀).card : ℝ) * (4 * delta * K * N ^ 2)
            = 4 * ((12 / delta) * delta) * (L : ℝ) * N ^ 2 * K * ((BadSlice r₀).card : ℝ) := by ring
          _ = 48 * (L : ℝ) * N ^ 2 * K * ((BadSlice r₀).card : ℝ) := by rw [h12]; ring
      rw [← heq]
      exact hr₀_bd
    have hk_posR : (0 : ℝ) < (k : ℝ) := by positivity
    have hstep : ((E'.card : ℝ) * S₀) ^ 2 / (32 * (k : ℝ) ^ 2) ≤
        48 * (L : ℝ) * N ^ 2 * K * ((BadSlice r₀).card : ℝ) := by
      have hrew : (1 / 2 : ℝ) * (((E'.card : ℝ) * S₀) ^ 2 / (4 * (k : ℝ))) / ((4 * k : ℕ) : ℝ) =
          ((E'.card : ℝ) * S₀) ^ 2 / (32 * (k : ℝ) ^ 2) := by
        push_cast; field_simp [hk_posR.ne']; ring
      exact hrew ▸ hr₀_clean
    have h48 : 32 * (48 : ℝ) ≤ 4000 := by norm_num
    rw [div_le_iff₀ (by positivity)]
    have hstep2 := (div_le_iff₀ (by positivity : 0 < 32 * (k : ℝ) ^ 2)).mp hstep
    have hnn : 0 ≤ (k : ℝ) ^ 2 * (L : ℝ) * N ^ 2 * K * ((BadSlice r₀).card : ℝ) := by positivity
    have hrew1 : 48 * (L : ℝ) * N ^ 2 * K * ((BadSlice r₀).card : ℝ) * (32 * (k : ℝ) ^ 2) =
        (32 * 48) * ((k : ℝ) ^ 2 * (L : ℝ) * N ^ 2 * K * ((BadSlice r₀).card : ℝ)) := by ring
    have hrew2 : ((BadSlice r₀).card : ℝ) * (4000 * (k : ℝ) ^ 2 * (L : ℝ) * N ^ 2 * K) =
        4000 * ((k : ℝ) ^ 2 * (L : ℝ) * N ^ 2 * K * ((BadSlice r₀).card : ℝ)) := by ring
    rw [hrew1] at hstep2; rw [hrew2]
    nlinarith only [hstep2, h48, hnn]
  exact ⟨delta, K, hdelta_lo, hdelta_hi, hNX_le.trans hdelta_lo, hdelta_hi.trans hN_ge12,
    hK_ge_K₀, hK_ge_800, hNK_gt, h3_K, hbad_lb.trans hcard_union⟩

end SliceReduction

end LargeBaseDigits.Slice

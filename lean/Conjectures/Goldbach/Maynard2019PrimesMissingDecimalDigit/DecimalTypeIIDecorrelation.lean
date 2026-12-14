import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalDigitalFourier
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalMarkovCert4
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHybridFourier
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalMajorAndGenericMinor
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalLatticeAndIncidence

/-!
# Type II Bilinear Decorrelation on Exceptional Minor Arcs (Maynard Sections 11–15)

Bridges the Geometry of Numbers (`geometry_of_numbers_3d`), Simultaneous Rational
Approximation (`lattice_simultaneous_approx`), and Low-Height Plane Incidence
(`card_lineConcentratedPairs_le`) from `DecimalLatticeAndIncidence` with the
Fourier bounds from `DecimalHybridFourier` and `DecimalMajorAndGenericMinor`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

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

end Maynard2019PrimesMissingDecimalDigit

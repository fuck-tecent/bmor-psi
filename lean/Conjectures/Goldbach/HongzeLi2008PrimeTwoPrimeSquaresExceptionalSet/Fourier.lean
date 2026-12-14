import Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet.Defs
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic

/-!
Finite Fourier expansion for one weighted integer and two squares of primes.
The orthogonality identity and the fourth moment of the prime-square sum
are supplied by the verified Hua module.
-/

namespace HLi

open Finset MeasureTheory
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
open scoped ComplexConjugate

noncomputable section

private lemma sum_integral_unit {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, Continuous (f i)) :
    (∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t :=
  intervalIntegral.integral_finsetSum fun i hi => (h i hi).intervalIntegrable _ _

private lemma polynomial_L2 (T : Finset ℕ) (c : ℕ → ℝ) :
    (∫ t in (0 : ℝ)..1, ‖∑ n ∈ T, (c n : ℂ) * ePhase (t * (n : ℝ))‖ ^ 2) =
      ∑ n ∈ T, (c n) ^ 2 := by
  let K := fun (m n : ℕ) (t : ℝ) =>
    (c m : ℂ) * (c n : ℂ) * ePhase (((m : ℝ) - (n : ℝ)) * t)
  have hK (m n : ℕ) : Continuous (K m n) :=
    continuous_const.mul (continuous_ePhase.comp (by fun_prop))
  have hsq (t : ℝ) :
      ((‖∑ n ∈ T, (c n : ℂ) * ePhase (t * (n : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ T, ∑ n ∈ T, K m n t := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm,
      map_sum, Finset.sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun n _ => ?_
    dsimp only [K]
    rw [map_mul, Complex.conj_ofReal, star_ePhase,
      show ((m : ℝ) - (n : ℝ)) * t = t * (m : ℝ) + -(t * (n : ℝ)) by ring,
      ePhase_add]
    ring
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal,
    intervalIntegral.integral_congr (fun t _ => hsq t),
    sum_integral_unit T (fun m t => ∑ n ∈ T, K m n t)
      (fun m _ => continuous_finsetSum _ (fun n _ => hK m n)),
    Complex.ofReal_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_integral_unit T (K m) (fun n _ => hK m n)]
  have hmn (n : ℕ) :
      (∫ t in (0 : ℝ)..1, K m n t) = (c m : ℂ) * (c n : ℂ) * if m = n then 1 else 0 := by
    dsimp only [K]
    rw [intervalIntegral.integral_const_mul]
    simpa only [zero_add] using
      congrArg (fun z : ℂ => (c m : ℂ) * (c n : ℂ) * z)
        (intervalIntegral_ePhase_sub_nat 0 m n)
  rw [sum_eq_single_of_mem m hm]
  · simp [hmn, pow_two]
  · intro n _ hn
    simp [hmn, Ne.symm hn]

private def grouped (X Y : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ a ∈ Pr Y, ∑ b ∈ Pr Y, ∑ m ∈ Icc 1 X,
    if a ^ 2 + b ^ 2 + m = n then Real.log (a : ℝ) * Real.log (b : ℝ) * w m else 0

private lemma sum_squares_le {a b Y : ℕ} (ha : a ∈ Pr Y) (hb : b ∈ Pr Y) :
    a ^ 2 + b ^ 2 ≤ 2 * Y ^ 2 := by
  have ha' : a ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (mem_Icc.mp (mem_filter.mp ha).1).2 _
  have hb' : b ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (mem_Icc.mp (mem_filter.mp hb).1).2 _
  omega

private lemma grouped_corr {X Y n : ℕ} (w : ℕ → ℝ) (hn : 2 * Y ^ 2 < n) (hn' : n ≤ X) :
    grouped X Y w n = corr Y n w := by
  unfold grouped corr
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have hab := sum_squares_le ha hb
  have hmem : n - (a ^ 2 + b ^ 2) ∈ Icc 1 X := mem_Icc.mpr ⟨by omega, by omega⟩
  rw [sum_eq_single_of_mem _ hmem]
  · rw [ite_eq_left (by omega)]
  · intro m _ hm
    rw [ite_eq_right (by omega)]

private lemma expand_three (A B C : Finset ℕ) (f g h : ℕ → ℂ) :
    (∑ a ∈ A, f a) * (∑ b ∈ B, g b) * (∑ m ∈ C, h m) =
      ∑ a ∈ A, ∑ b ∈ B, ∑ m ∈ C, f a * g b * h m := by
  rw [mul_assoc, Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, Finset.mul_sum]

private lemma grouped_expansion (X Y : ℕ) (w : ℕ → ℝ) (t : ℝ) :
    (∑ n ∈ Icc 1 (X + 2 * Y ^ 2), (grouped X Y w n : ℂ) * ePhase (t * (n : ℝ))) =
    wave X w t * (S_prime Y t) ^ 2 := by
  rw [mul_comm (wave X w t), pow_two (S_prime Y t)]
  unfold wave S_prime
  rw [expand_three]
  simp only [grouped, Pr, Complex.ofReal_sum, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have hab := sum_squares_le ha hb
  have hm' := mem_Icc.mp hm
  have hmem : a ^ 2 + b ^ 2 + m ∈ Icc 1 (X + 2 * Y ^ 2) :=
    mem_Icc.mpr ⟨by omega, by omega⟩
  rw [sum_eq_single_of_mem _ hmem]
  · have hp : ePhase (t * ((a ^ 2 + b ^ 2 + m : ℕ) : ℝ)) =
        ePhase (t * (a : ℝ) ^ 2) * ePhase (t * (b : ℝ) ^ 2) * ePhase (t * (m : ℝ)) := by
      rw [← ePhase_add, ← ePhase_add]
      congr 1
      push_cast
      ring
    rw [ite_eq_left rfl, hp, Complex.ofReal_mul, Complex.ofReal_mul]
    change _ = _ * ((w m : ℂ) * ePhase (t * (m : ℝ)))
    ring
  · intro k _ hk
    simp [Ne.symm hk]

private lemma continuous_wave (X : ℕ) (w : ℕ → ℝ) : Continuous (wave X w) := by
  unfold wave phase
  fun_prop

/-- On this band every difference entering the correlation is positive and at most X. -/
theorem corr_bessel {X Y : ℕ} (hY : 5 ≤ Y) (w : ℕ → ℝ) (B : ℝ)
    (hw : ∀ t : ℝ, ‖wave X w t‖ ≤ B) (F : Finset ℕ)
    (hF : ∀ n ∈ F, 2 * Y ^ 2 < n ∧ n ≤ X) :
    (∑ n ∈ F, (corr Y n w) ^ 2) ≤
      B ^ 2 * ((Real.log (Y : ℝ)) ^ 4 *
        (3 * (Y : ℝ) ^ 2 * (1 + 2 * Real.log (Y : ℝ)) ^ 3)) := by
  have hsub : F ⊆ Icc 1 (X + 2 * Y ^ 2) := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := hF n hn
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have h4 := fourth_moment_S_prime Y hY 0
  rw [zero_add] at h4
  calc
    (∑ n ∈ F, (corr Y n w) ^ 2) = ∑ n ∈ F, (grouped X Y w n) ^ 2 := by
      refine sum_congr rfl fun n hn => ?_
      rw [grouped_corr w (hF n hn).1 (hF n hn).2]
    _ ≤ ∑ n ∈ Icc 1 (X + 2 * Y ^ 2), (grouped X Y w n) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ = ∫ t in (0 : ℝ)..1, ‖wave X w t * (S_prime Y t) ^ 2‖ ^ 2 := by
      rw [← polynomial_L2]
      exact intervalIntegral.integral_congr fun t _ => by rw [grouped_expansion]
    _ ≤ ∫ t in (0 : ℝ)..1, B ^ 2 * ‖S_prime Y t‖ ^ 4 := by
      refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
      · exact (((continuous_wave X w).mul ((continuous_S_prime Y).pow 2)).norm.pow 2).intervalIntegrable _ _
      · exact (continuous_const.mul ((continuous_S_prime Y).norm.pow 4)).intervalIntegrable _ _
      · intro t _
        rw [norm_mul, norm_pow, mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hw t) 2) (by positivity)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)

end
end HLi

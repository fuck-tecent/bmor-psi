import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RFiberTests
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.SievePair
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.OrdersOfTwo
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RWheelCompare

/-! Adapted from the Goldbach-Proofs contributors’ #2753,
Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.CubicEnergy (Apache-2.0).
Only the sections used by the five-summand argument are included here. -/

/- FiberCombine -/
section

/-! Combine the periodic and incomplete shift bounds on one class. -/

namespace GBLin.Fiber
open Finset Filter
open scoped BigOperators ComplexConjugate
noncomputable section
open CP
variable {T d m : ℕ} [NeZero T]

theorem high_add (h : Fin d → Fin m → ZMod T) (f g : ZMod T → ℝ) :
    high h (f+g) ≤ 2 * high h f + 2 * high h g := by
  unfold high
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have he : coef (fun t => ((f+g) t:ℂ)) j =
      coef (fun t => (f t:ℂ)) j + coef (fun t => (g t:ℂ)) j := by
    simp only [coef, Pi.add_apply, Complex.ofReal_add, add_mul, expect_add_distrib]
  rw [he]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by
    nlinarith [sq_nonneg (‖coef (fun t => (f t:ℂ)) j‖ - ‖coef (fun t => (g t:ℂ)) j‖)])

theorem coef_zero (f : ZMod T → ℝ) :
    coef (fun t => (f t:ℂ)) 0 = ((𝔼 t, f t:ℝ):ℂ) := by
  simp [coef, phase_char, Complex.ofReal_expect]

theorem density_zero [NeZero d] [NeZero m] (h : Fin d → Fin m → ZMod T) :
    density phase h 0 = 1 := by
  simp [density, CP.sym, phase_char]

theorem high_mean [NeZero d] [NeZero m] (h : Fin d → Fin m → ZMod T) (w : ZMod T → ℝ) :
    (𝔼 t, w t)^2 ≤ high h w := by
  have he : (𝔼 t, w t)^2 = ‖coef (fun t => (w t:ℂ)) 0‖^2 := by
    rw [coef_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [he]
  exact single_le_sum (f := fun j => ‖coef (fun t => (w t:ℂ)) j‖^2)
    (fun _ _ => by positivity) (mem_filter.mpr ⟨mem_univ _, by rw [density_zero]; norm_num⟩)

end
end GBLin.Fiber

end

/- CycleWheel -/
section

namespace GBLin.Fiber
open Finset

theorem extra_wheel (M Y : ℕ) (hM : 0 < M) :
    ∃ E : ℕ, 0 < E ∧ Squarefree E ∧ E.Coprime M ∧
      ∀ p : ℕ, p.Prime → p ≤ Y → p ∣ M*E := by
  let s := (range (Y+1)).filter fun p => p.Prime ∧ p ∉ M.primeFactors
  have hs (p : ℕ) (hp : p ∈ s) := (mem_filter.mp hp).2
  have hp (p : ℕ) (hp : p ∈ s) : p.Prime := (hs p hp).1
  refine ⟨∏ p ∈ s, p, prod_pos fun p h => (hp p h).pos, ?_, ?_, ?_⟩
  · have h := Nat.squarefree_prod_primeFactors (∏ p ∈ s, p)
    rwa [Nat.primeFactors_prod hp] at h
  · refine Nat.Coprime.prod_left fun p h => (hp p h).coprime_iff_not_dvd.mpr ?_
    exact fun hd => (hs p h).2 (Nat.mem_primeFactors.mpr ⟨hp p h,hd,hM.ne'⟩)
  · intro p hpr hle
    by_cases h : p ∈ M.primeFactors
    · exact (Nat.dvd_of_mem_primeFactors h).mul_right _
    · have hm : p ∈ s := mem_filter.mpr ⟨mem_range_succ_iff.mpr hle,hpr,h⟩
      exact (dvd_prod_of_mem (fun p => p) hm).mul_left M

end GBLin.Fiber

end

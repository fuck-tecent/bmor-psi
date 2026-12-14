import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.SegmentShift

/- The two boundary errors add without multiplying either by the length
of the other average. No support hypothesis is needed on the test. -/
namespace GBDiag.Bessel

open Finset
open scoped BigOperators

theorem shift_mean_bound {a b u : ℤ} {N : ℕ} {β M : ℝ}
    (hN : 0 < N) (_hβ : 0 ≤ β) (hM : 0 ≤ M)
    (h : ∃ x y : ℤ, a*x - b*y = u ∧ ((|x|+|y|:ℤ):ℝ) ≤ β*N)
    (f : ℤ → ℝ) (hf : ∀ z, |f z| ≤ M) :
    |(𝔼 s ∈ seg N, 𝔼 t ∈ seg N, f (a*s-b*t)) -
      (𝔼 s ∈ seg N, 𝔼 t ∈ seg N, f (a*s-b*t+u))| ≤ 2*β*M := by
  obtain ⟨x,y,rfl,he⟩ := h
  have hnr : (0:ℝ) < N := by exact_mod_cast hN
  have hS : (seg N).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hx := segment_shift hN hM x
    (fun s => 𝔼 t ∈ seg N, f (a*s-b*t))
    (fun _ => (abs_expect_le _ _).trans (expect_le hS (fun _ _ => hf _)))
  have hy :
      |(𝔼 s ∈ seg N, 𝔼 t ∈ seg N, f (a*(s+x)-b*t)) -
       (𝔼 s ∈ seg N, 𝔼 t ∈ seg N, f (a*s-b*t+(a*x-b*y)))| ≤
        2 * ((|y|:ℤ):ℝ) * M / N := by
    rw [← expect_sub_distrib]
    refine (abs_expect_le _ _).trans (expect_le hS ?_)
    intro s _
    simp_rw [show ∀ t : ℤ, a*s-b*t+(a*x-b*y) = a*(s+x)-b*(t+y) by intro t; ring]
    exact segment_shift hN hM y (fun t => f (a*(s+x)-b*t)) (fun _ => hf _)
  refine (abs_sub_le _
    (𝔼 s ∈ seg N, 𝔼 t ∈ seg N, f (a*(s+x)-b*t)) _).trans
      ((add_le_add hx hy).trans ?_)
  rw [Int.cast_add] at he
  rw [← add_div, div_le_iff₀ hnr]
  calc
    _ = 2 * M * (((|x|:ℤ):ℝ) + ((|y|:ℤ):ℝ)) := by ring
    _ ≤ 2 * M * (β * N) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

end GBDiag.Bessel

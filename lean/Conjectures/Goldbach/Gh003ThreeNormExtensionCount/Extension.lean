import Conjectures.Goldbach.Gh003ThreeNormExtensionCount.Weights
import Conjectures.Goldbach.Gh003ThreeNormExtensionCount.Fields
import Conjectures.Goldbach.Gh003ThreeNormExtensionCount.Recurrence

namespace GHThree
noncomputable section
open Finset
open scoped Classical

variable {F : Type} [Field F] [Fintype F] (L : Type) [Field L] [Fintype L] [Algebra F L]

def moment (f g h : F →* ℂ) (t : F) : ℂ :=
  ∑ x : L, f (Algebra.norm F x) * g (Algebra.norm F (x+1)) *
    h (Algebra.norm F (x+algebraMap F L t))

lemma shifted (f g h : F →* ℂ) (t : F) :
    moment L f g h t =
      ∑ P ∈ irredMonicsDividing F (Module.finrank F L),
        (P.natDegree : ℂ) * polywt f g h t P ^ (Module.finrank F L / P.natDegree) := by
  rw [← sum_minpoly L rfl Module.finrank_pos]
  symm
  refine Fintype.sum_equiv (Equiv.neg L) _ _ fun x => ?_
  let P := minpoly F x
  let n := Module.finrank F L / P.natDegree
  change (f (P.eval 0) * g (P.eval 1) * h (P.eval t)) ^ n =
    f (Algebra.norm F (-x)) * g (Algebra.norm F (-x + 1)) *
      h (Algebra.norm F (-x + algebraMap F L t))
  have he (a : F) : P.eval a ^ n = Algebra.norm F (algebraMap F L a - x) :=
    (norm_shift x a).symm
  rw [mul_pow, mul_pow, ← map_pow, ← map_pow, ← map_pow, he, he, he, map_zero, map_one]
  simp [sub_eq_add_neg, add_comm]

lemma nonzero_moment (χ : F →* ℂ) {t : F} (ht : t ≠ 0) (ht' : t ≠ 1)
    {ζ : ℂ} {d : ℕ} (hζ : IsPrimitiveRoot ζ d)
    (hex : ∃ x : F, x ≠ 0 ∧ χ x = ζ)
    {i j k : ℕ} (hi : i < d) (hj : j < d) (hk : k < d) (hn : i+j+k ≠ 0) :
    moment L (wt χ i) (wt χ j) (wt χ k) t =
    (pair (∑ c : F, test (wt χ i) (wt χ j) (wt χ k) t 0 1 c)
      (∑ b : F, ∑ c : F, test (wt χ i) (wt χ j) (wt χ k) t 1 b c)
      (Module.finrank F L)).1 := by
  rw [shifted]
  refine rec_sum _ _ _ (linear_sum ..) (quadratic_sum ..)
    (cancel3 _ _ _ ht ht' ?_) Module.finrank_pos
  by_cases h : i = 0
  · right
    by_cases h' : j = 0
    · exact Or.inr (wt_sum χ hζ hex hk (by omega))
    exact Or.inl (wt_sum χ hζ hex hj h')
  exact Or.inl (wt_sum χ hζ hex hi h)

omit [Fintype F] in
lemma zero_moment (χ : F →* ℂ) {t : F} (ht : t ≠ 0) (ht' : t ≠ 1) :
    moment L (wt χ 0) (wt χ 0) (wt χ 0) t = (Fintype.card L : ℂ) - 3 := by
  let a := algebraMap F L t
  have ha : a ≠ 0 := by simpa [a] using ht
  have ha' : a ≠ 1 := fun he => ht' ((FaithfulSMul.algebraMap_injective F L)
    (he.trans (map_one _).symm))
  have he (x : L) :
      wt χ 0 (Algebra.norm F x) * wt χ 0 (Algebra.norm F (x+1)) *
        wt χ 0 (Algebra.norm F (x+a)) =
      1 - (if x = 0 then (1 : ℂ) else 0) - (if x = -1 then 1 else 0) -
        (if x = -a then 1 else 0) := by
    simp only [wt_apply, pow_zero, Algebra.norm_eq_zero_iff, add_eq_zero_iff_eq_neg]
    by_cases hx : x = 0
    · simp [hx, ha]
    by_cases hy : x = -1
    · simp [hy, ha'.symm]
    by_cases hz : x = -a <;> simp [hx, hy, hz, ha, ha']
  unfold moment
  change (∑ x : L, wt χ 0 (Algebra.norm F x) * wt χ 0 (Algebra.norm F (x+1)) *
    wt χ 0 (Algebra.norm F (x+a))) = _
  simp_rw [he, sum_sub_distrib]
  simp
  ring

end
end GHThree

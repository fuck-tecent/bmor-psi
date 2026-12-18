import Conjectures.Goldbach.Gh003ThreeNormExtensionCount.Interp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace GHThree
noncomputable section
open Polynomial Finset
open scoped Classical

variable {F : Type} [Field F]

def wt (χ : F →* ℂ) (i : ℕ) : F →* ℂ where
  toFun x := if x = 0 then 0 else χ x ^ i
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp [hx, hy, mul_pow]

lemma wt_apply (χ : F →* ℂ) (i : ℕ) (x : F) :
    wt χ i x = if x = 0 then 0 else χ x ^ i := rfl

def polywt (f g h : F →* ℂ) (t : F) : F[X] →* ℂ where
  toFun P := f (P.eval 0) * g (P.eval 1) * h (P.eval t)
  map_one' := by simp
  map_mul' P Q := by simp only [eval_mul, map_mul]; ring

def test (f g h : F →* ℂ) (t a b c : F) :=
  f c * g (a + b + c) * h (a * t^2 + b * t + c)

variable [Fintype F]

lemma linear_sum (f g h : F →* ℂ) (t : F) :
    Lcoeff (polywt f g h t) 1 = ∑ c : F, test f g h t 0 1 c := by
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) F) _ _ fun v => ?_
  change polywt f g h t (monicOfVec 1 v) = test f g h t 0 1 (v 0)
  simp [polywt, test, monicOfVec]

lemma quadratic_sum (f g h : F →* ℂ) (t : F) :
    Lcoeff (polywt f g h t) 2 = ∑ b : F, ∑ c : F, test f g h t 1 b c := by
  rw [← Fintype.sum_prod_type' (fun b c => test f g h t 1 b c)]
  refine Fintype.sum_equiv ((finTwoArrowEquiv F).trans (Equiv.prodComm F F)) _ _ fun v => ?_
  change polywt f g h t (monicOfVec 2 v) = test f g h t 1 (v 1) (v 0)
  simp [polywt, test, monicOfVec, Fin.sum_univ_two, add_comm, add_left_comm]

lemma cancel3 (f g h : F →* ℂ) {t : F} (ht : t ≠ 0) (ht' : t ≠ 1)
    (hz : (∑ z : F, f z) = 0 ∨ (∑ z : F, g z) = 0 ∨ (∑ z : F, h z) = 0)
    (n : ℕ) (hn : 3 ≤ n) : Lcoeff (polywt f g h t) n = 0 := by
  let A : Finset F := {0, 1, t}
  let u := fun a : F => if a = 0 then f else if a = 1 then g else h
  have h0 : (0 : F) ∉ ({1,t} : Finset F) := by simp [ht.symm]
  have h1 : (1 : F) ∉ ({t} : Finset F) := by simp [ht'.symm]
  have he : ∀ P : F[X], polywt f g h t P = ∏ a ∈ A, u a (P.eval a) := by
    intro P
    unfold A
    rw [prod_insert h0, prod_insert h1, prod_singleton]
    simp [polywt, u, ht, ht', mul_assoc]
  unfold Lcoeff
  simp_rw [he]
  apply cancel_weight A (by simp [A]) (fun a z => u a z)
  · rcases hz with hf | hg | hh
    · exact ⟨0, by simp [A], by simpa only [u, ite_true] using hf⟩
    · exact ⟨1, by simp [A], by simpa only [u, one_ne_zero, ite_false, ite_true] using hg⟩
    · exact ⟨t, by simp [A], by simpa only [u, ht, ht', ite_false] using hh⟩
  · unfold A
    rw [card_insert_of_notMem h0, card_insert_of_notMem h1, card_singleton]
    exact hn

lemma wt_sum (χ : F →* ℂ) {d i : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d)
    (hex : ∃ x : F, x ≠ 0 ∧ χ x = ζ) (hi : i < d) (hi0 : i ≠ 0) :
    (∑ z : F, wt χ i z) = 0 := by
  obtain ⟨x, hx, hχ⟩ := hex
  have hne : wt χ i x ≠ 1 := by
    rw [wt_apply, ite_eq_right hx, hχ]
    exact hζ.pow_ne_one_of_pos_of_lt hi0 hi
  have he : (wt χ i x - 1) * (∑ z : F, wt χ i z) = 0 := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    simp_rw [← map_mul]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.mulLeft₀ x hx) (wt χ i))
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)

end
end GHThree

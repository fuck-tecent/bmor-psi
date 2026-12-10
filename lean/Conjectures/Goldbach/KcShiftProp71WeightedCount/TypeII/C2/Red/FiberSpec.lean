import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.Defs
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Common

/-!
# Lemma 5.2 on a finite set of states

The frozen `Lem52Stmt` is about matrices on a `Fintype`.  Here it is transported to a kernel
`K` on a `Finset S` (the states of one fibre), with the powers `matPow S K` of
`KcThm26.MinRed` (main, Minor/Red/Common.lean).  The interaction relation is stated through the
powers: `v, v'` interact when some `w ∈ S` has `K^R w v ≠ 0` and `K^R w v' ≠ 0`.
-/

namespace KcShiftTII
namespace C2Red

open Finset KcThm26.MinRed

variable {σ : Type} [DecidableEq σ]

lemma matrix_pow_eq_matPow (S : Finset σ) (K : σ → σ → ℂ) (m : ℕ) (i j : S) :
    ((Matrix.of (fun a b : S => K a b)) ^ m) i j = matPow S K m i j := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, matPow]
    by_cases h : i = j
    · subst h; simp
    · have h' : (i : σ) ≠ j := fun e => h (Subtype.ext e)
      simp [h, h']
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [Matrix.of_apply, matPow]
    rw [← Finset.sum_coe_sort S (fun w => K i w * matPow S K m w j)]
    exact Finset.sum_congr rfl (fun w _ => by rw [ih])

/-- Lemma 5.2 on a set of states. -/
theorem lem52_finset (h52 : Lem52Stmt) (S : Finset σ) (K : σ → σ → ℂ)
    (hK : ∀ u ∈ S, ∀ u' ∈ S, K u' u = star (K u u'))
    (R : ℕ) (hR : 1 ≤ R) (Sset : Finset σ) (hSS : Sset ⊆ S) (f : σ → ℂ)
    (hf0 : ∀ u, u ∉ Sset → f u = 0) (s : ℝ) (hs0 : 0 ≤ s) (hs : ∀ u, ‖f u‖ ≤ s) (Kc : ℝ)
    (hcnt : ∀ u ∈ Sset, ((Sset.filter (fun u' => ∃ w ∈ S,
        matPow S K R w u ≠ 0 ∧ matPow S K R w u' ≠ 0)).card : ℝ) ≤ Kc) :
    ‖∑ u ∈ S, ∑ u' ∈ S, star (f u) * K u u' * f u'‖ ≤
      (∑ u ∈ S, ‖f u‖ ^ 2) ^ (1 - 1 / (2 * (R : ℝ))) *
        (Kc * s ^ 2 * ∑ u ∈ Sset, ∑ w ∈ S, ‖matPow S K R w u‖ ^ 2) ^ (1 / (2 * (R : ℝ))) := by
  classical
  set A : Matrix S S ℂ := Matrix.of (fun a b : S => K a b) with hA
  have hAH : A.IsHermitian := by
    ext i j
    simp only [hA, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [hK i i.2 j j.2]; simp
  let Ss : Finset S := Finset.univ.filter (fun u : S => (u : σ) ∈ Sset)
  let f' : S → ℂ := fun u => f u
  have hf'0 : ∀ v, v ∉ Ss → f' v = 0 := by
    intro v hv
    apply hf0
    intro h; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hpow : ∀ (m : ℕ) (i j : S), (A ^ m) i j = matPow S K m i j :=
    fun m i j => matrix_pow_eq_matPow S K m i j
  have hcol : ∀ (v w : S), (Matrix.mulVec (A ^ R) (Pi.single v 1)) w = matPow S K R w v := by
    intro v w
    rw [Matrix.mulVec_single_one]; simp only [Matrix.col_apply]; exact hpow R w v
  have hcnt' : ∀ v ∈ Ss, ((Ss.filter (fun v' =>
      dotProduct (star (Matrix.mulVec (A ^ R) (Pi.single v 1)))
        (Matrix.mulVec (A ^ R) (Pi.single v' 1)) ≠ 0)).card : ℝ) ≤ Kc := by
    intro v hv
    have hvS : (v : σ) ∈ Sset := (Finset.mem_filter.mp hv).2
    refine le_trans ?_ (hcnt v hvS)
    have : ((Ss.filter (fun v' =>
      dotProduct (star (Matrix.mulVec (A ^ R) (Pi.single v 1)))
        (Matrix.mulVec (A ^ R) (Pi.single v' 1)) ≠ 0)).map (Function.Embedding.subtype _)) ⊆
        Sset.filter (fun u' => ∃ w ∈ S, matPow S K R w v ≠ 0 ∧ matPow S K R w u' ≠ 0) := by
      intro u hu
      rw [Finset.mem_map] at hu
      obtain ⟨v', hv', rfl⟩ := hu
      rw [Finset.mem_filter] at hv' ⊢
      refine ⟨(Finset.mem_filter.mp hv'.1).2, ?_⟩
      by_contra hno
      simp only [not_exists, not_and, not_not] at hno
      apply hv'.2
      unfold dotProduct
      apply Finset.sum_eq_zero
      intro w _
      simp only [Pi.star_apply, hcol]
      by_cases hw : matPow S K R w v = 0
      · simp [hw]
      · have := hno w w.2 hw
        simp only [Function.Embedding.coe_subtype] at this
        simp [this]
    have h2 := Finset.card_le_card this
    rw [Finset.card_map] at h2
    exact_mod_cast h2
  have key := h52 S A hAH R hR Ss f' hf'0 Kc s hs0 (fun v => hs v) hcnt'
  have e1 : dotProduct (star f') (Matrix.mulVec A f') =
      ∑ u ∈ S, ∑ u' ∈ S, star (f u) * K u u' * f u' := by
    unfold dotProduct Matrix.mulVec dotProduct
    simp only [Pi.star_apply, hA, Matrix.of_apply, f']
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl (fun u' _ => ?_)
    ring
  have e2 : (∑ v, ‖f' v‖ ^ 2) = ∑ u ∈ S, ‖f u‖ ^ 2 := by
    rw [← Finset.sum_coe_sort S]
  have e3 : (∑ v ∈ Ss, ∑ w, ‖(Matrix.mulVec (A ^ R) (Pi.single v 1)) w‖ ^ 2) =
      ∑ u ∈ Sset, ∑ w ∈ S, ‖matPow S K R w u‖ ^ 2 := by
    simp only [hcol]
    rw [show Ss = Sset.subtype (fun u => u ∈ S) by
      ext v; simp [Ss, Finset.mem_subtype]]
    have h1 : ∀ v : S, (∑ w : S, ‖matPow S K R w v‖ ^ 2) = ∑ w ∈ S, ‖matPow S K R w v‖ ^ 2 :=
      fun v => Finset.sum_coe_sort S (fun w => ‖matPow S K R w v‖ ^ 2)
    simp only [h1]
    exact Finset.sum_subtype_of_mem (fun u => ∑ w ∈ S, ‖matPow S K R w u‖ ^ 2) hSS
  rw [e1, e2, e3] at key
  exact key

end C2Red
end KcShiftTII

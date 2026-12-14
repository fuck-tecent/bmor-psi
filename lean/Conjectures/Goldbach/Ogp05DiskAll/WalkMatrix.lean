import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Paths
import Conjectures.Goldbach.Ogp00ElliottAll.Part02

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral
open scoped Classical
noncomputable section

section

variable {V E S T : Type*} [Fintype V] [DecidableEq V]
    (embed : V → S) (hi : Function.Injective embed) (next : E → S → S)

def letterMatrix (weight : E → S → ℝ) (e : E) : Matrix V V ℂ :=
  fun i j => if next e (embed i) = embed j then (weight e (embed i) : ℂ) else 0

include hi in
theorem walk_entry (weight : E → S → ℝ) {k : ℕ} (w : Fin k → E) (i j : V) :
    wordOperator (letterMatrix embed next weight) w i j =
      (shiftWordTerm embed next weight (embed i) (embed j) w : ℂ) := by
  induction k generalizing i with
  | zero =>
      simp [wordOperator, Matrix.one_apply, shiftWordTerm, shiftWordEnd, shiftWordWeight, hi.eq_iff, apply_ite Complex.ofReal]
  | succ k ih =>
      obtain ⟨⟨e, v⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (k+1) => E)).surjective w
      simp only [Fin.consEquiv_apply]
      rw [shiftWordTerm_cons]
      have he : wordOperator (letterMatrix embed next weight) (Fin.cons e v) =
          letterMatrix embed next weight e * wordOperator (letterMatrix embed next weight) v := by
        simp only [wordOperator, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]
      rw [he, Matrix.mul_apply, Complex.ofReal_mul]
      simp_rw [ih]
      by_cases hx : next e (embed i) ∈ Set.range embed
      · obtain ⟨z, hz⟩ := hx
        rw [sum_eq_single z]
        · simp [letterMatrix, retainedShiftWeight, ← hz]
        · intro a _ ha
          have hn : next e (embed i) ≠ embed a := fun h => ha (hi (h.symm.trans hz.symm))
          simp [letterMatrix, hn]
        · simp
      · have hn : ∀ a, next e (embed i) ≠ embed a := fun a h => hx ⟨a, h.symm⟩
        simp [letterMatrix, retainedShiftWeight, hn, hx]

def joinedMoment [Fintype T] (weight : T → E → S → ℝ) {k : ℕ}
    (x : S) (p : (Fin k → E) × (Fin k → E)) : ℝ :=
  if shiftWordEnd next x p.1 = shiftWordEnd next x p.2 then
    |uniformAverage (fun t => shiftWordWeight embed next (weight t) x p.1 *
      shiftWordWeight embed next (weight t) x p.2)| else 0

include hi in
theorem joint_entry_sum [Fintype T] (weight : T → E → S → ℝ) {k : ℕ}
    (i : V) (u v : Fin k → E) :
    (∑ j, ‖∑ t : T, ((((Fintype.card T : ℝ)⁻¹ : ℝ) : ℂ)) *
      (wordOperator (letterMatrix embed next (weight t)) u i j *
        star (wordOperator (letterMatrix embed next (weight t)) v i j))‖) ≤
      joinedMoment embed next weight (embed i) (u, v) := by
  simp_rw [walk_entry embed hi]
  unfold joinedMoment
  by_cases he : shiftWordEnd next (embed i) u = shiftWordEnd next (embed i) v
  · rw [ite_eq_left he]
    by_cases hx : shiftWordEnd next (embed i) u ∈ Set.range embed
    · obtain ⟨z, hz⟩ := hx
      rw [sum_eq_single z]
      · have hv := hz.trans he
        simp only [shiftWordTerm, hz.symm, hv.symm, ite_true, Complex.star_def,
          Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
          Complex.norm_real, Real.norm_eq_abs, uniformAverage, ← mul_sum, div_eq_inv_mul]
        exact le_rfl
      · intro a _ ha
        have hn : shiftWordEnd next (embed i) u ≠ embed a := fun h => ha (hi (h.symm.trans hz.symm))
        simp [shiftWordTerm, hn]
      · simp
    · have hn : ∀ a, shiftWordEnd next (embed i) u ≠ embed a := fun a h => hx ⟨a, h.symm⟩
      simp only [shiftWordTerm, ite_eq_right (hn _), Complex.ofReal_zero, zero_mul,
        mul_zero, sum_const_zero, norm_zero]
      exact abs_nonneg _
  · rw [ite_eq_right he]
    apply le_of_eq
    apply sum_eq_zero
    intro j _
    by_cases hu : shiftWordEnd next (embed i) u = embed j
    · have hv : shiftWordEnd next (embed i) v ≠ embed j := fun h => he (hu.trans h.symm)
      simp [shiftWordTerm, hv]
    · simp [shiftWordTerm, hu]

include hi in
theorem phase_hs_bound [Fintype T] [Fintype E] (weight : T → E → S → ℝ)
    (a : E → ℂ) (ha : ∀ e, ‖a e‖ ≤ 1) (k : ℕ) :
    uniformAverage (fun t => hsSquared ((∑ e, a e • letterMatrix embed next (weight t) e)^k)) ≤
      ∑ i : V, ∑ p : (Fin k → E) × (Fin k → E), joinedMoment embed next weight (embed i) p := by
  rw [uniformAverage, div_eq_inv_mul, mul_sum]
  apply (weighted_hs_word_bound univ (fun _ => (Fintype.card T : ℝ)⁻¹)
    (fun _ _ => by positivity) a ha (fun t => letterMatrix embed next (weight t)) k).trans
  apply sum_le_sum
  intro i _
  rw [Fintype.sum_prod_type, sum_comm]
  apply sum_le_sum
  intro u _
  rw [sum_comm]
  exact sum_le_sum fun v _ => joint_entry_sum embed hi next weight i u v

end

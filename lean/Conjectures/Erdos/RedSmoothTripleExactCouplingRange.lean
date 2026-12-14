import Mathlib

namespace Conjectures.Erdos.RstecrHelper

open Finset

lemma sum_all (f : Finset (Fin 3) → ℝ) :
    (∑ S, f S)
      = f ∅ + f {0} + f {1} + f {2} + f {0, 1} + f {0, 2} + f {1, 2} + f {0, 1, 2} := by
  rw [show (Finset.univ : Finset (Finset (Fin 3)))
      = {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_two_lt_d9
  linarith

lemma log_two_ge_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

end Conjectures.Erdos.RstecrHelper

theorem Conjectures.Erdos.RedSmoothTripleExactCouplingRange : (by
  classical
  exact
    let u := 1 - Real.log 2
    ∀ t : ℝ,
      ((∃ w : Finset (Fin 3) → ℝ, (∀ S, 0 ≤ w S) ∧ (∑ S, w S) = 1 ∧
        (∀ i : Fin 3, (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) => i ∈ S), w S) = u) ∧
        (∀ i j : Fin 3, i ≠ j →
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) => i ∈ S ∧ j ∈ S), w S) = u^2) ∧
        w Finset.univ = t) ↔ 0 ≤ t ∧ t ≤ u^2)) := by
  intro u t
  have hudef : u = 1 - Real.log 2 := rfl
  have hu0 : 0 < u := by
    rw [hudef]
    have := Conjectures.Erdos.RstecrHelper.log_two_lt_one
    linarith
  have hu2 : u ≤ 1 / 2 := by
    rw [hudef]
    have := Conjectures.Erdos.RstecrHelper.log_two_ge_half
    linarith
  constructor
  · rintro ⟨w, hw0, -, -, hpair, hwt⟩
    refine ⟨by rw [← hwt]; exact hw0 _, ?_⟩
    have h01 := hpair 0 1 (by decide)
    have hle : w Finset.univ
        ≤ ∑ S ∈ Finset.univ.filter
            (fun S : Finset (Fin 3) => (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S), w S := by
      refine Finset.single_le_sum (fun S _ => hw0 S) ?_
      simp
    rw [← hwt]
    linarith
  · rintro ⟨ht0, htu⟩
    refine ⟨fun S => if S.card = 0 then 1 - 3 * u + 3 * u ^ 2 - t
      else if S.card = 1 then u - 2 * u ^ 2 + t
      else if S.card = 2 then u ^ 2 - t else t, ?_, ?_, ?_, ?_, ?_⟩
    · intro S
      have ha : 0 ≤ 1 - 3 * u + 3 * u ^ 2 - t := by nlinarith
      have hb : 0 ≤ u - 2 * u ^ 2 + t := by nlinarith
      have hc : 0 ≤ u ^ 2 - t := by linarith
      dsimp only
      split_ifs <;> assumption
    · rw [Conjectures.Erdos.RstecrHelper.sum_all]
      norm_num
      ring
    · intro i
      rw [Finset.sum_filter, Conjectures.Erdos.RstecrHelper.sum_all]
      fin_cases i <;> norm_num <;> ring
    · intro i j hij
      rw [Finset.sum_filter, Conjectures.Erdos.RstecrHelper.sum_all]
      fin_cases i <;> fin_cases j <;> simp_all <;> norm_num <;> ring
    · norm_num

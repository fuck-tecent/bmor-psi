import Mathlib

open Polynomial in
theorem Conjectures.Goldbach.R20Fq3TwoIrreducibleRepresentationCount : (by
    classical
    exact ∀ (F : Polynomial (ZMod 3)), F.Monic → F.natDegree = 2 →
      (Finset.univ.filter (fun c : Fin 1 → ZMod 3 =>
        let F1 := Polynomial.C (c 0) + (Polynomial.X : Polynomial (ZMod 3))
        Irreducible F1 ∧ Irreducible (F - F1))).card = 1) := by
  intro F hm hd
  -- Write F = X^2 + a X + b.
  have hF : F = C 1 * X ^ 2 + C (F.coeff 1) * X + C (F.coeff 0) := by
    conv_lhs => rw [hm.as_sum, hd]
    simp [Finset.sum_range_succ]
    ring
  generalize F.coeff 1 = a at hF
  generalize F.coeff 0 = b at hF
  subst hF
  -- A quadratic over a field is irreducible iff it has no root.
  have key : ∀ c : ZMod 3,
      Irreducible (C 1 * X ^ 2 + C a * X + C b - (C c + X)) ↔
        ∀ x : ZMod 3, x ^ 2 + (a - 1) * x + (b - c) ≠ 0 := by
    intro c
    have hG : C 1 * X ^ 2 + C a * X + C b - (C c + X) =
        C 1 * X ^ 2 + C (a - 1) * X + C (b - c) := by
      simp only [map_sub, map_one]; ring
    have hdeg : (C 1 * X ^ 2 + C (a - 1) * X + C (b - c) : (ZMod 3)[X]).natDegree = 2 :=
      natDegree_quadratic one_ne_zero
    have hne : (C 1 * X ^ 2 + C (a - 1) * X + C (b - c) : (ZMod 3)[X]) ≠ 0 := by
      intro h; rw [h] at hdeg; simp at hdeg
    rw [hG, irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      Multiset.eq_zero_iff_forall_notMem]
    refine forall_congr' fun x => ?_
    rw [mem_roots hne]
    simp
  have hlin : ∀ c : ZMod 3, Irreducible (C c + X : (ZMod 3)[X]) := by
    intro c
    apply irreducible_of_degree_eq_one
    rw [add_comm]; exact degree_X_add_C c
  rw [Finset.card_eq_one]
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  simp only [hlin, true_and, key]
  clear key hlin hm hd
  revert a b
  decide

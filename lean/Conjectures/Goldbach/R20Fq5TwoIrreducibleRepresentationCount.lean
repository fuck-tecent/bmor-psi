import Mathlib

namespace R20Fq5Aux

open Polynomial

lemma irr_iff (p q : ZMod 5) :
    Irreducible (X ^ 2 + C p * X + C q : (ZMod 5)[X]) ↔ ∀ x : ZMod 5, x ^ 2 + p * x + q ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hd : (X ^ 2 + C p * X + C q : (ZMod 5)[X]).natDegree = 2 := by compute_degree!
  have h0 : (X ^ 2 + C p * X + C q : (ZMod 5)[X]) ≠ 0 := by
    intro h
    rw [h] at hd
    simp at hd
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    roots_eq_zero_iff_not_isRoot h0]
  simp [IsRoot]

lemma count (a b : ZMod 5) :
    (Finset.univ.filter (fun c : Fin 1 → ZMod 5 =>
      ∀ x : ZMod 5, x ^ 2 + (a - 1) * x + (b - c 0) ≠ 0)).card = 2 := by
  revert a b
  decide

lemma monic_two (F : (ZMod 5)[X]) (hm : F.Monic) (hd : F.natDegree = 2) :
    F = X ^ 2 + C (F.coeff 1) * X + C (F.coeff 0) := by
  have h2 : F.coeff 2 = 1 := by
    rw [← hd]
    exact hm
  conv_lhs => rw [F.as_sum_range_C_mul_X_pow, hd]
  simp [Finset.sum_range_succ, h2]
  ring

lemma key (a b : ZMod 5) (c : Fin 1 → ZMod 5) :
    (Irreducible (C (c 0) + (X : (ZMod 5)[X])) ∧
      Irreducible (X ^ 2 + C a * X + C b - (C (c 0) + (X : (ZMod 5)[X])))) ↔
      ∀ x : ZMod 5, x ^ 2 + (a - 1) * x + (b - c 0) ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h1 : Irreducible (C (c 0) + (X : (ZMod 5)[X])) := by
    apply irreducible_of_degree_eq_one
    rw [add_comm]
    exact degree_X_add_C _
  have h2 : (X ^ 2 + C a * X + C b - (C (c 0) + (X : (ZMod 5)[X]))) =
      X ^ 2 + C (a - 1) * X + C (b - c 0) := by
    simp only [C_sub, C_1]
    ring
  rw [h2, irr_iff]
  exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩

end R20Fq5Aux

theorem Conjectures.Goldbach.R20Fq5TwoIrreducibleRepresentationCount : (by
    classical
    exact ∀ (F : Polynomial (ZMod 5)), F.Monic → F.natDegree = 2 →
      (Finset.univ.filter (fun c : Fin 1 → ZMod 5 =>
        let F1 := Polynomial.C (c 0) + (Polynomial.X : Polynomial (ZMod 5))
        Irreducible F1 ∧ Irreducible (F - F1))).card = 2) := by
  intro F hm hd
  obtain ⟨a, b, rfl⟩ : ∃ a b : ZMod 5, F = Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b :=
    ⟨_, _, R20Fq5Aux.monic_two F hm hd⟩
  calc _ = (Finset.univ.filter (fun c : Fin 1 → ZMod 5 =>
          ∀ x : ZMod 5, x ^ 2 + (a - 1) * x + (b - c 0) ≠ 0)).card := by
        congr 1
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact R20Fq5Aux.key a b c
    _ = 2 := R20Fq5Aux.count a b

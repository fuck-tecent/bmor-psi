import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Tactic
import Mathlib.Data.FunLike.Fintype

open scoped BigOperators Classical
open Finset

namespace EightHourEhG3

lemma fiber {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (r : G → ℝ) (hr : ∀ a, 0 ≤ r a) (t : G) :
    (∑ c, ∑ d, if t = c * d then r c * r d else 0) ≤ ∑ c, r c ^ 2 := by
  have eqn (c d : G) : t = c * d ↔ d = c⁻¹ * t := by
    constructor
    · intro h
      rw [h]
      group
    · intro h
      rw [h]
      group
  simp_rw [eqn]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hp : (∑ c, r (c⁻¹ * t) ^ 2) = ∑ c, r c ^ 2 := by
    apply Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight t))
    intro c
    rfl
  calc
    _ ≤ ∑ c, (r c ^ 2 + r (c⁻¹ * t) ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro c _
      nlinarith [sq_nonneg (r c - r (c⁻¹ * t))]
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, hp]; ring

lemma diagonal {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (r : G → ℝ) (hr : ∀ a, 0 ≤ r a) :
    (∑ a, ∑ b, ∑ c, ∑ d,
      if a = b ∧ a * b = c * d then r a * r b * r c * r d else 0) ≤
      (∑ a, r a ^ 2) ^ 2 := by
  have he (a b c d : G) :
      (if a = b ∧ a * b = c * d then r a * r b * r c * r d else 0) =
      (if a = b then r a ^ 2 * (if a * a = c * d then r c * r d else 0) else 0) := by
    by_cases h : a = b
    · subst b; simp only [true_and, ite_true]; split_ifs <;> ring
    · simp [h]
  simp_rw [he, Finset.sum_ite_irrel, ← Finset.mul_sum]
  simp only [Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc
    _ ≤ ∑ a, r a ^ 2 * (∑ c, r c ^ 2) := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (fiber r hr (a * a)) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

lemma pairing {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (r : G → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d,
      if a = c ∧ a * b = c * d then r a * r b * r c * r d else 0) =
      (∑ a, r a ^ 2) ^ 2 := by
  have he (a b c d : G) : a = c ∧ a * b = c * d ↔ c = a ∧ d = b := by
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, (mul_left_cancel h).symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  simp_rw [he, ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hp (a b : G) : r a * r b * r a * r b = r a ^ 2 * r b ^ 2 := by ring
  simp_rw [hp]
  rw [← Finset.sum_mul_sum]
  ring

lemma swap_pairs {G : Type*} [Fintype G] (f : G → G → G → G → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have h : (∑ p : G × G, ∑ q : G × G, f p.1 p.2 q.1 q.2) =
      ∑ q : G × G, ∑ p : G × G, f p.1 p.2 q.1 q.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

lemma diagonal_right {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (r : G → ℝ) (hr : ∀ a, 0 ≤ r a) :
    (∑ a, ∑ b, ∑ c, ∑ d,
      if c = d ∧ a * b = c * d then r a * r b * r c * r d else 0) ≤
      (∑ a, r a ^ 2) ^ 2 := by
  rw [swap_pairs]
  simpa only [eq_comm, mul_comm, mul_left_comm, mul_assoc] using diagonal r hr

lemma pairing_right {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (r : G → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d,
      if a = d ∧ a * b = c * d then r a * r b * r c * r d else 0) =
      (∑ a, r a ^ 2) ^ 2 := by
  conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using pairing r

lemma repeats {G : Type*} [CommGroup G] (a b c d : G)
    (he : a * b = c * d)
    (hn : ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)) :
    a = b ∨ a = c ∨ a = d ∨ c = d := by
  by_contra h
  push_neg at h
  apply hn
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_, h.2.2.2⟩
  · intro hb
    subst c
    apply h.2.2.1
    apply mul_right_cancel (b := b)
    simpa [mul_comm] using he
  · intro hb
    subst d
    exact h.2.1 (mul_right_cancel he)

lemma point_budget {G : Type*} [CommGroup G] [DecidableEq G]
    (r : G → ℝ) (hr : ∀ a, 0 ≤ r a) (a b c d : G) :
    (if a * b = c * d ∧
        ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
      then r a * r b * r c * r d else 0) ≤
      (if a = b ∧ a * b = c * d then r a * r b * r c * r d else 0) +
      (if a = c ∧ a * b = c * d then r a * r b * r c * r d else 0) +
      (if a = d ∧ a * b = c * d then r a * r b * r c * r d else 0) +
      (if c = d ∧ a * b = c * d then r a * r b * r c * r d else 0) := by
  have hp : 0 ≤ r a * r b * r c * r d :=
    mul_nonneg (mul_nonneg (mul_nonneg (hr a) (hr b)) (hr c)) (hr d)
  by_cases he : a * b = c * d
  · simp only [he, and_true, true_and]
    by_cases hn : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
    · simp only [hn, not_true_eq_false, ite_false]
      split_ifs <;> linarith
    · simp only [hn, not_false_eq_true, ite_true]
      rcases repeats a b c d he hn with h | h | h | h <;>
        simp only [h, ite_true] at hp ⊢ <;> split_ifs <;> linarith
  · simp [he]

lemma total_budget {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (r : G → ℝ) (hr : ∀ a, 0 ≤ r a) :
    (∑ a, ∑ b, ∑ c, ∑ d,
      if a * b = c * d ∧
        ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
      then r a * r b * r c * r d else 0) ≤ 4 * (∑ a, r a ^ 2) ^ 2 := by
  have h := fun a b c d : G => point_budget r hr a b c d
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun a _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun b _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun c _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun d _ => h a b c d))))
  simp only [Finset.sum_add_distrib] at hs
  rw [pairing r, pairing_right r] at hs
  linarith [diagonal r hr, diagonal_right r hr]

lemma mask_bound (A B C D : Prop) (z R : ℝ) (hz : |z| ≤ R) (hR : 0 ≤ R) :
    |(if A ∧ B ∧ C ∧ (False → D) then z else 0) -
      (if A ∧ B ∧ C ∧ (True → D) then z else 0)| ≤
      if A ∧ ¬ D then R else 0 := by
  by_cases ha : A <;> by_cases hb : B <;> by_cases hc : C <;> by_cases hd : D <;>
    simp only [ha, hb, hc, hd, false_implies, true_implies, and_true, and_false,
      true_and, false_and, not_true_eq_false, not_false_eq_true, ite_true,
      ite_false, sub_self, sub_zero, abs_zero] <;> first | assumption | exact le_rfl

noncomputable def term {G : Type*} [CommGroup G] [DecidableEq G]
    (v : G → ℂ) (keep : G → G → G → G → Prop) (a b c d : G) : ℝ :=
    (if a * b = c * d ∧ a * b ≠ 1 ∧ keep a b c d ∧
      (False → a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
      then (v a * v b * star (v c * v d)).re else 0) -
    (if a * b = c * d ∧ a * b ≠ 1 ∧ keep a b c d ∧
      (True → a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
      then (v a * v b * star (v c * v d)).re else 0)

lemma term_bound {G : Type*} [CommGroup G] [DecidableEq G]
    (v : G → ℂ) (keep : G → G → G → G → Prop) (a b c d : G) :
      |term v keep a b c d| ≤
      if a * b = c * d ∧
        ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
      then ‖v a‖ * ‖v b‖ * ‖v c‖ * ‖v d‖ else 0 := by
    have hnorm : |(v a * v b * star (v c * v d)).re| ≤
        ‖v a‖ * ‖v b‖ * ‖v c‖ * ‖v d‖ := by
      simpa only [norm_mul, norm_star, mul_assoc] using
        Complex.abs_re_le_norm (v a * v b * star (v c * v d))
    have hm := mask_bound (a*b=c*d) (a*b≠1) (keep a b c d)
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
      _ _ hnorm (by positivity)
    by_cases hh : a*b=c*d ∧ ¬(a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    · simpa only [term, false_implies, true_implies, and_true, hh, ite_true] using hm
    · simpa only [term, false_implies, true_implies, and_true, hh, ite_false] using hm
lemma quad_abs {G : Type*} [Fintype G] (f : G → G → G → G → ℝ) :
    |∑ a, ∑ b, ∑ c, ∑ d, f a b c d| ≤
      ∑ a, ∑ b, ∑ c, ∑ d, |f a b c d| := by
    calc
      _ ≤ ∑ a, |∑ b, ∑ c, ∑ d, f a b c d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum; intro a _
        calc
          _ ≤ ∑ b, |∑ c, ∑ d, f a b c d| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ _ := by
            apply Finset.sum_le_sum; intro b _
            calc
              _ ≤ ∑ c, |∑ d, f a b c d| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ _ := by
                apply Finset.sum_le_sum; intro c _
                exact Finset.abs_sum_le_sum_abs _ _
lemma term_sum {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (v : G → ℂ) (keep : G → G → G → G → Prop) :
    (∑ a, ∑ b, ∑ c, ∑ d, |term v keep a b c d|) ≤
      4 * (∑ a, Complex.normSq (v a)) ^ 2 := by
   calc
    _ ≤ ∑ a, ∑ b, ∑ c, ∑ d,
        if a * b = c * d ∧
          ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
        then ‖v a‖ * ‖v b‖ * ‖v c‖ * ‖v d‖ else 0 := by
      apply Finset.sum_le_sum; intro a _
      apply Finset.sum_le_sum; intro b _
      apply Finset.sum_le_sum; intro c _
      apply Finset.sum_le_sum; intro d _
      exact term_bound v keep a b c d
    _ ≤ _ := by
      simpa only [Complex.normSq_eq_norm_sq] using
        total_budget (fun a => ‖v a‖) (fun a => norm_nonneg _)

lemma masked_budget {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (v : G → ℂ) (keep : G → G → G → G → Prop) :
    let W := fun (nd : Prop) => ∑ a, ∑ b, ∑ c, ∑ d,
      if a * b = c * d ∧ a * b ≠ 1 ∧ keep a b c d ∧
        (nd → a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
      then (v a * v b * star (v c * v d)).re else 0
    |W False - W True| ≤ 4 * (∑ a, Complex.normSq (v a)) ^ 2 := by
  classical
  dsimp only
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ = |∑ a, ∑ b, ∑ c, ∑ d, term v keep a b c d| := by
      apply congrArg (fun x : ℝ => |x|)
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro d _
      dsimp only [term]
      split_ifs <;> rfl
    _ ≤ _ := (quad_abs (term v keep)).trans (term_sum v keep)

end EightHourEhG3


theorem Conjectures.EhMomentFrontier.EhR4G3 : (by
  classical
  exact ∀ (q : ℕ) [NeZero q] (v : DirichletCharacter ℂ q → ℂ)
        (keep : DirichletCharacter ℂ q → DirichletCharacter ℂ q →
          DirichletCharacter ℂ q → DirichletCharacter ℂ q → Prop),
    let m : ℝ := q.totient
    let E := (∑ χ : DirichletCharacter ℂ q, Complex.normSq (v χ)) / m
    let W := fun (nd : Prop) =>
      ∑ α : DirichletCharacter ℂ q, ∑ β : DirichletCharacter ℂ q,
        ∑ γ : DirichletCharacter ℂ q, ∑ δ : DirichletCharacter ℂ q,
          if α * β = γ * δ ∧ α * β ≠ 1 ∧ keep α β γ δ ∧
            (nd → α ≠ β ∧ α ≠ γ ∧ α ≠ δ ∧ β ≠ γ ∧ β ≠ δ ∧ γ ≠ δ) then
            (v α * v β * star (v γ * v δ)).re else 0
    |(W False - W True) / m ^ 3| ≤ 4 * E ^ 2 / m) := by
  classical
  intro q _ v keep
  have hm : 0 < (q.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have h := EightHourEhG3.masked_budget v keep
  dsimp only at h ⊢
  rw [abs_div, abs_of_pos (pow_pos hm 3)]
  calc
    _ ≤ (4 * (∑ a, Complex.normSq (v a)) ^ 2) / (q.totient : ℝ) ^ 3 := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hm.le 3)
      convert h using 1
    _ = _ := by field_simp

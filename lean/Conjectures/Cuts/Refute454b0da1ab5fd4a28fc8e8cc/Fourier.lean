import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.LowerDefs

/-! Parseval for functions with prescribed frequencies and for cyclic convolution. -/
noncomputable section
namespace TFI
open Finset
open scoped ComplexConjugate BigOperators

variable {q : ℕ} [NeZero q]

private theorem char_inner (a b : ZMod q) (v w : ℂ) :
    ∑ j, (v * ZMod.stdAddChar (j*a)) * conj (w * ZMod.stdAddChar (j*b)) =
      if a = b then (q:ℂ) * (v * conj w) else 0 := by
  have e (j : ZMod q) : (v * ZMod.stdAddChar (j*a)) * conj (w * ZMod.stdAddChar (j*b)) =
      v * conj w * ZMod.stdAddChar (j * (a-b)) := by
    rw [map_mul (starRingEnd ℂ), ← AddChar.map_neg_eq_conj, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [e]
  rw [← mul_sum, AddChar.sum_mulShift (a-b) (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  simp only [sub_eq_zero]
  split <;> simp [mul_comm]

theorem sum_norm_char_sq {α : Type} (T : Finset α) (u : α → ZMod q)
    (hu : Set.InjOn u T) (v : α → ℂ) :
    ∑ j : ZMod q, ‖∑ a ∈ T, v a * ZMod.stdAddChar (j*u a)‖^2 =
      (q:ℝ) * ∑ a ∈ T, ‖v a‖^2 := by
  classical
  apply Complex.ofReal_injective
  have e (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, e, map_sum,
    sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  simp_rw [char_inner]
  rw [sum_eq_single_of_mem a ha]
  · simp
  · intro b hb hba
    exact ite_eq_right (fun h => hba (hu ha hb h).symm)

theorem sum_norm_FT_sq (v : ZMod q → ℂ) : ∑ j, ‖FT v j‖^2 = (q:ℝ) * A v :=
  sum_norm_char_sq univ id (Set.injOn_id _) v

theorem sum_norm_sq_eq_FT (v : ZMod q → ℂ) : ∑ a, ‖v a‖^2 = (∑ j, ‖FT v j‖^2) / (q:ℝ) := by
  rw [sum_norm_FT_sq, mul_div_cancel_left₀ _ (NeZero.ne _)]
  rfl

theorem FT_conv (v w : ZMod q → ℂ) (j : ZMod q) :
    FT (fun s => ∑ a, v a * w (s-a)) j = FT v j * FT w j := by
  simp only [FT, sum_mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  symm
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun b => ?_
  rw [show (Equiv.addRight a) b = b + a from rfl, add_sub_cancel_right, mul_add, AddChar.map_add_eq_mul]
  ring

theorem sum_norm_conv_sq (v : ZMod q → ℂ) :
    ∑ s, ‖∑ a, v a * v (s-a)‖^2 = (∑ j, ‖FT v j‖^4) / (q:ℝ) := by
  rw [sum_norm_sq_eq_FT (fun s => ∑ a, v a * v (s-a))]
  simp_rw [FT_conv, norm_mul, ← sq, ← pow_mul]

theorem avg_char {J : ℕ} [NeZero J] (T : Finset ℕ)
    (hT : ∀ x ∈ T, x < J) (f : ℕ → ℂ) :
    (𝔼 α : ZMod J, ‖∑ x ∈ T, f x * ZMod.stdAddChar (α*(x:ZMod J))‖^2) =
      ∑ x ∈ T, ‖f x‖^2 := by
  have hu : Set.InjOn (fun x : ℕ => (x : ZMod J)) T := by
    intro x hx y hy h
    exact (ZMod.val_natCast_of_lt (hT x hx)).symm.trans
      ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt (hT y hy)))
  rw [Fintype.expect_eq_sum_div_card,
    sum_norm_char_sq T _ hu f, ZMod.card, mul_div_cancel_left₀ _ (NeZero.ne _)]

theorem avg_char_Icc {J : ℕ} [NeZero J] {n : ℕ} (hn : n < J) (f : ℕ → ℂ) :
    (𝔼 α : ZMod J, ‖∑ x ∈ Icc 0 n, f x * ZMod.stdAddChar (α*(x:ZMod J))‖^2) =
      ∑ x ∈ Icc 0 n, ‖f x‖^2 :=
  avg_char _ (fun _ hx => lt_of_le_of_lt (mem_Icc.mp hx).2 hn) f

end TFI

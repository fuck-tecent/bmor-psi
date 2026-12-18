import Mathlib

section
/-! One-sided fixed-point errors for positive truncated convolutions. -/

namespace Physical186

open Finset
open scoped BigOperators

namespace ConvolutionError

variable {n : ℕ}

/-- Coefficient `k` of the ordinary convolution on the retained initial part. -/
noncomputable def conv (a b : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ i, ∑ j, if i.val+j.val = k.val then a i*b j else 0

noncomputable def mass (a : Fin n → ℝ) : ℝ := ∑ i, a i

theorem conv_nonneg {a b : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (k : Fin n) :
    0 ≤ conv a b k := by
  unfold conv
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => by split <;> [exact mul_nonneg (ha i) (hb j); exact le_rfl]

theorem mass_nonneg {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) : 0 ≤ mass a :=
  sum_nonneg fun i _ => ha i

theorem mass_conv_le {a b : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    mass (conv a b) ≤ mass a * mass b := by
  unfold mass conv
  rw [show (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
    if i.val+j.val = k.val then a i*b j else 0) =
      ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
      if i.val+j.val = k.val then a i*b j else 0 from sum_comm, sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum,sum_comm]
  apply sum_le_sum
  intro j _
  by_cases h : i.val+j.val < n
  · let k : Fin n := ⟨i.val+j.val,h⟩
    have hterm (v : Fin n) : i.val+j.val = v.val ↔ v = k := by
      constructor
      · intro hv
        exact Fin.ext hv.symm
      · intro hv
        rw [hv]
    simp only [hterm,sum_ite_eq',mem_univ,ite_true,le_refl]
  · have hterm (v : Fin n) : i.val+j.val ≠ v.val := fun hv => h (hv ▸ v.isLt)
    simp only [ite_eq_right (hterm _),sum_const_zero]
    exact mul_nonneg (ha i) (hb j)

theorem conv_add_errors (a b da db : Fin n → ℝ) (k : Fin n) :
    conv (fun i => a i+da i) (fun i => b i+db i) k =
      conv a b k + (conv da b k + conv a db k + conv da db k) := by
  unfold conv
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split_ifs <;> ring

/-- A single downward-rounded convolution has a global error controlled by the
    two input masses, the input errors, and the loss per retained coefficient. -/
theorem propagated_error {a b da db c : Fin n → ℝ} {A B E F η : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hda : ∀ i, 0 ≤ da i) (hdb : ∀ i, 0 ≤ db i)
    (hA : mass a ≤ A) (hB : mass b ≤ B) (hE : mass da ≤ E) (hF : mass db ≤ F)
    (hc : ∀ k, 0 ≤ conv a b k - c k ∧ conv a b k - c k ≤ η) :
    (∀ k, 0 ≤ conv (fun i => a i+da i) (fun i => b i+db i) k - c k) ∧
      mass (fun k => conv (fun i => a i+da i) (fun i => b i+db i) k-c k) ≤
        E*B+A*F+E*F+(n:ℝ)*η := by
  have hEB : mass da * mass b ≤ E*B :=
    mul_le_mul hE hB (mass_nonneg hb) ((mass_nonneg hda).trans hE)
  have hAF : mass a * mass db ≤ A*F :=
    mul_le_mul hA hF (mass_nonneg hdb) ((mass_nonneg ha).trans hA)
  have hEF : mass da * mass db ≤ E*F :=
    mul_le_mul hE hF (mass_nonneg hdb) ((mass_nonneg hda).trans hE)
  constructor
  · intro k
    rw [conv_add_errors,add_comm,add_sub_assoc]
    exact add_nonneg (add_nonneg (add_nonneg (conv_nonneg hda hb k) (conv_nonneg ha hdb k))
      (conv_nonneg hda hdb k)) (hc k).1
  · unfold mass
    have heq (k : Fin n) : conv (fun i => a i+da i) (fun i => b i+db i) k-c k =
      conv da b k + conv a db k + conv da db k + (conv a b k-c k) := by
      rw [conv_add_errors]
      ring
    simp only [heq,sum_add_distrib]
    have hround : (∑ k : Fin n, (conv a b k-c k)) ≤ (n:ℝ)*η := by
      calc
        _ ≤ ∑ _k : Fin n, η := sum_le_sum (fun k _ => (hc k).2)
        _ = _ := by simp [nsmul_eq_mul]
    exact add_le_add (add_le_add (add_le_add ((mass_conv_le hda hb).trans hEB)
      ((mass_conv_le ha hdb).trans hAF)) ((mass_conv_le hda hdb).trans hEF)) hround

/-- A signed radial contraction retains cancellation and pays only a single
    sup-norm multiple of the global error. -/
theorem signed_contraction {a da w : Fin n → ℝ} {E W : ℝ}
    (hda : ∀ i, 0 ≤ da i) (hE : mass da ≤ E) (hW : 0 ≤ W)
    (hw : ∀ i, |w i| ≤ W) :
    |(∑ i, w i*(a i+da i)) - ∑ i, w i*a i| ≤ W*E := by
  have heq : (∑ i, w i*(a i+da i)) - ∑ i, w i*a i = ∑ i, w i*da i := by
    simp only [mul_add,sum_add_distrib,add_sub_cancel_left]
  rw [heq]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ i, W*da i := sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (hda i)]
      exact mul_le_mul_of_nonneg_right (hw i) (hda i)
    _ = W*mass da := by rw [mass,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hE hW

/-- Rounding a product numerator down by one scale unit costs at most one
    unit in the output precision. -/
theorem rounding_loss (num S : ℕ) (hS : 0 < S) :
    0 ≤ (num:ℝ)/(S:ℝ)^2 - ((num/S:ℕ):ℝ)/S ∧
    (num:ℝ)/(S:ℝ)^2 - ((num/S:ℕ):ℝ)/S ≤ 1/(S:ℝ) := by
  have hS' : 0 < (S:ℝ) := Nat.cast_pos.mpr hS
  have hdiv : (num:ℝ) = ((num/S:ℕ):ℝ)*S + ((num % S:ℕ):ℝ) := by
    exact_mod_cast (show num = (num/S)*S + num % S by rw [Nat.mul_comm (num/S) S,Nat.div_add_mod])
  have heq : (num:ℝ)/(S:ℝ)^2 - ((num/S:ℕ):ℝ)/S = ((num % S:ℕ):ℝ)/(S:ℝ)^2 := by
    field_simp [hS'.ne']
    linear_combination hdiv
  rw [heq]
  constructor
  · positivity
  · calc
      _ ≤ (S:ℝ)/(S:ℝ)^2 := div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.mod_lt num hS).le) (by positivity)
      _ = _ := by field_simp [hS'.ne']

end ConvolutionError
end Physical186
end


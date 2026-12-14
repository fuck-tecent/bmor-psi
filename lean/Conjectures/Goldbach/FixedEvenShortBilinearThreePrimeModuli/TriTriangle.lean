import Mathlib

/- TriTriangle -/
section

/-! A strict comparison is a disjoint union of one relation per binary
place. At the highest differing place the two labels are consecutive and
the first is even. Additive character orthogonality separates that
relation into an average of products of two bounded weights. -/

namespace Tri
open Finset

private theorem adjacent_char {m x y : ℕ} [NeZero m] (hx : x + 1 < m) (hy : y < m)
    (z : ℂ) :
    (∑ t : ZMod m, (if x % 2 = 0 then ZMod.stdAddChar (t * ((x+1 : ℕ) : ZMod m)) else 0) *
      ZMod.stdAddChar (-(t * (y : ZMod m))) * z) =
    (m : ℂ) * (if x % 2 = 0 ∧ x + 1 = y then z else 0) := by
  by_cases he : x % 2 = 0
  · have hinj : (((x + 1 : ℕ) : ZMod m) = y) ↔ x + 1 = y := by
      constructor
      · intro h
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hv
      · exact fun h => congrArg (Nat.cast : ℕ → ZMod m) h
    simp only [he, ite_true, true_and, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
    rw [← sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m), ZMod.card]
    simp only [sub_eq_zero, hinj]
    split <;> simp
  · simp [he]

private theorem adjacent_bound {ι κ : Type*} {I : Finset ι} {J : Finset κ}
    {m : ℕ} [NeZero m] (u : ι → ℕ) (v : κ → ℕ) (f : ι → κ → ℂ) {K : ℝ}
    (hu : ∀ i ∈ I, u i + 1 < m) (hv : ∀ j ∈ J, v j < m)
    (h : ∀ (a : ι → ℂ) (b : κ → ℂ), (∀ i ∈ I, ‖a i‖ ≤ 1) →
      (∀ j ∈ J, ‖b j‖ ≤ 1) →
      ‖∑ i ∈ I, ∑ j ∈ J, a i * b j * f i j‖ ≤ K) :
    ‖∑ i ∈ I, ∑ j ∈ J, if u i % 2 = 0 ∧ u i + 1 = v j then f i j else 0‖ ≤ K := by
  let a (t : ZMod m) (i : ι) :=
    if u i % 2 = 0 then ZMod.stdAddChar (t * ((u i + 1 : ℕ) : ZMod m)) else 0
  let b (t : ZMod m) (j : κ) := ZMod.stdAddChar (-(t * (v j : ZMod m)))
  let value (t : ZMod m) := ∑ i ∈ I, ∑ j ∈ J, a t i * b t j * f i j
  have bound (t : ZMod m) : ‖value t‖ ≤ K := by
    refine h (a t) (b t) ?_ ?_
    · intro i _
      unfold a
      split <;> simp [AddChar.norm_apply]
    · intro j _
      exact (AddChar.norm_apply _ _).le
  have expand : (∑ t : ZMod m, value t) =
      (m:ℂ) * ∑ i ∈ I, ∑ j ∈ J, if u i % 2 = 0 ∧ u i + 1 = v j then f i j else 0 := by
    unfold value
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun j hj => adjacent_char (hu i hi) (hv j hj) _
  have hz := (norm_sum_le univ value).trans
    (sum_le_sum (s := (univ : Finset (ZMod m))) (g := fun _ => K) fun t _ => bound t)
  rw [expand, norm_mul, Complex.norm_natCast, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hz
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast (NeZero.pos m) : (0:ℝ) < m)).mp hz

private theorem split_bit (x y : ℕ) (z : ℂ) :
    (if x < y then z else 0) =
      (if x / 2 < y / 2 then z else 0) +
      (if x % 2 = 0 ∧ x + 1 = y then z else 0) := by
  split_ifs <;> first | omega | simp

private theorem triangle_bits {ι κ : Type*} {I : Finset ι} {J : Finset κ}
    (d : ℕ) (u : ι → ℕ) (v : κ → ℕ) (f : ι → κ → ℂ) {K : ℝ}
    (hu : ∀ i ∈ I, u i < 2 ^ d) (hv : ∀ j ∈ J, v j < 2 ^ d) (hK : 0 ≤ K)
    (h : ∀ (a : ι → ℂ) (b : κ → ℂ), (∀ i ∈ I, ‖a i‖ ≤ 1) →
      (∀ j ∈ J, ‖b j‖ ≤ 1) →
      ‖∑ i ∈ I, ∑ j ∈ J, a i * b j * f i j‖ ≤ K) :
    ‖∑ i ∈ I, ∑ j ∈ J, if u i < v j then f i j else 0‖ ≤ (d:ℝ) * K := by
  induction d generalizing u v with
  | zero =>
    have hz : (∑ i ∈ I, ∑ j ∈ J, if u i < v j then f i j else 0) = 0 := by
      refine sum_eq_zero fun i _ => sum_eq_zero fun j hj => ?_
      have h0 := hv j hj
      rw [pow_zero] at h0
      exact ite_eq_right (by omega)
    rw [hz, norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hK
  | succ d ih =>
    have h₁ := ih (fun i => u i / 2) (fun j => v j / 2)
      (fun i hi => (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
        (by rw [← pow_succ]; exact hu i hi))
      (fun j hj => (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
        (by rw [← pow_succ]; exact hv j hj))
    have h₂ := adjacent_bound (m := 2 ^ (d+1) + 1) u v f
      (fun i hi => Nat.succ_lt_succ (hu i hi)) (fun j hj => Nat.lt_succ_of_lt (hv j hj)) h
    have hs (i : ι) (j : κ) := split_bit (u i) (v j) (f i j)
    simp_rw [hs, sum_add_distrib]
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

/-- Separate a strict cutoff on two independently weighted index sets, at
a cost of one copy of the uniform bound per binary digit of the labels. -/
theorem triangle {ι κ : Type*} {I : Finset ι} {J : Finset κ}
    {N : ℕ} (u : ι → ℕ) (v : κ → ℕ) (f : ι → κ → ℂ) {K : ℝ}
    (hu : ∀ i ∈ I, u i ≤ N) (hv : ∀ j ∈ J, v j ≤ N) (hK : 0 ≤ K)
    (h : ∀ (a : ι → ℂ) (b : κ → ℂ), (∀ i ∈ I, ‖a i‖ ≤ 1) →
      (∀ j ∈ J, ‖b j‖ ≤ 1) →
      ‖∑ i ∈ I, ∑ j ∈ J, a i * b j * f i j‖ ≤ K) :
    ‖∑ i ∈ I, ∑ j ∈ J, if u i < v j then f i j else 0‖ ≤
      ((Nat.log 2 N : ℝ) + 1) * K := by
  have hn := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  simpa only [Nat.cast_succ] using
    triangle_bits (Nat.log 2 N + 1) u v f (fun i hi => (hu i hi).trans_lt hn)
      (fun j hj => (hv j hj).trans_lt hn) hK h

end Tri

end

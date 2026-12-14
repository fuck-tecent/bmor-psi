import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.StationDefs

/-!
Multiplicative coordinates for the two complete sums. In each pair the
nonlinear term is a multiple of j/(xy). Its exact quadratic expansion on the
layer gives both differences, with no division by 2.
-/

noncomputable section
namespace Dwork.Tau.Station
open Finset
open scoped ComplexConjugate

variable {q m l : ℕ}

section Sums

variable [NeZero q]

theorem K3_eq_sum (t : ZMod q) :
    K3 t = ∑ z, phase (kPhase t z) := by
  rw [← (finTwoArrowEquiv (ZMod q)ˣ).symm.sum_comp, Fintype.sum_prod_type]
  simp [kPhase, K3, K, finTwoArrowEquiv]

private def five (R : Type) : R × R × R × R × R ≃ (Fin 5 → R) where
  toFun z := ![z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2, z.1]
  invFun x := (x 4, x 0, x 1, x 2, x 3)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

private lemma conj_phase (a : ZMod q) : conj (phase a) = phase (-a) :=
  (AddChar.map_neg_eq_conj _ _).symm

private lemma sum_expand {ι : Type} [Fintype ι] (c : ℂ) (f g : ι → ι → ℂ) :
    c * (∑ i, ∑ j, f i j) * conj (∑ i, ∑ j, g i j) =
      ∑ i, ∑ j, ∑ u, ∑ v, c * f i j * conj (g u v) := by
  simp only [map_sum]
  conv_lhs =>
    lhs
    simp only [mul_sum]
  simp only [sum_mul]
  simp only [mul_sum]

theorem S_eq_sum (k t₁ t₂ : ZMod q) :
    S k t₁ t₂ = ∑ z, phase (sPhase k t₁ t₂ z) := by
  rw [← (five (ZMod q)ˣ).sum_comp]
  simp only [S, K3, K, sum_expand, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [conj_phase, ← phase_add, ← phase_add]
  apply congrArg phase
  change _ = (x:ZMod q) + (y:ZMod q) - (u:ZMod q) - (v:ZMod q) +
    (j:ZMod q) * (k + t₁ * ((x*y)⁻¹).val - t₂ * ((u*v)⁻¹).val)
  ring

end Sums

section Taylor

/-- The quadratic part of one pair of coordinates, with w the displacement
of the multiplier j. For the single sum w is zero. -/
private def block (m x y a u v w : ZMod q) : ZMod q :=
  x * (1 + m*u) + y * (1 + m*v) +
    a * (1 + m*(w-u-v) + m^2*(u^2+v^2+u*v-w*(u+v)))

private lemma trunc_mul (h : Layer q m l) (a b c d : ZMod q) :
    (1 + m*a + (m:ZMod q)^2*b) * (1 + m*c + (m:ZMod q)^2*d) =
    1 + m*(a+c) + (m:ZMod q)^2*(b+d+a*c) := by
  linear_combination (a*d + b*c + m*b*d) * h.cube

private lemma pair_ratio (h : Layer q m l) (u v w : ZMod q) :
    (1 + m*w) * ((1 - m*u + (m:ZMod q)^2*u^2) * (1 - m*v + (m:ZMod q)^2*v^2)) =
      1 + m*(w-u-v) + (m:ZMod q)^2*(u^2+v^2+u*v-w*(u+v)) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← mul_neg, ← mul_neg, trunc_mul h]
  have he := trunc_mul h w 0 (-u + -v) (u^2+v^2+ -u * -v)
  rw [mul_zero, add_zero] at he
  rw [he]
  ring

private lemma block_shift (h : Layer q m l) {n : ℕ} (x : Fin n → (ZMod q)ˣ)
    (u : Fin n → ZMod q) (i j : Fin n) (a w : ZMod q) :
    (shift h x u i).val + (shift h x u j).val +
      a * (1 + m*w) * ((shift h x u i * shift h x u j)⁻¹).val =
    block m (x i).val (x j).val (a * ((x i * x j)⁻¹).val) (u i) (u j) w := by
  rw [block, ← pair_ratio h, shift_val, shift_val, mul_inv, Units.val_mul, shift_inv, shift_inv,
    mul_inv, Units.val_mul]
  ring

private lemma k_shift (h : Layer q m l) (t : ZMod q) (x : Fin 2 → (ZMod q)ˣ)
    (u : Fin 2 → ZMod q) :
    kPhase t (shift h x u) =
      block m (x 0).val (x 1).val (t * ((x 0 * x 1)⁻¹).val) (u 0) (u 1) 0 := by
  rw [kPhase, ← block_shift h, mul_zero, add_zero, mul_one]

private lemma s_shift (h : Layer q m l) (k t₁ t₂ : ZMod q) (x : Fin 5 → (ZMod q)ˣ)
    (u : Fin 5 → ZMod q) :
    sPhase k t₁ t₂ (shift h x u) =
      block m (x 0).val (x 1).val (t₁ * (x 4).val * ((x 0 * x 1)⁻¹).val) (u 0) (u 1) (u 4) -
      block m (x 2).val (x 3).val (t₂ * (x 4).val * ((x 2 * x 3)⁻¹).val) (u 2) (u 3) (u 4) +
      k * (x 4).val * (1 + m*u 4) := by
  rw [sPhase, ← block_shift h, ← block_shift h, shift_val h x u 4]
  ring

private lemma first_u (h : Layer q m l) (X Y a u v w : ZMod q) :
    block m X Y a (u+l) v w - block m X Y a u v w = m*l*(X-a) := by
  unfold block
  linear_combination (a * (2*u+l+v-w)) * h.zero

private lemma first_v (h : Layer q m l) (X Y a u v w : ZMod q) :
    block m X Y a u (v+l) w - block m X Y a u v w = m*l*(Y-a) := by
  unfold block
  linear_combination (a * (2*v+l+u-w)) * h.zero

private lemma first_w (h : Layer q m l) (X Y a u v w : ZMod q) :
    block m X Y a u v (w+l) - block m X Y a u v w = m*l*a := by
  unfold block
  linear_combination -(a * (u+v)) * h.zero

private lemma second_u (m X Y a u v w x y z : ZMod q) :
    block m X Y a (u+x+1) (v+y) (w+z) - block m X Y a (u+1) v w -
      block m X Y a (u+x) (v+y) (w+z) + block m X Y a u v w = m^2*(a*(2*x+y-z)) := by
  unfold block
  ring

private lemma second_v (m X Y a u v w x y z : ZMod q) :
    block m X Y a (u+x) (v+y+1) (w+z) - block m X Y a u (v+1) w -
      block m X Y a (u+x) (v+y) (w+z) + block m X Y a u v w = m^2*(a*(x+2*y-z)) := by
  unfold block
  ring

private lemma second_w (m X Y a u v w x y z : ZMod q) :
    block m X Y a (u+x) (v+y) (w+z+1) - block m X Y a u v (w+1) -
      block m X Y a (u+x) (v+y) (w+z) + block m X Y a u v w = m^2*(-a*(x+y)) := by
  unfold block
  ring

end Taylor

theorem k_jet [NeZero q] (h : Layer q m l) (t : ZMod q) :
    Jet h (kPhase t) (kGrad t) (kHess t) := by
  constructor
  · intro x u i
    simp only [k_shift]
    fin_cases i <;> simp [kGrad, -mul_inv_rev]
    · exact first_u h _ _ _ _ _ _
    · exact first_v h _ _ _ _ _ _
  · intro x u z i
    let a := t * ((x 0 * x 1)⁻¹).val
    simp only [k_shift]
    fin_cases i <;> simp [kHess, -mul_inv_rev]
    · simpa only [add_zero, sub_zero] using
        second_u m (x 0).val (x 1).val a (u 0) (u 1) 0 (z 0) (z 1) 0
    · simpa only [add_zero, sub_zero] using
        second_v m (x 0).val (x 1).val a (u 0) (u 1) 0 (z 0) (z 1) 0

theorem s_jet [NeZero q] (h : Layer q m l) (k t₁ t₂ : ZMod q) :
    Jet h (sPhase k t₁ t₂) (sGrad k t₁ t₂) (sHess t₁ t₂) := by
  constructor
  · intro x u i
    let a := t₁ * (x 4).val * ((x 0 * x 1)⁻¹).val
    let b := t₂ * (x 4).val * ((x 2 * x 3)⁻¹).val
    simp only [s_shift]
    fin_cases i <;> simp [sGrad, -mul_inv_rev]
    · linear_combination first_u h (x 0).val (x 1).val a (u 0) (u 1) (u 4)
    · linear_combination first_v h (x 0).val (x 1).val a (u 0) (u 1) (u 4)
    · linear_combination -first_u h (x 2).val (x 3).val b (u 2) (u 3) (u 4)
    · linear_combination -first_v h (x 2).val (x 3).val b (u 2) (u 3) (u 4)
    · linear_combination first_w h (x 0).val (x 1).val a (u 0) (u 1) (u 4) -
        first_w h (x 2).val (x 3).val b (u 2) (u 3) (u 4)
  · intro x u z i
    let a := t₁ * (x 4).val * ((x 0 * x 1)⁻¹).val
    let b := t₂ * (x 4).val * ((x 2 * x 3)⁻¹).val
    simp only [s_shift]
    fin_cases i <;> simp [sHess, -mul_inv_rev]
    · linear_combination
        second_u m (x 0).val (x 1).val a (u 0) (u 1) (u 4) (z 0) (z 1) (z 4)
    · linear_combination
        second_v m (x 0).val (x 1).val a (u 0) (u 1) (u 4) (z 0) (z 1) (z 4)
    · linear_combination
        -second_u m (x 2).val (x 3).val b (u 2) (u 3) (u 4) (z 2) (z 3) (z 4)
    · linear_combination
        -second_v m (x 2).val (x 3).val b (u 2) (u 3) (u 4) (z 2) (z 3) (z 4)
    · linear_combination
        second_w m (x 0).val (x 1).val a (u 0) (u 1) (u 4) (z 0) (z 1) (z 4) -
        second_w m (x 2).val (x 3).val b (u 2) (u 3) (u 4) (z 2) (z 3) (z 4)

end Dwork.Tau.Station

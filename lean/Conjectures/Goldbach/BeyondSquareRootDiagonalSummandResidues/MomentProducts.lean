import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.MomentRows

/- Identifications of the six product families with subfamilies of the
   nine-variable system. The first two displacements use a common shear. -/
namespace GBDiag.MF
noncomputable section
open Finset GreenTao
open scoped BigOperators

abbrev Pair := Bool × Bool
abbrev GIndex := (Pair ⊕ Pair ⊕ Pair) ⊕ Triple

def first (_ : Unit) : Row := .inl (.u false false false)
def second (i : Bool) : Row := .inl (.b false i false)
def third (ij : Pair) : Row := .inl (.c false ij.1 ij.2)
def urow (ijk : Triple) : Row := .inl (.u ijk.1 ijk.2.1 ijk.2.2)
def grow (r : Bool) : GIndex → Row
  | .inl (.inl jk) => .inl (.a r jk.1 jk.2)
  | .inl (.inr (.inl ik)) => .inl (.b r ik.1 ik.2)
  | .inl (.inr (.inr ij)) => .inl (.c r ij.1 ij.2)
  | .inr ijk => .inr (r,ijk)

def ug : Triple ⊕ GIndex → Row := Sum.elim urow (grow false)
def ugg : (Triple ⊕ GIndex) ⊕ GIndex → Row := Sum.elim ug (grow true)

theorem first_inj : Function.Injective first := fun _ _ _ => Subsingleton.elim _ _
theorem second_inj : Function.Injective second := by
  intro i j
  simp [second]

theorem third_inj : Function.Injective third := by
  rintro ⟨i,j⟩ ⟨i',j'⟩
  simp [third]

theorem urow_inj : Function.Injective urow := by
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩
  simp [urow]

private theorem grow_inj {r r' : Bool} {x y : GIndex} (h : grow r x = grow r' y) :
    r = r' ∧ x = y := by
  rcases x with ((⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩) | t) <;>
    rcases y with ((⟨k,l⟩ | ⟨k,l⟩ | ⟨k,l⟩) | s) <;>
      simp [grow] at h ⊢ <;> exact h

private theorem urow_ne (x : Triple) (r : Bool) (y : GIndex) : urow x ≠ grow r y := by
  rcases y with ((jk | ik | ij) | ijk) <;> simp [urow, grow]

theorem ug_inj : Function.Injective ug := by
  rintro (x|x) (y|y) h
  · exact congrArg Sum.inl (urow_inj h)
  · exact (urow_ne x false y h).elim
  · exact (urow_ne y false x h.symm).elim
  · exact congrArg Sum.inr (grow_inj (x := x) (y := y) (r := false) (r' := false) h).2

private theorem ug_ne (x : Triple ⊕ GIndex) (y : GIndex) : ug x ≠ grow true y := by
  cases x with
  | inl x => exact urow_ne x true y
  | inr x =>
    intro h
    have he : false = true := (grow_inj (x := x) (r := false) h).1
    contradiction

theorem ugg_inj : Function.Injective ugg := by
  rintro (x|x) (y|y) h
  · exact congrArg Sum.inl (ug_inj h)
  · exact (ug_ne x y h).elim
  · exact (ug_ne y x h.symm).elim
  · exact congrArg Sum.inr (grow_inj (x := x) (y := y) (r := true) (r' := true) h).2

theorem first_mask : (mask first).card = 1 := by decide +kernel
theorem second_mask : (mask second).card = 2 := by decide +kernel
theorem third_mask : (mask third).card = 4 := by decide +kernel
theorem urow_mask : (mask urow).card = 8 := by decide +kernel
theorem ug_mask : (mask ug).card = 20 := by decide +kernel
theorem ugg_mask : (mask ugg).card = 32 := by decide +kernel

private theorem prod_quad (μ : ℤ → ℝ) (x u v : ℤ) :
    (∏ i : Pair, μ (x + pick i.1 u + pick i.2 v)) = quad μ x u v := by
  simp [Pair, Fintype.prod_prod_type, pick, quad]
  ac_rfl

private theorem prod_cube (μ : ℤ → ℝ) (x u v w : ℤ) :
    (∏ i : Triple, μ (x + pick i.1 u + pick i.2.1 v + pick i.2.2 w)) =
      quad μ x u v * quad μ (x+w) u v := by
  simp [Triple, Fintype.prod_prod_type, pick, quad, add_comm, add_left_comm]
  ac_rfl

private theorem pick_mul (i : Bool) (y z : ℤ) : pick i y * z = pick i (y*z) := by
  cases i <;> simp [pick]

private theorem pick_one (i : Bool) (z : ℤ) : pick i 1 * z = pick i z := by
  rw [pick_mul, one_mul]

private theorem pick_false (z : ℤ) : pick false z = 0 := rfl

private theorem shear (r : Bool) (l V t t' a : ℤ) :
    l * (V*t+a) + pick r (l * (V * (t' - t))) = l * (V * (if r then t' else t) + a) := by
  cases r <;> simp [pick]
  ring

private theorem sub_t (r : Bool) (t t' : ℤ) : t + pick r (t'-t) = if r then t' else t := by
  cases r <;> simp [pick]

variable (W V a b Z : ℕ) (h g s i j k x t t' : ℤ)

private theorem weight_left (r : Side) :
    weight W V a b Z h g s i j k x t t' (.inl r) =
      let l := side h g r
      majorX W Z b (x + ((l.slope - s) * (V*t + a) + l.copy * (V*(t'-t))) +
        l.u*V*i + l.v*V*j + l.w*V*k) := by
  simp only [weight, plusOne, ite_true, wh, addr, majorX, add_assoc]

private theorem weight_right (r : Bool) (q : Triple) :
    weight W V a b Z h g s i j k x t t' (.inr (r,q)) =
      majorT V Z a ((if r then t' else t) + pick q.1 i + pick q.2.1 j + pick q.2.2 k) := by
  simp only [weight, plusOne, Bool.false_eq_true, ite_false, wh, addr, majorT, rside, pick_one,
    sub_t, zero_add]

theorem first_prod :
    (∏ d, weight W V a b Z h g 0 i j k x t t' (first d)) = majorX W Z b x := by
  simp [first, weight_left, side, pick_false]

theorem second_prod :
    (∏ d, weight W V a b Z h g g i j k x t t' (second d)) = momA₂ (majorX W Z b) V h g i x := by
  simp [second, weight_left, side, pick, momA₂, mul_comm]

theorem third_prod :
    (∏ d, weight W V a b Z h g (h+g) i j k x t t' (third d)) =
      momA₃ (majorX W Z b) V h g i j x := by
  simp only [third, weight_left, side, pick_false, pick_mul, sub_self, zero_mul, add_zero,
    prod_quad, momA₃]

theorem urow_prod :
    (∏ d, weight W V a b Z h g 0 i j k x t t' (urow d)) =
      momU (majorX W Z b) V h g i j k x := by
  simp only [urow, weight_left, side, pick_mul, sub_self, zero_mul, add_zero, prod_cube, momU]

theorem grow_prod (r : Bool) :
    (∏ d, weight W V a b Z h g 0 i j k x t t' (grow r d)) =
      momG (majorX W Z b) (majorT V Z a) V a h g i j k x (if r then t' else t) := by
  simp only [GIndex, Fintype.prod_sum_type, grow, weight_left, weight_right, side, pick_mul,
    sub_zero, zero_mul, add_zero, shear, prod_cube, prod_quad, momG, mul_assoc]

theorem ug_prod :
    (∏ d, weight W V a b Z h g 0 i j k x t t' (ug d)) =
      momU (majorX W Z b) V h g i j k x *
        momG (majorX W Z b) (majorT V Z a) V a h g i j k x t := by
  rw [Fintype.prod_sum_type]
  exact congrArg₂ (· * ·) (urow_prod W V a b Z h g i j k x t t')
    (grow_prod W V a b Z h g i j k x t t' false)

theorem ugg_prod :
    (∏ d, weight W V a b Z h g 0 i j k x t t' (ugg d)) =
      momU (majorX W Z b) V h g i j k x *
        momG (majorX W Z b) (majorT V Z a) V a h g i j k x t *
        momG (majorX W Z b) (majorT V Z a) V a h g i j k x t' := by
  rw [Fintype.prod_sum_type]
  exact congrArg₂ (· * ·) (ug_prod W V a b Z h g i j k x t t')
    (grow_prod W V a b Z h g i j k x t t' true)

end
end GBDiag.MF

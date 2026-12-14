import Conjectures.PlanarJacobian.DegreeWindowReduction.TotalFaceMap
import Conjectures.PlanarJacobian.DegreeWindowReduction.LeadingRow

noncomputable section
namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra

variable {k : Type*} [Field k] {N : ℤ}

/-- Weighted rows multiply by convolving their weight indices. -/
theorem lineBlock_mul (w v : ℤ) (p q : k[X]) :
    lineBlock N w p * lineBlock N v q = lineBlock N (w+v) (p*q) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [lineBlock_add, add_mul, hp, hr, add_mul, lineBlock_add]
  | monomial i a =>
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [lineBlock_add, mul_add, hq, hr, mul_add, lineBlock_add]
    | monomial j b =>
      rw [lineBlock_monomial, lineBlock_monomial, single_mul_single,
        monomial_mul_monomial, lineBlock_monomial, Prod.mk_add_mk, Nat.cast_add]
      congr 2
      ring

private theorem shiftMap_atom_mul (a : k) (e f : ℤ × ℕ) (c d : k) :
    shiftMap N a (single e c * single f d) =
      shiftMap N a (single e c) * shiftMap N a (single f d) := by
  have block (z : ℤ × ℕ) (b : k) :
      single z b = lineBlock N (N*z.2-z.1) (monomial z.2 b) := by
    rw [lineBlock_monomial, sub_sub_cancel]
  rw [block e c, block f d, lineBlock_mul, shiftMap_row, shiftMap_row,
    shiftMap_row, mul_comp, lineBlock_mul]

theorem shiftMap_mul (a : k) (F G : L k) :
    shiftMap N a (F*G) = shiftMap N a F * shiftMap N a G := by
  have zero : shiftMap N a (0 : L k) = 0 := by
    simpa using shiftMap_constant (N := N) a 0
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, zero, zero_mul]
  | add A B h₁ h₂ => rw [add_mul, shiftMap_add, shiftMap_add, add_mul, h₁, h₂]
  | single e c =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, zero, mul_zero]
    | add A B h₁ h₂ => rw [mul_add, shiftMap_add, shiftMap_add, mul_add, h₁, h₂]
    | single f d => exact shiftMap_atom_mul a e f c d

theorem shiftMap_first (a : k) (x : ℤ) (c : k) :
    shiftMap N a (single (x,0) c) = single (x,0) c := by
  have e : lineBlock N (-x) (C c) = single (x,0) c := by
    rw [← monomial_zero_left, lineBlock_monomial]
    simp
  rw [← e, shiftMap_row, C_comp]

theorem shiftMap_second (a : k) :
    shiftMap N a (single (0,1) 1) = single (0,1) 1 + single (-N,0) a := by
  have ex : lineBlock N N (X : k[X]) = single (0,1) 1 := by
    rw [← monomial_one_one_eq_X, lineBlock_monomial]
    simp
  have ec : lineBlock N N (C a) = single (-N,0) a := by
    rw [← monomial_zero_left, lineBlock_monomial]
    simp
  rw [← ex, shiftMap_row, X_comp, lineBlock_add, ec]

private theorem embed_X₀ :
    embed (MvPolynomial.X 0 : Plane k) = single (1,0) 1 := by
  rw [← pow_one (MvPolynomial.X 0), MvPolynomial.X_pow_eq_monomial, embed_monomial]
  simp [includeExp]

private theorem embed_X₁ :
    embed (MvPolynomial.X 1 : Plane k) = single (0,1) 1 := by
  rw [← pow_one (MvPolynomial.X 1), MvPolynomial.X_pow_eq_monomial, embed_monomial]
  simp [includeExp]

/-- For nonpositive row index the Laurent translation restricts to the
polynomial triangular change y ↦ y + a x^r. -/
theorem embed_shift_y (a : k) (r : ℕ) (H : Fin 2 → Plane k)
    (e₀ : H 0 = MvPolynomial.X 0)
    (e₁ : H 1 = MvPolynomial.X 1 + MvPolynomial.C a * MvPolynomial.X 0 ^ r) (P : Plane k) :
    embed (MvPolynomial.bind₁ H P) = shiftMap (-(r:ℤ)) a (embed P) := by
  have var (i : Fin 2) : embed (H i) = shiftMap (-(r:ℤ)) a (embed (MvPolynomial.X i)) := by
    fin_cases i
    · change embed (H 0) = shiftMap (-(r:ℤ)) a (embed (MvPolynomial.X 0))
      rw [e₀, embed_X₀, shiftMap_first]
    · change embed (H 1) = shiftMap (-(r:ℤ)) a (embed (MvPolynomial.X 1))
      rw [e₁, map_add, embed_X₁, shiftMap_second, MvPolynomial.C_mul_X_pow_eq_monomial,
        embed_monomial, neg_neg]
      simp [includeExp, Finsupp.single_apply]
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.bind₁_C_right, MvPolynomial.C_apply, embed_monomial]
    have h : includeExp 0 = (0,0) := by simp [includeExp]
    rw [h, shiftMap_constant]
  | add P Q hp hq => rw [map_add, map_add, map_add, shiftMap_add, hp, hq]
  | mul_X P i hp => rw [map_mul, map_mul, map_mul, MvPolynomial.bind₁_X_right, hp, var, shiftMap_mul]

theorem linearShift_row (P : Plane k) (a : k) (d : ℤ) :
    topRow 1 1 d (embed (MvPolynomial.bind₁ (linearShift a) P)) =
      (topRow 1 1 d (embed P)).comp (X+C a) := by
  have h (F : L k) : Line (-1) F (-d) (topRow 1 1 d F) := by
    intro j
    exact (topRow_coeff (i := -1*(j:ℤ)- -d) (j := j) (by decide : (1:ℤ) ≠ 0)
      (σ := 1) (d := d) (by unfold wt; omega) F).symm
  rw [embed_shift_y a 1 (linearShift a) rfl (by simp [linearShift]), Nat.cast_one]
  exact (h _).unique ((shiftMap_spec (N := -1) a (embed P)).row (h _))

end DegreeWindow

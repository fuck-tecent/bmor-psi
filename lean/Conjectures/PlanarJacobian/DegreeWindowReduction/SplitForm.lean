import Conjectures.PlanarJacobian.DegreeWindowReduction.PositiveEdge

namespace DegreeWindow
open Polynomial
variable {k : Type*} [Field k] {f : k[X]} {x y : k} {m : ℕ}

theorem root_lt_of_two (hf : f ≠ 0)
    (hx : f.IsRoot x) (hy : f.IsRoot y) (ne : x ≠ y) (z : k) :
    f.rootMultiplicity z < f.natDegree := by
  classical
  rw [← count_roots]
  apply lt_of_lt_of_le _ (card_roots' f)
  refine lt_of_le_of_ne (Multiset.count_le_card _ _) ?_
  intro h
  have all := Multiset.count_eq_card.mp h
  exact ne ((all x ((mem_roots hf).mpr hx)).symm.trans (all y ((mem_roots hf).mpr hy)))

theorem split_roots (hx : m ≤ f.rootMultiplicity x) (hy : m ≤ f.rootMultiplicity y)
    (ne : x ≠ y) (deg : f.natDegree = 2*m) :
    f.roots = Multiset.replicate m x + Multiset.replicate m y := by
  classical
  symm
  apply Multiset.eq_of_le_of_card_le
  · apply Multiset.le_iff_count.mpr
    intro z
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate, count_roots]
    by_cases h : z = x
    · subst z
      simpa [ne,ne.symm] using hx
    by_cases h' : z = y
    · subst z
      simpa [ne,ne.symm] using hy
    simp [Ne.symm h,Ne.symm h']
  · rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate, ← two_mul, ← deg]
    exact card_roots' f

variable [IsAlgClosed k]

theorem split_factors (h : f.roots = Multiset.replicate m x + Multiset.replicate m y) :
    f = C f.leadingCoeff * (X-C x)^m * (X-C y)^m := by
  have eq := (IsAlgClosed.splits f).eq_prod_roots
  rw [h, Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate,
    Multiset.prod_add, Multiset.prod_replicate, Multiset.prod_replicate, ← mul_assoc] at eq
  exact eq

variable [CharZero k]

private theorem split_coeff_six (a : k) :
    ((X^2-C a)^4).coeff 6 = -4*a := by
  have eq : (X^2-C a)^4 = X^8 - C (4*a) * X^6 + C (6*a^2) * X^4 -
      C (4*a^3) * X^2 + C (a^4) := by
    simp only [map_mul,map_pow,map_ofNat]
    ring
  rw [eq]
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_C]
  norm_num
  <;> ring

/-- A degree-eight row with two roots of multiplicity four and missing
penultimate term is a fourth power of a binomial in X². -/
theorem split_six (hf : f ≠ 0) (deg : f.natDegree = 8)
    (gap : f.coeff 7 = 0) (hx : 4 ≤ f.rootMultiplicity x) (hy : 4 ≤ f.rootMultiplicity y)
    (ne : x ≠ y) : f.coeff 6 ≠ 0 := by
  classical
  have roots := split_roots hx hy ne deg
  have hn : f.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by omega), deg]
    exact gap
  have s := (IsAlgClosed.splits f).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [hn, roots, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
    nsmul_eq_mul,nsmul_eq_mul] at s
  have hz := (mul_eq_zero.mp s.symm).resolve_left (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf))
  norm_num at hz
  have e : y = -x := by linear_combination hz/4
  have nz : x ≠ 0 := by intro h; simp [h] at e; exact ne (h.trans e.symm)
  have eq : f = C f.leadingCoeff * (X^2-C (x^2))^4 := by
    refine (split_factors roots).trans ?_
    rw [e,map_neg,map_pow,mul_assoc,← mul_pow,sub_neg_eq_add,mul_comm (X-C x),← sq_sub_sq]
  conv_lhs => rw [eq,coeff_C_mul,split_coeff_six]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ nz))

end DegreeWindow

import Conjectures.PlanarJacobian.DegreeWindowReduction.Edge9Column
import Conjectures.PlanarJacobian.DegreeWindowReduction.Cube
import Conjectures.PlanarJacobian.DegreeWindowReduction.EdgeSteps

namespace DegreeWindow
open LaurentAudit Polynomial
variable {k : Type*} [Field k] {P : Plane k} {p f : k[X]} {g q : ℕ}

private theorem rotate_grid (hq : 0 < q)
    (r : RowAt ((g:ℤ)*q) (-(q:ℤ)) (embed P) (2*(g*q)) p)
    {j : ℕ} (mem : j ∈ p.support) : g ∣ j := by
  rw [← r.row] at mem
  obtain ⟨i,hi⟩ := topRow_grid _ _ _ _ j mem
  have h : (j:ℤ) = (g:ℤ)*(i-2) := by
    apply mul_left_cancel₀ (show (q:ℤ) ≠ 0 from Nat.cast_ne_zero.mpr hq.ne')
    push_cast at hi
    linear_combination -hi
  have div : (g:ℤ) ∣ (j:ℤ) := ⟨i-2,h⟩
  exact_mod_cast div

/-- Before rotation the exponents are spaced by g. After rotation the
    same coefficients occur consecutively starting at exponent two. -/
theorem rotate_expansion (hg : 0 < g) (hq : 0 < q)
    (r : RowAt ((g:ℤ)*q) (-(q:ℤ)) (embed P) (2*(g*q)) p) :
    ∃ b : k[X], p = b.comp (X^g) ∧
      topRow (-1) g (2*(g:ℤ)) (rotated P) = X^2 * b := by
  let t := topRow (-1) g (2*(g:ℤ)) (rotated P)
  have line : Line g (rotated P) (2*(g:ℤ)) t := line_iff_topRow.mpr rfl
  have div : X^2 ∣ t := by
    rw [X_pow_dvd_iff]
    intro j hj
    rw [← line]
    apply Finsupp.notMem_support_iff.mp
    rw [rotated_support]
    intro h
    obtain ⟨e,_,eq⟩ := Finset.mem_image.mp h
    have neg := mul_lt_mul_of_pos_left (show (j:ℤ) < 2 by omega)
      (show (0:ℤ) < g by omega)
    rw [mul_comm (g:ℤ) 2] at neg
    simp only [Prod.mk.injEq] at eq
    omega
  obtain ⟨b,hb⟩ := div
  refine ⟨b, ?_, hb⟩
  rw [← expand_eq_comp_X_pow]
  ext j
  by_cases hj : g ∣ j
  · obtain ⟨m,rfl⟩ := hj
    rw [coeff_expand_mul' hg]
    have h := line (m+2)
    have exp : (g:ℤ)*((m+2:ℕ):ℤ)-2*g = ((g*m:ℕ):ℤ) := by push_cast; ring
    rw [hb, coeff_X_pow_mul, exp, rotated_coeff_nat] at h
    have weight : wt ((g:ℤ)*q) (-(q:ℤ)) (((m+2:ℕ):ℤ),g*m) = ((2*(g*q):ℕ):ℤ) := by
      dsimp only [wt]
      push_cast
      ring
    have nz : (g:ℤ)*q ≠ 0 := mul_ne_zero (by omega) (by omega)
    rw [← r.row, topRow_coeff nz weight]
    exact h
  · rw [coeff_expand hg, ite_eq_right hj]
    by_contra ne
    exact hj (rotate_grid hq r (mem_support_iff.mpr ne))

theorem rotate_bound (hq : 0 < q)
    (r : RowAt ((g:ℤ)*q) (-(q:ℤ)) (embed P) (2*(g*q)) p) :
    ∀ e ∈ P.support, g * e 0 ≤ e 1 + 2*g := by
  intro e he
  have mem : includeExp e ∈ (embed P).coeff.support := by
    rw [support_embed_eq]
    exact Finset.mem_image_of_mem _ he
  have le := r.cap _ mem
  change (g:ℤ)*q*e 0 + -(q:ℤ)*e 1 ≤ ((2*(g*q):ℕ):ℤ) at le
  have h : (g:ℤ)*e 0 ≤ (e 1:ℤ)+2*g := by
    apply le_of_mul_le_mul_left _ (show 0 < (q:ℤ) by omega)
    push_cast at le
    linear_combination le
  exact_mod_cast h

variable [CharZero k]

theorem rotate_multiplicity (hg : 0 < g) (hq : 0 < q)
    (r : RowAt ((g:ℤ)*q) (-(q:ℤ)) (embed P) (2*(g*q)) p)
    {x : k} (hx : x ≠ 0) :
    (topRow (-1) g (2*(g:ℤ)) (rotated P)).rootMultiplicity (x^g) =
      p.rootMultiplicity x := by
  obtain ⟨b,hb,ht⟩ := rotate_expansion hg hq r
  have nb : b ≠ 0 := by intro z; apply r.nz; simp [hb,z]
  have off : ¬ ((X : k[X])^2).IsRoot (x^g) := by simp [IsRoot,hx]
  rw [ht, hb, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 X_ne_zero) nb),
      rootMultiplicity_eq_zero off, zero_add, pullback_order nb hx hg]

theorem rotate_square (hg : 0 < g) (hq : 0 < q) {a x : k}
    (r : RowAt ((g:ℤ)*q) (-(q:ℤ)) (embed P) (2*(g*q)) (C a * f^2))
    (hx : x ≠ 0) :
    (∀ e ∈ P.support, g * e 0 ≤ e 1 + 2*g) ∧
    (topRow (-1) g (2*(g:ℤ)) (rotated P)).rootMultiplicity (x^g) =
      2*f.rootMultiplicity x := by
  obtain ⟨ha,nf⟩ := mul_ne_zero_iff.mp r.nz
  rw [pow_two] at nf
  refine ⟨rotate_bound hq r, ?_⟩
  rw [rotate_multiplicity hg hq r hx, rootMultiplicity_C_mul (C_ne_zero.mp ha),
      pow_two, rootMultiplicity_mul nf, two_mul]

end DegreeWindow

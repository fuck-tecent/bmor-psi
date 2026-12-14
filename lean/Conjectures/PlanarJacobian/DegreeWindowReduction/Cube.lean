import Conjectures.PlanarJacobian.DegreeWindowReduction.RightSide

namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra

variable {k : Type*} [Field k]

theorem line_iff_topRow {P : L k} {N d : ℤ} {f : k[X]} :
    Line N P d f ↔ topRow (-1) N d P = f := by
  have eq (j : ℕ) : (topRow (-1) N d P).coeff j = P.coeff (N*(j:ℤ)-d,j) :=
    topRow_coeff (by decide) (by dsimp only [wt]; ring) P
  constructor
  · intro hp
    ext j
    exact (eq j).trans (hp j)
  · intro hp j
    rw [← eq, hp]

theorem row_iff_topRow {P : L k} {d : ℤ} {f : k[X]} :
    Row P d f ↔ topRow (-1) 4 d P = f :=
  line_iff_topRow

variable [CharZero k]

theorem cube_solution {a : k} {r g : k[X]} {d : ℕ} (hd : 0 < d)
    (ha : a ≠ 0) (hr : r ≠ 0) (hg : g ≠ 0)
    (par : parallelRow (2*d) (C a * r^2) (3*d) g) :
    ∃ b : k, b ≠ 0 ∧ g = C b * r^3 := by
  have h : parallelRow d r (3*d) g := by
    unfold parallelRow at par ⊢
    simp only [derivative_mul, derivative_C, derivative_sq, Nat.cast_mul, Nat.cast_ofNat,
      map_mul, C_ofNat] at par ⊢
    apply mul_left_cancel₀ (mul_ne_zero
      (mul_ne_zero (by norm_num : (2:k[X]) ≠ 0) (C_ne_zero.mpr ha)) hr)
    linear_combination par
  have sol := proportional_solution hd hr hg (dvd_mul_left d 3) h
  rwa [Nat.mul_div_cancel _ hd] at sol

/-- The square on the upper edge forces the cube. Only the top vertex
    and the vertical degree bound are needed from the other polynomial. -/
theorem UpperFour.cube {P Q : L k} {α c : k} (p : UpperFour P 2 α)
    (ht : Q.coeff (84,24) ≠ 0) (hy : ∀ e ∈ Q.coeff.support, e.2 ≤ 24)
    (hj : jac P Q = single (0,0) c) : UpperFour Q 3 α := by
  obtain ⟨a, ha, face⟩ := p.face
  let r : k[X] := X * (X - C α)^7
  have hr : r ≠ 0 := mul_ne_zero X_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
  have hp : RowAt (-1) 4 P 8 (C a * r^2) := by
    refine ⟨?_, ?_, mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ hr)⟩
    · intro e he
      have := p.upper _ he
      unfold wt
      omega
    · unfold r
      rw [mul_pow, ← pow_mul, ← mul_assoc]
      exact row_iff_topRow.mp face
  obtain ⟨n,g,hn,hg⟩ := rowAt_of_vertex (ρ := -1) (σ := 4) (d := 12) (i := 84) (j := 24)
    (by decide) (by decide) ht
  have par := parallel_above (by omega) hp hg hj
  have deg : (C a * r^2).natDegree = 16 := by
    rw [natDegree_C_mul ha, natDegree_pow]
    unfold r
    rw [natDegree_mul X_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)), natDegree_X,
      natDegree_pow, natDegree_X_sub_C]
  have top : g.natDegree ≤ 24 := by
    have row := row_iff_topRow.mpr hg.row
    apply hy (4*(g.natDegree:ℤ)-n, g.natDegree)
    apply Finsupp.mem_support_iff.mpr
    rw [row]
    exact leadingCoeff_ne_zero.mpr hg.nz
  have balance := homogeneous_degree hp.nz hg.nz par
  rw [deg] at balance
  have h : n = 12 := by omega
  subst n
  obtain ⟨b,hb,eq⟩ := cube_solution (d := 4) (by decide) ha hr hg.nz par
  refine ⟨?_, b, hb, ?_⟩
  · intro e he
    have := hg.cap e he
    unfold wt at this
    omega
  · apply row_iff_topRow.mpr
    have e := hg.row.trans eq
    unfold r at e
    rw [mul_pow, ← pow_mul, ← mul_assoc] at e
    exact e

end DegreeWindow

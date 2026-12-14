import Conjectures.PlanarJacobian.DegreeWindowReduction.Edge9Column
import Conjectures.PlanarJacobian.DegreeWindowReduction.Initial8

noncomputable section
namespace DegreeWindow
open LaurentAudit Polynomial
variable {k : Type*} [Field k] {P Q : Plane k} {α : k}

def edgeFactor9 (α : k) : k[X] := X * (X-C α)^8

theorem edgeFactor9_ne (α : k) : edgeFactor9 α ≠ 0 :=
  mul_ne_zero X_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))

theorem edgeFactor9_deg (α : k) : (edgeFactor9 α).natDegree = 9 := by
  rw [edgeFactor9, natDegree_mul X_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_X, natDegree_pow, natDegree_X_sub_C]

/-- The edge of P is already determined by its upper inequality and one
    root. The endpoint (48,18) follows from the degree and the order at 0. -/
theorem Standard.square9 (s : Standard P Q 9 27)
    (up : ∀ e ∈ P.support, 3 * e 0 ≤ e 1 + 6) (ha : α ≠ 0)
    (big : 16 ≤ (topRow (-1) 3 6 (rotated P)).rootMultiplicity α) :
    (rotated P).coeff (48,18) ≠ 0 ∧
    ∃ a : k, a ≠ 0 ∧ RowAt (-1) 3 (rotated P) 6 (C a * edgeFactor9 α ^ 2) := by
  let f := topRow (-1) 3 6 (rotated P)
  have line : Line 3 (rotated P) 6 f := line_iff_topRow.mpr rfl
  have div : X^2 ∣ f := by
    rw [X_pow_dvd_iff]
    intro j hj
    rw [← line]
    apply Finsupp.notMem_support_iff.mp
    rw [rotated_support]
    intro h
    obtain ⟨e,_,eq⟩ := Finset.mem_image.mp h
    simp only [Prod.mk.injEq] at eq
    omega
  have nz : f ≠ 0 := by
    change 16 ≤ f.rootMultiplicity α at big
    intro z
    simp [z] at big
  have deg : f.natDegree ≤ 18 := by
    have mem := leadingCoeff_ne_zero.mpr nz
    change f.coeff f.natDegree ≠ 0 at mem
    rw [← line] at mem
    exact rotated_height9 (P := P) (n := 18) (fun e he => (s.left e he).1)
      _ (Finsupp.mem_support_iff.mpr mem)
  obtain ⟨a,na,shape⟩ := shape_of_large_root (n := 16) deg nz div ha big
  have eq : f = C a * edgeFactor9 α ^ 2 := by
    rw [edgeFactor9, mul_pow, ← pow_mul, ← mul_assoc]
    exact shape
  have df : f.natDegree = 18 := by
    rw [eq, natDegree_C_mul na, natDegree_pow, edgeFactor9_deg]
  refine ⟨?_,a,na,?_,eq,eq ▸ nz⟩
  · have lead := leadingCoeff_ne_zero.mpr nz
    change f.coeff f.natDegree ≠ 0 at lead
    rw [df, ← line] at lead
    exact lead
  · intro e he
    rw [rotated_support] at he
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
    have := up u hu
    dsimp only [wt]
    omega

/-- The partner cube follows from the square and the occupied vertical column. -/
theorem Standard.cube9 [CharZero k] (s : Standard P Q 9 27)
    (up : ∀ e ∈ P.support, 3 * e 0 ≤ e 1 + 6) (hit : (rotated P).coeff (48,18) ≠ 0)
    {a : k} (na : a ≠ 0) (hp : RowAt (-1) 3 (rotated P) 6 (C a * edgeFactor9 α ^ 2)) :
    ∃ b : k, b ≠ 0 ∧ RowAt (-1) 3 (rotated Q) 9 (C b * edgeFactor9 α ^ 3) := by
  obtain ⟨n,g,hn,hg⟩ := rowAt_of_vertex (ρ := -1) (σ := 3) (d := 9) (i := 72) (j := 27)
    (by decide) (by decide) (s.partner_corner9 up hit)
  obtain ⟨_,_,jac⟩ := rotated_bracket (P := P) (Q := Q) s.jacobian
  have par := parallel_above (by omega) hp hg jac
  have balance := homogeneous_degree hp.nz hg.nz par
  rw [natDegree_C_mul na, natDegree_pow, edgeFactor9_deg] at balance
  have top : g.natDegree ≤ 27 := by
    have row := line_iff_topRow.mpr hg.row
    have nz := leadingCoeff_ne_zero.mpr hg.nz
    change g.coeff g.natDegree ≠ 0 at nz
    rw [← row] at nz
    exact rotated_height9 (P := Q) (n := 27) (fun e he => (s.right e he).1)
      _ (Finsupp.mem_support_iff.mpr nz)
  have eq : n = 9 := by omega
  subst n
  obtain ⟨b,nb,eq⟩ := cube_solution (d := 3) (by decide) na (edgeFactor9_ne α) hg.nz par
  exact ⟨b,nb,eq ▸ hg⟩

end DegreeWindow

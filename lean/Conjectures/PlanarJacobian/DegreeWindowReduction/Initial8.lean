import Conjectures.PlanarJacobian.DegreeWindowReduction.Swap
import Conjectures.PlanarJacobian.DegreeWindowReduction.Cube
import Conjectures.PlanarJacobian.DegreeWindowReduction.ShiftPaths

noncomputable section
namespace DegreeWindow
open LaurentAudit Polynomial
variable {k : Type*} [Field k]

theorem shape_of_large_root {p : k[X]} {α : k} {n : ℕ}
    (deg : p.natDegree ≤ n+2) (np : p ≠ 0) (div : X^2 ∣ p) (ha : α ≠ 0)
    (mult : n ≤ p.rootMultiplicity α) :
    ∃ a : k, a ≠ 0 ∧ p = C a * X^2 * (X - C α)^n := by
  obtain ⟨q,eq⟩ := div
  have nq : q ≠ 0 := by rintro rfl; simp [eq] at np
  have mx : (X : k[X]).rootMultiplicity α = 0 := by
    exact rootMultiplicity_eq_zero (by simp [IsRoot,ha])
  have le : n ≤ q.rootMultiplicity α := by
    have hn : (X:k[X])^2 * q ≠ 0 := eq ▸ np
    have hx : (X^2 : k[X]).rootMultiplicity α = 0 := by
      rw [pow_two, rootMultiplicity_mul (mul_ne_zero X_ne_zero X_ne_zero), mx, add_zero]
    rw [eq, rootMultiplicity_mul hn, hx] at mult
    simpa using mult
  obtain ⟨r,hr⟩ := (le_rootMultiplicity_iff nq).mp le
  have nr : r ≠ 0 := by rintro rfl; simp [hr] at nq
  have dr : r.natDegree = 0 := by
    rw [eq,natDegree_mul (pow_ne_zero _ X_ne_zero) nq,hr,
      natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) nr,
      natDegree_pow,natDegree_pow,natDegree_X,natDegree_X_sub_C] at deg
    omega
  refine ⟨r.coeff 0, ?_, ?_⟩
  · intro hz
    exact nr ((eq_C_of_natDegree_eq_zero dr).trans (by rw [hz,map_zero]))
  rw [eq,hr,← eq_C_of_natDegree_eq_zero dr]
  ring

/-- The data required from the actual first edge and from the opposite
side, expressed on the rotated first component alone. -/
structure Edge8 (P : Plane k) : Prop where
  upper : ∀ u ∈ P.support, 4*u 0 ≤ u 1 + 8
  large : ∃ α : k, α ≠ 0 ∧ 14 ≤ (topRow (-1) 4 8 (rotated P)).rootMultiplicity α
  lower : Paths (rotated P)

theorem Standard.upper8_of_face {P Q : Plane k} (s : Standard P Q 8 28)
    (upper : ∀ u ∈ P.support, 4*u 0 ≤ u 1 + 8)
    (large : ∃ α : k, α ≠ 0 ∧ 14 ≤ (topRow (-1) 4 8 (rotated P)).rootMultiplicity α) :
    ∃ α : k, α ≠ 0 ∧ UpperFour (rotated P) 2 α := by
  let p := topRow (-1) 4 8 (rotated P)
  have row : Row (rotated P) 8 p := row_iff_topRow.mpr rfl
  have div : X^2 ∣ p := by
    rw [X_pow_dvd_iff]
    intro j hj
    rw [← row]
    apply Finsupp.notMem_support_iff.mp
    rw [rotated_support]
    intro he
    obtain ⟨u,_,he⟩ := Finset.mem_image.mp he
    simp only [Prod.mk.injEq] at he
    omega
  have top : p.coeff 16 ≠ 0 := by
    obtain ⟨u,hu,hx,hy⟩ := s.leftTop
    rw [← row,← Finsupp.mem_support_iff, rotated_support]
    exact Finset.mem_image.mpr ⟨u,hu,by norm_num [hx,hy]⟩
  have np : p ≠ 0 := by rintro he; rw [he, Polynomial.coeff_zero] at top; contradiction
  have deg : p.natDegree = 16 := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero top)
    have he := leadingCoeff_ne_zero.mpr np
    change p.coeff p.natDegree ≠ 0 at he
    rw [← row, ← Finsupp.mem_support_iff, rotated_support] at he
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp he
    have := (s.left u hu).1
    simp only [Prod.mk.injEq] at he
    omega
  obtain ⟨α,ha,hm⟩ := large
  obtain ⟨a,hn,eq⟩ := shape_of_large_root (n := 14) deg.le np div ha hm
  refine ⟨α,ha,?_,a,hn,?_⟩
  · intro z hz
    rw [rotated_support] at hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    have := upper u hu
    dsimp only
    omega
  · rw [← eq]
    exact row

theorem Standard.upper8 {P Q : Plane k} (s : Standard P Q 8 28) (e : Edge8 P) :
    ∃ α : k, α ≠ 0 ∧ UpperFour (rotated P) 2 α :=
  s.upper8_of_face e.upper e.large

theorem from_edge8 [CharZero k] [IsAlgClosed k] {P Q : Plane k}
    (s : Standard P Q 8 28) (e : Edge8 P) : Output k := by
  obtain ⟨c,hc,hj⟩ := rotated_bracket (P := P) (Q := Q) s.jacobian
  obtain ⟨α,ha,p⟩ := s.upper8 e
  obtain ⟨t,y⟩ := s.rotated_second
  exact finish_paths p (p.cube t y hj) ha hc hj e.lower

end DegreeWindow

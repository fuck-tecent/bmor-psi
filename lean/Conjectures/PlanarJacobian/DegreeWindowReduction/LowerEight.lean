import Conjectures.PlanarJacobian.DegreeWindowReduction.LowerAngle
import Conjectures.PlanarJacobian.DegreeWindowReduction.Opposite
import Conjectures.PlanarJacobian.DegreeWindowReduction.SplitFinish
import Conjectures.PlanarJacobian.DegreeWindowReduction.ShiftPaths
import Conjectures.PlanarJacobian.DegreeWindowReduction.ChainSiteSingle
import Conjectures.PlanarJacobian.DegreeWindowReduction.Cube

namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
variable {P Q : L k} {c α : k} {f : k[X]} {r s n : ℤ} {p : ℕ}

theorem UpperFour.opposite_order (h : UpperFour P 2 α) (ha : α ≠ 0)
    (hc : c ≠ 0) (hj : jac P Q = single (0,0) c)
    (hr : 0 < r) (hs : r+s ≤ 0) (pd : 0 < p) (line : 56*r+16*s=p)
    (row : RowAt r s P p f) (deg : f.natDegree=16) (u : k) :
    8 ∣ f.rootMultiplicity u := by
  obtain ⟨a,hc',face⟩ := h.face
  let g := C a * (X:k[X])^2 * (X-C α)^14
  have xnz : C a * (X:k[X])^2 ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc') (pow_ne_zero _ X_ne_zero)
  have ynz := pow_ne_zero 14 (X_sub_C_ne_zero α)
  have dg : g.natDegree = 16 := by
    unfold g
    rw [natDegree_mul xnz ynz,natDegree_C_mul hc',natDegree_X_pow,natDegree_pow,
      natDegree_X_sub_C]
  have main : RowAt (-1) 4 P 8 g := by
    refine ⟨?_,row_iff_topRow.mp face,mul_ne_zero xnz ynz⟩
    intro e he
    have b := h.upper e he
    unfold wt
    omega
  have adj : Opposite (-1) 4 r s P 8 p 3 g f := by
    refine ⟨main,row,by decide,hr.ne',by decide,pd,by decide,hs,by decide,
      deg.trans dg.symm,56,by rw [dg]; decide,?_⟩
    rw [deg]
    push_cast
    rw [mul_comm r,mul_comm s]
    exact line
  have root₀ : g.IsRoot 0 := by simp [IsRoot,g]
  have root₁ : g.IsRoot α := by simp [IsRoot,g]
  have z := adj.root_divisor c hc hj root₁ root₀ ha u
  omega

/-- Starting from a centered supporting line, the next positive-weight
row is either split at slope three or removable by one integral shear. -/
theorem UpperFour.lower_step (h : UpperFour P 2 α) (ha : α ≠ 0)
    (hc : c ≠ 0) (hj : jac P Q = single (0,0) c)
    (corner : AtCorner P 56 16 n) (lo : 1 ≤ n) (hi : n ≤ 3) :
    capped 2 (-7) 0 P ∨
    (n < 3 ∧ ∃ β, SplitRows P 2 β) ∨
    ∃ (m : ℤ) (β : k), n < m ∧ m ≤ 3 ∧ AtCorner (shiftMap m β P) 56 16 m := by
  rcases corner.touch (by decide : (0:ℤ)<2) (by omega : n*2+ -7 ≤ 0) with
    cap | ⟨r,s,hr,before,after,bound,deg,low⟩
  · exact Or.inl cap
  have pos : 0 < r*56+s*((16:ℕ):ℤ) := by omega
  obtain ⟨d,eq⟩ := Int.eq_ofNat_of_zero_le pos.le
  rw [eq] at bound deg low pos
  have pd : 0 < d := by omega
  have line : 56*r+16*s=d := by omega
  let f := topRow r s d P
  have row : RowAt r s P d f := ⟨bound,rfl,ne_zero_of_natDegree_gt (n := 0) (by
    change 0 < (topRow r s d P).natDegree; omega)⟩
  have hs : r+s < 0 := by
    have := mul_le_mul_of_nonneg_right lo hr.le
    omega
  right
  by_cases two : ∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y
  · obtain ⟨x,y,hx,hy,ne⟩ := two
    have mult := h.opposite_order ha hc hj hr hs.le pd line row deg
    have ang := split_angle hc hj hr hs pd line row deg mult hx hy ne
    have l : n < 3 := lt_of_mul_lt_mul_right (by omega : n*r < 3*r) hr.le
    have tr : RowAt 1 (-3) P 8 f :=
      Chain.reweight hr (by decide) (by omega) (by omega) row
    exact Or.inl ⟨l,split_rows tr hc hj deg hx hy ne mult⟩
  obtain ⟨m,sm⟩ := single_angle (x := 56) row eq deg low two
  obtain ⟨β,ord⟩ := Chain.single_order row.nz deg two
  rw [neg_mul] at sm
  have lt : n < m := lt_of_mul_lt_mul_right (by omega : n*r < m*r) hr.le
  have le : m ≤ 3 := by
    by_contra! z
    have := mul_le_mul_of_nonneg_right (show 4 ≤ m by omega) hr.le
    omega
  have he : 56-m*((16:ℕ):ℤ) = ((56-m*16).toNat:ℤ) := by omega
  have tr : RowAt 1 (-m) P (56-m*16).toNat f := by
    apply Chain.reweight hr (by decide) _ _ row
    · rw [mul_neg,mul_comm r,one_mul,sm]
    · rw [← he,one_mul]
      push_cast
      linear_combination line - 16*sm
  exact Or.inr ⟨m,β,lt,le,AtCorner.shift tr he ord⟩

end DegreeWindow

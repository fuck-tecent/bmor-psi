import Conjectures.PlanarJacobian.DegreeWindowReduction.LineCut
import Conjectures.PlanarJacobian.DegreeWindowReduction.CenterRow
import Conjectures.PlanarJacobian.DegreeWindowReduction.TotalFaceShift

namespace DegreeWindow
open LaurentAudit Polynomial
variable {k : Type*} [Field k] {F : L k} {x n : ℤ} {b : ℕ}

/-- Lowest endpoint of a known supporting line. -/
structure AtCorner (F : L k) (x : ℤ) (b : ℕ) (n : ℤ) : Prop where
  nz : F.coeff (x,b) ≠ 0
  cap : capped 1 (-n) (x-n*b) F
  low : ∀ e ∈ F.coeff.support, wt 1 (-n) e = x-n*b → b ≤ e.2

private theorem one_ramify (F : L k) : ramify 1 F = F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => exact ramify_zero _
  | add A B ha hb => rw [ramify_add,ha,hb]
  | single e c => rw [ramify_single]; simp [ramifyIndex]

theorem AtCorner.shift {f : k[X]} {d : ℕ} {β : k}
    (h : RowAt 1 (-n) F d f) (hw : x-n*b=d) (ord : f.rootMultiplicity β = b) :
    AtCorner (shiftMap n β F) x b n := by
  have row := h.center (gap := 1) (u := d) (τ := -n) (by decide)
    (by decide) (by simp) (by simp) β
  rw [centerRow, one_ramify, neg_neg] at row
  have zero : (f.comp (X+C β)).rootMultiplicity 0 = b := by
    simpa [ord] using rootMultiplicity_comp_C_mul_X_add_C f 1 β 0 isUnit_one
  obtain ⟨nz,lo⟩ := row.low_endpoint (i := x) (by decide) zero (by
    rw [one_mul,neg_mul,← sub_eq_add_neg]; exact hw)
  exact ⟨nz,by rw [hw]; exact row.cap,by rw [hw]; exact lo⟩

theorem AtCorner.touch {R T : ℤ} (h : AtCorner F x b n)
    (hr : 0 < R) (lt : n*R+T ≤ 0) :
    capped R T (R*x+T*b) F ∨ ∃ r s : ℤ, 0 < r ∧ n*r+s < 0 ∧ T*r < R*s ∧
      capped r s (r*x+s*b) F ∧ (topRow r s (r*x+s*b) F).natDegree = b ∧
      ∃ j ∈ (topRow r s (r*x+s*b) F).support, j < b := by
  have prior : capped 1 (-n) (1*x+ -n*b) F := by
    rw [one_mul,neg_mul,← sub_eq_add_neg]
    exact h.cap
  have le : 1*T ≤ -n*R := by rw [one_mul,neg_mul]; omega
  rcases Chain.supporting_cut (by decide : (0:ℤ)<1) hr le
      (Chain.cap_offsets.mp prior) with done | ⟨r,s,pos,weak,bound,cap,hit⟩
  · exact Or.inl (Chain.cap_offsets.mpr done)
  have strict : 1*s < -n*r := by
    refine lt_of_le_of_ne weak ?_
    intro eq
    obtain ⟨⟨i,j⟩,hm,point⟩ := Finset.mem_image.mp hit
    change (i-x,(b:ℤ)-j) = (s,r) at point
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj point
    have hw : wt 1 (-n) (i,j) = x-n*b := by
      unfold wt
      dsimp only
      linear_combination eq
    have lo : b ≤ j := h.low _ hm hw
    omega
  have below : n*r+s < 0 := by rw [one_mul,neg_mul] at strict; omega
  exact Or.inr ⟨r,s,pos,below,bound,Chain.cap_offsets.mpr cap,
    Chain.cut_degree (by decide) pos prior (Or.inl strict) h.nz,Chain.offsets_mem pos hit⟩

end DegreeWindow

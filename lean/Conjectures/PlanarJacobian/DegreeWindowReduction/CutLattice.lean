import Conjectures.PlanarJacobian.DegreeWindowReduction.CutShape
import Conjectures.PlanarJacobian.DegreeWindowReduction.AdjacentWeights

namespace DegreeWindow.Chain
open Polynomial LaurentAudit
variable {k : Type*} [Field k] {F P Q : L k} {s : State} {r t ρ σ : ℤ}
variable {a : k} {d e : ℕ} {f : k[X]}

theorem reweight (hr : 0 < ρ) (hn : 0 < r)
    (hs : ρ*t = r*σ) (hw : ρ*e = r*d) (h : RowAt ρ σ F d f) :
    RowAt r t F e f := by
  have eq (i : ℤ × ℕ) : ρ * wt r t i = r * wt ρ σ i := by
    unfold wt
    linear_combination (i.2:ℤ)*hs
  refine ⟨?_,?_,h.nz⟩
  · intro i hi
    apply le_of_mul_le_mul_left _ hr
    rw [eq,hw]
    exact mul_le_mul_of_nonneg_left (h.cap _ hi) hn.le
  · rw [← h.row]
    unfold topRow Finsupp.sum
    refine Finset.sum_congr rfl ?_
    intro i _
    have same : wt r t i = e ↔ wt ρ σ i = d := by
      rw [← mul_right_inj' hr.ne', eq, hw, mul_right_inj' hn.ne']
    simp only [same]

theorem Face.reweight (h : Face s P Q ρ σ d a f)
    (hn : 0 < r) (hs : ρ*t = r*σ) (hw : ρ*e = r*d) :
    Face s P Q r t e a f := by
  have hr := h.positive
  have positive : 0 < e := by
    have := mul_pos hn (show 0 < (d:ℤ) by exact_mod_cast h.pos)
    by_contra! he
    rw [show e = 0 by omega,Nat.cast_zero,mul_zero] at hw
    omega
  have trans (i j : ℤ) (eq : ρ*i+σ*j = d) : r*i+t*j=e := by
    apply mul_left_cancel₀ hr.ne'
    linear_combination r*eq + j*hs - hw
  have tot : 0 < r+t := by
    apply pos_of_mul_pos_right _ hr.le
    rw [mul_add,hs,mul_comm ρ r,← mul_add]
    exact mul_pos hn h.total
  refine ⟨hn,trans _ _ h.weight,positive,tot,h.scale,h.root,h.degree,h.low,?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi⟩ := h.grid j hj
    exact ⟨i,trans _ _ hi⟩
  · exact Chain.reweight hr hn hs (by push_cast; linear_combination 2*hw) h.left
  · exact Chain.reweight hr hn hs (by push_cast; linear_combination 3*hw) h.right

structure Lattice (s : State) (P Q : L k) (dx dy : ℕ) (a : k) (f : k[X]) : Prop where
  height : 0 < dy
  bound : dy ≤ s.b
  bottom : f.rootMultiplicity 0 = s.b-dy
  face : Face s P Q dy (((s.ell:ℤ)-1)*dy-dx) (s.a*dy-s.b*dx) a f

theorem Face.lattice [CharZero k] (h : Face s P Q ρ σ d a f)
    (angle : ρ+σ ≤ ρ*(s.ell:ℤ)) :
    ∃ dx dy, Lattice s P Q dx dy a f ∧
      ρ*((s.ell:ℤ)*dy-dx) = (ρ+σ)*dy := by
  let dy := s.b-f.rootMultiplicity 0
  have lo := h.low
  have pos : 0 < dy := by unfold dy; omega
  have bot : f.rootMultiplicity 0 = s.b-dy := by unfold dy; omega
  obtain ⟨i,eq⟩ := h.grid _ (row_ord_mem h.root)
  have he : (f.rootMultiplicity 0:ℤ) = (s.b:ℤ)-dy := by omega
  rw [he] at eq
  let x := s.xcoord-i+((s.ell:ℤ)-1)*dy
  have v : ρ*x = (ρ*s.ell-(ρ+σ))*dy := by
    unfold x
    linear_combination h.weight - eq
  have hr := h.positive
  have np : 0 ≤ x := by
    apply nonneg_of_mul_nonneg_right _ hr
    rw [v]
    exact mul_nonneg (sub_nonneg.mpr angle) (by omega)
  obtain ⟨dx,hx⟩ := Int.eq_ofNat_of_zero_le np
  rw [hx] at v
  have scale : ρ*(((s.ell:ℤ)-1)*dy-dx) = dy*σ := by linear_combination -v
  have w := h.weight
  unfold State.xcoord at w
  have bal : ρ*((s.a:ℤ)*dy-s.b*dx) = (dy:ℤ)*d := by
    linear_combination (dy:ℤ)*w - (s.b:ℤ)*v
  have gt : s.b*dx < s.a*dy := by
    have ypos : 0 < (dy:ℤ) := by omega
    have k := mul_pos ypos (show 0 < (d:ℤ) by exact_mod_cast h.pos)
    rw [← bal] at k
    exact_mod_cast (sub_pos.mp (pos_of_mul_pos_right k hr.le))
  refine ⟨dx,dy,⟨pos,by unfold dy; omega,bot,h.reweight (by omega) scale ?_⟩,?_⟩
  · rw [Nat.cast_sub gt.le,Nat.cast_mul,Nat.cast_mul]
    exact bal
  · linear_combination -v

end DegreeWindow.Chain

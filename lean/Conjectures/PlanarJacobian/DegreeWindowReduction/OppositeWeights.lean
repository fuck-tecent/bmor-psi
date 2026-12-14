import Conjectures.PlanarJacobian.DegreeWindowReduction.Adjacent

namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] [CharZero k]
variable {ρ σ r s : ℤ} {d e n D p v m : ℕ} {f g z b h w : k[X]} {P A : L k}

/-- Two faces meeting at the highest ordinate of both rows. The other
normal can have nonpositive weight on the Jacobian differential. -/
structure Opposite (ρ σ r s : ℤ) (P : L k) (d p D : ℕ) (f b : k[X]) : Prop where
  main : RowAt ρ σ P d f
  prior : RowAt r s P p b
  positive : ρ ≠ 0
  negative : r ≠ 0
  left : 0 < d
  right : 0 < p
  total : ρ+σ = D
  prior_total : r+s ≤ 0
  pos : 0 < D
  joined : b.natDegree = f.natDegree
  point : ∃ i : ℤ, ρ*i+σ*f.natDegree=d ∧ r*i+s*b.natDegree=p

/-- A balanced numerator row contains the rescaled common vertex.
Its other weight gives a lower bound even for an integral Laurent cap. -/
private theorem vertex_transfer {i M : ℤ} {j : ℕ}
    (hr : ρ ≠ 0) (hi : ρ*i+σ*j=d) (hi' : r*i+s*j=p)
    (ha : RowAt ρ σ A n g) (cap : capped r s M A)
    (bal : d*g.natDegree=j*n) : (n:ℤ)*p ≤ M*d := by
  obtain ⟨x,hx⟩ := ha.grid
  have eq : (d:ℤ)*g.natDegree = (j:ℤ)*n := by exact_mod_cast bal
  have xeq : (d:ℤ)*x = i*n := by
    apply mul_left_cancel₀ hr
    linear_combination (d:ℤ)*hx - (n:ℤ)*hi - σ*eq
  have mem : (x,g.natDegree) ∈ A.coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    rw [← topRow_coeff hr (show wt ρ σ (x,g.natDegree) = n from hx), ha.row]
    exact mem_support_iff.mp (natDegree_mem_support_of_ne_zero ha.nz)
  have le : r*x+s*g.natDegree ≤ M := cap _ mem
  calc
    _ = r*(i*n)+s*((j:ℤ)*n) := by rw [← hi']; ring
    _ = (r*x+s*g.natDegree)*d := by rw [← xeq,← eq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right le (Int.natCast_nonneg _)

theorem Opposite.numerator (adj : Opposite ρ σ r s P d p D f b)
    (ha : RowAt ρ σ A n g) (bal : d*g.natDegree=f.natDegree*n) :
    ∃ m : ℕ, ∃ h : k[X], RowAt r s A m h ∧ n*p ≤ m*d := by
  obtain ⟨i,hi,hi'⟩ := adj.point
  rw [adj.joined] at hi'
  have na : A ≠ 0 := by
    intro zero
    exact ha.nz (ha.row.symm.trans (by rw [zero,topRow_zero]))
  obtain ⟨M,cap,nz⟩ := exists_topRow s adj.negative na
  have le := vertex_transfer adj.positive hi hi' ha cap bal
  have nn : 0 ≤ M := by
    apply nonneg_of_mul_nonneg_left _ (by exact_mod_cast adj.left : 0 < (d:ℤ))
    exact (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)).trans le
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le nn
  exact ⟨m,_,⟨cap,rfl,nz⟩,by exact_mod_cast le⟩

omit [CharZero k] in
theorem parallel_other (nonpos : r+s ≤ 0) (hp : RowAt r s P p b)
    (ha : RowAt r s A m h) (hz : RowAt r s (jac P A) v w)
    (strict : v+0 < m+p) : parallelRow p b m h := by
  have high := topRow_jac hp.cap ha.cap
  rw [topRow_eq_zero_of_lt hz.cap (show (v:ℤ) < p+(m:ℤ)-(r+s) by omega),
    mul_zero,hp.row,ha.row,Int.cast_natCast,Int.cast_natCast] at high
  exact high.symm

theorem Opposite.transfer (adj : Opposite ρ σ r s P d p D f b)
    (ha : RowAt ρ σ A n g) (hz : RowAt ρ σ (jac P A) e z)
    (hz' : RowAt r s (jac P A) v w) (scale : v*d=e*p)
    (bal : d*g.natDegree=f.natDegree*n) :
    ∃ m : ℕ, ∃ h : k[X], RowAt r s A m h ∧ parallelRow p b m h ∧ m*d=n*p := by
  obtain ⟨m,h,ha',lo⟩ := adj.numerator ha bal
  have bound : e+D ≤ n+d := by
    have := hz.le (adj.main.cap.jac ha.cap)
    have := adj.total
    omega
  have slope : d*0 < p*D := by rw [Nat.mul_zero]; exact Nat.mul_pos adj.right adj.pos
  have strict := prior_strict adj.left slope bound scale lo
  have par := parallel_other adj.prior_total adj.prior ha' hz' strict
  obtain ⟨i,hi,hi'⟩ := adj.point
  rw [← adj.joined] at hi
  have hiBound := vertex_transfer adj.negative hi' hi ha' ha.cap
    (homogeneous_degree adj.prior.nz ha'.nz par)
  exact ⟨m,h,ha',par,le_antisymm (by exact_mod_cast hiBound) lo⟩

end DegreeWindow

import Conjectures.PlanarJacobian.DegreeWindowReduction.OppositeWeights

namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] [CharZero k]
variable {ρ σ r s : ℤ} {d e n D p : ℕ} {f b : k[X]} {P Q : L k}

private theorem Opposite.bound (adj : Opposite ρ σ r s P d p D f b)
    (h : pairedRows ρ σ r s P d p f b n e) : e+D ≤ n+d := by
  obtain ⟨de,A,g,z,_,_,ha,hz,par,_⟩ := h
  exact pair_bound adj.total adj.main ⟨de,A,g,z,ha,hz,par⟩

private theorem Opposite.lower (adj : Opposite ρ σ r s P d p D f b)
    (pair : pairedRows ρ σ r s P d p f b n e) (strict : e+D < n+d) :
    ∃ u < d*n, pairedRows ρ σ r s P d p f b u ((d-1)*n+e) := by
  obtain ⟨de,A,g,z,v,w,ha,hz,par,hz',par',pv,scale⟩ := pair
  have aligned := parallel_of_strict adj.total adj.main ha hz strict
  have bal := homogeneous_degree adj.main.nz ha.nz aligned
  obtain ⟨m,h,ha',aligned',same⟩ := adj.transfer ha hz hz' scale bal
  obtain ⟨c,cap⟩ := cancel_row adj.positive adj.left adj.main ha aligned
  have dz := updatedJac adj.left P A n c ha hz
  have dz' := updatedJac adj.left P A n c ha' hz'
  have de' : d ≤ (d-1)*n+e := by omega
  obtain ⟨u,F,hu⟩ := numerator_exists adj.positive adj.total adj.main de' dz
  have small := hu.le cap
  refine ⟨u,?_,de',_,F,_,_,_,hu,dz,((aligned.pow (d-1)).scale (d:k)).mul par,
    dz',((aligned'.pow (d-1)).scale (d:k)).mul par',?_,?_⟩
  · omega
  · omega
  · rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,same,scale,Nat.mul_assoc]

theorem Opposite.critical (adj : Opposite ρ σ r s P d p D f b)
    (c : k) (hc : c ≠ 0) (hj : jac P Q = single (0,0) c) :
    ∃ n e, pairedRows ρ σ r s P d p f b n e ∧ n+d = e+D := by
  have par : parallelRow d f d f := by unfold parallelRow; ring
  have par' : parallelRow p b p b := by unfold parallelRow; ring
  have hz : RowAt ρ σ (jac P (P*Q)) d (C c*f) := by
    rw [companion_initial_jac,hj,mul_comm P]
    exact adj.main.scale hc
  have hz' : RowAt r s (jac P (P*Q)) p (C c*b) := by
    rw [companion_initial_jac,hj,mul_comm P]
    exact adj.prior.scale hc
  obtain ⟨n,g,ha⟩ := numerator_exists adj.positive adj.total adj.main (le_refl d) hz
  have init : pairedRows ρ σ r s P d p f b n d :=
    ⟨le_refl d,P*Q,g,C c*f,p,C c*b,ha,hz,par.scale c,hz',par'.scale c,
      le_refl p,Nat.mul_comm p d⟩
  exact companion_minimum adj.left init adj.bound adj.lower

/-- Divisibility for the other face meeting the common upper vertex. -/
theorem Opposite.root_divisor [IsAlgClosed k] {x y : k}
    (adj : Opposite ρ σ r s P d p D f b)
    (c : k) (hc : c ≠ 0) (hj : jac P Q = single (0,0) c)
    (hx : f.IsRoot x) (hy : f.IsRoot y) (hxy : x ≠ y) (u : k) :
    d ∣ D*b.rootMultiplicity u := by
  obtain ⟨n,e,⟨_,A,g,z,v,w,ha,hz,par,hz',par',_,scale⟩,he⟩ := adj.critical c hc hj
  have bal := critical_balance adj.positive adj.total adj.left adj.pos adj.main ha hz par he hx hy hxy
  obtain ⟨m,h,ha',pal,sc⟩ := adj.transfer ha hz hz' scale bal
  have top := transfer_order adj.right sc (pal.multiplicity adj.right adj.prior.nz ha'.nz u)
  have bot := transfer_order adj.right scale (par'.multiplicity adj.right adj.prior.nz hz'.nz u)
  have div : d ∣ d*w.rootMultiplicity u + D*b.rootMultiplicity u := by
    refine ⟨h.rootMultiplicity u+b.rootMultiplicity u,?_⟩
    rw [Nat.mul_add,top,bot,← Nat.add_mul,← Nat.add_mul,he]
  exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right d (w.rootMultiplicity u))).mpr div

end DegreeWindow

import Conjectures.PlanarJacobian.DegreeWindowReduction.OppositeWeights
import Conjectures.PlanarJacobian.DegreeWindowReduction.TotalFaceShift
import Conjectures.PlanarJacobian.DegreeWindowReduction.Edge9First
import Conjectures.PlanarJacobian.DegreeWindowReduction.RightCornerRow

noncomputable section
namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] {P Q A : Plane k} {N r s : ℤ}
variable {β : k} {p n v e : ℕ} {f b g z w : k[X]}

private def turn (N : ℤ) (β : k) : Plane k →+* L k where
  toFun F := shiftMap N β (rotated F)
  map_one' := by
    simp only [rotated,map_one]
    exact shiftMap_constant β 1
  map_mul' := by intro F G; simp only [rotated,map_mul,shiftMap_mul]
  map_zero' := by
    simp only [rotated,map_zero]
    simpa using shiftMap_constant (N := N) β 0
  map_add' := by intro F G; simp only [rotated,map_add,shiftMap_add]

private theorem embed_scalar (c : k) :
    embed (MvPolynomial.C c) = single (0,0) c := by
  rw [MvPolynomial.C_apply,embed_monomial]
  simp [includeExp]

private theorem turn_scalar (c : k) :
    turn N β (MvPolynomial.C c) = single (0,0) c := by
  change shiftMap N β (embed (MvPolynomial.rename switchVar (MvPolynomial.C c))) = _
  rw [MvPolynomial.rename_C,embed_scalar,shiftMap_constant]

private theorem rotated_bound (row : RowAt 1 0 (embed A) n g)
    {i : ℤ} {j : ℕ} (mem : (i,j) ∈ (rotated A).coeff.support) : j ≤ n := by
  rw [rotated_support] at mem
  obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp mem
  have m : includeExp a ∈ (embed A).coeff.support := by
    rw [support_embed_eq]
    exact Finset.mem_image_of_mem _ ha
  have l := row.cap _ m
  change 1*(a 0:ℤ)+0*(a 1:ℤ) ≤ n at l
  rw [Prod.mk.injEq] at eq
  omega

private theorem turn_vertex (N : ℤ) (β : k) (row : RowAt 1 0 (embed A) n g) :
    (turn N β A).coeff ((g.natDegree:ℤ),n) ≠ 0 := by
  change (shiftMap N β (rotated A)).coeff _ ≠ 0
  rw [(shiftMap_spec (N := N) β (rotated A)).stable_at (fun _ mem => rotated_bound row mem),
    rotated_coeff_nat, ← topRow_coeff (by decide : (1:ℤ) ≠ 0)
      (show wt 1 0 ((n:ℤ),g.natDegree) = n by simp [wt]), row.row]
  exact leadingCoeff_ne_zero.mpr row.nz

private theorem turn_degree [CharZero k] (hr : 0 < r) (row : RowAt 1 0 (embed A) n g)
    (other : RowAt r s (turn N β A) p b) : b.natDegree ≤ n := by
  obtain ⟨i,hi⟩ := other.grid
  have mem : (i,b.natDegree) ∈ (shiftMap N β (rotated A)).coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    change (turn N β A).coeff _ ≠ 0
    rw [← topRow_coeff hr.ne' (show wt r s (i,b.natDegree) = p from hi),other.row]
    exact leadingCoeff_ne_zero.mpr other.nz
  obtain ⟨_,le,m⟩ := (shiftMap_spec (N := N) β (rotated A)).source mem
  exact le.trans (rotated_bound row m)

private structure Turns (P : Plane k) (f : k[X]) (N : ℤ) (β : k)
    (r s : ℤ) (p : ℕ) (b : k[X]) : Prop where
  main : RowAt 1 0 (embed P) 18 f
  deg : f.natDegree = 54
  positive : 0 < r
  total : r+s ≤ 0
  pos : 0 < p
  line : r*54+s*18=p
  prior : RowAt r s (turn N β P) p b
  last : b.natDegree = 18

variable [CharZero k]

private theorem Turns.transfer (t : Turns P f N β r s p b)
    (ha : RowAt 1 0 (embed A) n g) (hz : RowAt 1 0 (jac (embed P) (embed A)) e z)
    (hz' : RowAt r s (jac (turn N β P) (turn N β A)) v w) (scale : v*18=e*p)
    (bal : 18*g.natDegree=f.natDegree*n) :
    ∃ m : ℕ, ∃ h : k[X], RowAt r s (turn N β A) m h ∧ parallelRow p b m h ∧ m*18=n*p := by
  rw [t.deg] at bal
  have eq : wt r s ((g.natDegree:ℤ),n)*18 = (n:ℤ)*p := by
    rw [show g.natDegree=3*n by omega, ← t.line]
    unfold wt
    push_cast
    ring
  have nn : ((0:ℕ):ℤ) ≤ wt r s ((g.natDegree:ℤ),n) := by
    have pos := mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg p)
    omega
  obtain ⟨m,h,_,ha'⟩ := rowAt_of_vertex t.positive.ne' nn (turn_vertex N β ha)
  have lo : n*p ≤ m*18 := by
    have less := ha'.cap _ (Finsupp.mem_support_iff.mpr (turn_vertex N β ha))
    have key : (n:ℤ)*p ≤ (m:ℤ)*18 := by omega
    exact_mod_cast key
  have bound : e+1 ≤ n+18 := by
    have := hz.le (t.main.cap.jac ha.cap)
    omega
  have slope : 18*0 < p*1 := by simpa using t.pos
  have strict := prior_strict (by decide : 0 < 18) slope bound scale lo
  have par := parallel_other t.total t.prior ha' hz' strict
  have high := homogeneous_degree t.prior.nz ha'.nz par
  rw [t.last] at high
  have le := Nat.mul_le_mul_left p (turn_degree t.positive ha ha')
  rw [high,Nat.mul_comm 18 m,Nat.mul_comm p n] at le
  exact ⟨m,h,ha',par,le_antisymm le lo⟩

private def TurnPair (P : Plane k) (f : k[X]) (N : ℤ) (β : k)
    (r s : ℤ) (p : ℕ) (b : k[X]) (n e : ℕ) : Prop :=
  18 ≤ e ∧ ∃ (A : Plane k) (g z : k[X]) (v : ℕ) (w : k[X]),
    RowAt 1 0 (embed A) n g ∧ RowAt 1 0 (jac (embed P) (embed A)) e z ∧
    parallelRow 18 f e z ∧ RowAt r s (jac (turn N β P) (turn N β A)) v w ∧
    parallelRow p b v w ∧ v*18=e*p

private theorem Turns.bound (t : Turns P f N β r s p b)
    (h : TurnPair P f N β r s p b n e) : e+1 ≤ n+18 := by
  obtain ⟨de,A,g,z,_,_,ha,hz,par,_⟩ := h
  exact pair_bound (by decide) t.main ⟨de,embed A,g,z,ha,hz,par⟩

private theorem Turns.lower (t : Turns P f N β r s p b)
    (pair : TurnPair P f N β r s p b n e) (strict : e+1 < n+18) :
    ∃ u < 18*n, TurnPair P f N β r s p b u ((18-1)*n+e) := by
  obtain ⟨_,A,g,z,v,w,ha,hz,par,hz',par',scale⟩ := pair
  have aligned := parallel_of_strict (by decide) t.main ha hz strict
  have bal := homogeneous_degree t.main.nz ha.nz aligned
  obtain ⟨m,h,ha',aligned',same⟩ := t.transfer ha hz hz' scale bal
  obtain ⟨c,cap⟩ := cancel_row (by decide) (by decide) t.main ha aligned
  let B := A^18-MvPolynomial.C c*P^n
  have dz := updatedJac (by decide : 0 < 18) (embed P) (embed A) n c ha hz
  have dz' := updatedJac (by decide : 0 < 18) (turn N β P) (turn N β A) n c ha' hz'
  have de' : 18 ≤ (18-1)*n+e := by omega
  obtain ⟨u,F,hu⟩ := numerator_exists (D := 1) (by decide) (by decide) t.main de' dz
  have small := hu.le cap
  refine ⟨u,by omega,de',B,F,_,_,_,?_,?_,((aligned.pow (18-1)).scale ((18:ℕ):k)).mul par,
    ?_,((aligned'.pow (18-1)).scale ((18:ℕ):k)).mul par',?_⟩
  · simpa only [B,map_sub,map_mul,map_pow,embed_scalar] using hu
  · simpa only [B,map_sub,map_mul,map_pow,embed_scalar] using dz
  · simpa only [B,map_sub,map_mul,map_pow,turn_scalar] using dz'
  · rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,same,scale,Nat.mul_assoc]

private theorem Turns.critical (t : Turns P f N β r s p b)
    (hj : IsUnit (bracket P Q)) :
    ∃ n e, TurnPair P f N β r s p b n e ∧ n+18=e+1 := by
  obtain ⟨c,hc,eq⟩ := jac_embed_unit hj
  obtain ⟨a,ha,eq'⟩ := rotated_bracket hj
  have hz : RowAt 1 0 (jac (embed P) (embed (P*Q))) 18 (C c*f) := by
    rw [map_mul,companion_initial_jac,eq,mul_comm (embed P)]
    exact t.main.scale hc
  have ht : jac (turn N β P) (turn N β Q) = single (0,0) a := by
    change jac (shiftMap N β (rotated P)) (shiftMap N β (rotated Q)) = _
    rw [shiftMap_jac,eq',shiftMap_constant]
  have hz' : RowAt r s (jac (turn N β P) (turn N β (P*Q))) p (C a*b) := by
    rw [map_mul,companion_initial_jac,ht,mul_comm (turn N β P)]
    exact t.prior.scale ha
  have par : parallelRow 18 f 18 f := by unfold parallelRow; ring
  have par' : parallelRow p b p b := by unfold parallelRow; ring
  obtain ⟨n,g,hn⟩ := numerator_exists (D := 1) (by decide) (by decide) t.main (le_refl 18) hz
  have init : TurnPair P f N β r s p b n 18 :=
    ⟨le_refl 18,P*Q,g,C c*f,p,C a*b,hn,hz,par.scale c,hz',par'.scale a,Nat.mul_comm p 18⟩
  exact companion_minimum (by decide : 0 < 18) init t.bound t.lower

/-- The two traces of the same plane numerator are followed in their
own coordinates. The highest ordinate is unchanged by any translation. -/
theorem shifted_divisor [IsAlgClosed k] {x y : k}
    (hj : IsUnit (bracket P Q)) (hp : RowAt 1 0 (embed P) 18 f)
    (deg : f.natDegree = 54) (hx : f.IsRoot x) (hy : f.IsRoot y) (hxy : x ≠ y)
    (hr : 0 < r) (hs : r+s ≤ 0) (hpos : 0 < p) (line : r*54+s*18=p)
    (row : RowAt r s (shiftMap N β (rotated P)) p b) (bottom : b.natDegree=18)
    (u : k) : 18 ∣ b.rootMultiplicity u := by
  have t : Turns P f N β r s p b := ⟨hp,deg,hr,hs,hpos,line,row,bottom⟩
  obtain ⟨n,e,⟨_,A,g,z,v,w,ha,hz,par,hz',par',scale⟩,he⟩ := t.critical hj
  have bal := critical_balance (D := 1) (by decide) (by decide) (by decide) (by decide)
    hp ha hz par he hx hy hxy
  obtain ⟨m,h,ha',pal,sc⟩ := t.transfer ha hz hz' scale bal
  have top := transfer_order hpos sc (pal.multiplicity hpos row.nz ha'.nz u)
  have bot := transfer_order hpos scale (par'.multiplicity hpos row.nz hz'.nz u)
  have div : 18 ∣ 18*w.rootMultiplicity u + 1*b.rootMultiplicity u := by
    refine ⟨h.rootMultiplicity u+b.rootMultiplicity u,?_⟩
    rw [Nat.mul_add,top,bot,← Nat.add_mul,← Nat.add_mul,he]
  rw [one_mul] at div
  exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right 18 (w.rootMultiplicity u))).mpr div

end DegreeWindow

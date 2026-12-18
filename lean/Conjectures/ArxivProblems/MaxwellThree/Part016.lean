import Conjectures.ArxivProblems.MaxwellThree.Part015

section

noncomputable section

namespace MaxwellCausticExtremum.Chart

open MaxwellCusp.Spatial.Normal

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def push (a k u v : ℝ) : Plane := (a*u-k*v,k*u+a*v)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem push_dot (a k u v U V : ℝ) (unit : a^2+k^2=1) :
    (push a k u v).1*(push a k U V).1+(push a k u v).2*(push a k U V).2=u*U+v*V := by
  dsimp [push]; linear_combination (u*U+v*V)*unit

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem slope_on_line (s h : ℝ) (z : Plane) (c r x y : Triple) (a k m : ℝ)
    (unit : a^2+k^2=1)
    (px : ∀ i, -dx s z.1 i=(push a k (r i*x i) (r i*y i)).1)
    (py : ∀ i, -dy h z.2 i=(push a k (r i*x i) (r i*y i)).2)
    (weights : ∀ i, c i=m*(coordinates s h z.1 z.2 i*r i*x i))
    (u v U V t : ℝ) :
    let w := push a k u v
    let e := push a k U V
    let b := fun u v => coordVelocity s h (push a k u v).1 (push a k u v).2
    let p := (z.1+t*w.1,z.2+t*w.2)
    e.1*(normalEquations s h c p).1+e.2*(normalEquations s h c p).2 =
      m*projectedSlope (coordinates s h z.1 z.2) r x y (b u v) (b U V) u v U V t := by
  dsimp only
  rw [normalEquations_apply,projectedSlope,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let X := r i*x i-t*u
  let Y := r i*y i-t*v
  have Xeq : dx s (z.1+t*(push a k u v).1) i = -(push a k X Y).1 := by
    have e := px i
    dsimp [dx,push,X,Y] at e ⊢
    linarith only [e]
  have Yeq : dy h (z.2+t*(push a k u v).2) i = -(push a k X Y).2 := by
    have e := py i
    dsimp [dy,push,X,Y] at e ⊢
    linarith only [e]
  rw [logVelocity,coordinates_line,radii_eq,Xeq,Yeq,weights]
  have sq : (-(push a k X Y).1)^2+(-(push a k X Y).2)^2=X^2+Y^2 := by
    linear_combination push_dot a k X Y X Y unit
  have dot : -(push a k X Y).1*(push a k U V).1 + -(push a k X Y).2*(push a k U V).2 =
      -(X*U+Y*V) := by linarith only [push_dot a k X Y U V unit]
  rw [sq,dot]
  dsimp [X,Y]
  ring

 


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem normalEquations_regular (s h : ℝ) (z : Plane) (c : Triple)
    (hh : h ≠ 0) (hl : ∀ i, coordinates s h z.1 z.2 i ≠ 0) (nc : c ≠ 0)
    (massC : ∑ i, c i=0) (critical : normalEquations s h c z=0) :
    Function.Injective (fderiv ℝ (normalEquations s h c) z) := by
  let l := coordinates s h z.1 z.2
  let p i := -dx s z.1 i
  let q i := -dy h z.2 i
  let n := dualVector s h c z
  have pair (i : Fin 3) : c i=l i*(p i*n.1+q i*n.2) := dual_pair s h c z hh massC hl i
  have len : 0 < n.1^2+n.2^2 := by
    by_contra! e
    have e1 : n.1=0 := by nlinarith [sq_nonneg n.2]
    have e2 : n.2=0 := by nlinarith [sq_nonneg n.1]
    exact nc (by ext i; simp [pair i,e1,e2])
  let m := Real.sqrt (n.1^2+n.2^2)
  have nm : m ≠ 0 := (Real.sqrt_pos.mpr len).ne'
  let a := n.1/m
  let k := n.2/m
  have unit : a^2+k^2=1 := by
    have sq : m^2=n.1^2+n.2^2 := Real.sq_sqrt len.le
    dsimp only [a,k]; field_simp [nm]; linarith only [sq]
  let r i := Real.sqrt (radii s h z.1 z.2 i)
  have hr i := radii_pos_of_chamber s h z hh hl i
  have nr i : r i ≠ 0 := (Real.sqrt_pos.mpr (hr i)).ne'
  have rad i : r i^2=p i^2+q i^2 := (Real.sq_sqrt (hr i).le).trans (by simp [p,q,radii_eq])
  let x i := (a*p i+k*q i)/r i
  let y i := (-k*p i+a*q i)/r i
  have rx i : r i*x i=a*p i+k*q i := by dsimp [x]; field_simp [nr i]
  have ry i : r i*y i= -k*p i+a*q i := by dsimp [y]; field_simp [nr i]
  have ux i : x i^2+y i^2=1 := by
    dsimp [x,y]; field_simp [nr i]
    linear_combination (p i^2+q i^2)*unit-rad i
  have px i : p i=(push a k (r i*x i) (r i*y i)).1 := by
    rw [rx,ry]; dsimp [push]; linear_combination -p i*unit
  have py i : q i=(push a k (r i*x i) (r i*y i)).2 := by
    rw [rx,ry]; dsimp [push]; linear_combination -q i*unit
  have wt i : c i=m*(l i*r i*x i) := by
    rw [pair,mul_assoc (l i),rx]
    dsimp only [a,k]; field_simp [nm]
  have sep (i j : Fin 3) (ne : i ≠ j) : MaxwellCusp.Spatial.minor x y i j ≠ 0 := by
    intro eq
    have nz := displacement_separation s h z hh hl i j ne
    have bad : p i*q j-q i*p j=0 := by
      dsimp [MaxwellCusp.Spatial.minor,x,y] at eq
      field_simp [nr i,nr j] at eq
      linear_combination eq-(p i*q j-q i*p j)*unit
    exact nz (by simpa [p,q] using bad)
  let b (u v : ℝ) := coordVelocity s h (push a k u v).1 (push a k u v).2
  obtain ⟨mass,fx,fy,db⟩ := bary_moments s h z hh
  have sumrot (f : Triple) (U V : ℝ) (hx : ∑ i, f i*p i=U) (hy : ∑ i, f i*q i=V) :
      (∑ i, f i*r i*x i)=a*U+k*V ∧ (∑ i, f i*r i*y i)= -k*U+a*V := by
    simp only [Fin.sum_univ_three,mul_assoc,rx,ry] at hx hy ⊢
    constructor
    · linear_combination a*hx+k*hy
    · linear_combination -k*hx+a*hy
  obtain ⟨fx',fy'⟩ := sumrot l 0 0 fx fy
  simp only [mul_zero,add_zero] at fx' fy'
  have bv (u v : ℝ) : (∑ i, b u v i=0) ∧
      (∑ i, b u v i*r i*x i=u) ∧ (∑ i, b u v i*r i*y i=v) := by
    obtain ⟨M,P,Q⟩ := db (push a k u v).1 (push a k u v).2
    obtain ⟨e,f⟩ := sumrot (b u v) _ _ P Q
    dsimp only [push] at e f
    exact ⟨M,by linear_combination e+u*unit,by linear_combination f+v*unit⟩
  have sl := slope_on_line s h z c r x y a k m unit px py wt
  have moment0 (U V : ℝ) : 3*(∑ i, l i*x i*(x i*U+y i*V))=U := by
    have e := sl 0 0 U V 0
    dsimp only at e
    simp only [zero_mul,add_zero,critical,Prod.fst_zero,Prod.snd_zero,mul_zero] at e
    have zero := (mul_eq_zero.mp e.symm).resolve_left nm
    have term (i : Fin 3) : l i*r i*x i*(b U V i/l i -
        3*((r i*x i)*U+(r i*y i)*V)/((r i*x i)^2+(r i*y i)^2)) =
        b U V i*r i*x i-3*l i*x i*(x i*U+y i*V) := by
      have sq : (r i*x i)^2+(r i*y i)^2=r i^2 := by linear_combination (r i)^2*ux i
      rw [sq]; field_simp [show l i ≠ 0 from hl i,nr i]
    change projectedSlope l r x y (b 0 0) (b U V) 0 0 U V 0=0 at zero
    simp only [projectedSlope,zero_mul,mul_zero,sub_zero,add_zero,term,Fin.sum_univ_three] at zero
    have e' := (bv U V).2.1
    simp only [Fin.sum_univ_three] at e' ⊢
    linear_combination e'-zero
  have xx : ∑ i, l i*x i^2=1/3 := by
    have := moment0 1 0
    simp only [Fin.sum_univ_three] at this ⊢
    linear_combination this/3
  have xy : ∑ i, l i*x i*y i=0 := by
    have := moment0 0 1
    simp only [Fin.sum_univ_three] at this ⊢
    linear_combination this/3
  have yy : ∑ i, l i*y i^2=2/3 := by
    change ∑ i, l i=1 at mass
    simp only [Fin.sum_univ_three] at xx mass ⊢
    linear_combination l 0*ux 0+l 1*ux 1+l 2*ux 2+mass-xx
  let M (u v U V : ℝ) := deriv (projectedSlope l r x y (b u v) (b U V) u v U V) 0
  have det : M 1 0 1 0*M 0 1 0 1-M 1 0 0 1*M 0 1 1 0 < 0 :=
    projectedSlope_det_neg l r x y b hl nr ux sep mass fx' fy' (fun u v => (bv u v).1)
      (fun u v => (bv u v).2.1) (fun u v => (bv u v).2.2) xx xy yy
  let F := normalEquations s h c
  let L := fderiv ℝ F z
  have df : HasFDerivAt F L z :=
    ((normalEquations_smooth s h c z hl (fun i => (hr i).ne')).differentiableAt (by simp)).hasFDerivAt
  have entry (u v U V : ℝ) : (push a k U V).1*(L (push a k u v)).1+
      (push a k U V).2*(L (push a k u v)).2=m*M u v U V := by
    have ln (z w : ℝ) : HasDerivAt (fun t : ℝ => z+t*w) w 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const w).const_add z
    let w := push a k u v
    let e := push a k U V
    have d := df.comp_hasDerivAt_of_eq (0:ℝ) ((ln z.1 w.1).prodMk (ln z.2 w.2)) (by simp)
    have d₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 d
    have d₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 d
    have test := (d₁.const_mul e.1).add (d₂.const_mul e.2)
    have rhs := (projectedSlope_deriv l r x y (b u v) (b U V) u v U V hl nr ux)
    rw [show M u v U V=_ from rhs.deriv]
    apply test.unique
    convert! rhs.const_mul m using 1
    funext t
    exact sl u v U V t
  apply (injective_iff_map_eq_zero L).mpr
  rintro ⟨U,V⟩ eq
  let u := a*U+k*V
  let v := -k*U+a*V
  have decomp : (U,V) = u • push a k 1 0+v • push a k 0 1 := by
    apply Prod.ext <;> dsimp [push,u,v]
    · linear_combination -U*unit
    · linear_combination -V*unit
  rw [decomp,map_add,map_smul,map_smul] at eq
  have E := congrArg Prod.fst eq
  have G := congrArg Prod.snd eq
  change u*(L (push a k 1 0)).1+v*(L (push a k 0 1)).1=0 at E
  change u*(L (push a k 1 0)).2+v*(L (push a k 0 1)).2=0 at G
  have row (i j : ℝ) : u*M 1 0 i j+v*M 0 1 i j=0 := by
    apply (mul_eq_zero_iff_left nm).mp
    linear_combination (push a k i j).1*E+(push a k i j).2*G-u*entry 1 0 i j-v*entry 0 1 i j
  have e1 := row 1 0
  have e2 := row 0 1
  have gu : u=0 := by
    apply (mul_eq_zero_iff_left det.ne).mp
    linear_combination M 0 1 0 1*e1-M 0 1 1 0*e2
  have gv : v=0 := by
    apply (mul_eq_zero_iff_left det.ne).mp
    linear_combination M 1 0 1 0*e2-M 1 0 0 1*e1
  simpa [gu,gv] using decomp

end MaxwellCausticExtremum.Chart

end
end

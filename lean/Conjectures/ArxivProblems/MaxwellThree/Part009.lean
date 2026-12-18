import Conjectures.ArxivProblems.MaxwellThree.Part008

section

noncomputable section

namespace MaxwellCusp.Spatial.Normal

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def offsetX (x y : Triple) := -(8*D x+B x y)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def offsetY (x y : Triple) := -(2*A x y+5/2*C y)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def X (x y : Triple) (i : Fin 3) := 3*x i*K x y i + offsetX x y
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Y (x y : Triple) (i : Fin 3) := 3/2*y i*K x y i + offsetY x y

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem opposite (x y : Triple) (unit : ∀ i, x i^2+y i^2=1) (i j : Fin 3)
    (ne : i ≠ j) : X x y i*x j+Y x y i*y j = -K x y j := by
  have h : X x y i*x j+Y x y i*y j = -K x y j*(x j^2+y j^2) := by
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim |
      dsimp [X,Y,K,offsetX,offsetY,A,B,C,D]; ring
  rw [h,unit,mul_one]

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bary_velocity (l r x y b : Triple) (κ u v : ℝ)
    (unit : ∀ i, x i^2+y i^2=1) (scale : ∀ i, r i*K x y i=κ)
    (mass : ∑ i, l i=1) (fx : ∑ i, l i*r i*x i=0) (fy : ∑ i, l i*r i*y i=0)
    (db : ∑ i, b i=0) (bx : ∑ i, b i*r i*x i=u) (by' : ∑ i, b i*r i*y i=v)
    (i : Fin 3) :
    κ*b i = l i*((3*x i*K x y i+offsetX x y)*u+(3/2*y i*K x y i+offsetY x y)*v) := by
  let z j := r j*(X x y i*x j+Y x y i*y j)+κ
  have vanish (j : Fin 3) (h : j ≠ i) : z j = 0 := by
    dsimp [z]
    rw [opposite x y unit i j h.symm,mul_neg,scale]; ring
  have one (f : Triple) : ∑ j, f j*z j=f i*z i :=
    Finset.sum_eq_single i (fun j _ hj => by rw [vanish j hj,mul_zero]) (by simp)
  have split (f : Triple) : ∑ j, f j*z j =
      X x y i*(∑ j, f j*r j*x j)+Y x y i*(∑ j, f j*r j*y j)+κ*∑ j, f j := by
    dsimp [z]; simp only [Fin.sum_univ_three]; ring
  have m := (one l).symm.trans (split l)
  have n := (one b).symm.trans (split b)
  rw [fx,fy,mass] at m
  rw [bx,by',db] at n
  change κ*b i=l i*(X x y i*u+Y x y i*v)
  linear_combination l i*n-b i*m

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def moment (l x f : Triple) := ∑ i, l i*x i*f i

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem moments (l r x y bx : Triple) (κ : ℝ)
    (unit : ∀ i, x i^2+y i^2=1) (scale : ∀ i, r i*K x y i=κ)
    (mass : ∑ i, l i=1) (fx : ∑ i, l i*r i*x i=0) (fy : ∑ i, l i*r i*y i=0)
    (db : ∑ i, bx i=0) (bx₁ : ∑ i, bx i*r i*x i=1) (bx₂ : ∑ i, bx i*r i*y i=0)
    (xx : ∑ i, l i*x i^2=1/3) (xy : ∑ i, l i*x i*y i=0) (yy : ∑ i, l i*y i^2=2/3) :
    let k := K x y
    moment l x k = (8*D x+B x y)/3 ∧
    moment l x (fun i => k i*x i^2) = (4*D x+B x y)/3 ∧
    moment l x (fun i => k i*x i*y i) = C y/3 ∧
    moment l x (fun i => k i*y i^2) = 4*D x/3 := by
  dsimp only
  have v := bary_velocity l r x y bx κ 1 0 unit scale mass fx fy db bx₁ bx₂
  have sm : moment l x (K x y) = (8*D x+B x y)/3 := by
    simp only [moment,Fin.sum_univ_three] at *
    simp only [offsetX] at v
    linear_combination -(v 0+v 1+v 2)/3+κ*db/3+(8*D x+B x y)*mass/3
  have p (i : Fin 3) : x i*K x y i*y i^2=2*D x*y i^2+C y*x i*y i := by
    fin_cases i <;> dsimp [D,C,K] <;> ring
  have q (i : Fin 3) : x i*K x y i*x i*y i=2*D x*x i*y i+C y*x i^2 := by
    fin_cases i <;> dsimp [D,C,K] <;> ring
  have sy : moment l x (fun i => K x y i*y i^2)=4*D x/3 := by
    simp only [moment,Fin.sum_univ_three] at *
    linear_combination l 0*p 0+l 1*p 1+l 2*p 2+2*D x*yy+C y*xy
  refine ⟨sm,?_,?_,sy⟩
  · simp only [moment,Fin.sum_univ_three] at *
    linear_combination sm-sy+l 0*x 0*K x y 0*unit 0+l 1*x 1*K x y 1*unit 1+
      l 2*x 2*K x y 2*unit 2
  · simp only [moment,Fin.sum_univ_three] at *
    linear_combination l 0*q 0+l 1*q 1+l 2*q 2+2*D x*xy+C y*xx

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def second (l r x y b d : Triple) (u v a c : ℝ) :=
  ∑ i, l i*r i*x i*(-(b i/l i)*(d i/l i)+
    3*(u*a+v*c-2*(x i*u+y i*v)*(x i*a+y i*c))/r i^2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem second_eq (l r x y : Triple) (b : ℝ → ℝ → Triple) (κ : ℝ)
    (nk : κ ≠ 0) (hl : ∀ i, l i ≠ 0) (hr : ∀ i, r i ≠ 0)
    (unit : ∀ i, x i^2+y i^2=1) (scale : ∀ i, r i*K x y i=κ)
    (mass : ∑ i, l i=1) (fx : ∑ i, l i*r i*x i=0) (fy : ∑ i, l i*r i*y i=0)
    (db : ∀ u v, ∑ i, b u v i=0) (bx : ∀ u v, ∑ i, b u v i*r i*x i=u)
    (by' : ∀ u v, ∑ i, b u v i*r i*y i=v)
    (xx : ∑ i, l i*x i^2=1/3) (xy : ∑ i, l i*x i*y i=0) (yy : ∑ i, l i*y i^2=2/3)
    (u v a c : ℝ) :
    κ*second l r x y (b u v) (b a c) u v a c =
      -2*(B x y-2*D x)*u*a+(2*A x y-C y)*(u*c+v*a)+(B x y-3*D x)*v*c := by
  let t (u v : ℝ) (i : Fin 3) := 3*x i*u+3/2*y i*v
  let off (u v : ℝ) := offsetX x y*u+offsetY x y*v
  have vel (u v : ℝ) (i : Fin 3) : b u v i/l i=t u v i/r i+off u v/κ := by
    have h := bary_velocity l r x y (b u v) κ u v unit scale mass fx fy (db ..) (bx ..) (by' ..) i
    field_simp [hl i,hr i,nk]
    dsimp [t,off]
    linear_combination r i*h + l i*(3*x i*u+3/2*y i*v)*scale i
  let k := K x y
  let term (i : Fin 3) := l i*x i*k i*(3*(u*a+v*c-2*(x i*u+y i*v)*(x i*a+y i*c))-
    t u v i*t a c i)-off u v*l i*x i*t a c i-off a c*l i*x i*t u v i-
    off u v*off a c/κ*(l i*r i*x i)
  have one (i : Fin 3) : κ*(l i*r i*x i*(-(b u v i/l i)*(b a c i/l i)+
      3*(u*a+v*c-2*(x i*u+y i*v)*(x i*a+y i*c))/r i^2)) = term i := by
    rw [vel,vel]
    dsimp only [term,k]
    rw [show K x y i=κ/r i from (eq_div_iff (hr i)).mpr (by rw [mul_comm,scale])]
    field_simp [hr i,nk]
    ring
  rw [second,Finset.mul_sum,Finset.sum_congr rfl (fun i _ => one i)]
  obtain ⟨m0,mxx,mxy,myy⟩ := moments l r x y (b 1 0) κ unit scale mass fx fy (db ..)
    (bx ..) (by' ..) xx xy yy
  simp only [moment,Fin.sum_univ_three] at m0 mxx mxy myy xx xy fx ⊢
  dsimp only [term,k,t]
  linear_combination (norm := (dsimp [off,offsetX,offsetY]; ring)) 3*(u*a+v*c)*m0-15*u*a*mxx-(21/2)*(u*c+v*a)*mxy-
    (33/4)*v*c*myy-3*(off u v*a+off a c*u)*xx-
    (3/2)*(off u v*c+off a c*v)*xy-(off u v*off a c/κ)*fx

end MaxwellCusp.Spatial.Normal

namespace MaxwellCusp.Spatial.Normal

 


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def projectedSlope (l r x y b d : Triple) (u v a c t : ℝ) :=
  ∑ i, l i*r i*x i*(d i/(l i+t*b i) -
    3*((r i*x i-t*u)*a+(r i*y i-t*v)*c)/((r i*x i-t*u)^2+(r i*y i-t*v)^2))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projectedSlope_deriv (l r x y b d : Triple) (u v a c : ℝ)
    (hl : ∀ i, l i ≠ 0) (hr : ∀ i, r i ≠ 0) (unit : ∀ i, x i^2+y i^2=1) :
    HasDerivAt (projectedSlope l r x y b d u v a c) (second l r x y b d u v a c) 0 := by
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  have lin (z k : ℝ) : HasDerivAt (fun t : ℝ => z-t*k) (-k) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const k).const_sub z
  have dl : HasDerivAt (fun t : ℝ => l i+t*b i) (b i) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (b i)).const_add (l i)
  have p := lin (r i*x i) u
  have q := lin (r i*y i) v
  have sq : (r i*x i)^2+(r i*y i)^2=r i^2 := by linear_combination (r i)^2*unit i
  have z := (p.pow 2).add (q.pow 2)
  have m := (((p.mul_const a).add (q.mul_const c)).const_mul 3).div z
    (by simpa [sq] using pow_ne_zero 2 (hr i))
  have n := ((hasDerivAt_const (0:ℝ) (d i)).div dl (by simpa using hl i)).sub m
  convert! n using 1
  simp [Pi.pow_apply,Pi.add_apply,sq]
  field_simp [hl i,hr i]
  ring

 


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projectedSlope_det_neg (l r x y : Triple) (b : ℝ → ℝ → Triple)
    (hl : ∀ i, l i ≠ 0) (hr : ∀ i, r i ≠ 0)
    (unit : ∀ i, x i^2+y i^2=1) (sep : ∀ i j, i ≠ j → minor x y i j ≠ 0)
    (mass : ∑ i, l i=1) (fx : ∑ i, l i*r i*x i=0) (fy : ∑ i, l i*r i*y i=0)
    (db : ∀ u v, ∑ i, b u v i=0) (bx : ∀ u v, ∑ i, b u v i*r i*x i=u)
    (by' : ∀ u v, ∑ i, b u v i*r i*y i=v)
    (xx : ∑ i, l i*x i^2=1/3) (xy : ∑ i, l i*x i*y i=0) (yy : ∑ i, l i*y i^2=2/3) :
    let M (u v a c : ℝ) := deriv (projectedSlope l r x y (b u v) (b a c) u v a c) 0
    M 1 0 1 0*M 0 1 0 1-M 1 0 0 1*M 0 1 1 0 < 0 := by
  obtain ⟨κ,nk,scale⟩ := common_scale l r x y hl hr sep xx xy yy fx fy
  let M (u v a c : ℝ) := deriv (projectedSlope l r x y (b u v) (b a c) u v a c) 0
  have e (u v a c : ℝ) := second_eq l r x y b κ nk hl hr unit scale mass fx fy db bx by' xx xy yy u v a c
  have ent (u v a c : ℝ) : κ*M u v a c =
      -2*(B x y-2*D x)*u*a+(2*A x y-C y)*(u*c+v*a)+(B x y-3*D x)*v*c := by
    dsimp [M]
    rw [(projectedSlope_deriv l r x y (b u v) (b a c) u v a c hl hr unit).deriv,e]
  have turn : 0 < (C y-2*A x y)^2+2*(B x y-2*D x)*(B x y-3*D x) := by
    apply MaxwellCusp.turn_pos (x 0) (x 1) (x 2) (y 0) (y 1) (y 2)
    all_goals
      first | exact sub_ne_zero.mpr (fun h => (sep 1 0 (by decide)) (by dsimp [minor]; linarith))
            | exact sub_ne_zero.mpr (fun h => (sep 2 0 (by decide)) (by dsimp [minor]; linarith))
            | exact sub_ne_zero.mpr (fun h => (sep 2 1 (by decide)) (by dsimp [minor]; linarith))
  change M 1 0 1 0*M 0 1 0 1-M 1 0 0 1*M 0 1 1 0 < 0
  apply neg_of_mul_neg_right (a := κ^2) _ (sq_nonneg _)
  rw [show κ^2*(M 1 0 1 0*M 0 1 0 1-M 1 0 0 1*M 0 1 1 0) =
    (κ*M 1 0 1 0)*(κ*M 0 1 0 1)-(κ*M 1 0 0 1)*(κ*M 0 1 1 0) by ring]
  simp only [ent]
  linarith only [turn]

end MaxwellCusp.Spatial.Normal

end
end

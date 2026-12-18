import Conjectures.ArxivProblems.MaxwellThree.Part003

section

namespace MaxwellCusp.Spatial

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
abbrev Triple := Fin 3 → ℝ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def minor (x y : Triple) (i j : Fin 3) := x i*y j - y i*x j

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def K (x y : Triple) (i : Fin 3) :=
  2*x (i+1)*x (i+2) + y (i+1)*y (i+2)

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem weight_identity (l x y : Triple)
    (xx : ∑ i, l i*x i^2 = 1/3) (xy : ∑ i, l i*x i*y i = 0)
    (yy : ∑ i, l i*y i^2 = 2/3) (i : Fin 3) :
    3*l i*minor x y i (i+1)*minor x y i (i+2) = K x y i := by
  simp only [Fin.sum_univ_three] at xx xy yy
  let j := i+1
  let k := i+2
  have e : 3*(∑ n, l n * (x n*y j-y n*x j)*(x n*y k-y n*x k)) = K x y i := by
    simp only [Fin.sum_univ_three,K,j,k]
    linear_combination 3*y (i+1)*y (i+2)*xx -
      3*(x (i+1)*y (i+2)+y (i+1)*x (i+2))*xy + 3*x (i+1)*x (i+2)*yy
  fin_cases i <;> simp [Fin.sum_univ_three,minor,j,k] at e ⊢ <;> linarith only [e]

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem common_scale (l r x y : Triple) (hl : ∀ i, l i ≠ 0) (hr : ∀ i, r i ≠ 0)
    (sep : ∀ i j, i ≠ j → minor x y i j ≠ 0)
    (xx : ∑ i, l i*x i^2 = 1/3) (xy : ∑ i, l i*x i*y i = 0) (yy : ∑ i, l i*y i^2 = 2/3)
    (fx : ∑ i, l i*r i*x i = 0) (fy : ∑ i, l i*r i*y i = 0) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ i, r i*K x y i = κ := by
  have w := weight_identity l x y xx xy yy
  refine ⟨r 0*K x y 0,mul_ne_zero (hr 0) ?_,?_⟩
  · rw [← w]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hl 0))
      (sep _ _ (by decide))) (sep _ _ (by decide))
  · intro i
    rw [← w,← w]
    simp only [Fin.sum_univ_three] at fx fy
    fin_cases i
    · rfl
    · dsimp [minor]
      linear_combination 3*(x 1*y 0-y 1*x 0)*(y 2*fx-x 2*fy)
    · dsimp [minor]
      linear_combination 3*(x 2*y 0-y 2*x 0)*(y 1*fx-x 1*fy)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def D (x : Triple) := x 0*x 1*x 2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def A (x y : Triple) := y 0*x 1*x 2 + x 0*y 1*x 2 + x 0*x 1*y 2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def B (x y : Triple) := y 0*y 1*x 2 + y 0*x 1*y 2 + x 0*y 1*y 2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def C (y : Triple) := y 0*y 1*y 2

 


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def nullDerivative (l b r x y : Triple) (u v : ℝ) :=
  3*∑ i, (b i*x i^2 + 2*l i*x i*(x i*(x i*u+y i*v)-u)/r i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem gradient_identity (l b r x y : Triple) (κ u v : ℝ)
    (unit : ∀ i, x i^2+y i^2=1) (hr : ∀ i, r i ≠ 0)
    (scale : ∀ i, r i*K x y i = κ) (mass : ∑ i, b i = 0)
    (bx : ∑ i, b i*r i*x i = u) (by' : ∑ i, b i*r i*y i = v)
    (xx : ∑ i, l i*x i^2 = 1/3) (xy : ∑ i, l i*x i*y i = 0)
    (yy : ∑ i, l i*y i^2 = 2/3) :
    κ*nullDerivative l b r x y u v =
      2*(B x y-2*D x)*u + (C y-2*A x y)*v := by
  let α := 4*D x + 2*B x y
  let β := -2*A x y-C y
  have aff (i : Fin 3) : K x y i*(3*x i^2-1) = α*x i+β*y i := by
    have e := unit i
    have a : K x y i*(3*x i^2-1) - (α*x i+β*y i) =
        K x y i*(x i^2+y i^2-1) := by
      fin_cases i <;> dsimp [α,β,D,A,B,C,K] <;> ring
    linarith only [a,show K x y i*(x i^2+y i^2-1) = 0 by rw [e]; ring]
  have single (i : Fin 3) :
      3*κ*(b i*x i^2 + 2*l i*x i*(x i*(x i*u+y i*v)-u)/r i) =
      κ*b i + α*(b i*r i*x i) + β*(b i*r i*y i) +
      6*l i*(-(2*D x*y i^2+C y*x i*y i)*u+(2*D x*x i*y i+C y*x i^2)*v) := by
    have ku : K x y i*x i*y i^2 = 2*D x*y i^2+C y*x i*y i := by
      fin_cases i <;> dsimp [K,D,C] <;> ring
    have kv : K x y i*x i^2*y i = 2*D x*x i*y i+C y*x i^2 := by
      fin_cases i <;> dsimp [K,D,C] <;> ring
    rw [← scale i,← ku,← kv]
    field_simp [hr i]
    linear_combination b i*r i*(aff i) +
      6*l i*K x y i*x i*u*(unit i)
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => single i)
  simp only [Fin.sum_univ_three] at total mass bx by' xx xy yy
  unfold nullDerivative
  simp only [Fin.sum_univ_three]
  dsimp [α,β] at total
  linear_combination total + κ*mass + (4*D x+2*B x y)*bx + (-2*A x y-C y)*by' -
    12*D x*u*yy - 6*C y*u*xy + 12*D x*v*xy + 6*C y*v*xx

end MaxwellCusp.Spatial

namespace MaxwellCusp.Spatial

noncomputable section

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def summand (l b r x y u v t : ℝ) :=
  (l+t*b)*(r*x-t*u)^2 / ((r*x-t*u)^2+(r*y-t*v)^2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem summand_deriv (l b r x y u v : ℝ) (hr : r ≠ 0) (hu : x^2+y^2=1) :
    HasDerivAt (summand l b r x y u v)
      (b*x^2+2*l*x*(x*(x*u+y*v)-u)/r) 0 := by
  have line (a w : ℝ) : HasDerivAt (fun t : ℝ => a-t*w) (-w) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const w).const_sub a)
  have wt : HasDerivAt (fun t : ℝ => l+t*b) b 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const b).const_add l)
  have dx := (line (r*x) u).pow 2
  have dy := (line (r*y) v).pow 2
  have rad : (r*x)^2+(r*y)^2=r^2 := by linear_combination r^2*hu
  have h := (wt.mul dx).div (dx.add dy) (by simpa [rad] using pow_ne_zero 2 hr)
  convert! h using 1
  simp [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,rad]
  field_simp [hr]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def lineXX (l b r x y : Triple) (u v t : ℝ) :=
  3*(∑ i, summand (l i) (b i) (r i) (x i) (y i) u v t)-1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lineXX_deriv (l b r x y : Triple) (u v : ℝ) (hr : ∀ i, r i ≠ 0)
    (unit : ∀ i, x i^2+y i^2=1) :
    HasDerivAt (lineXX l b r x y u v) (nullDerivative l b r x y u v) 0 :=
  ((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    summand_deriv (l i) (b i) (r i) (x i) (y i) u v (hr i) (unit i))).const_mul 3).sub_const 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def lineXY (l b r x y : Triple) (u v t : ℝ) :=
  3*∑ i, (l i+t*b i)*(r i*x i-t*u)*(r i*y i-t*v) /
    ((r i*x i-t*u)^2+(r i*y i-t*v)^2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def lineDet (l b r x y : Triple) (u v t : ℝ) :=
  lineXX l b r x y u v t * lineXX l b r y x v u t - lineXY l b r x y u v t ^ 2

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lineDet_deriv (l b r x y : Triple) (u v : ℝ) (hr : ∀ i, r i ≠ 0)
    (unit : ∀ i, x i^2+y i^2=1) (xx : ∑ i, l i*x i^2 = 1/3)
    (xy : ∑ i, l i*x i*y i = 0) (yy : ∑ i, l i*y i^2 = 2/3) :
    HasDerivAt (lineDet l b r x y u v) (nullDerivative l b r x y u v) 0 := by
  have rad (i : Fin 3) : (r i*x i)^2+(r i*y i)^2 = r i^2 := by
    linear_combination r i^2*unit i
  have initial (a c : Triple) (w z : ℝ) (e : ∀ i, a i^2+c i^2=1) :
      lineXX l b r a c w z 0 = 3*(∑ i, l i*a i^2)-1 := by
    unfold lineXX
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    have eq : (r i*a i)^2+(r i*c i)^2=r i^2 := by linear_combination r i^2*e i
    simp only [summand,zero_mul,add_zero,sub_zero,eq]
    field_simp [hr i]
  have rev (i : Fin 3) : y i^2+x i^2=1 := (add_comm ..).trans (unit i)
  have ha : lineXX l b r x y u v 0 = 0 := by rw [initial _ _ _ _ unit,xx]; norm_num
  have hc : lineXX l b r y x v u 0 = 1 := by rw [initial _ _ _ _ rev,yy]; norm_num
  have hb : lineXY l b r x y u v 0 = 0 := by
    unfold lineXY
    have he (i : Fin 3) : (l i+0*b i)*(r i*x i-0*u)*(r i*y i-0*v) /
        ((r i*x i-0*u)^2+(r i*y i-0*v)^2) = l i*x i*y i := by
      simp only [zero_mul,add_zero,sub_zero,rad]
      field_simp [hr i]
    simp only [he,xy,mul_zero]
  have db : DifferentiableAt ℝ (lineXY l b r x y u v) 0 := by
    unfold lineXY
    fun_prop (disch := simp [rad,hr])
  have d := ((lineXX_deriv l b r x y u v hr unit).mul
    (lineXX_deriv l b r y x v u hr rev)).sub (db.hasDerivAt.pow 2)
  convert! d using 1
  simp [ha,hb,hc]

end
end MaxwellCusp.Spatial

namespace MaxwellCusp.Spatial

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def mixedDerivative (x y : Triple) (u v : ℝ) := -4*A x y*u+(6*D x-B x y)*v

end MaxwellCusp.Spatial

namespace MaxwellCusp.Spatial

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def mixedEntryDerivative (l b r x y : Triple) (u v : ℝ) :=
  3*∑ i, (b i*x i*y i + l i*(2*x i*y i*(x i*u+y i*v)-u*y i-v*x i)/r i)

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem mixed_identity (l b r x y : Triple) (κ u v : ℝ)
    (unit : ∀ i, x i^2+y i^2=1) (hr : ∀ i, r i ≠ 0)
    (scale : ∀ i, r i*K x y i = κ)
    (bx : ∑ i, b i*r i*x i = u) (by' : ∑ i, b i*r i*y i = v)
    (xx : ∑ i, l i*x i^2 = 1/3) (xy : ∑ i, l i*x i*y i = 0)
    (yy : ∑ i, l i*y i^2 = 2/3) :
    κ*mixedEntryDerivative l b r x y u v = mixedDerivative x y u v := by
  let P := fun i => -C y*x i^2 -
    (C y+2*A x y)*y i^2 + (2*D x+2*B x y)*x i*y i
  let Q := fun i => D x*y i^2 - (2*D x+B x y)*x i^2 +
    (C y+A x y)*x i*y i
  have affine (i : Fin 3) : 3*K x y i*x i*y i = 3*C y*x i+6*D x*y i := by
    fin_cases i <;> dsimp [C,D,K] <;> ring
  have pu (i : Fin 3) : K x y i*(2*x i^2*y i-y i) = P i := by
    have e : K x y i*(2*x i^2*y i-y i)-P i = K x y i*y i*(x i^2+y i^2-1) := by
      fin_cases i <;> dsimp [P,D,C,A,B,K] <;> ring
    rw [unit i] at e
    linarith only [e]
  have qv (i : Fin 3) : K x y i*(2*x i*y i^2-x i) = Q i := by
    have e : K x y i*(2*x i*y i^2-x i)-Q i = K x y i*x i*(x i^2+y i^2-1) := by
      fin_cases i <;> dsimp [Q,D,C,A,B,K] <;> ring
    rw [unit i] at e
    linarith only [e]
  have term (i : Fin 3) :
      3*κ*(b i*x i*y i + l i*(2*x i*y i*(x i*u+y i*v)-u*y i-v*x i)/r i) =
      3*C y*(b i*r i*x i) + 6*D x*(b i*r i*y i) + 3*l i*(P i*u+Q i*v) := by
    rw [← scale i,← pu,← qv]
    field_simp [hr i]
    linear_combination b i*r i*(affine i)
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => term i)
  simp only [Fin.sum_univ_three] at total bx by' xx xy yy
  simp only [mixedEntryDerivative,Fin.sum_univ_three,mixedDerivative]
  dsimp [P,Q] at total
  linear_combination total + 3*C y*bx + 6*D x*by' +
    3*u*(-C y*xx-(C y+2*A x y)*yy+(2*D x+2*B x y)*xy) +
    3*v*(D x*yy-(2*D x+B x y)*xx+(C y+A x y)*xy)

end MaxwellCusp.Spatial

namespace MaxwellCusp.Spatial

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem gradient_norm (x y : Triple) :
    2*(B x y-2*D x)^2+(C y-2*A x y)^2 =
      (2*x 0^2+y 0^2)*(2*x 1^2+y 1^2)*(2*x 2^2+y 2^2) := by
  dsimp [A,B,C,D]
  ring

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem regular_in_null_frame (l r x y : Triple) (b : ℝ → ℝ → Triple)
    (unit : ∀ i, x i^2+y i^2=1) (hl : ∀ i, l i ≠ 0) (hr : ∀ i, r i ≠ 0)
    (sep : ∀ i j, i ≠ j → minor x y i j ≠ 0)
    (xx : ∑ i, l i*x i^2 = 1/3) (xy : ∑ i, l i*x i*y i=0) (yy : ∑ i, l i*y i^2=2/3)
    (fx : ∑ i, l i*r i*x i=0) (fy : ∑ i, l i*r i*y i=0)
    (bm : ∀ u v, ∑ i, b u v i=0)
    (bx : ∀ u v, ∑ i, b u v i*r i*x i=u) (by' : ∀ u v, ∑ i, b u v i*r i*y i=v)
    :
    deriv (lineDet l (b 1 0) r x y 1 0) 0 ≠ 0 ∨
      deriv (lineDet l (b 0 1) r x y 0 1) 0 ≠ 0 := by
  obtain ⟨κ,_,scale⟩ := common_scale l r x y hl hr sep xx xy yy fx fy
  have grad (u v : ℝ) := gradient_identity l (b u v) r x y κ u v unit hr scale
    (bm u v) (bx u v) (by' u v) xx xy yy
  simp only [(lineDet_deriv l _ r x y _ _ hr unit xx xy yy).deriv]
  by_contra! ez
  have dx := grad 1 0
  have dy := grad 0 1
  rw [ez.1] at dx
  rw [ez.2] at dy
  have eb : B x y = 2*D x := by linarith
  have ec : C y = 2*A x y := by linarith
  have pos (i : Fin 3) : 0 < 2*x i^2+y i^2 := by nlinarith only [unit i,sq_nonneg (x i)]
  have e := gradient_norm x y
  rw [eb,ec] at e
  nlinarith only [e,mul_pos (mul_pos (pos 0) (pos 1)) (pos 2)]

end MaxwellCusp.Spatial

namespace MaxwellCusp.Spatial

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def cubicNull (l r x : Triple) :=
  ∑ i, l i*(15*x i^3-9*x i)/r i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def cubicMixed (l r x y : Triple) :=
  ∑ i, l i*(15*x i^2*y i-3*y i)/r i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def quarticNull (l r x : Triple) :=
  ∑ i, l i*(105*x i^4-90*x i^2+9)/r i^2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem scaled_jets (l r x y : Triple) (κ : ℝ) (hr : ∀ i, r i ≠ 0)
    (unit : ∀ i, x i^2+y i^2=1) (scale : ∀ i, r i*K x y i=κ) :
    κ*cubicNull l r x = ∑ i, l i*(K x y i*(6*x i^3-9*x i*y i^2)) ∧
    κ*cubicMixed l r x y = ∑ i, l i*(K x y i*(12*x i^2*y i-3*y i^3)) ∧
    κ^2*quarticNull l r x = ∑ i, l i*((K x y i)^2*(24*x i^4-72*x i^2*y i^2+9*y i^4)) := by
  unfold cubicNull cubicMixed quarticNull
  simp only [Finset.mul_sum]
  refine ⟨Finset.sum_congr rfl ?_,Finset.sum_congr rfl ?_,Finset.sum_congr rfl ?_⟩
  all_goals intro i _; rw [← scale i]; field_simp [hr i]
  · linear_combination 9*l i*K x y i*x i*(unit i)
  · linear_combination 3*l i*K x y i*y i*(unit i)
  · linear_combination l i*(K x y i)^2*(81*x i^2-9*y i^2-9)*(unit i)

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem homogeneous_jets (l r x y : Triple) (κ : ℝ) (hr : ∀ i, r i ≠ 0)
    (unit : ∀ i, x i^2+y i^2=1) (scale : ∀ i, r i*K x y i=κ)
    (sep : ∀ i j, i ≠ j → minor x y i j ≠ 0)
    (xx : ∑ i, l i*x i^2 = 1/3) (xy : ∑ i, l i*x i*y i=0) (yy : ∑ i, l i*y i^2=2/3) :
    κ*cubicNull l r x = 2*(B x y-2*D x) ∧ κ*cubicMixed l r x y = -4*A x y ∧
    κ^2*(quarticNull l r x-3*(cubicMixed l r x y)^2) =
      -2*(12*(A x y)^2-14*A x y*C y-4*(B x y)^2-12*B x y*D x+3*(C y)^2+48*(D x)^2) := by
  let m := 3*minor x y 0 1*minor x y 0 2*minor x y 1 2
  have nm : m ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (sep 0 1 (by decide))) (sep 0 2 (by decide))) (sep 1 2 (by decide))
  have w := weight_identity l x y xx xy yy
  have moments (t : Triple) :
      m*(∑ i, l i*t i) = K x y 0*minor x y 1 2*t 0-K x y 1*minor x y 0 2*t 1+
        K x y 2*minor x y 0 1*t 2 := by
    rw [← w 0,← w 1,← w 2]
    simp [Fin.sum_univ_three,m,minor]
    ring
  obtain ⟨hz,hm,hq⟩ := scaled_jets l r x y κ hr unit scale
  have n : κ*cubicNull l r x = 2*(B x y-2*D x) := by
    apply mul_left_cancel₀ nm
    rw [hz,moments]
    dsimp [m,minor,K,B,D]
    ring
  have v : κ*cubicMixed l r x y = -4*A x y := by
    apply mul_left_cancel₀ nm
    rw [hm,moments]
    dsimp [m,minor,K,A]
    ring
  refine ⟨n,v,?_⟩
  rw [show κ^2*(quarticNull l r x-3*(cubicMixed l r x y)^2) =
    κ^2*quarticNull l r x-3*(κ*cubicMixed l r x y)^2 by ring,v,hq]
  apply mul_left_cancel₀ nm
  rw [mul_sub,moments]
  dsimp [m,minor,K,A,B,C,D]
  ring

end MaxwellCusp.Spatial

namespace MaxwellCusp.Spatial

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def gram (w p q : Triple) := ∑ i, w i*p i*q i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def gramDet (w p q : Triple) :=
  (3*gram w p p-1)*(3*gram w q q-1)-(3*gram w p q)^2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def rot (p q : Triple) (a b : ℝ) : Triple := fun i => a*p i+b*q i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem gram_rot (w p q : Triple) (a b c d : ℝ) :
    gram w (rot p q a b) (rot p q c d) =
      a*c*gram w p p+(a*d+b*c)*gram w p q+b*d*gram w q q := by
  simp [gram,rot,Fin.sum_univ_three]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem gramDet_rotation (w p q : Triple) (a b : ℝ) (unit : a^2+b^2=1) :
    gramDet w (rot p q a b) (rot p q (-b) a) = gramDet w p q := by
  simp only [gramDet,gram_rot]
  linear_combination
    (9*((a^2+b^2)+1)*(gram w p p*gram w q q-(gram w p q)^2)-
      3*(gram w p p+gram w q q))*unit

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem null_vector (A B C : ℝ) (det : A*C-B^2=0) :
    ∃ a b : ℝ, a^2+b^2=1 ∧ A*a+B*b=0 ∧ B*a+C*b=0 := by
  by_cases h : A=0
  · refine ⟨1,0,by norm_num,by simp [h],?_⟩
    simp [h] at det
    simp [det]
  let r := Real.sqrt (A^2+B^2)
  have pos : 0 < A^2+B^2 := by positivity
  have nr : r ≠ 0 := (Real.sqrt_pos.mpr pos).ne'
  have rs : r^2=A^2+B^2 := Real.sq_sqrt pos.le
  refine ⟨-B/r,A/r,?_,?_,?_⟩
  · field_simp [nr]
    linarith
  · field_simp [nr]
    ring
  · field_simp [nr]
    linarith

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exists_null_frame (w p q : Triple)
    (trace : 3*gram w p p+3*gram w q q=3) (det : gramDet w p q=0) :
    ∃ a b : ℝ, a^2+b^2=1 ∧
      gram w (rot p q a b) (rot p q a b)=1/3 ∧
      gram w (rot p q a b) (rot p q (-b) a)=0 ∧
      gram w (rot p q (-b) a) (rot p q (-b) a)=2/3 := by
  obtain ⟨a,b,unit,hx,hy⟩ := null_vector _ _ _ det
  refine ⟨a,b,unit,?_,?_,?_⟩
  all_goals rw [gram_rot]
  · linear_combination (a*hx+b*hy+unit)/3
  · linear_combination (-b*hx+a*hy)/3
  · linear_combination ((a^2+b^2)*trace-a*hx-b*hy+2*unit)/3

end MaxwellCusp.Spatial

namespace MaxwellCusp.Spatial

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def cartDet (l p q : Triple) :=
  gramDet (fun i => l i/(p i^2+q i^2)) p q

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem rot_sq (p q : Triple) (a b : ℝ) (h : a^2+b^2=1) (i : Fin 3) :
    rot p q a b i^2+rot p q (-b) a i^2=p i^2+q i^2 := by
  dsimp [rot]
  linear_combination (p i^2+q i^2)*h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cartDet_rotation (l p q : Triple) (a b : ℝ) (h : a^2+b^2=1) :
    cartDet l (rot p q a b) (rot p q (-b) a)=cartDet l p q := by
  unfold cartDet
  simp only [rot_sq p q a b h]
  exact gramDet_rotation _ p q a b h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cart_lineDet (l d r x y : Triple) (u v t : ℝ) :
    cartDet (fun i => l i+t*d i) (fun i => r i*x i-t*u) (fun i => r i*y i-t*v) =
      lineDet l d r x y u v t := by
  have xx (w a b : ℝ) : w/(a^2+b^2)*a*a=w*a^2/(a^2+b^2) := by ring
  have yy (w a b : ℝ) : w/(a^2+b^2)*b*b=w*b^2/(b^2+a^2) := by rw [add_comm (b^2)]; ring
  have xy (w a b : ℝ) : w/(a^2+b^2)*a*b=w*a*b/(a^2+b^2) := by ring
  simp only [cartDet,gramDet,gram,lineDet,lineXX,lineXY,summand,xx,yy,xy]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unit_moment (l p q : Triple) (r x y : Triple) (a b c : ℝ)
    (eq : ∀ i, p i^2+q i^2=r i^2) (ex : ∀ i, r i*x i=rot p q a b i)
    (ey : ∀ i, r i*y i=rot p q (-b) a i) (nz : ∀ i, r i ≠ 0)
    (he : gram (fun i => l i/(p i^2+q i^2)) (rot p q a b) (rot p q (-b) a)=c) :
    ∑ i, l i*x i*y i=c := by
  rw [← he]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [← ex,← ey,eq]
  field_simp [nz i]

 


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cart_regular (l p q : Triple) (b : ℝ → ℝ → Triple)
    (hl : ∀ i, l i ≠ 0) (hr : ∀ i, 0 < p i^2+q i^2)
    (sep : ∀ i j, i ≠ j → minor p q i j ≠ 0)
    (mass : ∑ i, l i=1) (fx : ∑ i, l i*p i=0) (fy : ∑ i, l i*q i=0)
    (bm : ∀ u v, ∑ i, b u v i=0)
    (bx : ∀ u v, ∑ i, b u v i*p i=u) (by' : ∀ u v, ∑ i, b u v i*q i=v)
    (critical : cartDet l p q=0) :
    ∃ U V : ℝ, deriv (fun t => cartDet (fun i => l i+t*b U V i)
      (fun i => p i-t*U) (fun i => q i-t*V)) 0 ≠ 0 := by
  let w (i : Fin 3) := l i/(p i^2+q i^2)
  have tr : gram w p p + gram w q q = 1 := by
    unfold gram
    rw [← Finset.sum_add_distrib,← mass]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [w]
    field_simp [(hr i).ne']
  obtain ⟨a,c,ac,hxx,hxy,hyy⟩ := exists_null_frame w p q (by linarith) critical
  let r (i : Fin 3) := Real.sqrt (p i^2+q i^2)
  let x (i : Fin 3) := rot p q a c i/r i
  let y (i : Fin 3) := rot p q (-c) a i/r i
  have nr (i : Fin 3) : r i ≠ 0 := (Real.sqrt_pos.mpr (hr i)).ne'
  have sqr (i : Fin 3) : p i^2+q i^2=r i^2 := (Real.sq_sqrt (hr i).le).symm
  have rx (i : Fin 3) : r i*x i=rot p q a c i := by dsimp [x]; field_simp [nr i]
  have ry (i : Fin 3) : r i*y i=rot p q (-c) a i := by dsimp [y]; field_simp [nr i]
  have unit (i : Fin 3) : x i^2+y i^2=1 := by
    dsimp [x,y]
    field_simp [nr i]
    linarith only [rot_sq p q a c ac i,sqr i]
  have sep' (i j : Fin 3) (hne : i ≠ j) : minor x y i j ≠ 0 := by
    intro e
    apply sep i j hne
    dsimp [minor,x,y,rot] at e ⊢
    field_simp [nr i,nr j] at e
    linear_combination e-(p i*q j-q i*p j)*ac
  have square (z f : Triple) (hf : ∀ i, r i*z i=f i) :
      ∑ i, l i*z i^2=gram w f f := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [w]
    rw [← hf,sqr]
    field_simp [nr i]
  have xx := (square x _ rx).trans hxx
  have yy := (square y _ ry).trans hyy
  have xy := unit_moment l p q r x y a c _ sqr rx ry nr hxy
  have balance (g z : Triple) (e f U V : ℝ) (hz : ∀ i, r i*z i=rot p q e f i)
      (hp : ∑ i, g i*p i=U) (hq : ∑ i, g i*q i=V) :
      ∑ i, g i*r i*z i=e*U+f*V := by
    simp only [Fin.sum_univ_three,mul_assoc,hz,rot] at hp hq ⊢
    linear_combination e*hp+f*hq
  let vel (u v : ℝ) := b (a*u-c*v) (c*u+a*v)
  have Xv (u v : ℝ) : ∑ i, vel u v i*r i*x i=u := by
    rw [balance _ _ _ _ _ _ rx (bx ..) (by' ..)]
    linear_combination u*ac
  have Yv (u v : ℝ) : ∑ i, vel u v i*r i*y i=v := by
    rw [balance _ _ _ _ _ _ ry (bx ..) (by' ..)]
    linear_combination v*ac
  have forceX := balance l x a c 0 0 rx fx fy
  have forceY := balance l y (-c) a 0 0 ry fx fy
  have reg := regular_in_null_frame l r x y vel unit hl nr sep' xx xy yy
    (by simpa using forceX) (by simpa using forceY) (fun u v => bm _ _) Xv Yv
  have move (u v : ℝ) (h : deriv (lineDet l (vel u v) r x y u v) 0 ≠ 0) :
      ∃ U V : ℝ, deriv (fun t => cartDet (fun i => l i+t*b U V i)
        (fun i => p i-t*U) (fun i => q i-t*V)) 0 ≠ 0 := by
    refine ⟨a*u-c*v,c*u+a*v,?_⟩
    convert! h using 2
    funext t
    rw [← cartDet_rotation _ _ _ a c ac,← cart_lineDet]
    congr 1
    · funext i
      dsimp [rot]
      rw [rx]
      dsimp [rot]
      linear_combination -t*u*ac
    · funext i
      dsimp [rot]
      rw [ry]
      dsimp [rot]
      linear_combination -t*v*ac
  exact reg.elim (move 1 0) (move 0 1)

end MaxwellCusp.Spatial

namespace MaxwellCusp.Spatial

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def siteDx (s x : ℝ) : Triple := ![-x,1-x,s-x]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def siteDy (h y : ℝ) : Triple := ![-y,-y,h-y]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def bary (s h x y : ℝ) : Triple := ![1-x+(s-1)*y/h,x-s*y/h,y/h]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def normalizedDet (s h : ℝ) (z : ℝ × ℝ) :=
  cartDet (bary s h z.1 z.2) (siteDx s z.1) (siteDy h z.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem normalized_gradient (s h x y : ℝ) (hh : h ≠ 0)
    (hl : ∀ i, bary s h x y i ≠ 0) (critical : normalizedDet s h (x,y)=0) :
    fderiv ℝ (normalizedDet s h) (x,y) ≠ 0 := by
  let l := bary s h x y
  let p := siteDx s x
  let q := siteDy h y
  let b (u v : ℝ) : Triple := ![-u+(s-1)*v/h,u-s*v/h,v/h]
  have sep (i j : Fin 3) (ne : i ≠ j) : minor p q i j ≠ 0 := by
    have h0 : minor p q 1 2 = h*l 0 := by
      simp [p,q,l,minor,siteDx,siteDy,bary]; field_simp; ring
    have h1 : minor p q 2 0 = h*l 1 := by
      simp [p,q,l,minor,siteDx,siteDy,bary]; field_simp; ring
    have h2 : minor p q 0 1 = h*l 2 := by
      simp [p,q,l,minor,siteDx,siteDy,bary]; field_simp; ring
    have rev (i j : Fin 3) : minor p q i j= -minor p q j i := by unfold minor; ring
    have n0 := mul_ne_zero hh (hl 0)
    have n1 := mul_ne_zero hh (hl 1)
    have n2 := mul_ne_zero hh (hl 2)
    fin_cases i <;> fin_cases j <;> first
      | contradiction
      | exact h0.trans_ne n0
      | exact h1.trans_ne n1
      | exact h2.trans_ne n2
      | exact (rev _ _).trans_ne (neg_ne_zero.mpr (h0.trans_ne n0))
      | exact (rev _ _).trans_ne (neg_ne_zero.mpr (h1.trans_ne n1))
      | exact (rev _ _).trans_ne (neg_ne_zero.mpr (h2.trans_ne n2))
  have hr (i : Fin 3) : 0 < p i^2+q i^2 := by
    by_contra! e
    have a : p i=0 := by nlinarith [sq_nonneg (q i)]
    have c : q i=0 := by nlinarith [sq_nonneg (p i)]
    exact sep i (i+1) (by fin_cases i <;> decide) (by simp [minor,a,c])
  obtain ⟨u,v,ne⟩ := cart_regular l p q b hl hr sep (by
    simp [l,bary,Fin.sum_univ_three]; field_simp; ring) (by
    simp [l,p,bary,siteDx,Fin.sum_univ_three]; field_simp; ring) (by
    simp [l,q,bary,siteDy,Fin.sum_univ_three]; field_simp; ring) (by
    intro u v; simp [b,Fin.sum_univ_three]; field_simp; ring) (by
    intro u v; simp [b,p,siteDx,Fin.sum_univ_three]; field_simp; ring) (by
    intro u v; simp [b,q,siteDy,Fin.sum_univ_three]; field_simp; ring) critical
  have path (t : ℝ) : normalizedDet s h (x+t*u,y+t*v) =
      cartDet (fun i => l i+t*b u v i) (fun i => p i-t*u) (fun i => q i-t*v) := by
    unfold normalizedDet
    congr 1
    · funext i
      fin_cases i <;> dsimp [l,b,bary] <;> ring
    · funext i
      fin_cases i <;> dsimp [p,siteDx] <;> ring
    · funext i
      fin_cases i <;> dsimp [q,siteDy] <;> ring
  have diff : DifferentiableAt ℝ (normalizedDet s h) (x,y) := by
    have radius (i : Fin 3) : siteDx s x i^2+siteDy h y i^2 ≠ 0 := (hr i).ne'
    have d1 (i : Fin 3) : DifferentiableAt ℝ (fun z : ℝ × ℝ => siteDx s z.1 i) (x,y) := by
      fin_cases i <;> dsimp [siteDx] <;> fun_prop
    have d2 (i : Fin 3) : DifferentiableAt ℝ (fun z : ℝ × ℝ => siteDy h z.2 i) (x,y) := by
      fin_cases i <;> dsimp [siteDy] <;> fun_prop
    have dl (i : Fin 3) : DifferentiableAt ℝ (fun z : ℝ × ℝ => bary s h z.1 z.2 i) (x,y) := by
      fin_cases i <;> dsimp [bary] <;> fun_prop
    unfold normalizedDet cartDet gramDet gram
    fun_prop (disch := exact radius _)
  have line (a w : ℝ) : HasDerivAt (fun t : ℝ => a+t*w) w 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const w).const_add a)
  have der := diff.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ)
    ((line x u).prodMk (line y v)) (by simp)
  intro zero
  apply ne
  have e := der.deriv
  change deriv (fun t => normalizedDet s h (x+t*u,y+t*v)) 0 = _ at e
  simpa only [path,zero,zero_apply] using e

end MaxwellCusp.Spatial

namespace MaxwellCusp.Spatial

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def chartHessian (s h x y : ℝ) :=
  let l := bary s h x y
  let r : Triple := ![x^2+y^2,(x-1)^2+y^2,(x-s)^2+(y-h)^2]
  let u : Triple := ![x,x-1,x-s]
  let v : Triple := ![y,y,y-h]
  (3*(∑ i, (l i/r i)*u i^2)-1)*(3*(∑ i, (l i/r i)*v i^2)-1)-
    (3*∑ i, (l i/r i)*u i*v i)^2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem chartHessian_eq (s h x y : ℝ) : chartHessian s h x y=normalizedDet s h (x,y) := by
  let u : Triple := ![x,x-1,x-s]
  let v : Triple := ![y,y,y-h]
  let r : Triple := ![x^2+y^2,(x-1)^2+y^2,(x-s)^2+(y-h)^2]
  have dx : siteDx s x = fun i => -u i := by funext i; fin_cases i <;> dsimp [siteDx,u] <;> ring
  have dy : siteDy h y = fun i => -v i := by
    funext i
    fin_cases i <;> dsimp [siteDy,v]
    ring
  have radius (i : Fin 3) : u i^2+v i^2=r i := by fin_cases i <;> rfl
  unfold normalizedDet cartDet gramDet gram
  rw [dx,dy]
  simp only [even_two.neg_pow,radius,mul_neg,neg_mul,neg_neg]
  simp only [chartHessian,pow_two,mul_assoc,u,v,r]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem chart_gradient (s h x y : ℝ) (hh : h ≠ 0) (hl : ∀ i, bary s h x y i ≠ 0)
    (critical : chartHessian s h x y=0) :
    fderiv ℝ (fun p : ℝ × ℝ => chartHessian s h p.1 p.2) (x,y) ≠ 0 := by
  simpa only [chartHessian_eq] using normalized_gradient s h x y hh hl
    ((chartHessian_eq s h x y).symm.trans critical)

end MaxwellCusp.Spatial

namespace MaxwellCusp.Spatial

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cusp_quartic_negative (l r x y : Triple) (κ : ℝ) (hr : ∀ i, r i ≠ 0)
    (unit : ∀ i, x i^2+y i^2=1) (scale : ∀ i, r i*K x y i=κ)
    (sep : ∀ i j, i ≠ j → minor x y i j ≠ 0)
    (xx : ∑ i, l i*x i^2 = 1/3) (xy : ∑ i, l i*x i*y i=0) (yy : ∑ i, l i*y i^2=2/3)
    (cusp : cubicNull l r x=0) :
    quarticNull l r x-3*(cubicMixed l r x y)^2 < 0 := by
  obtain ⟨g,_,q⟩ := homogeneous_jets l r x y κ hr unit scale sep xx xy yy
  rw [cusp,mul_zero] at g
  have eb : B x y=2*D x := by linarith
  have pos (i : Fin 3) : 0 < 2*x i^2+y i^2 := by nlinarith only [unit i,sq_nonneg (x i)]
  have G := gradient_norm x y
  rw [eb] at G
  have strict : 0 < (C y-2*A x y)^2 := by
    nlinarith only [G,mul_pos (mul_pos (pos 0) (pos 1)) (pos 2)]
  have newton : 3*A x y*C y ≤ (B x y)^2 := by
    dsimp [A,B,C]
    nlinarith only [sq_nonneg (y 0*y 1*x 2-y 0*x 1*y 2),
      sq_nonneg (y 0*y 1*x 2-x 0*y 1*y 2),sq_nonneg (y 0*x 1*y 2-x 0*y 1*y 2)]
  rw [eb] at newton q
  have nq : κ^2*(quarticNull l r x-3*(cubicMixed l r x y)^2) < 0 := by
    nlinarith only [q,newton,strict,sq_nonneg (D x)]
  exact neg_of_mul_neg_right nq (sq_nonneg κ)

end MaxwellCusp.Spatial

namespace MaxwellCusp.Spatial

open scoped ContDiff

end MaxwellCusp.Spatial

end

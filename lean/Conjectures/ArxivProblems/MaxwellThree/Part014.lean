import Conjectures.ArxivProblems.MaxwellThree.Part013

section

noncomputable section

namespace MaxwellCausticExtremum.Equilateral

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def radius (x y : ℝ) := 3*x^2+y^2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def left (x y : ℝ) := radius (x-1) (y-1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def right (x y : ℝ) := radius (x-1) (y+1)

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def normal (x y : ℝ) : Prop :=
  (3*x+y-radius x y)*right x y = (3*x-y-radius x y)*left x y ∧
  9*((x+y)*(x-y)^2*right x y+(x-y)*(x+y)^2*left x y) =
    2*radius x y*left x y*right x y

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem normal_iff (x y : ℝ) (hr : 0 < radius x y) (hl : 0 < left x y) (hv : 0 < right x y) :
    normal x y ↔ (y = 0 ∧ 3*x^2-9*x+4=0) ∨ (radius x y=4 ∧ 3*x+1=0) := by
  let t := 9*((x+y)*(x-y)^2*right x y+(x-y)*(x+y)^2*left x y) -
    2*radius x y*left x y*right x y
  have r : (3*x+y-radius x y)*right x y - (3*x-y-radius x y)*left x y =
      2*y*(4-radius x y) := by unfold left right radius; ring
  have off (h : radius x y=4) : t = 4*(3*x+1)*left x y*right x y := by
    dsimp [t,left,right,radius] at *
    linear_combination -2*(9*x^4-27*x^3+6*x^2*y^2+24*x^2+3*x*y^2+y^4-8*y^2-8)*h
  have axis (h : y=0) : t = -2*radius x y*left x y*(3*x^2-9*x+4) := by
    subst y
    dsimp [t,left,right,radius]
    ring
  unfold normal
  rw [← sub_eq_zero, r]
  constructor
  · rintro ⟨h₁,h₂⟩
    have ht : t=0 := sub_eq_zero.mpr h₂
    rcases mul_eq_zero.mp h₁ with h|h
    · have hy : y=0 := by linarith
      rw [axis hy] at ht
      exact Or.inl ⟨hy,(mul_eq_zero.mp ht).resolve_left (by positivity)⟩
    · have hh : radius x y=4 := by linarith
      rw [off hh] at ht
      have hh' := (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hv.ne')).resolve_right hl.ne'
      exact Or.inr ⟨hh,by linarith⟩
  · rintro (⟨hy,h⟩|⟨hr',h⟩)
    · refine ⟨by rw [hy]; ring,sub_eq_zero.mp ?_⟩
      change t=0
      rw [axis hy,h,mul_zero]
    · refine ⟨by rw [hr']; ring,sub_eq_zero.mp ?_⟩
      change t=0
      rw [off hr',h]
      ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem four_points (x y : ℝ) (hr : 0 < radius x y) (hl : 0 < left x y)
    (hv : 0 < right x y) :
    normal x y ↔
      (y=0 ∧ (x=(9-Real.sqrt 33)/6 ∨ x=(9+Real.sqrt 33)/6)) ∨
      (x= -(1/3 : ℝ) ∧ (y= -(Real.sqrt (11/3)) ∨ y=Real.sqrt (11/3))) := by
  rw [normal_iff x y hr hl hv]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 33 by norm_num)
  have ht := Real.sq_sqrt (show (0:ℝ) ≤ 11/3 by norm_num)
  have ax : 3*x^2-9*x+4=0 ↔ x=(9-Real.sqrt 33)/6 ∨ x=(9+Real.sqrt 33)/6 := by
    constructor
    · intro h
      have h' : (6*x-9+Real.sqrt 33)*(6*x-9-Real.sqrt 33)=0 := by nlinarith
      rcases mul_eq_zero.mp h' with ha|ha
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (rfl|rfl) <;> nlinarith
  rw [ax]
  apply or_congr_right
  unfold radius
  constructor
  · rintro ⟨h,k⟩
    have hx : x= -(1/3 : ℝ) := by linarith
    subst x
    have hz : (y+Real.sqrt (11/3))*(y-Real.sqrt (11/3))=0 := by nlinarith
    rcases mul_eq_zero.mp hz with h|h
    · exact ⟨rfl,Or.inl (by linarith)⟩
    · exact ⟨rfl,Or.inr (by linarith)⟩
  · rintro ⟨rfl,h|h⟩ <;> subst y <;> constructor <;> nlinarith

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def weights (x y : ℝ) : Fin 3 → ℝ := ![1-x,(x+y)/2,(x-y)/2]

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def H (x y : ℝ) (u v : ℝ × ℝ) : ℝ :=
  let d : Fin 3 → ℝ × ℝ := ![(x,y),(x-1,y-1),(x-1,y+1)]
  let dot (b c : ℝ × ℝ) := 3*b.1*c.1+b.2*c.2
  3*(∑ i, weights x y i*(dot (d i) u)*(dot (d i) v)/(dot (d i) (d i))) - dot u v

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def angularKernel (x y : ℝ) : Prop :=
  H x y (x,y) (-y,3*x) = 0 ∧ H x y (-y,3*x) (-y,3*x) = 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem angularKernel_iff_normal {x y : ℝ} (hr : radius x y ≠ 0) (hl : left x y ≠ 0)
    (hw : right x y ≠ 0) (hp : x+y ≠ 0) (hm : x-y ≠ 0) :
    angularKernel x y ↔ normal x y := by
  let R := radius x y
  let U := left x y
  let W := right x y
  have nR : R ≠ 0 := hr
  have nU : U ≠ 0 := hl
  have nW : W ≠ 0 := hw
  have calcH (u v : ℝ × ℝ) : H x y u v =
      3*((1-x)*(3*x*u.1+y*u.2)*(3*x*v.1+y*v.2)/R +
        ((x+y)/2)*(3*(x-1)*u.1+(y-1)*u.2)*(3*(x-1)*v.1+(y-1)*v.2)/U +
        ((x-y)/2)*(3*(x-1)*u.1+(y+1)*u.2)*(3*(x-1)*v.1+(y+1)*v.2)/W) -
        (3*u.1*v.1+u.2*v.2) := by
    simp [H,weights,R,U,W,radius,left,right,Fin.sum_univ_three,pow_two,mul_assoc]
  have e1 : H x y (x,y) (-y,3*x) * (2*U*W) =
      9*(x+y)*(x-y)*((3*x+y-R)*W-(3*x-y-R)*U) := by
    rw [calcH]
    dsimp only [Prod.fst,Prod.snd]
    field_simp [nR,nU,nW]
    dsimp [R,radius]
    ring
  have e2 : H x y (-y,3*x) (-y,3*x) * (2*U*W) =
      3*(9*((x+y)*(x-y)^2*W+(x-y)*(x+y)^2*U)-2*R*U*W) := by
    rw [calcH]
    dsimp only [Prod.fst,Prod.snd]
    field_simp [nR,nU,nW]
    dsimp [R,radius]
    ring
  unfold angularKernel normal
  change (_ ∧ _) ↔ ((3*x+y-R)*W=(3*x-y-R)*U ∧ _=2*R*U*W)
  have hn : 2*U*W ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) nU) nW
  have hc : 9*(x+y)*(x-y) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hp) hm
  apply and_congr
  · calc
      _ ↔ H x y (x,y) (-y,3*x)*(2*U*W) = 0 := (mul_eq_zero_iff_right hn).symm
      _ ↔ _ := by rw [e1,mul_eq_zero_iff_left hc,sub_eq_zero]
  · calc
      _ ↔ H x y (-y,3*x) (-y,3*x)*(2*U*W) = 0 := (mul_eq_zero_iff_right hn).symm
      _ ↔ _ := by rw [e2,mul_eq_zero_iff_left (by norm_num : (3:ℝ) ≠ 0),sub_eq_zero]

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def chamber (c : Fin 4) (x y : ℝ) : Prop :=
  match c with
  | 0 => 0 < 1-x ∧ 0 < x+y ∧ 0 < x-y
  | 1 => 1-x < 0 ∧ 0 < x+y ∧ 0 < x-y
  | 2 => 0 < 1-x ∧ x+y < 0 ∧ 0 < x-y
  | 3 => 0 < 1-x ∧ 0 < x+y ∧ x-y < 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def basePoint : Fin 4 → ℝ × ℝ :=
  ![((9-Real.sqrt 33)/6,0),((9+Real.sqrt 33)/6,0),
    (-(1/3),-Real.sqrt (11/3)),(-(1/3),Real.sqrt (11/3))]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem angular_fiber (c : Fin 4) (x y : ℝ) :
    chamber c x y ∧ angularKernel x y ↔ (x,y) = basePoint c := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 33 by norm_num)
  have ht := Real.sq_sqrt (show (0:ℝ) ≤ 11/3 by norm_num)
  have bs := Real.sqrt_nonneg 33
  have bt := Real.sqrt_nonneg (11/3)
  have b1 : 3 < Real.sqrt 33 := by nlinarith
  have b2 : Real.sqrt 33 < 9 := by nlinarith
  have b3 : 1/3 < Real.sqrt (11/3) := by nlinarith
  have classify (hc : chamber c x y) : angularKernel x y ↔
      (y=0 ∧ (x=(9-Real.sqrt 33)/6 ∨ x=(9+Real.sqrt 33)/6)) ∨
      (x= -(1/3 : ℝ) ∧ (y= -(Real.sqrt (11/3)) ∨ y=Real.sqrt (11/3))) := by
    have nz : 1-x ≠ 0 ∧ x+y ≠ 0 ∧ x-y ≠ 0 := by
      fin_cases c <;> simp [chamber] at hc <;> grind
    have hr : 0 < radius x y := by
      unfold radius
      by_contra! h
      have : x = 0 := by nlinarith [sq_nonneg y]
      have : y = 0 := by nlinarith [sq_nonneg x]
      grind
    have xx : x-1 ≠ 0 := by grind
    have lu : 0 < left x y := by dsimp [left,radius]; positivity
    have rv : 0 < right x y := by dsimp [right,radius]; positivity
    rw [angularKernel_iff_normal hr.ne' lu.ne' rv.ne' nz.2.1 nz.2.2,four_points x y hr lu rv]
  constructor
  · rintro ⟨hc,hk⟩
    rcases (classify hc).mp hk with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;>
      fin_cases c <;> norm_num [chamber,basePoint] at * <;> linarith
  · intro he
    have ex : x = (basePoint c).1 := congrArg Prod.fst he
    have ey : y = (basePoint c).2 := congrArg Prod.snd he
    subst x
    subst y
    have hc : chamber c (basePoint c).1 (basePoint c).2 := by
      fin_cases c <;> refine ⟨?_,?_,?_⟩ <;> dsimp [basePoint] <;> linarith
    refine ⟨hc,(classify hc).mpr ?_⟩
    fin_cases c <;> first
      | exact Or.inl ⟨rfl,Or.inl rfl⟩
      | exact Or.inl ⟨rfl,Or.inr rfl⟩
      | exact Or.inr ⟨rfl,Or.inl rfl⟩
      | exact Or.inr ⟨rfl,Or.inr rfl⟩

end MaxwellCausticExtremum.Equilateral

namespace MaxwellCausticExtremum.Equilateral

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def outerLog (p : ℝ × ℝ) : ℝ :=
  Real.log (p.1-p.2) - Real.log (p.1+p.2) +
    (3/2)*(Real.log (right p.1 p.2)-Real.log (left p.1 p.2))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem outerLog_fderiv (x y : ℝ) (u : ℝ × ℝ) (hp : x+y ≠ 0) (hm : x-y ≠ 0)
    (hU : left x y ≠ 0) (hW : right x y ≠ 0) :
    fderiv ℝ outerLog (x,y) u =
      (u.1-u.2)/(x-y) - (u.1+u.2)/(x+y) +
       3*((3*(x-1)*u.1+(y+1)*u.2)/right x y-(3*(x-1)*u.1+(y-1)*u.2)/left x y) := by
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (x,y))
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (x,y))
  have dX := (((dx.sub_const 1).pow 2).const_mul 3)
  have dU := dX.add ((dy.sub_const 1).pow 2)
  have dW := dX.add ((dy.add_const 1).pow 2)
  have df := (((dx.sub dy).log hm).sub ((dx.add dy).log hp)).add
    (((dW.log hW).sub (dU.log hU)).const_mul (3/2:ℝ))
  have eq := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L u) df.fderiv
  change fderiv ℝ outerLog (x,y) u = _ at eq
  rw [eq]
  simp [right,left,radius,div_eq_mul_inv]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem angular_derivative (x y : ℝ) (u : ℝ × ℝ) (hp : x+y ≠ 0) (hm : x-y ≠ 0)
    (hU : left x y ≠ 0) (hW : right x y ≠ 0) :
    H x y (-y,3*x) u = ((3:ℝ)/2)*(x+y)*(x-y)*fderiv ℝ outerLog (x,y) u := by
  rw [outerLog_fderiv x y u hp hm hU hW]
  simp only [H,weights,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two]
  change 3*((1-x)*(3*x*(-y)+y*(3*x))*(3*x*u.1+y*u.2)/(3*x*x+y*y) +
    ((x+y)/2)*(3*(x-1)*(-y)+(y-1)*(3*x))*(3*(x-1)*u.1+(y-1)*u.2)/
      (3*(x-1)*(x-1)+(y-1)*(y-1)) +
    ((x-y)/2)*(3*(x-1)*(-y)+(y+1)*(3*x))*(3*(x-1)*u.1+(y+1)*u.2)/
      (3*(x-1)*(x-1)+(y+1)*(y+1))) - (3*(-y)*u.1+(3*x)*u.2) = _
  simp only [radius,left,right,pow_two,mul_assoc] at *
  field_simp [hU,hW,hp,hm]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem outerLog_critical_iff (x y : ℝ) (hp : x+y ≠ 0) (hm : x-y ≠ 0)
    (hR : radius x y ≠ 0) (hU : left x y ≠ 0) (hW : right x y ≠ 0) :
    fderiv ℝ outerLog (x,y) = 0 ↔ angularKernel x y := by
  let D := fderiv ℝ outerLog (x,y)
  have q := angular_derivative x y
  have hs (a b : ℝ × ℝ) : H x y a b = H x y b a := by
    dsimp [H]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    · ring
  have k : (3/2:ℝ)*(x+y)*(x-y) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hp) hm
  unfold angularKernel
  rw [hs (x,y) (-y,3*x),q (x,y) hp hm hU hW,q (-y,3*x) hp hm hU hW,
    mul_eq_zero_iff_left k,mul_eq_zero_iff_left k]
  constructor
  · rintro he
    simp [he]
  · rintro ⟨da,db⟩
    change D = 0
    apply ContinuousLinearMap.ext
    intro u
    have de : u = ((3*x*u.1+y*u.2)/radius x y) • (x,y) +
        ((x*u.2-y*u.1)/radius x y) • (-y,3*x) := by
      apply Prod.ext <;> simp [radius] at hR ⊢ <;> field_simp [hR] <;> ring
    change D u = 0
    rw [de,map_add,map_smul,map_smul,(show D (x,y) = 0 from da),(show D (-y,3*x) = 0 from db)]
    simp

end MaxwellCausticExtremum.Equilateral

end
end

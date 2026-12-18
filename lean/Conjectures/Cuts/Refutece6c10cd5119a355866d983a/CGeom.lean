import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.CNorm

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672.C150

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
def slice (a r u v w : ℤ) := 3*r^2*u + 3*a*r*v + a^2*w

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
def X (a r U V W : ℤ) := a^2*U + 45*r^2*V + 15*a*r*W
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
def Y (a r U V W : ℤ) := a*r*U + a^2*V + 15*r^2*W
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
def Z (a r U V W : ℤ) := 3*r^2*U + 3*a*r*V + a^2*W

variable {a r c h D u v w : ℤ}

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma make_lattice (a : ℤ) (co : IsCoprime D (3*r^2*h)) :
    ∃ s l : ℤ, ∀ i j k : ℤ, D ∣ slice a r (h*(D*i-s*j-l*k)) (h*j) k := by
  obtain ⟨p,q,pq⟩ := co
  refine ⟨q*(3*a*r*h),q*a^2,fun i j k => ⟨3*r^2*h*i+p*(3*a*r*h*j+a^2*k),?_⟩⟩
  unfold slice
  linear_combination -(3*a*r*h*j+a^2*k)*pq

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma good_dvd (co : IsCoprime D (3*r^2*h)) (eq : a^3-45*r^3=(h^2*D)^2)
    (sv : D ∣ slice a r u v w) :
    let U := u^2+30*v*w
    let V := 2*u*v+5*w^2
    let W := 2*u*w+3*v^2
    D^2 ∣ X a r U V W ∧ D^2 ∣ Y a r U V W ∧ D^2 ∣ Z a r U V W := by
  intro U V W
  have co3 := co.of_mul_right_left.of_mul_right_left
  have cor : IsCoprime D r := by
    have m := co.of_mul_right_left.of_mul_right_right
    rw [sq] at m
    exact m.of_mul_right_left
  have dv : D^2 ∣ a^3-45*r^3 := by rw [eq,mul_pow];exact dvd_mul_left _ _
  have z : D^2 ∣ Z a r U V W := by
    apply (IsCoprime.pow_left co.of_mul_right_left).dvd_of_dvd_mul_left
    rw [show 3*r^2*Z a r U V W =
        (slice a r u v w)^2-(a^3-45*r^3)*(a*w^2+6*r*v*w) by
      dsimp only [Z,slice,U,V,W];ring]
    exact dvd_sub (pow_dvd_pow_of_dvd sv 2) (dvd_mul_of_dvd_left dv _)
  have y : D^2 ∣ Y a r U V W := by
    apply (co3.mul_right cor).pow_left.dvd_of_dvd_mul_left
    rw [show 3*r*Y a r U V W = a*Z a r U V W-(a^3-45*r^3)*W by unfold Y Z;ring]
    exact dvd_sub (dvd_mul_of_dvd_right z _) (dvd_mul_of_dvd_left dv _)
  have x : D^2 ∣ X a r U V W := by
    apply cor.pow_left.dvd_of_dvd_mul_left
    rw [show r*X a r U V W = a*Y a r U V W-(a^3-45*r^3)*V by unfold X Y;ring]
    exact dvd_sub (dvd_mul_of_dvd_right y _) (dvd_mul_of_dvd_left dv _)
  exact ⟨x,y,z⟩

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma five_dvd (bad : h=1 ∨ (h=5 ∧ 25 ∣ a ∧ 5 ∣ r))
    (hu : h ∣ u) (hv : h ∣ v) (w : ℤ) :
    let U := u^2+30*v*w
    let V := 2*u*v+5*w^2
    let W := 2*u*w+3*v^2
    (h^2)^2 ∣ X a r U V W ∧ (h^2)^2 ∣ Y a r U V W ∧ (h^2)^2 ∣ Z a r U V W := by
  rcases bad with rfl|⟨rfl,⟨c,rfl⟩,⟨b,rfl⟩⟩
  · simp
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨j,rfl⟩ := hv
  let A := i^2+6*j*w
  let B := 10*i*j+w^2
  let C := 2*i*w+15*j^2
  refine ⟨⟨25*c^2*A+9*b^2*B+15*c*b*C,?_⟩,⟨5*c*b*A+5*c^2*B+3*b^2*C,?_⟩,
    ⟨3*b^2*A+3*c*b*B+5*c^2*C,?_⟩⟩ <;> dsimp only [X,Y,Z,A,B,C] <;> ring

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
theorem quotient_exists (bad : h=1 ∨ (h=5 ∧ 25 ∣ a ∧ 5 ∣ r))
    (co : IsCoprime D (3*r^2*h)) (eq : a^3-45*r^3=(h^2*D)^2)
    (ne : h^2*D ≠ 0) (hu : h ∣ u) (hv : h ∣ v) (sv : D ∣ slice a r u v w) :
    ∃ x y z : ℤ, Rel a r u v w x y z := by
  have join {p : ℤ} (e : D^2 ∣ p) (f : (h^2)^2 ∣ p) : (h^2*D)^2 ∣ p := by
    rw [mul_pow]
    exact co.of_mul_right_right.symm.pow_left.pow_left.pow_right.mul_dvd f e
  obtain ⟨ex,ey,ez⟩ := good_dvd co eq sv
  obtain ⟨fx,fy,fz⟩ := five_dvd bad hu hv w
  obtain ⟨x,xx⟩ := join ex fx
  obtain ⟨y,yy⟩ := join ey fy
  obtain ⟨z,zz⟩ := join ez fz
  unfold X at xx
  unfold Y at yy
  unfold Z at zz
  refine ⟨x,y,z,?_,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 ne)
    linear_combination -a*xx+15*r*zz+(u^2+30*v*w)*eq
  · apply mul_left_cancel₀ (pow_ne_zero 2 ne)
    linear_combination -a*yy+r*xx+(2*u*v+5*w^2)*eq
  · apply mul_left_cancel₀ (pow_ne_zero 2 ne)
    linear_combination -a*zz+3*r*yy+(2*u*w+3*v^2)*eq
end Next672.C150
end

end

section

noncomputable section
namespace Next672.C150
open scoped Matrix

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
def lin (t f : ℝ) (x y z : ℤ) : ℝ := x+t*y+f*z
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
def pair (t f : ℝ) (x y z : ℤ) : ℝ :=
  ((2*x-t*y-f*z)^2 + 3*(t*y-f*z)^2)/4

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma roots_exist :
    ∃ t f : ℝ, 3.556<t ∧ t<3.557 ∧ 4.217<f ∧ f<4.218 ∧
      t^3=45 ∧ t^2=3*f ∧ f^2=5*t ∧ t*f=15 := by
  obtain ⟨t,h,ht⟩ := intermediate_value_Icc (f:=fun x : ℝ => x^3)
    (by norm_num : (3.55689:ℝ)≤3.55690) ((continuous_id.pow 3).continuousOn)
    (by norm_num : (45:ℝ) ∈ Set.Icc ((3.55689:ℝ)^3) (3.55690^3))
  obtain ⟨a,b⟩ := h
  change t^3=45 at ht
  refine ⟨t,t^2/3,by linarith,by linarith,by nlinarith,by nlinarith,ht,by ring,?_,?_⟩
  · linear_combination t/9 * ht
  · linear_combination ht/3

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
def Tiny (t f a r : ℝ) (u v w : ℤ) : Prop :=
  (u≠0 ∨ v≠0 ∨ w≠0) ∧
  (lin t f u v w)^2 ≤ 9*(a-r*t) ∧
  (pair t f u v w)^2 ≤ 27^2*(a^2+a*r*t+(r*t)^2)

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma box_point {h D : ℤ} {t f α β : ℝ}
    (tprod : t*f=15) (oh : h≠0) (od : D≠0)
    (pa : 0<α) (pb : 0<β) (ef : α*β=((h:ℝ)^2*D)^2) (s l : ℤ) :
    ∃ i j k : ℤ, let u := h*(D*i-s*j-l*k); let v:=h*j
      (u≠0 ∨ v≠0 ∨ k≠0) ∧ (lin t f u v k)^2 ≤ 9*α ∧ (pair t f u v k)^2 ≤ 27^2*β := by
  let H : Mat := !![1,t,f; 2,-t,-f; 0,t,-f]
  let B : Mat := !![(h:ℝ)*D,-(h:ℝ)*s,-(h:ℝ)*l; 0,h,0; 0,0,1]
  let R := Real.sqrt α
  let T := Real.sqrt (Real.sqrt β)
  have rp : 0<R := Real.sqrt_pos.mpr pa
  have tp : 0<T := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr pb)
  have et : T^2=Real.sqrt β := Real.sq_sqrt (by positivity)
  have ert : R*T^2=|((h:ℝ)^2*D)| := by
    rw [et,show R=Real.sqrt α from rfl,←Real.sqrt_mul pa.le,ef,Real.sqrt_sq_eq_abs]
  let r : V := ![3*R,36/5*T,21/5*T]
  have pr (a : Fin 3) : 0< r a := by fin_cases a <;> simp [r] <;> positivity
  have det : (H*B).det=90*((h:ℝ)^2*D) := by
    rw [Matrix.det_mul]
    simp [H,B,Matrix.det_fin_three]
    linear_combination 6*(h:ℝ)^2*D * tprod
  have ne : (H*B).det≠0 := by
    rw [det]
    exact mul_ne_zero (by norm_num)
      (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast oh)) (by exact_mod_cast od))
  have sm : |(H*B).det| < ∏ i, r i := by
    rw [det,abs_mul,←ert,Fin.prod_univ_succ]
    simp [r,Fin.prod_univ_succ]
    nlinarith [mul_pos rp (sq_pos_of_pos tp)]
  obtain ⟨z,hz,b⟩ := small_vec _ _ pr ne sm
  let i := z 0
  let j := z 1
  let k := z 2
  let u := h*(D*i-s*j-l*k)
  let v := h*j
  have ev : B *ᵥ (fun m => (z m:ℝ)) = ![(u:ℝ),(v:ℝ),(k:ℝ)] := by
    funext m
    fin_cases m <;> simp [B,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,u,v,i,j,k] <;> ring
  simp_rw [←Matrix.mulVec_mulVec,ev] at b
  have h0 : |lin t f u v k| ≤ 3*R := by
    simpa [lin,H,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,r,add_assoc] using b 0
  have h1 : |2*(u:ℝ)-t*v-f*k| ≤ 36/5*T := by
    simpa [H,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,r,sub_eq_add_neg,add_assoc] using b 1
  have h2 : |t*v-f*k| ≤ 21/5*T := by
    simpa [H,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,r,sub_eq_add_neg] using b 2
  refine ⟨i,j,k,?_,?_,?_⟩
  · change u≠0 ∨ v≠0 ∨ k≠0
    by_contra! e
    have je : j=0 := (mul_eq_zero.mp e.2.1).resolve_left oh
    have ie : i=0 := by
      have se := (mul_eq_zero.mp e.1).resolve_left oh
      rw [je,e.2.2,mul_zero,mul_zero,sub_zero,sub_zero] at se
      exact (mul_eq_zero.mp se).resolve_left od
    apply hz
    funext m
    fin_cases m
    · exact ie
    · exact je
    · exact e.2.2
  · change (lin t f u v k)^2 ≤ 9*α
    have hg := pow_le_pow_left₀ (abs_nonneg _) h0 2
    rwa [sq_abs,mul_pow,show R^2=α from Real.sq_sqrt pa.le,show (3:ℝ)^2=9 by norm_num] at hg
  · change (pair t f u v k)^2 ≤ 27^2*β
    have hg := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hh := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at hg hh
    have z1 : 0≤pair t f u v k := by unfold pair;positivity
    have z2 : pair t f u v k ≤ 27*T^2 := by unfold pair;nlinarith [sq_nonneg T]
    have res := pow_le_pow_left₀ z1 z2 2
    rwa [mul_pow,et,Real.sq_sqrt pb.le] at res

end Next672.C150
end

end

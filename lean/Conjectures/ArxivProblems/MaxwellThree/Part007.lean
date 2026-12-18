import Conjectures.ArxivProblems.MaxwellThree.Part006

section

noncomputable section

namespace MaxwellCausticExtremum.Chart

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
abbrev Plane := ℝ × ℝ
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
abbrev Triple := Fin 3 → ℝ

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def normalEquations (s h : ℝ) (c : Triple) (z : Plane) : Plane :=
  (∑ i, c i*logVelocity s h z.1 z.2 1 0 i, ∑ i, c i*logVelocity s h z.1 z.2 0 1 i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem velocity_linear (s h x y u v : ℝ) (i : Fin 3) :
    logVelocity s h x y u v i =
      u*logVelocity s h x y 1 0 i+v*logVelocity s h x y 0 1 i := by
  fin_cases i <;> dsimp [logVelocity,coordVelocity] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem normalEquations_apply (s h : ℝ) (c : Triple) (z : Plane) (u v : ℝ) :
    u*(normalEquations s h c z).1+v*(normalEquations s h c z).2 =
      ∑ i, c i*logVelocity s h z.1 z.2 u v i := by
  unfold normalEquations
  simp only [Fin.sum_univ_three]
  rw [velocity_linear s h z.1 z.2 u v 0,velocity_linear s h z.1 z.2 u v 1,
    velocity_linear s h z.1 z.2 u v 2]
  ring

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem normalEquations_zero_iff (s h : ℝ) (c : Triple) (z : Plane)
    (mass : ∑ i, c i=0) (hl : ∀ i, coordinates s h z.1 z.2 i ≠ 0)
    (hr : ∀ i, radii s h z.1 z.2 i ≠ 0) :
    normalEquations s h c z = 0 ↔ ∀ w : Plane,
      c 1*(fderiv ℝ (chargeMap s h) z w).1+c 2*(fderiv ℝ (chargeMap s h) z w).2=0 := by
  have e (u v : ℝ) : c 1*(fderiv ℝ (chargeMap s h) z (u,v)).1+
      c 2*(fderiv ℝ (chargeMap s h) z (u,v)).2 =
        u*(normalEquations s h c z).1+v*(normalEquations s h c z).2 := by
    rw [chargeMap_fderiv s h z.1 z.2 u v hl hr,normalEquations_apply]
    simp only [Fin.sum_univ_three] at mass ⊢
    linear_combination -logVelocity s h z.1 z.2 u v 0*mass
  constructor
  · rintro hz ⟨u,v⟩
    simp [e,hz]
  · intro H
    apply Prod.ext
    · simpa only [e,one_mul,zero_mul,add_zero,Prod.fst_zero] using H (1,0)
    · simpa only [e,one_mul,zero_mul,zero_add,Prod.snd_zero] using H (0,1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def dualVector (s h : ℝ) (c : Triple) (z : Plane) : Plane :=
  let l := coordinates s h z.1 z.2
  (∑ i, c i/l i*coordVelocity s h 1 0 i, ∑ i, c i/l i*coordVelocity s h 0 1 i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bary_test (s h : ℝ) (z : Plane) (hh : h ≠ 0) (i j : Fin 3) :
    (-dx s z.1 j)*coordVelocity s h 1 0 i+(-dy h z.2 j)*coordVelocity s h 0 1 i =
      (if i=j then 1 else 0)-coordinates s h z.1 z.2 i := by
  fin_cases i <;> fin_cases j <;> norm_num [dx,dy,coordVelocity,coordinates] <;>
    field_simp [hh] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem dual_pair (s h : ℝ) (c : Triple) (z : Plane) (hh : h ≠ 0)
    (mass : ∑ i, c i=0) (hl : ∀ i, coordinates s h z.1 z.2 i ≠ 0) (j : Fin 3) :
    c j = coordinates s h z.1 z.2 j*
      ((-dx s z.1 j)*(dualVector s h c z).1+(-dy h z.2 j)*(dualVector s h c z).2) := by
  let l := coordinates s h z.1 z.2
  have eq : (-dx s z.1 j)*(dualVector s h c z).1+(-dy h z.2 j)*(dualVector s h c z).2 =
      ∑ i, ((if i=j then c i/l i else 0)-c i) := by
    unfold dualVector
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (-dx s z.1 j)*(c i/l i*coordVelocity s h 1 0 i)+
        (-dy h z.2 j)*(c i/l i*coordVelocity s h 0 1 i) =
        c i/l i*((-dx s z.1 j)*coordVelocity s h 1 0 i+(-dy h z.2 j)*coordVelocity s h 0 1 i) by ring,
      bary_test s h z hh]
    by_cases he : i=j <;> simp [he,l,div_mul_cancel₀ _ (hl _)]
    field_simp [hl i,hl j]
  rw [eq,Finset.sum_sub_distrib,mass,sub_zero]
  simp [l]
  field_simp [hl j]

end MaxwellCausticExtremum.Chart

namespace MaxwellCausticExtremum.Chart

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bary_moments (s h : ℝ) (z : Plane) (hh : h ≠ 0) :
    let l := coordinates s h z.1 z.2
    let p := fun i => -dx s z.1 i
    let q := fun i => -dy h z.2 i
    (∑ i, l i=1) ∧ (∑ i, l i*p i=0) ∧ (∑ i, l i*q i=0) ∧
    ∀ U V : ℝ, let b := coordVelocity s h U V
      (∑ i, b i=0) ∧ (∑ i, b i*p i=U) ∧ (∑ i, b i*q i=V) := by
  dsimp only
  refine ⟨?_,?_,?_,fun U V => ⟨?_,?_,?_⟩⟩ <;>
    simp [Fin.sum_univ_three,dx,dy,coordVelocity,coordinates] <;> field_simp [hh] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem displacement_separation (s h : ℝ) (z : Plane) (hh : h ≠ 0)
    (hl : ∀ i, coordinates s h z.1 z.2 i ≠ 0) (i j : Fin 3) (ne : i ≠ j) :
    dx s z.1 i*dy h z.2 j-dy h z.2 i*dx s z.1 j ≠ 0 := by
  let m (i j : Fin 3) := dx s z.1 i*dy h z.2 j-dy h z.2 i*dx s z.1 j
  have cy (i : Fin 3) : m (i+1) (i+2)=h*coordinates s h z.1 z.2 i := by
    fin_cases i <;> dsimp [m,dx,dy,coordinates] <;> field_simp [hh] <;> ring
  have f (i : Fin 3) := (cy i).trans_ne (mul_ne_zero hh (hl i))
  have g (i : Fin 3) : m (i+2) (i+1) ≠ 0 := by
    have := f i
    dsimp [m] at *
    intro e; apply this; linarith
  change m i j ≠ 0
  fin_cases i <;> fin_cases j <;> first | contradiction | exact f 0 | exact f 1 | exact f 2 | exact g 0 | exact g 1 | exact g 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem radii_pos_of_chamber (s h : ℝ) (z : Plane) (hh : h ≠ 0)
    (hl : ∀ i, coordinates s h z.1 z.2 i ≠ 0) (i : Fin 3) : 0 < radii s h z.1 z.2 i := by
  rw [radii_eq]
  by_contra! hn
  have X : dx s z.1 i = 0 := by nlinarith [sq_nonneg (dy h z.2 i)]
  have Y : dy h z.2 i = 0 := by nlinarith [sq_nonneg (dx s z.1 i)]
  exact displacement_separation s h z hh hl i (i+1) (by fin_cases i <;> decide) (by simp [X,Y])

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem normalEquations_smooth (s h : ℝ) (c : Triple) (z : Plane)
    (hl : ∀ i, coordinates s h z.1 z.2 i ≠ 0) (hr : ∀ i, radii s h z.1 z.2 i ≠ 0) :
    ContDiffAt ℝ ⊤ (normalEquations s h c) z := by
  have dl (i : Fin 3) : ContDiffAt ℝ ⊤ (fun p : Plane => coordinates s h p.1 p.2 i) z := by
    fin_cases i <;> dsimp [coordinates] <;> fun_prop
  have dr (i : Fin 3) : ContDiffAt ℝ ⊤ (fun p : Plane => radii s h p.1 p.2 i) z := by
    fin_cases i <;> dsimp [radii] <;> fun_prop
  unfold normalEquations logVelocity dx dy
  fun_prop (disch := first | exact hl _ | exact hr _)

end MaxwellCausticExtremum.Chart

end
end

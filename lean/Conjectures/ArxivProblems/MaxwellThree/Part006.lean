import Conjectures.ArxivProblems.MaxwellThree.Part005

section

noncomputable section

namespace MaxwellCausticExtremum.Chart

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def radii (s h x y : ℝ) : Fin 3 → ℝ :=
  ![x^2+y^2, (x-1)^2+y^2, (x-s)^2+(y-h)^2]

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def coordinates (s h x y : ℝ) : Fin 3 → ℝ :=
  ![1-x+(s-1)*y/h, x-s*y/h, y/h]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def detH (s h x y : ℝ) : ℝ :=
  let r := radii s h x y
  let l := coordinates s h x y
  let u : Fin 3 → ℝ := ![x,x-1,x-s]
  let v : Fin 3 → ℝ := ![y,y,y-h]
  (3*(∑ i, (l i/r i)*u i^2)-1) * (3*(∑ i, (l i/r i)*v i^2)-1) -
    (3*∑ i, (l i/r i)*u i*v i)^2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem gram_det (w u v : Fin 3 → ℝ) :
    (∑ i, w i*u i^2)*(∑ i, w i*v i^2) - (∑ i, w i*u i*v i)^2 =
      w 0*w 1*(u 0*v 1-u 1*v 0)^2 +
      w 0*w 2*(u 0*v 2-u 2*v 0)^2 +
      w 1*w 2*(u 1*v 2-u 2*v 1)^2 := by
  simp only [Fin.sum_univ_three]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem detH_eq (s h x y : ℝ) (hh : h ≠ 0) (hr : ∀ i, radii s h x y i ≠ 0) :
    let l := coordinates s h x y
    let r := radii s h x y
    detH s h x y = 9*h^2*l 0*l 1*l 2*(∑ i, l i*r i)/(r 0*r 1*r 2)-2 := by
  let l := coordinates s h x y
  let r := radii s h x y
  let u : Fin 3 → ℝ := ![x,x-1,x-s]
  let v : Fin 3 → ℝ := ![y,y,y-h]
  let w (i : Fin 3) := l i / r i
  have hr' (i : Fin 3) : r i ≠ 0 := hr i
  have rl (i : Fin 3) : u i^2+v i^2 = r i := by fin_cases i <;> rfl
  have tr : (∑ i, w i*u i^2)+(∑ i, w i*v i^2) = 1 := by
    simp only [← Finset.sum_add_distrib, ← mul_add, rl, w, div_mul_cancel₀ _ (hr' _)]
    simp [Fin.sum_univ_three,l,coordinates]
    field_simp
    ring
  have c01 : u 0*v 1-u 1*v 0 = h*l 2 := by
    dsimp [u,v,l,coordinates]
    field_simp
    ring
  have c02 : u 0*v 2-u 2*v 0 = -h*l 1 := by
    dsimp [u,v,l,coordinates]
    field_simp
    ring
  have c12 : u 1*v 2-u 2*v 1 = h*l 0 := by
    dsimp [u,v,l,coordinates]
    field_simp
    ring
  have g := gram_det w u v
  rw [c01,c02,c12] at g
  change (3*(∑ i, w i*u i^2)-1)*(3*(∑ i, w i*v i^2)-1) -
    (3*∑ i, w i*u i*v i)^2 = _
  calc
    _ = 9*(w 0*w 1*(h*l 2)^2+w 0*w 2*(-h*l 1)^2+w 1*w 2*(h*l 0)^2)-2 := by
      linarith only [g,tr]
    _ = 9*h^2*l 0*l 1*l 2*(∑ i, l i*r i)/(r 0*r 1*r 2)-2 := by
      simp only [Fin.sum_univ_three,w]
      field_simp [hr']
      ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def dx (s x : ℝ) (i : Fin 3) : ℝ := x - (![0,1,s] : Fin 3 → ℝ) i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def dy (h y : ℝ) (i : Fin 3) : ℝ := y - (![0,0,h] : Fin 3 → ℝ) i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem radii_eq (s h x y : ℝ) (i : Fin 3) :
    radii s h x y i = dx s x i ^ 2 + dy h y i ^ 2 := by
  fin_cases i <;> simp [radii,dx,dy]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def coordVelocity (s h u v : ℝ) : Fin 3 → ℝ :=
  ![-u+(s-1)*v/h, u-s*v/h, v/h]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem coordinates_line (s h x y u v t : ℝ) (i : Fin 3) :
    coordinates s h (x+t*u) (y+t*v) i =
      coordinates s h x y i + t*coordVelocity s h u v i := by
  fin_cases i <;> simp [coordinates,coordVelocity,div_eq_mul_inv] <;> ring

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def logCharge (s h x y : ℝ) (i : Fin 3) : ℝ :=
  Real.log (coordinates s h x y i) + (3/2)*Real.log (radii s h x y i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem logCharge_eq (s h x y : ℝ) (i : Fin 3) (hl : coordinates s h x y i ≠ 0)
    (hr : 0 < radii s h x y i) : logCharge s h x y i =
      Real.log |coordinates s h x y i * Real.sqrt (radii s h x y i)^3| := by
  rw [Real.log_abs,Real.log_mul hl (pow_ne_zero 3 (Real.sqrt_pos.mpr hr).ne'),
    Real.log_pow,Real.log_sqrt hr.le]
  unfold logCharge
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def logVelocity (s h x y u v : ℝ) (i : Fin 3) : ℝ :=
  coordVelocity s h u v i / coordinates s h x y i +
    3*(dx s x i*u + dy h y i*v)/radii s h x y i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem logCharge_line_deriv (s h x y u v : ℝ) (i : Fin 3)
    (hl : coordinates s h x y i ≠ 0) (hr : radii s h x y i ≠ 0) :
    HasDerivAt (fun t => logCharge s h (x+t*u) (y+t*v) i) (logVelocity s h x y u v i) 0 := by
  have line (b m : ℝ) : HasDerivAt (fun t : ℝ => b+t*m) m 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const m).const_add b)
  have lc := (line (coordinates s h x y i) (coordVelocity s h u v i)).log
    (by simpa using hl)
  have rr := ((line (dx s x i) u).pow 2).add ((line (dy h y i) v).pow 2)
  have lr := rr.log (by simpa [radii_eq] using hr)
  have e (t : ℝ) : radii s h (x+t*u) (y+t*v) i =
      (dx s x i+t*u)^2+(dy h y i+t*v)^2 := by
    rw [radii_eq]
    unfold dx dy
    ring
  convert! lc.add (lr.const_mul (3/2:ℝ)) using 1
  · funext t
    simp only [logCharge,coordinates_line,e]
    rfl
  · simp [logVelocity,radii_eq]
    ring

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem logRatio_line_deriv (s h x y u v : ℝ) (i : Fin 3)
    (hl : ∀ j, coordinates s h x y j ≠ 0) (hr : ∀ j, radii s h x y j ≠ 0) :
    HasDerivAt (fun t => logCharge s h (x+t*u) (y+t*v) i -
      logCharge s h (x+t*u) (y+t*v) 0)
      (logVelocity s h x y u v i - logVelocity s h x y u v 0) 0 :=
  (logCharge_line_deriv s h x y u v i (hl i) (hr i)).sub
    (logCharge_line_deriv s h x y u v 0 (hl 0) (hr 0))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem weighted_velocity (l d k b r z : Fin 3 → ℝ) (e : ℝ)
    (hl : ∀ i, l i ≠ 0) (hk : ∀ i, k i = b i/l i + 3*z i/r i)
    (hm : ∑ i, l i*d i = 0) (hb : ∑ i, b i*d i = -e) :
    l 1*d 1*(k 1-k 0)+l 2*d 2*(k 2-k 0) =
      3*(∑ i, l i/r i*d i*z i)-e := by
  have h (i : Fin 3) : l i*d i*k i = b i*d i+3*(l i/r i*d i*z i) := by
    rw [hk]
    field_simp [hl i]
  simp only [Fin.sum_univ_three] at *
  linear_combination h 0 + h 1 + h 2 - k 0*hm + hb

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge_differential (s h x y u v : ℝ) (hh : h ≠ 0)
    (hl : ∀ i, coordinates s h x y i ≠ 0) :
    let l := coordinates s h x y
    let k := logVelocity s h x y u v
    let a := dx s x
    let b := dy h y
    let z (i : Fin 3) := a i*u + b i*v
    let r := radii s h x y
    (l 1*a 1*(k 1-k 0)+l 2*a 2*(k 2-k 0) = 3*(∑ i, l i/r i*a i*z i)-u) ∧
    (l 1*b 1*(k 1-k 0)+l 2*b 2*(k 2-k 0) = 3*(∑ i, l i/r i*b i*z i)-v) := by
  dsimp only
  let z (i : Fin 3) := dx s x i*u + dy h y i*v
  have hv := weighted_velocity (coordinates s h x y) (k := logVelocity s h x y u v)
    (b := coordVelocity s h u v) (r := radii s h x y) (z := z)
  constructor
  · apply hv (dx s x) u hl (fun _ => rfl)
    all_goals
      simp [Fin.sum_univ_three,dx,coordinates,coordVelocity]
      field_simp
      ring
  · apply hv (dy h y) v hl (fun _ => rfl)
    all_goals
      simp [Fin.sum_univ_three,dy,coordinates,coordVelocity]
      field_simp
      ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge_matrix_det (s h x y : ℝ) (hh : h ≠ 0) :
    let l := coordinates s h x y
    (l 1*dx s x 1)*(l 2*dy h y 2) - (l 2*dx s x 2)*(l 1*dy h y 1) =
      h*l 0*l 1*l 2 := by
  simp [coordinates,dx,dy]
  field_simp
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def chargeMap (s h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (logCharge s h p.1 p.2 1 - logCharge s h p.1 p.2 0,
   logCharge s h p.1 p.2 2 - logCharge s h p.1 p.2 0)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem chargeMap_fderiv (s h x y u v : ℝ)
    (hl : ∀ i, coordinates s h x y i ≠ 0) (hr : ∀ i, radii s h x y i ≠ 0) :
    fderiv ℝ (chargeMap s h) (x,y) (u,v) =
      (logVelocity s h x y u v 1 - logVelocity s h x y u v 0,
       logVelocity s h x y u v 2 - logVelocity s h x y u v 0) := by
  have dl (i : Fin 3) : DifferentiableAt ℝ (fun p : ℝ × ℝ => coordinates s h p.1 p.2 i) (x,y) := by
    fin_cases i <;> dsimp [coordinates] <;> fun_prop
  have dr (i : Fin 3) : DifferentiableAt ℝ (fun p : ℝ × ℝ => radii s h p.1 p.2 i) (x,y) := by
    fin_cases i <;> dsimp [radii] <;> fun_prop
  have dc (i : Fin 3) : DifferentiableAt ℝ (fun p : ℝ × ℝ => logCharge s h p.1 p.2 i) (x,y) :=
    ((dl i).log (hl i)).add (((dr i).log (hr i)).const_mul _)
  have df := ((dc 1).sub (dc 0)).prodMk ((dc 2).sub (dc 0))
  have line (b m : ℝ) : HasDerivAt (fun t : ℝ => b+t*m) m 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const m).const_add b)
  have hf : DifferentiableAt ℝ (chargeMap s h) (x,y) := df
  have he := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ)
    ((line x u).prodMk (line y v)) (by simp)
  exact he.unique ((logRatio_line_deriv s h x y u v 1 hl hr).prodMk
    (logRatio_line_deriv s h x y u v 2 hl hr))

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def jacobian (s h x y : ℝ) : ℝ :=
  let D := fderiv ℝ (chargeMap s h) (x,y)
  (D (1,0)).1*(D (0,1)).2 - (D (0,1)).1*(D (1,0)).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem jacobian_eq (s h x y : ℝ) (hh : h ≠ 0)
    (hl : ∀ i, coordinates s h x y i ≠ 0) (hr : ∀ i, radii s h x y i ≠ 0) :
    let l := coordinates s h x y
    h*l 0*l 1*l 2*jacobian s h x y = detH s h x y := by
  let l := coordinates s h x y
  let r := radii s h x y
  let a := dx s x
  let b := dy h y
  let D := fderiv ℝ (chargeMap s h) (x,y)
  let A := 3*(∑ i, l i/r i*a i^2)-1
  let B := 3*∑ i, l i/r i*a i*b i
  let C := 3*(∑ i, l i/r i*b i^2)-1
  have action (u v : ℝ) := charge_differential s h x y u v hh hl
  have h1 : l 1*a 1*(D (1,0)).1+l 2*a 2*(D (1,0)).2 = A := by
    simpa [D,chargeMap_fderiv s h x y 1 0 hl hr,A,a,l,r,pow_two,mul_assoc] using (action 1 0).1
  have h2 : l 1*b 1*(D (1,0)).1+l 2*b 2*(D (1,0)).2 = B := by
    simpa [D,chargeMap_fderiv s h x y 1 0 hl hr,B,a,b,l,r,mul_comm,mul_left_comm,mul_assoc] using (action 1 0).2
  have h3 : l 1*a 1*(D (0,1)).1+l 2*a 2*(D (0,1)).2 = B := by
    simpa [D,chargeMap_fderiv s h x y 0 1 hl hr,B,a,b,l,r,mul_assoc] using (action 0 1).1
  have h4 : l 1*b 1*(D (0,1)).1+l 2*b 2*(D (0,1)).2 = C := by
    simpa [D,chargeMap_fderiv s h x y 0 1 hl hr,C,b,l,r,pow_two,mul_assoc] using (action 0 1).2
  have da : a = ![x,x-1,x-s] := by funext i; fin_cases i <;> simp [a,dx]
  have db : b = ![y,y,y-h] := by funext i; fin_cases i <;> simp [b,dy]
  have det : detH s h x y = A*C-B^2 := by simp only [A,B,C,da,db]; rfl
  dsimp only
  rw [det, ← charge_matrix_det s h x y hh]
  change (l 1*a 1*(l 2*b 2)-l 2*a 2*(l 1*b 1)) *
    ((D (1,0)).1*(D (0,1)).2-(D (0,1)).1*(D (1,0)).2) = A*C-B^2
  calc
    _ = (l 1*a 1*(D (1,0)).1+l 2*a 2*(D (1,0)).2)*(l 1*b 1*(D (0,1)).1+l 2*b 2*(D (0,1)).2) -
        (l 1*a 1*(D (0,1)).1+l 2*a 2*(D (0,1)).2)*(l 1*b 1*(D (1,0)).1+l 2*b 2*(D (1,0)).2) := by ring
    _ = _ := by rw [h1,h4,h3,h2,pow_two]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem critical_iff (s h x y : ℝ) (hh : h ≠ 0)
    (hl : ∀ i, coordinates s h x y i ≠ 0) (hr : ∀ i, radii s h x y i ≠ 0) :
    jacobian s h x y = 0 ↔ detH s h x y = 0 := by
  rw [← jacobian_eq s h x y hh hl hr]
  simp [hh,hl]

end MaxwellCausticExtremum.Chart

namespace MaxwellCausticExtremum.Chart

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem chargeMap_smooth (s h : ℝ) (p : ℝ × ℝ) (hl : ∀ i, coordinates s h p.1 p.2 i ≠ 0)
    (hr : ∀ i, radii s h p.1 p.2 i ≠ 0) : ContDiffAt ℝ ⊤ (chargeMap s h) p := by
  have dl (i : Fin 3) : ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => coordinates s h z.1 z.2 i) p := by
    fin_cases i <;> dsimp [coordinates] <;> fun_prop
  have dr (i : Fin 3) : ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => radii s h z.1 z.2 i) p := by
    fin_cases i <;> dsimp [radii] <;> fun_prop
  have dq (i : Fin 3) : ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => logCharge s h z.1 z.2 i) p :=
    ((dl i).log (hl i)).add (contDiffAt_const.mul ((dr i).log (hr i)))
  exact ((dq 1).sub (dq 0)).prodMk ((dq 2).sub (dq 0))

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem chargeMap_regular (s h : ℝ) (hh : h ≠ 0) :
    IsLocalHomeomorphOn (chargeMap s h) {p | (∀ i, coordinates s h p.1 p.2 i ≠ 0) ∧
      (∀ i, radii s h p.1 p.2 i ≠ 0) ∧ detH s h p.1 p.2 ≠ 0} := by
  rintro ⟨x,y⟩ ⟨hl,hr,hn⟩
  let L := fderiv ℝ (chargeMap s h) (x,y)
  let a := L (1,0)
  let b := L (0,1)
  have det : a.1*b.2-b.1*a.2 ≠ 0 := fun z => hn ((critical_iff s h x y hh hl hr).mp z)
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨u,v⟩ eq
    have e : u • a + v • b = 0 := by
      rw [← L.map_smul u (1,0),← L.map_smul v (0,1),← map_add]
      simpa using eq
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    change u*a.1+v*b.1=0 at e1
    change u*a.2+v*b.2=0 at e2
    have h1 : (a.1*b.2-b.1*a.2)*u=0 := by linear_combination b.2*e1-b.1*e2
    have h2 : (a.1*b.2-b.1*a.2)*v=0 := by linear_combination a.1*e2-a.2*e1
    exact Prod.ext ((mul_eq_zero.mp h1).resolve_left det) ((mul_eq_zero.mp h2).resolve_left det)
  let e := (LinearEquiv.ofBijective L.toLinearMap
    ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have de : HasStrictFDerivAt (chargeMap s h) (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (x,y) :=
    (chargeMap_smooth s h (x,y) hl hr).hasStrictFDerivAt_fderiv (by simp)
  exact ⟨de.toOpenPartialHomeomorph _,de.mem_toOpenPartialHomeomorph_source,rfl⟩

end MaxwellCausticExtremum.Chart

end
end

import Conjectures.ArxivProblems.MaxwellThree.Part011

section

noncomputable section
open MaxwellCusp.Spatial
namespace MaxwellCausticExtremum.Chart.Cusp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem kernel_iff (s h : ℝ) (z n : Plane) (hh : h ≠ 0)
    (hl : ∀ i, coordinates s h z.1 z.2 i ≠ 0) (un : n.1^2+n.2^2=1) :
    fderiv ℝ (chargeMap s h) z n=0 ↔
      (∑ i, coordinates s h z.1 z.2 i*X s h (z,n) i^2)=1/3 ∧
      (∑ i, coordinates s h z.1 z.2 i*X s h (z,n) i*Y s h (z,n) i)=0 := by
  let l := coordinates s h z.1 z.2
  let r := radiusAt s h z
  let p := dx s z.1
  let q := dy h z.2
  let a := n.1
  let k := n.2
  let x := X s h (z,n)
  let y := Y s h (z,n)
  let R := radii s h z.1 z.2
  have hp i := radii_pos_of_chamber s h z hh hl i
  have nr i : r i ≠ 0 := (Real.sqrt_pos.mpr (hp i)).ne'
  have sq i : r i^2=R i := Real.sq_sqrt (hp i).le
  let L := fderiv ℝ (chargeMap s h) z n
  let P := l 1*p 1*L.1+l 2*p 2*L.2
  let Q := l 1*q 1*L.1+l 2*q 2*L.2
  have E := charge_differential s h z.1 z.2 a k hh hl
  have d : L = _ := chargeMap_fderiv s h z.1 z.2 a k hl (fun i => (hp i).ne')
  have P' : P=3*(∑ i, l i/R i*p i*(p i*a+q i*k))-a := by dsimp only [P]; rw [d]; exact E.1
  have Q' : Q=3*(∑ i, l i/R i*q i*(p i*a+q i*k))-k := by dsimp only [Q]; rw [d]; exact E.2
  have first (i : Fin 3) :
      l i*x i^2=a*(l i/R i*p i*(p i*a+q i*k))+k*(l i/R i*q i*(p i*a+q i*k)) := by
    change l i*((-a*p i-k*q i)/r i)^2=_
    rw [← sq]; field_simp [nr i]; ring
  have mixed (i : Fin 3) :
      l i*x i*y i= -k*(l i/R i*p i*(p i*a+q i*k))+a*(l i/R i*q i*(p i*a+q i*k)) := by
    change l i*((-a*p i-k*q i)/r i)*((k*p i-a*q i)/r i)=_
    rw [← sq]; field_simp [nr i]; ring
  have e1 : 3*(∑ i,l i*x i^2)-1=a*P+k*Q := by
    simp only [Fin.sum_univ_three] at P' Q' ⊢
    linear_combination 3*(first 0+first 1+first 2)-a*P'-k*Q'+un
  have e2 : 3*(∑ i,l i*x i*y i)= -k*P+a*Q := by
    simp only [Fin.sum_univ_three] at P' Q' ⊢
    linear_combination 3*(mixed 0+mixed 1+mixed 2)+k*P'-a*Q'
  change L=0 ↔ (∑ i,l i*x i^2)=1/3 ∧ (∑ i,l i*x i*y i)=0
  constructor
  · intro zero
    simp [P,Q,zero] at e1 e2
    exact ⟨by linarith only [e1],by linarith only [e2]⟩
  · rintro ⟨xx,xy⟩
    rw [xx] at e1; rw [xy] at e2
    have pz : P=0 := by linear_combination -a*e1+k*e2-P*un
    have qz : Q=0 := by linear_combination -k*e1-a*e2-Q*un
    have det : l 1*p 1*(l 2*q 2)-l 2*p 2*(l 1*q 1) ≠ 0 :=
      (charge_matrix_det s h z.1 z.2 hh).trans_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero hh (hl 0)) (hl 1)) (hl 2))
    dsimp only [P] at pz; dsimp only [Q] at qz
    apply Prod.ext
    · change L.1=0
      apply (mul_eq_zero_iff_left det).mp
      linear_combination l 2*q 2*pz-l 2*p 2*qz
    · change L.2=0
      apply (mul_eq_zero_iff_left det).mp
      linear_combination l 1*p 1*qz-l 1*q 1*pz

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem det_line_deriv (s h : ℝ) (z n : Plane) (hh : h ≠ 0)
    (hl : ∀ i, coordinates s h z.1 z.2 i ≠ 0) (un : n.1^2+n.2^2=1)
    (null : fderiv ℝ (chargeMap s h) z n=0) :
    HasDerivAt (fun t => detH s h (z.1+t*n.1) (z.2+t*n.2))
      (cubicNull (coordinates s h z.1 z.2) (radiusAt s h z) (X s h (z,n))) 0 := by
  let l := coordinates s h z.1 z.2
  let r := radiusAt s h z
  let x := X s h (z,n)
  let y := Y s h (z,n)
  let b := coordVelocity s h n.1 n.2
  let p := siteDx s z.1
  let q := siteDy h z.2
  have P (i : Fin 3) : p i= -dx s z.1 i := by fin_cases i <;> dsimp [p,dx,siteDx] <;> ring
  have Q (i : Fin 3) : q i= -dy h z.2 i := by fin_cases i <;> dsimp [q,dy,siteDy] <;> ring
  have hr i := radii_pos_of_chamber s h z hh hl i
  have nr i : r i ≠ 0 := (Real.sqrt_pos.mpr (hr i)).ne'
  have rad i : r i^2=p i^2+q i^2 := (Real.sq_sqrt (hr i).le).trans (by rw [P,Q,radii_eq]; ring)
  have rx i : r i*x i=n.1*p i+n.2*q i := by
    change r i*((-n.1*dx s z.1 i-n.2*dy h z.2 i)/r i)=_
    rw [P,Q]; field_simp [nr i]; ring
  have ry i : r i*y i= -n.2*p i+n.1*q i := by
    change r i*((n.2*dx s z.1 i-n.1*dy h z.2 i)/r i)=_
    rw [P,Q]; field_simp [nr i]; ring
  have unit i : x i^2+y i^2=1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (nr i))
    linear_combination (norm := ring) (r i*x i+n.1*p i+n.2*q i)*rx i+
      (r i*y i-n.2*p i+n.1*q i)*ry i+(p i^2+q i^2)*un-rad i
  obtain ⟨xx,xy⟩ := (kernel_iff s h z n hh hl un).mp null
  change ∑ i,l i*x i^2=1/3 at xx
  change ∑ i,l i*x i*y i=0 at xy
  obtain ⟨mass,_,_,db⟩ := bary_moments s h z hh
  change ∑ i,l i=1 at mass
  have yy : ∑ i,l i*y i^2=2/3 := by
    simp only [Fin.sum_univ_three] at xx mass ⊢
    linear_combination l 0*unit 0+l 1*unit 1+l 2*unit 2+mass-xx
  have lc := lineDet_deriv l b r x y 1 0 nr unit xx xy yy
  have lv i : logVelocity s h z.1 z.2 n.1 n.2 i= b i/l i-3*x i/r i := by
    change b i/l i+3*(dx s z.1 i*n.1+dy h z.2 i*n.2)/radii s h z.1 z.2 i=_
    have sR : r i^2=radii s h z.1 z.2 i := Real.sq_sqrt (hr i).le
    rw [← sR]
    field_simp [nr i,show l i ≠ 0 from hl i]
    have eq := rx i
    rw [P,Q] at eq
    linear_combination 3*l i*eq
  let c := logVelocity s h z.1 z.2 n.1 n.2 0
  have same (i : Fin 3) : logVelocity s h z.1 z.2 n.1 n.2 i=c := by
    have e := (chargeMap_fderiv s h z.1 z.2 n.1 n.2 hl (fun i => (hr i).ne')).symm.trans null
    fin_cases i
    · rfl
    · exact sub_eq_zero.mp (congrArg Prod.fst e)
    · exact sub_eq_zero.mp (congrArg Prod.snd e)
  have vel i : b i=l i*(c+3*x i/r i) := by
    have e := (lv i).symm.trans (same i)
    field_simp [show l i ≠ 0 from hl i,nr i] at e ⊢
    linear_combination e
  have jet : nullDerivative l b r x y 1 0=cubicNull l r x := by
    have bm := (db n.1 n.2).1
    change ∑ i,b i=0 at bm
    simp only [nullDerivative,cubicNull,Fin.sum_univ_three] at xx mass bm ⊢
    simp only [vel] at bm ⊢
    linear_combination 3*c*xx-c*mass+bm
  rw [jet] at lc
  convert! lc using 1
  funext t
  change chartHessian s h (z.1+t*n.1) (z.2+t*n.2)=_
  rw [chartHessian_eq]
  let pt i := p i-t*n.1
  let qt i := q i-t*n.2
  have sp : siteDx s (z.1+t*n.1)=pt := by funext i; fin_cases i <;> dsimp [siteDx,pt,p] <;> ring
  have sq : siteDy h (z.2+t*n.2)=qt := by funext i; fin_cases i <;> dsimp [siteDy,qt,q] <;> ring
  have wt : MaxwellCusp.Spatial.bary s h (z.1+t*n.1) (z.2+t*n.2)=(fun i => l i+t*b i) :=
    funext (coordinates_line s h z.1 z.2 n.1 n.2 t)
  unfold normalizedDet
  rw [wt,sp,sq,← cartDet_rotation _ _ _ n.1 n.2 un]
  have r1 : rot pt qt n.1 n.2=(fun i => r i*x i-t*1) := by
    funext i; dsimp [rot,pt,qt]; rw [rx]; linear_combination -t*un
  have r2 : rot pt qt (-n.2) n.1=(fun i => r i*y i-t*0) := by
    funext i; dsimp [rot,pt,qt]; rw [ry]; ring
  rw [r1,r2]
  have xx' (w a b : ℝ) : w/(a^2+b^2)*a*a=w*a^2/(a^2+b^2) := by ring
  have yy' (w a b : ℝ) : w/(a^2+b^2)*b*b=w*b^2/(b^2+a^2) := by rw [add_comm (b^2)]; ring
  have xy' (w a b : ℝ) : w/(a^2+b^2)*a*b=w*a*b/(a^2+b^2) := by ring
  simp only [cartDet,gramDet,gram,lineDet,lineXX,lineXY,summand,xx',yy',xy']

end MaxwellCausticExtremum.Chart.Cusp

end
end

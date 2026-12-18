import Conjectures.ArxivProblems.MaxwellThree.Part010

section

noncomputable section
namespace MaxwellCausticExtremum.Chart.Cusp
open MaxwellCusp.Spatial (cubicNull cusp_frame_rigid)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
abbrev State := Plane × Plane

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def radiusAt (s h : ℝ) (p : Plane) (i : Fin 3) := Real.sqrt (radii s h p.1 p.2 i)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def X (s h : ℝ) (w : State) (i : Fin 3) :=
  (-w.2.1*dx s w.1.1 i-w.2.2*dy h w.1.2 i)/radiusAt s h w.1 i
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Y (s h : ℝ) (w : State) (i : Fin 3) :=
  (w.2.2*dx s w.1.1 i-w.2.1*dy h w.1.2 i)/radiusAt s h w.1 i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def equations (s h : ℝ) (w : State) : State :=
  let l := coordinates s h w.1.1 w.1.2
  let x := X s h w
  let y := Y s h w
  ((w.2.1^2+w.2.2^2-1,(∑ i, l i*x i^2)-1/3),
   (∑ i, l i*x i*y i,cubicNull l (radiusAt s h w.1) x))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem rxy (s h : ℝ) (p : State) (i : Fin 3) (hr : radiusAt s h p.1 i ≠ 0) :
    radiusAt s h p.1 i*X s h p i= -p.2.1*dx s p.1.1 i-p.2.2*dy h p.1.2 i ∧
    radiusAt s h p.1 i*Y s h p i= p.2.2*dx s p.1.1 i-p.2.1*dy h p.1.2 i := by
  constructor <;> dsimp [X,Y] <;> field_simp [hr]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linear (z k : ℝ) : HasDerivAt (fun t : ℝ => z+t*k) k 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const k).const_add z

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def line (p v : State) (t : ℝ) : State :=
  ((p.1.1+t*v.1.1,p.1.2+t*v.1.2),(p.2.1+t*v.2.1,p.2.2+t*v.2.2))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem line_zero (p v : State) : line p v 0=p := by simp [line]

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem equations_regular (s h : ℝ) (w : State) (hh : h ≠ 0)
    (hl : ∀ i, coordinates s h w.1.1 w.1.2 i ≠ 0) (zero : equations s h w=0) :
    Function.Injective (fderiv ℝ (equations s h) w) := by
  let a := w.2.1
  let k := w.2.2
  let x := X s h w
  let y := Y s h w
  let l := coordinates s h w.1.1 w.1.2
  let r := radiusAt s h w.1
  have unit : a^2+k^2=1 := sub_eq_zero.mp (congrArg (fun z : State => z.1.1) zero)
  have xx : ∑ i, l i*x i^2=1/3 := sub_eq_zero.mp (congrArg (fun z : State => z.1.2) zero)
  have xy : ∑ i, l i*x i*y i=0 := congrArg (fun z : State => z.2.1) zero
  have cusp : cubicNull l r x=0 := congrArg (fun z : State => z.2.2) zero
  have hr i := radii_pos_of_chamber s h w.1 hh hl i
  have nr i : r i ≠ 0 := (Real.sqrt_pos.mpr (hr i)).ne'
  have rs i : r i^2=dx s w.1.1 i^2+dy h w.1.2 i^2 := (Real.sq_sqrt (hr i).le).trans (radii_eq ..)
  have rx i : r i*x i= -a*dx s w.1.1 i-k*dy h w.1.2 i := (rxy s h w i (nr i)).1
  have ry i : r i*y i=k*dx s w.1.1 i-a*dy h w.1.2 i := (rxy s h w i (nr i)).2
  have un i : x i^2+y i^2=1 := by
    dsimp only [x,y,X,Y]; change (_/r i)^2+(_/r i)^2=1
    field_simp [nr i]
    linear_combination (dx s w.1.1 i^2+dy h w.1.2 i^2)*unit-rs i
  have sep (i j : Fin 3) (ne : i ≠ j) : MaxwellCusp.Spatial.minor x y i j ≠ 0 := by
    intro e
    apply displacement_separation s h w.1 hh hl i j ne
    dsimp only [MaxwellCusp.Spatial.minor,x,y,X,Y] at e
    change (_/r i)*(_/r j)-(_/r i)*(_/r j)=0 at e
    field_simp [nr i,nr j] at e
    linear_combination e-(dx s w.1.1 i*dy h w.1.2 j-dy h w.1.2 i*dx s w.1.1 j)*unit
  obtain ⟨mass,fx,fy,db⟩ := bary_moments s h w.1 hh
  change ∑ i, l i=1 at mass
  have yy : ∑ i, l i*y i^2=2/3 := by
    simp only [Fin.sum_univ_three] at mass xx ⊢
    linear_combination l 0*un 0+l 1*un 1+l 2*un 2+mass-xx
  have rotate (b : Triple) (U V : ℝ) (P : ∑ i, b i*(-dx s w.1.1 i)=U)
      (Q : ∑ i, b i*(-dy h w.1.2 i)=V) :
      (∑ i, b i*r i*x i)=a*U+k*V ∧ (∑ i, b i*r i*y i)= -k*U+a*V := by
    simp only [Fin.sum_univ_three,mul_assoc,rx,ry] at P Q ⊢
    constructor
    · linear_combination a*P+k*Q
    · linear_combination -k*P+a*Q
  obtain ⟨fx',fy'⟩ := rotate l 0 0 fx fy
  simp only [mul_zero,add_zero] at fx' fy'
  have diff : DifferentiableAt ℝ (equations s h) w := by
    have dl (i : Fin 3) : DifferentiableAt ℝ (fun q : State => coordinates s h q.1.1 q.1.2 i) w := by
      fin_cases i <;> dsimp [coordinates] <;> fun_prop
    have R i : DifferentiableAt ℝ (fun q : State => radii s h q.1.1 q.1.2 i) w := by
      fin_cases i <;> dsimp [radii] <;> fun_prop
    have Dr i : DifferentiableAt ℝ (fun q : State => radiusAt s h q.1 i) w :=
      (R i).sqrt (hr i).ne'
    have Dx i : DifferentiableAt ℝ (fun q => X s h q i) w := by
      unfold X dx dy; fun_prop (disch := exact nr i)
    have Dy i : DifferentiableAt ℝ (fun q => Y s h q i) w := by
      unfold Y dx dy; fun_prop (disch := exact nr i)
    change DifferentiableAt ℝ (fun q : State =>
      ((q.2.1^2+q.2.2^2-1,(∑ i, coordinates s h q.1.1 q.1.2 i*(X s h q i)^2)-1/3),
       (∑ i, coordinates s h q.1.1 q.1.2 i*X s h q i*Y s h q i,
        ∑ i, coordinates s h q.1.1 q.1.2 i*(15*(X s h q i)^3-9*X s h q i)/radiusAt s h q.1 i))) w
    fun_prop (disch := exact nr _)
  apply (injective_iff_map_eq_zero _).mpr
  intro W ker
  let P := line w W
  let u := a*W.1.1+k*W.1.2
  let v := -k*W.1.1+a*W.1.2
  let ω := -k*W.2.1+a*W.2.2
  let L t := coordinates s h (P t).1.1 (P t).1.2
  let R t := radiusAt s h (P t).1
  let X' t := X s h (P t)
  let Y' t := Y s h (P t)
  let b := coordVelocity s h W.1.1 W.1.2
  obtain ⟨bm,bx,by'⟩ := db W.1.1 W.1.2
  obtain ⟨bx',by''⟩ := rotate b _ _ bx by'
  have lineD : HasDerivAt P W 0 := ((linear _ _).prodMk (linear _ _)).prodMk ((linear _ _).prodMk (linear _ _))
  have eqD := diff.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) lineD (line_zero w W).symm
  rw [ker] at eqD
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  have p1 := (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt.comp_hasDerivAt 0 eqD
  have p2 := (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt.comp_hasDerivAt 0 eqD
  have din := fst.hasFDerivAt.comp_hasDerivAt 0 p1
  have dxx := snd.hasFDerivAt.comp_hasDerivAt 0 p1
  have dxy := fst.hasFDerivAt.comp_hasDerivAt 0 p2
  have dcu := snd.hasFDerivAt.comp_hasDerivAt 0 p2
  have nn := ((((linear a W.2.1).pow 2).add ((linear k W.2.2).pow 2)).sub_const 1).unique din
  simp [fst] at nn
  have ort : a*W.2.1+k*W.2.2=0 := by linarith only [nn]
  have oa : W.2.1= -ω*k := by dsimp [ω]; linear_combination a*ort-W.2.1*unit
  have ok : W.2.2=ω*a := by dsimp [ω]; linear_combination k*ort-W.2.2*unit
  have dl (i : Fin 3) : HasDerivAt (fun t => L t i) (b i) 0 := by
    convert! linear (l i) (b i) using 1
    funext t; exact coordinates_line .. 
  have dX (i : Fin 3) : HasDerivAt (fun t => dx s (P t).1.1 i) W.1.1 0 := by
    simpa [P,line,dx] using (linear w.1.1 W.1.1).sub_const ((![0,1,s] : Triple) i)
  have dY (i : Fin 3) : HasDerivAt (fun t => dy h (P t).1.2 i) W.1.2 0 := by
    simpa [P,line,dy] using (linear w.1.2 W.1.2).sub_const ((![0,0,h] : Triple) i)
  have at0 : P 0=w := line_zero w W
  have radial (i : Fin 3) : r i*(x i*u+y i*v)= -(dx s w.1.1 i*W.1.1+dy h w.1.2 i*W.1.2) := by
    dsimp only [u,v]
    linear_combination (a*W.1.1+k*W.1.2)*rx i+(-k*W.1.1+a*W.1.2)*ry i-
      (dx s w.1.1 i*W.1.1+dy h w.1.2 i*W.1.2)*unit
  have dr (i : Fin 3) : HasDerivAt (fun t => R t i) (-(x i*u+y i*v)) 0 := by
    have rr := ((dX i).pow 2).add ((dY i).pow 2)
    have e := rr.sqrt (by simpa [at0,← radii_eq] using (hr i).ne')
    convert! e using 1
    · funext t; simp [R,radiusAt,radii_eq]
    · simp [at0,← radii_eq]
      change _ = _/(2*r i)
      field_simp [nr i]
      linear_combination -radial i
  have derivX (i : Fin 3) : HasDerivAt (fun t => X' t i)
      ((x i*(x i*u+y i*v)-u)/r i+ω*y i) 0 := by
    have na : HasDerivAt (fun t => (P t).2.1) (-ω*k) 0 := oa ▸ linear a W.2.1
    have nk : HasDerivAt (fun t => (P t).2.2) (ω*a) 0 := ok ▸ linear k W.2.2
    have d := (((na.neg.mul (dX i)).sub (nk.mul (dY i))).div (dr i) (by simpa [R,at0] using nr i))
    convert! d using 1
    simp [R,at0]
    change _ = _/(r i)^2
    field_simp [nr i]
    dsimp [u,v,a,k] at *
    linear_combination (r i*ω)*ry i+(x i*u+y i*v)*rx i
  have derivY (i : Fin 3) : HasDerivAt (fun t => Y' t i)
      ((y i*(x i*u+y i*v)-v)/r i-ω*x i) 0 := by
    have na : HasDerivAt (fun t => (P t).2.1) (-ω*k) 0 := oa ▸ linear a W.2.1
    have nk : HasDerivAt (fun t => (P t).2.2) (ω*a) 0 := ok ▸ linear k W.2.2
    have d := (((nk.mul (dX i)).sub (na.mul (dY i))).div (dr i) (by simpa [R,at0] using nr i))
    convert! d using 1
    simp [R,at0]
    change _ = _/(r i)^2
    field_simp [nr i]
    linear_combination (norm := (dsimp [u,v,a,k]; ring)) -(r i*ω)*rx i+(x i*u+y i*v)*ry i
  have zxx : HasDerivAt (fun t => ∑ i, L t i*(X' t i)^2) 0 0 := by
    convert! dxx.add_const (1/3:ℝ) using 1
    funext t
    dsimp [L,X',snd,equations,Function.comp_def]
    ring
  have zxy : HasDerivAt (fun t => ∑ i, L t i*X' t i*Y' t i) 0 0 := dxy
  have zc : HasDerivAt (fun t => cubicNull (L t) (R t) (X' t)) 0 0 := dcu
  have atL : L 0=l := by dsimp [L]; rw [at0]
  have atR : R 0=r := by dsimp [R]; rw [at0]
  have atX : X' 0=x := by dsimp [X']; rw [at0]
  have atY : Y' 0=y := by dsimp [Y']; rw [at0]
  have rigid := cusp_frame_rigid L R X' Y' b 0 u v ω
  simp only [atL,atR,atX,atY] at rigid
  obtain ⟨uz,vz,oz⟩ := rigid hl nr un sep mass fx' fy' bm bx' by'' xx xy yy cusp dl dr derivX derivY zxx zxy zc
  apply Prod.ext
  · apply Prod.ext <;> dsimp [u,v] at uz vz
    · change W.1.1=0
      linear_combination a*uz-k*vz-W.1.1*unit
    · change W.1.2=0
      linear_combination k*uz+a*vz-W.1.2*unit
  · apply Prod.ext <;> simp [oa,ok,oz]

end MaxwellCausticExtremum.Chart.Cusp

end
end

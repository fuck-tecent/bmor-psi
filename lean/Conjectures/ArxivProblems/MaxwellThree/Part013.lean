import Conjectures.ArxivProblems.MaxwellThree.Part012

section

noncomputable section
open Set Filter Topology
namespace MaxwellCausticExtremum.Chart

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unit_kernel (L : Plane →L[ℝ] Plane)
    (det : (L (1,0)).1*(L (0,1)).2-(L (0,1)).1*(L (1,0)).2=0) :
    ∃ n : Plane, n.1^2+n.2^2=1 ∧ L n=0 := by
  let u := L (1,0)
  let v := L (0,1)
  change u.1*v.2-v.1*u.2=0 at det
  by_cases z : u=0
  · exact ⟨(1,0),by norm_num,z⟩
  have make (a b : ℝ) (ne : a ≠ 0) (eq : L (b,-a)=0) : ∃ n : Plane, n.1^2+n.2^2=1 ∧ L n=0 := by
    let R := Real.sqrt (b^2+a^2)
    have pos : 0 < b^2+a^2 := by positivity
    have nz : R ≠ 0 := (Real.sqrt_pos.mpr pos).ne'
    refine ⟨R⁻¹ • (b,-a),?_,by rw [map_smul,eq,smul_zero]⟩
    dsimp; field_simp [nz]; linarith only [show R^2=b^2+a^2 from Real.sq_sqrt pos.le]
  have decomp (a b : ℝ) : L (b,-a)=b • u-a • v := by
    rw [← L.map_smul b (1,0),← L.map_smul a (0,1),← map_sub]; simp
  by_cases a : u.1=0
  · apply make u.2 v.2 (fun h => z (Prod.ext a h))
    rw [decomp]; apply Prod.ext <;> dsimp
    · linear_combination det
    · ring
  · apply make u.1 v.1 a
    rw [decomp]; apply Prod.ext <;> dsimp
    · ring
    · linear_combination -det

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def raw (s h : ℝ) (w : Plane) (i : Fin 3) :=
  coordinates s h w.1 w.2 i*Real.sqrt (radii s h w.1 w.2 i)^3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem raw_cont (s h : ℝ) (i : Fin 3) : Continuous (fun w : Plane => raw s h w i) := by
  fin_cases i <;> dsimp [raw,coordinates,radii] <;> fun_prop

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem same_raw (s h : ℝ) (sign : Triple) (p q : Plane) (hh : h ≠ 0)
    (sp : ∀ i, 0<sign i*coordinates s h p.1 p.2 i) (sq : ∀ i, 0<sign i*coordinates s h q.1 q.2 i)
    (eq : chargeMap s h p=chargeMap s h q) :
    ∀ i, raw s h p i/raw s h p 0=raw s h q i/raw s h q 0 := by
  have good (z : Plane) (sz : ∀ i, 0<sign i*coordinates s h z.1 z.2 i) (i : Fin 3) :
      raw s h z i ≠ 0 ∧ 0<sign i*raw s h z i ∧ logCharge s h z.1 z.2 i=Real.log (raw s h z i) := by
    have hl j := right_ne_zero_of_mul (sz j).ne'
    have hr := radii_pos_of_chamber s h z hh hl i
    refine ⟨mul_ne_zero (hl i) (pow_ne_zero _ (Real.sqrt_pos.mpr hr).ne'),?_,?_⟩
    · unfold raw; rw [← mul_assoc]; exact mul_pos (sz i) (pow_pos (Real.sqrt_pos.mpr hr) _)
    · rw [logCharge_eq _ _ _ _ _ (hl i) hr,Real.log_abs]; rfl
  have logeq (i : Fin 3) : logCharge s h p.1 p.2 i-logCharge s h p.1 p.2 0=
      logCharge s h q.1 q.2 i-logCharge s h q.1 q.2 0 := by
    fin_cases i
    · simp
    · exact congrArg Prod.fst eq
    · exact congrArg Prod.snd eq
  have pos (i : Fin 3) : 0<raw s h p i*raw s h q i := by
    rcases mul_pos_iff.mp (good p sp i).2.1 with ⟨hs,hp⟩|⟨hs,hp⟩
    · exact mul_pos hp (pos_of_mul_pos_right (good q sq i).2.1 hs.le)
    · exact mul_pos_of_neg_of_neg hp (neg_of_mul_pos_right (good q sq i).2.1 hs.le)
  intro i
  have le := logeq i
  rw [(good p sp i).2.2,(good p sp 0).2.2,(good q sq i).2.2,(good q sq 0).2.2,
    ← Real.log_div (good p sp i).1 (good p sp 0).1,← Real.log_div (good q sq i).1 (good q sq 0).1] at le
  have ae := congrArg Real.exp le
  rw [Real.exp_log_eq_abs (div_ne_zero (good p sp i).1 (good p sp 0).1),
    Real.exp_log_eq_abs (div_ne_zero (good q sq i).1 (good q sq 0).1)] at ae
  rcases abs_eq_abs.mp ae with e|e
  · exact e
  · have nz := div_pos (pos i) (pos 0)
    rw [← div_mul_div_comm,e] at nz
    nlinarith only [nz,sq_nonneg (raw s h q i/raw s h q 0)]

namespace Local
open ForceSection
open MaxwellCusp.Spatial (rot gram gramDet cartDet chartHessian_eq normalizedDet)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def sites (s h : ℝ) (z n : Plane) : Sites where
  a i := -n.1*dx s z.1 i-n.2*dy h z.2 i
  b i := n.2*dx s z.1 i-n.1*dy h z.2 i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def state (s h : ℝ) (z n w : Plane) : P :=
  ((fun i => (raw s h z 0/raw s h w 0)*raw s h w i,n.1*(w.1-z.1)+n.2*(w.2-z.2)),
   -n.2*(w.1-z.1)+n.1*(w.2-z.2))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem state_cont (s h : ℝ) (z n : Plane) (nz : raw s h z 0 ≠ 0) :
    ContinuousAt (state s h z n) z := by
  unfold state
  have c i := (raw_cont s h i).continuousAt (x := z)
  fun_prop (disch := exact nz)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem state_charges (s h : ℝ) (z n p q : Plane) (hh : h ≠ 0) (sign : Triple)
    (sp : ∀ i, 0<sign i*coordinates s h p.1 p.2 i) (sq : ∀ i, 0<sign i*coordinates s h q.1 q.2 i)
    (eq : chargeMap s h p=chargeMap s h q) : (state s h z n p).1.1=(state s h z n q).1.1 := by
  funext i
  have e := same_raw s h sign p q hh sp sq eq i
  dsimp [state]
  linear_combination raw s h z 0*e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem state_inj (s h : ℝ) (z n : Plane) (un : n.1^2+n.2^2=1) : Function.Injective (state s h z n) := by
  intro p q eq
  have a := congrArg (fun v : P => v.1.2) eq
  have b := congrArg Prod.snd eq
  dsimp [state] at a b
  apply Prod.ext
  · linear_combination n.1*a-n.2*b-(p.1-q.1)*un
  · linear_combination n.2*a+n.1*b-(p.2-q.2)*un

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem displaced (s h : ℝ) (z n w : Plane) (i : Fin 3) :
    let S := sites s h z n
    let W := state s h z n w
    S.X W i= -n.1*dx s w.1 i-n.2*dy h w.2 i ∧ S.Y W i=n.2*dx s w.1 i-n.1*dy h w.2 i := by
  dsimp [Sites.X,Sites.Y,sites,state,dx,dy]; constructor <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem prescribed_force (s h : ℝ) (hh : h ≠ 0) (z n w : Plane) (un : n.1^2+n.2^2=1)
    (hl : ∀ i, coordinates s h w.1 w.2 i ≠ 0) :
    let S := sites s h z n
    let W := state s h z n w
    S.A W=0 ∧ S.B W=0 ∧
      S.Pxx W*S.N W-(S.M W)^2=(raw s h z 0/raw s h w 0)^2*detH s h w.1 w.2 := by
  let S := sites s h z n
  let W := state s h z n w
  let l := coordinates s h w.1 w.2
  let r i := Real.sqrt (radii s h w.1 w.2 i)
  let k := raw s h z 0/raw s h w 0
  let p := MaxwellCusp.Spatial.siteDx s w.1
  let q := MaxwellCusp.Spatial.siteDy h w.2
  have ep i : p i= -dx s w.1 i := by fin_cases i <;> dsimp [p,dx,MaxwellCusp.Spatial.siteDx] <;> ring
  have eq i : q i= -dy h w.2 i := by fin_cases i <;> dsimp [q,dy,MaxwellCusp.Spatial.siteDy] <;> ring
  have X i : S.X W i=rot p q n.1 n.2 i := by
    rw [(displaced s h z n w i).1]; dsimp [rot]; rw [ep,eq]; ring
  have Y i : S.Y W i=rot p q (-n.2) n.1 i := by
    rw [(displaced s h z n w i).2]; dsimp [rot]; rw [ep,eq]; ring
  have sq i : r i^2=p i^2+q i^2 := (Real.sq_sqrt (radii_pos_of_chamber _ _ w hh hl i).le).trans
    (by rw [ep,eq,radii_eq]; ring)
  have nr i : 0<r i := Real.sqrt_pos.mpr (radii_pos_of_chamber _ _ w hh hl i)
  have R i : S.R W i=r i := by
    unfold Sites.R; rw [X,Y]
    have e : (rot p q n.1 n.2 i)^2+(rot p q (-n.2) n.1 i)^2=(r i)^2 := by
      dsimp [rot]; linear_combination (p i^2+q i^2)*un-sq i
    rw [e,Real.sqrt_sq (nr i).le]
  have sum' (f g : Fin 3 → ℝ) (h : ∀ i, r i^3*f i=g i) :
      Sites.sum W f=k*∑ i,l i*g i := by
    unfold Sites.sum; rw [Finset.mul_sum]; apply Finset.sum_congr rfl
    intro i _
    change (k*(l i*r i^3))*f i=_
    linear_combination k*l i*h i
  obtain ⟨mass,bx,by',_⟩ := bary_moments s h w hh
  change ∑ i,l i=1 at mass
  have force (f : Fin 3 → ℝ) (U V : ℝ) (hf : ∀ i, f i=U*(-dx s w.1 i)+V*(-dy h w.2 i)) :
      Sites.sum W (fun i => fy (f i) (S.R W i))=0 := by
    rw [sum' _ f (by intro i; rw [R]; dsimp [fy]; field_simp [(nr i).ne'])]
    apply mul_eq_zero_of_right
    change ∑ i,l i*(-dx s w.1 i)=0 at bx
    change ∑ i,l i*(-dy h w.2 i)=0 at by'
    simp only [Fin.sum_univ_three,hf] at bx by' ⊢
    linear_combination U*bx+V*by'
  let wg i := l i/(p i^2+q i^2)
  have diag (f : Triple) :
      Sites.sum W (fun i => yy (f i) (S.R W i))=k*(3*gram wg f f-1) := by
    rw [sum' _ (fun i => 3*f i*f i/(r i)^2-1) (by intro i; rw [R]; dsimp [yy]; field_simp [(nr i).ne'])]
    congr 1
    dsimp [gram,wg]; simp only [Fin.sum_univ_three,← sq] at mass ⊢
    linear_combination -mass
  have cross : S.M W=k*(3*gram wg (S.X W) (S.Y W)) := by
    unfold Sites.M
    rw [sum' _ (fun i => 3*S.X W i*S.Y W i/(r i)^2) (by intro i; rw [R]; dsimp [hv]; field_simp [(nr i).ne']; ring)]
    dsimp [gram,wg]; simp only [Fin.sum_univ_three,← sq]; ring
  refine ⟨force _ n.1 n.2 (fun i => by rw [X]; dsimp [rot]; rw [ep,eq]),
    force _ (-n.2) n.1 (fun i => by rw [Y]; dsimp [rot]; rw [ep,eq]),?_⟩
  change S.Pxx W*S.N W-(S.M W)^2=k^2*detH s h w.1 w.2
  change _=k^2*MaxwellCusp.Spatial.chartHessian s h w.1 w.2
  rw [chartHessian_eq]
  change _=k^2*gramDet wg p q
  rw [← MaxwellCusp.Spatial.gramDet_rotation wg p q n.1 n.2 un,← funext X,← funext Y,
    Sites.Pxx,Sites.N,diag,diag,cross]
  dsimp [gramDet]; ring

end Local
end MaxwellCausticExtremum.Chart

namespace MaxwellCausticExtremum.Chart

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem boundary_local (s h : ℝ) (hh : 0<h) (sign : Triple) (z : Plane)
    (hz : ∀ i, 0<sign i*coordinates s h z.1 z.2 i) (crit : detH s h z.1 z.2=0) :
    ∃ U ∈ 𝓝 z, InjOn (chargeMap s h) (U ∩ {p : Plane |
      (∀ i, 0<sign i*coordinates s h p.1 p.2 i) ∧ 0≤detH s h p.1 p.2}) := by
  let l := coordinates s h z.1 z.2
  let r i := Real.sqrt (radii s h z.1 z.2 i)
  have hl i : l i ≠ 0 := right_ne_zero_of_mul (hz i).ne'
  have hp i := radii_pos_of_chamber s h z hh.ne' hl i
  have hr i : 0<r i := Real.sqrt_pos.mpr (hp i)
  have j := (critical_iff s h z.1 z.2 hh.ne' hl (fun i => (hp i).ne')).mpr crit
  obtain ⟨n,un,kn⟩ := unit_kernel (fderiv ℝ (chargeMap s h) z) j
  let S := Local.sites s h z n
  let p := Local.state s h z n
  let x := Cusp.X s h (z,n)
  let y := Cusp.Y s h (z,n)
  let base : ForceSection.P := ((fun i => l i*r i^3,0),0)
  have nz0 : raw s h z 0 ≠ 0 := mul_ne_zero (hl 0) (pow_ne_zero _ (hr 0).ne')
  have p0 : p z=base := by simp [p,base,Local.state,nz0]; rfl
  have ax i : S.a i=r i*x i := by
    change _=r i*(S.a i/r i)
    field_simp [(hr i).ne']
  have ay i : S.b i=r i*y i := by
    change _=r i*(S.b i/r i)
    field_simp [(hr i).ne']
  have rad i : r i^2=dx s z.1 i^2+dy h z.2 i^2 := (Real.sq_sqrt (hp i).le).trans (radii_eq ..)
  have unit i : x i^2+y i^2=1 := by
    change ((S.a i)/r i)^2+((S.b i)/r i)^2=1
    field_simp [(hr i).ne']; dsimp [S,Local.sites]
    linear_combination (dx s z.1 i^2+dy h z.2 i^2)*un-rad i
  have sep (i j : Fin 3) (ne : i≠j) : MaxwellCusp.Spatial.minor x y i j ≠ 0 := by
    intro zero
    apply displacement_separation s h z hh.ne' hl i j ne
    change (S.a i/r i)*(S.b j/r j)-(S.b i/r i)*(S.a j/r j)=0 at zero
    field_simp [(hr i).ne',(hr j).ne'] at zero
    dsimp [S,Local.sites] at zero
    linear_combination zero-(dx s z.1 i*dy h z.2 j-dy h z.2 i*dx s z.1 j)*un
  obtain ⟨mass,mx,my,_⟩ := bary_moments s h z hh.ne'
  change ∑ i,l i=1 at mass
  obtain ⟨xx,xy⟩ := (Cusp.kernel_iff s h z n hh.ne' hl un).mp kn
  change ∑ i,l i*x i^2=1/3 at xx
  change ∑ i,l i*x i*y i=0 at xy
  have yy : ∑ i,l i*y i^2=2/3 := by
    simp only [Fin.sum_univ_three] at mass xx ⊢
    linear_combination l 0*unit 0+l 1*unit 1+l 2*unit 2+mass-xx
  have force : (∑ i,l i*r i*x i)=0 ∧ (∑ i,l i*r i*y i)=0 := by
    simp only [Fin.sum_univ_three,mul_assoc,← ax,← ay] at mx my ⊢
    dsimp only [S,Local.sites,l] at *
    exact ⟨by linear_combination n.1*mx+n.2*my,by linear_combination -n.2*mx+n.1*my⟩
  obtain ⟨κ,_,scale⟩ := MaxwellCusp.Spatial.common_scale l r x y hl (fun i => (hr i).ne') sep xx xy yy force.1 force.2
  obtain ⟨Rb,Nb,Eb,Jb⟩ := S.base_jets l r x y hr unit ax ay mass xx xy yy
  have bzero : S.B base=0 := p0 ▸ (Local.prescribed_force s h hh.ne' z n z un hl).2.1
  have turn : S.E base ≠ 0 ∨ S.J base < 0 := by
    by_cases fold : MaxwellCusp.Spatial.cubicNull l r x=0
    · right
      rw [show S.J base=_ from Jb]
      exact MaxwellCusp.Spatial.cusp_quartic_negative l r x y κ (fun i => (hr i).ne') unit scale sep xx xy yy fold
    · exact Or.inl (Eb.trans_ne fold)
  have hR (i : Fin 3) : 0<S.R base i := (Rb i).trans_gt (hr i)
  obtain ⟨U,hU,inj⟩ := S.unique_near base hR bzero Nb turn
  have cP : Tendsto p (𝓝 z) (𝓝 base) := p0 ▸ Local.state_cont s h z n nz0
  have np : 0<S.N base := Nb.trans_gt zero_lt_one
  have openN : ∀ᶠ w in 𝓝 base, 0<S.N w := continuousAt_const.eventually_lt (S.base_smooth base hR).2.2.2.continuousAt np
  have near : ∀ᶠ w in 𝓝 z, p w ∈ U ∧ 0<S.N (p w) := cP (inter_mem hU openN)
  refine ⟨_,near,?_⟩
  rintro v ⟨⟨vU,vN⟩,sv,vJ⟩ w ⟨⟨wU,wN⟩,sw,wJ⟩ eq
  have pr (u : Plane) (su : ∀ i, 0<sign i*coordinates s h u.1 u.2 i)
      (nU : 0<S.N (p u)) (ju : 0≤detH s h u.1 u.2) : S.A (p u)=0 ∧ S.B (p u)=0 ∧ 0≤S.D (p u) := by
    obtain ⟨za,zb,val⟩ := Local.prescribed_force s h hh.ne' z n u un (fun i => right_ne_zero_of_mul (su i).ne')
    have id := S.determinant (p u) nU.ne'
    refine ⟨za,zb,nonneg_of_mul_nonneg_left ?_ nU⟩
    rw [id,val]
    exact mul_nonneg (sq_nonneg _) ju
  obtain ⟨Av,Bv,Dv⟩ := pr v sv vN vJ
  obtain ⟨Aw,Bw,Dw⟩ := pr w sw wN wJ
  exact Local.state_inj s h z n un (inj _ vU _ wU
    (Local.state_charges s h z n v w hh.ne' sign sv sw eq) Bv Bw Dv Dw (Av.trans Aw.symm))

end MaxwellCausticExtremum.Chart

end
end

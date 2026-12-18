import Conjectures.ArxivProblems.MaxwellThree.Part026

section

noncomputable section
open Set Real
namespace MaxwellCausticExtremum.Chart

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def imageVelocity (s h : ℝ) (hh : 0<h) (c : Fin 4) (t : ℝ) : Plane :=
  fderiv ℝ (chargeMap s h) (oval s h hh c t) (deriv (oval s h hh c) t)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem image_deriv (s h : ℝ) (hh : 0<h) (c : Fin 4) (t : ℝ) :
    HasDerivAt (chargeMap s h ∘ oval s h hh c) (imageVelocity s h hh c t) t := by
  have root : oval s h hh c t ∈ normalFiber s h c t := by rw [normalFiber_eq s h hh c]; rfl
  have hl i := right_ne_zero_of_mul (root.1 i).ne'
  have sm := chargeMap_smooth s h (oval s h hh c t) hl (fun i => (radii_pos_of_chamber _ _ _ hh.ne' hl i).ne')
  exact (sm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((oval_C1 s h hh c).differentiable (by simp) t).hasDerivAt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem collinear {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : Plane →L[ℝ] Y)
    (ne : L ≠ 0) (n v : Plane) (unit : n.1^2+n.2^2=1) (kn : L n=0) (kv : L v=0) :
    ∃ a : ℝ, v=a • n := by
  let d := n.1*v.2-n.2*v.1
  have eq : d=0 := by
    by_contra nz; apply ne; apply ContinuousLinearMap.ext; intro w
    let a := (v.2*w.1-v.1*w.2)/d
    let b := (-n.2*w.1+n.1*w.2)/d
    have e : w=a • n+b • v := by
      apply Prod.ext <;> dsimp [a,b] <;> field_simp [nz] <;> dsimp [d] <;> ring
    rw [e,map_add,map_smul,map_smul,kn,kv]; simp
  refine ⟨v.1*n.1+v.2*n.2,?_⟩
  apply Prod.ext <;> dsimp [d] at *
  · linear_combination -v.1*unit-n.2*eq
  · linear_combination -v.2*unit+n.1*eq

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem velocity_zero_iff (s h : ℝ) (hh : 0<h) (c : Fin 4) (t : ℝ) :
    imageVelocity s h hh c t=0 ↔ oval s h hh c t ∈ Cusp.source s h (chamberSigns c) := by
  let γ := oval s h hh c
  let z := γ t
  let v := deriv γ t
  let F := fderiv ℝ (chargeMap s h) z
  let J (z : Plane) := detH s h z.1 z.2
  let L := fderiv ℝ J z
  have root (u : ℝ) : γ u ∈ normalFiber s h c u := by rw [normalFiber_eq s h hh c]; rfl
  have data (u : ℝ) : (∀ i, 0 < chamberSigns c i*coordinates s h (γ u).1 (γ u).2 i) ∧ J (γ u)=0 :=
    (Set.ext_iff.mp (oval_range s h hh c) (γ u)).mp ⟨u,rfl⟩
  have hl i := right_ne_zero_of_mul ((root t).1 i).ne'
  have ne : L ≠ 0 := MaxwellCusp.Spatial.chart_gradient s h z.1 z.2 hh.ne' hl (data t).2
  have dif : DifferentiableAt ℝ J z := by
    by_contra nd; exact ne (fderiv_zero_of_not_differentiableAt nd)
  have vel : HasDerivAt γ v t := ((oval_C1 s h hh c).differentiable (by simp) t).hasDerivAt
  have kv : L v=0 := (dif.hasFDerivAt.comp_hasDerivAt t vel).unique
    (show HasDerivAt (J ∘ γ) 0 t by simpa only [Function.comp_def,(data _).2] using hasDerivAt_const t (0:ℝ))
  have jet (n : Plane) (unit : n.1^2+n.2^2=1) (kn : F n=0) :
      L n=MaxwellCusp.Spatial.cubicNull (coordinates s h z.1 z.2) (Cusp.radiusAt s h z) (Cusp.X s h (z,n)) := by
    have lin (x k : ℝ) : HasDerivAt (fun u : ℝ => x+u*k) k 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const k).const_add x
    have d := dif.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((lin z.1 n.1).prodMk (lin z.2 n.2)) (by simp)
    exact d.unique (Cusp.det_line_deriv s h z n hh.ne' hl unit kn)
  constructor
  · intro zero
    have nv : v ≠ 0 := oval_velocity_ne s h hh c t
    let R := sqrt (v.1^2+v.2^2)
    have hp : 0 < v.1^2+v.2^2 := by
      by_contra! e
      exact nv (Prod.ext (by change v.1=0; nlinarith [sq_nonneg v.2]) (by change v.2=0; nlinarith [sq_nonneg v.1]))
    have nr : R ≠ 0 := (sqrt_pos.mpr hp).ne'
    let n := R⁻¹ • v
    have un : n.1^2+n.2^2=1 := by
      dsimp [n]; field_simp [nr]; linarith only [show R^2=_ from sq_sqrt hp.le]
    change F v=0 at zero
    have kn : F n=0 := by simp [n,zero]
    obtain ⟨xx,xy⟩ := (Cusp.kernel_iff s h z n hh.ne' hl un).mp kn
    have cb := (jet n un kn).symm
    have kz : L n=0 := by simp [n,kv]
    rw [kz] at cb
    exact ⟨(z,n),⟨(data t).1,by
      change ((n.1^2+n.2^2-1,(_)-1/3),(_,_))=(0:Cusp.State)
      rw [un,xx,xy,cb]; simp⟩,rfl⟩
  · rintro ⟨⟨p,n⟩,hp,e⟩
    change p=z at e; subst p
    have un : n.1^2+n.2^2=1 := sub_eq_zero.mp (congrArg (fun z : Cusp.State => z.1.1) hp.2)
    have kn : F n=0 := (Cusp.kernel_iff s h z n hh.ne' hl un).mpr
      ⟨sub_eq_zero.mp (congrArg (fun z : Cusp.State => z.1.2) hp.2),congrArg (fun z : Cusp.State => z.2.1) hp.2⟩
    have Jn := (jet n un kn).trans (congrArg (fun z : Cusp.State => z.2.2) hp.2)
    obtain ⟨a,ha⟩ := collinear L ne n v un Jn kv
    change F v=0; simp [ha,kn]

end MaxwellCausticExtremum.Chart

end
end

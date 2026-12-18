import Conjectures.ArxivProblems.MaxwellThree.Part009

section

noncomputable section
namespace MaxwellCusp.Spatial

 


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cusp_tangent_derivative (l r x : ℝ → Triple) (y b : Triple) (t u v ω : ℝ)
    (hl : ∀ i, l t i ≠ 0) (hr : ∀ i, r t i ≠ 0)
    (unit : ∀ i, x t i^2+y i^2=1) (sep : ∀ i j, i ≠ j → minor (x t) y i j ≠ 0)
    (mass : ∑ i, l t i=1) (fx : ∑ i, l t i*r t i*x t i=0) (fy : ∑ i, l t i*r t i*y i=0)
    (bm : ∑ i, b i=0) (bx : ∑ i, b i*r t i*x t i=u) (by' : ∑ i, b i*r t i*y i=v)
    (xx : ∑ i, l t i*x t i^2=1/3) (xy : ∑ i, l t i*x t i*y i=0) (yy : ∑ i, l t i*y i^2=2/3)
    (cusp : cubicNull (l t) (r t) (x t)=0)
    (nullX : nullDerivative (l t) b (r t) (x t) y u v=0)
    (nullY : mixedEntryDerivative (l t) b (r t) (x t) y u v+ω=0)
    (dl : ∀ i, HasDerivAt (fun z => l z i) (b i) t)
    (dr : ∀ i, HasDerivAt (fun z => r z i) (-(x t i*u+y i*v)) t)
    (dx : ∀ i, HasDerivAt (fun z => x z i)
      ((x t i*(x t i*u+y i*v)-u)/r t i+ω*y i) t) :
    let Q := quarticNull (l t) (r t) (x t)-3*(cubicMixed (l t) (r t) (x t) y)^2
    v=0 ∧ ω= -u*cubicMixed (l t) (r t) (x t) y ∧ Q < 0 ∧
      HasDerivAt (fun z => cubicNull (l z) (r z) (x z)) (u*Q) t := by
  dsimp only
  obtain ⟨κ,nk,scale⟩ := common_scale (l t) (r t) (x t) y hl hr sep xx xy yy fx fy
  obtain ⟨j,m,_⟩ := homogeneous_jets (l t) (r t) (x t) y κ hr unit scale sep xx xy yy
  rw [cusp,mul_zero] at j
  have hB : B (x t) y=2*D (x t) := by linarith
  have grad := gradient_identity (l t) b (r t) (x t) y κ u v unit hr scale bm bx by' xx xy yy
  rw [nullX,hB] at grad
  have neg := cusp_quartic_negative (l t) (r t) (x t) y κ hr unit scale sep xx xy yy cusp
  have nonzero : C y-2*A (x t) y ≠ 0 := by
    have e := gradient_norm (x t) y
    rw [hB,sub_self] at e
    have p i : 0 < 2*x t i^2+y i^2 := by nlinarith only [unit i,sq_nonneg (x t i)]
    intro z
    rw [z] at e
    nlinarith only [e,mul_pos (mul_pos (p 0) (p 1)) (p 2)]
  have vz : v=0 := (mul_eq_zero.mp (show (C y-2*A (x t) y)*v=0 by linarith only [grad])).resolve_left nonzero
  rw [vz] at by' nullY dx dr ⊢
  have mixed := mixed_identity (l t) b (r t) (x t) y κ u 0 unit hr scale bx by' xx xy yy
  unfold mixedDerivative at mixed
  have rot : ω= -u*cubicMixed (l t) (r t) (x t) y := by
    apply mul_left_cancel₀ nk
    linear_combination κ*nullY-mixed+u*m
  refine ⟨rfl,rot,neg,?_⟩
  let c := Normal.offsetX (x t) y*u/κ
  have dl' (i : Fin 3) : b i=l t i*(c+3*u*x t i/r t i) := by
    have vel := Normal.bary_velocity (l t) (r t) (x t) y b κ u 0 unit scale mass fx fy bm bx by' i
    dsimp [c]
    field_simp [nk,hr i]
    linear_combination (r t i)*vel+3*u*l t i*x t i*scale i
  let M := cubicMixed (l t) (r t) (x t) y
  let third i := l t i*(15*(x t i)^3-9*x t i)/r t i
  let cross i := l t i*(15*(x t i)^2*y i-3*y i)/r t i
  let fourth i := l t i*(105*(x t i)^4-90*(x t i)^2+9)/(r t i)^2
  have term (i : Fin 3) : HasDerivAt (fun z => l z i*(15*(x z i)^3-9*x z i)/r z i)
      (u*fourth i+c*third i-3*u*M*cross i) t := by
    convert! ((dl i).mul ((((dx i).pow 3).const_mul 15).sub ((dx i).const_mul 9))).div (dr i) (hr i) using 1
    rw [dl',rot]
    dsimp [third,cross,fourth,M]
    field_simp [hr i]
    ring
  convert! HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => term i) using 1
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  change _ = u*quarticNull (l t) (r t) (x t)+c*cubicNull (l t) (r t) (x t)-3*u*M*M
  rw [cusp]; dsimp [M]; ring

end MaxwellCusp.Spatial

namespace MaxwellCusp.Spatial

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cusp_frame_rigid (l r x y : ℝ → Triple) (b : Triple) (t u v ω : ℝ)
    (hl : ∀ i, l t i ≠ 0) (hr : ∀ i, r t i ≠ 0)
    (unit : ∀ i, x t i^2+y t i^2=1) (sep : ∀ i j, i ≠ j → minor (x t) (y t) i j ≠ 0)
    (mass : ∑ i, l t i=1) (fx : ∑ i, l t i*r t i*x t i=0) (fy : ∑ i, l t i*r t i*y t i=0)
    (bm : ∑ i, b i=0) (bx : ∑ i, b i*r t i*x t i=u) (by' : ∑ i, b i*r t i*y t i=v)
    (xx : ∑ i, l t i*x t i^2=1/3) (xy : ∑ i, l t i*x t i*y t i=0) (yy : ∑ i, l t i*y t i^2=2/3)
    (cusp : cubicNull (l t) (r t) (x t)=0)
    (dl : ∀ i, HasDerivAt (fun z => l z i) (b i) t)
    (dr : ∀ i, HasDerivAt (fun z => r z i) (-(x t i*u+y t i*v)) t)
    (dx : ∀ i, HasDerivAt (fun z => x z i)
      ((x t i*(x t i*u+y t i*v)-u)/r t i+ω*y t i) t)
    (dy : ∀ i, HasDerivAt (fun z => y z i)
      ((y t i*(x t i*u+y t i*v)-v)/r t i-ω*x t i) t)
    (dxx : HasDerivAt (fun z => ∑ i, l z i*x z i^2) 0 t)
    (dxy : HasDerivAt (fun z => ∑ i, l z i*x z i*y z i) 0 t)
    (d3 : HasDerivAt (fun z => cubicNull (l z) (r z) (x z)) 0 t) :
    u=0 ∧ v=0 ∧ ω=0 := by
  have n := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (dl i).mul ((dx i).pow 2))).unique dxx
  have cross := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => ((dl i).mul (dx i)).mul (dy i))).unique dxy
  have nullX : nullDerivative (l t) b (r t) (x t) (y t) u v=0 := by
    dsimp [nullDerivative]
    simp only [Fin.sum_univ_three] at n xy ⊢
    dsimp at n
    linear_combination 3*n-6*ω*xy
  have nullY : mixedEntryDerivative (l t) b (r t) (x t) (y t) u v+ω=0 := by
    dsimp [mixedEntryDerivative]
    simp only [Fin.sum_univ_three] at cross xx yy ⊢
    dsimp at cross
    linear_combination 3*cross+3*ω*xx-3*ω*yy
  obtain ⟨vz,rot,neg,d⟩ := cusp_tangent_derivative l r x (y t) b t u v ω hl hr unit sep mass fx fy
    bm bx by' xx xy yy cusp nullX nullY dl dr dx
  have uz := (mul_eq_zero.mp (d.unique d3)).resolve_right neg.ne
  exact ⟨uz,vz,by simp [rot,uz]⟩

end MaxwellCusp.Spatial

end
end

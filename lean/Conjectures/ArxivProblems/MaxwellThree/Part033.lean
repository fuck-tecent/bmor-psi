import Conjectures.ArxivProblems.MaxwellThree.Part032

section

noncomputable section
open Set InnerProductSpace
namespace MaxwellCausticExtremum

namespace Frame
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def site (s h : ℝ) : Fin 3 → ℝ × ℝ := ![(0,0),(1,0),(s,h)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem point_site {a : Fin 3 → E} (T : Triangle a) (i : Fin 3) : point T (site T.s T.h i)=a i := by
  fin_cases i <;> simp [point,site,T.site_one,T.site_two]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def fromWeights {a : Fin 3 → E} (T : Triangle a) (l : Fin 3 → ℝ) : ℝ × ℝ :=
  (l 1+T.s*l 2,T.h*l 2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem weights_point {a : Fin 3 → E} (T : Triangle a) (l : Fin 3 → ℝ) (mass : ∑ i,l i=1) :
    point T (fromWeights T l)=∑ i,l i • a i := by
  simp only [Fin.sum_univ_three] at mass ⊢
  rw [T.site_one,T.site_two,show l 0=1-l 1-l 2 by linarith]
  dsimp [point,fromWeights]; module

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem chart_weights {a : Fin 3 → E} (T : Triangle a) (l : Fin 3 → ℝ) (mass : ∑ i,l i=1) :
    Chart.coordinates T.s T.h (fromWeights T l).1 (fromWeights T l).2=l := by
  simp only [Fin.sum_univ_three] at mass
  funext i; fin_cases i <;> dsimp [Chart.coordinates,fromWeights] <;> field_simp [T.h_pos.ne'] <;> linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem diff_site {a : Fin 3 → E} (T : Triangle a) (p : ℝ × ℝ) (i : Fin 3) :
    point T p-a i=T.d • (Chart.dx T.s p.1 i • T.u+Chart.dy T.h p.2 i • T.v) := by
  rw [← point_site T i]
  fin_cases i <;> dsimp [point,site,Chart.dx,Chart.dy] <;> module

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem dist_site {a : Fin 3 → E} (T : Triangle a) (p : ℝ × ℝ) (i : Fin 3) :
    ‖point T p-a i‖=T.d*Real.sqrt (Chart.radii T.s T.h p.1 p.2 i) := by
  have e := point_distance_sq T p (site T.s T.h i)
  rw [point_site] at e
  have rad : (p.1-(site T.s T.h i).1)^2+(p.2-(site T.s T.h i).2)^2=Chart.radii T.s T.h p.1 p.2 i := by
    fin_cases i <;> simp [site,Chart.radii]
  rw [rad] at e
  have pos : 0≤Chart.radii T.s T.h p.1 p.2 i := by rw [Chart.radii_eq]; positivity
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg T.d_pos.le (Real.sqrt_nonneg _))).mp
    (by rw [mul_pow,Real.sq_sqrt pos]; exact e)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge_coords {a : Fin 3 → E} (T : Triangle a) (p : Chart.Plane) (l : Fin 3 → ℝ)
    (el : Chart.coordinates T.s T.h p.1 p.2=l) (hl : ∀ i,l i ≠ 0) :
    logRatios (prescribed a (point T p) l)=Chart.chargeMap T.s T.h p := by
  let r := Chart.radii T.s T.h p.1 p.2
  have hp i := Chart.radii_pos_of_chamber _ _ p T.h_pos.ne' (el ▸ hl) i
  have eq (i : Fin 3) : Real.log |prescribed a (point T p) l i|=
      Chart.logCharge T.s T.h p.1 p.2 i+3*Real.log T.d := by
    rw [Chart.logCharge_eq _ _ _ _ i (el ▸ hl i) (hp i),el]
    simp only [prescribed,dist_site,mul_pow,Real.log_abs]
    have nzR : Real.sqrt (r i)^3 ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.mpr (hp i)).ne'
    rw [Real.log_mul (hl i) (mul_ne_zero (pow_ne_zero 3 T.d_pos.ne') nzR),
      Real.log_mul (pow_ne_zero 3 T.d_pos.ne') nzR,
      Real.log_mul (hl i) nzR,Real.log_pow]; ring
  have nz (i : Fin 3) : prescribed a (point T p) l i ≠ 0 :=
    mul_ne_zero (hl i) (by rw [dist_site]; exact pow_ne_zero _ (mul_ne_zero T.d_pos.ne' (Real.sqrt_pos.mpr (hp i)).ne'))
  apply Prod.ext <;> dsimp [logRatios,Chart.chargeMap] <;>
    rw [Real.log_abs,Real.log_div (nz _) (nz _)] <;>
    simp only [Real.log_abs] at eq <;> rw [eq,eq] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sheet_det_pos {a : Fin 3 → E} (T : Triangle a) (p : Chart.Plane) (l : Fin 3 → ℝ)
    (el : Chart.coordinates T.s T.h p.1 p.2=l) (hl : ∀ i,l i ≠ 0)
    (pos : positiveSheet a (point T p) l) : 0<Chart.detH T.s T.h p.1 p.2 := by
  let D := (affineSpan ℝ (range a)).direction
  have mem (z : Chart.Plane) : point T z ∈ affineSpan ℝ (range a) := (Set.ext_iff.mp (point_range T) _).mp ⟨z,rfl⟩
  have basis (z : Chart.Plane) : z.1 • T.u+z.2 • T.v ∈ D := by
    have d := (affineSpan ℝ (range a)).vsub_mem_direction (mem z) (mem (0,0))
    have tmp : T.d • (z.1 • T.u+z.2 • T.v) ∈ D := by simpa [point] using d
    simpa [smul_smul,T.d_pos.ne'] using D.smul_mem T.d⁻¹ tmp
  have pu := pos T.u (by simpa using basis (1,0)) T.v (by simpa using basis (0,1))
    (norm_ne_zero_iff.mp (T.unit_u.trans_ne one_ne_zero)) (by
      intro t eq
      have e := congrArg (fun w => ⟪w,T.v⟫_ℝ) eq
      simp [inner_add_left,real_inner_smul_left,T.perp,T.unit_v] at e)
  have vu := (real_inner_comm T.u T.v).trans T.perp
  let r := Chart.radii T.s T.h p.1 p.2
  let x := Chart.dx T.s p.1
  let y := Chart.dy T.h p.2
  have hp (i : Fin 3) : 0 < r i := Chart.radii_pos_of_chamber _ _ p T.h_pos.ne' (el ▸ hl) i
  have iu i : ⟪siteUnit a (point T p) i,T.u⟫_ℝ=x i/Real.sqrt (r i) := by
    unfold siteUnit
    rw [dist_site,diff_site]
    simp [x,r,inner_add_left,real_inner_smul_left,vu,T.unit_u,div_eq_mul_inv,mul_comm,mul_left_comm]
    field_simp [T.d_pos.ne']
  have iv i : ⟪siteUnit a (point T p) i,T.v⟫_ℝ=y i/Real.sqrt (r i) := by
    unfold siteUnit
    rw [dist_site,diff_site]
    simp [y,r,inner_add_left,real_inner_smul_left,T.perp,T.unit_v,div_eq_mul_inv,mul_comm,mul_left_comm]
    field_simp [T.d_pos.ne']
  let G (f g : Fin 3 → ℝ) := ∑ i,l i/r i*f i*g i
  have entry (f g : Fin 3 → ℝ) :
      (∑ i,l i*(f i/Real.sqrt (r i))*(g i/Real.sqrt (r i)))=G f g := by
    apply Finset.sum_congr rfl; intro i _
    rw [show l i*(f i/Real.sqrt (r i))*(g i/Real.sqrt (r i))=l i*f i*g i/Real.sqrt (r i)^2 by ring,
      Real.sq_sqrt (hp i).le]; ring
  simp only [normalizedForm,iu,iv,entry,real_inner_self_eq_norm_sq,T.unit_u,T.unit_v,one_pow,T.perp,sub_zero] at pu
  change 0 < (3*G x x-1)*(3*G y y-1)-(3*G x y)^2 at pu
  unfold Chart.detH
  rw [el]
  convert! pu using 1
  simp [G,x,y,r,Chart.dx,Chart.dy,Fin.sum_univ_three,pow_two,mul_assoc,Matrix.cons_val_two]

end Frame

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem extremum_of_chart_injective
    (inj : ∀ s h : ℝ, 0<h → ∀ c : Fin 4, InjOn (Chart.chargeMap s h)
      {p | (∀ i, 0<Chart.chamberSigns c i*Chart.coordinates s h p.1 p.2 i) ∧ 0≤Chart.detH s h p.1 p.2}) :
    ∀ (q : Fin 3 → ℝ) (a : Fin 3 → E), AffineIndependent ℝ a → (∀ i, q i ≠ 0) →
      (∀ x ∈ MaxwellThreeData.equilibria q a, MaxwellThreeData.HasNondegenerateHessianAt
        (MaxwellThreeData.potential q a) x) →
      let P := (affineSpan ℝ (range a) : Set E)
      {x | x ∈ P ∧ x ∈ MaxwellThreeData.equilibria q a ∧
        IsLocalExtrOn (MaxwellThreeData.potential q a) P x}.encard ≤ 1 := by
  apply extremum_count_of_sheet_injectivity
  intro a ha x y l m ls lx ms mx _ _ nl nm nv same px py eq
  obtain ⟨T⟩ := Frame.exists_triangle ha
  let p := Frame.fromWeights T l
  let r := Frame.fromWeights T m
  have ep : Frame.point T p=x := (Frame.weights_point T l ls).trans lx
  have er : Frame.point T r=y := (Frame.weights_point T m ms).trans mx
  have el := Frame.chart_weights T l ls
  have em := Frame.chart_weights T m ms
  have ch : ∃ c : Fin 4, ∀ i, 0<Chart.chamberSigns c i*l i := by
    unfold nonvertex at nv
    by_cases a : l 0 < 0
    · have b : 0<l 1 := by grind
      have d : 0<l 2 := by grind
      exact ⟨1,by intro i; fin_cases i <;> norm_num [Chart.chamberSigns,Matrix.cons_val_two] <;> assumption⟩
    have ap : 0<l 0 := lt_of_le_of_ne (le_of_not_gt a) (Ne.symm (nl 0))
    by_cases b : l 1 < 0
    · have d : 0<l 2 := by grind
      exact ⟨2,by intro i; fin_cases i <;> norm_num [Chart.chamberSigns,Matrix.cons_val_two] <;> assumption⟩
    have bp : 0<l 1 := lt_of_le_of_ne (le_of_not_gt b) (Ne.symm (nl 1))
    by_cases d : l 2 < 0
    · exact ⟨3,by
        intro i; fin_cases i
        · change 0 < (1:ℝ)*l 0; simpa using ap
        · change 0 < (1:ℝ)*l 1; simpa using bp
        · change 0 < (-1:ℝ)*l 2; simpa using d⟩
    have dp : 0<l 2 := lt_of_le_of_ne (le_of_not_gt d) (Ne.symm (nl 2))
    exact ⟨0,by intro i; fin_cases i <;> norm_num [Chart.chamberSigns,Matrix.cons_val_two] <;> assumption⟩
  obtain ⟨c,hc⟩ := ch
  have mc i : 0<Chart.chamberSigns c i*m i := by
    rcases mul_pos_iff.mp (hc i) with ⟨sl,lp⟩|⟨sl,ln⟩
    · exact mul_pos sl ((same i).mp lp)
    · exact mul_pos_of_neg_of_neg sl (lt_of_le_of_ne (le_of_not_gt fun h => ln.not_gt ((same i).mpr h)) (nm i))
  rw [← ep] at px
  rw [← er] at py
  rw [← ep,← er] at eq ⊢
  have e : p=r := inj T.s T.h T.h_pos c (by
    exact ⟨el ▸ hc,(Frame.sheet_det_pos T p l el nl px).le⟩) (by
    exact ⟨em ▸ mc,(Frame.sheet_det_pos T r m em nm py).le⟩)
    (by rwa [← Frame.charge_coords T p l el nl,← Frame.charge_coords T r m em nm])
  rw [e]
end MaxwellCausticExtremum

end
end

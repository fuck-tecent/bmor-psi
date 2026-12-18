import Conjectures.ArxivProblems.MaxwellThree.Part030

section

noncomputable section

open InnerProductSpace
namespace MaxwellCausticExtremum.Frame

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
abbrev E := EuclideanSpace ℝ (Fin 3)

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
structure Triangle (a : Fin 3 → E) where
  u : E
  v : E
  d : ℝ
  s : ℝ
  h : ℝ
  d_pos : 0 < d
  h_pos : 0 < h
  unit_u : ‖u‖ = 1
  unit_v : ‖v‖ = 1
  perp : ⟪u,v⟫_ℝ = 0
  site_one : a 1 = a 0 + d • u
  site_two : a 2 = a 0 + d • (s • u + h • v)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def point {a : Fin 3 → E} (T : Triangle a) (p : ℝ × ℝ) : E :=
  a 0 + T.d • (p.1 • T.u + p.2 • T.v)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exists_triangle {a : Fin 3 → E} (ha : AffineIndependent ℝ a) : Nonempty (Triangle a) := by
  let A := a 1-a 0
  let B := a 2-a 0
  let d := ‖A‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (ha.injective.ne (by decide)))
  let u := d⁻¹ • A
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,d,hd.ne']
  have hA : d • u = A := by simp [u,smul_smul,hd.ne']
  let z := ⟪u,B⟫_ℝ
  let C := B-z • u
  have hC : C ≠ 0 := by
    intro hz
    have eq : B = (z*d⁻¹) • A := by
      rw [mul_smul]
      exact sub_eq_zero.mp hz
    let S := affineSpan ℝ (a '' (Set.univ \ {2}))
    have mem (i : Fin 3) (hi : i ≠ 2) : a i ∈ S := subset_affineSpan ℝ _ ⟨i,⟨Set.mem_univ _,hi⟩,rfl⟩
    have hmem := S.smul_vsub_vadd_mem (z*d⁻¹) (mem 1 (by decide)) (mem 0 (by decide)) (mem 0 (by decide))
    change (z*d⁻¹) • A + a 0 ∈ S at hmem
    rw [← eq] at hmem
    exact ha.notMem_affineSpan_sdiff 2 Set.univ (by simpa [B] using hmem)
  let k := ‖C‖
  have hk : 0 < k := norm_pos_iff.mpr hC
  let v := k⁻¹ • C
  have hv : ‖v‖ = 1 := by simp [v,k,norm_smul,hC]
  have hCv : k • v = C := by simp [v,smul_smul,hk.ne']
  have perp : ⟪u,v⟫_ℝ = 0 := by
    simp [v,C,inner_sub_right,real_inner_smul_right,hu,z]
  refine ⟨⟨u,v,d,z/d,k/d,hd,div_pos hk hd,hu,hv,perp,?_,?_⟩⟩
  · rw [hA]; dsimp [A]; abel
  · simp only [smul_add,smul_smul,mul_div_cancel₀ _ hd.ne',hCv]
    dsimp [C,B]
    abel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem point_distance_sq {a : Fin 3 → E} (T : Triangle a) (p q : ℝ × ℝ) :
    ‖point T p - point T q‖^2 = T.d^2*((p.1-q.1)^2+(p.2-q.2)^2) := by
  have h : point T p - point T q = T.d • ((p.1-q.1) • T.u + (p.2-q.2) • T.v) := by
    unfold point
    module
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_pos T.d_pos,mul_pow]
  congr 1
  rw [← real_inner_self_eq_norm_sq]
  have uu : ⟪T.u,T.u⟫_ℝ = 1 := by simp [T.unit_u]
  have vv : ⟪T.v,T.v⟫_ℝ = 1 := by simp [T.unit_v]
  have vu : ⟪T.v,T.u⟫_ℝ = 0 := (real_inner_comm T.u T.v).trans T.perp
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    uu,vv,vu,T.perp]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem point_range {a : Fin 3 → E} (T : Triangle a) :
    Set.range (point T) = (affineSpan ℝ (Set.range a) : Set E) := by
  let P := affineSpan ℝ (Set.range a)
  have mem (i : Fin 3) : a i ∈ P := subset_affineSpan ℝ _ ⟨i,rfl⟩
  have ae : T.d • T.u = a 1 - a 0 := by rw [T.site_one]; abel
  have be : T.d • (T.s • T.u+T.h • T.v) = a 2 - a 0 := by rw [T.site_two]; abel
  ext x
  constructor
  · rintro ⟨⟨u,v⟩,rfl⟩
    let b := v/T.h
    let c := u-b*T.s
    have e : point T (u,v) = (c • (a 1-a 0)+b • (a 2-a 0))+a 0 := by
      rw [← ae, ← be]
      unfold point
      simp only [smul_add,smul_smul]
      have h : b*T.h=v := div_mul_cancel₀ _ T.h_pos.ne'
      dsimp only [c]
      rw [← h]
      module
    rw [e]
    exact P.vadd_mem_of_mem_direction (P.direction.add_mem
      (P.direction.smul_mem _ (P.vsub_mem_direction (mem 1) (mem 0)))
      (P.direction.smul_mem _ (P.vsub_mem_direction (mem 2) (mem 0)))) (mem 0)
  · intro hx
    obtain ⟨l,hs,hl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx
    refine ⟨(l 1+l 2*T.s,l 2*T.h),?_⟩
    rw [hl,Finset.affineCombination_eq_linear_combination _ _ _ hs,Fin.sum_univ_three,T.site_one,T.site_two]
    rw [Fin.sum_univ_three] at hs
    have e : l 0 = 1-l 1-l 2 := by linarith
    rw [e]
    unfold point
    module

end MaxwellCausticExtremum.Frame

end
end

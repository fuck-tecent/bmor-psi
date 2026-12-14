import Conjectures.Erdos.P838.GeoSlope

noncomputable section
open Finset
open scoped Classical
namespace Erdos838

def shear (t : ℝ) : Pt ≃ₗ[ℝ] Pt where
  toFun a := point (x a + t * y a) (y a)
  invFun a := point (x a - t * y a) (y a)
  left_inv a := by
    apply point_ext
    · simp
    · simp
  right_inv a := by
    apply point_ext
    · simp
    · simp
  map_add' a b := by
    apply point_ext
    · simp only [x_point, PiLp.add_apply]
      ring
    · simp [PiLp.add_apply]
  map_smul' r a := by
    apply point_ext
    · simp only [x_point, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    · simp [PiLp.smul_apply]

@[simp] theorem x_shear (t : ℝ) (a : Pt) : x (shear t a) = x a + t * y a := rfl

theorem convexPos_map_iff (e : Pt ≃ₗ[ℝ] Pt) (S : Finset Pt) :
    ConvexPos (S.map e.toEmbedding) ↔ ConvexPos S := by
  have hset (a : Pt) : ((S.map e.toEmbedding : Finset Pt) : Set Pt) \ {e a} =
      e '' ((S : Set Pt) \ {a}) := by
    rw [Set.image_sdiff e.injective, Set.image_singleton, Finset.coe_map]
    rfl
  have hhull (a : Pt) : convexHull ℝ (((S.map e.toEmbedding : Finset Pt) : Set Pt) \ {e a}) =
      e '' convexHull ℝ ((S : Set Pt) \ {a}) := by
    rw [hset]
    exact (e.toLinearMap.image_convexHull _).symm
  constructor
  · intro h a ha hmem
    apply h (e a) (mem_map.mpr ⟨a, ha, rfl⟩)
    rw [hhull]
    exact ⟨a, hmem, rfl⟩
  · intro h b hb hmem
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
    change e a ∈ convexHull ℝ (((S.map e.toEmbedding : Finset Pt) : Set Pt) \ {e a}) at hmem
    rw [hhull] at hmem
    obtain ⟨p, hp, hpa⟩ := hmem
    exact h a ha (e.injective hpa ▸ hp)

theorem numConvex_map (e : Pt ≃ₗ[ℝ] Pt) (P : Finset Pt) :
    numConvex (P.map e.toEmbedding) = numConvex P := by
  let E : Finset Pt ↪ Finset Pt := ⟨Finset.map e.toEmbedding, Finset.map_injective _⟩
  unfold numConvex
  rw [← card_map (s := P.powerset.filter ConvexPos) E]
  congr 1
  ext T
  constructor
  · intro h
    obtain ⟨hsub, hconv⟩ := mem_filter.mp h
    obtain ⟨S, hs, rfl⟩ := subset_map_iff.mp (mem_powerset.mp hsub)
    exact mem_map.mpr ⟨S, mem_filter.mpr ⟨mem_powerset.mpr hs, (convexPos_map_iff e S).mp hconv⟩, rfl⟩
  · intro h
    obtain ⟨S, hs, hST⟩ := mem_map.mp h
    change S.map e.toEmbedding = T at hST
    subst T
    obtain ⟨hsub, hconv⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hsub)),
      (convexPos_map_iff e S).mpr hconv⟩

theorem NonTrilinear.map {P : Finset Pt} (hP : NonTrilinear P) (e : Pt ≃ₗ[ℝ] Pt) :
    NonTrilinear (P.map e.toEmbedding) := by
  intro S hsub hcard hcol
  obtain ⟨T, hT, rfl⟩ := subset_map_iff.mp hsub
  apply hP T hT (by simpa using hcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol ⊢
  obtain ⟨p, v, hv⟩ := hcol
  refine ⟨e.symm p, e.symm v, ?_⟩
  intro a ha
  obtain ⟨r, hr⟩ := hv (e a) (mem_map.mpr ⟨a, ha, rfl⟩)
  refine ⟨r, ?_⟩
  change e a = r • v + p at hr
  change a = r • e.symm v + e.symm p
  simpa using congrArg e.symm hr

theorem exists_shear_inj (P : Finset Pt) :
    ∃ t : ℝ, Set.InjOn x (P.map (shear t).toEmbedding : Set Pt) := by
  let forbidden : Finset ℝ := (P ×ˢ P).image (fun ab => (x ab.2 - x ab.1) / (y ab.1 - y ab.2))
  obtain ⟨t, ht⟩ := forbidden.finite_toSet.exists_notMem
  refine ⟨t, ?_⟩
  intro a ha b hb he
  obtain ⟨u, hu, rfl⟩ := mem_map.mp ha
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hb
  change x (shear t u) = x (shear t v) at he
  simp only [x_shear] at he
  by_cases hy : y u = y v
  · have hx : x u = x v := by linarith only [he, congrArg (t * ·) hy]
    rw [point_ext hx hy]
  · exfalso
    apply ht
    change t ∈ forbidden
    apply mem_image.mpr
    refine ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, ?_⟩
    symm
    apply (eq_div_iff (sub_ne_zero.mpr hy)).mpr
    linear_combination he

theorem exists_regular_same_counts {P : Finset Pt} (hP : NonTrilinear P) :
    ∃ Q : Finset Pt, Q.card = P.card ∧ Regular Q ∧ numConvex Q = numConvex P := by
  obtain ⟨t, ht⟩ := exists_shear_inj P
  refine ⟨P.map (shear t).toEmbedding, card_map _, ⟨ht, ?_⟩, numConvex_map _ _⟩
  intro a ha b hb c hc hab hbc
  exact (hP.map (shear t)).slope_ne ha hb hc hab hbc

end Erdos838

import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.FibreDefs
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.QuadEq
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Normalize

/-! A regular frame is one of at most eight orderings of a valid parameter tuple. -/

open Finset
namespace ProbeSieve

private theorem swap_gate {N A B : ℕ} (h : Gate N A B) : Gate N B A := by
  intro s t hs ht
  rw [add_right_comm]
  exact h t s ht hs

private theorem gates_of_forms {N u v h g : ℕ} {q : Quad}
    (hm : q ∈ forms u v h g) (ha : Gate N q.1.1 q.1.2) (hb : Gate N q.2.1 q.2.2) :
    Gate N (g*u) (h*v) ∧ Gate N (g*v) (h*u) := by
  simp only [forms, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    constructor <;> first | exact ha | exact hb | exact swap_gate ha | exact swap_gate hb

private theorem param_of_forms {N u v h g : ℕ} {q : Quad}
    (hb : ValidBase N u v h) (hg : g < Width N u) (hm : q ∈ forms u v h g)
    (h₁ : Gate N q.1.1 q.1.2) (h₂ : Gate N q.2.1 q.2.2) :
    ((u,v),(h,g)) ∈ params N := by
  classical
  obtain ⟨hv,hvu,hs,hh,hhu⟩ := hb
  have hu : 0 < u := by omega
  have hw : h < Width N u := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hu).mpr hhu.le)
  refine mem_biUnion.mpr ⟨u, mem_Icc.mpr ⟨by omega, Nat.le_sqrt.mpr (by
    rwa [← pow_two])⟩, ?_⟩
  refine mem_biUnion.mpr ⟨v, mem_Icc.mpr ⟨hv, by omega⟩, ?_⟩
  refine mem_biUnion.mpr ⟨h, mem_filter.mpr ⟨mem_range.mpr hw, hv, hvu, hs, hh, hhu⟩, ?_⟩
  exact mem_image.mpr ⟨g, mem_filter.mpr ⟨mem_range.mpr hg, gates_of_forms hm h₁ h₂⟩, rfl⟩

private theorem forms_card (u v h g : ℕ) : (forms u v h g).card ≤ 8 := by
  unfold forms
  iterate 7
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact (card_singleton _).le

theorem frames
    (N : ℕ) : ((off N).image (frame N)).card ≤ 8 * (params N).card := by
  classical
  let out (q : Quad) := forms q.1.1 q.1.2 q.2.1 q.2.2
  rw [mul_comm]
  refine (card_le_card ?_).trans (card_biUnion_le_card_mul (params N) out 8
    (fun _ _ => forms_card _ _ _ _))
  intro q hq
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hq
  obtain ⟨ht, hr⟩ := mem_filter.mp ht
  obtain ⟨ha,hb,h₁⟩ := quad_gate ht (frame N t).1 (mem_insert_self _ _)
  obtain ⟨hc,hd,h₂⟩ := quad_gate ht (frame N t).2 (by simp)
  obtain ⟨u,v,h,g,hb',hg,hm⟩ := normalize ha hb hc hd (quad_eq ht) hr
  exact mem_biUnion.mpr ⟨((u,v),(h,g)), param_of_forms hb' hg hm h₁ h₂, hm⟩

end ProbeSieve

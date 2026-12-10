import Mathlib
import Conjectures.Goldbach.KcTargetThm12Existence.StoreAllCounts

open ChowlaRUON ChowlaRMC Classical

noncomputable section

namespace KcThm26.CM.MomentParams

variable (P : MomentParams)

/-- With fixed second label, column label and frame coordinate, the number of pairs is bounded
by the determinant fibre at that column. -/
theorem coordinate_fiber_card {m : ℕ} (n : P.Memory) (r : P.StoreRow) (hs : 0 < P.s)
    (S : Finset (P.states × P.StoreRow)) (c c' : ℕ) (x : ℤ)
    (hS : ∀ v ∈ S, P.liveInBlock m n r v.1 ∧ P.liveInBlock m n v.2 v.1 ∧
      v.1.val.2 = c ∧ v.2.1.1.val.2 = c' ∧ coord r.1.1.val.1 v.1.val.1 = x) :
    S.card ≤ 33 := by
  classical
  obtain hEmpty | ⟨v₀, hv₀⟩ := S.eq_empty_or_nonempty
  · simp [hEmpty]
  let f : (P.states × P.StoreRow) → Vertex := fun v => v.2.1.1.val
  have hpos (v : P.states × P.StoreRow) (hv : v ∈ S) : v.1 = v₀.1 := by
    obtain ⟨h, _, hc, _, hx⟩ := hS v hv
    obtain ⟨h₀, _, hc₀, _, hx₀⟩ := hS v₀ hv₀
    apply Subtype.ext
    apply Prod.ext ?_ (hc.trans hc₀.symm)
    apply coord_injective (P.state_props r.1.1.property).1 (hx.trans hx₀.symm)
    exact h.2.2.1.trans (by rw [hc, ← hc₀]; exact h₀.2.2.1.symm)
  have hf : Set.InjOn f (S : Set (P.states × P.StoreRow)) := by
    intro v hv w hw he
    have hvw : v.1 = w.1 := (hpos v hv).trans (hpos w hw).symm
    have hleft := (hS v hv).2.1
    have hright := (hS w hw).2.1
    rw [← hvw] at hright
    exact Prod.ext hvw (P.liveRow_inj_vertex hleft hright he)
  rw [← Finset.card_image_of_injOn hf]
  apply P.raw_fixed_product (c := c') v₀.1.property hs
  intro z hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
  refine ⟨v.2.1.1.property, (hS v hv).2.2.2.1, ?_⟩
  rw [← hpos v hv]
  have hraw := (hS v hv).2.1.2.2.1
  unfold rawDet at hraw ⊢
  rw [det_flip v.2.1.1.val.1 v.1.val.1]
  linear_combination -hraw

end KcThm26.CM.MomentParams

import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStar
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutLimits

/- BrickAuxStarLift -/
section

/-! Lift a three-part decomposition without assuming distinct labels.
The multiset lifting argument uses the label lemmas of Goldbach-Proofs,
WeakChenLi2026S2SieveLower.CutLimits (Apache-2.0). -/

open Finset
open private Wang2.Sort.split_labels from
  Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutLimits

namespace EXBrick.Star

theorem lift_labels {ι : Type*} (v : ι → ℝ) (xs : List ι) {l w d : Multiset ℝ}
    (he : (xs.map v : Multiset ℝ) = l + w + d) :
    ∃ L W D : List ι, xs.Perm (L ++ W ++ D) ∧
      (L.map v : Multiset ℝ) = l ∧ (W.map v : Multiset ℝ) = w ∧ (D.map v : Multiset ℝ) = d := by
  rw [← Multiset.map_coe] at he
  obtain ⟨lw,D,es,ew,rfl⟩ := Wang2.Sort.split_labels he
  obtain ⟨L,W,el,rfl,rfl⟩ := Wang2.Sort.split_labels ew
  refine ⟨L.toList,W.toList,D.toList,?_,?_⟩
  · apply Multiset.coe_eq_coe.mp
    simp only [← Multiset.coe_add,Multiset.coe_toList]
    rw [es,el]
  · simp only [← Multiset.map_coe,Multiset.coe_toList,and_self]

theorem lift_limits {ν : ℝ} {r : ℕ} (v : Fin r → ℝ) {l w d : Multiset ℝ}
    (he : univ.val.map v = l + w + d) (hl : BB.Pack.Limits ν l.sum w.sum d.sum) :
    ∃ L W D : List (Fin r), (List.finRange r).Perm (L ++ W ++ D) ∧
      BB.Pack.Limits ν (WangS1.Split.mass v L) (WangS1.Split.mass v W) (WangS1.Split.mass v D) := by
  have hx : ((List.finRange r).map v : Multiset ℝ) = l + w + d := by
    rw [← Multiset.map_coe]
    exact he
  obtain ⟨L,W,D,hs,rfl,rfl,rfl⟩ := lift_labels v _ hx
  exact ⟨L,W,D,hs,by simpa only [Multiset.sum_coe, WangS1.Split.mass] using hl⟩

theorem erase_zero {ν : ℝ} {s l w d : Multiset ℝ}
    (he : (0:ℝ) ::ₘ s = l+w+d) (hl : State ν l.sum w.sum d.sum) :
    ∃ L W D : Multiset ℝ, s = L+W+D ∧ State ν L.sum W.sum D.sum := by
  have h : (0:ℝ) ∈ l+w+d := he ▸ Multiset.mem_cons_self 0 s
  rw [Multiset.mem_add, Multiset.mem_add] at h
  rcases h with (h | h) | h
  · obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem h
    rw [Multiset.cons_add,Multiset.cons_add,Multiset.cons_inj_right] at he
    exact ⟨L,w,d,he,by simpa using hl⟩
  · obtain ⟨W,rfl⟩ := Multiset.exists_cons_of_mem h
    rw [Multiset.add_cons,Multiset.cons_add,Multiset.cons_inj_right] at he
    exact ⟨l,W,d,he,by simpa using hl⟩
  · obtain ⟨D,rfl⟩ := Multiset.exists_cons_of_mem h
    rw [Multiset.add_cons,Multiset.cons_inj_right] at he
    exact ⟨l,w,D,he,by simpa using hl⟩

end EXBrick.Star

end

import Conjectures.MathEncyclopedia.SumnerTournament.Part007

section
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut

variable {W : Type}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def reach (D : W → W → Prop) (S : Finset W) (top : W) :=
  S.filter (Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D x y) top)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def missed (D : W → W → Prop) (S : Finset W) (top : W) :=
  S \ (reach D S top ∪ reach (flip D) S top)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def reachQuota (D : W → W → Prop) (S : Finset W) (top : W) :=
  (outLeaves D (reach D S top)).card + (outLeaves (flip D) (reach (flip D) S top)).card
  - (missed D S top).card - 2

variable {D : W → W → Prop} {S : Finset W} {top x y : W}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem reach_root (h : top ∈ S) : top ∈ reach D S top :=
  mem_filter.mpr ⟨h,.refl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem reach_subset : reach D S top ⊆ S := filter_subset _ _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem reach_step (hx : x ∈ reach D S top) (hy : y ∈ S) (d : D x y) :
    y ∈ reach D S top :=
  mem_filter.mpr ⟨hy,(mem_filter.mp hx).2.tail ⟨reach_subset hx,hy,d⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem reach_outward (h : top ∈ S) : Outward D (reach D S top) top := by
  refine ⟨reach_root h,?_⟩
  intro y hy hne
  cases (mem_filter.mp hy).2 with
  | refl => exact (hne rfl).elim
  | tail p e => exact ⟨_,mem_filter.mpr ⟨e.1,p⟩,e.2.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem reach_induction {P : W → Prop} (base : P top)
    (step : ∀ u v, u ∈ reach D S top → v ∈ reach D S top → D u v → P u → P v)
    (hx : x ∈ reach D S top) : P x := by
  have p := (mem_filter.mp hx).2
  clear hx
  induction p with
  | refl => exact base
  | tail p e ih =>
    exact step _ _ (mem_filter.mpr ⟨e.1,p⟩) (mem_filter.mpr ⟨e.2.1,p.tail e⟩) e.2.2 ih

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem reach_mono {A : Finset W} (h : top ∈ S) (sub : S ⊆ A) :
    reach D S top ⊆ reach D A top := by
  intro x hx
  exact reach_induction (P := fun x => x ∈ reach D A top) (reach_root (sub h))
    (fun _ _ _ hv d u => reach_step u (sub (reach_subset hv)) d) hx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem outLeaves_subset : outLeaves D S ⊆ S := filter_subset _ _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem outLeaves_reach (hx : x ∈ reach D S top) :
    x ∈ outLeaves D (reach D S top) ↔ ¬∃ y ∈ S, D x y := by
  rw [outLeaves,mem_filter,and_iff_right hx]
  apply not_congr
  constructor
  · rintro ⟨y,hy,d⟩
    exact ⟨y,reach_subset hy,d⟩
  · rintro ⟨y,hy,d⟩
    exact ⟨y,reach_step hx hy d,d⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missed_reverse : missed (flip D) S top = missed D S top := by
  unfold missed
  rw [union_comm]
  rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem reachQuota_reverse : reachQuota (flip D) S top = reachQuota D S top := by
  unfold reachQuota
  rw [missed_reverse,add_comm]
  rfl

end SumnerCut
end

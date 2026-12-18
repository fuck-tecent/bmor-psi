import Conjectures.MathEncyclopedia.SumnerTournament.Part002

section
open Finset
namespace SumnerCut
variable {W V : Type*}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
structure Tournament (R : V → V → Prop) (U : Finset V) : Prop where
  irrefl : ∀ ⦃x⦄, x ∈ U → ¬R x x
  arc : ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → x ≠ y → (R x y ↔ ¬R y x)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
instance decReverse (R : V → V → Prop) [DecidableRel R] : DecidableRel (flip R) :=
  fun i j => inferInstanceAs (Decidable (R j i))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def wins (R : V → V → Prop) [DecidableRel R] (U : Finset V) (x : V) :=
  U.filter (R x)

variable {R : V → V → Prop} {U A : Finset V}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Tournament.reverse (tour : Tournament R U) : Tournament (flip R) U :=
  ⟨tour.irrefl,fun _ h _ k e => tour.arc k h (Ne.symm e)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Tournament.restrict (tour : Tournament R U) (sub : A ⊆ U) : Tournament R A :=
  ⟨fun _ x => tour.irrefl (sub x), fun _ x _ y => tour.arc (sub x) (sub y)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Tournament.degrees [DecidableRel R] (tour : Tournament R U) {x : V} (hx : x ∈ U) :
    (wins R U x).card + (wins (flip R) U x).card + 1 = U.card := by
  classical
  have sep : Disjoint (wins R U x) (wins (flip R) U x) := by
    rw [disjoint_left]
    intro y hy h
    obtain ⟨a,b⟩ := mem_filter.mp hy
    have ne : x ≠ y := by rintro rfl; exact tour.irrefl hx b
    exact (tour.arc hx a ne).mp b (mem_filter.mp h).2
  have whole : wins R U x ∪ wins (flip R) U x = U.erase x := by
    ext y
    simp only [mem_union,wins,mem_filter,flip,mem_erase]
    by_cases eq : x = y
    · subst y; simp [tour.irrefl hx]
    · by_cases hy : y ∈ U
      · simp [hy, tour.arc hx hy eq, Ne.symm eq, or_comm]; exact em _
      · simp [hy]
  rw [←card_union_of_disjoint sep,whole,card_erase_add_one hx]

end SumnerCut
end

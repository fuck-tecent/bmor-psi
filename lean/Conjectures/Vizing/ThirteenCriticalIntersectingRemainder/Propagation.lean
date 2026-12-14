import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Search

open Finset
open scoped Classical

namespace Vizing13Inter

def onlyAt (full : ℕ) (U : Matrix) (x y : ℕ) :=
  anyBits 13 fun z => allExc full y fun k => negBits full (U x k &&& U z k)

def forced (full m : ℕ) (U : Matrix) (x y : ℕ) :=
  (U x y &&& negBits full (atLeastBits full 13 (openRow U x) (m+1))) |||
  onlyAt full U x y

def refineLow (full m r : ℕ) (L U : Matrix) : Matrix := fun i j =>
  if i < r ∨ j < r ∨ 12 ≤ i ∨ 12 ≤ j ∨ i = j then L i j
  else L i j ||| forced full m U i j ||| forced full m U j i

theorem forced_bit {G : SimpleGraph V} {L U : Matrix} {h full m : ℕ}
    (hf : full.testBit h = true) (hh : Sandwich G L U h) (hg : Good G) (hn : Normal G m)
    {x y : V} (hc : (forced full m U x y).testBit h = true) : Cvr G x y := by
  rw [forced,or_bit,and_bit,negBits_bit hf,atLeastBits_bit hf,forced_card] at hc
  rcases hc with ⟨hu,hcap⟩|hu
  · by_cases hxy : x = y
    · exact .inl hxy
    have hs : neighbors G x ⊆ forcedNeighbors U h x := by
      intro z hz
      have h := mem_neighbors.mp hz
      exact mem_filter.mpr ⟨mem_univ _,h.ne,hh.upper _ _ (.inr h)⟩
    have he := eq_of_subset_of_card_le hs
      ((Nat.le_of_not_gt hcap).trans (hn.lower x))
    exact .inr (mem_neighbors.mp (he.symm ▸ mem_filter.mpr ⟨mem_univ _,hxy,hu⟩))
  · rw [onlyAt,anyBits_bit] at hu
    obtain ⟨i,hi,hs⟩ := hu
    rw [allExc,and_bit,allBits_bit hf,allBits_bit hf] at hs
    let z : V := ⟨i,hi⟩
    obtain ⟨a,ha,hb⟩ := hg.2.2 x z
    by_cases he : a = y
    · exact he ▸ ha
    have hne : a.val ≠ y.val := fun he' => he (Fin.ext he')
    have h1 : (negBits full (U x a &&& U z a)).testBit h = true := by
      rcases lt_or_gt_of_ne hne with h0|h0
      · exact hs.1 _ h0
      · have h2 := hs.2 (12-a.val) (by omega)
        rwa [show 12-(12-a.val)=a.val by omega] at h2
    exact ((negBits_bit hf).mp h1 (and_bit.mpr ⟨hh.upper _ _ ha,hh.upper _ _ hb⟩)).elim

theorem refineLow_sound {G : SimpleGraph V} {L U : Matrix} {h full m r : ℕ}
    (hf : full.testBit h = true) (hh : Sandwich G L U h) (hg : Good G) (hn : Normal G m) :
    Sandwich G (refineLow full m r L U) U h := by
  refine ⟨fun x y hx => ?_,hh.upper⟩
  rw [refineLow] at hx
  split at hx
  · exact hh.lower _ _ hx
  · rw [or_bit,or_bit] at hx
    rcases hx with (ha|ha)|ha
    · exact hh.lower _ _ ha
    · exact forced_bit hf hh hg hn ha
    · exact cvr_symm (forced_bit hf hh hg hn ha)

def advance (full m r : ℕ) (L U : Matrix) (n : ℕ) : ℕ :=
  match n with
  | 0 => full
  | n+1 =>
    let F := matrixStore (refineHigh full m r L U)
    let J := matrixStore (refineLow full m r L F)
    floorPass full m F &&& pairPass full F &&&
      degreePass full m J &&& missPass full J &&& noTri full J &&&
      advance full m r J F n

theorem advance_bit {G : SimpleGraph V} {L U : Matrix} {h full m r : ℕ}
    (hf : full.testBit h = true) (hh : Sandwich G L U h) (hg : Good G) (hn : Normal G m)
    (n : ℕ) : (advance full m r L U n).testBit h = true := by
  induction n generalizing L U with
  | zero => exact hf
  | succ n ih =>
    simp only [advance,matrixStore_eq,and_bit]
    have hp := refineHigh_sound (r := r) hf hh hg.1 hn
    have hj := refineLow_sound (r := r) hf hp hg hn
    exact ⟨⟨⟨⟨⟨floorPass_bit hf hp hn,pairPass_bit hf hp hg⟩,degreePass_bit hf hj hn⟩,
      missPass_bit hf hj hg⟩,noTri_bit hf hj hg.1⟩,ih hj⟩

def forcedPass (m r n : ℕ) (D : Deck) :=
  let full := ones D.width
  let N := matrixStore D.cols
  let L := matrixStore (lowMatrix m r full N)
  let U := matrixStore (highMatrix m r full N)
  let hit := if r = 11 then edgeTest full L U else advance full m r L U n
  narrow full D.width (full &&& hit) N

theorem forced_present {G : SimpleGraph V} {m r n : ℕ} {D : Deck}
    (hg : Good G) (hn : Normal G m) (hp : Present G r D.block)
    (hv : (forcedPass m r n D).valid = true) :
    Present G r (forcedPass m r n D).output.block := by
  simp only [forcedPass,matrixStore_eq] at hv ⊢
  refine narrow_present ?_ hv
  obtain ⟨h,hf,hc⟩ := hp
  refine ⟨h,and_bit.mpr ⟨hf,?_⟩,hc⟩
  have hh := hc.sandwich hn hf
  split
  · exact edgeTest_bit hf hh hg
  · exact advance_bit hf hh hg hn n

def promote (m r n : ℕ) (D : Deck) : Gate :=
  Next (prune true m (r+1) (expandRow r D)) (forcedPass m (r+1) n)

theorem promoted {G : SimpleGraph V} {m r n : ℕ} {D : Deck} (hr : r < 11) (hm : m ≤ 6)
    (hg : Good G) (hn : Normal G m) (hp : Present G r D.block)
    (hv : (promote m r n D).valid = true) :
    Present G (r+1) (promote m r n D).output.block := by
  refine Next_sound (prune_present (by omega) hg hn (expandRow_present G _ _ hr hp)) ?_ hv
  exact forced_present hg hn

end Vizing13Inter

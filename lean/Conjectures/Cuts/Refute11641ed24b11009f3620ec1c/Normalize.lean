import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum

/- 独立证明。数学图与构造论证来自 Jasper Luo 的公开 Graffiti.pc 180 反例；本文件从零实现部分二着色的换点论证。 -/

namespace Independent180
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev PartialColor (V : Type*) := V → Option (Fin 2)

def Good (G : SimpleGraph V) (c : PartialColor V) : Prop :=
  ∀ u v k, G.Adj u v → c u = some k → c v = some k → False

def selected (c : PartialColor V) : Finset V :=
  univ.filter (fun v => c v ≠ none)

noncomputable def score (S : Finset V) (c : PartialColor V) : ℕ :=
  (selected c).card * (Fintype.card V + 1) + (selected c ∩ S).card

noncomputable def sameNeighbors (G : SimpleGraph V) (c : PartialColor V)
    (s : V) (b : Fin 2) : Finset V := by
  classical
  exact univ.filter (fun v => G.Adj s v ∧ c v = some b)

noncomputable def changeColor (G : SimpleGraph V) (c : PartialColor V)
    (s : V) (b : Fin 2) : PartialColor V := by
  classical
  exact fun v => if v = s then some b else
    if G.Adj s v ∧ c v = some b then none else c v

@[simp] theorem mem_selected (c : PartialColor V) (v : V) :
    v ∈ selected c ↔ c v ≠ none := by
  classical
  simp only [selected, mem_filter, mem_univ, true_and]

@[simp] theorem mem_sameNeighbors (G : SimpleGraph V) (c : PartialColor V)
    (s v : V) (b : Fin 2) :
    v ∈ sameNeighbors G c s b ↔ G.Adj s v ∧ c v = some b := by
  classical
  simp only [sameNeighbors, mem_filter, mem_univ, true_and]

theorem change_good (G : SimpleGraph V) (c : PartialColor V)
    (s : V) (b : Fin 2) (hc : Good G c) : Good G (changeColor G c s b) := by
  classical
  intro u v k huv hu hv
  by_cases hus : u = s
  · subst u
    have hk : b = k := by simpa [changeColor] using hu
    subst k
    have hvs : v ≠ s := huv.ne.symm
    by_cases hcb : c v = some b
    · simpa [changeColor, hvs, huv, hcb] using hv
    · have hcv : c v = some b := by simpa [changeColor, hvs, hcb] using hv
      exact hcb hcv
  by_cases hvs : v = s
  · subst v
    have hk : b = k := by simpa [changeColor] using hv
    subst k
    by_cases hcb : c u = some b
    · simpa [changeColor, hus, huv.symm, hcb] using hu
    · have hcu : c u = some b := by simpa [changeColor, hus, hcb] using hu
      exact hcb hcu
  have hcu : c u = some k := by
    by_cases hb : G.Adj s u ∧ c u = some b
    · simp [changeColor, hus, hb] at hu
    · simpa [changeColor, hus, hb] using hu
  have hcv : c v = some k := by
    by_cases hb : G.Adj s v ∧ c v = some b
    · simp [changeColor, hvs, hb] at hv
    · simpa [changeColor, hvs, hb] using hv
  exact hc u v k huv hcu hcv

theorem same_subset (G : SimpleGraph V) (c : PartialColor V) (s : V) (b : Fin 2) :
    sameNeighbors G c s b ⊆ selected c := by
  classical
  intro v hv
  obtain ⟨_, hc⟩ := (mem_filter.mp hv).2
  simp [selected, hc]

theorem selected_change (G : SimpleGraph V) (c : PartialColor V)
    (s : V) (b : Fin 2) (hs : c s = none) :
    selected (changeColor G c s b) = insert s (selected c \ sameNeighbors G c s b) := by
  classical
  ext v
  by_cases hvs : v = s
  · subst v
    simp [changeColor]
  by_cases hb : G.Adj s v ∧ c v = some b
  · simp [changeColor, hvs, hb]
  · simp [changeColor, hvs, hb]

theorem improves (G : SimpleGraph V) (S : Finset V) (c : PartialColor V)
    (s : V) (b : Fin 2) (hs : s ∈ S) (hcs : c s = none)
    (indep : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (few : (sameNeighbors G c s b).card ≤ 1) :
    score S c < score S (changeColor G c s b) := by
  classical
  have sn : s ∉ selected c := by simp [selected, hcs]
  have dis : Disjoint (sameNeighbors G c s b) S := by
    apply disjoint_left.mpr
    intro v hv hvs
    exact indep s hs v hvs (mem_filter.mp hv).2.1
  have sub := same_subset G c s b
  have csub := card_le_card sub
  have live : (selected c).card ≤ (selected (changeColor G c s b)).card := by
    rw [selected_change G c s b hcs, card_insert_of_notMem (by simp [sn]),
      card_sdiff_of_subset sub]
    omega
  have eqS : selected (changeColor G c s b) ∩ S = insert s (selected c ∩ S) := by
    rw [selected_change G c s b hcs]
    ext v
    by_cases hvs : v = s
    · subst v
      simp [hs]
    by_cases hvS : v ∈ S
    · have hvR : v ∉ sameNeighbors G c s b := fun h => disjoint_left.mp dis h hvS
      simp [hvs, hvS, hvR]
    · simp [hvs, hvS]
  have moreS : (selected (changeColor G c s b) ∩ S).card = (selected c ∩ S).card + 1 := by
    rw [eqS, card_insert_of_notMem (by simp [sn])]
  have hm := Nat.mul_le_mul_right (Fintype.card V + 1) live
  unfold score
  omega

theorem normalized (G : SimpleGraph V) (S : Finset V)
    (indep : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (few : ∀ c, Good G c → ∀ s ∈ S, ∃ b, (sameNeighbors G c s b).card ≤ 1) :
    ∃ c, Good G c ∧ S ⊆ selected c ∧
      ∀ d, Good G d → (selected d).card ≤ (selected c).card := by
  classical
  let all := (univ : Finset (PartialColor V)).filter (Good G)
  have ne : all.Nonempty := by
    refine ⟨fun _ => none, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro u v k _ h
    cases h
  obtain ⟨c, hcAll, best⟩ := all.exists_max_image (score S) ne
  have hc : Good G c := (mem_filter.mp hcAll).2
  refine ⟨c, hc, ?_, ?_⟩
  · intro s hs
    by_contra hn
    have hcs : c s = none := by simpa [selected] using hn
    obtain ⟨b, hb⟩ := few c hc s hs
    have hg := change_good G c s b hc
    have upper := best (changeColor G c s b) (mem_filter.mpr ⟨mem_univ _, hg⟩)
    exact (not_lt_of_ge upper) (improves G S c s b hs hcs indep hb)
  · intro d hd
    have upper := best d (mem_filter.mpr ⟨mem_univ _, hd⟩)
    have hS : (selected c ∩ S).card ≤ Fintype.card V := card_le_univ _
    by_contra hn
    have hl : (selected c).card + 1 ≤ (selected d).card := by omega
    have hm := Nat.mul_le_mul_right (Fintype.card V + 1) hl
    rw [Nat.add_mul, Nat.one_mul] at hm
    unfold score at upper
    omega

end Independent180

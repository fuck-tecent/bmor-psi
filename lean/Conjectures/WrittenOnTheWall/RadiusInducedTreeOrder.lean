import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam

/-
E. DeLaVina, Written on the Wall II, conjecture 84.
Statement adapted by Goldbach.tech from Formal Conjectures, WrittenOnTheWallII.GraphConjecture84.
Mathematical inspiration: the cut-vertex reduction credited to Gebendorfer and
the public LeftToSolve approaches of @marcusbuffett and @alueke20:
https://github.com/lefttosolve2/open-math-agents/pull/3709
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture84.conjecture84.lean
Independent formalization. We certify trees by ordered pendant insertion and
track two non-separating marks through deletion and recovery.
-/

namespace WowRadius84
open SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

/-- A tree certificate records the order in which pendant vertices are added. -/
inductive Sprout (G : SimpleGraph V) : Finset V → Prop
  | start (a : V) : Sprout G {a}
  | grow {T : Finset V} (old : Sprout G T) (x y : V) (fresh : x ∉ T) (hy : y ∈ T)
      (edge : G.Adj x y) (only : ∀ z ∈ T, G.Adj x z → z = y) : Sprout G (insert x T)

lemma Sprout.lift {S : Set V} {T : Finset S} (h : Sprout (G.induce S) T) :
    Sprout G (T.image Subtype.val) := by
  induction h with
  | start a =>
    rw [Finset.image_singleton]
    exact .start a.val
  | @grow T _ x y hx hy e uniq ih =>
    rw [Finset.image_insert]
    apply Sprout.grow ih x y _ (Finset.mem_image_of_mem _ hy) e
    · intro z hz ez
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact congrArg Subtype.val (uniq w hw ez)
    · intro he
      obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp he
      exact hx (Subtype.ext hwe ▸ hw)

lemma Sprout.inhabited {T : Finset V} (ht : Sprout G T) : T.Nonempty := by
  cases ht with
  | start a => exact ⟨a, Finset.mem_singleton_self _⟩
  | grow _ x _ _ _ _ _ => exact ⟨x, Finset.mem_insert_self _ _⟩

lemma Sprout.uniform {T : Finset V} (ht : Sprout G T) (P : V → Prop)
    (step : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → P x → P y) :
    ∀ x ∈ T, ∀ y ∈ T, P x → P y := by
  induction ht with
  | start a => simp
  | @grow T _ x y _ hy e _ ih =>
    have he := Finset.mem_insert_self x T
    have sub := fun z (hz : z ∈ T) => show z ∈ insert x T from Finset.mem_insert_of_mem hz
    have same := ih (fun u hu v hv => step u (sub u hu) v (sub v hv))
    intro u hu v hv h
    have py : P y := by
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact step _ he _ (sub y hy) e h
      · exact same _ hu _ hy h
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact step _ (sub y hy) _ he e.symm py
    · exact same _ hy _ hv py

lemma Sprout.connected {T : Finset V} (ht : Sprout G T) :
    (G.induce (T : Set V)).Connected := by
  obtain ⟨x, hx⟩ := ht.inhabited
  let H := G.induce (T : Set V)
  let a : (T : Set V) := ⟨x, hx⟩
  refine (connected_iff_exists_forall_reachable H).mpr ⟨a, fun b => ?_⟩
  let P := fun z : V => ∃ h : z ∈ T, H.Reachable a ⟨z, h⟩
  have st : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → P u → P v := by
    rintro u _ v hv e ⟨hu, hr⟩
    exact ⟨hv, hr.trans (show H.Adj ⟨u, hu⟩ ⟨v, hv⟩ from e).reachable⟩
  obtain ⟨_, h⟩ := ht.uniform P st x hx b b.property ⟨hx, .rfl⟩
  exact h

lemma Sprout.sparse {T : Finset V} (ht : Sprout G T)
    (A : Set V) (hne : A.Nonempty) (sub : ∀ x ∈ A, x ∈ T) :
    ∃ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, G.Adj x y → G.Adj x z → y = z := by
  induction ht with
  | start a =>
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, fun y hy z hz _ _ =>
      (Finset.mem_singleton.mp (sub y hy)).trans (Finset.mem_singleton.mp (sub z hz)).symm⟩
  | @grow T _ x y _ _ _ uniq ih =>
    by_cases hx : x ∈ A
    · refine ⟨x, hx, fun u hu v hv eu ev => ?_⟩
      exact (uniq u ((Finset.mem_insert.mp (sub u hu)).resolve_left eu.ne.symm) eu).trans
        (uniq v ((Finset.mem_insert.mp (sub v hv)).resolve_left ev.ne.symm) ev).symm
    · apply ih
      intro z hz
      exact (Finset.mem_insert.mp (sub z hz)).resolve_left (fun h => hx (h ▸ hz))

lemma Sprout.tree {T : Finset V} (ht : Sprout G T) : (G.induce (T : Set V)).IsTree := by
  refine ⟨ht.connected, ?_⟩
  intro v p hp
  let A : Set V := {x | ∃ w ∈ p.support, w.val = x}
  obtain ⟨_, ⟨w, hw, rfl⟩, hu⟩ := ht.sparse A ⟨_, v, p.start_mem_support, rfl⟩
    (by rintro _ ⟨u, _, rfl⟩; exact u.property)
  let q := p.rotate w hw
  have hq : q.IsCycle := Walk.IsCycle.rotate hw hp
  have mem : ∀ i, (q.getVert i).val ∈ A := fun i =>
    ⟨_, (p.mem_support_rotate_iff w hw).mp (q.getVert_mem_support i), rfl⟩
  apply hq.snd_ne_penultimate
  apply Subtype.ext
  exact hu _ (mem 1) _ (mem (q.length - 1)) (Walk.adj_snd hq.not_nil)
    (Walk.adj_penultimate hq.not_nil).symm

lemma shortest (hc : G.Connected) {x y : V} (p : G.Walk x y) (hp : p.length = G.dist x y) :
    ∃ T, Sprout G T ∧ x ∈ T ∧ y ∈ T ∧ T.card = p.length + 1 ∧
      ∀ z ∈ T, G.dist z y ≤ p.length ∧ (G.dist z y = p.length → z = x) := by
  induction p with
  | @nil x =>
    exact ⟨{x}, .start _, by simp, by simp, by simp, by simp⟩
  | @cons x b y e p ih =>
    rw [Walk.length_cons] at hp ⊢
    have ed := dist_eq_one_iff_adj.mpr e
    have bd : p.length = G.dist b y := by
      have := hc.dist_triangle (u := x) (v := b) (w := y)
      have := dist_le p
      omega
    obtain ⟨T, ht, hb, hy, hn, hz⟩ := ih bd
    have hx : x ∉ T := fun h => by have := (hz x h).1; omega
    refine ⟨insert x T, .grow ht x b hx hb e ?_, Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem hy, by rw [Finset.card_insert_of_notMem hx, hn], ?_⟩
    · intro z hm ez
      apply (hz z hm).2
      have := hc.dist_triangle (u := x) (v := z) (w := y)
      have := dist_eq_one_iff_adj.mpr ez
      have := (hz z hm).1
      omega
    · intro z hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact ⟨hp.ge, fun _ => rfl⟩
      · have := (hz z hm).1
        exact ⟨by omega, fun _ => by omega⟩

lemma segment (hc : G.Connected) (x y : V) :
    ∃ T, Sprout G T ∧ T.card = G.dist x y + 1 := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  obtain ⟨T, ht, _, _, hn, _⟩ := shortest hc p hp
  exact ⟨T, ht, hn.trans (by rw [hp])⟩

end WowRadius84

namespace WowRadius84
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

/-- A separation after deleting c, recorded by a two-coloring of the other vertices. -/
def Cut (G : SimpleGraph V) (c : V) : Prop :=
  ∃ P : V → Prop, (∃ a, a ≠ c ∧ P a) ∧ (∃ b, b ≠ c ∧ ¬P b) ∧
    ∀ x y, x ≠ c → y ≠ c → G.Adj x y → (P x ↔ P y)

def Lower (G : SimpleGraph V) (r : ℕ) : Prop := ∀ x, ∃ y, r ≤ G.dist x y

lemma spread (hc : G.Connected) (P : V → Prop)
    (step : ∀ x y, G.Adj x y → P x → P y) (a : V) (ha : P a) : ∀ x, P x := by
  intro x
  obtain ⟨p⟩ := hc.preconnected a x
  induction p with
  | nil => exact ha
  | cons e _ ih => exact ih (step _ _ e ha)

lemma survives {v : V} (hv : ¬Cut G v) (root : ({v}ᶜ : Set V)) :
    (G.induce {v}ᶜ).Connected := by
  let H := G.induce {v}ᶜ
  refine (connected_iff_exists_forall_reachable H).mpr ⟨root, fun b => ?_⟩
  let P := fun z : V => ∃ hz : z ≠ v, H.Reachable root ⟨z, hz⟩
  have step : ∀ x, x ≠ v → ∀ y, y ≠ v → G.Adj x y → P x → P y := by
    rintro x hx y hy e ⟨_, r⟩
    exact ⟨hy, r.trans (show H.Adj ⟨x,hx⟩ ⟨y,hy⟩ from e).reachable⟩
  by_contra hr
  exact hv ⟨P, ⟨root, root.property, root.property, .rfl⟩, ⟨b, b.property, fun h => hr h.choose_spec⟩,
    fun x y hx hy e => ⟨step x hx y hy e, step y hy x hx e.symm⟩⟩

lemma noncut {v : V} (h : (G.induce {v}ᶜ).Connected) : ¬Cut G v := by
  rintro ⟨P, ⟨a, ha, pa⟩, ⟨b, hb, pb⟩, st⟩
  exact pb (spread h (fun z => P z.val)
    (fun x y e => (st _ _ x.property y.property e).mp) ⟨a,ha⟩ pa ⟨b,hb⟩)

lemma restrictCut {S : Set V} (c : S) (h : Cut G c)
    (outside : ∀ x, x ∉ S → ∃ y ∈ S, y ≠ c.val ∧ G.Adj x y) :
    Cut (G.induce S) c := by
  obtain ⟨P, ⟨a, ha, pa⟩, ⟨b, hb, pb⟩, st⟩ := h
  have rep : ∀ x, x ≠ c.val → ∃ y : S, y ≠ c ∧ (P x ↔ P y) := by
    intro x hx
    by_cases hs : x ∈ S
    · exact ⟨⟨x, hs⟩, fun h => hx (congrArg Subtype.val h), Iff.rfl⟩
    obtain ⟨y, hy, hne, e⟩ := outside x hs
    exact ⟨⟨y, hy⟩, fun h => hne (congrArg Subtype.val h), st _ _ hx hne e⟩
  obtain ⟨u, hu, pu⟩ := rep a ha
  obtain ⟨w, hw, pw⟩ := rep b hb
  exact ⟨fun z => P z.val, ⟨u, hu, pu.mp pa⟩, ⟨w, hw, mt pw.mpr pb⟩,
    fun x y hx hy e => st _ _ (fun h => hx (Subtype.ext h)) (fun h => hy (Subtype.ext h)) e⟩

lemma beyond (hc : G.Connected) {c : V} (h : Cut G c) (x : V) :
    ∃ y, G.dist x c + 1 ≤ G.dist x y := by
  obtain ⟨P, ⟨a, ha, pa⟩, ⟨b, hb, pb⟩, st⟩ := h
  have go : ∀ {u y}, (p : G.Walk u y) → y ≠ c → ¬(P u ↔ P y) →
      G.dist u c + 1 ≤ p.length := by
    intro u y p hy
    induction p with
    | nil => exact fun hh => (hh Iff.rfl).elim
    | @cons u z y e p ih =>
      intro hne
      rw [Walk.length_cons]
      by_cases hu : u = c
      · rw [hu, dist_self]
        omega
      by_cases hz : z = c
      · subst z
        have := hc.pos_dist_of_ne hy.symm
        have := dist_le p
        rw [dist_eq_one_iff_adj.mpr e]
        omega
      have h' := ih hy (fun hp => hne ((st _ _ hu hz e).trans hp))
      have := hc.dist_triangle (u := u) (v := z) (w := c)
      have := dist_eq_one_iff_adj.mpr e
      omega
  have : ∃ y, y ≠ c ∧ ¬(P x ↔ P y) := by
    by_cases px : P x
    · exact ⟨b, hb, fun h => pb (h.mp px)⟩
    · exact ⟨a, ha, fun h => px (h.mpr pa)⟩
  obtain ⟨y, hy, hp⟩ := this
  obtain ⟨p, ep⟩ := hc.exists_walk_length_eq_dist x y
  exact ⟨y, ep ▸ go p hy hp⟩

lemma subdist {S : Set V} (hc : (G.induce S).Connected) (x y : S) :
    G.dist x y ≤ (G.induce S).dist x y :=
  (SimpleGraph.Embedding.induce S).toHom.dist_le (hc.preconnected x y)

lemma closer (hc : G.Connected) {S : Set V} (hs : (G.induce S).Connected)
    (x c : S) (y : V) (e : G.Adj y c) :
    G.dist x y ≤ (G.induce S).dist x c + 1 := by
  have h := hc.dist_triangle (u := x.val) (v := c.val) (w := y)
  rw [dist_eq_one_iff_adj.mpr e.symm] at h
  exact h.trans (Nat.add_le_add_right (subdist hs x c) _)

lemma lowerAfterDelete (hc : G.Connected) {r : ℕ} (hr : Lower G r) {v : V}
    (hs : (G.induce {v}ᶜ).Connected) (c : ({v}ᶜ : Set V))
    (h : Cut (G.induce {v}ᶜ) c) (e : G.Adj v c) : Lower (G.induce {v}ᶜ) r := by
  intro x
  obtain ⟨y, hy⟩ := hr x
  by_cases he : y = v
  · subst y
    obtain ⟨z, hz⟩ := beyond hs h x
    exact ⟨z, hy.trans ((closer hc hs x c v e).trans hz)⟩
  · exact ⟨⟨y, he⟩, hy.trans (subdist hs x ⟨y, he⟩)⟩

end WowRadius84

namespace WowRadius84
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

/-- Failed deletion means that every non-separating vertex next to the
    separating core has only that one neighbor. -/
def Reduced (G : SimpleGraph V) : Prop :=
  ∀ x c, ¬Cut G x → Cut G c → G.Adj x c → ∀ z, G.Adj x z → z = c

def spine (G : SimpleGraph V) : Set V := {c | Cut G c}

lemma stems (hc : G.Connected) (ha : (spine G).Nonempty) (red : Reduced G)
    (x : V) (hx : x ∉ spine G) :
    ∃ c : spine G, G.Adj x c ∧ ∀ z, G.Adj x z → z = c.val := by
  obtain ⟨a, h⟩ := ha
  let P := fun y => Cut G y ∨ ∃ c, Cut G c ∧ G.Adj y c
  have step : ∀ u v, G.Adj u v → P u → P v := by
    intro u v e h
    by_cases cu : Cut G u
    · exact .inr ⟨u, cu, e.symm⟩
    obtain ⟨c, cc, eu⟩ := h.resolve_left cu
    exact .inl ((red _ _ cu cc eu _ e).symm ▸ cc)
  obtain ⟨c, cc, e⟩ := (spread hc P step a (.inl h) x).resolve_left hx
  exact ⟨⟨c,cc⟩, e, red _ _ hx cc e⟩

lemma spineConnected (hc : G.Connected) (ha : (spine G).Nonempty) (red : Reduced G) :
    (G.induce (spine G)).Connected := by
  let H := G.induce (spine G)
  let root : spine G := ⟨ha.choose, ha.choose_spec⟩
  refine (connected_iff_exists_forall_reachable H).mpr ⟨root, fun w => ?_⟩
  let P := fun x => (∃ hx : x ∈ spine G, H.Reachable root ⟨x,hx⟩) ∨
    (x ∉ spine G ∧ ∃ c : spine G, H.Reachable root c ∧ G.Adj x c)
  have step : ∀ x y, G.Adj x y → P x → P y := by
    rintro x y e (⟨hx, hr⟩ | ⟨hx, c, hr, ce⟩)
    · by_cases hy : y ∈ spine G
      · exact .inl ⟨hy, hr.trans (show H.Adj ⟨x,hx⟩ ⟨y,hy⟩ from e).reachable⟩
      · exact .inr ⟨hy, ⟨x,hx⟩, hr, e.symm⟩
    · rw [red _ _ hx c.property ce _ e]
      exact .inl ⟨c.property, hr⟩
  obtain ⟨_, hw⟩ := (spread hc P step root.val (.inl ⟨root.property, .rfl⟩) w.val).resolve_right
    (fun h => h.1 w.property)
  exact hw

lemma spineLower (hc : G.Connected) (ha : (spine G).Nonempty) (red : Reduced G)
    (hs : (G.induce (spine G)).Connected) {r : ℕ} (hr : Lower G r) :
    Lower (G.induce (spine G)) (r - 1) := by
  intro x
  obtain ⟨y, hy⟩ := hr x
  by_cases h : y ∈ spine G
  · exact ⟨⟨y,h⟩, (Nat.sub_le _ _).trans (hy.trans (subdist hs x ⟨y,h⟩))⟩
  obtain ⟨c, e, _⟩ := stems hc ha red y h
  exact ⟨c, Nat.sub_le_iff_le_add.mpr (hy.trans (closer hc hs x c y e))⟩

lemma hasPendant (hc : G.Connected) (ha : (spine G).Nonempty) (red : Reduced G)
    (c : spine G) (h : ¬ Cut (G.induce (spine G)) c) :
    ∃ x, x ∉ spine G ∧ G.Adj x c ∧ ∀ z, G.Adj x z → z = c.val := by
  by_contra hnone
  apply h
  apply restrictCut c c.property
  intro x hx
  obtain ⟨y, e, _⟩ := stems hc ha red x hx
  refine ⟨y, y.property, fun he => hnone ?_, e⟩
  rw [he] at e
  exact ⟨x, hx, e, red _ _ hx c.property e⟩

lemma smaller [Fintype V] {S : Set V} [Fintype S] (v : V) (hv : v ∉ S) :
    Fintype.card S < Fintype.card V := by
  apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
  intro f
  obtain ⟨u, rfl⟩ := f v
  exact hv u.property

lemma smallerSpine [Fintype V] [Fintype (spine G)] (hc : G.Connected)
    (ha : (spine G).Nonempty) : Fintype.card (spine G) < Fintype.card V := by
  obtain ⟨c, _, ⟨a, h, _⟩, _⟩ := ha
  let _ : Nontrivial V := ⟨a, c, h⟩
  obtain ⟨v, hv⟩ := hc.exists_connected_induce_compl_singleton_of_finite_nontrivial
  exact smaller v (noncut hv)

end WowRadius84

namespace WowRadius84
open SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

/-- Mark two non-separating vertices so that a later layer can attach to them. -/
def Marked (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ T, Sprout G T ∧ 2 * r ≤ T.card ∧
    ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ ¬Cut G a ∧ ¬Cut G b

lemma graft (hc : G.Connected) (ha : (spine G).Nonempty) (red : Reduced G)
    {T : Finset (spine G)} (ht : Sprout (G.induce (spine G)) T) (U : Finset (spine G))
    (hu : U ⊆ T) (hn : ∀ u ∈ U, ¬Cut (G.induce (spine G)) u) :
    ∃ W, Sprout G W ∧ T.image Subtype.val ⊆ W ∧ W.card = T.card + U.card ∧
      ∀ x ∈ W, x ∉ T.image Subtype.val → x ∉ spine G ∧ ∃ u ∈ U, G.Adj x u := by
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨_, ht.lift, Finset.Subset.refl _, ?_, fun _ h hh => (hh h).elim⟩
    rw [Finset.card_empty, Nat.add_zero, Finset.card_image_of_injective _ Subtype.val_injective]
  | @insert u U hne ih =>
    have sub : U ⊆ insert u U := Finset.subset_insert _ _
    obtain ⟨W, hw, hwT, hwc, prop⟩ := ih (sub.trans hu) (fun v hv => hn v (sub hv))
    obtain ⟨x, hx, e, uniq⟩ := hasPendant hc ha red u (hn _ (Finset.mem_insert_self _ _))
    have fresh : x ∉ W := by
      intro hm
      have out : x ∉ T.image Subtype.val := by
        intro hi
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hi
        exact hx y.property
      obtain ⟨v, hv, ev⟩ := (prop _ hm out).2
      exact hne (Subtype.ext (uniq _ ev) ▸ hv)
    have hu' : u.val ∈ W := hwT (Finset.mem_image_of_mem _ (hu (Finset.mem_insert_self _ _)))
    refine ⟨insert x W, .grow hw _ _ fresh hu' e (fun z _ => uniq z),
      hwT.trans (Finset.subset_insert _ _), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem fresh, Finset.card_insert_of_notMem hne, hwc, Nat.add_assoc]
    · intro y hy no
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ⟨hx, u, Finset.mem_insert_self _ _, e⟩
      obtain ⟨hy', v, hv, ev⟩ := prop _ hy no
      exact ⟨hy', v, sub hv, ev⟩

lemma finishGraft (hc : G.Connected) (ha : (spine G).Nonempty) (red : Reduced G)
    {T : Finset (spine G)} (ht : Sprout (G.induce (spine G)) T) (U : Finset (spine G))
    (hu : U ⊆ T) (hn : ∀ u ∈ U, ¬Cut (G.induce (spine G)) u)
    (hm : 1 < U.card) {r : ℕ} (hr : 2 * r ≤ T.card + U.card) : Marked G r := by
  obtain ⟨W, hw, sub, hcard, prop⟩ := graft hc ha red ht U hu hn
  have num : 1 < (W \ T.image Subtype.val).card := by
    rw [Finset.card_sdiff_of_subset sub, Finset.card_image_of_injective _ Subtype.val_injective,
      hcard, Nat.add_sub_cancel_left]
    exact hm
  obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.mp num
  obtain ⟨am, an⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨bm, bn⟩ := Finset.mem_sdiff.mp hb
  exact ⟨_, hw, hr.trans hcard.ge, a, am, b, bm, ne, (prop _ am an).1, (prop _ bm bn).1⟩

lemma liftMarked {v c z : V} (e : G.Adj v c) (f : G.Adj v z) (hne : z ≠ c)
    {r : ℕ} (h : Marked (G.induce {v}ᶜ) r) : Marked G r := by
  obtain ⟨T, ht, hn, a, ha, b, hb, eab, ca, cb⟩ := h
  have push : ∀ u : ({v}ᶜ : Set V), ¬Cut (G.induce {v}ᶜ) u → ¬Cut G u.val := by
    intro u hu ch
    apply hu
    apply restrictCut u ch
    intro x hx
    have : x = v := by simpa using hx
    subst x
    by_cases he : c = u.val
    · exact ⟨z, f.ne.symm, fun hh => hne (hh.trans he.symm), f⟩
    · exact ⟨c, e.ne.symm, he, e⟩
  refine ⟨_, ht.lift, ?_, a, Finset.mem_image_of_mem _ ha, b, Finset.mem_image_of_mem _ hb,
    fun he => eab (Subtype.ext he), push _ ca, push _ cb⟩
  rw [Finset.card_image_of_injective _ Subtype.val_injective]
  exact hn

end WowRadius84

namespace WowRadius84
open SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {r : ℕ}

lemma uniqueStem [Subsingleton (spine G)] (hc : G.Connected) (ha : (spine G).Nonempty)
    (red : Reduced G) (hr : Lower (G.induce (spine G)) (r - 1)) : Marked G r := by
  let c : spine G := ⟨ha.choose, ha.choose_spec⟩
  obtain ⟨y, hy⟩ := hr c
  rw [Subsingleton.elim y c, dist_self] at hy
  have pend : ∀ x, x ≠ c.val →
      ¬Cut G x ∧ G.Adj x c ∧ ∀ z, G.Adj x z → z = c.val := by
    intro x hx
    have nx : x ∉ spine G := fun h =>
      hx (congrArg Subtype.val (Subsingleton.elim (⟨x,h⟩ : spine G) c))
    obtain ⟨z, hz⟩ := stems hc ha red _ nx
    rw [Subsingleton.elim z c] at hz
    exact ⟨nx, hz⟩
  obtain ⟨P, ⟨a, na, pa⟩, ⟨b, nb, pb⟩, _⟩ := (show Cut G c from c.property)
  have ne : a ≠ b := fun h => pb (h ▸ pa)
  obtain ⟨ca, ea, ua⟩ := pend a na
  obtain ⟨cb, eb, ub⟩ := pend b nb
  have atree : Sprout G {a,c.val} := .grow (.start c.val) a c.val (by simpa using na)
    (Finset.mem_singleton_self _) ea (fun z _ => ua z)
  have bt : Sprout G {b,a,c.val} := .grow atree b c.val (by simp [ne.symm, nb])
    (by simp) eb (fun z _ => ub z)
  refine ⟨_, bt, ?_, a, by simp, b, by simp, ne, ca, cb⟩
  rw [Finset.card_insert_of_notMem (by simp [ne.symm, nb] : b ∉ ({a,c.val} : Finset V)),
    Finset.card_pair na]
  omega

lemma longSegment (hc : G.Connected) [Nontrivial V] (hr : Lower G (r - 1)) :
    ∃ T, Sprout G T ∧ 1 < T.card ∧ r ≤ T.card := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  obtain ⟨z, hz⟩ := hr x
  by_cases h : x = z
  · subst z
    rw [dist_self] at hz
    obtain ⟨T, ht, k⟩ := segment hc x y
    have := hc.pos_dist_of_ne hxy
    exact ⟨_, ht, by omega, by omega⟩
  · obtain ⟨T, ht, k⟩ := segment hc x z
    have := hc.pos_dist_of_ne h
    exact ⟨_, ht, by omega, by omega⟩

lemma recover (hc : G.Connected) (ha : (spine G).Nonempty) (red : Reduced G)
    (hs : (G.induce (spine G)).Connected) (hr : Lower (G.induce (spine G)) (r - 1))
    (ih : (spine (G.induce (spine G))).Nonempty → Marked (G.induce (spine G)) (r-1)) :
    Marked G r := by
  by_cases hh : (spine (G.induce (spine G))).Nonempty
  · obtain ⟨T, ht, hn, a, ha', b, hb, ne, ca, cb⟩ := ih hh
    refine finishGraft hc ha red ht {a,b} ?_ ?_ ?_ ?_
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hm
      · exact ha'
      · rw [Finset.mem_singleton.mp hm]
        exact hb
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | h
      · exact ca
      · rw [Finset.mem_singleton.mp h]
        exact cb
    · rw [Finset.card_pair ne]
      exact Nat.lt_succ_self 1
    · rw [Finset.card_pair ne]
      omega
  rcases subsingleton_or_nontrivial (spine G) with h | h
  · exact uniqueStem hc ha red hr
  · obtain ⟨T, ht, two, k⟩ := longSegment hs hr
    exact finishGraft hc ha red ht T (Finset.Subset.refl T) (fun u _ hu => hh ⟨u,hu⟩)
      two (by omega)

/-- Induct on the number of vertices.  Deleting a non-cut neighbor of degree at
    least two costs no radius.  Otherwise strip the outer layer, spending at
    most one unit of radius and recovering at least two vertices. -/
theorem cutCase {W : Type} [DecidableEq W] {K : SimpleGraph W} {s : ℕ} [Fintype W] (hc : K.Connected) (ha : (spine K).Nonempty)
    (hr : Lower K s) : Marked K s := by
  classical
  by_cases red : Reduced K
  · have hs := spineConnected hc ha red
    have hl := spineLower hc ha red hs hr
    apply recover hc ha red hs hl
    intro hh
    have smallerHere := smallerSpine hc ha
    exact cutCase hs hh hl
  · unfold Reduced at red
    push Not at red
    obtain ⟨v, c, hv, cc, e, z, f, ne⟩ := red
    let u : ({v}ᶜ : Set W) := ⟨c,e.ne.symm⟩
    have hs := survives hv u
    have cu : Cut (K.induce {v}ᶜ) u := by
      apply restrictCut u cc
      intro x hx
      have : x = v := by simpa using hx
      subst x
      exact ⟨z, f.ne.symm, ne, f⟩
    have hl := lowerAfterDelete hc hr hs u cu e
    have smallerHere := smaller (S := ({v}ᶜ : Set W)) v (by simp)
    exact liftMarked e f ne (cutCase hs ⟨u, cu⟩ hl)
termination_by Fintype.card W
decreasing_by all_goals exact smallerHere

end WowRadius84

namespace WowRadius84
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

lemma radiusLower [Finite V] (hc : G.Connected) : Lower G G.radius.toNat := by
  intro x
  obtain ⟨y, hy⟩ := G.exists_edist_eq_eccent_of_finite x
  have he : G.radius ≤ G.edist x y := hy.symm ▸ radius_le_eccent (G := G) (u := x)
  exact ⟨y, ENat.toNat_le_toNat he (edist_ne_top_iff_reachable.mpr (hc.preconnected x y))⟩

lemma leafCase [Fintype V] [DecidableEq V] (hc : G.Connected)
    {v c : V} (e : G.Adj v c) (uniq : ∀ z, G.Adj v z → z = c) :
    ∃ T, Sprout G T ∧ 2 * G.radius.toNat ≤ T.card := by
  have hl := radiusLower hc
  by_cases h : ∃ z, z ≠ c ∧ z ≠ v
  · obtain ⟨z, zc, zv⟩ := h
    have cc : Cut G c := by
      refine ⟨fun x => x = v, ⟨v, e.ne, rfl⟩, ⟨z, zc, zv⟩, fun x y hx hy f => ?_⟩
      constructor
      · intro hh
        subst x
        exact (hy (uniq _ f)).elim
      · intro hh
        subst y
        exact (hx (uniq _ f.symm)).elim
    obtain ⟨T, ht, hn, _⟩ := cutCase hc ⟨c,cc⟩ hl
    exact ⟨_, ht, hn⟩
  · obtain ⟨y, hy⟩ := hl c
    have hr : G.radius.toNat ≤ 1 := by
      by_cases h' : y = c
      · rw [h', dist_self] at hy
        exact hy.trans (Nat.zero_le _)
      have : y = v := Classical.byContradiction fun hv => h ⟨y,h',hv⟩
      rwa [this, dist_eq_one_iff_adj.mpr e.symm] at hy
    obtain ⟨T, ht, k⟩ := segment hc v c
    rw [dist_eq_one_iff_adj.mpr e] at k
    exact ⟨_, ht, by omega⟩

theorem answer (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (hd : 0 < G.minDegree) :
    ∃ S : Finset V, (G.induce (S : Set V)).IsTree ∧
      2 * G.radius.toNat ≤ S.card * G.minDegree := by
  by_cases h1 : G.minDegree = 1
  · obtain ⟨v,hv⟩ := G.exists_minimal_degree_vertex
    obtain ⟨c,e,uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp (hv.symm.trans h1)
    obtain ⟨T,ht,hn⟩ := leafCase hc e uniq
    exact ⟨_, ht.tree, by rw [h1, Nat.mul_one]; exact hn⟩
  · obtain ⟨x⟩ := hc.nonempty
    obtain ⟨y, hy⟩ := radiusLower hc x
    obtain ⟨T, ht, k⟩ := segment hc x y
    refine ⟨_, ht.tree, ?_⟩
    rw [Nat.mul_comm T.card]
    exact Nat.mul_le_mul (by omega) (by omega)

end WowRadius84

theorem Conjectures.WrittenOnTheWall.RadiusInducedTreeOrder : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 
      0 < G.minDegree →
      ∃ S : Finset V, (G.induce (S : Set V)).IsTree ∧
        2 * G.radius.toNat ≤ S.card * G.minDegree) := by
  exact WowRadius84.answer

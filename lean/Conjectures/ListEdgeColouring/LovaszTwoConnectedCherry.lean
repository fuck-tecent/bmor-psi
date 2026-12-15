import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Defs
import Mathlib.Logic.Relation

namespace CherryProof

open Finset
variable {W : Type} {G : W → W → Prop}

private def Path (G : W → W → Prop) (U : Finset W) (x y : W) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ U ∧ b ∈ U ∧ G a b) x y

private def Connected (G : W → W → Prop) (U : Finset W) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, Path G U x y

private theorem propagate {U : Finset W} (hc : Connected G U)
    (P : W → Prop) {a : W} (ha : a ∈ U) (hp : P a)
    (step : ∀ x ∈ U, ∀ y ∈ U, G x y → P x → P y) :
    ∀ b ∈ U, P b := by
  intro b hb
  have hr := hc a ha b hb
  unfold Path at hr
  clear hb
  induction hr with
  | refl => exact hp
  | tail _ h ih => exact step _ h.1 _ h.2.1 h.2.2 ih

private theorem reversePath (hs : ∀ a b, G a b → G b a)
    {U : Finset W} {a b : W} (h : Path G U a b) : Path G U b a := by
  unfold Path at *
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    exact Relation.ReflTransGen.head ⟨e.2.1, e.1, hs _ _ e.2.2⟩ ih

private theorem via {U : Finset W} {v : W} (hs : ∀ a b, G a b → G b a)
    (h : ∀ x ∈ U, Path G U v x) : Connected G U := by
  intro a ha b hb
  exact Relation.ReflTransGen.trans (reversePath hs (h a ha)) (h b hb)

private theorem attach [DecidableEq W] (hs : ∀ a b, G a b → G b a)
    {U : Finset W} (hc : Connected G U) {x z : W} (hz : z ∈ U) (e : G z x) :
    Connected G (insert x U) := by
  refine via (v := z) hs ?_
  intro a ha
  rcases mem_insert.mp ha with h | h
  · subst a
    exact Relation.ReflTransGen.single ⟨mem_insert_of_mem hz, mem_insert_self _ _, e⟩
  · have hpath := hc z hz a h
    unfold Path at hpath ⊢
    refine Relation.ReflTransGen.mono (r := fun i j => i ∈ U ∧ j ∈ U ∧ G i j) ?_ _ _ hpath
    intro i j he
    exact ⟨mem_insert_of_mem he.1, mem_insert_of_mem he.2.1, he.2.2⟩

private def Pair (G : W → W → Prop) (S : Finset W) (x z : W) : Prop :=
  x ∈ S ∧ z ∈ S ∧ x ≠ z ∧ ¬ G x z ∧ ∃ y ∈ S, G x y ∧ G y z

private theorem firstPair {S : Finset W} (hc : Connected G S)
    {a b : W} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) (hno : ¬ G a b) :
    ∃ x z, Pair G S x z := by
  by_contra h
  have near := propagate hc (fun y => a = y ∨ G a y) ha (Or.inl rfl)
    (by
      intro x hx y hy hxy hit
      rcases hit with eq | edge
      · exact Or.inr (eq.symm ▸ hxy)
      by_cases h₁ : a = y
      · exact Or.inl h₁
      right
      by_contra h₂
      exact h ⟨a,y,ha,hy,h₁,h₂,x,hx,edge,hxy⟩)
  exact (near b hb).elim hne hno

private def Admissible (G : W → W → Prop) (S C : Finset W) : Prop :=
  C.Nonempty ∧ C ⊆ S ∧ Connected G C ∧ ∃ u w, Pair G S u w ∧ u ∉ C ∧ w ∉ C

private theorem maximize (hl : ∀ x, ¬ G x x) {S : Finset W} (hex : ∃ u w, Pair G S u w) :
    ∃ C, Admissible G S C ∧ ∀ D, Admissible G S D → D.card ≤ C.card := by
  classical
  let A := S.powerset.filter (Admissible G S)
  have hA : A.Nonempty := by
    obtain ⟨u,w,hp⟩ := hex
    obtain ⟨v,hv,huv,hvw⟩ := hp.2.2.2.2
    have hC : Connected G {v} := by
      intro x hx y hy
      rw [mem_singleton.mp hx,mem_singleton.mp hy]
      exact Relation.ReflTransGen.refl
    have hsub : ({v} : Finset W) ⊆ S := singleton_subset_iff.mpr hv
    refine ⟨{v},mem_filter.mpr ⟨mem_powerset.mpr hsub, singleton_nonempty v,
      hsub, hC,u,w,hp,?_,?_⟩⟩
    · intro hu
      exact hl v ((mem_singleton.mp hu) ▸ huv)
    · intro hw
      exact hl v ((mem_singleton.mp hw) ▸ hvw)
  obtain ⟨C,hC,hmax⟩ := exists_max_image A Finset.card hA
  exact ⟨C,(mem_filter.mp hC).2,fun D hD =>
    hmax D (mem_filter.mpr ⟨mem_powerset.mpr hD.2.1,hD⟩)⟩


private def Touch (G : W → W → Prop) (C : Finset W) (x : W) : Prop :=
  ∃ z ∈ C, G z x

private def Maximal (G : W → W → Prop) (S C : Finset W) : Prop :=
  ∀ D, Admissible G S D → D.card ≤ C.card

-- If a vertex touches the connected piece, an admissible pair cannot avoid
-- the piece and this new vertex all at once.
private theorem noGrowth (hs : ∀ a b, G a b → G b a) {S C : Finset W}
    (sub : C ⊆ S) (hc : Connected G C) (hm : Maximal G S C)
    {x : W} (hx : x ∈ S) (hx' : x ∉ C) (ht : Touch G C x)
    {u w : W} (hp : Pair G S u w) (hu : u ∉ C) (hw : w ∉ C)
    (hux : u ≠ x) (hwx : w ≠ x) : False := by
  classical
  obtain ⟨z,hz,e⟩ := ht
  have H : Admissible G S (insert x C) :=
    ⟨insert_nonempty _ _, insert_subset hx sub, attach hs hc hz e, u,w,hp,
      fun h => (mem_insert.mp h).elim hux hu, fun h => (mem_insert.mp h).elim hwx hw⟩
  exact (card_lt_card (ssubset_insert hx')).not_ge (hm _ H)

-- The only possible neighbours outside C are the two removed vertices.
private theorem noCross (hs : ∀ a b, G a b → G b a) {S C : Finset W}
    (sub : C ⊆ S) (hc : Connected G C) (hm : Maximal G S C)
    {u w : W} (hp : Pair G S u w) (hu : u ∉ C) (hw : w ∉ C)
    {x : W} (hx : x ∈ S) (hx' : x ∉ C) (hxu : x ≠ u) (hxw : x ≠ w) :
    ¬ Touch G C x :=
  fun ht => noGrowth hs sub hc hm hx hx' ht hp hu hw hxu.symm hxw.symm

private theorem endpointTouches [DecidableEq W] (hs : ∀ a b, G a b → G b a)
    {S C : Finset W} (cut : ∀ x ∈ S, Connected G (S.erase x))
    (ne : C.Nonempty) (sub : C ⊆ S) (hc : Connected G C) (hm : Maximal G S C)
    {u w : W} (hp : Pair G S u w) (hu : u ∉ C) (hw : w ∉ C) :
    Touch G C u := by
  by_contra h
  obtain ⟨z,hz⟩ := ne
  have hz' : z ∈ S.erase w := mem_erase.mpr ⟨fun e => hw (e ▸ hz),sub hz⟩
  have hu' : u ∈ S.erase w := mem_erase.mpr ⟨hp.2.2.1,hp.1⟩
  refine hu (propagate (cut w hp.2.1) (fun x => x ∈ C) hz' hz ?_ u hu')
  intro x _ y hy hxy hx
  have ht : Touch G C y := ⟨x,hx,hxy⟩
  have hyu : y ≠ u := fun e => h (e ▸ ht)
  by_contra hy'
  exact noCross hs sub hc hm hp hu hw (mem_erase.mp hy).2 hy' hyu (mem_erase.mp hy).1 ht

-- Following a path from u that avoids w shows every vertex outside the
-- connected piece and the two removed vertices is adjacent to u.
private theorem dominates [DecidableEq W] (hs : ∀ a b, G a b → G b a)
    {S C : Finset W} (cut : ∀ x ∈ S, Connected G (S.erase x))
    (sub : C ⊆ S) (hc : Connected G C) (hm : Maximal G S C)
    {u w : W} (hp : Pair G S u w) (hu : u ∉ C) (hw : w ∉ C) (ht : Touch G C w) :
    ∀ y ∈ S, y ∉ C → y ≠ u → y ≠ w → G u y := by
  have hu' : u ∈ S.erase w := mem_erase.mpr ⟨hp.2.2.1,hp.1⟩
  have step : ∀ x ∈ S.erase w, ∀ y ∈ S.erase w, G x y →
      (x = u ∨ x ∈ C ∨ G u x) → (y = u ∨ y ∈ C ∨ G u y) := by
    intro x hx y hy hxy h
    by_cases hyu : y = u
    · exact Or.inl hyu
    by_cases hyC : y ∈ C
    · exact Or.inr (Or.inl hyC)
    obtain ⟨hyw,hyS⟩ := mem_erase.mp hy
    right; right
    rcases h with e | hxC | hux
    · exact e ▸ hxy
    · exact (noCross hs sub hc hm hp hu hw hyS hyC hyu hyw ⟨x,hxC,hxy⟩).elim
    · by_contra hnot
      have hpair : Pair G S u y :=
        ⟨hp.1,hyS,Ne.symm hyu,hnot,x,(mem_erase.mp hx).2,hux,hxy⟩
      exact noGrowth hs sub hc hm hp.2.1 hw ht hpair hu hyC hp.2.2.1 hyw
  intro y hy hyC hyu hyw
  have h := propagate (cut w hp.2.1) (fun x => x = u ∨ x ∈ C ∨ G u x)
    hu' (Or.inl rfl) step y (mem_erase.mpr ⟨hyw,hy⟩)
  exact (h.resolve_left hyu).resolve_left hyC

private theorem third {x : W} [DecidablePred (G x)] {S : Finset W} {u w : W}
    (hdeg : 3 ≤ (S.filter (G x)).card) :
    ∃ z ∈ S, G x z ∧ z ≠ u ∧ z ≠ w := by
  classical
  by_contra h
  have sub : S.filter (G x) ⊆ ({u,w} : Finset W) := by
    intro z hz
    obtain ⟨hzS,hxz⟩ := mem_filter.mp hz
    by_cases hzu : z = u
    · exact mem_insert.mpr (Or.inl hzu)
    have hzw : z = w := by
      by_contra hn
      exact h ⟨z,hzS,hxz,hzu,hn⟩
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr hzw))
  have hle := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_singleton] at hle
  exact (show ¬ 3 ≤ 1 + 1 by decide) (hdeg.trans hle)

-- Delete a neighbour a of u in C together with an exterior vertex x.
-- Every neighbour of x left in S lies in the component of u, since w
-- can still be reached through a third neighbour of x.
private theorem bypass [DecidableEq W] (hl : ∀ i, ¬ G i i) (hs : ∀ i j, G i j → G j i)
    {S C : Finset W} (cut : ∀ i ∈ S, Connected G (S.erase i))
    (sub : C ⊆ S) {u w : W} (hp : Pair G S u w) (hu : u ∉ C) (hw : w ∉ C)
    (du : ∀ y ∈ S, y ∉ C → y ≠ u → y ≠ w → G u y)
    (dw : ∀ y ∈ S, y ∉ C → y ≠ w → y ≠ u → G w y)
    {a x : W} (ha : a ∈ C) (hxu : x ≠ u) (hxw : x ≠ w)
    (barrier : ¬ Touch G C x)
    (hex : ∃ z ∈ S, G x z ∧ z ≠ u ∧ z ≠ w) :
    Connected G ((S.erase a).erase x) := by
  let T := (S.erase a).erase x
  have keep {y : W} (hys : y ∈ S) (hyc : y ∉ C) (hyx : y ≠ x) : y ∈ T :=
    mem_erase.mpr ⟨hyx,mem_erase.mpr ⟨fun e => hyc (e.symm ▸ ha),hys⟩⟩
  have huT := keep hp.1 hu hxu.symm
  have hwT := keep hp.2.1 hw hxw.symm
  have ext {y : W} (hxy : G x y) : y ∉ C :=
    fun hy => barrier ⟨y,hy,hs _ _ hxy⟩
  obtain ⟨z,hz,hxz,hzu,hzw⟩ := hex
  have hzT := keep hz (ext hxz) (fun e => hl x (e ▸ hxz))
  have hwpath : Path G T u w :=
    Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single ⟨huT,hzT,du z hz (ext hxz) hzu hzw⟩)
      ⟨hzT,hwT,hs _ _ (dw z hz (ext hxz) hzw hzu)⟩
  have step : ∀ i ∈ S.erase a, ∀ j ∈ S.erase a, G i j →
      (i = x ∨ Path G T u i) → (j = x ∨ Path G T u j) := by
    intro i hi j hj hij h
    by_cases hjx : j = x
    · exact Or.inl hjx
    have hjT : j ∈ T := mem_erase.mpr ⟨hjx,hj⟩
    right
    by_cases hix : i = x
    · subst i
      by_cases hju : j = u
      · subst j; exact Relation.ReflTransGen.refl
      by_cases hjw : j = w
      · subst j; exact hwpath
      exact Relation.ReflTransGen.single ⟨huT,hjT,
        du j (mem_erase.mp hj).2 (ext hij) hju hjw⟩
    exact Relation.ReflTransGen.tail (h.resolve_left hix) ⟨mem_erase.mpr ⟨hix,hi⟩,hjT,hij⟩
  refine via (v := u) hs ?_
  intro y hy
  have h := propagate (cut a (sub ha)) (fun i => i = x ∨ Path G T u i)
    (mem_erase.mp huT).2 (Or.inr Relation.ReflTransGen.refl) step y (mem_erase.mp hy).2
  exact h.resolve_left (mem_erase.mp hy).1

end CherryProof

open CherryProof Finset

theorem Conjectures.ListEdgeColouring.LovaszTwoConnectedCherry : (by
  classical
  exact ∀ (W : Type) [Fintype W] (G : W → W → Prop),
    (∀ x, ¬ G x x) →
    (∀ x y, G x y → G y x) →
    let Reach : Finset W → W → W → Prop := fun U =>
      Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ G x y)
    let Conn : Finset W → Prop := fun U => ∀ x ∈ U, ∀ y ∈ U, Reach U x y
    let Deg : Finset W → W → ℕ := fun U x => (U.filter (G x)).card
    ∀ (S : Finset W) (d : ℕ),
      3 ≤ d →
      (∀ x ∈ S, Deg S x = d) →
      Conn S →
      (∀ x ∈ S, Conn (S.erase x)) →
      (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G a b) →
      ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, u ≠ w ∧ G u v ∧ G v w ∧ ¬ G u w ∧ Conn ((S.erase u).erase w)) := by
  classical
  intro W _ G hl hs Reach Conn Deg S d hd hdeg hconn hcut hnon
  obtain ⟨i,hi,j,hj,hij,hno⟩ := hnon
  have connected : Connected G S := hconn
  have cut : ∀ t ∈ S, Connected G (S.erase t) := hcut
  -- Maximize a connected set disjoint from the ends of an induced path
  -- of length two. Its middle vertex need not belong to this set.
  obtain ⟨C,⟨ne,sub,hc,u,w,hp,hu,hw⟩,hm⟩ :=
    maximize hl (firstPair connected hi hj hij hno)
  obtain ⟨v,hv,huv,hvw⟩ := hp.2.2.2.2
  by_cases hfull : ((S.erase u).erase w) ⊆ C
  · refine ⟨u,hp.1,v,hv,w,hp.2.1,hp.2.2.1,huv,hvw,hp.2.2.2.1,?_⟩
    have he : (S.erase u).erase w = C := by
      refine Subset.antisymm hfull ?_
      intro z hz
      exact mem_erase.mpr ⟨fun e => hw (e ▸ hz),mem_erase.mpr ⟨fun e => hu (e ▸ hz),sub hz⟩⟩
    rw [he]
    exact hc
  obtain ⟨x,hx,hxC⟩ := Finset.not_subset.mp hfull
  obtain ⟨hxw,hx'⟩ := mem_erase.mp hx
  obtain ⟨hxu,hxS⟩ := mem_erase.mp hx'
  have hrev : Pair G S w u :=
    ⟨hp.2.1,hp.1,hp.2.2.1.symm,fun e => hp.2.2.2.1 (hs _ _ e),
      v,hv,hs _ _ hvw,hs _ _ huv⟩
  have tu := endpointTouches hs cut ne sub hc hm hp hu hw
  have tw := endpointTouches hs cut ne sub hc hm hrev hw hu
  have du := dominates hs cut sub hc hm hp hu hw tw
  have dw := dominates hs cut sub hc hm hrev hw hu tu
  obtain ⟨a,ha,hau⟩ := tu
  have barrier := noCross hs sub hc hm hp hu hw hxS hxC hxu hxw
  have hthree : 3 ≤ (S.filter (G x)).card := hd.trans (hdeg x hxS).ge
  refine ⟨a,sub ha,u,hp.1,x,hxS,fun e => hxC (e ▸ ha),
    hau,du x hxS hxC hxu hxw,fun e => barrier ⟨a,ha,e⟩,?_⟩
  exact bypass hl hs cut sub hp hu hw du dw ha hxu hxw barrier (third hthree)

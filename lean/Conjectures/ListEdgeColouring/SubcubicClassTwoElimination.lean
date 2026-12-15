import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Defs
import Mathlib.Logic.Relation
import Mathlib.Data.Sym.Sym2

namespace ProofSubcubicClassTwoElimination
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

private theorem LovaszTwoConnectedCherry : (
by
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
      ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, u ≠ w ∧ G u v ∧ G v w ∧ ¬ G u w ∧ Conn ((S.erase u).erase w)
) := by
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
end ProofSubcubicClassTwoElimination

namespace ProofSubcubicClassTwoElimination
private theorem ReverseBfsListColouring : (
by
  classical
  exact ∀ (W : Type) [Fintype W] (G : W → W → Prop),
    (∀ x, ¬ G x x) →
    (∀ x y, G x y → G y x) →
    let Reach : Finset W → W → W → Prop := fun U =>
      Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ G x y)
    let Conn : Finset W → Prop := fun U => ∀ x ∈ U, ∀ y ∈ U, Reach U x y
    let Deg : Finset W → W → ℕ := fun U x => (U.filter (G x)).card
    ∀ (S : Finset W) (L : W → Finset ℕ),
      Conn S →
      (∀ x ∈ S, Deg S x ≤ (L x).card) →
      (∃ r ∈ S, Deg S r < (L r).card) →
      ∃ c : W → ℕ, (∀ x ∈ S, ∀ y ∈ S, G x y → c x ≠ c y) ∧ ∀ x ∈ S, c x ∈ L x
) := by
  classical
  intro W _ G hloop hsym Reach Conn Deg S L hconn hdeg hroot
  obtain ⟨r, hr, hslack⟩ := hroot
  -- Any nonempty induced subgraph has a vertex with a spare colour.
  -- Otherwise it is closed under edges in S and hence contains the root.
  have spare (U : Finset W) (hU : U ⊆ S) (hne : U.Nonempty) :
      ∃ x ∈ U, (U.filter (G x)).card < (L x).card := by
    by_contra hn
    have closed (x y : W) (hx : x ∈ U) (hy : y ∈ S) (hxy : G x y) : y ∈ U := by
      by_contra hyu
      have hlt : U.filter (G x) ⊂ S.filter (G x) := by
        refine ⟨Finset.filter_subset_filter _ hU, ?_⟩
        intro h
        exact hyu (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hy,hxy⟩))).1
      exact hn ⟨x, hx, lt_of_lt_of_le (Finset.card_lt_card hlt) (hdeg x (hU hx))⟩
    obtain ⟨v,hv⟩ := hne
    have inside (z : W) (hz : Reach S v z) : z ∈ U := by
      unfold Reach at hz
      induction hz with
      | refl => exact hv
      | tail _ hedge ih => exact closed _ _ ih hedge.2.1 hedge.2.2
    exact hn ⟨r, inside r (hconn v (hU hv) r hr),
      lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hU)) hslack⟩
  -- Remove such a vertex, colour the rest, then avoid its neighbours' colours.
  suffices colour : ∀ U : Finset W, U ⊆ S →
      ∃ c : W → ℕ, (∀ x ∈ U, ∀ y ∈ U, G x y → c x ≠ c y) ∧ ∀ x ∈ U, c x ∈ L x from
    colour S (fun _ h => h)
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hU
    rcases U.eq_empty_or_nonempty with hu | hu
    · subst U
      exact ⟨fun _ => 0, by simp⟩
    obtain ⟨v, hv, hlt⟩ := spare U hU hu
    obtain ⟨c, hproper, hlist⟩ := ih (U.erase v) (Finset.erase_ssubset hv)
      (fun _ h => hU (Finset.mem_erase.mp h).2)
    have hsmall : ((U.filter (G v)).image c).card < (L v).card :=
      lt_of_le_of_lt Finset.card_image_le hlt
    obtain ⟨a,ha,hfree⟩ := Finset.not_subset.mp (show ¬ L v ⊆ (U.filter (G v)).image c from
      fun h => hsmall.not_ge (Finset.card_le_card h))
    have avoid (y : W) (hy : y ∈ U) (hvy : G v y) : c y ≠ a :=
      fun he => hfree (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy,hvy⟩, he⟩)
    refine ⟨fun x => if x = v then a else c x, ?_, ?_⟩
    · intro x hx y hy hxy
      by_cases h : x = v
      · subst x
        have hne : y ≠ v := fun he => hloop v (he ▸ hxy)
        simpa only [ite_true, hne, ite_false] using (avoid y hy hxy).symm
      by_cases h' : y = v
      · subst y
        simpa only [ite_true, h, ite_false] using avoid x hx (hsym _ _ hxy)
      simpa only [h, h', ite_false] using
        hproper x (Finset.mem_erase.mpr ⟨h,hx⟩) y (Finset.mem_erase.mpr ⟨h',hy⟩) hxy
    · intro x hx
      by_cases h : x = v
      · subst x
        simpa using ha
      simpa only [h, ite_false] using hlist x (Finset.mem_erase.mpr ⟨h,hx⟩)
end ProofSubcubicClassTwoElimination

namespace ProofSubcubicClassTwoElimination
namespace ListBrooksProof
open Finset
open scoped Classical

variable {W : Type} {G : W → W → Prop} {S U : Finset W} {L : W → Finset ℕ}

private def Path (G : W → W → Prop) (U : Finset W) (x y : W) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ U ∧ b ∈ U ∧ G a b) x y

private def Connected (G : W → W → Prop) (U : Finset W) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, Path G U x y

private def Col (G : W → W → Prop) (L : W → Finset ℕ) (U : Finset W) (c : W → ℕ) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, G x y → c x ≠ c y) ∧ ∀ x ∈ U, c x ∈ L x

private def Can (G : W → W → Prop) (L : W → Finset ℕ) (U : Finset W) : Prop :=
  ∃ c, Col G L U c

-- If a finite graph is disconnected, there is a nonempty closed part
-- avoiding any prescribed vertex.
private theorem separate (hs : ∀ x y, G x y → G y x) (h : ¬ Connected G U)
    {v : W} (_hv : v ∈ U) :
    ∃ B : Finset W, B.Nonempty ∧ B ⊆ U ∧ v ∉ B ∧
      ∀ x ∈ B, ∀ y ∈ U, G x y → y ∈ B := by
  let B := U.filter (fun x => ¬ Path G U v x)
  have ne : B.Nonempty := by
    by_contra hn
    have reach (x : W) (hx : x ∈ U) : Path G U v x := by
      by_contra h'
      exact hn ⟨x,mem_filter.mpr ⟨hx,h'⟩⟩
    apply h
    intro x hx y hy
    have back : Path G U x v := by
      have hp := reach x hx
      unfold Path at hp ⊢
      clear hx
      induction hp with
      | refl => exact .refl
      | tail _ e ih => exact .head ⟨e.2.1,e.1,hs _ _ e.2.2⟩ ih
    exact Relation.ReflTransGen.trans back (reach y hy)
  refine ⟨B,ne,filter_subset _ _,fun h' => (mem_filter.mp h').2 Relation.ReflTransGen.refl,?_⟩
  intro x hx y hy hxy
  exact mem_filter.mpr ⟨hy, fun hp => (mem_filter.mp hx).2
    (Relation.ReflTransGen.tail hp ⟨hy,(mem_filter.mp hx).1,hs _ _ hxy⟩)⟩

-- Form a full colouring from two disjoint pieces.
private theorem join (hs : ∀ x y, G x y → G y x)
    {c b : W → ℕ} (h₁ : Col G L U b) (h₂ : Col G L (S \ U) c)
    (hcross : ∀ x ∈ U, ∀ y ∈ S \ U, G x y → b x ≠ c y) :
    Col G L S (fun x => if x ∈ U then b x else c x) := by
  constructor
  · intro x hx y hy hxy
    by_cases h : x ∈ U <;> by_cases k : y ∈ U <;> simp only [h,k,ite_true,ite_false]
    · exact h₁.1 x h y k hxy
    · exact hcross x h y (mem_sdiff.mpr ⟨hy,k⟩) hxy
    · exact (hcross y k x (mem_sdiff.mpr ⟨hx,h⟩) (hs _ _ hxy)).symm
    · exact h₂.1 x (mem_sdiff.mpr ⟨hx,h⟩) y (mem_sdiff.mpr ⟨hy,k⟩) hxy
  · intro x hx
    dsimp only
    split
    · next h => exact h₁.2 x h
    · next h => exact h₂.2 x (mem_sdiff.mpr ⟨hx,h⟩)

private theorem minConnected (hs : ∀ x y, G x y → G y x)
    (bad : ¬ Can G L S) (small : ∀ P ⊂ S, Can G L P) : Connected G S := by
  rcases S.eq_empty_or_nonempty with h | ⟨v,hv⟩
  · subst S
    intro x hx
    simp at hx
  by_contra h
  obtain ⟨B,ne,sub,hvB,cl⟩ := separate hs h hv
  obtain ⟨b,hb⟩ := small B ⟨sub,fun h' => hvB (h' hv)⟩
  obtain ⟨c,hc⟩ := small _ (sdiff_ssubset sub ne)
  exact bad ⟨_,join hs hb hc (fun x hx y hy e =>
    ((mem_sdiff.mp hy).2 (cl x hx y (mem_sdiff.mp hy).1 e)).elim)⟩

-- Once the outside is coloured, each remaining vertex loses at most one
-- colour per outside neighbour. In a bad graph equality must hold on any
-- connected remainder, since a strict inequality would allow reverse BFS.
private theorem rigid [Fintype W] (hl : ∀ x, ¬ G x x) (hs : ∀ x y, G x y → G y x)
    (bound : ∀ x ∈ S, (S.filter (G x)).card ≤ (L x).card)
    (bad : ¬ Can G L S) (sub : U ⊆ S) (hc : Connected G U)
    {c : W → ℕ} (hcol : Col G L (S \ U) c) {v : W} (hv : v ∈ U) :
    (S.filter (G v)).card = (L v).card ∧
    (∀ y ∈ S \ U, G v y → c y ∈ L v) ∧
    ∀ y ∈ S \ U, ∀ z ∈ S \ U, G v y → G v z → c y = c z → y = z := by
  let N (x : W) := (S \ U).filter (G x)
  let B (x : W) := (N x).image c
  let M (x : W) := L x \ B x
  have deg (x : W) : (N x).card + (U.filter (G x)).card = (S.filter (G x)).card := by
    have eq : N x = S.filter (G x) \ U.filter (G x) := by
      ext i
      simp only [N, mem_filter, mem_sdiff]
      tauto
    rw [eq,card_sdiff_add_card_eq_card (filter_subset_filter _ sub)]
  have price (x : W) : (L x ∩ B x).card ≤ (B x).card :=
    card_le_card inter_subset_right
  have size (x : W) : (B x).card ≤ (N x).card := card_image_le
  have identity (x : W) : (M x).card + (L x ∩ B x).card = (L x).card :=
    card_sdiff_add_card_inter _ _
  have plenty (x : W) (hx : x ∈ U) : (U.filter (G x)).card ≤ (M x).card := by
    have := bound x (sub hx)
    have := deg x
    have := price x
    have := size x
    have := identity x
    omega
  have tight : ¬ (U.filter (G v)).card < (M v).card := by
    intro slack
    obtain ⟨b,hb,hm⟩ := ProofSubcubicClassTwoElimination.ReverseBfsListColouring
      W G hl hs U M hc plenty ⟨v,hv,slack⟩
    have h₁ : Col G L U b := ⟨hb,fun x hx => (mem_sdiff.mp (hm x hx)).1⟩
    apply bad
    refine ⟨_,join hs h₁ hcol ?_⟩
    intro x hx y hy e he
    exact (mem_sdiff.mp (hm x hx)).2 (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,e⟩,he.symm⟩)
  have := bound v (sub hv)
  have := deg v
  have := price v
  have := size v
  have := identity v
  have eq : B v = L v ∩ B v := (eq_of_subset_of_card_le inter_subset_right (by omega)).symm
  have inj : Set.InjOn c ↑(N v) := card_image_iff.mp (show (B v).card = (N v).card by omega)
  refine ⟨by omega, ?_, ?_⟩
  · intro y hy e
    have hm : c y ∈ B v := mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,e⟩,rfl⟩
    exact (mem_inter.mp (eq ▸ hm : c y ∈ L v ∩ B v)).1
  · intro y hy z hz ey ez h
    exact inj (mem_filter.mpr ⟨hy,ey⟩) (mem_filter.mpr ⟨hz,ez⟩) h

-- A precoloured vertex x isolated on the outside can be assigned any
-- of its colours. At a neighbour v on the inside this forces identical
-- lists, and rules out a second outside neighbour of v.
private theorem variableOutside [Fintype W] (hl : ∀ x, ¬ G x x)
    (hs : ∀ x y, G x y → G y x) {d : ℕ}
    (bound : ∀ x ∈ S, (S.filter (G x)).card ≤ d)
    (lists : ∀ x ∈ S, d ≤ (L x).card) (bad : ¬ Can G L S)
    (small : ∀ P ⊂ S, Can G L P)
    (sub : U ⊆ S) (hc : Connected G U)
    {v x : W} (hv : v ∈ U) (hx : x ∈ S \ U) (edge : G v x)
    (isolated : ∀ y ∈ S \ U, ¬ G x y) :
    L x = L v ∧ ∀ y ∈ S \ U, G v y → x = y := by
  let P := S \ U
  have smallP : P.erase x ⊂ S :=
    ⟨fun _ h => (mem_sdiff.mp (mem_erase.mp h).2).1,
      fun h => (mem_erase.mp (h (mem_sdiff.mp hx).1)).1 rfl⟩
  obtain ⟨c,hc'⟩ := small _ smallP
  let f (a : ℕ) (y : W) := if y = x then a else c y
  have paint (a : ℕ) (ha : a ∈ L x) : Col G L P (f a) := by
    constructor
    · intro y hy z hz he
      have ny : y ≠ x := fun h => isolated z hz (h ▸ he)
      have nz : z ≠ x := fun h => isolated y hy (h ▸ hs _ _ he)
      simpa only [f,ny,nz,ite_false] using
        hc'.1 y (mem_erase.mpr ⟨ny,hy⟩) z (mem_erase.mpr ⟨nz,hz⟩) he
    · intro y hy
      by_cases he : y = x
      · subst y; simpa [f] using ha
      simpa only [f,he,ite_false] using hc'.2 y (mem_erase.mpr ⟨he,hy⟩)
  have le := fun y (hy : y ∈ S) => (bound y hy).trans (lists y hy)
  have incl : L x ⊆ L v := by
    intro a ha
    have h := (rigid hl hs le bad sub hc (paint a ha) hv).2.1 x hx edge
    simpa [f] using h
  obtain ⟨c₀,h₀⟩ := small _ (sdiff_ssubset sub ⟨v,hv⟩)
  have heq := (rigid hl hs le bad sub hc h₀ hv).1
  have same := eq_of_subset_of_card_le incl
    (heq.symm.le.trans ((bound v (sub hv)).trans (lists x (mem_sdiff.mp hx).1)))
  refine ⟨same,?_⟩
  intro y hy he
  by_contra hne
  have hyx : y ≠ x := Ne.symm hne
  have hcy : c y ∈ L x := by
    rw [same]
    have h := (rigid hl hs le bad sub hc h₀ hv).2.1 x hx edge
    have h' := (rigid hl hs le bad sub hc (paint (c₀ x) (same.symm ▸ h)) hv).2.1 y hy he
    simpa [f,hyx] using h'
  exact hne ((rigid hl hs le bad sub hc (paint _ hcy) hv).2.2 x hx y hy edge he
    (by simp [f]))

private theorem crossing (hc : Connected G S) (ne : U.Nonempty) (sub : U ⊆ S)
    {v : W} (hv : v ∈ S) (hn : v ∉ U) :
    ∃ x ∈ U, ∃ y ∈ S, y ∉ U ∧ G x y := by
  by_contra h
  obtain ⟨z,hz⟩ := ne
  have closed (i : W) (hi : i ∈ S) : Path G S z i → i ∈ U := by
    clear hi
    unfold Path
    intro path
    induction path with
    | refl => exact hz
    | @tail i j _ e ih =>
      by_contra hn'
      exact h ⟨i,ih,j,e.2.1,hn',e.2.2⟩
  exact hn (closed v hv (hc z (sub hz) v hv))

private def Side (G : W → W → Prop) (S B : Finset W) : Prop :=
  B.Nonempty ∧ B ⊆ S ∧ ∃ t ∈ S, t ∉ B ∧
    (∃ z ∈ S, z ∉ B ∧ z ≠ t) ∧ ∀ x ∈ B, ∀ y ∈ S, G x y → y ∈ B ∨ y = t

private theorem noCut [Fintype W] (hl : ∀ x, ¬ G x x)
    (hs : ∀ x y, G x y → G y x) {d : ℕ}
    (bound : ∀ x ∈ S, (S.filter (G x)).card ≤ d)
    (lists : ∀ x ∈ S, d ≤ (L x).card) (bad : ¬ Can G L S)
    (small : ∀ P ⊂ S, Can G L P) (hc : Connected G S) :
    ∀ v ∈ S, Connected G (S.erase v) := by
  intro v hv
  by_contra h
  let A := S.powerset.filter (Side G S)
  have neA : A.Nonempty := by
    have ne : (S.erase v).Nonempty := by
      by_contra he
      apply h
      intro z hz
      exact (he ⟨z,hz⟩).elim
    obtain ⟨z,hz⟩ := ne
    obtain ⟨B,neB,subs,hz',closed⟩ := separate hs h hz
    have sub : B ⊆ S := fun _ hi => (mem_erase.mp (subs hi)).2
    refine ⟨B,mem_filter.mpr ⟨mem_powerset.mpr sub,neB,sub,v,hv,
      fun h' => (mem_erase.mp (subs h')).1 rfl,
      ⟨z,(mem_erase.mp hz).2,hz',(mem_erase.mp hz).1⟩,?_⟩⟩
    intro i hi j hj edge
    by_cases hjv : j = v
    · exact Or.inr hjv
    exact Or.inl (closed i hi j (mem_erase.mpr ⟨hjv,hj⟩) edge)
  obtain ⟨B,hB,hmin⟩ := exists_min_image A Finset.card neA
  obtain ⟨neB,sub,t,ht,htB,⟨z,hz,hzB,hzt⟩,closed⟩ := (mem_filter.mp hB).2
  -- A smallest side has a neighbour x of t. There is also a neighbour
  -- of t outside that side, since the original graph is connected.
  obtain ⟨x,hx,b,hb,hbB,hxb⟩ := crossing hc neB sub ht htB
  have hxt : G x t := (Or.resolve_left (closed x hx b hb hxb) hbB) ▸ hxb
  let O := S \ insert t B
  have hzO : z ∈ O := mem_sdiff.mpr ⟨hz,fun h' => (mem_insert.mp h').elim hzt hzB⟩
  have htO : t ∉ O := fun h' => (mem_sdiff.mp h').2 (mem_insert_self _ _)
  obtain ⟨y,hy,c,hcS,hcO,hyc⟩ := crossing hc ⟨z,hzO⟩ sdiff_subset ht htO
  obtain ⟨hyS,hyB'⟩ := mem_sdiff.mp hy
  have hyt : y ≠ t := fun e => hyB' (mem_insert.mpr (Or.inl e))
  have hyB : y ∉ B := fun e => hyB' (mem_insert.mpr (Or.inr e))
  have hct : c = t := by
    by_contra hct
    have hcb : c ∉ B := fun e => (closed c e y hyS (hs _ _ hyc)).elim hyB hyt
    exact hcO (mem_sdiff.mpr ⟨hcS,fun h' => (mem_insert.mp h').elim hct hcb⟩)
  have hty : G t y := hs _ _ (hct ▸ hyc)
  let T := (insert t B).erase x
  have htx : t ≠ x := fun e => htB (e.symm ▸ hx)
  have htT : t ∈ T := mem_erase.mpr ⟨htx,mem_insert_self _ _⟩
  have subT : T ⊆ S := fun _ hi => insert_subset ht sub (mem_erase.mp hi).2
  -- Otherwise a component away from t would form a smaller side at x.
  have conn : Connected G T := by
    by_contra hnc
    obtain ⟨D,neD,subD,htD,clD⟩ := separate hs hnc htT
    have subDB : D ⊆ B := by
      intro i hi
      exact (mem_insert.mp (mem_erase.mp (subD hi)).2).resolve_left (fun e => htD (e ▸ hi))
    have subDS : D ⊆ S := fun _ hi => sub (subDB hi)
    have hxD : x ∉ D := fun hi => (mem_erase.mp (subD hi)).1 rfl
    have sideD : Side G S D := by
      refine ⟨neD,subDS,x,sub hx,hxD,⟨t,ht,htD,htx⟩,?_⟩
      intro i hi j hj edge
      by_cases hjx : j = x
      · exact Or.inr hjx
      have hjT : j ∈ T := mem_erase.mpr ⟨hjx,
        mem_insert.mpr (closed i (subDB hi) j hj edge).symm⟩
      exact Or.inl (clD i hi j hjT edge)
    exact (card_lt_card (show D ⊂ B from ⟨subDB,fun h' => hxD (h' hx)⟩)).not_ge
      (hmin D (mem_filter.mpr ⟨mem_powerset.mpr subDS,sideD⟩))
  have hxP : x ∈ S \ T := mem_sdiff.mpr ⟨sub hx,fun hi => (mem_erase.mp hi).1 rfl⟩
  have hyP : y ∈ S \ T := mem_sdiff.mpr ⟨hyS,fun hi => hyB' (mem_erase.mp hi).2⟩
  have isolated : ∀ i ∈ S \ T, ¬ G x i := by
    intro i hi e
    have hix : i ≠ x := fun he => hl x (he ▸ e)
    exact (mem_sdiff.mp hi).2 (mem_erase.mpr ⟨hix,
      mem_insert.mpr (closed x hx i (mem_sdiff.mp hi).1 e).symm⟩)
  have hxy := (variableOutside hl hs bound lists bad small subT conn htT hxP
    (hs _ _ hxt) isolated).2 y hyP hty
  exact hyB (hxy ▸ hx)

private theorem eliminate [Fintype W] (hl : ∀ x, ¬ G x x)
    (hs : ∀ x y, G x y → G y x) {d : ℕ} (hd : 3 ≤ d)
    (bound : ∀ x ∈ S, (S.filter (G x)).card ≤ d)
    (lists : ∀ x ∈ S, d ≤ (L x).card)
    (clique : ∀ K ⊆ S, K.card = d + 1 → ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧ ¬ G x y)
    (small : ∀ P ⊂ S, Can G L P) : Can G L S := by
  by_contra bad
  have conn := minConnected hs bad small
  have cut := noCut hl hs bound lists bad small conn
  have le := fun x (hx : x ∈ S) => (bound x hx).trans (lists x hx)
  have full : ∀ x ∈ S, (S.filter (G x)).card = d := by
    intro x hx
    have emp : Col G L (S \ S) (fun _ => 0) := by simp [Col]
    have eq := (rigid hl hs le bad (Subset.refl S) conn emp hx).1
    exact le_antisymm (bound x hx) ((lists x hx).trans eq.ge)
  have nonedge : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G a b := by
    rcases S.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · subst S
      exact (bad ⟨fun _ => 0, by simp [Col]⟩).elim
    have sub : insert x (S.filter (G x)) ⊆ S := insert_subset hx (filter_subset _ _)
    have hxx : x ∉ S.filter (G x) := fun h => hl x (mem_filter.mp h).2
    obtain ⟨a,ha,b,hb,hne,hn⟩ := clique _ sub (by rw [card_insert_of_notMem hxx,full x hx])
    exact ⟨a,sub ha,b,sub hb,hne,hn⟩
  -- Removing one vertex leaves a connected set. Its list must coincide
  -- with each neighbour's, since this vertex can take any listed colour.
  have same (x : W) (hx : x ∈ S) (y : W) (hy : y ∈ S) (e : G y x) : L x = L y := by
    have hy' : y ∈ S.erase x := mem_erase.mpr ⟨fun eq => hl x (eq ▸ e),hy⟩
    have hx' : x ∈ S \ S.erase x := mem_sdiff.mpr ⟨hx,fun h => (mem_erase.mp h).1 rfl⟩
    refine (variableOutside hl hs bound lists bad small (erase_subset x S)
      (cut x hx) hy' hx' e ?_).1
    intro i hi ex
    exact (mem_sdiff.mp hi).2 (mem_erase.mpr
      ⟨fun eq => hl x (eq ▸ ex),(mem_sdiff.mp hi).1⟩)
  obtain ⟨u,hu,v,hv,w,hw,huw,huv,hvw,hno,hc⟩ :=
    ProofSubcubicClassTwoElimination.LovaszTwoConnectedCherry W G hl hs S d hd full conn cut nonedge
  let T := (S.erase u).erase w
  have sub : T ⊆ S := fun _ h => (mem_erase.mp (mem_erase.mp h).2).2
  have hvT : v ∈ T := mem_erase.mpr ⟨fun eq => hl w (eq ▸ hvw),
    mem_erase.mpr ⟨fun eq => hl u (eq ▸ huv),hv⟩⟩
  have huP : u ∈ S \ T := mem_sdiff.mpr ⟨hu,fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl⟩
  have hwP : w ∈ S \ T := mem_sdiff.mpr ⟨hw,fun h => (mem_erase.mp h).1 rfl⟩
  have casesP (i : W) (hi : i ∈ S \ T) : i = u ∨ i = w := by
    obtain ⟨hiS,hiT⟩ := mem_sdiff.mp hi
    by_cases hiu : i = u
    · exact Or.inl hiu
    right
    by_contra hiw
    exact hiT (mem_erase.mpr ⟨hiw,mem_erase.mpr ⟨hiu,hiS⟩⟩)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (L v).card from
    lt_of_lt_of_le (by decide : 0 < 3) (hd.trans (lists v hv)))
  -- The two nonadjacent ends can now share colour a. This contradicts
  -- rigidity at the middle vertex since the remainder is connected.
  have paint : Col G L (S \ T) (fun _ => a) := by
    constructor
    · intro i hi j hj edge
      rcases casesP i hi with h | h <;> rcases casesP j hj with k | k <;> subst i <;> subst j
      · exact (hl u edge).elim
      · exact (hno edge).elim
      · exact (hno (hs _ _ edge)).elim
      · exact (hl w edge).elim
    · intro i hi
      rcases casesP i hi with he | he
      · subst i; rw [same u hu v hv (hs _ _ huv)]; exact ha
      · subst i; rw [same w hw v hv hvw]; exact ha
  exact huw ((rigid hl hs le bad sub hc paint hvT).2.2 u huP w hwP (hs _ _ huv) hvw rfl)
end ListBrooksProof

open ListBrooksProof Finset

private theorem ErdosRubinTaylorListBrooks : (
by
  classical
  exact ∀ (W : Type) [Fintype W] (G : W → W → Prop),
    (∀ x, ¬ G x x) →
    (∀ x y, G x y → G y x) →
    let Deg : Finset W → W → ℕ := fun U x => (U.filter (G x)).card
    ∀ (S : Finset W) (d : ℕ) (L : W → Finset ℕ),
      3 ≤ d →
      (∀ x ∈ S, Deg S x ≤ d) →
      (∀ x ∈ S, d ≤ (L x).card) →
      (∀ K ⊆ S, K.card = d + 1 → ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧ ¬ G x y) →
      ∃ c : W → ℕ, (∀ x ∈ S, ∀ y ∈ S, G x y → c x ≠ c y) ∧ ∀ x ∈ S, c x ∈ L x
) := by
  classical
  intro W _ G hl hs Deg S d L hd
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro bound lists clique
    refine eliminate hl hs hd bound lists clique ?_
    intro P hP
    refine ih P hP ?_ (fun i hi => lists i (hP.1 hi)) ?_
    · intro i hi
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hP.1)).trans
        (bound i (hP.1 hi))
    · intro K hk
      exact clique K (fun _ hi => hP.1 (hk hi))
end ProofSubcubicClassTwoElimination

namespace ProofSubcubicClassTwoElimination
open Finset

private theorem LineCliqueAndMultigraphBound : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let DegBound : SetE → ℕ → Prop := fun S k => ∀ v : V, (Star S v).card ≤ k
    (Loop → ∀ (S : SetE) (d : ℕ) (K : SetE),
      DegBound S d → K ⊆ S → (∀ e ∈ K, ∀ f ∈ K, e ≠ f → Adj e f) → 2 * K.card ≤ 3 * d) ∧
    (Loop → ∀ (S : SetE) (d : ℕ) (L : Lists),
      3 ≤ d → DegBound S d → Exact S (2 * d - 2) L → Sol S L)) := by
  have brooks := ProofSubcubicClassTwoElimination.ErdosRubinTaylorListBrooks
  classical
  intro V E _ ends
  let adj := fun e f : E => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
  let star := fun (S : Finset E) (v : V) => S.filter (fun e => v ∈ ends e)
  have bound (S : Finset E) (d : ℕ) (K : Finset E) (hd : ∀ v, (star S v).card ≤ d)
      (hKS : K ⊆ S) (hc : ∀ e ∈ K, ∀ f ∈ K, e ≠ f → adj e f) :
      2 * K.card ≤ 3 * d := by
    by_cases hK : K.Nonempty
    · obtain ⟨e, he⟩ := hK
      have meet (a : E) (ha : a ∈ K) (b : E) (hb : b ∈ K) :
          ∃ v, v ∈ ends a ∧ v ∈ ends b := by
        by_cases h : a = b
        · subst b
          exact ⟨_, Sym2.out_fst_mem (ends a), Sym2.out_fst_mem (ends a)⟩
        · exact (hc a ha b hb h).2
      obtain ⟨u, v, huv⟩ : ∃ u v, ends e = s(u,v) :=
        ⟨_, _, (Sym2.mk_fst_out_snd_out (ends e)).symm⟩
      have cover (x : E) (hx : x ∈ K) : u ∈ ends x ∨ v ∈ ends x := by
        obtain ⟨z, hz, hzx⟩ := meet e he x hx
        rw [huv] at hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact .inl hzx
        · exact .inr hzx
      have center (z : V) (hz : ∀ x ∈ K, z ∈ ends x) : 2 * K.card ≤ 3 * d := by
        have s : K ⊆ star S z := fun x hx => mem_filter.mpr ⟨hKS hx, hz x hx⟩
        have := (card_le_card s).trans (hd z)
        omega
      by_cases hall : ∀ x ∈ K, u ∈ ends x
      · exact center u hall
      by_cases hall' : ∀ x ∈ K, v ∈ ends x
      · exact center v hall'
      obtain ⟨f, hf⟩ := not_forall.mp hall
      obtain ⟨hfK, huf⟩ := Classical.not_imp.mp hf
      obtain ⟨g, hg⟩ := not_forall.mp hall'
      obtain ⟨hgK, hvg⟩ := Classical.not_imp.mp hg
      obtain ⟨w, hwf, hwg⟩ := meet f hfK g hgK
      have hvw : v ≠ w := fun h => hvg (h.symm ▸ hwg)
      have huw : u ≠ w := fun h => huf (h.symm ▸ hwf)
      have ef : ends f = s(v,w) :=
        (Sym2.mem_and_mem_iff hvw).mp ⟨(cover f hfK).resolve_left huf, hwf⟩
      have eg : ends g = s(u,w) :=
        (Sym2.mem_and_mem_iff huw).mp ⟨(cover g hgK).resolve_right hvg, hwg⟩
      have sub₁ : K ⊆ star S u ∪ star S v := by
        intro x hx
        rcases cover x hx with h | h
        · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hKS hx, h⟩))
        · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hKS hx, h⟩))
      have sub₂ : K ⊆ (star S u ∩ star S v) ∪ star S w := by
        intro x hx
        by_cases hw : w ∈ ends x
        · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hKS hx, hw⟩))
        obtain ⟨a, ha, hax⟩ := meet f hfK x hx
        obtain ⟨b, hb, hbx⟩ := meet g hgK x hx
        rw [ef] at ha
        rw [eg] at hb
        have hav := (Sym2.mem_iff.mp ha).resolve_right (fun h => hw (h ▸ hax))
        have hbu := (Sym2.mem_iff.mp hb).resolve_right (fun h => hw (h ▸ hbx))
        exact mem_union.mpr (.inl (mem_inter.mpr
          ⟨mem_filter.mpr ⟨hKS hx, hbu ▸ hbx⟩, mem_filter.mpr ⟨hKS hx, hav ▸ hax⟩⟩))
      have h1 := card_le_card sub₁
      have h2 := (card_le_card sub₂).trans (card_union_le _ _)
      have h3 := card_union_add_card_inter (star S u) (star S v)
      have hu := hd u
      have hv := hd v
      have hw := hd w
      omega
    · rw [not_nonempty_iff_eq_empty.mp hK, card_empty]
      omega
  constructor
  · intro _
    exact bound
  · intro _ S d L h3 hd hL
    have irr : ∀ e, ¬ adj e e := fun _ h => h.1 rfl
    have sym : ∀ e f, adj e f → adj f e := by
      rintro e f ⟨hn, v, hv, hw⟩
      exact ⟨hn.symm, v, hw, hv⟩
    apply brooks E adj irr sym S (2 * d - 2) L (by omega)
    · intro e he
      let _ : DecidablePred (adj e) := fun _ => Classical.propDecidable _
      obtain ⟨u, v, huv⟩ : ∃ u v, ends e = s(u,v) :=
        ⟨_, _, (Sym2.mk_fst_out_snd_out (ends e)).symm⟩
      have hu : e ∈ star S u := mem_filter.mpr ⟨he, by rw [huv]; exact Sym2.mem_mk_left _ _⟩
      have hv : e ∈ star S v := mem_filter.mpr ⟨he, by rw [huv]; exact Sym2.mem_mk_right _ _⟩
      have sub : S.filter (adj e) ⊆ (star S u).erase e ∪ (star S v).erase e := by
        intro f hf
        obtain ⟨hfS, hne, w, hwe, hwf⟩ := mem_filter.mp hf
        rw [huv] at hwe
        rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · exact mem_union.mpr (.inl (mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨hfS, hwf⟩⟩))
        · exact mem_union.mpr (.inr (mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨hfS, hwf⟩⟩))
      have h1 := (card_le_card sub).trans (card_union_le _ _)
      have h2 : ((star S u).erase e).card + 1 ≤ d := (card_erase_add_one hu).le.trans (hd u)
      have h4 : ((star S v).erase e).card + 1 ≤ d := (card_erase_add_one hv).le.trans (hd v)
      change (S.filter (adj e)).card ≤ 2 * d - 2
      omega
    · exact fun e he => (hL e he).ge
    · intro K hKS hcard
      by_contra hall
      have hc : ∀ e ∈ K, ∀ f ∈ K, e ≠ f → adj e f := by
        intro e he f hf hn
        by_contra h
        exact hall ⟨e, he, f, hf, hn, h⟩
      have h := bound S d K hd hKS hc
      omega
end ProofSubcubicClassTwoElimination

open Finset

theorem Conjectures.ListEdgeColouring.SubcubicClassTwoElimination : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let DegBound : SetE → ℕ → Prop := fun S k => ∀ v : V, (Star S v).card ≤ k
    (Loop →
      (∀ (S : SetE) (L : Lists), DegBound S 3 → Exact S 4 L → Sol S L) ∧
      (∀ (S : SetE) (k : ℕ) (L : Lists), DegBound S 3 → 4 ≤ k → Plain S k → Exact S k L → Sol S L))) := by
  have lineBound := ProofSubcubicClassTwoElimination.LineCliqueAndMultigraphBound
  classical
  intro V E _ ends
  dsimp only
  intro hloop
  have four := (lineBound V E ends).2 hloop
  constructor
  · intro S L hd he
    exact four S 3 L (by decide) hd he
  · intro S k L hd hk _ he
    have small (e : E) : ∃ t : Finset ℕ, t ⊆ L e ∧ (e ∈ S → t.card = 4) := by
      by_cases h : e ∈ S
      · obtain ⟨t, ht, ht4⟩ := exists_subset_card_eq (s := L e)
          (show 4 ≤ (L e).card from hk.trans (he e h).ge)
        exact ⟨t, ht, fun _ => ht4⟩
      · exact ⟨∅, empty_subset _, fun he' => (h he').elim⟩
    choose M hM heM using small
    obtain ⟨c, hc, fit⟩ := four S 3 M (by decide) hd heM
    exact ⟨c, hc, fun e h => hM e (fit e h)⟩

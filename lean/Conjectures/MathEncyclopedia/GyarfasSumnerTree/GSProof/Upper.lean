import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Prune
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.MaxChain
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Vertex

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Overlap
open SimpleGraph Records Layer
open scoped Classical
noncomputable section
variable {g : Graph} {r h d n K σ B Q : ℕ} {p : Blocks g r} {w : ℕ → ℕ}
   {X : Set g.V} {W : Set p.B} {F : Graph → Prop} {q : Proxy p} {i : Fin r}

def zoom (p : Blocks g r) (q : Proxy p) (X : Set g.V) (sub : X ⊆ p.X)
    (W : Set p.B) (i : Fin r) : Blocks g 1 := by
  letI := p.fin
  exact { p.atPosition X sub i W (fun _ => (∅ : Finset Unit)) with
    ρ := fun S : Set W => q.ν (Subtype.val '' S)
    mono := fun _ _ h => q.mono (Set.image_mono h)
    subadd := fun S T => by
      refine le_trans (q.mono ?_) (q.add _ _)
      rintro _ ⟨x,hx,rfl⟩
      exact hx.imp (fun h => ⟨x,h,rfl⟩) (fun h => ⟨x,h,rfl⟩)
    card := fun S => (q.dom _).trans ((p.card _).trans (Set.ncard_image_le)) }

theorem zoom_reg (reg : p.Regular σ w) (sub : X ⊆ p.X) {v : ℕ → ℕ} (wit : Witness q v)
    (W : Set p.B) (i : Fin r) : (zoom p q X sub W i).Regular σ v := by
  let := p.fin
  have orig := p.posRegular reg X sub i W (fun _ => (∅ : Finset Unit))
  refine ⟨orig.1,orig.2.1,?_⟩
  intro t U gt
  obtain ⟨Z,sz,small,big⟩ := wit t (Subtype.val '' U) gt
  let A : Set W := Subtype.val ⁻¹' Z
  have incl : A ⊆ U := by
    intro x hx
    obtain ⟨z,hz,eq⟩ := sz hx
    exact Subtype.val_injective eq ▸ hz
  have eq : Subtype.val '' A = Z := Set.image_preimage_eq_of_subset
    (sz.trans (Set.image_subset_range _ _))
  refine ⟨A,incl,?_,?_⟩
  · have nc := Set.ncard_image_of_injective A (f := Subtype.val) Subtype.val_injective
    rw [eq] at nc
    exact nc.ge.trans small
  · change t < q.ν (Subtype.val '' A)
    rwa [eq]

theorem zoom_mass (sub : X ⊆ p.X) (y : g.V) :
    q.ν (W ∩ p.slice i y) ≤
      (zoom p q X sub W i).ρ ((zoom p q X sub W i).support y) := by
  apply q.mono
  exact fun b hb => ⟨⟨b,hb.1⟩,⟨0,hb.2⟩,rfl⟩

structure Canopy (p : Blocks g r) (q : Proxy p) (X : Set g.V) (W : Set p.B) (i : Fin r)
    (d h Q : ℕ) where
  f : Full d h ↪g g.G
  T : Finset g.V
  Z : Finset p.B
  sites : EndPt d h → Set p.B
  rows : ↑T ⊆ X
  used : ↑Z ⊆ W
  numT : T.card ≤ Nat.card (Addr d h)
  numZ : Z.card ≤ Nat.card (Addr d h)
  shape : ∀ x, f x ∈ T ∨ ∃ b ∈ Z, f x = p.pos (b,i)
  ins : ∀ u, sites u ⊆ W
  mass : ∀ u, Q < q.ν (sites u)
  fresh : ∀ u, ∀ b ∈ sites u, b ∉ Z
  adj : ∀ u, ∀ b ∈ sites u, ∀ x, g.G.Adj (f x) (p.pos (b,i)) ↔ x = u.val

theorem canopy (sub : X ⊆ p.X)
    (res : (zoom p q X sub W i).Result d h (Q + Nat.card (Addr d h))) :
    Nonempty (Canopy p q X W i d h Q) := by
  let := p.fin
  let := Fintype.ofFinite p.B
  let := Fintype.ofFinite (Addr d h)
  obtain ⟨_,f,shape,leaf⟩ := res
  let T := (Finset.univ.image f).filter (· ∈ X)
  let Z := Finset.univ.filter (fun b : p.B => b ∈ W ∧ p.pos (b,i) ∈ Set.range f)
  have sz : Z.card ≤ Nat.card (Addr d h) := by
    rw [Nat.card_eq_fintype_card,← Finset.card_univ]
    refine le_trans ?_ (Finset.card_image_le (f := f))
    apply Finset.card_le_card_of_injOn (fun b => p.pos (b,i))
    · intro b hb
      obtain ⟨u,hu⟩ := (Finset.mem_filter.mp hb).2.2
      exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hu⟩
    · exact fun _ _ _ _ eq => congrArg Prod.fst (p.pos.injective eq)
  let D := fun u : EndPt d h => (zoom p q X sub W i).kept (Set.range f ∩ X) (f u.val)
  let S := fun u => Subtype.val '' D u
  refine ⟨⟨f,T,Z,fun u => S u \ ↑Z,fun _ hx => (Finset.mem_filter.mp hx).2,
    fun _ hz => (Finset.mem_filter.mp hz).2.1,?_,sz,?_,?_,?_,fun _ _ h => h.2,?_⟩⟩
  · rw [Nat.card_eq_fintype_card,← Finset.card_univ]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  · intro x
    rcases shape x with h|⟨b,hb⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),h⟩)
    · exact Or.inr ⟨b.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.property,x,hb⟩,hb⟩
  · rintro u _ ⟨⟨b,hb,rfl⟩,_⟩
    exact b.property
  · intro u
    have big : Q + Nat.card (Addr d h) < q.ν (S u) := (leaf u.val u.property).2
    have cov : S u ⊆ (S u \ ↑Z) ∪ ↑Z := fun _ hx => or_iff_not_imp_right.mpr fun hn => ⟨hx,hn⟩
    have cost := (q.dom ↑Z).trans ((p.card _).trans (Set.ncard_coe_finset _).le)
    have add := (q.mono cov).trans (q.add _ _)
    exact lt_of_not_ge fun le => big.not_ge (add.trans (Nat.add_le_add le (cost.trans sz)))
  · rintro u _ ⟨⟨b,hb,rfl⟩,_⟩ x
    constructor
    · intro adj
      rcases shape x with hx|⟨z,hz⟩
      · exact f.injective (by_contra fun ne => hb.2 (f x) ⟨⟨x,rfl⟩,hx⟩ ne ⟨0,adj⟩)
      · rw [hz] at adj
        exact (p.independent i z.val b.val adj).elim
    · rintro rfl
      obtain ⟨_,he⟩ := hb.1
      exact he

abbrev Site (d h : ℕ) := EndPt d h × Fin d

def tip (z : Site d h) : EndPt d (h+1) := ⟨child z,child_depth z⟩

def back (v : EndPt d (h+1)) := (exact_depth v).choose

theorem right (v : EndPt d (h+1)) : child (back v) = v.val := (exact_depth v).choose_spec.symm

theorem back_inj : Function.Injective (@back d h) := by
  intro x y he
  apply Subtype.ext
  rw [← right x,← right y,he]

theorem back_tip (z : Site d h) : back (tip z) = z := child_inj (right _)

theorem finishHigh (hd : 2 ≤ d) (hn : Nat.card (Addr d (h+2)) ≤ n)
    (sub : X ⊆ p.X) (t : Canopy p q X W i d h Q)
    [Fintype (Site d h)] {m : ℕ}
    (a : Selected p (h+2) n K B d i t.T t.Z
      (fun x : Site d h × Fin m => t.sites x.1.1))
    (u : Site d h → Fin m)
    (avoid : ∀ j k, j ≠ k → ∀ x, a.block (j,u j) ∉ p.support (a.row x (k,u k))) :
    p.Result d (h+2) K := by
  let := Fintype.ofFinite (Addr d (h+2))
  let b := fun z : Site d h => a.block (z,u z)
  let y := fun z => p.pos (b z,i)
  let R := fun (z : Site d (h+1)) => a.row z.2 (back z.1,u (back z.1))
  have bi : Function.Injective b := by
    intro j k he
    by_contra ne
    let x : Fin d := ⟨0,by omega⟩
    apply avoid j k ne x
    change b j ∈ _
    rw [he]
    exact ⟨i,a.adj _ _⟩
  have yi : Function.Injective y := fun _ _ he => bi (congrArg Prod.fst (p.pos.injective he))
  have yout (z) : y z ∉ p.X := p.outside _
  have ri : Function.Injective R := by
    intro j k he
    obtain ⟨eq1,eq2⟩ := a.inj j.2 (back j.1,u (back j.1)) k.2 (back k.1,u (back k.1)) he
    exact Prod.ext (back_inj (congrArg Prod.fst eq2)) eq1
  have ry (z v) : g.G.Adj (y z) (R v) ↔ z = back v.1 := by
    constructor
    · intro h
      exact by_contra fun ne => avoid z _ ne v.2 ⟨i,h.symm⟩
    · rintro rfl
      exact (a.adj _ _).symm
  have xy (x z) : t.f x ≠ y z := by
    intro he
    rcases t.shape x with hx|⟨v,hv,hx⟩
    · exact yout z (he ▸ sub (t.rows hx))
    · have eq : v = b z := congrArg Prod.fst (p.pos.injective (hx.symm.trans he))
      exact t.fresh z.1 _ (a.blocks (z,u z)) (show b z ∈ t.Z from eq ▸ hv)
  obtain ⟨f,fo,fn'⟩ := graft t.f y yi xy (fun x z => t.adj _ _ (a.blocks (z,u z)) x)
    (fun _ _ => p.independent _ _ _)
  have old (x) (v) : ¬ g.G.Adj (t.f x) (R v) := by
    intro edge
    rcases t.shape x with hx|⟨l,hl,hx⟩
    · exact a.antitop (by omega) _ _ _ hx edge.symm
    · rw [hx] at edge
      exact a.miss _ _ _ hl ⟨i,edge.symm⟩
  have diff (x) (v) : f x ≠ R v := by
    rcases Layer.split x with ⟨x,rfl⟩|⟨z,rfl⟩
    · rw [fo]
      intro e
      rcases t.shape x with hx|⟨l,_,hx⟩
      · exact a.avoid _ _ (e ▸ hx)
      · exact p.outside (l,i) ((e.symm.trans hx) ▸ a.inside v.2 (back v.1,u (back v.1)))
    · rw [fn']
      exact fun eq => yout z (eq.symm ▸ a.inside v.2 (back v.1,u (back v.1)))
  have attach (x) (v : Site d (h+1)) : g.G.Adj (f x) (R v) ↔ x = v.1.val := by
    rcases Layer.split x with ⟨x,rfl⟩|⟨z,rfl⟩
    · rw [fo]
      refine iff_of_false (old _ _) ?_
      intro eq
      have depth := v.1.property
      rw [← eq] at depth
      change x.val.length = h+1 at depth
      have := x.property
      omega
    · rw [fn',ry,← right v.1]
      exact child_inj.eq_iff.symm
  obtain ⟨f',fo',fn''⟩ := graft f R ri diff attach (fun _ _ => a.anti (by omega) _ _ _ _)
  have shape (x) : f' x ∈ t.T ∨ f' x ∈ Set.range (Function.uncurry a.row) ∨
      ∃ b, f' x = p.pos (b,i) := by
    rcases Layer.split x with ⟨x,rfl⟩|⟨z,rfl⟩
    · rw [fo']
      rcases Layer.split x with ⟨x,rfl⟩|⟨z,rfl⟩
      · rw [fo]
        exact (t.shape x).imp_right fun ⟨v,_,eq⟩ => Or.inr ⟨v,eq⟩
      · exact Or.inr (Or.inr ⟨b z,fn' z⟩)
    · exact Or.inr (Or.inl ⟨(z.2,(back z.1,u (back z.1))),(fn'' _).symm⟩)
  refine ⟨i,f',?_,?_⟩
  · intro x
    rcases shape x with hx|⟨⟨z,j⟩,e⟩|ht
    · exact Or.inl (sub (t.rows hx))
    · exact Or.inl (e ▸ a.inside z j)
    · exact Or.inr ht
  · intro x hx
    obtain ⟨z,rfl⟩ := exact_depth (⟨x,hx⟩ : EndPt d (h+2))
    rw [fn'']
    let U := Set.range f' ∩ p.X
    let A := (Set.toFinite U).toFinset
    have subA : ↑A ⊆ (↑t.T : Set g.V) ∪ Set.range (Function.uncurry a.row) := by
      rw [show (↑A : Set g.V) = U by simp [A]]
      rintro v ⟨⟨x,rfl⟩,hv⟩
      rcases shape x with h|h|⟨u,e⟩
      · exact .inl h
      · exact .inr h
      · exact (p.outside _ (e ▸ hv)).elim
    have size : A.card ≤ n := by
      rw [← Set.ncard_eq_toFinset_card]
      exact (Set.ncard_le_ncard (Set.inter_subset_left (s := Set.range f') (t := p.X))).trans
        ((Set.ncard_range_of_injective f'.injective).le.trans hn)
    refine ⟨a.inside _ _,?_⟩
    have ok := a.priv z.2 (back z.1,u (back z.1)) A subA size
    simpa only [A,Set.Finite.coe_toFinset] using ok

 

theorem highTerm {s : FailedC F d (h+2) r σ K w} (hd : 2 ≤ d) (cover : Cover F h)
    (n B : ℕ) (enough : Nat.card (Addr d (h+2)) ≤ n) : Termination s n B d := by
  let := Fintype.ofFinite (Site d h)
  let L := Fintype.card (Site d h)
  let m := L * (L * (d*B)) + 1
  let I := Site d h × Fin m
  let N := Nat.card (Addr d h)
  let Q := budget (Fintype.card I) B n (w K) d N N
  obtain ⟨t,step⟩ := cover d hd 1 Nat.zero_lt_one σ (Q+N) (fun u => (u+1)^(r*d)*w u)
  refine ⟨t,?_⟩
  intro j q X W i sub wit supply big high
  obtain ⟨z⟩ := canopy (Q := Q) sub (step _ (s.member j) (zoom (s.p j) q X sub W i)
    (zoom_reg (s.reg j) sub wit W i) big
    (fun y hy => (high y hy).trans_le (zoom_mass sub y)))
  let S := fun x : I => z.sites x.1.1
  obtain ⟨sel⟩ := supply (Fintype.card I) N N Q le_rfl le_rfl z.T z.Z
    z.numT z.numZ z.rows z.used S (fun x => z.ins _) (fun x => z.mass _)
  obtain ⟨u,avoid⟩ := prune sel (Nat.lt_succ_self _)
  exact s.fails j (finishHigh hd enough sub z sel u avoid)

end
end GS.Overlap

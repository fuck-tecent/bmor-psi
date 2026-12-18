import Mathlib

/- Closed-set selections and coarser orders with least points.
   The two-sided cut method and ray-local uniformity follow the mathematics
   of K. Motooka and T. Yamauchi, Colloq. Math. 152 (2018), and K. Motooka,
   Weak selections and countable compactness, Topology Proc. 53 (2019).
   The Topology by Example account of these arguments (TBE-OP-2616)
   was consulted. This file develops the cuts independently.
   To handle least points, extract well-order records coinitial in the
   upward closure of a proposed counterexample. Interleaving and sequential
   compactness leave a closed coinitial subset where the original selection
   agrees on pairs with the order. A decreasing sequence of closed strips,
   built using continuity at whole closed initial segments, then contradicts
   continuity at a two-point set. -/


namespace Select389
open Set

variable {X : Type}

/- Read the two directions of a tournament using a single Boolean index;
   true is the initial segment, false is the final segment. -/
def cmp (R : X → X → Prop) (b : Bool) (x y : X) : Prop :=
  if b then R x y else R y x

theorem revcmp (R : X → X → Prop) (b : Bool) (x y : X) :
    cmp R (!b) x y ↔ cmp R b y x := by cases b <;> rfl

structure Arena (R : X → X → Prop) : Prop where
  total : ∀ x y, R x y ∨ R y x
  antisymm : ∀ x y, R x y → R y x → x = y

variable {R r : X → X → Prop} [IsWellOrder X r]

theorem Arena.orient (ht : Arena R) (b : Bool) : Arena (cmp R b) := by
  refine ⟨fun x y => ?_,fun x y h k => ?_⟩
  · cases b
    · exact ht.total y x
    · exact ht.total x y
  cases b
  · exact ht.antisymm x y k h
  · exact ht.antisymm x y h k

/- Cuts follow the pivot construction of Motooka and Yamauchi. Comparisons
   made by older separating pivots have precedence over the new pivot. -/
noncomputable def cut (R r : X → X → Prop) [IsWellOrder X r] :
    X → Bool → Set X :=
  (IsWellOrder.wf (r:=r)).fix (C := fun _ => Bool → Set X)
    (fun x prev b => {y |
      ((∃ p, ∃ h : r p x, x ∈ prev p h (!b) ∧ y ∈ prev p h b) ∨ cmp R b y x) ∧
      ¬∃ p, ∃ h : r p x, x ∈ prev p h b ∧ y ∈ prev p h (!b)})

def old (R r : X → X → Prop) [IsWellOrder X r] (x : X) (b : Bool) : Set X :=
  {y | ∃ p, r p x ∧ x ∈ cut R r p (!b) ∧ y ∈ cut R r p b}

theorem cut_mem {x y : X} {b : Bool} :
    y ∈ cut R r x b ↔ (y ∈ old R r x b ∨ cmp R b y x) ∧ y ∉ old R r x (!b) := by
  rw [cut,WellFounded.fix_eq]
  unfold old cut
  cases b <;> simp only [mem_ofPred_eq,exists_prop] <;> rfl

theorem Arena.meet (ht : Arena R) {x y : X} {b : Bool} (h : y ∈ cut R r x b)
    (k : y ∈ cut R r x (!b)) : y = x := by
  obtain ⟨h,h'⟩ := cut_mem.mp h
  obtain ⟨k,k'⟩ := cut_mem.mp k
  rw [Bool.not_not] at k'
  exact (ht.orient b).antisymm y x (h.resolve_left k')
    ((revcmp _ _ _ _).mp (k.resolve_left h'))

theorem Arena.pivot (ht : Arena R) (r : X → X → Prop) [IsWellOrder X r] (x : X) (b : Bool) :
    x ∈ cut R r x b := by
  apply cut_mem.mpr
  refine ⟨Or.inr (by simpa using (ht.orient b).total x x),?_⟩
  rintro ⟨p,hp,hx,hx'⟩
  exact irrefl _ ((ht.meet hx' hx) ▸ hp)

theorem avoid {x p y : X} {b : Bool} (hp : r p x) (hx : x ∈ cut R r p b)
    (hy : y ∈ cut R r x b) : y ∉ cut R r p (!b) := by
  intro hn
  exact (cut_mem.mp hy).2 ⟨p,hp,by simpa only [Bool.not_not] using hx,hn⟩

theorem Arena.cover (ht : Arena R) (r : X → X → Prop) [IsWellOrder X r] (x : X) :
    ∀ (y : X) (b : Bool), y ∈ cut R r x b ∨ y ∈ cut R r x (!b) := by
  induction x using (IsWellOrder.wf (r:=r)).induction with
  | h x ih =>
    intro y b
    have sep {d : Bool} {p q : X} (hp : r p x) (hpq : r p q)
        (hx : x ∈ cut R r p (!d)) (hy : y ∈ cut R r p d)
        (hx' : x ∈ cut R r q d) (hy' : y ∈ cut R r q (!d)) : False := by
      rcases ih p hp q d with h|h
      · exact avoid hpq h hx' hx
      · exact avoid hpq h hy' (by simpa only [Bool.not_not] using hy)
    have dis : y ∈ old R r x b → y ∈ old R r x (!b) → False := by
      rintro ⟨p,hp,hx,hy⟩ ⟨q,hq,hx',hy'⟩
      rw [Bool.not_not] at hx'
      rcases trichotomous_of r p q with h|rfl|h
      · exact sep hp h hx hy hx' hy'
      · exact irrefl _ ((ht.meet hx' hx) ▸ hp)
      · exact sep (d:=!b) hq h (by simpa only [Bool.not_not] using hx') hy' hx
          (by simpa only [Bool.not_not] using hy)
    rw [cut_mem,cut_mem,Bool.not_not,revcmp]
    have := (ht.orient b).total y x
    tauto

theorem Arena.persist (ht : Arena R) {x : X} {b : Bool} :
    old R r x b ⊆ cut R r x b := by
  intro y hy
  exact (ht.cover r x y b).resolve_right fun h => (cut_mem.mp h).2
    (by simpa only [Bool.not_not] using hy)

theorem Arena.turn (ht : Arena R) {x y : X} {b : Bool} (hy : y ∈ cut R r x b) :
    x ∈ cut R r y (!b) := by
  rcases trichotomous_of r x y with h|rfl|h
  · exact ht.persist ⟨x,h,by simpa only [Bool.not_not] using hy,ht.pivot r x (!b)⟩
  · exact ht.pivot r _ _
  · exact (ht.cover r y x b).resolve_left fun hn => avoid h hn hy (ht.pivot r y (!b))

theorem Arena.nest (ht : Arena R) {x y : X} {b : Bool} (hy : y ∈ cut R r x b) :
    cut R r y b ⊆ cut R r x b := by
  intro z hz
  rcases trichotomous_of r x y with h|rfl|h
  · exact (ht.cover r x z b).resolve_right (avoid h hy hz)
  · exact hz
  · exact ht.persist ⟨y,h,ht.turn hy,hz⟩

noncomputable abbrev order (ht : Arena R) (r : X → X → Prop) [IsWellOrder X r] :
    LinearOrder X := by
  classical
  exact {
    le := fun y x => y ∈ cut R r x true
    le_refl := fun x => ht.pivot r x true
    le_trans := fun _ _ _ h k => ht.nest k h
    le_antisymm := fun _ _ h k => ht.meet h (ht.turn k)
    le_total := fun x y => (ht.cover r y x true).imp_right (fun h => ht.turn h)
    toDecidableLE := Classical.decRel _
  }

theorem earlier (ht : Arena R) (r : X → X → Prop) [IsWellOrder X r] :
    letI := order ht r
    ∀ x y : X, x ≤ y → R x y ∨ ∃ z, r z y ∧ x ≤ z ∧ z < y := by
  let := order ht r
  intro x y h
  change x ∈ cut R r y true at h
  rcases (cut_mem.mp h).1 with ⟨z,hz,hy,hx⟩|hr
  · exact Or.inr ⟨z,hz,hx,lt_of_le_of_ne (ht.turn hy) (fun e => irrefl _ (e ▸ hz))⟩
  · exact Or.inl hr

end Select389


open Filter Topology

namespace Select389

private theorem uniform_side {X : Type} [TopologicalSpace X] [SeqCompactSpace X]
    (R : X → X → Prop) (hclosed : IsClosed {p : X × X | R p.1 p.2})
    (htot : ∀ a b, R a b ∨ R b a) (hanti : ∀ a b, R a b → R b a → a=b)
    (a : X) (K Q : Set X) (hK : IsClosed K) (hQ : Q ∈ 𝓝 a)
    (hd : ∀ p ∈ K, p ∉ closure Q) :
    ∃ V ∈ 𝓝 a, ∀ p ∈ K, ¬R p a → ∀ v ∈ V, ¬R p v := by
  classical
  by_contra! hbad
  let P := fun z : X × X => z.1 ∈ K ∧ ¬R z.1 a ∧ z.2 ∈ Q ∧ R z.1 z.2
  have hstep : ∀ s : Finset (X × X), (∀ z ∈ s, P z) →
      ∃ y, P y ∧ ∀ z ∈ s, R y.2 z.1 := by
    intro s hs
    have hV : ∀ᶠ v in 𝓝 a, ∀ z ∈ s, ¬R z.1 v := by
      refine (eventually_all_finset s).2 ?_
      intro z hz
      exact (hclosed.preimage (continuous_const.prodMk continuous_id :
        Continuous (fun v : X => (z.1,v)))).isOpen_compl.mem_nhds (hs z hz).2.1
    obtain ⟨p,hp,hpa,y,⟨hy,hy'⟩,hpy⟩ := hbad _ (inter_mem hQ hV)
    exact ⟨(p,y), ⟨hp,hpa,hy,hpy⟩, fun z hz => (htot _ _).resolve_right (hy' z hz)⟩
  obtain ⟨f,hf,hr⟩ := exists_seq_of_forall_finset_exists P (fun z y => R y.2 z.1) hstep
  obtain ⟨p, _, ψ, hψ, ht₁⟩ :=
    (isSeqCompact_univ : IsSeqCompact (Set.univ : Set X)).subseq_of_frequently_in
      (x := fun n => (f n).1) (Eventually.of_forall (fun n => Set.mem_univ _)).frequently
  obtain ⟨y, _, ρ, hρ, ht₂⟩ :=
    (isSeqCompact_univ : IsSeqCompact (Set.univ : Set X)).subseq_of_frequently_in
      (x := fun n => (f (ψ n)).2) (Eventually.of_forall (fun n => Set.mem_univ _)).frequently
  let φ := ψ ∘ ρ
  have hφ : StrictMono φ := hψ.comp hρ
  have ht₁' : Tendsto (fun n => (f (φ n)).1) atTop (𝓝 p) := ht₁.comp hρ.tendsto_atTop
  have ht₂' : Tendsto (fun n => (f (φ n)).2) atTop (𝓝 y) := ht₂
  have ht : Tendsto (fun n => f (φ n)) atTop (𝓝 (p,y)) := ht₁'.prodMk_nhds ht₂'
  have hp : p ∈ K := hK.mem_of_tendsto ht₁' <|
    Eventually.of_forall fun n => (hf (φ n)).1
  have hy : y ∈ closure Q := isClosed_closure.mem_of_tendsto ht₂' <|
    Eventually.of_forall fun n => subset_closure (hf (φ n)).2.2.1
  have hpy : R p y := hclosed.mem_of_tendsto ht <|
    Eventually.of_forall fun n => (hf (φ n)).2.2.2
  have hyp : R y p := hclosed.mem_of_tendsto
    ((ht₂'.comp (tendsto_add_atTop_nat 1)).prodMk_nhds ht₁') <|
      Eventually.of_forall fun n => hr _ _ (hφ (Nat.lt_succ_self n))
  exact hd p hp ((hanti p y hpy hyp).symm ▸ hy)

theorem uniform {X : Type} [TopologicalSpace X] [SeqCompactSpace X]
    (R : X → X → Prop) (hclosed : IsClosed {p : X × X | R p.1 p.2})
    (htot : ∀ a b, R a b ∨ R b a) (hanti : ∀ a b, R a b → R b a → a=b)
    (c a : X) (hca : ¬ R a c) :
    ∃ V ∈ 𝓝 a, ∀ p, R p c → (∀ v ∈ V, ¬R p v) ∨ (∀ v ∈ V, ¬R v p) := by
  let K := {p : X | R p c}
  have hK : IsClosed K :=
    hclosed.preimage (continuous_id.prodMk continuous_const : Continuous (fun v : X => (v,c)))
  obtain ⟨Q,hQ,W,hW,hQW⟩ := mem_nhds_prod_iff.mp
    (hclosed.isOpen_compl.mem_nhds (x := (a,c)) hca)
  have hd : ∀ p ∈ K, p ∉ closure Q := by
    intro p hp hpl
    have hcl : IsClosed {v : X | R c v} :=
      hclosed.preimage (continuous_const.prodMk continuous_id : Continuous (fun v : X => (c,v)))
    have hcp : R c p := closure_minimal
      (fun v hv => (htot c v).resolve_right (@hQW (v,c) ⟨hv,mem_of_mem_nhds hW⟩)) hcl hpl
    have he := hanti p c hp hcp
    subst p
    obtain ⟨u,hu,hq⟩ := (mem_closure_iff_nhds.mp hpl) W hW
    exact @hQW (u,u) ⟨hq,hu⟩ (by exact (htot u u).elim id id)
  obtain ⟨V,hV,h1⟩ := uniform_side R hclosed htot hanti a K Q hK hQ hd
  obtain ⟨U,hU,h2⟩ := uniform_side (fun p q => R q p) (hclosed.preimage continuous_swap)
    (fun p q => htot q p) (fun p q h g => hanti p q g h) a K Q hK hQ hd
  refine ⟨V ∩ U,inter_mem hV hU,?_⟩
  intro p hp
  by_cases hpa : R p a
  · have hap : ¬R a p := fun h => hca ((hanti p a hpa h) ▸ hp)
    exact Or.inr fun v hv => h2 p hp hap v hv.2
  · exact Or.inl fun v hv => h1 p hp hpa v hv.1

end Select389

namespace Select389
open Set Filter Topology

variable {X : Type} [TopologicalSpace X] [SeqCompactSpace X]
variable {R r : X → X → Prop} [IsWellOrder X r]

omit [SeqCompactSpace X] in
lemma cmp_closed (hr : IsClosed {p : X × X | R p.1 p.2}) (b : Bool) :
    IsClosed {p : X × X | cmp R b p.1 p.2} := by
  cases b
  · exact hr.preimage continuous_swap
  · exact hr

lemma frontier (ht : Arena R) (hr : IsClosed {p : X × X | R p.1 p.2}) {x y : X}
    {b : Bool} (hind : ∀ p, r p x → ∀ d, IsClosed (cut R r p d))
    (hy : y ∈ closure (old R r x b)) (ho : y ∉ old R r x b) : cmp R b y x := by
  by_contra hbad
  have hb := ht.orient b
  obtain ⟨V,hV,hsep⟩ := uniform _ (cmp_closed hr b) hb.total hb.antisymm x y hbad
  let S := {p | r p x ∧ x ∈ cut R r p (!b) ∧ (V ∩ cut R r p b).Nonempty}
  have hs : S.Nonempty := by
    obtain ⟨v,hv,p,hp,hx,hvp⟩ := mem_closure_iff_nhds.mp hy V hV
    exact ⟨p,hp,hx,v,hv,hvp⟩
  obtain ⟨p,⟨hp,hx,v,hv,hvp⟩,hfirst⟩ := (IsWellOrder.wf (r:=r)).has_min S hs
  have lim (q : X) (hq : r q p) (hpq : p ∈ cut R r q b)
      (hyq : y ∈ cut R r q (!b)) : y = q := by
    have hqx : r q x := Trans.trans hq hp
    have hno : x ∉ cut R r q (!b) := fun h =>
      hfirst q ⟨hqx,h,v,hv,ht.nest hpq hvp⟩ hq
    have hq' : x ∈ cut R r q b := (ht.cover r q x b).resolve_right hno
    have sub : old R r x b ⊆ cut R r q b := ht.persist.trans (ht.nest hq')
    exact ht.meet (closure_minimal sub (hind q hqx b) hy) hyq
  have hvR : cmp R b v p := by
    apply (cut_mem.mp hvp).1.resolve_left
    rintro ⟨q,hq,hpq,hvq⟩
    exact hfirst q ⟨Trans.trans hq hp,ht.nest hpq hx,v,hv,hvq⟩ hq
  have hpR : cmp R b p x := by
    apply (revcmp R b x p).mp
    apply (cut_mem.mp hx).1.resolve_left
    rintro ⟨q,hq,hpq,hxq⟩
    rw [Bool.not_not] at hpq
    exact hfirst q ⟨Trans.trans hq hp,hxq,v,hv,ht.nest hpq hvp⟩ hq
  have hpy : ¬cmp R b p y :=
    ((hsep p hpR).resolve_right (fun h => h v hv hvR)) y (mem_of_mem_nhds hV)
  have hblock : y ∈ old R r p (!b) := by
    by_contra hn
    exact ho ⟨p,hp,hx,cut_mem.mpr ⟨Or.inr ((hb.total p y).resolve_left hpy),hn⟩⟩
  obtain ⟨q,hq,hpq,hyq⟩ := hblock
  rw [Bool.not_not] at hpq
  obtain rfl := lim q hq hpq hyq
  apply hpy
  apply (cut_mem.mp hpq).1.resolve_left
  rintro ⟨w,hw,hy',hp'⟩
  exact irrefl _ ((lim w (Trans.trans hw hq) hp' hy') ▸ hw)

theorem closed_cut (ht : Arena R) (hr : IsClosed {p : X × X | R p.1 p.2})
    (r : X → X → Prop) [IsWellOrder X r] (x : X) :
    ∀ b, IsClosed (cut R r x b) := by
  induction x using (IsWellOrder.wf (r:=r)).induction with
  | h x ih =>
    intro b
    apply isClosed_of_closure_subset
    intro y hy
    have bound (p : X) (hp : r p x) (hx : x ∈ cut R r p b)
        (hpy : y ∈ cut R r p (!b)) : y = p :=
      ht.meet (closure_minimal (ht.nest hx) (ih p hp b) hy) hpy
    by_cases ho : y ∈ old R r x b
    · exact ht.persist ho
    have hcmp : cmp R b y x := by
      have sub : cut R r x b ⊆ old R r x b ∪ {v | cmp R b v x} :=
        fun _ hv => (cut_mem.mp hv).1
      have h := closure_mono sub hy
      rw [closure_union] at h
      rcases h with h|h
      · exact frontier ht hr ih h ho
      · have hcl : IsClosed {v | cmp R b v x} :=
          (cmp_closed hr b).preimage (continuous_id.prodMk (continuous_const (y:=x)))
        exact hcl.closure_subset h
    refine cut_mem.mpr ⟨Or.inr hcmp,?_⟩
    rintro ⟨p,hp,hx,hpy⟩
    rw [Bool.not_not] at hx
    obtain rfl := bound p hp hx hpy
    rcases (cut_mem.mp hx).1 with ⟨q,hq,hyq,hxq⟩|hxy
    · exact irrefl _ ((bound q (Trans.trans hq hp) hxq hyq) ▸ hq)
    · exact irrefl _ (((ht.orient b).antisymm _ _ hcmp hxy) ▸ hp)

end Select389

namespace Select389
open Set Topology TopologicalSpace

variable {X : Type} [t : TopologicalSpace X] [SeqCompactSpace X]
    {R : X → X → Prop}

theorem compat (ht : Arena R) (hr : IsClosed {p : X × X | R p.1 p.2})
    (r : X → X → Prop) [IsWellOrder X r] :
    letI := order ht r
    t ≤ Preorder.topology X := by
  let := order ht r
  apply le_generateFrom
  rintro s ⟨x,rfl|rfl⟩
  · have h : IsClosed (Iic x) := closed_cut ht hr r x true
    exact compl_Iic (a:=x) ▸ h.isOpen_compl
  · have h : IsClosed (Ici x) := by
      have he : Ici x = cut R r x false := by
        ext y
        change x ∈ cut R r y true ↔ y ∈ cut R r x false
        exact ⟨fun h => ht.turn h,fun h => ht.turn h⟩
      rw [he]
      exact closed_cut ht hr r x false
    exact compl_Ici (a:=x) ▸ h.isOpen_compl

omit [SeqCompactSpace X] in
theorem order_is_closed [LinearOrder X] (h : t ≤ Preorder.topology X) :
    OrderClosedTopology X := by
  have hc : letI := Preorder.topology X
            IsClosed {p : X × X | p.1 ≤ p.2} := by
    let := Preorder.topology X
    let _ord : OrderTopology X := ⟨rfl⟩
    exact isClosed_le_prod
  exact ⟨hc.mono (TopologicalSpace.prod_mono h h)⟩

end Select389

open Set Filter Topology TopologicalSpace.vietoris
namespace Select389

variable {X : Type} [TopologicalSpace X]

private theorem basis_force (f : Set X → X)
    (hf : letI := TopologicalSpace.vietoris X
          ContinuousOn f {s : Set X | s.Nonempty ∧ IsClosed s})
    (A : Set X) (hA : IsClosed A) (hne : A.Nonempty) (U : Set X) (hU : U ∈ 𝓝 (f A)) :
    ∃ u : Set (Set X), u.Finite ∧ (∀ V ∈ u, IsOpen V) ∧ A ⊆ ⋃₀ u ∧
      (∀ V ∈ u, (A ∩ V).Nonempty) ∧
      ∀ D : Set X, D.Nonempty → IsClosed D → D ⊆ ⋃₀ u →
        (∀ V ∈ u, (D ∩ V).Nonempty) → f D ∈ U := by
  let := TopologicalSpace.vietoris X
  obtain ⟨W,hW,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ((hf A ⟨hne,hA⟩) hU)
  obtain ⟨_,⟨u,⟨hu,hop⟩,rfl⟩,⟨hcov,hhit⟩,h⟩ :=
    TopologicalSpace.vietoris.isTopologicalBasis.mem_nhds_iff.mp hW
  exact ⟨u,hu,hop,hcov,hhit,fun D hn hd hd' he => hsub ⟨h ⟨hd',he⟩,hn,hd⟩⟩

theorem finite_force (f : Set X → X)
    (hf : letI := TopologicalSpace.vietoris X
          ContinuousOn f {s : Set X | s.Nonempty ∧ IsClosed s})
    (A : Set X) (hA : IsClosed A) (hne : A.Nonempty) (U : Set X) (hU : U ∈ 𝓝 (f A)) :
    ∃ W : Finset X, W.Nonempty ∧ (W:Set X) ⊆ A ∧
      ∀ D : Set X, (W:Set X) ⊆ D → D ⊆ A → IsClosed D → f D ∈ U := by
  classical
  obtain ⟨u,hu,_,hcov,hhit,h⟩ := basis_force f hf A hA hne U hU
  obtain ⟨a,ha⟩ := hne
  choose x hx using fun V : u => hhit V V.prop
  let := hu.to_subtype
  let W := ((Set.finite_range x).insert a).toFinset
  have hw (y : X) : y ∈ W ↔ y ∈ insert a (Set.range x) := Set.Finite.mem_toFinset _
  have hw₀ : a ∈ W := (hw a).mpr (Set.mem_insert _ _)
  refine ⟨W,⟨a,hw₀⟩,?_,?_⟩
  · intro y hy
    rcases (hw y).mp hy with rfl|⟨V,rfl⟩
    · exact ha
    · exact (hx V).1
  · intro D hD hs hc
    refine h D ⟨a,hD hw₀⟩ hc (hs.trans hcov) ?_
    intro V hV
    exact ⟨x ⟨V,hV⟩,hD ((hw _).mpr (Set.mem_insert_of_mem _ (mem_range_self _))), (hx ⟨V,hV⟩).2⟩

variable [T2Space X]

private theorem c_insert {x : X} {D : Set X} (hd : IsClosed D) : IsClosed (insert x D) := by
  rw [← singleton_union]
  exact isClosed_singleton.union hd

theorem pair_force (f : Set X → X)
    (hf : letI := TopologicalSpace.vietoris X
          ContinuousOn f {s : Set X | s.Nonempty ∧ IsClosed s})
    (x z : X) (U : Set X) (hU : U ∈ 𝓝 (f {x,z})) :
    ∃ V ∈ 𝓝 x, ∀ D : Set X, D.Nonempty → D ⊆ V → IsClosed D → f (insert z D) ∈ U := by
  obtain ⟨u,hu,hop,hcov,hhit,h⟩ :=
    basis_force f hf {x,z} (c_insert isClosed_singleton) ⟨x,Set.mem_insert _ _⟩ U hU
  let v := {Y ∈ u | x ∈ Y}
  have hfin : v.Finite := hu.subset (fun _ hY => hY.1)
  have hopen : IsOpen (⋂ Y ∈ v, Y) := hfin.isOpen_biInter (fun Y hY => hop Y hY.1)
  have hm : x ∈ ⋂ Y ∈ v, Y := mem_iInter₂.mpr (fun _ hY => hY.2)
  refine ⟨⋃₀ u ∩ ⋂ Y ∈ v, Y,
    inter_mem ((isOpen_sUnion hop).mem_nhds (hcov (Set.mem_insert _ _))) (hopen.mem_nhds hm),?_⟩
  rintro D ⟨d,hd⟩ hs hc
  apply h _ ⟨z,Set.mem_insert _ _⟩ (c_insert hc)
  · exact insert_subset (hcov (by simp)) (fun _ hy => (hs hy).1)
  · intro Y hY
    obtain ⟨y,hy,hy'⟩ := hhit Y hY
    rcases hy with rfl|hz
    · exact ⟨d,Set.mem_insert_of_mem _ hd, mem_iInter₂.mp (hs hd).2 Y ⟨hY,hy'⟩⟩
    · rw [mem_singleton_iff] at hz
      subst y
      exact ⟨z,Set.mem_insert _ _,hy'⟩

theorem pair_closed (f : Set X → X)
    (hf : letI := TopologicalSpace.vietoris X
          ContinuousOn f {s : Set X | s.Nonempty ∧ IsClosed s}) :
    IsClosed {p : X × X | f {p.1,p.2} = p.1} := by
  let := TopologicalSpace.vietoris X
  have hp : Continuous (fun p : X × X => ({p.1,p.2} : Set X)) := by
    simp only [← singleton_union]
    exact TopologicalSpace.vietoris.continuous_union.comp
      ((TopologicalSpace.vietoris.continuous_singleton.comp continuous_fst).prodMk
        (TopologicalSpace.vietoris.continuous_singleton.comp continuous_snd))
  exact isClosed_eq (hf.comp_continuous hp (fun p =>
    ⟨⟨p.1,Set.mem_insert _ _⟩,c_insert isClosed_singleton⟩)) continuous_fst

end Select389


open Set Filter Topology
namespace Select389

theorem squeeze {X : Type} [TopologicalSpace X] [LinearOrder X] [SeqCompactSpace X]
    [OrderClosedTopology X] (B : Set X) (hB : IsClosed B) (a : ℕ → X)
    (ha : ∀ n, a n ∈ B) (hd : ∀ n, a (n+1) ≤ a n) :
    ∃ x ∈ B, (∀ n, x ≤ a n) ∧
      ∀ V ∈ 𝓝 x, ∀ᶠ n in Filter.atTop, Set.Icc (a (n+1)) (a n) ⊆ V := by
  have hm := antitone_nat_of_succ_le hd
  obtain ⟨x,φ,hφ,ht⟩ := SeqCompactSpace.tendsto_subseq a
  have hx : x ∈ B := hB.mem_of_tendsto ht (Eventually.of_forall (fun n => ha (φ n)))
  have hxa (n : ℕ) : x ≤ a n := by
    apply le_of_tendsto ht
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop n)] with m hmn
    exact hm hmn
  refine ⟨x,hx,hxa,?_⟩
  intro V hv
  by_contra h
  obtain ⟨ψ,hψ,hbad⟩ := extraction_of_frequently_atTop (Filter.not_eventually.mp h)
  choose b hb hb' using fun n => Set.not_subset.mp (hbad n)
  obtain ⟨y,η,hη,hy⟩ := SeqCompactSpace.tendsto_subseq b
  have hxy : x ≤ y := ge_of_tendsto' hy fun n => (hxa _).trans (hb (η n)).1
  have hya (n : ℕ) : y ≤ a n := by
    apply le_of_tendsto hy
    filter_upwards [(hψ.tendsto_atTop.comp hη.tendsto_atTop).eventually
      (eventually_ge_atTop n)] with m hmn
    exact (hb (η m)).2.trans (hm hmn)
  have hyx : y ≤ x := ge_of_tendsto' ht fun n => hya (φ n)
  have hV : V ∈ 𝓝 y := le_antisymm hxy hyx ▸ hv
  obtain ⟨n,hn⟩ := (hy.eventually (eventually_mem_set.mpr hV)).exists
  exact hb' (η n) hn

end Select389


namespace Select389
open Set Topology Filter

variable {X : Type} [TopologicalSpace X] [T2Space X] [LinearOrder X] [OrderClosedTopology X]

omit [T2Space X] [TopologicalSpace X] [OrderClosedTopology X] in
lemma smaller_in {B : Set X} (hn : ¬ ∃ x, IsLeast B x) {x : X} (hx : x ∈ B) :
    ∃ y ∈ B, y < x := by
  by_contra! h
  exact hn ⟨x,hx,fun y hy => h y hy⟩

theorem step (f : Set X → X)
    (hf : letI := TopologicalSpace.vietoris X
          ContinuousOn f {s : Set X | s.Nonempty ∧ IsClosed s})
    (hs : ∀ s ∈ {s : Set X | s.Nonempty ∧ IsClosed s}, f s ∈ s)
    (B : Set X) (hB : IsClosed B) (hn : ¬∃ x, IsLeast B x) (a : X) (ha : a ∈ B) :
    ∃ b ∈ B, b ≤ a ∧ ∀ z ∈ B, z ≤ b → b < f (insert z (B ∩ Icc b a)) := by
  let A := B ∩ Iic a
  have hA : IsClosed A := hB.inter isClosed_Iic
  have he : A.Nonempty := ⟨a,ha,le_rfl⟩
  have hr : f A ∈ A := hs A ⟨he,hA⟩
  obtain ⟨c,hc,hcf⟩ := smaller_in hn hr.1
  obtain ⟨W,hw,hW,hw'⟩ := finite_force f hf A hA he (Ioi c) (Ioi_mem_nhds hcf)
  have hw0 : W.min' hw ∈ A := hW (Finset.min'_mem _ _)
  let b := min c (W.min' hw)
  have hb : b ∈ B := by rcases min_choice c (W.min' hw) with h|h <;> simp only [b,h,hc,hw0.1]
  have hba : b ≤ a := (min_le_right _ _).trans hw0.2
  refine ⟨b,hb,hba,?_⟩
  intro z hz hzb
  apply lt_of_le_of_lt (min_le_left c (W.min' hw))
  apply hw'
  · intro u hu
    exact Or.inr ⟨(hW hu).1,(min_le_right _ _).trans (Finset.min'_le _ _ hu),(hW hu).2⟩
  · rintro u (rfl|h)
    · exact ⟨hz,hzb.trans hba⟩
    · exact ⟨h.1,h.2.2⟩
  · rw [← singleton_union]
    exact isClosed_singleton.union (hB.inter isClosed_Icc)

variable [SeqCompactSpace X]

theorem descent (f : Set X → X)
    (hf : letI := TopologicalSpace.vietoris X
          ContinuousOn f {s : Set X | s.Nonempty ∧ IsClosed s})
    (hs : ∀ s ∈ {s : Set X | s.Nonempty ∧ IsClosed s}, f s ∈ s)
    (B : Set X) (hB : IsClosed B) (hbe : B.Nonempty)
    (hn : ¬∃ x, IsLeast B x)
    (hsel : ∀ x ∈ B, ∀ y ∈ B, x ≤ y → f {x,y} = x) : False := by
  choose g hg hb using (fun a : B => step f hf hs B hB hn a a.property)
  obtain ⟨a₀,ha₀⟩ := hbe
  let G : B → B := fun a => ⟨g a, hg a⟩
  let s : ℕ → B := fun n => G^[n] ⟨a₀,ha₀⟩
  let a : ℕ → X := fun n => (s n).val
  have hnext (n : ℕ) : a (n+1) = g (s n) := by
    dsimp only [a,s]
    rw [Function.iterate_succ_apply']
  have hd (n : ℕ) : a (n+1) ≤ a n := (hnext n).symm ▸ (hb (s n)).1
  obtain ⟨x,hx,hlo,hV⟩ := squeeze B hB a (fun n => (s n).property) hd
  obtain ⟨z,hz,hzx⟩ := smaller_in hn hx
  have hpair : f {x,z} = z := by rw [Set.pair_comm]; exact hsel z hz x hx hzx.le
  obtain ⟨V,hv,hh⟩ := pair_force f hf x z (Iio x) (by rw [hpair]; exact Iio_mem_nhds hzx)
  obtain ⟨n,hnV⟩ := (hV V hv).exists
  have hlt : f (insert z (B ∩ Icc (a (n+1)) (a n))) < x :=
    hh _ ⟨a (n+1),(s _).property,le_rfl,hd n⟩
      (fun _ u => hnV u.2) (hB.inter isClosed_Icc)
  have hgt : a (n+1) < f (insert z (B ∩ Icc (a (n+1)) (a n))) := by
    have hzb := hzx.le.trans (hlo (n+1))
    rw [hnext] at hzb ⊢
    exact (hb (s n)).2 z hz hzb
  exact (hlo (n+1)).not_gt (hgt.trans hlt)

end Select389


noncomputable section
namespace Select389
open Set Filter
open scoped Topology

theorem record (X : Type) [TopologicalSpace X] [SeqCompactSpace X] [LinearOrder X]
    [OrderClosedTopology X] (R r : X → X → Prop) [IsWellOrder X r]
    (hclosed : IsClosed {p : X × X | R p.1 p.2}) (hrefl : ∀ x, R x x)
    (hpiv : ∀ x y, x ≤ y → R x y ∨ ∃ z, r z y ∧ x ≤ z ∧ z < y)
    (A : Set X) (hA : IsClosed A) (hne : A.Nonempty) (hn : ¬∃ x, IsLeast A x) :
    ∃ B : Set X, IsClosed B ∧ B.Nonempty ∧ (¬∃ x, IsLeast B x) ∧
      ∀ x ∈ B, ∀ y ∈ B, x ≤ y → R x y := by
  classical
  let U : Set X := {x | ∃ a ∈ A, a ≤ x}
  let P : Set X := {x | x∈U ∧ ∀ z ∈ U, z < x → ¬r z x}
  have hAU : A ⊆ U := fun x hx => ⟨x,hx,le_rfl⟩
  have hAleft (a : X) (ha : a ∈ A) : ∃ b ∈ A, b < a := by
    by_contra h
    apply hn
    refine ⟨a,ha,?_⟩
    intro b hb
    exact le_of_not_gt (fun hba => h ⟨b,hb,hba⟩)
  have hUleft (a : X) (ha : a ∈ U) : ∃ b ∈ A, b < a := by
    obtain ⟨q,hq,hqa⟩ := ha
    obtain ⟨b,hb,hbq⟩ := hAleft q hq
    exact ⟨b,hb,hbq.trans_le hqa⟩
  have hPbelow (a : X) (ha : a ∈ U) : ∃ p ∈ P, p < a := by
    obtain ⟨q,hq,hqa⟩ := hUleft a ha
    obtain ⟨p,hp,hmin⟩ := (IsWellOrder.wf (r := r)).has_min (U ∩ Iic q)
      ⟨q,hAU hq,le_rfl⟩
    exact ⟨p,⟨hp.1,fun z hz hzp => hmin z ⟨hz,hzp.le.trans hp.2⟩⟩,lt_of_le_of_lt hp.2 hqa⟩
  have hPord (x : X) (hx : x ∈ P) (y : X) (hy : y ∈ P) (hxy : x ≤ y) : R x y := by
    obtain h | ⟨z,hr,hxz,hzy⟩ := hpiv x y hxy
    · exact h
    · have hz : z ∈ U := by
        obtain ⟨a,ha,hax⟩ := hx.1
        exact ⟨a,ha,hax.trans hxz⟩
      exact (hy.2 z hz hzy hr).elim
  let Q : Set (X×X) := {p | p.2 ≤ p.1} ∪ {p | R p.1 p.2}
  have hQ : IsClosed Q := (isClosed_le continuous_snd continuous_fst).union hclosed
  have hPQ : P ×ˢ P ⊆ Q := by
    intro ⟨x,y⟩ h
    by_cases hxy : x ≤ y
    · exact Or.inr (hPord x h.1 y h.2 hxy)
    · exact Or.inl (le_of_not_ge hxy)
  have hcPQ : closure P ×ˢ closure P ⊆ Q := by
    rw [← closure_prod_eq]
    exact closure_minimal hPQ hQ
  let B := A ∩ closure P
  have hBleft (a : X) (ha : a ∈ A) : ∃ b ∈ B, b < a := by
    obtain ⟨a₀,ha₀,ha₀a⟩ := hAleft a ha
    have hpc (x : A) : ∃ p ∈ P, p < x := hPbelow x (hAU x.property)
    choose p hp hpx using hpc
    have huc (x : A) : ∃ y ∈ A, y < p x := hUleft (p x) (hp x).1
    choose q hq hqp using huc
    let s : ℕ → A := Nat.rec ⟨a₀,ha₀⟩ (fun _ v => ⟨q v,hq v⟩)
    let f : ℕ → X := fun n => (s n).val
    let g : ℕ → X := fun n => p (s n)
    have hfA (n : ℕ) : f n ∈ A := (s n).property
    have hgP (n : ℕ) : g n ∈ P := hp (s n)
    have hgf (n : ℕ) : g n < f n := hpx (s n)
    have hfg (n : ℕ) : f (n+1) < g n := hqp (s n)
    have hmon : Antitone f := (strictAnti_nat_of_succ_lt fun n =>
      (hfg n).trans (hgf n)).antitone
    have hf0 : f 0 = a₀ := rfl
    obtain ⟨y,_,φ,hφ,hfy⟩ := isSeqCompact_univ (x := f) (fun _ => mem_univ _)
    obtain ⟨z,_,ψ,hψ,hgz⟩ := isSeqCompact_univ (x := g) (fun _ => mem_univ _)
    have hyA : y ∈ A := hA.mem_of_tendsto hfy (Eventually.of_forall fun n => hfA (φ n))
    have hzP : z ∈ closure P := isClosed_closure.mem_of_tendsto hgz
      (Eventually.of_forall fun n => subset_closure (hgP (ψ n)))
    have hy_le (n : ℕ) : y ≤ g n := by
      apply le_of_tendsto hfy
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (n+1))] with k hk
      exact (hmon hk).trans (hfg n).le
    have hz_le (n : ℕ) : z ≤ f n := by
      apply le_of_tendsto hgz
      filter_upwards [hψ.tendsto_atTop.eventually (eventually_ge_atTop n)] with k hk
      exact (hgf (ψ k)).le.trans (hmon hk)
    have hyz : y ≤ z := ge_of_tendsto' hgz fun n => hy_le (ψ n)
    have hzy : z ≤ y := ge_of_tendsto' hfy fun n => hz_le (φ n)
    have hyeq : y=z := le_antisymm hyz hzy
    exact ⟨z,⟨hyeq ▸ hyA,hzP⟩,(hz_le 0).trans_lt (hf0.symm ▸ ha₀a)⟩
  refine ⟨B, hA.inter isClosed_closure, ?_, ?_, ?_⟩
  · obtain ⟨a,ha⟩ := hne
    obtain ⟨b,hb,_⟩ := hBleft a ha
    exact ⟨b,hb⟩
  · rintro ⟨a,ha,hale⟩
    obtain ⟨b,hb,hba⟩ := hBleft a ha.1
    exact (not_le_of_gt hba) (hale hb)
  · intro x hx y hy hxy
    obtain h | h := hcPQ (show (x,y) ∈ closure P ×ˢ closure P from ⟨hx.2,hy.2⟩)
    · have he : x=y := le_antisymm hxy h
      rw [he]; exact hrefl y
    · exact h

end Select389
end

namespace Select389
open Set TopologicalSpace

theorem theorem389 (X : Type) (t : TopologicalSpace X) [T2Space X] [SeqCompactSpace X]
    (f : Set X → X)
    (hf : letI := TopologicalSpace.vietoris X
          ContinuousOn f {s : Set X | s.Nonempty ∧ IsClosed s})
    (hs : ∀ s ∈ {s : Set X | s.Nonempty ∧ IsClosed s}, f s ∈ s) :
    ∃ _ : LinearOrder X, t ≤ Preorder.topology X ∧
      ∀ A ∈ {s : Set X | s.Nonempty ∧ IsClosed s}, ∃ x, IsLeast A x := by
  let R := fun x y => f {x,y} = x
  have ht : Arena R := by
    constructor
    · intro x y
      have hxy : IsClosed ({x,y} : Set X) := by
        rw [← singleton_union]
        exact isClosed_singleton.union isClosed_singleton
      have hmem := hs {x,y} ⟨⟨x,mem_insert _ _⟩,hxy⟩
      rcases hmem with h|h
      · exact Or.inl h
      · exact Or.inr (by unfold R; rw [pair_comm]; exact h)
    · intro x y h k
      unfold R at h k
      rw [pair_comm] at k
      exact h.symm.trans k
  have hcl : IsClosed {p : X × X | R p.1 p.2} := pair_closed f hf
  let r : X → X → Prop := WellOrderingRel
  let ord := order ht r
  have hco : t ≤ Preorder.topology X := compat ht hcl r
  let _closed : OrderClosedTopology X := order_is_closed hco
  refine ⟨ord,hco,?_⟩
  intro A hA
  by_contra hn
  obtain ⟨B,hB,he,hno,hr⟩ := record X R r hcl (fun x => (ht.total x x).elim id id)
    (earlier ht r) A hA.2 hA.1 hn
  exact descent f hf hs B hB he hno hr

end Select389

theorem Conjectures.BookProblems.BookProblem389 : (by
  classical
  exact
    ∀ (X : Type) (t : TopologicalSpace X), Infinite X → T2Space X → SeqCompactSpace X →
          (∃ f : Set X → X, (letI := TopologicalSpace.vietoris X; ContinuousOn f ({s : Set X | s.Nonempty ∧ IsClosed s}) ∧ ∀ s ∈ ({s : Set X | s.Nonempty ∧ IsClosed s}), f s ∈ s)) → (∃ _ : LinearOrder X, t ≤ Preorder.topology X ∧ ∀ s ∈ {s : Set X | s.Nonempty ∧ IsClosed s}, ∃ x, IsLeast s x)) := by
  rintro X t _ hT hS ⟨f,hf,hs⟩
  exact Select389.theorem389 X t f hf hs

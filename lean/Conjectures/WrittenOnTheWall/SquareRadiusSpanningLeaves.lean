import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose

/- Written on the Wall II 183. We adapt our independent construction for
182. The hub-to-radius implication is inspired by the preprint of Barlas
Ardıç, Zenodo 24696228. We use an induced path through the specified
vertex and one of its eccentric endpoints, rather than a largest connected
bipartite set. A last-contact argument at a bridge establishes the
radius bound; we need no classification of the whole graph. -/

namespace Wall183Leaves
open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

noncomputable def L (G : SimpleGraph V) : ℕ := by
  classical
  exact sSup {m : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
    (Finset.univ.filter (fun v : V => T.degree v = 1)).card = m}

lemma bound (D : Finset V) (hc : (G.induce (D : Set V)).Connected)
    (hd : ∀ v : V, v ∉ D → ∃ w ∈ D, G.Adj v w) :
    Fintype.card V ≤ D.card + L G := by
  classical
  obtain ⟨d⟩ := hc.nonempty
  have ex : ∀ u, ∃ v ∈ D, u ∉ D → G.Adj u v := by
    intro u
    by_cases h : u ∈ D
    · exact ⟨u,h,fun hn => (hn h).elim⟩
    obtain ⟨v,hv,ha⟩ := hd u h
    exact ⟨v,hv,fun _ => ha⟩
  choose f hf hx using ex
  let H : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧ (u ∈ D ∨ f u = v) ∧ (v ∈ D ∨ f v = u)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  let g : G.induce (D : Set V) →g H := {
    toFun := Subtype.val
    map_rel' := fun {u v} ha => ⟨ha,Or.inl u.property,Or.inl v.property⟩ }
  have hH : H.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨d.val, ?_⟩
    intro v
    by_cases hv : v ∈ D
    · exact (hc d ⟨v,hv⟩).map g
    have ha : H.Adj v (f v) := ⟨hx v hv,Or.inr rfl,Or.inl (hf _)⟩
    exact ((hc d ⟨f v,hf v⟩).map g).trans ha.symm.reachable
  obtain ⟨T,hT,ht⟩ := hH.exists_isTree_le
  have htG : T ≤ G := fun _ _ ha => (hT ha).1
  let S := univ.filter (fun v : V => T.degree v = 1)
  have hsub : Dᶜ ⊆ S := by
    intro v hv
    have ho := mem_compl.mp hv
    have hn : v ≠ d.val := fun he => ho (he.symm ▸ d.property)
    obtain ⟨u,hu⟩ := (ht.connected v d.val).nonempty_neighborSet_left hn
    have un : ∀ w, T.Adj v w → f v = w := fun _ h => (hT h).2.1.resolve_left ho
    exact mem_filter.mpr ⟨mem_univ _, degree_eq_one_iff_existsUnique_adj.mpr
      ⟨u,hu,fun w hw => (un w hw).symm.trans (un u hu)⟩⟩
  have hle : S.card ≤ L G := by
    unfold L
    refine le_csSup ?_ ⟨T,htG,ht,rfl⟩
    refine ⟨Fintype.card V, ?_⟩
    rintro m ⟨U,_,_,rfl⟩
    exact card_le_univ _
  have hsum := (card_le_card hsub).trans hle
  have hh := card_add_card_compl D
  omega
end Wall183Leaves

namespace Wall183Leaves
open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def b (G : SimpleGraph V) : ℕ := by
  classical
  exact sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}

lemma bip (G : SimpleGraph V) (I J : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hJ : G.IsIndepSet (J : Set V)) (hd : Disjoint I J) : I.card + J.card ≤ b G := by
  classical
  unfold b
  refine le_csSup ?_ ⟨I ∪ J, card_union_of_disjoint hd, ?_⟩
  · refine ⟨Fintype.card V, ?_⟩
    rintro m ⟨S,rfl,_⟩
    exact card_le_univ _
  · let U := (↑(I ∪ J) : Set V)
    refine ⟨SimpleGraph.Coloring.mk (fun x : U => if x.val ∈ I then 0 else 1) ?_⟩
    intro x y h
    have ha : G.Adj x.val y.val := h
    by_cases hx : x.val ∈ I
    · have hy : y.val ∉ I := fun hy => hI hx hy ha.ne ha
      simp [hx,hy]
    · have hxj : x.val ∈ J := (mem_union.mp x.property).resolve_left hx
      have hy : y.val ∈ I :=
        (mem_union.mp y.property).resolve_right (fun hyj => hJ hxj hyj ha.ne ha)
      simp [hx,hy]
end Wall183Leaves

namespace Wall183
open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V} {D J : Finset V} {x y : V}

def Covers (G : SimpleGraph V) (D : Finset V) (x : V) : Prop :=
  x ∈ D ∨ ∃ z ∈ D, G.Adj x z

lemma Covers.mono (h : Covers G D x) (hsub : D ⊆ J) : Covers G J x := by
  rcases h with hx|⟨z,hz,ha⟩
  · exact Or.inl (hsub hx)
  · exact Or.inr ⟨z,hsub hz,ha⟩

lemma linked (hc : (G.induce (D : Set V)).Connected) (hsub : D ⊆ J)
    (hcov : ∀ x ∈ J, Covers G D x) : (G.induce (J : Set V)).Connected := by
  obtain ⟨d⟩ := hc.nonempty
  rw [connected_iff_exists_forall_reachable]
  let f := (G.induceHomOfLE (show (D : Set V) ⊆ J from hsub)).toHom
  refine ⟨f d, ?_⟩
  intro v
  rcases hcov v.val v.property with hv | ⟨w, hw, ha⟩
  · exact (hc d ⟨v.val,hv⟩).map f
  · have h' : (G.induce (J : Set V)).Adj v (f ⟨w,hw⟩) := ha
    exact ((hc d ⟨w,hw⟩).map f).trans h'.symm.reachable

lemma single_linked (G : SimpleGraph V) (x : V) :
    (G.induce (↑({x} : Finset V) : Set V)).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨x,mem_singleton_self _⟩, ?_⟩
  rintro ⟨v,hv⟩
  have he : v = x := mem_singleton.mp hv
  subst v
  exact Reachable.rfl

variable [DecidableEq V]

lemma attach_vertex (hc : (G.induce (D : Set V)).Connected) (hx : Covers G D x) :
    (G.induce (↑(insert x D) : Set V)).Connected := by
  refine linked hc (subset_insert _ _) ?_
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact hx
  · exact Or.inl hz

/- A connected set D carries two disjoint independent sets,
A and B. Each new connector costs one vertex but can be paid for by one extra
colored vertex. When we seal all but one of the colored vertices, this preserves
the current surplus |A| + |B| - |D| until the graph is dominated. -/

variable {A B : Finset V} {z : V}

structure Plot (G : SimpleGraph V) (D A B : Finset V) : Prop where
  conn : (G.induce (D : Set V)).Connected
  ai : G.IsIndepSet (A : Set V)
  bi : G.IsIndepSet (B : Set V)
  dis : Disjoint A B
  cov : ∀ v ∈ A ∪ B, Covers G D v

def Sealed (G : SimpleGraph V) (D S : Finset V) : Prop :=
  ∀ z, ¬ Covers G D z → ∀ u ∈ S, ¬ G.Adj z u

def Pending (G : SimpleGraph V) (D S : Finset V) : Prop :=
  ∃ t, ∀ z, ¬ Covers G D z → ∀ u ∈ S, G.Adj z u → u = t

lemma Plot.swap (h : Plot G D A B) : Plot G D B A := by
  refine ⟨h.conn,h.bi,h.ai,h.dis.symm,?_⟩
  rw [union_comm]
  exact h.cov

lemma Plot.advance (h : Plot G D A B) (hx : Covers G D x) (ha : G.Adj z x)
    (hz : ¬ Covers G D z) (he : ∀ a ∈ A, ¬ G.Adj z a) :
    Plot G (insert x D) (insert z A) B := by
  have hzo : z ∉ B := fun hb => hz (h.cov _ (mem_union_right _ hb))
  refine ⟨attach_vertex h.conn hx,?_,h.bi,disjoint_left.mpr ?_,?_⟩
  · intro a ham b hbm hne had
    rcases mem_insert.mp ham with rfl|hta
    · rcases mem_insert.mp hbm with rfl|htb
      · exact hne rfl
      · exact he _ htb had
    · rcases mem_insert.mp hbm with rfl|htb
      · exact he _ hta had.symm
      · exact h.ai hta htb hne had
  · intro a ham hbm
    rcases mem_insert.mp ham with rfl|hta
    · exact hzo hbm
    · exact disjoint_left.mp h.dis hta hbm
  · rw [insert_union]
    intro a ham
    rcases mem_insert.mp ham with rfl|hta
    · exact Or.inr ⟨_,mem_insert_self _ _,ha⟩
    · exact (h.cov a hta).mono (subset_insert _ _)

omit [DecidableEq V] in
lemma boundary (hg : G.Connected) (hc : (G.induce (D : Set V)).Connected)
    (hn : ¬ ∀ z, Covers G D z) :
    ∃ z x, ¬ Covers G D z ∧ Covers G D x ∧ G.Adj z x := by
  obtain ⟨d⟩ := hc.nonempty
  by_contra hh
  apply hn
  intro v
  have hr := (reachable_iff_reflTransGen d.val v).mp (hg d.val v)
  induction hr with
  | refl => exact Or.inl d.property
  | @tail u w _ ha ih =>
    by_contra hz
    exact hh ⟨w,u,hz,ih,ha.symm⟩

lemma Plot.ready (h : Plot G D A B) (hg : G.Connected) (hp : Pending G D (A ∪ B))
    (hn : ¬ ∀ z, Covers G D z) :
    ∃ z x, ¬ Covers G D z ∧ Covers G D x ∧ G.Adj z x ∧
      Sealed G (insert x D) (A ∪ B) ∧
      ((∀ a ∈ A, ¬ G.Adj z a) ∨ ∀ b ∈ B, ¬ G.Adj z b) := by
  obtain ⟨t,ht⟩ := hp
  by_cases he : ∃ z, ¬ Covers G D z ∧ ∃ x ∈ A ∪ B, G.Adj z x
  · obtain ⟨z,hz,x,hx,ha⟩ := he
    have heq := ht z hz x hx ha
    subst x
    refine ⟨z,t,hz,h.cov _ hx,ha,?_,?_⟩
    · intro w hw u hu had
      have hwo : ¬ Covers G D w := fun h' => hw (h'.mono (subset_insert _ _))
      have he' := ht w hwo u hu had
      subst u
      exact hw (Or.inr ⟨t,mem_insert_self _ _,had⟩)
    · rcases mem_union.mp hx with hta|htb
      · exact Or.inr (fun b hb had => disjoint_left.mp h.dis hta
          ((ht z hz b (mem_union_right _ hb) had) ▸ hb))
      · exact Or.inl (fun a ha' had => disjoint_left.mp h.dis
          ((ht z hz a (mem_union_left _ ha') had) ▸ ha') htb)
  obtain ⟨z,x,hz,hx,ha⟩ := boundary hg h.conn hn
  refine ⟨z,x,hz,hx,ha,?_,Or.inl ?_⟩
  · intro w hw u hu had
    exact he ⟨w,fun h' => hw (h'.mono (subset_insert _ _)),u,hu,had⟩
  · intro a ha' had
    exact he ⟨z,hz,a,mem_union_left _ ha',had⟩

lemma Sealed.new_pending (h : Sealed G D A) (z : V) : Pending G D (insert z A) := by
  refine ⟨z,?_⟩
  intro w hw u hu ha
  rcases mem_insert.mp hu with he|hm
  · exact he
  · exact (h w hw u hm ha).elim

variable [Fintype V]

lemma Plot.pay (h : Plot G D A B) (hg : G.Connected) (hp : Pending G D (A ∪ B))
    (e : ℕ) (hsize : D.card + e ≤ A.card + B.card) :
    Fintype.card V + e ≤ Wall183Leaves.L G + Wall183Leaves.b G := by
  classical
  let F := (univ : Finset V).powerset.filter fun S =>
    ∃ A B : Finset V, Plot G S A B ∧ Pending G S (A ∪ B) ∧ S.card + e ≤ A.card + B.card
  have hD : D ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),A,B,h,hp,hsize⟩
  obtain ⟨S,hS,hmax⟩ := F.exists_max_image Finset.card ⟨D,hD⟩
  obtain ⟨U,W,p,pend,hs⟩ := (mem_filter.mp hS).2
  by_cases hall : ∀ z, Covers G S z
  · have l := Wall183Leaves.bound S p.conn (fun v hv => (hall v).resolve_left hv)
    have b := Wall183Leaves.bip G U W p.ai p.bi p.dis
    omega
  obtain ⟨z,x,hz,hx,ha,hseal,hfree⟩ := p.ready hg pend hall
  have hn : x ∉ S := fun hh => hz (Or.inr ⟨x,hh,ha⟩)
  have hc := card_insert_of_notMem hn
  have hzu : z ∉ U := fun hh => hz (p.cov _ (mem_union_left _ hh))
  have hzw : z ∉ W := fun hh => hz (p.cov _ (mem_union_right _ hh))
  have hm : insert x S ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
    rcases hfree with hu|hw
    · refine ⟨insert z U,W,p.advance hx ha hz hu,?_,?_⟩
      · rw [insert_union]
        exact hseal.new_pending z
      · rw [card_insert_of_notMem hzu]
        omega
    · refine ⟨U,insert z W,(p.swap.advance hx ha hz hw).swap,?_,?_⟩
      · rw [union_insert]
        exact hseal.new_pending z
      · rw [card_insert_of_notMem hzw]
        omega
  have hh := hmax _ hm
  omega

lemma Plot.seal (h : Plot G D A B) (hg : G.Connected) (he : Sealed G D (A ∪ B))
    (e : ℕ) (hsize : D.card + e ≤ A.card + B.card) :
    Fintype.card V + e ≤ Wall183Leaves.L G + Wall183Leaves.b G := by
  obtain ⟨t⟩ := hg.nonempty
  exact h.pay hg ⟨t,fun w hw u hu ha => (he w hw u hu ha).elim⟩ e hsize

lemma universal (hg : G.Connected) [Nontrivial V] :
    Fintype.card V + 1 ≤ Wall183Leaves.L G + Wall183Leaves.b G := by
  obtain ⟨u⟩ := hg.nonempty
  obtain ⟨v,ha⟩ := hg.preconnected.exists_adj_of_nontrivial u
  have p : Plot G {u} {u} {v} := by
    refine ⟨single_linked _ _,?_,?_,?_,?_⟩
    · intro a ha b hb hne
      exact (hne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
    · intro a ha b hb hne
      exact (hne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
    · exact disjoint_singleton.mpr ha.ne
    · intro a h
      rcases mem_union.mp h with hu|hv
      · exact Or.inl hu
      · rw [mem_singleton.mp hv]
        exact Or.inr ⟨u,mem_singleton_self _,ha.symm⟩
  refine p.pay hg ⟨v,?_⟩ 1 (by simp)
  intro z hz w hw had
  rcases mem_union.mp hw with hu|hv
  · exact (hz (Or.inr ⟨w,hu,had⟩)).elim
  · exact mem_singleton.mp hv

lemma Plot.cash (p : Plot G D A B) (hg : G.Connected)
    (hcard : D.card + 3 = A.card + B.card) (hsmall : (A \ D).card ≤ 1)
    (hstuck : ∀ z, ¬ Covers G D z → (∃ x ∈ A ∪ B, G.Adj z x) → ∃ a ∈ A, G.Adj z a) :
    Fintype.card V + 2 ≤ Wall183Leaves.L G + Wall183Leaves.b G := by
  let J := D ∪ A
  have hJ : D ⊆ J := subset_union_left
  have hconn : (G.induce (J : Set V)).Connected := by
    apply linked p.conn hJ
    intro u hu
    rcases mem_union.mp hu with hd|ha
    · exact Or.inl hd
    · exact p.cov _ (mem_union_left _ ha)
  have p' : Plot G J A B :=
    ⟨hconn,p.ai,p.bi,p.dis,fun u hu => (p.cov u hu).mono hJ⟩
  refine p'.seal hg ?_ 2 ?_
  · intro z hz u hu ha
    obtain ⟨a,ha',he⟩ := hstuck z (fun h => hz (h.mono hJ)) ⟨u,hu,ha⟩
    exact hz (Or.inr ⟨a,mem_union_right _ ha',he⟩)
  · have hsl : J ⊆ D ∪ (A \ D) := by
      intro v hv
      by_cases h : v ∈ D
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_union.mp hv).resolve_left h,h⟩)
    have := (card_le_card hsl).trans (card_union_le _ _)
    omega

lemma Plot.three (p : Plot G D A B) (hg : G.Connected) (hsub : D ⊆ A ∪ B)
    (hcard : D.card + 3 = A.card + B.card) :
    Fintype.card V + 2 ≤ Wall183Leaves.L G + Wall183Leaves.b G := by
  classical
  let F := (univ : Finset V).powerset.filter fun S =>
    ∃ A B : Finset V, Plot G S A B ∧ S ⊆ A ∪ B ∧ S.card + 3 = A.card + B.card
  have hD : D ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),A,B,p,hsub,hcard⟩
  obtain ⟨S,hS,hmax⟩ := F.exists_max_image Finset.card ⟨D,hD⟩
  obtain ⟨U,W,q,hs,hc⟩ := (mem_filter.mp hS).2
  have stuck : ∀ (M N : Finset V), Plot G S M N → S ⊆ M ∪ N → S.card + 3 = M.card + N.card →
      ∀ z, ¬ Covers G S z → (∃ x ∈ M ∪ N, G.Adj z x) → ∃ a ∈ M, G.Adj z a := by
    intro M N h hh hs' z hz he
    obtain ⟨x,hx,ha⟩ := he
    by_contra! hn
    have hxo : x ∉ S := fun h => hz (Or.inr ⟨x,h,ha⟩)
    have hzo : z ∉ M := fun hm => hz (h.cov _ (mem_union_left _ hm))
    have hi := card_insert_of_notMem hxo
    have hnew : insert x S ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
        insert z M,N,h.advance (h.cov _ hx) ha hz hn,?_,?_⟩
      · rw [insert_union]
        exact (insert_subset hx hh).trans (subset_insert _ _)
      · rw [card_insert_of_notMem hzo]
        omega
    have := hmax _ hnew
    omega
  by_cases hu : (U \ S).card ≤ 1
  · exact q.cash hg hc hu (stuck U W q hs hc)
  have hsum := card_sdiff_add_card_eq_card hs
  have hdiv : (U ∪ W) \ S = (U \ S) ∪ (W \ S) := by ext; simp; tauto
  have hdis : Disjoint (U \ S) (W \ S) := q.dis.mono sdiff_subset sdiff_subset
  rw [hdiv,card_union_of_disjoint hdis,card_union_of_disjoint q.dis] at hsum
  have hs' : S ⊆ W ∪ U := by rw [union_comm]; exact hs
  have hc' : S.card + 3 = W.card + U.card := by omega
  exact q.swap.cash hg hc' (by omega) (stuck W U q.swap hs' hc')

def Tight (G : SimpleGraph V) : Prop :=
  Fintype.card V + 2 > Wall183Leaves.L G + Wall183Leaves.b G

lemma no_claw (hg : G.Connected) (ht : Tight G) {r a b c : V}
    (ha : G.Adj r a) (hb : G.Adj r b) (hc : G.Adj r c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (nab : ¬ G.Adj a b) (nac : ¬ G.Adj a c) (nbc : ¬ G.Adj b c) : False := by
  have p : Plot G {r} {r} {a,b,c} := by
    refine ⟨single_linked _ _,?_,?_,?_,?_⟩
    · intro u hu v hv hne
      exact (hne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)).elim
    · intro u hu v hv hne had
      have hu' : u = a ∨ u = b ∨ u = c := by simpa using hu
      have hv' : v = a ∨ v = b ∨ v = c := by simpa using hv
      rcases hu' with rfl|rfl|rfl <;> rcases hv' with rfl|rfl|rfl
      · exact hne rfl
      · exact nab had
      · exact nac had
      · exact nab had.symm
      · exact hne rfl
      · exact nbc had
      · exact nac had.symm
      · exact nbc had.symm
      · exact hne rfl
    · simp [ha.ne,hb.ne,hc.ne]
    · intro u hu
      rcases mem_union.mp hu with h|h
      · exact Or.inl h
      · refine Or.inr ⟨r,mem_singleton_self _,?_⟩
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl|rfl
        · exact ha.symm
        · exact hb.symm
        · exact hc.symm
  apply not_le_of_gt ht
  refine p.three hg subset_union_left ?_
  rw [card_insert_of_notMem (show a ∉ ({b,c} : Finset V) by simp [hab,hac]),card_pair hbc,
    card_singleton]

end Wall183

namespace Wall183
open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V} {a b z : V} {n i j : ℕ} {f : ℕ → V}

structure Trace (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) : Prop where
  inj : ∀ {i j}, i < n → j < n → f i = f j → i = j
  edge : ∀ {i j}, i < n → j < n → (G.Adj (f i) (f j) ↔ i+1=j ∨ j+1=i)

lemma trace_walk (hg : G.Connected) (p : G.Walk a b) (hp : p.length = G.dist a b) :
    Trace G (p.length + 1) p.getVert := by
  have level (i : ℕ) (hi : i < p.length + 1) : G.dist a (p.getVert i) = i := by
    have l := dist_le (p.take i)
    have r := dist_le (p.drop i)
    rw [Walk.take_length,inf_eq_left.mpr (by omega)] at l
    rw [Walk.drop_length] at r
    have h := hg.dist_triangle (u := a) (v := p.getVert i) (w := b)
    omega
  constructor
  · intro i j hi hj he
    exact (level i hi).symm.trans ((congrArg (fun x => G.dist a x) he).trans (level j hj))
  · intro i j hi hj
    constructor
    · intro ha
      have h := hg.dist_triangle (u := a) (v := p.getVert i) (w := p.getVert j)
      have h' := hg.dist_triangle (u := a) (v := p.getVert j) (w := p.getVert i)
      rw [level i hi,level j hj,dist_eq_one_iff_adj.mpr ha] at h
      rw [level i hi,level j hj,dist_eq_one_iff_adj.mpr ha.symm] at h'
      have hne : i ≠ j := fun he => ha.ne (congrArg _ he)
      omega
    · rintro (rfl|rfl)
      · exact p.adj_getVert_succ (by omega)
      · exact (p.adj_getVert_succ (by omega)).symm

lemma Trace.reverse (p : Trace G n f) : Trace G n (fun i => f (n-1-i)) := by
  constructor
  · intro i j hi hj he
    have := p.inj (i := n-1-i) (j := n-1-j) (by omega) (by omega) he
    omega
  · intro i j hi hj
    rw [p.edge (i := n-1-i) (j := n-1-j) (by omega) (by omega)]
    omega

def append (f : ℕ → V) (n : ℕ) (z : V) (i : ℕ) := if i < n then f i else z

lemma Trace.longer (p : Trace G n f) (ho : ∀ i < n, f i ≠ z)
    (ha : ∀ i < n, G.Adj z (f i) ↔ i+1=n) : Trace G (n+1) (append f n z) := by
  constructor
  · intro i j hi hj he
    unfold append at he
    split_ifs at he with h k
    · exact p.inj h k he
    · exact (ho i h he).elim
    · exact (ho j (by omega) he.symm).elim
    · omega
  · intro i j hi hj
    unfold append
    split_ifs with h k
    · exact p.edge h k
    · rw [adj_comm,ha i h]
      omega
    · rw [ha j (by omega)]
      omega
    · constructor
      · intro hzz
        exact (G.loopless.irrefl z hzz).elim
      · intro hh
        omega

structure Wheel (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) : Prop where
  size : 5 ≤ n
  inj : ∀ {i j}, i < n → j < n → f i = f j → i = j
  edge : ∀ {i j}, i < n → j < n →
    (G.Adj (f i) (f j) ↔ i+1=j ∨ j+1=i ∨ (i=0 ∧ j+1=n) ∨ (j=0 ∧ i+1=n))

lemma Trace.close (p : Trace G n f) (h : 4 ≤ n) (ho : ∀ i < n, f i ≠ z)
    (ha : ∀ i < n, G.Adj z (f i) ↔ i=0 ∨ i+1=n) : Wheel G (n+1) (append f n z) := by
  refine ⟨by omega,?_,?_⟩
  · intro i j hi hj he
    unfold append at he
    split_ifs at he with h k
    · exact p.inj h k he
    · exact (ho i h he).elim
    · exact (ho j (by omega) he.symm).elim
    · omega
  · intro i j hi hj
    unfold append
    split_ifs with h k
    · rw [p.edge h k]
      omega
    · rw [adj_comm,ha i h]
      omega
    · rw [ha j (by omega)]
      omega
    · constructor
      · intro hzz
        exact (G.loopless.irrefl z hzz).elim
      · intro hh
        omega

lemma Wheel.trace (c : Wheel G n f) : Trace G (n-1) f := by
  refine ⟨fun h k => c.inj (by omega) (by omega),?_⟩
  intro i j hi hj
  rw [c.edge (i := i) (j := j) (by omega) (by omega)]
  omega

def idx (n r i : ℕ) := if i+r < n then i+r else i+r-n
def roll (f : ℕ → V) (n r i : ℕ) := f (idx n r i)

lemma idx_lt {r : ℕ} (hr : r < n) (hi : i < n) : idx n r i < n := by
  unfold idx
  split <;> omega

lemma Wheel.roll (c : Wheel G n f) {r : ℕ} (hr : r < n) :
    Wheel G n (Wall183.roll f n r) := by
  refine ⟨c.size,?_,?_⟩
  · intro i j hi hj he
    have h := c.inj (idx_lt hr hi) (idx_lt hr hj) he
    unfold idx at h
    split_ifs at h <;> omega
  · intro i j hi hj
    unfold Wall183.roll
    rw [c.edge (idx_lt hr hi) (idx_lt hr hj)]
    unfold idx
    split_ifs <;> omega

lemma segdist (hg : G.Connected) (hs : ∀ k, k+1<n → G.Adj (f k) (f (k+1)))
    {i j : ℕ} (h : i ≤ j) (hj : j < n) : G.dist (f i) (f j) ≤ j-i := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    rw [hi,dist_self]
  | succ j ih =>
    by_cases he : i=j+1
    · rw [he,dist_self]
      exact Nat.zero_le _
    have h' := ih (by omega) (by omega)
    have htri := hg.dist_triangle (u := f i) (v := f j) (w := f (j+1))
    rw [dist_eq_one_iff_adj.mpr (hs j hj)] at htri
    omega

variable [DecidableEq V]

def seg (f : ℕ → V) (l r : ℕ) := (Ico l r).image f

lemma mem_seg {l r : ℕ} : z ∈ seg f l r ↔ ∃ i, l ≤ i ∧ i < r ∧ f i = z := by
  simp [seg,and_assoc]

lemma seg_card {l r : ℕ} : (seg f l r).card ≤ r-l := by
  unfold seg
  exact card_image_le.trans (Nat.card_Ico ..).le

lemma seg_exact (hinj : ∀ {i j}, i < n → j < n → f i = f j → i = j) :
    (seg f 0 n).card = n := by
  unfold seg
  rw [card_image_of_injOn]
  · simp
  · intro i hi j hj he
    exact hinj (mem_Ico.mp hi).2 (mem_Ico.mp hj).2 he

lemma seg_conn {l r : ℕ} (hl : l < r)
    (hs : ∀ k, l ≤ k → k+1<r → G.Adj (f k) (f (k+1))) :
    (G.induce (↑(seg f l r) : Set V)).Connected := by
  let T := (↑(seg f l r) : Set V)
  have hmem (k : ℕ) (hk : l ≤ k) (hr : k < r) : f k ∈ T :=
    mem_seg.mpr ⟨k,hk,hr,rfl⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨f l,hmem l le_rfl hl⟩,?_⟩
  rintro ⟨v,hv⟩
  obtain ⟨i,hi,hj,rfl⟩ := mem_seg.mp hv
  change (G.induce T).Reachable ⟨f l,hmem l le_rfl hl⟩ ⟨f i,hmem i hi hj⟩
  clear hv
  induction i,hi using Nat.le_induction with
  | base => exact Reachable.rfl
  | succ i hi ih =>
    have ha : (G.induce T).Adj ⟨f i,hmem i hi (by omega)⟩
        ⟨f (i+1),hmem _ (by omega) hj⟩ := hs i hi hj
    exact (ih (by omega)).trans ha.reachable

lemma rev_mem (hz : z ∈ seg f 0 n) : z ∈ seg (fun i => f (n-1-i)) 0 n := by
  obtain ⟨i,_,hi,rfl⟩ := mem_seg.mp hz
  exact mem_seg.mpr ⟨n-1-i,by omega,by omega,congrArg f (by omega)⟩

lemma append_mem (hz : a ∈ seg f 0 n) : a ∈ seg (append f n z) 0 (n+1) := by
  obtain ⟨i,_,hi,rfl⟩ := mem_seg.mp hz
  exact mem_seg.mpr ⟨i,by omega,by omega,by simp [append,hi]⟩

lemma seg_roll {r : ℕ} (hr : r < n) : seg (roll f n r) 0 n = seg f 0 n := by
  ext x
  constructor
  · intro h
    obtain ⟨i,_,hi,rfl⟩ := mem_seg.mp h
    exact mem_seg.mpr ⟨idx n r i,by omega,idx_lt hr hi,rfl⟩
  · intro h
    obtain ⟨i,_,hi,rfl⟩ := mem_seg.mp h
    refine mem_seg.mpr ⟨if r ≤ i then i-r else i+n-r,by omega,?_,?_⟩
    · split <;> omega
    · apply congrArg f
      unfold idx
      split_ifs <;> omega

lemma color_segments (he : ∀ i < n, ∀ j < n, G.Adj (f i) (f j) → i % 2 ≠ j % 2) :
    ∃ A B : Finset V, A ∪ B = seg f 0 n ∧ Disjoint A B ∧
      G.IsIndepSet (A : Set V) ∧ G.IsIndepSet (B : Set V) := by
  classical
  let U := seg f 0 n
  let A := U.filter fun v => ∃ i < n, f i = v ∧ i % 2=0
  refine ⟨A,U \ A,union_sdiff_of_subset (filter_subset _ _),disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp hb).2 ha),?_,?_⟩
  · intro x hx y hy _ ha
    obtain ⟨i,hi,rfl,hei⟩ := (mem_filter.mp hx).2
    obtain ⟨j,hj,rfl,hej⟩ := (mem_filter.mp hy).2
    exact he i hi j hj ha (hei.trans hej.symm)
  · intro x hx y hy _ ha
    obtain ⟨hxu,hxo⟩ := mem_sdiff.mp hx
    obtain ⟨hyu,hyo⟩ := mem_sdiff.mp hy
    obtain ⟨i,_,hi,rfl⟩ := mem_seg.mp hxu
    obtain ⟨j,_,hj,rfl⟩ := mem_seg.mp hyu
    have hn : i % 2 ≠ 0 := fun h => hxo (mem_filter.mpr ⟨hxu,i,hi,rfl,h⟩)
    have hm : j % 2 ≠ 0 := fun h => hyo (mem_filter.mpr ⟨hyu,j,hj,rfl,h⟩)
    exact he i hi j hj ha (by omega)

variable [Fintype V]

lemma bip_segments (hinj : ∀ {i j}, i < n → j < n → f i = f j → i = j)
    (he : ∀ i < n, ∀ j < n, G.Adj (f i) (f j) → i % 2 ≠ j % 2) : n ≤ Wall183Leaves.b G := by
  obtain ⟨A,B,h,hd,ha,hb⟩ := color_segments he
  have hcard := seg_exact hinj
  rw [← h,card_union_of_disjoint hd] at hcard
  exact hcard ▸ Wall183Leaves.bip G A B ha hb hd

lemma Trace.bip (p : Trace G n f) : n ≤ Wall183Leaves.b G := by
  apply bip_segments p.inj
  intro i hi j hj ha
  have := (p.edge hi hj).mp ha
  omega

lemma Wheel.bip (c : Wheel G n f) (heven : n % 2=0) : n ≤ Wall183Leaves.b G := by
  apply bip_segments c.inj
  intro i hi j hj ha
  have := (c.edge hi hj).mp ha
  omega

lemma maxpath (hg : G.Connected) (a b : V) :
    ∃ n f, Trace G n f ∧ a ∈ seg f 0 n ∧ b ∈ seg f 0 n ∧
      G.dist a b + 1 ≤ n ∧
      ∀ m g, Trace G m g → a ∈ seg g 0 m → b ∈ seg g 0 m → m ≤ n := by
  classical
  let F := (range (Fintype.card V + 1)).filter fun m =>
    ∃ g, Trace G m g ∧ a ∈ seg g 0 m ∧ b ∈ seg g 0 m
  have hmem (m : ℕ) (g : ℕ → V) (p : Trace G m g) (ha : a ∈ seg g 0 m) (hb : b ∈ seg g 0 m) :
      m ∈ F := by
    have hc := (seg_exact p.inj).symm.le.trans (card_le_univ _)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),g,p,ha,hb⟩
  obtain ⟨w,hw⟩ := hg.exists_walk_length_eq_dist a b
  have hwf := hmem _ _ (trace_walk hg w hw)
    (mem_seg.mpr ⟨0,le_rfl,by omega,w.getVert_zero⟩)
    (mem_seg.mpr ⟨w.length,by omega,by omega,w.getVert_length⟩)
  obtain ⟨n,hn,hm⟩ := F.exists_max_image id ⟨_,hwf⟩
  obtain ⟨f,p,ha,hb⟩ := (mem_filter.mp hn).2
  refine ⟨n,f,p,ha,hb,?_,fun m g h h₁ h₂ => hm _ (hmem m g h h₁ h₂)⟩
  rw [← hw]
  exact hm _ hwf

lemma Trace.find_contact (p : Trace G n f) (hg : G.Connected) (ht : Tight G) (hn : 4 ≤ n) :
    ∃ z, z ∉ seg f 0 n ∧ (∃ i < n, G.Adj z (f i)) ∧
      ∀ i < n, G.Adj z (f i) → i=0 ∨ i+1=n := by
  let D := seg f 1 (n-1)
  have hc : (G.induce (D : Set V)).Connected := by
    apply seg_conn (by omega)
    intro k _ hk
    exact (p.edge (by omega) (by omega)).mpr (Or.inl rfl)
  have hall : ∀ t ∈ seg f 0 n, Covers G D t := by
    intro t h
    obtain ⟨i,_,hi,rfl⟩ := mem_seg.mp h
    by_cases h0 : i=0
    · subst i
      exact Or.inr ⟨f 1,mem_seg.mpr ⟨1,by omega,by omega,rfl⟩,
        (p.edge (by omega) (by omega)).mpr (Or.inl rfl)⟩
    by_cases he : i+1=n
    · exact Or.inr ⟨f (i-1),mem_seg.mpr ⟨i-1,by omega,by omega,rfl⟩,
        (p.edge hi (by omega)).mpr (Or.inr (by omega))⟩
    exact Or.inl (mem_seg.mpr ⟨i,by omega,by omega,rfl⟩)
  obtain ⟨A,B,hh,hd,ha,hb⟩ := color_segments (n := n) (G := G) (f := f) (by
    intro i hi j hj had
    have := (p.edge hi hj).mp had
    omega)
  have plot : Plot G D A B := ⟨hc,ha,hb,hd,by rw [hh]; exact hall⟩
  by_contra he
  apply not_le_of_gt ht
  refine plot.seal hg ?_ 2 ?_
  · rw [hh]
    intro z hz u hu had
    obtain ⟨i,_,hi,rfl⟩ := mem_seg.mp hu
    refine he ⟨z,fun h => hz (hall z h),⟨i,hi,had⟩,?_⟩
    intro j hj hjz
    by_contra hf
    exact hz (Or.inr ⟨f j,mem_seg.mpr ⟨j,by omega,by omega,rfl⟩,hjz⟩)
  · have hcard := seg_exact p.inj
    rw [← hh,card_union_of_disjoint hd] at hcard
    have hs : D.card ≤ n-1-1 := seg_card
    omega

structure Frame (G : SimpleGraph V) (a b : V) (n : ℕ) (f : ℕ → V) : Prop extends Wheel G n f where
  hg : G.Connected
  ht : Tight G
  far : 3 ≤ G.dist a b
  radius : ∀ v, ∃ w, 2 < G.dist v w
  ha : a ∈ seg f 0 n
  hb : b ∈ seg f 0 n
  best : ∀ m g, Trace G m g → a ∈ seg g 0 m → b ∈ seg g 0 m → m < n

lemma get_frame (hg : G.Connected) (ht : Tight G) (hfar : 3 ≤ G.dist a b)
    (hr : ∀ v, ∃ w, 2 < G.dist v w) :
    ∃ n f, Frame G a b n f := by
  obtain ⟨n,f,p,ha,hb,hl,hm⟩ := maxpath hg a b
  have hn : 4 ≤ n := by omega
  obtain ⟨z,hz,⟨i,hi,hzi⟩,htouch⟩ := p.find_contact hg ht hn
  have ho : ∀ i < n, f i ≠ z := fun j hj he => hz (mem_seg.mpr ⟨j,by omega,hj,he⟩)
  have h0 : G.Adj z (f 0) := by
    by_contra h
    have hlast : i+1=n := (htouch i hi hzi).resolve_left (fun e => h (e ▸ hzi))
    have pp := p.longer ho (by
      intro j hj
      refine ⟨fun h' => (htouch j hj h').resolve_left (fun e => h (e ▸ h')),?_⟩
      intro hj'
      rwa [show j=i by omega])
    have := hm _ _ pp (append_mem ha) (append_mem hb)
    omega
  have hlast : G.Adj z (f (n-1)) := by
    by_contra h
    have pp := p.reverse.longer (z := z) (fun j hj => ho _ (by omega)) (by
      intro j hj
      constructor
      · intro h'
        have hzero := (htouch (n-1-j) (by omega) h').resolve_right (fun e =>
          h ((show n-1-j=n-1 by omega) ▸ h'))
        omega
      · intro he
        rw [show n-1-j=0 by omega]
        exact h0)
    have := hm _ _ pp (append_mem (rev_mem ha)) (append_mem (rev_mem hb))
    omega
  have c := p.close hn ho (by
    intro j hj
    refine ⟨htouch j hj,?_⟩
    rintro (rfl|he)
    · exact h0
    · rwa [show j=n-1 by omega])
  exact ⟨n+1,_,c,hg,ht,hfar,hr,append_mem ha,append_mem hb,
    fun m g h h₁ h₂ => Nat.lt_succ_of_le (hm m g h h₁ h₂)⟩

namespace Frame

variable (c : Frame G a b n f)

include c

lemma shift {r : ℕ} (hr : r < n) : Frame G a b n (roll f n r) := by
  refine ⟨c.toWheel.roll hr,c.hg,c.ht,c.far,c.radius,?_,?_,c.best⟩
  · rw [seg_roll hr]; exact c.ha
  · rw [seg_roll hr]; exact c.hb

omit [Fintype V] c in
lemma mem (hi : i < n) : f i ∈ seg f 0 n := mem_seg.mpr ⟨i,by omega,hi,rfl⟩

lemma distinct (hi : i < n) (hj : j < n) (hne : i ≠ j) : f i ≠ f j :=
  fun he => hne (c.inj hi hj he)

lemma step (hi : i+1 < n) : G.Adj (f i) (f (i+1)) :=
  (c.edge (by omega) hi).mpr (Or.inl rfl)

lemma absent (hi : i < n) (hj : j < n) (h : i+1<j) (h' : j+1<n ∨ 0 < i) :
    ¬ G.Adj (f i) (f j) := by
  rw [c.edge hi hj]
  omega

lemma arc (hi : i < n) (hj : j < n) : 2 * G.dist (f i) (f j) ≤ n := by
  wlog h : i ≤ j generalizing i j
  · rw [dist_comm]
    exact this hj hi (by omega)
  have hd := segdist c.hg (fun _ => c.step) h hj
  have hleft := segdist c.hg (fun _ => c.step) (Nat.zero_le i) hi
  have hright := segdist c.hg (fun _ => c.step) (show j ≤ n-1 by omega) (by omega)
  have hwrap : G.Adj (f 0) (f (n-1)) := (c.edge (by omega) (by omega)).mpr (by omega)
  have h1 := c.hg.dist_triangle (u := f j) (v := f (n-1)) (w := f 0)
  have h2 := c.hg.dist_triangle (u := f j) (v := f 0) (w := f i)
  rw [dist_eq_one_iff_adj.mpr hwrap.symm] at h1
  rw [dist_comm (u := f j) (v := f i)] at h2
  omega

lemma large : 2 * G.dist a b ≤ n := by
  obtain ⟨i,_,hi,hei⟩ := mem_seg.mp c.ha
  obtain ⟨j,_,hj,hej⟩ := mem_seg.mp c.hb
  rw [← hei,← hej]
  exact c.arc hi hj

lemma len : 6 ≤ n := (Nat.mul_le_mul_left 2 c.far).trans c.large

lemma no_pair (hz : z ∉ seg f 0 n)
    (h0 : G.Adj z (f 0)) (hl : G.Adj z (f (n-1)))
    (hlim : ∀ v ∈ seg f 0 n, G.Adj z v → v = f 0 ∨ v = f (n-1)) : False := by
  have hn := c.len
  have hnotlast : a = f (n-1) ∨ b = f (n-1) := by
    by_contra! h
    have hmem (t : V) (ht : t ∈ seg f 0 n) (hne : t ≠ f (n-1)) : t ∈ seg f 0 (n-1) := by
      obtain ⟨i,_,hi,rfl⟩ := mem_seg.mp ht
      have he : i ≠ n-1 := fun he => hne (congrArg _ he)
      exact mem_seg.mpr ⟨i,by omega,by omega,rfl⟩
    have pt := c.trace.reverse.longer (z := z) (by
      intro i hi he
      exact hz (mem_seg.mpr ⟨n-1-1-i,by omega,by omega,he⟩)) (by
      intro i hi
      constructor
      · intro ha
        have h' : n-1-1-i < n := by omega
        rcases hlim _ (mem h') ha with he|he
        · have := c.inj h' (by omega) he
          omega
        · have := c.inj h' (by omega) he
          omega
      · intro he
        rw [show n-1-1-i=0 by omega]
        exact h0)
    have := c.best _ _ pt (append_mem (rev_mem (hmem a c.ha h.1)))
      (append_mem (rev_mem (hmem b c.hb h.2)))
    omega
  have hnotfirst : a ≠ f 0 ∧ b ≠ f 0 := by
    have hfar := c.far
    have hw : G.Adj (f 0) (f (n-1)) := (c.edge (by omega) (by omega)).mpr (by omega)
    constructor
    · intro he
      rcases hnotlast with h|h
      · exact c.distinct (by omega) (by omega) (show 0 ≠ n-1 by omega) (he.symm.trans h)
      · rw [he,h,dist_eq_one_iff_adj.mpr hw] at hfar
        omega
    · intro he
      rcases hnotlast with h|h
      · rw [h,he,dist_eq_one_iff_adj.mpr hw.symm] at hfar
        omega
      · exact c.distinct (by omega) (by omega) (show 0 ≠ n-1 by omega) (he.symm.trans h)
  let g := fun i => f (i+1)
  have p : Trace G (n-1) g := by
    refine ⟨?_,?_⟩
    · intro i j hi hj he
      exact Nat.succ.inj (c.inj (i := i+1) (j := j+1) (by omega) (by omega) he)
    · intro i j hi hj
      unfold g
      rw [c.edge (by omega) (by omega)]
      omega
  have hmem (t : V) (ht : t ∈ seg f 0 n) (hne : t ≠ f 0) : t ∈ seg g 0 (n-1) := by
    obtain ⟨i,_,hi,rfl⟩ := mem_seg.mp ht
    have he : i ≠ 0 := fun he => hne (congrArg _ he)
    exact mem_seg.mpr ⟨i-1,by omega,by omega,congrArg f (by omega)⟩
  have pt := p.longer (z := z) (by
    intro i hi he
    exact hz (mem_seg.mpr ⟨i+1,by omega,by omega,he⟩)) (by
    intro i hi
    unfold g
    constructor
    · intro ha
      have h' : i+1 < n := by omega
      rcases hlim _ (mem h') ha with he|he
      · have := c.inj h' (by omega) he
        omega
      · exact c.inj h' (by omega) he
    · intro he
      rw [he]
      exact hl)
  have := c.best _ _ pt (append_mem (hmem a c.ha hnotfirst.1))
    (append_mem (hmem b c.hb hnotfirst.2))
  omega

lemma near_cycle (hz : z ∉ seg f 0 n) (h0 : G.Adj z (f 0)) :
    G.Adj z (f 1) ∨ G.Adj z (f (n-1)) := by
  have hn := c.len
  by_contra! h
  have hw : G.Adj (f 0) (f (n-1)) := (c.edge (by omega) (by omega)).mpr (by omega)
  exact no_claw c.hg c.ht h0.symm (c.step (i := 0) (by omega)) hw
    (fun e => hz (e.symm ▸ mem (by omega))) (fun e => hz (e.symm ▸ mem (by omega)))
    (c.distinct (by omega) (by omega) (by omega)) h.1 h.2
    (c.absent (by omega) (by omega) (by omega) (by omega))

lemma at_least_three_zero (hz : z ∉ seg f 0 n) (h0 : G.Adj z (f 0)) (u v : V)
    (hlim : ∀ s ∈ seg f 0 n, G.Adj z s → s = u ∨ s = v) : False := by
  have hn := c.len
  have shrink (s : V) (hs : s ∈ seg f 0 n) (hsa : G.Adj z s) (hne : f 0 ≠ s) :
      ∀ t ∈ seg f 0 n, G.Adj z t → t=f 0 ∨ t=s := by
    intro t ht ha
    have h := hlim _ (mem (by omega)) h0
    have h' := hlim s hs hsa
    have h'' := hlim t ht ha
    rcases h with h|h <;> rcases h' with h'|h' <;> rcases h'' with h''|h'' <;>
      first | exact Or.inl (h''.trans h.symm) | exact Or.inr (h''.trans h'.symm) |
        exact (hne (h.trans h'.symm)).elim
  rcases c.near_cycle hz h0 with h1|hl
  · have h1n : 1 < n := by omega
    have c' := c.shift h1n
    have he0 : roll f n 1 0 = f 1 := by
      apply congrArg f
      unfold idx
      split <;> omega
    have hel : roll f n 1 (n-1) = f 0 := by
      apply congrArg f
      unfold idx
      split <;> omega
    apply c'.no_pair (z := z)
    · rw [seg_roll h1n]; exact hz
    · rw [he0]; exact h1
    · rw [hel]; exact h0
    · rw [seg_roll h1n,he0,hel]
      intro t ht ha
      exact (shrink _ (mem h1n) h1 (c.distinct (by omega) h1n (by omega)) t ht ha).symm
  · exact c.no_pair hz h0 hl
      (shrink _ (mem (by omega)) hl (c.distinct (by omega) (by omega) (by omega)))

lemma at_least_three (hz : z ∉ seg f 0 n) (hex : ∃ t ∈ seg f 0 n, G.Adj z t) (u v : V)
    (hlim : ∀ s ∈ seg f 0 n, G.Adj z s → s = u ∨ s = v) : False := by
  obtain ⟨t,ht,ha⟩ := hex
  obtain ⟨i,_,hi,rfl⟩ := mem_seg.mp ht
  have h0 : roll f n i 0 = f i := by
    apply congrArg f
    unfold idx
    split <;> omega
  apply (c.shift hi).at_least_three_zero (z := z) _ _ u v
  · rw [seg_roll hi]; exact hlim
  · rw [seg_roll hi]; exact hz
  · rw [h0]; exact ha

lemma two_apart_zero (hz : z ∉ seg f 0 n) (h0 : G.Adj z (f 0)) :
    ∃ u ∈ seg f 0 n, ∃ v ∈ seg f 0 n,
      G.Adj z u ∧ G.Adj z v ∧ u ≠ v ∧ ¬ G.Adj u v := by
  have hn := c.len
  by_contra he
  have outer (j : ℕ) (hj : j < n) (ha : G.Adj z (f j)) :
      j=0 ∨ j=1 ∨ j=n-1 := by
    by_contra h
    exact he ⟨f 0,mem (by omega),f j,mem hj,h0,ha,
      c.distinct (by omega) hj (by omega),c.absent (by omega) hj (by omega) (by omega)⟩
  by_cases ha : G.Adj z (f 1)
  · have hl : ¬ G.Adj z (f (n-1)) := fun h => he
      ⟨f 1,mem (by omega),f (n-1),mem (by omega),ha,h,
      c.distinct (by omega) (by omega) (by omega),
      c.absent (by omega) (by omega) (by omega) (by omega)⟩
    refine c.at_least_three_zero hz h0 (f 0) (f 1) ?_
    intro s hs had
    obtain ⟨j,_,hj,rfl⟩ := mem_seg.mp hs
    rcases outer j hj had with h|h|h
    · exact Or.inl (congrArg _ h)
    · exact Or.inr (congrArg _ h)
    · exact (hl (h ▸ had)).elim
  refine c.at_least_three_zero hz h0 (f 0) (f (n-1)) ?_
  intro s hs had
  obtain ⟨j,_,hj,rfl⟩ := mem_seg.mp hs
  rcases outer j hj had with h|h|h
  · exact Or.inl (congrArg _ h)
  · exact (ha (h ▸ had)).elim
  · exact Or.inr (congrArg _ h)

lemma two_apart (hz : z ∉ seg f 0 n) (hh : ∃ t ∈ seg f 0 n, G.Adj z t) :
    ∃ u ∈ seg f 0 n, ∃ v ∈ seg f 0 n,
      G.Adj z u ∧ G.Adj z v ∧ u ≠ v ∧ ¬ G.Adj u v := by
  obtain ⟨t,ht,ha⟩ := hh
  obtain ⟨i,_,hi,rfl⟩ := mem_seg.mp ht
  have h0 : roll f n i 0 = f i := by
    apply congrArg f
    unfold idx
    split <;> omega
  have he := (c.shift hi).two_apart_zero (z := z) (by rw [seg_roll hi]; exact hz)
    (by rw [h0]; exact ha)
  rwa [seg_roll hi] at he

lemma hit (hz : z ∉ seg f 0 n) : ∃ t ∈ seg f 0 n, G.Adj z t := by
  have hn := c.len
  have hc : (G.induce (↑(seg f 0 n) : Set V)).Connected :=
    seg_conn (by omega) (fun _ _ hi => c.step hi)
  have hall : ∀ t, Covers G (seg f 0 n) t := by
    by_contra h
    obtain ⟨w,x,hw,hx,ha⟩ := boundary c.hg hc h
    have hxo : x ∉ seg f 0 n := fun h' => hw (Or.inr ⟨x,h',ha⟩)
    obtain ⟨u,hu,v,hv,hxu,hxv,hne,hno⟩ := c.two_apart hxo (hx.resolve_left hxo)
    exact no_claw c.hg c.ht ha.symm hxu hxv
      (fun e => hw (Or.inl (e.symm ▸ hu))) (fun e => hw (Or.inl (e.symm ▸ hv))) hne
      (fun e => hw (Or.inr ⟨u,hu,e⟩)) (fun e => hw (Or.inr ⟨v,hv,e⟩)) hno
  exact (hall z).resolve_left hz

lemma odd : n % 2 ≠ 0 := by
  intro he
  have hn := c.len
  let D := seg f 2 n
  have hc : (G.induce (D : Set V)).Connected :=
    seg_conn (by omega) (fun _ _ hi => c.step hi)
  have hd : ∀ v, v ∉ D → ∃ w ∈ D, G.Adj v w := by
    intro v hv
    by_cases h : v ∈ seg f 0 n
    · obtain ⟨i,_,hi,rfl⟩ := mem_seg.mp h
      have hlo : ¬ 2 ≤ i := fun hi' => hv (mem_seg.mpr ⟨i,hi',hi,rfl⟩)
      by_cases h0 : i=0
      · exact ⟨f (n-1),mem_seg.mpr ⟨n-1,by omega,by omega,rfl⟩,
          (c.edge hi (by omega)).mpr (by omega)⟩
      exact ⟨f 2,mem_seg.mpr ⟨2,by omega,by omega,rfl⟩,
        (c.edge hi (by omega)).mpr (by omega)⟩
    by_contra hh
    refine c.at_least_three h (c.hit h) (f 0) (f 1) ?_
    intro w hw ha
    obtain ⟨i,_,hi,rfl⟩ := mem_seg.mp hw
    have hlo : ¬ 2 ≤ i := fun hi' => hh ⟨f i,mem_seg.mpr ⟨i,hi',hi,rfl⟩,ha⟩
    rcases (show i=0 ∨ i=1 by omega) with e|e
    · exact Or.inl (congrArg _ e)
    · exact Or.inr (congrArg _ e)
  have hl := Wall183Leaves.bound D hc hd
  have hs : D.card ≤ n-2 := seg_card
  have hb := c.bip he
  have htt := c.ht
  unfold Tight at htt
  omega

lemma uncovered {D : Finset V} (hc : (G.induce (D : Set V)).Connected)
    (hs : D.card+3 ≤ n) : ∃ z, ¬ Covers G D z := by
  by_contra! h
  have hl := Wall183Leaves.bound D hc (fun v hv => (h v).resolve_left hv)
  have hb := c.trace.bip
  have htt := c.ht
  unfold Tight at htt
  omega

lemma force {u v r w : V} (hru : G.Adj r u) (hrv : G.Adj r v)
    (hne : u ≠ v) (hn : ¬ G.Adj u v) (hwr : G.Adj w r)
    (hwu : ¬ G.Adj w u) (h1 : w ≠ u) (h2 : w ≠ v) : G.Adj w v := by
  by_contra h
  exact no_claw c.hg c.ht hwr.symm hru hrv h1 h2
    hne hwu h hn

end Frame

omit [Fintype V] in
lemma connected_union {D H : Finset V} (hc : (G.induce (D : Set V)).Connected)
    (hh : (G.induce (H : Set V)).Connected) (ha : a ∈ D) (hb : b ∈ H) (he : G.Adj a b) :
    (G.induce (↑(D ∪ H) : Set V)).Connected := by
  let U := (↑(D ∪ H) : Set V)
  let f₁ := (G.induceHomOfLE (show (D : Set V) ⊆ U from subset_union_left)).toHom
  let f₂ := (G.induceHomOfLE (show (H : Set V) ⊆ U from subset_union_right)).toHom
  rw [connected_iff_exists_forall_reachable]
  refine ⟨f₁ ⟨a,ha⟩,?_⟩
  intro v
  rcases mem_union.mp v.property with h|h
  · exact (hc ⟨a,ha⟩ ⟨v.val,h⟩).map f₁
  · have had : (G.induce U).Adj (f₁ ⟨a,ha⟩) (f₂ ⟨b,hb⟩) := he
    exact had.reachable.trans ((hh ⟨b,hb⟩ ⟨v.val,h⟩).map f₂)

namespace Frame

variable (c : Frame G a b n f)

include c

lemma front (hz : z ∉ seg f 0 n) (hi : 0 < i) (hj : i+1 < n)
    (had : G.Adj z (f i)) (hn : ¬ G.Adj z (f (i-1))) : G.Adj z (f (i+1)) := by
  have hs := c.len
  have he : G.Adj (f i) (f (i-1)) := (c.edge (by omega) (by omega)).mpr (by omega)
  have hno : ¬ G.Adj (f (i-1)) (f (i+1)) := by
    rw [c.edge (by omega) hj]; omega
  exact c.force he (c.step hj) (c.distinct (by omega) hj (by omega)) hno had hn
    (fun e => hz (e.symm ▸ mem (by omega))) (fun e => hz (e.symm ▸ mem hj))

lemma back (hz : z ∉ seg f 0 n) (hi : i+1 < n) (had : G.Adj z (f (i+1)))
    (hn : ∀ j < n, j=i+2 ∨ (j=0 ∧ i+2=n) → ¬ G.Adj z (f j)) :
    G.Adj z (f i) := by
  have hs := c.len
  let j := if i+2=n then 0 else i+2
  have hj : j < n := by unfold j; split <;> omega
  have hj' : j=i+2 ∨ (j=0 ∧ i+2=n) := by unfold j; split <;> omega
  have he : G.Adj (f (i+1)) (f j) := (c.edge hi hj).mpr (by omega)
  have hno : ¬ G.Adj (f j) (f i) := by
    rw [c.edge hj (by omega)]; omega
  exact c.force he (c.step hi).symm (c.distinct hj (by omega) (by omega)) hno had (hn j hj hj')
    (fun e => hz (e.symm ▸ mem hj)) (fun e => hz (e.symm ▸ mem (by omega)))

lemma bridge {s : V} (hs0 : G.Adj s (f 0)) (hs1 : G.Adj s (f 1))
    (hs2 : G.Adj s (f 2)) (hs3 : G.Adj s (f 3)) (hi : 4 ≤ i) (hj : i+1<n) :
    ∃ t ∉ seg f 0 n, G.Adj t (f 1) ∧ G.Adj t (f 2) ∧ ¬ G.Adj t (f 0) ∧
      G.Adj t (f i) ∧ G.Adj t (f (i+1)) ∧
      ∀ j < n, G.Adj t (f j) → j=1 ∨ j=2 ∨ j=i ∨ j=i+1 := by
  have hn := c.len
  let P := insert (f 0) (insert s (seg f 3 i))
  let R := seg f (i+2) n
  let D := P ∪ R
  have h0 : f 0 ∈ P := mem_insert_self _ _
  have hP : (G.induce (P : Set V)).Connected := by
    have h := seg_conn (G := G) (l := 3) (r := i) (f := f) (by omega)
      (fun k _ hk => c.step (by omega))
    have hs := attach_vertex h (show Covers G (seg f 3 i) s from
      Or.inr ⟨f 3,mem_seg.mpr ⟨3,by omega,by omega,rfl⟩,hs3⟩)
    exact attach_vertex hs (Or.inr ⟨s,mem_insert_self _ _,hs0.symm⟩)
  have hc : (G.induce (D : Set V)).Connected := by
    by_cases hr : i+2<n
    · have hR : (G.induce (R : Set V)).Connected := seg_conn hr (fun k _ hk => c.step hk)
      exact connected_union hP hR h0 (show f (n-1) ∈ R from
        mem_seg.mpr ⟨n-1,by omega,by omega,rfl⟩) ((c.edge (by omega) (by omega)).mpr (by omega))
    have he : R = ∅ := by
      ext t
      simp only [R,mem_seg,notMem_empty,iff_false]
      rintro ⟨j,hj₁,hj₂,_⟩
      omega
    unfold D
    rw [he,union_empty]
    exact hP
  have hsz : D.card + 3 ≤ n := by
    have hh : D.card ≤ P.card + R.card := card_union_le _ _
    have hp : P.card ≤ (insert s (seg f 3 i)).card+1 := card_insert_le _ _
    have hh' := card_insert_le s (seg f 3 i)
    have hl : (seg f 3 i).card ≤ i-3 := seg_card
    have hr : R.card ≤ n-(i+2) := seg_card
    omega
  obtain ⟨t,ht⟩ := c.uncovered hc hsz
  have hsd : s ∈ D := mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))
  have hgap (j : ℕ) (hjn : j < n) (ho : f j ∉ D) :
      j=1 ∨ j=2 ∨ j=i ∨ j=i+1 := by
    have h0' : j ≠ 0 := fun e => ho (e.symm ▸ mem_union_left R h0)
    have h3 : ¬ (3 ≤ j ∧ j < i) := fun h => ho (mem_union_left _
      (mem_insert_of_mem (mem_insert_of_mem (mem_seg.mpr ⟨j,h.1,h.2,rfl⟩))))
    have h4 : ¬ i+2 ≤ j := fun h => ho (mem_union_right _ (mem_seg.mpr ⟨j,h,hjn,rfl⟩))
    omega
  have hall : ∀ j < n, Covers G D (f j) := by
    intro j hjn
    by_cases hd : f j ∈ D
    · exact Or.inl hd
    rcases hgap j hjn hd with rfl|rfl|e|e
    · exact Or.inr ⟨s,hsd,hs1.symm⟩
    · exact Or.inr ⟨s,hsd,hs2.symm⟩
    · rw [e]
      exact Or.inr ⟨f (i-1),mem_union_left _ (mem_insert_of_mem
        (mem_insert_of_mem (mem_seg.mpr ⟨i-1,by omega,by omega,rfl⟩))),
        (c.edge (by omega) (by omega)).mpr (by omega)⟩
    · rw [e]
      by_cases hr : i+2<n
      · exact Or.inr ⟨f (i+2),mem_union_right _ (mem_seg.mpr ⟨i+2,by omega,hr,rfl⟩),
          c.step hr⟩
      exact Or.inr ⟨f 0,mem_union_left _ h0,(c.edge hj (by omega)).mpr (by omega)⟩
  have hto : t ∉ seg f 0 n := by
    intro h
    obtain ⟨j,_,hjn,rfl⟩ := mem_seg.mp h
    exact ht (hall j hjn)
  have hlim (j : ℕ) (hjn : j<n) (ha : G.Adj t (f j)) : j=1 ∨ j=2 ∨ j=i ∨ j=i+1 :=
    hgap j hjn (fun h => ht (Or.inr ⟨_,h,ha⟩))
  have h₀ : ¬ G.Adj t (f 0) := fun h => ht (Or.inr ⟨_,mem_union_left _ h0,h⟩)
  have h₁ : G.Adj t (f 1) := by
    by_contra h
    have h₂ : ¬ G.Adj t (f 2) := fun hh => h (c.back (i := 1) hto (by omega) hh (by
      intro j h' he h''
      have := hlim j h' h''
      omega))
    apply c.at_least_three hto (c.hit hto) (f i) (f (i+1))
    intro w hw hw'
    obtain ⟨j,_,hjn,rfl⟩ := mem_seg.mp hw
    rcases hlim j hjn hw' with h'|h'|h'|h'
    · exact (h (h' ▸ hw')).elim
    · exact (h₂ (h' ▸ hw')).elim
    · exact Or.inl (congrArg _ h')
    · exact Or.inr (congrArg _ h')
  have h₂ := c.front hto (i := 1) (by omega) (by omega) h₁ h₀
  have hh : G.Adj t (f i) := by
    by_contra h
    have h' : ¬ G.Adj t (f (i+1)) := fun hh => h (c.back hto hj hh (by
      intro j h' he h''
      have := hlim j h' h''
      omega))
    apply c.at_least_three hto (c.hit hto) (f 1) (f 2)
    intro w hw hw'
    obtain ⟨j,_,hjn,rfl⟩ := mem_seg.mp hw
    rcases hlim j hjn hw' with he|he|he|he
    · exact Or.inl (congrArg _ he)
    · exact Or.inr (congrArg _ he)
    · exact (h (he ▸ hw')).elim
    · exact (h' (he ▸ hw')).elim
  have hlast := c.front hto (by omega) hj hh (by
    intro h
    have := hlim (i-1) (by omega) h
    omega)
  exact ⟨t,hto,h₁,h₂,h₀,hh,hlast,hlim⟩


lemma no_four {s : V} (hs0 : G.Adj s (f 0)) (hs1 : G.Adj s (f 1))
    (hs2 : G.Adj s (f 2)) (hs3 : G.Adj s (f 3)) : False := by
  classical
  have hn := c.len
  obtain ⟨z,hz⟩ := c.radius (f 1)
  have split (w : V) (h : G.Adj (f 1) w) : z ≠ w ∧ ¬ G.Adj z w := by
    have he := dist_eq_one_iff_adj.mpr h
    constructor
    · intro he'
      rw [he',he] at hz
      omega
    intro h'
    have ht := c.hg.dist_triangle (u := f 1) (v := w) (w := z)
    rw [he,dist_eq_one_iff_adj.mpr h'.symm] at ht
    omega
  have h0 := split _ (c.step (i := 0) (by omega)).symm
  have h2 := split _ (c.step (i := 1) (by omega))
  have h1 : ¬ G.Adj z (f 1) := by
    intro he
    rw [dist_eq_one_iff_adj.mpr he.symm] at hz
    omega
  have ho : z ∉ seg f 0 n := by
    intro hz'
    obtain ⟨i,_,hi,he⟩ := mem_seg.mp hz'
    by_cases hs : i < 4
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
      · exact h0.1 he.symm
      · rw [← he,dist_self] at hz
        omega
      · exact h2.1 he.symm
      · exact h2.2 (he ▸ (c.step (i := 2) (by omega)).symm)
    by_cases h : i+1 < n
    · obtain ⟨t,_,ht,_,_,ha,_⟩ := c.bridge hs0 hs1 hs2 hs3 (by omega) h
      exact (split _ ht.symm).2 (he ▸ ha.symm)
    obtain ⟨t,_,ht,_,_,_,ha,_⟩ := c.bridge hs0 hs1 hs2 hs3 (i := n-2) (by omega) (by omega)
    rw [show n-2+1=i by omega,he] at ha
    exact (split _ ht.symm).2 ha.symm
  let A := (range n).filter (fun k => G.Adj z (f k))
  have hex : ∃ k ∈ A, 5 ≤ k := by
    by_contra! h
    apply c.at_least_three ho (c.hit ho) (f 3) (f 4)
    intro w hw ha
    obtain ⟨i,_,hi,rfl⟩ := mem_seg.mp hw
    have hh := h i (mem_filter.mpr ⟨mem_range.mpr hi,ha⟩)
    have hi0 : i ≠ 0 := fun e => h0.2 (e ▸ ha)
    have hi1 : i ≠ 1 := fun e => h1 (e ▸ ha)
    have hi2 : i ≠ 2 := fun e => h2.2 (by rw [e] at ha; exact ha)
    exact (show i=3 ∨ i=4 by omega).imp (congrArg f) (congrArg f)
  obtain ⟨k,hk,hk5⟩ := hex
  obtain ⟨i,hi,hmax⟩ := exists_max_image A id ⟨k,hk⟩
  have hi5 : 5 ≤ i := hk5.trans (hmax k hk)
  obtain ⟨hin,ha⟩ := mem_filter.mp hi
  have hi' := mem_range.mp hin
  obtain ⟨t,hto,ht,_,_,_,hatt,hlim⟩ := c.bridge hs0 hs1 hs2 hs3 (i := i-1) (by omega) (by omega)
  rw [show i-1+1=i by omega] at hatt
  let j := if i+1<n then i+1 else 0
  have hj : j < n := by unfold j; split <;> omega
  have hstep : G.Adj (f i) (f j) := by
    rw [c.edge hi' hj]
    unfold j
    split <;> omega
  have htj : ¬ G.Adj t (f j) := by
    intro h
    have ht' := hlim j hj h
    unfold j at ht'
    split at ht' <;> omega
  have hzj : ¬ G.Adj z (f j) := by
    intro h
    have hh : j ≤ i := hmax j (mem_filter.mpr ⟨mem_range.mpr hj,h⟩)
    have hje : j = 0 := by
      by_cases hsmall : i+1 < n
      · simp [j,hsmall] at hh
      simp [j,hsmall]
    rw [hje] at h
    exact h0.2 h
  have hzt := split t ht.symm
  exact no_claw c.hg c.ht ha.symm hatt.symm hstep hzt.1
    (fun e => ho (e.symm ▸ mem hj)) (fun e => hto (e.symm ▸ mem hj))
    hzt.2 hzj htj
lemma no_break {s : V} (hs : s ∉ seg f 0 n) (hs1 : G.Adj s (f 1)) (hs2 : G.Adj s (f 2))
    (h0 : ¬ G.Adj s (f 0)) (h3 : ¬ G.Adj s (f 3)) : False := by
  have hn := c.len
  have ho := c.odd
  let D := insert s (seg f 4 n)
  have hc : (G.induce (D : Set V)).Connected := by
    have h : (G.induce (↑(seg f 4 n) : Set V)).Connected :=
      seg_conn (by omega) (fun _ _ hi => c.step hi)
    apply attach_vertex h
    by_contra ho
    apply c.at_least_three hs (c.hit hs) (f 1) (f 2)
    intro t ht ha
    obtain ⟨j,_,hj,rfl⟩ := mem_seg.mp ht
    have hu : ¬ 4 ≤ j := fun h' => ho (Or.inr ⟨f j,mem_seg.mpr ⟨j,h',hj,rfl⟩,ha⟩)
    have hj0 : j ≠ 0 := fun h' => h0 (h' ▸ ha)
    have hj3 : j ≠ 3 := fun h' => h3 (h' ▸ ha)
    rcases (show j=1 ∨ j=2 by omega) with he|he
    · exact Or.inl (congrArg _ he)
    · exact Or.inr (congrArg _ he)
  have hsz : D.card+3 ≤ n := by
    have h : D.card ≤ (seg f 4 n).card+1 := card_insert_le _ _
    have h' : (seg f 4 n).card ≤ n-4 := seg_card
    omega
  obtain ⟨t,ht⟩ := c.uncovered hc hsz
  have hsd : s ∈ D := mem_insert_self _ _
  have hmem (j : ℕ) (hj : j < n) (hl : 4 ≤ j) : f j ∈ D :=
    mem_insert_of_mem (mem_seg.mpr ⟨j,hl,hj,rfl⟩)
  have hall : ∀ j < n, Covers G D (f j) := by
    intro j hj
    by_cases he : 4 ≤ j
    · exact Or.inl (hmem _ hj he)
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
    · exact Or.inr ⟨f (n-1),hmem _ (by omega) (by omega),
        (c.edge (by omega) (by omega)).mpr (by omega)⟩
    · exact Or.inr ⟨s,hsd,hs1.symm⟩
    · exact Or.inr ⟨s,hsd,hs2.symm⟩
    · exact Or.inr ⟨f 4,hmem _ (by omega) (by omega),c.step (i := 3) (by omega)⟩
  have ht' : t ∉ seg f 0 n := by
    intro h
    obtain ⟨j,_,hj,rfl⟩ := mem_seg.mp h
    exact ht (hall _ hj)
  have hts : ¬ G.Adj t s := fun ha => ht (Or.inr ⟨s,hsd,ha⟩)
  have hne : t ≠ s := fun he => ht (Or.inl (he.symm ▸ hsd))
  have hlim (j : ℕ) (hj : j < n) (ha : G.Adj t (f j)) : j<4 := by
    by_contra h
    exact ht (Or.inr ⟨f j,hmem j hj (by omega),ha⟩)
  have hp : G.Adj t (f 0) ∨ G.Adj t (f 1) := by
    by_contra! h
    apply c.at_least_three ht' (c.hit ht') (f 2) (f 3)
    intro v hv ha
    obtain ⟨j,_,hj,rfl⟩ := mem_seg.mp hv
    have := hlim j hj ha
    have h' : j ≠ 0 := fun he => h.1 (he ▸ ha)
    have h'' : j ≠ 1 := fun he => h.2 (he ▸ ha)
    rcases (show j=2 ∨ j=3 by omega) with he|he
    · exact Or.inl (congrArg _ he)
    · exact Or.inr (congrArg _ he)
  have hq : G.Adj t (f 2) ∨ G.Adj t (f 3) := by
    by_contra! h
    apply c.at_least_three ht' (c.hit ht') (f 0) (f 1)
    intro v hv ha
    obtain ⟨j,_,hj,rfl⟩ := mem_seg.mp hv
    have := hlim j hj ha
    have h' : j ≠ 2 := fun he => h.1 (he ▸ ha)
    have h'' : j ≠ 3 := fun he => h.2 (he ▸ ha)
    rcases (show j=0 ∨ j=1 by omega) with he|he
    · exact Or.inl (congrArg _ he)
    · exact Or.inr (congrArg _ he)
  have h₀ : G.Adj t (f 0) := by
    rcases hp with h|h
    · exact h
    exact c.force hs1.symm (c.step (i := 0) (by omega)).symm
      (fun e => hs (e.symm ▸ mem (by omega))) h0 h hts hne
      (fun e => ht' (e.symm ▸ mem (by omega)))
  have h₁ : G.Adj t (f 1) := (c.near_cycle ht' h₀).resolve_right (by
    intro ha
    have := hlim (n-1) (by omega) ha
    omega)
  have h₃ : G.Adj t (f 3) := by
    rcases hq with h|h
    · exact c.force hs2.symm (c.step (i := 2) (by omega))
        (fun e => hs (e.symm ▸ mem (by omega))) h3 h hts hne
        (fun e => ht' (e.symm ▸ mem (by omega)))
    exact h
  have h₂ := c.back ht' (i := 2) (by omega) h₃ (by
    intro j hj he ha
    have := hlim j hj ha
    omega)
  exact c.no_four h₀ h₁ h₂ h₃

lemma local_triple (hz : z ∉ seg f 0 n) (h2 : G.Adj z (f 2)) :
    (G.Adj z (f 0) ∧ G.Adj z (f 1)) ∨ (G.Adj z (f 1) ∧ G.Adj z (f 3)) ∨
      (G.Adj z (f 3) ∧ G.Adj z (f 4)) := by
  have hn := c.len
  have ho := c.odd
  by_cases h1 : G.Adj z (f 1)
  · by_cases h3 : G.Adj z (f 3)
    · exact Or.inr (Or.inl ⟨h1,h3⟩)
    have h0 : G.Adj z (f 0) := by
      by_contra h
      exact c.no_break hz h1 h2 h h3
    exact Or.inl ⟨h0,h1⟩
  have h3 := c.front hz (i := 2) (by omega) (by omega) h2 h1
  have h1n : 1 < n := by omega
  have sh (i : ℕ) (hi : i ≤ 3) : roll f n 1 i = f (i+1) := by
    apply congrArg f
    unfold idx
    split <;> omega
  have h4 : G.Adj z (f 4) := by
    by_contra h
    exact (c.shift h1n).no_break (s := z) (by rw [seg_roll h1n]; exact hz)
      (by rw [sh 1 (by omega)]; exact h2) (by rw [sh 2 (by omega)]; exact h3)
      (by rw [sh 0 (by omega)]; exact h1) (by rw [sh 3 (by omega)]; exact h)
  exact Or.inr (Or.inr ⟨h3,h4⟩)

lemma no_common_two (hi : 5 ≤ i) (hj : i < n) (h2 : G.Adj z (f 2))
    (had : G.Adj z (f i)) : False := by
  have hn := c.len
  have ho := c.odd
  by_cases hz : z ∈ seg f 0 n
  · obtain ⟨j,_,hjn,rfl⟩ := mem_seg.mp hz
    have h := (c.edge hjn (by omega)).mp h2
    have h' := (c.edge hjn hj).mp had
    omega
  rcases c.local_triple hz h2 with ⟨h0,h1⟩|⟨h1,h3⟩|⟨h3,h4⟩
  · by_cases hi' : i+1<n
    · exact no_claw c.hg c.ht h0 h2 had
        (c.distinct (by omega) (by omega) (by omega)) (c.distinct (by omega) hj (by omega))
        (c.distinct (by omega) hj (by omega))
        (c.absent (by omega) (by omega) (by omega) (by omega))
        (c.absent (by omega) hj (by omega) (by omega))
        (c.absent (by omega) hj (by omega) (by omega))
    have sh (j : ℕ) (h : j ≤ 3) : roll f n i j = f (if j=0 then i else j-1) := by
      apply congrArg f
      unfold idx
      split_ifs <;> omega
    exact (c.shift hj).no_four (s := z)
      (by rw [sh 0 (by omega)]; exact had) (by rw [sh 1 (by omega)]; exact h0)
      (by rw [sh 2 (by omega)]; exact h1) (by rw [sh 3 (by omega)]; exact h2)
  · exact no_claw c.hg c.ht h1 h3 had
      (c.distinct (by omega) (by omega) (by omega)) (c.distinct (by omega) hj (by omega))
      (c.distinct (by omega) hj (by omega))
      (c.absent (by omega) (by omega) (by omega) (by omega))
      (c.absent (by omega) hj (by omega) (by omega))
      (c.absent (by omega) hj (by omega) (by omega))
  · by_cases he : i=5
    · have sh (j : ℕ) (h : j ≤ 3) : roll f n 2 j = f (j+2) := by
        apply congrArg f
        unfold idx
        split <;> omega
      subst i
      exact (c.shift (r := 2) (by omega)).no_four (s := z)
        (by rw [sh 0 (by omega)]; exact h2) (by rw [sh 1 (by omega)]; exact h3)
        (by rw [sh 2 (by omega)]; exact h4) (by rw [sh 3 (by omega)]; exact had)
    exact no_claw c.hg c.ht h2 h4 had
      (c.distinct (by omega) (by omega) (by omega)) (c.distinct (by omega) hj (by omega))
      (c.distinct (by omega) hj (by omega))
      (c.absent (by omega) (by omega) (by omega) (by omega))
      (c.absent (by omega) hj (by omega) (by omega))
      (c.absent (by omega) hj (by omega) (by omega))


lemma align (hi : i < n) (hj : j < n) : ∃ g, Frame G a b n g ∧ g j = f i := by
  let r := if j ≤ i then i-j else n+i-j
  have hr : r < n := by unfold r; split <;> omega
  refine ⟨roll f n r,c.shift hr,?_⟩
  apply congrArg f
  unfold idx r
  split_ifs <;> omega

lemma far_arc (hi : 5 ≤ i) (hj : i < n) : 2 < G.dist (f 2) (f i) := by
  by_contra! h
  have hpos := c.hg.pos_dist_of_ne (c.distinct (i := 2) (by omega) hj (by omega))
  have hne : G.dist (f 2) (f i) ≠ 1 := fun he =>
    c.absent (by omega) hj (by omega) (by omega) (dist_eq_one_iff_adj.mp he)
  obtain ⟨p,hp⟩ := c.hg.exists_walk_length_eq_dist (f 2) (f i)
  have h1 := p.adj_getVert_succ (i := 0) (by omega)
  have h2 := p.adj_getVert_succ (i := 1) (by omega)
  rw [Walk.getVert_zero] at h1
  rw [show 1+1=p.length by omega,Walk.getVert_length] at h2
  exact c.no_common_two hi hj h1.symm h2

lemma ball :
    (univ.filter (fun w => a ≠ w ∧ G.dist a w ≤ 2)).card + G.dist a b ≤ Fintype.card V := by
  obtain ⟨i,_,hi,he⟩ := mem_seg.mp c.ha
  have hn := c.len
  obtain ⟨g,c',he'⟩ := c.align hi (show 2 < n by omega)
  have h2 := he'.trans he
  let S := univ.filter (fun w => a ≠ w ∧ G.dist a w ≤ 2)
  have hs : a ∉ S := fun h => (mem_filter.mp h).2.1 rfl
  have hd : Disjoint (insert a S) (seg g 5 n) := by
    refine disjoint_left.mpr ?_
    intro u hu hv
    obtain ⟨j,hj,hk,rfl⟩ := mem_seg.mp hv
    have hfar := c'.far_arc hj hk
    rw [h2] at hfar
    rcases mem_insert.mp hu with heq|h'
    · rw [heq,dist_self] at hfar
      omega
    exact not_le_of_gt hfar (mem_filter.mp h').2.2
  have hcount : (seg g 5 n).card = n-5 := by
    unfold seg
    rw [card_image_of_injOn]
    · exact Nat.card_Ico ..
    · intro u hu v hv huv
      exact c'.inj (mem_Ico.mp hu).2 (mem_Ico.mp hv).2 huv
  have hl := card_le_univ (insert a S ∪ seg g 5 n)
  rw [card_union_of_disjoint hd,card_insert_of_notMem hs,hcount] at hl
  have hh := c.large
  have ho := c.odd
  have hf := c.far
  change S.card + G.dist a b ≤ _
  omega

end Frame

lemma estimate [Nontrivial V] (hg : G.Connected) (v : V) (r : ℕ)
    (hr : ∀ w : V, r ≤ ((G.eccent w).toNat + 1) / 2) :
    (univ.filter (fun w => v ≠ w ∧ G.dist v w ≤ 2)).card + 2*r ≤
      Wall183Leaves.L G + Wall183Leaves.b G := by
  let S := univ.filter (fun w => v ≠ w ∧ G.dist v w ≤ 2)
  change S.card + 2*r ≤ Wall183Leaves.L G + Wall183Leaves.b G
  have hno : v ∉ S := fun h => (mem_filter.mp h).2.1 rfl
  have hcard := card_le_univ (insert v S)
  rw [card_insert_of_notMem hno] at hcard
  have hl := universal hg
  by_cases hs : r ≤ 1
  · omega
  have rad (w : V) : ∃ x, 2 < G.dist w x := by
    obtain ⟨x,hx⟩ := G.exists_edist_eq_eccent_of_finite w
    have he : G.dist w x = (G.eccent w).toNat := congrArg ENat.toNat hx
    have hh := hr w
    exact ⟨x,by omega⟩
  obtain ⟨u,hu⟩ := G.exists_edist_eq_eccent_of_finite v
  have he : G.dist v u = (G.eccent v).toNat := congrArg ENat.toNat hu
  have hh := hr v
  by_cases ht : Tight G
  · obtain ⟨k,f,c⟩ := get_frame hg ht (show 3 ≤ G.dist v u by omega) rad
    have h : S.card + G.dist v u ≤ Fintype.card V := c.ball
    omega
  obtain ⟨p,hp⟩ := hg.exists_walk_length_eq_dist v u
  let U := (Ico 3 (p.length+1)).image p.getVert
  have hdU : Disjoint (insert v S) U := by
    refine disjoint_left.mpr ?_
    intro t ht' hu'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu'
    obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
    have h := hg.dist_triangle (u := v) (v := p.getVert i) (w := u)
    have h' := dist_le (p.drop i)
    rw [Walk.drop_length] at h'
    rcases mem_insert.mp ht' with he'|hs'
    · rw [he'] at h'
      omega
    have := (mem_filter.mp hs').2.2
    omega
  have hcardU : U.card = p.length+1-3 := by
    unfold U
    rw [card_image_of_injOn]
    · exact Nat.card_Ico ..
    · intro i hi j hj he'
      exact (trace_walk hg p hp).inj (mem_Ico.mp hi).2 (mem_Ico.mp hj).2 he'
  have hu' := card_le_univ (insert v S ∪ U)
  rw [card_union_of_disjoint hdU,card_insert_of_notMem hno,hcardU] at hu'
  unfold Tight at ht
  omega

end Wall183

theorem Conjectures.WrittenOnTheWall.SquareRadiusSpanningLeaves : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 
      let L := sSup {m : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
        (Finset.univ.filter (fun v : V => T.degree v = 1)).card = m}
      let b := sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
      let Q := fun v : V => (Finset.univ.filter (fun w : V => v ≠ w ∧ G.dist v w ≤ 2)).card
      let R := fun v : V => ((G.eccent v).toNat + 1) / 2
      let r := sInf {k : ℕ | ∃ v : V, R v = k}
      ∀ u : V, Q u + 2*r ≤ L + b) := by
  intro V _ _ _ G _ hg L b Q R r v
  apply Wall183.estimate hg v r
  intro w
  exact Nat.sInf_le (show R w ∈ {k : ℕ | ∃ u : V, R u = k} from ⟨w,rfl⟩)

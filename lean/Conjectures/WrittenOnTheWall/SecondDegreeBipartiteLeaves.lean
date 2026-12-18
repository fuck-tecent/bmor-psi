import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose

namespace Wall177Leaves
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
end Wall177Leaves

namespace Wall177Leaves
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
end Wall177Leaves

/- Written on the Wall II 177. Fix a maximum independent set I. Grow a connected
dominating set K ∪ H, where K is in I and H is in its complement C. Maintain a
set X of marked (already dominated) vertices of C and an independent Q ⊆ X.
When an edge of C exits X it costs at most one extra H-vertex to mark the next
vertex. Otherwise crossing via I also costs a connector, but the new vertex
extends Q. The initial step reserves σ−1 vertices of C and accounts separately
for the single potentially exceptional low-degree member of I. -/

namespace Wall177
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

variable [Fintype V] {I X : Finset V}

lemma crossing (hg : G.Connected) (hi : G.IsIndepSet (I : Set V))
    (hs : X.Nonempty) (ho : ∃ z ∈ Iᶜ, z ∉ X) :
    ∃ x ∈ X, ∃ z ∈ Iᶜ, z ∉ X ∧ (G.Adj x z ∨ ∃ w ∈ I, G.Adj w x ∧ G.Adj w z) := by
  by_contra hn
  let P := fun t => t ∈ X ∨ (t ∈ I ∧ ∃ x ∈ X, G.Adj t x)
  have step {u v : V} (hu : P u) (ha : G.Adj u v) : P v := by
    by_cases hv : v ∈ X
    · exact Or.inl hv
    rcases hu with hu|⟨hui,x,hx,hux⟩
    · by_cases hvi : v ∈ I
      · exact Or.inr ⟨hvi,u,hu,ha.symm⟩
      exact False.elim (hn ⟨u,hu,v,mem_compl.mpr hvi,hv,Or.inl ha⟩)
    · have hvi : v ∉ I := fun h => hi hui h ha.ne ha
      exact False.elim (hn ⟨x,hx,v,mem_compl.mpr hvi,hv,Or.inr ⟨u,hui,hux,ha⟩⟩)
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb,hbo⟩ := ho
  have allp : ∀ v, P v := by
    intro v
    have hr := (reachable_iff_reflTransGen a v).mp (hg a v)
    induction hr with
    | refl => exact Or.inl ha
    | tail _ had ih => exact step ih had
  exact (mem_compl.mp hb) ((allp b).resolve_left hbo).1

structure Good (G : SimpleGraph V) (I : Finset V) (y : V) (d : ℕ)
    (K H X Q : Finset V) : Prop where
  ki : K ⊆ I
  hc : H ⊆ Iᶜ
  xc : X ⊆ Iᶜ
  qx : Q ⊆ X
  qi : G.IsIndepSet (Q : Set V)
  conn : (G.induce (↑(K ∪ H) : Set V)).Connected
  cov : ∀ t ∈ X, Covers G (K ∪ H) t
  ki_bound : K.card + 1 ≤ Q.card
  hc_bound : H.card + d ≤ X.card
  spare : Covers G (K ∪ H) y ∨ H.card + d + 1 ≤ X.card

variable {K H Q : Finset V} {d : ℕ}

lemma Good.grow (g : Good G I y d K H X Q) (hg : G.Connected)
    (hi : G.IsIndepSet (I : Set V)) (ho : ∃ z ∈ Iᶜ, z ∉ X) :
    ∃ Z : Finset V, X.card < Z.card ∧ ∃ K' H' Q', Good G I y d K' H' Z Q' := by
  have hne : X.Nonempty := by
    have h := g.ki_bound.trans (card_le_card g.qx)
    exact card_pos.mp (by omega)
  by_cases hdir : ∃ x ∈ X, ∃ z ∈ Iᶜ, z ∉ X ∧ G.Adj x z
  · obtain ⟨x,hx,z,hz,hzo,ha⟩ := hdir
    have hconn := attach_vertex g.conn (g.cov x hx)
    rw [← union_insert] at hconn
    have hsub : K ∪ H ⊆ K ∪ insert x H := union_subset_union Subset.rfl (subset_insert _ _)
    have hcard := card_insert_of_notMem hzo
    have hcard' := card_insert_le x H
    have hs := g.hc_bound
    refine ⟨insert z X, by omega, K, insert x H, Q, g.ki, insert_subset (g.xc hx) g.hc,
      insert_subset hz g.xc, g.qx.trans (subset_insert _ _), g.qi, hconn, ?_, g.ki_bound,
      by omega, ?_⟩
    · intro a ha'
      rcases mem_insert.mp ha' with rfl|ha'
      · exact Or.inr ⟨x,mem_union_right _ (mem_insert_self _ _),ha.symm⟩
      · exact (g.cov a ha').mono hsub
    · rcases g.spare with h|h
      · exact Or.inl (h.mono hsub)
      · exact Or.inr (by omega)
  obtain ⟨x,hx,z,hz,hzo,hcross⟩ := crossing hg hi hne ho
  obtain ⟨w,hw,hwx,hwz⟩ := hcross.resolve_left (fun ha => hdir ⟨x,hx,z,hz,hzo,ha⟩)
  have hconn := attach_vertex g.conn (g.cov x hx)
  have hconn' := attach_vertex hconn (show Covers G (insert x (K ∪ H)) w from
    Or.inr ⟨x,mem_insert_self _ _,hwx⟩)
  rw [← union_insert, ← insert_union] at hconn'
  have hsub : K ∪ H ⊆ insert w K ∪ insert x H :=
    union_subset_union (subset_insert _ _) (subset_insert _ _)
  have hcard := card_insert_of_notMem hzo
  have hcard' := card_insert_le x H
  have hcardK := card_insert_le w K
  have hcardQ := card_insert_of_notMem (show z ∉ Q from fun h => hzo (g.qx h))
  have hs := g.hc_bound
  have hk := g.ki_bound
  refine ⟨insert z X, by omega, insert w K, insert x H, insert z Q,
    insert_subset hw g.ki, insert_subset (g.xc hx) g.hc, insert_subset hz g.xc,
    insert_subset (mem_insert_self _ _) (g.qx.trans (subset_insert _ _)), ?_,
    hconn', ?_, by omega, by omega, ?_⟩
  · intro a ha b hb hne had
    rcases mem_insert.mp ha with rfl|ham
    · rcases mem_insert.mp hb with rfl|hb
      · exact hne rfl
      · exact hdir ⟨b,g.qx hb,a,hz,hzo,had.symm⟩
    · rcases mem_insert.mp hb with rfl|hb
      · exact hdir ⟨a,g.qx ham,b,hz,hzo,had⟩
      · exact g.qi ham hb hne had
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact Or.inr ⟨w,mem_union_left _ (mem_insert_self _ _),hwz.symm⟩
    · exact (g.cov a ha).mono hsub
  · rcases g.spare with h|h
    · exact Or.inl (h.mono hsub)
    · exact Or.inr (by omega)

variable [DecidableRel G.Adj]

lemma neigh_out (hi : G.IsIndepSet (I : Set V)) (hx : x ∈ I) : G.neighborFinset x ⊆ Iᶜ := by
  intro z hz
  have ha := (G.mem_neighborFinset x z).mp hz
  exact mem_compl.mpr (fun h => hi hx h ha.ne ha)

lemma start (hg : G.Connected) (hi : G.IsIndepSet (I : Set V))
    (hy : y ∈ I) (hy' : ∃ z, G.Adj y z)
    (hd : ∀ t ∈ I, t ≠ y → d + 1 ≤ G.degree t)
    (hex : ∃ t ∈ I, d + 1 ≤ G.degree t) :
    ∃ X K H Q, Good G I y d K H X Q := by
  by_cases hp : ∃ t ∈ I, d + 1 ≤ G.degree t ∧
      ∃ a ∈ G.neighborFinset t, ∃ b ∈ G.neighborFinset t, a ≠ b ∧ ¬ G.Adj a b
  · obtain ⟨t,ht,htd,a,ha,b,hb,hab,hn⟩ := hp
    have htN : d + 1 ≤ (G.neighborFinset t).card := by
      rw [card_neighborFinset_eq_degree]
      exact htd
    refine ⟨G.neighborFinset t, {t}, ∅, {a,b}, singleton_subset_iff.mpr ht,
      empty_subset _, neigh_out hi ht, insert_subset ha (singleton_subset_iff.mpr hb),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu v hv hne had
      have hu' : u = a ∨ u = b := by simpa using hu
      have hv' : v = a ∨ v = b := by simpa using hv
      rcases hu' with rfl|rfl <;> rcases hv' with rfl|rfl
      · exact hne rfl
      · exact hn had
      · exact hn had.symm
      · exact hne rfl
    · rw [union_empty]
      exact single_linked _ _
    · intro z hz
      exact Or.inr ⟨t,mem_union_left _ (mem_singleton_self _),
        ((G.mem_neighborFinset t z).mp hz).symm⟩
    · rw [card_singleton, card_pair hab]
    · simp only [card_empty]
      omega
    · right
      simpa using htN
  have clique (w : V) (hw : w ∈ I) (hwd : d + 1 ≤ G.degree w)
      (a b : V) (ha : G.Adj w a) (hb : G.Adj w b) (hne : a ≠ b) : G.Adj a b := by
    by_contra hn
    exact hp ⟨w,hw,hwd,a,(G.mem_neighborFinset w a).mpr ha,b,
      (G.mem_neighborFinset w b).mpr hb,hne,hn⟩
  obtain ⟨t,ht,htd⟩ := hex
  let B := G.neighborFinset t
  have hbC : B ⊆ Iᶜ := neigh_out hi ht
  have hbcard : d + 1 ≤ B.card := by
    rw [show B = G.neighborFinset t from rfl,card_neighborFinset_eq_degree]
    exact htd
  have hbne : B.Nonempty := card_pos.mp (by omega)
  have seed : ∃ r ∈ B, ∃ Z : Finset V, B ⊆ Z ∧ Z ⊆ Iᶜ ∧
      (∀ z ∈ Z, z ∈ B ∨ G.Adj r z) ∧ (G.Adj y r ∨ d + 2 ≤ Z.card) := by
    by_cases h : ∃ r ∈ B, G.Adj y r
    · obtain ⟨r,hr,ha⟩ := h
      exact ⟨r,hr,B,Subset.rfl,hbC,fun z hz => Or.inl hz,Or.inl ha⟩
    obtain ⟨s,hs⟩ := hy'
    have hsc : s ∈ Iᶜ := mem_compl.mpr (fun hsi => hi hy hsi hs.ne hs)
    have hso : s ∉ B := fun h' => h ⟨s,h',hs⟩
    obtain ⟨r,hr,z,hz,hzo,hcross⟩ := crossing hg hi hbne ⟨s,hsc,hso⟩
    have hrz : G.Adj r z := by
      rcases hcross with ha|⟨w,hw,hwr,hwz⟩
      · exact ha
      have hwy : w ≠ y := by
        intro he
        subst w
        exact h ⟨r,hr,hwr⟩
      exact clique w hw (hd w hw hwy) r z hwr hwz (fun he => hzo (he ▸ hr))
    refine ⟨r,hr,insert z B,subset_insert _ _,insert_subset hz hbC,?_,Or.inr ?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact Or.inr hrz
      · exact Or.inl hu
    · rw [card_insert_of_notMem hzo]
      omega
  obtain ⟨r,hr,Z,hbZ,hZC,hcov,hsp⟩ := seed
  have hdZ := hbcard.trans (card_le_card hbZ)
  refine ⟨Z,∅,{r},{r},empty_subset _,singleton_subset_iff.mpr (hbC hr),hZC,
    singleton_subset_iff.mpr (hbZ hr),?_,?_,?_,?_,?_,?_⟩
  · intro a ha b hb hne
    exact (hne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
  · rw [empty_union]
    exact single_linked _ _
  · intro z hz
    have hrD : r ∈ (∅ : Finset V) ∪ {r} := mem_union_right _ (mem_singleton_self _)
    by_cases he : z = r
    · exact Or.inl (he.symm ▸ hrD)
    refine Or.inr ⟨r,hrD,?_⟩
    rcases hcov z hz with hzB|ha
    · exact clique t ht htd z r ((G.mem_neighborFinset t z).mp hzB)
        ((G.mem_neighborFinset t r).mp hr) he
    · exact ha.symm
  · simp
  · rw [card_singleton]
    omega
  · rcases hsp with ha|hZ
    · exact Or.inl (Or.inr ⟨r,mem_union_right _ (mem_singleton_self _),ha⟩)
    · right
      rw [card_singleton]
      omega

omit [DecidableRel G.Adj] in
lemma fill (hg : G.Connected) (hi : G.IsIndepSet (I : Set V))
    (hstart : ∃ X K H Q, Good G I y d K H X Q) :
    ∃ K H Q, Good G I y d K H Iᶜ Q := by
  classical
  let A := (univ : Finset V).powerset.filter (fun X => ∃ K H Q, Good G I y d K H X Q)
  obtain ⟨X,hX⟩ := hstart
  have hXa : X ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hX⟩
  obtain ⟨Y,hY,hmax⟩ := A.exists_max_image Finset.card ⟨X,hXa⟩
  obtain ⟨K,H,Q,g⟩ := (mem_filter.mp hY).2
  have he : Y = Iᶜ := by
    refine Subset.antisymm g.xc ?_
    intro z hz
    by_contra hzo
    obtain ⟨Z,hlt,hg'⟩ := g.grow hg hi ⟨z,hz,hzo⟩
    exact (not_lt_of_ge (hmax Z (mem_filter.mpr
      ⟨mem_powerset.mpr (subset_univ _),hg'⟩))) hlt
  exact ⟨K,H,Q,he ▸ g⟩

omit [DecidableRel G.Adj] in
lemma Good.omissions (g : Good G I y d K H Iᶜ Q) (hi : G.IsIndepSet (I : Set V))
    (hy : y ∈ I) (hy' : ∃ z, G.Adj y z) :
    ∃ Z ⊆ Iᶜ \ H, Z.card = d ∧ (Covers G (K ∪ H) y ∨ ∃ z ∈ Iᶜ \ Z, G.Adj y z) := by
  have hcard := card_sdiff_add_card_eq_card g.hc
  rcases g.spare with hc|hb
  · have h := g.hc_bound
    obtain ⟨Z,hZ,hZd⟩ := exists_subset_card_eq (show d ≤ (Iᶜ \ H).card by omega)
    exact ⟨Z,hZ,hZd,Or.inl hc⟩
  obtain ⟨s,hs⟩ := hy'
  have hsc : s ∈ Iᶜ := mem_compl.mpr (fun hsi => hi hy hsi hs.ne hs)
  have her : d ≤ ((Iᶜ \ H).erase s).card := by
    by_cases he : s ∈ Iᶜ \ H
    · have he' := card_erase_add_one he
      omega
    · rw [erase_eq_of_notMem he]
      omega
  obtain ⟨Z,hZ,hZd⟩ := exists_subset_card_eq her
  exact ⟨Z,hZ.trans (erase_subset _ _),hZd,Or.inr ⟨s,mem_sdiff.mpr
    ⟨hsc,fun h => (mem_erase.mp (hZ h)).1 rfl⟩,hs⟩⟩

lemma finish (g : Good G I y d K H Iᶜ Q) (hi : G.IsIndepSet (I : Set V))
    (hy : y ∈ I) (hy' : ∃ z, G.Adj y z)
    (hd : ∀ t ∈ I, t ≠ y → d + 1 ≤ G.degree t) :
    2 * I.card + (d + 1) ≤ Wall177Leaves.L G + Wall177Leaves.b G := by
  obtain ⟨Z,hZ,hZd,hcover⟩ := g.omissions hi hy hy'
  let D := K ∪ (Iᶜ \ Z)
  have hsub : K ∪ H ⊆ D := by
    refine union_subset_union Subset.rfl ?_
    intro t ht
    exact mem_sdiff.mpr ⟨g.hc ht,fun h => (mem_sdiff.mp (hZ h)).2 ht⟩
  have hconn : (G.induce (D : Set V)).Connected := by
    apply linked g.conn hsub
    intro v hv
    rcases mem_union.mp hv with hk|hc
    · exact Or.inl (mem_union_left _ hk)
    · exact g.cov _ (mem_sdiff.mp hc).1
  have hdom : ∀ v : V, v ∉ D → ∃ w ∈ D, G.Adj v w := by
    intro v hv
    by_cases hvi : v ∈ I
    · by_cases he : v = y
      · subst v
        rcases hcover with h|⟨z,hz,ha⟩
        · exact (h.mono hsub).resolve_left hv
        · exact ⟨z,mem_union_right _ hz,ha⟩
      by_contra hn
      have hsz : G.neighborFinset v ⊆ Z := by
        intro z hz
        by_contra hzo
        exact hn ⟨z,mem_union_right _ (mem_sdiff.mpr ⟨neigh_out hi hvi hz,hzo⟩),
          (G.mem_neighborFinset _ _).mp hz⟩
      have hcard := card_le_card hsz
      rw [card_neighborFinset_eq_degree,hZd] at hcard
      have := hd v hvi he
      omega
    · exact ((g.cov v (mem_compl.mpr hvi)).mono hsub).resolve_left hv
  have hL := Wall177Leaves.bound D hconn hdom
  have hb := Wall177Leaves.bip G I Q hi g.qi
    (disjoint_left.mpr (fun _ ht hq => (mem_compl.mp (g.qx hq)) ht))
  have hdc : D.card = K.card + (Iᶜ \ Z).card := by
    exact card_union_of_disjoint (disjoint_left.mpr
      (fun _ hk hc => (mem_compl.mp (mem_sdiff.mp hc).1) (g.ki hk)))
  have hzc := card_sdiff_add_card_eq_card (hZ.trans sdiff_subset)
  have htot := card_add_card_compl I
  have hki := g.ki_bound
  omega

lemma high_exists (hI : G.IsNIndepSet G.indepNum I) (hy : y ∈ I)
    (hy' : ∃ z, G.Adj y z)
    (hd : ∀ t ∈ I, t ≠ y → d + 1 ≤ G.degree t)
    (hp : ∀ u v : V, u ≠ v → d + 1 ≤ max (G.degree u) (G.degree v)) :
    ∃ x ∈ I, d + 1 ≤ G.degree x := by
  by_cases hex : ∃ x ∈ I, x ≠ y
  · obtain ⟨x,hx,hxy⟩ := hex
    exact ⟨x,hx,hd x hx hxy⟩
  have hs : I = {y} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr hy)
    intro x hx
    exact mem_singleton.mpr (by_contra fun h => hex ⟨x,hx,h⟩)
  have he : G.indepNum = 1 := by rw [← hI.card_eq,hs,card_singleton]
  have hsub : univ ⊆ insert y (G.neighborFinset y) := by
    intro z _
    by_cases heq : z = y
    · exact mem_insert.mpr (Or.inl heq)
    refine mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr ?_)
    by_contra hn
    have hind : G.IsIndepSet (↑({z,y} : Finset V) : Set V) := by
      intro u hu v hv hne had
      have hu' : u = z ∨ u = y := by simpa using hu
      have hv' : v = z ∨ v = y := by simpa using hv
      rcases hu' with rfl|rfl <;> rcases hv' with rfl|rfl
      · exact hne rfl
      · exact hn had.symm
      · exact hn had
      · exact hne rfl
    have hl := hind.card_le_indepNum
    rw [card_pair heq,he] at hl
    omega
  have hh := (card_le_card hsub).trans (card_insert_le y _)
  rw [card_univ,card_neighborFinset_eq_degree] at hh
  obtain ⟨z,hz⟩ := hy'
  have hz' : G.degree z < Fintype.card V := degree_lt_card_verts z
  have hl := hp y z hz.ne
  exact ⟨y,hy,by omega⟩

lemma main_bound [Nontrivial V] (hg : G.Connected) (s : ℕ)
    (hpair : ∀ u v : V, u ≠ v → s ≤ max (G.degree u) (G.degree v))
    (hpos : 0 < s) : 2 * G.indepNum + s ≤ Wall177Leaves.L G + Wall177Leaves.b G := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  obtain ⟨I,hI⟩ := G.exists_isNIndepSet_indepNum
  have hne : I.Nonempty := by
    obtain ⟨a⟩ := hg.nonempty
    have ha : G.IsIndepSet (↑({a} : Finset V) : Set V) := by
      intro u hu v hv hne
      exact (hne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)).elim
    have hl := ha.card_le_indepNum
    rw [card_singleton,← hI.card_eq] at hl
    exact card_pos.mp hl
  obtain ⟨y,hy,hmin⟩ := I.exists_min_image (fun t => G.degree t) hne
  have hd : ∀ t ∈ I, t ≠ y → d + 1 ≤ G.degree t := by
    intro t ht hne'
    have h := hpair y t (Ne.symm hne')
    rwa [max_eq_right (hmin t ht)] at h
  have hy' := hg.preconnected.exists_adj_of_nontrivial y
  have hh := high_exists hI hy hy' hd hpair
  have hi := hI.isIndepSet
  obtain ⟨K,H,Q,g⟩ := fill hg hi (start hg hi hy hy' hd hh)
  rw [← hI.card_eq]
  exact finish g hi hy hy' hd

end Wall177

theorem Conjectures.WrittenOnTheWall.SecondDegreeBipartiteLeaves : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 
      let L := sSup {m : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
        (Finset.univ.filter (fun v : V => T.degree v = 1)).card = m}
      let b := sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
      let σ := sInf {m : ℕ | ∃ u v : V, u ≠ v ∧ max (G.degree u) (G.degree v) = m}
      2 * G.indepNum + σ ≤ L + b) := by
  intro V _ _ _ G _ hg
  let A := {m : ℕ | ∃ u v : V, u ≠ v ∧ max (G.degree u) (G.degree v) = m}
  have hp : ∀ u v : V, u ≠ v → sInf A ≤ max (G.degree u) (G.degree v) :=
    fun u v h => Nat.sInf_le ⟨u,v,h,rfl⟩
  have hs : A.Nonempty := by
    obtain ⟨u,v,h⟩ := exists_pair_ne V
    exact ⟨_,u,v,h,rfl⟩
  have hpos : 0 < sInf A := by
    obtain ⟨u,v,_,he⟩ := Nat.sInf_mem hs
    rw [← he]
    exact lt_of_lt_of_le ((G.degree_pos_iff_exists_adj u).mpr
      (hg.preconnected.exists_adj_of_nontrivial u)) (le_max_left _ _)
  exact Wall177.main_bound hg _ hp hpos

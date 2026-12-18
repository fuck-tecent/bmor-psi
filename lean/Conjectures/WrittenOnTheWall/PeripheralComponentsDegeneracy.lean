import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra

/- Written on the Wall II, 434d.
From each component choose one peripheral vertex. These vertices form
a packing with mutually disjoint and anticomplete closed neighbourhoods.
Construct an independent dominating set I containing a neighbour of
each packed vertex. For a packed vertex with the most neighbours in I,
exchange those neighbours for the vertex itself, then extend to another
independent dominating set. On the union of the two sets and the packing,
the two cardinality bounds give a certificate of complement degeneracy. -/

namespace Wall434

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V} [DecidableEq V]

def Sparse (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w

lemma extend [Fintype V] (U K : Finset V) (hsub : K ⊆ U) (hk : Sparse G K) :
    ∃ I : Finset V, K ⊆ I ∧ I ⊆ U ∧ Sparse G I ∧
      ∀ v ∈ U, v ∉ I → ∃ w ∈ I, G.Adj v w := by
  classical
  let A := U.powerset.filter (fun I => K ⊆ I ∧ Sparse G I)
  have hm : K ∈ A := mem_filter.mpr ⟨mem_powerset.mpr hsub, Subset.rfl, hk⟩
  obtain ⟨I, hi, hmax⟩ := A.exists_max_image Finset.card ⟨K, hm⟩
  obtain ⟨hiU, hiK, hs⟩ := mem_filter.mp hi
  have hI := mem_powerset.mp hiU
  refine ⟨I, hiK, hI, hs, ?_⟩
  intro v hv hvi
  by_contra! hc
  have hsp : Sparse G (insert v I) := by
    intro x hx y hy
    rcases mem_insert.mp hx with rfl|hxi
    · rcases mem_insert.mp hy with rfl|hyi
      · exact G.loopless.irrefl _
      · exact hc y hyi
    · rcases mem_insert.mp hy with rfl|hyi
      · exact fun ha => hc x hxi ha.symm
      · exact hs x hxi y hyi
  have hi' : insert v I ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv hI), hiK.trans (subset_insert _ _), hsp⟩
  have := hmax _ hi'
  rw [card_insert_of_notMem hvi] at this
  omega

def Packing (G : SimpleGraph V) (P : Finset V) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ x y : V,
    (p = x ∨ G.Adj p x) → (q = y ∨ G.Adj q y) → x ≠ y ∧ ¬ G.Adj x y

def domSizes (G : SimpleGraph V) : Set ℕ :=
  {k : ℕ | ∃ D : Finset V, D.card = k ∧ Sparse G D ∧
    ∀ v : V, v ∉ D → ∃ w ∈ D, G.Adj v w}

def swSizes (G : SimpleGraph V) [DecidableRel G.Adj] : Set ℕ :=
  {k : ℕ | ∃ S : Finset V, S.Nonempty ∧
    ∀ v ∈ S, k ≤ (S.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)).card}

lemma representatives [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (U : Set V) (hU : ∀ v, v ∈ U ↔ G.eccent v = G.ediam ∨
      ∃ u : V, G.eccent u = G.ediam ∧ G.Adj u v) :
    ∃ P : Finset V, P.Nonempty ∧ P.card = Nat.card (G.induce U).ConnectedComponent ∧
      Packing G P := by
  classical
  let H := G.induce U
  let _ := Fintype.ofFinite H.ConnectedComponent
  have hex : ∀ c : H.ConnectedComponent, ∃ p : U,
      G.eccent p.val = G.ediam ∧ H.connectedComponentMk p = c := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h x =>
      rcases (hU x.val).mp x.property with hx | ⟨p, hp, had⟩
      · exact ⟨x, hx, rfl⟩
      · let z : U := ⟨p, (hU p).mpr (Or.inl hp)⟩
        exact ⟨z, hp, ConnectedComponent.connectedComponentMk_eq_of_adj
          (show H.Adj z x from had)⟩
  choose f hf using hex
  let g : H.ConnectedComponent → V := fun c => (f c).val
  have inj : Function.Injective g := by
    intro c d he
    have h' : f c = f d := Subtype.ext he
    exact (hf c).2.symm.trans ((congrArg H.connectedComponentMk h').trans (hf d).2)
  have pin : ∀ c : H.ConnectedComponent, ∀ x : V, g c = x ∨ G.Adj (g c) x →
      ∃ hx : x ∈ U, H.connectedComponentMk ⟨x,hx⟩ = c := by
    intro c x hx
    rcases hx with rfl|ha
    · exact ⟨(f c).property, (hf c).2⟩
    · have hmem : x ∈ U := (hU x).mpr (Or.inr ⟨g c, (hf c).1, ha⟩)
      have had : H.Adj ⟨x,hmem⟩ (f c) := ha.symm
      exact ⟨hmem, (ConnectedComponent.connectedComponentMk_eq_of_adj had).trans (hf c).2⟩
  refine ⟨univ.image g, ?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := G.exists_eccent_eq_ediam_of_finite
    let x : U := ⟨u, (hU u).mpr (Or.inl hu)⟩
    exact ⟨_, mem_image.mpr ⟨H.connectedComponentMk x, mem_univ _, rfl⟩⟩
  · change (univ.image g).card = Nat.card H.ConnectedComponent
    rw [card_image_of_injective _ inj, card_univ, Nat.card_eq_fintype_card]
  · intro p hp q hq hne x y hx hy
    obtain ⟨c, _, rfl⟩ := mem_image.mp hp
    obtain ⟨d, _, rfl⟩ := mem_image.mp hq
    obtain ⟨hxu, hxc⟩ := pin c x hx
    obtain ⟨hyu, hyd⟩ := pin d y hy
    have diff : H.connectedComponentMk ⟨x,hxu⟩ ≠ H.connectedComponentMk ⟨y,hyu⟩ := by
      rw [hxc, hyd]
      exact fun he => hne (congrArg g he)
    constructor
    · intro h
      subst y
      exact diff rfl
    · intro had
      exact diff (ConnectedComponent.connectedComponentMk_eq_of_adj
        (show H.Adj ⟨x,hxu⟩ ⟨y,hyu⟩ from had))

lemma first_set [Fintype V] [Nontrivial V] (h : G.Connected)
    (P : Finset V) (pack : Packing G P) :
    ∃ I : Finset V, Sparse G I ∧ (∀ v : V, v ∉ I → ∃ w ∈ I, G.Adj v w) ∧ Disjoint I P := by
  choose f hf using h.preconnected.exists_adj_of_nontrivial
  have hs : Sparse G (P.image f) := by
    intro x hx y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    by_cases he : p = q
    · subst q
      exact G.loopless.irrefl _
    exact (pack p hp q hq he _ _ (Or.inr (hf p)) (Or.inr (hf q))).2
  obtain ⟨I, hI, _, hi, hd⟩ := extend univ (P.image f) (subset_univ _) hs
  refine ⟨I, hi, fun v => hd v (mem_univ _), disjoint_left.mpr ?_⟩
  intro p hpi hpp
  exact hi p hpi _ (hI (mem_image.mpr ⟨p, hpp, rfl⟩)) (hf p)

lemma swapped_set [Fintype V] [DecidableRel G.Adj]
    (I : Finset V) (hi : Sparse G I)
    (p : V) (hp : p ∉ I) (K : Finset V) (hk : K = I.filter (G.Adj p)) :
    ∃ J Z : Finset V, Sparse G J ∧ (∀ v : V, v ∉ J → ∃ w ∈ J, G.Adj v w) ∧
      J.card + K.card = I.card + Z.card + 1 ∧
      p ∈ J ∧ (I \ K) ⊆ J ∧ Z ⊆ J ∧ Disjoint I Z ∧ p ∉ Z := by
  let L := insert p (I \ K)
  have hno : ∀ x ∈ I \ K, ¬ G.Adj p x := by
    intro x hx ha
    obtain ⟨hxi,hxk⟩ := mem_sdiff.mp hx
    rw [hk] at hxk
    exact hxk (mem_filter.mpr ⟨hxi,ha⟩)
  have hL : Sparse G L := by
    intro x hx y hy
    rcases mem_insert.mp hx with rfl|hxs
    · rcases mem_insert.mp hy with rfl|hys
      · exact G.loopless.irrefl _
      · exact hno y hys
    · rcases mem_insert.mp hy with rfl|hys
      · exact fun ha => hno x hxs ha.symm
      · exact hi x (mem_sdiff.mp hxs).1 y (mem_sdiff.mp hys).1
  obtain ⟨J, hlj, _, hj, hd⟩ := extend univ L (subset_univ _) hL
  have hpL : p ∈ L := mem_insert_self _ _
  refine ⟨J, J \ L, hj, fun v => hd v (mem_univ _), ?_, hlj hpL,
    (subset_insert p _).trans hlj, sdiff_subset, disjoint_left.mpr ?_, ?_⟩
  · have hki : K ⊆ I := by rw [hk]; exact filter_subset _ _
    have hcard := card_sdiff_add_card_eq_card hki
    have hpn : p ∉ I \ K := fun hx => hp (mem_sdiff.mp hx).1
    have hsize : L.card = (I \ K).card + 1 := card_insert_of_notMem hpn
    have hdiff := card_sdiff_add_card_eq_card hlj
    omega
  · intro v hvi hvz
    obtain ⟨hvj, hvL⟩ := mem_sdiff.mp hvz
    have hvk : v ∉ K := by
      rw [hk]
      exact fun h' => hj p (hlj hpL) v hvj (mem_filter.mp h').2
    exact hvL (mem_insert_of_mem (mem_sdiff.mpr ⟨hvi,hvk⟩))
  · exact fun h' => (mem_sdiff.mp h').2 hpL

lemma sw_from_degree [Fintype V] [DecidableRel G.Adj]
    (S : Finset V) (hne : S.Nonempty) (k : ℕ)
    (hd : ∀ v ∈ S, k + (S.filter (G.Adj v)).card ≤ S.card + 1) :
    k ≤ sSup (swSizes G) + 2 := by
  have bounded : BddAbove (swSizes G) := by
    refine ⟨Fintype.card V, ?_⟩
    rintro m ⟨T, ⟨v,hv⟩, hm⟩
    exact (hm v hv).trans (card_le_univ _)
  have hm : k - 2 ∈ swSizes G := by
    refine ⟨S, hne, ?_⟩
    intro v hv
    have hcount := card_filter_add_card_filter_not (s := S) (fun u => u ≠ v ∧ ¬ G.Adj v u)
    have sub : S.filter (fun u => ¬(u ≠ v ∧ ¬ G.Adj v u)) ⊆ insert v (S.filter (G.Adj v)) := by
      intro u hu
      obtain ⟨hus, hcond⟩ := mem_filter.mp hu
      by_cases he : u = v
      · exact mem_insert.mpr (Or.inl he)
      have ha : G.Adj v u := by
        by_contra hn
        exact hcond ⟨he,hn⟩
      exact mem_insert_of_mem (mem_filter.mpr ⟨hus,ha⟩)
    have hh := (card_le_card sub).trans (card_insert_le v _)
    have := hd v hv
    omega
  have := le_csSup bounded hm
  omega

lemma packing_bound [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
    (h : G.Connected) (P : Finset V) (hne : P.Nonempty) (pack : Packing G P) :
    sInf (domSizes G) + P.card ≤ sSup (swSizes G) + 2 := by
  obtain ⟨I, hi, hid, hip⟩ := first_set h P pack
  obtain ⟨p, hp, hm⟩ := P.exists_max_image (fun v => (I.filter (G.Adj v)).card) hne
  let K := I.filter (G.Adj p)
  have hpi : p ∉ I := fun h' => disjoint_left.mp hip h' hp
  obtain ⟨J,Z,hj,hjd,hcard,hpj,hij,hzj,hiz,hpz⟩ := swapped_set I hi p hpi K rfl
  have d₁ : sInf (domSizes G) ≤ I.card := Nat.sInf_le ⟨I,rfl,hi,hid⟩
  have d₂ : sInf (domSizes G) ≤ J.card := Nat.sInf_le ⟨J,rfl,hj,hjd⟩
  have z1 : ∀ z ∈ Z, ∀ w ∈ I, G.Adj z w → w ∈ K := by
    intro z hz w hw had
    by_contra hk
    exact hj z (hzj hz) w (hij (mem_sdiff.mpr ⟨hw,hk⟩)) had
  have z2 : ∀ q ∈ P, ∀ z ∈ Z, q ≠ z ∧ ¬ G.Adj q z := by
    intro q hq z hz
    by_cases he : p = q
    · subst q
      exact ⟨fun e => hpz (e.symm ▸ hz), hj p hpj z (hzj hz)⟩
    obtain ⟨w,hw,had⟩ := hid z (fun h' => disjoint_left.mp hiz h' hz)
    have hwk := z1 z hz w hw had
    have hx : G.Adj p w := (mem_filter.mp hwk).2
    have hn : ¬ (q = z ∨ G.Adj q z) :=
      fun h' => (pack p hp q hq he w z (Or.inr hx) h').2 had.symm
    exact ⟨fun e => hn (Or.inl e), fun e => hn (Or.inr e)⟩
  let S := (I ∪ P) ∪ Z
  have hu : Disjoint (I ∪ P) Z := by
    apply Finset.disjoint_left.mpr
    intro x hx hz
    rcases mem_union.mp hx with hxi|hxp
    · exact disjoint_left.mp hiz hxi hz
    exact (z2 x hxp x hz).1 rfl
  have hsize : S.card = I.card + P.card + Z.card := by
    unfold S
    rw [card_union_of_disjoint hu, card_union_of_disjoint hip]
  have hsn : S.Nonempty := ⟨p, mem_union_left _ (mem_union_right _ hp)⟩
  apply sw_from_degree S hsn
  intro v hv
  rcases mem_union.mp hv with h₀|hvz
  · rcases mem_union.mp h₀ with hvi|hvp
    · have hsub : S.filter (G.Adj v) ⊆ P.filter (G.Adj v) ∪ Z := by
        intro u hu'
        obtain ⟨hus, had⟩ := mem_filter.mp hu'
        rcases mem_union.mp hus with huip|huz
        · rcases mem_union.mp huip with hui|hup
          · exact (hi v hvi u hui had).elim
          exact mem_union_left _ (mem_filter.mpr ⟨hup,had⟩)
        exact mem_union_right _ huz
      have hone : (P.filter (G.Adj v)).card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        obtain ⟨hxp, hxv⟩ := mem_filter.mp hx
        obtain ⟨hyp, hyv⟩ := mem_filter.mp hy
        by_contra hxy
        exact (pack x hxp y hyp hxy v v (Or.inr hxv.symm) (Or.inr hyv.symm)).1 rfl
      have := (card_le_card hsub).trans (card_union_le _ _)
      omega
    · have hsub : S.filter (G.Adj v) ⊆ I.filter (G.Adj v) := by
        intro u hu'
        obtain ⟨hus, had⟩ := mem_filter.mp hu'
        rcases mem_union.mp hus with huip|huz
        · rcases mem_union.mp huip with hui|hup
          · exact mem_filter.mpr ⟨hui,had⟩
          exact ((pack v hvp u hup had.ne v u (Or.inl rfl) (Or.inl rfl)).2 had).elim
        exact ((z2 v hvp u huz).2 had).elim
      have hh : (S.filter (G.Adj v)).card ≤ K.card := (card_le_card hsub).trans (hm v hvp)
      omega
  · have hsub : S.filter (G.Adj v) ⊆ K := by
      intro u hu'
      obtain ⟨hus, had⟩ := mem_filter.mp hu'
      rcases mem_union.mp hus with huip|huz
      · rcases mem_union.mp huip with hui|hup
        · exact z1 v hvz u hui had
        exact ((z2 u hup v hvz).2 had.symm).elim
      exact (hj v (hzj hvz) u (hzj huz) had).elim
    have := card_le_card hsub
    omega

end Wall434

theorem Conjectures.WrittenOnTheWall.PeripheralComponentsDegeneracy : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card V → 
      let ι := sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧
        (∀ v ∈ D, ∀ w ∈ D, ¬ G.Adj v w) ∧
        ∀ v : V, v ∉ D → ∃ w ∈ D, G.Adj v w}
      let W := sSup {k : ℕ | ∃ S : Finset V, S.Nonempty ∧
        ∀ v ∈ S, k ≤ (S.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)).card}
      let U := {v : V | G.eccent v = G.ediam ∨ ∃ u : V, G.eccent u = G.ediam ∧ G.Adj u v}
      ι + Nat.card (G.induce U).ConnectedComponent ≤ W + 2) := by
  intro V fV dV G dG h hn
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let U := {v : V | G.eccent v = G.ediam ∨ ∃ u : V, G.eccent u = G.ediam ∧ G.Adj u v}
  obtain ⟨P,hP,hcard,pack⟩ := Wall434.representatives G U (fun _ => Iff.rfl)
  have result := Wall434.packing_bound h P hP pack
  rw [hcard] at result
  exact result


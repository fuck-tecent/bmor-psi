import Conjectures.WrittenOnTheWall.EvenShellTraceability.Source005
import Mathlib.Data.List.GetD

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/
universe u
open Graph189Conditions

section
section
namespace Graph189CutCore
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
noncomputable def evenCard (G : SimpleGraph V) (v : V) : ℕ :=
  (Finset.univ.filter fun y => Even (G.dist v y)).card
noncomputable def sortedDegrees (G : SimpleGraph V) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : V => G.degree v).sort (· ≤ ·)
noncomputable def secondDegree (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (sortedDegrees G).getD 1 0
structure Side (G : SimpleGraph V) (c : V) (S : Finset V) : Prop where
  nonempty : S.Nonempty
  outside : c ∉ S
  exit_eq : ∀ {u v}, u ∈ S → G.Adj u v → v ∉ S → v = c
omit [Fintype V] [DecidableEq V] in
theorem Side.contact {c : V} {S : Finset V} (h : Side G c S) (hc : G.Connected) :
    ∃ x ∈ S, G.Adj x c := by
  obtain ⟨w,hw⟩ := h.nonempty
  obtain ⟨P⟩ := hc w c
  obtain ⟨d, _, hin, hout⟩ := P.exists_boundary_dart (S : Set V) hw h.outside
  exact ⟨d.fst,hin,h.exit_eq hin d.adj hout ▸ d.adj⟩
omit [Fintype V] in
theorem Side.dist_add {c x y : V} {S : Finset V} (h : Side G c S)
    (hc : G.Connected) (hx : x ∈ S) (hy : y ∉ S) :
    G.dist x y = G.dist x c + G.dist c y := by
  obtain ⟨P,hP⟩ := hc.exists_walk_length_eq_dist x y
  obtain ⟨d, hd, hin, hout⟩ := P.exists_boundary_dart (S : Set V) hx hy
  have hm : c ∈ P.support := h.exit_eq hin d.adj hout ▸ P.dart_snd_mem_support_of_mem_darts hd
  have hsum := congrArg Walk.length (P.take_spec hm)
  rw [Walk.length_append, hP] at hsum
  exact le_antisymm hc.dist_triangle (by
    have := G.dist_le (P.takeUntil c hm)
    have := G.dist_le (P.dropUntil c hm)
    omega)
theorem Side.parity_bound {c : V} {S : Finset V} (h : Side G c S)
    (hc : G.Connected) {k : ℕ} (hσ : ∀ v, evenCard G v ≤ 1 + k) :
    Sᶜ.card + (S.filter (fun y => Even (G.dist c y))).card + 1 ≤ 2*k+2 := by
  classical
  obtain ⟨x,hx,hxc⟩ := h.contact hc
  let E (v : V) := univ.filter (fun y => Even (G.dist v y))
  let A := S.filter (fun y => Even (G.dist c y))
  have hxA : x ∉ A := by simp [A,dist_eq_one_iff_adj.mpr hxc.symm]
  have hdis : Disjoint (insert x A) Sᶜ := by
    apply Finset.disjoint_left.mpr
    intro y hy hys
    have h' : y ∈ S := by
      rcases mem_insert.mp hy with rfl | hh
      · exact hx
      · exact (mem_filter.mp hh).1
    exact (mem_compl.mp hys) h'
  have hin : insert x A ∪ Sᶜ ⊆ E c ∪ E x := by
    intro y hy
    rcases mem_union.mp hy with hm | hm
    · rcases mem_insert.mp hm with rfl | ha
      · exact mem_union_right _ (by simp [E])
      · exact mem_union_left _ (by simpa [E] using (mem_filter.mp ha).2)
    · have hd := h.dist_add hc hx (mem_compl.mp hm)
      rw [dist_eq_one_iff_adj.mpr hxc] at hd
      simp only [E, mem_union, mem_filter, mem_univ, true_and, Nat.even_iff]
      omega
  have hu := (card_le_card hin).trans (card_union_le (E c) (E x))
  rw [card_union_of_disjoint hdis, card_insert_of_notMem hxA] at hu
  have h1 : (E c).card ≤ 1+k := hσ c
  have h2 : (E x).card ≤ 1+k := hσ x
  change Sᶜ.card + A.card + 1 ≤ 2*k+2
  omega
theorem Side.card_bounds [DecidableRel G.Adj] {c : V} {S : Finset V} (h : Side G c S)
    (hc : G.Connected) {k : ℕ} (hσ : ∀ v, evenCard G v ≤ 1+k)
    (horder : 2*k+3 ≤ Fintype.card V)
    (hpair : ∀ x y : V, x ≠ y → k ≤ G.degree x ∨ k ≤ G.degree y) :
    2 ≤ S.card ∧ k ≤ S.card ∧ Sᶜ.card ≤ 2*k+1 := by
  classical
  have hb := h.parity_bound hc hσ
  have hcs := card_add_card_compl S
  have h2 : 1 < S.card := by omega
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp h2
  have deg (v : V) (hv : v ∈ S) : G.degree v ≤ S.card := by
    have hin : G.neighborFinset v ⊆ insert c (S.erase v) := by
      intro w hw
      have he : G.Adj v w := by simpa using hw
      by_cases h' : w ∈ S
      · exact mem_insert_of_mem (mem_erase.mpr ⟨he.ne.symm,h'⟩)
      · exact mem_insert.mpr (Or.inl (h.exit_eq hv he h'))
    have hh := card_le_card hin
    rw [card_neighborFinset_eq_degree, card_insert_of_notMem (by
      exact fun hm => h.outside (mem_of_mem_erase hm)), card_erase_of_mem hv] at hh
    omega
  exact ⟨by omega, (hpair x y hne).elim (·.trans (deg x hx)) (·.trans (deg y hy)), by omega⟩
omit [Fintype V] [DecidableEq V] in
theorem Side.exists_distance_two {c : V} {S : Finset V} (h : Side G c S)
    (hc : G.Connected) {v : V} (hv : v ∈ S) (hn : ¬ G.Adj c v) :
    ∃ u ∈ S, G.dist c u = 2 := by
  classical
  obtain ⟨P⟩ := hc v c
  let far : Set V := {u | u ∈ S ∧ ¬ G.Adj c u}
  have hnot : c ∉ far := fun hm => h.outside hm.1
  obtain ⟨d,_,hin,hout⟩ := P.exists_boundary_dart far ⟨hv, hn⟩ hnot
  have hnear : G.Adj c d.snd := by
    by_contra hh
    have h' : d.snd ∉ S := fun hs => hout ⟨hs,hh⟩
    have heq := h.exit_eq hin.1 d.adj h'
    exact hin.2 (heq ▸ d.adj.symm)
  let Q : G.Walk c d.fst := .cons hnear (.cons d.adj.symm .nil)
  have hle : G.dist c d.fst ≤ 2 := G.dist_le Q
  have hlt := hc.one_lt_dist_of_ne_of_not_adj
    (show c ≠ d.fst from fun he => h.outside (he ▸ hin.1)) hin.2
  exact ⟨d.fst, hin.1, by omega⟩
theorem Side.full_contact_of_two_other_sides {c : V} {S T U : Finset V}
    (hS : Side G c S) (hT : Side G c T) (hU : Side G c U)
    (hST : Disjoint S T) (hSU : Disjoint S U) (hTU : Disjoint T U)
    (hc : G.Connected) {k : ℕ} (hσ : ∀ v, evenCard G v ≤ 1+k)
    (ht : k ≤ T.card) (hu : k ≤ U.card) :
    ∀ x ∈ S, G.Adj c x := by
  classical
  have hdis : c ∉ T ∪ U := fun hm => (mem_union.mp hm).elim hT.outside hU.outside
  have hin : insert c (T ∪ U) ⊆ Sᶜ := by
    intro v hv
    apply mem_compl.mpr
    rcases mem_insert.mp hv with rfl | hv
    · exact hS.outside
    · rcases mem_union.mp hv with ht | hu
      · exact fun hs => Finset.disjoint_left.mp hST hs ht
      · exact fun hs => Finset.disjoint_left.mp hSU hs hu
  have hcs := card_le_card hin
  rw [card_insert_of_notMem hdis,card_union_of_disjoint hTU] at hcs
  have hb := hS.parity_bound hc hσ
  intro x hx
  by_contra hn
  obtain ⟨y,hy,hy2⟩ := hS.exists_distance_two hc hx hn
  have hp : 0 < (S.filter (fun y => Even (G.dist c y))).card :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,by simp [hy2]⟩⟩
  omega
theorem no_three_sides [DecidableRel G.Adj] {c : V} {S T U : Finset V}
    (hS : Side G c S) (hT : Side G c T) (hU : Side G c U)
    (hST : Disjoint S T) (hSU : Disjoint S U) (hTU : Disjoint T U)
    (hc : G.Connected) {k : ℕ} (hσ : ∀ v, evenCard G v ≤ 1+k)
    (horder : 2*k+3 ≤ Fintype.card V)
    (hpair : ∀ x y : V, x ≠ y → k ≤ G.degree x ∨ k ≤ G.degree y) : False := by
  classical
  obtain ⟨hs,hs',_⟩ := hS.card_bounds hc hσ horder hpair
  obtain ⟨ht,ht',_⟩ := hT.card_bounds hc hσ horder hpair
  obtain ⟨hu,hu',_⟩ := hU.card_bounds hc hσ horder hpair
  obtain ⟨x,hx,hxc⟩ := hS.contact hc
  have hadjT := hT.full_contact_of_two_other_sides hS hU hST.symm hTU hSU hc hσ hs' hu'
  have hadjU := hU.full_contact_of_two_other_sides hS hT hSU.symm hTU.symm hST hc hσ hs' ht'
  have hxa : x ∉ T ∪ U := fun hm => (mem_union.mp hm).elim
    (Finset.disjoint_left.mp hST hx) (Finset.disjoint_left.mp hSU hx)
  have hsub : insert x (T ∪ U) ⊆ univ.filter (fun y => Even (G.dist x y)) := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · simp
    · rcases mem_union.mp hy with h | h
      · have hd := hS.dist_add hc hx (fun hs => Finset.disjoint_left.mp hST hs h)
        simp [hd,dist_eq_one_iff_adj.mpr hxc,dist_eq_one_iff_adj.mpr (hadjT y h)]
      · have hd := hS.dist_add hc hx (fun hs => Finset.disjoint_left.mp hSU hs h)
        simp [hd,dist_eq_one_iff_adj.mpr hxc,dist_eq_one_iff_adj.mpr (hadjU y h)]
  have hb : (insert x (T ∪ U)).card ≤ 1+k := (card_le_card hsub).trans (hσ x)
  rw [card_insert_of_notMem hxa,card_union_of_disjoint hTU] at hb
  omega
noncomputable def componentVertices (c : V)
    (C : (G.induce {v | v ≠ c}).ConnectedComponent) : Finset V := by
  classical
  exact univ.filter (fun x => ∃ h : x ≠ c, (G.induce {v | v ≠ c}).connectedComponentMk ⟨x,h⟩ = C)
theorem mem_componentVertices {c x : V}
    {C : (G.induce {v | v ≠ c}).ConnectedComponent} :
    x ∈ componentVertices c C ↔
      ∃ h : x ≠ c, (G.induce {v | v ≠ c}).connectedComponentMk ⟨x,h⟩ = C := by
  classical
  simp [componentVertices]
theorem componentVertices_side (c : V) (C : (G.induce {v | v ≠ c}).ConnectedComponent) :
    Side G c (componentVertices c C) := by
  classical
  constructor
  · obtain ⟨x,hx⟩ := (Quot.mk_surjective C)
    exact ⟨x.val, mem_componentVertices.mpr ⟨x.property,hx⟩⟩
  · intro h
    obtain ⟨hn,_⟩ := mem_componentVertices.mp h
    exact hn rfl
  · intro u v hu hadj hv
    by_contra hne
    obtain ⟨huc,hC⟩ := mem_componentVertices.mp hu
    have h' : (G.induce {v | v ≠ c}).Adj ⟨u,huc⟩ ⟨v,hne⟩ := hadj
    exact hv (mem_componentVertices.mpr
      ⟨hne,(ConnectedComponent.connectedComponentMk_eq_of_adj h').symm.trans hC⟩)
theorem componentVertices_disjoint {c : V}
    {A B : (G.induce {v | v ≠ c}).ConnectedComponent} (hne : A ≠ B) :
    Disjoint (componentVertices c A) (componentVertices c B) := by
  refine Finset.disjoint_left.mpr ?_
  intro v hA hB
  obtain ⟨_,ha⟩ := mem_componentVertices.mp hA
  obtain ⟨_,hb⟩ := mem_componentVertices.mp hB
  exact hne (ha.symm.trans hb)
theorem components_after_deleting_le_two [DecidableRel G.Adj]
    (hc : G.Connected) {k : ℕ} (hσ : ∀ v, evenCard G v ≤ 1+k)
    (horder : 2*k+3 ≤ Fintype.card V)
    (hpair : ∀ x y : V, x ≠ y → k ≤ G.degree x ∨ k ≤ G.degree y) (c : V) :
    Nat.card (G.induce {v | v ≠ c}).ConnectedComponent ≤ 2 := by
  classical
  let _ := Fintype.ofFinite (G.induce {v | v ≠ c}).ConnectedComponent
  rw [Nat.card_eq_fintype_card]
  by_contra! h
  obtain ⟨A,B,C,hAB,hAC,hBC⟩ := Fintype.two_lt_card_iff.mp h
  exact no_three_sides (componentVertices_side c A) (componentVertices_side c B)
    (componentVertices_side c C) (componentVertices_disjoint hAB)
    (componentVertices_disjoint hAC) (componentVertices_disjoint hBC) hc hσ horder hpair
omit [DecidableEq V] in
lemma degree_pair [DecidableRel G.Adj] [Nontrivial V] (x y : V) (hne : x ≠ y) :
    secondDegree G ≤ G.degree x ∨ secondDegree G ≤ G.degree y := by
  classical
  let ds := sortedDegrees G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, sortedDegrees] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := V))
  obtain ⟨a,b,l,heq⟩ : ∃ a b l, ds = a :: b :: l := by
    cases h : ds with
    | nil => simp [h] at hlen
    | cons a tail =>
      cases hh : tail with
      | nil => simp [h, hh] at hlen
      | cons b l => exact ⟨a,b,l,rfl⟩
  have hs : ds.Pairwise (· ≤ ·) := by simp [ds, sortedDegrees]
  rw [heq] at hs
  have hlow : ∀ t ∈ l, b ≤ t := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1
  have hnil : l.filter (fun t => decide (t < b)) = [] := by
    simpa [List.filter_eq_nil_iff] using hlow
  have hct : (ds.filter (fun t => decide (t < b))).length ≤ 1 := by
    rw [heq]
    by_cases h : a < b <;> simp [h,hnil]
  have hcoeds : (↑ds : Multiset ℕ) = Finset.univ.val.map (fun v : V => G.degree v) := by
    simp [ds, sortedDegrees]
  let low := Finset.univ.filter (fun v : V => G.degree v < b)
  have hl : low.card ≤ 1 := by
    change (Multiset.filter (fun t => G.degree t < b) Finset.univ.val).card ≤ 1
    have hct' : (Multiset.filter (fun t => t < b) (↑ds : Multiset ℕ)).card ≤ 1 := hct
    rw [hcoeds, Multiset.filter_map, Multiset.card_map] at hct'
    exact hct'
  have hb : secondDegree G = b := by
    change ds.getD 1 0 = b
    simp [heq]
  rw [hb]
  by_contra! h
  exact hne (Finset.card_le_one.mp hl x (by simpa [low] using h.1) y (by simpa [low] using h.2))
theorem components_after_cut_eq_two [DecidableRel G.Adj] [Nontrivial V]
    (hc : G.Connected) (hσ : ∀ v, evenCard G v ≤ 1 + (secondDegree G))
    (horder : 2 * (secondDegree G) + 3 ≤ Fintype.card V) {c : V}
    (hcut : ¬ (G.induce {v | v ≠ c}).Connected) :
    Nat.card (G.induce {v | v ≠ c}).ConnectedComponent = 2 := by
  classical
  have hub := components_after_deleting_le_two hc hσ horder (degree_pair (G := G)) c
  apply le_antisymm hub
  by_contra! h
  let _ := Fintype.ofFinite (G.induce {v | v ≠ c}).ConnectedComponent
  rw [Nat.card_eq_fintype_card] at h
  have _ : Subsingleton (G.induce {v | v ≠ c}).ConnectedComponent :=
    Fintype.card_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨w,hw⟩ := exists_ne c
  exact hcut { preconnected := fun u v => ConnectedComponent.exact (Subsingleton.elim _ _)
               nonempty := ⟨⟨w,hw⟩⟩ }
end Graph189CutCore
end
end

section
section
namespace Graph189CutInterface
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
theorem components_after_cut_eq_two (hc : G.Connected)
    (hσ : EvenBound G)
    (horder : 2 * G.secondSmallestDegree + 3 ≤ Fintype.card V) {c : V}
    (hcut : ¬ (G.induce {v | v ≠ c}).Connected) :
    Nat.card (G.induce {v | v ≠ c}).ConnectedComponent = 2 :=
  Graph189CutCore.components_after_cut_eq_two hc hσ horder hcut
end Graph189CutInterface
end
end

section
section
namespace Graph189CutExtract
open SimpleGraph Graph189CutCore
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem componentVertices_connected (c : V)
    (C : (G.induce {v | v ≠ c}).ConnectedComponent) :
    (G.induce (componentVertices c C : Set V)).Connected := by
  classical
  let φ : C.toSimpleGraph →g G.induce (componentVertices c C : Set V) :=
    { toFun := fun z => ⟨z.val.val, mem_componentVertices.mpr ⟨z.val.property,z.property⟩⟩
      map_rel' := fun h => h }
  have hsurj : Function.Surjective φ := by
    intro z
    obtain ⟨hn,hC⟩ := mem_componentVertices.mp z.property
    exact ⟨⟨⟨z.val,hn⟩,hC⟩, Subtype.ext rfl⟩
  exact Connected.map φ hsurj C.connected_toSimpleGraph
theorem two_connected_sides (c : V)
    (htwo : Nat.card (G.induce {v | v ≠ c}).ConnectedComponent = 2) :
    ∃ A B : Finset V, Side G c A ∧ Side G c B ∧ Disjoint A B ∧
      (∀ x, x = c ∨ x ∈ A ∨ x ∈ B) ∧
      (G.induce (A : Set V)).Connected ∧ (G.induce (B : Set V)).Connected := by
  classical
  let H := G.induce {v | v ≠ c}
  let _ := Fintype.ofFinite H.ConnectedComponent
  have hcard : Fintype.card H.ConnectedComponent = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact htwo
  let e : H.ConnectedComponent ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let C := e.symm 0
  let D := e.symm 1
  have hne : C ≠ D := fun eq => (by decide : (0 : Fin 2) ≠ 1) (e.symm.injective eq)
  refine ⟨componentVertices c C, componentVertices c D,
    componentVertices_side c C, componentVertices_side c D, componentVertices_disjoint hne,
    ?_, componentVertices_connected c C, componentVertices_connected c D⟩
  intro x
  by_cases hx : x = c
  · exact Or.inl hx
  · let t := H.connectedComponentMk ⟨x,hx⟩
    have alt : e t = 0 ∨ e t = 1 := by
      have lim := (e t).isLt
      rcases (by omega : (e t).val = 0 ∨ (e t).val = 1) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases alt with h | h
    · exact Or.inr (Or.inl (mem_componentVertices.mpr ⟨hx, (e.eq_symm_apply).mpr h⟩))
    · exact Or.inr (Or.inr (mem_componentVertices.mpr ⟨hx, (e.eq_symm_apply).mpr h⟩))
end Graph189CutExtract
end
end

section
section
namespace Graph189CutMiddle
open SimpleGraph Finset Graph189CutCore
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
omit [Fintype V] [DecidableEq V] in
theorem all_contacts_of_empty_even {c : V} {S : Finset V}
    (h : Side G c S) (hc : G.Connected)
    (ha : (S.filter (fun x => Even (G.dist c x))).card = 0) :
    ∀ x ∈ S, G.Adj c x := by
  intro x hx
  by_contra hn
  obtain ⟨y,hy,hd⟩ := h.exists_distance_two hc hx hn
  have hh : (S.filter (fun x => Even (G.dist c x))).Nonempty :=
    ⟨y,mem_filter.mpr ⟨hy,by simp [hd]⟩⟩
  have := card_pos.mpr hh
  omega
end Graph189CutMiddle
end
end

section
section
namespace Graph189CutExtreme
open SimpleGraph Finset Graph189CutCore
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
theorem alternating_chain (left right : Finset V) (z : V)
    (hcard : left.card = right.card)
    (hdisj : ∀ x ∈ left, x ∉ right)
    (hzl : z ∉ left) (hzr : z ∉ right)
    (hcross : ∀ y ∈ right, ∀ x ∈ left, G.Adj y x)
    (hstart : left.Nonempty → ∃ x ∈ left, G.Adj z x) :
    ∃ L : List V, L.head? = some z ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ b, b ∈ L ↔ b = z ∨ b ∈ left ∨ b ∈ right := by
  by_cases hn : left.Nonempty
  · obtain ⟨x,hxl,hzx⟩ := hstart hn
    have hright : right.Nonempty := Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr hn)
    obtain ⟨y,hyr⟩ := hright
    have hyl : y ∉ left := fun hy => hdisj y hy hyr
    have hyx : G.Adj y x := hcross y hyr x hxl
    have hc' : (left.erase x).card = (right.erase y).card := by
      rw [Finset.card_erase_of_mem hxl, Finset.card_erase_of_mem hyr, hcard]
    obtain ⟨L,hhead,hnodup,hchain,hcover⟩ :=
      alternating_chain (left.erase x) (right.erase y) y hc'
        (fun b hb hr => hdisj b (Finset.mem_of_mem_erase hb) (Finset.mem_of_mem_erase hr))
        (fun he => hyl (Finset.mem_of_mem_erase he)) (Finset.notMem_erase _ _)
        (fun b hb a ha => hcross b (Finset.mem_of_mem_erase hb) a (Finset.mem_of_mem_erase ha))
        (fun hempty => let ⟨a,ha⟩ := hempty
                       ⟨a,ha,hcross y hyr a (Finset.mem_of_mem_erase ha)⟩)
    have hxy : x ≠ y := fun e => hyl (e ▸ hxl)
    have hxright := hdisj x hxl
    have hxnot : x ∉ L := by
      rw [hcover]
      simp [hxy, hxright]
    have hzxne : z ≠ x := fun e => hzl (e.symm ▸ hxl)
    have hzyne : z ≠ y := fun e => hzr (e.symm ▸ hyr)
    have hznot : z ∉ L := by rw [hcover]; simp [hzyne, hzl, hzr]
    have hchain' : (x :: L).IsChain G.Adj := hchain.cons (by simpa [hhead] using hyx.symm)
    refine ⟨z :: x :: L, rfl, ?_, hchain'.cons (by simpa using hzx), ?_⟩
    · simp [hzxne, hznot, hxnot, hnodup]
    · intro b
      simp only [List.mem_cons, hcover, Finset.mem_erase]
      by_cases qx : b = x <;> by_cases qy : b = y <;> simp_all
  · have el : left = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have er : right = ∅ := Finset.card_eq_zero.mp (by simpa [el] using hcard.symm)
    subst left
    subst right
    exact ⟨[z],rfl,by simp,by simp,by simp⟩
termination_by left.card
decreasing_by rw [Finset.card_erase_of_mem hxl]; have hpos := Finset.card_pos.mpr hn; omega
omit [DecidableEq V] in
theorem dist_two_of_two_edges (hc : G.Connected) {a b x : V}
    (hab : G.Adj a b) (hbx : G.Adj b x) (hne : a ≠ x) (hn : ¬ G.Adj a x) :
    G.dist a x = 2 := by
  have hlt := hc.one_lt_dist_of_ne_of_not_adj hne hn
  have hle : G.dist a x ≤ 2 := G.dist_le (.cons hab (.cons hbx .nil))
  omega
omit [DecidableEq V] in
theorem contact_universal (hc : G.Connected) {A : Finset V}
    (ha : (G.induce (A : Set V)).Connected) {x : V} (hx : x ∈ A)
    (hn : ∀ y ∈ A, G.dist x y ≠ 2) {v : V} (hv : v ∈ A) (hnv : x ≠ v) :
    G.Adj x v := by
  by_contra hvn
  let F : Set (A : Set V) := {w | x ≠ w.val ∧ ¬ G.Adj x w.val}
  obtain ⟨P⟩ := ha (⟨v,hv⟩ : (A : Set V)) ⟨x,hx⟩
  have notx : (⟨x,hx⟩ : (A : Set V)) ∉ F := fun h => h.1 rfl
  obtain ⟨b,_,hi,ho⟩ := P.exists_boundary_dart F ⟨hnv,hvn⟩ notx
  have he : G.Adj b.fst.val b.snd.val := b.adj
  have hnext : G.Adj x b.snd.val := by
    by_contra h
    by_cases hh : x = b.snd.val
    · exact hi.2 (hh ▸ he.symm)
    · exact ho ⟨hh,h⟩
  exact hn b.fst.val b.fst.property (dist_two_of_two_edges hc hnext he.symm hi.1 hi.2)
variable [Fintype V] [DecidableRel G.Adj]
theorem rooted_at_two_k {k : ℕ} (hc : G.Connected)
    (hσ : ∀ v, evenCard G v ≤ 1+k) {c : V} {A B : Finset V}
    (hA : Side G c A) (hB : Side G c B) (hAB : Disjoint A B)
    (hconn : (G.induce (A : Set V)).Connected) (hsize : A.card = 2*k)
    (hb : k ≤ B.card) :
    ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ x, x ∈ L ↔ x = c ∨ x ∈ A := by
  classical
  have pb := hB.parity_bound hc hσ
  have hsub : insert c A ⊆ Bᶜ := by
    intro x hx
    apply mem_compl.mpr
    rcases mem_insert.mp hx with rfl | hx
    · exact hB.outside
    · exact Finset.disjoint_left.mp hAB hx
  have hcount := card_le_card hsub
  rw [card_insert_of_notMem hA.outside] at hcount
  have hBcontact : ∀ x ∈ B, G.Adj c x :=
    Graph189CutMiddle.all_contacts_of_empty_even hB hc (by omega)
  have hfull {x : V} (hx : x ∈ A) (hcx : G.Adj c x) {v : V} (hv : v ∈ A)
      (hne : x ≠ v) : G.Adj x v := by
    apply contact_universal hc hconn hx _ hv hne
    intro y hy hdy
    have hxb := Finset.disjoint_left.mp hAB hx
    have hyb := Finset.disjoint_left.mp hAB hy
    have hxy : x ≠ y := by rintro rfl; simp at hdy
    have hs : insert y (insert x B) ⊆ univ.filter (fun z => Even (G.dist x z)) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · simp [hdy]
      rcases mem_insert.mp hz with rfl | hz
      · simp
      · have hd := hA.dist_add hc hx (fun h => Finset.disjoint_left.mp hAB h hz)
        simp [hd,dist_eq_one_iff_adj.mpr hcx.symm,dist_eq_one_iff_adj.mpr (hBcontact z hz)]
    have cap := (card_le_card hs).trans (hσ x)
    rw [card_insert_of_notMem (by simp [hxy.symm,hyb]),card_insert_of_notMem hxb] at cap
    omega
  let P := A.filter (G.Adj c ·)
  let Q := A \ P
  have hPA : P ⊆ A := filter_subset _ _
  obtain ⟨a,ha,hac⟩ := hA.contact hc
  have hQsub : insert c Q ⊆ univ.filter (fun y => Even (G.dist c y)) := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · simp
    · obtain ⟨hyA,hyP⟩ := mem_sdiff.mp hy
      have hcy : ¬ G.Adj c y := fun he => hyP (mem_filter.mpr ⟨hyA,he⟩)
      have hay : a ≠ y := fun e => hcy (e ▸ hac.symm)
      have hdy := dist_two_of_two_edges hc hac.symm (hfull ha hac.symm hyA hay)
        (fun e => hA.outside (e ▸ hyA)) hcy
      simp [hdy]
  have hq := (card_le_card hQsub).trans (hσ c)
  rw [card_insert_of_notMem (fun h => hA.outside (mem_sdiff.mp h).1)] at hq
  have hsum : Q.card + P.card = A.card := card_sdiff_add_card_eq_card hPA
  change Q.card + 1 ≤ 1+k at hq
  rw [hsize] at hsum
  obtain ⟨T,hTP,hT⟩ := exists_subset_card_eq (s := P) (n := k) (by omega)
  have hTA := hTP.trans hPA
  have hTR := card_sdiff_add_card_eq_card hTA
  rw [hT,hsize] at hTR
  obtain ⟨L,hl,hn,hch,hcov⟩ := alternating_chain (G:=G) T (A \ T) c
    (by omega) (fun x hx hy => (mem_sdiff.mp hy).2 hx)
    (fun h => hA.outside (hTA h)) (fun h => hA.outside (mem_sdiff.mp h).1)
    (fun y hy x hx => (hfull (hTA hx) (mem_filter.mp (hTP hx)).2 (mem_sdiff.mp hy).1
      (fun e => (mem_sdiff.mp hy).2 (e ▸ hx))).symm)
    (fun ⟨x,hx⟩ => ⟨x,hx,(mem_filter.mp (hTP hx)).2⟩)
  refine ⟨L,hl,hn,hch,?_⟩
  intro z
  rw [hcov]
  simp only [mem_sdiff]
  have hz : z ∈ T → z ∈ A := fun h => hTA h
  tauto
end Graph189CutExtreme
end
end

section
section
namespace Graph189CutBounds
open SimpleGraph Finset Graph189CutCore
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem two_le_degree [DecidableRel G.Adj] [Nontrivial V] (hc : G.Connected)
    {k : ℕ} (hσ : ∀ v, evenCard G v ≤ 1+k) (horder : 2*k+3 ≤ Fintype.card V)
    (v : V) : 2 ≤ G.degree v := by
  classical
  obtain ⟨a,hva⟩ := hc.preconnected.exists_adj_of_nontrivial v
  have hp : 0 < (G.neighborFinset v).card := card_pos.mpr ⟨a,by simpa using hva⟩
  by_contra! hn
  rw [← card_neighborFinset_eq_degree] at hn
  obtain ⟨c,hN⟩ := card_eq_one.mp (show (G.neighborFinset v).card = 1 by omega)
  have hadj (u : V) : G.Adj v u ↔ u = c := by
    rw [← mem_neighborFinset, hN, mem_singleton]
  have hvc := (hadj c).mpr rfl
  have S : Side G c ({v} : Finset V) := by
    refine ⟨singleton_nonempty _,by simpa using hvc.ne.symm,?_⟩
    intro x y hx he _
    have hx' : x = v := mem_singleton.mp hx
    exact (hadj _).mp (hx' ▸ he)
  have hh := S.parity_bound hc hσ
  have hs := card_add_card_compl ({v} : Finset V)
  rw [card_singleton] at hs
  omega
theorem side_card_le_two_k {k : ℕ} (hc : G.Connected)
    (hσ : ∀ v, evenCard G v ≤ 1+k) {c : V} {A B : Finset V}
    (hA : Side G c A) (hB : Side G c B) (hAB : Disjoint A B) : A.card ≤ 2*k := by
  have hs : insert c A ⊆ Bᶜ := by
    intro y hy
    apply mem_compl.mpr
    rcases mem_insert.mp hy with rfl | hy
    · exact hB.outside
    · exact Finset.disjoint_left.mp hAB hy
  have hh := card_le_card hs
  rw [card_insert_of_notMem hA.outside] at hh
  have := hB.parity_bound hc hσ
  omega
end Graph189CutBounds
end
end

section
section
open SimpleGraph
namespace Graph189CutJoin
variable {V : Type*} {G : SimpleGraph V}
theorem walk_of_chain {a : V} {xs : List V} (h : (a :: xs).IsChain G.Adj) :
    ∃ b, ∃ w : G.Walk a b, w.support = a :: xs := by
  induction xs generalizing a with
  | nil => exact ⟨a, .nil, rfl⟩
  | cons x xs ih =>
    obtain ⟨e, ht⟩ := List.isChain_cons_cons.mp h
    obtain ⟨b, w, hw⟩ := ih ht
    exact ⟨b, .cons e w, by simp [hw]⟩
theorem hamiltonian_of_rooted_sides [DecidableEq V] {c : V} {A B : Finset V}
    (hdis : Disjoint A B) (hcover : ∀ x, x=c ∨ x∈A ∨ x∈B)
    (rootA : ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ x, x∈L ↔ x=c ∨ x∈A)
    (rootB : ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ x, x∈L ↔ x=c ∨ x∈B) :
    Traceable G := by
  obtain ⟨left, hlhead, hln, hlc, hlm⟩ := rootA
  obtain ⟨right, hrhead, hrn, hrc, hrm⟩ := rootB
  cases left with
  | nil => simp at hlhead
  | cons l ls =>
    simp only [List.head?_cons, Option.some.injEq] at hlhead
    subst l
    cases right with
    | nil => simp at hrhead
    | cons r rs =>
      simp only [List.head?_cons, Option.some.injEq] at hrhead
      subst r
      obtain ⟨a, p, hp⟩ := walk_of_chain hlc
      obtain ⟨b, q, hq⟩ := walk_of_chain hrc
      refine ⟨a, b, p.reverse.append q, ?_⟩
      intro x
      simp only [Walk.support_append, Walk.support_reverse, hp, hq, List.tail_cons,
        List.count_append, List.count_reverse]
      by_cases hx : x ∈ c :: ls
      · have hr : x ∉ rs := by
          intro hxr
          have hne : x ≠ c := fun he => (List.nodup_cons.mp hrn).1 (he ▸ hxr)
          have ha := (hlm x).mp hx
          have hb := (hrm x).mp (List.mem_cons_of_mem _ hxr)
          exact Finset.disjoint_left.mp hdis (ha.resolve_left hne) (hb.resolve_left hne)
        simp [List.count_eq_one_of_mem hln hx, List.count_eq_zero_of_not_mem hr]
      · have hne : x ≠ c := fun he => hx (he ▸ List.mem_cons_self)
        have hb : x∈B := ((hcover x).resolve_left hne).resolve_left
          (fun ha => hx ((hlm x).mpr (.inr ha)))
        have hxr : x ∈ rs := (List.mem_cons.mp ((hrm x).mpr (.inr hb))).resolve_left hne
        simp [List.count_eq_zero_of_not_mem hx, List.count_eq_one_of_mem
          (List.nodup_cons.mp hrn).2 hxr]
end Graph189CutJoin
end
end

section
section
namespace Graph189CutH1Assembly
open SimpleGraph Finset Graph189CutCore
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
theorem h1_of_small_rooted (hc : G.Connected)
    (hσ : EvenBound G)
    (horder : 2 * G.secondSmallestDegree + 3 ≤ Fintype.card V)
    (hcut : ∃ c : V, ¬ (G.induce {v | v ≠ c}).Connected)
    (small : ∀ {c : V} {A : Finset V}, Side G c A →
      A.card ≤ 2 * G.secondSmallestDegree - 1 →
      ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain G.Adj ∧
        ∀ x, x ∈ L ↔ x = c ∨ x ∈ A) :
    Traceable G := by
  classical
  obtain ⟨c,cc⟩ := hcut
  have htwo := Graph189CutInterface.components_after_cut_eq_two hc hσ horder cc
  obtain ⟨A,B,hA,hB,hAB,hcover,hconnA,hconnB⟩ := Graph189CutExtract.two_connected_sides c htwo
  have roots {S T : Finset V} (hs : Side G c S) (ht : Side G c T) (hd : Disjoint S T)
      (hconn : (G.induce (S : Set V)).Connected) :
      ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain G.Adj ∧
        ∀ x, x ∈ L ↔ x = c ∨ x ∈ S := by
    have hu := Graph189CutBounds.side_card_le_two_k hc hσ hs ht hd
    by_cases heq : S.card = 2 * G.secondSmallestDegree
    · have hlo := (ht.card_bounds hc hσ horder (Graph189CutCore.degree_pair (G := G))).2.1
      exact Graph189CutExtreme.rooted_at_two_k hc hσ hs ht hd hconn heq hlo
    · exact small hs (by omega)
  exact Graph189CutJoin.hamiltonian_of_rooted_sides hAB hcover (roots hA hB hAB hconnA)
    (roots hB hA hAB.symm hconnB)
end Graph189CutH1Assembly
end
end

section
section
namespace Graph189InducedSide
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
abbrev sideVerts (c : V) (A : Finset V) : Set V := ↑(insert c A)
abbrev sideGraph (G : SimpleGraph V) (c : V) (A : Finset V) := G.induce (sideVerts c A)
abbrev sideRoot (c : V) (A : Finset V) : sideVerts c A := ⟨c, Finset.mem_insert_self ..⟩
theorem degree_side [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V} {A : Finset V} (hA : Graph189CutCore.Side G c A)
    (u : sideVerts c A) (hu : u ≠ sideRoot c A) :
    (sideGraph G c A).degree u = G.degree u.val := by
  have hx : u.val ≠ c := fun e => hu (Subtype.ext e)
  have ha : u.val ∈ A := (Finset.mem_insert.mp u.property).resolve_left hx
  have hsub : G.neighborSet u.val ⊆ sideVerts c A := by
    intro v hv
    by_cases hva : v ∈ A
    · exact Finset.mem_insert_of_mem hva
    · exact Finset.mem_insert.mpr (.inl (hA.exit_eq ha hv hva))
  convert SimpleGraph.degree_induce_of_neighborSet_subset (G := G) (s := sideVerts c A)
    (v := u) hsub using 1
  congr 1
  exact Subsingleton.elim _ _
theorem card_side [Fintype V] {G : SimpleGraph V} {c : V} {A : Finset V}
    (hA : Graph189CutCore.Side G c A) : Fintype.card (sideVerts c A) = A.card + 1 := by
  change Fintype.card ↥(insert c A) = _
  exact (Fintype.card_coe (insert c A)).trans (Finset.card_insert_of_notMem hA.outside)
theorem lift_rooted_list {G : SimpleGraph V} {c : V} {A : Finset V}
    (rooted : ∃ L : List (sideVerts c A), L.head? = some (sideRoot c A) ∧
      L.Nodup ∧ L.IsChain (sideGraph G c A).Adj ∧ ∀ u, u ∈ L) :
    ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ x, x ∈ L ↔ x = c ∨ x ∈ A := by
  obtain ⟨L, hhead, hn, hchain, hall⟩ := rooted
  refine ⟨L.map Subtype.val, ?_, hn.map Subtype.val_injective, ?_, ?_⟩
  · simp [List.head?_map, hhead]
  · exact (List.isChain_map Subtype.val).mpr hchain
  · intro x
    constructor
    · intro hx
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      exact Finset.mem_insert.mp u.property
    · intro hx
      let u : sideVerts c A := ⟨x, Finset.mem_insert.mpr hx⟩
      exact List.mem_map.mpr ⟨u, hall u, rfl⟩
theorem small_side_of_induced [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V} {A : Finset V} {k : ℕ} (hA : Graph189CutCore.Side G c A)
    (hconn : G.Connected) (hsize : A.card + 1 ≤ 2*k)
    (hpair : ∀ x y : V, x ≠ y → k ≤ G.degree x ∨ k ≤ G.degree y)
    (htwo : ∀ x : V, 2 ≤ G.degree x)
    (produce :
      Fintype.card (sideVerts c A) ≤ 2*k →
      (∃ u, (sideGraph G c A).Adj (sideRoot c A) u) →
      (∀ u v : sideVerts c A, u ≠ sideRoot c A → v ≠ sideRoot c A → u ≠ v →
        k ≤ (sideGraph G c A).degree u ∨ k ≤ (sideGraph G c A).degree v) →
      (∀ u : sideVerts c A, u ≠ sideRoot c A → 2 ≤ (sideGraph G c A).degree u) →
      ∃ L : List (sideVerts c A), L.head? = some (sideRoot c A) ∧ L.Nodup ∧
        L.IsChain (sideGraph G c A).Adj ∧ ∀ u, u ∈ L) :
    ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ x, x ∈ L ↔ x = c ∨ x ∈ A := by
  apply lift_rooted_list
  apply produce
  · rw [card_side hA]
    exact hsize
  · obtain ⟨x, hx, hxc⟩ := hA.contact hconn
    exact ⟨⟨x, Finset.mem_insert_of_mem hx⟩, hxc.symm⟩
  · intro u v hur hvr huv
    rw [degree_side hA u hur, degree_side hA v hvr]
    exact hpair u.val v.val (fun h => huv (Subtype.ext h))
  · intro u hur
    simpa [degree_side hA u hur] using htwo u.val
end Graph189InducedSide
end
end

section
section
namespace Graph189SmallRoot
open SimpleGraph
variable {V : Type*}
def marked (G : SimpleGraph V) (c : V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some y => y = c
    | some x, none => x = c
    | some x, some y => G.Adj x y
  symm := by
    constructor
    intro x y h
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact h.symm
  loopless := by
    constructor
    intro x
    cases x
    · exact id
    · exact G.loopless.irrefl _
end Graph189SmallRoot
end
end

section
section
namespace Graph189SmallRoot
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem trace_of_clique_extension {G : SimpleGraph V} [DecidableRel G.Adj]
    (high : V → Prop) (k : ℕ) (horder : Fintype.card V ≤ 2 * k + 1)
    (hdegree : ∀ x, high x → k ≤ G.degree x)
    (finish : ∀ K : SimpleGraph V, G ≤ K →
      (∀ x y, high x → high y → x ≠ y → K.Adj x y) →
      ∃ a b, ∃ p : K.Walk a b, p.IsHamiltonian) :
    Traceable G := by
  classical
  let T (K : SimpleGraph V) := ∃ a b, ∃ p : K.Walk a b, p.IsHamiltonian
  change T G
  by_contra hn
  obtain ⟨K, hGK, hm⟩ := Finite.exists_le_maximal (p := fun K => ¬ T K) hn
  apply hm.prop
  apply finish K hGK
  intro x y hx hy hne
  have mono (v : V) : G.degree v ≤ K.degree v := by
    apply Finset.card_le_card
    intro u hu
    exact (K.mem_neighborFinset _ _).mpr (hGK ((G.mem_neighborFinset _ _).mp hu))
  have hsum : Fintype.card V ≤ K.degree x + K.degree y + 1 := by
    have := (hdegree x hx).trans (mono x)
    have := (hdegree y hy).trans (mono y)
    omega
  by_contra hxy
  have hnot : ¬ T (K ⊔ edge x y) := fun hp =>
    hm.prop (Graph189.traceable_of_sup_edge hne hxy hsum hp)
  exact hxy (hm.le_of_ge hnot le_sup_left
    (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,hne⟩)))
omit [Fintype V] in
theorem prefix_marker {G : SimpleGraph V} {c : V} {K : SimpleGraph (Option V)}
    (hGK : marked G c ≤ K) (L : List V) (hhead : L.head? = some c)
    (hnodup : L.Nodup) (hchain : L.IsChain (K.comap some).Adj)
    (hcover : ∀ v : V, v ∈ L) : ∃ a b, ∃ p : K.Walk a b, p.IsHamiltonian := by
  let W : List (Option V) := none :: L.map some
  have hWn : W.Nodup := List.nodup_cons.mpr ⟨by simp, hnodup.map (Option.some_injective V)⟩
  have hc : W.IsChain K.Adj := by
    apply List.isChain_cons.mpr
    refine ⟨?_, (List.isChain_map _).mpr hchain⟩
    intro y hy
    have he : some c = y := by simpa [List.head?_map,hhead] using hy
    subst y
    exact hGK (show (marked G c).Adj none (some c) from rfl)
  have hw (v : Option V) : v ∈ W := by
    cases v with
    | none => simp [W]
    | some x => simp [W,hcover x]
  let path := SimpleGraph.Walk.ofSupport W (by simp [W]) hc
  have hs : path.support = W := Walk.support_ofSupport _ hc
  exact ⟨_, _, path, (Walk.IsPath.mk' (hs.symm ▸ hWn)).isHamiltonian_of_mem
    (fun v => hs.symm ▸ hw v)⟩
theorem marked_trace_at_small_root_of_finish
    (finishClique : ∀ {Q : SimpleGraph V} (A : Finset V) {c : V}, c ∉ A →
      (∃ u ∈ A, Q.Adj c u) →
      ((∀ {u v}, u ∈ A → v ∈ A → u ≠ v → Q.Adj u v) ∨
        ∃ z ∈ A, ∀ {u v}, u ∈ A.erase z → v ∈ A.erase z → u ≠ v → Q.Adj u v) →
      (∀ u ∈ A, ∃ x ∈ insert c A, ∃ y ∈ insert c A, x ≠ y ∧ Q.Adj u x ∧ Q.Adj u y) →
      ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain Q.Adj ∧
        ∀ x, x ∈ L ↔ x = c ∨ x ∈ A)
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V) (k : ℕ)
    (hsize : Fintype.card V ≤ 2*k) (hc : ∃ u, G.Adj c u)
    (hpair : ∀ u v, u ≠ c → v ≠ c → u ≠ v → k ≤ G.degree u ∨ k ≤ G.degree v)
    (htwo : ∀ u, u ≠ c → 2 ≤ G.degree u) :
    ∃ a b, ∃ p : (marked G c).Walk a b, p.IsHamiltonian := by
  classical
  let H (u : Option V) := ∃ v : V, u = some v ∧ k ≤ G.degree v
  apply trace_of_clique_extension H k
  · rw [Fintype.card_option]
    omega
  · intro u hu
    obtain ⟨v,rfl,hv⟩ := hu
    apply hv.trans
    rw [← G.card_neighborSet_eq_degree v, ← (marked G c).card_neighborSet_eq_degree _]
    let f (y : G.neighborSet v) : (marked G c).neighborSet (some v) :=
      ⟨some y.val, y.property⟩
    apply Fintype.card_le_of_injective f
    intro s t eq
    exact Subtype.ext (Option.some.inj (congrArg Subtype.val eq))
  · intro K hGK hK
    let Q := K.comap (some : V → Option V)
    have hGQ : G ≤ Q := by
      intro x y h
      exact hGK (show (marked G c).Adj (some x) (some y) from h)
    let A : Finset V := univ.erase c
    have hA (u : V) : u ∈ A ↔ u ≠ c := by simp [A]
    have hi (u : V) : u ∈ insert c A := by by_cases h : u = c <;> simp [A,h]
    have hhigh {u v : V} (hu : k ≤ G.degree u) (hv : k ≤ G.degree v) (hne : u ≠ v) :
        Q.Adj u v :=
      hK (some u) (some v) ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩ (fun e => hne (Option.some.inj e))
    apply Exists.elim (finishClique (Q := Q) A (c := c) (by simp [A]) _ _ _)
    · intro L hL
      exact prefix_marker hGK L hL.1 hL.2.1 hL.2.2.1 (fun x => (hL.2.2.2 x).mpr
        (by by_cases e : x = c; exact Or.inl e; exact Or.inr ((hA x).mpr e)))
    · obtain ⟨u,hu⟩ := hc
      exact ⟨u,(hA u).mpr hu.ne.symm,hGQ hu⟩
    · by_cases hall : ∀ u ∈ A, k ≤ G.degree u
      · exact Or.inl (fun hx hy hxy => hhigh (hall _ hx) (hall _ hy) hxy)
      · push Not at hall
        obtain ⟨z,hz,hlow⟩ := hall
        have high {u : V} (hu : u ∈ A.erase z) : k ≤ G.degree u := by
          obtain ⟨hne,hin⟩ := mem_erase.mp hu
          exact (hpair u z ((hA u).mp hin) ((hA z).mp hz) hne).resolve_right
            (by omega)
        exact Or.inr ⟨z,hz,(fun hu hv hne => hhigh (high hu) (high hv) hne)⟩
    · intro u hu
      have hd : 1 < (G.neighborFinset u).card := by
        rw [G.card_neighborFinset_eq_degree]
        exact htwo u ((hA u).mp hu)
      obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp hd
      exact ⟨x,hi x,y,hi y,ne,hGQ ((G.mem_neighborFinset u x).mp hx),
        hGQ ((G.mem_neighborFinset u y).mp hy)⟩
end Graph189SmallRoot
end
end

section
section
namespace Graph189
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
omit [DecidableEq V] in
theorem chain_of_clique_list {s : V → Prop} {L : List V}
    (hn : L.Nodup) (hm : ∀ x ∈ L, s x)
    (hclique : ∀ {u v}, s u → s v → u ≠ v → G.Adj u v) :
    L.IsChain G.Adj :=
  List.Pairwise.isChain (hn.imp_of_mem (fun {_ _} ha hb hne =>
    hclique (hm _ ha) (hm _ hb) hne))
theorem rootedCliqueList (s : Finset V) {r : V} (hr : r ∈ s)
    (hclique : ∀ {u v}, u ∈ s → v ∈ s → u ≠ v → G.Adj u v) :
    ∃ L : List V, L.head? = some r ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ x, x ∈ L ↔ x ∈ s := by
  let L := r :: (s.erase r).toList
  have hm (x : V) : x ∈ L ↔ x ∈ s := by
    by_cases hx : x = r <;> simp [L, hx, hr]
  have hn : L.Nodup := List.nodup_cons.mpr ⟨by simp, Finset.nodup_toList _⟩
  exact ⟨L, rfl, hn, chain_of_clique_list hn (fun x hx => (hm x).mp hx) hclique, hm⟩
theorem rootedCliqueBetweenList (s : Finset V) {r t : V}
    (hr : r ∈ s) (ht : t ∈ s) (hrt : r ≠ t)
    (hclique : ∀ {u v}, u ∈ s → v ∈ s → u ≠ v → G.Adj u v) :
    ∃ L : List V, L.head? = some r ∧ L.getLast? = some t ∧
      L.Nodup ∧ L.IsChain G.Adj ∧ ∀ x, x ∈ L ↔ x ∈ s := by
  let L := r :: (((s.erase r).erase t).toList ++ [t])
  have hm (x : V) : x ∈ L ↔ x ∈ s := by
    by_cases hxr : x = r
    · simp [L, hxr, hr]
    by_cases hxt : x = t
    · simp [L, hxt, ht]
    · simp [L, hxr, hxt]
  have hn : L.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨by simp [hrt], List.nodup_append.mpr ⟨Finset.nodup_toList _, by simp, ?_⟩⟩
    intro x hx y hy hxy
    have hyt : y = t := by simpa using hy
    exact (Finset.mem_erase.mp (Finset.mem_toList.mp hx)).1 (hxy.trans hyt)
  have hlast : L.getLast? = some t := by simp [L, List.getLast?_cons, List.getLast?_append]
  exact ⟨L, rfl, hlast, hn, chain_of_clique_list hn (fun x hx => (hm x).mp hx) hclique, hm⟩
theorem rootedCliqueExceptList (s : Finset V) {r z : V}
    (hr : r ∈ s) (hz : z ∈ s)
    (hclique : ∀ {u v}, u ∈ s.erase z → v ∈ s.erase z → u ≠ v → G.Adj u v)
    (hcontact : ∃ u ∈ s.erase z, G.Adj z u ∧ (r = z ∨ r ≠ u)) :
    ∃ L : List V, L.head? = some r ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ x, x ∈ L ↔ x ∈ s := by
  obtain ⟨u, hu, hzu, hroot⟩ := hcontact
  by_cases hrz : r = z
  · subst r
    obtain ⟨L, hhead, hn, hc, hm⟩ := rootedCliqueList (G := G) (s.erase z) hu hclique
    refine ⟨z :: L, rfl, ?_, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨fun hmz => (Finset.mem_erase.mp ((hm z).mp hmz)).1 rfl, hn⟩
    · exact hc.cons (by simpa [hhead] using hzu)
    · intro x
      by_cases hx : x = z <;> simp [hx, hz, hm]
  · have hru : r ≠ u := hroot.resolve_left hrz
    obtain ⟨L, hhead, hlast, hn, hc, hm⟩ :=
      rootedCliqueBetweenList (G := G) (s.erase z) (Finset.mem_erase.mpr ⟨hrz,hr⟩) hu hru hclique
    refine ⟨L ++ [z], ?_, ?_, ?_, ?_⟩
    · have hne : L ≠ [] := by intro he; simp [he] at hhead
      rwa [List.head?_append_of_ne_nil _ hne]
    · apply List.nodup_append.mpr
      refine ⟨hn, by simp, ?_⟩
      intro x hx y hy hxy
      have hyz : y = z := by simpa using hy
      exact (Finset.mem_erase.mp ((hm x).mp hx)).1 (hxy.trans hyz)
    · apply hc.append (List.IsChain.singleton z)
      intro x hx y hy
      have hux : u = x := by simpa [hlast] using hx
      have hzy : z = y := by simpa using hy
      exact hux ▸ hzy ▸ hzu.symm
    · intro x
      by_cases hx : x = z <;> simp [hx, hz, hm]
theorem rootedGateCliqueList (A : Finset V) {c : V} (hc : c ∉ A)
    (hcontact : ∃ u ∈ A, G.Adj c u)
    (hshape : (∀ {u v}, u ∈ A → v ∈ A → u ≠ v → G.Adj u v) ∨
      ∃ z ∈ A, ∀ {u v}, u ∈ A.erase z → v ∈ A.erase z → u ≠ v → G.Adj u v)
    (htwo : ∀ u ∈ A, ∃ x ∈ insert c A, ∃ y ∈ insert c A,
      x ≠ y ∧ G.Adj u x ∧ G.Adj u y) :
    ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ x, x ∈ L ↔ x = c ∨ x ∈ A := by
  suffices h : ∃ u, G.Adj c u ∧ ∃ L : List V, L.head? = some u ∧
      L.Nodup ∧ L.IsChain G.Adj ∧ ∀ x, x ∈ L ↔ x ∈ A by
    obtain ⟨u, hcu, L, hhead, hn, hchain, hm⟩ := h
    refine ⟨c :: L, rfl, List.nodup_cons.mpr ⟨fun h => hc ((hm c).mp h), hn⟩, ?_, ?_⟩
    · exact hchain.cons (by simpa [hhead] using hcu)
    · intro x
      simp [hm, eq_comm]
  obtain ⟨u, hu, hcu⟩ := hcontact
  rcases hshape with hclique | ⟨z, hz, hclique⟩
  · exact ⟨u, hcu, rootedCliqueList (G := G) A hu hclique⟩
  obtain ⟨x, hx, y, hy, hxy, hzx, hzy⟩ := htwo z hz
  by_cases hcz : G.Adj c z
  · refine ⟨z, hcz, rootedCliqueExceptList (G := G) A hz hz hclique ?_⟩
    by_cases hxc : x = c
    · have hyc : y ≠ c := fun he => hxy (hxc.trans he.symm)
      exact ⟨y, Finset.mem_erase.mpr ⟨hzy.ne.symm, (Finset.mem_insert.mp hy).resolve_left hyc⟩,
        hzy, Or.inl rfl⟩
    · exact ⟨x, Finset.mem_erase.mpr ⟨hzx.ne.symm, (Finset.mem_insert.mp hx).resolve_left hxc⟩,
        hzx, Or.inl rfl⟩
  · refine ⟨u, hcu, rootedCliqueExceptList (G := G) A hu hz hclique ?_⟩
    have hxc : x ≠ c := fun he => hcz (he ▸ hzx).symm
    have hyc : y ≠ c := fun he => hcz (he ▸ hzy).symm
    by_cases hxu : x = u
    · have huy : u ≠ y := fun he => hxy (hxu.trans he)
      exact ⟨y, Finset.mem_erase.mpr ⟨hzy.ne.symm, (Finset.mem_insert.mp hy).resolve_left hyc⟩,
        hzy, Or.inr huy⟩
    · exact ⟨x, Finset.mem_erase.mpr ⟨hzx.ne.symm, (Finset.mem_insert.mp hx).resolve_left hxc⟩,
        hzx, Or.inr (fun he => hxu he.symm)⟩
end Graph189
end
end

section
section
namespace Graph189SmallRoot
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem marked_trace_at_small_root
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V) (k : ℕ)
    (hsize : Fintype.card V ≤ 2*k) (hc : ∃ u, G.Adj c u)
    (hpair : ∀ u v, u ≠ c → v ≠ c → u ≠ v → k ≤ G.degree u ∨ k ≤ G.degree v)
    (htwo : ∀ u, u ≠ c → 2 ≤ G.degree u) :
    ∃ a b, ∃ p : (marked G c).Walk a b, p.IsHamiltonian := by
  apply marked_trace_at_small_root_of_finish _ G c k hsize hc hpair htwo
  intro Q A root out contact shape two
  exact Graph189.rootedGateCliqueList A out contact shape two
end Graph189SmallRoot
end
end

section
section
namespace Graph189SmallRoot
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {c : V}
theorem contact_eq {a : Option V} (h : (marked G c).Adj a none) :
    a = some c := by
  cases a with
  | none => exact False.elim h
  | some a => exact congrArg some h
theorem endpoint : ∀ (l : List (Option V)), l.Nodup →
    l.IsChain (marked G c).Adj → none ∈ l →
    l.head? = some none ∨ l.getLast? = some none
  | [], _, _, hm => by simp at hm
  | [a], _, _, hm => by
    have h : none = a := by simpa using hm
    exact Or.inl (by simp [← h])
  | a :: b :: l, hn, hc, hm => by
    by_cases ha : a = none
    · exact Or.inl (by simp [ha])
    have mem : none ∈ b :: l := (List.mem_cons.mp hm).resolve_left (Ne.symm ha)
    rcases endpoint (b :: l) (List.nodup_cons.mp hn).2
        (List.isChain_cons_cons.mp hc).2 mem with first | last
    · have hb : b = none := by simpa using first
      subst b
      cases l with
      | nil => exact Or.inr (by simp)
      | cons d t =>
        have links := List.isChain_cons_cons.mp hc
        have ad : a = d := (contact_eq links.1).trans
          (contact_eq (List.isChain_cons_cons.mp links.2).1.symm).symm
        exact False.elim ((List.nodup_cons.mp hn).1 (by simp [ad]))
    · exact Or.inr (by simpa using last)
theorem all_some : ∀ (l : List (Option V)), none ∉ l →
    ∃ s : List V, l = s.map some
  | [], _ => ⟨[], rfl⟩
  | none :: _, hn => False.elim (hn (by simp))
  | some x :: xs, hn => by
    obtain ⟨ys, hy⟩ := all_some xs (fun h => hn (List.mem_cons_of_mem _ h))
    exact ⟨x :: ys, by simp [hy]⟩
theorem rooted_of_marked_traceable [DecidableEq V]
    (h : ∃ a b, ∃ p : (marked G c).Walk a b, p.IsHamiltonian) :
    ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain G.Adj ∧ ∀ v, v ∈ L := by
  obtain ⟨_, _, p, hp⟩ := h
  have orient : ∃ l : List (Option V), l.head? = some none ∧ l.Nodup ∧
      l.IsChain (marked G c).Adj ∧ ∀ w, w ∈ l := by
    rcases endpoint p.support hp.isPath.support_nodup p.isChain_adj_support
      (hp.mem_support none) with left | right
    · exact ⟨_, left, hp.isPath.support_nodup, p.isChain_adj_support, hp.mem_support⟩
    · refine ⟨p.support.reverse, by simpa using right, by simpa using hp.isPath.support_nodup,
        List.isChain_reverse.mpr (p.isChain_adj_support.imp fun _ _ e => e.symm), ?_⟩
      simpa using hp.mem_support
  obtain ⟨l, first, nodup, chain, full⟩ := orient
  cases l with
  | nil => simp at first
  | cons m r =>
    have hm : m = none := by simpa using first
    subst m
    obtain ⟨s, rfl⟩ := all_some r (List.nodup_cons.mp nodup).1
    have all (v : V) : v ∈ s := by simpa using full (some v)
    have sc : s.IsChain G.Adj :=
      (List.isChain_map some).mp chain.tail
    refine ⟨s, ?_, List.Nodup.of_map some (List.nodup_cons.mp nodup).2, sc, all⟩
    cases s with
    | nil => exact False.elim (by simpa using all c)
    | cons x xs =>
      have hxc : x = c := (List.isChain_cons_cons.mp chain).1
      simp [hxc]
end Graph189SmallRoot
end
end

section
section
namespace Graph189CutH1
open SimpleGraph Graph189CutCore Graph189InducedSide Graph189SmallRoot
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
theorem cut_vertex_case (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hσ : EvenBound G)
    (horder : 2 * G.secondSmallestDegree + 3 ≤ Fintype.card V)
    (hcut : ∃ c : V, ¬ (G.induce {v | v ≠ c}).Connected) :
    Traceable G := by
  classical
  apply Graph189CutH1Assembly.h1_of_small_rooted hc hσ horder hcut
  intro c A hA hsize
  have hp := Finset.card_pos.mpr hA.nonempty
  apply small_side_of_induced (k := G.secondSmallestDegree) hA hc (by omega)
    (Graph189CutCore.degree_pair (G := G)) (Graph189CutBounds.two_le_degree hc hσ horder)
  intro hsz hcontact hpair htwo
  apply rooted_of_marked_traceable
  exact marked_trace_at_small_root (sideGraph G c A) (sideRoot c A)
    G.secondSmallestDegree hsz hcontact hpair htwo
end Graph189CutH1
end
end

section
open SimpleGraph in
abbrev Graph189ParentAssembly.ExactStatement : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (_ : G.Connected)
    (_ : MaxEvenBound G),
    Traceable G
open SimpleGraph
namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
lemma degree_pair [DecidableRel G.Adj] [Nontrivial V] (x y : V) (hne : x ≠ y) :
    secondSmallestDegree G ≤ G.degree x ∨ secondSmallestDegree G ≤ G.degree y := by
  classical
  let ds := degreeSequence G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := V))
  obtain ⟨a,b,l,heq⟩ : ∃ a b l, ds = a :: b :: l := by
    cases h : ds with
    | nil => simp [h] at hlen
    | cons a tail =>
      cases hh : tail with
      | nil => simp [h, hh] at hlen
      | cons b l => exact ⟨a,b,l,rfl⟩
  have hs : ds.Pairwise (· ≤ ·) := by simp [ds, degreeSequence]
  rw [heq] at hs
  have hlow : ∀ t ∈ l, b ≤ t := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1
  have hnil : l.filter (fun t => decide (t < b)) = [] := by
    simpa [List.filter_eq_nil_iff] using hlow
  have hct : (ds.filter (fun t => decide (t < b))).length ≤ 1 := by
    rw [heq]
    by_cases h : a < b <;> simp [h,hnil]
  have hcoeds : (↑ds : Multiset ℕ) = Finset.univ.val.map (fun v : V => G.degree v) := by
    simp [ds, degreeSequence]
  let low := Finset.univ.filter (fun v : V => G.degree v < b)
  have hl : low.card ≤ 1 := by
    change (Multiset.filter (fun t => G.degree t < b) Finset.univ.val).card ≤ 1
    have hct' : (Multiset.filter (fun t => t < b) (↑ds : Multiset ℕ)).card ≤ 1 := hct
    rw [hcoeds, Multiset.filter_map, Multiset.card_map] at hct'
    exact hct'
  have hb : secondSmallestDegree G = b := by
    change ds.getD 1 0 = b
    simp [heq]
  rw [hb]
  by_contra! h
  exact hne (Finset.card_le_one.mp hl x (by simpa [low] using h.1) y (by simpa [low] using h.2))
section Paths
lemma rot {c : List V} (hc : c.IsChain G.Adj ∧ ∀ a ∈ c.getLast?, ∀ b ∈ c.head?, G.Adj a b) {q : V} (hq : q ∈ c) :
    ∃ c' : List V, c'.Perm c ∧ c'.IsChain G.Adj ∧ c'.head? = some q := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hq
  refine ⟨(q :: B) ++ A, List.perm_append_comm, ?_, by simp⟩
  obtain ⟨hch, hcl⟩ := hc
  rw [List.isChain_append] at hch
  refine List.isChain_append.2 ⟨hch.2.1, hch.1, ?_⟩
  intro x hx y hy
  apply hcl
  · rw [List.getLast?_append]
    have : (q :: B).getLast? = some x := hx
    simp [this]
  · rw [List.head?_append, hy]
    rfl
lemma getD_zero (l : List V) (hl : l ≠ []) (d : V) : l.getD 0 d = l.head hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rfl
lemma getD_last (l : List V) (hl : l ≠ []) (d : V) : l.getD (l.length - 1) d = l.getLast hl := by
  rw [List.getLast_eq_getElem, List.getD_eq_getElem]
lemma ham_of_list [DecidableRel G.Adj] (l : List V) (hne : l ≠ []) (hnd : l.Nodup)
    (hch : l.IsChain G.Adj) (hlen : l.length = Fintype.card V) :
    Traceable G := by
  let p := Walk.ofSupport l hne hch
  have hp : p.IsPath := Walk.IsPath.mk' (by simpa [p, Walk.support_ofSupport] using hnd)
  exact ⟨_, _, p, Walk.isHamiltonian_iff_isPath_and_length_eq.mpr
    ⟨hp, by simpa [p, Walk.length_ofSupport, hlen]⟩⟩
lemma exists_longest [Nonempty V] [DecidableRel G.Adj] :
    ∃ l : List V, l ≠ [] ∧ l.Nodup ∧ l.IsChain G.Adj ∧
      ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → l'.length ≤ l.length := by
  classical
  obtain ⟨v0⟩ := (inferInstance : Nonempty V)
  let PP : ℕ → Prop := fun k => ∃ l : List V, (l.Nodup ∧ l.IsChain G.Adj) ∧ l.length = k
  have h1 : PP 1 := ⟨[v0], ⟨by simp, List.isChain_singleton _⟩, rfl⟩
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  set M := Nat.findGreatest PP (Fintype.card V)
  obtain ⟨l, ⟨hlnd, hlch⟩, hlM⟩ : PP M := Nat.findGreatest_spec hpos h1
  have hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → l'.length ≤ M :=
    fun l' h1 h2 => Nat.le_findGreatest h1.length_le_card ⟨l', ⟨h1, h2⟩, rfl⟩
  have hM1 : 1 ≤ M := Nat.le_findGreatest hpos h1
  have hl_ne : l ≠ [] := by
    rintro rfl
    simp at hlM
    omega
  exact ⟨l, hl_ne, hlnd, hlch, fun l' a b => hlM ▸ hmax l' a b⟩
lemma lemma4 [DecidableRel G.Adj] (hconn : G.Connected) (l : List V) (hne : l ≠ [])
    (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → l'.length ≤ l.length)
    (hlt : l.length < Fintype.card V) (h2 : 2 ≤ l.length) :
    (∀ y, G.Adj (l.head hne) y → y ∈ l) ∧ (∀ y, G.Adj (l.getLast hne) y → y ∈ l) ∧
      G.degree (l.head hne) + G.degree (l.getLast hne) + 1 ≤ l.length ∧
      (∀ j, j + 1 < l.length → G.Adj (l.head hne) (l.getD (j + 1) (l.head hne)) →
        ¬ G.Adj (l.getD j (l.head hne)) (l.getLast hne)) ∧
      G.degree (l.head hne) ≤ ((Finset.range (l.length - 1)).filter
        (fun j => G.Adj (l.head hne) (l.getD (j + 1) (l.head hne)))).card ∧
      G.degree (l.getLast hne) ≤ ((Finset.range (l.length - 1)).filter
        (fun j => G.Adj (l.getD j (l.head hne)) (l.getLast hne))).card := by
  classical
  set n := Fintype.card V with hn
  have hlnd := hnd
  have hlch := hch
  set q0 := l.head hne
  set z := l.getLast hne
  have ext_head : ∀ y, G.Adj q0 y → y ∈ l := by
    intro y hy
    by_contra hyl
    have := hmax (y :: l) (List.nodup_cons.2 ⟨hyl, hlnd⟩)
      (List.IsChain.cons_of_ne_nil hne hlch ((hy).symm))
    simp only [List.length_cons] at this
    omega
  have ext_last : ∀ y, G.Adj z y → y ∈ l := by
    intro y hy
    by_contra hyl
    have hch : (l ++ [y]).IsChain G.Adj := by
      refine List.isChain_append.2 ⟨hlch, List.isChain_singleton _, ?_⟩
      intro x hx y' hy'
      rw [List.getLast?_eq_some_getLast hne] at hx
      simp at hx hy'
      subst hx hy'
      exact hy
    have hnd : (l ++ [y]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hlnd, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      simp at hb
      subst hb
      rintro rfl
      exact hyl ha
    have := hmax _ hnd hch
    simp only [List.length_append, List.length_singleton] at this
    omega
  have hl_ne := hne
  set m := l.length with hm
  have hq0 : l.getD 0 q0 = q0 := getD_zero l hl_ne q0
  have hz : l.getD (m - 1) q0 = z := getD_last l hl_ne q0
  have htwo : 2 ≤ m := h2
  have hneEnds : q0 ≠ z := by
    intro he
    have ieq : l[0]'(by omega) = l[m-1]'(by omega) := by
      rw [← List.getD_eq_getElem (d := q0), ← List.getD_eq_getElem (d := q0), hq0, hz]
      exact he
    have hh := hlnd.getElem_inj_iff.mp ieq
    omega
  let S := (Finset.range (m - 1)).filter (fun j => G.Adj q0 (l.getD (j + 1) q0))
  let T := (Finset.range (m - 1)).filter (fun j => G.Adj (l.getD j q0) z)
  have hS : G.degree q0 ≤ S.card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := S)
      (f := fun j => l.getD (j + 1) q0))
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ext_head y hy)
    have hk0 : k ≠ 0 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hq0]
    rw [Finset.mem_image]
    refine ⟨k - 1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
      exact hy
    · rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
  have hT : G.degree z ≤ T.card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := T)
      (f := fun j => l.getD j q0))
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ext_last y hy)
    have hkm : k ≠ m - 1 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hz]
    rw [Finset.mem_image]
    refine ⟨k, ?_, List.getD_eq_getElem _ _ hk⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ hk]
    exact (hy).symm
  have hdisj : ∀ j, j ∈ S → j ∈ T → False := by
    intro j hjS hjT
    rw [Finset.mem_filter, Finset.mem_range] at hjS hjT
    obtain ⟨hjm, hA⟩ := hjS
    obtain ⟨-, hB⟩ := hjT
    set c := l.take (j + 1) ++ (l.drop (j + 1)).reverse with hcdef
    have hperm : c.Perm l := by
      have := (List.Perm.append_left (l.take (j + 1)) (List.reverse_perm (l.drop (j + 1))))
      rw [List.take_append_drop] at this
      exact this
    have hcnd : c.Nodup := hperm.nodup_iff.mpr hlnd
    have hj1 : j < m := by omega
    have hj2 : j + 1 < m := by omega
    have e1 : (l.take (j + 1)).getLast? = some (l.getD j q0) := by
      rw [List.getLast?_take, List.getD_eq_getElem _ _ hj1]
      simp [List.getElem?_eq_getElem hj1]
    have e2 : (l.drop (j + 1)).reverse.head? = some z := by
      rw [List.head?_reverse, List.getLast?_drop, if_neg (by omega), List.getLast?_eq_some_getLast hl_ne]
    have e3 : c.getLast? = some (l.getD (j + 1) q0) := by
      rw [hcdef, List.getLast?_append, List.getLast?_reverse, List.head?_drop,
        List.getElem?_eq_getElem hj2, List.getD_eq_getElem _ _ hj2]
      rfl
    have e4 : c.head? = some q0 := by
      rw [hcdef, List.head?_append, List.head?_take]
      simp [List.head?_eq_some_head hl_ne, q0]
    have hcyc : c.IsChain G.Adj ∧ ∀ a ∈ c.getLast?, ∀ b ∈ c.head?, G.Adj a b := by
      refine ⟨List.isChain_append.2 ⟨hlch.take _, ?_, ?_⟩, ?_⟩
      · rw [List.isChain_reverse]
        exact (hlch.drop _).imp (fun a b h => h.symm)
      · intro x hx y hy
        rw [e1] at hx
        rw [e2] at hy
        simp at hx hy
        subst hx hy
        exact hB
      · intro a ha b hb
        rw [e3] at ha
        rw [e4] at hb
        simp at ha hb
        subst ha hb
        exact (hA).symm
    have hall : ∀ w, w ∈ l := by
      intro w
      by_contra hw
      obtain ⟨p⟩ := hconn q0 w
      obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {x | x ∈ l} (List.head_mem hl_ne) hw
      have hqc : d.fst ∈ c := hperm.mem_iff.mpr hd1
      obtain ⟨c', hc'p, hc'ch, hc'h⟩ := rot hcyc hqc
      have hnd' : (d.snd :: c').Nodup := by
        refine List.nodup_cons.2 ⟨?_, (hc'p.trans hperm).nodup_iff.mpr hlnd⟩
        intro hmem
        exact hd2 ((hc'p.trans hperm).mem_iff.mp hmem)
      have hch' : (d.snd :: c').IsChain G.Adj := by
        refine List.isChain_cons.2 ⟨?_, hc'ch⟩
        intro y hy
        rw [hc'h] at hy
        simp at hy
        subst hy
        exact (d.adj).symm
      have := hmax _ hnd' hch'
      rw [List.length_cons, (hc'p.trans hperm).length_eq] at this
      omega
    have hmn' : m = n := by
      have h1 : l.toFinset = Finset.univ := by
        ext w
        simp [hall w]
      have h2 := List.toFinset_card_of_nodup hlnd
      rw [h1, Finset.card_univ] at h2
      omega
    omega
  have hdisj' : Disjoint S T := Finset.disjoint_left.mpr (fun j h1 h2 => hdisj j h1 h2)
  have hsub : S ∪ T ⊆ Finset.range (m - 1) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_filter.mp hx).1
    · exact (Finset.mem_filter.mp hx).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj', Finset.card_range] at hcard
  refine ⟨ext_head, ext_last, by omega, ?_, hS, hT⟩
  intro j hj hA hB
  apply hdisj j
  · simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hA⟩
  · simp only [T, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hB⟩
lemma lemma4g [DecidableRel G.Adj] (x₀ : V) (l : List V) (hne : l ≠ [])
    (hnd : l.Nodup) (hch : l.IsChain G.Adj) (hx : x₀ ∉ l)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∉ l' → l'.length ≤ l.length)
    (hout : ∃ v ∈ l, ∃ y, y ∉ l ∧ G.Adj v y ∧ y ≠ x₀) (h2 : 2 ≤ l.length) :
    (∀ y, G.Adj (l.head hne) y → y ∈ l ∨ y = x₀) ∧
      (∀ y, G.Adj (l.getLast hne) y → y ∈ l ∨ y = x₀) ∧
      ∃ s t : ℕ, G.degree (l.head hne) ≤ s + 1 ∧
        (¬ G.Adj (l.head hne) x₀ → G.degree (l.head hne) ≤ s) ∧
        G.degree (l.getLast hne) ≤ t + 1 ∧
        (¬ G.Adj (l.getLast hne) x₀ → G.degree (l.getLast hne) ≤ t) ∧ s + t + 1 ≤ l.length := by
  classical
  have hlnd := hnd
  have hlch := hch
  set q0 := l.head hne
  set z := l.getLast hne
  have ext_head : ∀ y, G.Adj q0 y → y ∈ l ∨ y = x₀ := by
    intro y hy
    by_contra hyl
    push Not at hyl
    have := hmax (y :: l) (List.nodup_cons.2 ⟨hyl.1, hlnd⟩)
      (List.IsChain.cons_of_ne_nil hne hlch ((hy).symm))
      (by simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hyl.2, hx⟩)
    simp only [List.length_cons] at this
    omega
  have ext_last : ∀ y, G.Adj z y → y ∈ l ∨ y = x₀ := by
    intro y hy
    by_contra hyl
    push Not at hyl
    have hch : (l ++ [y]).IsChain G.Adj := by
      refine List.isChain_append.2 ⟨hlch, List.isChain_singleton _, ?_⟩
      intro x hx y' hy'
      rw [List.getLast?_eq_some_getLast hne] at hx
      simp at hx hy'
      subst hx hy'
      exact hy
    have hnd : (l ++ [y]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hlnd, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      simp at hb
      subst hb
      rintro rfl
      exact hyl.1 ha
    have := hmax _ hnd hch (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hx, Ne.symm hyl.2⟩)
    simp only [List.length_append, List.length_singleton] at this
    omega
  have hl_ne := hne
  set m := l.length with hm
  have hq0 : l.getD 0 q0 = q0 := getD_zero l hl_ne q0
  have hz : l.getD (m - 1) q0 = z := getD_last l hl_ne q0
  have htwo : 2 ≤ m := h2
  have hneEnds : q0 ≠ z := by
    intro he
    have ieq : l[0]'(by omega) = l[m-1]'(by omega) := by
      rw [← List.getD_eq_getElem (d := q0), ← List.getD_eq_getElem (d := q0), hq0, hz]
      exact he
    have hh := hlnd.getElem_inj_iff.mp ieq
    omega
  let S := (Finset.range (m - 1)).filter (fun j => G.Adj q0 (l.getD (j + 1) q0))
  let T := (Finset.range (m - 1)).filter (fun j => G.Adj (l.getD j q0) z)
  have hS : (G.neighborFinset q0).erase x₀ ⊆ S.image (fun j => l.getD (j + 1) q0) := by
    intro y hy
    rw [Finset.mem_erase, mem_neighborFinset] at hy
    obtain ⟨hyx, hy⟩ := hy
    rcases ext_head y hy with hyl | hyl
    swap
    · exact absurd hyl hyx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hyl
    have hk0 : k ≠ 0 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hq0]
    rw [Finset.mem_image]
    refine ⟨k - 1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
      exact hy
    · rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
  have hT : (G.neighborFinset z).erase x₀ ⊆ T.image (fun j => l.getD j q0) := by
    intro y hy
    rw [Finset.mem_erase, mem_neighborFinset] at hy
    obtain ⟨hyx, hy⟩ := hy
    rcases ext_last y hy with hyl | hyl
    swap
    · exact absurd hyl hyx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hyl
    have hkm : k ≠ m - 1 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hz]
    rw [Finset.mem_image]
    refine ⟨k, ?_, List.getD_eq_getElem _ _ hk⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ hk]
    exact (hy).symm
  have hSd : G.degree q0 ≤ S.card + 1 := by
    rw [← card_neighborFinset_eq_degree]
    have h1 := Finset.card_le_card hS
    have h2 := Finset.card_image_le (s := S) (f := fun j => l.getD (j + 1) q0)
    have h3 := Finset.pred_card_le_card_erase (s := G.neighborFinset q0) (a := x₀)
    omega
  have hSd' : ¬ G.Adj q0 x₀ → G.degree q0 ≤ S.card := by
    intro hn
    rw [← card_neighborFinset_eq_degree]
    have : x₀ ∉ G.neighborFinset q0 := by rwa [mem_neighborFinset]
    rw [Finset.erase_eq_of_notMem this] at hS
    exact (Finset.card_le_card hS).trans Finset.card_image_le
  have hTd : G.degree z ≤ T.card + 1 := by
    rw [← card_neighborFinset_eq_degree]
    have h1 := Finset.card_le_card hT
    have h2 := Finset.card_image_le (s := T) (f := fun j => l.getD j q0)
    have h3 := Finset.pred_card_le_card_erase (s := G.neighborFinset z) (a := x₀)
    omega
  have hTd' : ¬ G.Adj z x₀ → G.degree z ≤ T.card := by
    intro hn
    rw [← card_neighborFinset_eq_degree]
    have : x₀ ∉ G.neighborFinset z := by rwa [mem_neighborFinset]
    rw [Finset.erase_eq_of_notMem this] at hT
    exact (Finset.card_le_card hT).trans Finset.card_image_le
  have hdisj : ∀ j, j ∈ S → j ∈ T → False := by
    intro j hjS hjT
    rw [Finset.mem_filter, Finset.mem_range] at hjS hjT
    obtain ⟨hjm, hA⟩ := hjS
    obtain ⟨-, hB⟩ := hjT
    set c := l.take (j + 1) ++ (l.drop (j + 1)).reverse with hcdef
    have hperm : c.Perm l := by
      have := (List.Perm.append_left (l.take (j + 1)) (List.reverse_perm (l.drop (j + 1))))
      rw [List.take_append_drop] at this
      exact this
    have hcnd : c.Nodup := hperm.nodup_iff.mpr hlnd
    have hj1 : j < m := by omega
    have hj2 : j + 1 < m := by omega
    have e1 : (l.take (j + 1)).getLast? = some (l.getD j q0) := by
      rw [List.getLast?_take, List.getD_eq_getElem _ _ hj1]
      simp [List.getElem?_eq_getElem hj1]
    have e2 : (l.drop (j + 1)).reverse.head? = some z := by
      rw [List.head?_reverse, List.getLast?_drop, if_neg (by omega), List.getLast?_eq_some_getLast hl_ne]
    have e3 : c.getLast? = some (l.getD (j + 1) q0) := by
      rw [hcdef, List.getLast?_append, List.getLast?_reverse, List.head?_drop,
        List.getElem?_eq_getElem hj2, List.getD_eq_getElem _ _ hj2]
      rfl
    have e4 : c.head? = some q0 := by
      rw [hcdef, List.head?_append, List.head?_take]
      simp [List.head?_eq_some_head hl_ne, q0]
    have hcyc : c.IsChain G.Adj ∧ ∀ a ∈ c.getLast?, ∀ b ∈ c.head?, G.Adj a b := by
      refine ⟨List.isChain_append.2 ⟨hlch.take _, ?_, ?_⟩, ?_⟩
      · rw [List.isChain_reverse]
        exact (hlch.drop _).imp (fun a b h => h.symm)
      · intro x hx y hy
        rw [e1] at hx
        rw [e2] at hy
        simp at hx hy
        subst hx hy
        exact hB
      · intro a ha b hb
        rw [e3] at ha
        rw [e4] at hb
        simp at ha hb
        subst ha hb
        exact (hA).symm
    obtain ⟨v, hv, y, hyl, hvy, hyx⟩ := hout
    have hqc : v ∈ c := hperm.mem_iff.mpr hv
    obtain ⟨c', hc'p, hc'ch, hc'h⟩ := rot hcyc hqc
    have hnd' : (y :: c').Nodup := by
      refine List.nodup_cons.2 ⟨?_, (hc'p.trans hperm).nodup_iff.mpr hlnd⟩
      intro hmem
      exact hyl ((hc'p.trans hperm).mem_iff.mp hmem)
    have hch' : (y :: c').IsChain G.Adj := by
      refine List.isChain_cons.2 ⟨?_, hc'ch⟩
      intro w hw
      rw [hc'h] at hw
      simp at hw
      subst hw
      exact hvy.symm
    have hxc' : x₀ ∉ y :: c' := by
      simp only [List.mem_cons, not_or]
      exact ⟨Ne.symm hyx, fun hh => hx ((hc'p.trans hperm).mem_iff.mp hh)⟩
    have := hmax _ hnd' hch' hxc'
    rw [List.length_cons, (hc'p.trans hperm).length_eq] at this
    omega
  have hdisj' : Disjoint S T := Finset.disjoint_left.mpr (fun j h1 h2 => hdisj j h1 h2)
  have hsub : S ∪ T ⊆ Finset.range (m - 1) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_filter.mp hx).1
    · exact (Finset.mem_filter.mp hx).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj', Finset.card_range] at hcard
  exact ⟨ext_head, ext_last, S.card, T.card, hSd, hSd', hTd, hTd', by omega⟩
lemma longer_of_perm (l : List V) (hnd : l.Nodup)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → l'.length ≤ l.length)
    (y : V) (hy : y ∉ l) {c : List V} (hc : c.Perm (y :: l)) (hch : c.IsChain G.Adj) : False := by
  have hnd' : c.Nodup := hc.nodup_iff.mpr (List.nodup_cons.2 ⟨hy, hnd⟩)
  have := hmax c hnd' hch
  rw [hc.length_eq] at this
  simp only [List.length_cons] at this
  omega
lemma no_insert (l : List V) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → l'.length ≤ l.length)
    (y : V) (hy : y ∉ l) (k : ℕ) (hk0 : 0 < k) (hk : k < l.length)
    (h1 : G.Adj (l[k - 1]'(by omega)) y) (h2 : G.Adj y (l[k]'hk)) : False := by
  refine longer_of_perm l hnd hmax y hy (c := l.take k ++ y :: l.drop k)
    (List.perm_middle.trans ?_) ?_
  · rw [List.take_append_drop]
  · refine List.isChain_append.2 ⟨hch.take _, ?_, ?_⟩
    · refine List.isChain_cons.2 ⟨?_, hch.drop _⟩
      intro z hz
      rw [List.head?_drop, List.getElem?_eq_getElem hk] at hz
      simp only [Option.mem_def, Option.some.injEq] at hz
      subst hz
      exact h2
    · intro x hx z hz
      rw [List.getLast?_take, if_neg (by omega)] at hx
      simp only [List.getElem?_eq_getElem (by omega : k - 1 < l.length), Option.some_or,
        Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
      subst hx hz
      exact h1
lemma lemma5ab [DecidableRel G.Adj] (hconn : G.Connected) (l : List V) (hne : l ≠ [])
    (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → l'.length ≤ l.length)
    (y : V) (hy : y ∉ l) (j : ℕ) (hj : j < l.length) (hadj : G.Adj y (l.getD j y)) :
    0 < j ∧ j + 1 < l.length ∧ ¬ G.Adj y (l.getD (j + 1) y) ∧ ¬ G.Adj y (l.getD (j - 1) y) ∧
      ¬ G.Adj (l.head hne) (l.getD (j + 1) y) ∧ ¬ G.Adj (l.getLast hne) (l.getD (j - 1) y) := by
  have hjd : l.getD j y = l[j] := List.getD_eq_getElem _ _ hj
  rw [hjd] at hadj
  have hlast : l.getLast hne = l[l.length - 1]'(by omega) := List.getLast_eq_getElem _
  have hhead : l.head hne = l[0]'(by omega) := by
    cases l with
    | nil => exact absurd rfl hne
    | cons a t => rfl
  have h0 : 0 < j := by
    by_contra h
    have hj0 : j = 0 := by omega
    subst hj0
    refine longer_of_perm l hnd hmax y hy (c := y :: l) (List.Perm.refl _) ?_
    refine List.IsChain.cons_of_ne_nil hne hch ?_
    rw [hhead]
    exact hadj
  have h1 : j + 1 < l.length := by
    by_contra h
    have hjl : j = l.length - 1 := by omega
    subst hjl
    refine longer_of_perm l hnd hmax y hy (c := l ++ [y]) (List.perm_append_comm.trans (List.Perm.refl _)) ?_
    refine List.isChain_append.2 ⟨hch, List.isChain_singleton _, ?_⟩
    intro x hx y' hy'
    rw [List.getLast?_eq_some_getLast hne] at hx
    simp at hx hy'
    subst hx hy'
    rw [hlast]
    exact hadj.symm
  refine ⟨h0, h1, ?_, ?_, ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ h1]
    intro hadj2
    exact no_insert l hnd hch hmax y hy (j + 1) (by omega) h1 (by simpa using hadj.symm) hadj2
  · rw [List.getD_eq_getElem _ _ (by omega : j - 1 < l.length)]
    intro hadj2
    exact no_insert l hnd hch hmax y hy j h0 hj hadj2.symm hadj
  · rw [List.getD_eq_getElem _ _ h1, hhead]
    intro hadj2
    refine longer_of_perm l hnd hmax y hy
      (c := y :: ((l.take (j + 1)).reverse ++ l.drop (j + 1))) ?_ ?_
    · refine List.Perm.cons _ ?_
      exact ((List.reverse_perm _).append_right _).trans (by rw [List.take_append_drop])
    · refine List.isChain_cons.2 ⟨?_, ?_⟩
      · intro z hz
        rw [List.head?_append, List.head?_reverse] at hz
        have e : (l.take (j + 1)).getLast? = some l[j] := by
          rw [List.getLast?_take]
          simp [List.getElem?_eq_getElem hj]
        rw [e] at hz
        simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hz
        subst hz
        exact hadj.symm.symm
      · refine List.isChain_append.2 ⟨?_, hch.drop _, ?_⟩
        · rw [List.isChain_reverse]
          exact (hch.take _).imp (fun a b h => h.symm)
        · intro x hx z hz
          rw [List.getLast?_reverse] at hx
          rw [List.head?_drop, List.getElem?_eq_getElem h1] at hz
          simp only [Option.mem_def, Option.some.injEq] at hx hz
          subst hz
          have : (l.take (j + 1)).head? = some l[0] := by
            rw [List.head?_take, if_neg (by omega), List.head?_eq_some_head hne, hhead]
          rw [this] at hx
          simp only [Option.some.injEq] at hx
          subst hx
          exact hadj2
  · rw [List.getD_eq_getElem _ _ (by omega : j - 1 < l.length), hlast]
    intro hadj2
    refine longer_of_perm l hnd hmax y hy
      (c := (l.take j ++ (l.drop j).reverse) ++ [y]) ?_ ?_
    · refine List.perm_append_singleton _ _ |>.trans (List.Perm.cons _ ?_)
      exact (List.Perm.append_left _ (List.reverse_perm _)).trans (by rw [List.take_append_drop])
    · have e1 : (l.take j).getLast? = some l[j - 1] := by
        rw [List.getLast?_take, if_neg (by omega)]
        simp [List.getElem?_eq_getElem (by omega : j - 1 < l.length)]
      have e2 : (l.drop j).reverse.head? = some l[l.length - 1] := by
        rw [List.head?_reverse, List.getLast?_drop, if_neg (by omega),
          List.getLast?_eq_some_getLast hne, hlast]
      refine List.isChain_append.2 ⟨?_, List.isChain_singleton _, ?_⟩
      · refine List.isChain_append.2 ⟨hch.take _, ?_, ?_⟩
        · rw [List.isChain_reverse]
          exact (hch.drop _).imp (fun a b h => h.symm)
        · intro x hx z hz
          rw [e1] at hx
          rw [e2] at hz
          simp only [Option.mem_def, Option.some.injEq] at hx hz
          subst hx hz
          exact hadj2.symm
      · intro x hx z hz
        simp at hz
        subst hz
        have e3 : (l.take j ++ (l.drop j).reverse).getLast? = some l[j] := by
          rw [List.getLast?_append, List.getLast?_reverse, List.head?_drop,
            List.getElem?_eq_getElem hj]
          rfl
        rw [e3] at hx
        simp only [Option.mem_def, Option.some.injEq] at hx
        subst hx
        exact hadj.symm
lemma dist_two (hconn : G.Connected) {y a b : V} (h1 : G.Adj y a) (h2 : G.Adj a b)
    (h3 : ¬ G.Adj y b) (h4 : b ≠ y) : G.dist y b = 2 := by
  have hle : G.dist y b ≤ 2 := by
    have := SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
    simpa using this
  have h0 : G.dist y b ≠ 0 := fun h => h4 ((hconn.dist_eq_zero_iff.mp h).symm)
  have h1' : G.dist y b ≠ 1 := fun h => h3 (SimpleGraph.dist_eq_one_iff_adj.mp h)
  omega
lemma lemma5c [DecidableRel G.Adj] (hconn : G.Connected) (l : List V)
    (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → l'.length ≤ l.length)
    (y : V) (hy : y ∉ l) (hN : ∀ z, G.Adj y z → z ∈ l) (hdeg : 1 ≤ G.degree y) :
    G.degree y + 2 ≤ distEven G y := by
  classical
  obtain ⟨z0, hz0⟩ : ∃ z, G.Adj y z := by
    have := hdeg
    rw [← card_neighborFinset_eq_degree] at this
    obtain ⟨z, hz⟩ := Finset.card_pos.mp this
    exact ⟨z, (mem_neighborFinset _ _ _).mp hz⟩
  have hne : l ≠ [] := List.ne_nil_of_mem (hN z0 hz0)
  set I := (Finset.range l.length).filter (fun i => G.Adj y (l.getD i y)) with hI
  have hmemI : ∀ i, i ∈ I ↔ i < l.length ∧ G.Adj y (l.getD i y) := by
    intro i
    simp only [hI, Finset.mem_filter, Finset.mem_range]
  have hab : ∀ i ∈ I, 0 < i ∧ i + 1 < l.length ∧ ¬ G.Adj y (l.getD (i + 1) y) ∧
      ¬ G.Adj y (l.getD (i - 1) y) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := (hmemI i).mp hi
    obtain ⟨a, b, c, d, -, -⟩ := lemma5ab hconn l hne hnd hch hmax y hy i hi1 hi2
    exact ⟨a, b, c, d⟩
  have hinj : ∀ i ∈ I, ∀ i' ∈ I, l.getD i y = l.getD i' y → i = i' := by
    intro i hi i' hi' h
    obtain ⟨hi1, -⟩ := (hmemI i).mp hi
    obtain ⟨hi1', -⟩ := (hmemI i').mp hi'
    rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi1'] at h
    exact hnd.getElem_inj_iff.mp h
  have hdegI : G.degree y = I.card := by
    rw [← card_neighborFinset_eq_degree]
    have : G.neighborFinset y = I.image (fun i => l.getD i y) := by
      ext w
      rw [mem_neighborFinset, Finset.mem_image]
      constructor
      · intro hw
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hN w hw)
        exact ⟨k, (hmemI k).mpr ⟨hk, by rw [List.getD_eq_getElem _ _ hk]; exact hw⟩,
          List.getD_eq_getElem _ _ hk⟩
      · rintro ⟨i, hi, rfl⟩
        exact ((hmemI i).mp hi).2
    rw [this, Finset.card_image_of_injOn hinj]
  have hIne : I.Nonempty := by
    rw [← Finset.card_pos, ← hdegI]
    omega
  set i0 := I.min' hIne with hi0
  have hi0I : i0 ∈ I := Finset.min'_mem _ _
  obtain ⟨hi0pos, hi0len, -, hi0pred⟩ := hab i0 hi0I
  have hadjl : ∀ i, i + 1 < l.length → G.Adj (l.getD i y) (l.getD (i + 1) y) := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi]
    exact hch.getElem i hi
  have hnotin : ∀ i, i < l.length → l.getD i y ≠ y := by
    intro i hi h
    apply hy
    rw [← h, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem _
  let T : Finset V := insert (l.getD (i0 - 1) y) (I.image (fun i => l.getD (i + 1) y))
  have hT2 : ∀ w ∈ T, G.dist y w = 2 := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · refine dist_two hconn (a := l.getD i0 y) ((hmemI i0).mp hi0I).2 ?_ hi0pred (hnotin _ (by omega))
      have := hadjl (i0 - 1) (by omega)
      rw [show i0 - 1 + 1 = i0 by omega] at this
      exact this.symm
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨-, hi2, hi3, -⟩ := hab i hi
      exact dist_two hconn (a := l.getD i y) ((hmemI i).mp hi).2 (hadjl i hi2) hi3
        (hnotin _ hi2)
  have hTcard : T.card = I.card + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn]
    · intro i hi i' hi' h
      obtain ⟨-, h1, -, -⟩ := hab i hi
      obtain ⟨-, h1', -, -⟩ := hab i' hi'
      simp only at h
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h1'] at h
      have := hnd.getElem_inj_iff.mp h
      omega
    · intro hmem
      obtain ⟨i, hi, hieq⟩ := Finset.mem_image.mp hmem
      obtain ⟨-, h1, -, -⟩ := hab i hi
      rw [List.getD_eq_getElem _ _ (by omega : i0 - 1 < l.length),
        List.getD_eq_getElem _ _ h1] at hieq
      have := hnd.getElem_inj_iff.mp hieq
      have hle := Finset.min'_le I i hi
      omega
  have hsub : insert y T ⊆ Finset.univ.filter (fun w => Even (G.dist y w)) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp
    · rw [hT2 w hw]
      exact even_two
  have hyT : y ∉ T := by
    intro hyT
    have := hT2 y hyT
    simp at this
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hyT] at this
  change _ ≤ distEven G y at this
  omega
lemma lemma3a (hconn : G.Connected) (v w : V) (hw : 3 ≤ G.dist v w)
    (u : V) (hu : G.Adj w u) : 2 ≤ G.dist v u := by
  by_contra hlt
  have h1 := hconn.dist_triangle (u := v) (v := u) (w := w)
  have h2 : G.dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hu.symm
  omega
lemma lemma3b [DecidableRel G.Adj] (hconn : G.Connected) (v : V)
    (hv : distEven G v ≤ 1 + secondSmallestDegree G) :
    (Finset.univ.filter (fun w => 2 ≤ G.dist v w)).card ≤ secondSmallestDegree G +
      (Finset.univ.filter (fun w => 3 ≤ G.dist v w ∧ Odd (G.dist v w))).card := by
  classical
  set E := Finset.univ.filter (fun w => Even (G.dist v w)) with hE
  have hEc : E.card = distEven G v := by
    simp only [hE, distEven]
  have hvE : v ∈ E := by simp [hE]
  have hsub : Finset.univ.filter (fun w => 2 ≤ G.dist v w) ⊆
      E.erase v ∪ Finset.univ.filter (fun w => 3 ≤ G.dist v w ∧ Odd (G.dist v w)) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [Finset.mem_union]
    rcases Nat.even_or_odd (G.dist v w) with he | ho
    · left
      rw [Finset.mem_erase]
      refine ⟨?_, by simp [hE, he]⟩
      rintro rfl
      simp at hw
    · right
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ho⟩
      rcases ho with ⟨k, hk⟩
      omega
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_erase_of_mem hvE
  omega
lemma caseA [Nontrivial V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hH : EvenBound G)
    (hn : Fintype.card V ≤ 2 * secondSmallestDegree G + 2)
    (x₀ : V) (hx0 : ∀ v, v ≠ x₀ → secondSmallestDegree G ≤ G.degree v)
    (l : List V) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → l'.length ≤ l.length)
    (hlt : l.length < Fintype.card V)
    (h1 : l.head hne ≠ x₀) (h2 : l.getLast hne ≠ x₀) : False := by
  classical
  obtain ⟨v0⟩ := (inferInstance : Nonempty V)
  set n := Fintype.card V with hn
  set σ := secondSmallestDegree G with hσ
  set a := l.head hne with ha
  set b := l.getLast hne with hb
  set m := l.length with hm
  have hm2 : 2 ≤ m := by
    obtain ⟨y, hy⟩ := hconn.preconnected.exists_adj_of_nontrivial v0
    have hh := hmax [v0, y] (by simp [hy.ne]) (by simpa using hy)
    simpa using hh
  obtain ⟨-, -, hsum, hdisj, hSd, hTd⟩ := lemma4 hconn l hne hnd hch hmax hlt hm2
  simp only [← ha, ← hb] at hsum hdisj hSd hTd
  have hxa : σ ≤ G.degree a := hx0 a h1
  have hxb : σ ≤ G.degree b := hx0 b h2
  have hsum' : G.degree a + G.degree b + 1 ≤ m := hsum
  have hmσ : m = 2 * σ + 1 := by omega
  have hnσ : n = m + 1 := by omega
  set f : ℕ → V := fun i => l.getD i a with hf
  have hf_get : ∀ i (hi : i < m), f i = l[i] := fun i hi => List.getD_eq_getElem _ _ hi
  have hf_mem : ∀ i, i < m → f i ∈ l := fun i hi => by rw [hf_get i hi]; exact List.getElem_mem _
  have hf_inj : ∀ i j, i < m → j < m → f i = f j → i = j := by
    intro i j hi hj h
    rw [hf_get i hi, hf_get j hj] at h
    exact hnd.getElem_inj_iff.mp h
  have hf_ex : ∀ w ∈ l, ∃ i, i < m ∧ f i = w := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    exact ⟨k, hk, hf_get k hk⟩
  have hf_adj : ∀ i, i + 1 < m → G.Adj (f i) (f (i + 1)) := by
    intro i hi
    rw [hf_get i (by omega), hf_get (i + 1) hi]
    exact hch.getElem i hi
  have hf0 : f 0 = a := by
    rw [hf_get 0 (by omega)]
    cases l with
    | nil => exact absurd rfl hne
    | cons x t => rfl
  set S := (Finset.range (m - 1)).filter (fun j => G.Adj a (f (j + 1))) with hS
  set T := (Finset.range (m - 1)).filter (fun j => G.Adj (f j) b) with hT
  have hSc : σ ≤ S.card := hxa.trans hSd
  have hTc : σ ≤ T.card := hxb.trans hTd
  have hdisjST : Disjoint S T := by
    refine Finset.disjoint_left.mpr (fun j h1 h2 => ?_)
    simp only [hS, hT, Finset.mem_filter, Finset.mem_range] at h1 h2
    exact hdisj j (by omega) h1.2 h2.2
  have hunion : S ∪ T = Finset.range (m - 1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx <;> exact (Finset.mem_filter.mp hx).1
    · rw [Finset.card_union_of_disjoint hdisjST, Finset.card_range]
      omega
  have hTcard : T.card = σ := by
    have hc := Finset.card_union_of_disjoint hdisjST
    rw [hunion, Finset.card_range] at hc
    omega
  have hpart : ∀ j, j + 1 < m → G.Adj a (f (j + 1)) ∨ G.Adj (f j) b := by
    intro j hj
    have : j ∈ S ∪ T := by rw [hunion]; simp; omega
    rcases Finset.mem_union.mp this with h | h
    · exact Or.inl (Finset.mem_filter.mp h).2
    · exact Or.inr (Finset.mem_filter.mp h).2
  have hexy : ∃ y, y ∉ l := by
    by_contra hcon
    push Not at hcon
    have h1 : l.toFinset = Finset.univ := by
      ext w
      simp [hcon w]
    have h2 := List.toFinset_card_of_nodup hnd
    rw [h1, Finset.card_univ] at h2
    omega
  obtain ⟨y, hy⟩ := hexy
  have hall : ∀ z, z ∈ l ∨ z = y := by
    intro z
    by_contra hcon
    push Not at hcon
    have hnd2 : (y :: z :: l).Nodup := by
      simp [hcon.2, hcon.1, hy, Ne.symm hcon.2, hnd]
    have := List.toFinset_card_of_nodup hnd2
    have h3 := Finset.card_le_univ (y :: z :: l).toFinset
    simp only [List.length_cons] at this
    omega
  have hNy : ∀ z, G.Adj y z → z ∈ l := by
    intro z hz
    rcases hall z with h | h
    · exact h
    · exact absurd (h ▸ hz) (G.loopless.irrefl y)
  have hdegy : 1 ≤ G.degree y := by
    obtain ⟨z, hz⟩ := hconn.preconnected.exists_adj_of_nontrivial y
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨z, (mem_neighborFinset _ _ _).mpr hz⟩
  have h5c := lemma5c hconn l hnd hch hmax y hy hNy hdegy
  have hyx0 : y = x₀ := by
    by_contra hne0
    have := hx0 y hne0
    have := hH y
    omega
  have hxy : ∀ w, w ≠ y → σ ≤ G.degree w := fun w hw => hx0 w (hyx0 ▸ hw)
  have hyN : ∀ w, G.Adj y w → G.Adj a w ∧ w ≠ a := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := hf_ex w (hNy w hw)
    have hy' : l.getD j y = f j := by
      rw [List.getD_eq_getElem _ _ hj, hf_get j hj]
    obtain ⟨h0, h1, -, -, -, h6⟩ := lemma5ab hconn l hne hnd hch hmax y hy j hj
      (by rw [hy']; exact hw)
    have hy1 : l.getD (j - 1) y = f (j - 1) := by
      rw [List.getD_eq_getElem _ _ (by omega), hf_get (j - 1) (by omega)]
    rw [← hb, hy1] at h6
    have h6' : ¬ G.Adj b (f (j - 1)) := h6
    refine ⟨?_, fun h => ?_⟩
    · rcases hpart (j - 1) (by omega) with h | h
      · rw [show j - 1 + 1 = j by omega] at h
        exact h
      · exact absurd h.symm h6'
    · have := hf_inj j 0 hj (by omega) (h.trans hf0.symm)
      omega
  have hd2 : ∀ u, u ≠ a → ¬ G.Adj a u → 2 ≤ G.dist a u := by
    intro u hu1 hu2
    have h0 : G.dist a u ≠ 0 := fun h => hu1 (hconn.dist_eq_zero_iff.mp h).symm
    have h1 : G.dist a u ≠ 1 := fun h => hu2 (SimpleGraph.dist_eq_one_iff_adj.mp h)
    omega
  have hay : G.dist a y = 2 := by
    obtain ⟨z, hz⟩ := hconn.preconnected.exists_adj_of_nontrivial y
    obtain ⟨hz1, -⟩ := hyN z hz
    refine dist_two hconn hz1 hz.symm ?_ ?_
    · intro h
      exact (hyN a h.symm).2 rfl
    · intro h
      exact hy (by rw [h]; exact List.head_mem hne)
  set Timg := T.image (fun i => f (i + 1)) with hTimg
  have hTi_card : Timg.card = σ := by
    rw [hTimg, Finset.card_image_of_injOn, hTcard]
    intro i hi i' hi' h
    have hi1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hi1' := Finset.mem_range.mp (Finset.mem_filter.mp hi').1
    have := hf_inj (i + 1) (i' + 1) (by omega) (by omega) h
    omega
  have hTimg_l : ∀ u ∈ Timg, u ∈ l := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact hf_mem _ (by omega)
  have hTimg_d : ∀ u ∈ Timg, 2 ≤ G.dist a u := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    have hi1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    apply hd2
    · intro h
      have := hf_inj (i + 1) 0 (by omega) (by omega) (h.trans hf0.symm)
      omega
    · intro h
      exact Finset.disjoint_left.mp hdisjST
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi1, h⟩) hi
  set U := Finset.univ.filter (fun w => 2 ≤ G.dist a w) with hU
  have hU_sub : U ⊆ insert y Timg := by
    intro u hu
    have hu2 : 2 ≤ G.dist a u := (Finset.mem_filter.mp hu).2
    rw [Finset.mem_insert]
    rcases hall u with hul | rfl
    · right
      obtain ⟨k, hk, rfl⟩ := hf_ex u hul
      have hk0 : k ≠ 0 := by
        rintro rfl
        rw [hf0] at hu2
        simp at hu2
      rcases hpart (k - 1) (by omega) with h | h
      · rw [show k - 1 + 1 = k by omega] at h
        have := SimpleGraph.dist_eq_one_iff_adj.mpr h
        omega
      · exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), h⟩, by rw [show k - 1 + 1 = k by omega]⟩
    · left; rfl
  have hyT : y ∉ Timg := fun h => hy (hTimg_l y h)
  have hU_card : σ + 1 ≤ U.card := by
    have : insert y Timg ⊆ U := by
      intro u hu
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu
      · omega
      · exact hTimg_d u hu
    have := Finset.card_le_card this
    rw [Finset.card_insert_of_notMem hyT] at this
    omega
  have h3b : U.card ≤ σ + (Finset.univ.filter
      (fun w => 3 ≤ G.dist a w ∧ Odd (G.dist a w))).card := lemma3b hconn a (hH a)
  obtain ⟨w, hwF⟩ : (Finset.univ.filter (fun w => 3 ≤ G.dist a w ∧ Odd (G.dist a w))).Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨-, hw3, -⟩ := (by simpa using hwF : True ∧ 3 ≤ G.dist a w ∧ Odd (G.dist a w))
  have hwy : w ≠ y := by
    rintro rfl
    omega
  have hwU : w ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hwT : w ∈ Timg := by
    rcases Finset.mem_insert.mp (hU_sub hwU) with h | h
    · exact absurd h hwy
    · exact h
  have hnb : G.neighborFinset w ⊆ Timg.erase w := by
    intro u hu
    rw [mem_neighborFinset] at hu
    have hu2 := lemma3a hconn a w hw3 u hu
    have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2⟩
    rw [Finset.mem_erase]
    refine ⟨hu.ne.symm, ?_⟩
    rcases Finset.mem_insert.mp (hU_sub huU) with rfl | h
    · exfalso
      have := SimpleGraph.dist_eq_one_iff_adj.mpr (hyN w hu.symm).1
      omega
    · exact h
  have hdw := Finset.card_le_card hnb
  rw [Finset.card_erase_of_mem hwT, hTi_card, card_neighborFinset_eq_degree] at hdw
  have := hxy w hwy
  have hpos : 0 < Timg.card := Finset.card_pos.mpr ⟨w, hwT⟩
  omega
lemma exists_out_edge (hconn : G.Connected) (l : List V) (hne : l ≠ []) (hnd : l.Nodup)
    (hlt : l.length < Fintype.card V) : ∃ v ∈ l, ∃ y, y ∉ l ∧ G.Adj v y := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, w ∉ l := by
    by_contra hcon
    push Not at hcon
    have h1 : l.toFinset = Finset.univ := by
      ext w
      simp [hcon w]
    have h2 := List.toFinset_card_of_nodup hnd
    rw [h1, Finset.card_univ] at h2
    omega
  obtain ⟨p⟩ := hconn (l.head hne) w
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {x | x ∈ l} (List.head_mem hne) hw
  exact ⟨d.fst, hd1, d.snd, hd2, d.adj⟩
lemma caseB_aux [Nontrivial V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hH : EvenBound G)
    (hn : Fintype.card V ≤ 2 * secondSmallestDegree G + 2)
    (x₀ : V) (hx0 : ∀ v, v ≠ x₀ → secondSmallestDegree G ≤ G.degree v)
    (t : List V) (hnd : (x₀ :: t).Nodup) (hch : (x₀ :: t).IsChain G.Adj)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → l'.length ≤ (x₀ :: t).length)
    (hlt : (x₀ :: t).length < Fintype.card V)
    (hall : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → l'.length = (x₀ :: t).length →
      ∀ h : l' ≠ [], l'.head h = x₀ ∨ l'.getLast h = x₀) : False := by
  classical
  obtain ⟨v0⟩ := (inferInstance : Nonempty V)
  have hne : (x₀ :: t) ≠ [] := List.cons_ne_nil _ _
  have hm2 : 2 ≤ (x₀ :: t).length := by
    obtain ⟨y, hy⟩ := hconn.preconnected.exists_adj_of_nontrivial v0
    have hh := hmax [v0, y] (by simp [hy.ne]) (by simpa using hy)
    simpa using hh
  obtain ⟨hext, hextL, hsum⟩ := lemma4 hconn (x₀ :: t) hne hnd hch hmax hlt hm2
  have hext' : ∀ y, G.Adj x₀ y → y ∈ x₀ :: t := hext
  have hdeg1 : 1 ≤ G.degree x₀ := by
    obtain ⟨z, hz⟩ := hconn.preconnected.exists_adj_of_nontrivial x₀
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨z, (mem_neighborFinset _ _ _).mpr hz⟩
  by_cases hdeg2 : 2 ≤ G.degree x₀
  · exfalso
    obtain ⟨j, hj2, hjm, hadjj⟩ : ∃ j, 2 ≤ j ∧ ∃ hj : j < (x₀ :: t).length,
        G.Adj x₀ (x₀ :: t)[j] := by
      have h1 : 1 < (G.neighborFinset x₀).card := by
        rw [card_neighborFinset_eq_degree]
        omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1
      rw [mem_neighborFinset] at hu hv
      obtain ⟨ku, hku, rfl⟩ := List.getElem_of_mem (hext' u hu)
      obtain ⟨kv, hkv, rfl⟩ := List.getElem_of_mem (hext' v hv)
      have hk0 : ∀ k (hk : k < (x₀ :: t).length), G.Adj x₀ (x₀ :: t)[k] → k ≠ 0 := by
        intro k hk h hk0
        subst hk0
        exact G.loopless.irrefl x₀ (by simpa using h)
      have hne' : ku ≠ kv := fun h => huv (by subst h; rfl)
      have h1 := hk0 ku hku hu
      have h2 := hk0 kv hkv hv
      by_cases hle : ku ≤ kv
      · exact ⟨kv, by omega, hkv, hv⟩
      · exact ⟨ku, by omega, hku, hu⟩
    set L := x₀ :: t with hL
    have e0 : (L.take j).getLast? = some L[j - 1] := by
      rw [List.getLast?_take, if_neg (by omega)]
      simp [List.getElem?_eq_getElem (by omega : j - 1 < L.length)]
    have e1 : (L.take j).head? = some x₀ := by
      rw [List.head?_take, if_neg (by omega)]
      rfl
    have hcperm : ((L.take j).reverse ++ L.drop j).Perm L :=
      ((List.reverse_perm _).append_right _).trans (by rw [List.take_append_drop])
    have hcch : ((L.take j).reverse ++ L.drop j).IsChain G.Adj := by
      refine List.isChain_append.2 ⟨?_, hch.drop _, ?_⟩
      · rw [List.isChain_reverse]
        exact (hch.take _).imp (fun a b h => h.symm)
      · intro x hx z hz
        rw [List.getLast?_reverse, e1] at hx
        rw [List.head?_drop, List.getElem?_eq_getElem hjm] at hz
        simp only [Option.mem_def, Option.some.injEq] at hx hz
        subst hx hz
        exact hadjj
    have hcne : (L.take j).reverse ++ L.drop j ≠ [] := by
      intro h
      have := hcperm.length_eq
      rw [h] at this
      simp at this
    have hcl := hcperm.length_eq
    have hhd : ((L.take j).reverse ++ L.drop j).head? = some L[j - 1] := by
      rw [List.head?_append, List.head?_reverse, e0]
      rfl
    have hlst : ((L.take j).reverse ++ L.drop j).getLast? = some L[L.length - 1] := by
      rw [List.getLast?_append, List.getLast?_drop, if_neg (by omega),
        List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
      rfl
    have hidx : ∀ k (hk : k < L.length), L[k] = x₀ → k = 0 := by
      intro k hk h
      have h0 : L[0]'(by omega) = x₀ := rfl
      exact hnd.getElem_inj_iff.mp (h.trans h0.symm)
    rcases hall _ (hcperm.nodup_iff.mpr hnd) hcch hcl hcne with h | h
    · have := (List.head?_eq_some_head hcne).symm.trans hhd
      simp only [Option.some.injEq] at this
      rw [this] at h
      have := hidx _ (by omega) h
      omega
    · have := (List.getLast?_eq_some_getLast hcne).symm.trans hlst
      simp only [Option.some.injEq] at this
      rw [this] at h
      have := hidx _ (by omega) h
      omega
  · have hdeg1' : G.degree x₀ = 1 := by omega
    exfalso
    have hht : t ≠ [] := by
      rintro rfl
      simp at hm2
    have hN1 : ∀ u, G.Adj x₀ u → u = t.head hht := by
      have hcard : (G.neighborFinset x₀).card ≤ 1 := by
        rw [card_neighborFinset_eq_degree]; omega
      intro u hu
      have hc : G.Adj x₀ (t.head hht) := by
        have := (List.isChain_cons.mp hch).1
        exact this _ (by simp [List.head?_eq_some_head hht])
      exact Finset.card_le_one.mp hcard u ((mem_neighborFinset _ _ _).mpr hu) _
        ((mem_neighborFinset _ _ _).mpr hc)
    obtain ⟨v, hv, y, hyl, hvy⟩ := exists_out_edge hconn (x₀ :: t) hne hnd hlt
    have hvx : v ≠ x₀ := by
      rintro rfl
      exact hyl (hext' y hvy)
    have hvt : v ∈ t := by
      rcases List.mem_cons.mp hv with h | h
      · exact absurd h hvx
      · exact h
    have hyt : y ∉ t := fun h => hyl (List.mem_cons_of_mem _ h)
    have hyx : y ≠ x₀ := fun h => hyl (h ▸ List.mem_cons_self)
    have hxt : x₀ ∉ t := (List.nodup_cons.mp hnd).1
    have hndt : t.Nodup := (List.nodup_cons.mp hnd).2
    have hcht : t.IsChain G.Adj := (List.isChain_cons.mp hch).2
    have hm3 : 2 ≤ t.length := by
      by_contra hlt2
      have hl1 : t.length = 1 := by
        have : t.length ≠ 0 := fun h => hht (List.length_eq_zero_iff.mp h)
        omega
      obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hl1
      simp only [List.mem_singleton] at hvt
      subst hvt
      have := hextL y (by simpa using hvy)
      exact hyl this
    have hmaxg : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∉ l' → l'.length ≤ t.length := by
      intro l' h1 h2 h3
      by_contra hcon
      push Not at hcon
      have hle := hmax l' h1 h2
      have hl' : l'.length = (x₀ :: t).length := by
        simp only [List.length_cons] at hle ⊢
        omega
      have hl'ne : l' ≠ [] := by
        rintro rfl
        simp at hcon
      rcases hall l' h1 h2 hl' hl'ne with h | h
      · exact h3 (h ▸ List.head_mem hl'ne)
      · exact h3 (h ▸ List.getLast_mem hl'ne)
    obtain ⟨-, -, s, t', hs, -, ht1, ht2, hst⟩ := lemma4g x₀ t hht hndt hcht hxt hmaxg
      ⟨v, hvt, y, hyt, hvy, hyx⟩ hm3
    have hcx : t.head hht ≠ x₀ := fun h => hxt (h ▸ List.head_mem hht)
    have hzx : t.getLast hht ≠ x₀ := fun h => hxt (h ▸ List.getLast_mem hht)
    have hlast_ne : t.getLast hht ≠ t.head hht := by
      intro heq
      cases t with
      | nil => exact hht rfl
      | cons h0 t2 =>
        have ht2 : t2 ≠ [] := by
          rintro rfl
          simp at hm3
        have hmem : (h0 :: t2).getLast hht ∈ t2 := by
          rw [List.getLast_cons ht2]
          exact List.getLast_mem ht2
        have hnd' := (List.nodup_cons.mp hndt).1
        apply hnd'
        have : (h0 :: t2).getLast hht = h0 := heq
        rw [← this]
        exact hmem
    have hcadj : G.Adj (t.head hht) x₀ := by
      have := (List.isChain_cons.mp hch).1
      exact (this _ (by simp [List.head?_eq_some_head hht])).symm
    have hzna : ¬ G.Adj (t.getLast hht) x₀ := by
      intro h
      exact hlast_ne (hN1 _ h.symm)
    have hdc := hx0 _ hcx
    have hdz := hx0 _ hzx
    have hs' := hs
    have ht2' := ht2 hzna
    have hlen : (x₀ :: t).length = t.length + 1 := rfl
    have hmσ : (x₀ :: t).length = 2 * secondSmallestDegree G + 1 := by omega
    obtain ⟨y', hy'⟩ : ∃ y', y' ∉ x₀ :: t := by
      by_contra hcon
      push Not at hcon
      have h1 : (x₀ :: t).toFinset = Finset.univ :=
        Finset.eq_univ_of_forall (fun w => List.mem_toFinset.mpr (hcon w))
      have h2 := List.toFinset_card_of_nodup hnd
      rw [h1, Finset.card_univ] at h2
      omega
    have hall' : ∀ z, z ∈ x₀ :: t ∨ z = y' := by
      intro z
      by_contra hcon
      push Not at hcon
      have hnd2 : (y' :: z :: (x₀ :: t)).Nodup := by
        simp [hcon.2, hcon.1, hy', Ne.symm hcon.2, hnd]
      have := List.toFinset_card_of_nodup hnd2
      have h3 := Finset.card_le_univ (y' :: z :: (x₀ :: t)).toFinset
      simp only [List.length_cons] at this
      omega
    have hNy : ∀ z, G.Adj y' z → z ∈ x₀ :: t := by
      intro z hz
      rcases hall' z with h | h
      · exact h
      · exact absurd (h ▸ hz) (G.loopless.irrefl y')
    have hdegy : 1 ≤ G.degree y' := by
      obtain ⟨z, hz⟩ := hconn.preconnected.exists_adj_of_nontrivial y'
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨z, (mem_neighborFinset _ _ _).mpr hz⟩
    have h5c := lemma5c hconn (x₀ :: t) hnd hch hmax y' hy' hNy hdegy
    have hy'x : y' ≠ x₀ := fun h => hy' (h ▸ List.mem_cons_self)
    have := hx0 y' hy'x
    have := hH y'
    omega
lemma caseB [Nontrivial V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hH : EvenBound G)
    (hn : Fintype.card V ≤ 2 * secondSmallestDegree G + 2)
    (x₀ : V) (hx0 : ∀ v, v ≠ x₀ → secondSmallestDegree G ≤ G.degree v)
    (l : List V) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → l'.length ≤ l.length)
    (hlt : l.length < Fintype.card V)
    (hall : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → l'.length = l.length →
      ∀ h : l' ≠ [], l'.head h = x₀ ∨ l'.getLast h = x₀) : False := by
  rcases hall l hnd hch rfl hne with h | h
  · cases l with
    | nil => exact hne rfl
    | cons a t =>
      have : a = x₀ := h
      subst this
      exact caseB_aux hconn hH hn a hx0 t hnd hch hmax hlt hall
  · have hrne : l.reverse ≠ [] := by simpa using hne
    have hrh : l.reverse.head hrne = x₀ := by
      rw [List.head_reverse]
      exact h
    have hrch : l.reverse.IsChain G.Adj := by
      rw [List.isChain_reverse]
      exact hch.imp (fun a b h => h.symm)
    cases hlr : l.reverse with
    | nil => exact hrne hlr
    | cons a t =>
      have ha : a = x₀ := by
        have : (a :: t).head (by simp) = x₀ := by simpa [hlr] using hrh
        exact this
      subst ha
      rw [hlr] at hrch
      have hlen : (a :: t).length = l.length := by rw [← hlr]; simp
      refine caseB_aux hconn hH hn a hx0 t (by rw [← hlr]; exact List.nodup_reverse.mpr hnd) hrch
        (fun l' h1 h2 => hlen ▸ hmax l' h1 h2) (hlen ▸ hlt) ?_
      intro l' h1 h2 h3 h4
      exact hall l' h1 h2 (h3.trans hlen) h4
theorem theorem_C [Nontrivial V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hH : EvenBound G)
    (hn : Fintype.card V ≤ 2 * secondSmallestDegree G + 2) :
    Traceable G := by
  classical
  obtain ⟨x₀, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun v : V => G.degree v)
    Finset.univ_nonempty
  have hx0 : ∀ v, v ≠ x₀ → secondSmallestDegree G ≤ G.degree v := by
    intro v hv
    rcases degree_pair (G := G) x₀ v (Ne.symm hv) with h | h
    · exact h.trans (hmin v (Finset.mem_univ v))
    · exact h
  obtain ⟨l, hne, hnd, hch, hmax⟩ := exists_longest (G := G)
  by_cases hlen : l.length = Fintype.card V
  · exact ham_of_list l hne hnd hch hlen
  exfalso
  have hlt : l.length < Fintype.card V := lt_of_le_of_ne hnd.length_le_card hlen
  by_cases hex : ∃ l' : List V, ∃ h : l' ≠ [], l'.Nodup ∧ l'.IsChain G.Adj ∧
      l'.length = l.length ∧ l'.head h ≠ x₀ ∧ l'.getLast h ≠ x₀
  · obtain ⟨l', h', hnd', hch', hlen', h1, h2⟩ := hex
    exact caseA hconn hH hn x₀ hx0 l' h' hnd' hch'
      (fun l'' a b => (hmax l'' a b).trans hlen'.symm.le) (hlen' ▸ hlt) h1 h2
  · push Not at hex
    refine caseB hconn hH hn x₀ hx0 l hne hnd hch hmax hlt ?_
    intro l' hnd' hch' hlen' h'
    by_cases h1 : l'.head h' = x₀
    · exact Or.inl h1
    · exact Or.inr (hex l' h' hnd' hch' hlen' h1)
end Paths
end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2
end

section
open Finset SimpleGraph Graph189UniversalCycle Graph189ExteriorDegreeCycle Graph189CutSides
namespace Graph189ModerateEight
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable_below_four (hc : G.Connected)
    (cap : MaxEvenBound G)
    (large : 7 ≤ G.secondSmallestDegree) (conn : 2 ≤ G.vertexConnectivity)
    (order : Fintype.card V+5<4*G.secondSmallestDegree) :
    Traceable G := by
  classical
  let k := G.secondSmallestDegree
  let n := Fintype.card V
  let s := G.vertexConnectivity
  change 7 ≤ k at large
  change 2 ≤ s at conn
  change n+5<4*k at order
  have upper (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by simpa only [Nat.add_comm] using upper v
  by_contra nontrace
  by_cases three : 3 ≤ s
  · have bound := Graph189RotationLinked.base_order nontrace point (l:=3) (by decide)
      three (by change 2*3+1 ≤ k; omega)
    change 4*(k-3+2) ≤ n+1 at bound
    omega
  have two : s=2 := by omega
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  have minimum := hz.symm
  have sd := connectivity_le_degree (G:=G) z
  change s ≤ G.degree z at sd
  by_cases lowTwo : G.degree z=2
  · exact nontrace (Graph189DegreeTwoOriginal.traceable hc cap conn z lowTwo large)
  have zthree : 3 ≤ G.degree z := by omega
  by_cases H : ∃ a b, ∃ p : (G.induce {x : V | x≠z}).Walk a b, p.IsHamiltonian
  · obtain ⟨a,b,p,hp⟩ := H
    have low := low_of_traceable_minimum_deletion (by change 5 ≤ k; omega) point nontrace z minimum p hp
    have bound := Graph189ExteriorGap.order_of_traceable_low_deletion z low point nontrace p hp
      (s:=3) (by decide) (by change 2*3 ≤ k; omega) zthree
    change 4*(k-3+2) ≤ n+1 at bound
    omega
  have max := (secondDegree_le_completeAt_minDegree (G:=G) z minimum).trans ((completeAt G z).minDegree_le_degree z)
  rw [completeAt_degree_self] at max
  change k ≤ n-1 at max
  have room : G.vertexConnectivity < Fintype.card V-1 := by change s < n-1; omega
  by_cases free : ∀ T : Finset V, T.card=G.vertexConnectivity → z∈T →
      (G.induce {v : V | v∉T}).Connected
  · have connK := completeAt_connectivity_add_one z room free
    have bound := Graph189RotationLinked.minimum_order z minimum nontrace H point (l:=3)
      (by decide) (by change s+1 ≤ _ at connK; omega) (by change 2*3+1 ≤ k; omega)
    change 4*(k-3+2)-1 ≤ n at bound
    omega
  push Not at free
  obtain ⟨T,size,zin,bad⟩ := free
  have survive : ∃ t, t∉T := by
    by_contra! all
    have eq := eq_univ_iff_forall.mpr all
    rw [eq,card_univ] at size
    change n=s at size
    omega
  obtain ⟨A,B,cut⟩ := exists_cutSides_of_disconnected T survive bad
  have sep := cut.anchor_degree (fun L h => connected_after_smaller_deletion L (h.trans_eq size)) upper zin
  change k+1 ≤ G.degree z+T.card at sep
  change T.card=s at size
  have near : k ≤ G.minDegree+1 := by omega
  have complete : ∃ w : V, 3≤(completeAt G w).vertexConnectivity ∧ k≤(completeAt G w).minDegree := by
    by_cases tie : k ≤ G.minDegree
    · obtain ⟨w,gain⟩ := Graph189CriticalConnectivity.exists_completion (G:=G) room
        (by change 3*s<2*(G.minDegree+1); omega)
      change s+1 ≤ _ at gain
      exact ⟨w,by omega,tie.trans (minDegree_le_completeAt w)⟩
    have eq : G.degree z+1=k := by omega
    obtain ⟨w,wz,miss,gain⟩ := Graph189AtomNonneighbor.free_nonneighbor z cut size zin room
      (by change 3*s<2*(G.minDegree+1); omega) (by change G.degree z < k; omega)
      (by change G.degree z+s ≤ k+1; omega)
    change s+1 ≤ _ at gain
    exact ⟨w,by omega,Graph189AtomNonneighbor.repaired_minDegree z w wz miss eq⟩
  obtain ⟨w,gain,minK⟩ := complete
  have bound := Graph189RepairedConeOrder.order_three w large nontrace point
    (by change k<2*G.minDegree; omega) gain minK
  change 4*(k-3+2)-1 ≤ n at bound
  omega
theorem original_below_four (hc : G.Connected)
    (cap : MaxEvenBound G)
    (large : 7 ≤ G.secondSmallestDegree) (order : Fintype.card V+5<4*G.secondSmallestDegree) :
    Traceable G := by
  classical
  have point (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  by_cases short : Fintype.card V≤2*G.secondSmallestDegree+2
  · exact OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2.theorem_C hc point short
  by_cases del : ∀ v : V, (G.induce {u | u ≠ v}).Connected
  · exact traceable_below_four hc cap large (Graph189ParentConnectivity.two_of_deletions hc (by omega) del) order
  push Not at del
  exact Graph189CutH1.cut_vertex_case G hc point (by omega) del
theorem original_moderate (hc : G.Connected)
    (cap : MaxEvenBound G)
    (large : 8 ≤ G.secondSmallestDegree) (order : Fintype.card V≤3*G.secondSmallestDegree+2) :
    Traceable G :=
  original_below_four hc cap (by omega) (by omega)
end Graph189ModerateEight
end

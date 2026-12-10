import Conjectures.Erdos.P1016.CycleWeights


/-! Even-subgraph and outside-word probabilities. A pair of compatible
coordinate prescriptions has a correlation factor determined by component
counts after deleting the observed edges. The edge labels may be parallel
and loops are allowed. -/

namespace PancyclicPaper

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {X Y : Type*} [AddCommGroup X] [Module Bit X] [Fintype X]
    [AddCommGroup Y] [Module Bit Y] [Fintype Y]

theorem density_of_surjective_linear (P : X →ₗ[Bit] Y) (hs : Function.Surjective P)
    (A : Finset Y) (B : Finset X) (same : ∀ x, x ∈ B ↔ P x ∈ A) :
    (B.dens : ℝ) = A.dens := by
  classical
  let := Fintype.ofFinite P.ker
  have hk : Fintype.card P.ker ≠ 0 := Fintype.card_ne_zero
  have hf (y : Y) : (univ.filter fun x : X ↦ P x = y).card = Fintype.card P.ker := by
    obtain ⟨x,rfl⟩ := hs y
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (P.toAddMonoidHom.fiberEquivKer x)
  have count (S : Finset Y) :
      (univ.filter fun x : X ↦ P x ∈ S).card = S.card * Fintype.card P.ker := by
    rw [← sum_card_fiberwise_eq_card_filter]
    exact sum_const_nat fun y _ ↦ hf y
  have hall : Fintype.card X = Fintype.card Y * Fintype.card P.ker := by
    simpa using count univ
  have hB : B = univ.filter (fun x : X ↦ P x ∈ A) := by ext x; simp [same]
  simp only [hB, dens, NNRat.cast_div, NNRat.cast_natCast, count, hall, Nat.cast_mul]
  field_simp
  push_cast
  ring

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

def componentsAfter (ends : E → Sym2 V) (S : Finset E) :=
  Nat.card (underlyingGraph (remaining ends S)).ConnectedComponent

omit [Fintype V] in
theorem matching_union (ends : E → Sym2 V) (S T : Finset E)
    [Fintype (evenSpace ends)] (x : evenSpace ends) :
    matchingValues (observeEdges ends (S ∪ T)) x =
      matchingValues (observeEdges ends S) x ∩ matchingValues (observeEdges ends T) x := by
  ext z
  simp only [matchingValues, mem_inter, mem_filter, mem_univ, true_and, funext_iff]
  constructor
  · intro h
    exact ⟨fun i ↦ h ⟨i.val, mem_union_left _ i.prop⟩, fun i ↦ h ⟨i.val,mem_union_right _ i.prop⟩⟩
  · rintro ⟨hS,hT⟩ i
    rcases mem_union.mp i.prop with h | h
    · exact hS ⟨i.val,h⟩
    · exact hT ⟨i.val,h⟩

/-- This expression for the exponent applies to arbitrary edge observations.
For cuts at two connected regions its value is the number of links minus one. -/
theorem pair_probability_of_components (ends : E → Sym2 V) (S T : Finset E)
    [Fintype (evenSpace ends)] (x : evenSpace ends) (e : ℕ)
    (he : e + componentsAfter ends S + componentsAfter ends T = (S ∩ T).card +
      Nat.card (underlyingGraph ends).ConnectedComponent + componentsAfter ends (S ∪ T)) :
    ((matchingValues (observeEdges ends S) x ∩
      matchingValues (observeEdges ends T) x).dens : ℝ) =
      (2:ℝ)^e * ((matchingValues (observeEdges ends S) x).dens : ℝ) *
        ((matchingValues (observeEdges ends T) x).dens : ℝ) := by
  have hS := observation_rank ends S
  have hT := observation_rank ends T
  have hU := observation_rank ends (S ∪ T)
  have hst := card_union_add_card_inter S T
  dsimp [componentsAfter] at he
  have hr : Module.finrank Bit (observeEdges ends S).range +
      Module.finrank Bit (observeEdges ends T).range =
      e + Module.finrank Bit (observeEdges ends (S ∪ T)).range := by omega
  rw [← matching_union]
  simp only [matchingValues_density]
  field_simp
  simpa only [pow_add, mul_comm, mul_assoc, mul_left_comm] using congrArg (fun n ↦ (2:ℝ)^n) hr

theorem pair_probability_le_of_components (ends : E → Sym2 V) (S T : Finset E)
    [Fintype (evenSpace ends)] (x : evenSpace ends) (b : ℕ)
    (hb : (S ∩ T).card + Nat.card (underlyingGraph ends).ConnectedComponent +
      componentsAfter ends (S ∪ T) ≤ b + componentsAfter ends S + componentsAfter ends T) :
    ((matchingValues (observeEdges ends S) x ∩ matchingValues (observeEdges ends T) x).dens : ℝ) ≤
      (2:ℝ)^b * ((matchingValues (observeEdges ends S) x).dens : ℝ) *
        ((matchingValues (observeEdges ends T) x).dens : ℝ) := by
  have hS := observation_rank ends S
  have hT := observation_rank ends T
  have hU := observation_rank ends (S ∪ T)
  have hst := card_union_add_card_inter S T
  dsimp [componentsAfter] at hb
  have hr : Module.finrank Bit (observeEdges ends S).range +
      Module.finrank Bit (observeEdges ends T).range ≤
      b + Module.finrank Bit (observeEdges ends (S ∪ T)).range := by omega
  rw [← matching_union]
  simp only [matchingValues_density]
  field_simp
  simpa only [pow_add, mul_comm, mul_assoc, mul_left_comm] using
    (pow_le_pow_right₀ (show 1 ≤ (2:ℝ) by norm_num) hr)

variable (G : SimpleGraph V) [Fintype G.edgeSet]

private theorem word_preimage {W C : Finset (Sym2 V)} (hC : (C : Set (Sym2 V)) ⊆ G.edgeSet)
    (hW : Disjoint C W) (z : evenSpace (Subtype.val : G.edgeSet → Sym2 V)) :
    (outsideMap G W).rangeRestrict z ∈ containsEdges G W C ↔
      ∀ e : G.edgeSet, e.val ∈ C → z.val e = 1 := by
  simp only [containsEdges, mem_filter, mem_univ, true_and]
  constructor
  · intro h e he
    let i : outsideEdges G W := ⟨e,mem_filter.mpr ⟨mem_univ _,Finset.disjoint_left.mp hW he⟩⟩
    exact (mem_outsideWordSet G _ i).mp (h he)
  · intro h a ha
    let e : G.edgeSet := ⟨a,hC ha⟩
    let i : outsideEdges G W := ⟨e,mem_filter.mpr ⟨mem_univ _,Finset.disjoint_left.mp hW ha⟩⟩
    exact (mem_outsideWordSet G _ i).mpr (h e ha)

/-- A single cycle outside the marked set is selected with probability
at least its inverse-power weight, in the sample space of outside words. -/
theorem outside_cycle_probability {W C : Finset (Sym2 V)} (hc : isCycleSet G C)
    (hW : Disjoint C W) : cycleWeight C ≤ ((containsEdges G W C).dens : ℝ) := by
  classical
  obtain ⟨v,c,hc,rfl⟩ := hc
  have hC : (c.edges.toFinset : Set (Sym2 V)) ⊆ G.edgeSet := fun e h ↦
    c.edges_subset_edgeSet (List.mem_toFinset.mp h)
  simp only [cycleWeight,List.toFinset_card_of_nodup hc.edges_nodup,Walk.length_edges]
  refine (probability_contains_cycle G c hc).trans_eq (density_of_surjective_linear
    (outsideMap G W).rangeRestrict (outsideMap G W).surjective_rangeRestrict _ _ ?_)
  intro z
  rw [word_preimage G hC hW]
  simp [closed_trail_edge G c hc.isTrail]

end
end PancyclicPaper


/-! Packing disjoint cycles gives a small set of vertices meeting all
cycles in a family. Summing the vertex weight estimate over that set
controls the total weight of exceptional partners. -/

namespace PancyclicPaper

open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

def cycleVertices (C : Finset (Sym2 V)) : Finset V :=
  univ.filter fun v ↦ ∃ e ∈ C, v ∈ e

variable (G : SimpleGraph V)

theorem cycle_vertex_count_le {C : Finset (Sym2 V)} (hc : isCycleSet G C) :
    (cycleVertices C).card ≤ C.card := by
  obtain ⟨v,c,hc,rfl⟩ := hc
  have hsub : cycleVertices c.edges.toFinset ⊆ c.support.tail.toFinset := by
    intro u hu
    obtain ⟨e,he,hu⟩ := (mem_filter.mp hu).2
    have hsup : u ∈ c.support := by
      induction e using Sym2.inductionOn with
      | _ a b =>
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · exact c.fst_mem_support_of_mem_edges (List.mem_toFinset.mp he)
        · exact c.snd_mem_support_of_mem_edges (List.mem_toFinset.mp he)
    apply List.mem_toFinset.mpr
    rcases c.mem_support_iff.mp hsup with rfl | hh
    · exact c.end_mem_tail_support hc.not_nil
    · exact hh
  simpa [List.toFinset_card_of_nodup hc.edges_nodup] using
    (card_le_card hsub).trans (List.toFinset_card_le _)

theorem cycle_vertices_nonempty {C : Finset (Sym2 V)} (hc : isCycleSet G C) :
    (cycleVertices C).Nonempty := by
  obtain ⟨v,c,hc,rfl⟩ := hc
  exact ⟨v,mem_filter.mpr ⟨mem_univ _,s(v,c.snd),
    List.mem_toFinset.mpr (c.mk_start_snd_mem_edges hc.not_nil), Sym2.mem_mk_left ..⟩⟩

omit [Fintype V] in
theorem disjoint_packing_cover {ι : Type*} [DecidableEq ι] (F : Finset ι)
    (verts : ι → Finset V) (hne : ∀ i ∈ F, (verts i).Nonempty) :
    ∃ S ⊆ F, (S : Set ι).PairwiseDisjoint verts ∧
      ∀ i ∈ F, ∃ v ∈ S.biUnion verts, v ∈ verts i := by
  let choices := F.powerset.filter fun s : Finset ι ↦ (s : Set ι).PairwiseDisjoint verts
  have hem : ∅ ∈ choices := by simp [choices]
  obtain ⟨S,hS,hmax⟩ := choices.exists_max_image card ⟨_,hem⟩
  obtain ⟨hsub,hdis⟩ := mem_filter.mp hS
  refine ⟨S,mem_powerset.mp hsub,hdis,?_⟩
  intro i hi
  by_contra! miss
  have hnot : i ∉ S := by
    intro h
    obtain ⟨v,hv⟩ := hne i hi
    exact miss v (mem_biUnion.mpr ⟨i,h,hv⟩) hv
  have hnew : insert i S ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi (mem_powerset.mp hsub)), ?_⟩
    rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem hnot]
    exact ⟨hdis,fun k hk ↦ Finset.disjoint_left.mpr fun v hv hk' ↦
      miss v (mem_biUnion.mpr ⟨k,hk,hk'⟩) hv⟩
  have h := hmax _ hnew
  simp [card_insert_of_notMem hnot] at h

variable [DecidableRel G.Adj]

/-- If a family of cycles of length at most L contains at most b
vertex-disjoint members, its total weight is at most b L² / 2^s. -/
theorem packed_cycle_weight {s L b : ℕ} (hg : noShortCycle G (2*s)) (hd : ∀ v, G.degree v ≤ 3)
    (F : Finset (Finset (Sym2 V))) (hF : ∀ C ∈ F, isCycleSet G C ∧ C.card ≤ L)
    (hpack : ∀ S ⊆ F, (S : Set (Finset (Sym2 V))).PairwiseDisjoint cycleVertices → S.card ≤ b) :
    ∑ C ∈ F, cycleWeight C ≤ b*(L:ℝ)^2 / 2^s := by
  obtain ⟨S,hsub,hdis,hcover⟩ := disjoint_packing_cover F cycleVertices
    (fun C h ↦ cycle_vertices_nonempty G (hF C h).1)
  let U := S.biUnion cycleVertices
  have hsize : U.card ≤ b*L := (card_biUnion_le_card_mul S cycleVertices L
    (fun C h ↦ (cycle_vertex_count_le G (hF C (hsub h)).1).trans (hF C (hsub h)).2)).trans
      (Nat.mul_le_mul_right _ (hpack S hsub hdis))
  choose anchor ha hc using hcover
  let f (C : Finset (Sym2 V)) : Option V := if h : C ∈ F then some (anchor C h) else none
  have him : (F : Set (Finset (Sym2 V))).MapsTo f (U.image some) := fun C h ↦ by
    have hC : C ∈ F := h
    exact mem_image.mpr ⟨anchor C hC,ha C hC,by simp [f,hC]⟩
  have per (v : V) : ∑ C ∈ F.filter (fun C ↦ f C = some v), cycleWeight C ≤ L / (2:ℝ)^s := by
    apply local_cycle_weight G hg hd v
    intro C h
    obtain ⟨hC,he⟩ := mem_filter.mp h
    have he' : anchor C hC = v := by simpa [f,hC] using he
    have hv := hc C hC
    rw [he'] at hv
    obtain ⟨e,he,hv⟩ := (mem_filter.mp hv).2
    exact ⟨root_cycle_at_endpoint G (hF C hC).1 he hv,(hF C hC).2⟩
  rw [← sum_fiberwise_of_maps_to him, sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  calc
    _ ≤ ∑ _v ∈ U, (L:ℝ)/2^s := sum_le_sum fun v _ ↦ per v
    _ = (U.card:ℝ) * (L/2^s) := by simp
    _ ≤ ((b:ℝ)*L) * (L/2^s) := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by positivity)
    _ = _ := by ring

end
end PancyclicPaper


/-! Counting disjoint connected separators by triples of terminals. The
cubic bound suffices in estimates with an exponentially small vertex
weight and avoids choosing a spanning forest after contraction. -/

namespace PancyclicPaper

open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} (H : SimpleGraph V)

/-- Spanning graph in which vertices of the specified set are isolated. -/
def away (B : Finset V) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ u ∉ B ∧ v ∉ B
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

def connectedRegion (B : Finset V) : Prop :=
  (H.induce (B : Set V)).Connected

private theorem connected_away {B C : Finset V} (hc : connectedRegion H B)
    (hdis : Disjoint B C) {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    (away H C).Reachable x y := by
  let inc : H.induce (B : Set V) →g away H C :=
    ⟨Subtype.val, fun {a b} hab ↦ ⟨hab,Finset.disjoint_left.mp hdis a.prop,
      Finset.disjoint_left.mp hdis b.prop⟩⟩
  exact (hc.preconnected ⟨x,hx⟩ ⟨y,hy⟩).map inc

private theorem reaches_blocker {t : V} {B C : Finset V} (hdis : Disjoint B C)
    (hno : ∀ x ∈ C, ¬(away H B).Reachable t x) {b : V} (hb : b ∈ B) (hr : H.Reachable t b) :
    ∃ v ∈ B, (away H C).Reachable t v := by
  have walk {x y : V} (p : H.Walk x y) (hy : y ∈ B) (hB : (away H B).Reachable t x)
      (hC : (away H C).Reachable t x) : ∃ v ∈ B, (away H C).Reachable t v := by
    induction p with
    | nil => exact ⟨_,hy,hC⟩
    | @cons u v w a q ih =>
      by_cases hu : u ∈ B
      · exact ⟨u,hu,hC⟩
      have hnu : u ∉ C := fun h ↦ hno u h hB
      by_cases hv : v ∈ B
      · have edge : (away H C).Adj u v := ⟨a,hnu,Finset.disjoint_left.mp hdis hv⟩
        exact ⟨v,hv,hC.trans edge.reachable⟩
      have edge : (away H B).Adj u v := ⟨a,hu,hv⟩
      have hr₁ := hB.trans edge.reachable
      have edge' : (away H C).Adj u v := ⟨a,hnu,fun h ↦ hno v h hr₁⟩
      exact ih hy hr₁ (hC.trans edge'.reachable)
  exact walk hr.some hb .rfl .rfl

/-- Each terminal reaches the region, and deleting it separates every
pair of the three terminals. -/
def separatesThree (B : Finset V) (t : Fin 3 → V) : Prop :=
  (∀ i, ∃ b ∈ B, H.Reachable (t i) b) ∧
    ∀ i j, i ≠ j → ¬(away H B).Reachable (t i) (t j)

/-- A single ordered triple can witness separation by at most one member
of a vertex-disjoint family of connected regions. -/
theorem different_separator_triples {B C : Finset V} (hb : connectedRegion H B)
    (hc : connectedRegion H C) (hd : Disjoint B C) (t : Fin 3 → V)
    (h : separatesThree H B t) : ¬ separatesThree H C t := by
  intro h'
  let hits (i : Fin 3) := ∃ v ∈ C, (away H B).Reachable (t i) v
  have one {i j} (hi : hits i) (hj : hits j) : i = j := by
    by_contra hn
    obtain ⟨u,hu,hru⟩ := hi
    obtain ⟨v,hv,hrv⟩ := hj
    exact h.2 i j hn <| hru.trans ((connected_away H hc hd.symm hu hv).trans hrv.symm)
  have two : ∃ i j : Fin 3, i ≠ j ∧ ¬hits i ∧ ¬hits j := by
    by_cases h₀ : hits 0
    · exact ⟨1,2,by decide,fun h₁ ↦ (by decide : (0:Fin 3) ≠ 1) (one h₀ h₁),
        fun h₂ ↦ (by decide : (0:Fin 3) ≠ 2) (one h₀ h₂)⟩
    by_cases h₁ : hits 1
    · exact ⟨0,2,by decide,h₀,fun h₂ ↦ (by decide : (1:Fin 3) ≠ 2) (one h₁ h₂)⟩
    exact ⟨0,1,by decide,h₀,h₁⟩
  obtain ⟨i,j,hij,hi,hj⟩ := two
  have access (k) (hn : ¬hits k) : ∃ v ∈ B, (away H C).Reachable (t k) v := by
    obtain ⟨b,hb,hr⟩ := h.1 k
    exact reaches_blocker H hd (fun v hv hh ↦ hn ⟨v,hv,hh⟩) hb hr
  obtain ⟨u,hu,hr⟩ := access i hi
  obtain ⟨v,hv,hr'⟩ := access j hj
  exact h'.2 i j hij <| hr.trans ((connected_away H hb hd hu hv).trans hr'.symm)

/-- Terminals are indexed separately so that different attachments may
represent parallel boundary edges. The bound counts ordered triples. -/
theorem count_separating_regions {T : Type*} [Fintype T] (terminal : T → V)
    (F : Finset (Finset V)) (hreg : ∀ B ∈ F, connectedRegion H B)
    (hdis : (F : Set (Finset V)).PairwiseDisjoint id)
    (hw : ∀ B ∈ F, ∃ t : Fin 3 → T, separatesThree H B (terminal ∘ t)) :
    F.card ≤ Fintype.card T ^ 3 := by
  choose triple ht using hw
  let code (B : F) := triple B.val B.prop
  have hinj : Function.Injective code := by
    rintro ⟨B,hB⟩ ⟨C,hC⟩ he
    apply Subtype.ext
    by_contra hn
    have eq : triple B hB = triple C hC := he
    exact different_separator_triples H (hreg _ hB) (hreg _ hC) (hdis hB hC hn)
      _ (ht B hB) (eq.symm ▸ ht C hC)
  simpa using Fintype.card_le_of_injective code hinj

/-- Count the components left after deletion that contain an accessible
terminal. With a separate leaf for each boundary edge, a direct link to
the deleted region contributes its own component. -/
def terminalBranches {T : Type*} [Fintype T] (terminal : T → V) (B : Finset V) :
    Finset (away H B).ConnectedComponent :=
  (univ.filter fun t ↦ ∃ b ∈ B, H.Reachable (terminal t) b).image
    (fun t ↦ (away H B).connectedComponentMk (terminal t))

theorem terminal_branch_mem {T : Type*} [Fintype T] (terminal : T → V) (B : Finset V) (t : T)
    (hr : ∃ b ∈ B, H.Reachable (terminal t) b) :
    (away H B).connectedComponentMk (terminal t) ∈ terminalBranches H terminal B :=
  mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,hr⟩,rfl⟩

theorem three_branches_witness {T : Type*} [Fintype T] (terminal : T → V) (B : Finset V)
    (h : 3 ≤ (terminalBranches H terminal B).card) :
    ∃ t : Fin 3 → T, separatesThree H B (terminal ∘ t) := by
  classical
  let Q := terminalBranches H terminal B
  have hcard : Fintype.card (Fin 3) ≤ Fintype.card Q := by simpa using h
  obtain ⟨f⟩ := (Function.Embedding.nonempty_of_card_le hcard)
  have witness (i : Fin 3) := mem_image.mp (show (f i).val ∈ terminalBranches H terminal B from (f i).prop)
  choose t ht he using witness
  refine ⟨t,(fun i ↦ (mem_filter.mp (ht i)).2),?_⟩
  intro i j hij hr
  apply hij
  apply f.injective
  apply Subtype.ext
  exact (he i).symm.trans ((ConnectedComponent.sound hr).trans (he j))

theorem exceptional_branch_count {T : Type*} [Fintype T] (terminal : T → V)
    (F : Finset (Finset V)) (hreg : ∀ B ∈ F, connectedRegion H B)
    (hdis : (F : Set (Finset V)).PairwiseDisjoint id)
    (hbranches : ∀ B ∈ F, 3 ≤ (terminalBranches H terminal B).card) :
    F.card ≤ Fintype.card T ^ 3 :=
  count_separating_regions H terminal F hreg hdis
    fun B h ↦ three_branches_witness H terminal B (hbranches B h)

end
end PancyclicPaper


/-! For two connected, edge-disjoint observations, the components that
touch both regions bound the correlation. Each such component supplies a
different terminal branch at the second region. -/

namespace PancyclicPaper

open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (ends : E → Sym2 V)

abbrev graphAfter (S : Finset E) := underlyingGraph (remaining ends S)

def graphOfLabels (S : Finset E) : SimpleGraph V := fromEdgeSet (ends '' (S : Set E))

def labelVertices (S : Finset E) : Finset V := univ.filter fun v ↦ ∃ e ∈ S, v ∈ ends e

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem restore_labels {S T : Finset E} (hd : Disjoint S T) :
    graphAfter ends S = graphAfter ends (S ∪ T) ⊔ graphOfLabels ends T := by
  ext u v
  constructor
  · rintro ⟨⟨⟨e,hs⟩,he⟩,huv⟩
    by_cases ht : e ∈ T
    · exact Or.inr ⟨⟨e,ht,he⟩,huv⟩
    · exact Or.inl ⟨⟨⟨e,by simp [hs,ht]⟩,he⟩,huv⟩
  · rintro (⟨⟨⟨e,h⟩,he⟩,hne⟩ | ⟨⟨e,h⟩,hne⟩)
    · exact ⟨⟨⟨e,fun hs ↦ h (mem_union_left _ hs)⟩,he⟩,hne⟩
    · exact ⟨⟨⟨e,Finset.disjoint_right.mp hd h.1⟩,h.2⟩,hne⟩

def mutualComponents (S T : Finset E) : Finset (graphAfter ends (S ∪ T)).ConnectedComponent :=
  touchedComponents _ (labelVertices ends S) ∩ touchedComponents _ (labelVertices ends T)

/-- Prescribing compatible edge coordinates in the two regions has joint
probability at most 2^b times the product if at most b+1 components are
incident to both regions after removal of the two label sets. -/
theorem region_pair_bound [Fintype (evenSpace ends)] (hG : (underlyingGraph ends).Connected)
    {S T : Finset E} (hd : Disjoint S T)
    (hS : carriedBy (graphOfLabels ends S) (labelVertices ends S))
    (hT : carriedBy (graphOfLabels ends T) (labelVertices ends T))
    (b : ℕ) (hshared : (mutualComponents ends S T).card ≤ b+1) (x : evenSpace ends) :
    ((matchingValues (observeEdges ends S) x ∩ matchingValues (observeEdges ends T) x).dens : ℝ) ≤
      (2:ℝ)^b * ((matchingValues (observeEdges ends S) x).dens : ℝ) *
        ((matchingValues (observeEdges ends T) x).dens : ℝ) := by
  let H := graphAfter ends (S ∪ T)
  let A := touchedComponents H (labelVertices ends S)
  let B := touchedComponents H (labelVertices ends T)
  have mT := merge_component_count H _ _ hT
  have mS := merge_component_count H _ _ hS
  have t1 : H ⊔ graphOfLabels ends T = graphAfter ends S := (restore_labels ends hd).symm
  have s1 : H ⊔ graphOfLabels ends S = graphAfter ends T := by
    simpa only [H,union_comm S T] using (restore_labels ends hd.symm).symm
  rw [t1] at mT
  rw [s1] at mS
  have union_bound : (A ∪ B).card ≤ Nat.card H.ConnectedComponent := by
    let := Fintype.ofFinite H.ConnectedComponent
    simpa [Nat.card_eq_fintype_card] using (A ∪ B).card_le_univ
  have total := card_union_add_card_inter A B
  apply pair_probability_le_of_components
  have hempty : S ∩ T = ∅ := disjoint_iff_inter_eq_empty.mp hd
  rw [hempty,card_empty,zero_add,card_connectedComponent_eq_one_iff.mpr hG]
  change 1 + Nat.card H.ConnectedComponent ≤ b + Nat.card (graphAfter ends S).ConnectedComponent +
    Nat.card (graphAfter ends T).ConnectedComponent
  change (A ∩ B).card ≤ _ at hshared
  change _ + A.card = _ at mS
  change _ + B.card = _ at mT
  omega

omit [Fintype E] in
private theorem away_le_joint (S T : Finset E) :
    away (graphAfter ends S) (labelVertices ends T) ≤ graphAfter ends (S ∪ T) := by
  intro u v h
  obtain ⟨⟨⟨⟨e,hs⟩,he⟩,hne⟩,hu,_⟩ := h
  have hu' : u ∈ ends e := by
    change ends e = s(u,v) at he
    rw [he]; exact Sym2.mem_mk_left ..
  have ht : e ∉ T := fun hh ↦ hu (mem_filter.mpr ⟨mem_univ _,e,hh,hu'⟩)
  exact ⟨⟨⟨e,by simp [hs,ht]⟩,he⟩,hne⟩

omit [Fintype E] in
/-- Use the vertices of S as terminals in the graph with the edges of S
removed. Deleting the vertices of T separates all the mutual components
seen from these terminals. -/
theorem mutual_le_terminal_branches (S T : Finset E) :
    (mutualComponents ends S T).card ≤ (terminalBranches (graphAfter ends S)
      (Subtype.val : labelVertices ends S → V) (labelVertices ends T)).card := by
  let U := graphAfter ends (S ∪ T)
  let H := graphAfter ends S
  let B := labelVertices ends T
  let F := mutualComponents ends S T
  have leH : U ≤ H := by
    intro u v h
    obtain ⟨⟨⟨e,he⟩,huv⟩,hn⟩ := h
    exact ⟨⟨⟨e,fun h ↦ he (mem_union_left _ h)⟩,huv⟩,hn⟩
  have terminal (c : F) : ∃ a : labelVertices ends S, U.connectedComponentMk a = c.val :=
    let ⟨v,hv,he⟩ := mem_image.mp (mem_inter.mp c.prop).1
    ⟨⟨v,hv⟩,he⟩
  choose rep hrep using terminal
  let code (c : F) := (away H B).connectedComponentMk (rep c).val
  have hin (c : F) : code c ∈ terminalBranches H (Subtype.val : labelVertices ends S → V) B := by
    obtain ⟨w,hw,he⟩ := mem_image.mp (mem_inter.mp c.prop).2
    exact terminal_branch_mem H _ B (rep c) ⟨w,hw,
      (ConnectedComponent.exact ((hrep c).trans he.symm)).mono leH⟩
  apply card_le_card_of_injective (f := fun c : F ↦ ⟨code c,hin c⟩)
  intro c d h
  apply Subtype.ext
  have hr : (away H B).Reachable (rep c).val (rep d).val :=
    ConnectedComponent.exact (congrArg Subtype.val h)
  exact (hrep c).symm.trans ((ConnectedComponent.sound (hr.mono (away_le_joint ends S T))).trans (hrep d))

omit [Fintype V] [DecidableEq V] in
theorem carried_region {K H : SimpleGraph V} {B : Finset V}
    (h : carriedBy K B) (hle : K ≤ H) : connectedRegion H B := by
  obtain ⟨b,hb⟩ := h.1
  apply (H.induce (B : Set V)).connected_iff_exists_forall_reachable.mpr
  refine ⟨⟨b,hb⟩,?_⟩
  intro w
  obtain ⟨p⟩ := h.2.2 b hb w.val w.prop
  have stay {u v : V} (p : K.Walk u v) (hu : u ∈ B) : ∀ t ∈ p.support, t ∈ B := by
    induction p with
    | nil => simpa using hu
    | cons a q ih =>
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hu
      · exact ih (h.2.1 a).2 t ht
  let q := p.mapLe hle
  have hs : ∀ t ∈ q.support, t ∈ (B : Set V) := by simpa [q] using stay p hb
  exact (q.induce _ hs).reachable

omit [Fintype E] in
/-- Disjoint exceptional partners of one edge region are polynomially
bounded in the number of its vertices, uniformly in the ambient graph.
In particular the number does not grow with the total graph order. -/
theorem exceptional_region_packing (S : Finset E) (F : Finset (Finset E))
    (hdis : (F : Set (Finset E)).PairwiseDisjoint (labelVertices ends))
    (hreg : ∀ T ∈ F, carriedBy (graphOfLabels ends T) (labelVertices ends T))
    (hST : ∀ T ∈ F, Disjoint S T)
    (hex : ∀ T ∈ F, 3 ≤ (mutualComponents ends S T).card) :
    F.card ≤ (labelVertices ends S).card^3 := by
  let vert := labelVertices ends
  let H := graphAfter ends S
  have hinj : (F : Set (Finset E)).InjOn vert := by
    intro A hA B hB he
    by_contra hn
    obtain ⟨v,hv⟩ := (hreg A hA).1
    exact Finset.disjoint_left.mp (hdis hA hB hn) hv (show v ∈ vert B from he ▸ hv)
  have hvreg (B) (hB : B ∈ F.image vert) : connectedRegion H B := by
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hB
    apply carried_region (hreg T hT)
    rw [show H = _ from restore_labels ends (hST T hT)]
    exact le_sup_right
  have hvdis : (F.image vert : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
    exact hdis ha hb (fun eq ↦ hn (congrArg vert eq))
  rw [← card_image_of_injOn hinj]
  apply (exceptional_branch_count H (Subtype.val : vert S → V) (F.image vert) hvreg hvdis _).trans_eq
  · simp [vert]
  · intro B hB
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hB
    exact (hex T hT).trans (mutual_le_terminal_branches ends S T)

end
end PancyclicPaper


/-! Probability bound for cycles of moderate length. Each indicator is
weighted to have mean aᵢ. Exceptional partners are controlled by their
total weight, which is bounded separately using graph geometry. -/

namespace PancyclicPaper

open Finset
open scoped Classical
noncomputable section
variable {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq Ω]

theorem weighted_avoidance (F : Finset Ω) (A : ι → Finset Ω)
    (havoid : ∀ i, Disjoint F (A i))
    (a : ι → ℝ) (hpos : ∀ i, 0 < a i) (hprob : ∀ i, a i ≤ ((A i).dens : ℝ))
    (bad : ι → Finset ι) (H η : ℝ)
    (hgood : ∀ i j, i ≠ j → j ∉ bad i → ((A i ∩ A j).dens : ℝ) ≤
      2*((A i).dens:ℝ)*((A j).dens:ℝ))
    (hbad : ∀ i j, i ≠ j → j ∈ bad i → ((A i ∩ A j).dens : ℝ) ≤
      H*((A i).dens:ℝ)*((A j).dens:ℝ))
    (hH : 0 ≤ H) (hload : ∀ i, H*(∑ j ∈ bad i, a j) ≤ η) (hμ : 0 < ∑ i, a i) :
    (F.dens : ℝ) ≤ 1/2 + (1+η)/(4*(∑ i, a i)) := by
  classical
  let p (i) := ((A i).dens : ℝ)
  let w (i) := a i / p i
  have hp (i) : 0 < p i := (hpos i).trans_le (hprob i)
  have hw (i) : 0 ≤ w i := div_nonneg (hpos i).le (hp i).le
  have hw1 (i) : w i ≤ 1 := (div_le_one (hp i)).mpr (hprob i)
  have cancel (i) : w i * p i = a i := div_mul_cancel₀ _ (hp i).ne'
  have pair (i j) (t : ℝ) (h : ((A i ∩ A j).dens : ℝ) ≤ t * p i * p j) :
      (w i*w j)*((A i ∩ A j).dens : ℝ) ≤ t*a i*a j := by
    apply (mul_le_mul_of_nonneg_left h (mul_nonneg (hw i) (hw j))).trans_eq
    rw [← cancel i,← cancel j]
    ring
  refine avoidance_of_pair_sum F A havoid w hμ (sum_congr rfl fun i _ ↦ cancel i) ?_
  have row (i) : ∑ j, (w i*w j)*((A i ∩ A j).dens : ℝ) ≤
      (2*a i)*(∑ j, a j) + a i*(1+η) := by
    calc
      _ ≤ ∑ j, (((2*a i)*a j + if j ∈ bad i then (a i*H)*a j else 0) +
          if j = i then a i else 0) := by
        apply sum_le_sum
        intro j _
        have hbase : 0 ≤ 2*a i*a j := by positivity [hpos i, hpos j]
        have htail : 0 ≤ (a i*H)*a j := mul_nonneg (mul_nonneg (hpos i).le hH) (hpos j).le
        by_cases he : j = i
        · subst j
          have hii : (w i*w i)*((A i ∩ A i).dens : ℝ) ≤ a i := by
            rw [inter_self, mul_assoc, show w i*((A i).dens:ℝ) = a i from cancel i]
            exact (mul_le_mul_of_nonneg_right (hw1 i) (hpos i).le).trans_eq (one_mul _)
          rw [ite_eq_left rfl]
          split_ifs <;> linarith
        · by_cases hj : j ∈ bad i
          · have hh := pair i j H (hbad i j (Ne.symm he) hj)
            simp only [ite_eq_left hj, ite_eq_right he, add_zero]
            linarith [show H*a i*a j = a i*H*a j by ring]
          · simpa [he,hj] using pair i j 2 (hgood i j (Ne.symm he) hj)
      _ = (2*a i)*(∑ j, a j) + ((a i*H)*(∑ j ∈ bad i, a j) + a i) := by
        simp [sum_add_distrib,← mul_sum,add_assoc]
      _ ≤ _ := by
        have hl := mul_le_mul_of_nonneg_left (hload i) (hpos i).le
        linarith only [hl,show a i*(H*∑ j ∈ bad i, a j) = a i*H*(∑ j ∈ bad i, a j) by ring,
          show a i*(1+η) = a i + a i*η by ring]
  apply (sum_le_sum fun i _ ↦ row i).trans_eq
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum]
  ring

end
end PancyclicPaper


/-! Observing all the edges of a short cycle has a feasible prescription,
including for a loop or a parallel-edge cycle. For a disjoint family the
component bound controls the number of exceptional partners. -/

namespace PancyclicPaper

open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (ends : E → Sym2 V) [Fintype (evenSpace ends)]

def selectedLabels (S : Finset E) : Finset (evenSpace ends) :=
  univ.filter fun z ↦ ∀ e ∈ S, z.val e = 1

omit [Fintype V] in
theorem selectedLabels_eq {S : Finset E} {x : evenSpace ends}
    (hx : x ∈ selectedLabels ends S) :
    selectedLabels ends S = matchingValues (observeEdges ends S) x := by
  have hx' := (mem_filter.mp hx).2
  ext y
  simp only [selectedLabels,matchingValues,mem_filter,mem_univ,true_and]
  constructor
  · intro hy
    exact funext fun e ↦ (hy e.val e.prop).trans (hx' e.val e.prop).symm
  · intro hy e he
    exact (congrFun hy (⟨e,he⟩ : S)).trans (hx' e he)

omit [Fintype V] in
theorem selectedLabels_density {S : Finset E} (h : (selectedLabels ends S).Nonempty) :
    1/(2:ℝ)^S.card ≤ ((selectedLabels ends S).dens:ℝ) := by
  obtain ⟨z,hz⟩ := h
  rw [selectedLabels_eq ends hz]
  exact probability_of_edge_values ends S z

theorem selectedLabels_pair (hc : (underlyingGraph ends).Connected) {S T : Finset E}
    (hd : Disjoint S T) (hS : carriedBy (graphOfLabels ends S) (labelVertices ends S))
    (hT : carriedBy (graphOfLabels ends T) (labelVertices ends T)) {b : ℕ}
    (hb : (mutualComponents ends S T).card ≤ b+1) :
    (((selectedLabels ends S ∩ selectedLabels ends T).dens):ℝ) ≤
      (2:ℝ)^b * ((selectedLabels ends S).dens:ℝ) * ((selectedLabels ends T).dens:ℝ) := by
  rcases (selectedLabels ends S ∩ selectedLabels ends T).eq_empty_or_nonempty with he | ⟨z,hz⟩
  · rw [he]; simp; positivity
  · obtain ⟨hs,ht⟩ := mem_inter.mp hz
    rw [selectedLabels_eq ends hs,selectedLabels_eq ends ht]
    exact region_pair_bound ends hc hd hS hT b hb z

omit [Fintype E] [DecidableEq E] [Fintype (evenSpace ends)] in
theorem labels_disjoint_of_vertices {S T : Finset E}
    (hd : Disjoint (labelVertices ends S) (labelVertices ends T)) : Disjoint S T := by
  refine Finset.disjoint_left.mpr fun e hs ht ↦ ?_
  obtain ⟨⟨u,v⟩,he⟩ := Sym2.mk_surjective (ends e)
  have hv : u ∈ ends e := he ▸ Sym2.mem_mk_left u v
  exact Finset.disjoint_left.mp hd (mem_filter.mpr ⟨mem_univ u,e,hs,hv⟩)
    (mem_filter.mpr ⟨mem_univ u,e,ht,hv⟩)

/-- A nonempty family of vertex-disjoint feasible regions of at most D
edges and M vertices. This applies to cycles in a labelled multigraph. -/
theorem disjoint_region_avoidance (hc : (underlyingGraph ends).Connected)
    (F : Finset (Finset E)) (hn : F.Nonempty) (D M : ℕ)
    (hdis : (F : Set (Finset E)).PairwiseDisjoint (labelVertices ends))
    (hreg : ∀ S ∈ F, carriedBy (graphOfLabels ends S) (labelVertices ends S))
    (hsize : ∀ S ∈ F, S.card ≤ D ∧ (labelVertices ends S).card ≤ M)
    (hfeas : ∀ S ∈ F, (selectedLabels ends S).Nonempty)
    (B : Finset (evenSpace ends)) (havoid : ∀ S ∈ F, Disjoint B (selectedLabels ends S)) :
    (B.dens:ℝ) ≤ 1/2 + ((M:ℝ)^3+1)*2^D/(4*F.card) := by
  classical
  let A (i : F) := selectedLabels ends i.val
  let exc (i : F) := F.filter fun T ↦ T ≠ i.val ∧ 3 ≤ (mutualComponents ends i.val T).card
  let bad (i : F) : Finset F := insert i (univ.filter fun j ↦ j.val ∈ exc i)
  have hbad (i : F) : (bad i).card ≤ M^3+1 := by
    have incl : exc i ⊆ F := filter_subset ..
    have hp := exceptional_region_packing ends i.val (exc i) (fun _ hA _ hB hn ↦ hdis (incl hA) (incl hB) hn)
      (fun T h ↦ hreg T (incl h))
      (fun T h ↦ labels_disjoint_of_vertices ends
        (hdis i.prop (incl h) (Ne.symm (mem_filter.mp h).2.1)))
      (fun T h ↦ (mem_filter.mp h).2.2)
    have hinj : (univ.filter fun j : F ↦ j.val ∈ exc i).card ≤ (exc i).card :=
      card_le_card_of_injOn Subtype.val (fun j h ↦ (mem_filter.mp h).2)
        Subtype.val_injective.injOn
    exact (card_insert_le ..).trans (Nat.add_le_add_right
      (hinj.trans (hp.trans (Nat.pow_le_pow_left (hsize _ i.prop).2 _))) 1)
  have lower : (F.card:ℝ)/(2:ℝ)^D ≤ ∑ i, ((A i).dens:ℝ) := by
    calc
      _ = ∑ _i : F, 1/(2:ℝ)^D := by simp [div_eq_mul_inv]
      _ ≤ _ := sum_le_sum fun i _ ↦
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (hsize _ i.prop).1)).trans
          (selectedLabels_density ends (hfeas _ i.prop))
  have hN : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hn
  have hμ : 0 < ∑ i, ((A i).dens:ℝ) := (div_pos hN (by positivity)).trans_le lower
  refine (avoidance_of_sparse_pairs B A (fun i ↦ havoid _ i.prop) bad (M^3+1) hbad ?_ hμ).trans ?_
  · intro i j hj
    have hji : j ≠ i := fun eq ↦ hj (eq ▸ mem_insert_self ..)
    have hdiff : j.val ≠ i.val := fun eq ↦ hji (Subtype.ext eq)
    have hcount : (mutualComponents ends i.val j.val).card ≤ 2 := by
      by_contra! hh
      exact hj (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨j.prop,hdiff,hh⟩⟩))
    simpa only [pow_one] using selectedLabels_pair ends hc
      (labels_disjoint_of_vertices ends (hdis i.prop j.prop (Ne.symm hdiff)))
      (hreg _ i.prop) (hreg _ j.prop) (b := 1) hcount
  · simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    apply add_le_add_right
    calc
      _ ≤ ((M:ℝ)^3+1) / (4*(F.card/(2:ℝ)^D)) := by gcongr
      _ = _ := by field_simp

end
end PancyclicPaper


/-! Applying the region count to genuine cycle events in the original
graph. The resulting sparse-packing estimate uses only connectivity. -/

namespace PancyclicPaper
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]

abbrev edgeEnds := (Subtype.val : G.edgeSet → Sym2 V)

def edgeLabels (C : Finset (Sym2 V)) : Finset G.edgeSet := univ.filter fun e ↦ e.val ∈ C

omit [Fintype V] in
theorem cycle_labels_image {C : Finset (Sym2 V)} (h : isCycleSet G C) :
    (edgeLabels G C).image (edgeEnds G) = C := by
  obtain ⟨v,p,hp,rfl⟩ := h
  ext e
  constructor
  · rintro he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hj).2
  · intro he
    let j : G.edgeSet := ⟨e,p.edges_subset_edgeSet (List.mem_toFinset.mp he)⟩
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩

theorem cycle_label_vertices {C : Finset (Sym2 V)} (h : isCycleSet G C) :
    labelVertices (edgeEnds G) (edgeLabels G C) = cycleVertices C := by
  conv_rhs => rw [← cycle_labels_image G h]
  ext v
  simp [labelVertices, cycleVertices]

theorem cycle_label_region {C : Finset (Sym2 V)} (hc : isCycleSet G C) :
    carriedBy (graphOfLabels (edgeEnds G) (edgeLabels G C)) (labelVertices (edgeEnds G) (edgeLabels G C)) := by
  rw [cycle_label_vertices G hc]
  have im := cycle_labels_image G hc
  have imset := congrArg (fun t : Finset (Sym2 V) ↦ (t : Set (Sym2 V))) im
  simp only [coe_image] at imset
  rw [graphOfLabels,imset]
  obtain ⟨v,p,hp,rfl⟩ := hc
  have eq : fromEdgeSet (p.edges.toFinset : Set (Sym2 V)) = p.toSubgraph.spanningCoe := by
    rw [← fromEdgeSet_edgeSet p.toSubgraph.spanningCoe]
    simp [Walk.edgeSet, Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph]
  rw [eq]
  have support {x} (hx : x ∈ cycleVertices p.edges.toFinset) : x ∈ p.support := by
    obtain ⟨e,he,hx⟩ := (mem_filter.mp hx).2
    induction e using Sym2.inductionOn with
    | _ a b =>
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact p.fst_mem_support_of_mem_edges (List.mem_toFinset.mp he)
      · exact p.snd_mem_support_of_mem_edges (List.mem_toFinset.mp he)
  refine ⟨⟨v,mem_filter.mpr ⟨mem_univ _,s(v,p.snd),List.mem_toFinset.mpr
    (p.mk_start_snd_mem_edges hp.not_nil),Sym2.mem_mk_left ..⟩⟩,?_,?_⟩
  · intro u w h
    have he := List.mem_toFinset.mpr (Walk.adj_toSubgraph_iff_mem_edges.mp h)
    exact ⟨mem_filter.mpr ⟨mem_univ _,_,he,Sym2.mem_mk_left ..⟩,
      mem_filter.mpr ⟨mem_univ _,_,he,Sym2.mem_mk_right ..⟩⟩
  · intro u hu w hw
    let q := p.transfer p.toSubgraph.spanningCoe (by simp [Subgraph.edgeSet_spanningCoe,Walk.edgeSet_toSubgraph])
    exact (q.takeUntil u (by simpa [q] using support hu)).reachable.symm.trans
      (q.takeUntil w (by simpa [q] using support hw)).reachable

def evenForest (W : Finset (Sym2 V)) : Finset (evenSpace (edgeEnds G)) :=
  univ.filter fun z ↦ (outsideMap G W).rangeRestrict z ∈ forestWords G W

theorem evenForest_density (W : Finset (Sym2 V)) : ((evenForest G W).dens:ℝ) = forestFraction G W := by
  rw [forestFraction_as_density]
  exact density_of_surjective_linear _ (outsideMap G W).surjective_rangeRestrict _ _
    (fun _ ↦ by simp [evenForest])

theorem selected_cycle_excludes_forest {C W : Finset (Sym2 V)} (hc : isCycleSet G C)
    (hw : Disjoint C W) : Disjoint (evenForest G W) (selectedLabels (edgeEnds G) (edgeLabels G C)) := by
  apply Finset.disjoint_left.mpr
  intro z hz hs
  have hf := (mem_filter.mp ((mem_filter.mp hz).2)).2
  apply hf C _ hc
  intro e he
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ((cycle_labels_image G hc).symm ▸ he)
  let a : outsideEdges G W := ⟨j,mem_filter.mpr ⟨mem_univ _,Finset.disjoint_left.mp hw he⟩⟩
  exact (mem_outsideWordSet G _ a).mpr ((mem_filter.mp hs).2 j hj)

omit [Fintype V] in
theorem cycle_selection_feasible {C : Finset (Sym2 V)} (hc : isCycleSet G C) :
    (selectedLabels (edgeEnds G) (edgeLabels G C)).Nonempty := by
  obtain ⟨v,p,hp,rfl⟩ := hc
  refine ⟨closedVector G p,mem_filter.mpr ⟨mem_univ _,fun e he ↦ ?_⟩⟩
  have h := List.mem_toFinset.mp ((mem_filter.mp he).2)
  simp [closed_trail_edge G p hp.isTrail,h]

theorem short_disjoint_forest (hG : G.Connected) (W : Finset (Sym2 V))
    (F : Finset (Finset (Sym2 V))) (hn : F.Nonempty) (D : ℕ)
    (hd : (F : Set (Finset (Sym2 V))).PairwiseDisjoint cycleVertices)
    (hf : ∀ C ∈ F, isCycleSet G C ∧ Disjoint C W ∧ C.card ≤ D) :
    forestFraction G W ≤ 1/2 + ((D:ℝ)^3+1)*2^D/(4*F.card) := by
  let S := F.image (edgeLabels G)
  have hinj : (F : Set (Finset (Sym2 V))).InjOn (edgeLabels G) := by
    intro C hC T hT he
    rw [← cycle_labels_image G (hf _ hC).1, ← cycle_labels_image G (hf _ hT).1, he]
  have hS (i) (hi : i ∈ S) : ∃ C ∈ F, edgeLabels G C = i := mem_image.mp hi
  have hconn : (underlyingGraph (edgeEnds G)).Connected := by simpa [underlyingGraph,edgeEnds] using hG
  rw [← evenForest_density,← card_image_of_injOn hinj]
  apply disjoint_region_avoidance (edgeEnds G) hconn S (hn.image _) D D
  · intro i hi j hj hne
    obtain ⟨C,hC,rfl⟩ := hS _ hi
    obtain ⟨T,hT,rfl⟩ := hS _ hj
    change Disjoint (labelVertices _ _) (labelVertices _ _)
    rw [cycle_label_vertices G (hf _ hC).1,cycle_label_vertices G (hf _ hT).1]
    exact hd hC hT (fun e ↦ hne (congrArg _ e))
  · intro i hi
    obtain ⟨C,hC,rfl⟩ := hS _ hi
    exact cycle_label_region G (hf _ hC).1
  · intro i hi
    obtain ⟨C,hC,rfl⟩ := hS _ hi
    obtain ⟨hc,_,hle⟩ := hf _ hC
    have hcard := congrArg card (cycle_labels_image G hc)
    rw [card_image_of_injective _ Subtype.val_injective] at hcard
    exact ⟨hcard.trans_le hle, (cycle_label_vertices G hc ▸ cycle_vertex_count_le G hc).trans hle⟩
  · intro i hi
    obtain ⟨C,hC,rfl⟩ := hS _ hi
    exact cycle_selection_feasible G (hf _ hC).1
  · intro i hi
    obtain ⟨C,hC,rfl⟩ := hS _ hi
    exact selected_cycle_excludes_forest G (hf _ hC).1 (hf _ hC).2.1

end
end PancyclicPaper


/-! When the forest probability exceeds one half, a small set of vertices
meets every short cycle outside the marked edges. The induced graph on the
remaining vertices can be used with the non-backtracking trace estimate. -/

namespace PancyclicPaper
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]

theorem short_cycle_removal (hG : G.Connected) (W : Finset (Sym2 V)) (D : ℕ) (ε : ℝ)
    (hε : 0 < ε) (hforest : 1/2 + ε ≤ forestFraction G W) :
    ∃ U : Finset V, (U.card:ℝ) * (4*ε) ≤ (D:ℝ)*(D^3+1)*2^D ∧
      noShortCycle ((G.deleteEdges W).induce ((U : Set V)ᶜ)) D := by
  let F := univ.filter fun C : Finset (Sym2 V) ↦ isCycleSet G C ∧ Disjoint C W ∧ C.card ≤ D
  have spec (C) (h : C ∈ F) := (mem_filter.mp h).2
  obtain ⟨S,hsub,hdis,hcover⟩ := disjoint_packing_cover F cycleVertices
    (fun C h ↦ cycle_vertices_nonempty G (spec C h).1)
  let U := S.biUnion cycleVertices
  have hcard : U.card ≤ S.card*D := card_biUnion_le_card_mul S _ D
    (fun C h ↦ (cycle_vertex_count_le G (spec _ (hsub h)).1).trans (spec _ (hsub h)).2.2)
  refine ⟨U,?_,?_⟩
  · by_cases he : S = ∅
    · simp [U,he]; positivity
    have hn := Finset.nonempty_iff_ne_empty.mpr he
    have hh := hforest.trans (short_disjoint_forest G hG W S hn D hdis (fun C h ↦ spec C (hsub h)))
    have hN : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hn
    have hmul := (le_div_iff₀ (by positivity : (0:ℝ) < 4*S.card)).mp
      (le_of_add_le_add_left hh)
    calc
      _ ≤ ((S.card:ℝ)*D)*(4*ε) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (D:ℝ)*(ε*(4*S.card)) := by ring
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg D)
  · let H := G.deleteEdges (W : Set (Sym2 V))
    let J := away H U
    have hle : J ≤ G := fun _ _ h ↦ h.1.1
    let inc : H.induce ((U : Set V)ᶜ) →g J :=
      ⟨Subtype.val,fun {u v} h ↦ ⟨h,u.prop,v.prop⟩⟩
    intro v p hp
    by_contra! hl
    let q := p.map inc
    have hq : q.IsCycle := hp.map Subtype.val_injective
    have hmem (e) (he : e ∈ q.edges.toFinset) : e ∈ J.edgeSet :=
      q.edges_subset_edgeSet (List.mem_toFinset.mp he)
    have hW : Disjoint q.edges.toFinset W := by
      apply Finset.disjoint_left.mpr
      intro e he
      induction e using Sym2.inductionOn with
      | _ a b => exact (deleteEdges_adj.mp (hmem _ he).1).2
    have hF : q.edges.toFinset ∈ F := by
      refine mem_filter.mpr ⟨mem_univ _,⟨v.val,q.mapLe hle,hq.mapLe _,by simp⟩,hW,?_⟩
      rw [List.toFinset_card_of_nodup hq.edges_nodup,Walk.length_edges]
      simpa [q] using hl
    obtain ⟨u,hu,hc⟩ := hcover _ hF
    obtain ⟨e,he,hue⟩ := (mem_filter.mp hc).2
    induction e using Sym2.inductionOn with
    | _ a b =>
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · exact (hmem _ he).2.1 hu
      · exact (hmem _ he).2.2 hu

end
end PancyclicPaper


/-! Numeric hypotheses for applying the simple-graph forest estimate at
each induction threshold. All logarithms in the forest estimate are real
binary logarithms. -/

namespace PancyclicPaper
noncomputable section

def forestAccuracy (j : ℕ) := 20 * 2^(j+4)

private theorem double_le_pow (n : ℕ) : 2*n ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n => rw [pow_succ]; omega

theorem scale_height_lower {base : ℕ} (hb : 2^(2^forestAccuracy 0) ≤ base) (j : ℕ) :
    2^(2^forestAccuracy j) ≤ scale base j := by
  induction j with
  | zero => exact hb
  | succ j ih =>
    have ha : forestAccuracy (j+1) = 2*forestAccuracy j := by
      simp only [forestAccuracy,show j+1+4 = (j+4)+1 by omega,pow_succ]; ring
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (double_le_pow (forestAccuracy j))
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    rw [ha]
    omega

private theorem log_lower_of_pow {a : ℕ} {x : ℝ} (h : (2:ℝ)^a ≤ x) : (a:ℝ) ≤ Real.logb 2 x := by
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h
  simpa [Real.logb_pow] using hh

theorem forest_accuracy_at_scale {base j r : ℕ} (hb : 2^(2^forestAccuracy 0) ≤ base)
    (hr : scale base (j+1) ≤ r) :
    20 / Real.logb 2 (Real.logb 2 (Real.logb 2 (r:ℝ))) ≤ 1 / (2:ℝ)^(j+4) := by
  have hlow := scale_height_lower hb j
  change 2^(256*scale base j) ≤ r at hr
  have htriple : 2^(2^(2^forestAccuracy j)) ≤ r :=
    (Nat.pow_le_pow_right (by decide) (hlow.trans (by omega))).trans hr
  have h₁ := log_lower_of_pow (a := 2^(2^forestAccuracy j)) (x := r) (by exact_mod_cast htriple)
  have h₂ := log_lower_of_pow (a := 2^forestAccuracy j) (x := Real.logb 2 r) (by exact_mod_cast h₁)
  have h₃ := log_lower_of_pow (a := forestAccuracy j) (x := Real.logb 2 (Real.logb 2 r))
    (by exact_mod_cast h₂)
  have hA : (20:ℝ)*2^(j+4) ≤ Real.logb 2 (Real.logb 2 (Real.logb 2 (r:ℝ))) := by
    exact_mod_cast h₃
  have hz := lt_of_lt_of_le (by positivity : (0:ℝ) < 20*2^(j+4)) hA
  exact (div_le_div_iff₀ hz (by positivity)).mpr (by simpa using hA)

private theorem square_le_two_pow (k : ℕ) (h : 12 ≤ k) : (2*k+2)^2 ≤ 2^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    have : (2*(k+1)+2)^2 ≤ 2*(2*k+2)^2 := by nlinarith
    omega

theorem forest_size_at_scale {r R m : ℕ} (hR : 5 ≤ R) (hr : 2^(256*R) ≤ r)
    (hm : m ≤ 2^(2*R)+2^R+5*R) :
    (m:ℝ)*(Real.logb 2 (r:ℝ))^2 ≤ r ∧ (2*R:ℝ) ≤ Real.logb 2 (r:ℝ)/100 := by
  have hr0 := lt_of_lt_of_le (Nat.two_pow_pos _) hr
  have hlog : 256*R ≤ Nat.log 2 r := by
    exact (Nat.le_log_of_pow_le (by decide) hr)
  let k := Nat.log 2 r / 2
  have hk : 12 ≤ k := by dsimp [k]; omega
  have hm' : m ≤ 2^k := by
    have hs := five_mul_le_pow hR
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show R ≤ 2*R by omega)
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*R+2 ≤ k by dsimp [k]; omega)
    rw [pow_succ,pow_succ] at hpow
    omega
  have hbelow : 2^(2*k) ≤ r :=
    (Nat.pow_le_pow_right (by decide) (show 2*k ≤ Nat.log 2 r by dsimp [k]; omega)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have habove := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r
  have hnext : Nat.log 2 r + 1 ≤ 2*k+2 := by dsimp [k]; omega
  have hu : (r:ℝ) ≤ (2:ℝ)^(2*k+2) := by
    exact_mod_cast habove.le.trans (Nat.pow_le_pow_right (by decide) hnext)
  have hr' : (0:ℝ) < r := by exact_mod_cast hr0
  have hx := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hr' hu
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hx
  have hxl := log_lower_of_pow (a := 256*R) (x := r) (by exact_mod_cast hr)
  have hx0 : 0 ≤ Real.logb 2 (r:ℝ) := (Nat.cast_nonneg _).trans hxl
  have hsq := square_le_two_pow k hk
  constructor
  · calc
      _ ≤ (m:ℝ)*((2*k+2:ℕ):ℝ)^2 := by gcongr
      _ ≤ ((2:ℝ)^k)*((2:ℝ)^k) := mul_le_mul (by exact_mod_cast hm') (by exact_mod_cast hsq)
        (by positivity) (by positivity)
      _ = (2:ℝ)^(2*k) := by rw [two_mul,pow_add]
      _ ≤ _ := by exact_mod_cast hbelow
  · push_cast at hxl
    linarith

end
end PancyclicPaper


/-! Corollary 1.2 of KNT, Astra and Fable 5.2, *The forest proportion
of a random even subgraph*, suffices in its stated connected form.
The component count excludes isolated vertices of the marked edge set. -/

namespace PancyclicPaper
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def markedComponents (W : Finset (Sym2 V)) : ℕ :=
  (touchedComponents (fromEdgeSet (W : Set (Sym2 V))) (cycleVertices W)).card

theorem components_of_cycle_union (G : SimpleGraph V) (F : Finset (Finset (Sym2 V)))
    (hc : ∀ C ∈ F, isCycleSet G C) : markedComponents (F.biUnion id) ≤ F.card := by
  let W := F.biUnion id
  let H := fromEdgeSet (W : Set (Sym2 V))
  have region (C : F) : carriedBy (fromEdgeSet (C.val : Set (Sym2 V))) (cycleVertices C.val) := by
    have h := cycle_label_region G (hc _ C.prop)
    rw [cycle_label_vertices G (hc _ C.prop),graphOfLabels] at h
    have he := congrArg (fun T : Finset (Sym2 V) ↦ (T : Set (Sym2 V))) (cycle_labels_image G (hc _ C.prop))
    simp only [coe_image] at he
    rwa [he] at h
  choose root hroot using fun C : F ↦ (region C).1
  have sub : touchedComponents H (cycleVertices W) ⊆
      univ.image (fun C : F ↦ H.connectedComponentMk (root C)) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨e,he,hv⟩ := (mem_filter.mp hv).2
    obtain ⟨C,hC,he⟩ := mem_biUnion.mp he
    let i : F := ⟨C,hC⟩
    have hvC : v ∈ cycleVertices C := mem_filter.mpr ⟨mem_univ _,e,he,hv⟩
    have hr := (region i).2.2 _ (hroot i) v hvC
    have hle : fromEdgeSet (C : Set (Sym2 V)) ≤ H :=
      fromEdgeSet_mono (fun _ h ↦ mem_biUnion.mpr ⟨C,hC,h⟩)
    exact mem_image.mpr ⟨i,mem_univ _,ConnectedComponent.sound (hr.mono hle)⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq (by simp))

/-- The simple-graph corollary, with the edge bound written without a
division. The quantifier over n is unrestricted. -/
def SimpleForestEstimate : Prop :=
  ∃ r₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → r₀ ≤ graphRank G →
    ∀ F : Finset (Finset (Sym2 (Fin n))), (∀ C ∈ F, isCycleSet G C) →
    let W := F.biUnion id
    let x := Real.logb 2 (graphRank G : ℝ)
    W.Nonempty → (W.card:ℝ)*x^2 ≤ graphRank G → (markedComponents W:ℝ) ≤ x/100 →
    forestFraction G W ≤ 1/2 + 20/Real.logb 2 (Real.logb 2 x)

theorem connected_scales_of_simple_forest (h : SimpleForestEstimate) :
    ∃ base : ℕ, 512 ≤ base ∧ ConnectedForestAtScales base := by
  obtain ⟨r₀,h⟩ := h
  let base := max (max 512 r₀) (2^(2^forestAccuracy 0))
  have hb : 512 ≤ base := (le_max_left 512 r₀).trans (le_max_left ..)
  have h₀ : r₀ ≤ base := (le_max_right 512 r₀).trans (le_max_left ..)
  have hA : 2^(2^forestAccuracy 0) ≤ base := le_max_right ..
  refine ⟨base,hb,?_⟩
  intro j n G hG hr F hc hF hrank hsize
  let R := scale base j
  let W := F.biUnion id
  have hR := scale_lower hb j
  have h5 : 5 ≤ R := by dsimp [R]; omega
  have hbig := scale_lower hb (j+1)
  have hW : W.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    change 2*R ≤ insideRank G W at hrank
    rw [he,inside_rank_empty] at hrank
    omega
  have hm : W.card ≤ 2^(2*R)+2^R+5*R := by exact_mod_cast hsize
  have hs := forest_size_at_scale h5 hr hm
  have hcount := (components_of_cycle_union G F hc).trans hF
  have hcomp : (markedComponents W:ℝ) ≤ Real.logb 2 (graphRank G:ℝ)/100 :=
    (show (markedComponents W:ℝ) ≤ 2*R by exact_mod_cast hcount).trans hs.2
  have hforest := h n G hG (by omega) F hc hW hs.1 hcomp
  exact hforest.trans (add_le_add_right (forest_accuracy_at_scale hA hr) _)

end
end PancyclicPaper


/-! A forest in a labelled graph contains the support of no nonzero
binary circulation. This definition treats loops and parallel pairs as
cycles and agrees with the walk definition on a simple graph. -/

namespace PancyclicPaper
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V)

def labelSupport (z : evenSpace ends) : Finset E := univ.filter fun e ↦ z.val e = 1

def independentLabels (S : Finset E) : Prop := ∀ z : evenSpace ends, labelSupport ends z ⊆ S → z = 0

def labelledForest [Fintype (evenSpace ends)] (W : Finset E) : Finset (evenSpace ends) :=
  univ.filter fun z ↦ independentLabels ends (labelSupport ends z \ W)

variable [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]

theorem no_cycle_iff_independent (S : Finset (Sym2 V)) :
    hasNoCycle G S ↔ independentLabels (edgeEnds G) (edgeLabels G S) := by
  constructor
  · intro hf z hz
    let H := markedGraph G S
    have hle : H ≤ G := fun _ _ h ↦ ((marked_adj G).mp h).1
    have ha : H.IsAcyclic := by
      intro v p hp
      apply hf p.edges.toFinset _ ⟨v,p.mapLe hle,hp.mapLe _,by simp⟩
      intro e he
      exact ((marked_mem G).mp (p.edges_subset_edgeSet (List.mem_toFinset.mp he))).2
    have hc := ha.ncard_edgeSet_add_card_connectedComponent
    have hr := rank_edge_count H
    rw [Nat.card_eq_fintype_card (α := V)] at hc
    change graphRank H + Fintype.card V = H.edgeSet.ncard + Nat.card H.ConnectedComponent at hr
    have hh : graphRank H = 0 := by omega
    have hdim : insideRank G S = 0 := (marked_rank G S).symm.trans hh
    have unique := (Module.finrank_zero_iff (R := Bit) (M := (outsideMap G S).ker)).mp hdim
    have hk : z ∈ (outsideMap G S).ker := by
      apply LinearMap.mem_ker.mpr
      funext i
      have hn : z.val i.val ≠ 1 := fun he ↦ (mem_filter.mp i.prop).2
        ((mem_filter.mp (hz (mem_filter.mpr ⟨mem_univ _,he⟩))).2)
      exact (show ∀ x : Bit, x ≠ 1 → x = 0 by decide) _ hn
    exact congrArg Subtype.val (unique.elim (⟨z,hk⟩ : (outsideMap G S).ker) 0)
  · intro h C hC hc
    obtain ⟨v,p,hp,rfl⟩ := hc
    let z := closedVector G p
    have hz := h z (fun i hi ↦ mem_filter.mpr ⟨mem_univ _,hC (List.mem_toFinset.mpr (by
      have hx := (mem_filter.mp hi).2
      change (closedVector G p).val i = 1 at hx
      simpa [closed_trail_edge G p hp.isTrail] using hx))⟩)
    let i : G.edgeSet := ⟨s(v,p.snd),p.edges_subset_edgeSet (p.mk_start_snd_mem_edges hp.not_nil)⟩
    have hone : z.val i = 1 := by simp [z,i,closed_trail_edge G p hp.isTrail,p.mk_start_snd_mem_edges hp.not_nil]
    rw [hz] at hone
    exact zero_ne_one hone

theorem labelledForest_density (W : Finset (Sym2 V)) :
    ((labelledForest (edgeEnds G) (edgeLabels G W)).dens:ℝ) = forestFraction G W := by
  rw [← evenForest_density]
  have eq : labelledForest (edgeEnds G) (edgeLabels G W) = evenForest G W := by
    ext z
    simp only [labelledForest,evenForest,forestWords,mem_filter,mem_univ,true_and]
    rw [no_cycle_iff_independent]
    apply iff_of_eq
    apply congrArg (independentLabels (edgeEnds G))
    ext e
    simp only [labelSupport,edgeLabels,mem_sdiff,mem_filter,mem_univ,true_and]
    by_cases hw : e.val ∈ W
    · simp [hw,outsideWordSet,outsideEdges]
    · let i : outsideEdges G W := ⟨e,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
      simp only [hw,not_false_eq_true,and_true]
      exact (mem_outsideWordSet G ((outsideMap G W).rangeRestrict z) i).symm
  rw [eq]

end
end PancyclicPaper


/-! Splitting one vertex into two joined by a new edge. The old edges may
be assigned to the two copies in any order. Their coordinates extend
uniquely to a circulation by fixing the bit on the new edge. -/

namespace PancyclicPaper
open Finset Matrix
open scoped Classical
noncomputable section
variable {V E : Type*} [DecidableEq V] [Fintype E]
variable (a : V) (lifted : E → Sym2 (Option V))

def joinVertices (a : V) : Option V → V := fun v ↦ v.getD a

def mergedLabels (e : E) := (lifted e).map (joinVertices a)

def splitLabels : Option E → Sym2 (Option V)
  | none => s(none,some a)
  | some e => lifted e

private theorem merge_column (u : Sym2 (Option V)) (v : V) :
    vertexPair (u.map (joinVertices a)) v =
      vertexPair u (some v) + if v = a then vertexPair u none else 0 := by
  induction u using Sym2.inductionOn with
  | _ i j =>
    cases i <;> cases j <;> simp [vertexPair,joinVertices,Pi.single_apply]
      <;> split_ifs <;> simp_all [eq_comm,CharTwo.add_self_eq_zero]

private theorem merge_boundary (f : E → Bit) (v : V) :
    (incidence (mergedLabels a lifted)).mulVec f v =
      (incidence lifted).mulVec f (some v) +
        if v = a then (incidence lifted).mulVec f none else 0 := by
  simp only [Matrix.mulVec,dotProduct,incidence,mergedLabels,merge_column]
  by_cases hv : v = a <;> simp [hv,add_mul,sum_add_distrib]

private theorem split_boundary (f : Option E → Bit) (w : Option V) :
    (incidence (splitLabels a lifted)).mulVec f w =
      vertexPair s(none,some a) w * f none + (incidence lifted).mulVec (fun e ↦ f (some e)) w := by
  change (∑ e : Option E, vertexPair (splitLabels a lifted e) w * f e) = _
  rw [Fintype.sum_option]
  rfl

private theorem new_column (w : Option V) :
    vertexPair s(none,some a) w = if w = none ∨ w = some a then 1 else 0 := by
  cases w with
  | none => simp [vertexPair]
  | some v => by_cases hv : v = a <;> simp [vertexPair,hv,Ne.symm,eq_comm]

def splitEquiv : evenSpace (splitLabels a lifted) ≃ₗ[Bit] evenSpace (mergedLabels a lifted) := by
  let extend (z : evenSpace (mergedLabels a lifted)) :=
    fun w : Option E ↦ w.elim ((incidence lifted).mulVec z.val none) z.val
  have restrict_even (z : evenSpace (splitLabels a lifted)) :
      (fun e ↦ z.val (some e)) ∈ evenSpace (mergedLabels a lifted) := by
    apply LinearMap.mem_ker.mpr
    funext v
    change (incidence _).mulVec _ v = 0
    rw [merge_boundary]
    have atv := congrFun (LinearMap.mem_ker.mp z.prop) (some v)
    have atnew := congrFun (LinearMap.mem_ker.mp z.prop) none
    change (incidence _).mulVec _ (some v) = 0 at atv
    change (incidence _).mulVec _ none = 0 at atnew
    rw [split_boundary,new_column] at atv atnew
    by_cases hv : v = a
    · simp [hv] at atv atnew ⊢
      rw [← CharTwo.add_eq_zero.mp atv,← CharTwo.add_eq_zero.mp atnew,CharTwo.add_self_eq_zero]
    · simpa [hv] using atv
  have extend_even (z : evenSpace (mergedLabels a lifted)) :
      extend z ∈ evenSpace (splitLabels a lifted) := by
    apply LinearMap.mem_ker.mpr
    funext w
    change (incidence _).mulVec _ w = 0
    rw [split_boundary,new_column]
    cases w with
    | none => simp [extend,CharTwo.add_self_eq_zero]
    | some v =>
      have hz := congrFun (LinearMap.mem_ker.mp z.prop) v
      change (incidence _).mulVec _ v = 0 at hz
      rw [merge_boundary] at hz
      by_cases hv : v = a <;> simpa [extend,hv,add_comm] using hz
  refine {
    toFun := fun z ↦ ⟨_,restrict_even z⟩
    invFun := fun z ↦ ⟨_,extend_even z⟩
    left_inv := ?_
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  intro z
  apply Subtype.ext
  funext w
  cases w with
  | some e => rfl
  | none =>
    have he := congrFun (LinearMap.mem_ker.mp z.prop) none
    change (incidence _).mulVec _ none = 0 at he
    rw [split_boundary,new_column] at he
    simp only [true_or,ite_true,one_mul] at he
    exact (CharTwo.add_eq_zero.mp he).symm

@[simp] theorem splitEquiv_apply (z : evenSpace (splitLabels a lifted)) (e : E) :
    (splitEquiv a lifted z).val e = z.val (some e) := rfl

/-- A coordinate-preserving isomorphism of cycle spaces transports the
forest bound when the old marked edges are among the new marked edges. -/
theorem forest_density_of_restriction {V' E' : Type*} [DecidableEq V'] [Fintype E']
    [DecidableEq E] [DecidableEq E'] (old : E → Sym2 V) (new : E' → Sym2 V')
    [Fintype (evenSpace old)] [Fintype (evenSpace new)]
    (f : evenSpace new ≃ₗ[Bit] evenSpace old) (keep : E → E')
    (hk : ∀ z e, (f z).val e = z.val (keep e)) (W : Finset E) (U : Finset E')
    (hW : ∀ e ∈ W, keep e ∈ U) :
    ((labelledForest old W).dens:ℝ) ≤ (labelledForest new U).dens := by
  let B := univ.filter fun z : evenSpace new ↦ f z ∈ labelledForest old W
  have eq : (B.dens:ℝ) = (labelledForest old W).dens :=
    density_of_surjective_linear f.toLinearMap f.surjective _ B (fun _ ↦ by simp [B])
  rw [← eq]
  apply (show B ⊆ labelledForest new U → (B.dens:ℝ) ≤ (labelledForest new U).dens from
    fun h ↦ by exact_mod_cast dens_le_dens h)
  intro z hz
  have h := (mem_filter.mp ((mem_filter.mp hz).2)).2
  refine mem_filter.mpr ⟨mem_univ _,fun y hy ↦ f.injective ((h (f y) ?_).trans f.map_zero.symm)⟩
  intro e he
  have hkeep : keep e ∈ labelSupport new y :=
    mem_filter.mpr ⟨mem_univ _,(hk y e).symm.trans (mem_filter.mp he).2⟩
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (hy hkeep)
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(hk z e).trans (mem_filter.mp h₁).2⟩,
    fun hm ↦ h₂ (hW e hm)⟩

theorem split_forest_bound [DecidableEq E] [Fintype (evenSpace (mergedLabels a lifted))]
    [Fintype (evenSpace (splitLabels a lifted))] (W : Finset E) (U : Finset (Option E))
    (hW : ∀ e ∈ W, some e ∈ U) :
    ((labelledForest (mergedLabels a lifted) W).dens:ℝ) ≤
      (labelledForest (splitLabels a lifted) U).dens :=
  forest_density_of_restriction _ _ (splitEquiv a lifted) some (fun _ _ ↦ rfl) _ _ hW

end
end PancyclicPaper


/-! Removing a pendant edge or suppressing a vertex of degree two
preserves the forest event in both directions. Marks on either half
of a subdivided edge pass to the compressed edge. -/

namespace PancyclicPaper
open Finset Matrix
open scoped Classical
noncomputable section
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (a : V) (lifted : E → Sym2 (Option V))

def compressMarks (other : Option E) (U : Finset (Option E)) : Finset E :=
  univ.filter fun e ↦ some e ∈ U ∨ (other = some e ∧ none ∈ U)

private theorem forest_word_test (ends : E → Sym2 V) [Fintype (evenSpace ends)]
    (W : Finset E) (z : evenSpace ends) :
    z ∈ labelledForest ends W ↔
      ∀ y : evenSpace ends, (∀ e, y.val e = 1 → z.val e = 1 ∧ e ∉ W) → y = 0 := by
  constructor
  · intro hz y hy
    apply (mem_filter.mp hz).2 y
    intro e he
    obtain ⟨hs,hn⟩ := hy e (mem_filter.mp he).2
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hs⟩,hn⟩
  · intro hz
    refine mem_filter.mpr ⟨mem_univ _,fun y hy ↦ hz y ?_⟩
    intro e he
    obtain ⟨hs,hn⟩ := mem_sdiff.mp (hy (mem_filter.mpr ⟨mem_univ _,he⟩))
    exact ⟨(mem_filter.mp hs).2,hn⟩

private theorem series_support_test (other : Option E) (U : Finset (Option E)) (y z : Option E → Bit)
    (hy : y none = other.elim 0 (fun e ↦ y (some e))) (hz : z none = other.elim 0 (fun e ↦ z (some e))) :
    (∀ e, y e = 1 → z e = 1 ∧ e ∉ U) ↔
      ∀ e, y (some e) = 1 → z (some e) = 1 ∧ e ∉ compressMarks other U := by
  constructor
  · intro h e he
    refine ⟨(h _ he).1,fun hm ↦ ?_⟩
    rcases (mem_filter.mp hm).2 with hu | ⟨ho,hu⟩
    · exact (h _ he).2 hu
    · rw [ho] at hy
      exact (h none (hy.trans he)).2 hu
  · intro h e
    cases e with
    | some i =>
      intro he
      obtain ⟨hs,hm⟩ := h i he
      exact ⟨hs,fun hu ↦ hm (mem_filter.mpr ⟨mem_univ _,Or.inl hu⟩)⟩
    | none =>
      cases other with
      | none => simp [hy]
      | some i =>
        intro he
        obtain ⟨hs,hm⟩ := h i (hy.symm.trans he)
        exact ⟨hz.trans hs,fun hu ↦ hm (mem_filter.mpr ⟨mem_univ _,Or.inr ⟨rfl,hu⟩⟩)⟩

theorem clean_forest_density (other : Option E)
    (hrow : ∀ e, incidence lifted none e = if other = some e then 1 else 0)
    [Fintype (evenSpace (splitLabels a lifted))] [Fintype (evenSpace (mergedLabels a lifted))]
    (U : Finset (Option E)) :
    ((labelledForest (splitLabels a lifted) U).dens:ℝ) =
      (labelledForest (mergedLabels a lifted) (compressMarks other U)).dens := by
  let f := splitEquiv a lifted
  have bit (z : evenSpace (splitLabels a lifted)) :
      z.val none = other.elim 0 (fun e ↦ z.val (some e)) := by
    have eq := congrFun (LinearMap.mem_ker.mp z.prop) none
    change (∑ e : Option E, incidence (splitLabels a lifted) none e * z.val e) = 0 at eq
    rw [Fintype.sum_option] at eq
    change vertexPair s(none,some a) none * z.val none +
      ∑ e : E, incidence lifted none e * z.val (some e) = 0 at eq
    simp only [hrow,vertexPair,Sym2.lift_mk,Pi.add_apply,Pi.single_eq_same,
      Pi.single_eq_of_ne (show (none : Option V) ≠ some a by simp),add_zero,one_mul] at eq
    cases other with
    | none => simpa using eq
    | some i =>
      apply CharTwo.add_eq_zero.mp
      simpa [ite_mul,eq_comm] using eq
  apply density_of_surjective_linear f.toLinearMap f.surjective
  intro z
  rw [forest_word_test,forest_word_test]
  constructor
  · intro h y hy
    have ht := (series_support_test other U (f.symm y).val z.val (bit _) (bit _)).mpr
    have hh : f.symm y = 0 := h _ (ht (by
      intro e he
      have hv : (f (f.symm y)).val e = y.val e := by rw [f.apply_symm_apply]
      exact hy e (hv.symm.trans he)))
    rw [← f.apply_symm_apply y,hh,f.map_zero]
  · intro h y hy
    apply f.injective
    rw [f.map_zero]
    exact h (f y) ((series_support_test other U y.val z.val (bit y) (bit z)).mp hy)

end
end PancyclicPaper


/-! Distinct edge labels in the ambient multigraph realize the edges of a
simple subgraph. A binary circulation on the subgraph extends by zero,
so each embedded cycle rules out the ambient forest event. -/

namespace PancyclicPaper
open SimpleGraph Finset Matrix
open scoped Classical
noncomputable section
variable {X V E : Type*} [DecidableEq X] [DecidableEq V] [DecidableEq E]
variable [Fintype X] [Fintype V] [Fintype E]
variable {G : SimpleGraph X} [Fintype G.edgeSet] {ends : E → Sym2 V}

structure LabelEmbedding (G : SimpleGraph X) (ends : E → Sym2 V) where
  vertex : X ↪ V
  edge : G.edgeSet ↪ E
  endpoints : ∀ e, ends (edge e) = e.val.map vertex

namespace LabelEmbedding
variable (f : LabelEmbedding G ends)

def labels (C : Finset (Sym2 X)) := (edgeLabels G C).map f.edge

omit [DecidableEq V] [DecidableEq E] [Fintype X] [Fintype V] [Fintype E] in
theorem labels_card {C} (hc : isCycleSet G C) : (f.labels C).card = C.card := by
  have h := congrArg card (cycle_labels_image G hc)
  simpa only [labels,card_map,card_image_of_injective _ Subtype.val_injective] using h

theorem labels_vertices {C} (hc : isCycleSet G C) :
    labelVertices ends (f.labels C) = (cycleVertices C).map f.vertex := by
  rw [← cycle_label_vertices G hc]
  ext v
  simp only [labelVertices,labels,mem_filter,mem_univ,true_and,mem_map]
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,hv⟩
    rw [f.endpoints] at hv
    obtain ⟨u,hu,rfl⟩ := Sym2.mem_map.mp hv
    exact ⟨u,⟨e,he,hu⟩,rfl⟩
  · rintro ⟨u,⟨e,he,hu⟩,rfl⟩
    exact ⟨f.edge e,⟨e,he,rfl⟩,f.endpoints e ▸ Sym2.mem_map.mpr ⟨u,hu,rfl⟩⟩

omit [DecidableEq V] [DecidableEq E] [Fintype X] [Fintype V] [Fintype E] in
theorem labels_injOn (F : Finset (Finset (Sym2 X))) (hc : ∀ C ∈ F, isCycleSet G C) :
    (F : Set (Finset (Sym2 X))).InjOn f.labels := by
  intro C hC T hT he
  have h := Finset.map_injective f.edge he
  rw [← cycle_labels_image G (hc _ hC),← cycle_labels_image G (hc _ hT), h]

theorem labels_carried {C} (hc : isCycleSet G C) :
    carriedBy (graphOfLabels ends (f.labels C)) (labelVertices ends (f.labels C)) := by
  let K := graphOfLabels (edgeEnds G) (edgeLabels G C)
  let H := graphOfLabels ends (f.labels C)
  have hK := cycle_label_region G hc
  rw [cycle_label_vertices G hc] at hK
  rw [f.labels_vertices hc]
  let inc : K →g H := ⟨f.vertex,fun {u v} h ↦ by
    obtain ⟨⟨e,he,hval⟩,hne⟩ := h
    exact ⟨⟨f.edge e,mem_map.mpr ⟨e,he,rfl⟩,(f.endpoints e).trans (congrArg (Sym2.map f.vertex) hval)⟩,
      f.vertex.injective.ne hne⟩⟩
  refine ⟨hK.1.map,?_,?_⟩
  · intro u v h
    obtain ⟨⟨e,he,heq⟩,_⟩ := h
    have hv (w : V) (hw : w ∈ ends e) : w ∈ (cycleVertices C).map f.vertex := by
      rw [← f.labels_vertices hc]
      exact mem_filter.mpr ⟨mem_univ _,e,he,hw⟩
    exact ⟨hv _ (heq ▸ Sym2.mem_mk_left ..),hv _ (heq ▸ Sym2.mem_mk_right ..)⟩
  · intro u hu v hv
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hv
    exact (hK.2.2 a ha b hb).map inc

omit [Fintype X] [Fintype V] in
private theorem vertexPair_image (k : X ↪ V) (u : Sym2 X) (v : X) :
    vertexPair (u.map k) (k v) = vertexPair u v := by
  induction u using Sym2.inductionOn with
  | _ a b => simp [vertexPair,Pi.single_apply]

omit [Fintype X] [Fintype V] [DecidableEq X] in
private theorem vertexPair_off (k : X ↪ V) (u : Sym2 X) (w : V) (hw : w ∉ Set.range k) :
    vertexPair (u.map k) w = 0 := by
  have h (v : X) : w ≠ k v := fun he ↦ hw ⟨v,he.symm⟩
  induction u using Sym2.inductionOn with
  | _ a b => simp [vertexPair,h]

def extendCirculation (z : evenSpace (edgeEnds G)) : evenSpace ends := by
  let inc (i : G.edgeSet) : E → Bit := Pi.single (f.edge i) (z.val i)
  refine ⟨∑ i, inc i,?_⟩
  apply LinearMap.mem_ker.mpr
  funext w
  change ((incidence ends).mulVecLin (∑ i, inc i)) w = 0
  rw [map_sum,Finset.sum_apply]
  simp only [Matrix.mulVecLin_apply,inc, Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
    incidence,f.endpoints]
  by_cases hw : w ∈ Set.range f.vertex
  · obtain ⟨v,rfl⟩ := hw
    have h := congrFun (LinearMap.mem_ker.mp z.prop) v
    change (∑ i, vertexPair i.val v * z.val i) = 0 at h
    simp only [vertexPair_image]
    exact h
  · simp [vertexPair_off _ _ _ hw]

omit [Fintype V] in
@[simp] theorem extend_at (z : evenSpace (edgeEnds G)) (e : G.edgeSet) :
    (f.extendCirculation z).val (f.edge e) = z.val e := by
  change (∑ i : G.edgeSet, (Pi.single (f.edge i) (z.val i) : E → Bit)) (f.edge e) = z.val e
  simp [Finset.sum_apply,Pi.single_apply]

omit [Fintype V] in
theorem extend_outside (z : evenSpace (edgeEnds G)) (e : E) (he : e ∉ Set.range f.edge) :
    (f.extendCirculation z).val e = 0 := by
  change (∑ i : G.edgeSet, (Pi.single (f.edge i) (z.val i) : E → Bit)) e = 0
  have h (i : G.edgeSet) : e ≠ f.edge i := fun heq ↦ he ⟨i,heq.symm⟩
  simp [Finset.sum_apply,h]

omit [Fintype V] in
theorem embedded_cycle_vector {C} (hc : isCycleSet G C) :
    ∃ z : evenSpace ends, labelSupport ends z = f.labels C ∧ z ≠ 0 := by
  obtain ⟨v,p,hp,rfl⟩ := hc
  let z := closedVector G p
  refine ⟨f.extendCirculation z,?_,?_⟩
  · ext e
    by_cases he : e ∈ Set.range f.edge
    · obtain ⟨i,rfl⟩ := he
      simp [labelSupport,labels,edgeLabels,z,closed_trail_edge G p hp.isTrail]
    · have hn (i : G.edgeSet) : f.edge i ≠ e := fun heq ↦ he ⟨i,heq⟩
      simp [labelSupport,labels,extend_outside _ _ _ he,Finset.mem_map,hn]
  · intro he
    let i : G.edgeSet := ⟨s(v,p.snd),p.edges_subset_edgeSet (p.mk_start_snd_mem_edges hp.not_nil)⟩
    have hh := congrFun (congrArg Subtype.val he) (f.edge i)
    simp [z,i,closed_trail_edge G p hp.isTrail,p.mk_start_snd_mem_edges hp.not_nil] at hh

variable [Fintype (evenSpace ends)]

omit [Fintype V] in
theorem cycle_feasible {C} (hc : isCycleSet G C) : (selectedLabels ends (f.labels C)).Nonempty := by
  obtain ⟨z,he,_⟩ := f.embedded_cycle_vector hc
  refine ⟨z,mem_filter.mpr ⟨mem_univ _,fun e h ↦ ?_⟩⟩
  have hx : e ∈ labelSupport ends z := he.symm ▸ h
  exact (mem_filter.mp hx).2

omit [Fintype V] in
theorem cycle_excludes_forest {C W} (hc : isCycleSet G C) (hw : Disjoint (f.labels C) W) :
    Disjoint (labelledForest ends W) (selectedLabels ends (f.labels C)) := by
  obtain ⟨y,hy,hn⟩ := f.embedded_cycle_vector hc
  refine Finset.disjoint_left.mpr fun z hz hA ↦ hn ((mem_filter.mp hz).2 y ?_)
  intro e he
  rw [hy] at he
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hA).2 _ he⟩,Finset.disjoint_left.mp hw he⟩

end LabelEmbedding
end
end PancyclicPaper


/-! An even subgraph uses an even number of the nonloop edges at each
vertex. At a subcubic vertex it can therefore use at most two. Distinct
simple cycles meeting at a vertex cannot both be selected. -/

namespace PancyclicPaper
open SimpleGraph Finset Matrix
open scoped Classical
noncomputable section
variable {X V E : Type*} [DecidableEq X] [DecidableEq V] [DecidableEq E]
variable [Fintype X] [Fintype V] [Fintype E]
variable {G : SimpleGraph X} [Fintype G.edgeSet] (ends : E → Sym2 V)

def incidentLabels (v : V) : Finset E := univ.filter fun e ↦ v ∈ ends e
def activeLabels (z : evenSpace ends) (v : V) : Finset E :=
  univ.filter fun e ↦ v ∈ ends e ∧ ¬(ends e).IsDiag ∧ z.val e = 1

omit [Fintype V] [DecidableEq E] in
theorem active_card_even (z : evenSpace ends) (v : V) : Even (activeLabels ends z v).card := by
  have col (s : Sym2 V) : vertexPair s v = if v ∈ s ∧ ¬s.IsDiag then 1 else 0 := by
    induction s using Sym2.inductionOn with
    | _ a b =>
      simp only [vertexPair,Sym2.lift_mk,Pi.add_apply,Pi.single_apply,Sym2.mem_iff,Sym2.mk_isDiag_iff]
      split_ifs <;> simp_all [CharTwo.add_self_eq_zero]
  have h := congrFun (LinearMap.mem_ker.mp z.prop) v
  change (∑ e, vertexPair (ends e) v * z.val e) = 0 at h
  have term (e : E) : vertexPair (ends e) v * z.val e =
      if v ∈ ends e ∧ ¬(ends e).IsDiag ∧ z.val e = 1 then 1 else 0 := by
    rw [col]
    have two : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
    rcases two (z.val e) with he | he <;> by_cases hm : v ∈ ends e <;>
      by_cases hd : (ends e).IsDiag <;> simp [he,hm,hd]
  apply ZMod.natCast_eq_zero_iff_even.mp
  simpa only [term,← sum_filter,activeLabels,sum_const,nsmul_eq_mul,mul_one] using h

theorem cycle_sets_disjoint_or_eq (H : SimpleGraph X) (hd : ∀ x, (H.neighborSet x).ncard ≤ 2)
    {C D : Finset (Sym2 X)} (hC : isCycleSet H C) (hD : isCycleSet H D) :
    Disjoint (cycleVertices C) (cycleVertices D) ∨ C = D := by
  classical
  by_cases he : Disjoint (cycleVertices C) (cycleVertices D)
  · exact Or.inl he
  right
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp he
  obtain ⟨e,he,hx⟩ := (mem_filter.mp hx).2
  obtain ⟨d,hd',hx'⟩ := (mem_filter.mp hx').2
  obtain ⟨p,hp,rfl⟩ := root_cycle_at_endpoint H hC he hx
  obtain ⟨q,hq,rfl⟩ := root_cycle_at_endpoint H hD hd' hx'
  have full (u) (hu : u ∈ p.toSubgraph.verts) (w) (h : H.Adj u w) : p.toSubgraph.Adj u w := by
    have hn := hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp hu)
    have eq := Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset u) ((hd u).trans_eq hn.symm)
    exact eq.ge h
  have sub : q.edgeSet ⊆ p.edgeSet := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      have ha := q.fst_mem_support_of_mem_edges he
      have hv := (q.takeUntil a ha).reachable.mem_subgraphVerts full p.start_mem_verts_toSubgraph
      exact Walk.adj_toSubgraph_iff_mem_edges.mp (full a hv b (q.edges_subset_edgeSet he))
  exact Finset.coe_injective (by simpa only [List.coe_toFinset,Walk.edgeSet] using cycle_edges_minimal p q hp hq sub)

variable {ends}
namespace LabelEmbedding
variable (f : LabelEmbedding G ends) [Fintype (evenSpace ends)]

def selectedSubgraph (z : evenSpace ends) :=
  markedGraph G ((univ.filter fun i : G.edgeSet ↦ z.val (f.edge i) = 1).image Subtype.val)

omit [DecidableEq E] [Fintype X] [Fintype V] [Fintype (evenSpace ends)] in
private theorem selected_member (z : evenSpace ends) (i : G.edgeSet) :
    i.val ∈ (f.selectedSubgraph z).edgeSet ↔ z.val (f.edge i) = 1 := by
  simp [selectedSubgraph,marked_mem,i.prop]

omit [DecidableEq E] [Fintype V] [Fintype (evenSpace ends)] in
private theorem selected_degree (z : evenSpace ends) (x : X) :
    ((f.selectedSubgraph z).neighborSet x).ncard ≤ (activeLabels ends z (f.vertex x)).card := by
  let H := f.selectedSubgraph z
  let old (e : H.incidenceSet x) : G.edgeSet := ⟨e.val,((marked_mem G).mp e.prop.1).1⟩
  have hin (e : H.incidenceSet x) : f.edge (old e) ∈ activeLabels ends z (f.vertex x) := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_,(f.selected_member z (old e)).mp e.prop.1⟩
    · rw [f.endpoints]
      exact Sym2.mem_map.mpr ⟨x,e.prop.2,rfl⟩
    · rw [f.endpoints,Sym2.isDiag_map f.vertex.injective]
      exact G.not_isDiag_of_mem_edgeSet (old e).prop
  have hi : Function.Injective (fun e : H.incidenceSet x ↦ (⟨_,hin e⟩ : activeLabels ends z (f.vertex x))) :=
    fun _ _ he ↦ Subtype.ext (congrArg (Subtype.val : G.edgeSet → Sym2 X) (f.edge.injective (congrArg Subtype.val he)))
  have ht := Fintype.card_le_of_injective _ hi
  simpa only [Fintype.card_coe,card_incidenceSet_eq_degree,ncard_neighborSet] using ht

omit [Fintype X] [Fintype V] in
private theorem cycle_selected {z : evenSpace ends} {C : Finset (Sym2 X)} (hc : isCycleSet G C)
    (h : z ∈ selectedLabels ends (f.labels C)) : isCycleSet (f.selectedSubgraph z) C := by
  obtain ⟨v,p,hp,rfl⟩ := hc
  have hs (e) (he : e ∈ p.edges) : e ∈ (f.selectedSubgraph z).edgeSet := by
    let i : G.edgeSet := ⟨e,p.edges_subset_edgeSet he⟩
    exact (f.selected_member z i).mpr ((mem_filter.mp h).2 _ (mem_map.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,List.mem_toFinset.mpr he⟩,rfl⟩))
  exact ⟨v,p.transfer _ hs,hp.transfer _,by simp⟩

omit [Fintype V] in
theorem intersecting_cycle_events {C D : Finset (Sym2 X)} (hc : isCycleSet G C) (hd : isCycleSet G D)
    (hne : C ≠ D) (ht : ¬Disjoint (cycleVertices C) (cycleVertices D))
    (hdeg : ∀ x, (incidentLabels ends (f.vertex x)).card ≤ 3) :
    Disjoint (selectedLabels ends (f.labels C)) (selectedLabels ends (f.labels D)) := by
  refine Finset.disjoint_left.mpr fun z hz hz' ↦ ?_
  apply (cycle_sets_disjoint_or_eq (f.selectedSubgraph z) _ (f.cycle_selected hc hz)
    (f.cycle_selected hd hz')).elim ht hne
  intro x
  apply (f.selected_degree z x).trans
  have hl : activeLabels ends z (f.vertex x) ⊆ incidentLabels ends (f.vertex x) :=
    fun _ he ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.1⟩
  have hb := (card_le_card hl).trans (hdeg x)
  obtain ⟨k,hk⟩ := active_card_even ends z (f.vertex x)
  omega

end LabelEmbedding
end
end PancyclicPaper


/-! Second-moment bound for all cycles of the residual simple graph of
length at most L. The correlation hypothesis is a bound on shared
components for vertex-disjoint cycles in the ambient labelled graph. -/

namespace PancyclicPaper
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {X V E : Type*} [DecidableEq X] [DecidableEq V] [DecidableEq E]
variable [Fintype X] [Fintype V] [Fintype E]
variable {G : SimpleGraph X} [Fintype G.edgeSet] [DecidableRel G.Adj]
variable {ends : E → Sym2 V} [Fintype (evenSpace ends)]
namespace LabelEmbedding
variable (f : LabelEmbedding G ends)

omit [Fintype (evenSpace ends)] in
private theorem exception_mass {s L : ℕ} (hg : noShortCycle G (2*s)) (hd : ∀ v, G.degree v ≤ 3)
    {C} (hc : isCycleSet G C) (hL : C.card ≤ L) (T : Finset (Finset (Sym2 X)))
    (hT : ∀ D ∈ T, (isCycleSet G D ∧ D.card ≤ L) ∧ Disjoint (cycleVertices C) (cycleVertices D) ∧
      3 ≤ (mutualComponents ends (f.labels C) (f.labels D)).card) :
    ∑ D ∈ T, cycleWeight D ≤ (L^3:ℕ)*(L:ℝ)^2/2^s := by
  apply packed_cycle_weight G hg hd T (fun D h ↦ (hT D h).1)
  intro S hST hdis
  let U := S.image f.labels
  have hcS (D) (h : D ∈ S) := (hT D (hST h)).1.1
  have hU (A) (h : A ∈ U) : ∃ D ∈ S, f.labels D = A := mem_image.mp h
  have hreg (A) (h : A ∈ U) : carriedBy (graphOfLabels ends A) (labelVertices ends A) := by
    obtain ⟨D,hD,rfl⟩ := hU _ h
    exact f.labels_carried (hcS _ hD)
  have dis : (U : Set (Finset E)).PairwiseDisjoint (labelVertices ends) := by
    intro A hA B hB hn
    obtain ⟨D,hD,rfl⟩ := hU _ hA
    obtain ⟨K,hK,rfl⟩ := hU _ hB
    change Disjoint (labelVertices _ _) (labelVertices _ _)
    rw [f.labels_vertices (hcS D hD),f.labels_vertices (hcS K hK),disjoint_map]
    exact hdis hD hK (fun eq ↦ hn (congrArg f.labels eq))
  have out (A) (h : A ∈ U) : Disjoint (f.labels C) A := by
    obtain ⟨D,hD,rfl⟩ := hU _ h
    apply labels_disjoint_of_vertices ends
    rw [f.labels_vertices hc,f.labels_vertices (hcS _ hD),disjoint_map]
    exact (hT D (hST hD)).2.1
  have links (A) (h : A ∈ U) : 3 ≤ (mutualComponents ends (f.labels C) A).card := by
    obtain ⟨D,hD,rfl⟩ := hU _ h
    exact (hT D (hST hD)).2.2
  have h := exceptional_region_packing ends (f.labels C) U dis hreg out links
  rw [f.labels_vertices hc,card_map] at h
  rw [← card_image_of_injOn (f.labels_injOn S hcS)]
  exact h.trans (Nat.pow_le_pow_left ((cycle_vertex_count_le G hc).trans hL) 3)

/-- A finite bound suitable for the large-girth branch. No joint
probabilities, exceptional-family sizes, or second moments are premises. -/
theorem moderate_forest_bound (hconn : (underlyingGraph ends).Connected) {s L b : ℕ}
    (hg : noShortCycle G (2*s)) (hd : ∀ v, G.degree v ≤ 3)
    (hdeg : ∀ x, (incidentLabels ends (f.vertex x)).card ≤ 3) (W : Finset E)
    (outside : ∀ C ∈ cycleFamily G L, Disjoint (f.labels C) W)
    (links : ∀ C ∈ cycleFamily G L, ∀ D ∈ cycleFamily G L,
      Disjoint (cycleVertices C) (cycleVertices D) →
      (mutualComponents ends (f.labels C) (f.labels D)).card ≤ b+1)
    (hmass : 0 < cycleMass G L) :
    ((labelledForest ends W).dens:ℝ) ≤
      1/2 + (1 + (2:ℝ)^b * ((L:ℝ)^5/2^s))/(4 * cycleMass G L) := by
  classical
  let F := cycleFamily G L
  let A (i : F) := selectedLabels ends (f.labels i.val)
  let a (i : F) := cycleWeight i.val
  let bad (i : F) := univ.filter fun j : F ↦ Disjoint (cycleVertices i.val) (cycleVertices j.val) ∧
    3 ≤ (mutualComponents ends (f.labels i.val) (f.labels j.val)).card
  have spec (i : F) : isCycleSet G i.val ∧ i.val.card ≤ L := (mem_filter.mp i.prop).2
  have hμ : ∑ i : F, a i = cycleMass G L := Finset.sum_attach F cycleWeight
  rw [← hμ] at hmass ⊢
  apply weighted_avoidance _ A (fun i ↦ f.cycle_excludes_forest (spec i).1 (outside i i.prop)) a
    (fun i ↦ by dsimp [a,cycleWeight]; positivity) _ bad ((2:ℝ)^b) _ _ _ (by positivity) _ hmass
  · intro i
    have ht := selectedLabels_density ends (f.cycle_feasible (spec i).1)
    rwa [f.labels_card (spec i).1] at ht
  · intro i j hn hj
    by_cases dis : Disjoint (cycleVertices i.val) (cycleVertices j.val)
    · have hl : (mutualComponents ends (f.labels i.val) (f.labels j.val)).card ≤ 2 := by
        by_contra! h
        exact hj (mem_filter.mpr ⟨mem_univ _,dis,h⟩)
      apply (selectedLabels_pair ends hconn _ (f.labels_carried (spec i).1) (f.labels_carried (spec j).1)
        (b := 1) hl).trans_eq (by simp [A])
      apply labels_disjoint_of_vertices ends
      rwa [f.labels_vertices (spec i).1,f.labels_vertices (spec j).1,disjoint_map]
    · have he : Disjoint (A i) (A j) :=
        f.intersecting_cycle_events (spec i).1 (spec j).1 (fun eq ↦ hn (Subtype.ext eq)) dis hdeg
      rw [disjoint_iff_inter_eq_empty.mp he]
      simp; positivity
  · intro i j _ hj
    have dis := (mem_filter.mp hj).2.1
    apply selectedLabels_pair ends hconn _ (f.labels_carried (spec i).1) (f.labels_carried (spec j).1)
      (links _ i.prop _ j.prop dis)
    apply labels_disjoint_of_vertices ends
    rwa [f.labels_vertices (spec i).1,f.labels_vertices (spec j).1,disjoint_map]
  · intro i
    let T := (bad i).image Subtype.val
    have hT (D) (h : D ∈ T) : (isCycleSet G D ∧ D.card ≤ L) ∧
        Disjoint (cycleVertices i.val) (cycleVertices D) ∧
        3 ≤ (mutualComponents ends (f.labels i.val) (f.labels D)).card := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact ⟨spec j,(mem_filter.mp hj).2⟩
    have he := f.exception_mass hg hd (spec i).1 (spec i).2 T hT
    rw [show ∑ j ∈ bad i, a j = ∑ D ∈ T, cycleWeight D from
      (sum_image (f := cycleWeight) (s := bad i) Subtype.val_injective.injOn).symm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact he.trans_eq (by push_cast; ring)

end LabelEmbedding
end
end PancyclicPaper


/-! Combining the trace estimate and the geometric correlation bound
eliminates the cycle-weight sum from the forest estimate. -/

namespace PancyclicPaper
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {X V E : Type*} [DecidableEq X] [DecidableEq V] [DecidableEq E]
variable [Fintype X] [Nonempty X] [Fintype V] [Fintype E]
variable {G : SimpleGraph X} [Fintype G.edgeSet] [DecidableRel G.Adj]
variable {ends : E → Sym2 V} [Fintype (evenSpace ends)]

theorem forest_from_residual (f : LabelEmbedding G ends) (hconn : (underlyingGraph ends).Connected)
    {s L b k K : ℕ} (hg : noShortCycle G (2*s)) (hd : ∀ v, G.degree v ≤ 3)
    (hdeg : ∀ x, (incidentLabels ends (f.vertex x)).card ≤ 3) (W : Finset E)
    (outside : ∀ C ∈ cycleFamily G L, Disjoint (f.labels C) W)
    (links : ∀ C ∈ cycleFamily G L, ∀ D ∈ cycleFamily G L,
      Disjoint (cycleVertices C) (cycleVertices D) →
      (mutualComponents ends (f.labels C) (f.labels D)).card ≤ b+1)
    (hδ : meanDeficit G < 1) (hk : 0 < k) (hlo : k < K+1) (hK : 2*K ≤ L)
    (hc : 0 < 1 - L*meanDeficit G/2 - 3*Fintype.card X/(2:ℝ)^k) :
    ((labelledForest ends W).dens:ℝ) ≤
      1/2 + (1+(2:ℝ)^b*((L:ℝ)^5/2^s))*(1+(3/2:ℝ)*L^2/2^s) /
        ((1-L*meanDeficit G/2-3*Fintype.card X/(2:ℝ)^k)*Real.log (((K+1:ℕ):ℝ)/k)) := by
  let c : ℝ := 1 - L*meanDeficit G/2 - 3*Fintype.card X/(2:ℝ)^k
  let l := Real.log (((K+1:ℕ):ℝ)/k)
  let t := 1+(3/2:ℝ)*L^2/2^s
  let m := cycleMass G L
  have hl : 0 < l := Real.log_pos ((one_lt_div (by exact_mod_cast hk)).mpr (by exact_mod_cast hlo))
  have ht : 0 < t := by dsimp [t]; positivity
  have h : c*(l/4) ≤ t*m := logarithmic_cycle_weight G hg hd hδ hk hlo.le hK hc.le
  have hm : 0 < m := pos_of_mul_pos_right ((mul_pos hc (div_pos hl (by norm_num))).trans_le h) ht.le
  refine (f.moderate_forest_bound hconn hg hd hdeg W outside links hm).trans (add_le_add_right ?_ _)
  let a := 1+(2:ℝ)^b*((L:ℝ)^5/2^s)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  change a/(4*m) ≤ a*t/(c*l)
  apply (div_le_div_iff₀ (by positivity) (mul_pos hc hl)).mpr
  have he : c*l ≤ t*(4*m) := by linarith
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he ha

end
end PancyclicPaper


/-! Removing short cycles directly from a labelled graph. A connected
nonempty support of a circulation is enough to exclude the forest event.
In particular this includes a singleton loop and a pair of parallel labels. -/

namespace PancyclicPaper
open Finset SimpleGraph Matrix
open scoped Classical
noncomputable section
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (ends : E → Sym2 V)

def cyclicSupport (S : Finset E) : Prop :=
  carriedBy (graphOfLabels ends S) (labelVertices ends S) ∧
    ∃ z : evenSpace ends, labelSupport ends z = S ∧ z ≠ 0

omit [DecidableEq E] [Fintype E] in
theorem label_vertex_count (S : Finset E) : (labelVertices ends S).card ≤ 2*S.card := by
  have eq : labelVertices ends S = S.biUnion (fun e ↦ (ends e).toFinset) := by
    ext v; simp [labelVertices,Sym2.mem_toFinset]
  rw [eq,mul_comm]
  exact card_biUnion_le_card_mul S _ 2 fun e _ ↦ by rw [Sym2.card_toFinset]; split <;> decide

theorem labelled_short_cover [Fintype (evenSpace ends)] (hc : (underlyingGraph ends).Connected)
    (W : Finset E) (D : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hforest : 1/2 + ε ≤ ((labelledForest ends W).dens:ℝ)) :
    ∃ U : Finset V, (U.card:ℝ)*(4*ε) ≤ (2*D:ℝ)*((2*D:ℝ)^3+1)*2^D ∧
      (∀ v ∈ U, ∃ S, cyclicSupport ends S ∧ Disjoint S W ∧ S.card ≤ D ∧
        v ∈ labelVertices ends S ∧ labelVertices ends S ⊆ U) ∧
      ∀ S : Finset E, cyclicSupport ends S → Disjoint S W → S.card ≤ D →
        ∃ v ∈ U, v ∈ labelVertices ends S := by
  let F := univ.filter fun S : Finset E ↦ cyclicSupport ends S ∧ Disjoint S W ∧ S.card ≤ D
  have spec (S) (h : S ∈ F) := (mem_filter.mp h).2
  obtain ⟨T,hT,hdis,hcov⟩ := disjoint_packing_cover F (labelVertices ends) (fun S h ↦ (spec _ h).1.1.1)
  let U := T.biUnion (labelVertices ends)
  have contains (v) (hv : v ∈ U) : ∃ S, cyclicSupport ends S ∧ Disjoint S W ∧ S.card ≤ D ∧
      v ∈ labelVertices ends S ∧ labelVertices ends S ⊆ U := by
    obtain ⟨S,hS,hv⟩ := mem_biUnion.mp hv
    have hs := spec S (hT hS)
    exact ⟨S,hs.1,hs.2.1,hs.2.2,hv,fun _ he ↦ mem_biUnion.mpr ⟨S,hS,he⟩⟩
  refine ⟨U,?_,contains,fun S hs hw hD ↦ hcov S (mem_filter.mpr ⟨mem_univ _,hs,hw,hD⟩)⟩
  have vert (S) (h : S ∈ T) : (labelVertices ends S).card ≤ 2*D :=
    (label_vertex_count ends S).trans (Nat.mul_le_mul_left 2 (spec _ (hT h)).2.2)
  have hsize : U.card ≤ T.card*(2*D) := card_biUnion_le_card_mul _ _ _ vert
  rcases T.eq_empty_or_nonempty with he | hn
  · simp [U,he]; positivity
  have hh := disjoint_region_avoidance ends hc T hn D (2*D) hdis
    (fun S h ↦ (spec _ (hT h)).1.1) (fun S h ↦ ⟨(spec _ (hT h)).2.2,vert _ h⟩)
    (fun S h ↦ by
      obtain ⟨z,hz,_⟩ := (spec _ (hT h)).1.2
      refine ⟨z,mem_filter.mpr ⟨mem_univ _,fun e he ↦ ?_⟩⟩
      have ha : e ∈ labelSupport ends z := hz.symm ▸ he
      exact (mem_filter.mp ha).2) (labelledForest ends W) (fun S h ↦ by
      obtain ⟨⟨_,y,hy,hn⟩,hw,_⟩ := spec _ (hT h)
      refine Finset.disjoint_left.mpr fun z hz ha ↦ hn ((mem_filter.mp hz).2 y ?_)
      intro e he
      rw [hy] at he
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2 e he⟩,Finset.disjoint_left.mp hw he⟩)
  have hpos : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr hn
  have hm := (le_div_iff₀ (by positivity : (0:ℝ) < 4*T.card)).mp
    (le_of_add_le_add_left (hforest.trans hh))
  push_cast at hm
  calc
    _ ≤ ((T.card:ℝ)*(2*D))*(4*ε) := by gcongr; exact_mod_cast hsize
    _ = (2*D:ℝ)*(ε*(4*T.card)) := by ring
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ 2*D)

/-- The underlying simple graph after deletion embeds by choosing one
surviving label for each of its edges, including after vertex deletion. -/
def residualGraph (W : Finset E) (U : Finset V) := (graphAfter ends W).induce ((U : Set V)ᶜ)

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem residual_embedding (W : Finset E) (U : Finset V) :
    ∃ f : LabelEmbedding (residualGraph ends W U) ends,
      (∀ x, f.vertex x = x.val) ∧ ∀ e, f.edge e ∉ W := by
  let J := residualGraph ends W U
  let k : ((U : Set V)ᶜ : Set V) ↪ V := Function.Embedding.subtype _
  have per (i : J.edgeSet) : ∃ e : E, e ∉ W ∧ ends e = i.val.map k := by
    obtain ⟨⟨x,y⟩,hxy⟩ := Sym2.mk_surjective i.val
    have h : J.Adj x y := by
      change s(x,y) ∈ J.edgeSet
      rw [show s(x,y) = i.val from hxy]; exact i.prop
    obtain ⟨⟨⟨e,hw⟩,he⟩,_⟩ := h
    exact ⟨e,hw,he.trans (congrArg (Sym2.map k) hxy)⟩
  choose pick hp he using per
  have hi : Function.Injective pick := by
    intro i j h
    have hmap := (he i).symm.trans ((congrArg ends h).trans (he j))
    exact Subtype.ext (k.sym2Map.injective hmap)
  exact ⟨⟨k,⟨pick,hi⟩,he⟩,fun _ ↦ rfl,hp⟩

theorem residual_girth {U P : Finset V} {D : ℕ} (W : Finset E)
    (cover : ∀ S : Finset E, cyclicSupport ends S → Disjoint S W → S.card ≤ D →
      ∃ v ∈ U, v ∈ labelVertices ends S) :
    noShortCycle (residualGraph ends W (U ∪ P)) D := by
  obtain ⟨f,hv,hw⟩ := residual_embedding ends W (U ∪ P)
  intro x p hp
  by_contra! hL
  let C := p.edges.toFinset
  have hc : isCycleSet _ C := ⟨x,p,hp,rfl⟩
  have hs : cyclicSupport ends (f.labels C) := ⟨f.labels_carried hc,f.embedded_cycle_vector hc⟩
  have hdis : Disjoint (f.labels C) W := by
    refine Finset.disjoint_left.mpr fun e he ↦ ?_
    obtain ⟨i,_,rfl⟩ := mem_map.mp he
    exact hw i
  have hD : (f.labels C).card ≤ D := by
    rw [f.labels_card hc,List.toFinset_card_of_nodup hp.edges_nodup,Walk.length_edges]; exact hL
  obtain ⟨v,hu,hv'⟩ := cover _ hs hdis hD
  rw [f.labels_vertices hc] at hv'
  obtain ⟨i,_,rfl⟩ := mem_map.mp hv'
  exact i.prop (mem_union_left _ (hv i ▸ hu))

end
end PancyclicPaper

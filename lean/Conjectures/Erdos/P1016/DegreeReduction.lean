import Conjectures.Erdos.P1016.SubcubicBound


/-! Vertex and edge equivalences preserve the labelled cycle space with
its specified edge coordinates. This allows singling out the edge and
vertex to be removed in a series reduction. -/

namespace PancyclicPaper
open Finset SimpleGraph Matrix
open scoped Classical
noncomputable section
variable {V V' E E' : Type*} [DecidableEq V] [DecidableEq V'] [Fintype E] [Fintype E']

private theorem pair_rename (v : V ≃ V') (p : Sym2 V) (x : V) :
    vertexPair (p.map v) (v x) = vertexPair p x := by
  induction p using Sym2.inductionOn with
  | _ a b => simp [vertexPair, Pi.single_apply]

def renameEven {old : E → Sym2 V} {new : E' → Sym2 V'} (v : V ≃ V') (e : E ≃ E')
    (maps : ∀ i, new (e i) = (old i).map v) : evenSpace new ≃ₗ[Bit] evenSpace old := by
  have eq (g : E' → Bit) (x : V) :
      ((incidence old).mulVec (fun i ↦ g (e i))) x = ((incidence new).mulVec g) (v x) := by
    change (∑ i : E, vertexPair (old i) x * g (e i)) = ∑ j : E', vertexPair (new j) (v x)*g j
    rw [← e.sum_comp (fun j ↦ vertexPair (new j) (v x)*g j)]
    simp only [maps,pair_rename]
  refine { toFun := fun z ↦ ⟨fun i ↦ z.val (e i), LinearMap.mem_ker.mpr (funext fun x ↦
              (eq z.val x).trans (congrFun (LinearMap.mem_ker.mp z.prop) (v x)))⟩
           invFun := fun z ↦ ⟨fun j ↦ z.val (e.symm j), LinearMap.mem_ker.mpr ?_⟩
           left_inv := fun z ↦ Subtype.ext (funext fun j ↦ by simp)
           right_inv := fun z ↦ Subtype.ext (funext fun i ↦ by simp)
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl }
  funext y
  obtain ⟨x,rfl⟩ := v.surjective y
  have h := (eq (fun j ↦ z.val (e.symm j)) x).symm
  simp only [Equiv.symm_apply_apply] at h
  exact h.trans (congrFun (LinearMap.mem_ker.mp z.prop) x)

theorem rename_forest_bound [DecidableEq E] [DecidableEq E'] {old : E → Sym2 V} {new : E' → Sym2 V'}
    [Fintype (evenSpace old)] [Fintype (evenSpace new)] (v : V ≃ V') (e : E ≃ E')
    (maps : ∀ i, new (e i) = (old i).map v) (W : Finset E) (U : Finset E')
    (marks : ∀ i ∈ W, e i ∈ U) :
    ((labelledForest old W).dens:ℝ) ≤ (labelledForest new U).dens :=
  forest_density_of_restriction old new (renameEven v e maps) e (fun _ _ ↦ rfl) W U marks

private theorem count_rename (v : V ≃ V') (p : Sym2 V) (x : V) :
    (p.map v).toMultiset.count (v x) = p.toMultiset.count x := by
  induction p using Sym2.inductionOn with
  | _ a b =>
    by_cases ha : x = a <;> by_cases hb : x = b <;>
      simp_all [Sym2.toMultiset, List.count_cons, eq_comm]

theorem degree_renamed {old : E → Sym2 V} {new : E' → Sym2 V'} (v : V ≃ V') (e : E ≃ E')
    (maps : ∀ i, new (e i) = (old i).map v) (x : V) : labelDegree new (v x) = labelDegree old x := by
  unfold labelDegree
  rw [← e.sum_comp (fun j ↦ (new j).toMultiset.count (v x))]
  simp only [maps,count_rename]

end
end PancyclicPaper


/-! Local degree bookkeeping for deletion of a leaf or suppression of
a two-valent vertex. The degree formula also handles parallel edges
which become loops after suppression. -/

namespace PancyclicPaper
open Finset SimpleGraph Matrix
open scoped Classical
noncomputable section
variable {V E : Type*} [DecidableEq V] [Fintype E]
variable (a : V) (lifted : E → Sym2 (Option V))

theorem two_endpoint_count {α : Type*} [DecidableEq α] (v x y : α) :
    s(x,y).toMultiset.count v = (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
  by_cases hx : v = x <;> by_cases hy : v = y <;> simp_all [Sym2.toMultiset, eq_comm]

private theorem fold_count (p : Sym2 (Option V)) (v : V) :
    (p.map (joinVertices a)).toMultiset.count v = p.toMultiset.count (some v) +
      if v = a then p.toMultiset.count none else 0 := by
  induction p using Sym2.inductionOn with
  | _ i j =>
    cases i <;> cases j <;> simp [two_endpoint_count,joinVertices] <;> split_ifs <;> simp_all

private theorem degree_split_at (w : Option V) :
    labelDegree (splitLabels a lifted) w = labelDegree lifted w +
      (s(none,some a) : Sym2 (Option V)).toMultiset.count w := by
  simp [labelDegree,Fintype.sum_option,splitLabels,Nat.add_comm]

theorem series_degree (x : V) :
    labelDegree (mergedLabels a lifted) x + (if x = a then 2 else 0) =
      labelDegree (splitLabels a lifted) (some x) +
        (if x = a then labelDegree (splitLabels a lifted) none else 0) := by
  rw [degree_split_at,degree_split_at]
  simp only [labelDegree,mergedLabels,fold_count]
  by_cases h : x = a <;> simp [h,two_endpoint_count,sum_add_distrib]
  omega

/-- The row of the binary incidence matrix at the removed vertex has
at most one nonzero entry among the other labels. -/
theorem series_row [DecidableEq E] (h : labelDegree (splitLabels a lifted) none ≤ 2) :
    ∃ other : Option E, ∀ e, incidence lifted none e = if other = some e then 1 else 0 := by
  rw [degree_split_at] at h
  have low : labelDegree lifted none ≤ 1 := by simpa [Sym2.toMultiset] using h
  let T := incidentLabels lifted none
  have small : T.card ≤ 1 := (incident_le_degree lifted none).trans low
  have val (e : E) : incidence lifted none e = if e ∈ T then 1 else 0 := by
    have hle : (lifted e).toMultiset.count none ≤ 1 := (single_le_sum
      (s := univ) (f := fun i ↦ (lifted i).toMultiset.count none) (fun i _ ↦ Nat.zero_le _) (mem_univ e)).trans low
    change vertexPair (lifted e) none = _
    rw [← endpoint_count_bit]
    by_cases he : e ∈ T
    · have pos := Multiset.count_pos.mpr (Sym2.mem_toMultiset.mpr (mem_filter.mp he).2)
      simp [he,show (lifted e).toMultiset.count none = 1 by omega]
    · have hz : none ∉ lifted e := fun hn ↦ he (mem_filter.mpr ⟨mem_univ _,hn⟩)
      simp [he,Multiset.count_eq_zero.mpr (fun hh ↦ hz (Sym2.mem_toMultiset.mp hh))]
  rcases T.eq_empty_or_nonempty with empty | nonempty
  · exact ⟨none,fun e ↦ by simp [val,empty]⟩
  obtain ⟨i,hi⟩ := nonempty
  have heq : T = {i} := by
    exact (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by simpa using small)).symm
  exact ⟨some i,fun e ↦ by simp [val,heq,eq_comm]⟩

end
end PancyclicPaper


/-! Remove one unmarked vertex of degree at most two. The marked
vertices keep their cardinality and their induced graph acquires no
additional components. -/

namespace PancyclicPaper
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem remove_low_vertex (ends : E → Sym2 V) [Fintype (evenSpace ends)]
    (conn : (underlyingGraph ends).Connected) (P : Finset V) (W : Finset E)
    (internal : W ⊆ internalLabels ends P) (hd : ∀ v, labelDegree ends v ≤ 3)
    {v u : V} {b : E} (ne : v ≠ u) (edge : ends b = s(v,u)) (outside : v ∉ P)
    (low : labelDegree ends v ≤ 2) :
    ∃ (new : {i : E // i ≠ b} → Sym2 {x : V // x ≠ v}) (Q : Finset {x : V // x ≠ v})
      (U : Finset {i : E // i ≠ b}), (underlyingGraph new).Connected ∧ Q.card = P.card ∧
      Nat.card ((underlyingGraph new).induce (Q:Set _)).ConnectedComponent ≤
        Nat.card ((underlyingGraph ends).induce (P:Set _)).ConnectedComponent ∧
      U ⊆ internalLabels new Q ∧ (∀ x, labelDegree new x ≤ 3) ∧
      Module.finrank Bit (evenSpace new) = Module.finrank Bit (evenSpace ends) ∧
      ((labelledForest ends W).dens:ℝ) ≤ (labelledForest new U).dens := by
  let X := {x : V // x ≠ v}
  let F := {i : E // i ≠ b}
  let a : X := ⟨u,ne.symm⟩
  let ev := (Equiv.optionSubtypeNe v).symm
  let ee := (Equiv.optionSubtypeNe b).symm
  let lifted (i : F) := (ends i.val).map ev
  let split := splitLabels a lifted
  let new := mergedLabels a lifted
  let proj := joinVertices a ∘ ev
  have keep (x : X) : proj x.val = x := by
    change joinVertices a ((Equiv.optionSubtypeNe v).symm x.val) = x
    rw [Equiv.optionSubtypeNe_symm_of_ne x.prop]; rfl
  have proj_v : proj v = a := by simp [proj,ev,joinVertices]
  have project (e : F) : new e = (ends e.val).map proj := Sym2.map_map _
  have congruent (i : E) : split (ee i) = (ends i).map ev := by
    by_cases h : i = b
    · subst i
      change splitLabels a lifted ((Equiv.optionSubtypeNe b).symm b) = _
      simp [edge,ev,splitLabels,a,ne.symm]
    · rw [show ee i = some ⟨i,h⟩ from Equiv.optionSubtypeNe_symm_of_ne h]; rfl
  have pull (x : V) : labelDegree split (ev x) = labelDegree ends x := degree_renamed ev ee congruent x
  have none_deg : labelDegree split none ≤ 2 := by
    have h := pull v
    rw [show ev v = none from Equiv.optionSubtypeNe_symm_self v] at h
    exact h.le.trans low
  obtain ⟨other,row⟩ := series_row a lifted none_deg
  let W' := W.map ee.toEmbedding
  let U := compressMarks other W'
  let Q := P.image proj
  have bnot : b ∉ W := fun h ↦ outside ((mem_internal ends).mp (internal h) v (edge ▸ Sym2.mem_mk_left ..))
  have noneW : none ∉ W' := by
    intro hh
    obtain ⟨i,hi,he⟩ := mem_map.mp hh
    exact bnot (ee.injective (he.trans (Equiv.optionSubtypeNe_symm_self b).symm) ▸ hi)
  have Umem (i : F) : i ∈ U ↔ i.val ∈ W := by
    have key : ee i.val = some i := Equiv.optionSubtypeNe_symm_of_ne i.prop
    simp only [U,compressMarks,mem_filter,mem_univ,true_and,noneW,and_false,or_false]
    rw [← key]
    exact mem_map' ee.toEmbedding
  have allQ : ∀ i ∈ U, ∀ x ∈ new i, x ∈ Q := by
    intro i hi x hx
    rw [project] at hx
    obtain ⟨w,hw,rfl⟩ := Sym2.mem_map.mp hx
    exact mem_image_of_mem _ ((mem_internal ends).mp (internal ((Umem i).mp hi)) w hw)
  have injectP : (P:Set V).InjOn proj := by
    intro x hx y hy h
    let x' : X := ⟨x,fun he ↦ outside (he ▸ hx)⟩
    let y' : X := ⟨y,fun he ↦ outside (he ▸ hy)⟩
    exact congrArg Subtype.val ((keep x').symm.trans (h.trans (keep y')))
  let H := underlyingGraph ends
  let J := underlyingGraph new
  have adj {x y : V} (h : H.Adj x y) (hxy : proj x ≠ proj y) : J.Adj (proj x) (proj y) := by
    obtain ⟨⟨i,he⟩,_⟩ := h
    have hn : i ≠ b := by
      intro hi
      have hval : s(v,u) = s(x,y) := edge.symm.trans (hi ▸ he)
      have same := congrArg (Sym2.map proj) hval
      simp only [Sym2.map_mk] at same
      have hpu : proj u = a := keep a
      rw [proj_v,hpu] at same
      exact hxy (Sym2.mk_isDiag_iff.mp (same ▸ (Sym2.mk_isDiag_iff.mpr rfl : s(a,a).IsDiag)))
    exact ⟨⟨⟨i,hn⟩,(project ⟨i,hn⟩).trans (congrArg (Sym2.map proj) he)⟩,hxy⟩
  have walk {x y} (p : H.Walk x y) : J.Reachable (proj x) (proj y) := by
    induction p with
    | nil => exact Reachable.refl _
    | @cons x y w h p ih =>
      by_cases eq : proj x = proj y
      · exact eq ▸ ih
      · exact (adj h eq).reachable.trans ih
  have hJ : J.Connected := by
    have : Nonempty X := ⟨a⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨p⟩ := conn.preconnected x.val y.val
    simpa only [keep] using walk p
  let HP := H.induce (P:Set V)
  let JQ := J.induce (Q:Set X)
  let mp : HP →g JQ := ⟨fun x ↦ ⟨proj x.val,mem_image_of_mem _ x.prop⟩,fun {x y} h ↦ adj h
    (fun he ↦ (H.ne_of_adj h) (injectP x.prop y.prop he))⟩
  have surj : Function.Surjective mp := by
    intro y
    obtain ⟨x,hx,he⟩ := mem_image.mp y.prop
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  have componentSurj : Function.Surjective (ConnectedComponent.map mp) := by
    intro c
    induction c using ConnectedComponent.ind with
    | h y =>
      obtain ⟨x,rfl⟩ := surj y
      exact ⟨HP.connectedComponentMk x,rfl⟩
  refine ⟨new,Q,U,hJ,card_image_of_injOn injectP,Nat.card_le_card_of_surjective _ componentSurj,
    fun i hi ↦ (mem_internal new).mpr (allQ i hi),?_,?_,?_⟩
  · intro x
    have h := series_degree a lifted x
    have eq := pull x.val
    rw [show ev x.val = some x from Equiv.optionSubtypeNe_symm_of_ne x.prop] at eq
    change labelDegree new x + (if x = a then 2 else 0) = labelDegree split (some x) +
      (if x = a then labelDegree split none else 0) at h
    by_cases hx : x = a
    · subst x
      simp only [ite_true] at h
      have := hd a.val
      omega
    · simp [hx] at h
      exact h.le.trans (eq.le.trans (hd x.val))
  · exact ((splitEquiv a lifted).finrank_eq).symm.trans (renameEven ev ee congruent).finrank_eq
  · have h := rename_forest_bound ev ee congruent W W' (fun i hi ↦ mem_map.mpr ⟨i,hi,rfl⟩)
    exact h.trans_eq (clean_forest_density a lifted other row W')

end
end PancyclicPaper


/-! Induct on the number of vertices until every unmarked vertex has
degree three. Only connectivity, the two marked-set bounds, and the
upper degree bound are required of the input subcubic graph. -/

namespace PancyclicPaper
open Finset SimpleGraph
open scoped Classical
noncomputable section

theorem clean_subcubic_at_scale {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    {base j r : ℕ} (hbase : 2^(2^forestAccuracy 0) ≤ base) (hr : scale base (j+1) ≤ r)
    (ends : E → Sym2 V) [Fintype (evenSpace ends)] (hc : (underlyingGraph ends).Connected)
    (P : Finset V) (hP : P.Nonempty) (W : Finset E) (internal : W ⊆ internalLabels ends P)
    (hd : ∀ v, labelDegree ends v ≤ 3) (rank : Module.finrank Bit (evenSpace ends) = r)
    (sz : P.card ≤ 2^(16*scale base j))
    (comp : Nat.card ((underlyingGraph ends).induce (P:Set V)).ConnectedComponent ≤ 2*scale base j) :
    ((labelledForest ends W).dens:ℝ) ≤ multiplier j := by
  generalize hn : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V E with
  | ind n ih =>
    by_cases regular : ∀ v ∉ P, labelDegree ends v = 3
    · exact subcubic_forest_at_scale ends hc P W (fun e he ↦ by
        let u := (ends e).out.1
        have hu := Sym2.out_fst_mem (ends e)
        exact ⟨u,(mem_internal ends).mp (internal he) _ hu,hu⟩) hd regular hbase rank hr sz comp
    push Not at regular
    obtain ⟨v,hv,low⟩ := regular
    obtain ⟨w,hw⟩ := hP
    have : Nontrivial V := ⟨v,w,fun eq ↦ hv (eq ▸ hw)⟩
    obtain ⟨u,adj⟩ := hc.preconnected.exists_adj_of_nontrivial v
    obtain ⟨⟨e,he⟩,hne⟩ := adj
    have small : labelDegree ends v ≤ 2 := by have := hd v; omega
    obtain ⟨new,Q,U,conn,hsize,hcomp,hin,hdegree,hrank,hforest⟩ :=
      remove_low_vertex ends hc P W internal hd hne he hv small
    have card := Fintype.card_congr (Equiv.optionSubtypeNe v)
    rw [Fintype.card_option,hn] at card
    exact hforest.trans (ih _ (by omega : Fintype.card {x // x ≠ v} < n) new conn Q
      (card_pos.mp (hsize ▸ card_pos.mpr ⟨w,hw⟩)) U hin hdegree (hrank.trans rank) (hsize.le.trans sz)
      (hcomp.trans comp) rfl)

end
end PancyclicPaper


/-! Separate two distinct incident edges at a vertex of a loopless
labelled graph. Counting incidences tracks the change in degrees and
the marked edges retained by either copy. -/

namespace PancyclicPaper
open Finset SimpleGraph Function
open scoped Classical
noncomputable section
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]

def assignEnd (a : V) (T : Finset E) (e : E) (v : V) : Option V :=
  if v = a ∧ e ∈ T then none else some v

def movedEnds (ends : E → Sym2 V) (a : V) (T : Finset E) (e : E) :=
  (ends e).map (assignEnd a T e)

omit [Fintype E] in
theorem fold_assigned (a : V) (T : Finset E) (e : E) (v : V) :
    joinVertices a (assignEnd a T e v) = v := by
  by_cases h : v = a ∧ e ∈ T
  · simp [assignEnd,h,joinVertices]
  · simp [assignEnd,h,joinVertices]

omit [Fintype E] in
theorem undo_move (ends : E → Sym2 V) (a : V) (T : Finset E) :
    mergedLabels a (movedEnds ends a T) = ends := by
  funext e
  simp only [mergedLabels,movedEnds,Sym2.map_map]
  exact (Sym2.map_congr (g := id) (fun v _ ↦ fold_assigned a T e v)).trans (congrFun Sym2.map_id _)

omit [Fintype E] in
theorem move_loopless (ends : E → Sym2 V) (a : V) (T : Finset E) (h : ∀ e, ¬(ends e).IsDiag) :
    ∀ e, ¬(splitLabels a (movedEnds ends a T) e).IsDiag := by
  intro e
  cases e with
  | none => simp [splitLabels]
  | some i =>
    have inj : Injective (assignEnd a T i) := (show LeftInverse (joinVertices a) (assignEnd a T i) from
      fold_assigned a T i).injective
    exact fun hh ↦ h i ((Sym2.isDiag_map inj).mp hh)

def growMarks (W : Finset E) (bridge : Bool) : Finset (Option E) :=
  if bridge then insert none (W.map Embedding.some) else W.map Embedding.some

omit [Fintype E] in
theorem mem_grow_some (W : Finset E) (bridge : Bool) (e : E) : some e ∈ growMarks W bridge ↔ e ∈ W := by
  cases bridge <;> simp [growMarks]

omit [Fintype E] in
theorem mem_grow_none (W : Finset E) (bridge : Bool) : none ∈ growMarks W bridge ↔ bridge = true := by
  cases bridge <;> simp [growMarks]

omit [Fintype E] in
theorem grow_card (W : Finset E) (bridge : Bool) : (growMarks W bridge).card = W.card+bridge.toNat := by
  cases bridge <;> simp [growMarks]

def markedInc (ends : E → Sym2 V) (W : Finset E) (v : V) := (incidentLabels ends v ∩ W).card

omit [DecidableEq E] in
theorem loopless_degree (ends : E → Sym2 V) (noLoop : ∀ e, ¬(ends e).IsDiag) (v : V) :
    labelDegree ends v = (incidentLabels ends v).card := by
  rw [incidentLabels,card_eq_sum_ones,sum_filter]
  refine sum_congr rfl fun e _ ↦ ?_
  obtain ⟨⟨x,y⟩,he⟩ := Sym2.mk_surjective (ends e)
  change s(x,y) = ends e at he
  have hn := noLoop e
  rw [← he,Sym2.mk_isDiag_iff] at hn
  rw [← he,two_endpoint_count]
  simp only [Sym2.mem_iff]
  by_cases hx : v = x <;> by_cases hy : v = y <;> simp_all

omit [Fintype E] in
private theorem some_end (ends : E → Sym2 V) (a : V) (T : Finset E) (i : E) (v : V) :
    some v ∈ movedEnds ends a T i ↔ v ∈ ends i ∧ ¬(v = a ∧ i ∈ T) := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := Sym2.mem_map.mp h
    by_cases hc : x = a ∧ i ∈ T <;> simp_all [assignEnd]
  · rintro ⟨hv,hn⟩
    exact Sym2.mem_map.mpr ⟨v,hv,by simp [assignEnd,hn]⟩

omit [Fintype E] in
private theorem none_end (ends : E → Sym2 V) (a : V) (T : Finset E) (i : E) :
    none ∈ movedEnds ends a T i ↔ a ∈ ends i ∧ i ∈ T := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := Sym2.mem_map.mp h
    by_cases hc : x = a ∧ i ∈ T <;> simp_all [assignEnd]
  · rintro ⟨ha,hi⟩
    exact Sym2.mem_map.mpr ⟨a,ha,by simp [assignEnd,hi]⟩

omit [DecidableEq E] in
theorem mem_incident_label (ends : E → Sym2 V) (v : V) (e : E) :
    e ∈ incidentLabels ends v ↔ v ∈ ends e := by simp [incidentLabels]

theorem counts_after_move (ends : E → Sym2 V) (a : V) (T W : Finset E) (g : Bool)
    (hin : T ⊆ incidentLabels ends a) :
    let new := splitLabels a (movedEnds ends a T)
    let U := growMarks W g
    markedInc new U none = (T ∩ W).card + g.toNat ∧
      markedInc new U (some a) + (T ∩ W).card = markedInc ends W a + g.toNat ∧
      ∀ x ≠ a, markedInc new U (some x) = markedInc ends W x := by
  let new := splitLabels a (movedEnds ends a T)
  let U := growMarks W g
  let old := incidentLabels ends a ∩ W
  let I := T ∩ W
  have leOld : I ⊆ old := inter_subset_inter_right hin
  have atNone : incidentLabels new none ∩ U = growMarks I g := by
    ext e
    cases e with
    | none => simp [new,U,mem_incident_label,mem_grow_none,splitLabels]
    | some i =>
      simp only [U,mem_inter,mem_incident_label,new,splitLabels,
        none_end,mem_grow_some,I]
      have h (hi : i ∈ T) := (mem_filter.mp (hin hi)).2
      tauto
  have atCenter : incidentLabels new (some a) ∩ U = growMarks (old \ I) g := by
    ext e
    cases e with
    | none => simp [new,U,mem_incident_label,mem_grow_none,splitLabels]
    | some i =>
      simp only [U,mem_inter,mem_incident_label,new,splitLabels,
        some_end,mem_grow_some,I,old,mem_sdiff]
      tauto
  have another (x : V) (hx : x ≠ a) : incidentLabels new (some x) ∩ U =
      (incidentLabels ends x ∩ W).map Embedding.some := by
    ext e
    cases e with
    | none => simp [new,U,mem_incident_label,splitLabels,hx]
    | some i => simp [new,U,mem_incident_label,splitLabels,some_end,mem_grow_some,hx]
  change (incidentLabels new none ∩ U).card = I.card+g.toNat ∧
    (incidentLabels new (some a) ∩ U).card + I.card = old.card+g.toNat ∧ _
  rw [atNone,atCenter,grow_card,grow_card]
  have size := card_sdiff_add_card_eq_card leOld
  refine ⟨rfl,by omega,fun x hx ↦ ?_⟩
  change (incidentLabels new (some x) ∩ U).card = _
  rw [another x hx,card_map]
  rfl

end
end PancyclicPaper


/-! Splitting a vertex of degree above three removes one unit of excess
degree. The number of marked edges plus the marked incidences still at
high-degree vertices never increases. -/

namespace PancyclicPaper
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def excessDegree (ends : E → Sym2 V) := ∑ v, (labelDegree ends v - 3)
def markCost (ends : E → Sym2 V) (W : Finset E) := W.card +
  ∑ v, if 3 < labelDegree ends v then markedInc ends W v else 0

private theorem sum_at_one {a : V} (f g : V → ℕ) (k : ℕ) (ha : f a+k ≤ g a)
    (h : ∀ x ≠ a, f x = g x) : (∑ x, f x)+k ≤ ∑ x, g x := by
  have heq : ∑ x ∈ univ.erase a, f x = ∑ x ∈ univ.erase a, g x :=
    sum_congr rfl fun x hx ↦ h x (ne_of_mem_erase hx)
  have hf := sum_erase_add (s := univ) f (mem_univ a)
  have hg := sum_erase_add (s := univ) g (mem_univ a)
  omega

omit [Fintype V] in
theorem moved_degrees (ends : E → Sym2 V) (loopless : ∀ e, ¬(ends e).IsDiag) (a : V) (T : Finset E)
    (hin : T ⊆ incidentLabels ends a) (ht : T.card = 2) :
    let new := splitLabels a (movedEnds ends a T)
    labelDegree new none = 3 ∧ labelDegree new (some a) + 1 = labelDegree ends a ∧
      ∀ x ≠ a, labelDegree new (some x) = labelDegree ends x := by
  let new := splitLabels a (movedEnds ends a T)
  have un : growMarks (univ : Finset E) true = univ := by
    ext e; cases e <;> simp [mem_grow_none,mem_grow_some]
  have h := counts_after_move ends a T univ true hin
  dsimp only at h
  simp only [un,inter_univ,markedInc,Bool.toNat_true,ht,
    ← loopless_degree ends loopless,← loopless_degree (splitLabels a (movedEnds ends a T)) (move_loopless ends a T loopless)] at h
  obtain ⟨first,center,rest⟩ := h
  exact ⟨first,by omega,rest⟩

theorem split_budget (ends : E → Sym2 V) (loopless : ∀ e, ¬(ends e).IsDiag) (a : V) (T W : Finset E)
    (high : 3 < labelDegree ends a) (hin : T ⊆ incidentLabels ends a) (ht : T.card = 2)
    (g : Bool) (hmark : g = true → T ⊆ W) :
    let new := splitLabels a (movedEnds ends a T)
    excessDegree new < excessDegree ends ∧ markCost new (growMarks W g) ≤ markCost ends W := by
  let new := splitLabels a (movedEnds ends a T)
  let U := growMarks W g
  obtain ⟨h₀,h₁,h₂⟩ := moved_degrees ends loopless a T hin ht
  obtain ⟨_,h₃,h₄⟩ := counts_after_move ends a T W g hin
  change labelDegree new none = 3 at h₀
  change labelDegree new (some a)+1 = labelDegree ends a at h₁
  change ∀ x ≠ a, labelDegree new (some x) = labelDegree ends x at h₂
  change markedInc new U (some a) + (T ∩ W).card = markedInc ends W a + g.toNat at h₃
  change ∀ x ≠ a, markedInc new U (some x) = markedInc ends W x at h₄
  have hg : markedInc new U (some a) + g.toNat ≤ markedInc ends W a := by
    by_cases hb : g = true
    · rw [inter_eq_left.mpr (hmark hb),ht] at h₃
      have : g.toNat = 1 := hb ▸ rfl
      omega
    · have : g.toNat = 0 := by cases g <;> simp_all
      omega
  have degSum := sum_at_one (a := a) (fun x ↦ labelDegree new (some x) - 3)
    (fun x ↦ labelDegree ends x - 3) 1 (by omega) (fun x hx ↦ by rw [h₂ x hx])
  have marks := sum_at_one (a := a)
    (fun x ↦ if 3 < labelDegree new (some x) then markedInc new U (some x) else 0)
    (fun x ↦ if 3 < labelDegree ends x then markedInc ends W x else 0) g.toNat
    (by simp only [high,ite_true]; split_ifs <;> omega)
    (fun x hx ↦ by rw [h₂ x hx,h₄ x hx])
  constructor
  · change excessDegree new < _
    unfold excessDegree
    rw [Fintype.sum_option,h₀]
    omega
  · change markCost new U ≤ _
    unfold markCost
    rw [Fintype.sum_option,h₀,grow_card]
    simp only [lt_irrefl,ite_false,zero_add]
    omega

/-- Initial credit is at most three per marked edge, since each label
is incident with at most two distinct vertices. -/
theorem initial_mark_cost (ends : E → Sym2 V) (W : Finset E) : markCost ends W ≤ 3*W.card := by
  have total : ∑ v, markedInc ends W v ≤ 2*W.card := by
    have per (v : V) : markedInc ends W v = ∑ e ∈ W, if v ∈ ends e then 1 else 0 := by
      have eq : incidentLabels ends v ∩ W = W.filter (fun e ↦ v ∈ ends e) := by
        ext e; simp only [mem_inter,mem_incident_label,mem_filter,and_comm]
      rw [markedInc,eq,card_eq_sum_ones,sum_filter]
    simp only [per,sum_comm (s := univ) (t := W)]
    calc
      _ = ∑ e ∈ W, (ends e).toFinset.card := by
        apply sum_congr rfl; intro e _
        rw [card_eq_sum_ones,← sum_filter]
        congr 1; ext v; simp [Sym2.mem_toFinset]
      _ ≤ ∑ _e ∈ W, 2 := sum_le_sum fun e _ ↦ by rw [Sym2.card_toFinset]; split <;> decide
      _ = _ := by simp [mul_comm]
  have h : (∑ v, if 3 < labelDegree ends v then markedInc ends W v else 0) ≤ ∑ v, markedInc ends W v :=
    sum_le_sum fun v _ ↦ by split_ifs <;> omega
  unfold markCost; omega

end
end PancyclicPaper


/-! Connectivity of the whole graph and of its marked edges under a
split. A marked bridge joins the two halves whenever a marked edge is
moved to the new copy. -/

namespace PancyclicPaper
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V E X : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V]

def labelBlocks (ends : E → Sym2 V) (W : Finset E) :=
  (touchedComponents (graphOfLabels ends W) (labelVertices ends W)).card

private theorem touched_le (H : SimpleGraph V) (J : SimpleGraph X) (P : Finset V) (Q : Finset X)
    (f : X → V) (inside : ∀ x ∈ Q, f x ∈ P)
    (lift : ∀ x ∈ Q, ∀ y ∈ Q, H.Reachable (f x) (f y) → J.Reachable x y) :
    (touchedComponents J Q).card ≤ (touchedComponents H P).card := by
  classical
  let C := touchedComponents J Q
  choose r hr he using fun i : C ↦ mem_image.mp i.prop
  let code (i : C) : touchedComponents H P :=
    ⟨H.connectedComponentMk (f (r i)),mem_image_of_mem _ (inside _ (hr i))⟩
  apply card_le_card_of_injective (f := code)
  intro i j eq
  have h := ConnectedComponent.exact (congrArg Subtype.val eq : H.connectedComponentMk (f (r i)) = _)
  exact Subtype.ext ((he i).symm.trans ((ConnectedComponent.sound (lift _ (hr i) _ (hr j) h)).trans (he j)))

omit [Fintype V] [Fintype E] in
private theorem bridge_walk (ends : E → Sym2 V) (a : V) (T W : Finset E) (g : Bool) (hg : g = true) :
    (graphOfLabels (splitLabels a (movedEnds ends a T)) (growMarks W g)).Reachable none (some a) :=
  Adj.reachable (show (graphOfLabels _ _).Adj none (some a) from
    ⟨⟨none,(mem_grow_none W g).mpr hg,rfl⟩,by simp⟩)

omit [Fintype V] [Fintype E] in
private theorem lift_split_walk (ends : E → Sym2 V) (a : V) (T W : Finset E) (g : Bool)
    (moved : ∀ e ∈ T, e ∈ W → g = true) {x y : V} (walk : (graphOfLabels ends W).Walk x y) :
    (graphOfLabels (splitLabels a (movedEnds ends a T)) (growMarks W g)).Reachable (some x) (some y) := by
  let J := graphOfLabels (splitLabels a (movedEnds ends a T)) (growMarks W g)
  have stay (e) (he : e ∈ W) (v) : J.Reachable (some v) (assignEnd a T e v) := by
    by_cases hv : v = a ∧ e ∈ T
    · rw [hv.1,show assignEnd a T e a = none by simp [assignEnd,hv.2]]
      exact (bridge_walk ends a T W g (moved e hv.2 he)).symm
    · simp only [assignEnd,if_neg hv]; exact Reachable.refl _
  induction walk with
  | nil => exact Reachable.refl _
  | @cons u v w ha p ih =>
    obtain ⟨⟨e,hW,he⟩,hn⟩ := ha
    have inj : Function.Injective (assignEnd a T e) :=
      (show Function.LeftInverse (joinVertices a) _ from fold_assigned a T e).injective
    have edge : J.Adj (assignEnd a T e u) (assignEnd a T e v) :=
      ⟨⟨some e,(mem_grow_some W g e).mpr hW,congrArg (Sym2.map (assignEnd a T e)) he⟩,inj.ne hn⟩
    exact (stay e hW u).trans (edge.reachable.trans ((stay e hW v).symm.trans ih))

private theorem split_univ_graph {Y I : Type*} [Fintype I] (g : I → Sym2 Y) : graphOfLabels g univ = underlyingGraph g := by
    simp [graphOfLabels,underlyingGraph]

omit [Fintype V] in
theorem split_connected (ends : E → Sym2 V) (a : V) (T : Finset E) (hc : (underlyingGraph ends).Connected) :
    (underlyingGraph (splitLabels a (movedEnds ends a T))).Connected := by
  let new := splitLabels a (movedEnds ends a T)
  let J := underlyingGraph new
  have univU : growMarks (univ : Finset E) true = univ := by
    ext e; cases e <;> simp [mem_grow_some,mem_grow_none]
  have bridge : J.Reachable none (some a) := by
    simpa only [univU,split_univ_graph] using bridge_walk ends a T univ true rfl
  have path (x : V) : J.Reachable (some a) (some x) := by
    obtain ⟨p⟩ := hc.preconnected a x
    rw [← split_univ_graph ends] at p
    simpa only [univU,split_univ_graph] using lift_split_walk ends a T univ true (fun _ _ _ ↦ rfl) p
  apply J.connected_iff_exists_forall_reachable.mpr
  refine ⟨some a, ?_⟩
  intro x
  cases x with
  | none => exact bridge.symm
  | some x => exact path x

theorem split_blocks (ends : E → Sym2 V) (a : V) (T W : Finset E) (g : Bool)
    (moved : ∀ e ∈ T, e ∈ W → g = true) (present : g = true → a ∈ labelVertices ends W) :
    labelBlocks (splitLabels a (movedEnds ends a T)) (growMarks W g) ≤ labelBlocks ends W := by
  let new := splitLabels a (movedEnds ends a T)
  let U := growMarks W g
  let Q := labelVertices new U
  let J := graphOfLabels new U
  have relates (x : Option V) (hx : x ∈ Q) :
      joinVertices a x ∈ labelVertices ends W ∧ J.Reachable x (some (joinVertices a x)) := by
    obtain ⟨i,hi,hh⟩ := (mem_filter.mp hx).2
    cases i with
    | none =>
      have hg := (mem_grow_none W g).mp hi
      change x ∈ s(none,some a) at hh
      rcases Sym2.mem_iff.mp hh with rfl | rfl
      · exact ⟨present hg,bridge_walk ends a T W g hg⟩
      · exact ⟨present hg,Reachable.refl _⟩
    | some e =>
      have hW := (mem_grow_some W g e).mp hi
      obtain ⟨v,hv,rfl⟩ := Sym2.mem_map.mp hh
      rw [fold_assigned]
      refine ⟨mem_filter.mpr ⟨mem_univ _,e,hW,hv⟩,?_⟩
      by_cases h : v = a ∧ e ∈ T
      · rw [h.1,show assignEnd a T e a = none by simp [assignEnd,h.2]]
        exact bridge_walk ends a T W g (moved e h.2 hW)
      · simp only [assignEnd,if_neg h]; exact Reachable.refl _
  apply touched_le (graphOfLabels ends W) J _ Q (joinVertices a) (fun x h ↦ (relates x h).1)
  intro x hx y hy h
  exact (relates x hx).2.trans ((lift_split_walk ends a T W g moved h.some).trans (relates y hy).2.symm)

theorem induced_blocks_le (ends : E → Sym2 V) (W : Finset E) :
    Nat.card ((underlyingGraph ends).induce (labelVertices ends W : Set V)).ConnectedComponent ≤
      labelBlocks ends W := by
  let P := labelVertices ends W
  let J := (underlyingGraph ends).induce (P:Set V)
  let M := graphOfLabels ends W
  let := Fintype.ofFinite J.ConnectedComponent
  have all : touchedComponents J univ = univ :=
    image_univ_of_surjective (fun c ↦ ⟨c.out,c.out_eq⟩)
  rw [Nat.card_eq_fintype_card,← card_univ,← all]
  apply touched_le M J P univ Subtype.val (fun x _ ↦ x.prop)
  intro x _ y _ hr
  obtain ⟨p⟩ := hr
  have support {u v : V} (w : M.Walk u v) (hu : u ∈ P) : ∀ z ∈ w.support, z ∈ P := by
    induction w with
    | nil => simpa using hu
    | @cons a b c h p ih =>
      obtain ⟨⟨e,he,hab⟩,_⟩ := h
      have hb : b ∈ P := mem_filter.mpr ⟨mem_univ _,e,he,hab ▸ Sym2.mem_mk_right ..⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hu
      · exact ih hb z hz
  have leH : M ≤ underlyingGraph ends := fun _ _ ⟨⟨e,_,he⟩,hne⟩ ↦ ⟨⟨e,he⟩,hne⟩
  let q := p.mapLe leH
  exact (q.induce (P:Set V) (by simpa [q] using support p x.prop)).reachable

end
end PancyclicPaper


/-! Split high degree vertices before applying the subcubic forest estimate.
Each split reduces the total excess degree, including when the ambient
vertex and edge types both grow. -/

namespace PancyclicPaper
open Finset SimpleGraph
open scoped Classical
noncomputable section

private theorem select_split_pair {E : Type*} [DecidableEq E] (I W : Finset E) (hi : 4 ≤ I.card) :
    ∃ (T : Finset E) (g : Bool), T.card = 2 ∧ T ⊆ I ∧ (g = true → T ⊆ W) ∧
      (∀ e ∈ T, e ∈ W → g = true) := by
  by_cases h : 2 ≤ (I \ W).card
  · obtain ⟨T,hT,ht⟩ := exists_subset_card_eq h
    exact ⟨T,false,ht,fun _ he ↦ (mem_sdiff.mp (hT he)).1,by simp,
      fun _ he hw ↦ False.elim ((mem_sdiff.mp (hT he)).2 hw)⟩
  · have total := card_sdiff_add_card_inter I W
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (by omega : 2 ≤ (I ∩ W).card)
    exact ⟨T,true,ht,fun _ he ↦ (mem_inter.mp (hT he)).1,fun _ _ he ↦ (mem_inter.mp (hT he)).2,
      fun _ _ _ ↦ rfl⟩

theorem loopless_forest_at_scale {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    {base j r : ℕ} (hbase : 2^(2^forestAccuracy 0) ≤ base) (hr : scale base (j+1) ≤ r)
    (ends : E → Sym2 V) (hc : (underlyingGraph ends).Connected)
    (loopless : ∀ e, ¬(ends e).IsDiag) (W : Finset E) (hne : W.Nonempty)
    (rank : Module.finrank Bit (evenSpace ends) = r) (sz : 2*markCost ends W ≤ 2^(16*scale base j))
    (comp : labelBlocks ends W ≤ 2*scale base j) :
    ((labelledForest ends W).dens:ℝ) ≤ multiplier j := by
  generalize hn : excessDegree ends = n
  induction n using Nat.strong_induction_on generalizing V E with
  | ind n ih =>
    by_cases hd : ∀ v, labelDegree ends v ≤ 3
    · let P := labelVertices ends W
      have hits {e} (he : e ∈ W) (v) (hv : v ∈ ends e) : v ∈ P :=
        mem_filter.mpr ⟨mem_univ _,e,he,hv⟩
      obtain ⟨e,he⟩ := hne
      have nonempty : P.Nonempty := ⟨_,hits he _ (Sym2.out_fst_mem (ends e))⟩
      have hsize := label_vertex_count ends W
      have credit : W.card ≤ markCost ends W := Nat.le_add_right _ _
      exact clean_subcubic_at_scale hbase hr ends hc P nonempty W
        (fun _ he ↦ (mem_internal ends).mpr (hits he)) hd rank (hsize.trans (by omega))
        ((induced_blocks_le ends W).trans comp)
    push Not at hd
    obtain ⟨a,high⟩ := hd
    have count := loopless_degree ends loopless a
    obtain ⟨T,g,ht,hin,hmark,moved⟩ := select_split_pair (incidentLabels ends a) W (by omega)
    let new := splitLabels a (movedEnds ends a T)
    let U := growMarks W g
    have present (hg : g = true) : a ∈ labelVertices ends W := by
      obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < T.card)
      exact mem_filter.mpr ⟨mem_univ _,e,hmark hg he,(mem_incident_label ..).mp (hin he)⟩
    have extend (e) (he : e ∈ W) : some e ∈ U := (mem_grow_some W g e).mpr he
    obtain ⟨decrease,credit⟩ := split_budget ends loopless a T W high hin ht g hmark
    have newRank := (splitEquiv a (movedEnds ends a T)).finrank_eq
    rw [undo_move] at newRank
    have comparison := split_forest_bound a (movedEnds ends a T) W U extend
    rw [undo_move] at comparison
    obtain ⟨e,he⟩ := hne
    exact comparison.trans (ih _ (decrease.trans_eq hn) new (split_connected ends a T hc)
      (move_loopless ends a T loopless) U ⟨_,extend e he⟩ (newRank.trans rank)
      ((Nat.mul_le_mul_left 2 credit).trans sz) ((split_blocks ends a T W g moved present).trans comp) rfl)

end
end PancyclicPaper


/-! Enter the labelled forest estimate with the actual union of cycles
from the rank iteration. The two endpoints of each marked edge and the
marked incidences at high degree vertices are paid for at the same scale. -/

namespace PancyclicPaper
open Finset SimpleGraph
open scoped Classical
noncomputable section

private theorem mark_budget_at_scale {m R : ℕ} (hR : 5 ≤ R) (hm : m ≤ 2^(2*R)+2^R+5*R) :
    6*m ≤ 2^(16*R) := by
  have h₁ := five_mul_le_pow hR
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (show R ≤ 2*R by omega)
  have h₃ := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*R+5 ≤ 16*R by omega)
  rw [pow_add] at h₃
  norm_num at h₃
  omega

theorem connected_forest_bounds : ∃ base : ℕ, 512 ≤ base ∧ ConnectedForestAtScales base := by
  let base := max 512 (2^(2^forestAccuracy 0))
  have hb : 512 ≤ base := le_max_left ..
  have hA : 2^(2^forestAccuracy 0) ≤ base := le_max_right ..
  refine ⟨base,hb,?_⟩
  intro j n G hc hr F cycles hF hrank hsize
  let R := scale base j
  let S := F.biUnion id
  let W := edgeLabels G S
  have hlarge := scale_lower hb j
  have hR : 5 ≤ R := by dsimp [R]; omega
  have Spos : S.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    change 2*R ≤ insideRank G S at hrank
    rw [he,inside_rank_empty] at hrank
    omega
  have imageW : W.image (edgeEnds G) = S := by
    ext e
    constructor
    · intro he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hi).2
    · intro he
      obtain ⟨C,hC,heC⟩ := mem_biUnion.mp he
      obtain ⟨i,_,rfl⟩ := mem_image.mp ((cycle_labels_image G (cycles C hC)).symm ▸ heC)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
  have Wpos : W.Nonempty := image_nonempty.mp (imageW.symm ▸ Spos)
  have sameCard : W.card = S.card := (card_image_of_injective W Subtype.val_injective).symm.trans
    (congrArg Finset.card imageW)
  have credit := initial_mark_cost (edgeEnds G) W
  have hbudget := mark_budget_at_scale hR (by exact_mod_cast hsize : S.card ≤ 2^(2*R)+2^R+5*R)
  have vertices : labelVertices (edgeEnds G) W = cycleVertices S := by
    conv_rhs => rw [← imageW]
    ext v
    simp [labelVertices,cycleVertices]
  have blocks : labelBlocks (edgeEnds G) W = markedComponents S := by
    have graph := congrArg (fun t : Finset (Sym2 (Fin n)) ↦ (t : Set (Sym2 (Fin n)))) imageW
    simp only [coe_image] at graph
    rw [labelBlocks,markedComponents,vertices,graphOfLabels,graph]
  have conn : (underlyingGraph (edgeEnds G)).Connected := by
    simpa only [edgeEnds,underlyingGraph,Subtype.range_coe_subtype,Set.ofPred_mem_eq,
      fromEdgeSet_edgeSet] using hc
  rw [← labelledForest_density]
  exact loopless_forest_at_scale hA hr (edgeEnds G) conn (fun e ↦ G.not_isDiag_of_mem_edgeSet e.prop)
    W Wpos rfl (by change 2*markCost (edgeEnds G) W ≤ 2^(16*R); omega) (blocks.le.trans ((components_of_cycle_union G F cycles).trans hF))

end
end PancyclicPaper

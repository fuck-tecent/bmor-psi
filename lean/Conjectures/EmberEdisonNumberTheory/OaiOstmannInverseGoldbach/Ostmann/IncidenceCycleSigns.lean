import Mathlib.Algebra.BigOperators.Group.List.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SampleEqualityPatterns
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetProductCoordinates

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/IncidenceCirculation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem list_sum_finset_sum {X I R : Type*} [AddCommMonoid R]
    (xs : List X) (s : Finset I) (f : I → X → R) :
    (∑ i ∈ s, (xs.map (f i)).sum) = (xs.map fun x => ∑ i ∈ s, f i x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem walk_dart_difference {V R : Type*} [AddCommGroup R] {G : SimpleGraph V}
    {u v : V} (w : G.Walk u v) (f : V → R) :
    (w.darts.map fun d => f d.fst - f d.snd).sum = f u - f v := by
  induction w with
  | nil => simp
  | cons h w ih =>
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, ih]
    abel

theorem walk_dart_reverse_difference {V R : Type*} [AddCommGroup R] {G : SimpleGraph V}
    {u v : V} (w : G.Walk u v) (f : V → R) :
    (w.darts.map fun d => f d.snd - f d.fst).sum = f v - f u := by
  induction w with
  | nil => simp
  | cons h w ih =>
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, ih]
    abel

theorem incidenceDart_exists {L C Q : Type*} (component : L → C) (quartet : L → Q)
    (d : (incidenceGraph component quartet).Dart) :
    ∃ i : L,
      (d.fst = Sum.inl (component i) ∧ d.snd = Sum.inr (quartet i)) ∨
      (d.fst = Sum.inr (quartet i) ∧ d.snd = Sum.inl (component i)) := by
  rcases d with ⟨⟨x, y⟩, h⟩
  cases x with
  | inl c =>
    cases y with
    | inl c' => exact False.elim h
    | inr q =>
      obtain ⟨i, hc, hq⟩ := h
      exact ⟨i, Or.inl ⟨congrArg Sum.inl hc.symm, congrArg Sum.inr hq.symm⟩⟩
  | inr q =>
    cases y with
    | inr q' => exact False.elim h
    | inl c =>
      obtain ⟨i, hc, hq⟩ := h
      exact ⟨i, Or.inr ⟨congrArg Sum.inr hq.symm, congrArg Sum.inl hc.symm⟩⟩

noncomputable def incidenceDartLabel {L C Q : Type*} (component : L → C) (quartet : L → Q)
    (d : (incidenceGraph component quartet).Dart) : L :=
  Classical.choose (incidenceDart_exists component quartet d)

theorem incidenceDartLabel_spec {L C Q : Type*} (component : L → C) (quartet : L → Q)
    (d : (incidenceGraph component quartet).Dart) :
    (d.fst = Sum.inl (component (incidenceDartLabel component quartet d)) ∧
      d.snd = Sum.inr (quartet (incidenceDartLabel component quartet d))) ∨
    (d.fst = Sum.inr (quartet (incidenceDartLabel component quartet d)) ∧
      d.snd = Sum.inl (component (incidenceDartLabel component quartet d))) :=
  Classical.choose_spec (incidenceDart_exists component quartet d)

def incidenceDartSign {L C Q : Type*} {component : L → C} {quartet : L → Q}
    (d : (incidenceGraph component quartet).Dart) : ℤ :=
  match d.fst with
  | Sum.inl _ => 1
  | Sum.inr _ => -1

noncomputable def incidenceWalkSign {L C Q : Type*} [DecidableEq L]
    (component : L → C) (quartet : L → Q) {u v : C ⊕ Q}
    (w : (incidenceGraph component quartet).Walk u v) (i : L) : ℤ :=
  (w.darts.map fun d => if incidenceDartLabel component quartet d = i then incidenceDartSign d else 0).sum

theorem incidenceWalkSign_block_sum {L C Q B : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq B] (component : L → C) (quartet : L → Q) {u v : C ⊕ Q}
    (w : (incidenceGraph component quartet).Walk u v) (block : L → B) (b : B) :
    (∑ i ∈ Finset.univ.filter (fun i => block i = b), incidenceWalkSign component quartet w i) =
      (w.darts.map fun d => if block (incidenceDartLabel component quartet d) = b
        then incidenceDartSign d else 0).sum := by
  unfold incidenceWalkSign
  rw [list_sum_finset_sum]
  congr 1
  apply List.map_congr_left
  intro d _
  simp

theorem incidenceDart_component_difference {L C Q : Type*} [DecidableEq C] [DecidableEq Q]
    (component : L → C) (quartet : L → Q) (d : (incidenceGraph component quartet).Dart) (c : C) :
    (if component (incidenceDartLabel component quartet d) = c then incidenceDartSign d else 0) =
      (if d.fst = Sum.inl c then (1 : ℤ) else 0) - (if d.snd = Sum.inl c then 1 else 0) := by
  rcases incidenceDartLabel_spec component quartet d with ⟨hfst, hsnd⟩ | ⟨hfst, hsnd⟩
  · simp [incidenceDartSign, hfst, hsnd]
  · simp only [incidenceDartSign, hfst, hsnd, Sum.inl.injEq,
      Sum.inr_ne_inl, ite_false, zero_sub]
    split_ifs <;> rfl

theorem incidenceDart_quartet_difference {L C Q : Type*} [DecidableEq C] [DecidableEq Q]
    (component : L → C) (quartet : L → Q) (d : (incidenceGraph component quartet).Dart) (q : Q) :
    (if quartet (incidenceDartLabel component quartet d) = q then incidenceDartSign d else 0) =
      (if d.snd = Sum.inr q then (1 : ℤ) else 0) - (if d.fst = Sum.inr q then 1 else 0) := by
  rcases incidenceDartLabel_spec component quartet d with ⟨hfst, hsnd⟩ | ⟨hfst, hsnd⟩
  · simp [incidenceDartSign, hfst, hsnd]
  · simp only [incidenceDartSign, hfst, hsnd, Sum.inr.injEq,
      Sum.inl_ne_inr, ite_false, zero_sub]
    split_ifs <;> rfl

theorem incidenceWalkSign_component_balanced {L C Q : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq C] [DecidableEq Q] (component : L → C) (quartet : L → Q) {v : C ⊕ Q}
    (w : (incidenceGraph component quartet).Walk v v) (c : C) :
    (∑ i ∈ Finset.univ.filter (fun i => component i = c), incidenceWalkSign component quartet w i) = 0 := by
  rw [incidenceWalkSign_block_sum]
  simp_rw [incidenceDart_component_difference]
  simpa only [sub_self] using walk_dart_difference w
    (fun x : C ⊕ Q => if x = Sum.inl c then (1 : ℤ) else 0)

theorem incidenceWalkSign_quartet_balanced {L C Q : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq C] [DecidableEq Q] (component : L → C) (quartet : L → Q) {v : C ⊕ Q}
    (w : (incidenceGraph component quartet).Walk v v) (q : Q) :
    (∑ i ∈ Finset.univ.filter (fun i => quartet i = q), incidenceWalkSign component quartet w i) = 0 := by
  rw [incidenceWalkSign_block_sum]
  simp_rw [incidenceDart_quartet_difference]
  simpa only [sub_self] using walk_dart_reverse_difference w
    (fun x : C ⊕ Q => if x = Sum.inr q then (1 : ℤ) else 0)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/ParallelCycle.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

def parallelCycleSign {I : Type*} [DecidableEq I] (i j k : I) : ℤ :=
  (if k = i then 1 else 0) - (if k = j then 1 else 0)

theorem parallelCycleSign_left {I : Type*} [DecidableEq I] (i j : I) (hij : i ≠ j) :
    parallelCycleSign i j i = 1 := by simp [parallelCycleSign, hij]

theorem parallelCycleSign_right {I : Type*} [DecidableEq I] (i j : I) (hij : i ≠ j) :
    parallelCycleSign i j j = -1 := by simp [parallelCycleSign, Ne.symm hij]

theorem parallelCycleSign_other {I : Type*} [DecidableEq I] (i j k : I)
    (hki : k ≠ i) (hkj : k ≠ j) : parallelCycleSign i j k = 0 := by
  simp [parallelCycleSign, hki, hkj]

theorem sum_parallelCycleSign {I : Type*} [DecidableEq I] (s : Finset I) (i j : I) :
    (∑ k ∈ s, parallelCycleSign i j k) =
      (if i ∈ s then 1 else 0) - (if j ∈ s then 1 else 0) := by
  simp [parallelCycleSign, Finset.sum_sub_distrib]

theorem parallelCycleSign_balanced {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    (block : I → J) (i j : I) (hij : block i = block j) (b : J) :
    (∑ k ∈ Finset.univ.filter (fun k => block k = b), parallelCycleSign i j k) = 0 := by
  rw [sum_parallelCycleSign]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hij, sub_self]

theorem parallelCycle_preserves_blocks {I J G : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq J] [CommGroup G] (block : I → J) (i j : I)
    (hij : block i = block j) (b : J) (z : G) (m : I → G) :
    (∏ k ∈ Finset.univ.filter (fun k => block k = b),
      cycleMultiply (parallelCycleSign i j) z m k) =
      ∏ k ∈ Finset.univ.filter (fun k => block k = b), m k := by
  exact cycleMultiply_preserves_product _ _ (parallelCycleSign_balanced block i j hij b) z m

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/IncidenceCycleSigns.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem list_label_sum_eq_zero {X L R : Type*} [DecidableEq L] [AddCommMonoid R]
    (xs : List X) (label : X → L) (f : X → R) (i : L) (hi : i ∉ xs.map label) :
    (xs.map fun x => if label x = i then f x else 0).sum = 0 := by
  apply List.sum_eq_zero
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  have hne : label x ≠ i := fun h => hi (List.mem_map.mpr ⟨x, hx, h⟩)
  simp only [hne, ite_false]

theorem list_label_sum_of_mem {X L R : Type*} [DecidableEq L] [AddCommMonoid R]
    (xs : List X) (label : X → L) (f : X → R) (h : (xs.map label).Nodup)
    (x : X) (hx : x ∈ xs) :
    (xs.map fun y => if label y = label x then f y else 0).sum = f x := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with hxy | hx
    · subst x
      simp only [List.map_cons, List.sum_cons, ite_true]
      rw [list_label_sum_eq_zero ys label f (label y) h.1, add_zero]
    · have hne : label y ≠ label x := fun heq => h.1 (List.mem_map.mpr ⟨x, hx, heq.symm⟩)
      simp only [List.map_cons, List.sum_cons, hne, ite_false, zero_add]
      exact ih h.2 hx

theorem incidenceDart_edge_of_label {L C Q : Type*}
    (component : L → C) (quartet : L → Q) (d : (incidenceGraph component quartet).Dart) :
    d.edge = s(Sum.inl (component (incidenceDartLabel component quartet d)),
      Sum.inr (quartet (incidenceDartLabel component quartet d))) := by
  rcases incidenceDartLabel_spec component quartet d with ⟨hfst, hsnd⟩ | ⟨hfst, hsnd⟩
  · simp only [SimpleGraph.Dart.edge, hfst, hsnd]
  · simp only [SimpleGraph.Dart.edge, hfst, hsnd, Sym2.eq_swap]

theorem incidenceWalk_labels_nodup {L C Q : Type*}
    (component : L → C) (quartet : L → Q) {u v : C ⊕ Q}
    (w : (incidenceGraph component quartet).Walk u v) (hw : w.IsTrail) :
    (w.darts.map (incidenceDartLabel component quartet)).Nodup := by
  let edge : L → Sym2 (C ⊕ Q) := fun i => s(Sum.inl (component i), Sum.inr (quartet i))
  have hmap : (w.darts.map (incidenceDartLabel component quartet)).map edge = w.edges := by
    rw [List.map_map, SimpleGraph.Walk.edges]
    apply List.map_congr_left
    intro d _
    exact (incidenceDart_edge_of_label component quartet d).symm
  exact List.Nodup.of_map edge (hmap.symm ▸ hw.edges_nodup)

theorem incidenceDartSign_eq_one_or_neg_one {L C Q : Type*}
    {component : L → C} {quartet : L → Q} (d : (incidenceGraph component quartet).Dart) :
    incidenceDartSign d = 1 ∨ incidenceDartSign d = -1 := by
  unfold incidenceDartSign
  cases d.fst <;> simp

theorem incidenceWalkSign_values {L C Q : Type*} [DecidableEq L]
    (component : L → C) (quartet : L → Q) {u v : C ⊕ Q}
    (w : (incidenceGraph component quartet).Walk u v) (hw : w.IsTrail) (i : L) :
    incidenceWalkSign component quartet w i = 0 ∨
      incidenceWalkSign component quartet w i = 1 ∨ incidenceWalkSign component quartet w i = -1 := by
  by_cases hi : i ∈ w.darts.map (incidenceDartLabel component quartet)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hi
    right
    rw [incidenceWalkSign, list_label_sum_of_mem _ _ _ (incidenceWalk_labels_nodup component quartet w hw) d hd]
    exact incidenceDartSign_eq_one_or_neg_one d
  · left
    exact list_label_sum_eq_zero _ _ _ i hi

theorem incidenceCycleSign_nonzero {L C Q : Type*} [DecidableEq L]
    (component : L → C) (quartet : L → Q) {v : C ⊕ Q}
    (w : (incidenceGraph component quartet).Walk v v) (hw : w.IsCycle) :
    ∃ i : L, incidenceWalkSign component quartet w i = 1 ∨ incidenceWalkSign component quartet w i = -1 := by
  have hne : w.darts ≠ [] := fun h => hw.not_nil (SimpleGraph.Walk.darts_eq_nil.mp h)
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil w.darts hne
  refine ⟨incidenceDartLabel component quartet d, ?_⟩
  rw [incidenceWalkSign, list_label_sum_of_mem _ _ _
    (incidenceWalk_labels_nodup component quartet w hw.isTrail) d hd]
  exact incidenceDartSign_eq_one_or_neg_one d

theorem exists_balanced_incidence_sign {L C Q : Type*}
    [Fintype L] [Fintype C] [Fintype Q] [Nonempty L]
    [DecidableEq L] [DecidableEq C] [DecidableEq Q]
    (component : L → C) (quartet : L → Q)
    (hcard : Fintype.card C + Fintype.card Q ≤ Fintype.card L) :
    ∃ sign : L → ℤ,
      (∃ i, sign i = 1 ∨ sign i = -1) ∧
      (∀ i, sign i = 0 ∨ sign i = 1 ∨ sign i = -1) ∧
      (∀ c, (∑ i ∈ Finset.univ.filter (fun i => component i = c), sign i) = 0) ∧
      (∀ q, (∑ i ∈ Finset.univ.filter (fun i => quartet i = q), sign i) = 0) := by
  rcases incidence_parallel_or_cycle component quartet hcard with ⟨i, j, hij, hc, hq⟩ | ⟨v, w, hw⟩
  · refine ⟨parallelCycleSign i j, ⟨i, Or.inl (parallelCycleSign_left i j hij)⟩, ?_,
      parallelCycleSign_balanced component i j hc, parallelCycleSign_balanced quartet i j hq⟩
    intro k
    by_cases hki : k = i
    · subst k; exact Or.inr (Or.inl (parallelCycleSign_left i j hij))
    by_cases hkj : k = j
    · subst k; exact Or.inr (Or.inr (parallelCycleSign_right i j hij))
    exact Or.inl (parallelCycleSign_other i j k hki hkj)
  · exact ⟨incidenceWalkSign component quartet w, incidenceCycleSign_nonzero component quartet w hw,
      incidenceWalkSign_values component quartet w hw.isTrail,
      incidenceWalkSign_component_balanced component quartet w,
      incidenceWalkSign_quartet_balanced component quartet w⟩

end Ostmann

end OAI

end

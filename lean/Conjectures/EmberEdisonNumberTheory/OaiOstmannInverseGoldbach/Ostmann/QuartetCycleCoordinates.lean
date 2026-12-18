import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CycleMellin
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.IncidenceCycleSigns
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetIndexCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetProductCoordinates

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/ProductMellinParseval.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

open scoped OAI.Ostmann.CharacterInstances

noncomputable def productCharacter {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    (ρ : I → MulChar (ZMod p) ℂ) (m : I → (ZMod p)ˣ) : ℂ := ∏ i, ρ i (m i)

theorem productCharacter_orthogonality {p : ℕ} [Fact p.Prime]
    {I : Type*} [Fintype I] [DecidableEq I]
    (ρ σ : I → MulChar (ZMod p) ℂ) :
    (∑ m : I → (ZMod p)ˣ, productCharacter ρ m * conj (productCharacter σ m)) =
      if ρ = σ then (Fintype.card (ZMod p)ˣ : ℂ) ^ Fintype.card I else 0 := by
  classical
  simp only [productCharacter, map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : I) (z : (ZMod p)ˣ) => ρ i z * conj (σ i z))]
  simp_rw [mellin_orthogonality]
  by_cases h : ρ = σ
  · subst σ
    simp
  · simp only [h, ite_false]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [hi, ite_false]

theorem product_mellin_synthesis_parseval {p : ℕ} [Fact p.Prime]
    {I : Type*} [Fintype I] [DecidableEq I]
    (c : (I → MulChar (ZMod p) ℂ) → ℂ) :
    ((Fintype.card (ZMod p)ˣ : ℝ) ^ Fintype.card I)⁻¹ *
      (∑ m : I → (ZMod p)ˣ,
        ‖∑ ρ : I → MulChar (ZMod p) ℂ, c ρ * productCharacter ρ m‖ ^ 2) =
      ∑ ρ : I → MulChar (ZMod p) ℂ, ‖c ρ‖ ^ 2 := by
  classical
  let F : (I → (ZMod p)ˣ) → ℂ := fun m => ∑ ρ, c ρ * productCharacter ρ m
  have hc : (Fintype.card (ZMod p)ˣ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs : (∑ m : I → (ZMod p)ˣ, F m * conj (F m)) =
      (Fintype.card (ZMod p)ˣ : ℂ) ^ Fintype.card I *
        ∑ ρ : I → MulChar (ZMod p) ℂ, c ρ * conj (c ρ) := by
    simp only [F, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.sum_comm]
    calc
      _ = ∑ ρ : I → MulChar (ZMod p) ℂ, c ρ * conj (c σ) *
          ∑ m : I → (ZMod p)ˣ, productCharacter ρ m * conj (productCharacter σ m) := by
        apply Finset.sum_congr rfl
        intro ρ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        ring
      _ = _ := by
        simp_rw [productCharacter_orthogonality]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
  have hsc : ((Fintype.card (ZMod p)ˣ : ℂ) ^ Fintype.card I)⁻¹ *
      (∑ m : I → (ZMod p)ˣ, F m * conj (F m)) =
        ∑ ρ : I → MulChar (ZMod p) ℂ, c ρ * conj (c ρ) := by
    rw [hs]
    field_simp
  simp_rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum] at hsc
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_sum, F] using hsc

theorem cycleAverage_product_energy {p : ℕ} [Fact p.Prime]
    {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → (ZMod p)ˣ → ℂ) (sign : I → ℤ) :
    ((Fintype.card (ZMod p)ˣ : ℝ) ^ Fintype.card I)⁻¹ *
      (∑ m : I → (ZMod p)ˣ, ‖cycleAverage sign (fun m => ∏ i : I, f i (m i)) m‖ ^ 2) =
      ∑ ρ : I → MulChar (ZMod p) ℂ,
        if (∏ i : I, (ρ i) ^ sign i) = 1 then
          ∏ i : I, ‖mellinCoefficient (f i) (ρ i)‖ ^ 2 else 0 := by
  classical
  let c : (I → MulChar (ZMod p) ℂ) → ℂ := fun ρ =>
    if (∏ i : I, (ρ i) ^ sign i) = 1 then ∏ i : I, mellinCoefficient (f i) (ρ i) else 0
  have hexp (m : I → (ZMod p)ˣ) :
      cycleAverage sign (fun m => ∏ i : I, f i (m i)) m =
        ∑ ρ : I → MulChar (ZMod p) ℂ, c ρ * productCharacter ρ m := by
    rw [cycleAverage_product_mellin]
    apply Finset.sum_congr rfl
    intro ρ _
    by_cases hr : (∏ i : I, (ρ i) ^ sign i) = 1
    · simp only [c, hr, ite_true, productCharacter, Finset.prod_mul_distrib]
    · simp only [c, hr, ite_false, zero_mul]
  simp_rw [hexp]
  rw [product_mellin_synthesis_parseval]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases hr : (∏ i : I, (ρ i) ^ sign i) = 1
  · simp only [c, hr, ite_true, norm_prod, Finset.prod_pow]
  · simp only [c, hr, ite_false, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CycleQuartets.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem incidenceDart_positive_target {L C Q : Type*}
    (component : L → C) (quartet : L → Q) (d : (incidenceGraph component quartet).Dart)
    (hd : incidenceDartSign d = 1) :
    d.snd = Sum.inr (quartet (incidenceDartLabel component quartet d)) := by
  rcases incidenceDartLabel_spec component quartet d with ⟨_, hsnd⟩ | ⟨hfst, _⟩
  · exact hsnd
  · simp [incidenceDartSign, hfst] at hd

theorem incidenceDart_negative_source {L C Q : Type*}
    (component : L → C) (quartet : L → Q) (d : (incidenceGraph component quartet).Dart)
    (hd : incidenceDartSign d = -1) :
    d.fst = Sum.inr (quartet (incidenceDartLabel component quartet d)) := by
  rcases incidenceDartLabel_spec component quartet d with ⟨hfst, _⟩ | ⟨hfst, _⟩
  · simp [incidenceDartSign, hfst] at hd
  · exact hfst

theorem exists_dart_of_incidenceWalkSign_ne_zero {L C Q : Type*} [DecidableEq L]
    (component : L → C) (quartet : L → Q) {u v : C ⊕ Q}
    (w : (incidenceGraph component quartet).Walk u v) (i : L)
    (hi : incidenceWalkSign component quartet w i ≠ 0) :
    ∃ d ∈ w.darts, incidenceDartLabel component quartet d = i := by
  by_contra h
  apply hi
  apply list_label_sum_eq_zero
  simpa only [List.mem_map, not_exists, not_and] using h

theorem incidenceCycle_positive_unique {L C Q : Type*} [DecidableEq L]
    (component : L → C) (quartet : L → Q) {v : C ⊕ Q}
    (w : (incidenceGraph component quartet).Walk v v) (hw : w.IsCycle)
    (i j : L) (hi : incidenceWalkSign component quartet w i = 1)
    (hj : incidenceWalkSign component quartet w j = 1) (hq : quartet i = quartet j) : i = j := by
  obtain ⟨d, hd, hdi⟩ := exists_dart_of_incidenceWalkSign_ne_zero component quartet w i
    (by rw [hi]; norm_num)
  obtain ⟨e, he, hej⟩ := exists_dart_of_incidenceWalkSign_ne_zero component quartet w j
    (by rw [hj]; norm_num)
  have hds : incidenceDartSign d = 1 := by
    have h := list_label_sum_of_mem w.darts (incidenceDartLabel component quartet) incidenceDartSign
      (incidenceWalk_labels_nodup component quartet w hw.isTrail) d hd
    change incidenceWalkSign component quartet w (incidenceDartLabel component quartet d) = _ at h
    rw [hdi, hi] at h
    exact h.symm
  have hes : incidenceDartSign e = 1 := by
    have h := list_label_sum_of_mem w.darts (incidenceDartLabel component quartet) incidenceDartSign
      (incidenceWalk_labels_nodup component quartet w hw.isTrail) e he
    change incidenceWalkSign component quartet w (incidenceDartLabel component quartet e) = _ at h
    rw [hej, hj] at h
    exact h.symm
  have hnd : (w.darts.map (fun d => d.snd)).Nodup := by
    rw [SimpleGraph.Walk.map_snd_darts]
    exact hw.support_nodup
  have hde : d = e := List.inj_on_of_nodup_map hnd hd he (by
    rw [incidenceDart_positive_target component quartet d hds,
      incidenceDart_positive_target component quartet e hes, hdi, hej, hq])
  exact hdi.symm.trans ((congrArg (incidenceDartLabel component quartet) hde).trans hej)

theorem incidenceCycle_negative_unique {L C Q : Type*} [DecidableEq L]
    (component : L → C) (quartet : L → Q) {v : C ⊕ Q}
    (w : (incidenceGraph component quartet).Walk v v) (hw : w.IsCycle)
    (i j : L) (hi : incidenceWalkSign component quartet w i = -1)
    (hj : incidenceWalkSign component quartet w j = -1) (hq : quartet i = quartet j) : i = j := by
  obtain ⟨d, hd, hdi⟩ := exists_dart_of_incidenceWalkSign_ne_zero component quartet w i
    (by rw [hi]; norm_num)
  obtain ⟨e, he, hej⟩ := exists_dart_of_incidenceWalkSign_ne_zero component quartet w j
    (by rw [hj]; norm_num)
  have hds : incidenceDartSign d = -1 := by
    have h := list_label_sum_of_mem w.darts (incidenceDartLabel component quartet) incidenceDartSign
      (incidenceWalk_labels_nodup component quartet w hw.isTrail) d hd
    change incidenceWalkSign component quartet w (incidenceDartLabel component quartet d) = _ at h
    rw [hdi, hi] at h
    exact h.symm
  have hes : incidenceDartSign e = -1 := by
    have h := list_label_sum_of_mem w.darts (incidenceDartLabel component quartet) incidenceDartSign
      (incidenceWalk_labels_nodup component quartet w hw.isTrail) e he
    change incidenceWalkSign component quartet w (incidenceDartLabel component quartet e) = _ at h
    rw [hej, hj] at h
    exact h.symm
  have hnd : (w.darts.map (fun d => d.fst)).Nodup := by
    rw [SimpleGraph.Walk.map_fst_darts]
    exact hw.nodup_dropLast_support
  have hde : d = e := List.inj_on_of_nodup_map hnd hd he (by
    rw [incidenceDart_negative_source component quartet d hds,
      incidenceDart_negative_source component quartet e hes, hdi, hej, hq])
  exact hdi.symm.trans ((congrArg (incidenceDartLabel component quartet) hde).trans hej)

theorem incidenceCycle_quartet_support_card_le_two {L C Q : Type*}
    [Fintype L] [DecidableEq L] [DecidableEq Q]
    (component : L → C) (quartet : L → Q) {v : C ⊕ Q}
    (w : (incidenceGraph component quartet).Walk v v) (hw : w.IsCycle) (q : Q) :
    (Finset.univ.filter (fun i => quartet i = q ∧ incidenceWalkSign component quartet w i ≠ 0)).card ≤ 2 := by
  let s := Finset.univ.filter (fun i => quartet i = q ∧ incidenceWalkSign component quartet w i = 1)
  let t := Finset.univ.filter (fun i => quartet i = q ∧ incidenceWalkSign component quartet w i = -1)
  have hs : s.card ≤ 1 := Finset.card_le_one.mpr (by
    intro i hi j hj
    obtain ⟨hiQ, hiS⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨hjQ, hjS⟩ := (Finset.mem_filter.mp hj).2
    exact incidenceCycle_positive_unique component quartet w hw i j hiS hjS (hiQ.trans hjQ.symm))
  have ht : t.card ≤ 1 := Finset.card_le_one.mpr (by
    intro i hi j hj
    obtain ⟨hiQ, hiS⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨hjQ, hjS⟩ := (Finset.mem_filter.mp hj).2
    exact incidenceCycle_negative_unique component quartet w hw i j hiS hjS (hiQ.trans hjQ.symm))
  have hsub : Finset.univ.filter (fun i => quartet i = q ∧ incidenceWalkSign component quartet w i ≠ 0) ⊆ s ∪ t := by
    intro i hi
    obtain ⟨hiq, hin⟩ := (Finset.mem_filter.mp hi).2
    rcases incidenceWalkSign_values component quartet w hw.isTrail i with h0 | h1 | hm
    · exact (hin h0).elim
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiq, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiq, hm⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

structure BalancedIncidenceCycle {L C Q : Type*} [Fintype L]
    [DecidableEq L] [DecidableEq C] [DecidableEq Q]
    (component : L → C) (quartet : L → Q) where
  sign : L → ℤ
  nonzero : ∃ i, sign i = 1 ∨ sign i = -1
  values : ∀ i, sign i = 0 ∨ sign i = 1 ∨ sign i = -1
  component_balanced : ∀ c, (∑ i ∈ Finset.univ.filter (fun i => component i = c), sign i) = 0
  quartet_balanced : ∀ q, (∑ i ∈ Finset.univ.filter (fun i => quartet i = q), sign i) = 0
  quartet_support : ∀ q,
    (Finset.univ.filter (fun i => quartet i = q ∧ sign i ≠ 0)).card ≤ 2

theorem exists_balancedIncidenceCycle {L C Q : Type*}
    [Fintype L] [Fintype C] [Fintype Q] [Nonempty L]
    [DecidableEq L] [DecidableEq C] [DecidableEq Q]
    (component : L → C) (quartet : L → Q)
    (hcard : Fintype.card C + Fintype.card Q ≤ Fintype.card L) :
    Nonempty (BalancedIncidenceCycle component quartet) := by
  rcases incidence_parallel_or_cycle component quartet hcard with ⟨i, j, hij, hc, hq⟩ | ⟨v, w, hw⟩
  · refine ⟨{
      sign := parallelCycleSign i j
      nonzero := ⟨i, Or.inl (parallelCycleSign_left i j hij)⟩
      values := ?_
      component_balanced := parallelCycleSign_balanced component i j hc
      quartet_balanced := parallelCycleSign_balanced quartet i j hq
      quartet_support := ?_
    }⟩
    · intro k
      by_cases hki : k = i
      · subst k; exact Or.inr (Or.inl (parallelCycleSign_left i j hij))
      by_cases hkj : k = j
      · subst k; exact Or.inr (Or.inr (parallelCycleSign_right i j hij))
      exact Or.inl (parallelCycleSign_other i j k hki hkj)
    · intro q
      have hsub : Finset.univ.filter (fun k => quartet k = q ∧ parallelCycleSign i j k ≠ 0) ⊆ {i, j} := by
        intro k hk
        have hn := (Finset.mem_filter.mp hk).2.2
        by_cases hki : k = i
        · simp [hki]
        by_cases hkj : k = j
        · simp [hkj]
        exact (hn (parallelCycleSign_other i j k hki hkj)).elim
      exact (Finset.card_le_card hsub).trans (by simp [hij])
  · exact ⟨{
      sign := incidenceWalkSign component quartet w
      nonzero := incidenceCycleSign_nonzero component quartet w hw
      values := incidenceWalkSign_values component quartet w hw.isTrail
      component_balanced := incidenceWalkSign_component_balanced component quartet w
      quartet_balanced := incidenceWalkSign_quartet_balanced component quartet w
      quartet_support := incidenceCycle_quartet_support_card_le_two component quartet w hw
    }⟩

theorem BalancedIncidenceCycle.preserves_component_products {L C Q G : Type*}
    [Fintype L] [DecidableEq L] [DecidableEq C] [DecidableEq Q] [CommGroup G]
    {component : L → C} {quartet : L → Q}
    (cycle : BalancedIncidenceCycle component quartet) (z : G) (m : L → G) (c : C) :
    (∏ i ∈ Finset.univ.filter (fun i => component i = c), cycleMultiply cycle.sign z m i) =
      ∏ i ∈ Finset.univ.filter (fun i => component i = c), m i :=
  cycleMultiply_preserves_product _ _ (cycle.component_balanced c) z m

theorem BalancedIncidenceCycle.preserves_quartet_products {L C Q G : Type*}
    [Fintype L] [DecidableEq L] [DecidableEq C] [DecidableEq Q] [CommGroup G]
    {component : L → C} {quartet : L → Q}
    (cycle : BalancedIncidenceCycle component quartet) (z : G) (m : L → G) (q : Q) :
    (∏ i ∈ Finset.univ.filter (fun i => quartet i = q), cycleMultiply cycle.sign z m i) =
      ∏ i ∈ Finset.univ.filter (fun i => quartet i = q), m i :=
  cycleMultiply_preserves_product _ _ (cycle.quartet_balanced q) z m

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CycleMovingPair.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem balanced_two_support_pair {I : Type*} [DecidableEq I]
    (s : Finset I) (sign : I → ℤ) (hsum : ∑ i ∈ s, sign i = 0)
    (hcard : (s.filter fun i => sign i ≠ 0).card ≤ 2)
    (i : I) (hi : i ∈ s) (hin : sign i ≠ 0) :
    ∃ j ∈ s, j ≠ i ∧ sign j = -sign i ∧
      ∀ k ∈ s, k ≠ i → k ≠ j → sign k = 0 := by
  classical
  have hj : ∃ j ∈ s, j ≠ i ∧ sign j ≠ 0 := by
    by_contra h
    push Not at h
    have hsingle : (∑ k ∈ s, sign k) = sign i := by
      apply Finset.sum_eq_single i
      · intro k hk hki
        exact h k hk hki
      · intro hn
        exact (hn hi).elim
    exact hin (hsingle.symm.trans hsum)
  obtain ⟨j, hj, hji, hjn⟩ := hj
  let S := s.filter fun k => sign k ≠ 0
  have hsub : {i, j} ⊆ S := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hi, hin⟩
    · exact Finset.mem_filter.mpr ⟨hj, hjn⟩
  have heq : S = {i, j} := by
    symm
    apply Finset.eq_of_subset_of_card_le hsub
    simpa only [Finset.card_pair (Ne.symm hji)] using hcard
  have hrestrict : (∑ k ∈ S, sign k) = ∑ k ∈ s, sign k := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k hk hkn
    by_contra hn
    exact hkn (Finset.mem_filter.mpr ⟨hk, hn⟩)
  have hpair : sign i + sign j = 0 := by
    rw [heq, Finset.sum_pair (Ne.symm hji)] at hrestrict
    exact hrestrict.trans hsum
  refine ⟨j, hj, hji, by omega, ?_⟩
  intro k hk hki hkj
  by_contra hn
  have hks : k ∈ S := Finset.mem_filter.mpr ⟨hk, hn⟩
  rw [heq] at hks
  simp only [Finset.mem_insert, Finset.mem_singleton, hki, hkj, or_self] at hks

theorem BalancedIncidenceCycle.moving_pair {L C Q : Type*}
    [Fintype L] [DecidableEq L] [DecidableEq C] [DecidableEq Q]
    {component : L → C} {quartet : L → Q}
    (cycle : BalancedIncidenceCycle component quartet) (i : L) (hi : cycle.sign i ≠ 0) :
    ∃ j : L, quartet j = quartet i ∧ j ≠ i ∧ cycle.sign j = -cycle.sign i ∧
      ∀ k : L, quartet k = quartet i → k ≠ i → k ≠ j → cycle.sign k = 0 := by
  let s := Finset.univ.filter fun k => quartet k = quartet i
  have hc : (s.filter fun k => cycle.sign k ≠ 0).card ≤ 2 := by
    simpa only [s, Finset.filter_filter] using cycle.quartet_support (quartet i)
  obtain ⟨j, hj, hji, hs, hrest⟩ := balanced_two_support_pair s cycle.sign
    (cycle.quartet_balanced (quartet i)) hc i (by simp [s]) hi
  refine ⟨j, (Finset.mem_filter.mp hj).2, hji, hs, ?_⟩
  intro k hk hki hkj
  exact hrest k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩) hki hkj

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetCycleCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem sum_zero_indicator_eq_card {I : Type*} [DecidableEq I]
    (s : Finset I) (f : I → ℤ) :
    (∑ i ∈ s, if f i = 0 then (0 : ℕ) else 1) = (s.filter fun i => f i ≠ 0).card := by
  classical
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f i = 0 <;> simp [h]

theorem balanced_quartet_coordinates (n : ℕ) (sign : TreeLeafIndex (n + 2) → ℤ)
    (hvalues : ∀ j, sign j = 0 ∨ sign j = 1 ∨ sign j = -1)
    (hbalance : ∀ q, (∑ j ∈ Finset.univ.filter (fun j => bottomQuartet n j = q), sign j) = 0)
    (hsupport : ∀ q,
      (Finset.univ.filter (fun j => bottomQuartet n j = q ∧ sign j ≠ 0)).card ≤ 2) :
    ∃ choice : TreeLeafIndex n → QuartetMovingCase, ∃ δ : TreeLeafIndex n → ℤ,
      (∀ q, δ q = 0 ∨ δ q = 1 ∨ δ q = -1) ∧
      ∀ q j, sign (quartetLeafIndex n q j) =
        treeLeafTupleEquiv ℤ 2 (treeLeafMap (fun s : ℤ => δ q * s) 2 (quartetMovingSign (choice q))) j := by
  classical
  have hlocal (q : TreeLeafIndex n) :
      ∃ choice : QuartetMovingCase, ∃ δ : ℤ, (δ = 0 ∨ δ = 1 ∨ δ = -1) ∧
        ∀ j, sign (quartetLeafIndex n q j) =
          treeLeafTupleEquiv ℤ 2 (treeLeafMap (fun s : ℤ => δ * s) 2 (quartetMovingSign choice)) j := by
    let f : TreeLeafIndex 2 → ℤ := fun j => sign (quartetLeafIndex n q j)
    have hsum : (∑ j : TreeLeafIndex 2, f j) = 0 := by
      rw [← sum_bottomQuartet_fiber]
      exact hbalance q
    have hcard : (∑ j : TreeLeafIndex 2, if f j = 0 then (0 : ℕ) else 1) ≤ 2 := by
      rw [← sum_bottomQuartet_fiber n q (fun j => if sign j = 0 then (0 : ℕ) else 1),
        sum_zero_indicator_eq_card, Finset.filter_filter]
      exact hsupport q
    rw [sum_four_treeLeaves] at hsum hcard
    obtain ⟨moving, δ, hδ, heq⟩ := quartetSign_classification
      (f (.inl (.inl ()))) (f (.inl (.inr ())))
      (f (.inr (.inl ()))) (f (.inr (.inr ())))
      (hvalues _) (hvalues _) (hvalues _) (hvalues _) (by omega) (by simpa only [Nat.add_assoc] using hcard)
    refine ⟨moving, δ, hδ, ?_⟩
    intro j
    have h := congrArg (fun m : TreeLeafTuple ℤ 2 => treeLeafTupleEquiv ℤ 2 m j) heq
    rcases j with (⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩) <;> exact h
  choose choice δ hδ hcoord using hlocal
  exact ⟨choice, δ, hδ, hcoord⟩

theorem BalancedIncidenceCycle.quartet_coordinates {C : Type*} [DecidableEq C]
    (n : ℕ) {component : TreeLeafIndex (n + 2) → C}
    (cycle : BalancedIncidenceCycle component (bottomQuartet n)) :
    ∃ choice : TreeLeafIndex n → QuartetMovingCase, ∃ δ : TreeLeafIndex n → ℤ,
      (∀ q, δ q = 0 ∨ δ q = 1 ∨ δ q = -1) ∧
      (∀ q j, cycle.sign (quartetLeafIndex n q j) =
        treeLeafTupleEquiv ℤ 2 (treeLeafMap (fun s : ℤ => δ q * s) 2 (quartetMovingSign (choice q))) j) ∧
      ∃ q, δ q = 1 ∨ δ q = -1 := by
  obtain ⟨choice, δ, hδ, hcoord⟩ := balanced_quartet_coordinates n cycle.sign
    cycle.values cycle.quartet_balanced cycle.quartet_support
  refine ⟨choice, δ, hδ, hcoord, ?_⟩
  obtain ⟨j, hj⟩ := cycle.nonzero
  let q := (quartetLeafCoordinates n j).1
  have hn : δ q ≠ 0 := by
    intro hz
    have h := hcoord q (quartetLeafCoordinates n j).2
    rw [treeLeafTupleEquiv_map, hz, zero_mul] at h
    have hi := quartetLeafIndex_coordinates n j
    change quartetLeafIndex n q (quartetLeafCoordinates n j).2 = j at hi
    rw [hi] at h
    rcases hj with hj | hj <;> omega
  exact ⟨q, (hδ q).resolve_left hn⟩

end Ostmann

end OAI

end

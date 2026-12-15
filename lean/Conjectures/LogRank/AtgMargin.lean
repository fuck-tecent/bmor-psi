import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

theorem Conjectures.LogRank.AtgMargin : (by
  classical
  exact
    ∀ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)) (B : Finset (Fin n)),
    let h := fun (q : Fin n → ℝ) (v : V) => ∑ j ∈ B.filter (fun j => v.val j ≠ 0), q j
    let R := fun (q : Fin n → ℝ) (t : ℝ) => Module.finrank ℝ (Submodule.span ℝ {v : V | h q v ≤ t})
    let μ := fun (q : Fin n → ℝ) (i : ℕ) => sInf {t : ℝ | i < R q t}
    let D := Module.finrank ℝ V
    ∀ p q : Fin n → ℝ, (∀ j, 0 ≤ p j) → (∀ j, 0 ≤ q j) →
    2*(∑ i ∈ Finset.range D, μ p i) + (2*(D : ℝ)+1)*(∑ j ∈ B, |p j - q j|) ≤ (∑ j ∈ B, p j) →
    2*(∑ i ∈ Finset.range D, μ q i) ≤ ∑ j ∈ B, q j) := by
  classical
  intro n V B h R μ D p q hp hq budget
  let E := ∑ j ∈ B, |p j - q j|
  have changeCost (S : Finset (Fin n)) (hs : S ⊆ B) :
      (∑ j ∈ S, q j) ≤ (∑ j ∈ S, p j) + E := by
    have he : (∑ j ∈ S, |p j - q j|) ≤ E :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
    apply le_trans _ (add_le_add le_rfl he)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by linarith [neg_le_abs (p j - q j)]
  have total : (∑ j ∈ B, p j) ≤ (∑ j ∈ B, q j) + E := by
    unfold E
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by linarith [le_abs_self (p j - q j)]
  have each (i : ℕ) (hi : i < D) : μ q i ≤ μ p i + E := by
    have nonempty : {t : ℝ | i < R p t}.Nonempty := by
      refine ⟨∑ j ∈ B, p j, ?_⟩
      have ha : {v : V | h p v ≤ ∑ j ∈ B, p j} = Set.univ := by
        apply Set.eq_univ_of_forall
        intro v
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => hp j)
      change i < R p _
      unfold R
      rw [ha,Submodule.span_univ,finrank_top]
      exact hi
    have low : BddBelow {t : ℝ | i < R q t} := by
      refine ⟨0, ?_⟩
      intro t ht
      change i < R q t at ht
      by_contra! hn
      have hx : {v : V | h q v ≤ t} = ∅ := by
        ext v
        have hv : 0 ≤ h q v := Finset.sum_nonneg (fun j _ => hq j)
        exact iff_of_false (fun hv' => hn.not_ge (hv.trans hv')) (by simp)
      unfold R at ht
      rw [hx,Submodule.span_empty,finrank_bot] at ht
      exact Nat.not_lt_zero _ ht
    apply sub_le_iff_le_add.mp
    apply le_csInf nonempty
    intro t ht
    apply sub_le_iff_le_add.mpr
    apply csInf_le low
    change i < R q (t + E)
    apply lt_of_lt_of_le (show i < R p t from ht)
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    intro v hv
    exact (changeCost _ (Finset.filter_subset _ _)).trans (add_le_add (show h p v ≤ t from hv) le_rfl)
  have sm := Finset.sum_le_sum (s := Finset.range D) (fun i hi => each i (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sm
  change 2 * (∑ i ∈ Finset.range D, μ p i) + (2 * (D:ℝ) + 1) * E ≤ _ at budget
  linarith

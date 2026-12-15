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

theorem Conjectures.LogRank.AtgOverlap : (by
  classical
  exact
    ∀ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)) (B : Finset (Fin n)),
    let h := fun (q : Fin n → ℝ) (v : V) => ∑ j ∈ B.filter (fun j => v.val j ≠ 0), q j
    let R := fun (q : Fin n → ℝ) (t : ℝ) => Module.finrank ℝ (Submodule.span ℝ {v : V | h q v ≤ t})
    let μ := fun (q : Fin n → ℝ) (i : ℕ) => sInf {t : ℝ | i < R q t}
    let D := Module.finrank ℝ V
    ∀ (q : Fin n → ℝ) (L : ℕ) (e : Module.Basis (Fin D) ℝ V), (∀ j, 0 ≤ q j) →
    (∀ j ∈ B, (Finset.univ.filter (fun i => (e i).val j ≠ 0)).card ≤ L) →
    (∑ i ∈ Finset.range D, μ q i) ≤ (L : ℝ) * ∑ j ∈ B.filter (fun j => ∃ v : V, v.val j ≠ 0), q j) := by
  classical
  intro n V B h R μ D q L e hq hL
  let c := fun i : Fin D => h q (e i)
  let σ := Tuple.sort c
  have hμ (i : Fin D) : μ q i.val ≤ c (σ i) := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      intro t ht
      change i.val < R q t at ht
      by_contra! hn
      have hx : {v : V | h q v ≤ t} = ∅ := by
        ext v
        have hv : 0 ≤ h q v := Finset.sum_nonneg (fun j _ => hq j)
        exact iff_of_false (fun hv' => hn.not_ge (hv.trans hv')) (by simp)
      unfold R at ht
      rw [hx] at ht
      rw [Submodule.span_empty, finrank_bot] at ht
      exact (Nat.not_lt_zero _ ht)
    · change i.val < R q (c (σ i))
      let f : Fin (i.val+1) → Fin D := fun j => ⟨j.val,lt_of_lt_of_le j.isLt i.isLt⟩
      have hf : Function.Injective f := fun j k he => Fin.ext (congrArg (@Fin.val D) he)
      have hi := e.linearIndependent.comp (σ ∘ f) (σ.injective.comp hf)
      have hsub : Set.range (e ∘ (σ ∘ f)) ⊆ {v : V | h q v ≤ c (σ i)} := by
        rintro _ ⟨j,rfl⟩
        exact Tuple.monotone_sort c (show f j ≤ i from Nat.le_of_lt_succ j.isLt)
      have hs := Submodule.finrank_mono (Submodule.span_mono (R := ℝ) hsub)
      rw [finrank_span_eq_card hi, Fintype.card_fin] at hs
      exact hs
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ∑ i, c (σ i) := Finset.sum_le_sum (fun i _ => hμ i)
    _ = ∑ i, c i := Equiv.sum_comp σ c
    _ = ∑ j ∈ B, ∑ i : Fin D, if (e i).val j ≠ 0 then q j else 0 := by
      simp only [c,h,Finset.sum_filter]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      by_cases he : ∃ v : V, v.val j ≠ 0
      · rw [ite_eq_left he, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hL j hj)) (hq j)
      · rw [ite_eq_right he, mul_zero]
        have hz : ∀ i, (e i).val j = 0 := fun i => Classical.byContradiction fun hne => he ⟨e i,hne⟩
        simp [hz]

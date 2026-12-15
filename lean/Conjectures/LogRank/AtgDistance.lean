import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

theorem Conjectures.LogRank.AtgDistance : (by
  classical
  exact
    ∀ (m n : ℕ) (U : Submodule ℝ (Fin m → ℝ)) (V : Submodule ℝ (Fin n → ℝ)),
    let W := Submodule.span ℝ {w : Fin m × Fin n → ℝ | ∃ u ∈ U, ∃ v ∈ V, w = fun p => u p.1 * v p.2}
    ∀ a b : ℕ, (∀ u ∈ U, u ≠ 0 → a ≤ (Finset.univ.filter (fun i => u i ≠ 0)).card) → (∀ u ∈ V, u ≠ 0 → b ≤ (Finset.univ.filter (fun i => u i ≠ 0)).card) →
    (∀ u ∈ W, u ≠ 0 → a*b ≤ (Finset.univ.filter (fun i => u i ≠ 0)).card)) := by
  classical
  intro m n U V W a b ha hb w hw hne
  have slices : (∀ j, (fun i => w (i,j)) ∈ U) ∧ (∀ i, (fun j => w (i,j)) ∈ V) := by
    clear hne
    induction hw using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨u,hu,v,hv,rfl⟩ := hf
      constructor
      · intro j
        rw [show (fun i => u i * v j) = v j • u from funext fun i => mul_comm _ _]
        exact U.smul_mem _ hu
      · intro i
        exact V.smul_mem (u i) hv
    | zero => exact ⟨fun _ => U.zero_mem, fun _ => V.zero_mem⟩
    | add x y _ _ hx hy =>
      exact ⟨fun j => U.add_mem (hx.1 j) (hy.1 j), fun i => V.add_mem (hx.2 i) (hy.2 i)⟩
    | smul r x _ hx =>
      exact ⟨fun j => U.smul_mem r (hx.1 j), fun i => V.smul_mem r (hx.2 i)⟩
  obtain ⟨⟨i,j⟩,hij⟩ := Function.ne_iff.mp hne
  have hj : (fun s => w (s,j)) ≠ 0 := fun h => hij (congrFun h i)
  let S := Finset.univ.filter (fun s => w (s,j) ≠ 0)
  let R := fun s => (Finset.univ.filter (fun t => w (s,t) ≠ 0)).card
  calc
    a*b ≤ S.card*b := Nat.mul_le_mul_right _ (ha _ (slices.1 j) hj)
    _ = ∑ _s ∈ S, b := by simp
    _ ≤ ∑ s ∈ S, R s := by
      apply Finset.sum_le_sum
      intro s hs
      exact hb _ (slices.2 s) (fun he => (Finset.mem_filter.mp hs).2 (congrFun he j))
    _ ≤ ∑ s, R s := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    _ = _ := by
      simp only [R, Finset.card_filter, Fintype.sum_prod_type]

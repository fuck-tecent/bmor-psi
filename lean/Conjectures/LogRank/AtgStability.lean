import Mathlib
open Finset

theorem Conjectures.LogRank.AtgStability : (by
  classical
  exact
    ∀ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)) (B : Finset (Fin n)),
    let h := fun (q : Fin n → ℝ) (v : V) => ∑ j ∈ B.filter (fun j => v.val j ≠ 0), q j
    let R := fun (q : Fin n → ℝ) (t : ℝ) => Module.finrank ℝ (Submodule.span ℝ {v : V | h q v ≤ t})
    let μ := fun (q : Fin n → ℝ) (i : ℕ) => sInf {t : ℝ | i < R q t}
    let D := Module.finrank ℝ V
    ∀ p q : Fin n → ℝ, (∀ j, 0 ≤ p j) → (∀ j, 0 ≤ q j) →
    ∀ i : ℕ, i < D → |μ p i - μ q i| ≤ (∑ j ∈ B, |p j - q j|)) := by
  classical
  intro n V B h R μ D p q hp hq i hi
  have step (p q : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) :
      μ q i - (∑ j ∈ B, |p j - q j|) ≤ μ p i := by
    have low : BddBelow {t : ℝ | i < R q t} := by
      refine ⟨0,fun t ht => ?_⟩
      change i < R q t at ht
      by_contra! e
      have z : {v : V | h q v ≤ t} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro v g
        exact e.not_ge ((show 0 ≤ h q v from sum_nonneg fun j _ => hq j).trans g)
      unfold R at ht;rw [z,Submodule.span_empty] at ht;simp at ht
    have high : Set.Nonempty {t : ℝ | i < R p t} := by
      refine ⟨∑ j ∈ B, p j,?_⟩
      have z : {v : V | h p v ≤ ∑ j ∈ B, p j} = Set.univ := by
        exact Set.eq_univ_of_forall fun v => sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hp j)
      change i < R p _
      unfold R;rw [z,Submodule.span_univ];simpa [D] using hi
    apply le_csInf high
    intro t ht
    rw [sub_le_iff_le_add]
    apply csInf_le low
    apply lt_of_lt_of_le (show i < R p t from ht)
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    intro v hv
    change h q v ≤ _
    apply le_trans _ (add_le_add (show h p v ≤ t from hv)
      (sum_le_sum_of_subset_of_nonneg (filter_subset (fun j => v.val j ≠ 0) B)
        (fun j _ _ => abs_nonneg (p j - q j))))
    unfold h
    rw [← sum_add_distrib]
    exact sum_le_sum fun j _ => by linarith [neg_le_abs (p j-q j)]
  have z := step q p hq hp
  simp only [abs_sub_comm (q _) (p _)] at z
  exact abs_le.mpr ⟨by linarith [step p q hp hq],by linarith⟩

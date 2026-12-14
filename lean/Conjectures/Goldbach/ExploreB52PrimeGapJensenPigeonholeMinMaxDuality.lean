import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card

theorem Conjectures.Goldbach.ExploreB52PrimeGapJensenPigeonholeMinMaxDuality : (letI := Classical.propDecidable;
∀ (N : ℕ), 0 < N → ∀ (g : Fin N → ℝ) (A : Finset (Fin N)) (c : ℝ),
  (∀ i : Fin N, 0 < g i) → 0 ≤ c →
  let L : ℝ := Finset.univ.sum g
  let gbar : ℝ := L / (N : ℝ)
  ((N : ℝ) ^ (2 : ℕ) ≤ L * Finset.univ.sum (fun i : Fin N => 1 / g i)) ∧
  (∃ i : Fin N, g i ≤ gbar) ∧
  (∃ j : Fin N, gbar ≤ g j) ∧
  ((∀ i ∈ A, g i ≤ c * gbar) →
    ((N : ℝ) - c * (A.card : ℝ)) * gbar ≤ (Finset.univ \ A).sum g)) := by
  intro N hN g A c hg _ L gbar
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hmass : (N : ℝ) * gbar = L := by
    rw [mul_comm, div_mul_cancel₀]
    exact Nat.cast_ne_zero.mpr hN.ne'
  have havg : Finset.univ.sum (fun _ : Fin N => gbar) = Finset.univ.sum g := by
    simpa [nsmul_eq_mul] using hmass
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [L] using Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (r := fun _ : Fin N => (1 : ℝ)) (f := g) (g := fun i => 1 / g i) Finset.univ
      (fun i _ => (hg i).le) (fun i _ => one_div_nonneg.mpr (hg i).le)
      (fun i _ => by simp [(hg i).ne'])
  · obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le hne havg.ge
    exact ⟨i, hi⟩
  · obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le hne havg.le
    exact ⟨j, hj⟩
  · intro hA
    let : DecidableEq (Fin N) := fun a b => Classical.propDecidable (a = b)
    have hbound : A.sum g ≤ (A.card : ℝ) * (c * gbar) := by
      simpa [nsmul_eq_mul] using Finset.sum_le_sum hA
    rw [sub_mul, hmass, mul_assoc, mul_left_comm c, sub_le_iff_le_add]
    exact (Finset.sum_sdiff (f := g) (Finset.subset_univ A)).ge.trans
      (add_le_add_right hbound _)

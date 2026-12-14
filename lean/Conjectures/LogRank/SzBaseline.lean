import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
import Mathlib.Tactic.Positivity

private theorem baseline_zero_weights {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ)
    (A : Finset (Fin m)) (B : Finset (Fin n)) (a : ℝ) (x : Fin m)
    (hx : x ∈ A) (hM : ∀ i ∈ A, ∀ j ∈ B, M i j = a) :
    let V := Submodule.span ℝ ((fun i : Fin m => fun j : Fin n => M i j - M x j) '' (A : Set (Fin m)))
    let h := fun v : V => ∑ j ∈ B.filter (fun j => v.val j ≠ 0), q j
    let R := fun t : ℝ => Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ t})
    let μ := fun i : ℕ => sInf {t : ℝ | i < R t}
    let D := Module.finrank ℝ V
    ∑ i ∈ Finset.range D, μ i = 0 := by
  classical
  dsimp only
  let V := Submodule.span ℝ ((fun i : Fin m => fun j : Fin n => M i j - M x j) '' (A : Set (Fin m)))
  let h := fun v : V => ∑ j ∈ B.filter (fun j => v.val j ≠ 0), q j
  let R := fun t : ℝ => Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ t})
  let μ := fun i : ℕ => sInf {t : ℝ | i < R t}
  change ∑ i ∈ Finset.range (Module.finrank ℝ V), μ i = 0
  have hz (v : V) {j : Fin n} (hj : j ∈ B) : v.val j = 0 := by
    refine Submodule.span_induction (p := fun w _ => w j = 0) ?_ ?_ ?_ ?_ v.property
    · rintro _ ⟨i, hi, rfl⟩
      exact sub_eq_zero.mpr ((hM i hi j hj).trans (hM x hx j hj).symm)
    · rfl
    · intro u w _ _ hu hw
      change u j + w j = 0
      simp [hu, hw]
    · intro c u _ hu
      change c * u j = 0
      simp [hu]
  have hh (v : V) : h v = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact False.elim ((Finset.mem_filter.mp hj).2 (hz v (Finset.mem_filter.mp hj).1))
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have he : {t : ℝ | i < R t} = Set.Ici 0 := by
    ext t
    change i < R t ↔ 0 ≤ t
    by_cases ht : 0 ≤ t
    · have hs : {v : V | h v ≤ t} = Set.univ := by
        ext v
        simp [hh v, ht]
      unfold R
      rw [hs, Submodule.span_univ, finrank_top]
      exact iff_of_true hi' ht
    · have hs : {v : V | h v ≤ t} = ∅ := by
        ext v
        simp [hh v, ht]
      unfold R
      rw [hs, Submodule.span_empty, finrank_bot]
      simp [ht]
  simp [μ, he, csInf_Ici]

theorem Conjectures.LogRank.SzBaseline :
  (by
  classical
  exact
    (∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    1 ≤ M.rank →
    ∀ (p : Fin m → ℝ) (q : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ q j) →
    (∑ i, p i) = 1 → (∑ j, q j) = 1 →
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)), Real.exp (-(C * Real.rpow (M.rank : ℝ) (1/3 : ℝ) * (Real.log (2*(M.rank : ℝ)))^7)) ≤ (∑ i ∈ A, p i) * (∑ j ∈ B, q j) ∧ ∃ a : ℝ, ∀ i ∈ A, ∀ j ∈ B, M i j = a)
    → (∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    1 ≤ M.rank →
    ∀ (p : Fin m → ℝ) (q : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ q j) →
    (∑ i, p i) = 1 → (∑ j, q j) = 1 →
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)), Real.exp (-(C * Real.rpow (M.rank : ℝ) (1/3 : ℝ) * (Real.log (2*(M.rank : ℝ)))^7)) ≤ (∑ i ∈ A, p i) * (∑ j ∈ B, q j) ∧ ∃ x ∈ A,
    let V := Submodule.span ℝ ((fun i : Fin m => fun j : Fin n => M i j - M x j) '' (A : Set (Fin m)))
    let h := fun v : V => ∑ j ∈ B.filter (fun j => v.val j ≠ 0), q j
    let R := fun t : ℝ => Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ t})
    let μ := fun i : ℕ => sInf {t : ℝ | i < R t}
    let D := Module.finrank ℝ V
    2*(∑ i ∈ Finset.range D, μ i) ≤ ∑ j ∈ B, q j)) := by
  classical
  intro hin
  obtain ⟨C, hC, h⟩ := hin
  refine ⟨C, hC, ?_⟩
  intro m n M hm hn hM hR p q hp hq hp' hq'
  obtain ⟨A, B, hAB, a, ha⟩ := h m n M hm hn hM hR p q hp hq hp' hq'
  have hA : A.Nonempty := by
    by_contra hh
    have he := Finset.not_nonempty_iff_eq_empty.mp hh
    rw [he, Finset.sum_empty, zero_mul] at hAB
    exact (not_le_of_gt (Real.exp_pos _)) hAB
  obtain ⟨x, hx⟩ := hA
  refine ⟨A, B, hAB, x, hx, ?_⟩
  dsimp only
  rw [baseline_zero_weights M p q A B a x hx ha, mul_zero]
  exact Finset.sum_nonneg (fun j _ => hq j)


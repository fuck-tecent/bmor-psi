import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.Prime
import Mathlib.Tactic.Ring

open QuadraticAlgebra

private theorem cornerBound (x : QuadraticAlgebra ℤ 1 1)
    (ht : 0 < 2 * x.re + x.im) (hn : 0 < x.norm) :
    2 ≤ 2 * x.re + x.im ∧
    (Prime x → 4 ≤ 2 * x.re + x.im) ∧
    (2 * x.re + x.im = 2 ∨ 2 * x.re + x.im = 4 → x.im = 0) := by
  have he : (2 * x.re + x.im)^2 = 4 * x.norm + 5 * x.im^2 := by
    rw [norm_def]
    ring
  have h1 : 1 ≤ x.norm := by omega
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    have e : 2 * x.re + x.im = 1 := by omega
    rw [e] at he
    nlinarith [sq_nonneg x.im]
  · intro hp
    have h2 : 2 ≤ x.norm := by
      by_contra! h
      have e : x.norm = 1 := by omega
      exact hp.not_isUnit (isUnit_iff_norm_isUnit.mpr (e.symm ▸ isUnit_one : IsUnit x.norm))
    by_contra! h
    have ht3 : 2 * x.re + x.im ≤ 3 := by omega
    have hs : (2 * x.re + x.im)^2 ≤ 9 := by nlinarith
    have hi : x.im = 0 := by
      by_contra hne
      have hh : 0 < x.im ^ 2 := sq_pos_of_ne_zero hne
      omega
    have e : 2 * x.re + x.im = 2 := by omega
    rw [e, hi] at he
    linarith
  · intro h
    have hs : (2 * x.re + x.im)^2 ≤ 16 := by rcases h with h|h <;> rw [h] <;> decide
    by_contra hne
    have hh : x.im ≤ -2 ∨ 2 ≤ x.im := by omega
    rcases hh with hh|hh <;> nlinarith

theorem Conjectures.Goldbach.AgfRomanoffGoldenModTwoTransitivityAndTwentyCorner : (by
  classical
  exact
    let u₀ : QuadraticAlgebra ℤ 1 1 := ⟨1, 1⟩
    let isTPPrime5 : QuadraticAlgebra ℤ 1 1 → Prop := fun p =>
      0 < 2 * p.re + p.im ∧ 0 < p.norm ∧ Prime p
    let isTPUnit5 : QuadraticAlgebra ℤ 1 1 → Prop := fun u =>
      0 < 2 * u.re + u.im ∧ 0 < u.norm ∧ IsUnit u
    (∀ z : QuadraticAlgebra ℤ 1 1,
      ∃ k : Fin 3, ¬ ((2 : QuadraticAlgebra ℤ 1 1) ∣ (z - u₀ ^ (k : ℕ)))) ∧
    ((⟨4, 2⟩ : QuadraticAlgebra ℤ 1 1).norm = 20 ∧
      ¬ ∃ p₁ p₂ u : QuadraticAlgebra ℤ 1 1,
        isTPPrime5 p₁ ∧ isTPPrime5 p₂ ∧ isTPUnit5 u ∧ p₁ + p₂ + u = ⟨4, 2⟩)) := by
  refine ⟨?_, by decide, ?_⟩
  · intro z
    by_contra! h
    obtain ⟨v, hv⟩ := h 0
    obtain ⟨w, hw⟩ := h 1
    have he := congrArg QuadraticAlgebra.im hv
    have hf := congrArg QuadraticAlgebra.im hw
    simp [im_one, im_ofNat, re_ofNat] at he hf
    omega
  · rintro ⟨p, q, u, ⟨pt, pn, pp⟩, ⟨qt, qn, qp⟩, ⟨ut, un, _⟩, eq⟩
    obtain ⟨_, hp, ep⟩ := cornerBound p pt pn
    obtain ⟨_, hq, eq'⟩ := cornerBound q qt qn
    obtain ⟨hu, _, eu⟩ := cornerBound u ut un
    have h1 := hp pp
    have h2 := hq qp
    have er := congrArg QuadraticAlgebra.re eq
    have ei := congrArg QuadraticAlgebra.im eq
    simp only [re_add, im_add] at er ei
    have ip := ep (by omega)
    have iq := eq' (by omega)
    have iu := eu (by omega)
    omega

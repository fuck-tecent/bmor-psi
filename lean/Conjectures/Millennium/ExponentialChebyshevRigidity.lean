import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/- OpenAI, NavierStokesAndEuler, NavierStokes/PowerMomentMatrix.lean
https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/PowerMomentMatrix.lean
SPDX-License-Identifier: Apache-2.0
Modified for Goldbach: extracted only Rolle induction, reduced imports,
used cancellation and adapted namespace and theorem signature.
Licensed under the Apache License, Version 2.0. https://www.apache.org/licenses/LICENSE-2.0
-/
noncomputable section
namespace ChebyshevPort
/-- A finite exponential sum with arbitrary real exponents. -/
def expSum {n : ℕ} (a c : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ j, c j * Real.exp (a j * t)

theorem expSum_hasDerivAt {n : ℕ} (a c : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (expSum a c) (expSum a (fun j => c j * a j) t) t := by
  apply HasDerivAt.fun_sum
  intro j _
  convert! (((hasDerivAt_id t).const_mul (a j)).exp).const_mul (c j) using 1
  simp only [id_eq]
  ring

/-- Shifting all exponents multiplies the exponential sum by a nonzero factor. -/
theorem expSum_shift {n : ℕ} (a c : Fin n → ℝ) (s t : ℝ) :
    expSum (fun j => a j - s) c t = expSum a c t * Real.exp (-s * t) := by
  unfold expSum
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (a j - s) * t = a j * t + (-s * t) by ring, Real.exp_add]
  ring

/-- Consecutive equal values yield strictly ordered derivative zeros. -/
theorem exists_ordered_derivative_zeros {n : ℕ} (f f' : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (hz : ∀ j, f (x j) = 0) :
    ∃ y : Fin n → ℝ, StrictMono y ∧
      (∀ j, x j.castSucc < y j ∧ y j < x j.succ) ∧ (∀ j, f' (y j) = 0) := by
  have hex : ∀ j : Fin n, ∃ t, t ∈ Set.Ioo (x j.castSucc) (x j.succ) ∧ f' t = 0 := by
    intro j
    apply exists_hasDerivAt_eq_zero (f := f) (f' := f') (hx j.castSucc_lt_succ)
    · exact (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt).continuousOn
    · rw [hz, hz]
    · intro t _
      exact hf t
  choose y hy hzero using hex
  refine ⟨y, ?_, hy, hzero⟩
  intro i j hij
  exact lt_trans (lt_of_lt_of_le (hy i).2 (hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)))
    (hy j).1

/--
An exponential sum with `n` distinct real exponents which vanishes at `n`
strictly ordered nodes has all coefficients zero. This is the full finite
Rolle induction, with no nonsingularity premise.
-/
theorem expSum_coefficients_zero :
    ∀ (n : ℕ) (a c x : Fin n → ℝ), Function.Injective a → StrictMono x →
      (∀ j, expSum a c (x j) = 0) → c = 0 := by
  intro n
  induction n with
  | zero =>
      intro a c x ha hx hz
      ext j
      exact Fin.elim0 j
  | succ n ih =>
      intro a c x ha hx hz
      let a' : Fin n → ℝ := fun j => a j.succ - a 0
      let d : Fin n → ℝ := fun j => c j.succ * (a j.succ - a 0)
      let g : ℝ → ℝ := expSum (fun j => a j - a 0) c
      have hgzero : ∀ j, g (x j) = 0 := by
        intro j
        dsimp [g]
        rw [expSum_shift, hz, zero_mul]
      have hgderiv : ∀ t, HasDerivAt g (expSum a' d t) t := by
        intro t
        convert! expSum_hasDerivAt (fun j => a j - a 0) c t using 1
        simp [expSum, Fin.sum_univ_succ, a', d]
      obtain ⟨y, hy, _, hyzero⟩ := exists_ordered_derivative_zeros g (expSum a' d)
        hgderiv x hx hgzero
      have ha' : Function.Injective a' := by
        intro i j hij
        have hij' : a i.succ = a j.succ := by
          dsimp [a'] at hij
          exact sub_left_inj.mp hij
        exact Fin.succ_inj.mp (ha hij')
      have hd : d = 0 := ih a' d y ha' hy hyzero
      have htail : ∀ j : Fin n, c j.succ = 0 := by
        intro j
        have hj := congrFun hd j
        change c j.succ * (a j.succ - a 0) = 0 at hj
        apply (mul_eq_zero.mp hj).resolve_right
        intro heq
        have hindex := ha (sub_eq_zero.mp heq)
        exact Fin.succ_ne_zero j hindex
      have hhead : c 0 = 0 := by
        have h := hz 0
        simpa [expSum, Fin.sum_univ_succ, htail, Real.exp_ne_zero] using h
      ext j
      exact Fin.cases hhead htail j

end ChebyshevPort


theorem Conjectures.Millennium.ExponentialChebyshevRigidity : (by
  classical
  exact
    ∀ n : ℕ, ∀ a c x : Fin n → ℝ, Function.Injective a → StrictMono x →
      (∀ j, (∑ i, c i * Real.exp (a i * x j)) = 0) → c = 0) := by
  exact ChebyshevPort.expSum_coefficients_zero

import Conjectures.EmberEdisonNumberTheory.BinaryCircleAbsoluteConvolution.TernaryGoldbach.CircleMethod

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Charlie Reams.
https://github.com/calr3/ternary-goldbach/blob/main/TernaryGoldbach/CircleMethod.lean
-/

set_option maxHeartbeats 1000000 in

theorem Conjectures.EmberEdisonNumberTheory.BinaryCircleAbsoluteConvolution :
    (∀ (N : ℕ) (a b : ℕ → ℂ),
      (Summable fun n => ‖a n‖) → (Summable fun n => ‖b n‖) →
      let e : ℝ → ℂ := fun t => Complex.exp (2 * Real.pi * Complex.I * t)
      let A : ℝ → ℂ := fun t => tsum (fun n : ℕ => a n * e ((n : ℝ) * t))
      let B : ℝ → ℂ := fun t => tsum (fun n : ℕ => b n * e ((n : ℝ) * t))
      let f : ℝ → ℂ := fun t => A t * B t * e (-(N : ℝ) * t)
      MeasureTheory.IntegrableOn f (Set.Ioc (0 : ℝ) 1) ∧
        MeasureTheory.integral
          (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) f =
          (Finset.range (N + 1)).sum (fun k => (Finset.range (N + 1)).sum
            (fun l => if k + l = N then a k * b l else 0))) := by
  intro N a b ha hb
  let f : ℝ → ℂ := fun t => EmberEdison.CalrCircle.expTsum a t * EmberEdison.CalrCircle.expTsum b t *
    EmberEdison.CalrCircle.e (-(N : ℝ) * t)
  change MeasureTheory.IntegrableOn f (Set.Ioc (0 : ℝ) 1) ∧
    MeasureTheory.integral (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) f = _
  let delta : ℕ → ℂ := fun n => if n = 0 then 1 else 0
  have hd : Summable (fun n => ‖delta n‖) := by
    refine summable_of_ne_finset_zero (s := {0}) ?_
    intro k hk
    have hk0 : k ≠ 0 := by simpa using hk
    simp [delta, hk0]
  have hunit (t : ℝ) : EmberEdison.CalrCircle.expTsum delta t = 1 := by
    unfold EmberEdison.CalrCircle.expTsum
    rw [tsum_eq_single 0]
    · simp [delta, EmberEdison.CalrCircle.e_zero]
    · intro k hk
      simp [delta, hk]
  have hfunction : (fun t : ℝ => EmberEdison.CalrCircle.expTsum a t * EmberEdison.CalrCircle.expTsum b t *
      EmberEdison.CalrCircle.expTsum delta t * EmberEdison.CalrCircle.e (-((N : ℝ) * t))) = f := by
    funext t
    simp only [f, hunit, mul_one, neg_mul]
  obtain ⟨hint, hidentity⟩ := EmberEdison.CalrCircle.circle_identity_tsum N (a := a) (b := b)
    (c := delta) ha hb hd
  rw [hfunction] at hint hidentity
  have hcoeff (k l : ℕ) :
      (Finset.range (N + 1)).sum
        (fun j => if k + l + j = N then a k * b l * delta j else 0) =
      (if k + l = N then a k * b l else 0) := by
    rw [Finset.sum_eq_single 0]
    · simp [delta]
    · intro j _ hj
      simp [delta, hj]
    · simp
  have hsum := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.range (N + 1)) =>
    Finset.sum_congr rfl (fun l (_ : l ∈ Finset.range (N + 1)) => hcoeff k l))
  exact ⟨hint, hidentity.trans hsum⟩

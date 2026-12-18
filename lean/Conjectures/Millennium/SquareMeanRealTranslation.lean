import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Statement from OpenAI, NavierStokesAndEuler, revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd
-- NavierStokes.FourierAlias.torusMean_translate
-- Independently proved here for the frozen statement. Separate the two coordinates.


theorem Conjectures.Millennium.SquareMeanRealTranslation : (by
  classical
  exact
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E], let P := ℝ × ℝ
    let periodic := fun g : P → E => ∀ Y : P, ∀ k : ℤ × ℤ, g (Y+((k.1:ℝ),(k.2:ℝ))) = g Y
    let mean := fun g : P → E => ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, g (x,y)
    ∀ g : P → E, periodic g → ∀ Y : P, mean (fun Z => g (Z+Y)) = mean g) := by
  intro E _ _ P periodic mean g hg Y
  have shift (f : ℝ → E) (h : Function.Periodic f 1) (a : ℝ) :
      (∫ x in (0:ℝ)..1, f (x+a)) = ∫ x in (0:ℝ)..1, f x := by
    rw [intervalIntegral.integral_comp_add_right f a, zero_add, add_comm (1 : ℝ) a]
    simpa only [zero_add] using h.intervalIntegral_add_eq a 0
  have hx (y : ℝ) : Function.Periodic (fun x => g (x, y)) 1 := by
    intro x
    have h : g (x + ((1:ℤ):ℝ), y + ((0:ℤ):ℝ)) = g (x,y) := hg (x,y) (1,0)
    simpa only [Int.cast_one, Int.cast_zero, add_zero] using h
  let f := fun y : ℝ => ∫ x in (0:ℝ)..1, g (x,y)
  have hy : Function.Periodic f 1 := by
    intro y
    have he : (fun x : ℝ => g (x,y+1)) = fun x => g (x,y) := by
      funext x
      have h : g (x + ((0:ℤ):ℝ), y + ((1:ℤ):ℝ)) = g (x,y) := hg (x,y) (0,1)
      simpa only [Int.cast_one, Int.cast_zero, add_zero] using h
    exact congrArg (fun u : ℝ → E => ∫ x in (0:ℝ)..1, u x) he
  have he : (fun y : ℝ => ∫ x in (0:ℝ)..1, g ((x,y)+Y)) = fun y => f (y+Y.2) := by
    funext y
    exact shift _ (hx (y+Y.2)) Y.1
  unfold mean
  rw [he]
  exact shift f hy Y.2

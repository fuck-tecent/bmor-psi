import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Statement from OpenAI, NavierStokesAndEuler, revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd
-- NavierStokes.PeriodicIntegration.cubeIntegral_mul_partial
-- Independently proved here for the frozen statement. Evaluate the flux of the product before splitting its derivative.

open MeasureTheory Set


theorem Conjectures.Millennium.CubePeriodicIntegrationParts : (by
  classical
  exact
    let V := EuclideanSpace ℝ (Fin 3)
    let P := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    let Q := Set.Icc (0 : Fin 3 → ℝ) 1
    let I := fun h : V → ℝ => ∫ y in Q, h (P y)
    let e := fun j : Fin 3 => P (Pi.single j (1:ℝ))
    let periodic := fun h : V → ℝ => ∀ x j, h (x+e j) = h x
    let D := fun i (h : V → ℝ) x => fderiv ℝ h x (e i)
    ∀ u v : V → ℝ, ContDiff ℝ 1 u → ContDiff ℝ 1 v →
      periodic u → periodic v → ∀ i : Fin 3,
        I (fun x => u x * D i v x) = -I (fun x => v x * D i u x)) := by
  intro V P Q I e periodic D u v hu hv huper hvper i
  have flux (g : V → ℝ) (hg : ContDiff ℝ 1 g) (hp : periodic g) (j : Fin 3) :
      I (D j g) = 0 := by
    let f := fun (i : Fin 3) (y : Fin 3 → ℝ) => if i = j then g (P y) else 0
    let df := fun (i : Fin 3) (y : Fin 3 → ℝ) =>
      if i = j then (fderiv ℝ g (P y)).comp P.toContinuousLinearMap else 0
    have hdf (i : Fin 3) (y : Fin 3 → ℝ) : HasFDerivAt (f i) (df i y) y := by
      by_cases hi : i = j
      · simp only [f, df, ite_eq_left hi]
        exact ((hg.differentiable one_ne_zero (P y)).hasFDerivAt.comp y
          P.toContinuousLinearMap.hasFDerivAt)
      · simp only [f, df, ite_eq_right hi]
        exact hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y
    have hs : (fun y => ∑ i, df i y (Pi.single i 1)) = fun y => D j g (P y) := by
      funext y
      rw [Finset.sum_eq_single j]
      · simp [df, D, e]
      · intro i _ hi
        simp [df, hi]
      · simp
    have hc : Continuous (fun y => D j g (P y)) :=
      ((hg.continuous_fderiv one_ne_zero).comp P.continuous).clm_apply
        (continuous_const (y := e j))
    have hi : IntegrableOn (fun y => ∑ i, df i y (Pi.single i 1)) Q := by
      rw [hs]
      exact hc.continuousOn.integrableOn_compact isCompact_Icc
    have ht := integral_divergence_of_hasFDerivAt_off_countable' (n := 2)
      (0 : Fin 3 → ℝ) 1 zero_le_one f df ∅ Set.countable_empty
      (fun i => (continuous_iff_continuousAt.mpr fun y => (hdf i y).continuousAt).continuousOn)
      (fun y _ i => hdf i y) hi
    rw [hs] at ht
    refine ht.trans (Finset.sum_eq_zero fun i _ => ?_)
    have he :
        (fun x : Fin 2 → ℝ => f i (Fin.insertNth (α := fun _ : Fin 3 => ℝ) i 1 x)) =
        (fun x : Fin 2 → ℝ => f i (Fin.insertNth (α := fun _ : Fin 3 => ℝ) i 0 x)) := by
      funext x
      have hface : Fin.insertNth (α := fun _ : Fin 3 => ℝ) i 1 x =
          Fin.insertNth (α := fun _ : Fin 3 => ℝ) i 0 x + Pi.single i 1 := by
        funext k
        rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l, rfl⟩
        · simp
        · simp
      by_cases hij : i = j
      · simp only [f, ite_eq_left hij]
        rw [hface, map_add]
        exact hp _ i
      · simp [f, hij]
    exact sub_eq_zero.mpr (congrArg (fun k : (Fin 2 → ℝ) → ℝ =>
      ∫ x in Set.Icc (0 : Fin 2 → ℝ) 1, k x) he)
  have hp : periodic (u * v) := by
    intro x j
    simp only [Pi.mul_apply, huper x j, hvper x j]
  have hz := flux (u * v) (hu.mul hv) hp i
  have hprod : D i (u * v) = fun x => u x * D i v x + v x * D i u x := by
    funext x
    unfold D
    rw [fderiv_mul (hu.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x)]
    rfl
  have hInt (w g : V → ℝ) (hw : ContDiff ℝ 1 w) (hg : ContDiff ℝ 1 g) :
      IntegrableOn (fun y => w (P y) * D i g (P y)) Q := by
    have hc : Continuous (fun y => D i g (P y)) :=
      ((hg.continuous_fderiv one_ne_zero).comp P.continuous).clm_apply
        (continuous_const (y := e i))
    exact ((hw.continuous.comp P.continuous).mul hc).continuousOn.integrableOn_compact
      isCompact_Icc
  rw [hprod] at hz
  apply eq_neg_of_add_eq_zero_left
  exact (integral_add (hInt u v hu hv) (hInt v u hv hu)).symm.trans hz

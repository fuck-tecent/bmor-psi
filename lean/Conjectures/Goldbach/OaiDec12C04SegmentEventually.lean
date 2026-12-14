import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

theorem Conjectures.Goldbach.OaiDec12C04SegmentEventually : (by
  classical
  exact
    ∀ {A : Finset ℂ},
    let U := fun F : Finset ℂ => {x : ℂ | x ∉ F}
    ∀ (x : U A) {v : ℝ} (hv : (x:ℂ).im ≠ v), ∀ᶠ t : ℝ in Filter.atTop, segment ℝ (x:ℂ) (⟨t,v⟩:ℂ) ⊆ U A) := by
  intro A
  dsimp only
  intro x v hv
  let f : ℂ → ℝ := fun z =>
    let s := (z.im - (x : ℂ).im) / (v - (x : ℂ).im)
    (z.re - (1 - s) * (x : ℂ).re) / s
  refine Filter.eventually_atTop.mpr ⟨1 + ∑ z ∈ A, |f z|, fun t ht y hy hyA => ?_⟩
  rcases hy with ⟨a, b, ha0, hb0, hab, hy_eq⟩
  have hb_ne : b ≠ 0 := by
    intro hb0'
    have ha1 : a = 1 := by linarith
    rw [ha1, hb0', one_smul, zero_smul, add_zero] at hy_eq
    exact x.2 (hy_eq ▸ hyA)
  have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_ne)
  have hvim : v - (x : ℂ).im ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  have him : y.im = a * (x : ℂ).im + b * v := by
    rw [← hy_eq]
    simp [Complex.real_smul]
  have hre : y.re = a * (x : ℂ).re + b * t := by
    rw [← hy_eq]
    simp [Complex.real_smul]
  have ha_eq : a = 1 - b := by linarith
  have hb_eq : b = (y.im - (x : ℂ).im) / (v - (x : ℂ).im) := by
    rw [eq_div_iff hvim]
    rw [ha_eq] at him
    linarith
  have ht_eq : t = f y := by
    dsimp only [f]
    rw [← hb_eq, eq_div_iff hb_ne]
    rw [ha_eq] at hre
    linarith
  have hle_sum : |f y| ≤ ∑ z ∈ A, |f z| :=
    Finset.single_le_sum (fun z _ => abs_nonneg (f z)) hyA
  have hle_abs : f y ≤ |f y| := le_abs_self (f y)
  linarith

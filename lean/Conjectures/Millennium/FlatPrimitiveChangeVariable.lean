import Mathlib

/-
Adapted from OpenAI, NavierStokesAndEuler, NavierStokes/FlatPrimitiveFactor.lean
https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/FlatPrimitiveFactor.lean
Licensed under Apache-2.0. Changes: isolated the substitution, inlined the
primitive definitions and specialized the result to the Desk signature.
-/
noncomputable section
open Set MeasureTheory
namespace FlatChange
def edge (c x : ℝ) := if x ≤ 0 then 0 else Real.exp (-c / x ^ 2)
lemma edge_of_pos (c : ℝ) {x : ℝ} (h : 0 < x) : edge c x = Real.exp (-c / x ^ 2) := if_neg (not_le.mpr h)
def integrand (c : ℝ) (j : ℕ) (b : ℝ → ℝ) (u : ℝ) := edge c u / u ^ j * b u
def primitive (c : ℝ) (j : ℕ) (b : ℝ → ℝ) (x : ℝ) := ∫ u in (0:ℝ)..x, integrand c j b u
def scale (c : ℝ) (j : ℕ) (x : ℝ) := edge c x / x ^ j * x ^ 3
def denominator (x t : ℝ) : ℝ := Real.sqrt (1 + x ^ 2 * t)

def coordinate (x t : ℝ) : ℝ := x / denominator x t

def kernel (c : ℝ) (j : ℕ) (b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-c * t) *
    (denominator x t ^ j / denominator x t ^ 3) * b (coordinate x t)

def factor (c : ℝ) (j : ℕ) (b : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), kernel c j b x t

theorem denominator_inner_pos (x : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 < 1 + x ^ 2 * t := by
  have := mul_nonneg (sq_nonneg x) ht
  linarith

theorem denominator_pos (x : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 < denominator x t :=
  Real.sqrt_pos.mpr (denominator_inner_pos x ht)

theorem denominator_sq (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    denominator x t ^ 2 = 1 + x ^ 2 * t :=
  Real.sq_sqrt (denominator_inner_pos x ht).le

theorem coordinate_pos {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) : 0 < coordinate x t :=
  div_pos hx (denominator_pos x ht)

theorem coordinate_hasDerivAt (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (coordinate x) (-(x ^ 3 / (2 * denominator x t ^ 3))) t := by
  have ha : HasDerivAt (fun s : ℝ => 1 + x ^ 2 * s) (x ^ 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (x ^ 2)).const_add 1
  have hd : HasDerivAt (denominator x) (x ^ 2 / (2 * denominator x t)) t :=
    ha.sqrt (denominator_inner_pos x ht).ne'
  have hu := (hasDerivAt_const t x).div hd (denominator_pos x ht).ne'
  convert! hu using 1
  field_simp ; ring

theorem coordinate_mem_Ioo {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    coordinate x t ∈ Ioo 0 x := by
  have hinner : 1 < 1 + x ^ 2 * t := by
    have := mul_pos (sq_pos_of_pos hx) ht
    linarith
  have hd : 1 < denominator x t := by
    simpa only [denominator, Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hinner
  constructor
  · exact coordinate_pos hx ht.le
  · apply (div_lt_iff₀ (denominator_pos x ht.le)).mpr
    nlinarith

theorem coordinate_injOn {x : ℝ} (hx : 0 < x) : InjOn (coordinate x) (Ioi 0) := by
  intro t ht s hs h
  have hcross := (div_eq_div_iff (denominator_pos x ht.le).ne'
    (denominator_pos x hs.le).ne').mp h
  have hd : denominator x t = denominator x s := (mul_left_cancel₀ hx.ne' hcross).symm
  have hsq := congrArg (fun a : ℝ => a ^ 2) hd
  rw [denominator_sq x ht.le, denominator_sq x hs.le] at hsq
  have hmul : x ^ 2 * t = x ^ 2 * s := by linarith
  exact mul_left_cancel₀ (pow_ne_zero 2 hx.ne') hmul

theorem coordinate_image {x : ℝ} (hx : 0 < x) : coordinate x '' Ioi 0 = Ioo 0 x := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact coordinate_mem_Ioo hx ht
  · intro hu
    let t : ℝ := (x ^ 2 - u ^ 2) / (x ^ 2 * u ^ 2)
    have ht : 0 < t := by
      apply div_pos
      · nlinarith [hu.1, hu.2]
      · exact mul_pos (sq_pos_of_pos hx) (sq_pos_of_pos hu.1)
    refine ⟨t, ht, ?_⟩
    have ha : 1 + x ^ 2 * t = (x / u) ^ 2 := by
      dsimp [t]
      field_simp [hx.ne', hu.1.ne'] ; ring
    have hd : denominator x t = x / u := by
      rw [denominator, ha, Real.sqrt_sq (div_nonneg hx.le hu.1.le)]
    rw [coordinate, hd]
    field_simp

theorem edge_coordinate (c : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    edge c (coordinate x t) = edge c x * Real.exp (-c * t) := by
  rw [edge_of_pos c (coordinate_pos hx ht), edge_of_pos c hx, ← Real.exp_add]
  congr 1
  calc
    -c / coordinate x t ^ 2 = (-c / x ^ 2) * denominator x t ^ 2 := by
      dsimp [coordinate]
      field_simp
    _ = (-c / x ^ 2) * (1 + x ^ 2 * t) := by rw [denominator_sq x ht]
    _ = -c / x ^ 2 + -c * t := by field_simp ; ring

theorem transformed_integrand (c : ℝ) (j : ℕ) (b : ℝ → ℝ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    |-(x ^ 3 / (2 * denominator x t ^ 3))| *
        integrand c j b (coordinate x t) =
      scale c j x * kernel c j b x t := by
  have hd : 0 < denominator x t := denominator_pos x ht
  rw [abs_neg, abs_of_pos (div_pos (pow_pos hx 3) (mul_pos (by norm_num) (pow_pos hd 3)))]
  simp only [integrand, scale, kernel, edge_coordinate c hx ht]
  dsimp [coordinate]
  rw [div_pow]
  field_simp

/-- Exact change of variables for the actual primitive. The Jacobian theorem
supplies the equality even before separate integrability estimates are used. -/
theorem primitive_eq_scale_mul_factor (c : ℝ) (j : ℕ) (b : ℝ → ℝ)
    {x : ℝ} (hx : 0 < x) :
    primitive c j b x = scale c j x * factor c j b x := by
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t ht => (coordinate_hasDerivAt x ht.le).hasDerivWithinAt)
    (coordinate_injOn hx) (integrand c j b)
  rw [coordinate_image hx] at hchange
  rw [primitive, intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo,
    hchange]
  calc
    (∫ t in Ioi (0 : ℝ), |-(x ^ 3 / (2 * denominator x t ^ 3))| •
        integrand c j b (coordinate x t)) =
        ∫ t in Ioi (0 : ℝ), scale c j x * kernel c j b x t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact transformed_integrand c j b hx ht.le
    _ = scale c j x * factor c j b x := integral_const_mul _ _

end FlatChange
end



theorem Conjectures.Millennium.FlatPrimitiveChangeVariable : (by
  classical
  exact
    ∀ (c : ℝ) (j : ℕ) (b : ℝ → ℝ), let D := fun x t : ℝ => Real.sqrt (1 + x ^ 2 * t)
    let K := fun x t : ℝ => (1 / 2 : ℝ) * Real.exp (-c * t) * (D x t ^ j / D x t ^ 3) * b (x / D x t)
    let edge := fun x : ℝ => if x ≤ 0 then 0 else Real.exp (-c / x ^ 2)
    ∀ x : ℝ, 0 < x → (∫ u in (0 : ℝ)..x, edge u / u ^ j * b u) =
    (edge x / x ^ j * x ^ 3) * ∫ t in Set.Ioi (0 : ℝ), K x t) := by
  intro c j b D K edge x hx
  exact FlatChange.primitive_eq_scale_mul_factor c j b hx

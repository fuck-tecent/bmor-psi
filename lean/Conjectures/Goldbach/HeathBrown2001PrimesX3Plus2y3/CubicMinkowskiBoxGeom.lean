import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicIdealComparisonBridgeSWSector
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicIdealComparisonBridgeFundLemma
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicIdealComparisonBridgeTypeIISW

/-!
# Minkowski Box Geometry, Torus-Shift Invariance & Local Survival Lower Bounds

Provides the geometric and algebraic primitives linking Cartesian short boxes in `[-G, G]^3`
(for `norm_typeII_sw_hb_regime`) with Minkowski torus+norm sectors `(X, X + Δ] × [a, b) × [c, d)`:
1. Explicit inverse Minkowski map `minkowskiInv (N u v)` recovering `(z.a, z.b, z.c)` from
   `(z.norm, torusU z, torusVFrac z)`, global Lipschitz bound `minkowskiInv_lipschitz`, and
   coordinate-norm equivalence `vec3InfNorm_bounds_of_inFundDomain`.
2. Exact torus-shift and congruence-class transformation under `canonRep (α₀ * π₁)` via
   explicit norm-adjugate `cubicNormAdj`.
3. Mertens polynomial lower bound on `idealSurvivalProd z = ∏_{p < z} idealLocalSurvival p`.
4. Axis-aligned face-slab integer lattice point bound `card_box_face_slab_le`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators Finset
open scoped Classical

noncomputable section

/-! ## Section 1: Explicit Inverse Minkowski Map & Lipschitz Bounds -/

/-- Conversion between `CubicInt` and `Vec3Z = ℤ × ℤ × ℤ`. -/
def cubicToVec3 (z : CubicInt) : Vec3Z := (z.a, z.b, z.c)

def vec3ToCubic (v : Vec3Z) : CubicInt := ⟨v.1, v.2.1, v.2.2⟩

@[simp] lemma vec3ToCubic_cubicToVec3 (z : CubicInt) : vec3ToCubic (cubicToVec3 z) = z := by
  cases z; rfl

@[simp] lemma cubicToVec3_vec3ToCubic (v : Vec3Z) : cubicToVec3 (vec3ToCubic v) = v := by
  rcases v with ⟨a, b, c⟩; rfl

lemma cubicToVec3_injective : Function.Injective cubicToVec3 :=
  Function.LeftInverse.injective vec3ToCubic_cubicToVec3

/-- Fractional part of `torusV z` in `[0, 1)`. -/
def torusVFrac (z : CubicInt) : ℝ := torusV z - (⌊torusV z⌋ : ℝ)

lemma torusVFrac_mem_Ico (z : CubicInt) : 0 ≤ torusVFrac z ∧ torusVFrac z < 1 := by
  unfold torusVFrac
  exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩

lemma inMod1Interval_iff_torusVFrac {c d : ℝ} (hc0 : 0 ≤ c) (hd1 : d < 1) (z : CubicInt) :
    inMod1Interval c d (torusV z) ↔ c ≤ torusVFrac z ∧ torusVFrac z ≤ d := by
  have hv := torusVFrac_mem_Ico z
  constructor
  · rintro ⟨m, hlo, hhi⟩
    have hm_eq : m = ⌊torusV z⌋ := by
      have hsub1 : ((m - ⌊torusV z⌋ : ℤ) : ℝ) < 1 := by
        push_cast; unfold torusVFrac at hv; linarith
      have hsub2 : (-1 : ℝ) < ((m - ⌊torusV z⌋ : ℤ) : ℝ) := by
        push_cast; unfold torusVFrac at hv; linarith
      have h1 : m - ⌊torusV z⌋ < 1 := by exact_mod_cast hsub1
      have h2 : -1 < m - ⌊torusV z⌋ := by exact_mod_cast hsub2
      omega
    subst hm_eq
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨⌊torusV z⌋, hlo, hhi⟩

/-- Explicit inverse of the Minkowski embedding `(a, b, c) ↦ (N, u, v)`. -/
def minkowskiInv (N u v : ℝ) : ℝ × ℝ × ℝ :=
  let r : ℝ := N ^ ((1 : ℝ) / 3)
  let s0 : ℝ := r * eps0 ^ u
  let s1 : ℝ := r * eps0 ^ (-u / 2)
  let ang : ℝ := 2 * Real.pi * v + phi0 * u
  let x1 : ℝ := s1 * Real.cos ang
  let y1 : ℝ := s1 * Real.sin ang
  ((s0 + 2 * x1) / 3,
   (s0 - x1 + Real.sqrt 3 * y1) / (3 * cbrt2),
   (s0 - x1 - Real.sqrt 3 * y1) / (3 * cbrt2 ^ 2))

lemma sigma0_eq_of_inFundDomain {z : CubicInt} (hz : inFundDomain z) :
    sigmaReal z = (z.norm : ℝ) ^ ((1 : ℝ) / 3) * eps0 ^ (torusU z) := by
  have hne : z ≠ 0 := ne_zero_of_inFundDomain hz
  have hs0 : 0 < sigmaReal z := hz.1
  have hs1 : 0 < sigma1NormSq z := sigma1NormSq_pos_of_ne_zero hne
  have hNpos : (0 : ℝ) < (z.norm : ℝ) := by exact_mod_cast norm_pos_of_inFundDomain hz
  have heps3 : eps0 ^ (3 * torusU z) = (sigmaReal z) ^ 2 / sigma1NormSq z := by
    unfold torusU
    have hlog_ne : 3 * Real.log eps0 ≠ 0 := by linarith [log_eps0_pos]
    have hmul : 3 * (Real.log ((sigmaReal z) ^ 2 / sigma1NormSq z) / (3 * Real.log eps0)) =
        Real.log ((sigmaReal z) ^ 2 / sigma1NormSq z) / Real.log eps0 := by
      field_simp [hlog_ne]
    rw [hmul, Real.rpow_def_of_pos eps0_pos, mul_div_cancel₀ _ log_eps0_pos.ne',
      Real.exp_log (div_pos (sq_pos_of_pos hs0) hs1)]
  have hcube : (sigmaReal z) ^ 3 = ((z.norm : ℝ) ^ ((1 : ℝ) / 3) * eps0 ^ (torusU z)) ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast ((z.norm : ℝ) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul hNpos.le, show ((1 : ℝ) / 3) * (3 : ℕ) = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_natCast (eps0 ^ torusU z) 3, ← Real.rpow_mul eps0_pos.le,
      show torusU z * ((3 : ℕ) : ℝ) = 3 * torusU z by push_cast; ring, heps3,
      norm_eq_sigma0_mul_sigma1NormSq]
    field_simp [hs1.ne']
  have hrhs_nn : 0 ≤ (z.norm : ℝ) ^ ((1 : ℝ) / 3) * eps0 ^ (torusU z) := by
    have := eps0_pos; positivity
  exact (pow_left_inj₀ hs0.le hrhs_nn (by norm_num : (3 : ℕ) ≠ 0)).mp hcube

lemma norm_sigma1_eq_of_inFundDomain {z : CubicInt} (hz : inFundDomain z) :
    ‖sigma1 z‖ = (z.norm : ℝ) ^ ((1 : ℝ) / 3) * eps0 ^ (-(torusU z) / 2) := by
  have hne : z ≠ 0 := ne_zero_of_inFundDomain hz
  have hs0 : 0 < sigmaReal z := hz.1
  have hNpos : (0 : ℝ) < (z.norm : ℝ) := by exact_mod_cast norm_pos_of_inFundDomain hz
  have hsq : ‖sigma1 z‖ ^ 2 = ((z.norm : ℝ) ^ ((1 : ℝ) / 3) * eps0 ^ (-(torusU z) / 2)) ^ 2 := by
    rw [← sigma1NormSq_eq_norm_sq]
    have hnorm := norm_eq_sigma0_mul_sigma1NormSq z
    have hs0_eq := sigma0_eq_of_inFundDomain hz
    have hnsq_eq : sigma1NormSq z = (z.norm : ℝ) / sigmaReal z := by
      rw [hnorm]; field_simp [hs0.ne']
    have hN_split : (z.norm : ℝ) = (z.norm : ℝ) ^ ((2 : ℝ) / 3) * (z.norm : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have h1 : (z.norm : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
    have h2 : eps0 ^ torusU z ≠ 0 := (Real.rpow_pos_of_pos eps0_pos _).ne'
    rw [hnsq_eq, hs0_eq, mul_pow, ← Real.rpow_natCast ((z.norm : ℝ) ^ ((1 : ℝ) / 3)) 2,
      ← Real.rpow_mul hNpos.le, ← Real.rpow_natCast (eps0 ^ (-(torusU z) / 2)) 2,
      ← Real.rpow_mul eps0_pos.le, show (-(torusU z) / 2) * ((2 : ℕ) : ℝ) = -(torusU z) by push_cast; ring,
      Real.rpow_neg eps0_pos.le,
      show ((1 : ℝ) / 3) * ((2 : ℕ) : ℝ) = (2 : ℝ) / 3 by push_cast; ring]
    nth_rw 1 [hN_split]
    field_simp [h1, h2]
  have hrhs_nn : 0 ≤ (z.norm : ℝ) ^ ((1 : ℝ) / 3) * eps0 ^ (-(torusU z) / 2) := by
    have := eps0_pos; positivity
  exact (pow_left_inj₀ (norm_nonneg _) hrhs_nn (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

lemma cubic_eq_minkowskiInv {z : CubicInt} (hz : inFundDomain z) :
    ((z.a : ℝ), (z.b : ℝ), (z.c : ℝ)) =
      minkowskiInv (z.norm : ℝ) (torusU z) (torusVFrac z) := by
  have hs0 := sigma0_eq_of_inFundDomain hz
  have hs1 := norm_sigma1_eq_of_inFundDomain hz
  have hang : 2 * Real.pi * torusVFrac z + phi0 * torusU z =
      (sigma1 z).arg - (⌊torusV z⌋ : ℝ) * (2 * Real.pi) := by
    unfold torusVFrac torusV
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hpi]; ring
  have hcos : Real.cos (2 * Real.pi * torusVFrac z + phi0 * torusU z) = Real.cos (sigma1 z).arg := by
    rw [hang, sub_eq_add_neg, ← neg_mul, show -(⌊torusV z⌋ : ℝ) = ((-⌊torusV z⌋ : ℤ) : ℝ) by push_cast; ring]
    exact Real.cos_add_int_mul_two_pi _ _
  have hsin : Real.sin (2 * Real.pi * torusVFrac z + phi0 * torusU z) = Real.sin (sigma1 z).arg := by
    rw [hang, sub_eq_add_neg, ← neg_mul, show -(⌊torusV z⌋ : ℝ) = ((-⌊torusV z⌋ : ℤ) : ℝ) by push_cast; ring]
    exact Real.sin_add_int_mul_two_pi _ _
  have hre : ‖sigma1 z‖ * Real.cos (sigma1 z).arg = sigma1Re z := Complex.norm_mul_cos_arg (sigma1 z)
  have him : ‖sigma1 z‖ * Real.sin (sigma1 z).arg = sigma1Im z := Complex.norm_mul_sin_arg (sigma1 z)
  have ha : (z.a : ℝ) = (sigmaReal z + 2 * sigma1Re z) / 3 := by
    simp only [sigma0_apply, sigma1Re]; ring
  have hb : (z.b : ℝ) = (sigmaReal z - sigma1Re z + Real.sqrt 3 * sigma1Im z) / (3 * cbrt2) := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hc2 : 3 * cbrt2 ≠ 0 := by have := cbrt2_pos; positivity
    rw [eq_div_iff hc2]
    simp only [sigma0_apply, sigma1Re, sigma1Im]
    linear_combination -((1 / 2 : ℝ) * ((z.b : ℝ) * cbrt2 - (z.c : ℝ) * cbrt2 ^ 2)) * hsq3
  have hc : (z.c : ℝ) = (sigmaReal z - sigma1Re z - Real.sqrt 3 * sigma1Im z) / (3 * cbrt2 ^ 2) := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hc2 : 3 * cbrt2 ^ 2 ≠ 0 := by have := cbrt2_pos; positivity
    rw [eq_div_iff hc2]
    simp only [sigma0_apply, sigma1Re, sigma1Im]
    linear_combination ((1 / 2 : ℝ) * ((z.b : ℝ) * cbrt2 - (z.c : ℝ) * cbrt2 ^ 2)) * hsq3
  unfold minkowskiInv
  dsimp only
  rw [← hs0, ← hs1, hcos, hsin, hre, him, ← ha, ← hb, ← hc]

private lemma abs_rpow_third_sub_le {D N₁ N₂ : ℝ} (hD : 0 < D) (h1 : D ≤ N₁) (h2 : D ≤ N₂) :
    |N₁ ^ ((1 : ℝ) / 3) - N₂ ^ ((1 : ℝ) / 3)| ≤ D ^ ((1 : ℝ) / 3) * (|N₁ - N₂| / D) := by
  have hr1 : 0 < N₁ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
  have hr2 : 0 < N₂ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
  have hD13 : 0 < D ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hD _
  have h1_ge : D ^ ((1 : ℝ) / 3) ≤ N₁ ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow hD.le h1 (by norm_num)
  have h2_ge : D ^ ((1 : ℝ) / 3) ≤ N₂ ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow hD.le h2 (by norm_num)
  have hcube1 : (N₁ ^ ((1 : ℝ) / 3)) ^ 3 = N₁ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hcube2 : (N₂ ^ ((1 : ℝ) / 3)) ^ 3 = N₂ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hfac : N₁ - N₂ = (N₁ ^ ((1 : ℝ) / 3) - N₂ ^ ((1 : ℝ) / 3)) *
      ((N₁ ^ ((1 : ℝ) / 3)) ^ 2 + N₁ ^ ((1 : ℝ) / 3) * N₂ ^ ((1 : ℝ) / 3) + (N₂ ^ ((1 : ℝ) / 3)) ^ 2) := by
    set a := N₁ ^ ((1 : ℝ) / 3); set b := N₂ ^ ((1 : ℝ) / 3)
    have : N₁ - N₂ = a ^ 3 - b ^ 3 := by rw [hcube1, hcube2]
    rw [this]; ring
  set Q := (N₁ ^ ((1 : ℝ) / 3)) ^ 2 + N₁ ^ ((1 : ℝ) / 3) * N₂ ^ ((1 : ℝ) / 3) + (N₂ ^ ((1 : ℝ) / 3)) ^ 2
  have hQ_ge : D ^ ((2 : ℝ) / 3) ≤ Q := by
    have hsq : D ^ ((2 : ℝ) / 3) = (D ^ ((1 : ℝ) / 3)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le]; norm_num
    have hsq1 : (D ^ ((1 : ℝ) / 3)) ^ 2 ≤ (N₁ ^ ((1 : ℝ) / 3)) ^ 2 :=
      pow_le_pow_left₀ hD13.le h1_ge 2
    have hnn2 : 0 ≤ N₁ ^ ((1 : ℝ) / 3) * N₂ ^ ((1 : ℝ) / 3) := mul_nonneg hr1.le hr2.le
    have hnn3 : 0 ≤ (N₂ ^ ((1 : ℝ) / 3)) ^ 2 := sq_nonneg _
    dsimp only [Q]; linarith
  have hQ_pos : 0 < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hD _) hQ_ge
  have habs_eq : |N₁ - N₂| = |N₁ ^ ((1 : ℝ) / 3) - N₂ ^ ((1 : ℝ) / 3)| * Q := by
    rw [hfac, abs_mul, abs_of_pos hQ_pos]
  have hdiv : |N₁ ^ ((1 : ℝ) / 3) - N₂ ^ ((1 : ℝ) / 3)| = |N₁ - N₂| / Q := by
    rw [habs_eq, mul_div_cancel_right₀ _ hQ_pos.ne']
  rw [hdiv]
  have hD_eq : D ^ ((1 : ℝ) / 3) * (|N₁ - N₂| / D) = |N₁ - N₂| / D ^ ((2 : ℝ) / 3) := by
    have hsplit : D = D ^ ((1 : ℝ) / 3) * D ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hD]; norm_num
    have hD23 : D ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
    nth_rw 2 [hsplit]
    field_simp [hD13.ne', hD23]
  rw [hD_eq]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos hD _) hQ_ge

private lemma abs_exp_sub_le_of_le {M x y : ℝ} (hx : x ≤ M) (hy : y ≤ M) :
    |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
  have hle : ∀ a b : ℝ, a ≤ b → b ≤ M → Real.exp b - Real.exp a ≤ Real.exp M * (b - a) := by
    intro a b hab hbM
    have h1 : Real.exp (b - a) - 1 ≤ Real.exp (b - a) * (b - a) := by
      have hne : Real.exp (-(b - a)) ≥ 1 - (b - a) := by linarith [Real.add_one_le_exp (-(b - a))]
      have hmul := mul_le_mul_of_nonneg_left hne (Real.exp_pos (b - a)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    have h2 : Real.exp b - Real.exp a = Real.exp a * (Real.exp (b - a) - 1) := by
      rw [mul_sub, ← Real.exp_add]; ring_nf
    have h3 : Real.exp a * Real.exp (b - a) = Real.exp b := by rw [← Real.exp_add]; ring_nf
    calc Real.exp b - Real.exp a = Real.exp a * (Real.exp (b - a) - 1) := h2
      _ ≤ Real.exp a * (Real.exp (b - a) * (b - a)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le
      _ = Real.exp b * (b - a) := by rw [← mul_assoc, h3]
      _ ≤ Real.exp M * (b - a) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbM) (sub_nonneg.mpr hab)
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hxy)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    exact hle x y hxy hy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle y x hyx hx

/-- Global Lipschitz bound for `minkowskiInv` on `[D, 2D] × [0, 1] × [0, 1]`. -/
theorem minkowskiInv_lipschitz :
    ∃ C_lip : ℝ, 0 < C_lip ∧
      ∀ {D N₁ N₂ u₁ u₂ v₁ v₂ : ℝ},
        0 < D → D ≤ N₁ → N₁ ≤ 2 * D → D ≤ N₂ → N₂ ≤ 2 * D →
        0 ≤ u₁ → u₁ ≤ 1 → 0 ≤ u₂ → u₂ ≤ 1 →
        0 ≤ v₁ → v₁ ≤ 1 → 0 ≤ v₂ → v₂ ≤ 1 →
        let p₁ := minkowskiInv N₁ u₁ v₁
        let p₂ := minkowskiInv N₂ u₂ v₂
        let d := C_lip * D ^ ((1 : ℝ) / 3) * (|N₁ - N₂| / D + |u₁ - u₂| + |v₁ - v₂|)
        |p₁.1 - p₂.1| ≤ d ∧ |p₁.2.1 - p₂.2.1| ≤ d ∧ |p₁.2.2 - p₂.2.2| ≤ d := by
  refine ⟨200, by norm_num, fun {D} {N₁} {N₂} {u₁} {u₂} {v₁} {v₂}
    hD hN1lo hN1hi hN2lo hN2hi hu1lo hu1hi hu2lo hu2hi _ _ _ _ => ?_⟩
  have hD13_pos : 0 < D ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hD _
  have hN1_le : N₁ ^ ((1 : ℝ) / 3) ≤ 2 * D ^ ((1 : ℝ) / 3) := by
    calc N₁ ^ ((1 : ℝ) / 3) ≤ (2 * D) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by linarith) hN1hi (by norm_num)
      _ = 2 ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) := Real.mul_rpow (by norm_num) hD.le
      _ ≤ 2 * D ^ ((1 : ℝ) / 3) := by
          have h2 : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
            calc (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          exact mul_le_mul_of_nonneg_right h2 hD13_pos.le
  have hN2_le : N₂ ^ ((1 : ℝ) / 3) ≤ 2 * D ^ ((1 : ℝ) / 3) := by
    calc N₂ ^ ((1 : ℝ) / 3) ≤ (2 * D) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by linarith) hN2hi (by norm_num)
      _ = 2 ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) := Real.mul_rpow (by norm_num) hD.le
      _ ≤ 2 * D ^ ((1 : ℝ) / 3) := by
          have h2 : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
            calc (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          exact mul_le_mul_of_nonneg_right h2 hD13_pos.le
  have hr_diff : |N₁ ^ ((1 : ℝ) / 3) - N₂ ^ ((1 : ℝ) / 3)| ≤ D ^ ((1 : ℝ) / 3) * (|N₁ - N₂| / D) :=
    abs_rpow_third_sub_le hD hN1lo hN2lo
  have heps_le4 : eps0 ≤ 4 := by linarith [eps0_lt]
  have hlog_eps_le2 : Real.log eps0 ≤ 2 := by
    have h1 := Real.log_le_sub_one_of_pos eps0_pos
    have h2 : Real.log eps0 ≤ 3 := by linarith [eps0_lt]
    have h4 : eps0 ≤ Real.exp 2 := by
      have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 4
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith [eps0_lt]
    have := Real.log_le_log eps0_pos h4
    rwa [Real.log_exp] at this
  have heps_u1 : eps0 ^ u₁ ≤ 4 := by
    calc eps0 ^ u₁ ≤ eps0 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le eps0_gt_one.le hu1hi
      _ = eps0 := Real.rpow_one _
      _ ≤ 4 := heps_le4
  have heps_u2 : eps0 ^ u₂ ≤ 4 := by
    calc eps0 ^ u₂ ≤ eps0 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le eps0_gt_one.le hu2hi
      _ = eps0 := Real.rpow_one _
      _ ≤ 4 := heps_le4
  have heps_neg_u1 : eps0 ^ (-u₁ / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos eps0_gt_one.le (by linarith)
  have heps_neg_u2 : eps0 ^ (-u₂ / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos eps0_gt_one.le (by linarith)
  have heps_u_diff : |eps0 ^ u₁ - eps0 ^ u₂| ≤ 8 * |u₁ - u₂| := by
    rw [Real.rpow_def_of_pos eps0_pos, Real.rpow_def_of_pos eps0_pos]
    have h1 := abs_exp_sub_le_of_le (M := Real.log eps0)
      (mul_le_of_le_one_right log_eps0_pos.le hu1hi)
      (mul_le_of_le_one_right log_eps0_pos.le hu2hi)
    rw [Real.exp_log eps0_pos, ← mul_sub, abs_mul, abs_of_pos log_eps0_pos] at h1
    calc |Real.exp (Real.log eps0 * u₁) - Real.exp (Real.log eps0 * u₂)|
        ≤ eps0 * (Real.log eps0 * |u₁ - u₂|) := h1
      _ = (eps0 * Real.log eps0) * |u₁ - u₂| := by ring
      _ ≤ 8 * |u₁ - u₂| := mul_le_mul_of_nonneg_right
          (by have := mul_le_mul heps_le4 hlog_eps_le2 log_eps0_pos.le (by norm_num); linarith) (abs_nonneg _)
  have heps_neg_diff : |eps0 ^ (-u₁ / 2) - eps0 ^ (-u₂ / 2)| ≤ |u₁ - u₂| := by
    rw [Real.rpow_def_of_pos eps0_pos, Real.rpow_def_of_pos eps0_pos]
    have h1 := abs_exp_sub_le_of_le (M := 0)
      (mul_nonpos_of_nonneg_of_nonpos log_eps0_pos.le (show -u₁ / 2 ≤ 0 by linarith))
      (mul_nonpos_of_nonneg_of_nonpos log_eps0_pos.le (show -u₂ / 2 ≤ 0 by linarith))
    rw [Real.exp_zero, one_mul, ← mul_sub, abs_mul, abs_of_pos log_eps0_pos,
      show -u₁ / 2 - -u₂ / 2 = -(u₁ - u₂) / 2 by ring, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    calc |Real.exp (Real.log eps0 * (-u₁ / 2)) - Real.exp (Real.log eps0 * (-u₂ / 2))|
        ≤ Real.log eps0 * (|u₁ - u₂| / 2) := h1
      _ = (Real.log eps0 / 2) * |u₁ - u₂| := by ring
      _ ≤ 1 * |u₁ - u₂| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ = |u₁ - u₂| := one_mul _
  -- Bound `|s0₁ - s0₂|`, `|x1₁ - x1₂|`, `|y1₁ - y1₂|`.
  set s0₁ := N₁ ^ ((1 : ℝ) / 3) * eps0 ^ u₁
  set s0₂ := N₂ ^ ((1 : ℝ) / 3) * eps0 ^ u₂
  have hs0_diff : |s0₁ - s0₂| ≤ 16 * D ^ ((1 : ℝ) / 3) * (|N₁ - N₂| / D + |u₁ - u₂|) := by
    have hsplit : s0₁ - s0₂ =
        (N₁ ^ ((1 : ℝ) / 3) - N₂ ^ ((1 : ℝ) / 3)) * eps0 ^ u₁ +
        N₂ ^ ((1 : ℝ) / 3) * (eps0 ^ u₁ - eps0 ^ u₂) := by dsimp [s0₁, s0₂]; ring
    rw [hsplit]
    have h1 : |(N₁ ^ ((1 : ℝ) / 3) - N₂ ^ ((1 : ℝ) / 3)) * eps0 ^ u₁| ≤
        4 * D ^ ((1 : ℝ) / 3) * (|N₁ - N₂| / D) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos eps0_pos _)]
      calc _ ≤ (D ^ ((1 : ℝ) / 3) * (|N₁ - N₂| / D)) * 4 :=
            mul_le_mul hr_diff heps_u1 (Real.rpow_pos_of_pos eps0_pos _).le (by positivity)
        _ = 4 * D ^ ((1 : ℝ) / 3) * (|N₁ - N₂| / D) := by ring
    have h2 : |N₂ ^ ((1 : ℝ) / 3) * (eps0 ^ u₁ - eps0 ^ u₂)| ≤
        16 * D ^ ((1 : ℝ) / 3) * |u₁ - u₂| := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
      calc _ ≤ (2 * D ^ ((1 : ℝ) / 3)) * (8 * |u₁ - u₂|) :=
            mul_le_mul hN2_le heps_u_diff (abs_nonneg _) (by positivity)
        _ = 16 * D ^ ((1 : ℝ) / 3) * |u₁ - u₂| := by ring
    have htri := abs_add_le ((N₁ ^ ((1 : ℝ) / 3) - N₂ ^ ((1 : ℝ) / 3)) * eps0 ^ u₁)
      (N₂ ^ ((1 : ℝ) / 3) * (eps0 ^ u₁ - eps0 ^ u₂))
    have hnn1 : 0 ≤ D ^ ((1 : ℝ) / 3) * (|N₁ - N₂| / D) := by positivity
    have hnn2 : 0 ≤ D ^ ((1 : ℝ) / 3) * |u₁ - u₂| := by positivity
    linarith
  set s1₁ := N₁ ^ ((1 : ℝ) / 3) * eps0 ^ (-u₁ / 2)
  set s1₂ := N₂ ^ ((1 : ℝ) / 3) * eps0 ^ (-u₂ / 2)
  have hs1_le : s1₂ ≤ 2 * D ^ ((1 : ℝ) / 3) := by
    calc s1₂ ≤ (2 * D ^ ((1 : ℝ) / 3)) * 1 :=
          mul_le_mul hN2_le heps_neg_u2 (Real.rpow_pos_of_pos eps0_pos _).le (by positivity)
      _ = 2 * D ^ ((1 : ℝ) / 3) := mul_one _
  have hs1_diff : |s1₁ - s1₂| ≤ 2 * D ^ ((1 : ℝ) / 3) * (|N₁ - N₂| / D + |u₁ - u₂|) := by
    have hsplit : s1₁ - s1₂ =
        (N₁ ^ ((1 : ℝ) / 3) - N₂ ^ ((1 : ℝ) / 3)) * eps0 ^ (-u₁ / 2) +
        N₂ ^ ((1 : ℝ) / 3) * (eps0 ^ (-u₁ / 2) - eps0 ^ (-u₂ / 2)) := by dsimp [s1₁, s1₂]; ring
    rw [hsplit]
    have h1 : |(N₁ ^ ((1 : ℝ) / 3) - N₂ ^ ((1 : ℝ) / 3)) * eps0 ^ (-u₁ / 2)| ≤
        D ^ ((1 : ℝ) / 3) * (|N₁ - N₂| / D) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos eps0_pos _)]
      calc _ ≤ (D ^ ((1 : ℝ) / 3) * (|N₁ - N₂| / D)) * 1 :=
            mul_le_mul hr_diff heps_neg_u1 (Real.rpow_pos_of_pos eps0_pos _).le (by positivity)
        _ = D ^ ((1 : ℝ) / 3) * (|N₁ - N₂| / D) := mul_one _
    have h2 : |N₂ ^ ((1 : ℝ) / 3) * (eps0 ^ (-u₁ / 2) - eps0 ^ (-u₂ / 2))| ≤
        2 * D ^ ((1 : ℝ) / 3) * |u₁ - u₂| := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
      exact mul_le_mul hN2_le heps_neg_diff (abs_nonneg _) (by positivity)
    have htri := abs_add_le ((N₁ ^ ((1 : ℝ) / 3) - N₂ ^ ((1 : ℝ) / 3)) * eps0 ^ (-u₁ / 2))
      (N₂ ^ ((1 : ℝ) / 3) * (eps0 ^ (-u₁ / 2) - eps0 ^ (-u₂ / 2)))
    have hnn1 : 0 ≤ D ^ ((1 : ℝ) / 3) * (|N₁ - N₂| / D) := by positivity
    linarith
  set ang₁ := 2 * Real.pi * v₁ + phi0 * u₁
  set ang₂ := 2 * Real.pi * v₂ + phi0 * u₂
  have hang_diff : |ang₁ - ang₂| ≤ 8 * |v₁ - v₂| + 4 * |u₁ - u₂| := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hphi : |phi0| ≤ 4 := by
      unfold phi0
      have h1 := Complex.neg_pi_lt_arg (sigma1 CubicInt.fundUnit)
      have h2 := Complex.arg_le_pi (sigma1 CubicInt.fundUnit)
      rw [abs_le]; constructor <;> linarith
    have heq : ang₁ - ang₂ = 2 * Real.pi * (v₁ - v₂) + phi0 * (u₁ - u₂) := by dsimp [ang₁, ang₂]; ring
    rw [heq]
    have htri := abs_add_le (2 * Real.pi * (v₁ - v₂)) (phi0 * (u₁ - u₂))
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos] at htri
    have h1 := mul_le_mul_of_nonneg_right (show 2 * Real.pi ≤ 8 by linarith) (abs_nonneg (v₁ - v₂))
    have h2 := mul_le_mul_of_nonneg_right hphi (abs_nonneg (u₁ - u₂))
    linarith
  have hcos_diff : |s1₁ * Real.cos ang₁ - s1₂ * Real.cos ang₂| ≤
      16 * D ^ ((1 : ℝ) / 3) * (|N₁ - N₂| / D + |u₁ - u₂| + |v₁ - v₂|) := by
    have hsplit : s1₁ * Real.cos ang₁ - s1₂ * Real.cos ang₂ =
        (s1₁ - s1₂) * Real.cos ang₁ + s1₂ * (Real.cos ang₁ - Real.cos ang₂) := by ring
    rw [hsplit]
    have h1 : |(s1₁ - s1₂) * Real.cos ang₁| ≤ |s1₁ - s1₂| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have h2 : |s1₂ * (Real.cos ang₁ - Real.cos ang₂)| ≤
        2 * D ^ ((1 : ℝ) / 3) * (8 * |v₁ - v₂| + 4 * |u₁ - u₂|) := by
      rw [abs_mul, abs_of_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos eps0_pos _))]
      exact mul_le_mul hs1_le (le_trans (Real.abs_cos_sub_cos_le _ _) hang_diff) (abs_nonneg _) (by positivity)
    have htri := abs_add_le ((s1₁ - s1₂) * Real.cos ang₁) (s1₂ * (Real.cos ang₁ - Real.cos ang₂))
    have hnn1 : 0 ≤ D ^ ((1 : ℝ) / 3) * (|N₁ - N₂| / D) := by positivity
    have hnn2 : 0 ≤ D ^ ((1 : ℝ) / 3) * |u₁ - u₂| := by positivity
    have hnn3 : 0 ≤ D ^ ((1 : ℝ) / 3) * |v₁ - v₂| := by positivity
    linarith
  have hsin_diff : |s1₁ * Real.sin ang₁ - s1₂ * Real.sin ang₂| ≤
      16 * D ^ ((1 : ℝ) / 3) * (|N₁ - N₂| / D + |u₁ - u₂| + |v₁ - v₂|) := by
    have hsplit : s1₁ * Real.sin ang₁ - s1₂ * Real.sin ang₂ =
        (s1₁ - s1₂) * Real.sin ang₁ + s1₂ * (Real.sin ang₁ - Real.sin ang₂) := by ring
    rw [hsplit]
    have h1 : |(s1₁ - s1₂) * Real.sin ang₁| ≤ |s1₁ - s1₂| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have h2 : |s1₂ * (Real.sin ang₁ - Real.sin ang₂)| ≤
        2 * D ^ ((1 : ℝ) / 3) * (8 * |v₁ - v₂| + 4 * |u₁ - u₂|) := by
      rw [abs_mul, abs_of_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos eps0_pos _))]
      exact mul_le_mul hs1_le (le_trans (Real.abs_sin_sub_sin_le _ _) hang_diff) (abs_nonneg _) (by positivity)
    have htri := abs_add_le ((s1₁ - s1₂) * Real.sin ang₁) (s1₂ * (Real.sin ang₁ - Real.sin ang₂))
    have hnn1 : 0 ≤ D ^ ((1 : ℝ) / 3) * (|N₁ - N₂| / D) := by positivity
    have hnn2 : 0 ≤ D ^ ((1 : ℝ) / 3) * |u₁ - u₂| := by positivity
    have hnn3 : 0 ≤ D ^ ((1 : ℝ) / 3) * |v₁ - v₂| := by positivity
    linarith
  set E := D ^ ((1 : ℝ) / 3) * (|N₁ - N₂| / D + |u₁ - u₂| + |v₁ - v₂|)
  have hE_nn : 0 ≤ E := by positivity
  have hs0_E : |s0₁ - s0₂| ≤ 16 * E := by
    have hnn3 : 0 ≤ D ^ ((1 : ℝ) / 3) * |v₁ - v₂| := by positivity
    dsimp only [E]; linarith
  have hsq3_le2 : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_iff]; norm_num
  have hc3_ge1 : (1 : ℝ) ≤ 3 * cbrt2 := by linarith [cbrt2_gt]
  have hc3sq_ge1 : (1 : ℝ) ≤ 3 * cbrt2 ^ 2 := by linarith [cbrt2_sq_gt]
  dsimp only [minkowskiInv]
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hnum : |(s0₁ + 2 * (s1₁ * Real.cos ang₁)) - (s0₂ + 2 * (s1₂ * Real.cos ang₂))| ≤ 48 * E := by
      rw [show (s0₁ + 2 * (s1₁ * Real.cos ang₁)) - (s0₂ + 2 * (s1₂ * Real.cos ang₂)) =
        (s0₁ - s0₂) + 2 * (s1₁ * Real.cos ang₁ - s1₂ * Real.cos ang₂) by ring]
      have htri := abs_add_le (s0₁ - s0₂) (2 * (s1₁ * Real.cos ang₁ - s1₂ * Real.cos ang₂))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith
    linarith
  · rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < 3 * cbrt2 by have := cbrt2_pos; positivity)]
    have hnum : |(s0₁ - s1₁ * Real.cos ang₁ + Real.sqrt 3 * (s1₁ * Real.sin ang₁)) -
        (s0₂ - s1₂ * Real.cos ang₂ + Real.sqrt 3 * (s1₂ * Real.sin ang₂))| ≤ 64 * E := by
      rw [show (s0₁ - s1₁ * Real.cos ang₁ + Real.sqrt 3 * (s1₁ * Real.sin ang₁)) -
          (s0₂ - s1₂ * Real.cos ang₂ + Real.sqrt 3 * (s1₂ * Real.sin ang₂)) =
          ((s0₁ - s0₂) - (s1₁ * Real.cos ang₁ - s1₂ * Real.cos ang₂)) +
          Real.sqrt 3 * (s1₁ * Real.sin ang₁ - s1₂ * Real.sin ang₂) by ring]
      have htri1 := abs_add_le ((s0₁ - s0₂) - (s1₁ * Real.cos ang₁ - s1₂ * Real.cos ang₂))
        (Real.sqrt 3 * (s1₁ * Real.sin ang₁ - s1₂ * Real.sin ang₂))
      have htri2 := abs_sub (s0₁ - s0₂) (s1₁ * Real.cos ang₁ - s1₂ * Real.cos ang₂)
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)] at htri1
      have h3 := mul_le_mul hsq3_le2 hsin_diff (abs_nonneg _) (by norm_num)
      linarith
    calc |(s0₁ - s1₁ * Real.cos ang₁ + Real.sqrt 3 * (s1₁ * Real.sin ang₁)) -
            (s0₂ - s1₂ * Real.cos ang₂ + Real.sqrt 3 * (s1₂ * Real.sin ang₂))| / (3 * cbrt2)
        ≤ 64 * E / (3 * cbrt2) := div_le_div_of_nonneg_right hnum (by have := cbrt2_pos; positivity)
      _ ≤ 64 * E := div_le_self (by positivity) hc3_ge1
      _ ≤ 200 * E := by linarith
      _ = 200 * D ^ ((1 : ℝ) / 3) * (|N₁ - N₂| / D + |u₁ - u₂| + |v₁ - v₂|) := by dsimp only [E]; ring
  · rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < 3 * cbrt2 ^ 2 by have := cbrt2_pos; positivity)]
    have hnum : |(s0₁ - s1₁ * Real.cos ang₁ - Real.sqrt 3 * (s1₁ * Real.sin ang₁)) -
        (s0₂ - s1₂ * Real.cos ang₂ - Real.sqrt 3 * (s1₂ * Real.sin ang₂))| ≤ 64 * E := by
      rw [show (s0₁ - s1₁ * Real.cos ang₁ - Real.sqrt 3 * (s1₁ * Real.sin ang₁)) -
          (s0₂ - s1₂ * Real.cos ang₂ - Real.sqrt 3 * (s1₂ * Real.sin ang₂)) =
          ((s0₁ - s0₂) - (s1₁ * Real.cos ang₁ - s1₂ * Real.cos ang₂)) -
          Real.sqrt 3 * (s1₁ * Real.sin ang₁ - s1₂ * Real.sin ang₂) by ring]
      have htri1 := abs_sub ((s0₁ - s0₂) - (s1₁ * Real.cos ang₁ - s1₂ * Real.cos ang₂))
        (Real.sqrt 3 * (s1₁ * Real.sin ang₁ - s1₂ * Real.sin ang₂))
      have htri2 := abs_sub (s0₁ - s0₂) (s1₁ * Real.cos ang₁ - s1₂ * Real.cos ang₂)
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)] at htri1
      have h3 := mul_le_mul hsq3_le2 hsin_diff (abs_nonneg _) (by norm_num)
      linarith
    calc |(s0₁ - s1₁ * Real.cos ang₁ - Real.sqrt 3 * (s1₁ * Real.sin ang₁)) -
            (s0₂ - s1₂ * Real.cos ang₂ - Real.sqrt 3 * (s1₂ * Real.sin ang₂))| / (3 * cbrt2 ^ 2)
        ≤ 64 * E / (3 * cbrt2 ^ 2) := div_le_div_of_nonneg_right hnum (by have := cbrt2_pos; positivity)
      _ ≤ 64 * E := div_le_self (by positivity) hc3sq_ge1
      _ ≤ 200 * E := by linarith
      _ = 200 * D ^ ((1 : ℝ) / 3) * (|N₁ - N₂| / D + |u₁ - u₂| + |v₁ - v₂|) := by dsimp only [E]; ring

/-- Coordinate-size equivalence for elements in `inFundDomain`:
    `(1/4) * N^(1/3) <= vec3InfNorm (cubicToVec3 z) <= 4 * N^(1/3)`. -/
lemma vec3InfNorm_bounds_of_inFundDomain {z : CubicInt} (hz : inFundDomain z) :
    (1 / 4 : ℝ) * (z.norm : ℝ) ^ ((1 : ℝ) / 3) ≤ (vec3InfNorm (cubicToVec3 z) : ℝ) ∧
    (vec3InfNorm (cubicToVec3 z) : ℝ) ≤ 4 * (z.norm : ℝ) ^ ((1 : ℝ) / 3) := by
  have hNpos : (0 : ℝ) < (z.norm : ℝ) := by exact_mod_cast norm_pos_of_inFundDomain hz
  have hN13_pos : 0 < (z.norm : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hNpos _
  have hu := torusU_mem_Ico_of_inFundDomain hz
  have hs0 := sigma0_eq_of_inFundDomain hz
  have hs1 := norm_sigma1_eq_of_inFundDomain hz
  have heps_ge1 : (1 : ℝ) ≤ eps0 ^ torusU z := Real.one_le_rpow eps0_gt_one.le hu.1
  have heps_le4 : eps0 ^ torusU z ≤ 4 := by
    calc eps0 ^ torusU z ≤ eps0 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le eps0_gt_one.le hu.2.le
      _ = eps0 := Real.rpow_one _
      _ ≤ 4 := by linarith [eps0_lt]
  have heps_neg_le1 : eps0 ^ (-(torusU z) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos eps0_gt_one.le (by linarith)
  have hs0_ge : (z.norm : ℝ) ^ ((1 : ℝ) / 3) ≤ sigmaReal z := by
    rw [hs0]; exact le_mul_of_one_le_right hN13_pos.le heps_ge1
  have hs0_le : sigmaReal z ≤ 4 * (z.norm : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [hs0]; calc _ ≤ (z.norm : ℝ) ^ ((1 : ℝ) / 3) * 4 := mul_le_mul_of_nonneg_left heps_le4 hN13_pos.le
      _ = 4 * (z.norm : ℝ) ^ ((1 : ℝ) / 3) := by ring
  have hs1_le : ‖sigma1 z‖ ≤ (z.norm : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [hs1]; exact mul_le_of_le_one_right hN13_pos.le heps_neg_le1
  have hinf_eq : (vec3InfNorm (cubicToVec3 z) : ℝ) =
      max (|(z.a : ℝ)|) (max (|(z.b : ℝ)|) (|(z.c : ℝ)|)) := by
    unfold vec3InfNorm cubicToVec3
    simp only [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
  constructor
  · -- Lower bound: `sigmaReal z <= 4 * vec3InfNorm z`.
    have hle : sigmaReal z ≤ 4 * (vec3InfNorm (cubicToVec3 z) : ℝ) := by
      rw [sigma0_apply, hinf_eq]
      set M := max (|(z.a : ℝ)|) (max (|(z.b : ℝ)|) (|(z.c : ℝ)|))
      have haM : (z.a : ℝ) ≤ M := le_trans (le_abs_self _) (le_max_left _ _)
      have hbM : (z.b : ℝ) ≤ M := le_trans (le_abs_self _) (le_trans (le_max_left _ _) (le_max_right _ _))
      have hcM : (z.c : ℝ) ≤ M := le_trans (le_abs_self _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
      have h1 : (z.b : ℝ) * cbrt2 ≤ M * (63 / 50) :=
        mul_le_mul hbM cbrt2_lt.le cbrt2_pos.le hM0
      have h2 : (z.c : ℝ) * cbrt2 ^ 2 ≤ M * (3969 / 2500) :=
        mul_le_mul hcM cbrt2_sq_lt.le (sq_nonneg _) hM0
      linarith
    linarith
  · -- Upper bound from explicit inverse formula.
    rw [hinf_eq]
    have hre_le : |sigma1Re z| ≤ (z.norm : ℝ) ^ ((1 : ℝ) / 3) := (abs_re_le_norm z).trans hs1_le
    have him_le : |sigma1Im z| ≤ (z.norm : ℝ) ^ ((1 : ℝ) / 3) := (abs_im_le_norm z).trans hs1_le
    have hsq3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have ha_eq : (z.a : ℝ) = (sigmaReal z + 2 * sigma1Re z) / 3 := by simp [sigma0_apply, sigma1Re]; ring
    have hb_eq : (z.b : ℝ) = (sigmaReal z - sigma1Re z + Real.sqrt 3 * sigma1Im z) / (3 * cbrt2) := by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hc2 : 3 * cbrt2 ≠ 0 := by have := cbrt2_pos; positivity
      rw [eq_div_iff hc2]; simp only [sigma0_apply, sigma1Re, sigma1Im]
      linear_combination -((1 / 2 : ℝ) * ((z.b : ℝ) * cbrt2 - (z.c : ℝ) * cbrt2 ^ 2)) * hsq
    have hc_eq : (z.c : ℝ) = (sigmaReal z - sigma1Re z - Real.sqrt 3 * sigma1Im z) / (3 * cbrt2 ^ 2) := by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hc2 : 3 * cbrt2 ^ 2 ≠ 0 := by have := cbrt2_pos; positivity
      rw [eq_div_iff hc2]; simp only [sigma0_apply, sigma1Re, sigma1Im]
      linear_combination ((1 / 2 : ℝ) * ((z.b : ℝ) * cbrt2 - (z.c : ℝ) * cbrt2 ^ 2)) * hsq
    refine max_le ?_ (max_le ?_ ?_)
    · rw [ha_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have htri := abs_add_le (sigmaReal z) (2 * sigma1Re z)
      rw [abs_of_pos hz.1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith
    · rw [hb_eq, abs_div, abs_of_pos (show (0 : ℝ) < 3 * cbrt2 by have := cbrt2_pos; positivity)]
      have htri := (abs_add_le (sigmaReal z - sigma1Re z) (Real.sqrt 3 * sigma1Im z)).trans
        (add_le_add (abs_sub (sigmaReal z) (sigma1Re z)) le_rfl)
      rw [abs_of_pos hz.1, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)] at htri
      have hmul : Real.sqrt 3 * |sigma1Im z| ≤ 2 * (z.norm : ℝ) ^ ((1 : ℝ) / 3) :=
        mul_le_mul hsq3 him_le (abs_nonneg _) (by norm_num)
      have hden : (3 : ℝ) ≤ 3 * cbrt2 := by linarith [cbrt2_gt]
      calc |sigmaReal z - sigma1Re z + Real.sqrt 3 * sigma1Im z| / (3 * cbrt2)
          ≤ (7 * (z.norm : ℝ) ^ ((1 : ℝ) / 3)) / (3 * cbrt2) :=
            div_le_div_of_nonneg_right (by linarith) (by have := cbrt2_pos; positivity)
        _ ≤ (7 * (z.norm : ℝ) ^ ((1 : ℝ) / 3)) / 3 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
        _ ≤ 4 * (z.norm : ℝ) ^ ((1 : ℝ) / 3) := by linarith
    · rw [hc_eq, abs_div, abs_of_pos (show (0 : ℝ) < 3 * cbrt2 ^ 2 by have := cbrt2_pos; positivity)]
      have htri := (abs_sub (sigmaReal z - sigma1Re z) (Real.sqrt 3 * sigma1Im z)).trans
        (add_le_add (abs_sub (sigmaReal z) (sigma1Re z)) le_rfl)
      rw [abs_of_pos hz.1, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)] at htri
      have hmul : Real.sqrt 3 * |sigma1Im z| ≤ 2 * (z.norm : ℝ) ^ ((1 : ℝ) / 3) :=
        mul_le_mul hsq3 him_le (abs_nonneg _) (by norm_num)
      have hden : (3 : ℝ) ≤ 3 * cbrt2 ^ 2 := by linarith [cbrt2_sq_gt]
      calc |sigmaReal z - sigma1Re z - Real.sqrt 3 * sigma1Im z| / (3 * cbrt2 ^ 2)
          ≤ (7 * (z.norm : ℝ) ^ ((1 : ℝ) / 3)) / (3 * cbrt2 ^ 2) :=
            div_le_div_of_nonneg_right (by linarith) (by have := cbrt2_pos; positivity)
        _ ≤ (7 * (z.norm : ℝ) ^ ((1 : ℝ) / 3)) / 3 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
        _ ≤ 4 * (z.norm : ℝ) ^ ((1 : ℝ) / 3) := by linarith

/-! ## Section 2: Torus Shift & Congruence Transformation under `canonRep (α₀ * π₁)` -/

lemma torusU_mul {x y : CubicInt} (hx : x ≠ 0) (hy : y ≠ 0) :
    torusU (x * y) = torusU x + torusU y := by
  unfold torusU
  have hx0 : sigmaReal x ≠ 0 := sigma0_ne_zero_of_ne_zero hx
  have hy0 : sigmaReal y ≠ 0 := sigma0_ne_zero_of_ne_zero hy
  have hx1 : 0 < sigma1NormSq x := sigma1NormSq_pos_of_ne_zero hx
  have hy1 : 0 < sigma1NormSq y := sigma1NormSq_pos_of_ne_zero hy
  rw [map_mul, mul_pow, sigma1NormSq_mul, mul_div_mul_comm,
    Real.log_mul (div_pos (sq_pos_of_ne_zero hx0) hx1).ne' (div_pos (sq_pos_of_ne_zero hy0) hy1).ne']
  ring

lemma torusU_mul_fundUnitZPow {x : CubicInt} (hx : x ≠ 0) (n : ℤ) :
    torusU (x * fundUnitZPow n) = torusU x + (n : ℝ) := by
  have hfu_ne : fundUnitZPow n ≠ 0 := (isUnit_fundUnitZPow n).ne_zero
  rw [torusU_mul hx hfu_ne]
  congr 1
  unfold torusU
  rw [sigma0_fundUnitZPow, sigma1NormSq_fundUnitZPow]
  have heq : (eps0 ^ n) ^ 2 / eps0 ^ (-n) = eps0 ^ (3 * n) := by
    rw [← zpow_natCast (eps0 ^ n) 2, ← zpow_mul, ← zpow_sub₀ eps0_pos.ne']
    congr 1; ring
  rw [heq, ← Real.rpow_intCast eps0 (3 * n), Real.log_rpow eps0_pos]
  push_cast
  have hlog : Real.log eps0 ≠ 0 := log_eps0_pos.ne'
  field_simp [hlog]

lemma exists_int_torusV_mul {x y : CubicInt} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ m : ℤ, torusV (x * y) = torusV x + torusV y + (m : ℝ) := by
  have hsx : sigma1 x ≠ 0 := sigma1_ne_zero_of_ne_zero hx
  have hsy : sigma1 y ≠ 0 := sigma1_ne_zero_of_ne_zero hy
  have harg : ∃ m : ℤ, (sigma1 (x * y)).arg = (sigma1 x).arg + (sigma1 y).arg + (m : ℝ) * (2 * Real.pi) := by
    rw [map_mul]
    have hmul := Complex.arg_mul_coe_angle hsx hsy
    have hdiff := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hmul
    rcases hdiff with ⟨m, hm⟩
    exact ⟨m, by dsimp only at hm; linarith⟩
  rcases harg with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  unfold torusV
  rw [hm, torusU_mul hx hy]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hpi]; ring

lemma exists_int_torusV_mul_fundUnitZPow {x : CubicInt} (hx : x ≠ 0) (n : ℤ) :
    ∃ m : ℤ, torusV (x * fundUnitZPow n) = torusV x + (m : ℝ) := by
  have hfu_ne : fundUnitZPow n ≠ 0 := (isUnit_fundUnitZPow n).ne_zero
  obtain ⟨m1, hm1⟩ := exists_int_torusV_mul hx hfu_ne
  have hfu_v : ∃ m2 : ℤ, torusV (fundUnitZPow n) = (m2 : ℝ) := by
    have hinv : sigma1 CubicInt.fundUnitInv = (sigma1 CubicInt.fundUnit)⁻¹ := by
      have hprod : CubicInt.fundUnit * CubicInt.fundUnitInv = 1 := CubicInt.fundUnit_mul_inv
      have hmap := congrArg sigma1 hprod
      rw [map_mul, map_one] at hmap
      exact eq_inv_of_mul_eq_one_right hmap
    have h1 : sigma1 (fundUnitZPow n) = (sigma1 CubicInt.fundUnit) ^ n := by
      cases n with
      | ofNat k =>
        change sigma1 (CubicInt.fundUnit ^ k) = (sigma1 CubicInt.fundUnit) ^ (k : ℤ)
        rw [map_pow, zpow_natCast]
      | negSucc k =>
        rw [fundUnitZPow_negSucc, map_pow, hinv, zpow_negSucc, inv_pow]
    have harg : ∃ m2 : ℤ, (sigma1 (fundUnitZPow n)).arg = (n : ℝ) * phi0 + (m2 : ℝ) * (2 * Real.pi) := by
      rw [h1]
      have hang : (((sigma1 CubicInt.fundUnit) ^ n).arg : Real.Angle) =
          (((n : ℝ) * phi0 : ℝ) : Real.Angle) := by
        have hstep : ∀ k0 : ℤ, (((sigma1 CubicInt.fundUnit) ^ k0).arg : Real.Angle) =
            k0 • ((sigma1 CubicInt.fundUnit).arg : Real.Angle) := by
          intro k0
          induction k0 using Int.induction_on with
          | zero => simp
          | succ k ih =>
            rw [zpow_add_one₀ sigma1_fundUnit_ne_zero,
              Complex.arg_mul_coe_angle (zpow_ne_zero _ sigma1_fundUnit_ne_zero) sigma1_fundUnit_ne_zero,
              ih, add_zsmul, one_zsmul]
          | pred k ih =>
            rw [zpow_sub_one₀ sigma1_fundUnit_ne_zero,
              Complex.arg_mul_coe_angle (zpow_ne_zero _ sigma1_fundUnit_ne_zero) (inv_ne_zero sigma1_fundUnit_ne_zero),
              ih, Complex.arg_inv_coe_angle, sub_zsmul, one_zsmul]
        rw [hstep n]; unfold phi0; rw [← Real.Angle.coe_zsmul, zsmul_eq_mul]
      have hdiff := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
      rcases hdiff with ⟨m2, hm2⟩
      exact ⟨m2, by linarith⟩
    rcases harg with ⟨m2, hm2⟩
    have hu_fu : torusU (fundUnitZPow n) = (n : ℝ) := by
      have h := torusU_mul_fundUnitZPow (x := 1) one_ne_zero n
      rw [one_mul] at h
      have hu1 : torusU 1 = 0 := by unfold torusU; simp
      linarith
    refine ⟨m2, ?_⟩
    unfold torusV
    rw [hm2, hu_fu]
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hpi]; ring
  rcases hfu_v with ⟨m2, hm2⟩
  refine ⟨m1 + m2, ?_⟩
  push_cast; linarith

/-- Exact torus-coordinate transformation for `canonRep (α₀ * π₁)` with `α₀, π₁ ∈ inFundDomain`:
    there are only two unit-reduction branches (`torusU α₀ + torusU π₁ < 1` or `≥ 1`), and
    `torusV` shifts purely additively modulo `1`. -/
theorem torus_shift_canonRep_mul {α₀ π₁ : CubicInt} (hα : inFundDomain α₀) (hπ : inFundDomain π₁) :
    (torusU α₀ + torusU π₁ < 1 →
      canonRep (α₀ * π₁) = α₀ * π₁ ∧
      torusU (canonRep (α₀ * π₁)) = torusU α₀ + torusU π₁ ∧
      ∃ m : ℤ, torusV (canonRep (α₀ * π₁)) = torusV α₀ + torusV π₁ + (m : ℝ)) ∧
    (1 ≤ torusU α₀ + torusU π₁ →
      canonRep (α₀ * π₁) = α₀ * π₁ * fundUnitZPow (-1) ∧
      torusU (canonRep (α₀ * π₁)) = torusU α₀ + torusU π₁ - 1 ∧
      ∃ m : ℤ, torusV (canonRep (α₀ * π₁)) = torusV α₀ + torusV π₁ + (m : ℝ)) := by
  have hα_ne : α₀ ≠ 0 := ne_zero_of_inFundDomain hα
  have hπ_ne : π₁ ≠ 0 := ne_zero_of_inFundDomain hπ
  have hmul_ne : α₀ * π₁ ≠ 0 := mul_ne_zero hα_ne hπ_ne
  have huα := torusU_mem_Ico_of_inFundDomain hα
  have huπ := torusU_mem_Ico_of_inFundDomain hπ
  have hu_mul : torusU (α₀ * π₁) = torusU α₀ + torusU π₁ := torusU_mul hα_ne hπ_ne
  have hdom_of_u : ∀ z : CubicInt, 0 < sigmaReal z → 0 ≤ torusU z → torusU z < 1 → inFundDomain z := by
    intro z hz0 hu0 hu1
    have hne : z ≠ 0 := fun h => by rw [h, map_zero] at hz0; linarith
    have hs1 : 0 < sigma1NormSq z := sigma1NormSq_pos_of_ne_zero hne
    have h3log : 0 < 3 * Real.log eps0 := by linarith [log_eps0_pos]
    unfold torusU at hu0 hu1
    have hlog0 : 0 ≤ Real.log ((sigmaReal z) ^ 2 / sigma1NormSq z) :=
      (div_nonneg_iff.mp hu0).elim And.left fun h => absurd h3log (not_lt.mpr h.2)
    have hlog1 : Real.log ((sigmaReal z) ^ 2 / sigma1NormSq z) < 3 * Real.log eps0 := (div_lt_one h3log).mp hu1
    have hrat_pos : 0 < (sigmaReal z) ^ 2 / sigma1NormSq z := div_pos (sq_pos_of_pos hz0) hs1
    have hrat1 : 1 ≤ (sigmaReal z) ^ 2 / sigma1NormSq z := by
      have := Real.exp_le_exp.mpr hlog0
      rwa [Real.exp_zero, Real.exp_log hrat_pos] at this
    have hrat2 : (sigmaReal z) ^ 2 / sigma1NormSq z < eps0 ^ 3 := by
      have h1 := Real.exp_lt_exp.mpr hlog1
      rw [Real.exp_log hrat_pos] at h1
      have h2 : Real.exp (3 * Real.log eps0) = eps0 ^ 3 := by
        rw [show (3 : ℝ) * Real.log eps0 = ((3 : ℕ) : ℝ) * Real.log eps0 by norm_num,
          mul_comm, ← Real.rpow_def_of_pos eps0_pos, Real.rpow_natCast]
      linarith
    exact ⟨hz0, (one_le_div hs1).mp hrat1, (div_lt_iff₀ hs1).mp hrat2⟩
  constructor
  · intro hlt
    have hdom : inFundDomain (α₀ * π₁) :=
      hdom_of_u (α₀ * π₁) (by rw [map_mul]; exact mul_pos hα.1 hπ.1) (by linarith) (by linarith)
    have hcr : canonRep (α₀ * π₁) = α₀ * π₁ := canonRep_eq_self_of_inFundDomain hdom
    refine ⟨hcr, by rw [hcr, hu_mul], ?_⟩
    rw [hcr]; exact exists_int_torusV_mul hα_ne hπ_ne
  · intro hge
    set w := α₀ * π₁ * fundUnitZPow (-1)
    have hw0 : 0 < sigmaReal w := by
      dsimp only [w]; rw [map_mul, map_mul, sigma0_fundUnitZPow]
      exact mul_pos (mul_pos hα.1 hπ.1) (zpow_pos eps0_pos (-1))
    have hwu : torusU w = torusU α₀ + torusU π₁ - 1 := by
      dsimp only [w]; rw [torusU_mul_fundUnitZPow hmul_ne (-1), hu_mul]; push_cast; ring
    have hdom : inFundDomain w := hdom_of_u w hw0 (by linarith) (by linarith)
    have hass : Associated w (α₀ * π₁) :=
      Associated.symm ⟨(isUnit_fundUnitZPow (-1)).unit, rfl⟩
    have hcr : canonRep (α₀ * π₁) = w := by
      have h1 := canonRep_eq_of_associated hass
      rw [canonRep_eq_self_of_inFundDomain hdom] at h1
      exact h1.symm
    refine ⟨hcr, by rw [hcr, hwu], ?_⟩
    obtain ⟨m1, hm1⟩ := exists_int_torusV_mul_fundUnitZPow hmul_ne (-1)
    obtain ⟨m2, hm2⟩ := exists_int_torusV_mul hα_ne hπ_ne
    refine ⟨m1 + m2, ?_⟩
    rw [hcr]; dsimp only [w]; push_cast; linarith

/-- Explicit norm-adjugate in `ℤ[∛2]`: `z * cubicNormAdj z = ⟨z.norm, 0, 0⟩`. -/
def cubicNormAdj (z : CubicInt) : CubicInt :=
  ⟨z.a ^ 2 - 2 * z.b * z.c, 2 * z.c ^ 2 - z.a * z.b, z.b ^ 2 - z.a * z.c⟩

lemma mul_cubicNormAdj (z : CubicInt) : z * cubicNormAdj z = ⟨z.norm, 0, 0⟩ := by
  apply CubicInt.ext <;> simp [cubicNormAdj, CubicInt.norm] <;> ring

/-- Multiplication by any `α` with `Coprime α.norm.natAbs M` induces an exact shift of
    congruence classes `cubicCongr M (α * z) r ↔ cubicCongr M z r'` on `cubicUnitResidues M`. -/
theorem cubicCongr_mul_unit_exists {M : ℕ} (hM : 1 ≤ M) {α : CubicInt}
    (hcop : Nat.Coprime α.norm.natAbs M) {r : CubicInt} (hr : r ∈ cubicUnitResidues M) :
    ∃ r' ∈ cubicUnitResidues M, ∀ z : CubicInt,
      cubicCongr M (α * z) r ↔ cubicCongr M z r' := by
  have hbez := Nat.gcd_eq_gcd_ab α.norm.natAbs M
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  set sgn : ℤ := if 0 ≤ α.norm then 1 else -1
  have hsgn : α.norm * sgn = (α.norm.natAbs : ℤ) := by
    dsimp only [sgn]; split_ifs with h
    · rw [mul_one, Int.natAbs_of_nonneg h]
    · have hlt : α.norm < 0 := not_le.mp h
      have hneg : (α.norm.natAbs : ℤ) = -α.norm := by
        have := Int.ofNat_natAbs_of_nonpos hlt.le; exact this
      linarith
  set u : ℤ := sgn * Nat.gcdA α.norm.natAbs M
  have hu_mod : (M : ℤ) ∣ α.norm * u - 1 := by
    refine ⟨-Nat.gcdB α.norm.natAbs M, ?_⟩
    have h1 : α.norm * u = (α.norm.natAbs : ℤ) * Nat.gcdA α.norm.natAbs M := by
      dsimp only [u]; rw [← mul_assoc, hsgn]
    rw [h1]; linarith
  set α_inv : CubicInt := ⟨u, 0, 0⟩ * cubicNormAdj α
  have hinv_congr : cubicCongr M (α * α_inv) 1 := by
    have hprod : α * α_inv = ⟨u, 0, 0⟩ * ⟨α.norm, 0, 0⟩ := by
      dsimp only [α_inv]; rw [mul_left_comm, mul_cubicNormAdj]
    rw [hprod]
    refine ⟨?_, ?_, ?_⟩
    · simp only [CubicInt.mul_a, CubicInt.one_a]; ring_nf; simpa [sub_eq_add_neg, add_comm, mul_comm] using hu_mod
    · simp only [CubicInt.mul_b, CubicInt.one_b]; norm_num
    · simp only [CubicInt.mul_c, CubicInt.one_c]; norm_num
  have hcongr_mul : ∀ {x y w : CubicInt}, cubicCongr M x y → cubicCongr M (w * x) (w * y) := by
    intro x y w ⟨ha, hb, hc⟩
    rcases ha with ⟨ka, hka⟩; rcases hb with ⟨kb, hkb⟩; rcases hc with ⟨kc, hkc⟩
    refine ⟨⟨w.a * ka + 2 * w.b * kc + 2 * w.c * kb, ?_⟩,
            ⟨w.a * kb + w.b * ka + 2 * w.c * kc, ?_⟩,
            ⟨w.a * kc + w.b * kb + w.c * ka, ?_⟩⟩
    · simp only [CubicInt.mul_a]; linear_combination w.a * hka + 2 * w.b * hkc + 2 * w.c * hkb
    · simp only [CubicInt.mul_b]; linear_combination w.a * hkb + w.b * hka + 2 * w.c * hkc
    · simp only [CubicInt.mul_c]; linear_combination w.a * hkc + w.b * hkb + w.c * hka
  set r' : CubicInt := cubicMod M (α_inv * r)
  have hr'_congr : cubicCongr M (α_inv * r) r' := cubicCongr_cubicMod _
  have hαr'_congr : cubicCongr M (α * r') r := by
    have h1 : cubicCongr M (α * r') (α * (α_inv * r)) := hcongr_mul (cubicCongr_symm hr'_congr)
    have h2 : cubicCongr M (α * (α_inv * r)) (1 * r) := by
      rw [← mul_assoc]
      have hcomm := hcongr_mul (w := r) hinv_congr
      simpa [mul_comm] using hcomm
    simpa [one_mul] using cubicCongr_trans h1 h2
  have hr'_mem : r' ∈ cubicUnitResidues M := by
    refine Finset.mem_filter.mpr ⟨cubicMod_mem_cubicResidueFinset hM _, ?_⟩
    have hcop_r : Nat.Coprime r.norm.natAbs M := (Finset.mem_filter.mp hr).2
    have hcop_prod : Nat.Coprime (α * r').norm.natAbs M :=
      (coprime_norm_of_cubicCongr hαr'_congr).mpr hcop_r
    rw [CubicInt.norm_mul, Int.natAbs_mul] at hcop_prod
    exact (Nat.coprime_mul_iff_left.mp hcop_prod).2
  refine ⟨r', hr'_mem, fun z => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 : cubicCongr M (α_inv * (α * z)) (α_inv * r) := hcongr_mul h
    have h2 : cubicCongr M (α_inv * (α * z)) z := by
      rw [← mul_assoc, mul_comm α_inv α]
      have h3 := hcongr_mul (w := z) hinv_congr
      simpa [mul_comm] using h3
    exact cubicCongr_trans (cubicCongr_symm h2) (cubicCongr_trans h1 hr'_congr)
  · exact cubicCongr_trans (hcongr_mul h) hαr'_congr

/-! ## Section 3: Mertens Polynomial Lower Bound on `idealSurvivalProd` -/

/-- Local ideal survival product over primes `< z`. -/
def idealSurvivalProd (z : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range z).filter Nat.Prime, idealLocalSurvival p

lemma idealSurvivalProd_pos (z : ℕ) : 0 < idealSurvivalProd z :=
  Finset.prod_pos fun _ hp => idealLocalSurvival_pos (Finset.mem_filter.mp hp).2

/-- Polynomial-in-`log z` Mertens lower bound: there exists `c > 0` such that for all `z >= 3`,
    `c / (Real.log z)^(64 : ℝ) <= idealSurvivalProd z`. -/
theorem idealSurvivalProd_ge_inv_log_pow :
    ∃ c > 0, ∀ z : ℕ, 3 ≤ z → c / (Real.log (z : ℝ)) ^ (64 : ℝ) ≤ idealSurvivalProd z := by
  set c_small : ℝ := idealSurvivalProd 8
  have hc_small_pos : 0 < c_small := idealSurvivalProd_pos 8
  have hlog8_pos : 0 < Real.log (8 : ℝ) := Real.log_pos (by norm_num)
  have hlog3_ge1 : (1 : ℝ) ≤ Real.log (3 : ℝ) := by
    have h1 : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  refine ⟨c_small * Real.exp (-64 / Real.log 8),
    mul_pos hc_small_pos (Real.exp_pos _), ?_⟩
  intro z hz
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hlogz_ge1 : (1 : ℝ) ≤ Real.log (z : ℝ) :=
    le_trans hlog3_ge1 (Real.log_le_log (by norm_num) (by exact_mod_cast hz))
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith
  set L64 : ℝ := (Real.log (z : ℝ)) ^ (64 : ℝ)
  have hL64_ge1 : (1 : ℝ) ≤ L64 := Real.one_le_rpow hlogz_ge1 (by norm_num)
  have hL64_pos : 0 < L64 := by linarith
  by_cases hz8 : z ≤ 8
  · have hsub : (Finset.range z).filter Nat.Prime ⊆ (Finset.range 8).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.range_mono hz8)
    have hge_small : c_small ≤ idealSurvivalProd z := by
      unfold c_small idealSurvivalProd
      have hsplit := Finset.prod_sdiff hsub (f := idealLocalSurvival)
      rw [← hsplit]
      have hle1 : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∏ p ∈ S, idealLocalSurvival p ≤ 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => intros; simp
        | insert q s hqs ih =>
          intro hS
          have hq := hS q (Finset.mem_insert_self q s)
          have hq1 : idealLocalSurvival q ≤ 1 := by
            have := idealTypeIDensity_nonneg hq; unfold idealTypeIDensity at this; linarith
          have hs_nn : 0 ≤ ∏ p ∈ s, idealLocalSurvival p :=
            Finset.prod_nonneg fun p hp => (idealLocalSurvival_pos (hS p (Finset.mem_insert_of_mem hp))).le
          rw [Finset.prod_insert hqs]
          calc idealLocalSurvival q * ∏ p ∈ s, idealLocalSurvival p
              ≤ 1 * 1 := mul_le_mul hq1 (ih fun p hp => hS p (Finset.mem_insert_of_mem hp)) hs_nn zero_le_one
            _ = 1 := one_mul 1
      have hdiff_le1 := hle1 ((Finset.range 8).filter Nat.Prime \ (Finset.range z).filter Nat.Prime)
        (fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2)
      exact mul_le_of_le_one_left (idealSurvivalProd_pos z).le hdiff_le1
    have hexp_le1 : Real.exp (-64 / Real.log 8) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hlog8_pos.le)
    have h1 : c_small * Real.exp (-64 / Real.log 8) ≤ c_small :=
      mul_le_of_le_one_right hc_small_pos.le hexp_le1
    have h2 : c_small * Real.exp (-64 / Real.log 8) / L64 ≤ c_small * Real.exp (-64 / Real.log 8) :=
      div_le_self (mul_pos hc_small_pos (Real.exp_pos _)).le hL64_ge1
    exact le_trans (le_trans h2 h1) hge_small
  · push Not at hz8
    have hsub : (Finset.range 8).filter Nat.Prime ⊆ (Finset.range z).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.range_mono (by omega))
    set S_big := (Finset.range z).filter Nat.Prime \ (Finset.range 8).filter Nat.Prime
    have hsplit : idealSurvivalProd z = c_small * ∏ p ∈ S_big, idealLocalSurvival p := by
      dsimp only [idealSurvivalProd, c_small, S_big]
      rw [mul_comm, Finset.prod_sdiff hsub]
    rw [hsplit]
    have hpt : ∀ p ∈ S_big, Real.exp (-(8 : ℝ) / (p : ℝ)) ≤ idealLocalSurvival p := by
      intro p hp
      have hp_mem := Finset.mem_sdiff.mp hp
      have hpr := (Finset.mem_filter.mp hp_mem.1).2
      have hp8 : 8 ≤ p := by
        by_contra hlt; push Not at hlt
        exact hp_mem.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hpr⟩)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hd_le : idealTypeIDensity p ≤ 4 / (p : ℝ) := idealTypeIDensity_le_four_div hpr (by omega)
      have hsurv_ge : 1 - 4 / (p : ℝ) ≤ idealLocalSurvival p := by unfold idealTypeIDensity at hd_le; linarith
      set t : ℝ := 4 / (p : ℝ)
      have ht_le : t ≤ 1 / 2 := by
        dsimp only [t]; rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 2)]
        have : (8 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp8
        linarith
      have h1mt : Real.exp (-2 * t) ≤ 1 - t := by
        have hpos : 0 < 1 - t := by linarith
        have hexp_ge : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
        have hmul : 1 ≤ (1 - t) * Real.exp (2 * t) := by
          have hprod : 1 ≤ (1 - t) * (1 + 2 * t) := by
            have heq : (1 - t) * (1 + 2 * t) - 1 = t * (1 - 2 * t) := by ring
            have hnn : 0 ≤ t * (1 - 2 * t) := mul_nonneg (by positivity) (by linarith)
            linarith
          exact le_trans hprod (mul_le_mul_of_nonneg_left hexp_ge hpos.le)
        have hdiv := (div_le_iff₀ (Real.exp_pos (2 * t))).mpr (by linarith : 1 ≤ (1 - t) * Real.exp (2 * t))
        rwa [one_div, ← Real.exp_neg, ← neg_mul] at hdiv
      have heq : -(8 : ℝ) / (p : ℝ) = -2 * t := by dsimp only [t]; ring
      rw [heq]; linarith
    have hprod_ge : Real.exp (-(8 * ∑ p ∈ S_big, (1 : ℝ) / (p : ℝ))) ≤ ∏ p ∈ S_big, idealLocalSurvival p := by
      have h1 : Real.exp (-(8 * ∑ p ∈ S_big, (1 : ℝ) / (p : ℝ))) =
          ∏ p ∈ S_big, Real.exp (-(8 : ℝ) / (p : ℝ)) := by
        rw [← Real.exp_sum]
        congr 1; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [h1]
      have hple : ∀ U : Finset ℕ, (∀ p ∈ U, Real.exp (-(8 : ℝ) / (p : ℝ)) ≤ idealLocalSurvival p) →
          ∏ p ∈ U, Real.exp (-(8 : ℝ) / (p : ℝ)) ≤ ∏ p ∈ U, idealLocalSurvival p := by
        intro U
        induction U using Finset.induction_on with
        | empty => intros; simp
        | insert q s hqs ih =>
          intro hU
          rw [Finset.prod_insert hqs, Finset.prod_insert hqs]
          have hq := hU q (Finset.mem_insert_self q s)
          have hs := ih fun p hp => hU p (Finset.mem_insert_of_mem hp)
          have hnn1 : 0 ≤ ∏ p ∈ s, Real.exp (-(8 : ℝ) / (p : ℝ)) := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
          exact mul_le_mul hq hs hnn1 (le_trans (Real.exp_pos _).le hq)
      exact hple S_big hpt
    have hSbig_sub : S_big ⊆ (Finset.Icc 8 z).filter Nat.Prime := by
      intro p hp
      have hp_mem := Finset.mem_sdiff.mp hp
      have ⟨hpz, hpr⟩ := Finset.mem_filter.mp hp_mem.1
      have hp8 : 8 ≤ p := by
        by_contra hlt; push Not at hlt
        exact hp_mem.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hpr⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp8, (Finset.mem_range.mp hpz).le⟩, hpr⟩
    have hsum_le : ∑ p ∈ S_big, (1 : ℝ) / (p : ℝ) ≤
        8 * (Real.log (Real.log (z : ℝ) / Real.log 8) + 1 / Real.log 8) := by
      exact le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg hSbig_sub fun _ _ _ => by positivity)
        (by simpa using sum_inv_prime_Icc_le (U₁ := 8) (U₂ := z) (by norm_num) (by omega))
    have hexp_eval : Real.exp (-64 / Real.log 8) / L64 ≤
        Real.exp (-(8 * ∑ p ∈ S_big, (1 : ℝ) / (p : ℝ))) := by
      have hlog8_ge1 : (1 : ℝ) ≤ Real.log 8 := by
        have h3 : Real.exp 1 ≤ (8 : ℝ) := by linarith [Real.exp_one_lt_d9]
        have := Real.log_le_log (Real.exp_pos 1) h3
        rwa [Real.log_exp] at this
      have hlog_le : Real.log (Real.log (z : ℝ) / Real.log 8) ≤ Real.log (Real.log (z : ℝ)) :=
        Real.log_le_log (div_pos hlogz_pos hlog8_pos) (div_le_self hlogz_pos.le hlog8_ge1)
      have hpow_exp : L64 = Real.exp (64 * Real.log (Real.log (z : ℝ))) := by
        dsimp only [L64]
        rw [Real.rpow_def_of_pos hlogz_pos, mul_comm]
      rw [hpow_exp, ← Real.exp_sub]
      apply Real.exp_le_exp.mpr
      have h8 : 64 * (1 / Real.log 8) = 64 / Real.log 8 := by ring
      have hneg : -64 / Real.log 8 = -(64 / Real.log 8) := by ring
      linarith
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_trans hexp_eval hprod_ge) hc_small_pos.le

/-! ## Section 4: Trivial Axis-Aligned Face-Slab Lattice Count in `[-G, G]^3` -/

private lemma card_Icc_int_abs_sub_le (x ρ : ℝ) (hρ : 0 ≤ ρ) (G : ℕ) :
    (((Finset.Icc (-(G : ℤ)) (G : ℤ)).filter (fun k : ℤ => |(k : ℝ) - x| ≤ ρ)).card : ℝ) ≤
      2 * ρ + 2 := by
  set lo : ℤ := ⌈x - ρ⌉
  set hi : ℤ := ⌊x + ρ⌋
  have hsub : (Finset.Icc (-(G : ℤ)) (G : ℤ)).filter (fun k : ℤ => |(k : ℝ) - x| ≤ ρ) ⊆ Finset.Icc lo hi := by
    intro k hk
    have hkd := abs_le.mp (Finset.mem_filter.mp hk).2
    refine Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  have hcard : (((Finset.Icc (-(G : ℤ)) (G : ℤ)).filter (fun k : ℤ => |(k : ℝ) - x| ≤ ρ)).card : ℝ) ≤
      ((Finset.Icc lo hi).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  refine le_trans hcard ?_
  by_cases hle : lo ≤ hi
  · have hnat : ((Finset.Icc lo hi).card : ℤ) = hi + 1 - lo := by
      rw [Int.card_Icc]; omega
    have hR : ((Finset.Icc lo hi).card : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by exact_mod_cast hnat
    rw [hR]
    have hlo : x - ρ ≤ (lo : ℝ) := Int.le_ceil _
    have hhi : (hi : ℝ) ≤ x + ρ := Int.floor_le _
    linarith
  · have hemp : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty hle
    rw [hemp, Finset.card_empty, Nat.cast_zero]; linarith

/-- Any single axis-aligned slab `|coord - face| <= ρ` inside `[-G, G]^3` contains at most
    `(2 * ρ + 2) * (2 * G + 1)^2` integer lattice points (and the union of the 6 face slabs
    of any box `[x₁, x₂) × [y₁, y₂) × [z₁, z₂)` contains at most `6 * (2 * ρ + 2) * (2 * G + 1)^2`). -/
theorem card_box_six_face_slabs_le (G : ℕ) (x₁ x₂ y₁ y₂ z₁ z₂ ρ : ℝ) (hρ : 0 ≤ ρ)
    (S : Finset CubicInt) (hS : ∀ w ∈ S, vec3InfNorm (cubicToVec3 w) ≤ G)
    (hslab : ∀ w ∈ S,
      |(w.a : ℝ) - x₁| ≤ ρ ∨ |(w.a : ℝ) - x₂| ≤ ρ ∨
      |(w.b : ℝ) - y₁| ≤ ρ ∨ |(w.b : ℝ) - y₂| ≤ ρ ∨
      |(w.c : ℝ) - z₁| ≤ ρ ∨ |(w.c : ℝ) - z₂| ≤ ρ) :
    (S.card : ℝ) ≤ 6 * (2 * ρ + 2) * (2 * (G : ℝ) + 1) ^ 2 := by
  set I : Finset ℤ := Finset.Icc (-(G : ℤ)) (G : ℤ)
  have hI_card : (I.card : ℝ) = 2 * (G : ℝ) + 1 := by
    have hnat : (I.card : ℤ) = 2 * (G : ℤ) + 1 := by
      dsimp only [I]; rw [Int.card_Icc]; omega
    exact_mod_cast hnat
  have hmem_I : ∀ w ∈ S, w.a ∈ I ∧ w.b ∈ I ∧ w.c ∈ I := by
    intro w hw
    have hinf := hS w hw
    unfold vec3InfNorm cubicToVec3 at hinf
    have ha : w.a.natAbs ≤ G := le_trans (le_max_left _ _) hinf
    have hb : w.b.natAbs ≤ G := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hinf
    have hc : w.c.natAbs ≤ G := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hinf
    have habs : ∀ k : ℤ, k.natAbs ≤ G → k ∈ I := fun k hk =>
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact ⟨habs _ ha, habs _ hb, habs _ hc⟩
  have h1face : ∀ (proj : CubicInt → ℤ) (x : ℝ),
      (proj = CubicInt.a ∨ proj = CubicInt.b ∨ proj = CubicInt.c) →
      ((S.filter (fun w => |(proj w : ℝ) - x| ≤ ρ)).card : ℝ) ≤
        (2 * ρ + 2) * (2 * (G : ℝ) + 1) ^ 2 := by
    intro proj x hproj
    set Fx : Finset ℤ := I.filter (fun k : ℤ => |(k : ℝ) - x| ≤ ρ)
    have hcard_Fx : (Fx.card : ℝ) ≤ 2 * ρ + 2 := card_Icc_int_abs_sub_le x ρ hρ G
    rcases hproj with rfl | rfl | rfl
    · have hinj : (S.filter (fun w => |(w.a : ℝ) - x| ≤ ρ)).card ≤ ((Fx ×ˢ I) ×ˢ I).card := by
        refine Finset.card_le_card_of_injOn (fun w : CubicInt => ((w.a, w.b), w.c)) ?_ ?_
        · intro w hw
          have ⟨hwS, hwx⟩ := Finset.mem_filter.mp hw
          have ⟨ha, hb, hc⟩ := hmem_I w hwS
          exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha, hwx⟩, hb⟩, hc⟩
        · intro w₁ _ w₂ _ heq
          exact CubicInt.ext (congrArg (fun t : (ℤ × ℤ) × ℤ => t.1.1) heq)
            (congrArg (fun t : (ℤ × ℤ) × ℤ => t.1.2) heq) (congrArg Prod.snd heq)
      have hprod_card : (((Fx ×ˢ I) ×ˢ I).card : ℝ) = (Fx.card : ℝ) * (2 * (G : ℝ) + 1) ^ 2 := by
        simp only [Finset.card_product, Nat.cast_mul, hI_card]; ring
      exact le_trans (by exact_mod_cast hinj) (hprod_card ▸ mul_le_mul_of_nonneg_right hcard_Fx (sq_nonneg _))
    · have hinj : (S.filter (fun w => |(w.b : ℝ) - x| ≤ ρ)).card ≤ ((I ×ˢ Fx) ×ˢ I).card := by
        refine Finset.card_le_card_of_injOn (fun w : CubicInt => ((w.a, w.b), w.c)) ?_ ?_
        · intro w hw
          have ⟨hwS, hwx⟩ := Finset.mem_filter.mp hw
          have ⟨ha, hb, hc⟩ := hmem_I w hwS
          exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_filter.mpr ⟨hb, hwx⟩⟩, hc⟩
        · intro w₁ _ w₂ _ heq
          exact CubicInt.ext (congrArg (fun t : (ℤ × ℤ) × ℤ => t.1.1) heq)
            (congrArg (fun t : (ℤ × ℤ) × ℤ => t.1.2) heq) (congrArg Prod.snd heq)
      have hprod_card : (((I ×ˢ Fx) ×ˢ I).card : ℝ) = (Fx.card : ℝ) * (2 * (G : ℝ) + 1) ^ 2 := by
        simp only [Finset.card_product, Nat.cast_mul, hI_card]; ring
      exact le_trans (by exact_mod_cast hinj) (hprod_card ▸ mul_le_mul_of_nonneg_right hcard_Fx (sq_nonneg _))
    · have hinj : (S.filter (fun w => |(w.c : ℝ) - x| ≤ ρ)).card ≤ ((I ×ˢ I) ×ˢ Fx).card := by
        refine Finset.card_le_card_of_injOn (fun w : CubicInt => ((w.a, w.b), w.c)) ?_ ?_
        · intro w hw
          have ⟨hwS, hwx⟩ := Finset.mem_filter.mp hw
          have ⟨ha, hb, hc⟩ := hmem_I w hwS
          exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, Finset.mem_filter.mpr ⟨hc, hwx⟩⟩
        · intro w₁ _ w₂ _ heq
          exact CubicInt.ext (congrArg (fun t : (ℤ × ℤ) × ℤ => t.1.1) heq)
            (congrArg (fun t : (ℤ × ℤ) × ℤ => t.1.2) heq) (congrArg Prod.snd heq)
      have hprod_card : (((I ×ˢ I) ×ˢ Fx).card : ℝ) = (Fx.card : ℝ) * (2 * (G : ℝ) + 1) ^ 2 := by
        simp only [Finset.card_product, Nat.cast_mul, hI_card]; ring
      exact le_trans (by exact_mod_cast hinj) (hprod_card ▸ mul_le_mul_of_nonneg_right hcard_Fx (sq_nonneg _))
  set S1 := S.filter (fun w => |(w.a : ℝ) - x₁| ≤ ρ)
  set S2 := S.filter (fun w => |(w.a : ℝ) - x₂| ≤ ρ)
  set S3 := S.filter (fun w => |(w.b : ℝ) - y₁| ≤ ρ)
  set S4 := S.filter (fun w => |(w.b : ℝ) - y₂| ≤ ρ)
  set S5 := S.filter (fun w => |(w.c : ℝ) - z₁| ≤ ρ)
  set S6 := S.filter (fun w => |(w.c : ℝ) - z₂| ≤ ρ)
  have hcov : S ⊆ (((((S1 ∪ S2) ∪ S3) ∪ S4) ∪ S5) ∪ S6) := by
    intro w hw
    simp only [S1, S2, S3, S4, S5, S6, Finset.mem_union, Finset.mem_filter]
    rcases hslab w hw with h | h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hw, h⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hw, h⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hw, h⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨hw, h⟩))
    · exact Or.inl (Or.inr ⟨hw, h⟩)
    · exact Or.inr ⟨hw, h⟩
  have hcard_nat : S.card ≤ S1.card + S2.card + S3.card + S4.card + S5.card + S6.card := by
    calc S.card ≤ (((((S1 ∪ S2) ∪ S3) ∪ S4) ∪ S5) ∪ S6).card := Finset.card_le_card hcov
      _ ≤ ((((S1 ∪ S2) ∪ S3) ∪ S4) ∪ S5).card + S6.card := Finset.card_union_le _ _
      _ ≤ (((S1 ∪ S2) ∪ S3) ∪ S4).card + S5.card + S6.card := by linarith [Finset.card_union_le (((S1 ∪ S2) ∪ S3) ∪ S4) S5]
      _ ≤ ((S1 ∪ S2) ∪ S3).card + S4.card + S5.card + S6.card := by linarith [Finset.card_union_le ((S1 ∪ S2) ∪ S3) S4]
      _ ≤ (S1 ∪ S2).card + S3.card + S4.card + S5.card + S6.card := by linarith [Finset.card_union_le (S1 ∪ S2) S3]
      _ ≤ S1.card + S2.card + S3.card + S4.card + S5.card + S6.card := by linarith [Finset.card_union_le S1 S2]
  have hcard_R : (S.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) +
      (S4.card : ℝ) + (S5.card : ℝ) + (S6.card : ℝ) := by exact_mod_cast hcard_nat
  have b1 := h1face CubicInt.a x₁ (Or.inl rfl)
  have b2 := h1face CubicInt.a x₂ (Or.inl rfl)
  have b3 := h1face CubicInt.b y₁ (Or.inr (Or.inl rfl))
  have b4 := h1face CubicInt.b y₂ (Or.inr (Or.inl rfl))
  have b5 := h1face CubicInt.c z₁ (Or.inr (Or.inr rfl))
  have b6 := h1face CubicInt.c z₂ (Or.inr (Or.inr rfl))
  linarith

end

end HeathBrown2001

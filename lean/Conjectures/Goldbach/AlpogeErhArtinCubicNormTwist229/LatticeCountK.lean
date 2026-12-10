import Mathlib
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.CubicField229
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.NormSurjective
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.ConeLatticeBound

namespace AlpogeCubic229

open scoped BigOperators Classical

noncomputable section

/-! ### Embedding `OK229 → ℝ^3` and multiplicativity of `logCoords` -/

/-- The 3 real embeddings of an algebraic integer `x ∈ OK229`. -/
def embK (x : OK229) : Fin 3 → ℝ :=
  fun i => realEmb i (x : K229)

theorem embK_eq_Φ (x : OK229) : embK x = Φ (fun i => (coordsZ x i : ℝ)) := by
  ext i
  have hx := eq_sum_coordsZ x
  have hxK : (x : K229) =
      ((coordsZ x 0 : ℤ) : K229) + ((coordsZ x 1 : ℤ) : K229) * αK +
      ((coordsZ x 2 : ℤ) : K229) * αK ^ 2 := by
    have := congrArg (algebraMap OK229 K229) hx
    simpa [αK] using this
  dsimp [embK]
  rw [hxK, map_add, map_add, map_mul, map_mul, map_pow, map_intCast, map_intCast, map_intCast]
  fin_cases i
  · change (coordsZ x 0 : ℝ) + (coordsZ x 1 : ℝ) * realEmb 0 αK +
      (coordsZ x 2 : ℝ) * realEmb 0 αK ^ 2 = Φ (fun j => (coordsZ x j : ℝ)) 0
    rw [realEmb_αK_0, Φ_apply_zero]; ring
  · change (coordsZ x 0 : ℝ) + (coordsZ x 1 : ℝ) * realEmb 1 αK +
      (coordsZ x 2 : ℝ) * realEmb 1 αK ^ 2 = Φ (fun j => (coordsZ x j : ℝ)) 1
    rw [realEmb_αK_1, Φ_apply_one]; ring
  · change (coordsZ x 0 : ℝ) + (coordsZ x 1 : ℝ) * realEmb 2 αK +
      (coordsZ x 2 : ℝ) * realEmb 2 αK ^ 2 = Φ (fun j => (coordsZ x j : ℝ)) 2
    rw [realEmb_αK_2, Φ_apply_two]; ring

theorem embK_mul (x y : OK229) : embK (x * y) = fun i => embK x i * embK y i := by
  ext i
  simp [embK, map_mul]

theorem embK_one : embK 1 = fun _ => 1 := by
  ext i
  simp [embK]

theorem embK_prod_eq_norm (x : OK229) :
    embK x 0 * embK x 1 * embK x 2 = (Algebra.norm ℤ x : ℝ) := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : K229) :=
    Algebra.coe_norm_int (K := K229) x
  have h2 := norm_eq_prod_realEmb (x : K229)
  rw [← h1] at h2
  simpa [embK] using h2.symm

theorem embK_ne_zero_of_ne_zero {x : OK229} (hx : x ≠ 0) (i : Fin 3) : embK x i ≠ 0 := by
  intro h0
  apply hx
  have hK : (x : K229) = 0 := (realEmb i).injective (by simpa [embK] using h0)
  exact Subtype.ext hK

theorem logCoords_mul {y z : Fin 3 → ℝ}
    (hy0 : y 0 ≠ 0) (hy1 : y 1 ≠ 0) (hy2 : y 2 ≠ 0)
    (hz0 : z 0 ≠ 0) (hz1 : z 1 ≠ 0) (hz2 : z 2 ≠ 0) (m : Fin 2) :
    logCoords (fun i => y i * z i) m = logCoords y m + logCoords z m := by
  rw [logCoords_eq_linear _ (mul_ne_zero hy0 hz0) (mul_ne_zero hy1 hz1) (mul_ne_zero hy2 hz2),
    logCoords_eq_linear _ hy0 hy1 hy2, logCoords_eq_linear _ hz0 hz1 hz2]
  have hlog : ∀ i : Fin 3, y i ≠ 0 → z i ≠ 0 →
      Real.log |y i * z i| = Real.log |y i| + Real.log |z i| := fun i hyi hzi => by
    rw [abs_mul, Real.log_mul (abs_ne_zero.mpr hyi) (abs_ne_zero.mpr hzi)]
  rw [hlog 0 hy0 hz0, hlog 1 hy1 hz1, hlog 2 hy2 hz2]
  ring

theorem logCoords_embK_mul {x y : OK229} (hx : x ≠ 0) (hy : y ≠ 0) (m : Fin 2) :
    logCoords (embK (x * y)) m = logCoords (embK x) m + logCoords (embK y) m := by
  rw [embK_mul]
  exact logCoords_mul (embK_ne_zero_of_ne_zero hx 0) (embK_ne_zero_of_ne_zero hx 1)
    (embK_ne_zero_of_ne_zero hx 2) (embK_ne_zero_of_ne_zero hy 0)
    (embK_ne_zero_of_ne_zero hy 1) (embK_ne_zero_of_ne_zero hy 2) m

theorem logCoords_embK_one (m : Fin 2) : logCoords (embK 1) m = 0 := by
  rw [embK_one, logCoords_eq_linear _ one_ne_zero one_ne_zero one_ne_zero]
  simp

theorem logCoords_embK_zpow (u : (OK229)ˣ) (k : ℤ) (m : Fin 2) :
    logCoords (embK ((u ^ k : (OK229)ˣ) : OK229)) m =
      (k : ℝ) * logCoords (embK (u : OK229)) m := by
  have hu_inv : logCoords (embK ((u⁻¹ : (OK229)ˣ) : OK229)) m =
      -logCoords (embK (u : OK229)) m := by
    have h1 : ((u : (OK229)ˣ) : OK229) * ((u⁻¹ : (OK229)ˣ) : OK229) = 1 := u.mul_inv
    have h2 := logCoords_embK_mul u.ne_zero u⁻¹.ne_zero m
    rw [h1, logCoords_embK_one] at h2
    linarith
  induction k using Int.induction_on with
  | zero => simp [logCoords_embK_one]
  | succ n ih =>
    have hmul : ((u ^ ((n : ℤ) + 1) : (OK229)ˣ) : OK229) =
        ((u ^ (n : ℤ) : (OK229)ˣ) : OK229) * (u : OK229) := by
      rw [zpow_add, zpow_one, Units.val_mul]
    rw [hmul, logCoords_embK_mul (u ^ (n : ℤ)).ne_zero u.ne_zero, ih]
    push_cast; ring
  | pred n ih =>
    have hmul : ((u ^ (-(n : ℤ) - 1) : (OK229)ˣ) : OK229) =
        ((u ^ (-(n : ℤ)) : (OK229)ˣ) : OK229) * ((u⁻¹ : (OK229)ˣ) : OK229) := by
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul]
    rw [hmul, logCoords_embK_mul (u ^ (-(n : ℤ))).ne_zero u⁻¹.ne_zero, ih, hu_inv]
    push_cast; ring

/-! ### Totally positive unit subgroup `⟨u1^2, u2^2⟩` and fundamental unit set `U0_fund` -/

def u1Sq : (OK229)ˣ := u1 ^ 2
def u2Sq : (OK229)ˣ := u2 ^ 2

theorem norm_u1 : Algebra.norm ℤ (u1 : OK229) = -1 := norm_α229

theorem norm_u2 : Algebra.norm ℤ (u2 : OK229) = -1 := by
  have h1 := embK_prod_eq_norm (u2 : OK229)
  have he0 : embK (u2 : OK229) 0 = r1 + 2 := by
    change realEmb 0 (αK + 2) = r1 + 2; rw [map_add, realEmb_αK_0, map_ofNat]
  have he1 : embK (u2 : OK229) 1 = r2 + 2 := by
    change realEmb 1 (αK + 2) = r2 + 2; rw [map_add, realEmb_αK_1, map_ofNat]
  have he2 : embK (u2 : OK229) 2 = r3 + 2 := by
    change realEmb 2 (αK + 2) = r3 + 2; rw [map_add, realEmb_αK_2, map_ofNat]
  rw [he0, he1, he2] at h1
  obtain ⟨hsum, hpair, hprod⟩ := vieta_roots
  have hcalc : (r1 + 2) * (r2 + 2) * (r3 + 2) = -1 := by
    linear_combination hprod + 2 * hpair + 4 * hsum
  rw [hcalc] at h1
  exact_mod_cast h1.symm

theorem norm_u1Sq : Algebra.norm ℤ (u1Sq : OK229) = 1 := by
  change Algebra.norm ℤ ((u1 : OK229) ^ 2) = 1
  rw [map_pow, norm_u1]; norm_num

theorem norm_u2Sq : Algebra.norm ℤ (u2Sq : OK229) = 1 := by
  change Algebra.norm ℤ ((u2 : OK229) ^ 2) = 1
  rw [map_pow, norm_u2]; norm_num

theorem norm_unit_eq_one_or_neg_one (u : (OK229)ˣ) :
    Algebra.norm ℤ (u : OK229) = 1 ∨ Algebra.norm ℤ (u : OK229) = -1 := by
  have h := congrArg (Algebra.norm ℤ) u.mul_inv
  rw [map_mul, map_one] at h
  exact Int.eq_one_or_neg_one_of_mul_eq_one h

theorem norm_zpow_eq_one {u : (OK229)ˣ} (hu : Algebra.norm ℤ (u : OK229) = 1) (k : ℤ) :
    Algebra.norm ℤ ((u ^ k : (OK229)ˣ) : OK229) = 1 := by
  have hu_inv : Algebra.norm ℤ ((u⁻¹ : (OK229)ˣ) : OK229) = 1 := by
    have h := congrArg (Algebra.norm ℤ) u.mul_inv
    rw [map_mul, map_one, hu, one_mul] at h
    exact h
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hmul : ((u ^ ((n : ℤ) + 1) : (OK229)ˣ) : OK229) =
        ((u ^ (n : ℤ) : (OK229)ˣ) : OK229) * (u : OK229) := by
      rw [zpow_add, zpow_one, Units.val_mul]
    rw [hmul, map_mul, ih, hu, one_mul]
  | pred n ih =>
    have hmul : ((u ^ (-(n : ℤ) - 1) : (OK229)ˣ) : OK229) =
        ((u ^ (-(n : ℤ)) : (OK229)ˣ) : OK229) * ((u⁻¹ : (OK229)ˣ) : OK229) := by
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul]
    rw [hmul, map_mul, ih, hu_inv, one_mul]

theorem logCoords_u1Sq : logCoords (embK (u1Sq : OK229)) = ![1, 0] := by
  have hvec : logVec (embK (u1Sq : OK229)) = Mlog.mulVec ![1, 0] := by
    have hprod : |embK (u1Sq : OK229) 0| * |embK (u1Sq : OK229) 1| * |embK (u1Sq : OK229) 2| = 1 := by
      rw [← abs_mul, ← abs_mul, embK_prod_eq_norm, norm_u1Sq]; norm_num
    have he0 : embK (u1Sq : OK229) 0 = r1 ^ 2 := by
      change realEmb 0 (αK ^ 2) = r1 ^ 2; rw [map_pow, realEmb_αK_0]
    have he1 : embK (u1Sq : OK229) 1 = r2 ^ 2 := by
      change realEmb 1 (αK ^ 2) = r2 ^ 2; rw [map_pow, realEmb_αK_1]
    ext m
    fin_cases m
    · dsimp [logVec, Mlog, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_two, hprod, Real.log_one, mul_zero, sub_zero, he0, abs_pow, Real.log_pow]
      norm_num
    · dsimp [logVec, Mlog, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_two, hprod, Real.log_one, mul_zero, sub_zero, he1, abs_pow, Real.log_pow]
      norm_num
  dsimp [logCoords]
  rw [hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mlog Mlog_isUnit_det, Matrix.one_mulVec]

theorem logCoords_u2Sq : logCoords (embK (u2Sq : OK229)) = ![0, 1] := by
  have hvec : logVec (embK (u2Sq : OK229)) = Mlog.mulVec ![0, 1] := by
    have hprod : |embK (u2Sq : OK229) 0| * |embK (u2Sq : OK229) 1| * |embK (u2Sq : OK229) 2| = 1 := by
      rw [← abs_mul, ← abs_mul, embK_prod_eq_norm, norm_u2Sq]; norm_num
    have he0 : embK (u2Sq : OK229) 0 = (r1 + 2) ^ 2 := by
      change realEmb 0 ((αK + 2) ^ 2) = (r1 + 2) ^ 2
      rw [map_pow, map_add, realEmb_αK_0, map_ofNat]
    have he1 : embK (u2Sq : OK229) 1 = (r2 + 2) ^ 2 := by
      change realEmb 1 ((αK + 2) ^ 2) = (r2 + 2) ^ 2
      rw [map_pow, map_add, realEmb_αK_1, map_ofNat]
    ext m
    fin_cases m
    · dsimp [logVec, Mlog, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_two, hprod, Real.log_one, mul_zero, sub_zero, he0, abs_pow, Real.log_pow]
      norm_num
    · dsimp [logVec, Mlog, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_two, hprod, Real.log_one, mul_zero, sub_zero, he1, abs_pow, Real.log_pow]
      norm_num
  dsimp [logCoords]
  rw [hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mlog Mlog_isUnit_det, Matrix.one_mulVec]

theorem logCoords_u1Sq_u2Sq (a b : ℤ) :
    logCoords (embK ((u1Sq ^ a * u2Sq ^ b : (OK229)ˣ) : OK229)) 0 = (a : ℝ) ∧
    logCoords (embK ((u1Sq ^ a * u2Sq ^ b : (OK229)ˣ) : OK229)) 1 = (b : ℝ) := by
  constructor
  · rw [Units.val_mul, logCoords_embK_mul (u1Sq ^ a).ne_zero (u2Sq ^ b).ne_zero,
      logCoords_embK_zpow, logCoords_embK_zpow, logCoords_u1Sq, logCoords_u2Sq]
    simp
  · rw [Units.val_mul, logCoords_embK_mul (u1Sq ^ a).ne_zero (u2Sq ^ b).ne_zero,
      logCoords_embK_zpow, logCoords_embK_zpow, logCoords_u1Sq, logCoords_u2Sq]
    simp

/-- The finite set of norm-1 units lying inside the fundamental cone `inConeY`. -/
abbrev U0_fund : Type :=
  {u : (OK229)ˣ // Algebra.norm ℤ (u : OK229) = 1 ∧ inConeY (embK (u : OK229))}

theorem one_mem_U0_fund :
    Algebra.norm ℤ ((1 : (OK229)ˣ) : OK229) = 1 ∧ inConeY (embK ((1 : (OK229)ˣ) : OK229)) := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · simp [embK_one]
  · rw [Units.val_one, logCoords_embK_one]
  · rw [Units.val_one, logCoords_embK_one]; norm_num
  · rw [Units.val_one, logCoords_embK_one]
  · rw [Units.val_one, logCoords_embK_one]; norm_num

instance : Nonempty U0_fund := ⟨⟨1, one_mem_U0_fund⟩⟩

instance : Finite U0_fund := by
  let B := intBox (Nat.ceil (Rbox * 1) + 2)
  let f : U0_fund → B := fun u =>
    ⟨coordsZ (u.1 : OK229), by
      rw [mem_intBox_iff]
      have hR : inConeR 1 (fun i => (coordsZ (u.1 : OK229) i : ℝ)) := by
        refine ⟨?_, ?_⟩
        · rw [← embK_eq_Φ]; exact u.2.2
        · rw [← embK_eq_Φ, embK_prod_eq_norm, u.2.1]; norm_num
      intro i
      have hxi := abs_le.mp (inConeR_x_le one_pos hR i)
      have hceil : Rbox * 1 ≤ (Nat.ceil (Rbox * 1) : ℝ) := Nat.le_ceil _
      constructor
      · exact_mod_cast (show -(((Nat.ceil (Rbox * 1) + 2 : ℕ) : ℤ) : ℝ) ≤ (coordsZ (u.1 : OK229) i : ℝ) by
          push_cast; linarith)
      · exact_mod_cast (show (coordsZ (u.1 : OK229) i : ℝ) ≤ (((Nat.ceil (Rbox * 1) + 2 : ℕ) : ℤ) : ℝ) by
          push_cast; linarith)⟩
  have hf_inj : Function.Injective f := fun u v h => by
    have hc : coordsZ (u.1 : OK229) = coordsZ (v.1 : OK229) := congrArg Subtype.val h
    have hval : (u.1 : OK229) = (v.1 : OK229) := by
      rw [← fromCoordsZ_coordsZ (u.1 : OK229), ← fromCoordsZ_coordsZ (v.1 : OK229), hc]
    exact Subtype.ext (Units.ext hval)
  exact Finite.of_injective f hf_inj

/-- Multiplicity of fundamental-cone generators per nonzero ideal of `OK229`. -/
def mUnit : ℕ := Nat.card U0_fund

theorem mUnit_pos : 0 < mUnit := Nat.card_pos

/-! ### Unit-cone shift and exact `U0_fund ≃ GenCone I` bijection -/

def shiftUnit (x : OK229) : (OK229)ˣ :=
  u1Sq ^ (-⌊logCoords (embK x) 0⌋) * u2Sq ^ (-⌊logCoords (embK x) 1⌋)

theorem norm_shiftUnit (x : OK229) : Algebra.norm ℤ (shiftUnit x : OK229) = 1 := by
  dsimp [shiftUnit]
  rw [map_mul, norm_zpow_eq_one norm_u1Sq, norm_zpow_eq_one norm_u2Sq, one_mul]

theorem inConeY_mul_shiftUnit {x : OK229} (hx : 0 < Algebra.norm ℤ x) :
    inConeY (embK (x * (shiftUnit x : OK229))) := by
  have hx_ne : x ≠ 0 := by
    intro h0; rw [h0] at hx
    have h0n : Algebra.norm ℤ (0 : OK229) = 0 := Algebra.norm_zero
    rw [h0n] at hx; exact lt_irrefl 0 hx
  have hnorm : 0 < Algebra.norm ℤ (x * (shiftUnit x : OK229)) := by
    rw [map_mul, norm_shiftUnit, mul_one]; exact hx
  have hlc := logCoords_u1Sq_u2Sq (-⌊logCoords (embK x) 0⌋) (-⌊logCoords (embK x) 1⌋)
  have h0 : logCoords (embK (x * (shiftUnit x : OK229))) 0 =
      logCoords (embK x) 0 - (⌊logCoords (embK x) 0⌋ : ℝ) := by
    rw [logCoords_embK_mul hx_ne (shiftUnit x).ne_zero,
      show (shiftUnit x : OK229) = ((u1Sq ^ (-⌊logCoords (embK x) 0⌋) *
        u2Sq ^ (-⌊logCoords (embK x) 1⌋) : (OK229)ˣ) : OK229) from rfl, hlc.1]
    push_cast; ring
  have h1 : logCoords (embK (x * (shiftUnit x : OK229))) 1 =
      logCoords (embK x) 1 - (⌊logCoords (embK x) 1⌋ : ℝ) := by
    rw [logCoords_embK_mul hx_ne (shiftUnit x).ne_zero,
      show (shiftUnit x : OK229) = ((u1Sq ^ (-⌊logCoords (embK x) 0⌋) *
        u2Sq ^ (-⌊logCoords (embK x) 1⌋) : (OK229)ˣ) : OK229) from rfl, hlc.2]
    push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [embK_prod_eq_norm]; exact_mod_cast hnorm
  · rw [h0]; linarith [Int.floor_le (logCoords (embK x) 0)]
  · rw [h0]; linarith [Int.lt_floor_add_one (logCoords (embK x) 0)]
  · rw [h1]; linarith [Int.floor_le (logCoords (embK x) 1)]
  · rw [h1]; linarith [Int.lt_floor_add_one (logCoords (embK x) 1)]

theorem eq_of_inConeY_mul_u1Sq_u2Sq {x y : OK229} (hx : inConeY (embK x)) (hy : inConeY (embK y))
    {a b : ℤ} (hxy : x = y * ((u1Sq ^ a * u2Sq ^ b : (OK229)ˣ) : OK229)) : x = y := by
  have hy_ne : y ≠ 0 := by
    intro h0; have := hy.1; rw [h0, embK_prod_eq_norm] at this
    have h0n : Algebra.norm ℤ (0 : OK229) = 0 := Algebra.norm_zero
    rw [h0n] at this; norm_num at this
  have hlc := logCoords_u1Sq_u2Sq a b
  have h0 : logCoords (embK x) 0 = logCoords (embK y) 0 + (a : ℝ) := by
    rw [hxy, logCoords_embK_mul hy_ne (u1Sq ^ a * u2Sq ^ b).ne_zero, hlc.1]
  have h1 : logCoords (embK x) 1 = logCoords (embK y) 1 + (b : ℝ) := by
    rw [hxy, logCoords_embK_mul hy_ne (u1Sq ^ a * u2Sq ^ b).ne_zero, hlc.2]
  have ha : a = 0 := by
    have hlt1 : (-1 : ℝ) < (a : ℝ) := by linarith [hx.2.1, hy.2.2.1]
    have hlt2 : (a : ℝ) < 1 := by linarith [hx.2.2.1, hy.2.1]
    have h1' : (-1 : ℤ) < a := by exact_mod_cast hlt1
    have h2' : a < 1 := by exact_mod_cast hlt2
    omega
  have hb : b = 0 := by
    have hlt1 : (-1 : ℝ) < (b : ℝ) := by linarith [hx.2.2.2.1, hy.2.2.2.2]
    have hlt2 : (b : ℝ) < 1 := by linarith [hx.2.2.2.2, hy.2.2.2.1]
    have h1' : (-1 : ℤ) < b := by exact_mod_cast hlt1
    have h2' : b < 1 := by exact_mod_cast hlt2
    omega
  rw [hxy, ha, hb, zpow_zero, zpow_zero, mul_one, Units.val_one, mul_one]

theorem exists_pos_norm_gen {I : Ideal OK229} (hI : I ≠ ⊥) :
    ∃ β : OK229, Ideal.span {β} = I ∧ 0 < Algebra.norm ℤ β := by
  have : IsPrincipalIdealRing OK229 := isPrincipalIdealRing_K229
  obtain ⟨β0, hβ0⟩ := IsPrincipalIdealRing.principal I
  have hβ0_span : Ideal.span {β0} = I := hβ0.symm
  have hβ0_ne : β0 ≠ 0 := by
    intro h0; apply hI; rw [← hβ0_span, h0, Ideal.span_singleton_eq_bot]
  have hnorm_ne : Algebra.norm ℤ β0 ≠ 0 := by
    intro h0
    have hprod := embK_prod_eq_norm β0
    rw [h0, Int.cast_zero] at hprod
    have := mul_ne_zero (mul_ne_zero (embK_ne_zero_of_ne_zero hβ0_ne 0)
      (embK_ne_zero_of_ne_zero hβ0_ne 1)) (embK_ne_zero_of_ne_zero hβ0_ne 2)
    exact this hprod
  rcases lt_or_gt_of_ne hnorm_ne with hneg | hpos
  · refine ⟨β0 * (u1 : OK229), ?_, ?_⟩
    · rw [Ideal.span_singleton_mul_right_unit u1.isUnit, hβ0_span]
    · rw [map_mul, norm_u1]; linarith
  · exact ⟨β0, hβ0_span, hpos⟩

/-- Generators of an ideal `I` lying in the fundamental cone `inConeY`. -/
abbrev GenCone (I : Ideal OK229) : Type :=
  {g : OK229 // Ideal.span {g} = I ∧ inConeY (embK g)}

/-- Exact bijection `U0_fund ≃ GenCone I` for every nonzero ideal `I` of `OK229`. -/
def equivU0GenCone {I : Ideal OK229} (hI : I ≠ ⊥) : U0_fund ≃ GenCone I := by
  let β := (exists_pos_norm_gen hI).choose
  have hβ_span : Ideal.span {β} = I := (exists_pos_norm_gen hI).choose_spec.1
  have hβ_pos : 0 < Algebra.norm ℤ β := (exists_pos_norm_gen hI).choose_spec.2
  have hβ_ne : β ≠ 0 := by
    intro h0; rw [h0] at hβ_pos
    have h0n : Algebra.norm ℤ (0 : OK229) = 0 := Algebra.norm_zero
    rw [h0n] at hβ_pos; exact lt_irrefl 0 hβ_pos
  -- Forward map: u ↦ β * u * shiftUnit (β * u)
  let toF : U0_fund → GenCone I := fun u =>
    ⟨β * (u.1 : OK229) * (shiftUnit (β * (u.1 : OK229)) : OK229), by
      refine ⟨?_, ?_⟩
      · rw [Ideal.span_singleton_mul_right_unit (shiftUnit _).isUnit,
          Ideal.span_singleton_mul_right_unit u.1.isUnit, hβ_span]
      · apply inConeY_mul_shiftUnit
        rw [map_mul, u.2.1, mul_one]; exact hβ_pos⟩
  -- For any g ∈ GenCone I, extract the unique norm-1 unit w with g = β * w
  have hex_w : ∀ g : GenCone I, ∃ w : (OK229)ˣ, g.1 = β * (w : OK229) ∧ Algebra.norm ℤ (w : OK229) = 1 := by
    intro g
    have hassoc : Associated β g.1 := by
      rw [← Ideal.span_singleton_eq_span_singleton, hβ_span, g.2.1]
    obtain ⟨w, hw⟩ := hassoc
    have hg_pos : 0 < Algebra.norm ℤ g.1 := by
      have := g.2.2.1
      rw [embK_prod_eq_norm] at this
      exact_mod_cast this
    have hw_norm : Algebra.norm ℤ (w : OK229) = 1 := by
      rcases norm_unit_eq_one_or_neg_one w with h1 | hm1
      · exact h1
      · rw [← hw, map_mul, hm1] at hg_pos; linarith
    exact ⟨w, hw.symm, hw_norm⟩
  let invF : GenCone I → U0_fund := fun g =>
    let w := (hex_w g).choose
    ⟨w * shiftUnit (w : OK229), by
      refine ⟨?_, ?_⟩
      · rw [Units.val_mul, map_mul, (hex_w g).choose_spec.2, norm_shiftUnit, mul_one]
      · rw [Units.val_mul]
        apply inConeY_mul_shiftUnit
        rw [(hex_w g).choose_spec.2]; norm_num⟩
  refine { toFun := toF, invFun := invF, left_inv := ?_, right_inv := ?_ }
  · intro u
    apply Subtype.ext
    apply Units.ext
    let g := toF u
    let w := (hex_w g).choose
    have hw_eq : β * (w : OK229) = β * ((u.1 : OK229) * (shiftUnit (β * (u.1 : OK229)) : OK229)) := by
      rw [← (hex_w g).choose_spec.1]; dsimp [g, toF]; rw [mul_assoc]
    have hw_val : (w : OK229) = (u.1 : OK229) * (shiftUnit (β * (u.1 : OK229)) : OK229) :=
      mul_left_cancel₀ hβ_ne hw_eq
    change (w : OK229) * (shiftUnit (w : OK229) : OK229) = (u.1 : OK229)
    have hmul : (w : OK229) * (shiftUnit (w : OK229) : OK229) =
        (u.1 : OK229) * ((u1Sq ^ (-⌊logCoords (embK (β * (u.1 : OK229))) 0⌋ +
          (-⌊logCoords (embK (w : OK229)) 0⌋)) *
          u2Sq ^ (-⌊logCoords (embK (β * (u.1 : OK229))) 1⌋ +
          (-⌊logCoords (embK (w : OK229)) 1⌋)) : (OK229)ˣ) : OK229) := by
      rw [hw_val, mul_assoc]
      congr 1
      dsimp [shiftUnit]
      rw [zpow_add, zpow_add]
      push_cast
      ring
    exact eq_of_inConeY_mul_u1Sq_u2Sq (invF g).2.2 u.2.2 hmul
  · intro g
    apply Subtype.ext
    let w := (hex_w g).choose
    have hg_eq : g.1 = β * (w : OK229) := (hex_w g).choose_spec.1
    change β * ((w : OK229) * (shiftUnit (w : OK229) : OK229)) *
      (shiftUnit (β * ((w : OK229) * (shiftUnit (w : OK229) : OK229))) : OK229) = g.1
    have hmul : β * ((w : OK229) * (shiftUnit (w : OK229) : OK229)) *
        (shiftUnit (β * ((w : OK229) * (shiftUnit (w : OK229) : OK229))) : OK229) =
        g.1 * ((u1Sq ^ (-⌊logCoords (embK (w : OK229)) 0⌋ +
          (-⌊logCoords (embK (β * ((w : OK229) * (shiftUnit (w : OK229) : OK229)))) 0⌋)) *
          u2Sq ^ (-⌊logCoords (embK (w : OK229)) 1⌋ +
          (-⌊logCoords (embK (β * ((w : OK229) * (shiftUnit (w : OK229) : OK229)))) 1⌋)) : (OK229)ˣ) : OK229) := by
      rw [hg_eq]
      dsimp [shiftUnit]
      rw [zpow_add, zpow_add]
      push_cast
      ring
    exact eq_of_inConeY_mul_u1Sq_u2Sq (toF (invF g)).2.2 g.2.2 hmul

/-! ### Ideal counting function `aK` and exact bijection with `coneCountRes` -/

/-- Number of ideals of `OK229` of absolute norm `n`. -/
def aK (n : ℕ) : ℕ :=
  Nat.card {I : Ideal OK229 // Ideal.absNorm I = n}

theorem absNorm_span_pos_norm {g : OK229} (hg : 0 < Algebra.norm ℤ g) :
    (Ideal.absNorm (Ideal.span {g}) : ℤ) = Algebra.norm ℤ g := by
  rw [Ideal.absNorm_span_singleton, Int.natAbs_of_nonneg hg.le]

theorem absNorm_ne_zero_iff_ne_bot (I : Ideal OK229) : Ideal.absNorm I ≠ 0 ↔ I ≠ ⊥ := by
  rw [ne_eq, Ideal.absNorm_eq_zero_iff]

theorem finite_ideals_of_absNorm (n : ℕ) (hn : 1 ≤ n) :
    Finite {I : Ideal OK229 // Ideal.absNorm I = n} := by
  let R : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hn_pos _
  have hR3 : R ^ 3 = (n : ℝ) := by
    dsimp [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  let B := intBox (Nat.ceil (Rbox * R) + 2)
  let f : {I : Ideal OK229 // Ideal.absNorm I = n} → B := fun I =>
    let hI : I.1 ≠ ⊥ := (absNorm_ne_zero_iff_ne_bot I.1).mp (by rw [I.2]; omega)
    let g := (equivU0GenCone hI) ⟨1, one_mem_U0_fund⟩
    ⟨coordsZ g.1, by
      rw [mem_intBox_iff]
      have hconeR : inConeR R (fun i => (coordsZ g.1 i : ℝ)) := by
        refine ⟨?_, ?_⟩
        · rw [← embK_eq_Φ]; exact g.2.2
        · rw [← embK_eq_Φ, embK_prod_eq_norm, hR3]
          have hg_pos : 0 < Algebra.norm ℤ g.1 := by
            have := g.2.2.1; rw [embK_prod_eq_norm] at this; exact_mod_cast this
          have hnorm := absNorm_span_pos_norm hg_pos
          rw [g.2.1, I.2] at hnorm
          exact_mod_cast hnorm.symm.le
      intro i
      have hxi := abs_le.mp (inConeR_x_le hR_pos hconeR i)
      have hceil : Rbox * R ≤ (Nat.ceil (Rbox * R) : ℝ) := Nat.le_ceil _
      constructor
      · exact_mod_cast (show -(((Nat.ceil (Rbox * R) + 2 : ℕ) : ℤ) : ℝ) ≤ (coordsZ g.1 i : ℝ) by
          push_cast; linarith)
      · exact_mod_cast (show (coordsZ g.1 i : ℝ) ≤ (((Nat.ceil (Rbox * R) + 2 : ℕ) : ℤ) : ℝ) by
          push_cast; linarith)⟩
  have hf_inj : Function.Injective f := fun I1 I2 h => by
    let g1 := (equivU0GenCone ((absNorm_ne_zero_iff_ne_bot I1.1).mp (by rw [I1.2]; omega)))
        ⟨1, one_mem_U0_fund⟩
    let g2 := (equivU0GenCone ((absNorm_ne_zero_iff_ne_bot I2.1).mp (by rw [I2.2]; omega)))
        ⟨1, one_mem_U0_fund⟩
    have hc : coordsZ g1.1 = coordsZ g2.1 := congrArg Subtype.val h
    have hg_eq : g1.1 = g2.1 := by
      rw [← fromCoordsZ_coordsZ g1.1, ← fromCoordsZ_coordsZ g2.1, hc]
    apply Subtype.ext
    rw [← g1.2.1, ← g2.2.1, hg_eq]
  exact Finite.of_injective f hf_inj

/-- **Exact character-sum identity** relating ideal counts `aK n` twisted by `χ` to `coneCountRes`. -/
theorem mUnit_mul_sum_aK_chi {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {M : ℕ} (hM : 1 ≤ M) :
    (mUnit : ℂ) * ∑ n ∈ Finset.Icc 1 M, (aK n : ℂ) * chi n =
      ∑ v0 : Fin 3 → ZMod q, (coneCountRes ((M : ℝ) ^ (1 / 3 : ℝ)) q v0 : ℂ) * chi (normMod q v0) := by
  let R : ℝ := (M : ℝ) ^ (1 / 3 : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hM_pos _
  have hR3 : R ^ 3 = (M : ℝ) := by
    dsimp [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]; norm_num
  let S : Finset (Fin 3 → ℤ) :=
    (intBox (Nat.ceil (Rbox * R) + 2)).filter (fun x => inConeR R (fun i => (x i : ℝ)))
  -- Membership characterization of S
  have hS_iff : ∀ x : Fin 3 → ℤ, x ∈ S ↔
      inConeY (embK (fromCoordsZ x)) ∧ Algebra.norm ℤ (fromCoordsZ x) ≤ (M : ℤ) := fun x => by
    have hΦ : Φ (fun i => (x i : ℝ)) = embK (fromCoordsZ x) := by
      rw [embK_eq_Φ]; simp [coordsZ_fromCoordsZ]
    constructor
    · intro hx
      have hR' := (Finset.mem_filter.mp hx).2
      refine ⟨hΦ ▸ hR'.1, ?_⟩
      have hle : (Algebra.norm ℤ (fromCoordsZ x) : ℝ) ≤ (M : ℝ) := by
        rw [← embK_prod_eq_norm, ← hΦ, ← hR3]; exact hR'.2
      exact_mod_cast hle
    · intro ⟨hcone, hnorm⟩
      have hR' : inConeR R (fun i => (x i : ℝ)) := by
        refine ⟨hΦ.symm ▸ hcone, ?_⟩
        rw [hΦ, embK_prod_eq_norm, hR3]; exact_mod_cast hnorm
      refine Finset.mem_filter.mpr ⟨?_, hR'⟩
      rw [mem_intBox_iff]
      intro i
      have hxi := abs_le.mp (inConeR_x_le hR_pos hR' i)
      have hceil : Rbox * R ≤ (Nat.ceil (Rbox * R) : ℝ) := Nat.le_ceil _
      constructor
      · exact_mod_cast (show -(((Nat.ceil (Rbox * R) + 2 : ℕ) : ℤ) : ℝ) ≤ (x i : ℝ) by push_cast; linarith)
      · exact_mod_cast (show (x i : ℝ) ≤ (((Nat.ceil (Rbox * R) + 2 : ℕ) : ℤ) : ℝ) by push_cast; linarith)
  -- Side 1: fiber S by residue class mod q
  have hRHS : ∑ x ∈ S, chi (normMod q (fun i => (x i : ZMod q))) =
      ∑ v0 : Fin 3 → ZMod q, (coneCountRes R q v0 : ℂ) * chi (normMod q v0) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset (Fin 3 → ZMod q)))
      (g := fun x i => (x i : ZMod q)) (fun _ _ => Finset.mem_univ _)
      (f := fun x => chi (normMod q (fun i => (x i : ZMod q))))
    rw [← hfib]
    refine Finset.sum_congr rfl fun v0 _ => ?_
    have hcongr : ∑ x ∈ S.filter (fun x => (fun i => (x i : ZMod q)) = v0),
        chi (normMod q (fun i => (x i : ZMod q))) =
        ∑ _x ∈ S.filter (fun x => (fun i => (x i : ZMod q)) = v0), chi (normMod q v0) :=
      Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 2
    dsimp [coneCountRes, S]
    rw [Finset.filter_filter]
    congr 1; ext x; simp [funext_iff]
  -- Side 2: fiber S by principal ideal I = span {fromCoordsZ x}
  let idealOf : (Fin 3 → ℤ) → Ideal OK229 := fun x => Ideal.span {fromCoordsZ x}
  let T : Finset (Ideal OK229) := S.image idealOf
  have hT_iff : ∀ I : Ideal OK229, I ∈ T ↔ 1 ≤ Ideal.absNorm I ∧ Ideal.absNorm I ≤ M := fun I => by
    constructor
    · intro hI
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hI
      obtain ⟨hcone, hnorm⟩ := (hS_iff x).mp hxS
      have hpos : 0 < Algebra.norm ℤ (fromCoordsZ x) := by
        have := hcone.1; rw [embK_prod_eq_norm] at this; exact_mod_cast this
      have habs := absNorm_span_pos_norm hpos
      change 1 ≤ Ideal.absNorm (Ideal.span {fromCoordsZ x}) ∧
        Ideal.absNorm (Ideal.span {fromCoordsZ x}) ≤ M
      omega
    · intro ⟨h1, hle⟩
      have hI_ne : I ≠ ⊥ := (absNorm_ne_zero_iff_ne_bot I).mp (by omega)
      let g := (equivU0GenCone hI_ne) ⟨1, one_mem_U0_fund⟩
      refine Finset.mem_image.mpr ⟨coordsZ g.1, ?_, ?_⟩
      · rw [hS_iff, fromCoordsZ_coordsZ]
        refine ⟨g.2.2, ?_⟩
        have hg_pos : 0 < Algebra.norm ℤ g.1 := by
          have := g.2.2.1; rw [embK_prod_eq_norm] at this; exact_mod_cast this
        have habs := absNorm_span_pos_norm hg_pos
        rw [g.2.1] at habs
        omega
      · dsimp [idealOf]; rw [fromCoordsZ_coordsZ]; exact g.2.1
  have hnorm_eq_absNorm : ∀ x ∈ S,
      normMod q (fun i => (x i : ZMod q)) = ((Ideal.absNorm (idealOf x) : ℕ) : ZMod q) := fun x hx => by
    obtain ⟨hcone, _⟩ := (hS_iff x).mp hx
    have hpos : 0 < Algebra.norm ℤ (fromCoordsZ x) := by
      have := hcone.1; rw [embK_prod_eq_norm] at this; exact_mod_cast this
    have hc : (fun i => (x i : ZMod q)) = fun i => (coordsZ (fromCoordsZ x) i : ZMod q) := by
      ext i; rw [coordsZ_fromCoordsZ]
    rw [hc, normMod_eq_of_coords, ← absNorm_span_pos_norm hpos, Int.cast_natCast]
  have hfiber_card : ∀ I ∈ T, (S.filter (fun x => idealOf x = I)).card = mUnit := fun I hI => by
    obtain ⟨h1, hle⟩ := (hT_iff I).mp hI
    have hI_ne : I ≠ ⊥ := (absNorm_ne_zero_iff_ne_bot I).mp (by omega)
    let e1 : {x // x ∈ S.filter (fun x => idealOf x = I)} ≃ GenCone I :=
      { toFun := fun x => ⟨fromCoordsZ x.1,
          ⟨(Finset.mem_filter.mp x.2).2, ((hS_iff x.1).mp (Finset.mem_filter.mp x.2).1).1⟩⟩
        invFun := fun g => ⟨coordsZ g.1, by
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · rw [hS_iff, fromCoordsZ_coordsZ]
            refine ⟨g.2.2, ?_⟩
            have hg_pos : 0 < Algebra.norm ℤ g.1 := by
              have := g.2.2.1; rw [embK_prod_eq_norm] at this; exact_mod_cast this
            have habs := absNorm_span_pos_norm hg_pos
            rw [g.2.1] at habs; omega
          · dsimp [idealOf]; rw [fromCoordsZ_coordsZ]; exact g.2.1⟩
        left_inv := fun x => Subtype.ext (coordsZ_fromCoordsZ x.1)
        right_inv := fun g => Subtype.ext (fromCoordsZ_coordsZ g.1) }
    calc (S.filter (fun x => idealOf x = I)).card
        = Nat.card {x // x ∈ S.filter (fun x => idealOf x = I)} := by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ = Nat.card (GenCone I) := Nat.card_congr e1
      _ = Nat.card U0_fund := Nat.card_congr (equivU0GenCone hI_ne).symm
      _ = mUnit := rfl
  have hLHS : ∑ x ∈ S, chi (normMod q (fun i => (x i : ZMod q))) =
      (mUnit : ℂ) * ∑ n ∈ Finset.Icc 1 M, (aK n : ℂ) * chi n := by
    have h1 : ∑ x ∈ S, chi (normMod q (fun i => (x i : ZMod q))) =
        ∑ x ∈ S, chi ((Ideal.absNorm (idealOf x) : ℕ) : ZMod q) :=
      Finset.sum_congr rfl fun x hx => by rw [hnorm_eq_absNorm x hx]
    rw [h1]
    have hfib1 := Finset.sum_fiberwise_of_maps_to (s := S) (t := T) (g := idealOf)
      (fun x hx => Finset.mem_image_of_mem idealOf hx)
      (f := fun x => chi ((Ideal.absNorm (idealOf x) : ℕ) : ZMod q))
    rw [← hfib1]
    have h2 : ∑ I ∈ T, ∑ x ∈ S.filter (fun x => idealOf x = I),
        chi ((Ideal.absNorm (idealOf x) : ℕ) : ZMod q) =
        (mUnit : ℂ) * ∑ I ∈ T, chi ((Ideal.absNorm I : ℕ) : ZMod q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I hI => ?_
      have hc : ∑ x ∈ S.filter (fun x => idealOf x = I),
          chi ((Ideal.absNorm (idealOf x) : ℕ) : ZMod q) =
          ∑ _x ∈ S.filter (fun x => idealOf x = I), chi ((Ideal.absNorm I : ℕ) : ZMod q) :=
        Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      rw [hc, Finset.sum_const, nsmul_eq_mul, hfiber_card I hI]
    rw [h2]
    congr 1
    have hfib2 := Finset.sum_fiberwise_of_maps_to (s := T) (t := Finset.Icc 1 M)
      (g := Ideal.absNorm) (fun I hI => Finset.mem_Icc.mpr ((hT_iff I).mp hI))
      (f := fun I => chi ((Ideal.absNorm I : ℕ) : ZMod q))
    rw [← hfib2]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hc : ∑ I ∈ T.filter (fun I => Ideal.absNorm I = n), chi ((Ideal.absNorm I : ℕ) : ZMod q) =
        ∑ _I ∈ T.filter (fun I => Ideal.absNorm I = n), chi (n : ZMod q) :=
      Finset.sum_congr rfl fun I hI => by rw [(Finset.mem_filter.mp hI).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard_n : (T.filter (fun I => Ideal.absNorm I = n)).card = aK n := by
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hnM := (Finset.mem_Icc.mp hn).2
      let e : {I // I ∈ T.filter (fun I => Ideal.absNorm I = n)} ≃
          {I : Ideal OK229 // Ideal.absNorm I = n} :=
        { toFun := fun I => ⟨I.1, (Finset.mem_filter.mp I.2).2⟩
          invFun := fun I => ⟨I.1, Finset.mem_filter.mpr ⟨(hT_iff I.1).mpr ⟨by omega, by omega⟩, I.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      calc (T.filter (fun I => Ideal.absNorm I = n)).card
          = Nat.card {I // I ∈ T.filter (fun I => Ideal.absNorm I = n)} := by
            rw [Nat.card_eq_fintype_card, Fintype.card_coe]
        _ = Nat.card {I : Ideal OK229 // Ideal.absNorm I = n} := Nat.card_congr e
        _ = aK n := rfl
    exact_mod_cast hcard_n
  rw [← hLHS, hRHS]

/-! ### Main finite-sum asymptotic for `∑_{1 ≤ n ≤ M} aK n * χ n` -/

/-- Every Dirichlet character has norm `≤ 1` everywhere. -/
theorem norm_dirichletChar_le_one {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) (x : ZMod q) :
    ‖chi x‖ ≤ 1 := by
  by_cases hu : IsUnit x
  · obtain ⟨u, rfl⟩ := hu
    have hpow : (chi (u : ZMod q)) ^ orderOf u = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
    have hnorm_pow : ‖chi (u : ZMod q)‖ ^ orderOf u = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hord_pos : 0 < orderOf u := orderOf_pos u
    by_contra hgt
    push Not at hgt
    have : 1 < ‖chi (u : ZMod q)‖ ^ orderOf u := one_lt_pow₀ hgt hord_pos.ne'
    linarith
  · rw [MulChar.map_nonunit _ hu, norm_zero]; norm_num

/-- **Main arithmetic finite-sum bound for `K229`**: there exist constants `c0 > 0` and `CK > 0`
such that for every modulus `q ≥ 1`, every Dirichlet character `χ (mod q)`, and every `M : ℕ`:
- if `χ ≠ 1`, then `‖∑_{1 ≤ n ≤ M} aK n * χ n‖ ≤ CK * (q * M^(2/3) + q^3)`;
- if `χ = 1`, there is a positive real density `c_q ∈ [c0 / (mUnit * q^3), c0 / mUnit]` with
  `‖∑_{1 ≤ n ≤ M} aK n * χ n - c_q * M‖ ≤ CK * (q * M^(2/3) + q^3)`. -/
theorem exists_aK_chi_partial_sum_bound :
    ∃ c0 : ℝ, 0 < c0 ∧ ∃ CK : ℝ, 0 < CK ∧
      ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q),
        ∃ cMain : ℝ,
          (chi ≠ 1 → cMain = 0) ∧
          (chi = 1 → c0 / ((mUnit : ℝ) * (q : ℝ) ^ 3) ≤ cMain ∧ cMain ≤ c0 / (mUnit : ℝ)) ∧
          ∀ M : ℕ,
            ‖(∑ n ∈ Finset.Icc 1 M, (aK n : ℂ) * chi n) - (cMain : ℂ) * (M : ℂ)‖ ≤
              CK * ((q : ℝ) * ((M : ℝ) ^ (2 / 3 : ℝ)) + (q : ℝ) ^ 3) := by
  obtain ⟨c0, hc0_pos, C1, hC1_pos, hasymp⟩ := exists_cone_asymptotic
  have hm_pos : (0 : ℝ) < (mUnit : ℝ) := Nat.cast_pos.mpr mUnit_pos
  refine ⟨c0, hc0_pos, C1 / (mUnit : ℝ), div_pos hC1_pos hm_pos, ?_⟩
  intro q hq chi
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  -- Real main density: 0 if chi ≠ 1, and (c0 / (mUnit * q^3)) * #{v0 | IsUnit (normMod q v0)} if chi = 1
  let cnt1 : ℕ := (Finset.univ.filter (fun v0 : Fin 3 → ZMod q => IsUnit (normMod q v0))).card
  let cMain : ℝ := if chi = 1 then (c0 / ((mUnit : ℝ) * (q : ℝ) ^ 3)) * (cnt1 : ℝ) else 0
  have hcMain_eq : (cMain : ℂ) =
      ((c0 / ((mUnit : ℝ) * (q : ℝ) ^ 3)) : ℂ) * ∑ v0 : Fin 3 → ZMod q, chi (normMod q v0) := by
    by_cases h1 : chi = 1
    · subst h1
      dsimp [cMain]
      simp only [↓reduceIte]
      push_cast
      congr 1
      have hsum : ∑ v0 : Fin 3 → ZMod q, (1 : DirichletCharacter ℂ q) (normMod q v0) = (cnt1 : ℂ) := by
        dsimp [cnt1]
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun v0 _ => ?_
        by_cases hu : IsUnit (normMod q v0)
        · simp only [hu, ↓reduceIte, Nat.cast_one, MulChar.one_apply hu]
        · simp only [hu, ↓reduceIte, Nat.cast_zero, MulChar.map_nonunit _ hu]
      exact hsum.symm
    · dsimp [cMain]
      simp only [h1, ↓reduceIte, sum_chi_normMod_eq_zero chi h1, mul_zero, Complex.ofReal_zero]
  refine ⟨cMain, ?_, ?_, ?_⟩
  · intro hne; dsimp [cMain]; simp only [hne, ↓reduceIte]
  · intro h1
    dsimp [cMain]; simp only [h1, ↓reduceIte]
    have hcnt_pos : 1 ≤ cnt1 := by
      have hv1 : (fun i : Fin 3 => if i = 0 then (1 : ZMod q) else 0) ∈
          Finset.univ.filter (fun v0 : Fin 3 → ZMod q => IsUnit (normMod q v0)) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1coords : (fun i : Fin 3 => if i = 0 then (1 : ZMod q) else 0) =
            fun i => (coordsZ (1 : OK229) i : ZMod q) := by
          have h1eq : (1 : OK229) = fromCoordsZ ![1, 0, 0] := by
            simp [fromCoordsZ]
          ext i
          rw [h1eq, coordsZ_fromCoordsZ]
          fin_cases i <;> simp
        rw [h1coords, normMod_eq_of_coords, map_one, Int.cast_one]
        exact isUnit_one
      exact Finset.one_le_card.mpr ⟨_, hv1⟩
    have hcnt_le : cnt1 ≤ q ^ 3 := by
      calc cnt1 ≤ (Finset.univ : Finset (Fin 3 → ZMod q)).card := Finset.card_filter_le _ _
        _ = q ^ 3 := by simp [ZMod.card]
    constructor
    · have h1r : (1 : ℝ) ≤ (cnt1 : ℝ) := by exact_mod_cast hcnt_pos
      have hcoef : 0 ≤ c0 / ((mUnit : ℝ) * (q : ℝ) ^ 3) := by positivity
      nlinarith
    · have hqr : (cnt1 : ℝ) ≤ (q : ℝ) ^ 3 := by exact_mod_cast hcnt_le
      have hcoef : 0 ≤ c0 / ((mUnit : ℝ) * (q : ℝ) ^ 3) := by positivity
      calc (c0 / ((mUnit : ℝ) * (q : ℝ) ^ 3)) * (cnt1 : ℝ)
          ≤ (c0 / ((mUnit : ℝ) * (q : ℝ) ^ 3)) * (q : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hqr hcoef
        _ = c0 / (mUnit : ℝ) := by field_simp
  · intro M
    rcases Nat.eq_zero_or_pos M with rfl | hM_pos
    · simp only [Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.sum_empty, Nat.cast_zero,
        mul_zero, sub_self, norm_zero]
      positivity
    · have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
      have hM_rpos : (0 : ℝ) < (M : ℝ) := by linarith
      have hid := mUnit_mul_sum_aK_chi chi hM_pos
      have hdiff : (mUnit : ℂ) * ((∑ n ∈ Finset.Icc 1 M, (aK n : ℂ) * chi n) - (cMain : ℂ) * (M : ℂ)) =
          ∑ v0 : Fin 3 → ZMod q,
            (((coneCountRes ((M : ℝ) ^ (1 / 3 : ℝ)) q v0 : ℝ) - (c0 / (q : ℝ) ^ 3) * (M : ℝ) : ℝ) : ℂ) *
              chi (normMod q v0) := by
        rw [mul_sub, hid, hcMain_eq]
        have hmul_sum : (mUnit : ℂ) * (((c0 / ((mUnit : ℝ) * (q : ℝ) ^ 3) : ℝ) : ℂ) *
            (∑ v0 : Fin 3 → ZMod q, chi (normMod q v0)) * (M : ℂ)) =
            ∑ v0 : Fin 3 → ZMod q, (((c0 / (q : ℝ) ^ 3) * (M : ℝ) : ℝ) : ℂ) * chi (normMod q v0) := by
          rw [← Finset.mul_sum]
          have hcoef : (mUnit : ℂ) * ((c0 / ((mUnit : ℝ) * (q : ℝ) ^ 3) : ℝ) : ℂ) * (M : ℂ) =
              (((c0 / (q : ℝ) ^ 3) * (M : ℝ) : ℝ) : ℂ) := by
            have hreal : (mUnit : ℝ) * (c0 / ((mUnit : ℝ) * (q : ℝ) ^ 3)) * (M : ℝ) =
                (c0 / (q : ℝ) ^ 3) * (M : ℝ) := by field_simp
            exact_mod_cast hreal
          calc (mUnit : ℂ) * (((c0 / ((mUnit : ℝ) * (q : ℝ) ^ 3) : ℝ) : ℂ) *
                (∑ v0 : Fin 3 → ZMod q, chi (normMod q v0)) * (M : ℂ))
              = ((mUnit : ℂ) * ((c0 / ((mUnit : ℝ) * (q : ℝ) ^ 3) : ℝ) : ℂ) * (M : ℂ)) *
                  (∑ v0 : Fin 3 → ZMod q, chi (normMod q v0)) := by ring
            _ = (((c0 / (q : ℝ) ^ 3) * (M : ℝ) : ℝ) : ℂ) *
                  (∑ v0 : Fin 3 → ZMod q, chi (normMod q v0)) := by rw [hcoef]
        push_cast at hmul_sum ⊢
        rw [hmul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v0 _ => by push_cast; ring
      have hnorm_mul : (mUnit : ℝ) * ‖(∑ n ∈ Finset.Icc 1 M, (aK n : ℂ) * chi n) - (cMain : ℂ) * (M : ℂ)‖ ≤
          (q : ℝ) ^ 3 * (C1 * (((M : ℝ) ^ (1 / 3 : ℝ) / (q : ℝ)) ^ 2 + 1)) := by
        have hlhs : (mUnit : ℝ) * ‖(∑ n ∈ Finset.Icc 1 M, (aK n : ℂ) * chi n) - (cMain : ℂ) * (M : ℂ)‖ =
            ‖(mUnit : ℂ) * ((∑ n ∈ Finset.Icc 1 M, (aK n : ℂ) * chi n) - (cMain : ℂ) * (M : ℂ))‖ := by
          rw [norm_mul, Complex.norm_natCast]
        rw [hlhs, hdiff]
        calc ‖∑ v0 : Fin 3 → ZMod q,
              (((coneCountRes ((M : ℝ) ^ (1 / 3 : ℝ)) q v0 : ℝ) - (c0 / (q : ℝ) ^ 3) * (M : ℝ) : ℝ) : ℂ) *
                chi (normMod q v0)‖
            ≤ ∑ v0 : Fin 3 → ZMod q,
              ‖(((coneCountRes ((M : ℝ) ^ (1 / 3 : ℝ)) q v0 : ℝ) - (c0 / (q : ℝ) ^ 3) * (M : ℝ) : ℝ) : ℂ) *
                chi (normMod q v0)‖ := norm_sum_le _ _
          _ ≤ ∑ _v0 : Fin 3 → ZMod q, C1 * (((M : ℝ) ^ (1 / 3 : ℝ) / (q : ℝ)) ^ 2 + 1) := by
              refine Finset.sum_le_sum fun v0 _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have hchi_le : ‖chi (normMod q v0)‖ ≤ 1 := norm_dirichletChar_le_one chi (normMod q v0)
              calc |(coneCountRes ((M : ℝ) ^ (1 / 3 : ℝ)) q v0 : ℝ) - (c0 / (q : ℝ) ^ 3) * (M : ℝ)| *
                    ‖chi (normMod q v0)‖
                  ≤ |(coneCountRes ((M : ℝ) ^ (1 / 3 : ℝ)) q v0 : ℝ) - (c0 / (q : ℝ) ^ 3) * (M : ℝ)| * 1 :=
                    mul_le_mul_of_nonneg_left hchi_le (abs_nonneg _)
                _ = |(coneCountRes ((M : ℝ) ^ (1 / 3 : ℝ)) q v0 : ℝ) - (c0 / (q : ℝ) ^ 3) * (M : ℝ)| := mul_one _
                _ ≤ C1 * (((M : ℝ) ^ (1 / 3 : ℝ) / (q : ℝ)) ^ 2 + 1) := hasymp (M : ℝ) hM1 q v0
          _ = (q : ℝ) ^ 3 * (C1 * (((M : ℝ) ^ (1 / 3 : ℝ) / (q : ℝ)) ^ 2 + 1)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
                nsmul_eq_mul, Nat.cast_pow]
      have hpow23 : ((M : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (M : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM_rpos.le]; norm_num
      have hsimp : (q : ℝ) ^ 3 * (C1 * (((M : ℝ) ^ (1 / 3 : ℝ) / (q : ℝ)) ^ 2 + 1)) =
          C1 * ((q : ℝ) * (M : ℝ) ^ (2 / 3 : ℝ) + (q : ℝ) ^ 3) := by
        rw [div_pow, hpow23]; field_simp
      rw [hsimp] at hnorm_mul
      rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos, mul_comm]
      exact hnorm_mul

end

end AlpogeCubic229

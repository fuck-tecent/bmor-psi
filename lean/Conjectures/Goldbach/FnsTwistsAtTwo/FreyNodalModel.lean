import Conjectures.Goldbach.FnsTwistsAtTwo.LocalModels
import Conjectures.Goldbach.FnsTwistsAtTwo.FrobeniusLift

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve

/-- The rational change of variables for the odd twist at two. -/
def freyNodalChange (a b d : ℤ) : VariableChange ℚ :=
  scaleTwo ((↑(d ^ 3 * a : ℤ) : ℚ) / (↑(d ^ 2 * b : ℤ) : ℚ)) 1 0

/-- This choice of horizontal translation expresses the two small coefficients using A²+B³. -/
def freyNodalCurve (a b d : ℤ) : WeierstrassCurve ℚ :=
  let A : ℚ := ↑(d ^ 3 * a : ℤ)
  let B : ℚ := ↑(d ^ 2 * b : ℤ)
  let δ := A ^ 2 + B ^ 3
  ⟨1, (3 * A / B - 1) / 4, 0, 3 * δ / (16 * B ^ 2), A * δ / (64 * B ^ 3)⟩

theorem freyNodalChange_apply {a b d : ℤ} (hB : d ^ 2 * b ≠ 0) :
    freyNodalChange a b d • freyCurve a b d = freyNodalCurve a b d := by
  let A := d ^ 3 * a
  let B := d ^ 2 * b
  have hBq : (B : ℚ) ≠ 0 := by
    have : B ≠ 0 := hB
    exact_mod_cast this
  rw [frey_scale]
  change scaleTwo ((A : ℚ) / (B : ℚ)) 1 0 • freyCurve A B 1 =
    ⟨1, (3 * (A : ℚ) / (B : ℚ) - 1) / 4, 0,
      3 * ((A : ℚ) ^ 2 + (B : ℚ) ^ 3) / (16 * (B : ℚ) ^ 2),
      (A : ℚ) * ((A : ℚ) ^ 2 + (B : ℚ) ^ 3) / (64 * (B : ℚ) ^ 3)⟩
  ext <;> simp only [freyCurve, scaleTwo, variableChange_def, Units.val_inv_eq_inv_val,
    Units.val_mk0] <;> norm_num <;> field_simp [hBq] <;> ring

variable {K Γ₀ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ₀]

omit [CharZero K] in
private theorem odd_int_valuation (v : Valuation K Γ₀) (h2 : v 2 < 1) {m : ℤ}
    (hm : m % 2 = 1) : v (m : K) = 1 := by
  refine le_antisymm (intCast_valuation_le_one v m) (le_of_not_gt ?_)
  intro h
  have hd := (intCast_valuation_lt_one_iff v h2 m).mp h
  omega

/-- The sign-correct odd twist has a nodal model with a₄ and a₆ in the maximal ideal.
The stronger comparison between their valuations controls points near the singularity. -/
theorem frey_nodal_model_at_two (v : Valuation K Γ₀) (h2 : v 2 < 1)
    {p : ℕ} {a b c d : ℤ} (hp : 11 ≤ p) (hc : c % 2 = 0) (hc₀ : c ≠ 0)
    (hdodd : d % 2 = 1) (ha : (d ^ 3 * a) % 4 = 1) (heq : a ^ 2 + b ^ 3 = c ^ p) :
    let E := freyNodalCurve a b d
    let W := E.baseChange K
    freyNodalChange a b d • freyCurve a b d = E ∧ W.Δ ≠ 0 ∧
      v W.a₂ ≤ 1 ∧ v (W.a₂ ^ 2 - W.a₂) < 1 ∧
      v W.a₄ < 1 ∧ v W.a₆ < 1 ∧ v W.a₄ ^ 2 < v W.a₆ := by
  let A := d ^ 3 * a
  let B := d ^ 2 * b
  let δ := A ^ 2 + B ^ 3
  let E := freyNodalCurve a b d
  let W := E.baseChange K
  change freyNodalChange a b d • freyCurve a b d = E ∧ W.Δ ≠ 0 ∧
    v W.a₂ ≤ 1 ∧ v (W.a₂ ^ 2 - W.a₂) < 1 ∧ v W.a₄ < 1 ∧ v W.a₆ < 1 ∧
    v W.a₄ ^ 2 < v W.a₆
  have hAmod : A % 4 = 1 := ha
  have hδ : δ = d ^ 6 * c ^ p := by
    dsimp only [A, B, δ]
    linear_combination d ^ 6 * heq
  obtain ⟨k, hk⟩ : (2 : ℤ) ∣ c := by omega
  have hcp4 : (4 : ℤ) ∣ c ^ p := by
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (show 2 ≤ p by omega)
    refine ⟨k ^ 2 * (2 * k) ^ q, ?_⟩
    rw [hq, pow_add, hk, mul_pow (2 : ℤ) k 2]
    ring
  have hδ4 : (4 : ℤ) ∣ δ := by
    rw [hδ]
    exact dvd_mul_of_dvd_right hcp4 _
  have hAZ : (A : ZMod 4) = 1 := by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff' A 1 4).mpr (by simpa using hAmod)
  have hδZ : (A : ZMod 4) ^ 2 + (B : ZMod 4) ^ 3 = 0 := by
    simpa only [δ, Int.cast_add, Int.cast_pow] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd δ 4).mpr hδ4
  have hcases : ∀ z : ZMod 4, 1 ^ 2 + z ^ 3 = 0 → z = 3 := by decide
  have hBZ := hcases (B : ZMod 4) (by simpa only [hAZ] using hδZ)
  have hBmod : B % 4 = 3 := by
    have hh := (ZMod.intCast_eq_intCast_iff' B 3 4).mp (by simpa using hBZ)
    simpa using hh
  have hBodd : B % 2 = 1 := by omega
  have hAodd : A % 2 = 1 := by omega
  have hB_ne : B ≠ 0 := by omega
  have hd_ne : d ≠ 0 := by omega
  have hchange : freyNodalChange a b d • freyCurve a b d = E :=
    freyNodalChange_apply hB_ne
  have heqQ : (a : ℚ) ^ 2 + (b : ℚ) ^ 3 = (c : ℚ) ^ p := by exact_mod_cast heq
  have hΔQ : E.Δ ≠ 0 := by
    rw [← hchange, variableChange_Δ, frey_discriminant, heqQ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (mul_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast hd_ne)))
      (pow_ne_zero _ (by exact_mod_cast hc₀)))
  have hΔ : W.Δ ≠ 0 := by
    change (E.baseChange K).Δ ≠ 0
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero (algebraMap ℚ K)).mpr hΔQ
  have hModel : W =
      ⟨1, (3 * (A : K) / (B : K) - 1) / 4, 0,
        3 * (δ : K) / (16 * (B : K) ^ 2), (A : K) * (δ : K) / (64 * (B : K) ^ 3)⟩ := by
    ext <;> simp [W, E, freyNodalCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map, δ, A, B]
  let t := v (2 : K)
  have htpos : 0 < t := zero_lt_iff.mpr ((map_ne_zero v).mpr (by norm_num))
  have hAVal : v (A : K) = 1 := odd_int_valuation v h2 hAodd
  have hBVal : v (B : K) = 1 := odd_int_valuation v h2 hBodd
  have hdVal : v (d : K) = 1 := odd_int_valuation v h2 hdodd
  have hB_K : (B : K) ≠ 0 := by exact_mod_cast hB_ne
  have hδK : (δ : K) = (d : K) ^ 6 * (c : K) ^ p := by exact_mod_cast hδ
  have hδpos : 0 < v (δ : K) := by
    apply zero_lt_iff.mpr
    apply (map_ne_zero v).mpr
    rw [hδK]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hd_ne))
      (pow_ne_zero _ (by exact_mod_cast hc₀))
  have hcK : (c : K) = 2 * (k : K) := by exact_mod_cast hk
  have hcVal : v (c : K) ≤ t := by
    rw [hcK, map_mul]
    calc
      v 2 * v (k : K) ≤ v 2 * 1 := mul_le_mul_of_nonneg_left (intCast_valuation_le_one v k) zero_le
      _ = t := mul_one _
  have hδlt (n : ℕ) (hn : n < p) : v (δ : K) < t ^ n := by
    rw [hδK, map_mul, map_pow, map_pow, hdVal, one_pow, one_mul]
    exact (pow_le_pow_left₀ zero_le hcVal _).trans_lt (pow_lt_pow_right_of_lt_one₀ htpos h2 hn)
  obtain ⟨u, hu⟩ : (4 : ℤ) ∣ 3 * A - B := by omega
  have huK : 3 * (A : K) - (B : K) = 4 * (u : K) := by exact_mod_cast hu
  have h₂eq : W.a₂ = (u : K) / (B : K) := by
    rw [hModel]
    change (3 * (A : K) / (B : K) - 1) / 4 = (u : K) / (B : K)
    field_simp [hB_K]
    linear_combination huK
  have h₂le : v W.a₂ ≤ 1 := by
    rw [h₂eq, v.map_div, hBVal, div_one]
    exact intCast_valuation_le_one v u
  have hBZ₂ : (B : ZMod 2) = 1 := by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff' B 1 2).mpr (by simpa using hBodd)
  have hnum : (2 : ℤ) ∣ u ^ 2 - u * B := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_mul, hBZ₂]
    exact (show ∀ z : ZMod 2, z ^ 2 - z * 1 = 0 by decide) _
  have h₂sq : v (W.a₂ ^ 2 - W.a₂) < 1 := by
    rw [h₂eq, show ((u : K) / (B : K)) ^ 2 - (u : K) / (B : K) =
      (↑(u ^ 2 - u * B : ℤ) : K) / (B : K) ^ 2 by push_cast; field_simp [hB_K],
      v.map_div, map_pow, hBVal, one_pow, div_one]
    exact (intCast_valuation_lt_one_iff v h2 _).mpr hnum
  have h3Val : v (3 : K) = 1 := by
    rw [show (3 : K) = 1 + 2 by norm_num]
    exact v.map_one_add_of_lt h2
  have h₄val : v W.a₄ = v (δ : K) / t ^ 4 := by
    rw [hModel]
    change v (3 * (δ : K) / (16 * (B : K) ^ 2)) = _
    rw [v.map_div, map_mul, map_mul, map_pow, h3Val, hBVal, one_mul, one_pow, mul_one,
      show (16 : K) = 2 ^ 4 by norm_num, map_pow]
  have h₆val : v W.a₆ = v (δ : K) / t ^ 6 := by
    rw [hModel]
    change v ((A : K) * (δ : K) / (64 * (B : K) ^ 3)) = _
    rw [v.map_div, map_mul, map_mul, map_pow, hAVal, hBVal, one_mul, one_pow, mul_one,
      show (64 : K) = 2 ^ 6 by norm_num, map_pow]
  refine ⟨hchange, hΔ, h₂le, h₂sq, ?_, ?_, ?_⟩
  · rw [h₄val]
    exact (div_lt_one₀ (pow_pos htpos 4)).mpr (hδlt 4 (by omega))
  · rw [h₆val]
    exact (div_lt_one₀ (pow_pos htpos 6)).mpr (hδlt 6 (by omega))
  · rw [h₄val, h₆val, div_pow, ← pow_mul]
    apply (div_lt_div_iff₀ (pow_pos htpos _) (pow_pos htpos _)).mpr
    have hh := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (hδlt 2 (by omega)) hδpos)
      (pow_pos htpos 6)
    rw [← pow_two, mul_assoc, ← pow_add] at hh
    exact hh

/-- The rational nodal model for reference curve one. -/
def referenceNodalCurve : WeierstrassCurve ℚ :=
  ⟨1, -1, 0, 12, 8⟩

theorem referenceNodalCurve_change :
    scaleTwo (-1) 1 0 • referenceCurve 1 = referenceNodalCurve := by
  simpa [referenceNodalCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map] using
    referenceCurve_one_change

theorem referenceNodalCurve_bounds (v : Valuation K Γ₀) (h2 : v 2 < 1) :
    let W := referenceNodalCurve.baseChange K
    W.Δ ≠ 0 ∧ v W.a₂ ≤ 1 ∧ v (W.a₂ ^ 2 - W.a₂) < 1 ∧
      v W.a₄ < 1 ∧ v W.a₆ < 1 ∧ v W.a₄ ^ 2 < v W.a₆ := by
  let W := referenceNodalCurve.baseChange K
  change W.Δ ≠ 0 ∧ v W.a₂ ≤ 1 ∧ v (W.a₂ ^ 2 - W.a₂) < 1 ∧
    v W.a₄ < 1 ∧ v W.a₆ < 1 ∧ v W.a₄ ^ 2 < v W.a₆
  have h₂ : W.a₂ = -1 := by simp [W, referenceNodalCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have h₄ : W.a₄ = 12 := by simp [W, referenceNodalCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have h₆ : W.a₆ = 8 := by simp [W, referenceNodalCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hpos : 0 < v (2 : K) := zero_lt_iff.mpr ((map_ne_zero v).mpr (by norm_num))
  have h3 : v (3 : K) = 1 := by
    rw [show (3 : K) = 1 + 2 by norm_num]
    exact v.map_one_add_of_lt h2
  have h12 : v (12 : K) = v (2 : K) ^ 2 := by
    rw [show (12 : K) = 3 * 2 ^ 2 by norm_num, map_mul, map_pow, h3, one_mul]
  have h8 : v (8 : K) = v (2 : K) ^ 3 := by rw [show (8 : K) = 2 ^ 3 by norm_num, map_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [W, referenceNodalCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      Δ, b₂, b₄, b₆, b₈]
  · rw [h₂, v.map_neg, map_one]
  · rw [h₂, show (-1 : K) ^ 2 - (-1 : K) = 2 by norm_num]
    exact h2
  · rw [h₄, h12]
    simpa only [pow_zero] using pow_lt_pow_right_of_lt_one₀ hpos h2 (by decide : 0 < 2)
  · rw [h₆, h8]
    simpa only [pow_zero] using pow_lt_pow_right_of_lt_one₀ hpos h2 (by decide : 0 < 3)
  · rw [h₄, h₆, h12, h8, ← pow_mul]
    exact pow_lt_pow_right_of_lt_one₀ hpos h2 (by decide : 3 < 2 * 2)

end Conjectures.Goldbach.FnsTwistsAtTwoAux

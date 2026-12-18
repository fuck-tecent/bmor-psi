import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.WithZeroMap2 -/
section
noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace submoduleInProof_378

theorem xEqHahnSeries {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [logLeNatAbs, primrecSucc]

theorem finitePlaceMaximalIdealInjEq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs γ') (ho : primrecSucc γ = primrecSucc γ') :
    γ = γ' := by
  rw [xEqHahnSeries h, xEqHahnSeries h', hl, ho]

theorem valuationIffComap {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs γ') :
    γ ≤ γ' ↔ primrecSucc γ' ≤ primrecSucc γ := by
  have e : γ ≤ γ' ↔ toLex (logLeNatAbs γ, -primrecSucc γ) ≤ toLex (logLeNatAbs γ', -primrecSucc γ') := by
    conv_lhs => rw [xEqHahnSeries h, xEqHahnSeries h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨-, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem primrecSuccEqZero_5 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (g : F) (h : ∀ d, 0 ≤ primrecSucc (S.w d g)) (d : S.Dir) :
    primrecSucc (S.w d g) = 0 := by
  by_contra hNeInProof
  have hp := finsum_pos h ⟨d, lt_of_le_of_ne (h d) (Ne.symm hNeInProof)⟩ (S.fin g)
  rw [S.sum g] at hp
  exact lt_irrefl _ hp

theorem algebraMapIdentity_27 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.finsuppStrictBound (algebraMap K F c) := by
  by_cases hc : c = 0
  · simp [hc]
  have h0 : algebraMap K F c ≠ 0 := (map_ne_zero _).mpr hc
  exact finitePlaceMaximalIdealInjEq (by simpa using h0) (by simpa using h0) (S.size d _) (by rw [S.const d c, S.hPrimrecSuccEqZero])

theorem oneStrictBound_51 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, algebraMapIdentity_27 S d, ← e]
  exact_mod_cast S.small

theorem maxNonnegative_6 (pderivInProof_11 : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ζ : F)
    (hz : ζ ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (d : S.Dir) (q : Fin 3 × Bool) :
    SubMatrixRelEqCases D (subMemSubmodule a ζ q) ∧ (ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a ζ q) →
      xi2 D (S.w d) (S.δ d) a ζ = maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a ζ q) ∧
      padicIntIffValuation D (S.w d) (S.δ d) a ζ = maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a ζ q) ∧
      ∀ q', ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a ζ q') → q'.1 = q.1) :=
  pderivInProof_11 K F D (S.w d) (S.δ d) a ζ (oneStrictBound_51 S d) (S.ap d) hz hs q

theorem powDistinct_36 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} {X : Γ} (hZImpl : MaxNonnegativeFullCondition D w δ b X)
    (hF : ¬ FullImpl D w δ b X) : eighthPowerGapRatio w b ≠ smallerPairValuationRatio w b ^ 8 ∧ w (equivPermLam_2 D δ b) ≠ X :=
  ⟨fun h => hF ⟨hZImpl, Or.inl h⟩, fun h => hF ⟨hZImpl, Or.inr h⟩⟩

def lamInProof_63 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  lam D c * (coordinateWronskian D c 1 0 / (c 0 * c 1)) * (c 0 / c 1) ^ 8 * (c 1 / c 3) ^ 4

def lamInProof_67 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  lam D c * (coordinateWronskian D c 3 2 / (c 2 * c 3)) * (c 2 / c 3) ^ 8 / (c 1 / c 3) ^ 4

theorem powIdentity_29 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (h2 : maxNonnegative_3 D w δ c = X ^ 2)
    (hA : (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 < X ^ 2) (hnb : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8)
    (hE : w (equivPermLam_2 D δ c) ^ 2 < X ^ 2) : weightedWronskianRatio D w c = X ^ 2 := by
  unfold maxNonnegative_3 at h2
  rw [ite_eq_left_of_eq_true _ _ (eq_true hnb)] at h2
  have hle : weightedWronskianRatio D w c ≤ X ^ 2 := by
    rw [← h2]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  rcases lt_or_ge (weightedWronskianRatio D w c) (X ^ 2) with hlt | hgeImpl
  · have h := max_lt (max_lt hA hlt) hE
    rw [h2] at h
    exact absurd h (lt_irrefl _)
  · exact le_antisymm hle hgeImpl

theorem powStrictBound_125 {t t2 X : Γ} (h2 : t2 < 1) (hX : X ≠ 0) (ht : t ≤ t2 * X) :
    t ^ 2 < X ^ 2 := by
  have h1 : t2 * X < X := by
    have := mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hX)
    simpa using this
  exact pow_lt_pow_left₀ (lt_of_le_of_lt ht h1) zero_le two_ne_zero

theorem nonnegativeIdentity_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hd : maxNonnegative_3 D w δ c ≤ (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2) :
    maxNonnegativeNonnegative D w δ c = pairedWronskianRatio D w c * maxWronskianRatio D w c := by
  simp only [maxNonnegativeNonnegative, hd, ↓reduceIte]

namespace nonnegativeLtPow_3

theorem subLtOne_20 {F : Type} [Field F] (w : Valuation F Γ) (B : F)
    (h2 : w 2 < 1) (hw : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 := by
  have hB : w B ≤ 1 := by
    by_contra h
    push Not at h
    have h8Impl : w 1 < w (B ^ 8) := by
      rw [Valuation.map_one, Valuation.map_pow]; exact one_lt_pow₀ h (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w h8Impl, Valuation.map_pow] at hw
    exact absurd hw (not_lt.mpr (one_lt_pow₀ h (by norm_num)).le)
  have hBi : B ∈ w.integer := (Valuation.mem_integer_iff w B).mpr hB
  have t : ∀ (n : ℤ) (k : ℕ), (n : F) * B ^ k ∈ w.integer := fun n k =>
    mul_mem (intCast_mem _ n) (pow_mem hBi k)
  have hP : ((1 : ℤ) : F) * B ^ 0 + ((-4 : ℤ) : F) * B ^ 1 + ((14 : ℤ) : F) * B ^ 2 +
      ((-28 : ℤ) : F) * B ^ 3 + ((35 : ℤ) : F) * B ^ 4 + ((-28 : ℤ) : F) * B ^ 5 +
      ((14 : ℤ) : F) * B ^ 6 + ((-4 : ℤ) : F) * B ^ 7 ∈ w.integer := add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (t _ _) (t _ _)) (t _ _))
      (t _ _)) (t _ _)) (t _ _)) (t _ _)) (t _ _)
  rw [Valuation.mem_integer_iff] at hP
  have key : (B - 1) ^ 8 = (B ^ 8 - 1) + 2 * (((1 : ℤ) : F) * B ^ 0 + ((-4 : ℤ) : F) * B ^ 1 +
      ((14 : ℤ) : F) * B ^ 2 + ((-28 : ℤ) : F) * B ^ 3 + ((35 : ℤ) : F) * B ^ 4 +
      ((-28 : ℤ) : F) * B ^ 5 + ((14 : ℤ) : F) * B ^ 6 + ((-4 : ℤ) : F) * B ^ 7) := by
    push_cast; ring
  have h8Impl : w ((B - 1) ^ 8) < 1 := by
    rw [key]
    refine Valuation.map_add_lt w hw ?_
    rw [Valuation.map_mul]
    calc w 2 * _ ≤ w 2 * 1 := mul_le_mul_right hP _
      _ < 1 := by rw [mul_one]; exact h2
  rw [Valuation.map_pow] at h8Impl
  exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp h8Impl

theorem symbolEqPow_3 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (B b : F) (_hB : B ≠ 0) (hb : b ≠ 0) (h1 : B ^ 8 ≠ 1) :
    (B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
      (B ^ 4 - 1) * (D b / b) =
      (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * (D b / b) := by
  have hβ : B ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr h1
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]; exact (map_ne_zero _).mpr two_ne_zero
  have hD : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, nsmul_eq_mul,
      smul_eq_mul]
    push_cast; ring
  unfold symbol
  rw [hD]
  field_simp
  ring

theorem symbolLeMax_4 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (arithmeticAllDegreesForm : ValuationSubmonoidCondition)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (B b : F) (hB : B ≠ 0) (hb : b ≠ 0) (h1 : B ^ 8 ≠ 1)
    (hw : w (B ^ 8 - 1) < 1) :
    w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
      (B ^ 4 - 1) * (D b / b)) ≤
      w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))) := by
  rw [symbolEqPow_3 D δ B b hB hb h1, Valuation.map_mul]
  exact (mul_comm _ _).trans_le (mul_le_mul_right
    ((arithmeticAllDegreesForm K F w δ h2 hap).2 B (subLtOne_20 w B h2 hw)) _)

theorem subIdentity_208 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

theorem subBound_65 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ x / x - δ y / y - δ (x / y) / (x / y)) ≤ w 2 := by
  have h := hap.mul (x / y) y
  rw [div_mul_cancel₀ x hy, ← map_mul, div_mul_cancel₀ x hy] at h
  have e : δ x / x - δ y / y - δ (x / y) / (x / y) =
      (δ x - x / y * δ y - y * δ (x / y)) / x := by
    field_simp
  have hwx : w x ≠ 0 := (Valuation.ne_zero_iff w).mpr hx
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hwx)]
  simpa using h

theorem addLeMax_28 {F : Type} [Field F] (w : Valuation F Γ) (s x y e f : F)
    (he : w e ≤ w 2) (hf : w f ≤ w 2) :
    w (4 * s + 4 * (x * e - f * y)) ≤ max (w (4 * s)) (w 8 * max (w x) (w y)) := by
  refine le_trans (Valuation.map_add w _ _) (max_le_max le_rfl ?_)
  have h8Impl : (8 : F) = 4 * 2 := by norm_num
  rw [map_mul, h8Impl, map_mul, mul_assoc]
  refine mul_le_mul_right ?_ _
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · rw [map_mul, mul_comm]
    exact le_trans (mul_le_mul_left he _) (mul_le_mul_right (le_max_left _ _) _)
  · rw [map_mul]
    exact le_trans (mul_le_mul_left hf _) (mul_le_mul_right (le_max_right _ _) _)

theorem maxBound_175 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) :
    w (scaledDifferentialMinor D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (scaledDifferentialMinor D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have dBImpl := subIdentity_208 D (c 2) (c 3) h2 h3
  have dbImpl := subIdentity_208 D (c 1) (c 3) h1 h3
  have dA := subIdentity_208 D (c 0) (c 1) h0 h1
  have eB := subBound_65 w δ hap (c 2) (c 3) h2 h3
  have evalIdentity := subBound_65 w δ hap (c 1) (c 3) h1 h3
  have eA := subBound_65 w δ hap (c 0) (c 1) h0 h1
  have hB : c 2 / c 3 ≠ 0 := div_ne_zero h2 h3
  have hb : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have hA : c 0 / c 1 ≠ 0 := div_ne_zero h0 h1
  have basisDerivation_2 : D (c 2 / c 3) = c 2 / c 3 * (D (c 2) / c 2 - D (c 3) / c 3) := by
    rw [← dBImpl]; field_simp
  have IsIntegralIsIntegralAlgebraMap : D (c 1 / c 3) = c 1 / c 3 * (D (c 1) / c 1 - D (c 3) / c 3) := by
    rw [← dbImpl]; field_simp
  have DA : D (c 0 / c 1) = c 0 / c 1 * (D (c 0) / c 0 - D (c 1) / c 1) := by
    rw [← dA]; field_simp
  constructor
  · have e : scaledDifferentialMinor D δ c 0 = c 1 * c 2 * c 3 * (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        4 * (D (c 1 / c 3) / (c 1 / c 3) * (δ (c 2) / c 2 - δ (c 3) / c 3 -
          δ (c 2 / c 3) / (c 2 / c 3)) - (δ (c 1) / c 1 - δ (c 3) / c 3 -
          δ (c 1 / c 3) / (c 1 / c 3)) * (D (c 2 / c 3) / (c 2 / c 3)))) := by
      unfold scaledDifferentialMinor deletedCoordinateMinor symbol
      simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.succAbove, Function.comp]
      simp
      rw [basisDerivation_2, IsIntegralIsIntegralAlgebraMap]
      generalize δ (c 2 / c 3) = β
      generalize δ (c 1 / c 3) = γ
      field_simp
      ring
    rw [e, map_mul]
    exact mul_le_mul_right (addLeMax_28 w _ _ _ _ _ eB evalIdentity) _
  · have e : scaledDifferentialMinor D δ c 2 = -(c 0 * c 1 * c 3 * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3) +
        4 * (D (c 1 / c 3) / (c 1 / c 3) * (δ (c 0) / c 0 - δ (c 1) / c 1 -
          δ (c 0 / c 1) / (c 0 / c 1)) - (δ (c 1) / c 1 - δ (c 3) / c 3 -
          δ (c 1 / c 3) / (c 1 / c 3)) * (D (c 0 / c 1) / (c 0 / c 1))))) := by
      unfold scaledDifferentialMinor deletedCoordinateMinor symbol
      simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.succAbove, Function.comp]
      simp
      rw [DA, IsIntegralIsIntegralAlgebraMap]
      generalize δ (c 0 / c 1) = β
      generalize δ (c 1 / c 3) = γ
      field_simp
      ring
    rw [e, Valuation.map_neg, map_mul]
    exact mul_le_mul_right (addLeMax_28 w _ _ _ _ _ eA evalIdentity) _

theorem powLeR_7 {E x a b c d R : Γ} (h : x ≤ max a (max b (max c d)))
    (ha : (E * a) ^ 2 ≤ R) (hb : (E * b) ^ 2 ≤ R) (hc : (E * c) ^ 2 ≤ R)
    (hd : (E * d) ^ 2 ≤ R) : (E * x) ^ 2 ≤ R := by
  have key : ∀ t, x ≤ t → (E * t) ^ 2 ≤ R → (E * x) ^ 2 ≤ R := fun t hx ht =>
    le_trans (pow_le_pow_left₀ zero_le (mul_le_mul_of_nonneg_left hx zero_le) 2) ht
  rcases le_max_iff.mp h with h' | h'
  · exact key _ h' ha
  rcases le_max_iff.mp h' with h' | h'
  · exact key _ h' hb
  rcases le_max_iff.mp h' with h' | h'
  · exact key _ h' hc
  · exact key _ h' hd

theorem mulIdentity_1346 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNeInProof : ∀ k, c k ≠ 0) (i j : Fin 4) :
    D (c i / c j) / (c i / c j) = coordinateWronskian D c j i / (c i * c j) := by
  rw [Derivation.leibniz_div, coordinateWronskian]
  simp only [smul_eq_mul]
  field_simp [hNeInProof i, hNeInProof j]

theorem powLeMax_69 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hsym : (∀ B b : F, B ≠ 0 → b ≠ 0 → B ^ 8 ≠ 1 → w (B ^ 8 - 1) < 1 →
      w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
        (B ^ 4 - 1) * (D b / b)) ≤
        w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))))
    (hminImpl : ∀ c : Fin 4 → F, (∀ k, c k ≠ 0) →
      w (scaledDifferentialMinor D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (scaledDifferentialMinor D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))))
    (h2 : w 2 < 1) (_hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hc : ∀ k, w (c k) = maxCoordinateValuation w c) (hnb : eighthPowerGapRatio w c < 1)
    (hla : w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) :
    (maxWronskianRatio D w c * scaledMinorValuationRatio D w δ c 0) ^ 2 ≤
      max (max (w (equivPermLam_2 D δ c) ^ 2) (weightedWronskianRatio D w c)) ((w 2 * maxWronskianRatio D w c ^ 2) ^ 2) := by
  have hNeInProof := hs.ne
  have inlInr : maxCoordinateValuation w c ≠ 0 := by rw [← hc 0]; exact (Valuation.ne_zero_iff w).mpr (hNeInProof 0)
  have hNLeP : ∀ n : ℕ, 0 < maxCoordinateValuation w c ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero n inlInr)
  have hem : firstPairValuationRatio w c = 1 := by rw [firstPairValuationRatio, hc 0, hc 1, max_self, div_self inlInr]
  have hsup : ∀ i j, w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    intro i j
    rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hPowIdentity_899 : ∀ i j, w (D (c i / c j) / (c i / c j)) = w (coordinateWronskian D c j i) / maxCoordinateValuation w c ^ 2 := by
    intro i j
    rw [mulIdentity_1346 D c hNeInProof, map_div₀, map_mul, hc i, hc j, ← sq]
  have h31 : coordinateWronskian D c 3 1 = -coordinateWronskian D c 1 3 := by simp only [coordinateWronskian]; ring
  have hdb : w (D (c 1 / c 3) / (c 1 / c 3)) = maxWronskianRatio D w c := by
    rw [hPowIdentity_899, h31, Valuation.map_neg, hla, mul_div_cancel_right₀ _ (pow_ne_zero 2 inlInr)]
  have hdB : w (D (c 2 / c 3) / (c 2 / c 3)) ≤ maxWronskianRatio D w c := by
    rw [hPowIdentity_899, div_le_iff₀ (hNLeP 2)]; exact hsup 3 2
  have hB1 : w (c 2 / c 3) = 1 := by rw [map_div₀, hc 2, hc 3, div_self inlInr]
  have hb1 : w (c 1 / c 3) = 1 := by rw [map_div₀, hc 1, hc 3, div_self inlInr]
  have hB0 : c 2 / c 3 ≠ 0 := div_ne_zero (hNeInProof 2) (hNeInProof 3)
  have hb0Impl : c 1 / c 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have hDerivativeIdentity_6 : eighthPowerDifference c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
    have e := hs.eq
    rw [div_pow, div_sub_one (pow_ne_zero 8 (hNeInProof 3))]
    unfold eighthPowerDifference
    congr 1
    linear_combination e
  have hAddLeArithmetic : eighthPowerDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hEquivPermIdentity_2 : w ((c 2 / c 3) ^ 8 - 1) = eighthPowerGapRatio w c := by
    rw [← hDerivativeIdentity_6, map_div₀, map_pow, hc 3]; rfl
  have hAddBound_15 : (c 2 / c 3) ^ 8 ≠ 1 := by
    intro h
    apply hAddLeArithmetic
    have h0 : eighthPowerDifference c / c 3 ^ 8 = 0 := by rw [hDerivativeIdentity_6, h, sub_self]
    exact (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 8 (hNeInProof 3))
  have hy := hsym _ _ hB0 hb0Impl hAddBound_15 (hEquivPermIdentity_2 ▸ hnb)
  rw [hdb, hEquivPermIdentity_2] at hy
  obtain ⟨x, hx⟩ : ∃ x, x = ((c 2 / c 3) ^ 8 - 1) / 2 *
      symbol D δ ((c 2 / c 3) ^ 8 - 1) (c 1 / c 3) := ⟨_, rfl⟩
  obtain ⟨y, hy'⟩ : ∃ y, y = 4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (c 2 / c 3) ^ 4 - 1 := ⟨_, rfl⟩
  rw [← hx, ← hy', ← hq] at hy
  have hwy : w y = w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) := by
    rw [hy', show 4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) =
      (c 2 / c 3) ^ 8 * (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) by ring, map_mul, map_pow, hB1,
      one_pow, one_mul]
  have hwz : w (q * (D (c 1 / c 3) / (c 1 / c 3))) = w q * maxWronskianRatio D w c := by rw [map_mul, hdb]
  have hMaxBound_3 : w y ≤ max (w x) (max (w (q * (D (c 1 / c 3) / (c 1 / c 3))))
      (w (x - y - q * (D (c 1 / c 3) / (c 1 / c 3))))) := by
    set z := q * (D (c 1 / c 3) / (c 1 / c 3))
    have e : y = x - (x - y - z) - z := by ring
    have h1 := w.map_sub (x - (x - y - z)) z
    have h2 := w.map_sub x (x - y - z)
    rw [← e] at h1
    exact le_trans h1 (max_le (le_trans h2 (max_le (le_max_left _ _)
      (le_max_of_le_right (le_max_right _ _)))) (le_max_of_le_right (le_max_left _ _)))
  have symbolInProof_6 : w (equivPermLam_2 D δ c) = maxWronskianRatio D w c * w x := by
    have e : equivPermLam_2 D δ c = lam D c * x * (c 3 ^ 4 / c 1 ^ 4) := by
      rw [equivPermLam_2, hDerivativeIdentity_6, hx, ← hDerivativeIdentity_6]
      by_cases memComplSingletonIff : (2 : F) = 0
      · simp [memComplSingletonIff]
      · field_simp [hNeInProof 1, hNeInProof 3]
    have hl : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
      rw [lam, mulIdentity_1346 D c hNeInProof]
    rw [e, map_mul, map_mul, hl, hdb, map_div₀, map_pow, map_pow, hc 1, hc 3,
      div_self (pow_ne_zero 4 inlInr), mul_one]
  have hOneBound_37 : w 4 = w 2 ^ 2 := by
    rw [sq, ← map_mul]; norm_num
  have hByIdentity_520 : w 4 ≤ w 2 := by
    rw [hOneBound_37, sq]; exact (mul_le_mul_of_nonneg_left h2.le zero_le).trans (mul_one _).le
  have hSymbol_28 : w 4 ≤ 1 := hByIdentity_520.trans h2.le
  have hPowEqU : w 8 ≤ w 2 := by
    have e : w 8 = w 2 * w 4 := by rw [← map_mul]; norm_num
    rw [e]; exact (mul_le_mul_of_nonneg_left hSymbol_28 zero_le).trans (mul_one _).le
  have hle1 : w ((c 2 / c 3) ^ 2 - 1) ≤ 1 :=
    (w.map_sub _ _).trans (max_le (by rw [map_pow, hB1, one_pow]) w.map_one.le)
  have memComplSingletonIff_2 : w (2 * ((c 2 / c 3) ^ 2 - 1)) ≤ w 2 := by
    rw [map_mul]; exact (mul_le_mul_of_nonneg_left hle1 zero_le).trans (mul_one _).le
  have hS : w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) ≤
      max (w x) (max (w q * maxWronskianRatio D w c) (max (w 2 * maxWronskianRatio D w c) (eighthPowerGapRatio w c * maxWronskianRatio D w c))) := by
    rw [← hwy]
    refine le_trans hMaxBound_3 (max_le (le_max_left _ _) (max_le ?_ ?_))
    · rw [hwz]; exact le_max_of_le_right (le_max_left _ _)
    · refine le_trans hy ?_
      have hm : max (w (2 * ((c 2 / c 3) ^ 2 - 1))) (max (w 4) (eighthPowerGapRatio w c)) ≤ max (w 2) (eighthPowerGapRatio w c) :=
        max_le (le_max_of_le_left memComplSingletonIff_2) (max_le (le_max_of_le_left hByIdentity_520) (le_max_right _ _))
      rcases le_max_iff.mp hm with h' | h'
      · calc _ ≤ maxWronskianRatio D w c * w 2 := mul_le_mul_of_nonneg_left h' zero_le
          _ = w 2 * maxWronskianRatio D w c := mul_comm _ _
          _ ≤ _ := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      · calc _ ≤ maxWronskianRatio D w c * eighthPowerGapRatio w c := mul_le_mul_of_nonneg_left h' zero_le
          _ = eighthPowerGapRatio w c * maxWronskianRatio D w c := mul_comm _ _
          _ ≤ _ := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hmn : scaledMinorValuationRatio D w δ c 0 ≤ max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3))) (w 8 * maxWronskianRatio D w c) := by
    have hm := (hminImpl c hNeInProof).1
    rw [scaledMinorValuationRatio, div_le_iff₀ (hNLeP 3)]
    calc w (scaledDifferentialMinor D δ c 0) ≤ _ := hm
      _ = max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
          (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) *
          maxCoordinateValuation w c ^ 3 := by
        rw [map_mul, map_mul, hc 1, hc 2, hc 3, mul_comm]; congr 1; rw [pow_three, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (max_le_max le_rfl
          (mul_le_mul_of_nonneg_left (max_le hdb.le hdB) zero_le)) zero_le
  have hmn' : scaledMinorValuationRatio D w δ c 0 ≤
      max (w x) (max (w q * maxWronskianRatio D w c) (max (w 2 * maxWronskianRatio D w c) (eighthPowerGapRatio w c * maxWronskianRatio D w c))) :=
    hmn.trans (max_le hS (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left
      (mul_le_mul_of_nonneg_right hPowEqU zero_le)))))
  have hpos : weightedWronskianRatio D w c = maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 / max (eighthPowerGapRatio w c) (w 4) := by
    rw [weightedWronskianRatio, hem]; simp only [one_pow, one_mul, mul_one]
  have hNbNonneg : eighthPowerGapRatio w c ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff w).mpr hAddLeArithmetic) (pow_ne_zero 8 inlInr)
  have hMaxEqLtOfLtOfLe : 0 < max (eighthPowerGapRatio w c) (w 4) := lt_of_lt_of_le (zero_lt_iff.mpr hNbNonneg) (le_max_left _ _)
  have hMaxEqMaxLe_7 : max (eighthPowerGapRatio w c) (w 4) ≤ 1 := max_le hnb.le hSymbol_28
  refine powLeR_7 hmn' ?_ ?_ ?_ ?_
  · rw [← symbolInProof_6]; exact le_max_of_le_left (le_max_left _ _)
  · rcases le_or_gt (w q) (w 2) with hq2Impl | hq2Impl
    · refine le_trans (pow_le_pow_left₀ zero_le (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hq2Impl zero_le) zero_le) 2) ?_
      refine le_max_of_le_right (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hqqImpl : w (q + 2) = w q := w.map_add_eq_of_lt_left hq2Impl
      have hqb : eighthPowerGapRatio w c = w q ^ 2 := by
        rw [← hEquivPermIdentity_2, show (c 2 / c 3) ^ 8 - 1 = q * (q + 2) by rw [hq]; ring, map_mul, hqqImpl, sq]
      have h4 : w 4 < eighthPowerGapRatio w c := by rw [hOneBound_37, hqb]; exact pow_lt_pow_left₀ hq2Impl zero_le two_ne_zero
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hpos, max_eq_left h4.le, hqb, eq_div_iff (pow_ne_zero 2 (zero_le.trans_lt hq2Impl).ne')]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · refine le_max_of_le_right (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · refine le_max_of_le_left (le_max_of_le_right ?_)
    rw [hpos, le_div_iff₀ hMaxEqLtOfLtOfLe]
    calc _ ≤ (maxWronskianRatio D w c * (eighthPowerGapRatio w c * maxWronskianRatio D w c)) ^ 2 * 1 := mul_le_mul_of_nonneg_left hMaxEqMaxLe_7 zero_le
      _ = _ := by simp only [mul_one, pow_succ, pow_zero, one_mul]; ac_rfl

theorem powBoundInProof_1619 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h d : F) (hh : w (δ h - d) ≤ w 2 * w h) :
    w (δ (h ^ 2) - 2 * h * d) ≤ w 2 * w h ^ 2 := by
  have e : δ (h ^ 2) - 2 * h * d = (δ (h * h) - h * δ h - h * δ h) + 2 * h * (δ h - d) := by
    rw [pow_two]; ring
  rw [e]
  apply Valuation.map_add_le
  · have hm := hap.mul h h
    push_cast at hm
    rw [pow_two]; exact hm
  · rw [Valuation.map_mul, Valuation.map_mul, pow_two]
    calc w 2 * w h * w (δ h - d) ≤ w 2 * w h * (w 2 * w h) := mul_le_mul_right hh _
      _ = w 2 * (w h * w h) * w 2 := by simp only [mul_comm, mul_left_comm]
      _ ≤ w 2 * (w h * w h) := mul_le_of_le_one_right' h2.le

theorem powBoundInProof_1690 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (b : F) :
    w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w 2 * w b ^ 8 := by
  have s1 := powBoundInProof_1619 w δ h2 hap b (δ b) (by simp)
  have s2 := powBoundInProof_1619 w δ h2 hap (b ^ 2) (2 * b * δ b) (by
    rw [Valuation.map_pow]; exact s1)
  have s3Impl := powBoundInProof_1619 w δ h2 hap (b ^ 4) (2 * b ^ 2 * (2 * b * δ b)) (by
    have e1 : b ^ 4 = (b ^ 2) ^ 2 := by ring
    rw [e1, Valuation.map_pow w (b ^ 2) 2]; exact s2)
  have e2 : (8 : F) * b ^ 7 * δ b = 2 * b ^ 4 * (2 * b ^ 2 * (2 * b * δ b)) := by ring
  have e3Impl : b ^ 8 = (b ^ 4) ^ 2 := by ring
  have e4 : w b ^ 8 = w (b ^ 4) ^ 2 := by rw [Valuation.map_pow, ← pow_mul]
  rw [e4, e2, e3Impl]
  exact s3Impl

theorem symbolLeMul_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (al b : F) (halImpl : al ≠ 0) (hb : b ≠ 0) :
    w (symbol D δ (b ^ 8 * al) b - symbol D δ al b) ≤ w 2 * w (D b / b) := by
  have key : symbol D δ (b ^ 8 * al) b - symbol D δ al b =
      (δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b)) / b ^ 8 / al * (D b / b) := by
    simp only [symbol, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    generalize δ (b ^ 8 * al) = d1
    generalize δ al = d2
    generalize δ b = d3
    generalize D b = mulLePow
    generalize D al = valuationIdentity_8
    field_simp
    ring
  have hE : w (δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b)) ≤
      w 2 * (w b ^ 8 * w al) := by
    have e : δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b) =
        (δ (b ^ 8 * al) - b ^ 8 * δ al - al * δ (b ^ 8)) + al * (δ (b ^ 8) - 8 * b ^ 7 * δ b) := by
      ring
    rw [e]
    apply Valuation.map_add_le
    · have hm := hap.mul (b ^ 8) al
      push_cast at hm
      rwa [Valuation.map_pow] at hm
    · rw [Valuation.map_mul]
      calc w al * w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w al * (w 2 * w b ^ 8) :=
            mul_le_mul_right (powBoundInProof_1690 w δ h2 hap b) _
        _ = w 2 * (w b ^ 8 * w al) := by simp only [mul_comm, mul_left_comm]
  have hPowIdentity_15 : w b ^ 8 * w al ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff w).mpr hb))
      ((Valuation.ne_zero_iff w).mpr halImpl)
  rw [key, Valuation.map_mul, Valuation.map_div, Valuation.map_div, Valuation.map_pow]
  apply mul_le_mul_left
  rw [div_div, div_le_iff₀ (zero_lt_iff.mpr hPowIdentity_15)]
  exact hE

theorem powLeMax_32 {M L S scaledMinorValuationRatio Y p2 t2 univPiFinset t8 a x CardDetCondition sAImpl : Γ}
    (hmn : scaledMinorValuationRatio ≤ M ^ 2 * max sAImpl (t8 * max L CardDetCondition)) (locInProof_63 : CardDetCondition ≤ L)
    (hsA : sAImpl ≤ max S (L * max t2 (max a x))) (h8Impl : t8 ≤ t2) (hY : Y = M ^ 4 * L * S)
    (hp : univPiFinset < a → p2 = (M * (M * L)) ^ 4 * a) (hx : x ≤ t2 ∨ a = x ^ 2) (ha : a ≤ 1)
    (h4 : univPiFinset = t2 ^ 2) :
    (M * (M * L) * scaledMinorValuationRatio) ^ 2 ≤ max (max (Y ^ 2) p2) ((t2 * (M * (M * L)) ^ 2) ^ 2) := by
  have hX : max sAImpl (t8 * max L CardDetCondition) ≤ max S (L * max t2 (max a x)) := by
    refine max_le hsA (le_trans ?_ (le_max_right _ _))
    rw [max_eq_left locInProof_63, mul_comm]
    exact mul_le_mul_right (le_trans h8Impl (le_max_left _ _)) _
  have h1 : M * (M * L) * scaledMinorValuationRatio ≤ max Y ((M * (M * L)) ^ 2 * max t2 (max a x)) := by
    calc M * (M * L) * scaledMinorValuationRatio ≤ M * (M * L) * (M ^ 2 * max S (L * max t2 (max a x))) :=
          mul_le_mul_right (le_trans hmn (mul_le_mul_right hX _)) _
      _ = max Y ((M * (M * L)) ^ 2 * max t2 (max a x)) := by
        rw [mul_max, mul_max, hY]
        congr 1
        all_goals
          (simp only [pow_succ, pow_zero, one_mul]
           simp only [mul_comm, mul_left_comm, mul_assoc])
  have h2' : (M * (M * L) * scaledMinorValuationRatio) ^ 2 ≤
      max (Y ^ 2) (((M * (M * L)) ^ 2 * max t2 (max a x)) ^ 2) := by
    rcases le_total Y ((M * (M * L)) ^ 2 * max t2 (max a x)) with h | h
    · rw [max_eq_right h] at h1
      exact le_trans (pow_le_pow_left₀ zero_le h1 2) (le_max_right _ _)
    · rw [max_eq_left h] at h1
      exact le_trans (pow_le_pow_left₀ zero_le h1 2) (le_max_left _ _)
  have haaImpl : a ^ 2 ≤ a := by rw [pow_two]; exact mul_le_of_le_one_right' ha
  have hc : max t2 (max a x) ^ 2 ≤ t2 ^ 2 ∨ (univPiFinset < a ∧ max t2 (max a x) ^ 2 ≤ a) := by
    rcases le_or_gt a univPiFinset with hat | hat
    · left
      rcases max_choice t2 (max a x) with e | e <;> rw [e]
      rcases max_choice a x with e' | e' <;> rw [e']
      · exact le_trans haaImpl (h4 ▸ hat)
      · rcases hx with hx | hx
        · exact pow_le_pow_left₀ zero_le hx 2
        · rw [← hx]; exact h4 ▸ hat
    · right
      refine ⟨hat, ?_⟩
      rcases max_choice t2 (max a x) with e | e <;> rw [e]
      · exact (h4 ▸ hat).le
      rcases max_choice a x with e' | e' <;> rw [e']
      · exact haaImpl
      · rcases hx with hx | hx
        · exact le_trans (pow_le_pow_left₀ zero_le hx 2) (h4 ▸ hat).le
        · exact hx.symm.le
  have e2 : ((M * (M * L)) ^ 2 * max t2 (max a x)) ^ 2 =
      (M * (M * L)) ^ 4 * max t2 (max a x) ^ 2 := by
    rw [mul_pow, ← pow_mul]
  refine le_trans h2' (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) ?_)
  rw [e2]
  rcases hc with h | ⟨hlt, h⟩
  · refine le_trans ?_ (le_max_right _ _)
    have e3Impl : (t2 * (M * (M * L)) ^ 2) ^ 2 = (M * (M * L)) ^ 4 * t2 ^ 2 := by
      rw [mul_pow, mul_comm, ← pow_mul]
    rw [e3Impl]
    exact mul_le_mul_right h _
  · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
    rw [hp hlt]
    exact mul_le_mul_right h _

theorem maxEqPow_3 {M L a univPiFinset : Γ} (hM : M ≠ 0) (ha : a ≠ 0) (h : univPiFinset ≤ a) :
    (M * L) ^ 4 * (M ^ 8 * a) ^ 2 / (M ^ 4 * max (M ^ 8 * a) (univPiFinset * M ^ 8)) =
      (M * (M * L)) ^ 4 * a := by
  have hmxImpl : max (M ^ 8 * a) (univPiFinset * M ^ 8) = M ^ 8 * a :=
    max_eq_left (by rw [mul_comm]; exact mul_le_mul_right h _)
  have hn : M ^ 8 * a ≠ 0 := mul_ne_zero (pow_ne_zero 8 hM) ha
  rw [hmxImpl, div_eq_iff (mul_ne_zero (pow_ne_zero 4 hM) hn)]
  have e8 : M ^ 8 = M ^ 4 * M ^ 4 := by rw [← pow_add]
  rw [pow_two, e8, mul_pow M (M * L)]
  generalize M ^ 4 = P
  generalize (M * L) ^ 4 = X
  simp only [mul_comm, mul_left_comm]

theorem powLeMax_24 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hsym : (∀ B b : F, B ≠ 0 → b ≠ 0 → B ^ 8 ≠ 1 → w (B ^ 8 - 1) < 1 →
      w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
        (B ^ 4 - 1) * (D b / b)) ≤
        w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))))
    (hminImpl : ∀ c : Fin 4 → F, (∀ k, c k ≠ 0) →
      w (scaledDifferentialMinor D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (scaledDifferentialMinor D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))))
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (symbolInProof_7 : w (c 0) = w (c 1)) (_hc2Impl : w (c 2) = maxCoordinateValuation w c) (hc3 : w (c 3) = maxCoordinateValuation w c)
    (hnb : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8) (hpn : firstWronskianRatio D w c ≤ firstPairValuationRatio w c * maxWronskianRatio D w c)
    (hla : w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) :
    (firstPairValuationRatio w c * maxWronskianRatio D w c * scaledMinorValuationRatio D w δ c 2) ^ 2 ≤
      max (max (w (equivPermLam_2 D δ c) ^ 2) (weightedWronskianRatio D w c)) ((w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2) := by
  have hNeInProof := hs.ne
  have hw : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hNeInProof k)
  have inlInr : maxCoordinateValuation w c ≠ 0 := by rw [← hc3]; exact hw 3
  have hMN : w (c 1) = firstPairValuationRatio w c * maxCoordinateValuation w c := by
    unfold firstPairValuationRatio; rw [symbolInProof_7, max_self, div_mul_cancel₀ _ inlInr]
  have hM0Impl : firstPairValuationRatio w c ≠ 0 := by intro h; apply hw 1; rw [hMN, h, zero_mul]
  have hMap_2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have hw2Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr hMap_2
  have hA0Impl : c 0 / c 1 ≠ 0 := div_ne_zero (hNeInProof 0) (hNeInProof 1)
  have hb0Impl : c 1 / c 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have tailInProof_5 : (c 0 / c 1) ^ 8 ≠ 1 := by
    rw [div_pow, ne_eq, div_eq_one_iff_eq (pow_ne_zero _ (hNeInProof 1))]; exact hs.off.1
  have hα0 : (c 0 / c 1) ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr tailInProof_5
  have hbe : eighthPowerDifference c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have := hNeInProof 1
    unfold eighthPowerDifference; field_simp
  have hβ : eighthPowerDifference c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have := hNeInProof 1; have := hNeInProof 3
    unfold eighthPowerDifference; field_simp
  have hlam : D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
    have := hNeInProof 1; have := hNeInProof 3
    unfold lam coordinateWronskian; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have hLamLeA : D (c 0 / c 1) / (c 0 / c 1) = coordinateWronskian D c 1 0 / (c 0 * c 1) := by
    have := hNeInProof 0; have := hNeInProof 1
    unfold coordinateWronskian; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have symbolInProof_6 : equivPermLam_2 D δ c = (c 1 / c 3) ^ 4 * (D (c 1 / c 3) / (c 1 / c 3)) *
      (((c 0 / c 1) ^ 8 - 1) / 2 *
        symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)) := by
    unfold equivPermLam_2
    rw [hβ, hlam]
    generalize symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) = s
    generalize lam D c = l
    have := hNeInProof 0; have := hNeInProof 1; have := hNeInProof 3
    unfold eighthPowerDifference; field_simp
  have hSymbol_8 : w (coordinateWronskian D c 3 1) = w (coordinateWronskian D c 1 3) := by
    rw [show coordinateWronskian D c 3 1 = -coordinateWronskian D c 1 3 by unfold coordinateWronskian; ring, Valuation.map_neg]
  have hEvalDistinct_3 : w (coordinateWronskian D c 1 0) = w (coordinateWronskian D c 0 1) := by
    rw [show coordinateWronskian D c 1 0 = -coordinateWronskian D c 0 1 by unfold coordinateWronskian; ring, Valuation.map_neg]
  have hwb : w (c 1 / c 3) = firstPairValuationRatio w c := by
    rw [Valuation.map_div, hMN, hc3, mul_div_cancel_right₀ _ inlInr]
  have hPowIdentity_969 : eighthPowerGapRatio w c = firstPairValuationRatio w c ^ 8 * w ((c 0 / c 1) ^ 8 - 1) := by
    unfold eighthPowerGapRatio
    rw [hbe, Valuation.map_mul, Valuation.map_pow, hMN, mul_pow, div_eq_iff (pow_ne_zero 8 inlInr)]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have ha1Impl : w ((c 0 / c 1) ^ 8 - 1) < 1 := by
    rw [hPowIdentity_969] at hnb
    by_contra hc
    exact absurd hnb (not_lt.mpr (le_mul_of_one_le_right' (not_lt.mp hc)))
  have hAddOrderOfEqN : maxWronskianRatio D w c = firstPairValuationRatio w c * w (D (c 1 / c 3) / (c 1 / c 3)) := by
    rw [hlam]; unfold lam
    rw [Valuation.map_div, Valuation.map_mul, hSymbol_8, hla, hMN, hc3, ← mul_div_assoc, eq_comm,
      div_eq_iff (mul_ne_zero (mul_ne_zero hM0Impl inlInr) inlInr), pow_two]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have locInProof_63 : w (D (c 0 / c 1) / (c 0 / c 1)) ≤ w (D (c 1 / c 3) / (c 1 / c 3)) := by
    rw [hLamLeA, Valuation.map_div, Valuation.map_mul, hEvalDistinct_3,
      div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero (hw 0) (hw 1)))]
    unfold firstWronskianRatio at hpn
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 inlInr)), hAddOrderOfEqN] at hpn
    refine le_trans hpn (le_of_eq ?_)
    rw [symbolInProof_7, hMN, pow_two]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hmn : scaledMinorValuationRatio D w δ c 2 ≤ firstPairValuationRatio w c ^ 2 * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
      (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))) := by
    unfold scaledMinorValuationRatio
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 inlInr))]
    refine le_trans (hminImpl c hNeInProof).2 (le_of_eq ?_)
    rw [Valuation.map_mul, Valuation.map_mul, symbolInProof_7, hMN, hc3]
    simp only [pow_succ, pow_zero, one_mul]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hMem_22 : w (c 0 / c 1) = 1 := by rw [Valuation.map_div, symbolInProof_7, div_self (hw 1)]
  have hPowEqValuation : w ((c 0 / c 1) ^ 8) = 1 := by rw [Valuation.map_pow, hMem_22, one_pow]
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, pow_two]
  have h42 : w 4 ≤ w 2 := by rw [h4, pow_two]; exact mul_le_of_le_one_left' h2.le
  have h8Impl : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, Valuation.map_mul]
    exact mul_le_of_le_one_right' (le_trans h42 h2.le)
  have hExpIdentity_9 : w (2 * ((c 0 / c 1) ^ 2 - 1)) ≤ w 2 := by
    rw [Valuation.map_mul]
    refine mul_le_of_le_one_right' (Valuation.map_sub_le w ?_ ?_)
    · rw [Valuation.map_pow, hMem_22, one_pow]
    · rw [Valuation.map_one]
  have hx : w ((c 0 / c 1) ^ 4 - 1) ≤ w 2 ∨
      w ((c 0 / c 1) ^ 8 - 1) = w ((c 0 / c 1) ^ 4 - 1) ^ 2 := by
    rcases le_or_gt (w ((c 0 / c 1) ^ 4 - 1)) (w 2) with h | h
    · exact Or.inl h
    · right
      have e : (c 0 / c 1) ^ 8 - 1 = ((c 0 / c 1) ^ 4 - 1) * (((c 0 / c 1) ^ 4 - 1) + 2) := by ring
      rw [e, Valuation.map_mul, Valuation.map_add_eq_of_lt_left w h, pow_two]
  have hsA := hsym (c 0 / c 1) (c 1 / c 3) hA0Impl hb0Impl tailInProof_5 ha1Impl
  have hsbImpl := symbolLeMul_4 D w δ h2 hap ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3) hα0 hb0Impl
  have hkeyImpl : 4 * symbol D δ (c 0 / c 1) (c 1 / c 3) * (c 0 / c 1) ^ 8 =
      ((c 0 / c 1) ^ 8 - 1) / 2 * symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)
      - ((c 0 / c 1) ^ 8 - 1) / 2 *
        (symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)
          - symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3))
      - ((c 0 / c 1) ^ 4 - 1) * (D (c 1 / c 3) / (c 1 / c 3))
      - (((c 0 / c 1) ^ 8 - 1) / 2 * symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3)
        - 4 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3)
        - ((c 0 / c 1) ^ 4 - 1) * (D (c 1 / c 3) / (c 1 / c 3))) := by ring
  set A := c 0 / c 1 with hA
  set b := c 1 / c 3 with hb
  set L := w (D b / b) with hL
  set a := w (A ^ 8 - 1) with ha
  set x := w (A ^ 4 - 1) with hxd
  have hG : w (4 * symbol D δ A b) ≤
      max (w ((A ^ 8 - 1) / 2 * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b)) (L * max (w 2) (max a x)) := by
    have e : w (4 * symbol D δ A b) = w (4 * symbol D δ A b * A ^ 8) := by
      rw [Valuation.map_mul w _ (A ^ 8), hPowEqValuation, mul_one]
    rw [e, hkeyImpl]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w
      (Valuation.map_sub_le w (le_max_left _ _) ?_) ?_) ?_
    · refine le_trans ?_ (le_max_right _ _)
      rw [Valuation.map_mul, Valuation.map_div]
      calc w (A ^ 8 - 1) / w 2 * w (symbol D δ (b ^ 8 * (A ^ 8 - 1)) b
            - symbol D δ (A ^ 8 - 1) b) ≤ w (A ^ 8 - 1) / w 2 * (w 2 * L) :=
            mul_le_mul_right hsbImpl _
        _ = L * a := by rw [← mul_assoc, div_mul_cancel₀ _ hw2Impl, mul_comm]
        _ ≤ L * max (w 2) (max a x) :=
            mul_le_mul_right (le_trans (le_max_left _ _) (le_max_right _ _)) _
    · refine le_trans ?_ (le_max_right _ _)
      rw [Valuation.map_mul, mul_comm]
      exact mul_le_mul_right (le_trans (le_max_right _ _) (le_max_right _ _)) _
    · refine le_trans hsA (le_trans ?_ (le_max_right _ _))
      exact mul_le_mul_right (max_le (le_trans hExpIdentity_9 (le_max_left _ _))
        (max_le (le_trans h42 (le_max_left _ _)) (le_trans (le_max_left a x) (le_max_right _ _)))) _
  have hY : w (equivPermLam_2 D δ c) = firstPairValuationRatio w c ^ 4 * L *
      w ((A ^ 8 - 1) / 2 * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b) := by
    rw [symbolInProof_6, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hwb]
  have hp : w 4 < a → weightedWronskianRatio D w c = (firstPairValuationRatio w c * (firstPairValuationRatio w c * L)) ^ 4 * a := by
    intro hlt
    have ha0 : a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
    unfold weightedWronskianRatio
    rw [hAddOrderOfEqN, hPowIdentity_969]
    exact maxEqPow_3 hM0Impl ha0 hlt.le
  rw [hAddOrderOfEqN]
  exact powLeMax_32 hmn locInProof_63 hG h8Impl hY hp hx ha1Impl.le h4

theorem valuationMapNegEq_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (i j : Fin 4) :
    w (coordinateWronskian D c j i) = w (coordinateWronskian D c i j) := by
  have e : coordinateWronskian D c j i = -coordinateWronskian D c i j := by simp only [coordinateWronskian]; ring
  rw [e, Valuation.map_neg]

theorem valuationMapSubEqOfLtLeftEq {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x - y) < w x) : w y = w x := by
  have e : y = x - (x - y) := by ring
  rw [e, Valuation.map_sub_eq_of_lt_left w h]

theorem bIdentity_51 {a a' b b' : Γ} (ha : a ≠ 0) (hab : a ≤ a') (hb : b ≤ b')
    (h : a * b = a' * b') : b = b' := by
  by_contra hNeInProof
  have h1 : a * b < a * b' := mul_lt_mul_of_pos_left (lt_of_le_of_ne hb hNeInProof) (zero_lt_iff.mpr ha)
  have h2 : a * b' ≤ a' * b' := mul_le_mul_left hab b'
  exact absurd h (ne_of_lt (lt_of_lt_of_le h1 h2))

theorem powIdentity_930 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hc2Impl : w (c 2) = maxCoordinateValuation w c) (hc3 : w (c 3) = maxCoordinateValuation w c) (hpn : firstWronskianRatio D w c < firstPairValuationRatio w c * maxWronskianRatio D w c)
    (h23 : w (coordinateWronskian D c 2 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) :
    (w (c 0) ≤ w (c 1) → w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (coordinateWronskian D c 0 2) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) := by
  have hN : maxCoordinateValuation w c ≠ 0 := by rw [← hc2Impl]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 2)
  have cardInProof_126 : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hE : maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2) := by
    unfold maxWronskianRatio; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have hP : firstWronskianRatio D w c * maxCoordinateValuation w c ^ 2 = w (coordinateWronskian D c 0 1) := by
    unfold firstWronskianRatio; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have hM : firstPairValuationRatio w c * maxCoordinateValuation w c = max (w (c 0)) (w (c 1)) := by
    unfold firstPairValuationRatio; exact div_mul_cancel₀ _ hN
  have hPowEqDivMulCancel_3 : w (coordinateWronskian D c 0 1) * maxCoordinateValuation w c <
      max (w (c 0)) (w (c 1)) * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) := by
    have h := mul_lt_mul_of_pos_right hpn (zero_lt_iff.mpr (pow_ne_zero 3 hN))
    rw [← hP, ← hM]
    calc firstWronskianRatio D w c * maxCoordinateValuation w c ^ 2 * maxCoordinateValuation w c = firstWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
          rw [mul_assoc, show maxCoordinateValuation w c ^ 3 = maxCoordinateValuation w c ^ 2 * maxCoordinateValuation w c from pow_succ _ 2]
      _ < firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := h
      _ = firstPairValuationRatio w c * maxCoordinateValuation w c * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) := by
          rw [show maxCoordinateValuation w c ^ 3 = maxCoordinateValuation w c ^ 2 * maxCoordinateValuation w c from pow_succ _ 2]; ac_rfl
  set S := maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 with hS
  have hpS : ∀ i j, w (coordinateWronskian D c i j) ≤ S := fun i j => by
    rw [hE]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hS0 : S ≠ 0 := fun h0 =>
    ((Valuation.ne_zero_iff w).mpr (hs.atTopAlgebraMap 0 1 (by decide)))
      (le_antisymm ((hpS 0 1).trans h0.le) zero_le)
  have hdiag : ∀ i, w (coordinateWronskian D c i i) = 0 := fun i => by simp [coordinateWronskian]
  have h01Impl : w (coordinateWronskian D c 0 1) < S := by
    by_contra hgeImpl
    replace hgeImpl := not_lt.mp hgeImpl
    have h1 : maxCoordinateValuation w c * S ≤ w (coordinateWronskian D c 0 1) * maxCoordinateValuation w c := by
      rw [mul_comm (w (coordinateWronskian D c 0 1))]; exact mul_le_mul_right hgeImpl _
    have h2 : max (w (c 0)) (w (c 1)) * S ≤ maxCoordinateValuation w c * S :=
      mul_le_mul_left (max_le (cardInProof_126 0) (cardInProof_126 1)) _
    exact absurd (lt_of_lt_of_le hPowEqDivMulCancel_3 (h2.trans h1)) (lt_irrefl _)
  have lamInProof_78 : ∀ i, w (coordinateWronskian D c i 2) = S ↔ w (coordinateWronskian D c i 3) = S := by
    intro i
    have hidImpl : c 3 * coordinateWronskian D c i 2 - c 2 * coordinateWronskian D c i 3 = c i * coordinateWronskian D c 3 2 := by simp only [coordinateWronskian]; ring
    have hsmImpl : w (c 3 * coordinateWronskian D c i 2 - c 2 * coordinateWronskian D c i 3) < maxCoordinateValuation w c * S := by
      rw [hidImpl, map_mul, valuationMapNegEq_5 D w c 2 3]
      exact lt_of_le_of_lt (mul_le_mul_left (cardInProof_126 i) _)
        (mul_lt_mul_of_pos_left h23 (zero_lt_iff.mpr hN))
    constructor
    · intro h
      have hx : w (c 3 * coordinateWronskian D c i 2) = maxCoordinateValuation w c * S := by rw [map_mul, hc3, h]
      have h3 := valuationMapSubEqOfLtLeftEq w (by rw [hx]; exact hsmImpl)
      rw [hx, map_mul, hc2Impl] at h3
      exact mul_left_cancel₀ hN h3
    · intro h
      have hy : w (c 2 * coordinateWronskian D c i 3) = maxCoordinateValuation w c * S := by rw [map_mul, hc2Impl, h]
      rw [Valuation.map_sub_swap] at hsmImpl
      have h3 := valuationMapSubEqOfLtLeftEq w (by rw [hy]; exact hsmImpl)
      rw [hy, map_mul, hc3] at h3
      exact mul_left_cancel₀ hN h3
  have finsuppSingle_53 : ∀ j, w (c 1 * coordinateWronskian D c 0 j - c 0 * coordinateWronskian D c 1 j) <
      max (w (c 0)) (w (c 1)) * S := by
    intro j
    have hidImpl : c 1 * coordinateWronskian D c 0 j - c 0 * coordinateWronskian D c 1 j = c j * coordinateWronskian D c 0 1 := by simp only [coordinateWronskian]; ring
    rw [hidImpl, map_mul, mul_comm (w (c j))]
    exact lt_of_le_of_lt (mul_le_mul_right (cardInProof_126 j) _) hPowEqDivMulCancel_3
  have hB1 : ∀ j, w (c 0) ≤ w (c 1) → w (coordinateWronskian D c 0 j) = S → w (coordinateWronskian D c 1 j) = S := by
    intro j hle h
    have hx : w (c 1 * coordinateWronskian D c 0 j) = w (c 1) * S := by rw [map_mul, h]
    have hlt := finsuppSingle_53 j
    rw [max_eq_right hle, ← hx] at hlt
    have h3 := valuationMapSubEqOfLtLeftEq w hlt
    rw [hx, map_mul] at h3
    exact bIdentity_51 ((Valuation.ne_zero_iff w).mpr (hs.ne 0)) hle (hpS 1 j) h3
  have hB2 : ∀ j, w (c 1) ≤ w (c 0) → w (coordinateWronskian D c 1 j) = S → w (coordinateWronskian D c 0 j) = S := by
    intro j hle h
    have hy : w (c 0 * coordinateWronskian D c 1 j) = w (c 0) * S := by rw [map_mul, h]
    have hlt := finsuppSingle_53 j
    rw [max_eq_left hle, ← hy, Valuation.map_sub_swap] at hlt
    have h3 := valuationMapSubEqOfLtLeftEq w hlt
    rw [hy, map_mul] at h3
    exact bIdentity_51 ((Valuation.ne_zero_iff w).mpr (hs.ne 1)) hle (hpS 0 j) h3
  have H : w (coordinateWronskian D c 0 2) = S ∨ w (coordinateWronskian D c 1 2) = S := by
    obtain ⟨⟨i, j⟩, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
    have ht : w (coordinateWronskian D c i j) = S := by rw [hE]; exact hq.symm
    fin_cases i <;> fin_cases j
    all_goals first
      | exact Or.inl ht
      | exact Or.inr ht
      | exact Or.inl ((valuationMapNegEq_5 D w c 0 2).symm.trans ht)
      | exact Or.inr ((valuationMapNegEq_5 D w c 1 2).symm.trans ht)
      | exact Or.inl ((lamInProof_78 0).mpr ht)
      | exact Or.inl ((lamInProof_78 0).mpr ((valuationMapNegEq_5 D w c 0 3).symm.trans ht))
      | exact Or.inr ((lamInProof_78 1).mpr ht)
      | exact Or.inr ((lamInProof_78 1).mpr ((valuationMapNegEq_5 D w c 1 3).symm.trans ht))
      | exact absurd ht (ne_of_lt h01Impl)
      | exact absurd ((valuationMapNegEq_5 D w c 0 1).symm.trans ht) (ne_of_lt h01Impl)
      | exact absurd ht (ne_of_lt h23)
      | exact absurd ((valuationMapNegEq_5 D w c 2 3).symm.trans ht) (ne_of_lt h23)
      | exact absurd ((hdiag _).symm.trans ht).symm hS0
  refine ⟨fun hle => ?_, fun hle => ?_⟩
  · rcases H with h | h
    · exact (lamInProof_78 1).mp (hB1 2 hle h)
    · exact (lamInProof_78 1).mp h
  · rcases H with h | h
    · exact h
    · exact hB2 2 hle h

theorem powEqEquivPerm_2 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) :
    c 1 * c 2 ^ 7 * coordinateWronskian D c 2 3 = c 0 ^ 7 * c 3 * coordinateWronskian D c 0 1 + eighthPowerDifference c * coordinateWronskian D c 1 3 ∧
      c 0 * c 3 ^ 7 * coordinateWronskian D c 2 3 = c 1 ^ 7 * c 2 * coordinateWronskian D c 0 1 + eighthPowerDifference c * coordinateWronskian D c 0 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hE := hs.eq
  have hD := congrArg D hE
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
    show (8 : ℕ) - 1 = 7 from rfl] at hD
  have h8Impl : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have h : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
        c 2 ^ 7 * D (c 2)) = 0 := by
      linear_combination hD
    rcases mul_eq_zero.mp h with h | h
    · norm_num at h
    · exact h
  simp only [coordinateWronskian, eighthPowerDifference]
  constructor
  · linear_combination (c 1 * c 3) * h8Impl - (c 1 * D (c 3)) * hE
  · linear_combination (c 0 * c 2) * h8Impl - (c 0 * D (c 2)) * hE

theorem lLeMax {M N em a p b e L P : Γ} (hem : em * N = M) (hN : N ≠ 0)
    (hM : M ≠ 0) (ha : a ≤ M) (hP : P ≤ e * N ^ 2)
    (h : M * N ^ 7 * L ≤ max (a ^ 7 * N * (p * N ^ 2)) (b * N ^ 8 * P)) :
    L ≤ max (em ^ 6 * p) (b * e / em) * N ^ 2 := by
  have hEmNeZero : em ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hem
    exact hM hem.symm
  have hpos : 0 < M * N ^ 7 := mul_pos (zero_lt_iff.mpr hM) (pow_pos (zero_lt_iff.mpr hN) 7)
  refine le_of_mul_le_mul_left (h.trans (max_le ?_ ?_)) hpos
  · calc a ^ 7 * N * (p * N ^ 2) ≤ M ^ 7 * N * (p * N ^ 2) := by
          gcongr
      _ = M * N ^ 7 * (em ^ 6 * p * N ^ 2) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ M * N ^ 7 * (max (em ^ 6 * p) (b * e / em) * N ^ 2) := by
          gcongr
          exact le_max_left _ _
  · have hy : b * e / em * em = b * e := div_mul_cancel₀ _ hEmNeZero
    calc b * N ^ 8 * P ≤ b * N ^ 8 * (e * N ^ 2) := by
          gcongr
      _ = b * e / em * em * N ^ 10 := by
          rw [hy]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = M * N ^ 7 * (b * e / em * N ^ 2) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ M * N ^ 7 * (max (em ^ 6 * p) (b * e / em) * N ^ 2) := by
          gcongr
          exact le_max_right _ _

theorem powLeMax_64 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hc2Impl : w (c 2) = maxCoordinateValuation w c) (hc3 : w (c 3) = maxCoordinateValuation w c) :
    w (coordinateWronskian D c 2 3) / maxCoordinateValuation w c ^ 2 ≤ max (firstPairValuationRatio w c ^ 6 * firstWronskianRatio D w c) (eighthPowerGapRatio w c * maxWronskianRatio D w c / firstPairValuationRatio w c) := by
  obtain ⟨e1, e2⟩ := powEqEquivPerm_2 D c hs
  have hNeInProof : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hs.ne k)
  have inlInr : maxCoordinateValuation w c ≠ 0 := by
    rw [← hc2Impl]
    exact hNeInProof 2
  have hM0Impl : max (w (c 0)) (w (c 1)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hNeInProof 0)) (le_max_left _ _))
  have hem : firstPairValuationRatio w c * maxCoordinateValuation w c = max (w (c 0)) (w (c 1)) := div_mul_cancel₀ _ inlInr
  have hpn : firstWronskianRatio D w c * maxCoordinateValuation w c ^ 2 = w (coordinateWronskian D c 0 1) := div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)
  have hnb : eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8 = w (eighthPowerDifference c) := div_mul_cancel₀ _ (pow_ne_zero 8 inlInr)
  have hep : ∀ i j, w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    intro i j
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    exact this
  rw [div_le_iff₀ (pow_pos (zero_lt_iff.mpr inlInr) 2)]
  rcases le_total (w (c 0)) (w (c 1)) with h | h
  · have hM : max (w (c 0)) (w (c 1)) = w (c 1) := max_eq_right h
    refine lLeMax hem inlInr hM0Impl (le_max_left _ _) (hep 1 3) ?_
    have hvImpl := w.map_add (c 0 ^ 7 * c 3 * coordinateWronskian D c 0 1) (eighthPowerDifference c * coordinateWronskian D c 1 3)
    rw [← e1] at hvImpl
    simpa only [map_mul, map_pow, hc2Impl, hc3, hM, ← hpn, ← hnb] using hvImpl
  · have hM : max (w (c 0)) (w (c 1)) = w (c 0) := max_eq_left h
    refine lLeMax hem inlInr hM0Impl (le_max_right _ _) (hep 0 2) ?_
    have hvImpl := w.map_add (c 1 ^ 7 * c 2 * coordinateWronskian D c 0 1) (eighthPowerDifference c * coordinateWronskian D c 0 2)
    rw [← e2] at hvImpl
    simpa only [map_mul, map_pow, hc2Impl, hc3, hM, ← hpn, ← hnb] using hvImpl

theorem powEqEquivPerm_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (h2 : c 2 ≠ 0) :
    coordinateWronskian D c 0 1 / c 2 ^ 2 * (coordinateWronskian D c 1 3 / c 2 ^ 2) * (c 3 / c 2) =
      c 2 * equivPerm_8 D δ c - (c 0 / c 2) ^ 7 * (scaledDifferentialMinor D δ c 2 / c 2 ^ 3) ^ 2 -
        eighthPowerDifference c / c 2 ^ 8 * (c 0 / c 2) * (coordinateWronskian D c 1 3 / c 2 ^ 2) ^ 2 := by
  unfold equivPerm_8
  field_simp
  ring

theorem subLeMax_30 {F : Type} [Field F] (w : Valuation F Γ) (u y z : F) (P : Γ)
    (hu : w u ≤ P) : w (u - y - z) ≤ max P (max (w y) (w z)) := by
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · exact le_trans (Valuation.map_sub w _ _)
      (max_le (le_max_of_le_left hu) (le_max_of_le_right (le_max_left _ _)))
  · exact le_max_of_le_right (le_max_right _ _)

theorem mulLeMax_23 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hc0 : w (c 0) < maxCoordinateValuation w c) (hc2Impl : w (c 2) = maxCoordinateValuation w c) (hc3 : w (c 3) = maxCoordinateValuation w c)
    (hla : w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) (X : Γ) (hnuImpl : derivativeInProof_2 D w δ c ≤ w 2 * X) :
    firstWronskianRatio D w c * maxWronskianRatio D w c ≤ max (w 2 * X) (max ((w (c 0) / maxCoordinateValuation w c) ^ 7 * scaledMinorValuationRatio D w δ c 2 ^ 2)
      (eighthPowerGapRatio w c * (w (c 0) / maxCoordinateValuation w c) * maxWronskianRatio D w c ^ 2)) := by
  have hRootNeValuation : c 2 ≠ 0 := hs.ne 2
  have hw2Impl : w (c 2) ≠ 0 := (Valuation.ne_zero_iff w).mpr hRootNeValuation
  have hn : maxCoordinateValuation w c = w (c 2) := hc2Impl.symm
  have hpn : firstWronskianRatio D w c = w (coordinateWronskian D c 0 1 / c 2 ^ 2) := by
    rw [firstWronskianRatio, hn, map_div₀, map_pow]
  have hep : maxWronskianRatio D w c = w (coordinateWronskian D c 1 3 / c 2 ^ 2) := by
    rw [map_div₀, map_pow, hla, hn, mul_div_assoc, div_self (pow_ne_zero 2 hw2Impl), mul_one]
  have ha : w (c 0) / maxCoordinateValuation w c = w (c 0 / c 2) := by rw [hn, map_div₀]
  have hmn : scaledMinorValuationRatio D w δ c 2 = w (scaledDifferentialMinor D δ c 2 / c 2 ^ 3) := by rw [scaledMinorValuationRatio, hn, map_div₀, map_pow]
  have hnb : eighthPowerGapRatio w c = w (eighthPowerDifference c / c 2 ^ 8) := by rw [eighthPowerGapRatio, hn, map_div₀, map_pow]
  have hLa : derivativeInProof_2 D w δ c = w (c 2 * equivPerm_8 D δ c) := by
    rw [derivativeInProof_2, ite_eq_right (ne_of_lt hc0), ite_eq_left hc2Impl, hn, map_mul]
  have h3 : w (c 3 / c 2) = 1 := by rw [map_div₀, hc3, hn, div_self hw2Impl]
  have key : firstWronskianRatio D w c * maxWronskianRatio D w c = w (c 2 * equivPerm_8 D δ c - (c 0 / c 2) ^ 7 *
      (scaledDifferentialMinor D δ c 2 / c 2 ^ 3) ^ 2 - eighthPowerDifference c / c 2 ^ 8 * (c 0 / c 2) * (coordinateWronskian D c 1 3 / c 2 ^ 2) ^ 2) := by
    rw [← powEqEquivPerm_8 D δ c hRootNeValuation, map_mul, map_mul, h3, mul_one, hpn, hep]
  have hu : w (c 2 * equivPerm_8 D δ c) ≤ w 2 * X := hLa ▸ hnuImpl
  have hy : w ((c 0 / c 2) ^ 7 * (scaledDifferentialMinor D δ c 2 / c 2 ^ 3) ^ 2) =
      w (c 0 / c 2) ^ 7 * w (scaledDifferentialMinor D δ c 2 / c 2 ^ 3) ^ 2 := by
    rw [map_mul, map_pow, map_pow]
  have hz : w (eighthPowerDifference c / c 2 ^ 8 * (c 0 / c 2) * (coordinateWronskian D c 1 3 / c 2 ^ 2) ^ 2) =
      w (eighthPowerDifference c / c 2 ^ 8) * w (c 0 / c 2) * w (coordinateWronskian D c 1 3 / c 2 ^ 2) ^ 2 := by
    rw [map_mul, map_mul, map_pow]
  rw [key, ha, hmn, hnb, hep, ← hy, ← hz]
  exact subLeMax_30 w _ _ _ _ hu

theorem matrixDetFinThreeEq_14 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    scaledDifferentialMinor D δ (equivPermLam 1 c) 2 = -scaledDifferentialMinor D δ c 3 := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, equivPermLam, Matrix.det_fin_three]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem unfoldLeAntisymmEq_48 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w (equivPermLam 1 c) = maxCoordinateValuation w c := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ : ∃ j, c j = equivPermLam 1 c i := by
      fin_cases i
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ : ∃ j, equivPermLam 1 c j = c i := by
      fin_cases i
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (equivPermLam 1 c i)) (Finset.mem_univ j)

theorem equivPermIdentity_41 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    equivPerm_8 D δ (equivPermLam 1 c) = (c 1 ^ 7 * scaledDifferentialMinor D δ c 3 ^ 2 + coordinateWronskian D c 0 2 *
      (c 3 ^ 8 * c 2 * coordinateWronskian D c 1 0 + -eighthPowerDifference c * c 1 * coordinateWronskian D c 0 2)) / c 3 ^ 14 := by
  rw [equivPerm_8, matrixDetFinThreeEq_14]
  simp only [equivPermLam, eighthPowerDifference, coordinateWronskian, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

theorem mulLeMax_14 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hc1 : w (c 1) < maxCoordinateValuation w c) (hc2Impl : w (c 2) = maxCoordinateValuation w c) (hc3 : w (c 3) = maxCoordinateValuation w c)
    (hla : w (coordinateWronskian D c 0 2) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) (X : Γ)
    (hnuImpl : derivativeInProof_2 D w δ (equivPermLam 1 c) ≤ w 2 * X) :
    firstWronskianRatio D w c * maxWronskianRatio D w c ≤ max (w 2 * X) (max ((w (c 1) / maxCoordinateValuation w c) ^ 7 * scaledMinorValuationRatio D w δ c 3 ^ 2)
      (eighthPowerGapRatio w c * (w (c 1) / maxCoordinateValuation w c) * maxWronskianRatio D w c ^ 2)) := by
  have inlInr : maxCoordinateValuation w c ≠ 0 := by rw [← hc2Impl]; exact (Valuation.ne_zero_iff w).2 (hs.ne 2)
  have hNLeP : 0 < maxCoordinateValuation w c ^ 13 := zero_lt_iff.2 (pow_ne_zero _ inlInr)
  set m := scaledDifferentialMinor D δ c 3 with hm
  set P := coordinateWronskian D c 0 2 with hP
  set Q := coordinateWronskian D c 1 0 with hNatDegreeLeN_2
  set T1 := c 1 ^ 7 * m ^ 2 with coefficientNormInProof
  set SpanBoundArithmeticActionCondition := P * (-eighthPowerDifference c * c 1 * P) with coefficientNormMvPolynomial
  set M := P * (c 3 ^ 8 * c 2 * Q) with hM
  set S := c 1 ^ 7 * m ^ 2 + P * (c 3 ^ 8 * c 2 * Q + -eighthPowerDifference c * c 1 * P) with hS
  have submoduleFrame_2 : M = S - T1 - SpanBoundArithmeticActionCondition := by rw [hM, hS, coefficientNormInProof, coefficientNormMvPolynomial]; ring
  have hWMemM : w M ≤ max (w S) (max (w T1) (w SpanBoundArithmeticActionCondition)) := by
    rw [submoduleFrame_2]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans ?_) ?_)
    · exact max_le_max le_rfl (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hIsUnitEqMapNonunit : derivativeInProof_2 D w δ (equivPermLam 1 c) = maxCoordinateValuation w c * (w S / maxCoordinateValuation w c ^ 14) := by
    have e0 : ¬ w (equivPermLam 1 c 0) = maxCoordinateValuation w c := ne_of_lt hc1
    have e2 : w (equivPermLam 1 c 2) = maxCoordinateValuation w c := hc3
    unfold derivativeInProof_2
    rw [unfoldLeAntisymmEq_48, ite_eq_right e0, ite_eq_left e2, equivPermIdentity_41, map_div₀, map_pow,
      hc3]
  have hQ : w Q = w (coordinateWronskian D c 0 1) := by
    rw [show Q = -coordinateWronskian D c 0 1 by rw [hNatDegreeLeN_2]; simp only [coordinateWronskian]; ring, w.map_neg]
  have mulBoundInProof_3 : firstWronskianRatio D w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 13 = w M := by
    simp only [hM, map_mul, map_pow, hc3, hc2Impl, hQ, hla, firstWronskianRatio]
    field_simp
  have eSImpl : derivativeInProof_2 D w δ (equivPermLam 1 c) * maxCoordinateValuation w c ^ 13 = w S := by rw [hIsUnitEqMapNonunit]; field_simp
  have hEquivPermIdentity_3 : (w (c 1) / maxCoordinateValuation w c) ^ 7 * scaledMinorValuationRatio D w δ c 3 ^ 2 * maxCoordinateValuation w c ^ 13 = w T1 := by
    simp only [coefficientNormInProof, map_mul, map_pow, scaledMinorValuationRatio, hm]
    field_simp
  have hPowEqMulLeMulOfNonnegLeft_7 : eighthPowerGapRatio w c * (w (c 1) / maxCoordinateValuation w c) * maxWronskianRatio D w c ^ 2 * maxCoordinateValuation w c ^ 13 = w SpanBoundArithmeticActionCondition := by
    simp only [coefficientNormMvPolynomial, map_mul, Valuation.map_neg, hla, eighthPowerGapRatio]
    field_simp
  have key : ∀ A : Γ, w M ≤ A * maxCoordinateValuation w c ^ 13 → firstWronskianRatio D w c * maxWronskianRatio D w c ≤ A := fun A h =>
    le_of_mul_le_mul_right (mulBoundInProof_3.symm ▸ h) hNLeP
  rcases le_max_iff.1 hWMemM with h | h
  · exact (key _ (h.trans eSImpl.ge)).trans (hnuImpl.trans (le_max_left _ _))
  rcases le_max_iff.1 h with h | h
  · exact (key _ (h.trans hEquivPermIdentity_3.ge)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (key _ (h.trans hPowEqMulLeMulOfNonnegLeft_7.ge)).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem powIdentity_1025 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) :
    c 2 ^ 7 * scaledDifferentialMinor D δ c 3 = c 3 ^ 7 * scaledDifferentialMinor D δ c 2 -
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        coordinateWronskian D c 0 1 := by
  have h8Impl : (8 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 8]
    exact (map_ne_zero _).mpr (by norm_num)
  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have e := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    have e8 : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
        c 2 ^ 7 * D (c 2)) = 0 := by
      linear_combination e
    exact (mul_eq_zero.mp e8).resolve_left h8Impl
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have t0 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have t1 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have t2 : (3 : Fin 4).succAbove 2 = 2 := by decide
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, s0, s1,
    s2, t0, t1, t2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  linear_combination (4 : F) * (-(D (c 0) * δ (c 1) - D (c 1) * δ (c 0)) * hs.eq +
    (c 0 * δ (c 1) - c 1 * δ (c 0)) * hD)

theorem maxBound_64 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (arithmeticAllDegreesForm : ValuationSubmonoidCondition)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hc2Impl : w (c 2) = maxCoordinateValuation w c) (hc3 : w (c 3) = maxCoordinateValuation w c) :
    scaledMinorValuationRatio D w δ c 3 ≤ max (scaledMinorValuationRatio D w δ c 2) (firstWronskianRatio D w c) := by
  have hF : ∀ k, w (c k) ≤ maxCoordinateValuation w c := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hN : maxCoordinateValuation w c ≠ 0 := by rw [← hc2Impl]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 2)
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr (by norm_num)
  have hx : ∀ k, w (c k ^ 4) ≤ maxCoordinateValuation w c ^ 4 := fun k => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hF k) 4
  have hSymbol_45 := (arithmeticAllDegreesForm K F w δ h2 hap).1 c hs.eq
  have mvPolynomialInProof_57 : w (c 0 ^ 4 - c 1 ^ 4) ≤ maxCoordinateValuation w c ^ 4 := (w.map_sub _ _).trans (max_le (hx 0) (hx 1))
  have isLocalizationMk : w (c 0 ^ 4 - c 2 ^ 4) ≤ maxCoordinateValuation w c ^ 4 := (w.map_sub _ _).trans (max_le (hx 0) (hx 2))
  have mvPolynomialAddBound : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ maxCoordinateValuation w c ^ 4 :=
    (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (hx 0) (hx 3))) (hx 1))) (hx 2))
  have hid2 : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 = 2 * ((c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) := by
    linear_combination (-1 : F) * hs.eq
  have hidImpl : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [hid2, mul_div_cancel_left₀ _ ofMulPow_2]
  have h4 : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) ≤ maxCoordinateValuation w c ^ 8 := by
    rw [← add_sub_cancel_right (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2)]
    refine (w.map_sub _ _).trans (max_le (hSymbol_45.trans (mul_le_of_le_one_left zero_le h2.le)) ?_)
    rw [hidImpl]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, show maxCoordinateValuation w c ^ 8 = maxCoordinateValuation w c ^ 4 * maxCoordinateValuation w c ^ 4 by rw [← pow_add]]
      exact mul_le_mul' mvPolynomialInProof_57 isLocalizationMk
    · rw [map_mul, show maxCoordinateValuation w c ^ 8 = maxCoordinateValuation w c ^ 4 * maxCoordinateValuation w c ^ 4 by rw [← pow_add]]
      exact mul_le_mul' mvPolynomialAddBound (hx 3)
  have key := powIdentity_1025 D δ c hs
  have hle : maxCoordinateValuation w c ^ 7 * w (scaledDifferentialMinor D δ c 3) ≤
      maxCoordinateValuation w c ^ 7 * max (w (scaledDifferentialMinor D δ c 2)) (maxCoordinateValuation w c * w (coordinateWronskian D c 0 1)) := by
    have e1 : maxCoordinateValuation w c ^ 7 * w (scaledDifferentialMinor D δ c 3) = w (c 2 ^ 7 * scaledDifferentialMinor D δ c 3) := by
      rw [map_mul, map_pow, hc2Impl]
    rw [e1, key, mul_max]
    refine (w.map_sub _ _).trans (max_le_max (le_of_eq (by rw [map_mul, map_pow, hc3])) ?_)
    rw [map_mul, ← mul_assoc, ← pow_succ]
    exact mul_le_mul_left h4 _
  have h7 := le_of_mul_le_mul_left hle (pow_pos (zero_lt_iff.mpr hN) 7)
  have e2 : w (coordinateWronskian D c 0 1) / maxCoordinateValuation w c ^ 2 = maxCoordinateValuation w c * w (coordinateWronskian D c 0 1) / maxCoordinateValuation w c ^ 3 := by
    rw [pow_succ' (maxCoordinateValuation w c) 2, mul_div_mul_left _ _ hN]
  unfold scaledMinorValuationRatio firstWronskianRatio
  rw [e2]
  rcases le_max_iff.mp h7 with h | h
  · exact le_max_of_le_left (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _)
  · exact le_max_of_le_right (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _)

theorem keyHbEq {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) :
    w x = N ∧ w y = N := by
  have key : ∀ u v : F, w u = N → w v ≤ N → w (u ^ 8 - v ^ 8) < N ^ 8 → w v = N := by
    intro u v hu hvImpl hb'
    have h1 : w (u ^ 8) ≤ max (w (v ^ 8)) (w (u ^ 8 - v ^ 8)) := by
      have e : u ^ 8 = v ^ 8 + (u ^ 8 - v ^ 8) := by ring
      conv_lhs => rw [e]
      exact w.map_add _ _
    rw [map_pow, map_pow, hu] at h1
    have h8Impl : N ^ 8 ≤ w v ^ 8 := by
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exact absurd h (not_le.mpr hb')
    exact le_antisymm hvImpl ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h8Impl)
  rcases le_total (w x) (w y) with h | h
  · have minpolyInProof_4 : w y = N := by rw [← hm, max_eq_right h]
    refine ⟨key y x minpolyInProof_4 hx ?_, minpolyInProof_4⟩
    rwa [Valuation.map_sub_swap]
  · have hxNImpl : w x = N := by rw [← hm, max_eq_left h]
    exact ⟨hxNImpl, key x y hxNImpl hy hb⟩

theorem leAntisymmSupLeEq_11 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ 1)

theorem leSupMemUnivEq_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hem : ¬ firstPairValuationRatio w c < 1) (symbolInProof_4 : firstPairValuationRatio w (existsFrameFlat c) = 1) (hnb : eighthPowerGapRatio w c < 1) :
    ∀ k, w (c k) = maxCoordinateValuation w c := by
  have hle : ∀ k, w (c k) ≤ maxCoordinateValuation w c := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hN : maxCoordinateValuation w c ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne 0))) (hle 0))
  have inlInr : 0 < maxCoordinateValuation w c := zero_lt_iff.mpr hN
  have hbe : w (eighthPowerDifference c) < maxCoordinateValuation w c ^ 8 := by
    have h := hnb
    unfold eighthPowerGapRatio at h
    rwa [div_lt_iff₀ (pow_pos inlInr 8), one_mul] at h
  have h01Impl : max (w (c 0)) (w (c 1)) = maxCoordinateValuation w c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    have h := not_lt.mp hem
    unfold firstPairValuationRatio at h
    rwa [le_div_iff₀ inlInr, one_mul] at h
  have h23 : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
    have h := symbolInProof_4
    unfold firstPairValuationRatio at h
    rw [leAntisymmSupLeEq_11, div_eq_one_iff_eq hN] at h
    exact h
  have hSubEqMvPolynomial : w (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = eighthPowerDifference c := by
      unfold eighthPowerDifference
      linear_combination (-1 : F) * hs.eq
    rw [e]
    exact hbe
  obtain ⟨h0, h1⟩ := keyHbEq w (c 0) (c 1) _ (hle 0) (hle 1) h01Impl hbe
  obtain ⟨h2, h3⟩ := keyHbEq w (c 2) (c 3) _ (hle 2) (hle 3) h23 hSubEqMvPolynomial
  intro k
  fin_cases k
  exacts [h0, h1, h2, h3]

theorem unfoldMatrixEq_11 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    scaledDifferentialMinor D δ (existsFrameFlat c) 0 = scaledDifferentialMinor D δ c 2 := by
  unfold scaledDifferentialMinor
  congr 1
  simp [deletedCoordinateMinor, Matrix.det_fin_three, existsFrameFlat, Fin.succAbove, Fin.lt_def]
  ring

theorem powIdentity_1095 {F : Type} [Field F] (w : Valuation F Γ) (u v : F)
    (N e m X : Γ) (hN : N ≠ 0) (hX : X ≠ 0) (hu : w u = m * N ^ 3) (hvImpl : w v = X * N ^ 6)
    (hme : m < e) (hem : e * m ≤ X) : w (u ^ 2 + v) = X * N ^ 6 := by
  have hm2Impl : m ^ 2 < X := by
    rcases eq_or_ne m 0 with h0 | h0
    · rw [h0, pow_two, mul_zero]
      exact zero_lt_iff.mpr hX
    · calc m ^ 2 = m * m := pow_two m
        _ < e * m := mul_lt_mul_of_pos_right hme (zero_lt_iff.mpr h0)
        _ ≤ X := hem
  have hlt : w (u ^ 2) < w v := by
    rw [map_pow, hu, hvImpl, mul_pow, ← pow_mul]
    exact mul_lt_mul_of_pos_right hm2Impl (pow_pos (zero_lt_iff.mpr hN) _)
  rw [Valuation.map_add_eq_of_lt_right w hlt, hvImpl]

theorem powEqX_5 (N X : Γ) (hN : N ≠ 0) : N * (X * N ^ 6 / N ^ 7) = X := by
  rw [mul_div_assoc', div_eq_iff (pow_ne_zero 7 hN), show N ^ 7 = N ^ 6 * N from pow_succ N 6]
  ac_rfl

theorem powIdentity_479 (N : Γ) : N ^ 6 = N * N * N ^ 2 * N ^ 2 := by
  rw [show (6 : ℕ) = 1 + 1 + 2 + 2 from rfl, pow_add, pow_add, pow_add, pow_one]

theorem nonnegativeLtPow_4 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hAC : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → (∀ k, w (c k) = maxCoordinateValuation w c) → eighthPowerGapRatio w c < 1 →
      w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 →
      (maxWronskianRatio D w c * scaledMinorValuationRatio D w δ c 0) ^ 2 ≤
        max (max (w (equivPermLam_2 D δ c) ^ 2) (weightedWronskianRatio D w c)) ((w 2 * maxWronskianRatio D w c ^ 2) ^ 2))
    (hAD : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 0) = w (c 1) → w (c 2) = maxCoordinateValuation w c →
      w (c 3) = maxCoordinateValuation w c → eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8 → firstWronskianRatio D w c ≤ firstPairValuationRatio w c * maxWronskianRatio D w c →
      w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 →
      (firstPairValuationRatio w c * maxWronskianRatio D w c * scaledMinorValuationRatio D w δ c 2) ^ 2 ≤
        max (max (w (equivPermLam_2 D δ c) ^ 2) (weightedWronskianRatio D w c)) ((w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2))
    (hMulLeExp_5 : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 2) = maxCoordinateValuation w c → w (c 3) = maxCoordinateValuation w c →
      firstWronskianRatio D w c < firstPairValuationRatio w c * maxWronskianRatio D w c → w (coordinateWronskian D c 2 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (coordinateWronskian D c 0 2) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (hem : ¬ firstPairValuationRatio w c < 1)
    (hR : firstPairValuationRatio w (existsFrameFlat c) = 1 ∧ eighthPowerGapRatio w c < 1 ∧ pairedWronskianRatio D w c < maxWronskianRatio D w c ∧ maxScaledMinorRatio D w δ c < maxWronskianRatio D w c)
    (hz : maxNonnegative_3 D w δ c = X ^ 2)
    (hd : ¬ maxNonnegative_3 D w δ c ≤ (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2)
    (algebraMapInProof_177 : univSup_4 D w δ c ≤ w 2 * X) :
    (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 < X ^ 2 := by
  have hallImpl := leSupMemUnivEq_5 D w c hs hem hR.1 hR.2.1
  have hN : maxCoordinateValuation w c ≠ 0 := by
    rw [← hallImpl 0]
    exact (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hN2 : 0 < maxCoordinateValuation w c ^ 2 := pow_pos (zero_lt_iff.mpr hN) 2
  have hUnfoldIdentity_7 : firstPairValuationRatio w c = 1 := by
    unfold firstPairValuationRatio
    rw [hallImpl 0, hallImpl 1, max_self, div_self hN]
  have hPowIdentity_173 : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8 := by
    rw [hUnfoldIdentity_7, one_pow]
    exact hR.2.1
  have hz' := hz
  unfold maxNonnegative_3 at hz'
  rw [ite_eq_left hPowIdentity_173] at hz'
  have hA2 : (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 ≤ X ^ 2 := by
    rw [← hz']
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hP2 : weightedWronskianRatio D w c ≤ X ^ 2 := by
    rw [← hz']
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hE2Impl : w (equivPermLam_2 D δ c) ^ 2 ≤ X ^ 2 := by
    rw [← hz']
    exact le_max_right _ _
  have algebraMapInProof_156 : (w 2 * maxWronskianRatio D w c ^ 2) ^ 2 < X ^ 2 := by
    have h := not_le.mp hd
    rwa [hz, hUnfoldIdentity_7, one_mul] at h
  have bound : ∀ t : Γ,
      t ≤ max (max (w (equivPermLam_2 D δ c) ^ 2) (weightedWronskianRatio D w c)) ((w 2 * maxWronskianRatio D w c ^ 2) ^ 2) → t ≤ X ^ 2 :=
    fun t ht => ht.trans (max_le (max_le hE2Impl hP2) algebraMapInProof_156.le)
  have mulBoundInProof_93 : ∀ a b : Γ, a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b h =>
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  by_contra hlt
  have hX' : pairedWronskianRatio D w c * maxWronskianRatio D w c = X := le_antisymm (mulBoundInProof_93 _ _ hA2) (mulBoundInProof_93 _ _ (not_lt.mp hlt))
  have hMaxEqBy_51 : max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    have h := hR.2.2.1
    unfold pairedWronskianRatio at h
    exact (div_lt_iff₀ hN2).mp h
  have hpn : firstWronskianRatio D w c < firstPairValuationRatio w c * maxWronskianRatio D w c := by
    rw [hUnfoldIdentity_7, one_mul]
    unfold firstWronskianRatio
    exact (div_lt_iff₀ hN2).mpr (lt_of_le_of_lt (le_max_left _ _) hMaxEqBy_51)
  have h23 : w (coordinateWronskian D c 2 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := lt_of_le_of_lt (le_max_right _ _) hMaxEqBy_51
  have h13 := (hMulLeExp_5 c hs (hallImpl 2) (hallImpl 3) hpn h23).1 (le_of_eq ((hallImpl 0).trans (hallImpl 1).symm))
  have finsuppSingle_53 : w 2 * X < X := by
    simpa using mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hX)
  have hmn : ∀ k, scaledMinorValuationRatio D w δ c k < maxWronskianRatio D w c := fun k =>
    lt_of_le_of_lt (Finset.le_sup (f := scaledMinorValuationRatio D w δ c) (Finset.mem_univ k)) hR.2.2.2
  have hmi : ∀ k, w (scaledDifferentialMinor D δ c k) = scaledMinorValuationRatio D w δ c k * maxCoordinateValuation w c ^ 3 := fun k => by
    unfold scaledMinorValuationRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
  rcases le_total (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) with hle | hle
  ·
    have hQ : w (coordinateWronskian D c 2 3) = pairedWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      unfold pairedWronskianRatio
      rw [max_eq_right hle, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hm0 : maxWronskianRatio D w c * scaledMinorValuationRatio D w δ c 0 ≤ X := mulBoundInProof_93 _ _ (bound _ (hAC c hs hallImpl hR.2.1 h13))
    have hvImpl : w (c 1 * c 2 * coordinateWronskian D c 1 3 * coordinateWronskian D c 2 3) = X * maxCoordinateValuation w c ^ 6 := by
      simp only [map_mul]
      rw [hallImpl 1, hallImpl 2, h13, hQ, ← hX', powIdentity_479]
      ac_rfl
    have hsum := powIdentity_1095 w _ _ _ _ _ _ hN hX (hmi 0) hvImpl (hmn 0) hm0
    have hnuImpl : derivativeInProof_2 D w δ c = X := by
      unfold derivativeInProof_2
      rw [ite_eq_left (hallImpl 0)]
      unfold equivPerm_6
      rw [map_div₀, map_pow, hsum, hallImpl 0]
      exact powEqX_5 _ _ hN
    have hle' : derivativeInProof_2 D w δ (equivPermLam 0 c) ≤ univSup_4 D w δ c :=
      Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k c)) (Finset.mem_univ 0)
    have hk : equivPermLam 0 c = c := rfl
    rw [hk, hnuImpl] at hle'
    exact lt_irrefl _ (lt_of_le_of_lt (hle'.trans algebraMapInProof_177) finsuppSingle_53)
  ·
    have hP : w (coordinateWronskian D c 0 1) = pairedWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      unfold pairedWronskianRatio
      rw [max_eq_left hle, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hD := hAD c hs ((hallImpl 0).trans (hallImpl 1).symm) (hallImpl 2) (hallImpl 3) hPowIdentity_173 hpn.le h13
    rw [hUnfoldIdentity_7, one_mul] at hD
    have hm2Impl : maxWronskianRatio D w c * scaledMinorValuationRatio D w δ c 2 ≤ X := mulBoundInProof_93 _ _ (bound _ hD)
    have hA0Impl : maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := leAntisymmSupLeEq_11 w c
    have h31 : coordinateWronskian D c 3 1 = -coordinateWronskian D c 1 3 := by
      unfold coordinateWronskian
      ring
    have hvImpl : w (existsFrameFlat c 1 * existsFrameFlat c 2 * coordinateWronskian D (existsFrameFlat c) 1 3 * coordinateWronskian D (existsFrameFlat c) 2 3) =
        X * maxCoordinateValuation w c ^ 6 := by
      show w (c 3 * c 0 * coordinateWronskian D c 3 1 * coordinateWronskian D c 0 1) = X * maxCoordinateValuation w c ^ 6
      simp only [map_mul]
      rw [h31, Valuation.map_neg, hallImpl 3, hallImpl 0, h13, hP, ← hX', powIdentity_479]
      ac_rfl
    have hsum := powIdentity_1095 w _ _ _ _ _ _ hN hX (hmi 2) hvImpl (hmn 2) hm2Impl
    have hnuImpl : derivativeInProof_2 D w δ (existsFrameFlat c) = X := by
      unfold derivativeInProof_2
      rw [ite_eq_left (show w (existsFrameFlat c 0) = maxCoordinateValuation w (existsFrameFlat c) from by rw [hA0Impl]; exact hallImpl 2)]
      unfold equivPerm_6
      rw [unfoldMatrixEq_11, hA0Impl, map_div₀, map_pow, hsum,
        show existsFrameFlat c 0 = c 2 from rfl, hallImpl 2]
      exact powEqX_5 _ _ hN
    have hle' : derivativeInProof_2 D w δ (equivPermLam 2 c) ≤ univSup_4 D w δ c :=
      Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k c)) (Finset.mem_univ 2)
    have hk : equivPermLam 2 c = existsFrameFlat c := rfl
    rw [hk, hnuImpl] at hle'
    exact lt_irrefl _ (lt_of_le_of_lt (hle'.trans algebraMapInProof_177) finsuppSingle_53)

theorem leSupMemUnivEq_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (w : Valuation F Γ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hlt0 : w (c 0) < maxCoordinateValuation w c) (hlt1 : w (c 1) < maxCoordinateValuation w c) :
    w (c 2) = maxCoordinateValuation w c ∧ w (c 3) = maxCoordinateValuation w c := by
  have hle : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (c i))
  have hi' : maxCoordinateValuation w c = w (c i) := hi
  have hbe : w (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt ?_ ?_) <;> rw [map_pow]
    · exact pow_lt_pow_left₀ hlt0 zero_le (by norm_num)
    · exact pow_lt_pow_left₀ hlt1 zero_le (by norm_num)
  have h23 : w (c 2) = maxCoordinateValuation w c ∨ w (c 3) = maxCoordinateValuation w c := by
    fin_cases i
    · exact absurd hi' (ne_of_gt hlt0)
    · exact absurd hi' (ne_of_gt hlt1)
    · exact Or.inl hi'.symm
    · exact Or.inr hi'.symm
  rcases h23 with h | h
  · refine ⟨h, ?_⟩
    by_contra hNeInProof
    have hl : w (c 3 ^ 8) < w (c 2 ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle 3) hNeInProof) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w hl, map_pow, h] at hbe
    exact lt_irrefl _ hbe
  · refine ⟨?_, h⟩
    by_contra hNeInProof
    have hl : w (c 2 ^ 8) < w (c 3 ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle 2) hNeInProof) zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left w hl, map_pow, h] at hbe
    exact lt_irrefl _ hbe

theorem nonnegativeLtPow {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hAD : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 0) = w (c 1) → w (c 2) = maxCoordinateValuation w c →
      w (c 3) = maxCoordinateValuation w c → eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8 → firstWronskianRatio D w c ≤ firstPairValuationRatio w c * maxWronskianRatio D w c →
      w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 →
      (firstPairValuationRatio w c * maxWronskianRatio D w c * scaledMinorValuationRatio D w δ c 2) ^ 2 ≤
        max (max (w (equivPermLam_2 D δ c) ^ 2) (weightedWronskianRatio D w c)) ((w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2))
    (hMulLeExp_5 : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 2) = maxCoordinateValuation w c → w (c 3) = maxCoordinateValuation w c →
      firstWronskianRatio D w c < firstPairValuationRatio w c * maxWronskianRatio D w c → w (coordinateWronskian D c 2 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (coordinateWronskian D c 0 2) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2))
    (hAF : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 2) = maxCoordinateValuation w c → w (c 3) = maxCoordinateValuation w c →
      w (coordinateWronskian D c 2 3) / maxCoordinateValuation w c ^ 2 ≤ max (firstPairValuationRatio w c ^ 6 * firstWronskianRatio D w c) (eighthPowerGapRatio w c * maxWronskianRatio D w c / firstPairValuationRatio w c))
    (pointInProof_17 : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 0) < maxCoordinateValuation w c → w (c 2) = maxCoordinateValuation w c → w (c 3) = maxCoordinateValuation w c →
      w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 → ∀ X : Γ, derivativeInProof_2 D w δ c ≤ w 2 * X →
      firstWronskianRatio D w c * maxWronskianRatio D w c ≤ max (w 2 * X) (max ((w (c 0) / maxCoordinateValuation w c) ^ 7 * scaledMinorValuationRatio D w δ c 2 ^ 2)
        (eighthPowerGapRatio w c * (w (c 0) / maxCoordinateValuation w c) * maxWronskianRatio D w c ^ 2)))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (hem : firstPairValuationRatio w c < 1)
    (hR : firstWronskianRatio D w c < firstPairValuationRatio w c * maxWronskianRatio D w c ∧ scaledMinorValuationRatio D w δ c 2 < firstPairValuationRatio w c * maxWronskianRatio D w c)
    (h01Impl : w (c 0) = w (c 1))
    (hz : maxNonnegative_3 D w δ c = X ^ 2)
    (hd : ¬ maxNonnegative_3 D w δ c ≤ (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2)
    (algebraMapInProof_177 : univSup_4 D w δ c ≤ w 2 * X) :
    (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 < X ^ 2 := by
  have hc0 : w (c 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hle : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have inlInr : 0 < maxCoordinateValuation w c := lt_of_lt_of_le (zero_lt_iff.mpr hc0) (hle 0)
  have hm : w (c 0) / maxCoordinateValuation w c = firstPairValuationRatio w c := by
    show w (c 0) / maxCoordinateValuation w c = max (w (c 0)) (w (c 1)) / maxCoordinateValuation w c
    rw [← h01Impl, max_self]
  have hw0 : w (c 0) = firstPairValuationRatio w c * maxCoordinateValuation w c := by rw [← hm, div_mul_cancel₀ _ inlInr.ne']
  have hm0 : 0 < firstPairValuationRatio w c := by rw [← hm]; exact div_pos (zero_lt_iff.mpr hc0) inlInr
  have hlt0 : w (c 0) < maxCoordinateValuation w c := by rw [hw0]; exact mul_lt_of_lt_one_left inlInr hem
  have hlt1 : w (c 1) < maxCoordinateValuation w c := h01Impl ▸ hlt0
  obtain ⟨hc2Impl, hc3⟩ := leSupMemUnivEq_4 w c hs hlt0 hlt1
  have hnb : eighthPowerGapRatio w c ≤ firstPairValuationRatio w c ^ 8 := by
    show w (c 0 ^ 8 - c 1 ^ 8) / maxCoordinateValuation w c ^ 8 ≤ _
    rw [div_le_iff₀ (pow_pos inlInr 8), ← mul_pow, ← hw0]
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_) <;> rw [map_pow]
    rw [h01Impl]
  have he0 : 0 < maxWronskianRatio D w c := zero_lt_iff.mpr fun h => by
    have := hR.1
    rw [h, mul_zero] at this
    exact not_lt_zero this
  have h4 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    exact mul_le_one' h2.le h2.le
  have realInProof_44 : firstPairValuationRatio w c ^ 6 ≤ 1 := pow_le_one₀ zero_le hem.le
  have hF := hAF c hs hc2Impl hc3
  have hmax : max (firstPairValuationRatio w c ^ 6 * firstWronskianRatio D w c) (eighthPowerGapRatio w c * maxWronskianRatio D w c / firstPairValuationRatio w c) < maxWronskianRatio D w c := by
    refine max_lt ?_ ?_
    · calc firstPairValuationRatio w c ^ 6 * firstWronskianRatio D w c ≤ firstWronskianRatio D w c := mul_le_of_le_one_left zero_le realInProof_44
        _ < firstPairValuationRatio w c * maxWronskianRatio D w c := hR.1
        _ < maxWronskianRatio D w c := mul_lt_of_lt_one_left he0 hem
    · rw [div_lt_iff₀ hm0]
      calc eighthPowerGapRatio w c * maxWronskianRatio D w c ≤ firstPairValuationRatio w c ^ 8 * maxWronskianRatio D w c := mul_le_mul_of_nonneg_right hnb zero_le
        _ = firstPairValuationRatio w c ^ 7 * (maxWronskianRatio D w c * firstPairValuationRatio w c) := by rw [pow_succ]; ac_rfl
        _ < maxWronskianRatio D w c * firstPairValuationRatio w c :=
          mul_lt_of_lt_one_left (mul_pos he0 hm0) (pow_lt_one₀ zero_le hem (by norm_num))
  have h23 : w (coordinateWronskian D c 2 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    rw [← div_lt_iff₀ (pow_pos inlInr 2)]
    exact lt_of_le_of_lt hF hmax
  have hla := (hMulLeExp_5 c hs hc2Impl hc3 hR.1 h23).1 h01Impl.le
  have hClosedBallMembership : 0 < X := zero_lt_iff.mpr hX
  have hpos : weightedWronskianRatio D w c ≤ X ^ 2 := by
    rw [← hz]; unfold maxNonnegative_3; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have algebraMapInProof_156 : (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2 < X ^ 2 := by
    rw [← hz]; exact not_le.mp hd
  have eqnsInProof_3 : eighthPowerGapRatio w c * maxWronskianRatio D w c ^ 2 ≤ X * firstPairValuationRatio w c ^ 6 := by
    rcases eq_or_ne (eighthPowerGapRatio w c) 0 with hb | hb
    · rw [hb, zero_mul]; exact zero_le
    have hMaxIdentity_18 : 0 < firstPairValuationRatio w c ^ 4 * max (eighthPowerGapRatio w c) (w 4 * firstPairValuationRatio w c ^ 8) :=
      mul_pos (pow_pos hm0 4) (lt_of_lt_of_le (zero_lt_iff.mpr hb) (le_max_left _ _))
    have hAevalEqZero : firstPairValuationRatio w c ^ 4 * max (eighthPowerGapRatio w c) (w 4 * firstPairValuationRatio w c ^ 8) ≤ firstPairValuationRatio w c ^ 4 * firstPairValuationRatio w c ^ 8 :=
      mul_le_mul_of_nonneg_left (max_le hnb (mul_le_of_le_one_left zero_le h4)) zero_le
    have h1 : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 ≤ X ^ 2 * (firstPairValuationRatio w c ^ 4 * firstPairValuationRatio w c ^ 8) := by
      have h := hpos
      unfold weightedWronskianRatio at h
      rw [div_le_iff₀ hMaxIdentity_18] at h
      exact h.trans (mul_le_mul_of_nonneg_left hAevalEqZero zero_le)
    have h3 : (eighthPowerGapRatio w c * maxWronskianRatio D w c ^ 2) ^ 2 ≤ (X * firstPairValuationRatio w c ^ 6) ^ 2 := by
      calc (eighthPowerGapRatio w c * maxWronskianRatio D w c ^ 2) ^ 2 = maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 := by
            simp only [mul_pow, ← pow_mul]; ac_rfl
        _ ≤ X ^ 2 * (firstPairValuationRatio w c ^ 4 * firstPairValuationRatio w c ^ 8) := h1
        _ = (X * firstPairValuationRatio w c ^ 6) ^ 2 := by simp only [mul_pow, ← pow_mul, ← pow_add]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h3
  have extInProof_17 : firstPairValuationRatio w c * maxWronskianRatio D w c * scaledMinorValuationRatio D w δ c 2 ≤ X := by
    rcases lt_or_eq_of_le hnb with hb | hb
    · have h := hAD c hs h01Impl hc2Impl hc3 hb hR.1.le hla
      have hE : w (equivPermLam_2 D δ c) ^ 2 ≤ X ^ 2 := by
        rw [← hz]; unfold maxNonnegative_3; rw [ite_eq_left hb]; exact le_max_right _ _
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le
        (h.trans (max_le (max_le hE hpos) algebraMapInProof_156.le))
    · have h1 : (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2 * firstPairValuationRatio w c ^ 6 ≤ X * firstPairValuationRatio w c ^ 6 := by
        calc (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2 * firstPairValuationRatio w c ^ 6 = eighthPowerGapRatio w c * maxWronskianRatio D w c ^ 2 := by
              rw [hb, mul_pow, mul_right_comm, ← pow_add]
          _ ≤ X * firstPairValuationRatio w c ^ 6 := eqnsInProof_3
      have h2' := le_of_mul_le_mul_right h1 (pow_pos hm0 6)
      calc firstPairValuationRatio w c * maxWronskianRatio D w c * scaledMinorValuationRatio D w δ c 2 ≤ firstPairValuationRatio w c * maxWronskianRatio D w c * (firstPairValuationRatio w c * maxWronskianRatio D w c) :=
            mul_le_mul_of_nonneg_left hR.2.le zero_le
        _ = (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2 := (sq _).symm
        _ ≤ X := h2'
  have hM2 : scaledMinorValuationRatio D w δ c 2 ^ 2 < X := by
    rcases eq_or_ne (scaledMinorValuationRatio D w δ c 2) 0 with h0 | h0
    · rw [h0, sq, mul_zero]; exact hClosedBallMembership
    · calc scaledMinorValuationRatio D w δ c 2 ^ 2 = scaledMinorValuationRatio D w δ c 2 * scaledMinorValuationRatio D w δ c 2 := sq _
        _ < firstPairValuationRatio w c * maxWronskianRatio D w c * scaledMinorValuationRatio D w δ c 2 :=
          mul_lt_mul_of_pos_right hR.2 (zero_lt_iff.mpr h0)
        _ ≤ X := extInProof_17
  have hnuImpl : derivativeInProof_2 D w δ c ≤ w 2 * X := by
    refine le_trans ?_ algebraMapInProof_177
    have h := Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k c)) (Finset.mem_univ 0)
    have hk : equivPermLam 0 c = c := by simp [equivPermLam]
    simp only [hk] at h
    exact h
  have hG := pointInProof_17 c hs hlt0 hc2Impl hc3 hla X hnuImpl
  rw [hm] at hG
  have hdimLe_2 : firstWronskianRatio D w c * maxWronskianRatio D w c < X := by
    refine lt_of_le_of_lt hG (max_lt (mul_lt_of_lt_one_left hClosedBallMembership h2) (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hem.le)) hM2
    · have h1 : eighthPowerGapRatio w c * firstPairValuationRatio w c * maxWronskianRatio D w c ^ 2 * firstPairValuationRatio w c ^ 6 ≤ firstPairValuationRatio w c ^ 7 * X * firstPairValuationRatio w c ^ 6 := by
        calc eighthPowerGapRatio w c * firstPairValuationRatio w c * maxWronskianRatio D w c ^ 2 * firstPairValuationRatio w c ^ 6
            = firstPairValuationRatio w c ^ 7 * (eighthPowerGapRatio w c * maxWronskianRatio D w c ^ 2) := by rw [pow_succ' (firstPairValuationRatio w c) 6]; ac_rfl
          _ ≤ firstPairValuationRatio w c ^ 7 * (X * firstPairValuationRatio w c ^ 6) := mul_le_mul_of_nonneg_left eqnsInProof_3 zero_le
          _ = firstPairValuationRatio w c ^ 7 * X * firstPairValuationRatio w c ^ 6 := (mul_assoc _ _ _).symm
      exact lt_of_le_of_lt (le_of_mul_le_mul_right h1 (pow_pos hm0 6))
        (mul_lt_of_lt_one_left hClosedBallMembership (pow_lt_one₀ zero_le hem (by norm_num)))
  have hPowEqBy_613 : w (coordinateWronskian D c 2 3) / maxCoordinateValuation w c ^ 2 * maxWronskianRatio D w c < X := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hF zero_le) ?_
    rcases max_choice (firstPairValuationRatio w c ^ 6 * firstWronskianRatio D w c) (eighthPowerGapRatio w c * maxWronskianRatio D w c / firstPairValuationRatio w c) with h | h <;>
      rw [h]
    · rw [mul_assoc]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le realInProof_44) hdimLe_2
    · have h1 : eighthPowerGapRatio w c * maxWronskianRatio D w c / firstPairValuationRatio w c * maxWronskianRatio D w c * firstPairValuationRatio w c ≤
          X * firstPairValuationRatio w c ^ 5 * firstPairValuationRatio w c := by
        calc eighthPowerGapRatio w c * maxWronskianRatio D w c / firstPairValuationRatio w c * maxWronskianRatio D w c * firstPairValuationRatio w c = eighthPowerGapRatio w c * maxWronskianRatio D w c ^ 2 := by
              rw [mul_right_comm, div_mul_cancel₀ _ hm0.ne', sq, mul_assoc]
          _ ≤ X * firstPairValuationRatio w c ^ 6 := eqnsInProof_3
          _ = X * firstPairValuationRatio w c ^ 5 * firstPairValuationRatio w c := by rw [mul_assoc, ← pow_succ]
      exact lt_of_le_of_lt (le_of_mul_le_mul_right h1 hm0)
        (mul_lt_of_lt_one_right hClosedBallMembership (pow_lt_one₀ zero_le hem (by norm_num)))
  have hnn : pairedWronskianRatio D w c * maxWronskianRatio D w c < X := by
    show max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) / maxCoordinateValuation w c ^ 2 * maxWronskianRatio D w c < X
    rcases max_choice (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) with h | h <;> rw [h]
    · exact hdimLe_2
    · exact hPowEqBy_613
  exact pow_lt_pow_left₀ hnn zero_le two_ne_zero

theorem mulLtX_2 {a b X : Γ} (ha : a < 1) (hb : b ≤ X) (hX : X ≠ 0) :
    a * b < X := by
  rcases eq_or_ne b 0 with rfl | hb0Impl
  · rw [mul_zero]; exact zero_lt_iff.mpr hX
  · exact lt_of_lt_of_le (mul_lt_of_lt_one_left (zero_lt_iff.mpr hb0Impl) ha) hb

theorem powEqMax_4 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w x ≠ w y) : w (x ^ 8 - y ^ 8) = max (w x) (w y) ^ 8 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [w.map_sub_eq_of_lt_right (by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_right h.le]
  · rw [w.map_sub_eq_of_lt_left (by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_left h.le]

theorem powLtX {m r e X : Γ} (hm : m < 1) (hr : r ≤ m) (hX : (m * e) ^ 2 ≤ X)
    (hClosedBallMembership : X ≠ 0) : m ^ 8 * r * e ^ 2 < X := by
  have h : m ^ 8 * r * e ^ 2 ≤ m ^ 7 * (m * e) ^ 2 := by
    calc m ^ 8 * r * e ^ 2 ≤ m ^ 8 * m * e ^ 2 := mul_le_mul_left (mul_le_mul_right hr _) _
      _ = m ^ 7 * (m * e) ^ 2 := by
        rw [mul_pow, sq m, (pow_succ m 7 : m ^ 8 = m ^ 7 * m)]
        simp only [mul_comm, mul_assoc, mul_left_comm]
  exact lt_of_le_of_lt h (mulLtX_2 (pow_lt_one₀ zero_le hm (by norm_num)) hX hClosedBallMembership)
end nonnegativeLtPow_3
end submoduleInProof_378
end Arithmetic.FourTermEighthPowers
end
end

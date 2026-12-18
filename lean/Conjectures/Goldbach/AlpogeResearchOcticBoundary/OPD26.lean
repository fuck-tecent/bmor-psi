import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD25

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.EpsDetFinThree -/
section
noncomputable section
namespace Arithmetic.FourTermEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField
namespace submoduleInProof_372

theorem addLeMul_45 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ (-2) + 2) ≤ w 2 * w 2 := by
  have haddImpl := hap.add
  have hmul := hap.mul
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at haddImpl hmul hpr
  have h0 : δ 0 = 0 := by
    have h := hmul 0 0
    simp only [mul_zero, zero_mul, map_zero, sub_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le)
  have hd1Impl : w (δ 1) ≤ w 2 := by
    have h := hmul 1 1
    rw [one_mul, show δ 1 - 1 * δ 1 - 1 * δ 1 = -δ 1 by ring, Valuation.map_neg, map_one,
      mul_one, mul_one] at h
    exact h
  have hdm : w (δ (-1)) ≤ w 2 := by
    have h := haddImpl 1 (-1)
    rw [show (1 : F) + -1 = 0 by ring, h0, Valuation.map_neg, map_one, max_self, mul_one] at h
    rw [show δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 by ring]
    exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h) hd1Impl
  have h3 := hmul (-1) 2
  rw [show (-1 : F) * 2 = -2 by ring, Valuation.map_neg, map_one, one_mul] at h3
  rw [show δ (-2) + 2 = (δ (-2) - -1 * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) by ring]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ h3 hpr) ?_
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left hdm zero_le

theorem algebraMapBound_43 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (z : K)
    (hz : z ^ 8 = -1) : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2 := by
  set ζ := algebraMap K F z with tgInProof
  have hζ : ζ ^ 8 = -1 := by rw [tgInProof, ← map_pow, hz, map_neg, map_one]
  have h1 : w ζ = 1 := oneIdentity_198 w hζ
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast valueNeZero_672 (K := K) (F := F) 2 (by norm_num)
  have hValuationDistinct_13 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hR2Impl := (hR K F w δ hw hap).2 ζ (subLtOne_12 w hw hζ)
  rw [show ζ ^ 8 - 1 = -2 by rw [hζ]; ring] at hR2Impl
  have hsq : w (ζ ^ 2 - 1) ≤ 1 :=
    Valuation.map_sub_le _ (by rw [map_pow, h1, one_pow]) (by rw [map_one])
  have hrhs : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2 : F))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_right' hsq
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le
    · rw [Valuation.map_neg]
  have hE := hR2Impl.trans hrhs
  have hExpBound_9 : w (δ (-2) / 2 + 1) ≤ w 2 := by
    have e : w (δ (-2) / 2 + 1) = w (δ (-2) + 2) / w 2 := by
      rw [← map_div₀]; congr 1; field_simp
    rw [e, div_le_iff₀ (zero_lt_iff.mpr hValuationDistinct_13)]
    exact addLeMul_45 w δ hap
  have hmid : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
    rw [show 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
      (δ (-2) / 2 + 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) by ring]
    exact Valuation.map_sub_le _ hExpBound_9 hE
  rw [show 4 * δ ζ - ζ ^ 5 = -ζ * (4 * ζ ^ 7 * δ ζ + ζ ^ 4) by
      linear_combination (4 * δ ζ) * hζ,
    map_mul, Valuation.map_neg, h1, one_mul]
  exact hmid

theorem algebraMapIdentity_562 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

def epsInProof_3 {F : Type} [Field F] (δ : F → F) (ζ x : F) : F :=
  δ (ζ * x) - ζ * δ x - x * δ ζ

theorem mulBoundInProof_305 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F) (hvImpl : w ζ = 1) (x : F) :
    w (epsInProof_3 δ ζ x) ≤ w 2 * w x := by
  have h := hap.mul ζ x
  simp only [Nat.cast_ofNat, hvImpl, one_mul] at h
  exact h

def epsInProof_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (b : Fin 4 → F) : F :=
  -(4 * ζ * (epsInProof_3 δ ζ (b 3) * coordinateWronskian D b 1 2 + epsInProof_3 δ ζ (b 1) * coordinateWronskian D b 2 3))

def epsInProof {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (b : Fin 4 → F) : F :=
  4 * ζ * (epsInProof_3 δ ζ (b 1) * coordinateWronskian D b 0 3 - epsInProof_3 δ ζ (b 3) * coordinateWronskian D b 0 1)

theorem powIdentity_1023 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F) :
    scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 b) 0 = -(ζ ^ 2 * scaledDifferentialMinor D δ b 0) - ζ * (4 * δ ζ) * (b 2 * coordinateWronskian D b 1 3) +
      epsInProof_4 D δ ζ b := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, coordinateWronskian,
    epsInProof_4, epsInProof_3, evalEqZero_3]
  simp [Fin.succAbove, hD]
  ring

theorem powIdentity_809 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F) :
    scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 b) 2 = -(ζ ^ 2 * scaledDifferentialMinor D δ b 2) + ζ * (4 * δ ζ) * (b 0 * coordinateWronskian D b 1 3) +
      epsInProof D δ ζ b := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, coordinateWronskian,
    epsInProof, epsInProof_3, evalEqZero_3]
  simp [Fin.succAbove, Fin.lt_def, hD]
  ring

theorem equivPermEqPow_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F)
    (h0 : b 0 ≠ 0) :
    equivPerm_6 D δ (evalEqZero_3 ζ 2 b) - ζ ^ 4 * equivPerm_6 D δ b =
      (b 2 * coordinateWronskian D b 1 3 * (2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * scaledDifferentialMinor D δ b 0 - 2 * scaledDifferentialMinor D δ b 0 +
          ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 * (b 2 * coordinateWronskian D b 1 3) +
          2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5) * (b 2 * coordinateWronskian D b 1 3) - 2 * ζ ^ 4 * (b 1 * coordinateWronskian D b 2 3)) +
        2 * (-(ζ ^ 2 * scaledDifferentialMinor D δ b 0) - ζ * (4 * δ ζ) * (b 2 * coordinateWronskian D b 1 3)) *
          epsInProof_4 D δ ζ b + epsInProof_4 D δ ζ b ^ 2) / b 0 ^ 7 := by
  have hM := powIdentity_1023 D δ ζ hD b
  have hc : equivPerm_6 D δ (evalEqZero_3 ζ 2 b) * b 0 ^ 7 = scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 b) 0 ^ 2 +
      ζ ^ 4 * b 2 * b 3 * coordinateWronskian D b 1 3 * coordinateWronskian D b 1 2 := by
    have e : equivPerm_6 D δ (evalEqZero_3 ζ 2 b) = (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 b) 0 ^ 2 +
        ζ ^ 4 * b 2 * b 3 * coordinateWronskian D b 1 3 * coordinateWronskian D b 1 2) / b 0 ^ 7 := by
      unfold equivPerm_6
      congr 1
      simp [evalEqZero_3, coordinateWronskian, hD]
      ring
    rw [e]
    exact div_mul_cancel₀ _ (pow_ne_zero _ h0)
  have hb : equivPerm_6 D δ b * b 0 ^ 7 = scaledDifferentialMinor D δ b 0 ^ 2 + b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3 :=
    div_mul_cancel₀ _ (pow_ne_zero _ h0)
  rw [hM] at hc
  rw [eq_div_iff (pow_ne_zero _ h0)]
  unfold epsInProof_4 coordinateWronskian at *
  linear_combination hc - ζ ^ 4 * hb + (b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) *
    (ζ ^ 4 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) + 2 * scaledDifferentialMinor D δ b 0)) * hζ

theorem equivPermEqPow_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h2 : b 2 ≠ 0) :
    equivPerm_8 D δ (evalEqZero_3 ζ 2 b) - ζ ^ 4 * equivPerm_8 D δ b =
      (coordinateWronskian D b 1 3 * (2 * scaledDifferentialMinor D δ b 2 * b 0 ^ 8 -
               2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * scaledDifferentialMinor D δ b 2 * b 0 ^ 8 +
               (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) * (b 0 ^ 9 * coordinateWronskian D b 1 3) +
               2 * ζ ^ 4 * (coordinateWronskian D b 1 3 * b 0 * (b 3 ^ 8 - b 2 ^ 8)) -
               2 * ζ ^ 4 * (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1)) +
        b 0 ^ 7 * (2 * (-(ζ ^ 2 * scaledDifferentialMinor D δ b 2) + ζ * (4 * δ ζ) * (b 0 * coordinateWronskian D b 1 3)) *
          epsInProof D δ ζ b + epsInProof D δ ζ b ^ 2)) / b 2 ^ 14 := by
  have hM := powIdentity_809 D δ ζ hD b
  have hc : equivPerm_8 D δ (evalEqZero_3 ζ 2 b) * b 2 ^ 14 = b 0 ^ 7 * scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 b) 2 ^ 2 +
      ζ ^ 2 * coordinateWronskian D b 3 1 * (b 2 ^ 8 * (ζ * b 1) * (ζ * coordinateWronskian D b 0 3) +
        (b 0 ^ 8 - (ζ * b 3) ^ 8) * b 0 * (ζ ^ 2 * coordinateWronskian D b 3 1)) := by
    have e : equivPerm_8 D δ (evalEqZero_3 ζ 2 b) = (b 0 ^ 7 * scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 b) 2 ^ 2 +
        ζ ^ 2 * coordinateWronskian D b 3 1 * (b 2 ^ 8 * (ζ * b 1) * (ζ * coordinateWronskian D b 0 3) +
          (b 0 ^ 8 - (ζ * b 3) ^ 8) * b 0 * (ζ ^ 2 * coordinateWronskian D b 3 1))) / b 2 ^ 14 := by
      unfold equivPerm_8
      congr 1
      simp [evalEqZero_3, coordinateWronskian, hD, eighthPowerDifference]
      ring
    rw [e]
    exact div_mul_cancel₀ _ (pow_ne_zero _ h2)
  have hb : equivPerm_8 D δ b * b 2 ^ 14 = b 0 ^ 7 * scaledDifferentialMinor D δ b 2 ^ 2 +
      coordinateWronskian D b 1 3 * (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1 + eighthPowerDifference b * b 0 * coordinateWronskian D b 1 3) :=
    div_mul_cancel₀ _ (pow_ne_zero _ h2)
  rw [hM] at hc
  rw [eq_div_iff (pow_ne_zero _ h2)]
  unfold epsInProof coordinateWronskian eighthPowerDifference at *
  linear_combination hc - ζ ^ 4 * hb + (b 0 * (b 1 * D (b 3) - b 3 * D (b 1)) *
    (ζ ^ 4 * b 0 ^ 8 * (b 1 * D (b 3) - b 3 * D (b 1)) - 2 * b 0 ^ 7 * scaledDifferentialMinor D δ b 2 -
      ζ ^ 4 * b 3 ^ 8 * (b 1 * D (b 3) - b 3 * D (b 1)))) * hζ -
    (b 0 * ζ ^ 4 * (b 1 * D (b 3) - b 3 * D (b 1)) ^ 2) * hE

theorem mulBoundInProof_391 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {p q : Γ}
    (hx : w x ≤ p) (hy : w y ≤ q) : w (x * y) ≤ p * q := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem mulLeC_7 {F : Type} [Field F] (w : Valuation F Γ) {N d : F} {n c : Γ} {k : ℕ}
    (hn : n ≠ 0) (hd : w d = n ^ (k + 1)) (hN : w N ≤ c * n ^ k) : w (N / d) * n ≤ c := by
  rw [map_div₀, hd, pow_succ, div_mul_eq_mul_div, mul_div_mul_right _ _ hn,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hN

theorem powEqMax_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : maxCoordinateValuation w b ≠ 0) :
    (∀ k : ℕ, w (ζ ^ k) = 1) ∧ w ζ = 1 ∧ w (4 * δ ζ - ζ ^ 5) ≤ 1 ∧
      w ((4 * δ ζ - ζ ^ 5) ^ 2) ≤ w 2 ∧ w (4 * δ ζ) ≤ 1 ∧ w (4 : F) ≤ 1 ∧
      (∀ i j, w (coordinateWronskian D b i j) ≤ max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) * maxCoordinateValuation w b ^ 2) ∧
      (∀ k, w (scaledDifferentialMinor D δ b k) ≤ max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) * maxCoordinateValuation w b ^ 3) ∧
      (∀ i j k, w (b i * coordinateWronskian D b j k) ≤ max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) * maxCoordinateValuation w b ^ 3) ∧
      ∀ i j k, w (epsInProof_3 δ ζ (b i) * coordinateWronskian D b j k) ≤
        w 2 * (max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) * maxCoordinateValuation w b ^ 3) := by
  have hvImpl : w ζ = 1 := oneIdentity_198 w hζ
  have hz : ∀ k : ℕ, w (ζ ^ k) = 1 := fun k => by rw [map_pow, hvImpl, one_pow]
  have h1 : w 2 ≤ 1 := hw.le
  have hs1 : w (4 * δ ζ - ζ ^ 5) ≤ 1 := hk.trans h1
  have hplImpl : ∀ i j, w (coordinateWronskian D b i j) ≤ max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) * maxCoordinateValuation w b ^ 2 := fun i j =>
    (powBoundInProof_1341 D w b hn i j).trans (mul_le_mul' (le_max_left _ _) le_rfl)
  refine ⟨hz, hvImpl, hs1, ?_, ?_, ?_, hplImpl, fun k =>
    (powBoundInProof_1155 D w δ b hn k).trans (mul_le_mul' (le_max_right _ _) le_rfl), ?_, ?_⟩
  · rw [map_pow, sq]
    exact (mul_le_mul' hk hs1).trans (le_of_eq (mul_one _))
  · have e : 4 * δ ζ = (4 * δ ζ - ζ ^ 5) + ζ ^ 5 := by ring
    rw [e]; exact Valuation.map_add_le _ hs1 (hz 5).le
  · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h1 h1
  · intro i j k
    refine (mulBoundInProof_391 w (leSupMemUnivLe_20 w b i) (hplImpl j k)).trans (le_of_eq ?_)
    (simp only [pow_succ, pow_zero, one_mul]); ac_rfl
  · intro i j k
    refine (mulBoundInProof_391 w ((mulBoundInProof_305 w δ hap ζ hvImpl (b i)).trans
      (mul_le_mul' le_rfl (leSupMemUnivLe_20 w b i))) (hplImpl j k)).trans (le_of_eq ?_)
    (simp only [pow_succ, pow_zero, one_mul]); ac_rfl

theorem equivPermLeMax_16 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (b : Fin 4 → F) (hn : maxCoordinateValuation w b ≠ 0) (h0 : w (b 0) = maxCoordinateValuation w b) :
    w (equivPerm_6 D δ (evalEqZero_3 ζ 2 b) - ζ ^ 4 * equivPerm_6 D δ b) * maxCoordinateValuation w b ≤
      w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 := by
  have hb0Impl : b 0 ≠ 0 := fun h => hn (by rw [← h0, h, map_zero])
  obtain ⟨hz, hvImpl, hs1, hs2Impl, h4, degreeOfInProof_2, -, hmi, hbpImpl, hE⟩ :=
    powEqMax_5 D w δ hw hap ζ hζ hk b hn
  rw [equivPermEqPow_7 D δ ζ hζ hD b hb0Impl]
  set n := maxCoordinateValuation w b
  set T := max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b)
  have h1 : w 2 ≤ 1 := hw.le
  have hR : w (epsInProof_4 D δ ζ b) ≤ w 2 * (T * n ^ 3) := by
    unfold epsInProof_4
    rw [Valuation.map_neg]
    exact (mulBoundInProof_391 w (mulBoundInProof_391 w degreeOfInProof_2 hvImpl.le)
      (Valuation.map_add_le _ (hE 3 1 2) (hE 1 2 3))).trans (le_of_eq (by rw [mul_one, one_mul]))
  have hG : w (-(ζ ^ 2 * scaledDifferentialMinor D δ b 0) - ζ * (4 * δ ζ) * (b 2 * coordinateWronskian D b 1 3)) ≤ T * n ^ 3 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [Valuation.map_neg]
      exact (mulBoundInProof_391 w (hz 2).le (hmi 0)).trans (le_of_eq (one_mul _))
    · exact (mulBoundInProof_391 w (mulBoundInProof_391 w hvImpl.le h4) (hbpImpl 2 1 3)).trans
        (le_of_eq (by rw [mul_one, one_mul]))
  have hQ : w (2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * scaledDifferentialMinor D δ b 0 - 2 * scaledDifferentialMinor D δ b 0 +
      ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 * (b 2 * coordinateWronskian D b 1 3) +
      2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5) * (b 2 * coordinateWronskian D b 1 3) - 2 * ζ ^ 4 * (b 1 * coordinateWronskian D b 2 3)) ≤
      w 2 * (T * n ^ 3) := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_sub_le _ ?_ ?_) ?_) ?_) ?_
    · exact (mulBoundInProof_391 w (mulBoundInProof_391 w (mulBoundInProof_391 w le_rfl (hz 3).le) hs1)
        (hmi 0)).trans (le_of_eq (by rw [mul_one, mul_one]))
    · exact mulBoundInProof_391 w le_rfl (hmi 0)
    · exact (mulBoundInProof_391 w (mulBoundInProof_391 w (hz 2).le hs2Impl) (hbpImpl 2 1 3)).trans
        (le_of_eq (by rw [one_mul]))
    · exact (mulBoundInProof_391 w (mulBoundInProof_391 w (mulBoundInProof_391 w le_rfl (hz 7).le) hs1)
        (hbpImpl 2 1 3)).trans (le_of_eq (by rw [mul_one, mul_one]))
    · exact (mulBoundInProof_391 w (mulBoundInProof_391 w le_rfl (hz 4).le) (hbpImpl 1 2 3)).trans
        (le_of_eq (by rw [mul_one]))
  refine mulLeC_7 w (k := 6) hn (by rw [map_pow, h0]) ?_
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · exact (mulBoundInProof_391 w (hbpImpl 2 1 3) hQ).trans (le_of_eq (by
      simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
  · calc _ ≤ w 2 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) :=
          mulBoundInProof_391 w (mulBoundInProof_391 w le_rfl hG) hR
      _ ≤ 1 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) := mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  · rw [map_pow]
    calc _ ≤ (w 2 * (T * n ^ 3)) ^ 2 := pow_le_pow_left' hR 2
      _ ≤ (1 * (T * n ^ 3)) * (w 2 * (T * n ^ 3)) := by
          rw [sq]; exact mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]

theorem equivPermLeMax_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (b : Fin 4 → F) (hPowIdentity_16 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : maxCoordinateValuation w b ≠ 0)
    (h2 : w (b 2) = maxCoordinateValuation w b) :
    w (equivPerm_8 D δ (evalEqZero_3 ζ 2 b) - ζ ^ 4 * equivPerm_8 D δ b) * maxCoordinateValuation w b ≤
      w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 := by
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  obtain ⟨hz, hvImpl, hs1, hs2Impl, h4, degreeOfInProof_2, hplImpl, hmi, hbpImpl, hE⟩ :=
    powEqMax_5 D w δ hw hap ζ hζ hk b hn
  rw [equivPermEqPow_14 D δ ζ hζ hD b hPowIdentity_16 hb2]
  have hAevalEqPow := powBoundInProof_1522 w b
  have hle := leSupMemUnivLe_20 w b
  set n := maxCoordinateValuation w b
  set T := max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b)
  have h1 : w 2 ≤ 1 := hw.le
  have hR : w (epsInProof D δ ζ b) ≤ w 2 * (T * n ^ 3) := by
    unfold epsInProof
    exact (mulBoundInProof_391 w (mulBoundInProof_391 w degreeOfInProof_2 hvImpl.le)
      (Valuation.map_sub_le _ (hE 1 0 3) (hE 3 0 1))).trans (le_of_eq (by rw [mul_one, one_mul]))
  have hG : w (-(ζ ^ 2 * scaledDifferentialMinor D δ b 2) + ζ * (4 * δ ζ) * (b 0 * coordinateWronskian D b 1 3)) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [Valuation.map_neg]
      exact (mulBoundInProof_391 w (hz 2).le (hmi 2)).trans (le_of_eq (one_mul _))
    · exact (mulBoundInProof_391 w (mulBoundInProof_391 w hvImpl.le h4) (hbpImpl 0 1 3)).trans
        (le_of_eq (by rw [mul_one, one_mul]))
  have emptyInProof_10 : w (2 * (-(ζ ^ 2 * scaledDifferentialMinor D δ b 2) + ζ * (4 * δ ζ) * (b 0 * coordinateWronskian D b 1 3)) *
      epsInProof D δ ζ b + epsInProof D δ ζ b ^ 2) ≤ w 2 * T ^ 2 * n ^ 6 := by
    refine Valuation.map_add_le _ ?_ ?_
    · calc _ ≤ w 2 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) :=
            mulBoundInProof_391 w (mulBoundInProof_391 w le_rfl hG) hR
        _ ≤ 1 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) := mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
        _ = w 2 * T ^ 2 * n ^ 6 := by
            (simp only [pow_succ, pow_zero, one_mul]); ac_rfl
    · rw [map_pow]
      calc _ ≤ (w 2 * (T * n ^ 3)) ^ 2 := pow_le_pow_left' hR 2
        _ ≤ (1 * (T * n ^ 3)) * (w 2 * (T * n ^ 3)) := by
            rw [sq]; exact mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
        _ = w 2 * T ^ 2 * n ^ 6 := by
            (simp only [pow_succ, pow_zero, one_mul]); ac_rfl
  have coreCondition_54 : w (b 3 ^ 8 - b 2 ^ 8) ≤ n ^ 8 := Valuation.map_sub_le _ (hAevalEqPow 3 8) (hAevalEqPow 2 8)
  have hQ : w (2 * scaledDifferentialMinor D δ b 2 * b 0 ^ 8 -
      2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * scaledDifferentialMinor D δ b 2 * b 0 ^ 8 +
      (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) * (b 0 ^ 9 * coordinateWronskian D b 1 3) +
      2 * ζ ^ 4 * (coordinateWronskian D b 1 3 * b 0 * (b 3 ^ 8 - b 2 ^ 8)) -
      2 * ζ ^ 4 * (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1)) ≤ w 2 * (T * n ^ 11) := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_sub_le _ ?_ ?_) ?_) ?_) ?_
    · exact (mulBoundInProof_391 w (mulBoundInProof_391 w le_rfl (hmi 2)) (hAevalEqPow 0 8)).trans
        (le_of_eq (by (simp only [pow_succ, pow_zero, one_mul]); ac_rfl))
    · exact (mulBoundInProof_391 w (mulBoundInProof_391 w (mulBoundInProof_391 w
        (mulBoundInProof_391 w le_rfl (hz 3).le) hs1) (hmi 2)) (hAevalEqPow 0 8)).trans
        (le_of_eq (by (simp only [pow_succ, pow_zero, one_mul]); ac_rfl))
    · have hf : w (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) ≤ w 2 :=
        Valuation.map_add_le _ ((mulBoundInProof_391 w (hz 2).le hs2Impl).trans (le_of_eq (one_mul _)))
          ((mulBoundInProof_391 w (mulBoundInProof_391 w le_rfl (hz 7).le) hs1).trans
            (le_of_eq (by rw [mul_one, mul_one])))
      exact (mulBoundInProof_391 w hf (mulBoundInProof_391 w (hAevalEqPow 0 9) (hplImpl 1 3))).trans
        (le_of_eq (by (simp only [pow_succ, pow_zero, one_mul]); ac_rfl))
    · exact (mulBoundInProof_391 w (mulBoundInProof_391 w le_rfl (hz 4).le) (mulBoundInProof_391 w
        (mulBoundInProof_391 w (hplImpl 1 3) (hle 0)) coreCondition_54)).trans
        (le_of_eq (by (simp only [pow_succ, pow_zero, one_mul]); ac_rfl))
    · exact (mulBoundInProof_391 w (mulBoundInProof_391 w le_rfl (hz 4).le) (mulBoundInProof_391 w
        (mulBoundInProof_391 w (hAevalEqPow 2 8) (hle 3)) (hplImpl 0 1))).trans
        (le_of_eq (by (simp only [pow_succ, pow_zero, one_mul]); ac_rfl))
  refine mulLeC_7 w (k := 13) hn (by rw [map_pow, h2]) ?_
  refine Valuation.map_add_le _ ?_ ?_
  · exact (mulBoundInProof_391 w (hplImpl 1 3) hQ).trans (le_of_eq (by
      (simp only [pow_succ, pow_zero, one_mul]); ac_rfl))
  · exact (mulBoundInProof_391 w (hAevalEqPow 0 7) emptyInProof_10).trans (le_of_eq (by
      rw [mul_comm (n ^ 7), mul_assoc (w 2 * T ^ 2), ← pow_add]))

theorem equivPermIdentity_50 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : maxCoordinateValuation w b ≠ 0) :
    (w (b 0) = maxCoordinateValuation w b → w (equivPerm_6 D δ (evalEqZero_3 (algebraMap K F z) 2 b) - algebraMap K F z ^ 4 * equivPerm_6 D δ b) * maxCoordinateValuation w b ≤
      w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) ∧
    (b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 → w (b 2) = maxCoordinateValuation w b →
      w (equivPerm_8 D δ (evalEqZero_3 (algebraMap K F z) 2 b) - algebraMap K F z ^ 4 * equivPerm_8 D δ b) * maxCoordinateValuation w b ≤
        w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  exact ⟨fun h0 => equivPermLeMax_16 D w δ hw hap _ hζ (algebraMapIdentity_562 D z) hk b hn h0,
    fun hE h2 => equivPermLeMax_11 D w δ hw hap _ hζ (algebraMapIdentity_562 D z) hk b hE hn h2⟩

theorem algebraMapIdentity_388 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

theorem algebraMapIdentity_567 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (z : K) (b : Fin 4 → F) :
    scaledDifferentialMinor D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] 0 =
      -algebraMap K F z * scaledDifferentialMinor D δ b 0 +
        algebraMap K F z ^ 5 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) +
        (b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
          4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
            b 2 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1)) := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove]
  ring

theorem algebraMapIdentity_418 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (z : K) (b : Fin 4 → F) :
    scaledDifferentialMinor D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] 2 =
      -algebraMap K F z *
          (scaledDifferentialMinor D δ b 2 + algebraMap K F z ^ 4 * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) +
        -((b 0 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
          4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
            b 0 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1))) := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove]
  ring

theorem epsIdentity_2 {F : Type} [Field F] (z b1Impl b2Impl b3Impl d1 d2 d3 m0 eps e : F)
    (hz : z ^ 8 = -1) :
    (-z * m0 + z ^ 5 * b2Impl * (b1Impl * d3 - b3Impl * d1) + (b2Impl * eps + 4 * e) * (b1Impl * d3 - b3Impl * d1)) ^ 2
    + b3Impl * (z * b2Impl) * (b3Impl * d1 - b1Impl * d3) * (z * b2Impl * d1 - b1Impl * (z * d2)) =
      z ^ 7 * (z ^ 11 * (
        m0 ^ 2 + b1Impl * b2Impl * (b1Impl * d3 - b3Impl * d1) * (b2Impl * d3 - b3Impl * d2)) +
        2 * (z ^ 11 * (-(z ^ 4 * b2Impl * (b1Impl * d3 - b3Impl * d1) * m0) - b1Impl * b2Impl * (b1Impl * d3 -
        b3Impl * d1) * (b2Impl * d3 - b3Impl * d2))) - z * (((b2Impl * eps + 4 * e) * (b1Impl * d3 -
        b3Impl * d1)) * (2 * (-z * m0 + z ^ 5 * b2Impl * (b1Impl * d3 - b3Impl * d1)) + (b2Impl * eps +
        4 * e) * (b1Impl * d3 - b3Impl * d1)))) := by
  linear_combination (
    b1Impl ^ 2*b2Impl ^ 2*d3 ^ 2*eps ^ 2 + 2*b1Impl ^ 2*b2Impl ^ 2*d3 ^ 2*eps*z ^ 5 +
    b1Impl ^ 2*b2Impl ^ 2*d3 ^ 2*z ^ 10 - b1Impl ^ 2*b2Impl*b3Impl*d2*d3*z ^ 10 + b1Impl ^ 2*b2Impl*b3Impl*d2*d3*z ^ 2 +
    8*b1Impl ^ 2*b2Impl*d3 ^ 2*e*eps + 8*b1Impl ^ 2*b2Impl*d3 ^ 2*e*z ^ 5 + 16*b1Impl ^ 2*d3 ^ 2*e ^ 2 -
    2*b1Impl*b2Impl ^ 2*b3Impl*d1*d3*eps ^ 2 - 4*b1Impl*b2Impl ^ 2*b3Impl*d1*d3*eps*z ^ 5 - b1Impl*b2Impl ^ 2*b3Impl*d1*d3*z ^ 10 -
    b1Impl*b2Impl ^ 2*b3Impl*d1*d3*z ^ 2 + b1Impl*b2Impl*b3Impl ^ 2*d1*d2*z ^ 10 - b1Impl*b2Impl*b3Impl ^ 2*d1*d2*z ^ 2 -
    16*b1Impl*b2Impl*b3Impl*d1*d3*e*eps - 16*b1Impl*b2Impl*b3Impl*d1*d3*e*z ^ 5 - 2*b1Impl*b2Impl*d3*eps*m0*z +
    2*b1Impl*b2Impl*d3*m0*z ^ 14 - 2*b1Impl*b2Impl*d3*m0*z ^ 6 - 32*b1Impl*b3Impl*d1*d3*e ^ 2 - 8*b1Impl*d3*e*m0*z +
    b2Impl ^ 2*b3Impl ^ 2*d1 ^ 2*eps ^ 2 + 2*b2Impl ^ 2*b3Impl ^ 2*d1 ^ 2*eps*z ^ 5 + b2Impl ^ 2*b3Impl ^ 2*d1 ^ 2*z ^ 2
    + 8*b2Impl*b3Impl ^ 2*d1 ^ 2*e*eps + 8*b2Impl*b3Impl ^ 2*d1 ^ 2*e*z ^ 5 + 2*b2Impl*b3Impl*d1*eps*m0*z -
    2*b2Impl*b3Impl*d1*m0*z ^ 14 + 2*b2Impl*b3Impl*d1*m0*z ^ 6 + 16*b3Impl ^ 2*d1 ^ 2*e ^ 2 + 8*b3Impl*d1*e*m0*z -
    m0 ^ 2*z ^ 10 + m0 ^ 2*z ^ 2) * hz

theorem epsEqPow {F : Type} [Field F] (z b0Impl b1Impl b2Impl b3Impl d0 d1 d3 prodEqMul eps e : F)
    (hz : z ^ 8 = -1) (hE : b0Impl ^ 8 + b3Impl ^ 8 = b1Impl ^ 8 + b2Impl ^ 8) :
    (z * b0Impl) ^ 7 * (-z * (prodEqMul + z ^ 4 * b0Impl * (b1Impl * d3 - b3Impl * d1)) + -((b0Impl * eps +
    4 * e) * (b1Impl * d3 - b3Impl * d1))) ^ 2 + (b3Impl * d1 - b1Impl * d3) * ((z * b2Impl) ^ 8 * b1Impl * (z * b0Impl * d3
    - b3Impl * (z * d0)) + ((z * b0Impl) ^ 8 - b3Impl ^ 8) * (z * b0Impl) * (b3Impl * d1 - b1Impl * d3)) =
      z ^ 14 * (z ^ 11 * (
        b0Impl ^ 7 * prodEqMul ^ 2 + (b1Impl * d3 - b3Impl * d1) * (b2Impl ^ 8 * b3Impl * (b0Impl * d1 - b1Impl * d0) + (b0Impl ^ 8 -
        b1Impl ^ 8) * b0Impl * (b1Impl * d3 - b3Impl * d1))) +
        2 * (z ^ 11 * (z ^ 4 * b0Impl ^ 8 * (b1Impl * d3 - b3Impl * d1) * prodEqMul - (b0Impl ^ 8 -
        b1Impl ^ 8) * b0Impl * (b1Impl * d3 - b3Impl * d1) ^ 2 - b2Impl ^ 8 * b3Impl * (b0Impl * d1 - b1Impl * d0) * (b1Impl * d3 -
        b3Impl * d1))) - z * b0Impl ^ 7 * (-((b0Impl * eps + 4 * e) * (b1Impl * d3 - b3Impl * d1)) * (2 * (-z * (prodEqMul
        + z ^ 4 * b0Impl * (b1Impl * d3 - b3Impl * d1))) + -((b0Impl * eps + 4 * e) * (b1Impl * d3 - b3Impl * d1))))) := by
  linear_combination (
    -z*(-b0Impl ^ 9*b1Impl ^ 2*d3 ^ 2*eps ^ 2*z ^ 6 - 2*b0Impl ^ 9*b1Impl ^ 2*d3 ^ 2*eps*z ^ 11 -
    b0Impl ^ 9*b1Impl ^ 2*d3 ^ 2*z ^ 16 - b0Impl ^ 9*b1Impl ^ 2*d3 ^ 2 + 2*b0Impl ^ 9*b1Impl*b3Impl*d1*d3*eps ^ 2*z ^ 6 +
    4*b0Impl ^ 9*b1Impl*b3Impl*d1*d3*eps*z ^ 11 + 2*b0Impl ^ 9*b1Impl*b3Impl*d1*d3*z ^ 16 + 2*b0Impl ^ 9*b1Impl*b3Impl*d1*d3 -
    b0Impl ^ 9*b3Impl ^ 2*d1 ^ 2*eps ^ 2*z ^ 6 - 2*b0Impl ^ 9*b3Impl ^ 2*d1 ^ 2*eps*z ^ 11 -
    b0Impl ^ 9*b3Impl ^ 2*d1 ^ 2*z ^ 16 - b0Impl ^ 9*b3Impl ^ 2*d1 ^ 2 - 8*b0Impl ^ 8*b1Impl ^ 2*d3 ^ 2*e*eps*z ^ 6 -
    8*b0Impl ^ 8*b1Impl ^ 2*d3 ^ 2*e*z ^ 11 + 16*b0Impl ^ 8*b1Impl*b3Impl*d1*d3*e*eps*z ^ 6 +
    16*b0Impl ^ 8*b1Impl*b3Impl*d1*d3*e*z ^ 11 - 2*b0Impl ^ 8*b1Impl*d3*eps*prodEqMul*z ^ 7 + 2*b0Impl ^ 8*b1Impl*d3*prodEqMul*z ^ 20 -
    2*b0Impl ^ 8*b1Impl*d3*prodEqMul*z ^ 12 - 8*b0Impl ^ 8*b3Impl ^ 2*d1 ^ 2*e*eps*z ^ 6 -
    8*b0Impl ^ 8*b3Impl ^ 2*d1 ^ 2*e*z ^ 11 + 2*b0Impl ^ 8*b3Impl*d1*eps*prodEqMul*z ^ 7 - 2*b0Impl ^ 8*b3Impl*d1*prodEqMul*z ^ 20 +
    2*b0Impl ^ 8*b3Impl*d1*prodEqMul*z ^ 12 - 16*b0Impl ^ 7*b1Impl ^ 2*d3 ^ 2*e ^ 2*z ^ 6 +
    32*b0Impl ^ 7*b1Impl*b3Impl*d1*d3*e ^ 2*z ^ 6 - 8*b0Impl ^ 7*b1Impl*d3*e*prodEqMul*z ^ 7 -
    16*b0Impl ^ 7*b3Impl ^ 2*d1 ^ 2*e ^ 2*z ^ 6 + 8*b0Impl ^ 7*b3Impl*d1*e*prodEqMul*z ^ 7 + b0Impl ^ 7*prodEqMul ^ 2*z ^ 16 -
    b0Impl ^ 7*prodEqMul ^ 2*z ^ 8 + b0Impl*b1Impl ^ 10*d3 ^ 2*z ^ 16 - b0Impl*b1Impl ^ 10*d3 ^ 2*z ^ 8 + b0Impl*b1Impl ^ 10*d3 ^ 2
    - 2*b0Impl*b1Impl ^ 9*b3Impl*d1*d3*z ^ 16 + 2*b0Impl*b1Impl ^ 9*b3Impl*d1*d3*z ^ 8 - 2*b0Impl*b1Impl ^ 9*b3Impl*d1*d3 +
    b0Impl*b1Impl ^ 8*b3Impl ^ 2*d1 ^ 2*z ^ 16 - b0Impl*b1Impl ^ 8*b3Impl ^ 2*d1 ^ 2*z ^ 8 + b0Impl*b1Impl ^ 8*b3Impl ^ 2*d1 ^ 2 +
    b0Impl*b1Impl ^ 2*b2Impl ^ 8*d3 ^ 2 - b0Impl*b1Impl*b2Impl ^ 8*b3Impl*d1*d3*z ^ 16 + b0Impl*b1Impl*b2Impl ^ 8*b3Impl*d1*d3*z ^ 8 -
    2*b0Impl*b1Impl*b2Impl ^ 8*b3Impl*d1*d3 + b0Impl*b2Impl ^ 8*b3Impl ^ 2*d1 ^ 2*z ^ 16 - b0Impl*b2Impl ^ 8*b3Impl ^ 2*d1 ^ 2*z ^ 8 +
    b0Impl*b2Impl ^ 8*b3Impl ^ 2*d1 ^ 2 + b1Impl ^ 2*b2Impl ^ 8*b3Impl*d0*d3*z ^ 16 - b1Impl ^ 2*b2Impl ^ 8*b3Impl*d0*d3*z ^ 8 -
    b1Impl*b2Impl ^ 8*b3Impl ^ 2*d0*d1*z ^ 16 + b1Impl*b2Impl ^ 8*b3Impl ^ 2*d0*d1*z ^ 8)) * hz +
    (-b0Impl*z*(b1Impl*d3 - b3Impl*d1) ^ 2) * hE

theorem mulBoundInProof_443 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {A B : Γ}
    (hx : w x ≤ A) (hy : w y ≤ B) : w (x * y) ≤ A * B := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem epsLePow_2 {F : Type} [Field F] (w : Valuation F Γ) {z b1Impl b2Impl p q m0 eps e : F}
    {n T : Γ} (hz : w z = 1) (h1 : w b1Impl ≤ n) (hb2 : w b2Impl ≤ n) (hp : w p ≤ T * n ^ 2)
    (hq : w q ≤ T * n ^ 2) (hm : w m0 ≤ T * n ^ 3) (hε : w eps ≤ w 2) (he : w e ≤ w 2 * n)
    (h2 : w 2 ≤ 1) :
    w (
      2 * (z ^ 11 * (-(z ^ 4 * b2Impl * p * m0) - b1Impl * b2Impl * p * q)) - z * (((b2Impl * eps +
      4 * e) * p) * (2 * (-z * m0 + z ^ 5 * b2Impl * p) + (b2Impl * eps + 4 * e) * p))) ≤
      w 2 * T ^ 2 * n ^ 6 := by
  have hzkImpl : ∀ k : ℕ, w (z ^ k) = 1 := fun k => by rw [map_pow, hz, one_pow]
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have hr : w (b2Impl * eps + 4 * e) ≤ w 2 * n := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_comm (w 2)]; exact mul_le_mul' hb2 hε
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h4) he
  have hE : w ((b2Impl * eps + 4 * e) * p) ≤ w 2 * T * n ^ 3 := by
    calc _ ≤ w 2 * n * (T * n ^ 2) := mulBoundInProof_443 w hr hp
      _ = w 2 * T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hM : w (-z * m0 + z ^ 5 * b2Impl * p) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, Valuation.map_neg, hz, one_mul]; exact hm
    · rw [map_mul, map_mul, hzkImpl, one_mul]
      calc _ ≤ n * (T * n ^ 2) := mul_le_mul' hb2 hp
        _ = T * n ^ 3 := by
            simp only [pow_succ, pow_zero, mul_comm, mul_left_comm]
  have hS : w (2 * (-z * m0 + z ^ 5 * b2Impl * p) + (b2Impl * eps + 4 * e) * p) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h2) hM
    · calc _ ≤ w 2 * T * n ^ 3 := hE
        _ ≤ T * n ^ 3 := by rw [mul_assoc]; exact mul_le_of_le_one_left' h2
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, mul_assoc (w 2)]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, hzkImpl, one_mul]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [Valuation.map_neg, map_mul, map_mul, map_mul, hzkImpl, one_mul]
      calc _ ≤ n * (T * n ^ 2) * (T * n ^ 3) := mul_le_mul' (mul_le_mul' hb2 hp) hm
        _ = T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ n * n * (T * n ^ 2) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' h1 hb2) hp) hq
        _ = T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  · rw [map_mul, hz, one_mul]
    calc _ ≤ w 2 * T * n ^ 3 * (T * n ^ 3) := mulBoundInProof_443 w hE hS
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem epsLePow {F : Type} [Field F] (w : Valuation F Γ)
    {z b0Impl b1Impl b2Impl b3Impl p r prodEqMul eps e : F} {n T : Γ} (hz : w z = 1) (h0 : w b0Impl ≤ n) (h1 : w b1Impl ≤ n)
    (hb2 : w b2Impl ≤ n) (h3 : w b3Impl ≤ n) (hp : w p ≤ T * n ^ 2) (hr : w r ≤ T * n ^ 2)
    (hm : w prodEqMul ≤ T * n ^ 3) (hε : w eps ≤ w 2) (he : w e ≤ w 2 * n) (h2 : w 2 ≤ 1) :
    w (
      2 * (z ^ 11 * (z ^ 4 * b0Impl ^ 8 * p * prodEqMul - (b0Impl ^ 8 - b1Impl ^ 8) * b0Impl * p ^ 2 -
      b2Impl ^ 8 * b3Impl * r * p)) - z * b0Impl ^ 7 * (-((b0Impl * eps + 4 * e) * p) * (2 * (-z * (prodEqMul +
      z ^ 4 * b0Impl * p)) + -((b0Impl * eps + 4 * e) * p)))) ≤
      w 2 * T ^ 2 * n ^ 13 := by
  have hzkImpl : ∀ k : ℕ, w (z ^ k) = 1 := fun k => by rw [map_pow, hz, one_pow]
  have hAevalEqPow : ∀ {x : F} (k : ℕ), w x ≤ n → w (x ^ k) ≤ n ^ k := fun k hx => by
    rw [map_pow]; exact pow_le_pow_left' hx k
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have hrrImpl : w (b0Impl * eps + 4 * e) ≤ w 2 * n := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_comm (w 2)]; exact mul_le_mul' h0 hε
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h4) he
  have hE : w (-((b0Impl * eps + 4 * e) * p)) ≤ w 2 * T * n ^ 3 := by
    rw [Valuation.map_neg]
    calc _ ≤ w 2 * n * (T * n ^ 2) := mulBoundInProof_443 w hrrImpl hp
      _ = w 2 * T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hM : w (2 * (-z * (prodEqMul + z ^ 4 * b0Impl * p))) ≤ T * n ^ 3 := by
    rw [map_mul]
    refine le_trans (mul_le_of_le_one_left' h2) ?_
    rw [map_mul, Valuation.map_neg, hz, one_mul]
    refine Valuation.map_add_le _ hm ?_
    rw [map_mul, map_mul, hzkImpl, one_mul]
    calc _ ≤ n * (T * n ^ 2) := mul_le_mul' h0 hp
      _ = T * n ^ 3 := by
          simp only [pow_succ, pow_zero, mul_comm, mul_left_comm]
  have hS : w (2 * (-z * (prodEqMul + z ^ 4 * b0Impl * p)) + -((b0Impl * eps + 4 * e) * p)) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ hM ?_
    calc _ ≤ w 2 * T * n ^ 3 := hE
      _ ≤ T * n ^ 3 := by rw [mul_assoc]; exact mul_le_of_le_one_left' h2
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, mul_assoc (w 2)]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, hzkImpl, one_mul]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · rw [map_mul, map_mul, map_mul, hzkImpl, one_mul]
      calc _ ≤ n ^ 8 * (T * n ^ 2) * (T * n ^ 3) := mul_le_mul' (mul_le_mul' (hAevalEqPow 8 h0) hp) hm
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
    · have hbe : w (b0Impl ^ 8 - b1Impl ^ 8) ≤ n ^ 8 := Valuation.map_sub_le _ (hAevalEqPow 8 h0) (hAevalEqPow 8 h1)
      rw [map_mul, map_mul, map_pow w p]
      calc _ ≤ n ^ 8 * n * (T * n ^ 2) ^ 2 :=
            mul_le_mul' (mul_le_mul' hbe h0) (pow_le_pow_left' hp 2)
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ n ^ 8 * n * (T * n ^ 2) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (hAevalEqPow 8 hb2) h3) hr) hp
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
  · rw [map_mul, map_mul, hz, one_mul]
    calc _ ≤ n ^ 7 * (w 2 * T * n ^ 3 * (T * n ^ 3)) :=
          mul_le_mul' (hAevalEqPow 7 h0) (mulBoundInProof_443 w hE hS)
      _ = w 2 * T ^ 2 * n ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem equivPermIdentity_31 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : maxCoordinateValuation w b ≠ 0) :
    (w (b 0) = maxCoordinateValuation w b → w (equivPerm_6 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] - algebraMap K F z ^ 11 * equivPerm_6 D δ b) * maxCoordinateValuation w b ≤
      w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) ∧
    (b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 → w (b 2) = maxCoordinateValuation w b →
      w (equivPerm_8 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] - algebraMap K F z ^ 11 * equivPerm_8 D δ b) * maxCoordinateValuation w b ≤
        w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) := by
  have hZBound_5 : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hzvImpl : w (algebraMap K F z) = 1 := oneIdentity_198 w hZBound_5
  have hz0Impl : algebraMap K F z ≠ 0 := by
    intro h; rw [h, map_zero] at hzvImpl; exact zero_ne_one hzvImpl
  have h2 : w 2 ≤ 1 := hw.le
  have hb : ∀ i, w (b i) ≤ maxCoordinateValuation w b := leSupMemUnivLe_20 w b
  have hP : ∀ i j, w (coordinateWronskian D b i j) ≤ max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) * maxCoordinateValuation w b ^ 2 := fun i j =>
    le_trans (powBoundInProof_1341 D w b hn i j) (mul_le_mul' (le_max_left _ _) le_rfl)
  have hM : ∀ k, w (scaledDifferentialMinor D δ b k) ≤ max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) * maxCoordinateValuation w b ^ 3 := fun k =>
    le_trans (powBoundInProof_1155 D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have he : ∀ i, w (δ (algebraMap K F z * b i) - algebraMap K F z * δ (b i) -
      b i * δ (algebraMap K F z)) ≤ w 2 * maxCoordinateValuation w b := by
    intro i
    have h := hap.mul (algebraMap K F z) (b i)
    simp only [Nat.cast_ofNat] at h
    rw [hzvImpl, one_mul] at h
    exact le_trans h (mul_le_mul' le_rfl (hb i))
  constructor
  · intro h0
    have hb0Impl : b 0 ≠ 0 := by
      intro h; rw [h, map_zero] at h0; exact hn h0.symm
    have hA : equivPerm_6 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] *
        (algebraMap K F z * b 0) ^ 7 =
        (-(algebraMap K F z) * scaledDifferentialMinor D δ b 0 + (algebraMap K F z) ^ 5 * b 2 * (b 1 * D (b 3) -
        b 3 * D (b 1)) + (b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1))) ^ 2 +
        b 3 * ((algebraMap K F z) * b 2) * (b 3 * D (b 1) -
        b 1 * D (b 3)) * ((algebraMap K F z) * b 2 * D (b 1) -
        b 1 * ((algebraMap K F z) * D (b 2))) := by
      simp only [equivPerm_6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [div_mul_cancel₀ _ (pow_ne_zero 7 (mul_ne_zero hz0Impl hb0Impl)), algebraMapIdentity_567]
      simp only [coordinateWronskian, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, algebraMapIdentity_388]
    have hB : equivPerm_6 D δ b * b 0 ^ 7 =
        scaledDifferentialMinor D δ b 0 ^ 2 + b 1 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) *
          (b 2 * D (b 3) - b 3 * D (b 2)) := by
      unfold equivPerm_6 coordinateWronskian; exact div_mul_cancel₀ _ (pow_ne_zero 7 hb0Impl)
    have hidImpl := epsIdentity_2 (algebraMap K F z) (b 1) (b 2) (b 3) (D (b 1)) (D (b 2))
      (D (b 3)) (scaledDifferentialMinor D δ b 0) (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) - b 2 * δ (algebraMap K F z)) hZBound_5
    have hY : equivPerm_6 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] -
        algebraMap K F z ^ 11 * equivPerm_6 D δ b = (
        2 * ((algebraMap K F z) ^ 11 * (-((algebraMap K F z) ^ 4 * b 2 * coordinateWronskian D b 1 3 * scaledDifferentialMinor D δ b 0)
        - b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3)) -
        (algebraMap K F z) * (((b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * coordinateWronskian D b 1 3) * (2 * (-(algebraMap K F z) * scaledDifferentialMinor D δ b 0 +
        (algebraMap K F z) ^ 5 * b 2 * coordinateWronskian D b 1 3) + (b 2 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * coordinateWronskian D b 1 3))) / b 0 ^ 7 := by
      rw [eq_div_iff (pow_ne_zero 7 hb0Impl)]
      refine mul_left_cancel₀ (pow_ne_zero 7 hz0Impl) ?_
      simp only [coordinateWronskian]
      linear_combination hA + hidImpl - algebraMap K F z ^ 18 * hB
    rw [hY]
    have hbdImpl := epsLePow_2 w hzvImpl (hb 1) (hb 2) (hP 1 3) (hP 2 3) (hM 0) hk (he 2) h2
    have e1 : w (b 0 ^ 7) = maxCoordinateValuation w b ^ (6 + 1) := by rw [map_pow, h0]
    simpa using powLeC_4 w (k := 1) hn e1 hbdImpl
  · intro hE h2b
    have hb2 : b 2 ≠ 0 := by
      intro h; rw [h, map_zero] at h2b; exact hn h2b.symm
    have hA : equivPerm_8 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] *
        (algebraMap K F z * b 2) ^ 14 =
        ((algebraMap K F z) * b 0) ^ 7 * (-(algebraMap K F z) * (scaledDifferentialMinor D δ b 2 +
        (algebraMap K F z) ^ 4 * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) +
        -((b 0 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1)))) ^ 2 + (b 3 * D (b 1) -
        b 1 * D (b 3)) * (((algebraMap K F z) * b 2) ^ 8 * b 1 * ((algebraMap K F z) * b 0 * D (b 3)
        - b 3 * ((algebraMap K F z) * D (b 0))) + (((algebraMap K F z) * b 0) ^ 8 -
        b 3 ^ 8) * ((algebraMap K F z) * b 0) * (b 3 * D (b 1) - b 1 * D (b 3))) := by
      simp only [equivPerm_8, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [div_mul_cancel₀ _ (pow_ne_zero 14 (mul_ne_zero hz0Impl hb2)), algebraMapIdentity_418]
      simp only [coordinateWronskian, eighthPowerDifference, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, algebraMapIdentity_388]
    have hB : equivPerm_8 D δ b * b 2 ^ 14 =
        b 0 ^ 7 * scaledDifferentialMinor D δ b 2 ^ 2 + (b 1 * D (b 3) - b 3 * D (b 1)) *
          (b 2 ^ 8 * b 3 * (b 0 * D (b 1) - b 1 * D (b 0)) +
            (b 0 ^ 8 - b 1 ^ 8) * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) := by
      unfold equivPerm_8 coordinateWronskian eighthPowerDifference; exact div_mul_cancel₀ _ (pow_ne_zero 14 hb2)
    have hidImpl := epsEqPow (algebraMap K F z) (b 0) (b 1) (b 2) (b 3) (D (b 0)) (D (b 1))
      (D (b 3)) (scaledDifferentialMinor D δ b 2) (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) - b 0 * δ (algebraMap K F z)) hZBound_5 hE
    have hY : equivPerm_8 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] -
        algebraMap K F z ^ 11 * equivPerm_8 D δ b = (
        2 * ((algebraMap K F z) ^ 11 * ((algebraMap K F z) ^ 4 * b 0 ^ 8 * coordinateWronskian D b 1 3 * scaledDifferentialMinor D δ b 2
        - (b 0 ^ 8 - b 1 ^ 8) * b 0 * coordinateWronskian D b 1 3 ^ 2 - b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1 * coordinateWronskian D b 1 3))
        - (algebraMap K F z) * b 0 ^ 7 * (-((b 0 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * coordinateWronskian D b 1 3) * (2 * (-(algebraMap K F z) * (scaledDifferentialMinor D δ b 2 +
        (algebraMap K F z) ^ 4 * b 0 * coordinateWronskian D b 1 3)) + -((b 0 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * coordinateWronskian D b 1 3)))) / b 2 ^ 14 := by
      rw [eq_div_iff (pow_ne_zero 14 hb2)]
      refine mul_left_cancel₀ (pow_ne_zero 14 hz0Impl) ?_
      simp only [coordinateWronskian]
      linear_combination hA + hidImpl - algebraMap K F z ^ 25 * hB
    rw [hY]
    have hbdImpl := epsLePow w hzvImpl (hb 0) (hb 1) (hb 2) (hb 3) (hP 1 3) (hP 0 1) (hM 2) hk
      (he 0) h2
    have e1 : w (b 2 ^ 14) = maxCoordinateValuation w b ^ (13 + 1) := by rw [map_pow, h2b]
    simpa using powLeC_4 w (k := 1) hn e1 hbdImpl

theorem succAboveIdentity_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y : Fin 4 → F) (k : Fin 4) :
    deletedCoordinateMinor D a y k = y (k.succAbove 0) * coordinateWronskian D a (k.succAbove 1) (k.succAbove 2)
      - y (k.succAbove 1) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 2)
      + y (k.succAbove 2) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 1) := by
  simp only [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply]
  simp
  ring

theorem oneIdentity_309 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : x ^ 8 = -1) :
    w x = 1 := by
  have : w x ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  exact ((pow_eq_one_iff).mp this).resolve_right (by norm_num)

theorem univIdentity_58 {ι : Type} [Fintype ι] (f g : ι → Γ) (σ : Equiv.Perm ι)
    (h : ∀ i, f i = g (σ i)) : Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by rw [h i]; exact Finset.le_sup (f := g) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    have := h (σ.symm i)
    rw [Equiv.apply_symm_apply] at this
    rw [← this]
    exact Finset.le_sup (f := f) (Finset.mem_univ _)

theorem mulBoundInProof_313 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F) (hζ : w ζ = 1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have e := hap.mul ζ x
  rw [show 4 * (δ (ζ * x) - ζ * δ x) = 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) by
    ring]
  have hOneBound_37 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' hw.le hw.le
  apply Valuation.map_add_le
  · rw [map_mul, hζ, one_mul] at *
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * w x) :=
          mul_le_mul' hOneBound_37 (e.trans (mul_le_mul_left hw.le _))
      _ = w x := by rw [one_mul, one_mul]
  · rw [map_mul]
    exact (mul_le_mul_right h4 _).trans (by rw [mul_one])

theorem mapMulOneMulEq_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b c u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hu : ∀ i, w (u i) = 1) (hD : ∀ i x, D (u i * x) = u i * D x)
    (hc : ∀ i, c i = u i * b (σ i)) :
    maxCoordinateValuation w c = maxCoordinateValuation w b ∧ maxWronskianRatio D w c = maxWronskianRatio D w b ∧ ∀ i j, w (coordinateWronskian D c i j) = w (coordinateWronskian D b (σ i) (σ j)) := by
  have hplImpl : ∀ i j, w (coordinateWronskian D c i j) = w (coordinateWronskian D b (σ i) (σ j)) := by
    intro i j
    have : coordinateWronskian D c i j = u i * u j * coordinateWronskian D b (σ i) (σ j) := by simp only [coordinateWronskian, hc, hD]; ring
    rw [this, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hnA : maxCoordinateValuation w c = maxCoordinateValuation w b := by
    unfold maxCoordinateValuation
    exact univIdentity_58 _ _ σ fun i => by rw [hc, map_mul, hu, one_mul]
  refine ⟨hnA, ?_, hplImpl⟩
  unfold maxWronskianRatio
  rw [hnA]
  congr 1
  exact univIdentity_58 _ _ (Equiv.prodCongr σ σ) fun q => hplImpl q.1 q.2

theorem maxBound_191 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b c u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (hn : maxCoordinateValuation w b ≠ 0) (hu : ∀ i, w (u i) = 1)
    (hD : ∀ i x, D (u i * x) = u i * D x) (hc : ∀ i, c i = u i * b (σ i))
    (ht : ∀ i, w (4 * (δ (c i) - u i * δ (b (σ i)))) ≤ w (b (σ i)))
    (hkeyImpl : ∀ k, ∃ (k' : Fin 4) (v : F), w v = 1 ∧
      deletedCoordinateMinor D c (fun i => u i * δ (b (σ i))) k = v * deletedCoordinateMinor D b (δ ∘ b) k') :
    maxScaledMinorRatio D w δ c ≤ max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) := by
  obtain ⟨hnA, -, hplImpl⟩ := mapMulOneMulEq_10 D w b c u σ hu hD hc
  have hN2 : maxCoordinateValuation w b ^ 2 ≠ 0 := pow_ne_zero _ hn
  have hPowBound_4 : maxCoordinateValuation w b ^ 3 ≠ 0 := pow_ne_zero _ hn
  have hPowEqBy_113 : ∀ i j, w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
    intro i j
    rw [hplImpl, maxWronskianRatio, div_mul_cancel₀ _ hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (σ i, σ j))
  have hbiImpl : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hPowEqBy_254 : ∀ k', w (scaledDifferentialMinor D δ b k') ≤ maxScaledMinorRatio D w δ b * maxCoordinateValuation w b ^ 3 := by
    intro k'
    have : scaledMinorValuationRatio D w δ b k' ≤ maxScaledMinorRatio D w δ b := Finset.le_sup (f := scaledMinorValuationRatio D w δ b) (Finset.mem_univ k')
    calc w (scaledDifferentialMinor D δ b k') = scaledMinorValuationRatio D w δ b k' * maxCoordinateValuation w b ^ 3 := by rw [scaledMinorValuationRatio, div_mul_cancel₀ _ hPowBound_4]
      _ ≤ _ := mul_le_mul_left this _
  unfold maxScaledMinorRatio
  refine Finset.sup_le fun k _ => ?_
  rw [scaledMinorValuationRatio, hnA]
  refine div_le_of_le_mul₀ zero_le zero_le ?_
  have hsplit : scaledDifferentialMinor D δ c k = 4 * deletedCoordinateMinor D c (fun i => u i * δ (b (σ i))) k +
      (4 * (δ (c (k.succAbove 0)) - u (k.succAbove 0) * δ (b (σ (k.succAbove 0))))
          * coordinateWronskian D c (k.succAbove 1) (k.succAbove 2)
        - 4 * (δ (c (k.succAbove 1)) - u (k.succAbove 1) * δ (b (σ (k.succAbove 1))))
          * coordinateWronskian D c (k.succAbove 0) (k.succAbove 2)
        + 4 * (δ (c (k.succAbove 2)) - u (k.succAbove 2) * δ (b (σ (k.succAbove 2))))
          * coordinateWronskian D c (k.succAbove 0) (k.succAbove 1)) := by
    simp only [scaledDifferentialMinor, succAboveIdentity_6, Function.comp_apply]
    ring
  obtain ⟨k', v, hvImpl, hk'⟩ := hkeyImpl k
  rw [hsplit]
  apply Valuation.map_add_le
  · rw [hk', show (4 : F) * (v * deletedCoordinateMinor D b (δ ∘ b) k') = v * scaledDifferentialMinor D δ b k' by rw [scaledDifferentialMinor]; ring,
      map_mul, hvImpl, one_mul]
    exact (hPowEqBy_254 k').trans (mul_le_mul_left (le_max_right _ _) _)
  · have htermImpl : ∀ i j l, w (4 * (δ (c i) - u i * δ (b (σ i))) * coordinateWronskian D c j l) ≤
        max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) * maxCoordinateValuation w b ^ 3 := by
      intro i j l
      rw [map_mul]
      calc w (4 * (δ (c i) - u i * δ (b (σ i)))) * w (coordinateWronskian D c j l)
            ≤ maxCoordinateValuation w b * (maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2) := mul_le_mul' ((ht i).trans (hbiImpl _)) (hPowEqBy_113 j l)
        _ = maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (htermImpl _ _ _) (htermImpl _ _ _)) (htermImpl _ _ _)

theorem algebraMapIdentity_371 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : maxCoordinateValuation w b ≠ 0) :
    maxWronskianRatio D w (evalEqZero_3 (algebraMap K F z) 2 b) = maxWronskianRatio D w b ∧ maxScaledMinorRatio D w δ (evalEqZero_3 (algebraMap K F z) 2 b) ≤ max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ∧
    maxWronskianRatio D w ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] = maxWronskianRatio D w b ∧ maxScaledMinorRatio D w δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] ≤ max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) := by
  have hAlgebraMapEqMapPow_3 : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ1 : w (algebraMap K F z) = 1 := oneIdentity_309 w _ hAlgebraMapEqMapPow_3
  have aevalMvPolynomial_21 : ∀ x, D (algebraMap K F z * x) = algebraMap K F z * D x := by
    intro x
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have h4 : w (4 * δ (algebraMap K F z)) ≤ 1 := by
    rw [show 4 * δ (algebraMap K F z) = (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      + algebraMap K F z ^ 5 by ring]
    apply Valuation.map_add_le
    · exact hk.trans hw.le
    · rw [map_pow, hζ1, one_pow]
  have hdd := mulBoundInProof_313 w δ hw hap _ hζ1 h4
  have hu1 : ∀ i, w (![1, algebraMap K F z, 1, algebraMap K F z] i) = 1 := by
    intro i; fin_cases i <;> simp [hζ1]
  have hu2 : ∀ i, w (![algebraMap K F z, 1, algebraMap K F z, 1] i) = 1 := by
    intro i; fin_cases i <;> simp [hζ1]
  have hD1 : ∀ i x, D (![1, algebraMap K F z, 1, algebraMap K F z] i * x) =
      ![1, algebraMap K F z, 1, algebraMap K F z] i * D x := by
    intro i x; fin_cases i <;> simp [aevalMvPolynomial_21]
  have hD2Impl : ∀ i x, D (![algebraMap K F z, 1, algebraMap K F z, 1] i * x) =
      ![algebraMap K F z, 1, algebraMap K F z, 1] i * D x := by
    intro i x; fin_cases i <;> simp [aevalMvPolynomial_21]
  have hc1 : ∀ i, evalEqZero_3 (algebraMap K F z) 2 b i =
      ![1, algebraMap K F z, 1, algebraMap K F z] i * b (Equiv.swap 1 3 i) := by
    intro i; fin_cases i <;> simp [evalEqZero_3, Equiv.swap_apply_of_ne_of_ne]
  have hc2Impl : ∀ i, ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] i =
      ![algebraMap K F z, 1, algebraMap K F z, 1] i * b (Equiv.swap 1 3 i) := by
    intro i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
  have hsa : Fin.succAbove (1 : Fin 4) 0 = 0 ∧ Fin.succAbove (1 : Fin 4) 1 = 2 ∧
      Fin.succAbove (1 : Fin 4) 2 = 3 ∧ Fin.succAbove (2 : Fin 4) 0 = 0 ∧
      Fin.succAbove (2 : Fin 4) 1 = 1 ∧ Fin.succAbove (2 : Fin 4) 2 = 3 ∧
      Fin.succAbove (3 : Fin 4) 0 = 0 ∧ Fin.succAbove (3 : Fin 4) 1 = 1 ∧
      Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  obtain ⟨-, hPowIdentity_208, -⟩ := mapMulOneMulEq_10 D w b _ _ _ hu1 hD1 hc1
  obtain ⟨-, hPowEqPowPos_14, -⟩ := mapMulOneMulEq_10 D w b _ _ _ hu2 hD2Impl hc2Impl
  refine ⟨hPowIdentity_208, ?_, hPowEqPowPos_14, ?_⟩
  · refine maxBound_191 D w δ b _ _ _ hn hu1 hD1 hc1 ?_ ?_
    · intro i; rw [hc1]; fin_cases i <;> simp <;> simpa using hdd _
    · intro k
      refine ⟨Equiv.swap 1 3 k, ?_⟩
      fin_cases k
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [succAboveIdentity_6, coordinateWronskian, evalEqZero_3, aevalMvPolynomial_21, Equiv.swap_apply_of_ne_of_ne]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [succAboveIdentity_6, coordinateWronskian, evalEqZero_3, aevalMvPolynomial_21, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [succAboveIdentity_6, coordinateWronskian, evalEqZero_3, aevalMvPolynomial_21, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [succAboveIdentity_6, coordinateWronskian, evalEqZero_3, aevalMvPolynomial_21, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
  · refine maxBound_191 D w δ b _ _ _ hn hu2 hD2Impl hc2Impl ?_ ?_
    · intro i; rw [hc2Impl]; fin_cases i <;> simp <;> simpa using hdd _
    · intro k
      refine ⟨Equiv.swap 1 3 k, ?_⟩
      fin_cases k
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [succAboveIdentity_6, coordinateWronskian,  aevalMvPolynomial_21, Equiv.swap_apply_of_ne_of_ne]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [succAboveIdentity_6, coordinateWronskian,  aevalMvPolynomial_21, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [succAboveIdentity_6, coordinateWronskian,  aevalMvPolynomial_21, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [succAboveIdentity_6, coordinateWronskian,  aevalMvPolynomial_21, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring

theorem univIdentity_60 {α : Type} [Fintype α] (e : α ≃ α) (f : α → Γ) :
    Finset.univ.sup (fun x => f (e x)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun x _ => Finset.le_sup (f := f) (Finset.mem_univ (e x))
  · refine Finset.sup_le fun x _ => ?_
    have h := Finset.le_sup (f := fun x => f (e x)) (Finset.mem_univ (e.symm x))
    simpa using h

theorem unfoldUnivIdentityEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hb : ∀ i, b i = c (σ i)) (hm : ∀ k, w (scaledDifferentialMinor D δ b k) = w (scaledDifferentialMinor D δ c (σ k))) :
    maxCoordinateValuation w b = maxCoordinateValuation w c ∧ maxWronskianRatio D w b = maxWronskianRatio D w c ∧ maxScaledMinorRatio D w δ b = maxScaledMinorRatio D w δ c := by
  have hn : maxCoordinateValuation w b = maxCoordinateValuation w c := by
    unfold maxCoordinateValuation
    simp only [hb]
    exact univIdentity_60 σ (fun i => w (c i))
  refine ⟨hn, ?_, ?_⟩
  · unfold maxWronskianRatio
    rw [hn]
    congr 1
    simp only [coordinateWronskian, hb]
    exact univIdentity_60 (σ.prodCongr σ) (fun q => w (coordinateWronskian D c q.1 q.2))
  · unfold maxScaledMinorRatio scaledMinorValuationRatio
    simp only [hm, hn]
    exact univIdentity_60 σ (fun k => w (scaledDifferentialMinor D δ c k) / maxCoordinateValuation w c ^ 3)

theorem epsEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (k l : Fin 4)
    (h : deletedCoordinateMinor D b (δ ∘ b) k = deletedCoordinateMinor D c (δ ∘ c) l ∨ deletedCoordinateMinor D b (δ ∘ b) k = -deletedCoordinateMinor D c (δ ∘ c) l) :
    w (scaledDifferentialMinor D δ b k) = w (scaledDifferentialMinor D δ c l) := by
  rcases h with h | h <;> simp [scaledDifferentialMinor, h]

theorem epsEqEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hb : ∀ i, b i = c (σ i))
    (hm : ∀ k, deletedCoordinateMinor D b (δ ∘ b) k = deletedCoordinateMinor D c (δ ∘ c) (σ k) ∨
      deletedCoordinateMinor D b (δ ∘ b) k = -deletedCoordinateMinor D c (δ ∘ c) (σ k)) :
    maxCoordinateValuation w b = maxCoordinateValuation w c ∧ maxWronskianRatio D w b = maxWronskianRatio D w c ∧ maxScaledMinorRatio D w δ b = maxScaledMinorRatio D w δ c :=
  unfoldUnivIdentityEq_3 D w δ b c σ hb fun k => epsEq_2 D w δ b c k (σ k) (hm k)

theorem finCasesMatrixEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, maxCoordinateValuation w (equivPermLam k c) = maxCoordinateValuation w c ∧ maxWronskianRatio D w (equivPermLam k c) = maxWronskianRatio D w c ∧
      maxScaledMinorRatio D w δ (equivPermLam k c) = maxScaledMinorRatio D w δ c) ∧
    maxCoordinateValuation w (epsInProof_11 c) = maxCoordinateValuation w c ∧ maxWronskianRatio D w (epsInProof_11 c) = maxWronskianRatio D w c ∧
      maxScaledMinorRatio D w δ (epsInProof_11 c) = maxScaledMinorRatio D w δ c := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · simp [equivPermLam]
    · refine epsEqEq_2 D w δ _ c ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first

        | (right; simp [deletedCoordinateMinor, Matrix.det_fin_three, equivPermLam, existsFrameFlat, Fin.succAbove]; ring1)
    · refine epsEqEq_2 D w δ _ c ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [deletedCoordinateMinor, Matrix.det_fin_three, equivPermLam, existsFrameFlat, Fin.succAbove]; ring1)

    · refine epsEqEq_2 D w δ _ c ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first

        | (right; simp [deletedCoordinateMinor, Matrix.det_fin_three, equivPermLam, existsFrameFlat, Fin.succAbove]; ring1)
  · refine epsEqEq_2 D w δ _ c ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
      (fun i => by fin_cases i <;> rfl) fun k => ?_
    fin_cases k <;>
      first
      | (left; simp [deletedCoordinateMinor, Matrix.det_fin_three, epsInProof_11, Fin.succAbove]; done)
      | (right; simp [deletedCoordinateMinor, Matrix.det_fin_three, epsInProof_11, Fin.succAbove]; ring1)

theorem bIdentity_42 {F : Type} (b : Fin 4 → F) : epsInProof_11 (epsInProof_11 b) = b := by
  funext i; fin_cases i <;> rfl

theorem powIdentity_862 {F : Type} [Field F] (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    epsInProof_11 b 0 ^ 8 + epsInProof_11 b 3 ^ 8 =
      epsInProof_11 b 1 ^ 8 + epsInProof_11 b 2 ^ 8 := by
  simp only [epsInProof_11]; simp; linear_combination hE


theorem equivPermMax_2 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hb : ∀ i, b i ≠ 0) (_h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = maxCoordinateValuation w b) :
    EquivPermCondition_11 D w δ b 1 (equivPerm_51 D w δ b) (maxCoordinateValuation w b) (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) ∧
    EquivPermCondition_11 D w δ (epsInProof_11 b) 1 (equivPerm_51 D w δ b) (maxCoordinateValuation w b) (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) := by
  obtain ⟨hnA, hep, hjm⟩ := (finCasesMatrixEq_2 D w δ b).2
  have hn : maxCoordinateValuation w b ≠ 0 := by
    intro h
    have k := leSupMemUnivLe_20 w b 0
    rw [h] at k
    exact hb 0 ((Valuation.zero_iff w).mp (le_antisymm k zero_le))
  have hEImpl := powIdentity_862 b hE
  have hEps_3 : w (b 0) = maxCoordinateValuation w b → w (b 2) = maxCoordinateValuation w b →
      w (equivPerm_8 D δ b - equivPerm_6 D δ b) * maxCoordinateValuation w b ≤ w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 := by
    intro h0 h2
    rw [Valuation.map_sub_swap]
    exact equivPermLeMax_13 hR D w δ hw hap b hE hn h0 h2
  have hEps_18 : w (b 0) = maxCoordinateValuation w b → w (b 1) = maxCoordinateValuation w b →
      w (equivPerm_8 D δ (epsInProof_11 b) - equivPerm_6 D δ b) * maxCoordinateValuation w b ≤
        w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 := by
    intro h0 h1
    have k := equivPermLeMax_13 hR D w δ hw hap (epsInProof_11 b) hEImpl (by rwa [hnA])
      (by rw [hnA]; exact h0) (by rw [hnA]; exact h1)
    rw [hnA, hep, hjm, equivPermIdentity_54, Valuation.map_sub_swap] at k
    exact k
  have hEps_10 : w (b 1) = maxCoordinateValuation w b → w (b 2) = maxCoordinateValuation w b →
      w (equivPerm_8 D δ (epsInProof_11 b) - equivPerm_8 D δ b) * maxCoordinateValuation w b ≤
        w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 :=
    fun h1 h2 => equivPermLeMax_2 hR D w δ hw hap b hE hn (hb 0) h1 h2
  have hF : ∀ x : F, w (x - x) * maxCoordinateValuation w b ≤ w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 := by
    intro x; rw [sub_self, map_zero, zero_mul]; exact zero_le
  unfold EquivPermCondition_11 equivPerm_51
  rw [show (![b 0, b 2, b 1, b 3] : Fin 4 → F) = epsInProof_11 b from rfl, hnA,
    equivPermIdentity_54, bIdentity_42]
  simp only [one_mul]
  by_cases h0 : w (b 0) = maxCoordinateValuation w b
  · rw [ite_eq_left h0]
    exact ⟨⟨fun _ => hF _, fun h2 => hEps_3 h0 h2, fun h1 => hEps_18 h0 h1⟩,
      ⟨fun _ => hF _, fun h1 => hEps_18 h0 h1, fun h2 => hEps_3 h0 h2⟩⟩
  · rw [ite_eq_right h0]
    by_cases h2 : w (b 2) = maxCoordinateValuation w b
    · rw [ite_eq_left h2]
      exact ⟨⟨fun h => absurd h h0, fun _ => hF _, fun h1 => hEps_10 h1 h2⟩,
        ⟨fun h => absurd h h0, fun h1 => hEps_10 h1 h2, fun _ => hF _⟩⟩
    · rw [ite_eq_right h2]
      exact ⟨⟨fun h => absurd h h0, fun h => absurd h h2, fun _ => hF _⟩,
        ⟨fun h => absurd h h0, fun _ => hF _, fun h => absurd h h2⟩⟩

theorem mulLeC_10 {F : Type} [Field F] (w : Valuation F Γ) {x y z u : F} {n c : Γ}
    (hu : w u = 1) (h1 : w (x - u * y) * n ≤ c) (h2 : w (y - z) * n ≤ c) :
    w (x - u * z) * n ≤ c := by
  have e : x - u * z = (x - u * y) - u * (z - y) := by ring
  rw [e]
  refine mulLeC_3 w h1 ?_
  rw [map_mul, hu, one_mul, Valuation.map_sub_swap]
  exact h2

theorem mulLeC_4 {F : Type} [Field F] (w : Valuation F Γ) {x y z u : F} {n c : Γ}
    (h1 : w (x - y) * n ≤ c) (h2 : w (y - u * z) * n ≤ c) : w (x - u * z) * n ≤ c := by
  have e : x - u * z = (x - y) - (u * z - y) := by ring
  rw [e]
  refine mulLeC_3 w h1 ?_
  rw [Valuation.map_sub_swap]
  exact h2

theorem equivPermMax (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (b c : Fin 4 → F) (u : F) (hu : w u = 1)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ i, b i ≠ 0)
    (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = maxCoordinateValuation w b)
    (hEcImpl : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hc0 : c 0 ≠ 0) (hnc : maxCoordinateValuation w c = maxCoordinateValuation w b)
    (e0 : w (c 0) = w (b 0)) (e1 : w (c 1) = w (b 3)) (e2 : w (c 2) = w (b 2))
    (hT : max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ≤ max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b))
    (hA : w (b 0) = maxCoordinateValuation w b →
      w (equivPerm_6 D δ c - u * equivPerm_6 D δ b) * maxCoordinateValuation w b ≤ w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2)
    (hB : w (b 2) = maxCoordinateValuation w b →
      w (equivPerm_8 D δ c - u * equivPerm_8 D δ b) * maxCoordinateValuation w b ≤ w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) :
    EquivPermCondition_11 D w δ c u (equivPerm_51 D w δ b) (maxCoordinateValuation w b) (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) := by
  have hn : maxCoordinateValuation w b ≠ 0 := fun h =>
    hb 0 ((Valuation.zero_iff w).mp (le_antisymm (h ▸ leSupMemUnivLe_20 w b 0) zero_le))
  have isPreconnectedInProof_12 : w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 ≤ w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 :=
    mul_le_mul' le_rfl (pow_le_pow_left' hT 2)
  obtain ⟨-, hsn, constantZeroNumberField, hsj⟩ := finCasesMatrixEq_2 D w δ c
  have s0 : epsInProof_11 c 0 = c 0 := by simp [epsInProof_11]
  have s2 : epsInProof_11 c 2 = c 1 := by simp [epsInProof_11]
  have submoduleSpanInProof_53 : epsInProof_11 c 0 ^ 8 + epsInProof_11 c 3 ^ 8 =
      epsInProof_11 c 1 ^ 8 + epsInProof_11 c 2 ^ 8 := by
    simp only [epsInProof_11, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination hEcImpl
  refine ⟨fun h0 => ?_, fun h2 => ?_, fun h1 => ?_⟩
  · rw [hnc, e0] at h0
    have hF : equivPerm_51 D w δ b = equivPerm_6 D δ b := by unfold equivPerm_51; rw [ite_eq_left h0]
    rw [hF]
    exact hA h0
  · rw [hnc, e2] at h2
    by_cases h0 : w (b 0) = maxCoordinateValuation w b
    · have hF : equivPerm_51 D w δ b = equivPerm_6 D δ b := by unfold equivPerm_51; rw [ite_eq_left h0]
      rw [hF]
      refine mulLeC_10 w hu (hB h2) ?_
      rw [Valuation.map_sub_swap]
      exact equivPermLeMax_13 hR D w δ hw hap b                  hE hn h0 h2
    · have hF : equivPerm_51 D w δ b = equivPerm_8 D δ b := by unfold equivPerm_51; rw [ite_eq_right h0, ite_eq_left h2]
      rw [hF]
      exact hB h2
  · rw [hnc, e1] at h1
    by_cases h0 : w (b 0) = maxCoordinateValuation w b
    · have hF : equivPerm_51 D w δ b = equivPerm_6 D δ b := by unfold equivPerm_51; rw [ite_eq_left h0]
      rw [hF]
      have k := equivPermLeMax_13 hR D w δ hw hap                (epsInProof_11 c) submoduleSpanInProof_53
        (by rw [hsn, hnc]; exact hn) (by rw [s0,       hsn, hnc, e0]; exact h0)
        (by rw [s2, hsn, hnc, e1]; exact h1)
      rw [equivPermIdentity_54, hsn, constantZeroNumberField, hsj, hnc]             at k
      refine mulLeC_4 w ?_ (hA h0)
      rw [Valuation.map_sub_swap]
      exact le_trans k isPreconnectedInProof_12
    · have hx : ∀ i : Fin 4, i ≠ 0 → w (b i) = maxCoordinateValuation w b := fun i hi => by
        have h := h3 0 i (Ne.symm hi)
        rcases max_choice (w (b 0)) (w (b i)) with hm | hm
        · rw [hm] at h; exact absurd h h0
        · rw [hm] at h; exact h
      have h2 := hx 2 (by decide)
      have hF : equivPerm_51 D w δ b = equivPerm_8 D δ b := by unfold equivPerm_51; rw [ite_eq_right h0, ite_eq_left h2]
      rw [hF]
      have k := equivPermLeMax_2 hR D w δ hw hap c hEcImpl (by rw [hnc]; exact hn) hc0
        (by rw [e1, hnc]; exact h1) (by rw [e2, hnc]; exact h2)
      rw [hnc] at k
      exact mulLeC_4 w (le_trans k isPreconnectedInProof_12) (hB h2)

theorem algebraMapEquivPerm (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (z : K) (hz : z ^ 8 = -1) (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ i, b i ≠ 0)
    (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = maxCoordinateValuation w b) :
    EquivPermCondition_11 D w δ (evalEqZero_3 (algebraMap K F z) 2 b) (algebraMap K F z ^ 4) (equivPerm_51 D w δ b) (maxCoordinateValuation w b)
      (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) ∧
    EquivPermCondition_11 D w δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] (algebraMap K F z ^ 11) (equivPerm_51 D w δ b) (maxCoordinateValuation w b)
      (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw1 := oneIdentity_198 w hζ
  have hValueNonneg_2 : algebraMap K F z ≠ 0 := fun h => by rw [h, map_zero] at hw1; exact zero_ne_one hw1
  have hn : maxCoordinateValuation w b ≠ 0 := fun h =>
    hb 0 ((Valuation.zero_iff w).mp (le_antisymm (h ▸ leSupMemUnivLe_20 w b 0) zero_le))
  have hPowIdentity_10 : w (algebraMap K F z ^ 4) = 1 := by rw [map_pow, hw1, one_pow]
  have hAlgebraMapEqMapPow_4 : w (algebraMap K F z ^ 11) = 1 := by rw [map_pow, hw1, one_pow]
  obtain ⟨hD1, hD2Impl⟩ := equivPermIdentity_50 D w δ hw hap z hz hk b hn
  obtain ⟨hE1, hE2Impl⟩ := equivPermIdentity_31 D w δ hw hap z hz hk b hn
  obtain ⟨hF1Impl, hMap_2, hmapSpan, frameCondition_2⟩ := algebraMapIdentity_371 D w δ hw hap z hz hk b hn
  refine ⟨equivPermMax hR D w δ hw hap b _ _ hPowIdentity_10 hE hb h3 ?_ ?_ ?_ ?_ ?_ ?_
      (by rw [hF1Impl]; exact max_le (le_max_left _ _) hMap_2) hD1 (hD2Impl hE),
    equivPermMax hR D w δ hw hap b _ _ hAlgebraMapEqMapPow_4 hE hb h3 ?_ ?_ ?_ ?_ ?_ ?_
      (by rw [hmapSpan]; exact max_le (le_max_left _ _) frameCondition_2) hE1 (hE2Impl hE)⟩
  · simp only [evalEqZero_3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination hE + (b 1 ^ 8 - b 3 ^ 8) * hζ
  · simpa [evalEqZero_3] using hb 0
  · simp [maxCoordinateValuation, univEqMax_6, evalEqZero_3, hw1, max_comm, max_left_comm]
  · simp [evalEqZero_3]
  · simp [evalEqZero_3, hw1]
  · simp [evalEqZero_3]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -hE + (b 0 ^ 8 - b 2 ^ 8) * hζ
  · simpa using mul_ne_zero hValueNonneg_2 (hb 0)
  · simp [maxCoordinateValuation, univEqMax_6, hw1, max_comm, max_left_comm]
  · simp [hw1]
  · simp
  · simp [hw1]

theorem analyticAtLtOfLeOfNeEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hE : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : w (c 0) ≠ maxCoordinateValuation w c)
    (h2 : w (c 2) ≠ maxCoordinateValuation w c) : w (c 1) = maxCoordinateValuation w c := by
  by_contra h1
  have analyticAtInProof := lt_of_le_of_ne (leSupMemUnivLe_20 w c 0) h0
  have l1 := lt_of_le_of_ne (leSupMemUnivLe_20 w c 1) h1
  have l2Impl := lt_of_le_of_ne (leSupMemUnivLe_20 w c 2) h2
  have expLeNorm : ¬ w (c 3) < maxCoordinateValuation w c := fun expLeNorm => by
    have e : maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) :=
      univEqMax_6 (b := fun i => w (c i))
    have h : maxCoordinateValuation w c < maxCoordinateValuation w c := by
      calc maxCoordinateValuation w c = _ := e
        _ < maxCoordinateValuation w c := max_lt (max_lt analyticAtInProof l1) (max_lt l2Impl expLeNorm)
    exact lt_irrefl _ h
  have h3 := le_antisymm (leSupMemUnivLe_20 w c 3) (not_lt.mp expLeNorm)
  have hlt : w (c 3 ^ 8) < maxCoordinateValuation w c ^ 8 := by
    have e3Impl : c 3 ^ 8 = (c 1 ^ 8 + c 2 ^ 8) - c 0 ^ 8 := by rw [← hE]; ring
    rw [e3Impl]
    refine Valuation.map_sub_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [map_pow]; exact pow_lt_pow_left₀ l1 zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ l2Impl zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ analyticAtInProof zero_le (by norm_num)
  rw [map_pow, h3] at hlt
  exact lt_irrefl _ hlt

theorem mulLeB_5 {F : Type} [Field F] (w : Valuation F Γ) {u g X Y : F} {n B : Γ}
    (hu : w u = 1) (hY : w (Y - u * g) * n ≤ B) (hX : w (X - Y) * n ≤ B) :
    w (g - u⁻¹ * X) * n ≤ B := by
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu; exact zero_ne_one hu
  have e : g - u⁻¹ * X = u⁻¹ * ((u * g - Y) - (X - Y)) := by
    rw [show u * g - Y - (X - Y) = u * g - X by ring, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hu0, one_mul]
  rw [e, map_mul, map_inv₀, hu, inv_one, one_mul]
  exact mulLeC_3 w (by rwa [Valuation.map_sub_swap]) hX

theorem powBoundInProof_1681 {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 ≤ 1) {s t : Γ}
    (h : s ≤ t) : w 8 * s ^ 2 ≤ w 2 * t ^ 2 :=
  mul_le_mul' (mapMulMulLeOfLeOneLeftLe w hw) (pow_le_pow_left' h 2)

theorem mulEqDerivative_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a b c : Fin 4 → F) (u : F) (hu0 : S.finsuppStrictBound u = 1) (hud : ∀ d, S.w d u = 1)
    (hE : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hc : ∀ i, c i ≠ 0)
    (hn0Impl : maxCoordinateValuation S.finsuppStrictBound c = maxCoordinateValuation S.finsuppStrictBound a) (hnd : ∀ d, maxCoordinateValuation (S.w d) c = maxCoordinateValuation (S.w d) a)
    (hT : max (maxWronskianRatio D S.finsuppStrictBound c) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c) ≤ max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a))
    (hW : EquivPermCondition_11 D S.finsuppStrictBound S.δ0 c u (equivPerm_51 D S.finsuppStrictBound S.δ0 b) (maxCoordinateValuation S.finsuppStrictBound a)
      (S.finsuppStrictBound 2 * max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 2)) (d : S.Dir) :
    ∃ H : F, S.w d H * maxCoordinateValuation (S.w d) a = derivativeInProof_2 D (S.w d) (S.δ d) c ∧
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 b - H) * maxCoordinateValuation S.finsuppStrictBound a ≤ S.finsuppStrictBound 2 * max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 2 := by
  have hw : S.finsuppStrictBound 2 ≤ 1 := le_of_lt (by simpa using S.small)
  have hnc : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by
    intro h
    have h' := leSupMemUnivLe_20 S.finsuppStrictBound c 0
    rw [h] at h'
    exact hc 0 ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ x : Fin 4 → F, ∀ i,
      S.finsuppStrictBound (S.δ d (x i) - S.δ0 (x i) - φ * D (x i)) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound (x i) := fun x i => by
    have h := hφ (x i)
    rwa [Nat.cast_ofNat] at h
  have hTT := powBoundInProof_1681 S.finsuppStrictBound hw hT
  refine ⟨u⁻¹ * equivPerm_51 D (S.w d) (S.δ d) c, ?_, ?_⟩
  · rw [derivativeEqEquivPerm, hnd d, map_mul, map_inv₀, hud d, inv_one, one_mul, mul_comm]
  obtain ⟨hA, hB, hC⟩ := hW
  by_cases h0 : S.w d (c 0) = maxCoordinateValuation (S.w d) c
  · have e : equivPerm_51 D (S.w d) (S.δ d) c = equivPerm_6 D (S.δ d) c := by unfold equivPerm_51; rw [ite_eq_left h0]
    have m0 := leAntisymmSupLeEq_18 S c d 0 h0
    rw [e]
    refine mulLeB_5 S.finsuppStrictBound hu0 (hA m0) ?_
    have h := equivPermLeMax D S.finsuppStrictBound S.δ0 (S.δ d) φ c hw hnc (hφ'        c) m0
    rw [hn0Impl] at h
    exact le_trans h hTT
  by_cases h2 : S.w d (c 2) = maxCoordinateValuation (S.w d) c
  · have e : equivPerm_51 D (S.w d) (S.δ d) c = equivPerm_8 D (S.δ d) c := by
      unfold equivPerm_51; rw [ite_eq_right h0, ite_eq_left h2]
    have prodEqMul := leAntisymmSupLeEq_18 S c d 2 h2
    rw [e]
    refine mulLeB_5 S.finsuppStrictBound hu0 (hB prodEqMul) ?_
    have h := equivPermLeMax_3 D S.finsuppStrictBound S.δ0 (S.δ d) φ c hw hnc (hφ' c) prodEqMul
    rw [hn0Impl] at h
    exact le_trans h hTT
  have h1 := analyticAtLtOfLeOfNeEq (S.w d) c hE h0 h2
  have e : equivPerm_51 D (S.w d) (S.δ d) c = equivPerm_8 D (S.δ d) (epsInProof_11 c) := by
    unfold equivPerm_51; rw [ite_eq_right h0, ite_eq_right h2]; rfl
  have m1 := leAntisymmSupLeEq_18 S c d 1 h1
  rw [e]
  refine mulLeB_5 S.finsuppStrictBound hu0 (hC m1) ?_
  obtain ⟨-, hSurjectiveEqSwap, hEps_30, hEps_26⟩ := finCasesMatrixEq_2 D S.finsuppStrictBound S.δ0 c
  have hEpsDistinct : maxCoordinateValuation S.finsuppStrictBound (epsInProof_11 c) ≠ 0 := by rw [hSurjectiveEqSwap]; exact hnc
  have complexInProof_21 : S.finsuppStrictBound (epsInProof_11 c 2) = maxCoordinateValuation S.finsuppStrictBound (epsInProof_11 c) := by rw [hSurjectiveEqSwap]; exact m1
  have h := equivPermLeMax_3 D S.finsuppStrictBound S.δ0 (S.δ d) φ (epsInProof_11 c) hw hEpsDistinct
    (hφ' (epsInProof_11 c)) complexInProof_21
  rw [hSurjectiveEqSwap, hEps_30, hEps_26, hn0Impl] at h
  exact le_trans h hTT

theorem mvPolynomialIdentity_418 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (s : Bool) (mvPolynomialInProof : Fin 4) :
    (∃ k, equivPermLam k (subMemSubmodule a ζ (0, s)) = equivPermLam mvPolynomialInProof a) ∧
    (∃ k, equivPermLam k (subMemSubmodule a ζ (1, s)) = epsInProof_11 (equivPermLam mvPolynomialInProof a)) ∧
    ∃ k, equivPermLam k (subMemSubmodule a ζ (2, s)) = evalEqZero_3 ζ 2 (equivPermLam mvPolynomialInProof a) ∨
      equivPermLam k (subMemSubmodule a ζ (2, s)) = ![ζ * equivPermLam mvPolynomialInProof a 0, equivPermLam mvPolynomialInProof a 3, ζ * equivPermLam mvPolynomialInProof a 2, equivPermLam mvPolynomialInProof a 1] := by
  cases s <;> fin_cases mvPolynomialInProof
  · refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, 0, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [equivPermLam, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, epsInProof_11]
  · refine ⟨⟨1, ?_⟩, ⟨2, ?_⟩, 3, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [equivPermLam, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, epsInProof_11]
  · refine ⟨⟨2, ?_⟩, ⟨1, ?_⟩, 2, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [equivPermLam, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, epsInProof_11]
  · refine ⟨⟨3, ?_⟩, ⟨3, ?_⟩, 1, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [equivPermLam, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, epsInProof_11]
  · refine ⟨⟨2, ?_⟩, ⟨2, ?_⟩, 2, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [equivPermLam, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, epsInProof_11]
  · refine ⟨⟨3, ?_⟩, ⟨0, ?_⟩, 1, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [equivPermLam, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, epsInProof_11]
  · refine ⟨⟨0, ?_⟩, ⟨3, ?_⟩, 0, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [equivPermLam, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, epsInProof_11]
  · refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩, 3, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [equivPermLam, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, epsInProof_11]

theorem injectiveIdentity_19 {F : Type} (a : Fin 4 → F) (mvPolynomialInProof : Fin 4) :
    ∃ π : Fin 4 → Fin 4, Function.Injective π ∧ ∀ i, equivPermLam mvPolynomialInProof a i = a (π i) := by
  fin_cases mvPolynomialInProof
  · exact ⟨![0, 1, 2, 3], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![1, 0, 3, 2], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![2, 3, 0, 1], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![3, 2, 1, 0], by decide, fun i => by fin_cases i <;> rfl⟩

theorem algebraMapEqValuation_2 (hR : ValuationSubmonoidCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (h3 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (q : Fin 3 × Bool) (mvPolynomialInProof : Fin 4) :
    ∃ (c : Fin 4 → F) (m : ℕ), (∃ k, c = equivPermLam k (subMemSubmodule a (algebraMap K F z) q)) ∧
      c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8 ∧ (∀ i, c i ≠ 0) ∧
      (∀ v : Valuation F Γ, maxCoordinateValuation v c = maxCoordinateValuation v a) ∧
      max (maxWronskianRatio D S.finsuppStrictBound c) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c) ≤ max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ∧
      EquivPermCondition_11 D S.finsuppStrictBound S.δ0 c (algebraMap K F z ^ m) (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof a)) (maxCoordinateValuation S.finsuppStrictBound a)
        (S.finsuppStrictBound 2 * max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 2) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hValueNonneg_2 : algebraMap K F z ≠ 0 := by
    intro h0; rw [h0] at hζ; norm_num at hζ
  have hw : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hap : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound S.δ0 := S.subgroupEquivIdentity
  obtain ⟨π, hπi, hπ⟩ := injectiveIdentity_19 a mvPolynomialInProof
  set b := equivPermLam mvPolynomialInProof a with hBEqMatrix
  have hEMembership : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 := by
    have := hs.eq
    fin_cases mvPolynomialInProof <;> simp [hBEqMatrix, equivPermLam, existsFrameFlat] <;>
      first | linear_combination this | linear_combination -this
  have hb0Impl : ∀ i, b i ≠ 0 := fun i => by rw [hπ i]; exact hs.ne _
  have hG := finCasesMatrixEq_2 D S.finsuppStrictBound S.δ0 a
  obtain ⟨hnb, getDInProof_2, hjb⟩ := hG.1 mvPolynomialInProof
  have hMvPolynomialIdentity_130 : ∀ v : Valuation F Γ, maxCoordinateValuation v b = maxCoordinateValuation v a := fun v => finCasesMaxCommEq v a mvPolynomialInProof
  have coeffInProof_53 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (b i)) (S.finsuppStrictBound (b j)) = maxCoordinateValuation S.finsuppStrictBound b := by
    intro i j hij
    rw [hπ i, hπ j, hnb]
    exact h3 _ _ (hπi.ne hij)
  have hn : maxCoordinateValuation S.finsuppStrictBound b ≠ 0 := by
    intro h0
    have h1 : S.finsuppStrictBound (b 0) ≤ maxCoordinateValuation S.finsuppStrictBound b :=
      Finset.le_sup (f := fun i => S.finsuppStrictBound (b i)) (Finset.mem_univ 0)
    rw [h0, le_zero_iff, Valuation.zero_iff] at h1
    exact hb0Impl 0 h1
  have hEqInProof_35 : max (maxWronskianRatio D S.finsuppStrictBound b) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 b) = max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) := by
    rw [getDInProof_2, hjb]
  obtain ⟨i, s⟩ := q
  obtain ⟨⟨k1Impl, hk1Impl⟩, ⟨k2Impl, hk2Impl⟩, ⟨k3, hk3⟩⟩ := mvPolynomialIdentity_418 (algebraMap K F z) a s mvPolynomialInProof
  fin_cases i
  ·
    have hH := (equivPermMax_2 hR D S.finsuppStrictBound S.δ0 hw hap b hEMembership hb0Impl coeffInProof_53).1
    refine ⟨b, 0, ⟨k1Impl, hk1Impl.symm⟩, hEMembership, hb0Impl, hMvPolynomialIdentity_130, le_of_eq hEqInProof_35, ?_⟩
    rw [pow_zero, ← hnb, ← hEqInProof_35]
    exact hH
  ·
    have hH := (equivPermMax_2 hR D S.finsuppStrictBound S.δ0 hw hap b hEMembership hb0Impl coeffInProof_53).2
    have hG' := finCasesMatrixEq_2 D S.finsuppStrictBound S.δ0 b
    refine ⟨epsInProof_11 b, 0, ⟨k2Impl, hk2Impl.symm⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [epsInProof_11, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
      linear_combination hEMembership
    · intro i; fin_cases i <;> simp [epsInProof_11, hb0Impl]
    · intro v; rw [(finCasesMatrixEq_2 D v S.δ0 b).2.1, hMvPolynomialIdentity_130]
    · rw [hG'.2.2.1, hG'.2.2.2, hEqInProof_35]
    · rw [pow_zero, ← hnb, ← hEqInProof_35]
      exact hH
  ·
    have hk := algebraMapBound_43 hR S.finsuppStrictBound S.δ0 hw hap z hz
    have hI := algebraMapEquivPerm hR D S.finsuppStrictBound S.δ0 hw hap z hz hk b hEMembership hb0Impl coeffInProof_53
    have hF := algebraMapIdentity_371 D S.finsuppStrictBound S.δ0 hw hap z hz hk b hn
    rcases hk3 with hk3 | hk3
    · refine ⟨evalEqZero_3 (algebraMap K F z) 2 b, 4, ⟨k3, hk3.symm⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [evalEqZero_3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
        linear_combination (b 1 ^ 8 - b 3 ^ 8) * hζ + hEMembership
      · intro i; fin_cases i <;> simp [evalEqZero_3, hb0Impl, hValueNonneg_2]
      · intro v
        rw [← hMvPolynomialIdentity_130 v]
        simp [evalEqZero_3, maxCoordinateValuation, univEqMax_6, oneIdentity_198 v hζ, max_comm, max_left_comm]
      · rw [hF.1, ← hEqInProof_35]; exact max_le (le_max_left _ _) hF.2.1
      · rw [← hnb, ← hEqInProof_35]; exact hI.1
    · refine ⟨![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1], 11, ⟨k3, hk3.symm⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
        linear_combination (b 0 ^ 8 - b 2 ^ 8) * hζ - hEMembership
      · intro i; fin_cases i <;> simp [hb0Impl, hValueNonneg_2]
      · intro v
        rw [← hMvPolynomialIdentity_130 v]
        simp [maxCoordinateValuation, univEqMax_6, oneIdentity_198 v hζ, max_comm, max_left_comm]
      · rw [hF.2.2.1, ← hEqInProof_35]; exact max_le (le_max_left _ _) hF.2.2.2
      · rw [← hnb, ← hEqInProof_35]; exact hI.2

theorem powEqAlgebraMap_9 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (_hmax : ∀ d, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (hno : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_186 : ¬ ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 a) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k = padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤ max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h3 := maxIdentity_160 S.finsuppStrictBound a hs.ne z hz algebraMapInProof_186
  obtain ⟨mvPolynomialInProof, hk0Impl⟩ := univSupEqDerivative D S.finsuppStrictBound S.δ0 a
  have hg0 : S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof a)) * maxCoordinateValuation S.finsuppStrictBound a = padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) := by
    rw [residueEqZero_2, hk0Impl, derivativeEqEquivPerm, finCasesMaxCommEq, mul_comm]
  refine ⟨equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof a), 1, one_pos, by rw [pow_one]; exact hg0, ?_⟩
  have isometryInProof_8 := maxLeX_2 S a _ X hB hno algebraMapInProof_186
  refine eRealLeDeg S a (fun d => max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X)) _ 1 ?_
  intro d
  obtain ⟨q, hq⟩ := algebraMapEqUnivSup_2 hC hT K F D S a z hz hs hno algebraMapInProof_186 d
  obtain ⟨c, m, ⟨k, rfl⟩, hE, hc, hValuationLeOne, hT', hW⟩ := algebraMapEqValuation_2 hR K F D S a z hz hs h3 q mvPolynomialInProof
  have hu : ∀ v : Valuation F Γ, v (algebraMap K F z ^ m) = 1 := fun v => by
    rw [map_pow, oneIdentity_198 v hζ, one_pow]
  obtain ⟨H, expInProof_149, hH2⟩ := mulEqDerivative_3 S a (equivPermLam mvPolynomialInProof a) _ _ (hu _) (fun _ => hu _) hE hc (hValuationLeOne _)
    (fun _ => hValuationLeOne _) hT' hW d
  refine ⟨H, ?_, ?_⟩
  · rw [pow_one, expInProof_149, hq]
    refine le_trans ?_ (le_max_left _ _)
    unfold univSup_4
    exact Finset.le_sup (f := fun k => derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k (subMemSubmodule a (algebraMap K F z) q)))
      (Finset.mem_univ k)
  · have h1 : S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof a) - H) * maxCoordinateValuation S.finsuppStrictBound a <
        S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof a)) * maxCoordinateValuation S.finsuppStrictBound a :=
      calc _ ≤ _ := hH2
        _ ≤ S.finsuppStrictBound 2 * X := mul_le_mul' le_rfl isometryInProof_8
        _ < _ := by rw [hg0]; exact hbig
    exact lt_of_mul_lt_mul_right' h1

theorem natDegreeIdentity : ValuationSubmonoidCondition → Choice → ForAllDataValCondition → ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ),
    z ^ 8 = -1 → SubMatrixRelEqCases D a → NumberFieldFinrankCondition_5 S a (algebraMap K F z) X →
    S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) →
    (∀ d, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) →
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k = padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤ max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X) := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB hbig hmax
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  by_cases hR0Impl : ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)
  · obtain ⟨q, hq⟩ := hR0Impl
    have residueEqZero_2 := ((hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs q).2 hq).2.1
    by_cases algebraMapInProof_156 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2
    · rw [maxNonnegativeNonnegative, ite_eq_left algebraMapInProof_156] at residueEqZero_2
      exact powEqAlgebraMap_22 hR hC hT K F D S a z X hz hs hB hbig hmax q hq algebraMapInProof_156 residueEqZero_2
    · rw [maxNonnegativeNonnegative, ite_eq_right algebraMapInProof_156] at residueEqZero_2
      exact powEqAlgebraMap_8 hR hC hT K F D S a z X hz hs hB hbig hmax q hq algebraMapInProof_156 residueEqZero_2
  · by_cases h2 : ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1
    · have residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) h2.choose) := by
        rw [padicIntIffValuation, dite_eq_right hR0Impl, dite_eq_left h2]
      exact powEqAlgebraMap_23 hR hC hT K F D S a z X hz hs hB hbig hmax hR0Impl h2.choose h2.choose_spec residueEqZero_2
    · have residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 a := by
        rw [padicIntIffValuation, dite_eq_right hR0Impl, dite_eq_right h2]
      exact powEqAlgebraMap_9 hR hC hT K F D S a z X hz hs hB hbig hmax hR0Impl h2 residueEqZero_2

end submoduleInProof_372

theorem submoduleInProof_372 : submoduleInProof_22 ForAllDataCondition_5 := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB hbig hmax
  obtain ⟨g, k, hk, hg, hd⟩ := submoduleInProof_372.natDegreeIdentity hR hC hT K F D S a z X hz hs hB hbig hmax
  have subgroupZMod_3 : primrecSucc (S.finsuppStrictBound 2 * X) = 0 := by
    have h2 : primrecSucc (S.finsuppStrictBound 2) = 0 := S.hPrimrecSuccEqZero 2
    have hX : primrecSucc X = 0 := hB.2.1
    by_cases h : S.finsuppStrictBound 2 = 0
    · simp [h, primrecSucc]
    · have hm : S.finsuppStrictBound 2 * X ≠ 0 := mul_ne_zero h hB.1
      unfold primrecSucc at h2 hX ⊢
      rw [dite_eq_right h] at h2
      rw [dite_eq_right hB.1] at hX
      rw [dite_eq_right hm]
      have : WithZero.unzero hm = WithZero.unzero h * WithZero.unzero hB.1 := by
        apply WithZero.coe_injective; simp
      rw [this, toAdd_mul]
      simp only [ofLex_add, Prod.snd_add, neg_add] at *
      omega
  rw [← hg] at hbig hmax ⊢
  exact submoduleInProof_372.powIdentity_530 S a hs.ne _ _ g k hk subgroupZMod_3 hbig hmax hd

end Arithmetic.FourTermEighthPowers
end
end

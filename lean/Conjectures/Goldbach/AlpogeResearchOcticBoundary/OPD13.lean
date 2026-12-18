import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD12

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.DetFinThreeSuccAbove2 -/
section
noncomputable section
namespace Arithmetic.FourTermEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField
namespace submoduleInProof_397
namespace MaxMaxMaxCommPosbTheory_2

theorem maxIdentity_117 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : w 2 < 1)
    (hg : NonnegativeCondition D w δ b) :
    max (maxCoordinateValuation w b * w (equivPerm_6 D δ b)) (w 4 * maxWronskianRatio D w b ^ 2) =
      max (pairedWronskianRatio D w b * maxWronskianRatio D w b) (w 4 * maxWronskianRatio D w b ^ 2) := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hN : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b (hs.ne 0)
  have inlInr : 0 < maxCoordinateValuation w b := zero_lt_iff.mpr hN
  have hpleImpl : ∀ i j,
      w (coordinateWronskian D b i j) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) :=
    fun i j => Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (i, j))
  set N := maxCoordinateValuation w b with hXIdentity_2
  set P := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) with hPdef
  have hep : maxWronskianRatio D w b = P / N ^ 2 := rfl
  have hPowEqDivMulCancel_4 : maxWronskianRatio D w b * N ^ 2 = P := by rw [hep]; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have hMaxIdentity_26 : 0 < w (coordinateWronskian D b 0 1) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.atTopAlgebraMap 0 1 (by decide)))
  have hP0 : 0 < P := lt_of_lt_of_le hMaxIdentity_26 (hpleImpl 0 1)
  have hM : max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) ≤ w 2 * P := by
    have h := hnn
    unfold pairedWronskianRatio at h
    rw [div_le_iff₀ (pow_pos inlInr 2), mul_assoc, hPowEqDivMulCancel_4] at h
    exact h
  have hRootNeValuation : (2 : F) ≠ 0 := by
    intro e
    have : w (coordinateWronskian D b 0 1) ≤ 0 := by
      have := (le_max_left _ _).trans hM
      rwa [e, map_zero, zero_mul] at this
    exact absurd hMaxIdentity_26 (not_lt.mpr this)
  have hMulEqMulLtOfLtOneLeft_2 : w 2 * P < P := mul_lt_of_lt_one_left hP0 h2
  have h01Impl : w (coordinateWronskian D b 0 1) < P := ((le_max_left _ _).trans hM).trans_lt hMulEqMulLtOfLtOneLeft_2
  have h23 : w (coordinateWronskian D b 2 3) < P := ((le_max_right _ _).trans hM).trans_lt hMulEqMulLtOfLtOneLeft_2
  have hsym : ∀ i j, w (coordinateWronskian D b j i) = w (coordinateWronskian D b i j) := by
    intro i j
    rw [show coordinateWronskian D b j i = -coordinateWronskian D b i j by unfold coordinateWronskian; ring, Valuation.map_neg]
  have hlinImpl : ∀ i j k, b i * coordinateWronskian D b j k - b j * coordinateWronskian D b i k = -(b k * coordinateWronskian D b i j) := by
    intro i j k; unfold coordinateWronskian; ring
  have finsuppSingle_53 : ∀ i j k, w (coordinateWronskian D b i j) < P → w (-(b k * coordinateWronskian D b i j)) < N * P := by
    intro i j k h
    rw [Valuation.map_neg, map_mul, hu k]
    exact mul_lt_mul_of_pos_left h inlInr
  have h13 : w (coordinateWronskian D b 1 3) = P := by
    by_contra hNeInProof
    have hLogEqLogPos_7 : w (coordinateWronskian D b 1 3) < P := lt_of_le_of_ne (hpleImpl 1 3) hNeInProof
    have hByIdentity_516 : w (coordinateWronskian D b 0 3) < P := by
      refine lt_of_le_of_ne (hpleImpl 0 3) fun e => hNeInProof ?_
      refine pIdentity_67 w (hpleImpl 1 3) e (hu 0) (hu 1) hN ?_
      rw [hlinImpl 0 1 3]; exact finsuppSingle_53 0 1 3 h01Impl
    have hByIdentity_451 : w (coordinateWronskian D b 0 2) < P := by
      refine lt_of_le_of_ne (hpleImpl 0 2) fun e => ?_
      have e' : w (coordinateWronskian D b 2 0) = P := by rwa [hsym]
      have := pIdentity_67 w (hpleImpl 3 0) e' (hu 2) (hu 3) hN
        (by rw [hlinImpl 2 3 0]; exact finsuppSingle_53 2 3 0 h23)
      rw [hsym] at this
      exact absurd this (ne_of_lt hByIdentity_516)
    have hLogEqLogLeSelf : w (coordinateWronskian D b 1 2) < P := by
      refine lt_of_le_of_ne (hpleImpl 1 2) fun e => ?_
      have e' : w (coordinateWronskian D b 2 1) = P := by rwa [hsym]
      have := pIdentity_67 w (hpleImpl 3 1) e' (hu 2) (hu 3) hN
        (by rw [hlinImpl 2 3 1]; exact finsuppSingle_53 2 3 1 h23)
      rw [hsym] at this
      exact hNeInProof this
    have hallImpl : ∀ q : Fin 4 × Fin 4, w (coordinateWronskian D b q.1 q.2) < P := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp only
      all_goals first
        | assumption
        | (rwa [hsym])
        | (simp only [coordinateWronskian, sub_self, map_zero]; exact hP0)
    exact lt_irrefl P ((Finset.sup_lt_iff hP0).mpr fun q _ => hallImpl q)
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hmi : w (scaledDifferentialMinor D δ b 0) ≤ w 2 * maxWronskianRatio D w b * N ^ 3 := by
    have h := (Finset.le_sup (f := scaledMinorValuationRatio D w δ b) (Finset.mem_univ 0)).trans hjm
    unfold scaledMinorValuationRatio at h
    rwa [div_le_iff₀ (pow_pos inlInr 3)] at h
  have hbe : w (eighthPowerDifference b) ≤ w 4 * N ^ 8 := by
    have h := hnb
    unfold eighthPowerGapRatio at h
    rwa [div_le_iff₀ (pow_pos inlInr 8)] at h
  have hkeyImpl : w (coordinateWronskian D b 2 3) < w (coordinateWronskian D b 0 1) → w (coordinateWronskian D b 0 1) ≤ w 4 * P := by
    intro hlt
    by_contra hc'
    have hc := not_le.mp hc'
    have g1 : w (b 1 * b 2 ^ 7 * coordinateWronskian D b 2 3) < N ^ 8 * w (coordinateWronskian D b 0 1) := by
      rw [map_mul, map_mul, map_pow, hu 1, hu 2, ← pow_succ' N 7]
      exact mul_lt_mul_of_pos_left hlt (pow_pos inlInr 8)
    have g2 : w (eighthPowerDifference b * coordinateWronskian D b 1 3) < N ^ 8 * w (coordinateWronskian D b 0 1) := by
      rw [map_mul, h13]
      calc w (eighthPowerDifference b) * P ≤ w 4 * N ^ 8 * P := mul_le_mul_left hbe P
        _ = N ^ 8 * (w 4 * P) := by rw [mul_assoc, mul_left_comm]
        _ < N ^ 8 * w (coordinateWronskian D b 0 1) := mul_lt_mul_of_pos_left hc (pow_pos inlInr 8)
    have continuousLinearMapInProof := Valuation.map_sub_lt w g1 g2
    have e : b 1 * b 2 ^ 7 * coordinateWronskian D b 2 3 - eighthPowerDifference b * coordinateWronskian D b 1 3 = b 0 ^ 7 * b 3 * coordinateWronskian D b 0 1 := by
      rw [← powEqEquivPerm_12 D b hs hRootNeValuation]; ring
    rw [e, map_mul, map_mul, map_pow, hu 0, hu 3, ← pow_succ N 7] at continuousLinearMapInProof
    exact lt_irrefl _ continuousLinearMapInProof
  apply mul_right_cancel₀ (pow_ne_zero 6 hN)
  rw [maxIdentity_74, maxIdentity_74]
  have eA : N * w (equivPerm_6 D δ b) * N ^ 6 =
      w (scaledDifferentialMinor D δ b 0 ^ 2 + b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3) := by
    unfold equivPerm_6
    rw [map_div₀, map_pow, hu 0, mul_comm N, mul_assoc, ← pow_succ' N 6]
    exact div_mul_cancel₀ _ (pow_ne_zero 7 hN)
  have cardInProof_2 : w 4 * maxWronskianRatio D w b ^ 2 * N ^ 6 = (w 4 * maxWronskianRatio D w b * N ^ 2) * (maxWronskianRatio D w b * N ^ 4) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  have eB : pairedWronskianRatio D w b * maxWronskianRatio D w b * N ^ 6 =
      max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) * (maxWronskianRatio D w b * N ^ 4) := by
    unfold pairedWronskianRatio
    calc max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) / N ^ 2 * maxWronskianRatio D w b * N ^ 6
        = max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) / N ^ 2 * N ^ 2 * (maxWronskianRatio D w b * N ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
      _ = max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) * (maxWronskianRatio D w b * N ^ 4) := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
  rw [eA, cardInProof_2, eB]
  have hz : w (scaledDifferentialMinor D δ b 0 ^ 2) ≤ w 4 * maxWronskianRatio D w b * N ^ 2 * (maxWronskianRatio D w b * N ^ 4) := by
    rw [map_pow]
    calc w (scaledDifferentialMinor D δ b 0) ^ 2 ≤ (w 2 * maxWronskianRatio D w b * N ^ 3) ^ 2 := pow_le_pow_left₀ zero_le hmi 2
      _ = w 4 * maxWronskianRatio D w b * N ^ 2 * (maxWronskianRatio D w b * N ^ 4) := by
          rw [h4]; simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  rw [maxIdentity_276 w hz]
  have hY : w (b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3) = w (coordinateWronskian D b 2 3) * (maxWronskianRatio D w b * N ^ 4) := by
    rw [map_mul, map_mul, map_mul, hu 1, hu 2, h13, ← hPowEqDivMulCancel_4]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  rw [hY]
  rcases le_or_gt (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) with hle | hlt
  · rw [max_eq_right hle]
  · have hA : w (coordinateWronskian D b 0 1) * (maxWronskianRatio D w b * N ^ 4) ≤
        w 4 * maxWronskianRatio D w b * N ^ 2 * (maxWronskianRatio D w b * N ^ 4) := by
      calc w (coordinateWronskian D b 0 1) * (maxWronskianRatio D w b * N ^ 4) ≤ w 4 * P * (maxWronskianRatio D w b * N ^ 4) :=
            mul_le_mul_left (hkeyImpl hlt) _
        _ = w 4 * maxWronskianRatio D w b * N ^ 2 * (maxWronskianRatio D w b * N ^ 4) := by
          rw [← hPowEqDivMulCancel_4]; simp only [mul_assoc]
    rw [max_eq_left hlt.le, max_eq_right hA,
      max_eq_right ((mul_le_mul_left hlt.le _).trans hA)]

theorem powIdentity_582 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h8Impl : (8 : F) ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  norm_num at h
  apply mul_left_cancel₀ h8Impl
  linear_combination h

theorem powEqEquivPerm_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h0 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (h1 : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 0 ^ 7 * coordinateWronskian D b 0 1 + b 2 ^ 7 * coordinateWronskian D b 1 2 - b 3 ^ 7 * coordinateWronskian D b 1 3 = 0 ∧
      b 0 ^ 7 * coordinateWronskian D b 0 2 - b 1 ^ 7 * coordinateWronskian D b 1 2 - b 3 ^ 7 * coordinateWronskian D b 2 3 = 0 ∧
      b 1 ^ 7 * coordinateWronskian D b 0 1 + b 2 ^ 7 * coordinateWronskian D b 0 2 - b 3 ^ 7 * coordinateWronskian D b 0 3 = 0 ∧
      b 0 ^ 7 * coordinateWronskian D b 0 3 - b 1 ^ 7 * coordinateWronskian D b 1 3 - b 2 ^ 7 * coordinateWronskian D b 2 3 = 0 ∧
      b 1 * b 2 ^ 7 * coordinateWronskian D b 2 3 - b 0 ^ 7 * b 3 * coordinateWronskian D b 0 1 = eighthPowerDifference b * coordinateWronskian D b 1 3 := by
  simp only [coordinateWronskian, eighthPowerDifference]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination D (b 1) * h0 - b 1 * h1
  · linear_combination D (b 2) * h0 - b 2 * h1
  · linear_combination D (b 0) * h0 - b 0 * h1
  · linear_combination D (b 3) * h0 - b 3 * h1
  · linear_combination b 1 * b 3 * h1 - b 1 * D (b 3) * h0

theorem mBound_43 (f : Fin 4 → Fin 4 → Γ) {m : Γ} (hs : ∀ i j, f j i = f i j)
    (hd : ∀ i, f i i ≤ m) (h01Impl : f 0 1 ≤ m) (hAddSubgroupBound : f 0 2 ≤ m) (hAddNeZero_2 : f 0 3 ≤ m)
    (h12 : f 1 2 ≤ m) (h13 : f 1 3 ≤ m) (h23 : f 2 3 ≤ m) : ∀ i j, f i j ≤ m := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact hd _ | assumption | rwa [hs]

theorem maxIdentity_123 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {C : Γ}
    (hy : w y ≤ C) : max (w (x + y)) C = max (w x) C := by
  apply le_antisymm
  · exact max_le ((w.map_add x y).trans (max_le_max le_rfl hy)) (le_max_right _ _)
  · have h := w.map_add (x + y) (-y)
    rw [add_neg_cancel_right, Valuation.map_neg] at h
    exact max_le (h.trans (max_le_max le_rfl hy)) (le_max_right _ _)

theorem divLeIffZeroLtIffLe {x y c : Γ} (hc : c ≠ 0) (h : x ≤ y) : x / c ≤ y / c := by
  rw [div_le_iff₀ (zero_lt_iff.mpr hc), div_mul_cancel₀ _ hc]
  exact h

theorem maxIdentity_76 {a a' E N c : Γ} (hN : N ≠ 0) (h : a' ≤ max a (c * E)) :
    max (E / N ^ 2 * (a / N ^ 2)) (c * (E / N ^ 2) ^ 2) =
      max (max a a' / N ^ 2 * (E / N ^ 2)) (c * (E / N ^ 2) ^ 2) := by
  have key : ∀ x, x ≤ c * E → x / N ^ 2 * (E / N ^ 2) ≤ c * (E / N ^ 2) ^ 2 := by
    intro x hx
    calc x / N ^ 2 * (E / N ^ 2) ≤ c * E / N ^ 2 * (E / N ^ 2) :=
          mul_le_mul_left (divLeIffZeroLtIffLe (pow_ne_zero 2 hN) hx) _
      _ = c * (E / N ^ 2) ^ 2 := by rw [mul_div_assoc, mul_assoc, ← sq]
  rcases le_total a' a with h' | h'
  · rw [max_eq_left h', mul_comm]
  · rcases le_max_iff.mp h with h1 | h1
    · rw [max_eq_left h1, mul_comm]
    · have ha : a ≤ c * E := h'.trans h1
      rw [max_eq_right (by rw [mul_comm]; exact key a ha),
        max_eq_right (key _ (max_le ha h1))]

theorem maxIdentity_202 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : w 2 < 1)
    (hg : NonnegativeCondition D w δ b) :
    max (maxCoordinateValuation w b * w (equivPerm_8 D δ b)) (w 4 * maxWronskianRatio D w b ^ 2) =
        max (pairedWronskianRatio D w b * maxWronskianRatio D w b) (w 4 * maxWronskianRatio D w b ^ 2) ∧
      max (maxCoordinateValuation w b * w (equivPerm_8 D δ ![b 0, b 2, b 1, b 3])) (w 4 * maxWronskianRatio D w b ^ 2) =
        max (pairedWronskianRatio D w b * maxWronskianRatio D w b) (w 4 * maxWronskianRatio D w b ^ 2) := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hb : ∀ i, b i ≠ 0 := hs.ne
  have hN : maxCoordinateValuation w b ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hb 0)
  have hNLeP : 0 < maxCoordinateValuation w b := zero_lt_iff.mpr hN
  have hr : ∀ i j, w (b i / b j) = 1 := fun i j => by rw [map_div₀, hu, hu, div_self hN]
  have hOneBound_37 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  obtain ⟨E, hE⟩ : ∃ E, E = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) :=
    ⟨_, rfl⟩
  have hep : maxWronskianRatio D w b = E / maxCoordinateValuation w b ^ 2 := by rw [hE]; rfl
  have hNonnegativeEqMax : pairedWronskianRatio D w b = max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) / maxCoordinateValuation w b ^ 2 := rfl
  have hle : ∀ i j, w (coordinateWronskian D b i j) ≤ E := fun i j => hE ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (i, j))
  have hE0 : E ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.atTopAlgebraMap 0 1 (by decide)))) (hle 0 1))
  have hlt : w 2 * E < E := mul_lt_of_lt_one_left (zero_lt_iff.mpr hE0) h2
  have hsmImpl : max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) ≤ w 2 * E := by
    have h := hnn
    rw [hNonnegativeEqMax, hep, div_le_iff₀ (pow_pos hNLeP 2), ← mul_div_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at h
    exact h
  have h01Impl : w (coordinateWronskian D b 0 1) ≤ w 2 * E := (le_max_left _ _).trans hsmImpl
  have h23 : w (coordinateWronskian D b 2 3) ≤ w 2 * E := (le_max_right _ _).trans hsmImpl
  have hAddLeArithmetic : eighthPowerDifference b ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hEquivPermEqLtTrans : w (eighthPowerDifference b) / maxCoordinateValuation w b ^ 8 ≤ w 4 := hnb
  have hRootNeValuation : (2 : F) ≠ 0 := by
    intro h
    apply hAddLeArithmetic
    rw [← Valuation.zero_iff w]
    have h' : w (eighthPowerDifference b) ≤ w 4 * maxCoordinateValuation w b ^ 8 := (div_le_iff₀ (pow_pos hNLeP 8)).mp hEquivPermEqLtTrans
    rw [hOneBound_37, h, map_zero, zero_pow two_ne_zero, zero_mul] at h'
    exact le_antisymm h' zero_le
  have h8Impl : (8 : F) ≠ 0 := by
    have hPowEqOnePow : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [hPowEqOnePow]; exact mul_ne_zero (mul_ne_zero hRootNeValuation hRootNeValuation) hRootNeValuation
  obtain ⟨submoduleValuationSubring, arithmeticConstantTuple, matrixZModIdentity, matrixZModEqProd, hInrIdentity_17⟩ :=
    powEqEquivPerm_6 D b hs.eq (powIdentity_582 D b h8Impl hs.eq)
  have haddImpl : ∀ (i j k l : Fin 4) (x y : F),
      w ((b i / b j) ^ 7 * x + (b k / b l) ^ 7 * y) ≤ max (w x) (w y) := by
    intro i j k l x y
    refine (Valuation.map_add _ _ _).trans (le_of_eq ?_)
    rw [map_mul, map_mul, map_pow, map_pow, hr, hr, one_pow, one_mul, one_mul]
  have hanti : ∀ i j, w (coordinateWronskian D b j i) = w (coordinateWronskian D b i j) := by
    intro i j
    rw [show coordinateWronskian D b j i = -coordinateWronskian D b i j by simp only [coordinateWronskian]; ring, Valuation.map_neg]
  have hdiag : ∀ i, w (coordinateWronskian D b i i) = 0 := by
    intro i; rw [show coordinateWronskian D b i i = 0 by simp only [coordinateWronskian]; ring, map_zero]
  have b0Impl := hb 0
  have b1Impl := hb 1
  have b2Impl := hb 2
  have b3Impl := hb 3
  have eA : coordinateWronskian D b 1 3 = (b 0 / b 3) ^ 7 * coordinateWronskian D b 0 1 + (b 2 / b 3) ^ 7 * coordinateWronskian D b 1 2 := by
    field_simp
    linear_combination -submoduleValuationSubring
  have factorialBoundTransEq : coordinateWronskian D b 1 2 = (b 3 / b 2) ^ 7 * coordinateWronskian D b 1 3 + (b 0 / b 2) ^ 7 * -coordinateWronskian D b 0 1 := by
    field_simp
    linear_combination submoduleValuationSubring
  have eB : coordinateWronskian D b 0 2 = (b 1 / b 0) ^ 7 * coordinateWronskian D b 1 2 + (b 3 / b 0) ^ 7 * coordinateWronskian D b 2 3 := by
    field_simp
    linear_combination arithmeticConstantTuple
  have hPowIdentity_357 : coordinateWronskian D b 1 2 = (b 0 / b 1) ^ 7 * coordinateWronskian D b 0 2 + (b 3 / b 1) ^ 7 * -coordinateWronskian D b 2 3 := by
    field_simp
    linear_combination -arithmeticConstantTuple
  have eCImpl : coordinateWronskian D b 0 3 = (b 1 / b 3) ^ 7 * coordinateWronskian D b 0 1 + (b 2 / b 3) ^ 7 * coordinateWronskian D b 0 2 := by
    field_simp
    linear_combination -matrixZModIdentity
  have eD : coordinateWronskian D b 0 3 = (b 1 / b 0) ^ 7 * coordinateWronskian D b 1 3 + (b 2 / b 0) ^ 7 * coordinateWronskian D b 2 3 := by
    field_simp
    linear_combination matrixZModEqProd
  have pAImpl : w (coordinateWronskian D b 1 3) ≤ max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 1 2)) := eA ▸ haddImpl _ _ _ _ _ _
  have pAImpl_2 : w (coordinateWronskian D b 1 2) ≤ max (w (coordinateWronskian D b 1 3)) (w (coordinateWronskian D b 0 1)) := by
    have h := haddImpl 3 2 0 2 (coordinateWronskian D b 1 3) (-coordinateWronskian D b 0 1)
    rwa [Valuation.map_neg, ← factorialBoundTransEq] at h
  have pB : w (coordinateWronskian D b 0 2) ≤ max (w (coordinateWronskian D b 1 2)) (w (coordinateWronskian D b 2 3)) := eB ▸ haddImpl _ _ _ _ _ _
  have hMaxEqBy_32 : w (coordinateWronskian D b 1 2) ≤ max (w (coordinateWronskian D b 0 2)) (w (coordinateWronskian D b 2 3)) := by
    have h := haddImpl 0 1 3 1 (coordinateWronskian D b 0 2) (-coordinateWronskian D b 2 3)
    rwa [Valuation.map_neg, ← hPowIdentity_357] at h
  have toKInProof : w (coordinateWronskian D b 0 3) ≤ max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 0 2)) := eCImpl ▸ haddImpl _ _ _ _ _ _
  have sumInProof : w (coordinateWronskian D b 0 3) ≤ max (w (coordinateWronskian D b 1 3)) (w (coordinateWronskian D b 2 3)) := eD ▸ haddImpl _ _ _ _ _ _
  have top : ∀ i j, w (coordinateWronskian D b i j) ≤ max (w (coordinateWronskian D b i j)) (w 2 * E) ∧ (w (coordinateWronskian D b 0 1) ≤
      max (w (coordinateWronskian D b i j)) (w 2 * E)) ∧ w (coordinateWronskian D b 2 3) ≤ max (w (coordinateWronskian D b i j)) (w 2 * E) :=
    fun i j => ⟨le_max_left _ _, h01Impl.trans (le_max_right _ _), h23.trans (le_max_right _ _)⟩
  have hPowBound_103 : w (coordinateWronskian D b 1 3) = E := by
    obtain ⟨t1, hPowEqBy_30, hMaxEqBy_13⟩ := top 1 3
    have hMaxEqBy_8 := pAImpl_2.trans (max_le t1 hPowEqBy_30)
    have hMaxLeIdentity_2 := pB.trans (max_le hMaxEqBy_8 hMaxEqBy_13)
    have hSumIdentity_21 := sumInProof.trans (max_le t1 hMaxEqBy_13)
    have rEPred_3 : E ≤ max (w (coordinateWronskian D b 1 3)) (w 2 * E) := by
      have h : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) ≤
          max (w (coordinateWronskian D b 1 3)) (w 2 * E) := Finset.sup_le fun q _ =>
        mBound_43 (fun i j => w (coordinateWronskian D b i j)) hanti
          (fun i => (hdiag i).symm ▸ zero_le) hPowEqBy_30 hMaxLeIdentity_2 hSumIdentity_21 hMaxEqBy_8 t1 hMaxEqBy_13 q.1 q.2
      rwa [← hE] at h
    rcases le_max_iff.mp rEPred_3 with h | h
    · exact le_antisymm (hle 1 3) h
    · exact absurd h (not_le.mpr hlt)
  have hPowerSeries_5 : w (coordinateWronskian D b 0 2) = E := by
    obtain ⟨t2, hPowEqBy_30, hMaxEqBy_13⟩ := top 0 2
    have hMaxEqBy_8 := hMaxEqBy_32.trans (max_le t2 hMaxEqBy_13)
    have hMaxEqBy_5 := pAImpl.trans (max_le hPowEqBy_30 hMaxEqBy_8)
    have hSumIdentity_21 := toKInProof.trans (max_le hPowEqBy_30 t2)
    have rEPred_3 : E ≤ max (w (coordinateWronskian D b 0 2)) (w 2 * E) := by
      have h : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) ≤
          max (w (coordinateWronskian D b 0 2)) (w 2 * E) := Finset.sup_le fun q _ =>
        mBound_43 (fun i j => w (coordinateWronskian D b i j)) hanti
          (fun i => (hdiag i).symm ▸ zero_le) hPowEqBy_30 t2 hSumIdentity_21 hMaxEqBy_8 hMaxEqBy_5 hMaxEqBy_13 q.1 q.2
      rwa [← hE] at h
    rcases le_max_iff.mp rEPred_3 with h | h
    · exact le_antisymm (hle 0 2) h
    · exact absurd h (not_le.mpr hlt)

  have hEquivPermEqMapDiv : w (eighthPowerDifference b / b 1 ^ 8) ≤ w 4 := by rw [map_div₀, map_pow, hu]; exact hEquivPermEqLtTrans
  have hEquivPermEqMapDiv_2 : w (eighthPowerDifference b / b 0 ^ 8) ≤ w 4 := by rw [map_div₀, map_pow, hu]; exact hEquivPermEqLtTrans
  have equivRefl : coordinateWronskian D b 2 3 = (b 0 / b 2) ^ 7 * (b 3 / b 1) * coordinateWronskian D b 0 1 +
      eighthPowerDifference b / b 1 ^ 8 * (b 1 / b 2) ^ 7 * coordinateWronskian D b 1 3 := by
    field_simp
    linear_combination hInrIdentity_17
  have hPowIdentity_898 : coordinateWronskian D b 0 1 = (b 2 / b 0) ^ 7 * (b 1 / b 3) * coordinateWronskian D b 2 3 +
      -(eighthPowerDifference b / b 0 ^ 8 * (b 0 / b 3)) * coordinateWronskian D b 1 3 := by
    field_simp
    linear_combination -hInrIdentity_17
  have hMaxEqBy_52 : w (coordinateWronskian D b 2 3) ≤ max (w (coordinateWronskian D b 0 1)) (w 4 * E) := by
    rw [equivRefl]
    refine (Valuation.map_add _ _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [map_mul, map_mul, map_pow, hr, hr, one_pow, one_mul, one_mul]
    · rw [map_mul, map_mul, map_pow, hr, one_pow, mul_one, hPowBound_103]
      exact mul_le_mul_left hEquivPermEqMapDiv _
  have hMaxEqBy_44 : w (coordinateWronskian D b 0 1) ≤ max (w (coordinateWronskian D b 2 3)) (w 4 * E) := by
    rw [hPowIdentity_898]
    refine (Valuation.map_add _ _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [map_mul, map_mul, map_pow, hr, hr, one_pow, one_mul, one_mul]
    · rw [map_mul, Valuation.map_neg, map_mul, hr, mul_one, hPowBound_103]
      exact mul_le_mul_left hEquivPermEqMapDiv_2 _
  have hq : ∀ i j, w (coordinateWronskian D b i j / b 0 ^ 2) = w (coordinateWronskian D b i j) / maxCoordinateValuation w b ^ 2 := by
    intro i j; rw [map_div₀, map_pow, hu]
  have hmn : ∀ k, w (scaledDifferentialMinor D δ b k / b 0 ^ 3) ≤ w 2 * maxWronskianRatio D w b := by
    intro k
    rw [map_div₀, map_pow, hu]
    exact (Finset.le_sup (f := scaledMinorValuationRatio D w δ b) (Finset.mem_univ k)).trans hjm
  have hsq : ∀ x : Γ, x ≤ w 2 * maxWronskianRatio D w b → x ^ 2 ≤ w 4 * maxWronskianRatio D w b ^ 2 := by
    intro x hx
    rw [hOneBound_37, ← mul_pow]
    exact pow_le_pow_left₀ (zero_le) hx 2
  have hValuationSubringEqMul_2 : w (coordinateWronskian D b 2 3 / b 0 ^ 2) ≤ w 2 * maxWronskianRatio D w b := by
    rw [hq, hep, ← mul_div_assoc]
    exact divLeIffZeroLtIffLe (pow_ne_zero 2 hN) h23
  have hPowEqMapPow_8 : ∀ i j, w ((b i / b j) ^ 14) = 1 := fun i j => by rw [map_pow, hr, one_pow]
  have hPowIdentity_121 : ∀ i j k, w ((b i / b j) ^ 5 * (b k / b j)) = 1 := fun i j k => by
    rw [map_mul, map_pow, hr, hr, one_pow, one_mul]
  constructor
  · have hdec : b 0 * equivPerm_8 D δ b = coordinateWronskian D b 1 3 / b 0 ^ 2 * (coordinateWronskian D b 0 1 / b 0 ^ 2) *
        ((b 0 / b 2) ^ 5 * (b 3 / b 2)) + ((scaledDifferentialMinor D δ b 2 / b 0 ^ 3) ^ 2 * (b 0 / b 2) ^ 14 +
        (coordinateWronskian D b 1 3 / b 0 ^ 2) ^ 2 * (eighthPowerDifference b / b 0 ^ 8) * (b 0 / b 2) ^ 14) := by
      unfold equivPerm_8
      field_simp
      ring
    have finsuppSingle_53 : w ((scaledDifferentialMinor D δ b 2 / b 0 ^ 3) ^ 2 * (b 0 / b 2) ^ 14 +
        (coordinateWronskian D b 1 3 / b 0 ^ 2) ^ 2 * (eighthPowerDifference b / b 0 ^ 8) * (b 0 / b 2) ^ 14) ≤
        w 4 * maxWronskianRatio D w b ^ 2 := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul, hPowEqMapPow_8, mul_one, map_pow]
        exact hsq _ (hmn 2)
      · rw [map_mul, hPowEqMapPow_8, mul_one, map_mul, map_pow, hq, hPowBound_103, ← hep, mul_comm]
        exact mul_le_mul_left (by rwa [map_div₀, map_pow, hu]) _
    rw [show maxCoordinateValuation w b * w (equivPerm_8 D δ b) = w (b 0 * equivPerm_8 D δ b) by rw [map_mul, hu], hdec,
      maxIdentity_123 w finsuppSingle_53, map_mul, map_mul, hPowIdentity_121, mul_one, hq, hq, hPowBound_103, hNonnegativeEqMax, hep]
    exact maxIdentity_76 hN hMaxEqBy_52
  · have hmi : scaledDifferentialMinor D δ ![b 0, b 2, b 1, b 3] 2 = scaledDifferentialMinor D δ b 1 := by
      have key : ∀ i : Fin 3,
          ![b 0, b 2, b 1, b 3] ((2 : Fin 4).succAbove i) = b ((1 : Fin 4).succAbove i) := by
        intro i; fin_cases i <;> rfl
      simp only [scaledDifferentialMinor, deletedCoordinateMinor, Function.comp_def, key]
    have hs2Impl : equivPerm_8 D δ ![b 0, b 2, b 1, b 3] = (b 0 ^ 7 * scaledDifferentialMinor D δ ![b 0, b 2, b 1, b 3] 2 ^ 2 +
        coordinateWronskian D b 2 3 * (b 1 ^ 8 * b 3 * coordinateWronskian D b 0 2 + (b 0 ^ 8 - b 2 ^ 8) * b 0 * coordinateWronskian D b 2 3)) /
        b 1 ^ 14 := rfl
    have hdec : b 0 * equivPerm_8 D δ ![b 0, b 2, b 1, b 3] = coordinateWronskian D b 0 2 / b 0 ^ 2 *
        (coordinateWronskian D b 2 3 / b 0 ^ 2) * ((b 0 / b 1) ^ 5 * (b 3 / b 1)) +
        ((scaledDifferentialMinor D δ b 1 / b 0 ^ 3) ^ 2 * (b 0 / b 1) ^ 14 +
        (coordinateWronskian D b 2 3 / b 0 ^ 2) ^ 2 * ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8)) := by
      rw [hs2Impl, hmi]
      field_simp
      ring
    have finsuppSingle_53 : w ((scaledDifferentialMinor D δ b 1 / b 0 ^ 3) ^ 2 * (b 0 / b 1) ^ 14 +
        (coordinateWronskian D b 2 3 / b 0 ^ 2) ^ 2 * ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8)) ≤
        w 4 * maxWronskianRatio D w b ^ 2 := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul, hPowEqMapPow_8, mul_one, map_pow]
        exact hsq _ (hmn 1)
      · have honeImpl : w ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8) ≤ 1 := by
          refine Valuation.map_sub_le _ (le_of_eq (hPowEqMapPow_8 0 1)) (le_of_eq ?_)
          rw [map_mul, map_pow, map_pow, hr, hr, one_pow, one_pow, one_mul]
        rw [map_mul, map_pow]
        calc w (coordinateWronskian D b 2 3 / b 0 ^ 2) ^ 2 *
              w ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8) ≤
              w (coordinateWronskian D b 2 3 / b 0 ^ 2) ^ 2 * 1 := mul_le_mul_right honeImpl _
          _ ≤ w 4 * maxWronskianRatio D w b ^ 2 := by rw [mul_one]; exact hsq _ hValuationSubringEqMul_2
    rw [show maxCoordinateValuation w b * w (equivPerm_8 D δ ![b 0, b 2, b 1, b 3]) =
        w (b 0 * equivPerm_8 D δ ![b 0, b 2, b 1, b 3]) by rw [map_mul, hu], hdec,
      maxIdentity_123 w finsuppSingle_53, map_mul, map_mul, hPowIdentity_121, mul_one, hq, hq, hPowerSeries_5, hNonnegativeEqMax, hep,
      max_comm (w (coordinateWronskian D b 0 1))]
    exact maxIdentity_76 hN hMaxEqBy_44

def detFinThree_8 (k : Fin 4) : Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] k

theorem iIdentity_19 (k i : Fin 4) : detFinThree_8 k (detFinThree_8 k i) = i := by
  fin_cases k <;> fin_cases i <;> rfl

def equivPerm_53 (k : Fin 4) : Equiv.Perm (Fin 4) :=
  ⟨detFinThree_8 k, detFinThree_8 k, iIdentity_19 k, iIdentity_19 k⟩

theorem finCasesGt_5 {F : Type} (k : Fin 4) (b : Fin 4 → F) :
    equivPermLam k b = fun i => b (detFinThree_8 k i) := by
  funext i; fin_cases k <;> fin_cases i <;> rfl

theorem kIdentity_17 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

theorem univIdentityEquivPermEq {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) :
    maxCoordinateValuation w (equivPermLam k b) = maxCoordinateValuation w b := by
  rw [finCasesGt_5]
  exact univIdentity_91 (equivPerm_53 k) (fun i => w (b i))

theorem unfoldUnivIdentityEq_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) : maxWronskianRatio D w (equivPermLam k b) = maxWronskianRatio D w b := by
  unfold maxWronskianRatio
  rw [univIdentityEquivPermEq, finCasesGt_5]
  congr 1
  exact univIdentity_91 (Equiv.prodCongr (equivPerm_53 k) (equivPerm_53 k))
    (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))

theorem valuationMapNegEq_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (coordinateWronskian D b i j) = w (coordinateWronskian D b j i) := by
  rw [← Valuation.map_neg]
  refine congrArg w ?_
  unfold coordinateWronskian
  ring

theorem nonnegativeIdentity_17 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) : pairedWronskianRatio D w (equivPermLam k b) = pairedWronskianRatio D w b := by
  unfold pairedWronskianRatio
  rw [univIdentityEquivPermEq]
  rcases kIdentity_17 k with rfl | rfl | rfl | rfl
  · rfl
  · show max (w (coordinateWronskian D b 1 0)) (w (coordinateWronskian D b 3 2)) / maxCoordinateValuation w b ^ 2 = _
    rw [valuationMapNegEq_8 D w b 1 0, valuationMapNegEq_8 D w b 3 2]
  · show max (w (coordinateWronskian D b 2 3)) (w (coordinateWronskian D b 0 1)) / maxCoordinateValuation w b ^ 2 = _
    rw [max_comm]
  · show max (w (coordinateWronskian D b 3 2)) (w (coordinateWronskian D b 1 0)) / maxCoordinateValuation w b ^ 2 = _
    rw [valuationMapNegEq_8 D w b 3 2, valuationMapNegEq_8 D w b 1 0, max_comm]

theorem equivPermIdentity_38 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (k : Fin 4) :
    w (eighthPowerDifference (equivPermLam k b)) = w (eighthPowerDifference b) := by
  rcases kIdentity_17 k with rfl | rfl | rfl | rfl
  · rfl
  · show w (b 1 ^ 8 - b 0 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    rw [← Valuation.map_neg]
    refine congrArg w ?_
    ring
  · show w (b 2 ^ 8 - b 3 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    refine congrArg w ?_
    linear_combination (-1 : F) * heq
  · show w (b 3 ^ 8 - b 2 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    rw [← Valuation.map_neg]
    refine congrArg w ?_
    linear_combination (-1 : F) * heq

theorem unfoldEqInProof_57 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (k : Fin 4) :
    eighthPowerGapRatio w (equivPermLam k b) = eighthPowerGapRatio w b := by
  unfold eighthPowerGapRatio
  rw [equivPermIdentity_38 w b heq, univIdentityEquivPermEq]

def detFinThree_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) (i j l : Fin 4) : F :=
  a i * D (a j) * c l - a i * c j * D (a l) - D (a i) * a j * c l + D (a i) * c j * a l +
    c i * a j * D (a l) - c i * D (a j) * a l

theorem matrixDetFinThreeEq_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : deletedCoordinateMinor D a c 0 = detFinThree_12 D a c 1 2 3 := by
  rw [deletedCoordinateMinor, Matrix.det_fin_three]; rfl

theorem matrixDetFinThreeEq_9 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : deletedCoordinateMinor D a c 1 = detFinThree_12 D a c 0 2 3 := by
  rw [deletedCoordinateMinor, Matrix.det_fin_three]; rfl

theorem matrixDetFinThreeEq_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : deletedCoordinateMinor D a c 2 = detFinThree_12 D a c 0 1 3 := by
  rw [deletedCoordinateMinor, Matrix.det_fin_three]; rfl

theorem matrixDetFinThreeEq_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : deletedCoordinateMinor D a c 3 = detFinThree_12 D a c 0 1 2 := by
  rw [deletedCoordinateMinor, Matrix.det_fin_three]; rfl

theorem matrixConsValEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (k j : Fin 4) :
    w (scaledDifferentialMinor D δ (equivPermLam k b) j) = w (scaledDifferentialMinor D δ b (detFinThree_8 k j)) := by
  rcases kIdentity_17 k with rfl | rfl | rfl | rfl <;>
  rcases kIdentity_17 j with rfl | rfl | rfl | rfl <;>
  simp only [detFinThree_8, Matrix.cons_val] <;>
  simp only [scaledDifferentialMinor, matrixDetFinThreeEq_10, matrixDetFinThreeEq_9, matrixDetFinThreeEq_6, matrixDetFinThreeEq_8] <;>
  simp only [detFinThree_12, equivPermLam, existsFrameFlat, Function.comp_apply, Matrix.cons_val] <;>
  first
  | (refine congrArg w ?_; ring1)
  | (rw [← Valuation.map_neg]; refine congrArg w ?_; ring1)

theorem unfoldUnivIdentityEq_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    maxScaledMinorRatio D w δ (equivPermLam k b) = maxScaledMinorRatio D w δ b := by
  have e : scaledMinorValuationRatio D w δ (equivPermLam k b) = fun j => scaledMinorValuationRatio D w δ b (detFinThree_8 k j) := by
    funext j
    unfold scaledMinorValuationRatio
    rw [matrixConsValEq, univIdentityEquivPermEq]
  unfold maxScaledMinorRatio
  rw [e]
  exact univIdentity_91 (equivPerm_53 k) (scaledMinorValuationRatio D w δ b)

theorem powBoundOneBound_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) (k : Fin 4) : SubMatrixRelEqCases D (equivPermLam k b) := by
  obtain ⟨heq, hNeInProof, ⟨oneMemPow, powBoundInProof, oneBound⟩, algebraMapInProof_147⟩ := hs
  refine ⟨?_, fun i => ?_, ?_, fun i j hij => ?_⟩
  · rcases kIdentity_17 k with rfl | rfl | rfl | rfl
    · exact heq
    · show b 1 ^ 8 + b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8
      linear_combination (-1 : F) * heq
    · show b 2 ^ 8 + b 1 ^ 8 = b 3 ^ 8 + b 0 ^ 8
      linear_combination (-1 : F) * heq
    · show b 3 ^ 8 + b 0 ^ 8 = b 2 ^ 8 + b 1 ^ 8
      linear_combination heq
  · rw [finCasesGt_5]
    exact hNeInProof _
  · rcases kIdentity_17 k with rfl | rfl | rfl | rfl
    · exact ⟨oneMemPow, powBoundInProof, oneBound⟩
    · show b 1 ^ 8 ≠ b 0 ^ 8 ∧ b 1 ^ 8 ≠ b 3 ^ 8 ∧ b 1 ^ 8 + b 2 ^ 8 ≠ 0
      exact ⟨Ne.symm oneMemPow, fun h => powBoundInProof (by linear_combination heq + h),
        fun h => oneBound (by linear_combination heq + h)⟩
    · show b 2 ^ 8 ≠ b 3 ^ 8 ∧ b 2 ^ 8 ≠ b 0 ^ 8 ∧ b 2 ^ 8 + b 1 ^ 8 ≠ 0
      exact ⟨fun h => oneMemPow (by linear_combination heq + h), Ne.symm powBoundInProof,
        fun h => oneBound (by linear_combination heq + h)⟩
    · show b 3 ^ 8 ≠ b 2 ^ 8 ∧ b 3 ^ 8 ≠ b 1 ^ 8 ∧ b 3 ^ 8 + b 0 ^ 8 ≠ 0
      exact ⟨fun h => oneMemPow (by linear_combination heq - h),
        fun h => powBoundInProof (by linear_combination heq - h), fun h => oneBound (by linear_combination h)⟩
  · rw [finCasesGt_5]
    exact algebraMapInProof_147 _ _ fun h => hij ((equivPerm_53 k).injective h)

theorem nonnegativeIdentity_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hg : NonnegativeCondition D w δ b) (k : Fin 4) :
    NonnegativeCondition D w δ (equivPermLam k b) ∧ maxCoordinateValuation w (equivPermLam k b) = maxCoordinateValuation w b ∧
      maxWronskianRatio D w (equivPermLam k b) = maxWronskianRatio D w b ∧ pairedWronskianRatio D w (equivPermLam k b) = pairedWronskianRatio D w b := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hA := univIdentityEquivPermEq w b k
  have hep := unfoldUnivIdentityEq_6 D w b k
  have hN := nonnegativeIdentity_17 D w b k
  refine ⟨⟨powBoundOneBound_12 D b hs k, fun i => ?_, ?_, ?_, ?_⟩, hA, hep, hN⟩
  · rw [hA, finCasesGt_5]
    exact hu _
  · rw [unfoldEqInProof_57 w b hs.eq k]
    exact hnb
  · rw [hN, hep]
    exact hnn
  · rw [unfoldUnivIdentityEq_5, hep]
    exact hjm

theorem powIdentity_1150 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hc : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (E : F)
    (hE : E = b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) :
    (-b 2 ^ 7) * scaledDifferentialMinor D δ b 0 = b 0 ^ 7 * scaledDifferentialMinor D δ b 2 - 4 * E * coordinateWronskian D b 1 3 ∧
      -((-b 2 ^ 7) * scaledDifferentialMinor D δ b 1) = (-b 1 ^ 7) * scaledDifferentialMinor D δ b 2 + 4 * E * coordinateWronskian D b 0 3 ∧
      -((-b 2 ^ 7) * scaledDifferentialMinor D δ b 3) = b 3 ^ 7 * scaledDifferentialMinor D δ b 2 - 4 * E * coordinateWronskian D b 0 1 := by
  subst hE
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, Function.comp]
  simp [Fin.succAbove, Fin.lt_def]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-4 * (D (b 1) * δ (b 3) - D (b 3) * δ (b 1))) * hb +
      (4 * (b 1 * δ (b 3) - b 3 * δ (b 1))) * hc
  · linear_combination (4 * (D (b 0) * δ (b 3) - D (b 3) * δ (b 0))) * hb +
      (-4 * (b 0 * δ (b 3) - b 3 * δ (b 0))) * hc
  · linear_combination (-4 * (D (b 0) * δ (b 1) - D (b 1) * δ (b 0))) * hb +
      (4 * (b 0 * δ (b 1) - b 1 * δ (b 0))) * hc

theorem mulBoundInProof_392 {F : Type} [Field F] (w : Valuation F Γ) (x c : F) (R : Γ)
    (hc : w c ≤ w 2 * R) (he : w (x * (x + c)) ≤ w 4 * R ^ 2) : w x ≤ w 2 * R := by
  by_contra h
  replace h := lt_of_not_ge h
  have h1 : w (x + c) = w x := Valuation.map_add_eq_of_lt_left w (lt_of_le_of_lt hc h)
  have h4 : w (4 : F) * R ^ 2 = (w 2 * R) ^ 2 := by
    rw [mul_pow, ← map_pow]; norm_num
  rw [map_mul, h1, h4, ← pow_two] at he
  exact absurd he (not_le.mpr (pow_lt_pow_left₀ h zero_le two_ne_zero))

theorem inlInrLeSupEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) (hem : firstPairValuationRatio w b < 1) :
    w (b 2) = maxCoordinateValuation w b := by
  have inlInr : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b (hs.ne 0)
  have hle : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h01Impl : max (w (b 0)) (w (b 1)) < maxCoordinateValuation w b := by
    unfold firstPairValuationRatio at hem
    rwa [div_lt_one₀ (zero_lt_iff.mpr inlInr)] at hem
  by_contra h2
  have h2' : w (b 2) < maxCoordinateValuation w b := lt_of_le_of_ne (hle 2) h2
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => w (b i)
  have hi' : maxCoordinateValuation w b = w (b i) := hi
  have h3 : w (b 3) = maxCoordinateValuation w b := by
    fin_cases i
    · exact absurd (hi' ▸ le_max_left _ _ : maxCoordinateValuation w b ≤ _) (not_le.mpr h01Impl)
    · exact absurd (hi' ▸ le_max_right _ _ : maxCoordinateValuation w b ≤ _) (not_le.mpr h01Impl)
    · exact absurd hi'.symm (ne_of_lt h2')
    · exact hi'.symm
  have heq : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by linear_combination hs.eq
  have hlt : ∀ j, w (b j) < maxCoordinateValuation w b → w (b j ^ 8) < maxCoordinateValuation w b ^ 8 := fun j hj => by
    rw [map_pow]; exact pow_lt_pow_left₀ hj zero_le (by norm_num)
  have hA : w (b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8) < maxCoordinateValuation w b ^ 8 :=
    lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _)
      (max_lt (hlt 1 (lt_of_le_of_lt (le_max_right _ _) h01Impl)) (hlt 2 h2')))
      (hlt 0 (lt_of_le_of_lt (le_max_left _ _) h01Impl)))
  rw [← heq, map_pow, h3] at hA
  exact lt_irrefl _ hA

theorem equivPermLePow_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) (algebraMapInProof_156 : DisjointSubgroupEquivCondition D w δ b) :
    w (eighthPowerDifference b) ≤ w 4 * maxCoordinateValuation w b ^ 8 := by
  have hp : coordinateWronskian D b 0 1 ≠ 0 := hs.atTopAlgebraMap 0 1 (by decide)
  have inlInr : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b (hs.ne 0)
  have hM0Impl : firstPairValuationRatio w b ≠ 0 := valueNeZero_678 w b (hs.ne 0)
  have hT0Impl : maxWronskianRatio D w b ≠ 0 := valueNeZero_425 D w b (hs.ne 0) hp
  have hM1 : firstPairValuationRatio w b ≤ 1 := oneBound_324 w b
  have hpos : weightedWronskianRatio D w b ≤ (w 2 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) ^ 2 :=
    le_trans (le_max_of_le_left (le_max_right _ _)) algebraMapInProof_156
  have hnb : eighthPowerGapRatio w b ≤ w 4 * firstPairValuationRatio w b ^ 8 := by
    by_contra hc
    replace hc := lt_of_not_ge hc
    have hNbNonneg : eighthPowerGapRatio w b ≠ 0 := ne_zero_of_lt hc
    unfold weightedWronskianRatio at hpos
    rw [max_eq_left (le_of_lt hc)] at hpos
    have hd : 0 < firstPairValuationRatio w b ^ 4 * eighthPowerGapRatio w b :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ hM0Impl) hNbNonneg)
    rw [div_le_iff₀ hd] at hpos
    have e1 : maxWronskianRatio D w b ^ 4 * eighthPowerGapRatio w b ^ 2 = eighthPowerGapRatio w b * (maxWronskianRatio D w b ^ 4 * eighthPowerGapRatio w b) := by
      rw [pow_two]; ac_rfl
    have e2 : (w 2 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) ^ 2 * (firstPairValuationRatio w b ^ 4 * eighthPowerGapRatio w b) =
        (w 4 * firstPairValuationRatio w b ^ 8) * (maxWronskianRatio D w b ^ 4 * eighthPowerGapRatio w b) := by
      have : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
      rw [this]
      simp only [mul_pow, ← pow_mul]
      rw [show firstPairValuationRatio w b ^ 8 = firstPairValuationRatio w b ^ 4 * firstPairValuationRatio w b ^ 4 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1, e2] at hpos
    have hq : 0 < maxWronskianRatio D w b ^ 4 * eighthPowerGapRatio w b :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ hT0Impl) hNbNonneg)
    exact absurd ((mul_le_mul_iff_left₀ hq).mp hpos) (not_le.mpr hc)
  have hSpanGtDerivation : eighthPowerGapRatio w b ≤ w 4 :=
    le_trans hnb (mul_le_of_le_one_right' (pow_le_one₀ zero_le hM1))
  unfold eighthPowerGapRatio at hSpanGtDerivation
  rwa [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ inlInr))] at hSpanGtDerivation

theorem powBoundInProof_1180 {F : Type} [Field F] (w : Valuation F Γ) (N T : Γ) (m prodEqMul u v e p : F)
    (hN : N ≠ 0) (h2 : w 2 < 1) (hu : w u = N ^ 7) (hvImpl : w v ≤ N ^ 7) (hm2Impl : w prodEqMul ≤ T * N ^ 3)
    (he : w e ≤ w 2 * N ^ 8) (hp : w p ≤ T * N ^ 2)
    (h : w (u * m) ≤ max (w (v * prodEqMul)) (w (e * p))) : w m ≤ T * N ^ 3 := by
  rw [map_mul, map_mul, map_mul, hu] at h
  have h1 : w v * w prodEqMul ≤ N ^ 7 * (T * N ^ 3) := mul_le_mul' hvImpl hm2Impl
  have h3 : w e * w p ≤ N ^ 7 * (T * N ^ 3) :=
    calc w e * w p ≤ (w 2 * N ^ 8) * (T * N ^ 2) := mul_le_mul' he hp
      _ ≤ N ^ 8 * (T * N ^ 2) := mul_le_mul' (mul_le_of_le_one_left' h2.le) le_rfl
      _ = N ^ 7 * (T * N ^ 3) := by
        rw [show N ^ 8 = N ^ 7 * N by rw [pow_succ], show N ^ 3 = N ^ 2 * N by rw [pow_succ]]
        ac_rfl
  exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 7 hN))).mp
    (le_trans h (max_le h1 h3))

theorem charZeroCharZeroOfInjectiveAlgebraLe_2 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (_subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0) (hs : SubMatrixRelEqCases D b)
    (hem : firstPairValuationRatio w b < 1) (_hpn : firstWronskianRatio D w b < firstPairValuationRatio w b * maxWronskianRatio D w b)
    (hmn : scaledMinorValuationRatio D w δ b 2 ≤ firstPairValuationRatio w b * maxWronskianRatio D w b) (algebraMapInProof_156 : DisjointSubgroupEquivCondition D w δ b) :
    maxScaledMinorRatio D w δ b ≤ maxWronskianRatio D w b := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have inlInr : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b (hs.ne 0)
  have hPowBound_4 : 0 < maxCoordinateValuation w b ^ 3 := zero_lt_iff.mpr (pow_ne_zero 3 inlInr)
  have hle : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hb2 : w (b 2) = maxCoordinateValuation w b := inlInrLeSupEq w b hs hem
  have hbe := equivPermLePow_3 w δ b hs algebraMapInProof_156
  have hsq : ∀ i, w (2 * b i ^ 4) ≤ w 2 * maxCoordinateValuation w b ^ 4 := fun i => by
    rw [map_mul, map_pow]; exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (hle i) 4)
  have h8Impl : w 4 * (maxCoordinateValuation w b ^ 4) ^ 2 = w 4 * maxCoordinateValuation w b ^ 8 := by rw [← pow_mul]
  have hy : w (b 0 ^ 4 - b 1 ^ 4) ≤ w 2 * maxCoordinateValuation w b ^ 4 :=
    mulBoundInProof_392 w _ (2 * b 1 ^ 4) _ (hsq 1) (by
      rw [h8Impl, show (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 1 ^ 4 + 2 * b 1 ^ 4) = eighthPowerDifference b by
        unfold eighthPowerDifference; ring]
      exact hbe)
  have hz : w (b 2 ^ 4 - b 3 ^ 4) ≤ w 2 * maxCoordinateValuation w b ^ 4 :=
    mulBoundInProof_392 w _ (2 * b 3 ^ 4) _ (hsq 3) (by
      rw [h8Impl, show (b 2 ^ 4 - b 3 ^ 4) * (b 2 ^ 4 - b 3 ^ 4 + 2 * b 3 ^ 4) = eighthPowerDifference b by
        unfold eighthPowerDifference; linear_combination (-1 : F) * hs.eq]
      exact hbe)
  have hQ : w (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ w 2 * maxCoordinateValuation w b ^ 4 := by
    rw [show b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 = (b 0 ^ 4 - b 1 ^ 4) - (b 2 ^ 4 - b 3 ^ 4) by
      ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le hy hz)
  have hw2Impl : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have hQ2Impl : w ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * maxCoordinateValuation w b ^ 8 := by
    rw [map_div₀, map_pow, div_le_iff₀ (zero_lt_iff.mpr hw2Impl)]
    calc _ ≤ (w 2 * maxCoordinateValuation w b ^ 4) ^ 2 := pow_le_pow_left₀ zero_le hQ 2
      _ = w 2 * maxCoordinateValuation w b ^ 8 * w 2 := by
        rw [show maxCoordinateValuation w b ^ 8 = (maxCoordinateValuation w b ^ 4) ^ 2 by rw [← pow_mul], mul_pow, pow_two, pow_two]
        ac_rfl
  have arithmeticAllDegreesForm := (hR K F w δ h2 hap).1 b hs.eq
  have hMulEqBy_166 : w (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ≤ w 2 * maxCoordinateValuation w b ^ 8 := by
    rw [← add_sub_cancel_right (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2)]
    exact le_trans (Valuation.map_sub w _ _) (max_le arithmeticAllDegreesForm hQ2Impl)
  have hc : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have hd := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub] at hd
    linear_combination (1 / 8 : F) * hd
  obtain ⟨c0, c1, c3Impl⟩ := powIdentity_1150 D δ b hs.eq hc _ rfl
  have hP : ∀ k l, w (coordinateWronskian D b k l) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := fun k l => by
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (k, l))
    unfold maxWronskianRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]; exact this
  have hm2Impl : w (scaledDifferentialMinor D δ b 2) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 := by
    have := le_trans hmn (mul_le_of_le_one_left' (oneBound_324 w b))
    unfold scaledMinorValuationRatio at this; rwa [div_le_iff₀ hPowBound_4] at this
  have hu : w (-b 2 ^ 7) = maxCoordinateValuation w b ^ 7 := by rw [Valuation.map_neg, map_pow, hb2]
  have hvImpl : ∀ i, w (b i ^ 7) ≤ maxCoordinateValuation w b ^ 7 := fun i => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle i) 7
  have pairIdentity : w (scaledDifferentialMinor D δ b 0) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 :=
    powBoundInProof_1180 w _ _ _ _ _ _ _ _ inlInr h2 hu (hvImpl 0) hm2Impl hMulEqBy_166 (hP 1 3)
      (by rw [c0]; exact Valuation.map_sub w _ _)
  have f1 : w (scaledDifferentialMinor D δ b 1) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 :=
    powBoundInProof_1180 w _ _ _ _ _ _ _ _ inlInr h2 hu (by rw [Valuation.map_neg]; exact hvImpl 1) hm2Impl
      hMulEqBy_166 (hP 0 3) (by rw [← Valuation.map_neg w (-b 2 ^ 7 * scaledDifferentialMinor D δ b 1), c1]
                                exact Valuation.map_add w _ _)
  have f3Impl : w (scaledDifferentialMinor D δ b 3) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 :=
    powBoundInProof_1180 w _ _ _ _ _ _ _ _ inlInr h2 hu (hvImpl 3) hm2Impl hMulEqBy_166 (hP 0 1)
      (by rw [← Valuation.map_neg w (-b 2 ^ 7 * scaledDifferentialMinor D δ b 3), c3Impl]; exact Valuation.map_sub w _ _)
  have hmjImpl : ∀ j, scaledMinorValuationRatio D w δ b j ≤ maxWronskianRatio D w b := by
    intro j
    have hj : w (scaledDifferentialMinor D δ b j) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 := by
      fin_cases j
      · exact pairIdentity
      · exact f1
      · exact hm2Impl
      · exact f3Impl
    unfold scaledMinorValuationRatio; rw [div_le_iff₀ hPowBound_4]; exact hj
  exact Finset.sup_le fun j _ => hmjImpl j

theorem maxIdentity_191 {F : Type} [Field F] (w : Valuation F Γ) (y e : F) {c : Γ}
    (he : w e ≤ c) : max (w (y + e)) c = max (w y) c := by
  apply le_antisymm
  · exact max_le ((w.map_add y e).trans (max_le_max le_rfl he)) (le_max_right _ _)
  · refine max_le ?_ (le_max_right _ _)
    have h := w.map_sub (y + e) e
    rw [add_sub_cancel_right] at h
    exact h.trans (max_le_max le_rfl he)

theorem maxIdentity_90 (x y k : Γ) : max x y * k = max (x * k) (y * k) :=
  Monotone.map_max (f := fun z : Γ => z * k) fun _ _ h => mul_le_mul_left h k

theorem mulLtC {x c : Γ} (hx : x < 1) (hc : c ≠ 0) : x * c < c := by
  by_contra h
  rw [not_lt] at h
  have h2 := mul_le_mul_left h c⁻¹
  rw [mul_inv_cancel_right₀ hc, mul_inv_cancel₀ hc] at h2
  exact absurd hx (not_lt.mpr h2)

theorem xLeY_16 {a x y : Γ} (ha : a ≠ 0) (h : a * x ≤ a * y) : x ≤ y := by
  have h2 := mul_le_mul_right h a⁻¹
  rwa [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ ha] at h2

theorem maxBound_73 {F : Type} [Field F] (w : Valuation F Γ) {p q r X Y Z : F}
    {A B : Γ} (hp : w p ≠ 0) (h : p * X = q * Y + r * Z) (hq : w q * w Y ≤ w p * A)
    (hr : w r * w Z ≤ w p * B) : w X ≤ max A B := by
  refine xLeY_16 hp ?_
  rw [← map_mul, h, show w p * max A B = max (w p * A) (w p * B) from
    Monotone.map_max (f := fun z : Γ => w p * z) fun _ _ hz => mul_le_mul_right hz _]
  refine (w.map_add _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul]; exact hq
  · rw [map_mul]; exact hr

theorem valuationMapNegEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (coordinateWronskian D b j i) = w (coordinateWronskian D b i j) := by
  have e : coordinateWronskian D b j i = -coordinateWronskian D b i j := by simp only [coordinateWronskian]; ring
  rw [e, Valuation.map_neg]

theorem maxIdentity_136 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {E P N : Γ}
    (hN : N ≠ 0) (hE : E ≤ 1) (h2 : w (a 2) = N) (h3 : w (a 3) = N) (h0 : w (a 0) ≤ E * N)
    (hmi : w (scaledDifferentialMinor D δ a 2) ≤ w 2 * E * P * N ^ 3) (hbe : w (eighthPowerDifference a) ≤ w 2 * w 2 * E ^ 8 * N ^ 8)
    (h13 : w (coordinateWronskian D a 1 3) = P * N ^ 2) :
    max (w (equivPerm_8 D δ a) * N ^ 14) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) =
      max (w (coordinateWronskian D a 0 1) * P * N ^ 11) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) := by
  have hnum : w (equivPerm_8 D δ a) * N ^ 14 = w (a 0 ^ 7 * scaledDifferentialMinor D δ a 2 ^ 2 +
      coordinateWronskian D a 1 3 * (a 2 ^ 8 * a 3 * coordinateWronskian D a 0 1 + eighthPowerDifference a * a 0 * coordinateWronskian D a 1 3)) := by
    rw [equivPerm_8, map_div₀, map_pow, h2, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hsplit : a 0 ^ 7 * scaledDifferentialMinor D δ a 2 ^ 2 +
      coordinateWronskian D a 1 3 * (a 2 ^ 8 * a 3 * coordinateWronskian D a 0 1 + eighthPowerDifference a * a 0 * coordinateWronskian D a 1 3) =
      coordinateWronskian D a 1 3 * (a 2 ^ 8 * a 3 * coordinateWronskian D a 0 1) +
        (a 0 ^ 7 * scaledDifferentialMinor D δ a 2 ^ 2 + eighthPowerDifference a * a 0 * coordinateWronskian D a 1 3 ^ 2) := by ring
  have hmainImpl : w (coordinateWronskian D a 1 3 * (a 2 ^ 8 * a 3 * coordinateWronskian D a 0 1)) =
      w (coordinateWronskian D a 0 1) * P * N ^ 11 := by
    simp only [map_mul, map_pow, h13, h2, h3]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have hPowEqPowLePowRightOfLeOne : E ^ 9 ≤ E ^ 2 := pow_le_pow_right_of_le_one' hE (by norm_num)
  have hLogEqBy_7 : w (a 0 ^ 7 * scaledDifferentialMinor D δ a 2 ^ 2) ≤ w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13 := by
    rw [map_mul, map_pow, map_pow]
    calc w (a 0) ^ 7 * w (scaledDifferentialMinor D δ a 2) ^ 2 ≤ (E * N) ^ 7 * (w 2 * E * P * N ^ 3) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' h0 7) (pow_le_pow_left' hmi 2)
      _ = w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 9 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 2 := mul_le_mul_right hPowEqPowLePowRightOfLeOne _
      _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hLogEqBy_17 : w (eighthPowerDifference a * a 0 * coordinateWronskian D a 1 3 ^ 2) ≤ w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13 := by
    rw [map_mul, map_mul, map_pow, h13]
    calc w (eighthPowerDifference a) * w (a 0) * (P * N ^ 2) ^ 2 ≤
          w 2 * w 2 * E ^ 8 * N ^ 8 * (E * N) * (P * N ^ 2) ^ 2 :=
          mul_le_mul_left (mul_le_mul' hbe h0) _
      _ = w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 9 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 2 := mul_le_mul_right hPowEqPowLePowRightOfLeOne _
      _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [hnum, hsplit, maxIdentity_191 w _ _ ((w.map_add _ _).trans (max_le hLogEqBy_7 hLogEqBy_17)),
    hmainImpl]

theorem maxIdentity_164 (_hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (_hap : IsHomogeneousSubalgebraCondition 2 w δ) (_subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0) (hs : SubMatrixRelEqCases D b)
    (hem : firstPairValuationRatio w b < 1) (_hpn : firstWronskianRatio D w b < firstPairValuationRatio w b * maxWronskianRatio D w b)
    (hmn : scaledMinorValuationRatio D w δ b 2 ≤ w 2 * firstPairValuationRatio w b * maxWronskianRatio D w b) (hjm : maxScaledMinorRatio D w δ b ≤ maxWronskianRatio D w b)
    (hnn : pairedWronskianRatio D w b ≤ w 2 * firstPairValuationRatio w b ^ 2 * maxWronskianRatio D w b) (hnb : eighthPowerGapRatio w b ≤ w 4 * firstPairValuationRatio w b ^ 8)
    (hb2 : w (b 2) = maxCoordinateValuation w b) (coeffInProof_53 : w (b 3) = maxCoordinateValuation w b) (_algebraMapInProof_156 : DisjointSubgroupEquivCondition D w δ b) :
    max (max (maxCoordinateValuation w b * w (equivPerm_8 D δ b)) (maxCoordinateValuation w b * w (equivPerm_8 D δ (equivPermLam 1 b))))
        (w 4 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) =
      max (pairedWronskianRatio D w b * maxWronskianRatio D w b) (w 4 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hb0Impl : b 0 ≠ 0 := hs.ne 0
  have hN : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b hb0Impl
  have hE0 : firstPairValuationRatio w b ≠ 0 := valueNeZero_678 w b hb0Impl
  have hOneBound_37 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have hm : max (w (b 0)) (w (b 1)) = firstPairValuationRatio w b * maxCoordinateValuation w b := by
    rw [firstPairValuationRatio, div_mul_cancel₀ _ hN]
  have ht : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) =
      maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
    rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hSubNeSubNeZero : max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) = pairedWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
    rw [pairedWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hPowIdentity_919 : ∀ k, w (scaledDifferentialMinor D δ b k) = scaledMinorValuationRatio D w δ b k * maxCoordinateValuation w b ^ 3 := fun k => by
    rw [scaledMinorValuationRatio, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hEquivPermEqLtTrans : w (eighthPowerDifference b) = eighthPowerGapRatio w b * maxCoordinateValuation w b ^ 8 := by
    rw [eighthPowerGapRatio, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hDetFinThree_16 : ∀ k, scaledMinorValuationRatio D w δ b k ≤ maxWronskianRatio D w b := fun k =>
    (Finset.le_sup (f := scaledMinorValuationRatio D w δ b) (Finset.mem_univ k)).trans hjm
  refine mul_right_cancel₀ (pow_ne_zero 13 hN) ?_
  have hPowEqPowLePowRight_27 : ∀ x, maxCoordinateValuation w b * x * maxCoordinateValuation w b ^ 13 = x * maxCoordinateValuation w b ^ 14 := fun x => by
    rw [show maxCoordinateValuation w b ^ 14 = maxCoordinateValuation w b ^ 13 * maxCoordinateValuation w b from pow_succ _ _]; ac_rfl
  have polynomialEqMvPolynomial : w 4 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2 * maxCoordinateValuation w b ^ 13 =
      w 2 * w 2 * firstPairValuationRatio w b ^ 2 * maxWronskianRatio D w b ^ 2 * maxCoordinateValuation w b ^ 13 := by
    rw [hOneBound_37, mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have equivPermLam_2 : pairedWronskianRatio D w b * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 13 =
      max (w (coordinateWronskian D b 0 1) * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 11) (w (coordinateWronskian D b 2 3) * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 11) := by
    rw [show maxCoordinateValuation w b ^ 13 = maxCoordinateValuation w b ^ 2 * maxCoordinateValuation w b ^ 11 by rw [← pow_add],
      show pairedWronskianRatio D w b * maxWronskianRatio D w b * (maxCoordinateValuation w b ^ 2 * maxCoordinateValuation w b ^ 11) =
        pairedWronskianRatio D w b * maxCoordinateValuation w b ^ 2 * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 11 by ac_rfl,
      ← hSubNeSubNeZero, maxIdentity_90, maxIdentity_90]
  rw [maxIdentity_90, maxIdentity_90, maxIdentity_90, hPowEqPowLePowRight_27, hPowEqPowLePowRight_27, polynomialEqMvPolynomial, equivPermLam_2]
  clear hPowEqPowLePowRight_27 polynomialEqMvPolynomial equivPermLam_2 _algebraMapInProof_156 _hpn
  generalize maxCoordinateValuation w b = N at *
  generalize firstPairValuationRatio w b = E at *
  generalize maxWronskianRatio D w b = P at *
  have hE : E ≤ 1 := hem.le
  have primesInProof_23 : E * N ≠ 0 := mul_ne_zero hE0 hN
  have equivPerm := valuationMapNegEq_2 D w b
  have hplImpl : ∀ i j, w (coordinateWronskian D b i j) ≤ P * N ^ 2 := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (i, j))).trans ht.le
  have hPowEqPowLePowLeft_12 : w (scaledDifferentialMinor D δ b 2) ≤ w 2 * E * P * N ^ 3 := by
    rw [hPowIdentity_919]; exact mul_le_mul_left hmn _
  have hPowIdentity_966 : ∀ k, w (scaledDifferentialMinor D δ b k) ≤ P * N ^ 3 := fun k => by
    rw [hPowIdentity_919]; exact mul_le_mul_left (hDetFinThree_16 k) _
  have hPowBound_94 : w (coordinateWronskian D b 0 1) ≤ w 2 * E ^ 2 * P * N ^ 2 :=
    (le_max_left _ _).trans (hSubNeSubNeZero.le.trans (mul_le_mul_left hnn _))
  have hPowBound_93 : w (coordinateWronskian D b 2 3) ≤ w 2 * E ^ 2 * P * N ^ 2 :=
    (le_max_right _ _).trans (hSubNeSubNeZero.le.trans (mul_le_mul_left hnn _))
  have hbe : w (eighthPowerDifference b) ≤ w 2 * w 2 * E ^ 8 * N ^ 8 := by
    rw [hEquivPermEqLtTrans, ← hOneBound_37]; exact mul_le_mul_left hnb _
  have hlt : w (eighthPowerDifference b) < (E * N) ^ 8 := by
    refine hbe.trans_lt ?_
    rw [show w 2 * w 2 * E ^ 8 * N ^ 8 = w 2 * w 2 * (E * N) ^ 8 by rw [mul_pow]; ac_rfl]
    exact mulLtC (mul_lt_one' h2 h2) (pow_ne_zero 8 primesInProof_23)
  have hbbImpl : w (b 0) = w (b 1) := by
    by_contra hNeInProof
    rcases lt_or_gt_of_ne hNeInProof with l | l
    · have e : w (eighthPowerDifference b) = w (b 1) ^ 8 := by
        rw [eighthPowerDifference, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ l zero_le (by norm_num)
      rw [e, ← hm, max_eq_right l.le] at hlt
      exact lt_irrefl _ hlt
    · have e : w (eighthPowerDifference b) = w (b 0) ^ 8 := by
        rw [eighthPowerDifference, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ l zero_le (by norm_num)
      rw [e, ← hm, max_eq_left l.le] at hlt
      exact lt_irrefl _ hlt
  have hValuationIdentity_52 : w (b 0) = E * N := by rw [← hm, ← hbbImpl, max_self]
  have hMulIdentity_520 : w (b 1) = E * N := by rw [← hbbImpl, hValuationIdentity_52]
  have hT0Impl : P * N ^ 2 ≠ 0 := fun h0 =>
    ((Valuation.ne_zero_iff w).mpr (hs.atTopAlgebraMap 0 1 (by decide)))
      (le_antisymm ((hplImpl 0 1).trans h0.le) zero_le)
  have cardInProof_130 : w 2 * E * P * N ^ 2 < P * N ^ 2 := by
    have := mulLtC (mul_lt_one_of_lt_of_le h2 hE) hT0Impl
    simpa only [mul_assoc] using this
  have hE2Impl : w 2 * E ^ 2 * P * N ^ 2 ≤ w 2 * E * P * N ^ 2 := by
    calc w 2 * E ^ 2 * P * N ^ 2 = w 2 * E * P * N ^ 2 * E := by rw [pow_two]; ac_rfl
      _ ≤ w 2 * E * P * N ^ 2 * 1 := mul_le_mul_right hE _
      _ = _ := mul_one _
  have hLtOfLtOfLeIdentity_7 : N * w (coordinateWronskian D b 0 1) ≤ E * N * (w 2 * E * P * N ^ 2) :=
    (mul_le_mul_right hPowBound_94 N).trans (le_of_eq (by rw [pow_two]; ac_rfl))
  have hPowEqPowLePowRight_72 : E * N * w (coordinateWronskian D b 2 3) ≤ N * (w 2 * E * P * N ^ 2) := by
    calc E * N * w (coordinateWronskian D b 2 3) ≤ E * (N * (w 2 * E * P * N ^ 2)) := by
          rw [mul_assoc]; exact mul_le_mul_right (mul_le_mul_right (hPowBound_93.trans hE2Impl) _) _
      _ ≤ 1 * (N * (w 2 * E * P * N ^ 2)) := mul_le_mul_left hE _
      _ = _ := one_mul _
  have hDetFinThree_25 : w (b 2) ≠ 0 := by rw [hb2]; exact hN
  have hDetFinThree_28 : w (b 3) ≠ 0 := by rw [coeffInProof_53]; exact hN
  have hDetFinThree_35 : w (b 1) ≠ 0 := by rw [hMulIdentity_520]; exact primesInProof_23
  have hDetFinThree_13 : w (b 0) ≠ 0 := by rw [hValuationIdentity_52]; exact primesInProof_23
  have h12 : w (coordinateWronskian D b 1 2) ≤ max (w (coordinateWronskian D b 1 3)) (w 2 * E * P * N ^ 2) :=
    maxBound_73 w hDetFinThree_28 (q := b 2) (r := b 1) (Y := coordinateWronskian D b 1 3) (Z := coordinateWronskian D b 3 2)
      (by simp only [coordinateWronskian]; ring) (by rw [hb2, coeffInProof_53]) (by rw [hMulIdentity_520, coeffInProof_53, equivPerm]; exact hPowEqPowLePowRight_72)
  have hAddSubgroupBound : w (coordinateWronskian D b 0 2) ≤ max (w (coordinateWronskian D b 1 3)) (w 2 * E * P * N ^ 2) := by
    refine (maxBound_73 w hDetFinThree_35 (q := b 2) (r := b 0) (Y := coordinateWronskian D b 0 1)
      (Z := coordinateWronskian D b 1 2) (A := w 2 * E * P * N ^ 2)
      (B := max (w (coordinateWronskian D b 1 3)) (w 2 * E * P * N ^ 2)) (by simp only [coordinateWronskian]; ring)
      (by rw [hb2, hMulIdentity_520]; exact hLtOfLtOfLeIdentity_7)
      (by rw [hValuationIdentity_52, hMulIdentity_520]; exact mul_le_mul_right h12 _)).trans ?_
    exact max_le (le_max_right _ _) le_rfl
  have hAddNeZero_2 : w (coordinateWronskian D b 0 3) ≤ max (w (coordinateWronskian D b 1 3)) (w 2 * E * P * N ^ 2) := by
    refine (maxBound_73 w hDetFinThree_35 (q := b 3) (r := b 0) (Y := coordinateWronskian D b 0 1)
      (Z := coordinateWronskian D b 1 3) (A := w 2 * E * P * N ^ 2) (B := w (coordinateWronskian D b 1 3))
      (by simp only [coordinateWronskian]; ring) (by rw [coeffInProof_53, hMulIdentity_520]; exact hLtOfLtOfLeIdentity_7)
      (by rw [hValuationIdentity_52, hMulIdentity_520])).trans ?_
    exact max_le (le_max_right _ _) (le_max_left _ _)
  have h01Impl : w (coordinateWronskian D b 0 1) ≤ max (w (coordinateWronskian D b 1 3)) (w 2 * E * P * N ^ 2) :=
    le_max_of_le_right (hPowBound_94.trans hE2Impl)
  have h23 : w (coordinateWronskian D b 2 3) ≤ max (w (coordinateWronskian D b 1 3)) (w 2 * E * P * N ^ 2) :=
    le_max_of_le_right (hPowBound_93.trans hE2Impl)
  have h13 : w (coordinateWronskian D b 1 3) ≤ max (w (coordinateWronskian D b 1 3)) (w 2 * E * P * N ^ 2) := le_max_left _ _
  have hdiag : ∀ i, w (coordinateWronskian D b i i) = 0 := fun i => by simp [coordinateWronskian]
  have hallImpl : ∀ i j, w (coordinateWronskian D b i j) ≤ max (w (coordinateWronskian D b 1 3)) (w 2 * E * P * N ^ 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
      first
      | exact h01Impl | exact h23 | exact h13 | exact hAddNeZero_2 | exact h12 | exact hAddSubgroupBound
      | (rw [equivPerm]; first | exact h01Impl | exact h23 | exact h13 | exact hAddNeZero_2 | exact h12 | exact hAddSubgroupBound)
      | (rw [hdiag]; exact zero_le)
  have hTleImpl : P * N ^ 2 ≤ max (w (coordinateWronskian D b 1 3)) (w 2 * E * P * N ^ 2) := by
    rw [← ht]; exact Finset.sup_le fun q _ => hallImpl q.1 q.2
  have hPowIdentity_578 : w (coordinateWronskian D b 1 3) = P * N ^ 2 := by
    refine le_antisymm (hplImpl 1 3) ?_
    rcases le_max_iff.mp hTleImpl with h | h
    · exact h
    · exact absurd (cardInProof_130.trans_le h) (lt_irrefl _)
  have subgroupEquiv_8 : w (coordinateWronskian D b 1 2) ≤ max (w 2 * E * P * N ^ 2) (w (coordinateWronskian D b 0 2)) :=
    maxBound_73 w hDetFinThree_13 (q := b 2) (r := b 1) (Y := coordinateWronskian D b 1 0) (Z := coordinateWronskian D b 0 2)
      (by simp only [coordinateWronskian]; ring) (by rw [hb2, hValuationIdentity_52, equivPerm]; exact hLtOfLtOfLeIdentity_7) (by rw [hMulIdentity_520, hValuationIdentity_52])
  have subalgebraSubmoduleMatrix : w (coordinateWronskian D b 1 3) ≤ max (max (w 2 * E * P * N ^ 2) (w (coordinateWronskian D b 0 2)))
      (w 2 * E * P * N ^ 2) :=
    maxBound_73 w hDetFinThree_25 (q := b 3) (r := b 1) (Y := coordinateWronskian D b 1 2) (Z := coordinateWronskian D b 2 3)
      (by simp only [coordinateWronskian]; ring) (by rw [coeffInProof_53, hb2]; exact mul_le_mul_right subgroupEquiv_8 _)
      (by rw [hMulIdentity_520, hb2]; exact hPowEqPowLePowRight_72)
  have hPowIdentity_353 : w (coordinateWronskian D b 0 2) = P * N ^ 2 := by
    refine le_antisymm (hplImpl 0 2) ?_
    have hT : P * N ^ 2 ≤ max (w (coordinateWronskian D b 0 2)) (w 2 * E * P * N ^ 2) := by
      rw [← hPowIdentity_578]
      exact subalgebraSubmoduleMatrix.trans (max_le (max_le (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
    rcases le_max_iff.mp hT with h | h
    · exact h
    · exact absurd (cardInProof_130.trans_le h) (lt_irrefl _)
  have hmid : coordinateWronskian D b 1 3 * scaledDifferentialMinor D δ b 3 = coordinateWronskian D b 1 0 * scaledDifferentialMinor D δ b 0 + coordinateWronskian D b 1 2 * scaledDifferentialMinor D δ b 2 := by
    simp only [coordinateWronskian, scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  have hPowEqBy_259 : w (scaledDifferentialMinor D δ b 3) ≤ w 2 * E * P * N ^ 3 := by
    have hq : w (coordinateWronskian D b 1 0) * w (scaledDifferentialMinor D δ b 0) ≤ w (coordinateWronskian D b 1 3) * (w 2 * E * P * N ^ 3) := by
      rw [equivPerm, hPowIdentity_578]
      calc w (coordinateWronskian D b 0 1) * w (scaledDifferentialMinor D δ b 0) ≤ w 2 * E ^ 2 * P * N ^ 2 * (P * N ^ 3) :=
            mul_le_mul' hPowBound_94 (hPowIdentity_966 0)
        _ = P * N ^ 2 * (w 2 * E * P * N ^ 3) * E := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ P * N ^ 2 * (w 2 * E * P * N ^ 3) * 1 := mul_le_mul_right hE _
        _ = _ := mul_one _
    have hr : w (coordinateWronskian D b 1 2) * w (scaledDifferentialMinor D δ b 2) ≤ w (coordinateWronskian D b 1 3) * (w 2 * E * P * N ^ 3) := by
      rw [hPowIdentity_578]; exact mul_le_mul' (hplImpl 1 2) hPowEqPowLePowLeft_12
    have := maxBound_73 w (by rw [hPowIdentity_578]; exact hT0Impl) hmid hq hr
    rwa [max_self] at this
  have hkmi : scaledDifferentialMinor D δ (equivPermLam 1 b) 2 = -scaledDifferentialMinor D δ b 3 := by
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, equivPermLam, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  have hEquivPermIdentity_13 : eighthPowerDifference (equivPermLam 1 b) = -eighthPowerDifference b := by
    simp only [eighthPowerDifference]
    show b 1 ^ 8 - b 0 ^ 8 = -(b 0 ^ 8 - b 1 ^ 8)
    ring
  have hDetFinThree_22 : coordinateWronskian D (equivPermLam 1 b) 1 3 = coordinateWronskian D b 0 2 := by simp only [coordinateWronskian]; rfl
  have hDetFinThree_37 : coordinateWronskian D (equivPermLam 1 b) 0 1 = coordinateWronskian D b 1 0 := by simp only [coordinateWronskian]; rfl
  have hA := maxIdentity_136 D w δ b hN hE hb2 coeffInProof_53 hValuationIdentity_52.le hPowEqPowLePowLeft_12 hbe hPowIdentity_578
  have hB := maxIdentity_136 D w δ (equivPermLam 1 b) hN hE (coeffInProof_53 : w (equivPermLam 1 b 2) = N)
    (hb2 : w (equivPermLam 1 b 3) = N) (hMulIdentity_520.le : w (equivPermLam 1 b 0) ≤ E * N)
    (by rw [hkmi, Valuation.map_neg]; exact hPowEqBy_259) (by rw [hEquivPermIdentity_13, Valuation.map_neg]; exact hbe)
    (by rw [hDetFinThree_22]; exact hPowIdentity_353)
  rw [hDetFinThree_37, equivPerm] at hB
  have hd : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h8Impl := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      show (8 - 1 : ℕ) = 7 from rfl] at h8Impl
    have hPowEqPowLePowRight_105 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hPowEqPowLePowRight_105
    linear_combination h8Impl
  have hidImpl : b 2 ^ 8 * b 0 * b 1 * coordinateWronskian D b 2 3 =
      b 0 ^ 8 * b 2 * b 3 * coordinateWronskian D b 0 1 + eighthPowerDifference b * b 0 * b 2 * coordinateWronskian D b 1 3 := by
    simp only [eighthPowerDifference, coordinateWronskian]
    linear_combination (b 0 * b 1 * b 2 * b 3) * hd - (b 0 * b 1 * b 2 * D (b 3)) * hs.eq
  have hz : w (coordinateWronskian D b 2 3) ≤ max (w (coordinateWronskian D b 0 1)) (w 2 * w 2 * E ^ 2 * P * N ^ 2) := by
    have hpz : w (b 2 ^ 8 * b 0 * b 1) ≠ 0 := by
      simp only [map_mul, map_pow]
      rw [hb2, hValuationIdentity_52, hMulIdentity_520]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hN) primesInProof_23) primesInProof_23
    refine maxBound_73 w hpz hidImpl ?_ ?_
    · simp only [map_mul, map_pow]
      rw [hValuationIdentity_52, hMulIdentity_520, hb2, coeffInProof_53]
      refine mul_le_mul_left ?_ _
      calc (E * N) ^ 8 * N * N = N ^ 8 * (E * N) * (E * N) * E ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 8 * (E * N) * (E * N) * 1 := mul_le_mul_right (pow_le_one' hE 6) _
        _ = _ := mul_one _
    · simp only [map_mul, map_pow]
      rw [hValuationIdentity_52, hb2, hMulIdentity_520, hPowIdentity_578]
      calc w (eighthPowerDifference b) * (E * N) * N * (P * N ^ 2) ≤
            w 2 * w 2 * E ^ 8 * N ^ 8 * (E * N) * N * (P * N ^ 2) :=
            mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hbe _) _) _
        _ = N ^ 8 * (E * N) * (E * N) * (w 2 * w 2 * E ^ 2 * P * N ^ 2) * E ^ 5 := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 8 * (E * N) * (E * N) * (w 2 * w 2 * E ^ 2 * P * N ^ 2) * 1 :=
            mul_le_mul_right (pow_le_one' hE 5) _
        _ = _ := mul_one _
  have hZImpl : w (coordinateWronskian D b 2 3) * P * N ^ 11 ≤
      max (w (coordinateWronskian D b 0 1) * P * N ^ 11) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) := by
    refine (mul_le_mul_left (mul_le_mul_left hz _) _).trans (le_of_eq ?_)
    rw [maxIdentity_90, maxIdentity_90]
    congr 1
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hdist : ∀ x y z : Γ, max (max x y) z = max (max x z) (max y z) := fun x y z =>
    le_antisymm
      (max_le (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _)))
        (le_max_of_le_left (le_max_right _ _)))
      (max_le (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _))
        (max_le (le_max_of_le_left (le_max_right _ _)) (le_max_right _ _)))
  rw [hdist, hA, hB, max_self]
  apply le_antisymm
  · exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _)
  · exact max_le (max_le (le_max_left _ _) hZImpl) (le_max_right _ _)

theorem addLeZ {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {Z : Γ}
    (hx : w x ≤ Z) (hy : w y ≤ Z) : w (x + y) ≤ Z :=
  (Valuation.map_add w x y).trans (max_le hx hy)

theorem mulBoundInProof_345 {F : Type} [Field F] (w : Valuation F Γ) {x c : F} {B : Γ}
    (hc : w c ≤ B) (he : w (x * (x + 2 * c)) ≤ w 4 * B ^ 2) : w x ≤ w 2 * B := by
  by_contra h
  rw [not_le] at h
  have h2InProof_4 : w (2 * c) < w x := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul' le_rfl hc) h
  have hy : w (x + 2 * c) = w x := Valuation.map_add_eq_of_lt_left w h2InProof_4
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  rw [map_mul, hy, h4, ← mul_pow, ← sq] at he
  exact absurd he (not_le.mpr (pow_lt_pow_left₀ h zero_le (by norm_num)))

theorem powLeY_2 {A N Y : Γ} (n : ℕ) (hA : A ≠ 0) (h : N ≤ Y * A ^ n) :
    A * (N / A ^ (n + 1)) ≤ Y := by
  have hp : (0 : Γ) < A ^ (n + 1) := pow_pos (zero_lt_iff.mpr hA) _
  rw [← mul_div_assoc, div_le_iff₀ hp, pow_succ, mul_comm A N, ← mul_assoc]
  exact mul_le_mul' h le_rfl

theorem xLeY_26 {x y c : Γ} (hc : c ≠ 0) (h : c * x ≤ c * y) : x ≤ y := by
  have := mul_le_mul' (le_refl c⁻¹) h
  rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, one_mul] at this

theorem leSupMemUnivLt {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb0Impl : b 0 ≠ 0) (h : firstPairValuationRatio w b < 1) : w (b 0) < maxCoordinateValuation w b ∧ w (b 1) < maxCoordinateValuation w b := by
  have hle : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hn : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b hb0Impl
  constructor
  · refine lt_of_le_of_ne (hle 0) fun e => ?_
    have : firstPairValuationRatio w b = 1 := by
      unfold firstPairValuationRatio; rw [max_eq_left ((hle 1).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)
  · refine lt_of_le_of_ne (hle 1) fun e => ?_
    have : firstPairValuationRatio w b = 1 := by
      unfold firstPairValuationRatio; rw [max_eq_right ((hle 0).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)

theorem powBoundInProof_1852 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hs : SubMatrixRelEqCases D b)
    (hpn : firstWronskianRatio D w b < firstPairValuationRatio w b * maxWronskianRatio D w b) (hmn : scaledMinorValuationRatio D w δ b 2 ≤ w 2 * firstPairValuationRatio w b * maxWronskianRatio D w b)
    (hnb : eighthPowerGapRatio w b ≤ w 4 * firstPairValuationRatio w b ^ 8) (hb2 : w (b 2) = maxCoordinateValuation w b) (coeffInProof_53 : w (b 3) = maxCoordinateValuation w b) :
    w (scaledDifferentialMinor D δ b 3) ≤ w 2 * firstPairValuationRatio w b * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hA : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b (hs.ne 0)
  have hp : ∀ n : ℕ, (0 : Γ) < maxCoordinateValuation w b ^ n := fun n => pow_pos (zero_lt_iff.mpr hA) n
  have hle : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hUnfoldIdentity_7 := oneBound_324 w b
  have memComplSingletonIff : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have hbe : w (eighthPowerDifference b) ≤ w 4 * maxCoordinateValuation w b ^ 8 := by
    have h := hnb
    unfold eighthPowerGapRatio at h
    refine ((div_le_iff₀ (hp 8)).mp h).trans (mul_le_mul' ?_ le_rfl)
    exact mul_le_of_le_one_right' (pow_le_one' hUnfoldIdentity_7 8)
  have hplImpl : w (coordinateWronskian D b 0 1) ≤ firstPairValuationRatio w b * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
    have h := hpn.le
    unfold firstWronskianRatio at h
    exact (div_le_iff₀ (hp 2)).mp h
  have hm2Impl : w (scaledDifferentialMinor D δ b 2) ≤ w 2 * firstPairValuationRatio w b * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 := by
    have h := hmn
    unfold scaledMinorValuationRatio at h
    exact (div_le_iff₀ (hp 3)).mp h
  have hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    norm_num at h
    linear_combination h / 8
  have hidImpl : b 2 ^ 7 * scaledDifferentialMinor D δ b 3 = b 3 ^ 7 * scaledDifferentialMinor D δ b 2 -
      4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) *
        coordinateWronskian D b 0 1 := by
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, coordinateWronskian, Fin.succAbove, Matrix.of_apply,
      Function.comp_apply]
    simp
    linear_combination (4 * (δ (b 0) * D (b 1) - δ (b 1) * D (b 0))) * hs.eq +
      (4 * (b 0 * δ (b 1) - b 1 * δ (b 0))) * hD
  have hI := (hR K F w δ h2 hap).1 b hs.eq
  have hB : ∀ i, w (b i ^ 4) ≤ maxCoordinateValuation w b ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 4
  have hPowEqPowMul_10 : w 4 * maxCoordinateValuation w b ^ 8 = w 4 * (maxCoordinateValuation w b ^ 4) ^ 2 := by rw [← pow_mul]
  have e1 : w (b 0 ^ 4 - b 1 ^ 4) ≤ w 2 * maxCoordinateValuation w b ^ 4 := by
    refine mulBoundInProof_345 w (hB 1) ?_
    have e : (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 1 ^ 4 + 2 * b 1 ^ 4) = eighthPowerDifference b := by
      unfold eighthPowerDifference; ring
    rw [e, ← hPowEqPowMul_10]; exact hbe
  have e2 : w (b 3 ^ 4 - b 2 ^ 4) ≤ w 2 * maxCoordinateValuation w b ^ 4 := by
    refine mulBoundInProof_345 w (hB 2) ?_
    have e : (b 3 ^ 4 - b 2 ^ 4) * (b 3 ^ 4 - b 2 ^ 4 + 2 * b 2 ^ 4) = -eighthPowerDifference b := by
      unfold eighthPowerDifference; linear_combination hs.eq
    rw [e, Valuation.map_neg, ← hPowEqPowMul_10]; exact hbe
  have hSBound_4 : w (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ w 2 * maxCoordinateValuation w b ^ 4 := by
    have e : b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 =
        (b 0 ^ 4 - b 1 ^ 4) + (b 3 ^ 4 - b 2 ^ 4) := by ring
    rw [e]; exact addLeZ w e1 e2
  have hsq : w ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * maxCoordinateValuation w b ^ 8 := by
    rw [map_div₀, map_pow, div_le_iff₀ (zero_lt_iff.mpr memComplSingletonIff)]
    calc _ ≤ (w 2 * maxCoordinateValuation w b ^ 4) ^ 2 := pow_le_pow_left' hSBound_4 2
      _ = w 2 * maxCoordinateValuation w b ^ 8 * w 2 := by
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hCountablePolynomialIdentity : w (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ≤ w 2 * maxCoordinateValuation w b ^ 8 := by
    rw [← add_sub_cancel_right (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) -
      b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2))) ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2)]
    exact (Valuation.map_sub w _ _).trans (max_le hI hsq)
  have hPowEqMapPow_7 : w (b 2 ^ 7) = maxCoordinateValuation w b ^ 7 := by rw [map_pow, hb2]
  apply xLeY_26 (pow_ne_zero 7 hA)
  rw [← hPowEqMapPow_7, ← map_mul, hidImpl]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_pow, coeffInProof_53, hPowEqMapPow_7]
    exact mul_le_mul' le_rfl hm2Impl
  · rw [map_mul, hPowEqMapPow_7]
    calc _ ≤ w 2 * maxCoordinateValuation w b ^ 8 * (firstPairValuationRatio w b * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2) := mul_le_mul' hCountablePolynomialIdentity hplImpl
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem equivPermLeMax_6 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (_subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0) (hs : SubMatrixRelEqCases D b)
    (hem : firstPairValuationRatio w b < 1) (hpn : firstWronskianRatio D w b < firstPairValuationRatio w b * maxWronskianRatio D w b)
    (hmn : scaledMinorValuationRatio D w δ b 2 ≤ w 2 * firstPairValuationRatio w b * maxWronskianRatio D w b) (_hjm : maxScaledMinorRatio D w δ b ≤ maxWronskianRatio D w b)
    (_hnn : pairedWronskianRatio D w b ≤ w 2 * firstPairValuationRatio w b ^ 2 * maxWronskianRatio D w b) (hnb : eighthPowerGapRatio w b ≤ w 4 * firstPairValuationRatio w b ^ 8)
    (hb2 : w (b 2) = maxCoordinateValuation w b) (coeffInProof_53 : w (b 3) = maxCoordinateValuation w b) (_algebraMapInProof_156 : DisjointSubgroupEquivCondition D w δ b)
    (k : Fin 4) (hk : k = 2 ∨ k = 3) (c : Fin 3) (hc : w (equivPermLam k b (Fin.castSucc c)) = maxCoordinateValuation w b) :
    maxCoordinateValuation w b * w (equivPerm_38 D δ (equivPermLam k b) c) ≤
      max (pairedWronskianRatio D w b * maxWronskianRatio D w b) (w 4 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) := by
  have hA : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b (hs.ne 0)
  have hp : ∀ n : ℕ, (0 : Γ) < maxCoordinateValuation w b ^ n := fun n => pow_pos (zero_lt_iff.mpr hA) n
  have hle : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hMBound := powBoundInProof_1852 hR D w δ b h2 hap hs hpn hmn hnb hb2 coeffInProof_53
  have hm2Impl : w (scaledDifferentialMinor D δ b 2) ≤ w 2 * firstPairValuationRatio w b * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 := by
    have h := hmn
    unfold scaledMinorValuationRatio at h
    exact (div_le_iff₀ (hp 3)).mp h
  have hpe : ∀ i j, w (coordinateWronskian D b i j) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := fun i j => by
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (i, j))
    refine h.trans (le_of_eq ?_)
    unfold maxWronskianRatio
    exact (div_mul_cancel₀ _ (pow_ne_zero 2 hA)).symm
  have hNonnegativeEqUnfold : w (coordinateWronskian D b 0 1) ≤ pairedWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
    unfold pairedWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hA)]
    exact le_max_left _ _
  have hNonnegativeEqBy_7 : w (coordinateWronskian D b 1 0) ≤ pairedWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
    have e : coordinateWronskian D b 1 0 = -coordinateWronskian D b 0 1 := by unfold coordinateWronskian; ring
    rw [e, Valuation.map_neg]; exact hNonnegativeEqUnfold
  have coefficientNormInProof : ∀ x : F, w x ≤ w 2 * firstPairValuationRatio w b * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 →
      w (x ^ 2) ≤ max (pairedWronskianRatio D w b * maxWronskianRatio D w b) (w 4 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) * maxCoordinateValuation w b ^ 6 := by
    intro x hx
    rw [map_pow]
    calc w x ^ 2 ≤ (w 2 * firstPairValuationRatio w b * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3) ^ 2 := pow_le_pow_left' hx 2
      _ = w 4 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2 * maxCoordinateValuation w b ^ 6 := by
        rw [h4]; simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl
  have hT2Impl : ∀ u v p q : F, w u ≤ maxCoordinateValuation w b → w v ≤ maxCoordinateValuation w b → w p ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 →
      w q ≤ pairedWronskianRatio D w b * maxCoordinateValuation w b ^ 2 → w (u * v * p * q) ≤
        max (pairedWronskianRatio D w b * maxWronskianRatio D w b) (w 4 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) * maxCoordinateValuation w b ^ 6 := by
    intro u v p q hu hvImpl hp' hq
    rw [map_mul, map_mul, map_mul]
    calc _ ≤ maxCoordinateValuation w b * maxCoordinateValuation w b * (maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2) * (pairedWronskianRatio D w b * maxCoordinateValuation w b ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' hu hvImpl) hp') hq
      _ = pairedWronskianRatio D w b * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 6 := by
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have coefficientNormMvPolynomial : ∀ s u p : F, w s ≤ maxCoordinateValuation w b ^ 8 → w u ≤ maxCoordinateValuation w b → w p ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 →
      w (s * u * p) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 11 := by
    intro s u p hs' hu hp'
    rw [map_mul, map_mul]
    calc _ ≤ maxCoordinateValuation w b ^ 8 * maxCoordinateValuation w b * (maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2) :=
          mul_le_mul' (mul_le_mul' hs' hu) hp'
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hPowIdentity_52 : ∀ i, w (b i ^ 8) ≤ maxCoordinateValuation w b ^ 8 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 8
  have hPowEqOneLePow_8 : ∀ i j, w (b i ^ 8 - b j ^ 8) ≤ maxCoordinateValuation w b ^ 8 := fun i j =>
    (Valuation.map_sub w _ _).trans (max_le (hPowIdentity_52 i) (hPowIdentity_52 j))
  have hB : ∀ (x q t : F) (i : Fin 4), w (b i) = maxCoordinateValuation w b → w (x ^ 2) ≤
      max (pairedWronskianRatio D w b * maxWronskianRatio D w b) (w 4 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) * maxCoordinateValuation w b ^ 6 →
      w q ≤ pairedWronskianRatio D w b * maxCoordinateValuation w b ^ 2 → w t ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 11 →
      w (b i ^ 7 * x ^ 2 + q * t) ≤
        max (pairedWronskianRatio D w b * maxWronskianRatio D w b) (w 4 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) * maxCoordinateValuation w b ^ 13 := by
    intro x q t i hi hx hq ht
    refine addLeZ w ?_ ?_
    · rw [map_mul, map_pow, hi]
      calc _ ≤ maxCoordinateValuation w b ^ 7 * (max (pairedWronskianRatio D w b * maxWronskianRatio D w b) (w 4 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) *
            maxCoordinateValuation w b ^ 6) := mul_le_mul' le_rfl hx
        _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul]
      calc _ ≤ pairedWronskianRatio D w b * maxCoordinateValuation w b ^ 2 * (maxWronskianRatio D w b * maxCoordinateValuation w b ^ 11) := mul_le_mul' hq ht
        _ = pairedWronskianRatio D w b * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
        _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  obtain ⟨analyticAtInProof, l1⟩ := leSupMemUnivLt w b (hs.ne 0) hem
  have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) c
  rcases hk with rfl | rfl <;> rcases hc3 with rfl | rfl | rfl
  · have e : equivPerm_38 D δ (equivPermLam 2 b) 0 =
        (scaledDifferentialMinor D δ b 2 ^ 2 + b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1) / b 2 ^ 7 := by
      simp only [equivPerm_38, equivPermLam, existsFrameFlat, equivPerm_6, scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, hb2]
    exact powLeY_2 6 hA (addLeZ w (coefficientNormInProof _ hm2Impl)
      (hT2Impl _ _ _ _ (hle 3) (hle 0) (hpe 3 1) hNonnegativeEqUnfold))
  · have e : equivPerm_38 D δ (equivPermLam 2 b) 1 =
        (b 2 ^ 7 * scaledDifferentialMinor D δ b 3 ^ 2 + coordinateWronskian D b 0 1 * (b 3 ^ 8 * b 1 * coordinateWronskian D b 2 0 +
          (b 2 ^ 8 - b 0 ^ 8) * b 2 * coordinateWronskian D b 0 1)) / b 3 ^ 14 := by
      simp only [equivPerm_38, equivPermLam, existsFrameFlat, equivPerm_8, eighthPowerDifference, scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, coeffInProof_53]
    exact powLeY_2 13 hA (hB _ _ _ 2 hb2 (coefficientNormInProof _ hMBound) hNonnegativeEqUnfold
      (addLeZ w (coefficientNormMvPolynomial _ _ _ (hPowIdentity_52 3) (hle 1) (hpe 2 0))
        (coefficientNormMvPolynomial _ _ _ (hPowEqOneLePow_8 2 0) (hle 2) (hpe 0 1))))
  · exfalso
    have h := hc
    simp [equivPermLam, existsFrameFlat] at h
    exact absurd h (ne_of_lt analyticAtInProof)
  · have e : equivPerm_38 D δ (equivPermLam 3 b) 0 =
        (scaledDifferentialMinor D δ b 3 ^ 2 + b 2 * b 1 * coordinateWronskian D b 2 0 * coordinateWronskian D b 1 0) / b 3 ^ 7 := by
      simp only [equivPerm_38, equivPermLam, equivPerm_6, scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, coeffInProof_53]
    exact powLeY_2 6 hA (addLeZ w (coefficientNormInProof _ hMBound)
      (hT2Impl _ _ _ _ (hle 2) (hle 1) (hpe 2 0) hNonnegativeEqBy_7))
  · have e : equivPerm_38 D δ (equivPermLam 3 b) 1 =
        (b 3 ^ 7 * scaledDifferentialMinor D δ b 2 ^ 2 + coordinateWronskian D b 1 0 * (b 2 ^ 8 * b 0 * coordinateWronskian D b 3 1 +
          (b 3 ^ 8 - b 1 ^ 8) * b 3 * coordinateWronskian D b 1 0)) / b 2 ^ 14 := by
      simp only [equivPerm_38, equivPermLam, equivPerm_8, eighthPowerDifference, scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, hb2]
    exact powLeY_2 13 hA (hB _ _ _ 3 coeffInProof_53 (coefficientNormInProof _ hm2Impl) hNonnegativeEqBy_7
      (addLeZ w (coefficientNormMvPolynomial _ _ _ (hPowIdentity_52 2) (hle 0) (hpe 3 1))
        (coefficientNormMvPolynomial _ _ _ (hPowEqOneLePow_8 3 1) (hle 3) (hpe 1 0))))
  · exfalso
    have h := hc
    simp [equivPermLam] at h
    exact absurd h (ne_of_lt l1)

def equivPerm_55 : Equiv.Perm (Fin 4) := ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩

def equivPerm_42 : Equiv.Perm (Fin 4) := ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩

theorem finCasesEquivPermEq {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (k : Fin 4) : maxCoordinateValuation w (equivPermLam k b) = maxCoordinateValuation w b := by
  fin_cases k
  · rfl
  · show maxCoordinateValuation w (equivPermLam 1 b) = maxCoordinateValuation w b
    have e : equivPermLam 1 b = fun i => b (equivPerm_55 i) := by funext i; fin_cases i <;> rfl
    rw [e]; exact univIdentity_91 equivPerm_55 (fun i => w (b i))
  · show maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b
    exact univIdentityEquivPermEq_2 w b
  · show maxCoordinateValuation w (equivPermLam 3 b) = maxCoordinateValuation w b
    have e : equivPermLam 3 b = fun i => b (equivPerm_42 i) := by funext i; fin_cases i <;> rfl
    rw [e]; exact univIdentity_91 equivPerm_42 (fun i => w (b i))

theorem equivPermIdentity_21 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) : equivPerm_38 D δ b 0 = equivPerm_6 D δ b :=
  rfl

theorem equivPermIdentity_45 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    equivPerm_38 D δ b 1 = equivPerm_8 D δ ![b 0, b 2, b 1, b 3] :=
  rfl

theorem equivPermIdentity_40 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) : equivPerm_38 D δ b 2 = equivPerm_8 D δ b :=
  rfl

theorem cIdentity_39 : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide

theorem powStrictBound_148 {x y : Γ} (h : x < y) : x ^ 8 < y ^ 8 := by
  exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem castSuccEqDerivative {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    ∃ c : Fin 3, w (b (Fin.castSucc c)) = maxCoordinateValuation w b ∧
      derivativeInProof_2 D w δ b = maxCoordinateValuation w b * w (equivPerm_38 D δ b c) := by
  have hle : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  by_cases h0 : w (b 0) = maxCoordinateValuation w b
  · exact ⟨0, h0, by rw [derivativeInProof_2, ite_eq_left h0]; rfl⟩
  by_cases h2 : w (b 2) = maxCoordinateValuation w b
  · exact ⟨2, h2, by rw [derivativeInProof_2, ite_eq_right h0, ite_eq_left h2]; rfl⟩
  refine ⟨1, ?_, by rw [derivativeInProof_2, ite_eq_right h0, ite_eq_right h2]; rfl⟩
  show w (b 1) = maxCoordinateValuation w b
  by_contra h1
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (b i))
  have analyticAtInProof := lt_of_le_of_ne (hle 0) h0
  have l1 := lt_of_le_of_ne (hle 1) h1
  have l2Impl := lt_of_le_of_ne (hle 2) h2
  have h3 : w (b 3) = maxCoordinateValuation w b := by
    fin_cases i
    · exact absurd hi.symm h0
    · exact absurd hi.symm h1
    · exact absurd hi.symm h2
    · exact hi.symm
  have e : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by rw [← hb]; ring
  have hlt : ∀ j, w (b j) < maxCoordinateValuation w b → w (b j ^ 8) < maxCoordinateValuation w b ^ 8 := fun j hj => by
    rw [map_pow]; exact powStrictBound_148 hj
  have : w (b 3 ^ 8) < maxCoordinateValuation w b ^ 8 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt
      (Valuation.map_add _ _ _) (max_lt (hlt 1 l1) (hlt 2 l2Impl))) (hlt 0 analyticAtInProof))
  rw [map_pow, h3] at this
  exact lt_irrefl _ this

theorem primrecSuccValuationEq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) (i : Fin 4)
    (hb : ∀ j, b j ≠ 0) (h : S.w d (b i) = maxCoordinateValuation (S.w d) b) : S.finsuppStrictBound (b i) = maxCoordinateValuation S.finsuppStrictBound b := by
  have hA : primrecSucc (maxCoordinateValuation S.finsuppStrictBound b) = 0 := primrecSuccEqZero_128 _ fun j _ => S.hPrimrecSuccEqZero _
  have n1 : S.finsuppStrictBound (b i) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hb i)
  have n2Impl : maxCoordinateValuation S.finsuppStrictBound b ≠ 0 := valueNeZero_605 S.finsuppStrictBound b (hb 0)
  refine aEqB_16 n1 n2Impl ?_ (by rw [S.hPrimrecSuccEqZero, hA])
  rw [← S.size d, h]; exact (detFinThree (mapEqZeroSize S d) b).2

theorem leSupMemUnivLt_4 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb0Impl : b 0 ≠ 0) (h : firstPairValuationRatio w b < 1) : w (b 0) < maxCoordinateValuation w b ∧ w (b 1) < maxCoordinateValuation w b := by
  have hle : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hn : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b hb0Impl
  constructor
  · refine lt_of_le_of_ne (hle 0) fun e => ?_
    have : firstPairValuationRatio w b = 1 := by
      unfold firstPairValuationRatio; rw [max_eq_left ((hle 1).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)
  · refine lt_of_le_of_ne (hle 1) fun e => ?_
    have : firstPairValuationRatio w b = 1 := by
      unfold firstPairValuationRatio; rw [max_eq_right ((hle 0).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)

theorem xLeY_24 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h0x : primrecSucc x = 0) (hPrimrecSuccEqZero_9 : primrecSucc y = 0)
    (h : logLeNatAbs x ≤ logLeNatAbs y) : x ≤ y := by
  rcases lt_or_eq_of_le h with h | h
  · exact (xLtY hy h).le
  · exact (aEqB_16 hx hy h (h0x.trans hPrimrecSuccEqZero_9.symm)).le

theorem maxIdentity_106 {A B E C : Γ} (h : max A E = max B E) (hc : E ≤ C) :
    max A C = max B C :=
  calc max A C = max (max A E) C := by rw [max_assoc, max_eq_right hc]
    _ = max (max B E) C := by rw [h]
    _ = max B C := by rw [max_assoc, max_eq_right hc]

theorem maxIdentity_172 (f : Fin 4 → Γ) {Y E : Γ} (h : ∀ k, max (f k) E = max Y E) :
    max (Finset.univ.sup f) E = max Y E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    rw [← h k]; exact le_max_left _ _
  · rw [← h 0]; exact max_le_max (Finset.le_sup (Finset.mem_univ 0)) le_rfl

theorem maxIdentity_146 (f : Fin 4 → Γ) {Y E : Γ} (h : max (max (f 0) (f 1)) E = max Y E)
    (h2 : f 2 ≤ max Y E) (h3 : f 3 ≤ max Y E) : max (Finset.univ.sup f) E = max Y E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    fin_cases k
    · rw [← h]; exact le_max_of_le_left (le_max_left _ _)
    · rw [← h]; exact le_max_of_le_left (le_max_right _ _)
    · exact h2
    · exact h3
  · rw [← h]
    exact max_le_max (max_le (Finset.le_sup (Finset.mem_univ 0))
      (Finset.le_sup (Finset.mem_univ 1))) le_rfl

theorem maxIdentity_171 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir)
    (b : Fin 4 → F) (X : Γ) (hsbImpl : SubMatrixRelEqCases D b) (hX : primrecSucc X = 0) (hClosedBallMembership : X ≠ 0)
    (maxNonnegative_9 : maxNonnegative_3 D (S.w d) (S.δ d) b ≤ X ^ 2) (hz0Impl : maxNonnegative_3 D (S.w d) (S.δ d) b ≠ 0)
    (valuationInProof_93 : logLeNatAbs (maxNonnegative_3 D (S.w d) (S.δ d) b) =
      logLeNatAbs ((S.w d 2 * (firstPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) b) ^ 2) ^ 2))
    (hcaseImpl : (firstPairValuationRatio S.finsuppStrictBound b = 1 ∧ ToMultisetCondition D S.finsuppStrictBound (S.δ d) b) ∨
      (firstPairValuationRatio S.finsuppStrictBound b < 1 ∧ firstWronskianRatio D S.finsuppStrictBound b < firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b ∧
        scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) b 2 ≤ firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b)) :
    logLeNatAbs (max (univSup_4 D (S.w d) (S.δ d) b) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (pairedWronskianRatio D (S.w d) b * maxWronskianRatio D (S.w d) b) (S.finsuppStrictBound 2 * X)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hValuationIdentity_23, hMaxNonnegativeEqBy⟩ := detFinThree_10 S d b hsbImpl valuationInProof_93
  have hLeAntisymmIdentity_3 : ∀ k : Fin 4,
      equivPermLam k b 0 ^ 8 + equivPermLam k b 3 ^ 8 = equivPermLam k b 1 ^ 8 + equivPermLam k b 2 ^ 8 := by
    intro k; have e := hsbImpl.eq
    fin_cases k
    · exact e
    · show b 1 ^ 8 + b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8; exact e.symm
    · show b 2 ^ 8 + b 1 ^ 8 = b 3 ^ 8 + b 0 ^ 8; linear_combination (-1 : F) * e
    · show b 3 ^ 8 + b 0 ^ 8 = b 2 ^ 8 + b 1 ^ 8; linear_combination e
  have hKNeIdeal : ∀ k j, equivPermLam k b j ≠ 0 := by
    intro k j
    fin_cases k <;> fin_cases j <;>
      first | exact hsbImpl.ne 0 | exact hsbImpl.ne 1 | exact hsbImpl.ne 2 | exact hsbImpl.ne 3
  choose c hcvImpl hcf using fun k => castSuccEqDerivative D (S.w d) (S.δ d) (equivPermLam k b) (hLeAntisymmIdentity_3 k)
  have hValuationDistinct_22 : ∀ k, S.finsuppStrictBound (equivPermLam k b (Fin.castSucc (c k))) = maxCoordinateValuation S.finsuppStrictBound (equivPermLam k b) := fun k =>
    primrecSuccValuationEq S d (equivPermLam k b) _ (hKNeIdeal k) (hcvImpl k)
  have sV : AtTopCondition (univSup_4 D (S.w d) (S.δ d) b) (Finset.univ.sup fun k =>
      maxCoordinateValuation S.finsuppStrictBound (equivPermLam k b) * S.finsuppStrictBound (equivPerm_38 D (S.δ d) (equivPermLam k b) (c k))) := by
    unfold univSup_4
    refine AtTopCondition.submoduleEqTop _ fun k _ => ?_
    rw [hcf k]
    exact (detFinThree (mapEqZeroSize S d) _).mul (mapEqZeroSize S d _)
  have hp : coordinateWronskian D b 0 1 ≠ 0 := hsbImpl.atTopAlgebraMap 0 1 (by decide)
  have hValuationDistinct_50 : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have matrixInj_2 := valueNeZero_678 S.finsuppStrictBound b (hsbImpl.ne 0)
  have hDetFinThree_10 := valueNeZero_425 D S.finsuppStrictBound b (hsbImpl.ne 0) hp
  obtain ⟨intermediateFieldFrame, hR0Impl⟩ : ∃ intermediateFieldFrame, intermediateFieldFrame = S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2 := ⟨_, rfl⟩
  have hMulNeZeroDistinct_12 : intermediateFieldFrame ≠ 0 := hR0Impl ▸ mul_ne_zero hValuationDistinct_50 (pow_ne_zero _ (mul_ne_zero matrixInj_2 hDetFinThree_10))
  have hA : primrecSucc (maxCoordinateValuation S.finsuppStrictBound b) = 0 := primrecSuccEqZero_128 _ fun i _ => S.hPrimrecSuccEqZero _
  have hPrimrecSuccIdentity_26 : primrecSucc (maxWronskianRatio D S.finsuppStrictBound b) = 0 :=
    primrecSuccEqZero_114 (primrecSuccEqZero_128 _ fun i _ => S.hPrimrecSuccEqZero _) (primrecSuccEqZero_54 hA 2)
  have hPrimrecSuccEqUnfold : primrecSucc (firstPairValuationRatio S.finsuppStrictBound b) = 0 := primrecSuccEqZero_114 (primrecSuccEqZero_129 (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _)) hA
  have hPrimrecSuccIdentity_54 : primrecSucc intermediateFieldFrame = 0 := hR0Impl ▸ primrecSuccEqZero_123 (S.hPrimrecSuccEqZero _)
    (primrecSuccEqZero_54 (primrecSuccEqZero_123 hPrimrecSuccEqUnfold hPrimrecSuccIdentity_26) 2)
  have matrixInProof_54 : AtTopCondition (S.w d 2 * (firstPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) b) ^ 2) intermediateFieldFrame := by
    rw [hR0Impl, twoNeZeroSizeEq S d]
    exact (AtTopCondition.reflImpl _).mul (((maxInProof_111 (mapEqZeroSize S d) b).mul (detFinThree_5 D (mapEqZeroSize S d) b)).pow 2)
  have l1 : logLeNatAbs (intermediateFieldFrame ^ 2) ≤ logLeNatAbs (X ^ 2) := by
    rw [← (matrixInProof_54.pow 2).2, ← valuationInProof_93]; exact negLeNegIffLogLeLogLe hz0Impl maxNonnegative_9
  have l2Impl : logLeNatAbs intermediateFieldFrame ≤ logLeNatAbs X := by
    rw [sq, sq, mulBoundInProof_5 hMulNeZeroDistinct_12 hMulNeZeroDistinct_12, mulBoundInProof_5 hClosedBallMembership hClosedBallMembership] at l1; linarith
  have commuteInProof_57 : intermediateFieldFrame ≤ X := xLeY_24 hMulNeZeroDistinct_12 hClosedBallMembership hPrimrecSuccIdentity_54 hX l2Impl
  have hEX : S.finsuppStrictBound 4 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2 ≤ S.finsuppStrictBound 2 * X := by
    have e4 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
    rw [e4, mul_assoc, ← hR0Impl]
    exact mul_le_mul' le_rfl commuteInProof_57
  have hV : max (Finset.univ.sup fun k =>
      maxCoordinateValuation S.finsuppStrictBound (equivPermLam k b) * S.finsuppStrictBound (equivPerm_38 D (S.δ d) (equivPermLam k b) (c k)))
        (S.finsuppStrictBound 4 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) =
      max (pairedWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) (S.finsuppStrictBound 4 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) := by
    rcases hcaseImpl with ⟨hUnfoldIdentity_7, hradImpl⟩ | ⟨hem, hpn, hmn⟩
    ·
      have hr := hradImpl
      rw [ToMultisetCondition, ite_eq_right (by rw [hUnfoldIdentity_7]; exact lt_irrefl 1)] at hr
      obtain ⟨detFinThree_17, hnb, hnn, -⟩ := hr
      obtain ⟨hNonnegative_2, hNonnegative, -, hunit⟩ := nonnegativeInProof_6 D S.finsuppStrictBound (S.δ d) b hsbImpl hMaxNonnegativeEqBy
      have hu := hunit hUnfoldIdentity_7 detFinThree_17 hnb
      rw [hUnfoldIdentity_7, one_pow, mul_one] at hNonnegative_2 hNonnegative
      have hD := mulBoundInProof_464 hR D S.finsuppStrictBound (S.δ d) b S.small hValuationIdentity_23 S.hPrimrecSuccEqZero hsbImpl (hu 2) (hu 3) hMaxNonnegativeEqBy
      rw [hUnfoldIdentity_7, mul_one] at hD
      have hE := mulBoundInProof_372 hR D S.finsuppStrictBound (S.δ d) b S.small hValuationIdentity_23 S.hPrimrecSuccEqZero hsbImpl hu hMaxNonnegativeEqBy
      have hF := maxBound_134 D S.finsuppStrictBound (S.δ d) b hsbImpl hu hnn
      have hm : max (scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) b 0) (scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) b 2) ≤
          S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound b := max_le hE hD
      have hjm : maxScaledMinorRatio D S.finsuppStrictBound (S.δ d) b ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound b := by
        unfold maxScaledMinorRatio
        refine Finset.sup_le fun k _ => ?_
        fin_cases k
        · exact hE
        · exact hF.1.trans hm
        · exact hD
        · exact hF.2.trans hm
      have hg : NonnegativeCondition D S.finsuppStrictBound (S.δ d) b := ⟨hsbImpl, hu, hNonnegative, hNonnegative_2, hjm⟩
      rw [hUnfoldIdentity_7, one_mul]
      refine maxIdentity_172 _ fun k => ?_
      obtain ⟨hg', -, valuationEp, hnn'⟩ := nonnegativeIdentity_11 D S.finsuppStrictBound (S.δ d) b hg k
      have hG := maxIdentity_117 D S.finsuppStrictBound (S.δ d) (equivPermLam k b) S.small hg'
      have hH := maxIdentity_202 D S.finsuppStrictBound (S.δ d) (equivPermLam k b) S.small hg'
      rw [valuationEp, hnn'] at hG hH
      rcases cIdentity_39 (c k) with h | h | h <;> rw [h]
      · rw [equivPermIdentity_21]; exact hG
      · rw [equivPermIdentity_45]; exact hH.2
      · rw [equivPermIdentity_40]; exact hH.1
    ·
      obtain ⟨hNonnegative_2, hNonnegative, h23, -⟩ := nonnegativeInProof_6 D S.finsuppStrictBound (S.δ d) b hsbImpl hMaxNonnegativeEqBy
      obtain ⟨hb2, coeffInProof_53⟩ := h23 hem
      have hPowEqRpowLeRpow := mulBoundInProof_464 hR D S.finsuppStrictBound (S.δ d) b S.small hValuationIdentity_23 S.hPrimrecSuccEqZero hsbImpl hb2 coeffInProof_53 hMaxNonnegativeEqBy
      have hjm := charZeroCharZeroOfInjectiveAlgebraLe_2 hR D S.finsuppStrictBound (S.δ d) b S.small hValuationIdentity_23 S.hPrimrecSuccEqZero hsbImpl hem hpn hmn hMaxNonnegativeEqBy
      have hK := maxIdentity_164 hR D S.finsuppStrictBound (S.δ d) b S.small hValuationIdentity_23 S.hPrimrecSuccEqZero hsbImpl hem hpn hPowEqRpowLeRpow hjm
        hNonnegative_2 hNonnegative hb2 coeffInProof_53 hMaxNonnegativeEqBy
      obtain ⟨analyticAtInProof, l1⟩ := leSupMemUnivLt_4 S.finsuppStrictBound b (hsbImpl.ne 0) hem
      have hc0 : c 0 = 2 := by
        have v := hValuationDistinct_22 0
        rcases cIdentity_39 (c 0) with h | h | h
        · rw [h] at v; exact absurd v (ne_of_lt analyticAtInProof)
        · rw [h] at v; exact absurd v (ne_of_lt l1)
        · exact h
      have hc1 : c 1 = 2 := by
        have v := hValuationDistinct_22 1
        rw [finCasesEquivPermEq] at v
        rcases cIdentity_39 (c 1) with h | h | h
        · rw [h] at v; exact absurd v (ne_of_lt l1)
        · rw [h] at v; exact absurd v (ne_of_lt analyticAtInProof)
        · exact h
      have hL : ∀ k, k = 2 ∨ k = 3 →
          maxCoordinateValuation S.finsuppStrictBound (equivPermLam k b) * S.finsuppStrictBound (equivPerm_38 D (S.δ d) (equivPermLam k b) (c k)) ≤
            max (pairedWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) (S.finsuppStrictBound 4 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) := by
        intro k hk
        have v := hValuationDistinct_22 k
        rw [finCasesEquivPermEq] at v ⊢
        exact equivPermLeMax_6 hR D S.finsuppStrictBound (S.δ d) b S.small hValuationIdentity_23 S.hPrimrecSuccEqZero hsbImpl hem hpn hPowEqRpowLeRpow hjm hNonnegative_2
          hNonnegative hb2 coeffInProof_53 hMaxNonnegativeEqBy k hk (c k) v
      refine maxIdentity_146 _ ?_ (hL 2 (Or.inl rfl)) (hL 3 (Or.inr rfl))
      show max (max (maxCoordinateValuation S.finsuppStrictBound (equivPermLam 0 b) * S.finsuppStrictBound (equivPerm_38 D (S.δ d) (equivPermLam 0 b) (c 0)))
        (maxCoordinateValuation S.finsuppStrictBound (equivPermLam 1 b) * S.finsuppStrictBound (equivPerm_38 D (S.δ d) (equivPermLam 1 b) (c 1)))) _ = _
      rw [hc0, hc1, equivPermIdentity_40, equivPermIdentity_40, finCasesEquivPermEq,
        finCasesEquivPermEq]
      exact hK
  rw [maxIdentity_194 sV,
    maxIdentity_194 ((nonnegativeInProof_7 D (mapEqZeroSize S d) b).mul (detFinThree_5 D (mapEqZeroSize S d) b)),
    maxIdentity_106 hV hEX]

theorem charZeroCharZeroOfInjectiveAlgebra_38 : IsAlgClosedCharZeroCondition_27 := by
  intro K F _ _ _ _ _ D S a z X d q t0 hR hC hT hz hs hB h0 _ hd _ valuationInProof_93
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2InProof_3 : S.w d 2 < 1 := by rw [twoNeZeroSizeEq S d]; exact S.small
  have carrierInProof_16 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h2InProof_3 (S.ap d) hζ hs
  have hT0Impl := hT K F D S a z X hz hs
  have hx := ((carrierInProof_16 q).2 hd).1
  refine maxIdentity_171 hR S d _ X (carrierInProof_16 q).1 hB.2.1 hB.1 ?_ ?_ valuationInProof_93
    (algebraMapIdentity_557 hC S a z d q t0 hz hs h0 hd)
  · rw [← hx]; exact hB.2.2.2 d
  · rw [← hx]; exact (hT0Impl.2 d).1

end MaxMaxMaxCommPosbTheory_2


theorem maxIdentity_227 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hMatrixGt_2 : ¬ ((∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ∧
        DisjointSubgroupEquivCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) ↔
      (∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) ∧
        DisjointSubgroupEquivCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)))) :
    logLeNatAbs (max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) (S.finsuppStrictBound 2 * X)) := by
  exact maxIdentity_149 MaxMaxMaxCommPosbTheory_2.charZeroCharZeroOfInjectiveAlgebra_38 hR hC hT S a z X hz hs hB d h0 hMatrixGt_2

def detFinThree_6 (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.1 = 0 then (if q.2 then ![2, 3, 0, 1] else ![0, 1, 2, 3])
  else if q.1 = 1 then (if q.2 then ![1, 3, 0, 2] else ![0, 2, 1, 3])
  else (if q.2 then ![2, 1, 0, 3] else ![0, 3, 2, 1])

def detFinThree_7 {F : Type} [Field F] (ζ : F) (q : Fin 3 × Bool) (j : Fin 4) : F :=
  if q.1 = 2 ∧ (j = 1 ∨ j = 3) then ζ else 1

theorem mulIdentity_1476 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (j : Fin 4) : subMemSubmodule a ζ q j = detFinThree_7 ζ q j * a (detFinThree_6 q j) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, detFinThree_7, detFinThree_6]

theorem iIdentity_28 : ∀ (q : Fin 3 × Bool) (i : Fin 4), ∃ j, detFinThree_6 q j = i := by
  decide

theorem oneIdentity_205 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (pow_lt_one₀ zero_le h1 (by norm_num)).ne
  · exact h1
  · exact absurd h (one_lt_pow₀ h1 (by norm_num)).ne'

theorem unfoldOneIdentityEq_2 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) (j : Fin 4) :
    w (subMemSubmodule a ζ q j) = w (a (detFinThree_6 q j)) := by
  have hc : w (detFinThree_7 ζ q j) = 1 := by
    unfold detFinThree_7; split_ifs
    · exact oneIdentity_205 w hζ
    · exact w.map_one
  rw [mulIdentity_1476, w.map_mul, hc, one_mul]
end submoduleInProof_397
end Arithmetic.FourTermEighthPowers
end
end

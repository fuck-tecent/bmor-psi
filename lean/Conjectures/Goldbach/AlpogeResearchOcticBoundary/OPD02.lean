import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD01

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.FiniteTypeSubalgebra -/
section
noncomputable section
namespace Arithmetic.FourTermEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField
namespace finiteTypeSubalgebra
namespace LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2

theorem algebraMapLtPow (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (_hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (subMemSubmodule a (algebraMap K F z) q) k - scaledDifferentialMinor D S.δ0 a 0) < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3) :
    ∀ s k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (subMemSubmodule a (algebraMap K F z) (2, s)) k - (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * (coordinateWronskian D a 1 3 / (a 1 * a 3)))) <
      maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
  have hζ1 : S.finsuppStrictBound (algebraMap K F z) = 1 := algebraMapEqOne_31 _ z hz
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hDz : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have h2 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr (by norm_num)
  have h80 : (8 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 8]
    exact (map_ne_zero _).mpr (by norm_num)
  have ha0 := hs.ne 0
  have ha1Impl := hs.ne 1
  have ha2Impl := hs.ne 2
  have ha3Impl := hs.ne 3
  have hSqrtEqMulNonneg_3 : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by rw [← hSqrtEqMulNonneg_3 0]; simpa using ha0
  have hNLeP : 0 < maxCoordinateValuation S.finsuppStrictBound a := zero_lt_iff.mpr hN
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := by
    intro i j
    rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    have h := hplImpl 0 1
    rw [h0, zero_mul] at h
    exact hs.atTopAlgebraMap 0 1 (by decide) (by simpa using le_antisymm h zero_le)
  set E := maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 with hBallIdentity_2
  have hE : E ≠ 0 := mul_ne_zero hep (pow_ne_zero 3 hN)
  have hMaxEqBy : 0 < E := zero_lt_iff.mpr hE
  have hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a := by
    have h := ht.2.1
    unfold xi2 at h
    rw [dite_eq_right ho.1, dite_eq_right (fun ⟨q, hq⟩ => hA q hq), hB] at h
    have h' := le_trans (pow_le_pow_left' (le_max_right (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a)) 4) h.le
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h'
  have hmi : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a k) ≤ E := by
    intro k
    have h1 : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a k ≤ maxWronskianRatio D S.finsuppStrictBound a :=
      le_trans (Finset.le_sup (f := scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a) (Finset.mem_univ k)) hjm
    rw [scaledMinorValuationRatio, div_le_iff₀ (pow_pos hNLeP 3)] at h1
    exact h1
  have hM0Impl : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a k - scaledDifferentialMinor D S.δ0 a 0) < E := by
    intro k
    simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3] using hM (0, false) (by decide) k
  have hAlgebraMapEqHz : S.finsuppStrictBound (algebraMap K F z - 1) < 1 := subLtOne_14 S.finsuppStrictBound h2 hz' hζ1
  have hAlgebraMapIdentity_275 : S.finsuppStrictBound (4 * S.δ0 (algebraMap K F z) - 1) < 1 :=
    mulLtOne_28 arithmeticAllDegreesForm (K := K) S.finsuppStrictBound S.δ0 h2 S.subgroupEquivIdentity memComplSingletonIff _ hz' hζ1 hAlgebraMapEqHz
  have hr : ∀ i, S.finsuppStrictBound (a i / a 0 - 1) < 1 := fun i =>
    subLtOne_27 S.finsuppStrictBound ha0 (by rw [hSqrtEqMulNonneg_3 0]; exact hO i 0)
  have hNN : ∀ x : Γ, x ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 → maxCoordinateValuation S.finsuppStrictBound a * x ≤ E := by
    intro x hx
    calc maxCoordinateValuation S.finsuppStrictBound a * x ≤ maxCoordinateValuation S.finsuppStrictBound a * (maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2) := mul_le_mul' le_rfl hx
      _ = E := by rw [hBallIdentity_2, mul_left_comm, ← pow_succ']
  have hDle : ∀ i j l, S.finsuppStrictBound (a i * coordinateWronskian D a j l) ≤ E := by
    intro i j l
    rw [map_mul, hSqrtEqMulNonneg_3]
    exact hNN _ (hplImpl j l)
  set T := a 0 ^ 3 * (coordinateWronskian D a 1 3 / (a 1 * a 3)) with hT
  have hTleImpl : S.finsuppStrictBound T ≤ E := by
    rw [hT, map_mul, map_pow, map_div₀, map_mul]
    simp only [hSqrtEqMulNonneg_3]
    have h1 : S.finsuppStrictBound (coordinateWronskian D a 1 3) / (maxCoordinateValuation S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a) ≤ maxWronskianRatio D S.finsuppStrictBound a := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hN hN)), ← sq]
      exact hplImpl 1 3
    rw [hBallIdentity_2, mul_comm (maxWronskianRatio D S.finsuppStrictBound a)]
    exact mul_le_mul' le_rfl h1
  have hMulEqBy_86 : ∀ i, S.finsuppStrictBound (a i * coordinateWronskian D a 1 3 - T) < E := by
    intro i
    have e : a i * coordinateWronskian D a 1 3 = (a i / a 0 * (a 1 / a 0 * (a 3 / a 0))) * T := by
      rw [hT]; field_simp
    rw [e]
    exact mulLtE_4 S.finsuppStrictBound
      (mulLtOne_7 S.finsuppStrictBound (hr i) (mulLtOne_7 S.finsuppStrictBound (hr 1) (hr 3)))
      hTleImpl hE
  have hSd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h' : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
        a 2 ^ 7 * D (a 2)) = 0 := by
      norm_num at h
      linear_combination h
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' h80
    · exact h''
  have hW : a 0 ^ 7 * a 1 * a 3 * coordinateWronskian D a 0 2 - a 0 ^ 8 * a 2 * coordinateWronskian D a 1 3 =
      (a 1 ^ 8 - a 0 ^ 8) * (a 2 * coordinateWronskian D a 1 3) - (a 0 ^ 8 - a 2 ^ 8) * (a 1 * coordinateWronskian D a 2 3) := by
    simp only [coordinateWronskian]
    linear_combination (-(a 1 * a 2 * a 3)) * hSd + (a 1 * a 2 * D (a 3)) * hs.eq
  have h8Impl : ∀ i, S.finsuppStrictBound (a i ^ 8 - a 0 ^ 8) < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
    intro i
    have e : a i ^ 8 = (a i / a 0) ^ 8 * a 0 ^ 8 := by field_simp
    rw [e]
    exact mulLtE_4 S.finsuppStrictBound (powLtOne_6 S.finsuppStrictBound (hr i) 8)
      (le_of_eq (by rw [map_pow, hSqrtEqMulNonneg_3])) (pow_ne_zero 8 hN)
  have hsizeInProof_2 : S.finsuppStrictBound (a 0 ^ 7 * a 1 * a 3 * coordinateWronskian D a 0 2 - a 0 ^ 8 * a 2 * coordinateWronskian D a 1 3) <
      maxCoordinateValuation S.finsuppStrictBound a ^ 8 * E := by
    rw [hW]
    refine S.finsuppStrictBound.map_sub_lt ?_ ?_
    · rw [map_mul]; exact mulStrictBound_12 (h8Impl 1) (hDle 2 1 3) hMaxEqBy
    · rw [map_mul, Valuation.map_sub_swap]
      exact mulStrictBound_12 (h8Impl 2) (hDle 1 2 3) hMaxEqBy
  have hMulEqBy_205 : ∀ i, S.finsuppStrictBound (a i * coordinateWronskian D a 0 2 - T) < E := by
    intro i
    have e : a i * coordinateWronskian D a 0 2 - T =
        a i * (a 0 ^ 7 * a 1 * a 3 * coordinateWronskian D a 0 2 - a 0 ^ 8 * a 2 * coordinateWronskian D a 1 3) /
          (a 0 ^ 7 * a 1 * a 3) + ((a i / a 0 * (a 2 / a 0)) * T - T) := by
      rw [hT]; field_simp; ring
    rw [e]
    refine S.finsuppStrictBound.map_add_lt ?_ (mulLtE_4 S.finsuppStrictBound
      (mulLtOne_7 S.finsuppStrictBound (hr i) (hr 2)) hTleImpl hE)
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow]
    simp only [hSqrtEqMulNonneg_3]
    rw [div_lt_iff₀ (zero_lt_iff.mpr (by simp [hN]))]
    calc maxCoordinateValuation S.finsuppStrictBound a * S.finsuppStrictBound (a 0 ^ 7 * a 1 * a 3 * coordinateWronskian D a 0 2 - a 0 ^ 8 * a 2 * coordinateWronskian D a 1 3)
        < maxCoordinateValuation S.finsuppStrictBound a * (maxCoordinateValuation S.finsuppStrictBound a ^ 8 * E) := mul_lt_mul_of_pos_left hsizeInProof_2 hNLeP
      _ = E * (maxCoordinateValuation S.finsuppStrictBound a ^ 7 * maxCoordinateValuation S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have depGt_2 : ∀ i j l, S.finsuppStrictBound ((S.δ0 (algebraMap K F z * a i) - algebraMap K F z * S.δ0 (a i) -
      a i * S.δ0 (algebraMap K F z)) * coordinateWronskian D a j l) ≤ S.finsuppStrictBound 2 * E := by
    intro i j l
    have h := S.subgroupEquivIdentity.mul (algebraMap K F z) (a i)
    simp only [Nat.cast_ofNat] at h
    rw [hζ1, one_mul, hSqrtEqMulNonneg_3] at h
    rw [map_mul, hBallIdentity_2]
    calc _ ≤ S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a * (maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2) := mul_le_mul' h (hplImpl j l)
      _ = S.finsuppStrictBound 2 * (maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hLeTransIdentity_84 : S.finsuppStrictBound (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' h2.le h2.le
  have matroidInProof_2 : ∀ x : F, S.finsuppStrictBound x ≤ S.finsuppStrictBound 2 * E →
      S.finsuppStrictBound (4 * x) < E ∧ S.finsuppStrictBound (4 * algebraMap K F z * x) < E := by
    intro x hx
    have hx' : S.finsuppStrictBound x < E :=
      lt_of_le_of_lt hx (by simpa using mul_lt_mul_of_pos_right h2 hMaxEqBy)
    constructor
    · rw [map_mul]; exact lt_of_le_of_lt ((mul_le_mul' hLeTransIdentity_84 le_rfl).trans_eq (one_mul _)) hx'
    · rw [map_mul, map_mul, hζ1, mul_one]
      exact lt_of_le_of_lt ((mul_le_mul' hLeTransIdentity_84 le_rfl).trans_eq (one_mul _)) hx'
  have hc1 : S.finsuppStrictBound (-algebraMap K F z - 1) < 1 := subLtOne_21 S.finsuppStrictBound h2 hAlgebraMapEqHz
  have hc2Impl : S.finsuppStrictBound (-algebraMap K F z ^ 2 - 1) < 1 :=
    subLtOne_21 S.finsuppStrictBound h2 (powLtOne_6 S.finsuppStrictBound hAlgebraMapEqHz 2)
  have hkeyImpl : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (evalEqZero_3 (algebraMap K F z) 2 a) k -
      (scaledDifferentialMinor D S.δ0 a 0 + T)) < E := by
    intro k
    fin_cases k
    · refine addLtE S.finsuppStrictBound hE _ _ _ _ _ _ _ _
        (powIdentity_822 D S.δ0 a _ hDz) hc2Impl ?_ (hmi 0) (hM0Impl 0) (hDle 2 1 3)
        (hMulEqBy_86 2) (matroidInProof_2 _ (S.finsuppStrictBound.map_add_le (depGt_2 1 3 2) (depGt_2 3 2 1))).2
      rw [show -4 * algebraMap K F z * S.δ0 (algebraMap K F z) =
        -(algebraMap K F z * (4 * S.δ0 (algebraMap K F z))) by ring]
      exact subLtOne_21 S.finsuppStrictBound h2 (mulLtOne_7 S.finsuppStrictBound hAlgebraMapEqHz hAlgebraMapIdentity_275)
    · exact addLtE S.finsuppStrictBound hE _ _ _ _ _ _ _ _
        (addIdentity_1141 D S.δ0 a _ hDz) hc1 hAlgebraMapIdentity_275 (hmi 3) (hM0Impl 3) (hDle 1 0 2)
        (hMulEqBy_205 1) (matroidInProof_2 _ (depGt_2 1 0 2)).1
    · refine addLtE S.finsuppStrictBound hE _ _ _ _ _ _ _ _
        (powIdentity_655 D S.δ0 a _ hDz) hc2Impl ?_ (hmi 2) (hM0Impl 2) (hDle 0 1 3)
        (hMulEqBy_86 0) (matroidInProof_2 _ (S.finsuppStrictBound.map_add_le (depGt_2 1 0 3) (depGt_2 3 1 0))).2
      rw [show 4 * algebraMap K F z * S.δ0 (algebraMap K F z) =
        algebraMap K F z * (4 * S.δ0 (algebraMap K F z)) by ring]
      exact mulLtOne_7 S.finsuppStrictBound hAlgebraMapEqHz hAlgebraMapIdentity_275
    · refine addLtE S.finsuppStrictBound hE _ _ _ _ _ _ _ _
        (addIdentity_658 D S.δ0 a _ hDz) hc1 ?_ (hmi 1) (hM0Impl 1) (hDle 3 0 2)
        (hMulEqBy_205 3) (matroidInProof_2 _ (depGt_2 3 2 0)).1
      rw [show -4 * S.δ0 (algebraMap K F z) = -(4 * S.δ0 (algebraMap K F z)) by ring]
      exact subLtOne_21 S.finsuppStrictBound h2 hAlgebraMapIdentity_275
  intro s k
  cases s
  · have hc : subMemSubmodule a (algebraMap K F z) (2, false) = evalEqZero_3 (algebraMap K F z) 2 a := by
      simp [subMemSubmodule, resultantIffRoots]
    rw [hc]
    exact hkeyImpl k
  · have hc : subMemSubmodule a (algebraMap K F z) (2, true) = existsFrameFlat (evalEqZero_3 (algebraMap K F z) 2 a) := by
      simp [subMemSubmodule, resultantIffRoots]
    rw [hc, addIdentity_677]
    exact hkeyImpl (k + 2)

theorem mulLtY {x Y e : Γ} (hx : x ≤ Y) (he : e < 1) (hY : Y ≠ 0) :
    x * e < Y := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; exact zero_lt_iff.mpr hY
  calc x * e < x * 1 := mul_lt_mul_of_pos_left he (zero_lt_iff.mpr h0)
    _ = x := mul_one x
    _ ≤ Y := hx

theorem powLtOne_26 {F : Type} [Field F] (w : Valuation F Γ) (B : F)
    (hB1 : w B = 1) (h : w (B - 1) < 1) (n : ℕ) : w (B ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show B ^ (n + 1) - 1 = B * (B ^ n - 1) + (B - 1) by ring]
    apply Valuation.map_add_lt _ _ h
    rw [map_mul, hB1, one_mul]
    exact ih

theorem mulLtOne_21 {x y : Γ} (hx : x < 1) (hy : y ≤ 1) : x * y < 1 :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (by rwa [mul_one])

theorem addIdentity_1078 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    scaledDifferentialMinor D δ b 0 = 4 * (b 1 * (D (b 2) * δ (b 3) - δ (b 2) * D (b 3)) -
      D (b 1) * (b 2 * δ (b 3) - δ (b 2) * b 3) + δ (b 1) * (b 2 * D (b 3) - D (b 2) * b 3)) := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove]
  left
  ring


theorem powStrictBound_99 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hNeInProof : ∀ i, b i ≠ 0) (hbe : b 0 ^ 8 ≠ b 1 ^ 8) (hvImpl : ∀ i, w (b i) = maxCoordinateValuation w b)
    (hB : w (b 2 / b 3 - 1) < 1) (hep : maxWronskianRatio D w b ≠ 0) :
    w (equivPermLam_2 D δ b + coordinateWronskian D b 1 3 / (b 1 * b 3) * (scaledDifferentialMinor D δ b 0 / (b 1 * b 2 * b 3)) *
      (b 2 ^ 8 / (b 1 ^ 4 * b 3 ^ 4))) < maxWronskianRatio D w b ^ 2 := by
  have h1 := hNeInProof 1
  have h2' := hNeInProof 2
  have h3 := hNeInProof 3
  have ofMulPow_2 : (2 : F) ≠ 0 := fun h =>
    two_ne_zero (α := K) ((algebraMap K F).injective (by rw [map_ofNat, map_zero]; exact h))
  have hPowEqLtOfLeOfNe : eighthPowerDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold eighthPowerDifference; linear_combination heq
  have hg : eighthPowerDifference b / b 3 ^ 8 = (b 2 / b 3) ^ 8 - 1 := by
    rw [div_pow, div_sub_one (pow_ne_zero _ h3), hPowEqLtOfLeOfNe]
  have hgne : b 2 ^ 8 - b 3 ^ 8 ≠ 0 := by
    rw [← hPowEqLtOfLeOfNe]; unfold eighthPowerDifference; exact sub_ne_zero.mpr hbe
  have hPowDistinct_20 : (b 2 / b 3) ^ 8 - 1 ≠ 0 := by
    rw [← hg, hPowEqLtOfLeOfNe]; exact div_ne_zero hgne (pow_ne_zero _ h3)
  have key : equivPermLam_2 D δ b + coordinateWronskian D b 1 3 / (b 1 * b 3) * (scaledDifferentialMinor D δ b 0 / (b 1 * b 2 * b 3)) *
      (b 2 ^ 8 / (b 1 ^ 4 * b 3 ^ 4)) =
      (coordinateWronskian D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 *
               (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
                 ((b 2 / b 3) ^ 4 - 1)) +
        (coordinateWronskian D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 * ((b 2 / b 3) ^ 4 - 1) +
        (coordinateWronskian D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 *
          (-(4 * (b 2 / b 3) ^ 8 *
            ((δ (b 2) - b 2 / b 3 * δ (b 3) - b 3 * δ (b 2 / b 3)) / b 2))) +
        coordinateWronskian D b 1 3 / (b 1 * b 3) * (coordinateWronskian D b 2 3 / (b 2 * b 3)) * (b 2 / b 3) ^ 8 /
            (b 1 / b 3) ^ 4 *
          (4 * ((δ (b 1) - b 1 / b 3 * δ (b 3) - b 3 * δ (b 1 / b 3)) / b 1)) := by
    rw [addIdentity_1078]
    unfold equivPermLam_2 symbol lam
    rw [hg, hPowEqLtOfLeOfNe]
    simp only [coordinateWronskian, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow,
      Derivation.leibniz_div, smul_eq_mul, nsmul_eq_mul, sub_zero,
      show (8 : ℕ) - 1 = 7 from rfl, Nat.cast_ofNat]
    generalize δ ((b 2 / b 3) ^ 8 - 1) = dg
    generalize δ (b 2 / b 3) = dBImpl
    generalize δ (b 1 / b 3) = detIsHomogeneous
    field_simp
    ring
  rw [key]
  have ht0Impl : maxCoordinateValuation w b ≠ 0 := by rw [← hvImpl 0]; simpa using hNeInProof 0
  have hh : w (b 1 / b 3) = 1 := by rw [map_div₀, hvImpl, hvImpl, div_self ht0Impl]
  have hOneBound_30 : w (b 2 / b 3) = 1 := by rw [map_div₀, hvImpl, hvImpl, div_self ht0Impl]
  have hplImpl : ∀ i j : Fin 4, w (coordinateWronskian D b i j / (b i * b j)) ≤ maxWronskianRatio D w b := by
    intro i j
    rw [map_div₀, map_mul, hvImpl, hvImpl, ← pow_two, maxWronskianRatio, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (i, j))) le_rfl
  have hA := hplImpl 1 3
  have hC := hplImpl 2 3
  have w2Impl : w (2 : F) < 1 := h2
  have submoduleInProof_20 : w (4 : F) < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mulLtOne_21 w2Impl (le_of_lt w2Impl)
  have hmul : ∀ g h : F, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h
    have := hap.mul g h
    simpa using this
  have he : ∀ i : Fin 4, w ((δ (b i) - b i / b 3 * δ (b 3) - b 3 * δ (b i / b 3)) / b i) ≤ w 2 := by
    intro i
    have hm := hmul (b i / b 3) (b 3)
    rw [div_mul_cancel₀ _ h3, map_div₀, hvImpl i, hvImpl 3, div_self ht0Impl, one_mul] at hm
    rw [map_div₀, hvImpl i, div_eq_mul_inv]
    calc w (δ (b i) - b i / b 3 * δ (b 3) - b 3 * δ (b i / b 3)) * (maxCoordinateValuation w b)⁻¹
        ≤ w 2 * maxCoordinateValuation w b * (maxCoordinateValuation w b)⁻¹ := mul_le_mul' hm le_rfl
      _ = w 2 := mul_inv_cancel_right₀ ht0Impl _
  have hPowEqPowPos_14 : maxWronskianRatio D w b ^ 2 ≠ 0 := pow_ne_zero 2 hep
  have hP1 : w ((coordinateWronskian D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4) ≤ maxWronskianRatio D w b ^ 2 := by
    rw [map_div₀, map_pow, map_pow, hh, one_pow, div_one]
    exact pow_le_pow_left' hA 2
  have hP2 : w (coordinateWronskian D b 1 3 / (b 1 * b 3) * (coordinateWronskian D b 2 3 / (b 2 * b 3)) * (b 2 / b 3) ^ 8 /
      (b 1 / b 3) ^ 4) ≤ maxWronskianRatio D w b ^ 2 := by
    rw [map_div₀, map_mul, map_mul, map_pow, map_pow, hh, hOneBound_30, one_pow, one_pow, div_one,
      mul_one, pow_two]
    exact mul_le_mul' hA hC
  have hR := (arithmeticAllDegreesForm K F w δ h2 hap).2 (b 2 / b 3) hB
  have hR1 : w (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
      ((b 2 / b 3) ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt submoduleInProof_20 ?_))
    · rw [map_mul]
      refine mulLtOne_21 w2Impl (le_trans (Valuation.map_sub _ _ _) ?_)
      rw [map_pow, hOneBound_30, one_pow, map_one, max_self]
    · exact powLtOne_26 w _ hOneBound_30 hB 8
  have hPowBound_80 : w (-(4 * (b 2 / b 3) ^ 8 *
      ((δ (b 2) - b 2 / b 3 * δ (b 3) - b 3 * δ (b 2 / b 3)) / b 2))) < 1 := by
    rw [Valuation.map_neg, map_mul, map_mul, map_pow, hOneBound_30, one_pow, mul_one]
    exact mulLtOne_21 submoduleInProof_20 (le_trans (he 2) (le_of_lt w2Impl))
  have hMapSubLeIdentity : w (4 * ((δ (b 1) - b 1 / b 3 * δ (b 3) - b 3 * δ (b 1 / b 3)) / b 1)) < 1 := by
    rw [map_mul]
    exact mulLtOne_21 submoduleInProof_20 (le_trans (he 1) (le_of_lt w2Impl))
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_
  · rw [map_mul]; exact mulLtY hP1 hR1 hPowEqPowPos_14
  · rw [map_mul]
    exact mulLtY hP1 (powLtOne_26 w _ hOneBound_30 hB 4) hPowEqPowPos_14
  · rw [map_mul]; exact mulLtY hP1 hPowBound_80 hPowEqPowPos_14
  · rw [map_mul]; exact mulLtY hP2 hMapSubLeIdentity hPowEqPowPos_14

theorem powBoundInProof_1085 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (hn : maxCoordinateValuation v b ≠ 0)
    (i j : Fin 4) : v (coordinateWronskian D b i j) ≤ maxWronskianRatio D v b * maxCoordinateValuation v b ^ 2 := by
  rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (i, j))

theorem subEqSuccAbove_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (k : Fin 4) :
    deletedCoordinateMinor D b (δ ∘ b) k - deletedCoordinateMinor D b (δ' ∘ b) k =
      (δ (b (k.succAbove 0)) - δ' (b (k.succAbove 0)) - φ * D (b (k.succAbove 0))) *
          coordinateWronskian D b (k.succAbove 1) (k.succAbove 2) -
        (δ (b (k.succAbove 1)) - δ' (b (k.succAbove 1)) - φ * D (b (k.succAbove 1))) *
          coordinateWronskian D b (k.succAbove 0) (k.succAbove 2) +
        (δ (b (k.succAbove 2)) - δ' (b (k.succAbove 2)) - φ * D (b (k.succAbove 2))) *
          coordinateWronskian D b (k.succAbove 0) (k.succAbove 1) := by
  simp [deletedCoordinateMinor, Matrix.det_fin_three, coordinateWronskian]
  ring

theorem powIdentity_1141 {F : Type} [Field F] (B l b1Impl b3Impl x1 x2Impl y1Impl y2 φ instLogDetMax memPowIdealOfVarsIff : F)
    (hB : B ≠ 0) (h1 : b1Impl ≠ 0) (h3 : b3Impl ≠ 0) (h2 : (2 : F) ≠ 0) :
    B * l * ((x1 * memPowIdealOfVarsIff - y1Impl * instLogDetMax) / (B / b3Impl ^ 8 * (b1Impl / b3Impl))) / (2 * b1Impl ^ 4 * b3Impl ^ 4) -
      B * l * ((x2Impl * memPowIdealOfVarsIff - y2 * instLogDetMax) / (B / b3Impl ^ 8 * (b1Impl / b3Impl))) / (2 * b1Impl ^ 4 * b3Impl ^ 4) =
      l * ((x1 - x2Impl - φ * instLogDetMax) * memPowIdealOfVarsIff - (y1Impl - y2 - φ * memPowIdealOfVarsIff) * instLogDetMax) * b3Impl ^ 5 / (2 * b1Impl ^ 5) := by
  field_simp
  ring

theorem powIdentity_792 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    D (b 1 / b 3) = coordinateWronskian D b 3 1 / b 3 ^ 2 := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul, coordinateWronskian]
  field_simp

theorem equivPermEqPow {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    D (eighthPowerDifference b / b 3 ^ 8) = 8 * (b 0 ^ 7 * coordinateWronskian D b 3 0 - b 1 ^ 7 * coordinateWronskian D b 3 1) / b 3 ^ 9 := by
  rw [Derivation.leibniz_div]
  simp [eighthPowerDifference, Derivation.leibniz_pow, coordinateWronskian]
  field_simp
  ring

theorem mulStrictBound_44 {F : Type} [Field F] (v : Valuation F Γ) (hDLeG logInProof_5 instLogDetMax memPowIdealOfVarsIff : F)
    (t e subDep_3 subgroupNormSq : Γ) (ht : 0 < t) (he : 0 < e) (hG : v hDLeG ≤ t * subgroupNormSq) (hH : v logInProof_5 ≤ t)
    (isIntegralInProof_187 : v memPowIdealOfVarsIff ≤ e) (hDLeCard : v instLogDetMax ≤ subDep_3 * e) (hDerivativeIdentity_2 : subgroupNormSq < 1) (hSubDepLtOne : subDep_3 < 1) :
    v (hDLeG * memPowIdealOfVarsIff - logInProof_5 * instLogDetMax) < t * e := by
  have hte : 0 < t * e := mul_pos ht he
  apply lt_of_le_of_lt (Valuation.map_sub _ _ _)
  rw [map_mul, map_mul]
  apply max_lt
  · calc v hDLeG * v memPowIdealOfVarsIff ≤ t * subgroupNormSq * e := mul_le_mul' hG isIntegralInProof_187
      _ = subgroupNormSq * (t * e) := by rw [mul_comm t subgroupNormSq, mul_assoc]
      _ < t * e := mul_lt_of_lt_one_left hte hDerivativeIdentity_2
  · calc v logInProof_5 * v instLogDetMax ≤ t * (subDep_3 * e) := mul_le_mul' hH hDLeCard
      _ = subDep_3 * (t * e) := by rw [mul_left_comm]
      _ < t * e := mul_lt_of_lt_one_left hte hSubDepLtOne

theorem powStrictBound_122 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) (hNeInProof : ∀ i, b i ≠ 0)
    (hvImpl : ∀ i, S.finsuppStrictBound (b i) = maxCoordinateValuation S.finsuppStrictBound b) (hep : maxWronskianRatio D S.finsuppStrictBound b ≠ 0) (hnb : eighthPowerGapRatio S.finsuppStrictBound b < 1) :
    (∀ k, S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) b k - scaledDifferentialMinor D S.δ0 b k) < maxWronskianRatio D S.finsuppStrictBound b * maxCoordinateValuation S.finsuppStrictBound b ^ 3) ∧
    S.finsuppStrictBound (equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b) < maxWronskianRatio D S.finsuppStrictBound b ^ 2 := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hE : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g
    rwa [Nat.cast_ofNat] at this
  have h2 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have hn : maxCoordinateValuation S.finsuppStrictBound b ≠ 0 := by rw [← hvImpl 0]; simpa using hNeInProof 0
  have hnpos : 0 < maxCoordinateValuation S.finsuppStrictBound b := zero_lt_iff.mpr hn
  have hZeroLtIffIdentity_13 : 0 < maxWronskianRatio D S.finsuppStrictBound b := zero_lt_iff.mpr hep
  have hplImpl := powBoundInProof_1085 D S.finsuppStrictBound b hn
  constructor
  · intro k
    have e : scaledDifferentialMinor D (S.δ d) b k - scaledDifferentialMinor D S.δ0 b k =
        4 * (deletedCoordinateMinor D b (S.δ d ∘ b) k - deletedCoordinateMinor D b (S.δ0 ∘ b) k) := by
      simp only [scaledDifferentialMinor]; ring
    rw [e, subEqSuccAbove_2 D (S.δ d) S.δ0 φ b k, map_mul]
    have hM : ∀ i j l : Fin 4, S.finsuppStrictBound ((S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) * coordinateWronskian D b j l) ≤
        S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound b * (maxWronskianRatio D S.finsuppStrictBound b * maxCoordinateValuation S.finsuppStrictBound b ^ 2) := by
      intro i j l
      rw [map_mul]
      exact mul_le_mul' (by rw [← hvImpl i]; exact hE _) (hplImpl j l)
    have h4 : S.finsuppStrictBound (4 : F) = S.finsuppStrictBound 2 ^ 2 := by rw [← map_pow]; norm_num
    rw [h4]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (hM _ _ _) (hM _ _ _)) (hM _ _ _))) ?_
    have e2 : S.finsuppStrictBound 2 ^ 2 * (S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound b * (maxWronskianRatio D S.finsuppStrictBound b * maxCoordinateValuation S.finsuppStrictBound b ^ 2)) =
        S.finsuppStrictBound 2 ^ 3 * (maxWronskianRatio D S.finsuppStrictBound b * maxCoordinateValuation S.finsuppStrictBound b ^ 3) := by
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [e2]
    exact mul_lt_of_lt_one_left (mul_pos hZeroLtIffIdentity_13 (pow_pos hnpos 3))
      (pow_lt_one₀ zero_le h2 (by norm_num))
  · by_cases memComplSingletonIff : (2 : F) = 0
    · have z : equivPermLam_2 D (S.δ d) b = 0 ∧ equivPermLam_2 D S.δ0 b = 0 := by simp [equivPermLam_2, memComplSingletonIff]
      rw [z.1, z.2, sub_zero, map_zero]
      exact pow_pos hZeroLtIffIdentity_13 2
    by_cases hb0Impl : eighthPowerDifference b = 0
    · have z : equivPermLam_2 D (S.δ d) b = 0 ∧ equivPermLam_2 D S.δ0 b = 0 := by simp [equivPermLam_2, hb0Impl]
      rw [z.1, z.2, sub_zero, map_zero]
      exact pow_pos hZeroLtIffIdentity_13 2
    have h1 := hNeInProof 1
    have h3 := hNeInProof 3
    have key : equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b = _ :=
      powIdentity_1141 (eighthPowerDifference b) (lam D b) (b 1) (b 3) (S.δ d (eighthPowerDifference b / b 3 ^ 8))
        (S.δ0 (eighthPowerDifference b / b 3 ^ 8)) (S.δ d (b 1 / b 3)) (S.δ0 (b 1 / b 3)) φ
        (D (eighthPowerDifference b / b 3 ^ 8)) (D (b 1 / b 3)) hb0Impl h1 h3 memComplSingletonIff
    rw [key, map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, hvImpl 1, hvImpl 3,
      mul_div_mul_right _ _ (pow_ne_zero 5 hn)]
    have hLtOfLeOfNeIdentity_5 : 0 < S.finsuppStrictBound (2 : F) := zero_lt_iff.mpr (by simpa using memComplSingletonIff)
    rw [div_lt_iff₀ hLtOfLeOfNeIdentity_5]
    have hlam : S.finsuppStrictBound (lam D b) ≤ maxWronskianRatio D S.finsuppStrictBound b := by
      rw [lam, map_div₀, map_mul, hvImpl 1, hvImpl 3, div_le_iff₀ (mul_pos hnpos hnpos), ← sq]
      exact hplImpl 3 1
    have hH : S.finsuppStrictBound (b 1 / b 3) = 1 := by
      rw [map_div₀, hvImpl 1, hvImpl 3, div_self hn]
    have hG : S.finsuppStrictBound (eighthPowerDifference b / b 3 ^ 8) = eighthPowerGapRatio S.finsuppStrictBound b := by
      rw [map_div₀, map_pow, hvImpl 3, eighthPowerGapRatio]
    have isIntegralInProof_187 : S.finsuppStrictBound (D (b 1 / b 3)) ≤ maxWronskianRatio D S.finsuppStrictBound b := by
      rw [powIdentity_792 D b h3, map_div₀, map_pow, hvImpl 3,
        div_le_iff₀ (pow_pos hnpos 2)]
      exact hplImpl 3 1
    have h8Impl : S.finsuppStrictBound (8 : F) = S.finsuppStrictBound 2 ^ 3 := by rw [← map_pow]; norm_num
    have hDLeCard : S.finsuppStrictBound (D (eighthPowerDifference b / b 3 ^ 8)) ≤ S.finsuppStrictBound 2 ^ 3 * maxWronskianRatio D S.finsuppStrictBound b := by
      rw [equivPermEqPow D b h3, map_div₀, map_mul, h8Impl, map_pow, hvImpl 3, mul_div_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [div_le_iff₀ (pow_pos hnpos 9)]
      have hq : ∀ i j, S.finsuppStrictBound (b i ^ 7 * coordinateWronskian D b 3 j) ≤ maxWronskianRatio D S.finsuppStrictBound b * maxCoordinateValuation S.finsuppStrictBound b ^ 9 := by
        intro i j
        rw [map_mul, map_pow, hvImpl i]
        calc maxCoordinateValuation S.finsuppStrictBound b ^ 7 * S.finsuppStrictBound (coordinateWronskian D b 3 j) ≤ maxCoordinateValuation S.finsuppStrictBound b ^ 7 * (maxWronskianRatio D S.finsuppStrictBound b * maxCoordinateValuation S.finsuppStrictBound b ^ 2) :=
              mul_le_mul' le_rfl (hplImpl 3 j)
          _ = maxWronskianRatio D S.finsuppStrictBound b * maxCoordinateValuation S.finsuppStrictBound b ^ 9 := by
              rw [mul_left_comm, ← pow_add]
      exact Valuation.map_sub_le _ (hq 0 0) (hq 1 1)
    have hY := mulStrictBound_44 S.finsuppStrictBound
      (S.δ d (eighthPowerDifference b / b 3 ^ 8) - S.δ0 (eighthPowerDifference b / b 3 ^ 8) - φ * D (eighthPowerDifference b / b 3 ^ 8))
      (S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3))
      (D (eighthPowerDifference b / b 3 ^ 8)) (D (b 1 / b 3)) (S.finsuppStrictBound 2) (maxWronskianRatio D S.finsuppStrictBound b) (S.finsuppStrictBound 2 ^ 3)
      (eighthPowerGapRatio S.finsuppStrictBound b) hLtOfLeOfNeIdentity_5 hZeroLtIffIdentity_13 (by rw [← hG]; exact hE _)
      (by have := hE (b 1 / b 3); rwa [hH, mul_one] at this)
      isIntegralInProof_187 hDLeCard hnb (pow_lt_one₀ zero_le h2 (by norm_num))
    calc S.finsuppStrictBound (lam D b) * S.finsuppStrictBound _ ≤ maxWronskianRatio D S.finsuppStrictBound b * S.finsuppStrictBound _ := mul_le_mul' hlam le_rfl
      _ < maxWronskianRatio D S.finsuppStrictBound b * (S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound b) := mul_lt_mul_of_pos_left hY hZeroLtIffIdentity_13
      _ = maxWronskianRatio D S.finsuppStrictBound b ^ 2 * S.finsuppStrictBound 2 := by rw [sq]; ac_rfl

theorem yStrictBound_3 {x y c : Γ} (hc : c ≠ 0) (h : x < y * c) : x / c < y :=
  (div_lt_iff₀ (zero_lt_iff.mpr hc)).mpr h

theorem xLtY_16 {x y c : Γ} (h : c * x < c * y) : x < y := by
  refine lt_of_not_ge fun h' => absurd h (not_lt.mpr ?_)
  exact mul_le_mul' le_rfl h'

theorem tIdentityHA {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (n e : Γ)
    (hn : n ≠ 0) (hvImpl : ∀ i, w (b i) = n) (hbe : w (eighthPowerDifference b) < n ^ 8)
    (h01Impl : w (coordinateWronskian D b 0 1) < e * n ^ 2) (h23 : w (coordinateWronskian D b 2 3) < e * n ^ 2)
    (hm : ∀ k, w (scaledDifferentialMinor D δ b k) < e * n ^ 3) (hep : maxWronskianRatio D w b = e) : ToMultisetCondition D w δ b := by
  have hA : maxCoordinateValuation w b = n := tIdentity_26 w b n hvImpl
  have hA' : maxCoordinateValuation w (existsFrameFlat b) = n :=
    tIdentity_26 w _ n (fun i => by fin_cases i <;> simp [existsFrameFlat, hvImpl])
  have hem : firstPairValuationRatio w b = 1 := by
    unfold firstPairValuationRatio; rw [hvImpl, hvImpl, hA, max_self, div_self hn]
  have symbolInProof_4 : firstPairValuationRatio w (existsFrameFlat b) = 1 := by
    unfold firstPairValuationRatio; rw [hA']; simp [existsFrameFlat, hvImpl, div_self hn]
  unfold ToMultisetCondition
  rw [ite_eq_right (by rw [hem]; exact lt_irrefl _)]
  refine ⟨symbolInProof_4, ?_, ?_, ?_⟩
  · unfold eighthPowerGapRatio; rw [hA]
    exact yStrictBound_3 (pow_ne_zero _ hn) (by rwa [one_mul])
  · unfold pairedWronskianRatio; rw [hA, hep]
    exact yStrictBound_3 (pow_ne_zero _ hn) (max_lt h01Impl h23)
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (scaledMinorValuationRatio D w δ b)
    rw [hep]; unfold maxScaledMinorRatio; rw [hk]; unfold scaledMinorValuationRatio; rw [hA]
    exact yStrictBound_3 (pow_ne_zero _ hn) (hm k)


theorem mulIdentity_1517 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (_hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (_hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hN : S.finsuppStrictBound ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (coordinateWronskian D a 2 3 / (a 2 * a 3))) < maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (subMemSubmodule a (algebraMap K F z) q) k - scaledDifferentialMinor D S.δ0 a 0) < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3)
    (hM2 : ∀ s k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (subMemSubmodule a (algebraMap K F z) (2, s)) k - (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * (coordinateWronskian D a 1 3 / (a 1 * a 3)))) <
      maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3) :
    S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3)) - (coordinateWronskian D a 2 3 / (a 2 * a 3))) = maxWronskianRatio D S.finsuppStrictBound a := by
  have hNeInProof := hs.ne
  have hvImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  set n := maxCoordinateValuation S.finsuppStrictBound a with denInProof_13
  set e := maxWronskianRatio D S.finsuppStrictBound a with measurableEquivPiFinSuccAbove
  set ζ := algebraMap K F z with algebraMapInProof_208
  have hn : n ≠ 0 := by rw [← hvImpl 0]; exact (Valuation.ne_zero_iff _).mpr (hNeInProof 0)
  have hnp : ∀ k : ℕ, 0 < n ^ k := fun k => zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hzu : S.finsuppStrictBound ζ = 1 := algebraMapEqOne_31 _ z hz
  have aevalMvPolynomial_21 : D ζ = 0 := D.map_algebraMap z
  have hZBound_5 : ζ ^ 8 = -1 := by rw [algebraMapInProof_208, ← map_pow, hz, map_neg, map_one]
  have h2 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have h8Impl : (8 : F) ≠ 0 := by
    have : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at this
  set l : Fin 4 → F := fun i => D (a i) / a i with computableGt_294
  have hplImpl : ∀ i j, coordinateWronskian D a i j = (l j - l i) * (a i * a j) := by
    intro i j; simp only [computableGt_294, coordinateWronskian]; field_simp [hNeInProof i, hNeInProof j]
  have hX : ∀ i j, coordinateWronskian D a i j / (a i * a j) = l j - l i := by
    intro i j; rw [hplImpl, mul_div_cancel_right₀ _ (mul_ne_zero (hNeInProof i) (hNeInProof j))]
  have hPowIdentity_499 : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) = S.finsuppStrictBound (l j - l i) * n ^ 2 := by
    intro i j; rw [hplImpl, map_mul, map_mul, hvImpl, hvImpl, ← pow_two]
  have hle : ∀ i j, S.finsuppStrictBound (l j - l i) ≤ e := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
    have h' : S.finsuppStrictBound (coordinateWronskian D a i j) / n ^ 2 ≤ e := by
      rw [measurableEquivPiFinSuccAbove, maxWronskianRatio]; exact (div_le_div_iff_of_pos_right (hnp 2)).mpr h
    rw [hPowIdentity_499, mul_div_cancel_right₀ _ (pow_ne_zero _ hn)] at h'
    exact h'
  have hu : ∀ i, S.finsuppStrictBound (a i ^ 8) = n ^ 8 := fun i => by rw [map_pow, hvImpl]
  have hdiff : ∀ i j, S.finsuppStrictBound (a i ^ 8 - a j ^ 8) < n ^ 8 := by
    intro i j
    rw [← geom_sum₂_mul, map_mul]
    have hg : S.finsuppStrictBound (∑ k ∈ Finset.range 8, a i ^ k * a j ^ (8 - 1 - k)) ≤ n ^ 7 := by
      apply Valuation.map_sum_le
      intro k hk
      rw [Finset.mem_range] at hk
      rw [map_mul, map_pow, map_pow, hvImpl, hvImpl, ← pow_add, show k + (8 - 1 - k) = 7 by omega]
    calc _ ≤ n ^ 7 * S.finsuppStrictBound (a i - a j) := mul_le_mul' hg le_rfl
      _ < n ^ 7 * n := mul_lt_mul_of_pos_left (hO i j) (hnp 7)
      _ = n ^ 8 := by rw [← pow_succ]
  have hsum : ∀ i j, S.finsuppStrictBound (a i ^ 8 + a j ^ 8) < n ^ 8 := by
    intro i j
    rw [show a i ^ 8 + a j ^ 8 = 2 * a i ^ 8 - (a i ^ 8 - a j ^ 8) by ring]
    refine Valuation.map_sub_lt _ ?_ (hdiff i j)
    rw [map_mul, hu]
    calc S.finsuppStrictBound 2 * n ^ 8 < 1 * n ^ 8 := mul_lt_mul_of_pos_right h2 (hnp 8)
      _ = n ^ 8 := one_mul _
  have hd : a 0 ^ 8 * l 0 + a 3 ^ 8 * l 3 = a 1 ^ 8 * l 1 + a 2 ^ 8 * l 2 := by
    have h := congrArg D hs.eq
    simp [Derivation.leibniz_pow] at h
    have hl' : ∀ i, a i ^ 8 * l i = a i ^ 7 * D (a i) := by
      intro i; simp only [computableGt_294]; field_simp [hNeInProof i]
    rw [hl', hl', hl', hl']
    apply mul_left_cancel₀ h8Impl
    linear_combination h
  have R1Impl : a 0 ^ 8 * (l 1 - l 0) =
      a 2 ^ 8 * (l 3 - l 2) - (a 0 ^ 8 - a 1 ^ 8) * (l 3 - l 1) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have R2Impl : a 0 ^ 8 * (l 2 - l 0) =
      a 1 ^ 8 * (l 3 - l 1) - (a 0 ^ 8 - a 2 ^ 8) * (l 3 - l 2) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have SubmoduleEvalCondition : a 0 ^ 8 * (l 3 - l 0) =
      a 2 ^ 8 * (l 1 - l 2) + (a 1 ^ 8 + a 2 ^ 8) * (l 3 - l 1) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have hcan : ∀ x : F, S.finsuppStrictBound (a 0 ^ 8 * x) < n ^ 8 * e → S.finsuppStrictBound x < e := by
    intro x h; rw [map_mul, hu] at h; exact xLtY_16 h
  rw [hX, hX] at hN ⊢
  rw [show l 3 - l 1 - (l 3 - l 2) = l 2 - l 1 by ring]
  simp only [hX] at hM2
  have hmi : ∀ x : F, S.finsuppStrictBound (x / a 0 ^ 3) < e → S.finsuppStrictBound x < e * n ^ 3 := by
    intro x h
    rw [show x = x / a 0 ^ 3 * a 0 ^ 3 by field_simp [hNeInProof 0], map_mul, map_pow, hvImpl]
    exact mul_lt_mul_of_pos_right h (hnp 3)
  have hPowStrictBound_4 : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) < e →
      ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (subMemSubmodule a ζ q) k) < e * n ^ 3 := by
    intro hNl q hq k
    rw [show scaledDifferentialMinor D S.δ0 (subMemSubmodule a ζ q) k =
      (scaledDifferentialMinor D S.δ0 (subMemSubmodule a ζ q) k - scaledDifferentialMinor D S.δ0 a 0) + scaledDifferentialMinor D S.δ0 a 0 by ring]
    exact Valuation.map_add_lt _ (hM q hq k) (hmi _ hNl)
  have hMulLtPow : S.finsuppStrictBound ((l 3 - l 1) * (l 3 - l 2)) < e ^ 2 →
      S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) < e := by
    intro hAC
    have h1 : S.finsuppStrictBound ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2) < e ^ 2 := by
      rw [show (scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 = ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 +
        (l 3 - l 1) * (l 3 - l 2)) - (l 3 - l 1) * (l 3 - l 2) by ring]
      exact Valuation.map_sub_lt _ hN hAC
    rw [map_pow] at h1
    exact lt_of_not_ge fun h => absurd h1 (not_lt.mpr (pow_le_pow_left' h 2))
  have hc0 : subMemSubmodule a ζ (0, false) = a := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  have hc1 : subMemSubmodule a ζ (1, false) = ![a 0, a 2, a 1, a 3] := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  have hc2Impl : subMemSubmodule a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  refine ⟨le_antisymm (hle 1 3) (not_lt.mp fun hA => ?_),
    le_antisymm (hle 2 3) (not_lt.mp fun hC => ?_),
    le_antisymm (hle 1 2) (not_lt.mp fun hAC => ?_)⟩
  ·
    have hLtOfLeOfLtIdentity_9 : 0 < e := lt_of_le_of_lt zero_le hA
    have hm := hPowStrictBound_4 (hMulLtPow (by
      rw [map_mul, pow_two]
      calc _ ≤ S.finsuppStrictBound (l 3 - l 1) * e := mul_le_mul' le_rfl (hle 2 3)
        _ < e * e := mul_lt_mul_of_pos_right hA hLtOfLeOfLtIdentity_9))
    have hSubEqBy_12 : S.finsuppStrictBound (l 2 - l 0) < e := by
      apply hcan; rw [R2Impl]
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left hA (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.finsuppStrictBound (a 0 ^ 8 - a 2 ^ 8) * e := mul_le_mul' le_rfl (hle 2 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hdiff 0 2) hLtOfLeOfLtIdentity_9
    refine ho.1 ⟨(1, false), tIdentityHA D S.finsuppStrictBound S.δ0 _ n e hn ?_ ?_ ?_ ?_
      (hm (1, false) (by decide)) (algebraMapIdentity_591 D S.finsuppStrictBound a z hzu (1, false)).2⟩
    · rw [hc1]; intro i; fin_cases i <;> simp [hvImpl]
    · rw [hc1]; simpa [eighthPowerDifference] using hdiff 0 2
    · rw [hc1, show coordinateWronskian D ![a 0, a 2, a 1, a 3] 0 1 = coordinateWronskian D a 0 2 by simp [coordinateWronskian], hPowIdentity_499]
      exact mul_lt_mul_of_pos_right hSubEqBy_12 (hnp 2)
    · rw [hc1, show coordinateWronskian D ![a 0, a 2, a 1, a 3] 2 3 = coordinateWronskian D a 1 3 by simp [coordinateWronskian], hPowIdentity_499]
      exact mul_lt_mul_of_pos_right hA (hnp 2)
  ·
    have hLtOfLeOfLtIdentity_9 : 0 < e := lt_of_le_of_lt zero_le hC
    have hm := hPowStrictBound_4 (hMulLtPow (by
      rw [map_mul, pow_two]
      calc _ ≤ e * S.finsuppStrictBound (l 3 - l 2) := mul_le_mul' (hle 1 3) le_rfl
        _ < e * e := mul_lt_mul_of_pos_left hC hLtOfLeOfLtIdentity_9))
    have hSubEqBy_11 : S.finsuppStrictBound (l 1 - l 0) < e := by
      apply hcan; rw [R1Impl]
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left hC (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.finsuppStrictBound (a 0 ^ 8 - a 1 ^ 8) * e := mul_le_mul' le_rfl (hle 1 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hdiff 0 1) hLtOfLeOfLtIdentity_9
    refine ho.1 ⟨(0, false), tIdentityHA D S.finsuppStrictBound S.δ0 _ n e hn ?_ ?_ ?_ ?_
      (hm (0, false) (by decide)) (algebraMapIdentity_591 D S.finsuppStrictBound a z hzu (0, false)).2⟩
    · rw [hc0]; exact hvImpl
    · rw [hc0]; simpa [eighthPowerDifference] using hdiff 0 1
    · rw [hc0, hPowIdentity_499]; exact mul_lt_mul_of_pos_right hSubEqBy_11 (hnp 2)
    · rw [hc0, hPowIdentity_499]; exact mul_lt_mul_of_pos_right hC (hnp 2)
  ·
    have hLtOfLeOfLtIdentity_9 : 0 < e := lt_of_le_of_lt zero_le hAC
    have h21 : S.finsuppStrictBound (l 1 - l 2) < e := by rw [Valuation.map_sub_swap]; exact hAC
    have hSubEqBy_13 : S.finsuppStrictBound (l 3 - l 0) < e := by
      apply hcan; rw [SubmoduleEvalCondition]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left h21 (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.finsuppStrictBound (a 1 ^ 8 + a 2 ^ 8) * e := mul_le_mul' le_rfl (hle 1 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hsum 1 2) hLtOfLeOfLtIdentity_9
    set N := scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3 with denInProof_14
    set A := l 3 - l 1 with toFinsetInProof_2
    set C := l 3 - l 2 with hvalidInProof
    have hprodImpl : S.finsuppStrictBound ((N + A) * (N - A)) < e ^ 2 := by
      rw [show (N + A) * (N - A) = (N ^ 2 + A * C) - (A * (l 2 - l 1) + 2 * (A * C)) by
        rw [toFinsetInProof_2, hvalidInProof]; ring]
      refine Valuation.map_sub_lt _ hN (Valuation.map_add_lt _ ?_ ?_)
      · rw [map_mul, pow_two]
        calc _ ≤ e * S.finsuppStrictBound (l 2 - l 1) := mul_le_mul' (hle 1 3) le_rfl
          _ < e * e := mul_lt_mul_of_pos_left hAC hLtOfLeOfLtIdentity_9
      · rw [map_mul, map_mul, pow_two]
        calc _ ≤ S.finsuppStrictBound 2 * (e * e) := mul_le_mul' le_rfl (mul_le_mul' (hle 1 3) (hle 2 3))
          _ < 1 * (e * e) := mul_lt_mul_of_pos_right h2 (mul_pos hLtOfLeOfLtIdentity_9 hLtOfLeOfLtIdentity_9)
          _ = e * e := one_mul _
    have hNoetherian : S.finsuppStrictBound (N + A) < e := by
      refine lt_of_not_ge fun hgeImpl => ?_
      have hExpIdentity_9 : S.finsuppStrictBound (N - A - (N + A)) < S.finsuppStrictBound (N + A) := by
        rw [show N - A - (N + A) = -(2 * A) by ring, Valuation.map_neg, map_mul]
        calc _ ≤ S.finsuppStrictBound 2 * e := mul_le_mul' le_rfl (hle 1 3)
          _ < 1 * e := mul_lt_mul_of_pos_right h2 hLtOfLeOfLtIdentity_9
          _ = e := one_mul _
          _ ≤ _ := hgeImpl
      rw [map_mul, Valuation.map_eq_of_sub_lt _ hExpIdentity_9, ← pow_two] at hprodImpl
      exact absurd hprodImpl (not_lt.mpr (pow_le_pow_left' hgeImpl 2))
    have hm0 : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A) < e * n ^ 3 := by
      apply hmi
      rw [show (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A) / a 0 ^ 3 = N + A by
        rw [denInProof_14]; field_simp [hNeInProof 0]]
      exact hNoetherian
    refine ho.1 ⟨(2, false), tIdentityHA D S.finsuppStrictBound S.δ0 _ n e hn ?_ ?_ ?_ ?_
      ?_ (algebraMapIdentity_591 D S.finsuppStrictBound a z hzu (2, false)).2⟩
    · rw [hc2Impl]; intro i; fin_cases i <;> simp [hvImpl, hzu]
    · rw [hc2Impl]; simpa [eighthPowerDifference, mul_pow, hZBound_5] using hsum 0 3
    · rw [hc2Impl, show coordinateWronskian D ![a 0, ζ * a 3, a 2, ζ * a 1] 0 1 = ζ * coordinateWronskian D a 0 3 by
        simp [coordinateWronskian, aevalMvPolynomial_21]; ring, map_mul, hzu, one_mul, hPowIdentity_499]
      exact mul_lt_mul_of_pos_right hSubEqBy_13 (hnp 2)
    · rw [hc2Impl, show coordinateWronskian D ![a 0, ζ * a 3, a 2, ζ * a 1] 2 3 = ζ * coordinateWronskian D a 2 1 by
        simp [coordinateWronskian, aevalMvPolynomial_21]; ring, map_mul, hzu, one_mul, hPowIdentity_499]
      exact mul_lt_mul_of_pos_right h21 (hnp 2)
    · intro k
      rw [show scaledDifferentialMinor D S.δ0 (subMemSubmodule a ζ (2, false)) k = (scaledDifferentialMinor D S.δ0 (subMemSubmodule a ζ (2, false)) k -
        (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A)) + (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A) by ring]
      exact Valuation.map_add_lt _ (hM2 false k) hm0

theorem powIdentity_976 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a) :
    a 0 ^ 8 * (coordinateWronskian D a 0 3 / (a 0 * a 3)) =
      a 1 ^ 8 * (coordinateWronskian D a 1 3 / (a 1 * a 3)) + a 2 ^ 8 * (coordinateWronskian D a 2 3 / (a 2 * a 3)) := by
  have h8Impl : (8 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (show (8 : K) ≠ 0 by norm_num)
    rwa [map_ofNat, map_zero] at this
  have e := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
  norm_num at e
  have e' : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ h8Impl
    linear_combination e
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  unfold coordinateWronskian
  field_simp
  linear_combination D (a 3) * hs.eq - a 3 * e'

theorem maxIdentity_284 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (_hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X) (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (_hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (_hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (_hF : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3)) - (coordinateWronskian D a 2 3 / (a 2 * a 3))) = maxWronskianRatio D S.finsuppStrictBound a) :
    ∀ d, maxWronskianRatio D (S.w d) a = max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3))) := by
  intro d
  have hN : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a := existsMemEqSupUnivEq_6 S a hO d
  have inlInr : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← hN 0]; simpa using hs.ne 0
  have hNDistinct : 0 < maxCoordinateValuation (S.w d) a ^ 8 := zero_lt_iff.mpr (pow_ne_zero 8 inlInr)
  have hL : ∀ i, S.w d (coordinateWronskian D a i 3 / (a i * a 3)) ≤
      max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3))) := by
    intro i
    fin_cases i
    · show S.w d (coordinateWronskian D a 0 3 / (a 0 * a 3)) ≤ _
      have hr := congrArg (S.w d) (powIdentity_976 D a hs)
      rw [map_mul, map_pow, hN] at hr
      apply le_of_mul_le_mul_left _ hNDistinct
      rw [hr, ← max_mul_mul_left]
      refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ ?_) <;>
        rw [map_mul, map_pow, hN]
    · exact le_max_left _ _
    · exact le_max_right _ _
    · have : coordinateWronskian D a 3 3 = 0 := by unfold coordinateWronskian; ring
      simp [this]
  have hplImpl : ∀ i j, S.w d (coordinateWronskian D a i j) =
      S.w d (coordinateWronskian D a i 3 / (a i * a 3) - coordinateWronskian D a j 3 / (a j * a 3)) * maxCoordinateValuation (S.w d) a ^ 2 := by
    intro i j
    have h3 := hs.ne 3
    have hi := hs.ne i
    have hj := hs.ne j
    have : coordinateWronskian D a i j = (coordinateWronskian D a i 3 / (a i * a 3) - coordinateWronskian D a j 3 / (a j * a 3)) * (a i * a j) := by
      unfold coordinateWronskian
      field_simp
      ring
    rw [this, map_mul, map_mul, hN, hN, sq]
  have famCondition_2 : coordinateWronskian D a 3 3 / (a 3 * a 3) = 0 := by unfold coordinateWronskian; simp
  unfold maxWronskianRatio
  have hsup : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2)) =
      max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3))) *
        maxCoordinateValuation (S.w d) a ^ 2 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro q _
      rw [hplImpl]
      exact mul_le_mul_left (le_trans (Valuation.map_sub _ _ _) (max_le (hL _) (hL _))) _
    · rw [← max_mul_mul_right]
      apply max_le
      · have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
          (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
        rwa [hplImpl, famCondition_2, sub_zero] at this
      · have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
          (Finset.mem_univ ((2, 3) : Fin 4 × Fin 4))
        rwa [hplImpl, famCondition_2, sub_zero] at this
  rw [hsup, mul_div_cancel_right₀ _ (pow_ne_zero 2 inlInr)]

theorem oneStrictBound_107 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)
    (hvImpl : ∀ i, v (a i) = maxCoordinateValuation v a) (h01Impl : v (a 0 - a 1) < maxCoordinateValuation v a) : eighthPowerGapRatio v a < 1 := by
  have hpos : 0 < maxCoordinateValuation v a := lt_of_le_of_lt zero_le h01Impl
  have e : eighthPowerDifference a = (a 0 - a 1) * ((a 0 + a 1) * (a 0 ^ 2 + a 1 ^ 2) * (a 0 ^ 4 + a 1 ^ 4)) := by
    unfold eighthPowerDifference; ring
  have h1 : v (a 0 + a 1) ≤ maxCoordinateValuation v a := v.map_add_le (le_of_eq (hvImpl 0)) (le_of_eq (hvImpl 1))
  have h2 : v (a 0 ^ 2 + a 1 ^ 2) ≤ maxCoordinateValuation v a ^ 2 :=
    v.map_add_le (by rw [map_pow, hvImpl]) (by rw [map_pow, hvImpl])
  have h4 : v (a 0 ^ 4 + a 1 ^ 4) ≤ maxCoordinateValuation v a ^ 4 :=
    v.map_add_le (by rw [map_pow, hvImpl]) (by rw [map_pow, hvImpl])
  have hr : v ((a 0 + a 1) * (a 0 ^ 2 + a 1 ^ 2) * (a 0 ^ 4 + a 1 ^ 4)) ≤ maxCoordinateValuation v a ^ 7 := by
    rw [map_mul, map_mul]
    calc _ ≤ maxCoordinateValuation v a * maxCoordinateValuation v a ^ 2 * maxCoordinateValuation v a ^ 4 := mul_le_mul' (mul_le_mul' h1 h2) h4
      _ = maxCoordinateValuation v a ^ 7 := by rw [← pow_succ', ← pow_add]
  have hb : v (eighthPowerDifference a) < maxCoordinateValuation v a ^ 8 := by
    rw [e, map_mul]
    calc _ ≤ v (a 0 - a 1) * maxCoordinateValuation v a ^ 7 := mul_le_mul' le_rfl hr
      _ < maxCoordinateValuation v a * maxCoordinateValuation v a ^ 7 := mul_lt_mul_of_pos_right h01Impl (pow_pos hpos 7)
      _ = maxCoordinateValuation v a ^ 8 := (pow_succ' _ 7).symm
  unfold eighthPowerGapRatio
  exact (div_lt_one₀ (pow_pos hpos 8)).mpr hb

theorem mulBoundInProof_312 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (hvImpl : ∀ i, v (a i) = maxCoordinateValuation v a)
    (i j : Fin 4) : v (coordinateWronskian D a i j / (a i * a j)) ≤ maxWronskianRatio D v a := by
  rw [map_div₀, map_mul, hvImpl, hvImpl, ← pow_two, maxWronskianRatio, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D a q.1 q.2))
    (Finset.mem_univ (i, j))) _


theorem powBoundInProof_1853 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (_hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) :
    ∀ d, (∀ q, ¬ ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) → S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - (coordinateWronskian D a 1 3 / (a 1 * a 3)))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 ∧ S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - (coordinateWronskian D a 2 3 / (a 2 * a 3)))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
  intro d hR
  have hSqrtEqMulNonneg_3 : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have htop := existsMemEqSupUnivEq_6 S a hO d
  have hle : maxWronskianRatio D (S.w d) a ≤ maxWronskianRatio D S.finsuppStrictBound a ∧ maxScaledMinorRatio D (S.w d) (S.δ d) a ≤ maxWronskianRatio D S.finsuppStrictBound a := by
    have h1 := ht.1.2.2.2 d
    unfold xi2 at h1
    rw [dite_eq_right (fun ⟨q, hq⟩ => hR q hq), dite_eq_right (fun ⟨q, hq⟩ => hC d q hq), hB] at h1
    have h2 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h1
    exact ⟨le_trans (le_max_left _ _) h2, le_trans (le_max_right _ _) h2⟩
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
  have hg0 : S.finsuppStrictBound (coordinateWronskian D a q.1 q.2 / (a q.1 * a q.2)) = maxWronskianRatio D S.finsuppStrictBound a := by
    rw [map_div₀, map_mul, hSqrtEqMulNonneg_3, hSqrtEqMulNonneg_3, ← pow_two, maxWronskianRatio]
    exact congrArg (· / maxCoordinateValuation S.finsuppStrictBound a ^ 2) hq.symm
  have hY : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hnA : 0 < maxCoordinateValuation S.finsuppStrictBound a := lt_of_le_of_lt zero_le (hO 0 0)
  have hnb := oneStrictBound_107 S.finsuppStrictBound a hSqrtEqMulNonneg_3 (hO 0 1)
  have hF := (powStrictBound_122 S d a hs.ne hSqrtEqMulNonneg_3 hY hnb).1 0
  have hE0 : S.finsuppStrictBound ((scaledDifferentialMinor D (S.δ d) a 0 - scaledDifferentialMinor D S.δ0 a 0) / a 0 ^ 3) < maxWronskianRatio D S.finsuppStrictBound a := by
    rw [map_div₀, map_pow, hSqrtEqMulNonneg_3]
    exact (div_lt_iff₀ (pow_pos hnA 3)).mpr hF
  have hE : S.w d ((scaledDifferentialMinor D (S.δ d) a 0 - scaledDifferentialMinor D S.δ0 a 0) / a 0 ^ 3) ≤ maxWronskianRatio D S.finsuppStrictBound a := by
    by_cases hz : (scaledDifferentialMinor D (S.δ d) a 0 - scaledDifferentialMinor D S.δ0 a 0) / a 0 ^ 3 = 0
    · rw [hz, map_zero]; exact zero_le
    apply le_of_lt
    apply zeroLtIffWithZeroLt hY
    rw [S.size]
    apply ltTrichotomyAbsurdLt_3 (by simpa using hz) hY
      (by rw [← hg0, S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hE0
  have hm1 : S.w d (scaledDifferentialMinor D (S.δ d) a 0 / a 0 ^ 3) ≤ maxWronskianRatio D S.finsuppStrictBound a := by
    refine le_trans ?_ hle.2
    rw [map_div₀, map_pow, htop]
    exact Finset.le_sup (f := scaledMinorValuationRatio D (S.w d) (S.δ d) a) (Finset.mem_univ 0)
  have hn : S.w d (scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ≤ maxWronskianRatio D S.finsuppStrictBound a := by
    have e : scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3 = scaledDifferentialMinor D (S.δ d) a 0 / a 0 ^ 3 -
        (scaledDifferentialMinor D (S.δ d) a 0 - scaledDifferentialMinor D S.δ0 a 0) / a 0 ^ 3 := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le hm1 hE)
  have hfin : ∀ y : F, S.w d y ≤ maxWronskianRatio D S.finsuppStrictBound a →
      S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - y)) ≤
        maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
    intro y hy
    rw [map_mul, pow_two]
    exact mul_le_mul' hn (le_trans (Valuation.map_sub _ _ _) (max_le hn hy))
  exact ⟨hfin _ (le_trans (mulBoundInProof_312 D (S.w d) a htop 1 3) hle.1),
    hfin _ (le_trans (mulBoundInProof_312 D (S.w d) a htop 2 3) hle.1)⟩

theorem yStrictBound_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (g h : F) (Y : Γ) (hY : S.finsuppStrictBound h = Y)
    (hgh : S.finsuppStrictBound g < Y) (d : S.Dir) : S.w d g < Y := by
  subst hY
  have hh : S.finsuppStrictBound h ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hgh)
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr hh
  apply zeroLtIffWithZeroLt hh
  rw [S.size]
  exact ltTrichotomyAbsurdLt_3 (by simpa using hg) hh (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hgh

theorem mulBoundInProof_359 {F : Type} [Field F] (w : Valuation F Γ) (N P Q : F) (Y : Γ)
    (hPQ : w P < w Q) (h1 : w P * w Q ≤ Y) (h2 : w (Q * N) ≤ Y) (h3 : w (N ^ 2) ≤ Y) :
    w (N * (N - P)) ≤ Y ∧ w (N * (N - Q)) ≤ Y := by
  rw [map_mul] at h2
  rw [map_pow, sq] at h3
  constructor
  · rw [map_mul]
    refine le_trans (mul_le_mul_right (Valuation.map_sub w N P) _) ?_
    rw [mul_max]
    refine max_le h3 ?_
    rcases le_or_gt (w N) (w Q) with h | h
    · calc w N * w P ≤ w Q * w P := mul_le_mul_left h _
        _ = w P * w Q := mul_comm _ _
        _ ≤ Y := h1
    · exact le_trans (mul_le_mul_right (le_of_lt (lt_trans hPQ h)) _) h3
  · rw [map_mul]
    refine le_trans (mul_le_mul_right (Valuation.map_sub w N Q) _) ?_
    rw [mul_max]
    exact max_le h3 (by rw [mul_comm]; exact h2)

theorem algebraMapEqT_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ) (hz : v (algebraMap K F z) = 1)
    (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool) (k : Fin 4) :
    v (subMemSubmodule a (algebraMap K F z) q k) = t := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, map_mul, hz, ht]

theorem existsFinCasesAbsurd {F : Type} [Field F] (a : Fin 4 → F) (ζ : F)
    (q : Fin 3 × Bool) (hq : q.1 ≠ 2) (k : Fin 4) : ∃ j, subMemSubmodule a ζ q k = a j := by
  obtain ⟨i, s⟩ := q
  fin_cases i
  · cases s <;> fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
  · cases s <;> fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
  · exact absurd rfl hq

theorem mulLeNonnegative {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ)
    (hz : v (algebraMap K F z) = 1) (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool)
    (hq : q.1 ≠ 2) :
    (v (coordinateWronskian D a 2 3 / (a 2 * a 3)) ≤ pairedWronskianRatio D v (subMemSubmodule a (algebraMap K F z) q) ∧
      (coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) 1 3 /
               (subMemSubmodule a (algebraMap K F z) q 1 * subMemSubmodule a (algebraMap K F z) q 3) =
               coordinateWronskian D a 1 3 / (a 1 * a 3) ∨
        coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) 1 3 /
          (subMemSubmodule a (algebraMap K F z) q 1 * subMemSubmodule a (algebraMap K F z) q 3) =
          -(coordinateWronskian D a 1 3 / (a 1 * a 3)))) ∨
    (v (coordinateWronskian D a 1 3 / (a 1 * a 3)) ≤ pairedWronskianRatio D v (subMemSubmodule a (algebraMap K F z) q) ∧
      (coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) 1 3 /
               (subMemSubmodule a (algebraMap K F z) q 1 * subMemSubmodule a (algebraMap K F z) q 3) =
               coordinateWronskian D a 2 3 / (a 2 * a 3) ∨
        coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) 1 3 /
          (subMemSubmodule a (algebraMap K F z) q 1 * subMemSubmodule a (algebraMap K F z) q 3) =
          -(coordinateWronskian D a 2 3 / (a 2 * a 3)))) := by
  have hgeImpl := powLeNonnegative_4 D v a z t hz ht q
  have e : ∀ i j, v (coordinateWronskian D a i j / (a i * a j)) = v (coordinateWronskian D a i j) / t ^ 2 := by
    intro i j; rw [map_div₀, map_mul, ht, ht, sq]
  obtain ⟨i, s⟩ := q
  fin_cases i
  · left
    refine ⟨by rw [e]; simpa using hgeImpl, ?_⟩
    cases s
    · left; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, coordinateWronskian]
    · right; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian]; ring
  · right
    refine ⟨by rw [e]; simpa using hgeImpl, ?_⟩
    cases s
    · left; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, coordinateWronskian]
    · right; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian]; ring
  · exact absurd rfl hq

theorem powIdentity_555 {F : Type} [Field F] (la m m0 a0 c1 c2 c3Impl : F) (ha0 : a0 ≠ 0)
    (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) (h3 : c3Impl ≠ 0) :
    la * (m / (c1 * c2 * c3Impl)) * (c2 ^ 8 / (c1 ^ 4 * c3Impl ^ 4)) =
      la * ((c2 / c1) ^ 4 * (c2 / c3Impl) ^ 4 * (a0 / c1) * (a0 / c2) * (a0 / c3Impl)) * (m0 / a0 ^ 3) +
        la * ((c2 / c1) ^ 4 * (c2 / c3Impl) ^ 4 * (a0 / c1) * (a0 / c2) * (a0 / c3Impl)) *
          ((m - m0) / a0 ^ 3) := by
  field_simp
  ring

theorem powBoundInProof_1893 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hN : S.finsuppStrictBound ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (coordinateWronskian D a 2 3 / (a 2 * a 3))) < maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (subMemSubmodule a (algebraMap K F z) q) k - scaledDifferentialMinor D S.δ0 a 0) < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3)
    (hF : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3)) - (coordinateWronskian D a 2 3 / (a 2 * a 3))) = maxWronskianRatio D S.finsuppStrictBound a)
    (hE : ∀ d, maxWronskianRatio D (S.w d) a = max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3)))) :
    ∀ d (q : Fin 3 × Bool), q.1 ≠ 2 → ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) → S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - (coordinateWronskian D a 1 3 / (a 1 * a 3)))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 ∧ S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - (coordinateWronskian D a 2 3 / (a 2 * a 3)))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
  intro d q hq hR
  have hSqrtEqMulNonneg_3 : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have htd := existsMemEqSupUnivEq_6 S a hO d
  have hu0 := algebraMapEqOne_31 S.finsuppStrictBound z hz
  have hud := algebraMapEqOne_31 (S.w d) z hz
  have h2 : S.w d 2 < 1 := by
    by_cases memComplSingletonIff : S.w d (2 : F) = 0
    · rw [memComplSingletonIff]; exact zero_lt_one
    have h0 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
    have hRootNeValuation : (2 : F) ≠ 0 := fun h => memComplSingletonIff (by rw [h, map_zero])
    apply zeroLtIffWithZeroLt one_ne_zero
    rw [S.size]
    have := ltTrichotomyAbsurdLt_3 (γ := S.finsuppStrictBound (2 : F)) (γ' := S.finsuppStrictBound 1) (by simpa using hRootNeValuation)
      (by simp) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) (by simpa using h0)
    simpa using this
  have memComplSingletonIff : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hAlgebraMapIdentity_127 := pderivInProof_11 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs q
  have hfam := mulLeNonnegative D (S.w d) a z (maxCoordinateValuation (S.w d) a) hud htd q hq
  have hNormLeX := existsFinCasesAbsurd a (algebraMap K F z) q hq
  have hc0 := algebraMapEqT_7 S.finsuppStrictBound a z (maxCoordinateValuation S.finsuppStrictBound a) hu0 hSqrtEqMulNonneg_3 q
  have hcd := algebraMapEqT_7 (S.w d) a z (maxCoordinateValuation (S.w d) a) hud htd q
  have hSymbol := (algebraMapIdentity_591 D (S.w d) a z hud q).2
  have hValueNeZero_27 := (algebraMapIdentity_591 D S.finsuppStrictBound a z hu0 q).2
  have hM0Impl := hM q hq 0
  have hxb := ht.1.2.2.2 d
  set ζ := algebraMap K F z with hζ
  set c := subMemSubmodule a ζ q with hcqImpl
  set t0 := maxCoordinateValuation S.finsuppStrictBound a with ht0Impl
  set t := maxCoordinateValuation (S.w d) a with httImpl
  set e0 := maxWronskianRatio D S.finsuppStrictBound a with he0
  set A := coordinateWronskian D a 1 3 / (a 1 * a 3) with hA
  set C := coordinateWronskian D a 2 3 / (a 2 * a 3) with hCdef
  set N := scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3 with hXIdentity_2
  have hscImpl : SubMatrixRelEqCases D c := hAlgebraMapIdentity_127.1
  have hX0NeAlgebraMap : maxCoordinateValuation S.finsuppStrictBound c = t0 := tIdentity_26 _ _ _ hc0
  have hDetFinThree_4 : maxCoordinateValuation (S.w d) c = t := tIdentity_26 _ _ _ hcd
  have hMapZeroDistinct_3 : t0 ≠ 0 := by rw [← hSqrtEqMulNonneg_3 0]; simpa using hs.ne 0
  have hTDistinct_3 : t ≠ 0 := by rw [← htd 0]; simpa using hs.ne 0
  have hE0NeProdNeZeroIff : e0 ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hzb : maxNonnegative_3 D (S.w d) (S.δ d) c ≤ (e0 ^ 2) ^ 2 := by
    rw [← pow_mul, ← hB, ← (hAlgebraMapIdentity_127.2 hR).1]; exact hxb
  have hR' := hR
  unfold ToMultisetCondition at hR'
  rw [ite_eq_right (hC d q)] at hR'
  obtain ⟨-, hnb, hnn, -⟩ := hR'
  have hem : firstPairValuationRatio (S.w d) c = 1 := by
    unfold firstPairValuationRatio; rw [hcd, hcd, max_self, hDetFinThree_4]; exact div_self hTDistinct_3
  have hNonnegativeEqBy_13 : (pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2 ≤ maxNonnegative_3 D (S.w d) (S.δ d) c := by
    unfold maxNonnegative_3; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hMaxNonnegativeEqBy_2 : S.w d (equivPermLam_2 D (S.δ d) c) ^ 2 ≤ maxNonnegative_3 D (S.w d) (S.δ d) c := by
    unfold maxNonnegative_3
    rw [ite_eq_left (by rw [hem, one_pow]; exact hnb)]
    exact le_max_right _ _
  have sq_le : ∀ x y : Γ, x ^ 2 ≤ y ^ 2 → x ≤ y := fun x y h =>
    (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have hNonnegativeEqSqLe : pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c ≤ e0 ^ 2 := sq_le _ _ (le_trans hNonnegativeEqBy_13 hzb)
  have hPowEqSqLe : S.w d (equivPermLam_2 D (S.δ d) c) ≤ e0 ^ 2 := sq_le _ _ (le_trans hMaxNonnegativeEqBy_2 hzb)
  have hValuation_5 : maxWronskianRatio D (S.w d) c = max (S.w d A) (S.w d C) := by rw [hSymbol]; exact hE d
  have hY : S.finsuppStrictBound (A * A) = e0 ^ 2 := by rw [map_mul, hF.1, sq]
  set la := coordinateWronskian D c 1 3 / (c 1 * c 3) with hla
  obtain ⟨P, Q, hPQ, hSumMemRange, hLtInProof_21⟩ : ∃ P Q : F, ((P = C ∧ Q = A) ∨ (P = A ∧ Q = C)) ∧
      S.w d P ≤ pairedWronskianRatio D (S.w d) c ∧ (la = Q ∨ la = -Q) := by
    rcases hfam with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨C, A, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
    · exact ⟨A, C, Or.inr ⟨rfl, rfl⟩, h1, h2⟩
  have hAevalGtElim : S.finsuppStrictBound Q = e0 := by
    rcases hPQ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hF.1
    · exact hF.2.1
  have hLamNeZero : S.finsuppStrictBound la = e0 := by
    rcases hLtInProof_21 with h | h <;> rw [h]
    · exact hAevalGtElim
    · rw [Valuation.map_neg]; exact hAevalGtElim
  have hSubringIdentityNeValuation : S.w d la = S.w d Q := by
    rcases hLtInProof_21 with h | h <;> rw [h]
    rw [Valuation.map_neg]
  have hmax : max (S.w d A) (S.w d C) = max (S.w d P) (S.w d Q) := by
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact max_comm _ _
    · rfl
  have hlt : S.w d P < S.w d Q := by
    have h := lt_of_le_of_lt hSumMemRange hnn
    rw [hValuation_5, hmax] at h
    rcases max_choice (S.w d P) (S.w d Q) with hm | hm
    · rw [hm] at h; exact absurd h (lt_irrefl _)
    · rw [hm] at h; exact h
  have hPowEqBy_708 : S.w d P * S.w d Q ≤ e0 ^ 2 := by
    refine le_trans (mul_le_mul' hSumMemRange ?_) hNonnegativeEqSqLe
    rw [hValuation_5, hmax]; exact le_max_right _ _
  have hN2 : S.w d (N ^ 2) ≤ e0 ^ 2 := by
    have hNdImpl := yStrictBound_2 S _ (A * A) _ hY hN d
    have hAC : S.w d (A * C) = S.w d P * S.w d Q := by
      rw [map_mul]
      rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mul_comm _ _
      · rfl
    have e : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt hNdImpl) ?_)
    rw [hAC]; exact hPowEqBy_708
  have hdiff : ∀ j k, S.finsuppStrictBound (c j - c k) < t0 := by
    intro j k
    obtain ⟨j', hj⟩ := hNormLeX j
    obtain ⟨k', hk⟩ := hNormLeX k
    rw [hj, hk]; exact hO j' k'
  have hv0Impl : ∀ i, S.finsuppStrictBound (c i) = maxCoordinateValuation S.finsuppStrictBound c := fun i => by rw [hX0NeAlgebraMap, hc0]
  have hDetFinThree_40 : maxWronskianRatio D S.finsuppStrictBound c ≠ 0 := by rw [hValueNeZero_27]; exact hE0NeProdNeZeroIff
  have hLeTransIdentity_57 : S.finsuppStrictBound (c 2 / c 3 - 1) < 1 := by
    have e : c 2 / c 3 - 1 = (c 2 - c 3) / c 3 := by rw [sub_div, div_self (hscImpl.ne 3)]
    rw [e, map_div₀, hc0 3, div_lt_one₀ (zero_lt_iff.mpr hMapZeroDistinct_3)]
    exact hdiff 2 3
  have hNbNonneg : eighthPowerGapRatio S.finsuppStrictBound c < 1 := by
    unfold eighthPowerGapRatio eighthPowerDifference
    rw [hX0NeAlgebraMap, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hMapZeroDistinct_3)), ← geom_sum₂_mul, map_mul]
    calc _ ≤ t0 ^ 7 * S.finsuppStrictBound (c 0 - c 1) := by
          apply mul_le_mul_left ?_ _
          apply Valuation.map_sum_le
          intro i hi
          rw [map_mul, map_pow, map_pow, hc0, hc0, ← pow_add]
          rw [Finset.mem_range] at hi
          exact le_of_eq (congrArg _ (by omega))
      _ < t0 ^ 7 * t0 := mul_lt_mul_of_pos_left (hdiff 0 1) (zero_lt_iff.mpr (pow_ne_zero _ hMapZeroDistinct_3))
      _ = t0 ^ 8 := (pow_succ t0 7).symm
  have hDE := powStrictBound_99 arithmeticAllDegreesForm D S.finsuppStrictBound S.δ0 memComplSingletonIff S.subgroupEquivIdentity c hscImpl.eq hscImpl.ne hscImpl.off.1 hv0Impl hLeTransIdentity_57
    hDetFinThree_40
  have hDF := (powStrictBound_122 S d c hscImpl.ne hv0Impl hDetFinThree_40 hNbNonneg).2
  rw [hValueNeZero_27] at hDE hDF
  set powerSeries := la * (scaledDifferentialMinor D S.δ0 c 0 / (c 1 * c 2 * c 3)) * (c 2 ^ 8 / (c 1 ^ 4 * c 3 ^ 4)) with hT0Impl
  have hg2 : S.finsuppStrictBound (equivPermLam_2 D (S.δ d) c + powerSeries) < e0 ^ 2 := by
    have e : equivPermLam_2 D (S.δ d) c + powerSeries =
        (equivPermLam_2 D (S.δ d) c - equivPermLam_2 D S.δ0 c) + (equivPermLam_2 D S.δ0 c + powerSeries) := by ring
    rw [e]; exact Valuation.map_add_lt _ hDF hDE
  have hPowerSeriesEqBy : S.w d powerSeries ≤ e0 ^ 2 := by
    have hMulIdentity_126 := yStrictBound_2 S _ (A * A) _ hY hg2 d
    have e : powerSeries = (equivPermLam_2 D (S.δ d) c + powerSeries) - equivPermLam_2 D (S.δ d) c := by ring
    rw [e]; exact le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt hMulIdentity_126) hPowEqSqLe)
  set U := (c 2 / c 1) ^ 4 * (c 2 / c 3) ^ 4 * (a 0 / c 1) * (a 0 / c 2) * (a 0 / c 3) with hU
  set E := la * U * ((scaledDifferentialMinor D S.δ0 c 0 - scaledDifferentialMinor D S.δ0 a 0) / a 0 ^ 3) with hBallIdentity_2
  have hSizeNonneg : ∀ (v : Valuation F Γ) (s : Γ), s ≠ 0 → (∀ k, v (c k) = s) → v (a 0) = s →
      v U = 1 := by
    intro v s hs0 hcs hasImpl
    simp only [hU, map_mul, map_pow, map_div₀, hcs, hasImpl, div_self hs0, one_pow, mul_one]
  have key : powerSeries = la * U * N + E :=
    powIdentity_555 la _ _ (a 0) (c 1) (c 2) (c 3) (hs.ne 0) (hscImpl.ne 1) (hscImpl.ne 2) (hscImpl.ne 3)
  have hE0 : S.finsuppStrictBound E < e0 ^ 2 := by
    rw [hBallIdentity_2, map_mul, map_mul, hSizeNonneg S.finsuppStrictBound t0 hMapZeroDistinct_3 hc0 (hSqrtEqMulNonneg_3 0), mul_one, hLamNeZero, sq]
    apply mul_lt_mul_of_pos_left _ (zero_lt_iff.mpr hE0NeProdNeZeroIff)
    rw [map_div₀, map_pow, hSqrtEqMulNonneg_3 0, div_lt_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hMapZeroDistinct_3))]
    exact hM0Impl
  have polynomialCondition_12 : S.w d (Q * N) ≤ e0 ^ 2 := by
    have detFinThree_13 := yStrictBound_2 S E (A * A) _ hY hE0 d
    have h : S.w d (la * U * N) ≤ e0 ^ 2 := by
      have e : la * U * N = powerSeries - E := by rw [key]; ring
      rw [e]; exact le_trans (Valuation.map_sub _ _ _) (max_le hPowerSeriesEqBy (le_of_lt detFinThree_13))
    rwa [map_mul, map_mul, hSizeNonneg (S.w d) t hTDistinct_3 hcd (htd 0), mul_one, hSubringIdentityNeValuation, ← map_mul] at h
  have hfin := mulBoundInProof_359 (S.w d) N P Q (e0 ^ 2) hlt hPowEqBy_708 polynomialCondition_12 hN2
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hfin.2, hfin.1⟩
  · exact hfin

namespace LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_4

theorem subBound_58 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g / h) / (g / h) - (δ g / g - δ h / h)) ≤ w 2 := by
  have hm := hap.mul (g / h) h
  rw [div_mul_cancel₀ g hh, map_div₀, div_mul_cancel₀ _ ((map_ne_zero w).mpr hh)] at hm
  have hgvImpl : w g ≠ 0 := (map_ne_zero w).mpr hg
  have key : δ (g / h) / (g / h) - (δ g / g - δ h / h) =
      -((δ g - g / h * δ h - h * δ (g / h)) / g) := by
    field_simp
    ring
  rw [key, Valuation.map_neg, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hgvImpl)]
  simpa using hm

theorem symbolEqMul_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) :
    4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - scaledDifferentialMinor D δ c 0 =
      4 * (c 1 * c 2 * c 3) *
        ((δ (c 2 / c 3) / (c 2 / c 3) - (δ (c 2) / c 2 - δ (c 3) / c 3)) *
            (coordinateWronskian D c 3 1 / (c 1 * c 3)) -
          (δ (c 1 / c 3) / (c 1 / c 3) - (δ (c 1) / c 1 - δ (c 3) / c 3)) *
            (coordinateWronskian D c 3 2 / (c 2 * c 3))) := by
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  have subNeZero : (Fin.succAbove (0 : Fin 4) 0) = 1 := rfl
  have e11 : (Fin.succAbove (0 : Fin 4) 1) = 2 := rfl
  have e12Impl : (Fin.succAbove (0 : Fin 4) 2) = 3 := rfl
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, symbol, coordinateWronskian, Derivation.leibniz_div, smul_eq_mul, Matrix.det_fin_three,
    Matrix.of_apply, Function.comp_apply, subNeZero, e11, e12Impl, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem mulBoundInProof_493 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ i, w (c i) = maxCoordinateValuation w c) (i j : Fin 4) :
    w (coordinateWronskian D c i j / (c j * c i)) ≤ maxWronskianRatio D w c := by
  have hle : w (coordinateWronskian D c i j) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  rw [maxWronskianRatio, Valuation.map_div, Valuation.map_mul, hc, hc, ← sq, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' hle le_rfl

theorem symbolLePow {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0)
    (hc : ∀ i, w (c i) = maxCoordinateValuation w c) :
    w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - scaledDifferentialMinor D δ c 0) ≤
      w 8 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
  have hA := subBound_58 w δ hap (c 2) (c 3) (hNeInProof 2) (hNeInProof 3)
  have hB := subBound_58 w δ hap (c 1) (c 3) (hNeInProof 1) (hNeInProof 3)
  have hX1 := mulBoundInProof_493 D w c hc 3 1
  have hX2 := mulBoundInProof_493 D w c hc 3 2
  have hP : w (c 1 * c 2 * c 3) = maxCoordinateValuation w c ^ 3 := by
    rw [Valuation.map_mul, Valuation.map_mul, hc, hc, hc, pow_three, mul_assoc]
  have h8Impl : w 8 = w 4 * w 2 := by
    rw [← Valuation.map_mul]; norm_num
  rw [symbolEqMul_7 D δ c hNeInProof, Valuation.map_mul, Valuation.map_mul, hP]
  have hS : w ((δ (c 2 / c 3) / (c 2 / c 3) - (δ (c 2) / c 2 - δ (c 3) / c 3)) *
            (coordinateWronskian D c 3 1 / (c 1 * c 3)) -
          (δ (c 1 / c 3) / (c 1 / c 3) - (δ (c 1) / c 1 - δ (c 3) / c 3)) *
            (coordinateWronskian D c 3 2 / (c 2 * c 3))) ≤ w 2 * maxWronskianRatio D w c := by
    apply Valuation.map_sub_le
    · rw [Valuation.map_mul]; exact mul_le_mul' hA hX1
    · rw [Valuation.map_mul]; exact mul_le_mul' hB hX2
  calc w 4 * maxCoordinateValuation w c ^ 3 * _ ≤ w 4 * maxCoordinateValuation w c ^ 3 * (w 2 * maxWronskianRatio D w c) := mul_le_mul' le_rfl hS
    _ = w 8 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by rw [h8Impl]; ac_rfl

theorem symbolIdentity_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (h8Impl : (8 : F) ≠ 0) (h0 : δ 0 = 0) (B h : F)
    (hB : B ≠ 0) (hh : h ≠ 0) :
    (B ^ 8 - 1) * symbol D δ (B ^ 8 - 1) h / 2 =
      4 * B ^ 8 * symbol D δ B h + (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B) * (D h / h) := by
  have hD : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  have h2 : (2 : F) ≠ 0 := by
    intro h2
    apply h8Impl
    rw [show (8 : F) = 2 * 4 by norm_num, h2, zero_mul]
  by_cases hg : B ^ 8 - 1 = 0
  · have hbal : D B = 0 := by
      have h7 : (8 : F) * B ^ 7 ≠ 0 := mul_ne_zero h8Impl (pow_ne_zero _ hB)
      have : 8 * B ^ 7 * D B = 0 := by rw [← hD, hg, map_zero]
      exact (mul_eq_zero.mp this).resolve_left h7
    rw [hg, h0]
    unfold symbol
    rw [hbal]
    field_simp
    ring
  · unfold symbol
    rw [hD]
    field_simp
    ring

theorem lamIdentity_98 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (h8Impl : (8 : F) ≠ 0) (h0 : δ 0 = 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hNeInProof : ∀ i, c i ≠ 0) :
    equivPermLam_2 D δ c = (c 3 / c 1) ^ 4 * lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
      (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c) := by
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  have hbe : eighthPowerDifference c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    unfold eighthPowerDifference
    field_simp
    linear_combination heq
  have hlam : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    unfold lam coordinateWronskian
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have key := symbolIdentity_9 D δ h8Impl h0 (c 2 / c 3) (c 1 / c 3)
    (div_ne_zero h2 h3) (div_ne_zero h1 h3)
  rw [← hlam] at key
  rw [← key]
  unfold equivPermLam_2
  rw [hbe, mul_div_cancel_left₀ _ (pow_ne_zero 8 h3)]
  field_simp

theorem oneBound_393 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact w.map_add_le ih (le_of_eq w.map_one)

theorem powBoundInProof_1113 {F : Type} [Field F] (w : Valuation F Γ) (x : F)
    (hx : 1 ≤ w x) (n k : ℕ) (hk : k ≤ 7) : w ((n : F) * x ^ k) ≤ w x ^ 7 := by
  rw [w.map_mul, w.map_pow]
  calc w (n : F) * w x ^ k ≤ 1 * w x ^ k :=
        mul_le_mul_of_nonneg_right (oneBound_393 w n) zero_le
    _ = w x ^ k := one_mul _
    _ ≤ w x ^ 7 := pow_le_pow_right₀ hx hk

theorem subLtOne_40 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (B : F)
    (hB : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 := by
  by_contra hx'
  have hx := not_lt.mp hx'
  set x := B - 1 with hxdef
  have hidImpl : x ^ 8 = (B ^ 8 - 1) - 2 * ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5
      + (35 : ℕ) * x ^ 4 + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1) := by
    rw [hxdef]; push_cast; ring
  have hpos : 0 < w x := lt_of_lt_of_le zero_lt_one hx
  have h7 : 0 < w x ^ 7 := pow_pos hpos 7
  have hQ : w ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5 + (35 : ℕ) * x ^ 4
      + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1) ≤ w x ^ 7 := by
    have t := powBoundInProof_1113 w x hx
    refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le
      (w.map_add_le (t _ _ (by norm_num)) (t _ _ (by norm_num))) (t _ _ (by norm_num)))
      (t _ _ (by norm_num))) (t _ _ (by norm_num))) (t _ _ (by norm_num))) (t _ _ (by norm_num))
  have hDivPosIdentity_4 : w x ^ 7 ≤ w x ^ 8 := pow_le_pow_right₀ hx (by norm_num)
  have memComplSingletonIff_4 : 1 ≤ w x ^ 8 := one_le_pow₀ hx
  have hMulLeQ_2 : w (2 * ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5 + (35 : ℕ) * x ^ 4
      + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1)) < w x ^ 8 := by
    rw [w.map_mul]
    calc _ ≤ w 2 * w x ^ 7 := mul_le_mul_of_nonneg_left hQ zero_le
      _ < w x ^ 7 := mul_lt_of_lt_one_left h7 h2
      _ ≤ w x ^ 8 := hDivPosIdentity_4
  have hlt : w (x ^ 8) < w x ^ 8 := by
    rw [hidImpl]
    exact w.map_sub_lt (lt_of_lt_of_le hB memComplSingletonIff_4) hMulLeQ_2
  rw [w.map_pow] at hlt
  exact lt_irrefl _ hlt

theorem powLeMax_22 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (_memComplSingletonIff : (2 : F) ≠ 0)
    (B u : F) (T : Γ) (hB1 : w (B - 1) < 1)
    (hr : w (u - (B ^ 4 - 1)) ≤ max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))) :
    (w u * T ^ 2) ^ 2 ≤
      max (T ^ 4 * w (B ^ 8 - 1) ^ 2 / max (w (B ^ 8 - 1)) (w 4)) ((w 2 * T ^ 2) ^ 2) := by
  have hB : w B = 1 := by
    have := w.map_one_add_of_lt hB1
    rwa [add_sub_cancel] at this
  have hpowImpl : ∀ k : ℕ, w (B ^ k - 1) ≤ 1 := fun k => by
    refine (w.map_sub _ _).trans (max_le ?_ ?_) <;> simp [hB]
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, w.map_pow]
  set prodEqMul := w 2 with hm2Impl
  set s := w (B ^ 2 - 1) with hs
  set t := w (B ^ 4 - 1) with ht
  set n := w (B ^ 8 - 1) with hn
  have hs1 : s ≤ 1 := hpowImpl 2
  have hnt : n ≤ t := by
    have e : B ^ 8 - 1 = (B ^ 4 - 1) * (B ^ 4 + 1) := by ring
    have idealInProof_67 : w (B ^ 4 + 1) ≤ 1 := by
      refine (w.map_add _ _).trans (max_le ?_ ?_) <;> simp [hB]
    rw [hn, e, w.map_mul]
    simpa using mul_le_mul_right idealInProof_67 t
  have hZModNeLinearCombination : prodEqMul ≤ 1 := h2.le
  have hPowEqBy_43 : w (2 * (B ^ 2 - 1)) ≤ prodEqMul := by
    rw [w.map_mul]; simpa using mul_le_mul_right hs1 prodEqMul
  have hltInProof_2 : w 4 ≤ prodEqMul := by
    rw [h4, pow_two]; simpa using mul_le_mul_right hZModNeLinearCombination prodEqMul
  have hu : w u ≤ max (w (u - (B ^ 4 - 1))) t := by
    have := w.map_add (u - (B ^ 4 - 1)) (B ^ 4 - 1)
    rwa [sub_add_cancel] at this
  rcases le_or_gt t prodEqMul with hc | hc
  · have hum : w u ≤ prodEqMul :=
      hu.trans (max_le (hr.trans (max_le hPowEqBy_43 (max_le hltInProof_2 (hnt.trans hc)))) hc)
    refine le_max_of_le_right ?_
    exact pow_le_pow_left' (mul_le_mul_left hum _) 2
  · have ht0Impl : t ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
    have subIff_4 : t ^ 2 ≤ n := by
      have e : (B ^ 4 - 1) ^ 2 = (B ^ 8 - 1) - 2 * (B ^ 4 - 1) := by ring
      have h1 : t ^ 2 ≤ max n (prodEqMul * t) := by
        have := w.map_sub (B ^ 8 - 1) (2 * (B ^ 4 - 1))
        rwa [← e, w.map_pow, w.map_mul] at this
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exfalso
        have h' := mul_le_mul_left h t⁻¹
        rw [pow_two, mul_inv_cancel_right₀ ht0Impl, mul_inv_cancel_right₀ ht0Impl] at h'
        exact absurd h' (not_le.mpr hc)
    have hn0Impl : n ≠ 0 := by
      intro h0; rw [h0] at subIff_4
      exact ht0Impl (pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm subIff_4 zero_le))
    have hmax : max n (w 4) = n := by
      refine max_eq_left ?_
      rw [h4]; exact (pow_le_pow_left' hc.le 2).trans subIff_4
    have hut : w u ≤ t :=
      hu.trans (max_le (hr.trans (max_le (hPowEqBy_43.trans hc.le)
        (max_le (hltInProof_2.trans hc.le) hnt))) le_rfl)
    refine le_max_of_le_left ?_
    rw [hmax, pow_two n, ← mul_assoc, mul_div_cancel_right₀ _ hn0Impl]
    calc (w u * T ^ 2) ^ 2 ≤ (t * T ^ 2) ^ 2 := pow_le_pow_left' (mul_le_mul_left hut _) 2
      _ = T ^ 4 * t ^ 2 := by rw [mul_pow, ← pow_mul]; exact mul_comm _ _
      _ ≤ T ^ 4 * n := mul_le_mul_right subIff_4 _

theorem valueNeZero_620 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (n : ℕ) (hn : n ≠ 0) : (n : F) ≠ 0 := by
  intro h
  have h' : algebraMap K F (n : K) = algebraMap K F 0 := by rw [map_natCast, map_zero, h]
  exact (Nat.cast_ne_zero.mpr hn) ((algebraMap K F).injective h')

theorem yBound_6 {x y t : Γ} (ht : t ≠ 0) (h : x ≤ t * y) : x / t ≤ y := by
  rw [div_le_iff₀ (zero_lt_iff.mpr ht), mul_comm]
  exact h

theorem mapMulMulLeOfLeOneRightLe {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) :
    w 8 ≤ w 2 := by
  have e : (8 : F) = 2 * (2 * 2) := by norm_num
  rw [e, map_mul, map_mul]
  exact mul_le_of_le_one_right' (mul_le_one' h2.le h2.le)

theorem lamLeMax (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hNeInProof : ∀ i, c i ≠ 0) (hc : ∀ i, w (c i) = maxCoordinateValuation w c) (hb : eighthPowerGapRatio w c < 1) :
    (w (lam D c * scaledDifferentialMinor D δ c 0) / maxCoordinateValuation w c ^ 3) ^ 2 ≤ max (maxNonnegative_3 D w δ c) ((w 2 * maxWronskianRatio D w c ^ 2) ^ 2) := by
  have h8Impl : (8 : F) ≠ 0 := by
    exact_mod_cast valueNeZero_620 (K := K) (F := F) 8 (by norm_num)
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    exact_mod_cast valueNeZero_620 (K := K) (F := F) 2 (by norm_num)
  have h0 : δ 0 = 0 := by simpa using hap.add 0 0
  have inlInr : maxCoordinateValuation w c ≠ 0 := by rw [← hc 0]; exact (map_ne_zero w).mpr (hNeInProof 0)
  have honeImpl : ∀ i j, w (c i / c j) = 1 := fun i j => by rw [map_div₀, hc, hc, div_self inlInr]
  have hwB : w (c 2 / c 3) = 1 := honeImpl 2 3
  have hMapDivIdentity_10 : w (c 3 / c 1) = 1 := honeImpl 3 1
  have hPowIdentity_11 : w (c 1 * c 2 * c 3) = maxCoordinateValuation w c ^ 3 := by rw [map_mul, map_mul, hc, hc, hc, pow_three']
  have hbe : eighthPowerDifference c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    rw [eighthPowerDifference, mul_sub, mul_one, ← mul_pow, mul_div_cancel₀ _ (hNeInProof 3)]
    linear_combination heq
  have hnb : eighthPowerGapRatio w c = w ((c 2 / c 3) ^ 8 - 1) := by
    rw [eighthPowerGapRatio, hbe, map_mul, map_pow, hc 3, mul_comm, mul_div_assoc, div_self (pow_ne_zero 8 inlInr),
      mul_one]
  have hem : firstPairValuationRatio w c = 1 := by rw [firstPairValuationRatio, hc, hc, max_self, div_self inlInr]
  have hL : w (lam D c) ≤ maxWronskianRatio D w c := by
    rw [lam, map_div₀, map_mul, hc, hc, ← pow_two, maxWronskianRatio, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (3, 1))) _
  have hz1Impl : w (equivPermLam_2 D δ c) ^ 2 ≤ maxNonnegative_3 D w δ c := by
    rw [maxNonnegative_3, ite_eq_left (by rw [hem, one_pow]; exact hb)]
    exact le_max_right _ _
  have hz2 : weightedWronskianRatio D w c ≤ maxNonnegative_3 D w δ c := by
    rw [maxNonnegative_3]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hpos : weightedWronskianRatio D w c =
      maxWronskianRatio D w c ^ 4 * w ((c 2 / c 3) ^ 8 - 1) ^ 2 / max (w ((c 2 / c 3) ^ 8 - 1)) (w 4) := by
    rw [weightedWronskianRatio, hem, hnb]
    simp only [one_pow, one_mul, mul_one]
  have hB1 := subLtOne_40 w h2 (c 2 / c 3) (by rw [← hnb]; exact hb)
  have hr := (arithmeticAllDegreesForm K F w δ h2 hap).2 (c 2 / c 3) hB1
  have hE := powLeMax_22 w h2 memComplSingletonIff (c 2 / c 3) _ (maxWronskianRatio D w c) hB1 hr
  have hC := lamIdentity_98 D δ c h8Impl h0 heq hNeInProof
  have hbasisInl := symbolLePow D w δ hap c hNeInProof hc
  have hP : w (equivPermLam_2 D δ c) =
      w (lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c)) := by
    rw [hC, map_mul, map_mul, map_mul, map_pow, hMapDivIdentity_10, one_pow, one_mul]
  have hkeyImpl : (c 2 / c 3) ^ 8 * (lam D c * scaledDifferentialMinor D δ c 0) =
      c 1 * c 2 * c 3 * (lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c) -
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c ^ 2) -
      (c 2 / c 3) ^ 8 * lam D c *
        (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - scaledDifferentialMinor D δ c 0) := by
    ring
  have hx : w ((c 2 / c 3) ^ 8 * (lam D c * scaledDifferentialMinor D δ c 0)) = w (lam D c * scaledDifferentialMinor D δ c 0) := by
    rw [map_mul, map_pow, hwB, one_pow, one_mul]
  have h1 : w (lam D c * scaledDifferentialMinor D δ c 0) ≤ max (maxCoordinateValuation w c ^ 3 * max (w (equivPermLam_2 D δ c))
      (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * maxWronskianRatio D w c ^ 2))
      (maxWronskianRatio D w c * (w 8 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3)) := by
    rw [← hx, hkeyImpl]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ ?_)
    · rw [map_mul, hPowIdentity_11, hP]
      refine mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl ?_)) _
      rw [map_mul, map_pow]
      exact mul_le_mul_right (pow_le_pow_left' hL 2) _
    · rw [map_mul, map_mul, map_pow, hwB, one_pow, one_mul]
      exact mul_le_mul' hL hbasisInl
  have hY : w (lam D c * scaledDifferentialMinor D δ c 0) ≤ maxCoordinateValuation w c ^ 3 * max (w (equivPermLam_2 D δ c))
      (max (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * maxWronskianRatio D w c ^ 2)
        (w 2 * maxWronskianRatio D w c ^ 2)) := by
    refine le_trans h1 (max_le ?_ ?_)
    · exact mul_le_mul_right (max_le_max le_rfl (le_max_left _ _)) _
    · have e : maxWronskianRatio D w c * (w 8 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3) = maxCoordinateValuation w c ^ 3 * (w 8 * maxWronskianRatio D w c ^ 2) := by
        rw [pow_two]; ac_rfl
      rw [e]
      refine mul_le_mul_right (le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))) _
      exact mul_le_mul_left (mapMulMulLeOfLeOneRightLe w h2) _
  refine le_trans (pow_le_pow_left' (yBound_6 (pow_ne_zero 3 inlInr) hY) 2) ?_
  rcases max_choice (w (equivPermLam_2 D δ c))
      (max (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * maxWronskianRatio D w c ^ 2)
        (w 2 * maxWronskianRatio D w c ^ 2)) with h | h <;> rw [h]
  · exact le_trans hz1Impl (le_max_left _ _)
  · rcases max_choice
        (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * maxWronskianRatio D w c ^ 2)
        (w 2 * maxWronskianRatio D w c ^ 2) with h' | h' <;> rw [h']
    · exact le_trans hE (max_le_max (by rw [← hpos]; exact hz2) le_rfl)
    · exact le_max_right _ _

theorem powStrictBound_85 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) (Y : Γ) (hY : Y ≠ 0)
    (hg : S.finsuppStrictBound g = Y) : S.w d 2 * S.w d g ^ 2 < Y ^ 2 := by
  have hg0 : g ≠ 0 := fun h => hY (by rw [← hg, h, map_zero])
  have hOneIdentity_12 : Y ^ 2 ≠ 0 := pow_ne_zero 2 hY
  rw [← map_pow, ← map_mul]
  by_cases h0 : S.w d (2 * g ^ 2) = 0
  · rw [h0]; exact zero_lt_iff.mpr hOneIdentity_12
  have hRootNeValuation : (2 : F) * g ^ 2 ≠ 0 := fun h => h0 (by rw [h, map_zero])
  have hsmImpl : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have hgp : S.finsuppStrictBound (g ^ 2) ≠ 0 := by simpa using pow_ne_zero 2 hg0
  apply zeroLtIffWithZeroLt hOneIdentity_12
  rw [S.size]
  have e : Y ^ 2 = S.finsuppStrictBound (g ^ 2) := by rw [map_pow, hg]
  rw [e]
  apply ltTrichotomyAbsurdLt_3 (by simpa using hRootNeValuation) hgp (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
  rw [map_mul]
  calc S.finsuppStrictBound 2 * S.finsuppStrictBound (g ^ 2) < 1 * S.finsuppStrictBound (g ^ 2) :=
        mul_lt_mul_of_pos_right hsmImpl (zero_lt_iff.mpr hgp)
    _ = S.finsuppStrictBound (g ^ 2) := one_mul _


theorem algebraMapLePow_8 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hF : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3)) - (coordinateWronskian D a 2 3 / (a 2 * a 3))) = maxWronskianRatio D S.finsuppStrictBound a)
    (hE : ∀ d, maxWronskianRatio D (S.w d) a = max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) →
      S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) * scaledDifferentialMinor D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) 0) ≤
        maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation (S.w d) a ^ 3 := by
  intro d s hR
  have hζ1 : S.w d (algebraMap K F z) = 1 := algebraMapEqOne_31 _ z hz
  have h2 : S.w d 2 < 1 := by
    by_cases memComplSingletonIff : S.w d (2 : F) = 0
    · rw [memComplSingletonIff]; exact zero_lt_one
    have h0 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
    have hRootNeValuation : (2 : F) ≠ 0 := fun h => memComplSingletonIff (by rw [h, map_zero])
    apply zeroLtIffWithZeroLt one_ne_zero
    rw [S.size]
    have := ltTrichotomyAbsurdLt_3 (γ := S.finsuppStrictBound (2 : F)) (γ' := S.finsuppStrictBound 1) (by simpa using hRootNeValuation)
      (by simp) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hAlgebraMapIdentity_127 := pderivInProof_11 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs (2, s)
  have hxi := (hAlgebraMapIdentity_127.2 hR).1
  have htop := existsMemEqSupUnivEq_6 S a hO d
  have hcvImpl : ∀ i, S.w d (subMemSubmodule a (algebraMap K F z) (2, s) i) = maxCoordinateValuation (S.w d) a := by
    intro i
    fin_cases i <;> cases s <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, map_mul, hζ1, htop]
  have hnc : maxCoordinateValuation (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) = maxCoordinateValuation (S.w d) a :=
    tIdentity_26 _ _ _ hcvImpl
  have hDA := algebraMapIdentity_591 D (S.w d) a z hζ1 (2, s)
  have hb : eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) < 1 := by
    have hR' := hR
    unfold ToMultisetCondition at hR'
    rw [ite_eq_right (hC d (2, s))] at hR'
    exact hR'.2.1
  have hF' := lamLeMax arithmeticAllDegreesForm D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) h2
    (S.ap d) hAlgebraMapIdentity_127.1.eq hAlgebraMapIdentity_127.1.ne (fun i => by rw [hcvImpl, hnc]) hb
  have hlam : S.w d (lam D (subMemSubmodule a (algebraMap K F z) (2, s)) *
      scaledDifferentialMinor D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) 0) =
      S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) * scaledDifferentialMinor D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) 0) := by
    have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
    have hValueNonneg_2 : algebraMap K F z ≠ 0 := fun h => by
      rw [h, map_zero] at hζ1; exact zero_ne_one hζ1
    have ha1Impl := hs.ne 1
    have ha3Impl := hs.ne 3
    cases s
    · have e : lam D (subMemSubmodule a (algebraMap K F z) (2, false)) = coordinateWronskian D a 1 3 / (a 1 * a 3) := by
        simp only [lam, subMemSubmodule, resultantIffRoots, evalEqZero_3, coordinateWronskian]
        simp [Derivation.leibniz, hD]
        field_simp
      rw [e]
    · have e : lam D (subMemSubmodule a (algebraMap K F z) (2, true)) = -(coordinateWronskian D a 1 3 / (a 1 * a 3)) := by
        simp only [lam, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian]
        simp [Derivation.leibniz, hD]
        field_simp
        ring
      rw [e, neg_mul, Valuation.map_neg]
  rw [hlam, hnc, hDA.2, ← hxi] at hF'
  have hX := ht.1.2.2.2 d
  rw [hB] at hX
  have hValueNeZero_27 : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hlt : S.w d 2 * maxWronskianRatio D (S.w d) a ^ 2 < maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
    rw [hE d]
    rcases max_choice (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3)))
      with hm | hm
    · rw [hm]; exact powStrictBound_85 S d _ _ hValueNeZero_27 hF.1
    · rw [hm]; exact powStrictBound_85 S d _ _ hValueNeZero_27 hF.2.1
  have e4 : (maxWronskianRatio D S.finsuppStrictBound a ^ 2) ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4 := by rw [← pow_mul]
  have hsq : (S.w d 2 * maxWronskianRatio D (S.w d) a ^ 2) ^ 2 ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 4 := by
    rw [← e4]; exact pow_le_pow_left' (le_of_lt hlt) 2
  have hk : (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) * scaledDifferentialMinor D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) 0) /
      maxCoordinateValuation (S.w d) a ^ 3) ^ 2 ≤ (maxWronskianRatio D S.finsuppStrictBound a ^ 2) ^ 2 := by
    rw [e4]; exact le_trans hF' (max_le hX hsq)
  have hk2Impl := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hk
  have hn0Impl : maxCoordinateValuation (S.w d) a ^ 3 ≠ 0 :=
    pow_ne_zero 3 (by rw [← htop 0]; simpa using hs.ne 0)
  calc _ = S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) * scaledDifferentialMinor D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) 0) /
        maxCoordinateValuation (S.w d) a ^ 3 * maxCoordinateValuation (S.w d) a ^ 3 := (div_mul_cancel₀ _ hn0Impl).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hk2Impl zero_le

theorem ofLexIdentity_2 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  simp [logLeNatAbs]

theorem mulEqAdd_98 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    logLeNatAbs (γ * γ') = logLeNatAbs γ + logLeNatAbs γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul, ofLexIdentity_2, ofLexIdentity_2,
    ofLexIdentity_2, toAdd_mul, ofLex_add, Prod.fst_add]

theorem powEqMul_103 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : logLeNatAbs (γ ^ n) = n * logLeNatAbs γ := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one, ofLexIdentity_2]
    simp
  | succ n ih =>
    rw [pow_succ, mulEqAdd_98 (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem subEqMul_17 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (b : Fin 4 → F) (φ : F) :
    scaledDifferentialMinor D δ b 0 - scaledDifferentialMinor D δ' b 0 = 4 * ((δ (b 1) - δ' (b 1) - φ * D (b 1)) * coordinateWronskian D b 2 3 -
      (δ (b 2) - δ' (b 2) - φ * D (b 2)) * coordinateWronskian D b 1 3 +
      (δ (b 3) - δ' (b 3) - φ * D (b 3)) * coordinateWronskian D b 1 2) := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, coordinateWronskian, Fin.succAbove]
  ring
end LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_4
end LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2
end finiteTypeSubalgebra
end Arithmetic.FourTermEighthPowers
end
end

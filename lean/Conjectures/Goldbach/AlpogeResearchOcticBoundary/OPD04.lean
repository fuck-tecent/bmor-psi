import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD03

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
namespace NoncongruentCase

theorem powIdentity_607 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (_hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X)
    (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (_hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (_hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (_hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (_hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (_hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hk : ∃ k, S.finsuppStrictBound (a k) < maxCoordinateValuation S.finsuppStrictBound a) :
    S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
  have h2 : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  obtain ⟨k, hk⟩ := hk
  have hfull : ∀ i, i ≠ k → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := fun i hi => by
    have h := pairInProof_27 i k hi
    rcases le_total (S.finsuppStrictBound (a k)) (S.finsuppStrictBound (a i)) with hki | hik
    · rwa [max_eq_left hki] at h
    · rw [max_eq_right hik] at h; exact absurd h hk.ne
  have hle : ∀ i, S.finsuppStrictBound (a i) ≤ maxCoordinateValuation S.finsuppStrictBound a := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ i)
  have hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_ne k
    rw [← hfull i hi]; simpa using hs.ne i
  have hMap_11 := fun i (hi : i ≠ k) => powIdentity_643 S.finsuppStrictBound (hfull i hi) hk
  have sub := fun i j => powIdentity_1015 S.finsuppStrictBound hN (hle i) (hle j)
  have add := fun i j => powIdentity_685 S.finsuppStrictBound h2 hN (hle i) (hle j)
  have hPermIdentity : a 0 ^ 8 - a 1 ^ 8 = a 2 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have hPowEqLinearCombination : a 0 ^ 8 - a 2 ^ 8 = a 1 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have e12Impl : a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have hPowLeT_2 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases hPowLeT_2 with rfl | rfl | rfl | rfl
  · have hcoordEach := hMap_11 1 (by decide); have NumberFieldLamCondition := hMap_11 2 (by decide); have hscalarImpl := hMap_11 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, add 1 2 ?_⟩
    · exact ((Valuation.map_sub_eq_of_lt_right _ hcoordEach.1).trans hcoordEach.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_right _ NumberFieldLamCondition.1).trans NumberFieldLamCondition.2).ge
    · rw [e12Impl]; exact ((Valuation.map_add_eq_of_lt_right _ hscalarImpl.1).trans hscalarImpl.2).ge
  · have subfieldInProof_4 := hMap_11 0 (by decide); have NumberFieldLamCondition := hMap_11 2 (by decide); have hscalarImpl := hMap_11 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, sub 1 2 ?_⟩
    · exact ((Valuation.map_sub_eq_of_lt_left _ subfieldInProof_4.1).trans subfieldInProof_4.2).ge
    · rw [hPowEqLinearCombination]; exact ((Valuation.map_sub_eq_of_lt_right _ hscalarImpl.1).trans hscalarImpl.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_right _ NumberFieldLamCondition.1).trans NumberFieldLamCondition.2).ge
  · have subfieldInProof_4 := hMap_11 0 (by decide); have hcoordEach := hMap_11 1 (by decide); have hscalarImpl := hMap_11 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, sub 1 2 ?_⟩
    · rw [hPermIdentity]; exact ((Valuation.map_sub_eq_of_lt_right _ hscalarImpl.1).trans hscalarImpl.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_left _ subfieldInProof_4.1).trans subfieldInProof_4.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_left _ hcoordEach.1).trans hcoordEach.2).ge
  · have subfieldInProof_4 := hMap_11 0 (by decide); have hcoordEach := hMap_11 1 (by decide); have NumberFieldLamCondition := hMap_11 2 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, add 1 2 ?_⟩
    · rw [hPermIdentity]; exact ((Valuation.map_sub_eq_of_lt_left _ NumberFieldLamCondition.1).trans NumberFieldLamCondition.2).ge
    · rw [hPowEqLinearCombination]; exact ((Valuation.map_sub_eq_of_lt_left _ hcoordEach.1).trans hcoordEach.2).ge
    · rw [e12Impl]; exact ((Valuation.map_add_eq_of_lt_left _ subfieldInProof_4.1).trans subfieldInProof_4.2).ge

theorem subLtN {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x y : F) (N : Γ) (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 2 - y ^ 2) < N ^ 2) :
    w (x - y) < N := by
  by_contra hc
  push Not at hc
  have heq : w (x - y) = N :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (max_le hx hy)) hc
  have hN : N ≠ 0 := by
    rintro rfl
    simp at h
  have inlInr : 0 < N := zero_lt_iff.mpr hN
  have e : x ^ 2 - y ^ 2 = (x - y) ^ 2 + 2 * y * (x - y) := by ring
  have hs : w (2 * y * (x - y)) < w ((x - y) ^ 2) := by
    rw [map_mul, map_mul, map_pow, heq, sq]
    calc w 2 * w y * N ≤ w 2 * N * N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy zero_le) zero_le
      _ < N * N := mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left inlInr h2) inlInr
  rw [e, Valuation.map_add_eq_of_lt_left _ hs, map_pow, heq] at h
  exact lt_irrefl _ h

theorem subLtN_2 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x y : F) (N : Γ) (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 4 - y ^ 4) < N ^ 4) :
    w (x - y) < N := by
  have hx2 : w (x ^ 2) ≤ N ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 2
  have hy2 : w (y ^ 2) ≤ N ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 2
  have e1 : (x ^ 2) ^ 2 - (y ^ 2) ^ 2 = x ^ 4 - y ^ 4 := by ring
  have e2 : (N ^ 2) ^ 2 = N ^ 4 := by rw [← pow_mul]
  refine subLtN w h2 x y N hx hy ?_
  exact subLtN w h2 (x ^ 2) (y ^ 2) (N ^ 2) hx2 hy2 (by rw [e1, e2]; exact h)

theorem mapMulMulLeMulOfNonnegRightLt {F : Type} [Field F] (w : Valuation F Γ) (n P R A C : F)
    (M Q : Γ) (hM : 0 < M) (hn : w n ≤ M) (hA : w A ≤ M) (hP : w P < Q) (hR : w R = Q)
    (h1 : w (n ^ 2 + A * C) < M ^ 2) (h3 : w (n * P - R * C) < M * Q) :
    w C < M ∧ w n < M := by
  have hnPImpl : w (n * P) < M * Q := by
    rw [map_mul]
    calc w n * w P ≤ M * w P := mul_le_mul_of_nonneg_right hn zero_le
      _ < M * Q := mul_lt_mul_of_pos_left hP hM
  have injectiveAlgebraMap_27 : w (R * C) < M * Q := by
    have e : R * C = n * P - (n * P - R * C) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hnPImpl h3)
  have hC : w C < M := by
    by_contra hc
    push Not at hc
    rw [map_mul, hR, mul_comm] at injectiveAlgebraMap_27
    exact absurd injectiveAlgebraMap_27 (not_lt.mpr (mul_le_mul_of_nonneg_right hc zero_le))
  have hAC : w (A * C) < M ^ 2 := by
    rw [map_mul, sq]
    calc w A * w C ≤ M * w C := mul_le_mul_of_nonneg_right hA zero_le
      _ < M * M := mul_lt_mul_of_pos_left hC hM
  have hn2 : w (n ^ 2) < M ^ 2 := by
    have e : n ^ 2 = (n ^ 2 + A * C) - A * C := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hAC)
  rw [map_pow] at hn2
  exact ⟨hC, lt_of_pow_lt_pow_left₀ 2 hM.le hn2⟩

theorem nIdentity_48 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (b i) = N) : maxCoordinateValuation w b = N := by
  unfold maxCoordinateValuation
  apply le_antisymm (Finset.sup_le fun i _ => (h i).le)
  rw [← h 0]
  exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)

theorem unfoldLeAntisymmEq_40 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : ∀ x, σ (σ x) = x) : maxCoordinateValuation w (a ∘ σ) = maxCoordinateValuation w a ∧ maxWronskianRatio D w (a ∘ σ) = maxWronskianRatio D w a := by
  have hn : maxCoordinateValuation w (a ∘ σ) = maxCoordinateValuation w a := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · exact Finset.sup_le fun i _ =>
        Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ i))
    · refine Finset.sup_le fun i _ => ?_
      have := Finset.le_sup (f := fun i => w ((a ∘ σ) i)) (Finset.mem_univ (σ i))
      simpa [hσ] using this
  refine ⟨hn, ?_⟩
  unfold maxWronskianRatio
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => Finset.le_sup (f := fun q : Fin 4 × Fin 4 =>
      w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (a ∘ σ) q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
    simpa [coordinateWronskian, hσ] using this

theorem keyFinCasesEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    w (scaledDifferentialMinor D δ (equivPermLam k a) 0) = w (scaledDifferentialMinor D δ a k) := by
  have key : scaledDifferentialMinor D δ (equivPermLam k a) 0 = scaledDifferentialMinor D δ a k ∨ scaledDifferentialMinor D δ (equivPermLam k a) 0 = -scaledDifferentialMinor D δ a k := by
    fin_cases k <;>
      first
      | (left; rfl)
      | (left; unfold scaledDifferentialMinor; congr 1
         simp [deletedCoordinateMinor, Matrix.det_fin_three, equivPermLam, existsFrameFlat, Fin.succAbove]; ring1)
      | (right; unfold scaledDifferentialMinor; rw [← mul_neg]; congr 1
         simp [deletedCoordinateMinor, Matrix.det_fin_three, equivPermLam, existsFrameFlat, Fin.succAbove]; ring1)
  rcases key with h | h <;> rw [h]
  rw [Valuation.map_neg]

theorem keyFinCasesEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    w (scaledDifferentialMinor D δ (a ∘ ![0, 2, 1, 3]) k) = w (scaledDifferentialMinor D δ a (![0, 2, 1, 3] k)) := by
  have key : scaledDifferentialMinor D δ (a ∘ ![0, 2, 1, 3]) k = scaledDifferentialMinor D δ a (![0, 2, 1, 3] k) ∨
      scaledDifferentialMinor D δ (a ∘ ![0, 2, 1, 3]) k = -scaledDifferentialMinor D δ a (![0, 2, 1, 3] k) := by
    fin_cases k <;>
      first
      | (left; simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove] ; done)
      | (right; simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove]; ring1)
  rcases key with h | h <;> rw [h]
  rw [Valuation.map_neg]

theorem powIdentity_999 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (E N : Γ)
    (hE : 0 < E) (hN : 0 < N) (hb : ∀ i, w (b i) = N)
    (hplImpl : ∀ i j, w (coordinateWronskian D b i j) ≤ E * N ^ 2) (hn : w (scaledDifferentialMinor D δ b 0) ≤ E * N ^ 3)
    (h1 : w (scaledDifferentialMinor D δ b 0 ^ 2 + (b 2 * coordinateWronskian D b 1 3) * (b 1 * coordinateWronskian D b 2 3)) < E ^ 2 * N ^ 6)
    (h2 : w (scaledDifferentialMinor D δ b 0 * (b 0 ^ 4 - b 2 ^ 4) - (b 0 ^ 4 - b 1 ^ 4) * (b 2 * coordinateWronskian D b 1 3)) <
      E * N ^ 7)
    (h3 : w (scaledDifferentialMinor D δ b 0 * (b 0 ^ 4 - b 1 ^ 4) - (b 0 ^ 4 - b 2 ^ 4) * (b 1 * coordinateWronskian D b 2 3)) <
      E * N ^ 7) :
    (w (b 0 ^ 4 - b 1 ^ 4) < N ^ 4 → w (b 0 ^ 4 - b 2 ^ 4) = N ^ 4 →
      w (coordinateWronskian D b 2 3) < E * N ^ 2 ∧ w (scaledDifferentialMinor D δ b 0) < E * N ^ 3) ∧
    (w (b 0 ^ 4 - b 2 ^ 4) < N ^ 4 → w (b 0 ^ 4 - b 1 ^ 4) = N ^ 4 →
      w (coordinateWronskian D b 1 3) < E * N ^ 2 ∧ w (scaledDifferentialMinor D δ b 0) < E * N ^ 3) := by
  have hM : 0 < E * N ^ 3 := mul_pos hE (pow_pos hN 3)
  have hPowEqMulPow_2 : E ^ 2 * N ^ 6 = (E * N ^ 3) ^ 2 := by rw [mul_pow, ← pow_mul]
  have hPowEqMulAssoc_6 : E * N ^ 7 = E * N ^ 3 * N ^ 4 := by rw [mul_assoc, ← pow_add]
  have e3Impl : E * N ^ 3 = N * (E * N ^ 2) := by rw [mul_left_comm, ← pow_succ']
  have hx : ∀ i j k, w (b i * coordinateWronskian D b j k) ≤ E * N ^ 3 := by
    intro i j k
    rw [map_mul, hb i, e3Impl]
    exact mul_le_mul_of_nonneg_left (hplImpl j k) zero_le
  have finsuppSingle_53 : ∀ i (x : F), w (b i * x) < E * N ^ 3 → w x < E * N ^ 2 := by
    intro i x hx'
    rw [map_mul, hb i, e3Impl] at hx'
    by_contra hc
    push Not at hc
    exact absurd hx' (not_lt.mpr (mul_le_mul_of_nonneg_left hc zero_le))
  rw [hPowEqMulPow_2] at h1
  rw [hPowEqMulAssoc_6] at h2 h3
  refine ⟨fun hP hR => ?_, fun hR hP => ?_⟩
  · obtain ⟨hC, hn'⟩ := mapMulMulLeMulOfNonnegRightLt w _ _ _ _ _ _ _ hM hn (hx 2 1 3) hP hR h1 h3
    exact ⟨finsuppSingle_53 1 _ hC, hn'⟩
  · have h1Impl : w (scaledDifferentialMinor D δ b 0 ^ 2 + (b 1 * coordinateWronskian D b 2 3) * (b 2 * coordinateWronskian D b 1 3)) <
        (E * N ^ 3) ^ 2 := by
      rw [mul_comm (b 1 * _)]
      exact h1
    obtain ⟨hC, hn'⟩ := mapMulMulLeMulOfNonnegRightLt w _ _ _ _ _ _ _ hM hn (hx 1 2 3) hR hP h1Impl h2
    exact ⟨finsuppSingle_53 2 _ hC, hn'⟩

theorem nIdentityMaxSelf {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (E N : Γ)
    (hE : 0 < E) (hN : 0 < N) (hb : ∀ i, w (b i) = N) (hep : E ≤ maxWronskianRatio D w b)
    (hbe : w (b 0 ^ 8 - b 1 ^ 8) < N ^ 8) (h01Impl : w (coordinateWronskian D b 0 1) < E * N ^ 2)
    (h23 : w (coordinateWronskian D b 2 3) < E * N ^ 2) (hmi : ∀ k, w (scaledDifferentialMinor D δ b k) < E * N ^ 3) :
    ToMultisetCondition D w δ b := by
  have hnA : maxCoordinateValuation w b = N := nIdentity_48 w b N hb
  have hem : firstPairValuationRatio w b = 1 := by
    rw [firstPairValuationRatio, hnA, hb 0, hb 1, max_self, div_self hN.ne']
  unfold ToMultisetCondition
  rw [ite_eq_right (by rw [hem]; exact lt_irrefl 1)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hx : ∀ i, w (existsFrameFlat b i) = N := by
      intro i
      fin_cases i <;> simp [existsFrameFlat, hb]
    rw [firstPairValuationRatio, nIdentity_48 w _ N hx, hx 0, hx 1, max_self, div_self hN.ne']
  · rw [eighthPowerGapRatio, eighthPowerDifference, hnA, div_lt_iff₀ (pow_pos hN 8), one_mul]
    exact hbe
  · refine lt_of_lt_of_le ?_ hep
    rw [pairedWronskianRatio, hnA, div_lt_iff₀ (pow_pos hN 2)]
    exact max_lt h01Impl h23
  · refine lt_of_lt_of_le ?_ hep
    unfold maxScaledMinorRatio
    rw [Finset.sup_lt_iff (by simpa using hE)]
    intro k _
    rw [scaledMinorValuationRatio, hnA, div_lt_iff₀ (pow_pos hN 3)]
    exact hmi k

theorem powIdentity_721 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (_hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (_hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (_pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (_hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (_hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a)
    (detFinThree_14 : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 ^ 2 +
        (equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3) * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3)) <
          maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 6 ∧
      S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 * (equivPermLam k a 0 ^ 4 - equivPermLam k a 2 ^ 4) -
        (equivPermLam k a 0 ^ 4 - equivPermLam k a 1 ^ 4) * (equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3)) <
          maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7)
    (hr3Impl : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 * (equivPermLam k a 0 ^ 4 - equivPermLam k a 1 ^ 4) -
        (equivPermLam k a 0 ^ 4 - equivPermLam k a 2 ^ 4) * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3)) <
          maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7) :
    S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
  obtain ⟨N, hNdImpl⟩ : ∃ N, maxCoordinateValuation S.finsuppStrictBound a = N := ⟨_, rfl⟩
  obtain ⟨E, detFinThree_13⟩ : ∃ E, maxWronskianRatio D S.finsuppStrictBound a = E := ⟨_, rfl⟩
  rw [hNdImpl] at hallImpl hO detFinThree_14 hr3Impl ⊢
  rw [detFinThree_13] at hjm detFinThree_14 hr3Impl
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have inlInr : N ≠ 0 := by
    rw [← hallImpl 0]
    simpa using hs.ne 0
  have hN : 0 < N := zero_lt_iff.mpr inlInr
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ E * N ^ 2 := by
    intro i j
    rw [← detFinThree_13, maxWronskianRatio, hNdImpl, div_mul_cancel₀ _ (pow_ne_zero _ inlInr)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hMaxEqBy : 0 < E := by
    have h01Impl : S.finsuppStrictBound (coordinateWronskian D a 0 1) ≠ 0 := by simpa using hs.atTopAlgebraMap 0 1 (by decide)
    refine zero_lt_iff.mpr fun hE => h01Impl (le_antisymm ?_ zero_le)
    simpa [hE] using hplImpl 0 1
  have hmi : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a k) ≤ E * N ^ 3 := by
    intro k
    have := le_trans (Finset.le_sup (f := scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a) (Finset.mem_univ k)) hjm
    rwa [scaledMinorValuationRatio, hNdImpl, div_le_iff₀ (pow_pos hN 3)] at this
  have frameInProof_4 : ∀ i, S.finsuppStrictBound (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, hallImpl]
  have hle : ∀ i j, S.finsuppStrictBound (a i ^ 4 - a j ^ 4) ≤ N ^ 4 := fun i j =>
    le_trans (Valuation.map_sub _ _ _) (max_le (frameInProof_4 i).le (frameInProof_4 j).le)
  have h8Impl : ∀ i j, S.finsuppStrictBound (a i ^ 4 - a j ^ 4) < N ^ 4 → S.finsuppStrictBound (a i ^ 8 - a j ^ 8) < N ^ 8 := by
    intro i j h
    have e : a i ^ 8 - a j ^ 8 = (a i ^ 4 - a j ^ 4) * (a i ^ 4 + a j ^ 4) := by ring
    have hs' : S.finsuppStrictBound (a i ^ 4 + a j ^ 4) ≤ N ^ 4 :=
      le_trans (Valuation.map_add _ _ _) (max_le (frameInProof_4 i).le (frameInProof_4 j).le)
    rw [e, map_mul, show N ^ 8 = N ^ 4 * N ^ 4 by rw [← pow_add]]
    calc _ ≤ S.finsuppStrictBound (a i ^ 4 - a j ^ 4) * N ^ 4 := mul_le_mul_of_nonneg_left hs' zero_le
      _ < N ^ 4 * N ^ 4 := mul_lt_mul_of_pos_right h (pow_pos hN 4)
  have h4 : ∀ i j, S.finsuppStrictBound (a i ^ 8 - a j ^ 8) < N ^ 8 → S.finsuppStrictBound (a i ^ 4 - a j ^ 4) < N ^ 4 := by
    intro i j h
    refine subLtN S.finsuppStrictBound h2 _ _ (N ^ 4) (frameInProof_4 i).le (frameInProof_4 j).le ?_
    have e1 : ∀ x : F, (x ^ 4) ^ 2 = x ^ 8 := fun x => by ring
    rw [e1, e1, ← pow_mul]
    exact h
  have h1 : ∀ i j, S.finsuppStrictBound (a i ^ 4 - a j ^ 4) < N ^ 4 → S.finsuppStrictBound (a i - a j) < N := fun i j h =>
    subLtN_2 S.finsuppStrictBound h2 _ _ N (hallImpl i).le (hallImpl j).le h
  have eReal_13 : ¬ (S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) < N ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) < N ^ 4) := by
    rintro ⟨hP, hR⟩
    apply hO
    have hPowBound_74 : S.finsuppStrictBound (a 3 ^ 4 - a 0 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 3 ^ 8 - a 0 ^ 8 = -(a 0 ^ 8 - a 1 ^ 8) - (a 0 ^ 8 - a 2 ^ 8) := by
        linear_combination hs.eq
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ (h8Impl 0 2 hR))
      rw [Valuation.map_neg]
      exact h8Impl 0 1 hP
    have hd : ∀ i, S.finsuppStrictBound (a i - a 0) < N := by
      intro i
      fin_cases i
      · simpa using hN
      · rw [Valuation.map_sub_swap]
        exact h1 0 1 hP
      · rw [Valuation.map_sub_swap]
        exact h1 0 2 hR
      · exact h1 3 0 hPowBound_74
    intro i j
    have e : a i - a j = (a i - a 0) - (a j - a 0) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hd i) (hd j))
  have permInProof_11 : ∀ k, ∃ σ : Fin 4 → Fin 4, equivPermLam k a = a ∘ σ := by
    intro k
    fin_cases k
    · exact ⟨id, rfl⟩
    · exact ⟨![1, 0, 3, 2], by funext i; fin_cases i <;> rfl⟩
    · exact ⟨![2, 3, 0, 1], by funext i; fin_cases i <;> rfl⟩
    · exact ⟨![3, 2, 1, 0], by funext i; fin_cases i <;> rfl⟩
  have hI := fun k => powIdentity_999 D S.finsuppStrictBound S.δ0 (equivPermLam k a) E N hMaxEqBy hN
    (by obtain ⟨σ, hσ⟩ := permInProof_11 k; rw [hσ]; exact fun i => hallImpl (σ i))
    (by obtain ⟨σ, hσ⟩ := permInProof_11 k; rw [hσ]; exact fun i j => hplImpl (σ i) (σ j))
    (by rw [keyFinCasesEq_2]; exact hmi k) (detFinThree_14 k).1 (detFinThree_14 k).2 (hr3Impl k)
  have hPf : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = N ^ 4 := by
    by_contra hNeInProof
    have hP := lt_of_le_of_ne (hle 0 1) hNeInProof
    have hR : S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 := by
      by_contra hne'
      exact eReal_13 ⟨hP, lt_of_le_of_ne (hle 0 2) hne'⟩
    have h23 : S.finsuppStrictBound (a 2 ^ 4 - a 3 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -hs.eq
      rw [e]
      exact h8Impl 0 1 hP
    have h13 : S.finsuppStrictBound (a 1 ^ 4 - a 3 ^ 4) = N ^ 4 := by
      have e : a 1 ^ 4 - a 3 ^ 4 =
          (a 0 ^ 4 - a 2 ^ 4) + (-(a 0 ^ 4 - a 1 ^ 4) + (a 2 ^ 4 - a 3 ^ 4)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, hR]
      rw [hR]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact hP) h23)
    obtain ⟨q0, m0⟩ := (hI 0).1 hP hR
    obtain ⟨-, m1⟩ := (hI 1).1
      (by show S.finsuppStrictBound (a 1 ^ 4 - a 0 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact hP)
      (by show S.finsuppStrictBound (a 1 ^ 4 - a 3 ^ 4) = N ^ 4; exact h13)
    obtain ⟨q2Impl, prodEqMul⟩ := (hI 2).1
      (by show S.finsuppStrictBound (a 2 ^ 4 - a 3 ^ 4) < N ^ 4; exact h23)
      (by show S.finsuppStrictBound (a 2 ^ 4 - a 0 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact hR)
    obtain ⟨-, maxLeMaxRightMap⟩ := (hI 3).1
      (by show S.finsuppStrictBound (a 3 ^ 4 - a 2 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact h23)
      (by show S.finsuppStrictBound (a 3 ^ 4 - a 1 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact h13)
    rw [keyFinCasesEq_2] at m0 m1 prodEqMul maxLeMaxRightMap
    have hNonnegativeEqLeMaxRight : S.finsuppStrictBound (coordinateWronskian D a 2 3) < E * N ^ 2 := q0
    have invPosCastPosLt : S.finsuppStrictBound (coordinateWronskian D a 0 1) < E * N ^ 2 := q2Impl
    apply ho.1
    refine ⟨(0, false), ?_⟩
    have hch : subMemSubmodule a (algebraMap K F z) (0, false) = a := rfl
    rw [hch]
    refine nIdentityMaxSelf D S.finsuppStrictBound S.δ0 a E N hMaxEqBy hN hallImpl detFinThree_13.ge (h8Impl 0 1 hP) invPosCastPosLt hNonnegativeEqLeMaxRight ?_
    intro k
    fin_cases k
    exacts [m0, m1, prodEqMul, maxLeMaxRightMap]
  have hSubalgebraEndMembership : S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 := by
    by_contra hNeInProof
    have hR := lt_of_le_of_ne (hle 0 2) hNeInProof
    have h31 : S.finsuppStrictBound (a 3 ^ 4 - a 1 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 3 ^ 8 - a 1 ^ 8 = -(a 0 ^ 8 - a 2 ^ 8) := by linear_combination hs.eq
      rw [e, Valuation.map_neg]
      exact h8Impl 0 2 hR
    have h23 : S.finsuppStrictBound (a 2 ^ 4 - a 3 ^ 4) = N ^ 4 := by
      have e : a 2 ^ 4 - a 3 ^ 4 =
          (a 0 ^ 4 - a 1 ^ 4) + (-(a 0 ^ 4 - a 2 ^ 4) - (a 3 ^ 4 - a 1 ^ 4)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, hPf]
      rw [hPf]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact hR) h31)
    obtain ⟨q0, m0⟩ := (hI 0).2 hR hPf
    obtain ⟨q1Impl, m1⟩ := (hI 1).2
      (by show S.finsuppStrictBound (a 1 ^ 4 - a 3 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact h31)
      (by show S.finsuppStrictBound (a 1 ^ 4 - a 0 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact hPf)
    obtain ⟨-, prodEqMul⟩ := (hI 2).2
      (by show S.finsuppStrictBound (a 2 ^ 4 - a 0 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact hR)
      (by show S.finsuppStrictBound (a 2 ^ 4 - a 3 ^ 4) = N ^ 4; exact h23)
    obtain ⟨-, maxLeMaxRightMap⟩ := (hI 3).2
      (by show S.finsuppStrictBound (a 3 ^ 4 - a 1 ^ 4) < N ^ 4; exact h31)
      (by show S.finsuppStrictBound (a 3 ^ 4 - a 2 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact h23)
    rw [keyFinCasesEq_2] at m0 m1 prodEqMul maxLeMaxRightMap
    have hm : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a k) < E * N ^ 3 := by
      intro k
      fin_cases k
      exacts [m0, m1, prodEqMul, maxLeMaxRightMap]
    have hNonnegativeEqKey : S.finsuppStrictBound (coordinateWronskian D a 1 3) < E * N ^ 2 := q0
    have hNonnegativeEqKey_2 : S.finsuppStrictBound (coordinateWronskian D a 0 2) < E * N ^ 2 := q1Impl
    apply ho.1
    refine ⟨(1, false), ?_⟩
    have hch : subMemSubmodule a (algebraMap K F z) (1, false) = a ∘ ![0, 2, 1, 3] := by
      funext i
      fin_cases i <;> rfl
    rw [hch]
    have hσ : ∀ x : Fin 4, (![0, 2, 1, 3] : Fin 4 → Fin 4) (![0, 2, 1, 3] x) = x := by decide
    obtain ⟨-, hep⟩ := unfoldLeAntisymmEq_40 D S.finsuppStrictBound a _ hσ
    refine nIdentityMaxSelf D S.finsuppStrictBound S.δ0 _ E N hMaxEqBy hN (fun i => hallImpl _) (hep.trans detFinThree_13).ge
      (by show S.finsuppStrictBound (a 0 ^ 8 - a 2 ^ 8) < N ^ 8; exact h8Impl 0 2 hR) hNonnegativeEqKey_2 hNonnegativeEqKey ?_
    intro k
    rw [keyFinCasesEq]
    exact hm _
  exact ⟨hPf, hSubalgebraEndMembership⟩

theorem mulStrictBound_16 {x y X Y : Γ} (hx : x ≤ X) (hy : y < Y) (hX : X ≠ 0) :
    x * y < X * Y :=
  lt_of_le_of_lt (mul_le_mul' hx le_rfl) (mul_lt_mul_of_pos_left hy (zero_lt_iff.2 hX))

theorem nIdentity_42 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (c i) = N) : maxCoordinateValuation w c = N := by
  unfold maxCoordinateValuation
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty N

theorem oneIdentity_404 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (c i) = N) (hN : N ≠ 0) : firstPairValuationRatio w c = 1 := by
  unfold firstPairValuationRatio
  rw [nIdentity_42 w c N h, h 0, h 1, max_self, div_self hN]

theorem powBoundInProof_1518 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (hN : maxCoordinateValuation w a ≠ 0) (i j : Fin 4) :
    w (coordinateWronskian D a i j) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
  unfold maxWronskianRatio
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem yBound_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (Y : Γ) (hN : maxCoordinateValuation w a ≠ 0)
    (h : ∀ i j, w (coordinateWronskian D a i j) ≤ Y * maxCoordinateValuation w a ^ 2) : maxWronskianRatio D w a ≤ Y := by
  unfold maxWronskianRatio
  rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN))]
  exact Finset.sup_le fun q _ => h q.1 q.2

theorem powBoundInProof_1302 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a c : Fin 4 → F) (hN : maxCoordinateValuation w a ≠ 0)
    (hc : ∀ i, ∃ j, c i = a j) (i j : Fin 4) :
    w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
  obtain ⟨i', hi⟩ := hc i
  obtain ⟨j', hj⟩ := hc j
  have e : coordinateWronskian D c i j = coordinateWronskian D a i' j' := by simp only [coordinateWronskian, hi, hj]
  rw [e]
  exact powBoundInProof_1518 D w a hN i' j'

theorem existsFinCases_2 {F : Type} [Field F] (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, equivPermLam k a i = a j := by
  fin_cases k <;> fin_cases i <;> simp [equivPermLam, existsFrameFlat]

theorem mulIdentity_906 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a c : Fin 4 → F) (σ : Fin 4 → Fin 4) (hc : ∀ i, D (c i) = 0)
    (i j : Fin 4) :
    coordinateWronskian D (fun k => c k * a (σ k)) i j = c i * c j * coordinateWronskian D a (σ i) (σ j) := by
  simp only [coordinateWronskian, Derivation.leibniz, hc, smul_eq_mul, mul_zero, add_zero]
  ring

theorem mulLePow_98 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (hx : w x = N) (hy : w y ≤ E * N ^ 2) : w (x * y) ≤ E * N ^ 3 := by
  rw [map_mul, hx]
  calc N * w y ≤ N * (E * N ^ 2) := mul_le_mul' le_rfl hy
    _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']

theorem mulLtPow_6 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (hE : E ≠ 0) (hN : N ≠ 0) (hx : w x ≤ E * N ^ 2) (hy : w y < N) :
    w (x * y) < E * N ^ 3 := by
  rw [map_mul, show E * N ^ 3 = E * N ^ 2 * N by rw [mul_assoc, ← pow_succ]]
  exact mulStrictBound_16 hx hy (mul_ne_zero hE (pow_ne_zero 2 hN))

theorem mulLtN {F : Type} [Field F] (w : Valuation F Γ) (x u : F) (N : Γ)
    (hN : N ≠ 0) (hx : w x = N) (hu : w u < 1) : w (x * u) < N := by
  rw [map_mul, hx]
  calc N * w u < N * 1 := mul_lt_mul_of_pos_left hu (zero_lt_iff.2 hN)
    _ = N := mul_one N

theorem subLtT {F : Type} [Field F] (w : Valuation F Γ) (n A : F) (T : Γ)
    (h2 : w 2 < 1) (hT : T ≠ 0) (h : w (n - A) < T) (hA : w A ≤ T) : w (-n - A) < T := by
  have e : -n - A = -(n - A) - 2 * A := by ring
  rw [e]
  refine Valuation.map_sub_lt _ (by rw [Valuation.map_neg]; exact h) ?_
  have h' := mulStrictBound_16 hA h2 hT
  rw [mul_one] at h'
  rwa [map_mul, mul_comm]

theorem subStrictBound_16 {F : Type} [Field F] (w : Valuation F Γ) (T M : Γ) (hT : T ≠ 0)
    (hM : M ≠ 0) (n A C P R : F) (hP : w P = M) (hRP : w (R - P) < M) (hAb : w A ≤ T)
    (h2 : w (n * R - P * A) < T * M) (h3 : w (n * P - R * C) < T * M) :
    w (n - A) < T ∧ w (n - C) < T := by
  have hM0Impl : (0 : Γ) < M := zero_lt_iff.2 hM
  have hR : w R = M := by
    have e : R = P + (R - P) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hP]; exact hRP), hP]
  have hn : w n ≤ T := by
    have h1 : w (n * R) ≤ T * M := by
      have e : n * R = (n * R - P * A) + P * A := by ring
      rw [e]
      refine Valuation.map_add_le _ h2.le ?_
      rw [map_mul, hP, mul_comm M]
      exact mul_le_mul' hAb le_rfl
    rw [map_mul, hR] at h1
    exact (mul_le_mul_iff_of_pos_right hM0Impl).1 h1
  have hsmImpl : w (n * (R - P)) < T * M := by
    rw [map_mul]; exact mulStrictBound_16 hn hRP hT
  constructor
  · have e : P * (n - A) = (n * R - P * A) - n * (R - P) := by ring
    have h : w (P * (n - A)) < T * M := by rw [e]; exact Valuation.map_sub_lt _ h2 hsmImpl
    rw [map_mul, hP, mul_comm T M] at h
    exact (mul_lt_mul_iff_of_pos_left hM0Impl).1 h
  · have e : R * (n - C) = (n * P - R * C) + n * (R - P) := by ring
    have h : w (R * (n - C)) < T * M := by rw [e]; exact Valuation.map_add_lt _ h3 hsmImpl
    rw [map_mul, hR, mul_comm T M] at h
    exact (mul_lt_mul_iff_of_pos_left hM0Impl).1 h
theorem mulLtOne_12 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ : F)
    (h2 : w 2 < 1) (memComplSingletonIff : (2 : F) ≠ 0) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (hz : ζ ^ 8 = -1) :
    w (4 * δ ζ - ζ) < 1 := by
  have hw2Impl : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 memComplSingletonIff)
  have hmul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h; simpa only [Nat.cast_ofNat] using hA.mul g h
  have haddImpl : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := by
    intro g h; simpa only [Nat.cast_ofNat] using hA.add g h
  have hpr : w (δ 2 - 2) ≤ w 2 * w 2 := by simpa only [Nat.cast_ofNat] using hA.prime
  have hζ : w ζ = 1 := by
    have h8Impl : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow]
    exact pow_left_injective (by norm_num) h8Impl
  have hι : w (ζ ^ 4) = 1 := by rw [map_pow, hζ, one_pow]
  have hAlgebraMapIdentity_32 : (1 + ζ ^ 4) * (1 + ζ ^ 4) = 2 * ζ ^ 4 := by linear_combination hz
  have hs : w (1 + ζ ^ 4) * w (1 + ζ ^ 4) = w 2 := by
    rw [← map_mul, hAlgebraMapIdentity_32, map_mul, hι, mul_one]
  have hs1 : w (1 + ζ ^ 4) ≤ 1 := Valuation.map_add_le _ (le_of_eq (map_one w)) (le_of_eq hι)
  have hs0 : w (1 + ζ ^ 4) < 1 := by
    by_contra h
    have h' : 1 ≤ w (1 + ζ ^ 4) := le_of_not_gt h
    have h'' := mul_le_mul' h' h'
    rw [one_mul, hs] at h''
    exact absurd h2 (not_lt.2 h'')
  have hd1Impl : w (δ 1) ≤ w 2 := by
    have h := hmul 1 1
    rwa [show δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 by rw [mul_one]; ring, Valuation.map_neg,
      map_one, mul_one, mul_one] at h
  have e1 := hmul (1 + ζ ^ 4) (1 + ζ ^ 4)
  rw [hAlgebraMapIdentity_32, hs] at e1
  have e2 := haddImpl 1 (ζ ^ 4)
  rw [map_one, hι, max_self, mul_one] at e2
  have e3Impl := hmul 2 (ζ ^ 4)
  rw [hι, mul_one] at e3Impl
  have key : 2 * ζ ^ 4 * (δ (ζ ^ 4) - 1) =
      (δ (2 * ζ ^ 4) - 2 * δ (ζ ^ 4) - ζ ^ 4 * δ 2) -
      (δ (2 * ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4)) -
      2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) - 2 * (1 + ζ ^ 4) * δ 1 +
      ζ ^ 4 * (δ 2 - 2) := by ring
  have hb : w (2 * ζ ^ 4 * (δ (ζ ^ 4) - 1)) ≤ w 2 * w 2 := by
    rw [key]
    have t2 : w (2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4))) ≤ w 2 * w 2 := by
      rw [map_mul, map_mul]
      calc w 2 * w (1 + ζ ^ 4) * w (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) ≤ w 2 * 1 * w 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hs1) e2
        _ = w 2 * w 2 := by rw [mul_one]
    have t3Impl : w (2 * (1 + ζ ^ 4) * δ 1) ≤ w 2 * w 2 := by
      rw [map_mul, map_mul]
      calc w 2 * w (1 + ζ ^ 4) * w (δ 1) ≤ w 2 * 1 * w 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hs1) hd1Impl
        _ = w 2 * w 2 := by rw [mul_one]
    have univPiFinset : w (ζ ^ 4 * (δ 2 - 2)) ≤ w 2 * w 2 := by rw [map_mul, hι, one_mul]; exact hpr
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _
      (Valuation.map_sub_le _ e3Impl e1) t2) t3Impl) univPiFinset
  have hdi : w (δ (ζ ^ 4) - 1) ≤ w 2 := by
    rw [map_mul, map_mul, hι, mul_one] at hb
    exact (mul_le_mul_iff_of_pos_left hw2Impl).1 hb
  have f1 := hmul ζ ζ
  simp only [hζ, mul_one] at f1
  have f2 := hmul (ζ * ζ) (ζ * ζ)
  rw [show ζ * ζ * (ζ * ζ) = ζ ^ 4 by ring] at f2
  simp only [map_mul, hζ, mul_one] at f2
  have hOneLeInvIdentity : w (1 - ζ ^ 4) < 1 := by
    rw [show 1 - ζ ^ 4 = 2 - (1 + ζ ^ 4) by ring]
    exact Valuation.map_sub_lt _ h2 hs0
  have key2Impl : ζ ^ 3 * (4 * δ ζ - ζ) = (δ (ζ ^ 4) - 1) -
      (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) -
      2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) + (1 - ζ ^ 4) := by ring
  have hb2 : w (ζ ^ 3 * (4 * δ ζ - ζ)) < 1 := by
    rw [key2Impl]
    have t1 : w (δ (ζ ^ 4) - 1) < 1 := lt_of_le_of_lt hdi h2
    have t2 : w (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) < 1 :=
      lt_of_le_of_lt f2 h2
    have t3Impl : w (2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ)) < 1 := by
      simp only [map_mul, hζ, mul_one]
      exact (mul_le_of_le_one_right zero_le (f1.trans h2.le)).trans_lt h2
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _ t1 t2) t3Impl) hOneLeInvIdentity
  rwa [map_mul, map_pow, hζ, one_pow, one_mul] at hb2

theorem mulStrictBound_41 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ x : F)
    (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (hζ : w ζ = 1) (hx : w x ≠ 0) :
    w (4 * (δ (ζ * x) - ζ * δ x - x * δ ζ)) < w x := by
  have hm : w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ w 2 * (w ζ * w x) := by
    simpa only [Nat.cast_ofNat] using hA.mul ζ x
  rw [hζ, one_mul] at hm
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    have h := mul_le_mul' h2.le h2.le
    rwa [one_mul] at h
  rw [map_mul]
  calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (w 2 * w x) := mul_le_mul' h4 hm
    _ = w 2 * w x := one_mul _
    _ < 1 * w x := mul_lt_mul_of_pos_right h2 (zero_lt_iff.2 hx)
    _ = w x := one_mul _

theorem mulEqPow_71 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    scaledDifferentialMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 0 =
      ζ ^ 2 * (-(scaledDifferentialMinor D δ (equivPermLam 0 a) 0) - equivPermLam 0 a 2 * coordinateWronskian D (equivPermLam 0 a) 1 3) -
      ζ * (coordinateWronskian D a 1 3 * (a 2 * (4 * δ ζ - ζ)) +
        coordinateWronskian D a 1 2 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) +
        coordinateWronskian D a 2 3 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ))) := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, equivPermLam, existsFrameFlat, coordinateWronskian, hD]
  ring

theorem mulEqAdd_136 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    scaledDifferentialMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 1 =
      ζ * (scaledDifferentialMinor D δ (equivPermLam 3 a) 0 - equivPermLam 3 a 2 * coordinateWronskian D (equivPermLam 3 a) 1 3) +
      coordinateWronskian D a 0 2 * (a 1 * (4 * δ ζ - ζ) + 4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, equivPermLam, existsFrameFlat, coordinateWronskian, hD]
  ring

theorem mulEqPow_87 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    scaledDifferentialMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 2 =
      ζ ^ 2 * (-(scaledDifferentialMinor D δ (equivPermLam 2 a) 0) - equivPermLam 2 a 2 * coordinateWronskian D (equivPermLam 2 a) 1 3) +
      ζ * (coordinateWronskian D a 1 3 * (a 0 * (4 * δ ζ - ζ)) +
        coordinateWronskian D a 1 0 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) +
        coordinateWronskian D a 0 3 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ))) := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, equivPermLam, existsFrameFlat, coordinateWronskian, hD]
  ring

theorem mulEqAdd_95 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    scaledDifferentialMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 3 =
      ζ * (scaledDifferentialMinor D δ (equivPermLam 1 a) 0 - equivPermLam 1 a 2 * coordinateWronskian D (equivPermLam 1 a) 1 3) -
      coordinateWronskian D a 0 2 * (a 3 * (4 * δ ζ - ζ) + 4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, equivPermLam, existsFrameFlat, coordinateWronskian, hD]
  ring

theorem powIdentity_710 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a)
    (detFinThree_14 : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 ^ 2 +
        (equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3) * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3)) <
          maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 6 ∧
      S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 * (equivPermLam k a 0 ^ 4 - equivPermLam k a 2 ^ 4) -
        (equivPermLam k a 0 ^ 4 - equivPermLam k a 1 ^ 4) * (equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3)) <
          maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7)
    (hr3Impl : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 * (equivPermLam k a 0 ^ 4 - equivPermLam k a 1 ^ 4) -
        (equivPermLam k a 0 ^ 4 - equivPermLam k a 2 ^ 4) * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3)) <
          maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7) :
    S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
  set w := S.finsuppStrictBound with hw
  set δ := S.δ0 with hδ
  set ζ : F := algebraMap K F z with aevalInProof_102
  set N := maxCoordinateValuation w a with hXIdentity_2
  set E := maxWronskianRatio D w a with hBallIdentity_2
  have h2 : w 2 < 1 := by simpa only [Nat.cast_ofNat] using S.small
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hA0Impl : IsHomogeneousSubalgebraCondition 2 w δ := S.subgroupEquivIdentity
  have hZBound_5 : ζ ^ 8 = -1 := by rw [aevalInProof_102, ← map_pow, hz, map_neg, map_one]
  have hζ : w ζ = 1 := by
    have h8Impl : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, hZBound_5, Valuation.map_neg, map_one, one_pow]
    exact pow_left_injective (by norm_num) h8Impl
  have aevalMvPolynomial_21 : ∀ x, D (ζ * x) = ζ * D x := by
    intro x
    rw [Derivation.leibniz, aevalInProof_102, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have hN : N ≠ 0 := by rw [← hallImpl 0]; exact (Valuation.ne_zero_iff w).2 (hs.ne 0)
  have hplImpl : ∀ i j, w (coordinateWronskian D a i j) ≤ E * N ^ 2 := powBoundInProof_1518 D w a hN
  have hE : E ≠ 0 := by
    intro h0
    have h := hplImpl 0 1
    rw [h0, zero_mul] at h
    exact hs.atTopAlgebraMap 0 1 (by decide) ((Valuation.zero_iff w).1 (le_antisymm h zero_le))
  have hT : E * N ^ 3 ≠ 0 := mul_ne_zero hE (pow_ne_zero 3 hN)
  have hPowBound_4 : E * N ^ 3 = N * (E * N ^ 2) := by rw [mul_left_comm, ← pow_succ']
  have hLeTransIdentity_84 : w (a 1 ^ 4 - a 2 ^ 4) ≤ N ^ 4 :=
    Valuation.map_sub_le _ (le_of_eq (by rw [map_pow, hallImpl 1]))
      (le_of_eq (by rw [map_pow, hallImpl 2]))
  by_contra hNeInProof
  have hlt : w (a 1 ^ 4 - a 2 ^ 4) < N ^ 4 := lt_of_le_of_ne hLeTransIdentity_84 hNeInProof
  obtain ⟨h01Impl, hAddSubgroupBound⟩ := powIdentity_721 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX
    hjm hnuImpl hallImpl detFinThree_14 hr3Impl
  have hNDistinct : (0 : Γ) < N ^ 8 := zero_lt_iff.2 (pow_ne_zero _ hN)
  have hsq : w ((a 1 ^ 4 - a 2 ^ 4) ^ 2) < N ^ 8 := by
    rw [map_pow, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]]
    exact pow_lt_pow_left₀ hlt zero_le two_ne_zero
  have htwImpl : ∀ x y : F, w x = N → w y = N → w (2 * (x ^ 4 * y ^ 4)) < N ^ 8 := by
    intro x y hx hy
    rw [map_mul, map_mul, map_pow, map_pow, hx, hy, ← pow_add]
    calc w 2 * N ^ (4 + 4) < 1 * N ^ (4 + 4) := mul_lt_mul_of_pos_right h2 hNDistinct
      _ = N ^ 8 := one_mul _
  have hPowEqMulLeMulOfNonnegRight_7 : w (a 1 ^ 8 + a 2 ^ 8) < N ^ 8 := by
    rw [show a 1 ^ 8 + a 2 ^ 8 = (a 1 ^ 4 - a 2 ^ 4) ^ 2 + 2 * (a 1 ^ 4 * a 2 ^ 4) by ring]
    exact Valuation.map_add_lt _ hsq (htwImpl _ _ (hallImpl 1) (hallImpl 2))
  have hAddNeZero_2 : w (a 0 ^ 4 - a 3 ^ 4) < N ^ 4 := by
    have e : (a 0 ^ 4 - a 3 ^ 4) ^ 2 =
        (a 1 ^ 4 - a 2 ^ 4) ^ 2 + 2 * (a 1 ^ 4 * a 2 ^ 4) - 2 * (a 0 ^ 4 * a 3 ^ 4) := by
      linear_combination hs.eq
    have h : w ((a 0 ^ 4 - a 3 ^ 4) ^ 2) < N ^ 8 := by
      rw [e]
      exact Valuation.map_sub_lt _ (Valuation.map_add_lt _ hsq (htwImpl _ _ (hallImpl 1) (hallImpl 2)))
        (htwImpl _ _ (hallImpl 0) (hallImpl 3))
    rw [map_pow, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at h
    exact lt_of_pow_lt_pow_left₀ 2 zero_le h
  have h23 : w (a 2 ^ 4 - a 3 ^ 4) = N ^ 4 := by
    have hl : w (a 0 ^ 4 - a 3 ^ 4) < w (a 0 ^ 4 - a 2 ^ 4) := by rw [hAddSubgroupBound]; exact hAddNeZero_2
    rw [show a 2 ^ 4 - a 3 ^ 4 = (a 0 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) by ring,
      w.map_sub_eq_of_lt_right hl, hAddSubgroupBound]
  have coneInProof_46 : ∀ kkImpl : Fin 4, w (equivPermLam kkImpl a 0 ^ 4 - equivPermLam kkImpl a 1 ^ 4) = N ^ 4 := by
    intro kkImpl
    fin_cases kkImpl <;> simp [equivPermLam, existsFrameFlat] <;>
      first | exact h01Impl | exact h23 | (rw [Valuation.map_sub_swap]; exact h01Impl) |
        (rw [Valuation.map_sub_swap]; exact h23)
  have hDetFinThree_34 : ∀ kkImpl : Fin 4, w ((equivPermLam kkImpl a 0 ^ 4 - equivPermLam kkImpl a 2 ^ 4) -
      (equivPermLam kkImpl a 0 ^ 4 - equivPermLam kkImpl a 1 ^ 4)) < N ^ 4 := by
    intro kkImpl
    rw [show ∀ x y t : F, (x - t) - (x - y) = y - t from fun x y t => by ring]
    fin_cases kkImpl <;> simp [equivPermLam, existsFrameFlat] <;>
      first | exact hlt | exact hAddNeZero_2 | (rw [Valuation.map_sub_swap]; exact hlt) |
        (rw [Valuation.map_sub_swap]; exact hAddNeZero_2)
  have hkN : ∀ kkImpl i, w (equivPermLam kkImpl a i) = N := by
    intro kkImpl i
    obtain ⟨j, hj⟩ := existsFinCases_2 a kkImpl i
    rw [hj]; exact hallImpl j
  have hPowIdentity_218 : ∀ kkImpl i j, w (coordinateWronskian D (equivPermLam kkImpl a) i j) ≤ E * N ^ 2 := fun kkImpl =>
    powBoundInProof_1302 D w a (equivPermLam kkImpl a) hN (existsFinCases_2 a kkImpl)
  have hCoefEqSumNonneg : ∀ kkImpl, w (equivPermLam kkImpl a 2 * coordinateWronskian D (equivPermLam kkImpl a) 1 3) ≤ E * N ^ 3 := fun kkImpl =>
    mulLePow_98 w _ _ N E (hkN kkImpl 2) (hPowIdentity_218 kkImpl 1 3)
  have hrel : ∀ kkImpl, w (scaledDifferentialMinor D δ (equivPermLam kkImpl a) 0 - equivPermLam kkImpl a 2 * coordinateWronskian D (equivPermLam kkImpl a) 1 3) <
      E * N ^ 3 ∧ w (scaledDifferentialMinor D δ (equivPermLam kkImpl a) 0 - equivPermLam kkImpl a 1 * coordinateWronskian D (equivPermLam kkImpl a) 2 3) <
      E * N ^ 3 := by
    intro kkImpl
    have e7Impl : E * N ^ 7 = E * N ^ 3 * N ^ 4 := by rw [mul_assoc, ← pow_add]
    have h2' := (detFinThree_14 kkImpl).2
    have h3Impl := hr3Impl kkImpl
    rw [e7Impl] at h2' h3Impl
    exact subStrictBound_16 w (E * N ^ 3) (N ^ 4) hT (pow_ne_zero _ hN) _ _ _ _ _ (coneInProof_46 kkImpl)
      (hDetFinThree_34 kkImpl) (hCoefEqSumNonneg kkImpl) h2' h3Impl
  have hPowEqBy_553 : w (coordinateWronskian D a 1 2) < E * N ^ 2 := by
    obtain ⟨hLtOfLtOfLeDistinct, hAlgebraMapNeMapZero⟩ := hrel 0
    have e : a 3 * coordinateWronskian D a 1 2 =
        (scaledDifferentialMinor D δ (equivPermLam 0 a) 0 - equivPermLam 0 a 1 * coordinateWronskian D (equivPermLam 0 a) 2 3) -
        (scaledDifferentialMinor D δ (equivPermLam 0 a) 0 - equivPermLam 0 a 2 * coordinateWronskian D (equivPermLam 0 a) 1 3) := by
      simp only [equivPermLam, coordinateWronskian, Matrix.cons_val_zero]; ring
    have h : w (a 3 * coordinateWronskian D a 1 2) < E * N ^ 3 := by
      rw [e]; exact Valuation.map_sub_lt _ hAlgebraMapNeMapZero hLtOfLtOfLeDistinct
    rw [map_mul, hallImpl 3, hPowBound_4] at h
    exact (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hN)).1 h
  have hPowEqBy_326 : w (coordinateWronskian D a 0 3) < E * N ^ 2 := by
    obtain ⟨hA1, hcomapImpl⟩ := hrel 1
    have e : a 2 * coordinateWronskian D a 0 3 =
        (scaledDifferentialMinor D δ (equivPermLam 1 a) 0 - equivPermLam 1 a 1 * coordinateWronskian D (equivPermLam 1 a) 2 3) -
        (scaledDifferentialMinor D δ (equivPermLam 1 a) 0 - equivPermLam 1 a 2 * coordinateWronskian D (equivPermLam 1 a) 1 3) := by
      simp [equivPermLam, coordinateWronskian]; ring
    have h : w (a 2 * coordinateWronskian D a 0 3) < E * N ^ 3 := by
      rw [e]; exact Valuation.map_sub_lt _ hcomapImpl hA1
    rw [map_mul, hallImpl 2, hPowBound_4] at h
    exact (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hN)).1 h
  have hu : w (4 * δ ζ - ζ) < 1 := mulLtOne_12 w δ ζ h2 memComplSingletonIff hA0Impl hZBound_5
  have hr1 : w (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) < N := by
    rw [← hallImpl 1]
    exact mulStrictBound_41 w δ ζ (a 1) h2 hA0Impl hζ (by rw [hallImpl 1]; exact hN)
  have hMulEqBy_36 : w (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) < N := by
    rw [← hallImpl 3]
    exact mulStrictBound_41 w δ ζ (a 3) h2 hA0Impl hζ (by rw [hallImpl 3]; exact hN)
  have hau : ∀ i, w (a i * (4 * δ ζ - ζ)) < N := fun i =>
    mulLtN w _ _ N hN (hallImpl i) hu
  have smImpl : ∀ x y : F, w x ≤ E * N ^ 2 → w y < N → w (x * y) < E * N ^ 3 :=
    fun x y => mulLtPow_6 w x y N E hE hN
  have hz2 : ∀ x : F, w (ζ ^ 2 * x) = w x := fun x => by rw [map_mul, map_pow, hζ, one_pow, one_mul]
  have hz1Impl : ∀ x : F, w (ζ * x) = w x := fun x => by rw [map_mul, hζ, one_mul]
  have hm0 : w (scaledDifferentialMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 0) < E * N ^ 3 := by
    rw [mulEqPow_71 D δ a ζ aevalMvPolynomial_21]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [hz2]; exact subLtT w _ _ _ h2 hT (hrel 0).1 (hCoefEqSumNonneg 0)
    · rw [hz1Impl]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (smImpl _ _ (hplImpl 1 3) (hau 2))
        (smImpl _ _ (hplImpl 1 2) hMulEqBy_36)) (smImpl _ _ (hplImpl 2 3) hr1)
  have hm1 : w (scaledDifferentialMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 1) < E * N ^ 3 := by
    rw [mulEqAdd_136 D δ a ζ aevalMvPolynomial_21]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [hz1Impl]; exact (hrel 3).1
    · exact smImpl _ _ (hplImpl 0 2) (Valuation.map_add_lt _ (hau 1) hr1)
  have hm2Impl : w (scaledDifferentialMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 2) < E * N ^ 3 := by
    rw [mulEqPow_87 D δ a ζ aevalMvPolynomial_21]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [hz2]; exact subLtT w _ _ _ h2 hT (hrel 2).1 (hCoefEqSumNonneg 2)
    · rw [hz1Impl]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (smImpl _ _ (hplImpl 1 3) (hau 0))
        (smImpl _ _ (hplImpl 1 0) hMulEqBy_36)) (smImpl _ _ (hplImpl 0 3) hr1)
  have hMBound : w (scaledDifferentialMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 3) < E * N ^ 3 := by
    rw [mulEqAdd_95 D δ a ζ aevalMvPolynomial_21]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [hz1Impl]; exact (hrel 1).1
    · exact smImpl _ _ (hplImpl 0 2) (Valuation.map_add_lt _ (hau 3) hMulEqBy_36)
  apply ho.1
  refine ⟨(2, false), ?_⟩
  have hch : subMemSubmodule a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := rfl
  rw [hch]
  set b : Fin 4 → F := ![a 0, ζ * a 3, a 2, ζ * a 1] with hBEqMatrix
  have isIntegralAdjoin_72 : ∀ i, w (b i) = N := by
    intro i
    fin_cases i <;> simp [hBEqMatrix, hz1Impl, hallImpl]
  have hMem_21 : maxCoordinateValuation w b = N := nIdentity_42 w b N isIntegralAdjoin_72
  have hem : firstPairValuationRatio w b = 1 := oneIdentity_404 w b N isIntegralAdjoin_72 hN
  have valuationCondition_95 : ∀ i, w (existsFrameFlat b i) = N := by
    intro i
    fin_cases i <;> simp [existsFrameFlat, isIntegralAdjoin_72]
  have hComputableGt : ∀ i, D ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 0 := by
    intro i
    fin_cases i <;> simp [aevalInProof_102]
  have hc1 : ∀ i, w ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 1 := by
    intro i
    fin_cases i <;> simp [hζ]
  have rangeConsConsEmpty : ∀ i, (![0, 3, 2, 1] : Fin 4 → Fin 4) ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) = i := by
    intro i
    fin_cases i <;> rfl
  have hbf : b =
      fun k => (![1, ζ, 1, ζ] : Fin 4 → F) k * a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) := by
    rw [hBEqMatrix]
    funext k
    fin_cases k <;> simp
  have hwb : ∀ i j, w (coordinateWronskian D b i j) =
      w (coordinateWronskian D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j)) := by
    intro i j
    rw [hbf, mulIdentity_906 D a _ _ hComputableGt, map_mul, map_mul, hc1, hc1, one_mul, one_mul]
  have hPowEqBy_113 : ∀ i j, w (coordinateWronskian D b i j) ≤ maxWronskianRatio D w b * N ^ 2 := by
    intro i j
    rw [← hMem_21]
    exact powBoundInProof_1518 D w b (by rw [hMem_21]; exact hN) i j
  have hEb : E ≤ maxWronskianRatio D w b := by
    refine yBound_7 D w a (maxWronskianRatio D w b) hN fun i j => ?_
    have h := hPowEqBy_113 ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j)
    rwa [hwb, rangeConsConsEmpty, rangeConsConsEmpty] at h
  have hnn : pairedWronskianRatio D w b < maxWronskianRatio D w b := by
    unfold pairedWronskianRatio
    rw [hMem_21, div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN)), hwb, hwb]
    have h21 : w (coordinateWronskian D a 2 1) = w (coordinateWronskian D a 1 2) := by
      rw [show coordinateWronskian D a 2 1 = -coordinateWronskian D a 1 2 by unfold coordinateWronskian; ring, Valuation.map_neg]
    refine max_lt ?_ ?_
    · exact lt_of_lt_of_le (show w (coordinateWronskian D a 0 3) < E * N ^ 2 from hPowEqBy_326) (mul_le_mul' hEb le_rfl)
    · refine lt_of_lt_of_le ?_ (mul_le_mul' hEb le_rfl)
      show w (coordinateWronskian D a 2 1) < E * N ^ 2
      rw [h21]; exact hPowEqBy_553
  have hByIdentity_333 : maxScaledMinorRatio D w δ b < maxWronskianRatio D w b := by
    refine lt_of_lt_of_le ?_ hEb
    unfold maxScaledMinorRatio
    rw [Finset.sup_lt_iff (lt_of_le_of_lt bot_le (zero_lt_iff.2 hE))]
    intro k _
    unfold scaledMinorValuationRatio
    rw [hMem_21, div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero 3 hN))]
    fin_cases k
    · exact hm0
    · exact hm1
    · exact hm2Impl
    · exact hMBound
  unfold ToMultisetCondition
  rw [ite_eq_right (by rw [hem]; exact lt_irrefl 1)]
  refine ⟨oneIdentity_404 w (existsFrameFlat b) N valuationCondition_95 hN, ?_, hnn, hByIdentity_333⟩
  unfold eighthPowerGapRatio
  rw [hMem_21, div_lt_one₀ hNDistinct]
  have hbe : eighthPowerDifference b = a 1 ^ 8 + a 2 ^ 8 := by
    show a 0 ^ 8 - (ζ * a 3) ^ 8 = a 1 ^ 8 + a 2 ^ 8
    rw [mul_pow, hZBound_5]
    linear_combination hs.eq
  rw [hbe]
  exact hPowEqMulLeMulOfNonnegRight_7

theorem mulStrictBound_31 {a b c d : Γ} (h1 : a ≤ b) (h2 : c < d) (hb : b ≠ 0) :
    a * c < b * d :=
  lt_of_le_of_lt (mul_le_mul' h1 (le_refl c)) (mul_lt_mul_of_pos_left h2 (zero_lt_iff.mpr hb))

theorem cLtD {a c d : Γ} (h : a * c < a * d) (ha : a ≠ 0) : c < d :=
  lt_of_mul_lt_mul_of_le₀ h (zero_lt_iff.mpr ha) le_rfl

theorem mulLtM {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {y : F} {M : Γ} (hy : w y ≤ M) (hM : M ≠ 0) : w (2 * y) < M := by
  rw [map_mul]
  calc w 2 * w y < 1 * M := by
        rw [mul_comm (w 2), mul_comm 1]; exact mulStrictBound_31 hy h2 hM
    _ = M := one_mul M

theorem powIdentity_589 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {X Q y : F} {M : Γ} (hM : M ≠ 0) (hQ : w Q = M ^ 4) (hy : w y ≤ M ^ 8)
    (hX : X - Q ^ 2 = 2 * y) : w X = M ^ 8 := by
  have hQ2Impl : w (Q ^ 2) = M ^ 8 := by rw [map_pow, hQ, ← pow_mul]
  rw [← hQ2Impl]
  apply Valuation.map_eq_of_sub_lt
  rw [hX, hQ2Impl]
  exact mulLtM w h2 hy (pow_ne_zero _ hM)

theorem mulLtE_2 {F : Type} [Field F] (w : Valuation F Γ) {x y U V e : F}
    {M E : Γ} (hU : w U = M) (hV : w V = M) (hM : M ≠ 0)
    (hs : w (x * U - y * V) < E * M) (hx : w (x - e * V) < E) : w (y - e * U) < E := by
  have hidImpl : V * (y - e * U) = U * (x - e * V) - (x * U - y * V) := by ring
  have h1 : w (U * (x - e * V)) < M * E := by
    rw [map_mul, hU]; exact mul_lt_mul_of_pos_left hx (zero_lt_iff.mpr hM)
  have h2 : w (V * (y - e * U)) < M * E := by
    rw [hidImpl]; exact Valuation.map_sub_lt _ h1 (by rw [mul_comm M E]; exact hs)
  rw [map_mul, hV] at h2
  exact cLtD (by simpa using h2) hM

theorem mulLtE {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {x e U : F} {E : Γ} (hE : E ≠ 0) (he : w e * w U ≤ E) (hx : w (x - e * U) < E) :
    w (-x - e * U) < E := by
  have hidImpl : -x - e * U = -(x - e * U) - 2 * (e * U) := by ring
  rw [hidImpl]
  refine Valuation.map_sub_lt _ (by rw [Valuation.map_neg]; exact hx) ?_
  exact mulLtM w h2 (by rw [map_mul]; exact he) hE

theorem lamGtLtE {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {x y e lamGt generalPositionGt hPowIdentity_18 : F} {E : Γ} (hE : E ≠ 0) (he : w e * w generalPositionGt ≤ E)
    (hx : w (x - e * (lamGt + generalPositionGt)) < E) (hy : w (y - e * (generalPositionGt + hPowIdentity_18)) < E) :
    w (x + y - e * (lamGt + hPowIdentity_18)) < E := by
  have hidImpl : x + y - e * (lamGt + hPowIdentity_18) =
      (x - e * (lamGt + generalPositionGt)) + (y - e * (generalPositionGt + hPowIdentity_18)) + 2 * (e * generalPositionGt) := by ring
  rw [hidImpl]
  exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hx hy)
    (mulLtM w h2 (by rw [map_mul]; exact he) hE)

theorem powStrictBound_55 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x0 x1 x2Impl powBoundInProof_2 hNonnegativeEqKey hNonnegativeEqLeMaxRight n : F) {N E : Γ} (hN : N ≠ 0) (hE : E ≠ 0)
    (hx0 : w x0 = N) (hx1 : w x1 = N) (hx2 : w x2Impl = N) (hx3 : w powBoundInProof_2 = N)
    (heq : x0 ^ 8 + powBoundInProof_2 ^ 8 = x1 ^ 8 + x2Impl ^ 8)
    (hPowBound_90 : w hNonnegativeEqKey ≤ E * N ^ 2) (hPowBound_93 : w hNonnegativeEqLeMaxRight ≤ E * N ^ 2)
    (h1 : w (n * (x0 ^ 4 - x2Impl ^ 4) - (x0 ^ 4 - x1 ^ 4) * (x2Impl * hNonnegativeEqKey)) < E * N ^ 7)
    (h3 : w (n * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - x2Impl ^ 4) * (x1 * hNonnegativeEqLeMaxRight)) < E * N ^ 7) :
    w (hNonnegativeEqKey / (x1 * powBoundInProof_2) * (x2Impl ^ 8 + powBoundInProof_2 ^ 8) - hNonnegativeEqLeMaxRight / (x2Impl * powBoundInProof_2) * (x1 ^ 8 + powBoundInProof_2 ^ 8)) <
      E * N ^ 8 := by
  have hNeInProof : ∀ {x : F}, w x = N → x ≠ 0 := fun hx h0 => hN (by rw [← hx, h0, map_zero])
  have h4 : ∀ {x : F}, w x = N → w (x ^ 4) = N ^ 4 := fun hx => by rw [map_pow, hx]
  have h8Impl : ∀ {x : F}, w x = N → w (x ^ 8) = N ^ 8 := fun hx => by rw [map_pow, hx]
  have hm : ∀ {x y : F}, w x = N → w y = N → w (x ^ 4 * y ^ 4) = N ^ 8 := fun hx hy => by
    rw [map_mul, h4 hx, h4 hy, ← pow_add]
  have hP : w (x0 ^ 4 - x1 ^ 4) ≤ N ^ 4 := Valuation.map_sub_le _ (h4 hx0).le (h4 hx1).le
  have hR : w (x0 ^ 4 - x2Impl ^ 4) ≤ N ^ 4 := Valuation.map_sub_le _ (h4 hx0).le (h4 hx2).le
  have hHahnSeriesIdentity : w (x0 ^ 4 * x1 ^ 4 + powBoundInProof_2 ^ 8 - x1 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hm hx0 hx1).le (h8Impl hx3).le) (h8Impl hx1).le
  have hOneIdentity_12 : w (x0 ^ 4 * x2Impl ^ 4 + powBoundInProof_2 ^ 8 - x2Impl ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hm hx0 hx2).le (h8Impl hx3).le) (h8Impl hx2).le
  have hA : w (x2Impl * hNonnegativeEqKey) ≤ E * N ^ 3 := by
    rw [map_mul, hx2]
    calc N * w hNonnegativeEqKey ≤ N * (E * N ^ 2) := mul_le_mul' (le_refl N) hPowBound_90
      _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']
  have hC : w (x1 * hNonnegativeEqLeMaxRight) ≤ E * N ^ 3 := by
    rw [map_mul, hx1]
    calc N * w hNonnegativeEqLeMaxRight ≤ N * (E * N ^ 2) := mul_le_mul' (le_refl N) hPowBound_93
      _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']
  have hZImpl : w (x2Impl * hNonnegativeEqKey * (x0 ^ 4 * x1 ^ 4 + powBoundInProof_2 ^ 8 - x1 ^ 8) -
      x1 * hNonnegativeEqLeMaxRight * (x0 ^ 4 * x2Impl ^ 4 + powBoundInProof_2 ^ 8 - x2Impl ^ 8)) ≤ E * N ^ 11 := by
    have e11 : E * N ^ 3 * N ^ 8 = E * N ^ 11 := by rw [mul_assoc, ← pow_add]
    apply Valuation.map_sub_le
    · rw [map_mul, ← e11]; exact mul_le_mul' hA hHahnSeriesIdentity
    · rw [map_mul, ← e11]; exact mul_le_mul' hC hOneIdentity_12
  have e11 : N ^ 4 * (E * N ^ 7) = E * N ^ 11 := by rw [mul_left_comm, ← pow_add]
  have primesInProof_23 : E * N ^ 11 ≠ 0 := mul_ne_zero hE (pow_ne_zero _ hN)
  have hX : w (x2Impl * hNonnegativeEqKey * (x2Impl ^ 8 + powBoundInProof_2 ^ 8) - x1 * hNonnegativeEqLeMaxRight * (x1 ^ 8 + powBoundInProof_2 ^ 8)) < E * N ^ 11 := by
    have hidImpl : x2Impl * hNonnegativeEqKey * (x2Impl ^ 8 + powBoundInProof_2 ^ 8) - x1 * hNonnegativeEqLeMaxRight * (x1 ^ 8 + powBoundInProof_2 ^ 8) =
        -(x0 ^ 4 - x1 ^ 4) * (n * (x0 ^ 4 - x2Impl ^ 4) - (x0 ^ 4 - x1 ^ 4) * (x2Impl * hNonnegativeEqKey)) +
        (x0 ^ 4 - x2Impl ^ 4) * (n * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - x2Impl ^ 4) * (x1 * hNonnegativeEqLeMaxRight)) +
        2 * (x2Impl * hNonnegativeEqKey * (x0 ^ 4 * x1 ^ 4 + powBoundInProof_2 ^ 8 - x1 ^ 8) -
          x1 * hNonnegativeEqLeMaxRight * (x0 ^ 4 * x2Impl ^ 4 + powBoundInProof_2 ^ 8 - x2Impl ^ 8)) := by
      linear_combination (x1 * hNonnegativeEqLeMaxRight - x2Impl * hNonnegativeEqKey) * heq
    rw [hidImpl]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) (mulLtM w h2 hZImpl primesInProof_23)
    · rw [map_mul, Valuation.map_neg, ← e11]
      exact mulStrictBound_31 hP h1 (pow_ne_zero _ hN)
    · rw [map_mul, ← e11]
      exact mulStrictBound_31 hR h3 (pow_ne_zero _ hN)
  have hdivImpl : (hNonnegativeEqKey / (x1 * powBoundInProof_2) * (x2Impl ^ 8 + powBoundInProof_2 ^ 8) - hNonnegativeEqLeMaxRight / (x2Impl * powBoundInProof_2) * (x1 ^ 8 + powBoundInProof_2 ^ 8)) *
      (x1 * x2Impl * powBoundInProof_2) = x2Impl * hNonnegativeEqKey * (x2Impl ^ 8 + powBoundInProof_2 ^ 8) - x1 * hNonnegativeEqLeMaxRight * (x1 ^ 8 + powBoundInProof_2 ^ 8) := by
    field_simp [hNeInProof hx1, hNeInProof hx2, hNeInProof hx3]
  have hPowIdentity_11 : w (x1 * x2Impl * powBoundInProof_2) = N ^ 3 := by
    rw [map_mul, map_mul, hx1, hx2, hx3, pow_three, mul_assoc]
  rw [← hdivImpl, map_mul, hPowIdentity_11] at hX
  apply cLtD (a := N ^ 3) _ (pow_ne_zero _ hN)
  have e3Impl : N ^ 3 * (E * N ^ 8) = E * N ^ 11 := by rw [mul_left_comm, ← pow_add]
  rw [e3Impl, mul_comm (N ^ 3)]
  exact hX

theorem powIdentity_1076 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (_hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X)
    (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (_hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (_hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (_pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (_hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (_hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (_hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a)
    (detFinThree_14 : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 ^ 2 +
        (equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3) * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3)) <
          maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 6 ∧
      S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 * (equivPermLam k a 0 ^ 4 - equivPermLam k a 2 ^ 4) -
        (equivPermLam k a 0 ^ 4 - equivPermLam k a 1 ^ 4) * (equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3)) <
          maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7)
    (hr3Impl : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 * (equivPermLam k a 0 ^ 4 - equivPermLam k a 1 ^ 4) -
        (equivPermLam k a 0 ^ 4 - equivPermLam k a 2 ^ 4) * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3)) <
          maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) :
    ∃ e : F, S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a := by
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  set N := maxCoordinateValuation S.finsuppStrictBound a with hNdImpl
  set E := maxWronskianRatio D S.finsuppStrictBound a with detFinThree_13
  have hN : N ≠ 0 := by rw [← hallImpl 0]; exact (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have hsup : E * N ^ 2 = Finset.univ.sup fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) := by
    have hEImpl : E = (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2)) / N ^ 2 := rfl
    rw [hEImpl]; exact div_mul_cancel₀ _ (pow_ne_zero _ hN)
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ E * N ^ 2 := fun i j => by
    rw [hsup]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hE : E ≠ 0 := by
    intro h0
    have h01Impl := hplImpl 0 1
    rw [h0, zero_mul] at h01Impl
    exact hs.atTopAlgebraMap 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm h01Impl zero_le))
  have h4 : ∀ i, S.finsuppStrictBound (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, hallImpl]
  have h8Impl : ∀ i, S.finsuppStrictBound (a i ^ 8) = N ^ 8 := fun i => by rw [map_pow, hallImpl]
  have hm : ∀ i j, S.finsuppStrictBound (a i ^ 4 * a j ^ 4) = N ^ 8 := fun i j => by
    rw [map_mul, h4, h4, ← pow_add]
  have hLeAntisymmIdentity_2 : S.finsuppStrictBound (a 0 ^ 8 + a 1 ^ 8) = N ^ 8 :=
    powIdentity_589 S.finsuppStrictBound h2 hN h1.1 (hm 0 1).le (by ring)
  have hLeAntisymmIdentity_4 : S.finsuppStrictBound (a 2 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    powIdentity_589 S.finsuppStrictBound h2 hN h1.1
      (Valuation.map_sub_le _ (Valuation.map_add_le _ (hm 0 1).le (h8Impl 3).le) (h8Impl 1).le)
      (by linear_combination (-1 : F) * hs.eq)
  have hPowIdentity_921 : S.finsuppStrictBound (a 0 ^ 8 + a 2 ^ 8) = N ^ 8 :=
    powIdentity_589 S.finsuppStrictBound h2 hN h1.2.1 (hm 0 2).le (by ring)
  have hPowIdentity_321 : S.finsuppStrictBound (a 1 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    powIdentity_589 S.finsuppStrictBound h2 hN h1.2.1
      (Valuation.map_sub_le _ (Valuation.map_add_le _ (hm 0 2).le (h8Impl 3).le) (h8Impl 2).le)
      (by linear_combination (-1 : F) * hs.eq)
  have hPowIdentity_55 : S.finsuppStrictBound (a 1 ^ 8 + a 2 ^ 8) = N ^ 8 :=
    powIdentity_589 S.finsuppStrictBound h2 hN h1.2.2 (hm 1 2).le (by ring)
  have hPowIdentity_438 : S.finsuppStrictBound (a 0 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    powIdentity_589 S.finsuppStrictBound h2 hN h1.2.2 (hm 1 2).le (by linear_combination hs.eq)
  have hu : ∀ i j, i ≠ j → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = N ^ 8 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | assumption
        | (rwa [add_comm])
  obtain ⟨L, hL⟩ : ∃ L : Fin 4 → Fin 4 → F, ∀ i j, L i j = coordinateWronskian D a i j / (a i * a j) :=
    ⟨_, fun _ _ => rfl⟩
  have hTransLtIdentity : ∀ i j, L j i = -L i j := fun i j => by
    rw [hL, hL]; simp only [coordinateWronskian]; field_simp [hs.ne i, hs.ne j]; ring
  have hResidueField_2 : ∀ i j k, L i j + L j k = L i k := fun i j k => by
    rw [hL, hL, hL]; simp only [coordinateWronskian]; field_simp [hs.ne i, hs.ne j, hs.ne k]; ring
  have hPowDistinct_15 : a 1 ^ 8 + a 3 ^ 8 ≠ 0 :=
    (Valuation.ne_zero_iff _).mp (by rw [hPowIdentity_321]; exact pow_ne_zero _ hN)
  obtain ⟨e, he⟩ : ∃ e : F, e = L 1 3 / (a 1 ^ 8 + a 3 ^ 8) := ⟨_, rfl⟩
  have hELeL : e * (a 1 ^ 8 + a 3 ^ 8) = L 1 3 := by rw [he]; exact div_mul_cancel₀ _ hPowDistinct_15
  have clsInProof_11 : S.finsuppStrictBound (L 1 3) ≤ E := by
    have hp : L 1 3 * (a 1 * a 3) = coordinateWronskian D a 1 3 := by
      rw [hL]; exact div_mul_cancel₀ _ (mul_ne_zero (hs.ne 1) (hs.ne 3))
    have hw : S.finsuppStrictBound (L 1 3) * N ^ 2 ≤ E * N ^ 2 := by
      have hq : S.finsuppStrictBound (L 1 3) * N ^ 2 = S.finsuppStrictBound (coordinateWronskian D a 1 3) := by
        rw [← hp, map_mul, map_mul, hallImpl, hallImpl, sq]
      rw [hq]; exact hplImpl 1 3
    by_contra hlt
    rw [not_le] at hlt
    exact absurd hw (not_le.mpr (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ hN))))
  have hle : S.finsuppStrictBound e * N ^ 8 ≤ E := by rw [← hPowIdentity_321, ← map_mul, hELeL]; exact clsInProof_11
  have hPowEqTrans : ∀ i, S.finsuppStrictBound e * S.finsuppStrictBound (a i ^ 8) ≤ E := fun i => by rw [h8Impl]; exact hle
  have hPowIdentity_563 : ∀ i j, i ≠ j → S.finsuppStrictBound e * S.finsuppStrictBound (a i ^ 8 + a j ^ 8) ≤ E := fun i j hij => by
    rw [hu i j hij]; exact hle
  have hNDistinct : N ^ 8 ≠ 0 := pow_ne_zero _ hN
  have hMaxEqBy_5 : S.finsuppStrictBound (L 1 3 - e * (a 1 ^ 8 + a 3 ^ 8)) < E := by
    rw [hELeL, sub_self, map_zero]; exact zero_lt_iff.mpr hE
  have c0 := powStrictBound_55 S.finsuppStrictBound h2 (a 0) (a 1) (a 2) (a 3) (coordinateWronskian D a 1 3) (coordinateWronskian D a 2 3)
    (scaledDifferentialMinor D S.δ0 a 0) hN hE (hallImpl 0) (hallImpl 1) (hallImpl 2) (hallImpl 3) hs.eq (hplImpl 1 3) (hplImpl 2 3)
    (detFinThree_14 0).2 (hr3Impl 0)
  rw [← hL, ← hL] at c0
  have hMaxEqBy_13 : S.finsuppStrictBound (L 2 3 - e * (a 2 ^ 8 + a 3 ^ 8)) < E :=
    mulLtE_2 S.finsuppStrictBound hLeAntisymmIdentity_4 hPowIdentity_321 hNDistinct c0 hMaxEqBy_5
  have hMaxEqBy_15 : S.finsuppStrictBound (L 3 2 - e * (a 3 ^ 8 + a 2 ^ 8)) < E := by
    have := mulLtE S.finsuppStrictBound h2 hE (hPowIdentity_563 2 3 (by decide)) hMaxEqBy_13
    rwa [← hTransLtIdentity, add_comm] at this
  have c1 := powStrictBound_55 S.finsuppStrictBound h2 (a 1) (a 0) (a 3) (a 2) (coordinateWronskian D a 0 2) (coordinateWronskian D a 3 2)
    (scaledDifferentialMinor D S.δ0 (equivPermLam 1 a) 0) hN hE (hallImpl 1) (hallImpl 0) (hallImpl 3) (hallImpl 2)
    (by linear_combination (-1 : F) * hs.eq) (hplImpl 0 2) (hplImpl 3 2) (detFinThree_14 1).2 (hr3Impl 1)
  rw [← hL, ← hL, Valuation.map_sub_swap] at c1
  have hMaxLeIdentity_2 : S.finsuppStrictBound (L 0 2 - e * (a 0 ^ 8 + a 2 ^ 8)) < E :=
    mulLtE_2 S.finsuppStrictBound hPowIdentity_921 (by rw [add_comm]; exact hLeAntisymmIdentity_4) hNDistinct c1 hMaxEqBy_15
  have hMaxEqBy_8 : S.finsuppStrictBound (L 1 2 - e * (a 1 ^ 8 + a 2 ^ 8)) < E := by
    rw [← hResidueField_2 1 3 2]; exact lamGtLtE S.finsuppStrictBound h2 hE (hPowEqTrans 3) hMaxEqBy_5 hMaxEqBy_15
  have hMaxEqBy_19 : S.finsuppStrictBound (L 2 1 - e * (a 2 ^ 8 + a 1 ^ 8)) < E := by
    have := mulLtE S.finsuppStrictBound h2 hE (hPowIdentity_563 1 2 (by decide)) hMaxEqBy_8
    rwa [← hTransLtIdentity, add_comm] at this
  have hSumIdentity_21 : S.finsuppStrictBound (L 0 3 - e * (a 0 ^ 8 + a 3 ^ 8)) < E := by
    rw [← hResidueField_2 0 2 3]; exact lamGtLtE S.finsuppStrictBound h2 hE (hPowEqTrans 2) hMaxLeIdentity_2 hMaxEqBy_13
  have hPowEqBy_30 : S.finsuppStrictBound (L 0 1 - e * (a 0 ^ 8 + a 1 ^ 8)) < E := by
    rw [← hResidueField_2 0 2 1]; exact lamGtLtE S.finsuppStrictBound h2 hE (hPowEqTrans 2) hMaxLeIdentity_2 hMaxEqBy_19
  have t10 : S.finsuppStrictBound (L 1 0 - e * (a 1 ^ 8 + a 0 ^ 8)) < E := by
    have := mulLtE S.finsuppStrictBound h2 hE (hPowIdentity_563 0 1 (by decide)) hPowEqBy_30
    rwa [← hTransLtIdentity, add_comm] at this
  have hTBound_5 : S.finsuppStrictBound (L 2 0 - e * (a 2 ^ 8 + a 0 ^ 8)) < E := by
    have := mulLtE S.finsuppStrictBound h2 hE (hPowIdentity_563 0 2 (by decide)) hMaxLeIdentity_2
    rwa [← hTransLtIdentity, add_comm] at this
  have hMaxEqBy_27 : S.finsuppStrictBound (L 3 0 - e * (a 3 ^ 8 + a 0 ^ 8)) < E := by
    have := mulLtE S.finsuppStrictBound h2 hE (hPowIdentity_563 0 3 (by decide)) hSumIdentity_21
    rwa [← hTransLtIdentity, add_comm] at this
  have hMaxEqBy_17 : S.finsuppStrictBound (L 3 1 - e * (a 3 ^ 8 + a 1 ^ 8)) < E := by
    have := mulLtE S.finsuppStrictBound h2 hE (hPowIdentity_563 1 3 (by decide)) hMaxEqBy_5
    rwa [← hTransLtIdentity, add_comm] at this
  have ht : ∀ i j, i ≠ j → S.finsuppStrictBound (L i j - e * (a i ^ 8 + a j ^ 8)) < E := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | assumption
  have hOneLeMul_5 : E ≤ S.finsuppStrictBound e * N ^ 8 := by
    by_contra hlt
    rw [not_le] at hlt
    have hlt' : ∀ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
        S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) < E * N ^ 2 := by
      intro q _
      by_cases hq : q.1 = q.2
      · rw [hq, coordinateWronskian, sub_self, map_zero]
        exact zero_lt_iff.mpr (mul_ne_zero hE (pow_ne_zero _ hN))
      · have hLamIdentity_4 : S.finsuppStrictBound (L q.1 q.2) < E := by
          have hidImpl : L q.1 q.2 = (L q.1 q.2 - e * (a q.1 ^ 8 + a q.2 ^ 8)) +
              e * (a q.1 ^ 8 + a q.2 ^ 8) := by ring
          rw [hidImpl]
          refine Valuation.map_add_lt _ (ht _ _ hq) ?_
          rw [map_mul, hu _ _ hq]; exact hlt
        have hp : coordinateWronskian D a q.1 q.2 = L q.1 q.2 * (a q.1 * a q.2) := by
          rw [hL]; exact (div_mul_cancel₀ _ (mul_ne_zero (hs.ne _) (hs.ne _))).symm
        rw [hp, map_mul, map_mul, hallImpl, hallImpl, ← sq]
        exact mul_lt_mul_of_pos_right hLamIdentity_4 (zero_lt_iff.mpr (pow_ne_zero _ hN))
    have := (Finset.sup_lt_iff (zero_lt_iff.mpr (mul_ne_zero hE (pow_ne_zero _ hN)))).mpr hlt'
    rw [← hsup] at this
    exact lt_irrefl _ this
  refine ⟨e, le_antisymm hle hOneLeMul_5, fun i j hij _ _ => ⟨hu i j hij, ?_⟩⟩
  rw [← hL]
  exact ht i j hij

theorem mulStrictBound_40 {x y X Y : Γ} (hx : x < X) (hy : y ≤ Y) (hY : 0 < Y) :
    x * y < X * Y :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy zero_le) (mul_lt_mul_of_pos_right hx hY)

theorem eIdentity_33 {F : Type} [Field F] (w : Valuation F Γ) {x y x' y' z : F}
    {N E : Γ} (hN : N ≠ 0) (h : x * y - x' * y' = z) (hx : w x = N) (hx' : w x' = N)
    (hz : w z < N * E) (hy' : w y' = E) : w y = E := by
  have e1 : x * y = x' * y' + z := by linear_combination h
  have h3 : w (x * y) = N * E := by
    rw [e1, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, hx', hy']; exact hz), map_mul,
      hx', hy']
  rw [map_mul, hx] at h3
  exact mul_left_cancel₀ hN h3

theorem addLtB_3 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x y : F}
    {B : Γ} (h : w (x - y) < B) (hy : w y ≤ B) : w (x + y) < B := by
  have e : x + y = (x - y) + 2 * y := by ring
  rw [e]
  apply Valuation.map_add_lt _ h
  rw [map_mul]
  calc w 2 * w y ≤ w 2 * B := mul_le_mul_of_nonneg_left hy zero_le
    _ < 1 * B := mul_lt_mul_of_pos_right h2 (lt_of_le_of_lt zero_le h)
    _ = B := one_mul B

theorem powIdentity_570 {F : Type} [Field F] (w : Valuation F Γ) (N maxWronskianRatio : Γ)
    (hN : 0 < N) (hep : 0 < maxWronskianRatio) (h2 : w 2 < 1)
    (c0 c1 c2 c3Impl hMulEqMulNonneg_44 hMulIdentity_33 hMulEqBy_93 IsNoetherianRingIsAlgebraicCondition valuationSubringInProof_4 MatrixIntermediateFieldCondition_4 m0 m1 prodEqMul maxLeMaxRightMap : F)
    (hc0 : w c0 < N) (hc1 : w c1 = N) (hc2Impl : w c2 = N) (hc3 : w c3Impl = N)
    (hPowBound_125 : w hMulEqMulNonneg_44 ≤ maxWronskianRatio * N ^ 2) (hPowBound_103 : w hMulIdentity_33 ≤ maxWronskianRatio * N ^ 2) (hPowBound_129 : w hMulEqBy_93 ≤ maxWronskianRatio * N ^ 2)
    (hQ1Impl : w IsNoetherianRingIsAlgebraicCondition ≤ maxWronskianRatio * N ^ 2) (hQ2Impl : w valuationSubringInProof_4 ≤ maxWronskianRatio * N ^ 2) (hPowBound_80 : w MatrixIntermediateFieldCondition_4 ≤ maxWronskianRatio * N ^ 2)
    (regularOnAlgebraMap_2 : w hMulEqMulNonneg_44 < maxWronskianRatio * N ^ 2 → w hMulIdentity_33 < maxWronskianRatio * N ^ 2 → w hMulEqBy_93 < maxWronskianRatio * N ^ 2 →
      w IsNoetherianRingIsAlgebraicCondition < maxWronskianRatio * N ^ 2 → w valuationSubringInProof_4 < maxWronskianRatio * N ^ 2 → w MatrixIntermediateFieldCondition_4 < maxWronskianRatio * N ^ 2 → False)
    (hValuationSubringEqMul : c1 * valuationSubringInProof_4 - c2 * IsNoetherianRingIsAlgebraicCondition = c0 * hMulEqMulNonneg_44) (hMulIdentity_105 : c1 * MatrixIntermediateFieldCondition_4 - c3Impl * IsNoetherianRingIsAlgebraicCondition = c0 * hMulIdentity_33)
    (hValuationSubringEqMul_2 : c2 * MatrixIntermediateFieldCondition_4 - c3Impl * valuationSubringInProof_4 = c0 * hMulEqBy_93)
    (hm0 : w m0 ≤ maxWronskianRatio * N ^ 3) (hm1 : w m1 < maxWronskianRatio * N ^ 3) (hm2Impl : w prodEqMul < maxWronskianRatio * N ^ 3)
    (hMBound : w (maxLeMaxRightMap ^ 2 + c1 * c2 * IsNoetherianRingIsAlgebraicCondition * valuationSubringInProof_4) < maxWronskianRatio ^ 2 * N ^ 6)
    (detFinThree_20 : w (c0 * m0) < maxWronskianRatio * N ^ 4 → w (c1 * m1) < maxWronskianRatio * N ^ 4 → w (c2 * prodEqMul) < maxWronskianRatio * N ^ 4 →
      w (c3Impl * maxLeMaxRightMap) < maxWronskianRatio * N ^ 4)
    (hL1Impl : w (c2 ^ 7 * hMulEqMulNonneg_44 + c3Impl ^ 7 * hMulIdentity_33) < N ^ 7 * (maxWronskianRatio * N ^ 2))
    (hL2 : w (c1 ^ 7 * hMulEqMulNonneg_44 + c3Impl ^ 7 * hMulEqBy_93) < N ^ 7 * (maxWronskianRatio * N ^ 2))
    (hU : w (c1 ^ 8 + c2 ^ 8 + c3Impl ^ 8) < N ^ 8) :
    ∃ e : F, w e * N ^ 8 = maxWronskianRatio ∧
      w (hMulEqMulNonneg_44 / (c1 * c2) - e * (c1 ^ 8 + c2 ^ 8)) < maxWronskianRatio ∧
      w (hMulIdentity_33 / (c1 * c3Impl) - e * (c1 ^ 8 + c3Impl ^ 8)) < maxWronskianRatio ∧
      w (hMulEqBy_93 / (c2 * c3Impl) - e * (c2 ^ 8 + c3Impl ^ 8)) < maxWronskianRatio := by
  have inlInr : N ≠ 0 := ne_of_gt hN
  have hPowIdentity_927 : w hMulEqMulNonneg_44 = maxWronskianRatio * N ^ 2 ∨ w hMulIdentity_33 = maxWronskianRatio * N ^ 2 ∨ w hMulEqBy_93 = maxWronskianRatio * N ^ 2 ∨
      w IsNoetherianRingIsAlgebraicCondition = maxWronskianRatio * N ^ 2 ∨ w valuationSubringInProof_4 = maxWronskianRatio * N ^ 2 ∨ w MatrixIntermediateFieldCondition_4 = maxWronskianRatio * N ^ 2 := by
    by_contra hn
    simp only [not_or] at hn
    exact regularOnAlgebraMap_2 (lt_of_le_of_ne hPowBound_125 hn.1) (lt_of_le_of_ne hPowBound_103 hn.2.1)
      (lt_of_le_of_ne hPowBound_129 hn.2.2.1) (lt_of_le_of_ne hQ1Impl hn.2.2.2.1)
      (lt_of_le_of_ne hQ2Impl hn.2.2.2.2.1) (lt_of_le_of_ne hPowBound_80 hn.2.2.2.2.2)
  have hE0 : 0 < maxWronskianRatio * N ^ 2 := mul_pos hep (pow_pos hN 2)
  have heightLeFinrank : ∀ P : F, w P ≤ maxWronskianRatio * N ^ 2 → w (c0 * P) < N * (maxWronskianRatio * N ^ 2) := fun P hP => by
    rw [map_mul]; exact mulStrictBound_40 hc0 hP hE0
  have e4 : N * (maxWronskianRatio * N ^ 3) = maxWronskianRatio * N ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hByIdentity_112 : w IsNoetherianRingIsAlgebraicCondition = maxWronskianRatio * N ^ 2 → w valuationSubringInProof_4 = maxWronskianRatio * N ^ 2 → False := by
    intro e1 e2
    have hT : w (c1 * c2 * IsNoetherianRingIsAlgebraicCondition * valuationSubringInProof_4) = maxWronskianRatio ^ 2 * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, hc1, hc2Impl, e1, e2]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hMulLeMulOfNonnegLeftIdentity_13 : maxWronskianRatio * N ^ 3 ≤ w maxLeMaxRightMap := by
      by_contra hlt
      replace hlt := not_le.mp hlt
      have hsq : w (maxLeMaxRightMap ^ 2) < maxWronskianRatio ^ 2 * N ^ 6 := by
        rw [map_pow]
        calc w maxLeMaxRightMap ^ 2 < (maxWronskianRatio * N ^ 3) ^ 2 := pow_lt_pow_left₀ hlt zero_le two_ne_zero
          _ = maxWronskianRatio ^ 2 * N ^ 6 := by rw [mul_pow, ← pow_mul]
      have e : c1 * c2 * IsNoetherianRingIsAlgebraicCondition * valuationSubringInProof_4 = (maxLeMaxRightMap ^ 2 + c1 * c2 * IsNoetherianRingIsAlgebraicCondition * valuationSubringInProof_4) - maxLeMaxRightMap ^ 2 := by ring
      have hh := Valuation.map_sub_lt w hMBound hsq
      rw [← e, hT] at hh
      exact lt_irrefl _ hh
    have h0 : w (c0 * m0) < maxWronskianRatio * N ^ 4 := by
      rw [map_mul, ← e4]
      exact mulStrictBound_40 hc0 hm0 (mul_pos hep (pow_pos hN 3))
    have h1 : w (c1 * m1) < maxWronskianRatio * N ^ 4 := by
      rw [map_mul, hc1, ← e4]; exact mul_lt_mul_of_pos_left hm1 hN
    have h2' : w (c2 * prodEqMul) < maxWronskianRatio * N ^ 4 := by
      rw [map_mul, hc2Impl, ← e4]; exact mul_lt_mul_of_pos_left hm2Impl hN
    have h3 := detFinThree_20 h0 h1 h2'
    rw [map_mul, hc3, ← e4] at h3
    exact absurd h3 (not_lt.mpr (mul_le_mul_of_nonneg_left hMulLeMulOfNonnegLeftIdentity_13 zero_le))
  have hMaxEqBy_8 : w IsNoetherianRingIsAlgebraicCondition = maxWronskianRatio * N ^ 2 → w valuationSubringInProof_4 = maxWronskianRatio * N ^ 2 :=
    eIdentity_33 w inlInr hValuationSubringEqMul hc1 hc2Impl (heightLeFinrank _ hPowBound_125)
  have hMaxEqBy_19 : w valuationSubringInProof_4 = maxWronskianRatio * N ^ 2 → w IsNoetherianRingIsAlgebraicCondition = maxWronskianRatio * N ^ 2 :=
    eIdentity_33 w inlInr (by linear_combination -hValuationSubringEqMul : c2 * IsNoetherianRingIsAlgebraicCondition - c1 * valuationSubringInProof_4 = -(c0 * hMulEqMulNonneg_44))
      hc2Impl hc1 (by rw [Valuation.map_neg]; exact heightLeFinrank _ hPowBound_125)
  have hMaxEqBy_17 : w MatrixIntermediateFieldCondition_4 = maxWronskianRatio * N ^ 2 → w IsNoetherianRingIsAlgebraicCondition = maxWronskianRatio * N ^ 2 :=
    eIdentity_33 w inlInr (by linear_combination -hMulIdentity_105 : c3Impl * IsNoetherianRingIsAlgebraicCondition - c1 * MatrixIntermediateFieldCondition_4 = -(c0 * hMulIdentity_33))
      hc3 hc1 (by rw [Valuation.map_neg]; exact heightLeFinrank _ hPowBound_103)
  have hMaxEqBy_15 : w MatrixIntermediateFieldCondition_4 = maxWronskianRatio * N ^ 2 → w valuationSubringInProof_4 = maxWronskianRatio * N ^ 2 :=
    eIdentity_33 w inlInr (by linear_combination -hValuationSubringEqMul_2 : c3Impl * valuationSubringInProof_4 - c2 * MatrixIntermediateFieldCondition_4 = -(c0 * hMulEqBy_93))
      hc3 hc2Impl (by rw [Valuation.map_neg]; exact heightLeFinrank _ hPowBound_129)
  have extInProof_21 : N ^ 7 ≠ 0 := pow_ne_zero 7 inlInr
  have hPowIdentity_414 : w hMulEqMulNonneg_44 = maxWronskianRatio * N ^ 2 := by
    rcases hPowIdentity_927 with h | h | h | h | h | h
    · exact h
    · exact eIdentity_33 w extInProof_21 (x' := c3Impl ^ 7) (y' := -hMulIdentity_33)
        (by ring : c2 ^ 7 * hMulEqMulNonneg_44 - c3Impl ^ 7 * -hMulIdentity_33 = c2 ^ 7 * hMulEqMulNonneg_44 + c3Impl ^ 7 * hMulIdentity_33)
        (by rw [map_pow, hc2Impl]) (by rw [map_pow, hc3]) hL1Impl (by rw [Valuation.map_neg, h])
    · exact eIdentity_33 w extInProof_21 (x' := c3Impl ^ 7) (y' := -hMulEqBy_93)
        (by ring : c1 ^ 7 * hMulEqMulNonneg_44 - c3Impl ^ 7 * -hMulEqBy_93 = c1 ^ 7 * hMulEqMulNonneg_44 + c3Impl ^ 7 * hMulEqBy_93)
        (by rw [map_pow, hc1]) (by rw [map_pow, hc3]) hL2 (by rw [Valuation.map_neg, h])
    · exact (hByIdentity_112 h (hMaxEqBy_8 h)).elim
    · exact (hByIdentity_112 (hMaxEqBy_19 h) h).elim
    · exact (hByIdentity_112 (hMaxEqBy_17 h) (hMaxEqBy_15 h)).elim
  have submoduleInProof_311 : c1 ≠ 0 := fun h => inlInr (by rw [← hc1, h, map_zero])
  have submoduleInProof_335 : c2 ≠ 0 := fun h => inlInr (by rw [← hc2Impl, h, map_zero])
  have hInlInrDistinct_2 : c3Impl ≠ 0 := fun h => inlInr (by rw [← hc3, h, map_zero])
  obtain ⟨e, he⟩ : ∃ e, e = hMulEqMulNonneg_44 / (c1 * c2 * c3Impl ^ 8) := ⟨_, rfl⟩
  have hP : hMulEqMulNonneg_44 = e * (c1 * c2 * c3Impl ^ 8) := by rw [he]; field_simp
  have hwe : w e * N ^ 8 = maxWronskianRatio := by
    have hw : w e * (N ^ 8 * N ^ 2) = maxWronskianRatio * N ^ 2 := by
      rw [he, map_div₀, map_mul, map_mul, map_pow, hc1, hc2Impl, hc3, hPowIdentity_414]
      rw [show N ^ 8 * N ^ 2 = N * N * N ^ 8 by simp only [pow_succ, pow_zero, one_mul]; ac_rfl]
      exact div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero inlInr inlInr) (pow_ne_zero 8 inlInr))
    rw [← mul_assoc] at hw
    exact mul_right_cancel₀ (pow_ne_zero 2 inlInr) hw
  have hByIdentity_847 : 0 < w e := by
    by_contra h
    have h0 : w e = 0 := le_antisymm (not_lt.mp h) zero_le
    rw [h0, zero_mul] at hwe
    exact hep.ne hwe
  have heU : w (e * (c1 ^ 8 + c2 ^ 8 + c3Impl ^ 8)) < maxWronskianRatio := by
    rw [map_mul, ← hwe]; exact mul_lt_mul_of_pos_left hU hByIdentity_847
  have h2InProof_5 : w (2 * (e * c3Impl ^ 8)) < maxWronskianRatio := by
    rw [map_mul, map_mul, map_pow, hc3, hwe]; exact mul_lt_of_lt_one_left hep h2
  have hR : ∀ (R c : F), w c = N → w R < N ^ 7 * (maxWronskianRatio * N ^ 2) → w (R / (c * c3Impl ^ 8)) < maxWronskianRatio := by
    intro R c hc hR'
    rw [map_div₀, map_mul, map_pow, hc, hc3, div_lt_iff₀ (mul_pos hN (pow_pos hN 8))]
    calc w R < N ^ 7 * (maxWronskianRatio * N ^ 2) := hR'
      _ = maxWronskianRatio * (N * N ^ 8) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine ⟨e, hwe, ?_, ?_, ?_⟩
  · rw [show hMulEqMulNonneg_44 / (c1 * c2) - e * (c1 ^ 8 + c2 ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + c3Impl ^ 8)) + 2 * (e * c3Impl ^ 8) by rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) h2InProof_5
  · rw [show hMulIdentity_33 / (c1 * c3Impl) - e * (c1 ^ 8 + c3Impl ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + c3Impl ^ 8)) + (c2 ^ 7 * hMulEqMulNonneg_44 + c3Impl ^ 7 * hMulIdentity_33) / (c1 * c3Impl ^ 8) by
        rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (hR _ _ hc1 hL1Impl)
  · rw [show hMulEqBy_93 / (c2 * c3Impl) - e * (c2 ^ 8 + c3Impl ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + c3Impl ^ 8)) + (c1 ^ 7 * hMulEqMulNonneg_44 + c3Impl ^ 7 * hMulEqBy_93) / (c2 * c3Impl ^ 8) by
        rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (hR _ _ hc2Impl hL2)

theorem unfoldEqInProof_68 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : coordinateWronskian D a j i = -coordinateWronskian D a i j := by
  unfold coordinateWronskian; ring

theorem mulIdentity_1092 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (s j k : Fin 4) :
    a j * coordinateWronskian D a s k - a k * coordinateWronskian D a s j = a s * coordinateWronskian D a j k := by
  unfold coordinateWronskian; ring

theorem addEqZero_44 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    a 0 * scaledDifferentialMinor D δ a 0 - a 1 * scaledDifferentialMinor D δ a 1 + a 2 * scaledDifferentialMinor D δ a 2 - a 3 * scaledDifferentialMinor D δ a 3 = 0 := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem powEqZero_59 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (r : Fin 4) :
    a 0 ^ 7 * coordinateWronskian D a r 0 - a 1 ^ 7 * coordinateWronskian D a r 1 - a 2 ^ 7 * coordinateWronskian D a r 2 +
      a 3 ^ 7 * coordinateWronskian D a r 3 = 0 := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  have h8Impl : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
      a 2 ^ 7 * D (a 2) = 0 := by
    have hPowEqOnePow : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hPowEqOnePow
    linear_combination h
  unfold coordinateWronskian
  linear_combination a r * h8Impl - D (a r) * heq

theorem powIdentity_1089 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    scaledDifferentialMinor D δ (equivPermLam k a) 0 ^ 2 = scaledDifferentialMinor D δ a k ^ 2 := by
  fin_cases k <;> simp [scaledDifferentialMinor, deletedCoordinateMinor, equivPermLam, existsFrameFlat, Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem existsFinCases {F : Type} (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, equivPermLam k a i = a j := by
  fin_cases k <;> fin_cases i <;> simp [equivPermLam, existsFrameFlat]

theorem existsFinCasesDone {F : Type} (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, equivPermLam k a j = a i := by
  fin_cases k <;> fin_cases i <;>
    first
    | (refine ⟨0, ?_⟩; simp [equivPermLam, existsFrameFlat]; done)
    | (refine ⟨1, ?_⟩; simp [equivPermLam, existsFrameFlat]; done)
    | (refine ⟨2, ?_⟩; simp [equivPermLam, existsFrameFlat]; done)
    | (refine ⟨3, ?_⟩; simp [equivPermLam, existsFrameFlat])

theorem unfoldLeAntisymmEq_42 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (k : Fin 4) : maxCoordinateValuation w (equivPermLam k a) = maxCoordinateValuation w a := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    obtain ⟨j, hj⟩ := existsFinCases a k i
    rw [hj]
    exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ j)
  · apply Finset.sup_le
    intro i _
    obtain ⟨j, hj⟩ := existsFinCasesDone a k i
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (equivPermLam k a i)) (Finset.mem_univ j)

theorem bStrictBound_4 {F : Type} [Field F] (w : Valuation F Γ) (y : Fin 4 → F) (B : Γ)
    (h : y 0 - y 1 + y 2 - y 3 = 0) (k : Fin 4) (hB : ∀ j, j ≠ k → w (y j) < B) :
    w (y k) < B := by
  have h0 := hB 0
  have h1 := hB 1
  have h2 := hB 2
  have h3 := hB 3
  fin_cases k
  · show w (y 0) < B
    rw [show y 0 = y 1 - y 2 + y 3 by linear_combination h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h1 (by decide)) (h2 (by decide)))
      (h3 (by decide))
  · show w (y 1) < B
    rw [show y 1 = y 0 + y 2 - y 3 by linear_combination -h]
    exact Valuation.map_sub_lt _ (Valuation.map_add_lt _ (h0 (by decide)) (h2 (by decide)))
      (h3 (by decide))
  · show w (y 2) < B
    rw [show y 2 = y 1 - y 0 + y 3 by linear_combination h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h1 (by decide)) (h0 (by decide)))
      (h3 (by decide))
  · show w (y 3) < B
    rw [show y 3 = y 0 - y 1 + y 2 by linear_combination -h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h0 (by decide)) (h1 (by decide)))
      (h2 (by decide))

theorem powStrictBound_102 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4)
    (h2 : w 2 < 1) (hN : 0 < maxCoordinateValuation w a) (hep : 0 < maxWronskianRatio D w a) (hk : w (a k) = maxCoordinateValuation w a)
    (h : derivativeInProof_2 D w δ (equivPermLam k a) ≤ w 2 * maxWronskianRatio D w a ^ 2) :
    w (scaledDifferentialMinor D δ (equivPermLam k a) 0 ^ 2 + equivPermLam k a 1 * equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3 *
      coordinateWronskian D (equivPermLam k a) 2 3) < maxWronskianRatio D w a ^ 2 * maxCoordinateValuation w a ^ 6 := by
  have hb0Impl : equivPermLam k a 0 = a k := by fin_cases k <;> simp [equivPermLam, existsFrameFlat]
  have inlInr : maxCoordinateValuation w a ≠ 0 := hN.ne'
  unfold derivativeInProof_2 at h
  rw [unfoldLeAntisymmEq_42, ite_eq_left (by rw [hb0Impl, hk])] at h
  unfold equivPerm_6 at h
  rw [map_div₀, map_pow, hb0Impl, hk] at h
  have e7Impl : maxCoordinateValuation w a * maxCoordinateValuation w a ^ 6 = maxCoordinateValuation w a ^ 7 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  calc _ = w (scaledDifferentialMinor D δ (equivPermLam k a) 0 ^ 2 + equivPermLam k a 1 * equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3 *
          coordinateWronskian D (equivPermLam k a) 2 3) / maxCoordinateValuation w a ^ 7 * maxCoordinateValuation w a ^ 7 :=
        (div_mul_cancel₀ _ (pow_ne_zero 7 inlInr)).symm
    _ = maxCoordinateValuation w a * (w (scaledDifferentialMinor D δ (equivPermLam k a) 0 ^ 2 + equivPermLam k a 1 * equivPermLam k a 2 *
          coordinateWronskian D (equivPermLam k a) 1 3 * coordinateWronskian D (equivPermLam k a) 2 3) / maxCoordinateValuation w a ^ 7) * maxCoordinateValuation w a ^ 6 := by
        rw [← e7Impl]; ac_rfl
    _ ≤ w 2 * maxWronskianRatio D w a ^ 2 * maxCoordinateValuation w a ^ 6 := mul_le_mul_of_nonneg_right h zero_le
    _ < maxWronskianRatio D w a ^ 2 * maxCoordinateValuation w a ^ 6 := by
      rw [mul_assoc]; exact mul_lt_of_lt_one_left (mul_pos (pow_pos hep 2) (pow_pos hN 6)) h2

theorem powStrictBound_72 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4)
    (N maxWronskianRatio : Γ) (hN : 0 < N) (hep : 0 < maxWronskianRatio) (hle : ∀ i, w (a i) ≤ N)
    (hplImpl : ∀ i j, w (coordinateWronskian D a i j) ≤ maxWronskianRatio * N ^ 2)
    (hnuImpl : w (scaledDifferentialMinor D δ (equivPermLam k a) 0 ^ 2 + equivPermLam k a 1 * equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3 *
      coordinateWronskian D (equivPermLam k a) 2 3) < maxWronskianRatio ^ 2 * N ^ 6)
    (hsmImpl : w (equivPermLam k a 1) < N ∨ w (equivPermLam k a 2) < N) : w (scaledDifferentialMinor D δ a k) < maxWronskianRatio * N ^ 3 := by
  have hb : ∀ i, w (equivPermLam k a i) ≤ N := fun i => by
    obtain ⟨j, hj⟩ := existsFinCases a k i
    rw [hj]; exact hle j
  have hp : ∀ i j, w (coordinateWronskian D (equivPermLam k a) i j) ≤ maxWronskianRatio * N ^ 2 := fun i j => by
    obtain ⟨i', hi⟩ := existsFinCases a k i
    obtain ⟨j', hj⟩ := existsFinCases a k j
    unfold coordinateWronskian; rw [hi, hj]; exact hplImpl i' j'
  have hE : 0 < maxWronskianRatio * N ^ 2 := mul_pos hep (pow_pos hN 2)
  have h12 : w (equivPermLam k a 1 * equivPermLam k a 2) < N * N := by
    rw [map_mul]
    rcases hsmImpl with h | h
    · exact mulStrictBound_40 h (hb 2) hN
    · rw [mul_comm (w _)]; exact mulStrictBound_40 h (hb 1) hN
  have hT : w (equivPermLam k a 1 * equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3 * coordinateWronskian D (equivPermLam k a) 2 3) <
      maxWronskianRatio ^ 2 * N ^ 6 := by
    rw [map_mul, map_mul]
    calc _ < N * N * (maxWronskianRatio * N ^ 2) * (maxWronskianRatio * N ^ 2) :=
          mulStrictBound_40 (mulStrictBound_40 h12 (hp 1 3) hE) (hp 2 3) hE
      _ = maxWronskianRatio ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hsq : w (scaledDifferentialMinor D δ a k ^ 2) < maxWronskianRatio ^ 2 * N ^ 6 := by
    rw [← powIdentity_1089 D δ a k,
      show scaledDifferentialMinor D δ (equivPermLam k a) 0 ^ 2 = (scaledDifferentialMinor D δ (equivPermLam k a) 0 ^ 2 + equivPermLam k a 1 * equivPermLam k a 2 *
        coordinateWronskian D (equivPermLam k a) 1 3 * coordinateWronskian D (equivPermLam k a) 2 3) - equivPermLam k a 1 * equivPermLam k a 2 *
        coordinateWronskian D (equivPermLam k a) 1 3 * coordinateWronskian D (equivPermLam k a) 2 3 by ring]
    exact Valuation.map_sub_lt _ hnuImpl hT
  by_contra hc
  have h' := pow_le_pow_left₀ zero_le (not_lt.mp hc) 2
  rw [map_pow] at hsq
  rw [mul_pow, ← pow_mul] at h'
  exact absurd hsq (not_lt.mpr h')

theorem powStrictBound_111 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (N maxWronskianRatio : Γ) (hN : 0 < N)
    (hep : 0 < maxWronskianRatio) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (hplImpl : ∀ i j, w (coordinateWronskian D a i j) ≤ maxWronskianRatio * N ^ 2) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (r s : Fin 4) (hs : w (a s) < N) (X : F)
    (hX : X = a 0 ^ 7 * coordinateWronskian D a r 0 + a 1 ^ 7 * coordinateWronskian D a r 1 + a 2 ^ 7 * coordinateWronskian D a r 2 +
      a 3 ^ 7 * coordinateWronskian D a r 3 - a s ^ 7 * coordinateWronskian D a r s) : w X < N ^ 7 * (maxWronskianRatio * N ^ 2) := by
  have hE : 0 < N ^ 7 * (maxWronskianRatio * N ^ 2) := mul_pos (pow_pos hN 7) (mul_pos hep (pow_pos hN 2))
  have htermImpl : ∀ l, w (a l ^ 7 * coordinateWronskian D a r l) ≤ N ^ 7 * (maxWronskianRatio * N ^ 2) := fun l => by
    rw [map_mul, map_pow]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le (hle l) 7) (hplImpl r l)
  have hsum : w (a 0 ^ 7 * coordinateWronskian D a r 0 + a 1 ^ 7 * coordinateWronskian D a r 1 + a 2 ^ 7 * coordinateWronskian D a r 2 +
      a 3 ^ 7 * coordinateWronskian D a r 3) < N ^ 7 * (maxWronskianRatio * N ^ 2) := by
    rw [show a 0 ^ 7 * coordinateWronskian D a r 0 + a 1 ^ 7 * coordinateWronskian D a r 1 + a 2 ^ 7 * coordinateWronskian D a r 2 +
        a 3 ^ 7 * coordinateWronskian D a r 3 = 2 * (a 1 ^ 7 * coordinateWronskian D a r 1 + a 2 ^ 7 * coordinateWronskian D a r 2) by
        linear_combination powEqZero_59 D a heq r, map_mul]
    calc w 2 * w (a 1 ^ 7 * coordinateWronskian D a r 1 + a 2 ^ 7 * coordinateWronskian D a r 2) ≤
          w 2 * (N ^ 7 * (maxWronskianRatio * N ^ 2)) :=
          mul_le_mul_of_nonneg_left (Valuation.map_add_le _ (htermImpl 1) (htermImpl 2)) zero_le
      _ < N ^ 7 * (maxWronskianRatio * N ^ 2) := mul_lt_of_lt_one_left hE h2
  have finsuppSingle_53 : w (a s ^ 7 * coordinateWronskian D a r s) < N ^ 7 * (maxWronskianRatio * N ^ 2) := by
    rw [map_mul, map_pow]
    exact mulStrictBound_40 (pow_lt_pow_left₀ hs zero_le (by norm_num)) (hplImpl r s)
      (mul_pos hep (pow_pos hN 2))
  rw [hX]
  exact Valuation.map_sub_lt _ hsum finsuppSingle_53

theorem powStrictBound_132 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hN : 0 < N) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (s : Fin 4) (hs : w (a s) < N) (X : F)
    (hX : X = a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8 - a s ^ 8) : w X < N ^ 8 := by
  have h8Impl : ∀ l, w (a l ^ 8) ≤ N ^ 8 := fun l => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle l) 8
  have hsum : w (a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8) < N ^ 8 := by
    rw [show a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8 = 2 * (a 1 ^ 8 + a 2 ^ 8) by
      linear_combination heq, map_mul]
    calc w 2 * w (a 1 ^ 8 + a 2 ^ 8) ≤ w 2 * N ^ 8 :=
          mul_le_mul_of_nonneg_left (Valuation.map_add_le _ (h8Impl 1) (h8Impl 2)) zero_le
      _ < N ^ 8 := mul_lt_of_lt_one_left (pow_pos hN 8) h2
  rw [hX]
  exact Valuation.map_sub_lt _ hsum
    (by rw [map_pow]; exact pow_lt_pow_left₀ hs zero_le (by norm_num))

theorem powIdentity_1066 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (N maxWronskianRatio : Γ) (hep : 0 < maxWronskianRatio)
    (h2 : w 2 < 1) (e : F) (hwe : w e * N ^ 8 = maxWronskianRatio) (i j k : Fin 4) (hk : w (a k) = N)
    (hU : w (a i ^ 8 + a j ^ 8 + a k ^ 8) < N ^ 8)
    (hT : w (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio) :
    (w (a i ^ 8 + a j ^ 8) = N ^ 8 ∧
      w (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio) ∧
    (w (a j ^ 8 + a i ^ 8) = N ^ 8 ∧
      w (coordinateWronskian D a j i / (a j * a i) - e * (a j ^ 8 + a i ^ 8)) < maxWronskianRatio) := by
  have hKBound_2 : w (a k ^ 8) = N ^ 8 := by rw [map_pow, hk]
  have hij : w (a i ^ 8 + a j ^ 8) = N ^ 8 := by
    rw [show a i ^ 8 + a j ^ 8 = (a i ^ 8 + a j ^ 8 + a k ^ 8) - a k ^ 8 by ring,
      Valuation.map_sub_eq_of_lt_right _ (by rw [hKBound_2]; exact hU), hKBound_2]
  have h2InProof_5 : w (2 * (e * (a i ^ 8 + a j ^ 8))) < maxWronskianRatio := by
    rw [map_mul, map_mul, hij, hwe]; exact mul_lt_of_lt_one_left hep h2
  refine ⟨⟨hij, hT⟩, ⟨by rw [add_comm]; exact hij, ?_⟩⟩
  rw [show coordinateWronskian D a j i / (a j * a i) - e * (a j ^ 8 + a i ^ 8) =
      -(coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) + -(2 * (e * (a i ^ 8 + a j ^ 8))) by
      rw [unfoldEqInProof_68]; ring]
  exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (by rwa [Valuation.map_neg])
end NoncongruentCase
end finiteTypeSubalgebra
end Arithmetic.FourTermEighthPowers
end
end

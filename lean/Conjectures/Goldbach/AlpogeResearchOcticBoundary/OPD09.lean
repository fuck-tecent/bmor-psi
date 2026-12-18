import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD08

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

theorem oneStrictBound_36 {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (i j : Fin 4) (hij : i ≠ j) (hi : v (b 0) = v (a i)) (hj : v (b 1) = v (a j))
    (hn : maxCoordinateValuation v b = maxCoordinateValuation v a) (ha : maxCoordinateValuation v a ≠ 0)
    (hno : ∀ i j, i ≠ j → v (a i) < maxCoordinateValuation v a → v (a j) < maxCoordinateValuation v a → False) : ¬ firstPairValuationRatio v b < 1 := by
  intro h
  unfold firstPairValuationRatio at h
  rw [hn, div_lt_one₀ (zero_lt_iff.mpr ha), max_lt_iff, hi, hj] at h
  exact hno i j hij h.1 h.2

theorem algebraMapLtOne_39 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X) (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (_hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (hK : (∃ c : K, S.finsuppStrictBound (algebraMap K F c) = 1 ∧ S.finsuppStrictBound (algebraMap K F c - 1) = 1 ∧
      S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < maxCoordinateValuation S.finsuppStrictBound a ^ 4)) :
    ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1 := by
  intro d
  obtain ⟨c, hc1, hc2Impl, hB0, hlt⟩ := hK
  have h2 : S.w d 2 < 1 := by
    have := mapZeroAbsurdLt S d (g := 2) (h := 1) (by rw [map_one]; simpa using S.small)
    rwa [map_one] at this
  have hZBound_5 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.w d (algebraMap K F z) = 1 := oneIdentity_382 _ hZBound_5
  have hcvImpl : S.w d (algebraMap K F c) = 1 := algebraMapEqOne_11 S d c hc1
  have hSumEqMvPolynomial : S.w d (algebraMap K F c - 1) = 1 := by
    rw [← map_one (algebraMap K F), ← map_sub]
    exact algebraMapEqOne_11 S d _ (by rw [map_sub, map_one]; exact hc2Impl)
  have hlt' : S.w d ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
      S.w d (a 0 ^ 4 - a 2 ^ 4) := mapZeroAbsurdLt S d (by rw [hB0]; exact hlt)
  have e1 : S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have e : a 0 ^ 4 - a 1 ^ 4 = algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4) +
        ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by ring
    have h' : S.w d (algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
      rw [map_mul, hcvImpl, one_mul]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h']; exact hlt'), h']
  have e3Impl : S.w d (a 2 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have e : a 2 ^ 4 - a 1 ^ 4 = (algebraMap K F c - 1) * (a 0 ^ 4 - a 2 ^ 4) +
        ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by ring
    have h' : S.w d ((algebraMap K F c - 1) * (a 0 ^ 4 - a 2 ^ 4)) =
        S.w d (a 0 ^ 4 - a 2 ^ 4) := by
      rw [map_mul, hSumEqMvPolynomial, one_mul]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h']; exact hlt'), h']
  have hle : ∀ k, S.w d (a k) ≤ maxCoordinateValuation (S.w d) a := fun k =>
    Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ k)
  have hnA : maxCoordinateValuation (S.w d) a ≠ 0 := by
    intro h
    have := hle 0
    rw [h] at this
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  have hno : ∀ i j, i ≠ j → S.w d (a i) < maxCoordinateValuation (S.w d) a → S.w d (a j) < maxCoordinateValuation (S.w d) a →
      False := by
    intro i j hij hi hj
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (a i))
    refine valuationMapSubSwap (S.w d) (fun k => a k ^ 4) (maxCoordinateValuation (S.w d) a ^ 4) (pow_ne_zero _ hnA)
      h2 (fun k => ?_) ⟨m, ?_⟩ ?_ e1 e3Impl i j hij ?_ ?_
    · simp only [map_pow]
      exact pow_le_pow_left₀ zero_le (hle k) 4
    · simp only [map_pow]
      have hm' : maxCoordinateValuation (S.w d) a = S.w d (a m) := hm
      rw [hm']
    · have := hs.eq
      linear_combination this
    · simp only [map_pow]
      exact pow_lt_pow_left₀ hi zero_le (by norm_num)
    · simp only [map_pow]
      exact pow_lt_pow_left₀ hj zero_le (by norm_num)
  rintro ⟨i, s⟩
  fin_cases i <;> cases s
  · exact oneStrictBound_36 _ a _ 0 1 (by decide) (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3])
      (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]) (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]) hnA hno
  · exact oneStrictBound_36 _ a _ 2 3 (by decide) (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
      (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
      (unfoldLeAntisymmEq_12 _ a _
        (fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, Fin.exists_fin_succ]))
      hnA hno
  · exact oneStrictBound_36 _ a _ 0 2 (by decide) (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3])
      (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3])
      (unfoldLeAntisymmEq_12 _ a _
        (fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, Fin.exists_fin_succ]))
      hnA hno
  · exact oneStrictBound_36 _ a _ 1 3 (by decide) (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
      (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
      (unfoldLeAntisymmEq_12 _ a _
        (fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, Fin.exists_fin_succ]))
      hnA hno
  · exact oneStrictBound_36 _ a _ 0 3 (by decide) (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3])
      (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, hζ])
      (unfoldLeAntisymmEq_12 _ a _
        (fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, hζ, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, hζ, Fin.exists_fin_succ]))
      hnA hno
  · exact oneStrictBound_36 _ a _ 2 1 (by decide) (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
      (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hζ])
      (unfoldLeAntisymmEq_12 _ a _
        (fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hζ, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hζ, Fin.exists_fin_succ]))
      hnA hno

theorem withZeroCoeLtCoeLt_4 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  rw [xEqHahnSeries h, xEqHahnSeries h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem withZeroCoeLtCoeLt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : primrecSucc γ = 0)
    (ho' : primrecSucc γ' = 0) (hlt : γ < γ') : logLeNatAbs γ < logLeNatAbs γ' := by
  rw [xEqHahnSeries h, xEqHahnSeries h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex] at hlt
  rcases hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · simp only at hlt
    omega

theorem algebraMapIdentity_302 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.finsuppStrictBound (algebraMap K F c) := by
  by_cases hc : algebraMap K F c = 0
  · rw [hc, map_zero, map_zero]
  · exact finitePlaceMaximalIdealInjEq (by simpa using hc) (by simpa using hc) (S.size d _)
      (by rw [S.const d c, S.hPrimrecSuccEqZero])

theorem mapZeroZeroLtIffLt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {x y : F}
    (h : S.finsuppStrictBound x < S.finsuppStrictBound y) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  by_cases hx : x = 0
  · subst hx
    rw [map_zero]
    exact zero_lt_iff.mpr (by simpa using hy)
  · apply withZeroCoeLtCoeLt_4 (by simpa using hx) (by simpa using hy)
    rw [S.size, S.size]
    exact withZeroCoeLtCoeLt (by simpa using hx) (by simpa using hy) (S.hPrimrecSuccEqZero x) (S.hPrimrecSuccEqZero y) h

theorem oneIdentity_378 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F}
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have h8Impl : w ζ ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with hl | he | hg
  · exact absurd h8Impl (ne_of_lt (pow_lt_one₀ zero_le hl (by norm_num)))
  · exact he
  · exact absurd h8Impl (ne_of_gt (one_lt_pow₀ hg (by norm_num)))

theorem mulIdentity_922 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ σ : Fin 4 → Fin 4, Function.Bijective σ ∧ ∃ u : Fin 4 → F, (∀ k, u k = 1 ∨ u k = ζ) ∧
      ∀ k, subMemSubmodule a ζ q k = u k * a (σ k) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![2, 3, 0, 1], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![0, 2, 1, 3], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![1, 3, 0, 2], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![0, 3, 2, 1], by decide, ![1, ζ, 1, ζ], fun k => by fin_cases k <;> simp,
      fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![2, 1, 0, 3], by decide, ![1, ζ, 1, ζ], fun k => by fin_cases k <;> simp,
      fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩

theorem bijectiveIdentity_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (q : Fin 3 × Bool) :
    ∃ σ : Fin 4 → Fin 4, Function.Bijective σ ∧
      (∀ k, w (subMemSubmodule a (algebraMap K F z) q k) = w (a (σ k))) ∧
      ∀ k l, w (coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) k l) = w (coordinateWronskian D a (σ k) (σ l)) := by
  obtain ⟨σ, hσ, u, hu, hb⟩ := mulIdentity_922 a (algebraMap K F z) q
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw : ∀ k, w (u k) = 1 := fun k => by
    rcases hu k with h | h
    · rw [h, map_one]
    · rw [h]
      exact oneIdentity_378 w hζ
  have hD : ∀ k, D (u k) = 0 := fun k => by
    rcases hu k with h | h
    · rw [h, Derivation.map_one_eq_zero]
    · rw [h, Derivation.map_algebraMap]
  refine ⟨σ, hσ, fun k => by rw [hb, map_mul, hw, one_mul], fun k l => ?_⟩
  have e : coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) k l = u k * u l * coordinateWronskian D a (σ k) (σ l) := by
    simp only [coordinateWronskian, hb, Derivation.leibniz, hD, smul_eq_mul]
    ring
  rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]

theorem unfoldLeAntisymmEq_21 {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Bijective σ) (hb : ∀ k, w (b k) = w (a (σ k))) :
    maxCoordinateValuation w b = maxCoordinateValuation w a := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by
      rw [hb]
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ k))
  · exact Finset.sup_le fun k _ => by
      obtain ⟨j, rfl⟩ := hσ.2 k
      rw [← hb]
      exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem unfoldDivLtOneEq {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (N : Γ) (hN : N ≠ 0) (hnA : maxCoordinateValuation w b = N) (h0 : w (b 0) ≤ N) (h1 : w (b 1) ≤ N)
    (h : ¬ firstPairValuationRatio w b < 1) : w (b 0) = N ∨ w (b 1) = N := by
  unfold firstPairValuationRatio at h
  rw [hnA, div_lt_one₀ (zero_lt_iff.mpr hN), not_lt] at h
  rcases max_choice (w (b 0)) (w (b 1)) with e | e
  · rw [e] at h
    exact Or.inl (le_antisymm h0 h)
  · rw [e] at h
    exact Or.inr (le_antisymm h1 h)

theorem finCasesTautoNe {P : Fin 4 → Prop} (e1 : P 0 ∨ P 1) (e2 : P 0 ∨ P 2)
    (e3Impl : P 0 ∨ P 3) (e4 : P 2 ∨ P 3) (e5 : P 1 ∨ P 3) (e6 : P 2 ∨ P 1) :
    ∀ k l, k ≠ l → P k ∨ P l := by
  intro k l existsDenCast
  fin_cases k <;> fin_cases l <;> simp at existsDenCast ⊢ <;> tauto

theorem mulIdentity_1072 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (a : Fin 4 → F) (hNeInProof : ∀ i, a i ≠ 0)
    (i j : Fin 4) (κ : K) (hκ : S.finsuppStrictBound (algebraMap K F κ) = maxWronskianRatio D S.finsuppStrictBound a)
    (hl : S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - algebraMap K F κ) < maxWronskianRatio D S.finsuppStrictBound a) :
    S.w d (coordinateWronskian D a i j) = maxWronskianRatio D S.finsuppStrictBound a * (S.w d (a i) * S.w d (a j)) := by
  rw [← hκ] at hl
  have h2 := mapZeroZeroLtIffLt S d hl
  have h3 := (S.w d).map_add_eq_of_lt_left h2
  rw [add_sub_cancel, algebraMapIdentity_302, hκ] at h3
  have e : coordinateWronskian D a i j = coordinateWronskian D a i j / (a i * a j) * (a i * a j) :=
    (div_mul_cancel₀ _ (mul_ne_zero (hNeInProof i) (hNeInProof j))).symm
  rw [e, map_mul, h3, map_mul]

theorem algebraMapInProof_127 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (_hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (hK : (∃ c : K, S.finsuppStrictBound (algebraMap K F c) = 1 ∧ S.finsuppStrictBound (algebraMap K F c - 1) = 1 ∧
      S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < maxCoordinateValuation S.finsuppStrictBound a ^ 4) ∧
    (∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → ∃ κ : K,
      S.finsuppStrictBound (algebraMap K F κ) = maxWronskianRatio D S.finsuppStrictBound a ∧
      S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - algebraMap K F κ) < maxWronskianRatio D S.finsuppStrictBound a))
    (hF : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) :
    ∀ d q, ¬ ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) := by
  intro d q0 hR0Impl
  have hNeInProof : ∀ i, a i ≠ 0 := hs.ne
  have hX : X ≠ 0 := ht.1.1
  have hValueNeZero_27 : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    apply hX
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hN : maxCoordinateValuation (S.w d) a ≠ 0 := by
    intro h0
    have : S.w d (a 0) ≤ maxCoordinateValuation (S.w d) a :=
      Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0)
    rw [h0] at this
    exact hNeInProof 0 (by simpa using le_antisymm this zero_le)
  have hsub : ∀ k, S.finsuppStrictBound (a k) ≠ maxCoordinateValuation S.finsuppStrictBound a → S.w d (a k) ≠ maxCoordinateValuation (S.w d) a := by
    intro k hk
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have h1 : S.finsuppStrictBound (a k) < S.finsuppStrictBound (a m) := by
      rw [← hm]
      exact lt_of_le_of_ne (Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ k)) hk
    have h2 := mapZeroZeroLtIffLt S d h1
    exact ne_of_lt (lt_of_lt_of_le h2
      (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ m)))
  have hG : ∀ q, S.w d (subMemSubmodule a (algebraMap K F z) q 0) = maxCoordinateValuation (S.w d) a ∨
      S.w d (subMemSubmodule a (algebraMap K F z) q 1) = maxCoordinateValuation (S.w d) a := by
    intro q
    obtain ⟨σ, hσ, hwb, -⟩ := bijectiveIdentity_2 D (S.w d) a z hz q
    have hnA := unfoldLeAntisymmEq_21 (S.w d) a _ σ hσ hwb
    refine unfoldDivLtOneEq (S.w d) _ _ hN hnA ?_ ?_ (hF d q)
    · rw [hwb]
      exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ _)
    · rw [hwb]
      exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ _)
  have hIntermediateFieldIdentity_6 : S.w d (algebraMap K F z) = 1 :=
    oneIdentity_378 _ (by rw [← map_pow, hz, map_neg, map_one])
  have hDetFinThree_12 : ∀ k l, k ≠ l → S.w d (a k) = maxCoordinateValuation (S.w d) a ∨ S.w d (a l) = maxCoordinateValuation (S.w d) a := by
    have e1 := hG (0, false)
    have e2 := hG (1, false)
    have e3Impl := hG (2, false)
    have e4 := hG (0, true)
    have e5 := hG (1, true)
    have e6 := hG (2, true)
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hIntermediateFieldIdentity_6] at e1 e2 e3Impl e4 e5 e6
    exact finCasesTautoNe (P := fun i => S.w d (a i) = maxCoordinateValuation (S.w d) a) e1 e2 e3Impl e4 e5 e6
  have hgood : ∀ i j, i ≠ j → S.w d (a i) = maxCoordinateValuation (S.w d) a → S.w d (a j) = maxCoordinateValuation (S.w d) a →
      maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation (S.w d) a ^ 2 ≤ S.w d (coordinateWronskian D a i j) := by
    intro i j hij hi hj
    have hi0Impl : S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
      by_contra h
      exact hsub i h hi
    have hj0 : S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a := by
      by_contra h
      exact hsub j h hj
    obtain ⟨κ, hκ, hl⟩ := hK.2 i j hij hi0Impl hj0
    rw [mulIdentity_1072 S d a hNeInProof i j κ hκ hl, hi, hj, sq]
  have SubmoduleCardCondition_3 : ∀ q, maxWronskianRatio D S.finsuppStrictBound a ≤ pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) := by
    intro q
    obtain ⟨σ, hσ, hwb, hplImpl⟩ := bijectiveIdentity_2 D (S.w d) a z hz q
    have hnA := unfoldLeAntisymmEq_21 (S.w d) a _ σ hσ hwb
    have hnn : pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) =
        max (S.w d (coordinateWronskian D a (σ 0) (σ 1))) (S.w d (coordinateWronskian D a (σ 2) (σ 3))) / maxCoordinateValuation (S.w d) a ^ 2 := by
      unfold pairedWronskianRatio
      rw [hnA, hplImpl, hplImpl]
    rw [hnn, le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))]
    by_cases h01Impl : S.w d (a (σ 0)) = maxCoordinateValuation (S.w d) a ∧ S.w d (a (σ 1)) = maxCoordinateValuation (S.w d) a
    · exact le_trans (hgood _ _ (hσ.1.ne (by decide)) h01Impl.1 h01Impl.2) (le_max_left _ _)
    · have hx : ∃ x, ¬ S.w d (a x) = maxCoordinateValuation (S.w d) a ∧ x ≠ σ 2 ∧ x ≠ σ 3 := by
        by_cases h0 : S.w d (a (σ 0)) = maxCoordinateValuation (S.w d) a
        · exact ⟨σ 1, fun h => h01Impl ⟨h0, h⟩, hσ.1.ne (by decide), hσ.1.ne (by decide)⟩
        · exact ⟨σ 0, h0, hσ.1.ne (by decide), hσ.1.ne (by decide)⟩
      obtain ⟨x, hx, hx2, hx3⟩ := hx
      have h2 := (hDetFinThree_12 x (σ 2) hx2).resolve_left hx
      have h3 := (hDetFinThree_12 x (σ 3) hx3).resolve_left hx
      exact le_trans (hgood _ _ (hσ.1.ne (by decide)) h2 h3) (le_max_right _ _)
  have h : ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) := ⟨q0, hR0Impl⟩
  have hq := h.choose_spec
  set b := subMemSubmodule a (algebraMap K F z) h.choose with hBEqMatrix
  have hxi : xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = maxNonnegative_3 D (S.w d) (S.δ d) b := by
    unfold xi2
    rw [dite_eq_left h]
  unfold ToMultisetCondition at hq
  rw [ite_eq_right (hF d h.choose)] at hq
  have hlt : pairedWronskianRatio D (S.w d) b < maxWronskianRatio D (S.w d) b := hq.2.2.1
  have hz2 : (pairedWronskianRatio D (S.w d) b * maxWronskianRatio D (S.w d) b) ^ 2 ≤ maxNonnegative_3 D (S.w d) (S.δ d) b := by
    unfold maxNonnegative_3
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hbdImpl : maxNonnegative_3 D (S.w d) (S.δ d) b ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 4 := by
    rw [← hxi, ← hB]
    exact ht.1.2.2.2 d
  have hk := SubmoduleCardCondition_3 h.choose
  have hpos : 0 < maxWronskianRatio D S.finsuppStrictBound a := zero_lt_iff.mpr hValueNeZero_27
  have hm : maxWronskianRatio D S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a < pairedWronskianRatio D (S.w d) b * maxWronskianRatio D (S.w d) b :=
    calc maxWronskianRatio D S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a ≤ pairedWronskianRatio D (S.w d) b * maxWronskianRatio D S.finsuppStrictBound a :=
          mul_le_mul_of_nonneg_right hk zero_le
      _ < pairedWronskianRatio D (S.w d) b * maxWronskianRatio D (S.w d) b :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hk hlt) (lt_of_lt_of_le hpos hk)
  have hm2Impl := pow_lt_pow_left₀ hm zero_le (n := 2) (by norm_num)
  rw [← sq, ← pow_mul] at hm2Impl
  exact absurd (lt_of_lt_of_le hm2Impl (le_trans hz2 hbdImpl)) (lt_irrefl _)

theorem toLexPrimrecSuccLe {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    logLeNatAbs γ ≤ logLeNatAbs γ' := by
  have e : γ ≤ γ' ↔ toLex (logLeNatAbs γ, -primrecSucc γ) ≤ toLex (logLeNatAbs γ', -primrecSucc γ') := by
    conv_lhs => rw [xEqHahnSeries h, xEqHahnSeries h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases Prod.Lex.toLex_le_toLex.mp (e.mp hle) with h1 | ⟨h2, -⟩
  · exact h1.le
  · exact h2.le

theorem ltOfNotGeAbsurdLt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' :=
  lt_of_not_ge fun hle => absurd (toLexPrimrecSuccLe h' h hle) (not_le.mpr hl)

theorem valuationNeZeroIffLe_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hle : S.w d g ≤ S.w d h) : S.finsuppStrictBound g ≤ S.finsuppStrictBound h := by
  have hg0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have listHeightLog : S.finsuppStrictBound h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : logLeNatAbs (S.finsuppStrictBound g) ≤ logLeNatAbs (S.finsuppStrictBound h) := by
    rw [← S.size d g, ← S.size d h]
    exact toLexPrimrecSuccLe ((Valuation.ne_zero_iff _).mpr hg)
      ((Valuation.ne_zero_iff _).mpr hh) hle
  rcases hl.lt_or_eq with hl | hl
  · exact (ltOfNotGeAbsurdLt hg0 listHeightLog hl).le
  · exact (finitePlaceMaximalIdealInjEq hg0 listHeightLog hl (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])).le

theorem valuationNeZeroIffLt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : S.finsuppStrictBound g < S.finsuppStrictBound h) : S.w d g < S.w d h := by
  have hg0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have listHeightLog : S.finsuppStrictBound h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : logLeNatAbs (S.finsuppStrictBound g) < logLeNatAbs (S.finsuppStrictBound h) := by
    rcases (toLexPrimrecSuccLe hg0 listHeightLog hlt.le).lt_or_eq with hl | hl
    · exact hl
    · exact absurd (finitePlaceMaximalIdealInjEq hg0 listHeightLog hl (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])) hlt.ne
  apply ltOfNotGeAbsurdLt ((Valuation.ne_zero_iff _).mpr hg)
    ((Valuation.ne_zero_iff _).mpr hh)
  rw [S.size d g, S.size d h]
  exact hl

theorem leAntisymmLeSupEq_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (i : Fin 4) (hi : S.w d (a i) = maxCoordinateValuation (S.w d) a) : S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
  apply le_antisymm (Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ i))
  apply Finset.sup_le
  intro k _
  apply valuationNeZeroIffLe_2 S d (ha k) (ha i)
  rw [hi]
  exact Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)

theorem leSupMemUnivEq {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (i j : Fin 4) (h : maxCoordinateValuation w a ≤ max (w (a i)) (w (a j))) :
    w (a i) = maxCoordinateValuation w a ∨ w (a j) = maxCoordinateValuation w a := by
  have hi : w (a i) ≤ maxCoordinateValuation w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have hj : w (a j) ≤ maxCoordinateValuation w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j)
  rcases max_choice (w (a i)) (w (a j)) with e | e
  · rw [e] at h
    exact Or.inl (le_antisymm hi h)
  · rw [e] at h
    exact Or.inr (le_antisymm hj h)

theorem maxBound_95 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) (h : ¬ firstPairValuationRatio w a < 1) : maxCoordinateValuation w a ≤ max (w (a 0)) (w (a 1)) := by
  have hpos : 0 < maxCoordinateValuation w a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha))
      (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0))
  unfold firstPairValuationRatio at h
  rw [div_lt_one₀ hpos] at h
  exact not_lt.mp h

theorem supLeFinCasesLe {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    maxCoordinateValuation w a ≤ maxCoordinateValuation w (existsFrameFlat a) := by
  apply Finset.sup_le
  intro k _
  have e : a k = existsFrameFlat a (k + 2) := by fin_cases k <;> rfl
  rw [e]
  exact Finset.le_sup (f := fun k => w (existsFrameFlat a k)) (Finset.mem_univ _)

theorem powBoundInProof_1783 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (X : Γ) (ha : ∀ i, a i ≠ 0)
    (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hK : ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → ∃ κ : K,
      S.finsuppStrictBound (algebraMap K F κ) = maxWronskianRatio D S.finsuppStrictBound a ∧
      S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - algebraMap K F κ) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (i j : Fin 4) (hij : i ≠ j) (hi : S.w d (a i) = maxCoordinateValuation (S.w d) a)
    (hj : S.w d (a j) = maxCoordinateValuation (S.w d) a) : X ^ 2 ≤ maxWronskianRatio D (S.w d) a ^ 4 := by
  rw [hB]
  apply pow_le_pow_left'
  obtain ⟨κ, hκ, hr⟩ :=
    hK i j hij (leAntisymmLeSupEq_5 S d a ha i hi) (leAntisymmLeSupEq_5 S d a ha j hj)
  by_cases hValueNonneg_22 : algebraMap K F κ = 0
  · rw [← hκ, hValueNonneg_22, map_zero]
    exact zero_le
  have hAlgebraMapIdentity_80 : S.w d (algebraMap K F κ) = S.finsuppStrictBound (algebraMap K F κ) :=
    finitePlaceMaximalIdealInjEq ((Valuation.ne_zero_iff _).mpr hValueNonneg_22) ((Valuation.ne_zero_iff _).mpr hValueNonneg_22)
      (S.size d _) (by rw [S.const, S.hPrimrecSuccEqZero])
  have hwr : S.w d (coordinateWronskian D a i j / (a i * a j)) = S.w d (algebraMap K F κ) := by
    apply Valuation.map_eq_of_sub_lt
    by_cases hz : coordinateWronskian D a i j / (a i * a j) - algebraMap K F κ = 0
    · rw [hz, map_zero]
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hValueNonneg_22)
    · exact valuationNeZeroIffLt S d hz hValueNonneg_22 (by rw [hκ]; exact hr)
  have hplImpl : coordinateWronskian D a i j = coordinateWronskian D a i j / (a i * a j) * (a i * a j) :=
    (div_mul_cancel₀ _ (mul_ne_zero (ha i) (ha j))).symm
  have hN : maxCoordinateValuation (S.w d) a ≠ 0 := hi ▸ (Valuation.ne_zero_iff _).mpr (ha i)
  rw [← hκ, ← hAlgebraMapIdentity_80, ← hwr]
  unfold maxWronskianRatio
  rw [le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))]
  calc S.w d (coordinateWronskian D a i j / (a i * a j)) * maxCoordinateValuation (S.w d) a ^ 2 = S.w d (coordinateWronskian D a i j) := by
        rw [hplImpl, map_mul, map_mul, hi, hj, sq, div_mul_cancel₀ _ (mul_ne_zero (ha i) (ha j))]
    _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (i, j))

theorem powBoundInProof_1824 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (_hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X) (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (_hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (hK : (∃ c : K, S.finsuppStrictBound (algebraMap K F c) = 1 ∧ S.finsuppStrictBound (algebraMap K F c - 1) = 1 ∧
      S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < maxCoordinateValuation S.finsuppStrictBound a ^ 4) ∧
    (∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → ∃ κ : K,
      S.finsuppStrictBound (algebraMap K F κ) = maxWronskianRatio D S.finsuppStrictBound a ∧
      S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - algebraMap K F κ) < maxWronskianRatio D S.finsuppStrictBound a))
    (hF : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (_hG : ∀ d q, ¬ ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) :
    ∀ d, X ^ 2 ≤ maxWronskianRatio D (S.w d) a ^ 4 := by
  intro d
  have ha := hs.ne
  have e0 : subMemSubmodule a (algebraMap K F z) (0, false) = a := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  have e1 : subMemSubmodule a (algebraMap K F z) (0, true) = existsFrameFlat a := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  have h01Impl := hF d (0, false)
  have h23 := hF d (0, true)
  rw [e0] at h01Impl
  rw [e1] at h23
  have hPowEqBy_30 := leSupMemUnivEq (S.w d) a 0 1 (maxBound_95 (S.w d) a (ha 0) h01Impl)
  have hMaxEqBy_13 : S.w d (a 2) = maxCoordinateValuation (S.w d) a ∨ S.w d (a 3) = maxCoordinateValuation (S.w d) a := by
    apply leSupMemUnivEq (S.w d) a 2 3
    exact le_trans (supLeFinCasesLe (S.w d) a)
      (maxBound_95 (S.w d) (existsFrameFlat a) (ha 2) h23)
  have st := powBoundInProof_1783 S a X ha hB hK.2 d
  rcases hPowEqBy_30 with h0 | h0 <;> rcases hMaxEqBy_13 with h2 | h2
  · exact st 0 2 (by decide) h0 h2
  · exact st 0 3 (by decide) h0 h2
  · exact st 1 2 (by decide) h0 h2
  · exact st 1 3 (by decide) h0 h2

end finiteTypeSubalgebra

theorem finiteTypeSubalgebra : submoduleInProof_22 SubalgebraPrimeSpectrumCondition_2 := by
  intro arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax K F _ _ _ _ _ D S a z X hz hs ht ho
  have hA := finiteTypeSubalgebra.algebraMapLtOne_36 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho
  have hB := finiteTypeSubalgebra.powIdentity_784 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA
  have key : (∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) ∧
      (∀ d, ¬ ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) ∧
      ∀ d, X ^ 2 ≤ maxWronskianRatio D (S.w d) a ^ 4 := by
    by_cases hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a
    · have hC := finiteTypeSubalgebra.algebraMapLtOne_46 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO
      have hD := finiteTypeSubalgebra.algebraMapLePow_11 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC
      exact ⟨hC, fun d ⟨q, hq⟩ => (hD d).1 q hq, fun d => (hD d).2⟩
    · have hK := finiteTypeSubalgebra.algebraMapIdentity_579 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO
      have hF := finiteTypeSubalgebra.algebraMapLtOne_39 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hO hK.1
      have hG := finiteTypeSubalgebra.algebraMapInProof_127 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hK hF
      have hH := finiteTypeSubalgebra.powBoundInProof_1824 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hK hF hG
      exact ⟨hF, fun d ⟨q, hq⟩ => hG d q hq, hH⟩
  intro d
  refine finiteTypeSubalgebra.neron S a _ X ht key.2.1 (fun d => ?_) d
  have h2 : ¬ ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1 := fun ⟨q, hq⟩ => key.1 d q hq
  unfold xi2
  rw [dite_eq_right (key.2.1 d), dite_eq_right h2]
  exact le_trans (key.2.2 d) (pow_le_pow_left' (le_max_left _ _) 4)

end Arithmetic.FourTermEighthPowers
end
end

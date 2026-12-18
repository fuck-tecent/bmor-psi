import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPR03

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module WronskianRatioBounds.SubgroupEquiv -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

section
theorem mulStrictBound_3 {a b c : Γ} (h : a < b) (hc : c ≠ 0) : a * c < b * c := by
  by_contra h'
  push Not at h'
  have h2 := mul_le_mul' h' (le_refl c⁻¹)
  rw [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2
  exact absurd h (not_lt.2 h2)

theorem mulStrictBound_47 {a b c : Γ} (h : a < b) (hc : c ≠ 0) : c * a < c * b := by
  rw [mul_comm c a, mul_comm c b]; exact mulStrictBound_3 h hc

theorem aLtB_2 {a b c : Γ} (h : a * c < b * c) : a < b := by
  by_contra h'
  push Not at h'
  exact absurd h (not_lt.2 (mul_le_mul' h' le_rfl))

theorem aLtB_19 {a b c : Γ} (h : c * a < c * b) : a < b :=
  aLtB_2 (by rwa [mul_comm c a, mul_comm c b] at h)

theorem aLeB_25 {a b c : Γ} (h : c * a ≤ c * b) (hc : c ≠ 0) : a ≤ b := by
  rw [mul_comm c a, mul_comm c b] at h
  have h2 := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2

theorem yLtPow {N y X : Γ} (hN : N ≠ 0) (n : ℕ) (h : N * (y / N ^ (n + 1)) < X) : y < X * N ^ n := by
  have e : N * (y / N ^ (n + 1)) = y / N ^ n := by
    rw [pow_succ, mul_comm (N ^ n) N, mul_div_assoc', mul_div_mul_left y (N ^ n) hN]

  rw [e] at h
  exact (div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero n hN))).1 h

theorem powIdentity_1222 (M E N : Γ) : (M / N * (E / N ^ 2)) ^ 2 = (M * E) ^ 2 / N ^ 6 := by
  rw [div_mul_div_comm, div_pow, ← pow_succ', ← pow_mul]

theorem powIdentity_659 (P E N : Γ) : P / N ^ 2 * (E / N ^ 2) = P * E / N ^ 4 := by
  rw [div_mul_div_comm, ← pow_add]

theorem powIdentity_552 (m N : Γ) : (m / N ^ 3) ^ 2 = m ^ 2 / N ^ 6 := by
  rw [div_pow, ← pow_mul]

theorem powIdentity_717 (X N : Γ) : N * N * (X * N ^ 4) = X * N ^ 6 := by
  rw [← sq, mul_left_comm, ← pow_add]

theorem powIdentity_1038 (X N : Γ) : N ^ 7 * (X * N ^ 6) = X * N ^ 13 := by
  rw [mul_left_comm, ← pow_add]

theorem powIdentity_1098 (M E : Γ) : E * (M ^ 8 * M * E) = M ^ 7 * (M * E) ^ 2 := by
  rw [← pow_succ, mul_comm E, mul_assoc, ← sq, mul_pow, ← mul_assoc, ← pow_add]

theorem powIdentity_688 (P Q N : Γ) : P * (N ^ 8 * N * Q) = P * Q * N ^ 9 := by
  rw [mul_comm (N ^ 8 * N) Q, ← mul_assoc P Q, ← pow_succ]

theorem powIdentity_528 (X N : Γ) : X * N ^ 13 = X * N ^ 4 * N ^ 9 := by
  rw [mul_assoc, ← pow_add]

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem arithmeticEq_21 (a : Fin 4 → F) (i j : Fin 4) : coordinateWronskian D a j i = -coordinateWronskian D a i j := by
  simp only [coordinateWronskian]; ring

theorem valueEqZero_1477 (a : Fin 4 → F) (i : Fin 4) : coordinateWronskian D a i i = 0 := by
  simp only [coordinateWronskian]; ring

theorem mulIdentity_1329 (a : Fin 4 → F) (i j k : Fin 4) :
    a k * coordinateWronskian D a i j = a j * coordinateWronskian D a i k - a i * coordinateWronskian D a j k := by
  simp only [coordinateWronskian]; ring

theorem powIdentity_362 (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  simp only [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  ring

theorem powIdentity_340 [CharZero F] (b : Fin 4 → F) (e : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 2 ^ 7 * coordinateWronskian D b 2 3 = b 0 ^ 7 * coordinateWronskian D b 0 3 - b 1 ^ 7 * coordinateWronskian D b 1 3 := by
  have hQ : 8 * b 0 ^ 7 * D (b 0) + 8 * b 3 ^ 7 * D (b 3) = 8 * b 1 ^ 7 * D (b 1) + 8 * b 2 ^ 7 * D (b 2) := by
    have h := congrArg D e
    rw [map_add, map_add, powIdentity_362 D, powIdentity_362 D, powIdentity_362 D, powIdentity_362 D] at h
    exact h
  have h8Impl : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h8Impl
  simp only [coordinateWronskian]
  linear_combination (-8 * D (b 3)) * e + b 3 * hQ

theorem matrixIdentity_741 (a c : Fin 4 → F) :
    deletedCoordinateMinor D a c 0 = Matrix.det !![a 1, D (a 1), c 1; a 2, D (a 2), c 2; a 3, D (a 3), c 3] := by
  unfold deletedCoordinateMinor; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem matrixIdentity_710 (a c : Fin 4 → F) :
    deletedCoordinateMinor D a c 2 = Matrix.det !![a 0, D (a 0), c 0; a 1, D (a 1), c 1; a 3, D (a 3), c 3] := by
  unfold deletedCoordinateMinor; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem matrixIdentity_703 (a c : Fin 4 → F) :
    deletedCoordinateMinor D a c 3 = Matrix.det !![a 0, D (a 0), c 0; a 1, D (a 1), c 1; a 2, D (a 2), c 2] := by
  unfold deletedCoordinateMinor; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem matrixIdentityMatrixEq_9 (x y : Fin 4 → F) :
    deletedCoordinateMinor D ![x 2, x 3, x 0, x 1] ![y 2, y 3, y 0, y 1] 0 = deletedCoordinateMinor D x y 2 := by
  rw [matrixIdentity_741, matrixIdentity_710]; simp [Matrix.det_fin_three]; ring
theorem matrixIdentityMatrixEq_7 (x y : Fin 4 → F) :
    deletedCoordinateMinor D ![x 3, x 2, x 1, x 0] ![y 3, y 2, y 1, y 0] 0 = -deletedCoordinateMinor D x y 3 := by
  rw [matrixIdentity_741, matrixIdentity_703]; simp [Matrix.det_fin_three]; ring
theorem matrixIdentityMatrixEq_8 (x y : Fin 4 → F) :
    deletedCoordinateMinor D ![x 1, x 0, x 3, x 2] ![y 1, y 0, y 3, y 2] 2 = -deletedCoordinateMinor D x y 3 := by
  rw [matrixIdentity_710, matrixIdentity_703]; simp [Matrix.det_fin_three]; ring

omit [Field F] in
theorem finCasesEq_15 (δ : F → F) (b : Fin 4 → F) (i j k l : Fin 4) :
    δ ∘ ![b i, b j, b k, b l] = ![(δ ∘ b) i, (δ ∘ b) j, (δ ∘ b) k, (δ ∘ b) l] := by
  funext x; fin_cases x <;> rfl

theorem arithmeticEq_19 (δ : F → F) (b : Fin 4 → F) : FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 2 b) 0 = FourTermEighthPowers.scaledDifferentialMinor D δ b 2 := by
  show 4 * deletedCoordinateMinor D ![b 2, b 3, b 0, b 1] (δ ∘ ![b 2, b 3, b 0, b 1]) 0 = 4 * deletedCoordinateMinor D b (δ ∘ b) 2
  rw [finCasesEq_15 δ b 2 3 0 1, matrixIdentityMatrixEq_9]
theorem arithmeticEq_15 (δ : F → F) (b : Fin 4 → F) : FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 3 b) 0 = -FourTermEighthPowers.scaledDifferentialMinor D δ b 3 := by
  show 4 * deletedCoordinateMinor D ![b 3, b 2, b 1, b 0] (δ ∘ ![b 3, b 2, b 1, b 0]) 0 = -(4 * deletedCoordinateMinor D b (δ ∘ b) 3)
  rw [finCasesEq_15 δ b 3 2 1 0, matrixIdentityMatrixEq_7]; ring
theorem arithmeticEq_25 (δ : F → F) (b : Fin 4 → F) : FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 1 b) 2 = -FourTermEighthPowers.scaledDifferentialMinor D δ b 3 := by
  show 4 * deletedCoordinateMinor D ![b 1, b 0, b 3, b 2] (δ ∘ ![b 1, b 0, b 3, b 2]) 2 = -(4 * deletedCoordinateMinor D b (δ ∘ b) 3)
  rw [finCasesEq_15 δ b 1 0 3 2, matrixIdentityMatrixEq_8]; ring

theorem leAntisymmUnivEq_2 (w : Valuation F Γ) (x c : Fin 4 → F) (h1 : ∀ i, ∃ j, c i = x j)
    (h2 : ∀ j, ∃ i, c i = x j) : maxCoordinateValuation w c = maxCoordinateValuation w x := by
  apply le_antisymm
  · show (Finset.univ.sup fun i => w (c i)) ≤ _
    apply Finset.sup_le; intro i _; obtain ⟨j, hj⟩ := h1 i; rw [hj]; exact leSupMemUnivLe_2 w x j
  · show (Finset.univ.sup fun i => w (x i)) ≤ _
    apply Finset.sup_le; intro j _; obtain ⟨i, hi⟩ := h2 j; rw [← hi]; exact leSupMemUnivLe_2 w c i
end

end Arithmetic.TwoAdicEighthPowers

namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem powLtMul [CharZero F] (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (s : FourTermEighthPowers.SubMatrixRelEqCases D b)
    {X : Γ} (hem : FourTermEighthPowers.firstPairValuationRatio w b < 1) (h1 : (FourTermEighthPowers.firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2 ≤ X)
    (h2 : FourTermEighthPowers.firstWronskianRatio D w b * maxWronskianRatio D w b ≤ X) (h3 : FourTermEighthPowers.univSup_4 D w δ b < X) :
    FourTermEighthPowers.scaledMinorValuationRatio D w δ b 2 ^ 2 < X ∧ FourTermEighthPowers.firstWronskianRatio D w b * maxWronskianRatio D w b < X := by
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (s.ne i)
  obtain ⟨N, hNe⟩ : ∃ N, maxCoordinateValuation w b = N := ⟨_, rfl⟩
  obtain ⟨E, hOneLeMul_5⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) = E := ⟨_, rfl⟩
  obtain ⟨M, hMatrixDistinct⟩ : ∃ M, max (w (b 0)) (w (b 1)) = M := ⟨_, rfl⟩
  have hle : ∀ i, w (b i) ≤ N := fun i => by rw [← hNe]; exact leSupMemUnivLe_2 w b i
  have hN : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hb 0)) (hle 0))
  have hNLeP : ∀ n : ℕ, 0 < N ^ n := fun n => zero_lt_iff.2 (pow_ne_zero n hN)
  have hpreimageSub : ∀ i j, w (coordinateWronskian D b i j) ≤ E := fun i j => by
    rw [← hOneLeMul_5]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (i, j))
  have hPowBound_94 : w (coordinateWronskian D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (s.atTopAlgebraMap 0 1 (by decide))
  have hE : E ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hPowBound_94) (hpreimageSub 0 1))
  have hX : X ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h3)
  have hb0Impl : w (b 0) ≤ M := by rw [← hMatrixDistinct]; exact le_max_left _ _
  have hb1 : w (b 1) ≤ M := by rw [← hMatrixDistinct]; exact le_max_right _ _
  have hMN : M < N := by
    have h := hem
    unfold FourTermEighthPowers.firstPairValuationRatio at h
    rw [hNe, hMatrixDistinct] at h
    exact (div_lt_one₀ (zero_lt_iff.2 hN)).1 h
  have hMulLeMulLeftIdentity : X * N ^ 4 ≠ 0 := mul_ne_zero hX (pow_ne_zero 4 hN)
  have hPowEqPowMul : X * N ^ 6 ≠ 0 := mul_ne_zero hX (pow_ne_zero 6 hN)
  have h1Impl : (M * E) ^ 2 ≤ X * N ^ 6 := by
    have h := h1
    unfold FourTermEighthPowers.firstPairValuationRatio maxWronskianRatio at h
    rw [hNe, hMatrixDistinct, hOneLeMul_5, powIdentity_1222] at h
    exact (div_le_iff₀ (hNLeP 6)).1 h
  have h2' : w (coordinateWronskian D b 0 1) * E ≤ X * N ^ 4 := by
    have h := h2
    unfold FourTermEighthPowers.firstWronskianRatio maxWronskianRatio at h
    rw [hNe, hOneLeMul_5, powIdentity_659] at h
    exact (div_le_iff₀ (hNLeP 4)).1 h
  have hbe : w (b 0 ^ 8 - b 1 ^ 8) ≤ M ^ 8 := by
    apply Valuation.map_sub_le <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le hb0Impl 8
    · exact pow_le_pow_left₀ zero_le hb1 8
  have hSubEqMvPolynomial : w (b 1 ^ 8 - b 0 ^ 8) ≤ M ^ 8 := by
    apply Valuation.map_sub_le <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le hb1 8
    · exact pow_le_pow_left₀ zero_le hb0Impl 8
  have hPowEqPowSucc_4 : M ^ 8 < N ^ 8 := pow_lt_pow_left₀ hMN zero_le (by norm_num)
  have hPowEqPowLtPowLeft_2 : M ^ 7 < N ^ 7 := pow_lt_pow_left₀ hMN zero_le (by norm_num)
  have h23 : w (b 2) = N ∧ w (b 3) = N := by
    have hmax : max (w (b 2)) (w (b 3)) = N := by
      apply le_antisymm (max_le (hle 2) (hle 3))
      obtain ⟨i, hi⟩ := existsExistsMemEqSupUniv w b
      rw [hNe] at hi
      fin_cases i
      · exact absurd ((le_of_eq hi.symm).trans hb0Impl) (not_le.2 hMN)
      · exact absurd ((le_of_eq hi.symm).trans hb1) (not_le.2 hMN)
      · exact (le_of_eq hi.symm).trans (le_max_left _ _)
      · exact (le_of_eq hi.symm).trans (le_max_right _ _)
    apply leMaxLeftLeMaxRightEq w hN hmax
    have e2 : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -s.eq
    rw [e2]; exact lt_of_le_of_lt hbe hPowEqPowSucc_4
  obtain ⟨hw2Impl, hPowIdentity_11⟩ := h23
  have equivPerm : ∀ i j, w (coordinateWronskian D b j i) = w (coordinateWronskian D b i j) := fun i j => by
    rw [arithmeticEq_21 D, Valuation.map_neg]
  have hMulEqBy_202 : N * w (coordinateWronskian D b 0 1) ≤ M * E := by
    have h := congrArg w (mulIdentity_1329 D b 0 1 3)
    rw [map_mul, hPowIdentity_11] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul]
    · exact mul_le_mul' hb1 (hpreimageSub 0 3)
    · exact mul_le_mul' hb0Impl (hpreimageSub 1 3)
  have hPowEqBy_599 : N ^ 7 * w (coordinateWronskian D b 2 3) ≤ M ^ 7 * E := by
    have h := congrArg w (powIdentity_340 D b s.eq)
    rw [map_mul, map_pow, hw2Impl] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul, map_pow]
    · exact mul_le_mul' (pow_le_pow_left₀ zero_le hb0Impl 7) (hpreimageSub 0 3)
    · exact mul_le_mul' (pow_le_pow_left₀ zero_le hb1 7) (hpreimageSub 1 3)
  have hMaxEqBy_38 : N * w (coordinateWronskian D b 0 3) ≤ max (N * w (coordinateWronskian D b 0 2)) (M * w (coordinateWronskian D b 2 3)) := by
    have h := congrArg w (mulIdentity_1329 D b 0 3 2)
    rw [map_mul, hw2Impl] at h
    rw [h]
    refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' hPowIdentity_11.le le_rfl
    · exact mul_le_mul' hb0Impl (equivPerm 2 3).le
  have hMaxEqBy_4 : N * w (coordinateWronskian D b 1 2) ≤ max (N * w (coordinateWronskian D b 1 3)) (M * w (coordinateWronskian D b 2 3)) := by
    have h := congrArg w (mulIdentity_1329 D b 1 2 3)
    rw [map_mul, hPowIdentity_11] at h
    rw [h]
    refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' hw2Impl.le le_rfl
    · exact mul_le_mul' hb1 le_rfl
  have aIdentity_77 : w (coordinateWronskian D b 0 1) < E :=
    aLtB_19 (lt_of_le_of_lt hMulEqBy_202 (mulStrictBound_3 hMN hE))
  have hMulLeMul_2 : w (coordinateWronskian D b 2 3) < E :=
    aLtB_19 (lt_of_le_of_lt hPowEqBy_599 (mulStrictBound_3 hPowEqPowLtPowLeft_2 hE))
  have hMaxIdentity_45 : w (coordinateWronskian D b 0 3) ≤ max (w (coordinateWronskian D b 0 2)) (w (coordinateWronskian D b 2 3)) :=
    aLeB_25 (hMaxEqBy_38.trans (max_le (mul_le_mul' le_rfl (le_max_left _ _))
      (mul_le_mul' hMN.le (le_max_right _ _)))) hN
  have hMaxIdentity_28 : w (coordinateWronskian D b 1 2) ≤ max (w (coordinateWronskian D b 1 3)) (w (coordinateWronskian D b 2 3)) :=
    aLeB_25 (hMaxEqBy_4.trans (max_le (mul_le_mul' le_rfl (le_max_left _ _))
      (mul_le_mul' hMN.le (le_max_right _ _)))) hN
  have hnuImpl : ∀ k, FourTermEighthPowers.derivativeInProof_2 D w δ (FourTermEighthPowers.equivPermLam k b) < X := fun k =>
    lt_of_le_of_lt (Finset.le_sup (f := fun k => FourTermEighthPowers.derivativeInProof_2 D w δ (FourTermEighthPowers.equivPermLam k b)) (Finset.mem_univ k)) h3
  have hm2Impl : w (FourTermEighthPowers.scaledDifferentialMinor D δ b 2) ^ 2 < X * N ^ 6 := by
    have h := hnuImpl 2
    have hA : maxCoordinateValuation w (FourTermEighthPowers.equivPermLam 2 b) = N := by rw [← hNe]; exact leAntisymmFinCasesEq w b
    have h0 : w (FourTermEighthPowers.equivPermLam 2 b 0) = maxCoordinateValuation w (FourTermEighthPowers.equivPermLam 2 b) := by rw [hA]; exact hw2Impl
    unfold FourTermEighthPowers.derivativeInProof_2 at h
    rw [ite_eq_left h0, hA] at h
    have e : FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam 2 b) = (FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 2 b) 0 ^ 2 +
        b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1) / b 2 ^ 7 := rfl
    rw [e, map_div₀, map_pow, hw2Impl] at h
    have h' := yLtPow hN 6 h
    have hT : w (b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1) < X * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, hPowIdentity_11, equivPerm 1 3]
      calc N * w (b 0) * w (coordinateWronskian D b 1 3) * w (coordinateWronskian D b 0 1)
          ≤ N * M * (w (coordinateWronskian D b 0 1) * E) := by
            rw [mul_assoc (N * w (b 0))]
            exact mul_le_mul' (mul_le_mul' le_rfl hb0Impl) (by rw [mul_comm]; exact mul_le_mul' le_rfl (hpreimageSub 1 3))
        _ ≤ N * M * (X * N ^ 4) := mul_le_mul' le_rfl h2'
        _ < N * N * (X * N ^ 4) := mulStrictBound_3 (mulStrictBound_47 hMN hN) hMulLeMulLeftIdentity
        _ = X * N ^ 6 := powIdentity_717 X N
    rw [← arithmeticEq_19 D δ b, ← map_pow]
    have e2 : FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 2 b) 0 ^ 2 = (FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 2 b) 0 ^ 2 +
        b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1) - b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1 := by ring
    rw [e2]
    exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h' hT)
  have hMBound : w (FourTermEighthPowers.scaledDifferentialMinor D δ b 3) ^ 2 < X * N ^ 6 := by
    have h := hnuImpl 3
    have hA : maxCoordinateValuation w (FourTermEighthPowers.equivPermLam 3 b) = N := by
      rw [← hNe]
      refine leAntisymmUnivEq_2 w b _ (fun i => ?_) (fun j => ?_)
      · fin_cases i
        exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
      · fin_cases j
        exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
    have h0 : w (FourTermEighthPowers.equivPermLam 3 b 0) = maxCoordinateValuation w (FourTermEighthPowers.equivPermLam 3 b) := by rw [hA]; exact hPowIdentity_11
    unfold FourTermEighthPowers.derivativeInProof_2 at h
    rw [ite_eq_left h0, hA] at h
    have e : FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam 3 b) = (FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 3 b) 0 ^ 2 +
        b 2 * b 1 * coordinateWronskian D b 2 0 * coordinateWronskian D b 1 0) / b 3 ^ 7 := rfl
    rw [e, map_div₀, map_pow, hPowIdentity_11] at h
    have h' := yLtPow hN 6 h
    have hT : w (b 2 * b 1 * coordinateWronskian D b 2 0 * coordinateWronskian D b 1 0) < X * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, hw2Impl, equivPerm 0 2, equivPerm 0 1]
      calc N * w (b 1) * w (coordinateWronskian D b 0 2) * w (coordinateWronskian D b 0 1)
          ≤ N * M * (w (coordinateWronskian D b 0 1) * E) := by
            rw [mul_assoc (N * w (b 1))]
            exact mul_le_mul' (mul_le_mul' le_rfl hb1) (by rw [mul_comm]; exact mul_le_mul' le_rfl (hpreimageSub 0 2))
        _ ≤ N * M * (X * N ^ 4) := mul_le_mul' le_rfl h2'
        _ < N * N * (X * N ^ 4) := mulStrictBound_3 (mulStrictBound_47 hMN hN) hMulLeMulLeftIdentity
        _ = X * N ^ 6 := powIdentity_717 X N
    have e3Impl : FourTermEighthPowers.scaledDifferentialMinor D δ b 3 = -FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 3 b) 0 := by rw [arithmeticEq_15 D δ b]; ring
    rw [e3Impl, Valuation.map_neg, ← map_pow]
    have e2 : FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 3 b) 0 ^ 2 = (FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 3 b) 0 ^ 2 +
        b 2 * b 1 * coordinateWronskian D b 2 0 * coordinateWronskian D b 1 0) - b 2 * b 1 * coordinateWronskian D b 2 0 * coordinateWronskian D b 1 0 := by ring
    rw [e2]
    exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h' hT)
  have h13 : w (coordinateWronskian D b 1 3) * w (coordinateWronskian D b 0 1) < X * N ^ 4 := by
    have h := hnuImpl 0
    have hA : maxCoordinateValuation w (FourTermEighthPowers.equivPermLam 0 b) = N := hNe
    have hn0Impl : ¬ w (FourTermEighthPowers.equivPermLam 0 b 0) = maxCoordinateValuation w (FourTermEighthPowers.equivPermLam 0 b) := by
      rw [hA]; exact ne_of_lt (lt_of_le_of_lt hb0Impl hMN)
    have hc2Impl : w (FourTermEighthPowers.equivPermLam 0 b 2) = maxCoordinateValuation w (FourTermEighthPowers.equivPermLam 0 b) := by rw [hA]; exact hw2Impl
    unfold FourTermEighthPowers.derivativeInProof_2 at h
    rw [ite_eq_right hn0Impl, ite_eq_left hc2Impl, hA] at h
    have e : FourTermEighthPowers.equivPerm_8 D δ (FourTermEighthPowers.equivPermLam 0 b) = (b 0 ^ 7 * FourTermEighthPowers.scaledDifferentialMinor D δ b 2 ^ 2 + coordinateWronskian D b 1 3 *
        (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1 + (b 0 ^ 8 - b 1 ^ 8) * b 0 * coordinateWronskian D b 1 3)) / b 2 ^ 14 := rfl
    rw [e, map_div₀, map_pow, hw2Impl] at h
    have h' := yLtPow hN 13 h
    have hA1 : w (b 0 ^ 7 * FourTermEighthPowers.scaledDifferentialMinor D δ b 2 ^ 2) < X * N ^ 13 := by
      rw [map_mul, map_pow, map_pow]
      calc w (b 0) ^ 7 * w (FourTermEighthPowers.scaledDifferentialMinor D δ b 2) ^ 2 ≤ N ^ 7 * w (FourTermEighthPowers.scaledDifferentialMinor D δ b 2) ^ 2 :=
            mul_le_mul' (pow_le_pow_left₀ zero_le (hle 0) 7) le_rfl
        _ < N ^ 7 * (X * N ^ 6) := mulStrictBound_47 hm2Impl (pow_ne_zero 7 hN)
        _ = X * N ^ 13 := powIdentity_1038 X N
    have hA2 : w (coordinateWronskian D b 1 3 * ((b 0 ^ 8 - b 1 ^ 8) * b 0 * coordinateWronskian D b 1 3)) < X * N ^ 13 := by
      rw [map_mul, map_mul, map_mul]
      calc w (coordinateWronskian D b 1 3) * (w (b 0 ^ 8 - b 1 ^ 8) * w (b 0) * w (coordinateWronskian D b 1 3))
          ≤ E * (M ^ 8 * M * E) := mul_le_mul' (hpreimageSub 1 3) (mul_le_mul' (mul_le_mul' hbe hb0Impl) (hpreimageSub 1 3))
        _ = M ^ 7 * (M * E) ^ 2 := powIdentity_1098 M E
        _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul' le_rfl h1Impl
        _ < N ^ 7 * (X * N ^ 6) := mulStrictBound_3 hPowEqPowLtPowLeft_2 hPowEqPowMul
        _ = X * N ^ 13 := powIdentity_1038 X N
    have e3Impl : coordinateWronskian D b 1 3 * (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1) = (b 0 ^ 7 * FourTermEighthPowers.scaledDifferentialMinor D δ b 2 ^ 2 + coordinateWronskian D b 1 3 *
        (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1 + (b 0 ^ 8 - b 1 ^ 8) * b 0 * coordinateWronskian D b 1 3)) -
        b 0 ^ 7 * FourTermEighthPowers.scaledDifferentialMinor D δ b 2 ^ 2 - coordinateWronskian D b 1 3 * ((b 0 ^ 8 - b 1 ^ 8) * b 0 * coordinateWronskian D b 1 3) := by ring
    have hmainImpl : w (coordinateWronskian D b 1 3 * (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1)) < X * N ^ 13 := by
      rw [e3Impl]
      exact lt_of_le_of_lt ((Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl))
        (max_lt (max_lt h' hA1) hA2)
    rw [map_mul, map_mul, map_mul, map_pow, hw2Impl, hPowIdentity_11, powIdentity_688, powIdentity_528] at hmainImpl
    exact aLtB_2 hmainImpl
  have hAddSubgroupBound : w (coordinateWronskian D b 0 2) * w (coordinateWronskian D b 0 1) < X * N ^ 4 := by
    have h := hnuImpl 1
    have hA : maxCoordinateValuation w (FourTermEighthPowers.equivPermLam 1 b) = N := by
      rw [← hNe]
      refine leAntisymmUnivEq_2 w b _ (fun i => ?_) (fun j => ?_)
      · fin_cases i
        exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
      · fin_cases j
        exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    have hn0Impl : ¬ w (FourTermEighthPowers.equivPermLam 1 b 0) = maxCoordinateValuation w (FourTermEighthPowers.equivPermLam 1 b) := by
      rw [hA]; exact ne_of_lt (lt_of_le_of_lt hb1 hMN)
    have hc2Impl : w (FourTermEighthPowers.equivPermLam 1 b 2) = maxCoordinateValuation w (FourTermEighthPowers.equivPermLam 1 b) := by rw [hA]; exact hPowIdentity_11
    unfold FourTermEighthPowers.derivativeInProof_2 at h
    rw [ite_eq_right hn0Impl, ite_eq_left hc2Impl, hA] at h
    have e : FourTermEighthPowers.equivPerm_8 D δ (FourTermEighthPowers.equivPermLam 1 b) = (b 1 ^ 7 * FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 1 b) 2 ^ 2 + coordinateWronskian D b 0 2 *
        (b 3 ^ 8 * b 2 * coordinateWronskian D b 1 0 + (b 1 ^ 8 - b 0 ^ 8) * b 1 * coordinateWronskian D b 0 2)) / b 3 ^ 14 := rfl
    rw [e, arithmeticEq_25 D δ b, map_div₀, map_pow, hPowIdentity_11] at h
    have h' := yLtPow hN 13 h
    have hA1 : w (b 1 ^ 7 * (-FourTermEighthPowers.scaledDifferentialMinor D δ b 3) ^ 2) < X * N ^ 13 := by
      rw [map_mul, map_pow, map_pow, Valuation.map_neg]
      calc w (b 1) ^ 7 * w (FourTermEighthPowers.scaledDifferentialMinor D δ b 3) ^ 2 ≤ N ^ 7 * w (FourTermEighthPowers.scaledDifferentialMinor D δ b 3) ^ 2 :=
            mul_le_mul' (pow_le_pow_left₀ zero_le (hle 1) 7) le_rfl
        _ < N ^ 7 * (X * N ^ 6) := mulStrictBound_47 hMBound (pow_ne_zero 7 hN)
        _ = X * N ^ 13 := powIdentity_1038 X N
    have hA2 : w (coordinateWronskian D b 0 2 * ((b 1 ^ 8 - b 0 ^ 8) * b 1 * coordinateWronskian D b 0 2)) < X * N ^ 13 := by
      rw [map_mul, map_mul, map_mul]
      calc w (coordinateWronskian D b 0 2) * (w (b 1 ^ 8 - b 0 ^ 8) * w (b 1) * w (coordinateWronskian D b 0 2))
          ≤ E * (M ^ 8 * M * E) := mul_le_mul' (hpreimageSub 0 2) (mul_le_mul' (mul_le_mul' hSubEqMvPolynomial hb1) (hpreimageSub 0 2))
        _ = M ^ 7 * (M * E) ^ 2 := powIdentity_1098 M E
        _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul' le_rfl h1Impl
        _ < N ^ 7 * (X * N ^ 6) := mulStrictBound_3 hPowEqPowLtPowLeft_2 hPowEqPowMul
        _ = X * N ^ 13 := powIdentity_1038 X N
    have e3Impl : coordinateWronskian D b 0 2 * (b 3 ^ 8 * b 2 * coordinateWronskian D b 1 0) = (b 1 ^ 7 * (-FourTermEighthPowers.scaledDifferentialMinor D δ b 3) ^ 2 + coordinateWronskian D b 0 2 *
        (b 3 ^ 8 * b 2 * coordinateWronskian D b 1 0 + (b 1 ^ 8 - b 0 ^ 8) * b 1 * coordinateWronskian D b 0 2)) -
        b 1 ^ 7 * (-FourTermEighthPowers.scaledDifferentialMinor D δ b 3) ^ 2 - coordinateWronskian D b 0 2 * ((b 1 ^ 8 - b 0 ^ 8) * b 1 * coordinateWronskian D b 0 2) := by ring
    have hmainImpl : w (coordinateWronskian D b 0 2 * (b 3 ^ 8 * b 2 * coordinateWronskian D b 1 0)) < X * N ^ 13 := by
      rw [e3Impl]
      exact lt_of_le_of_lt ((Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl))
        (max_lt (max_lt h' hA1) hA2)
    rw [map_mul, map_mul, map_mul, map_pow, hPowIdentity_11, hw2Impl, equivPerm 0 1, powIdentity_688, powIdentity_528] at hmainImpl
    exact aLtB_2 hmainImpl
  have hPowEqLtOfLtOfLe_5 : w (coordinateWronskian D b 0 1) * w (coordinateWronskian D b 0 1) < X * N ^ 4 := lt_of_lt_of_le (mulStrictBound_47 aIdentity_77 hPowBound_94) h2'
  have hPowEqLtOfLtOfLe : w (coordinateWronskian D b 0 1) * w (coordinateWronskian D b 2 3) < X * N ^ 4 := lt_of_lt_of_le (mulStrictBound_47 hMulLeMul_2 hPowBound_94) h2'
  have hPowEqMulComm_2 : w (coordinateWronskian D b 0 1) * w (coordinateWronskian D b 0 2) < X * N ^ 4 := by rw [mul_comm]; exact hAddSubgroupBound
  have hPowEqMulComm : w (coordinateWronskian D b 0 1) * w (coordinateWronskian D b 1 3) < X * N ^ 4 := by rw [mul_comm]; exact h13
  have sf : ∀ i, w (coordinateWronskian D b i i) = 0 := fun i => by rw [valueEqZero_1477 D, map_zero]
  have key : ∀ i j, w (coordinateWronskian D b i j) ≤ w (coordinateWronskian D b 0 2) ∨ w (coordinateWronskian D b i j) ≤ w (coordinateWronskian D b 1 3) ∨
      w (coordinateWronskian D b i j) ≤ w (coordinateWronskian D b 0 1) ∨ w (coordinateWronskian D b i j) ≤ w (coordinateWronskian D b 2 3) := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact Or.inl (by rw [sf]; exact zero_le)
      | exact Or.inl le_rfl
      | exact Or.inr (Or.inl le_rfl)
      | exact Or.inr (Or.inr (Or.inl le_rfl))
      | exact Or.inr (Or.inr (Or.inr le_rfl))
      | exact Or.inl (le_of_eq (equivPerm _ _))
      | exact Or.inr (Or.inl (le_of_eq (equivPerm _ _)))
      | exact Or.inr (Or.inr (Or.inl (le_of_eq (equivPerm _ _))))
      | exact Or.inr (Or.inr (Or.inr (le_of_eq (equivPerm _ _))))
      | exact (le_max_iff.1 hMaxIdentity_45).elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 ((equivPerm _ _).trans_le hMaxIdentity_45)).elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 hMaxIdentity_28).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 ((equivPerm _ _).trans_le hMaxIdentity_28)).elim (fun h => Or.inr (Or.inl h))
          (fun h => Or.inr (Or.inr (Or.inr h)))
  have base : ∀ i j, w (coordinateWronskian D b 0 1) * w (coordinateWronskian D b i j) < X * N ^ 4 := fun i j => by
    rcases key i j with h | h | h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hPowEqMulComm_2
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hPowEqMulComm
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hPowEqLtOfLtOfLe_5
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hPowEqLtOfLtOfLe
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
  rw [hOneLeMul_5] at hq
  have hPowEqBase : w (coordinateWronskian D b 0 1) * E < X * N ^ 4 := by rw [hq]; exact base q.1 q.2
  unfold FourTermEighthPowers.scaledMinorValuationRatio FourTermEighthPowers.firstWronskianRatio maxWronskianRatio
  rw [hNe, hOneLeMul_5, powIdentity_659, powIdentity_552]
  exact ⟨(div_lt_iff₀ (hNLeP 6)).2 hm2Impl, (div_lt_iff₀ (hNLeP 4)).2 hPowEqBase⟩

theorem subgroupEquiv_20 : binaryPolynomialBinaryPolynomial_4.subgroupEquiv_4 := by
  intro K F _ _ _ _ D w δ b X _ s hem h1 h2 h3
  exact powLtMul w δ s hem h1 h2 h3

end
end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicResidueFields.Term4 -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers.SupportMonomialCondition_2
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.elimInProof_16 Arithmetic.TwoAdicEighthPowers.StdElimCondition

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
theorem logBound_5 (S : DualNumberInProof 2 K F D) (hN : InfDetFinDimData K S.finsuppStrictBound) {c : K} (hc : ‖c‖ ≤ 1) (d : S.Dir) :
    S.w d ((algebraMap K F) c) ≤ 1 := by
  have : S.finsuppStrictBound ((algebraMap K F) c) ≤ 1 := by
    have := (hN c 1).2 (by rw [norm_one]; exact hc); rwa [map_one, Valuation.map_one] at this
  exact oneBound_237 d this (S.const d c)

theorem valuationIff_14 (S : DualNumberInProof 2 K F D) {c : K} {d : S.Dir} (h : S.w d ((algebraMap K F) c) < 1) (d' : S.Dir) :
    S.w d' ((algebraMap K F) c) < 1 := by
  by_cases c0 : (algebraMap K F) c = 0
  · rw [c0, Valuation.map_zero]; exact zero_lt_one
  have n : ∀ d, S.w d ((algebraMap K F) c) ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 c0
  have l : logLeNatAbs (S.w d ((algebraMap K F) c)) < 0 := by
    rcases (valueNonpos_10 (n d) h.le).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (mvPolynomialEqAeval_8 (n d) one_ne_zero (by rw [h', valueEqZero_15]) (by rw [S.const, normRightCongrRight])) h.ne
  rw [S.size] at l
  exact zLtOne (n d') (by rw [S.size]; exact l)

theorem normLeOneInProof_21 (S : DualNumberInProof 2 K F D) (hN : InfDetFinDimData K S.finsuppStrictBound) {c : K} {d : S.Dir} (h : S.w d ((algebraMap K F) c) ≤ 1) :
    ‖c‖ ≤ 1 := by
  by_cases c0 : (algebraMap K F) c = 0
  · rw [(map_eq_zero_iff _ (algebraMap K F).injective).1 c0, norm_zero]; exact zero_le_one
  have n := (Valuation.ne_zero_iff S.finsuppStrictBound).2 c0
  have l := valueNonpos_10 ((Valuation.ne_zero_iff _).2 c0) h
  rw [S.size] at l
  have : S.finsuppStrictBound ((algebraMap K F) c) ≤ 1 := aLeOne n l (by rw [S.hPrimrecSuccEqZero])
  have := (hN c 1).1 (by rwa [map_one, Valuation.map_one])
  rwa [norm_one] at this

section
variable {base : Set F} {algebraMapIff : (F → F) → Set F} (C : Complex 2 K F D base algebraMapIff)

theorem maxBound_188 {t g : F} (k : ℕ) (ht0Impl : t ≠ 0) (hg0 : g ≠ 0) (hb : g ∈ base ∧ t ∈ base)
    (hT : ∀ δ, g ∈ algebraMapIff δ ∧ t ∈ algebraMapIff δ ∧ t⁻¹ ∈ algebraMapIff δ) (hgl : g ∈ placeMax K t k)
    (hmax : ∀ z, existsMatrixTrace (C.S z) g t k ≤ 0) {x : C.V} (hx : ValuationCondition_21 C t x) (hle : (C.S x).finsuppStrictBound g ≤ 1)
    (d : (C.S x).Dir) : (C.S x).w d g ≤ max 1 ((C.S x).w d t) ^ k := by
  have genIdentity : ∀ (S : DualNumberInProof 2 K F D) d, S.w d g ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 hg0
  have matrixInProof_26 : ∀ (S : DualNumberInProof 2 K F D) d, S.w d t ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 ht0Impl
  have tendstoGtAtTop_10 : logLeNatAbs ((C.S x).w d t) = 0 := by rw [(C.S x).size, oneIdentity_83 hx, valueEqZero_15]
  have wIdentity_5 : logLeNatAbs ((C.S x).w d g) ≤ 0 := by
    rw [(C.S x).size]; exact valueNonpos_10 ((Valuation.ne_zero_iff _).2 hg0) hle
  rcases wIdentity_5.lt_or_eq with hl | hl
  · exact (zLtOne (genIdentity _ d) hl).le.trans (one_le_pow₀ (le_max_left _ _))
  have Q : (0 ≤ primrecSucc ((C.S x).w d t) → 0 ≤ primrecSucc ((C.S x).w d g)) ∧
      (primrecSucc ((C.S x).w d t) < 0 → k * primrecSucc ((C.S x).w d t) ≤ primrecSucc ((C.S x).w d g)) := by
    rcases C.kinds x d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, -, hu⟩
    · obtain ⟨-, len, hlen, hl'⟩ := C.edge _ _ he
      have eg := (hl' g (hT _).1).2.1
      have etaleLam := (hl' t (hT _).2.1).2.1
      simp only [] at eg etaleLam
      rw [(C.S z').size] at eg etaleLam
      have hm := hmax z'
      unfold existsMatrixTrace at hm
      rw [eg, etaleLam, hl, tendstoGtAtTop_10] at hm
      constructor
      · intro h
        have : max 0 (0 - len * (primrecSucc ((C.S x).w d t) : ℝ)) = 0 :=
          max_eq_left (by have h0 : (0 : ℝ) ≤ primrecSucc ((C.S x).w d t) := (by exact_mod_cast h); nlinarith)
        rw [this] at hm
        have : (0 : ℝ) ≤ primrecSucc ((C.S x).w d g) := by by_contra b; push Not at b; nlinarith
        exact_mod_cast this
      · intro h
        have h' : (primrecSucc ((C.S x).w d t) : ℝ) < 0 := by exact_mod_cast h
        have : max 0 (0 - len * (primrecSucc ((C.S x).w d t) : ℝ)) = 0 - len * primrecSucc ((C.S x).w d t) :=
          max_eq_right (by nlinarith)
        rw [this] at hm
        have : (k : ℝ) * primrecSucc ((C.S x).w d t) ≤ primrecSucc ((C.S x).w d g) := by
          by_contra b; push Not at b; nlinarith
        exact_mod_cast this
    · have rationalPointAlgebraicNumbersMem := (hR' g (hR g hb.1).1).2.2
      have addBoundMinpolyIdentity := (hR' t (hR t hb.2).1).2.2
      have sumMemMulCommMem := (hR' t⁻¹ (hR t hb.2).2).2.2
      rw [map_inv₀, primrecSuccIdentity_4 (matrixInProof_26 _ d)] at sumMemMulCommMem
      exact ⟨fun _ => rationalPointAlgebraicNumbersMem, fun h => by omega⟩
    · have hP : PlaceImpl K u := ⟨hu1, hu2⟩
      have inlInrSubmodule := hgl u hP
      obtain ⟨eg, -⟩ := hu g (hT _).1
      obtain ⟨etaleLam, -⟩ := hu t (hT _).2.1
      have un : ∀ y : F, y ≠ 0 → u y ≠ 0 := fun y hy => (Valuation.ne_zero_iff _).2 hy
      rw [eg, etaleLam]
      constructor
      · intro h
        have : u t ≤ 1 := aLeOne (un t ht0Impl) (by rw [hu1]) h
        rw [max_eq_left this, one_pow] at inlInrSubmodule
        exact primrecSuccNonneg_6 (un g hg0) (hu1 g) inlInrSubmodule
      · intro h
        have hDir_2 : 1 ≤ u t := oneLeA (un t ht0Impl) (hu1 t) h.le
        rw [max_eq_right hDir_2] at inlInrSubmodule
        rcases (multiplicativeIff (un g hg0) (pow_ne_zero _ (un t ht0Impl))).1 inlInrSubmodule with h' | ⟨-, h'⟩
        · rw [hu1, subEqCard_2 (un t ht0Impl), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
        · rwa [primrecSuccIdentity_2 (un t ht0Impl)] at h'
  rcases le_or_gt 0 (primrecSucc ((C.S x).w d t)) with h | h
  · have : (C.S x).w d t ≤ 1 := aLeOne (matrixInProof_26 _ d) tendstoGtAtTop_10.le h
    rw [max_eq_left this, one_pow]
    exact aLeOne (genIdentity _ d) hl.le (Q.1 h)
  · have hDir_2 : 1 ≤ (C.S x).w d t := oneLeA (matrixInProof_26 _ d) tendstoGtAtTop_10 h.le
    rw [max_eq_right hDir_2]
    refine (multiplicativeIff (genIdentity _ d) (pow_ne_zero _ (matrixInProof_26 _ d))).2 (Or.inr ⟨?_, ?_⟩)
    · rw [subEqCard_2 (matrixInProof_26 _ d), tendstoGtAtTop_10, hl, mul_zero]
    · rw [primrecSuccIdentity_2 (matrixInProof_26 _ d)]; exact Q.2 h
end

theorem singleTail {α : Type*} {r : α → α → Prop} {P : α → Prop} (h : ∀ a b, r a b → P a → P b) {a b : α}
    (hab : Relation.TransGen r a b) (ha : P a) : P b := by
  induction hab with
  | single hs => exact h _ _ hs ha
  | tail _ hs ih => exact h _ _ hs ih

section steps
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {algebraMapIff : (F → F) → Set F} (C : Complex 2 K F D base algebraMapIff)

theorem oneBound_394 {v : Valuation F Γ} {t : F} (ht0Impl : t ≠ 0) (h : v t⁻¹ ≤ 1) : 1 ≤ v t :=
  calc (1 : Γ) = v (t * t⁻¹) := by rw [mul_inv_cancel₀ ht0Impl, Valuation.map_one]
    _ = v t * v t⁻¹ := Valuation.map_mul _ _ _
    _ ≤ v t * 1 := mul_le_mul_right h _
    _ = v t := mul_one _

theorem inv_le_one' {v : Valuation F Γ} {t : F} (ht0Impl : t ≠ 0) (h : 1 ≤ v t) : v t⁻¹ ≤ 1 := by
  by_contra b
  rw [not_le] at b
  have : (1 : Γ) < v t * v t⁻¹ := lt_of_lt_of_le b (le_mul_of_one_le_left' h)
  rw [← Valuation.map_mul, mul_inv_cancel₀ ht0Impl, Valuation.map_one] at this
  exact lt_irrefl _ this

theorem maxIdentity_31 (hN : ∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) {t m : F} (ht0Impl : t ≠ 0) (tendstoFilter_6 : ∀ δ, t ∈ algebraMapIff δ ∧ t⁻¹ ∈ algebraMapIff δ)
    (hm : m = 1 ∨ m = t) {e1 e2 : Σ x, (C.S x).Dir} (hs : MatrixTranslateIsSymmPhaseCases C t e1 e2)
    (h : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t)) :
    (C.S e2.1).w e2.2 m = max 1 ((C.S e2.1).w e2.2 t) := by
  cases hs with
  | edge he =>
    obtain ⟨-, len, -, hl⟩ := C.edge _ _ he
    have c1 := (hl t (tendstoFilter_6 _).1).2.2
    have c2 := (hl t⁻¹ (tendstoFilter_6 _).2).2.2
    rcases hm with rfl | rfl
    · rw [Valuation.map_one] at h ⊢
      have : (C.S e1.1).w e1.2 t ≤ 1 := by
        have := le_max_right 1 ((C.S e1.1).w e1.2 t); rwa [← h] at this
      exact (max_eq_left (c1.1 this)).symm
    · have : 1 ≤ (C.S e1.1).w e1.2 m := by
        have := le_max_left 1 ((C.S e1.1).w e1.2 m); rwa [← h] at this
      exact (max_eq_right (oneBound_394 ht0Impl (c2.1 (inv_le_one' ht0Impl this)))).symm
  | toFunInvFun d d' hz =>
    dsimp only at h ⊢
    rename_i z
    have hns : ¬ ((C.S z).finsuppStrictBound t = 1 ∧ ∀ c : K, ¬ (C.S z).finsuppStrictBound (t - (algebraMap K F) c) < 1) := fun ⟨a, b⟩ =>
      hz (valuationInProof_8 _ (hN z) a b)
    rcases iccBound (C.S z) hns with hl | hg
    · rw [max_eq_left (hl d)] at h; rw [max_eq_left (hl d')]
      rcases hm with rfl | rfl
      · exact Valuation.map_one _
      · have analyticAtInProof : logLeNatAbs ((C.S z).finsuppStrictBound m) = 0 := by rw [← (C.S z).size d, h, valueEqZero_15]
        exact flat (C.S z) ht0Impl hns analyticAtInProof d'
    · rw [max_eq_right (hg d).le] at h; rw [max_eq_right (hg d').le]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one] at h; exact absurd h (hg d).ne
      · rfl

theorem powEqMul_29 {v : Valuation F Γ} {g m : F} (k : ℕ) (hg : v g ≠ 0) (hm : v m ≠ 0) :
    logLeNatAbs (v (g / m ^ k)) = logLeNatAbs (v g) - k * logLeNatAbs (v m) := by
  rw [map_div₀, Valuation.map_pow, div_eq_mul_inv, mulBoundInProof_5 hg (inv_ne_zero (pow_ne_zero _ hm)),
    logInvEq (pow_ne_zero _ hm), subEqCard_2 hm]; ring

theorem primrecSuccIdentity_145 {v : Valuation F Γ} {g m : F} (k : ℕ) (hg : v g ≠ 0) (hm : v m ≠ 0) :
    primrecSucc (v (g / m ^ k)) = primrecSucc (v g) - k * primrecSucc (v m) := by
  rw [map_div₀, Valuation.map_pow, div_eq_mul_inv, primrecSuccIdentity hg (inv_ne_zero (pow_ne_zero _ hm)),
    primrecSuccIdentity_4 (pow_ne_zero _ hm), primrecSuccIdentity_2 hm]; ring

theorem cNePolynomial (hN : ∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) {t g m : F} (k : ℕ) (ht0Impl : t ≠ 0) (hg0 : g ≠ 0)
    (hm : m = 1 ∨ m = t) {z : C.V} (hz : ¬ ValuationCondition_21 C t z) {d : (C.S z).Dir}
    (h : (C.S z).w d m = max 1 ((C.S z).w d t)) :
    logLeNatAbs ((C.S z).finsuppStrictBound (g / m ^ k)) = existsMatrixTrace (C.S z) g t k ∧ ∀ d'', primrecSucc ((C.S z).w d'' (g / m ^ k)) = lamToNNReal (C.S z) g t k d'' := by
  have hns : ¬ ((C.S z).finsuppStrictBound t = 1 ∧ ∀ c : K, ¬ (C.S z).finsuppStrictBound (t - (algebraMap K F) c) < 1) := fun ⟨a, b⟩ =>
    hz (valuationInProof_8 _ (hN z) a b)
  have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, ht0Impl]
  have valuationLeOne : ∀ (v : Valuation F Γ) {y : F}, y ≠ 0 → v y ≠ 0 := fun v y hy => (Valuation.ne_zero_iff _).2 hy
  unfold existsMatrixTrace lamToNNReal
  rcases lt_trichotomy (logLeNatAbs ((C.S z).finsuppStrictBound t)) 0 with hl | hl | hl
  ·
    have valuationLtOne_10 : (C.S z).w d t < 1 := zLtOne (valuationLeOne _ ht0Impl) (by rw [(C.S z).size]; exact hl)
    have e1 : m = 1 := by
      rcases hm with rfl | rfl
      · rfl
      · rw [max_eq_left valuationLtOne_10.le] at h; exact absurd h valuationLtOne_10.ne
    subst e1
    simp only [one_pow, div_one, max_eq_left hl.le, mul_zero, sub_zero, ite_eq_right (not_lt.2 hl.le), implies_true,
      and_self]
  · have fl := flat (C.S z) ht0Impl hns hl
    have w1Impl : (C.S z).finsuppStrictBound t = 1 := mvPolynomialEqAeval_8 (valuationLeOne _ ht0Impl) one_ne_zero (by rw [hl, valueEqZero_15]) (by rw [(C.S z).hPrimrecSuccEqZero, normRightCongrRight])
    refine ⟨?_, fun d'' => ?_⟩
    · rw [powEqMul_29 k (valuationLeOne _ hg0) (valuationLeOne _ m0), hl, max_self, mul_zero, sub_zero]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, valueEqZero_15, mul_zero, sub_zero]
      · rw [w1Impl, valueEqZero_15, mul_zero, sub_zero]
    · rw [primrecSuccIdentity_145 k (valuationLeOne _ hg0) (valuationLeOne _ m0), ite_eq_right (by rw [hl]; exact lt_irrefl _), mul_zero, sub_zero]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, normRightCongrRight, mul_zero, sub_zero]
      · rw [fl d'', normRightCongrRight, mul_zero, sub_zero]
  ·
    have oneIdentity_150 : 1 < (C.S z).w d t := oneLtA (valuationLeOne _ ht0Impl) (by rw [(C.S z).size]; exact hl)
    have e1 : m = t := by
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, max_eq_right oneIdentity_150.le] at h; exact absurd h.symm oneIdentity_150.ne'
      · rfl
    subst e1
    refine ⟨?_, fun d'' => ?_⟩
    · rw [powEqMul_29 k (valuationLeOne _ hg0) (valuationLeOne _ ht0Impl), max_eq_right hl.le]
    · rw [primrecSuccIdentity_145 k (valuationLeOne _ hg0) (valuationLeOne _ ht0Impl), ite_eq_left hl]

theorem powLtOne_15 (hN : ∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) {t g m : F} (k : ℕ) (ht0Impl : t ≠ 0) (hg0 : g ≠ 0)
    (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ algebraMapIff δ ∧ t ∈ algebraMapIff δ ∧ t⁻¹ ∈ algebraMapIff δ)
    (hEvalGtInl : ∀ δ, g / m ^ k ∈ algebraMapIff δ) (hgl : g ∈ placeMax K t k) (hmax : ∀ z, existsMatrixTrace (C.S z) g t k ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ algebraMapIff ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - (algebraMap K F) c) < 1 → (C.S e'.1).w e'.2 (g - (algebraMap K F) c) < 1)
    (hm : m = 1 ∨ m = t) {c : K} (hc : ‖c‖ ≤ 1) {e1 e2 : Σ x, (C.S x).Dir} (hs : MatrixTranslateIsSymmPhaseCases C t e1 e2)
    (hI : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t))
    (hvImpl : (C.S e1.1).w e1.2 (g / m ^ k - (algebraMap K F) c) < 1) : (C.S e2.1).w e2.2 (g / m ^ k - (algebraMap K F) c) < 1 := by
  cases hs with
  | edge he =>
    refine hlast _ _ he _ (hEvalGtInl _) c ?_ hvImpl
    rw [show g / m ^ k = (g / m ^ k - (algebraMap K F) c) + (algebraMap K F) c by ring]
    exact (Valuation.map_add _ _ _).trans (max_le hvImpl.le (logBound_5 _ (hN _) hc _))
  | toFunInvFun d d' hz =>
    dsimp only at hI hvImpl ⊢
    rename_i z
    have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, ht0Impl]
    have x0 : g / m ^ k ≠ 0 := div_ne_zero hg0 (pow_ne_zero _ m0)
    have valuationLeOne : ∀ (v : Valuation F Γ) {y : F}, y ≠ 0 → v y ≠ 0 := fun v y hy => (Valuation.ne_zero_iff _).2 hy
    obtain ⟨hlg, subgroupZMod_3⟩ := cNePolynomial C hN k ht0Impl hg0 hm hz hI
    have hflatImpl : ∀ z : C.V, ¬ ValuationCondition_21 C t z → logLeNatAbs ((C.S z).finsuppStrictBound t) = 0 → ∀ d, primrecSucc ((C.S z).w d t) = 0 :=
      fun z hz h0 d => by rw [flat (C.S z) ht0Impl (fun ⟨a, b⟩ => hz (valuationInProof_8 _ (hN z) a b)) h0 d, normRightCongrRight]
    rcases (hmax z).lt_or_eq with hp | hp
    · have xl : ∀ d'', (C.S z).w d'' (g / m ^ k) < 1 := fun d'' =>
        zLtOne (valuationLeOne _ x0) (by rw [(C.S z).size, hlg]; exact hp)
      have cl : (C.S z).w d ((algebraMap K F) c) < 1 := by
        rw [show (algebraMap K F) c = g / m ^ k - (g / m ^ k - (algebraMap K F) c) by ring]
        exact (Valuation.map_sub _ _ _).trans_lt (max_lt (xl d) hvImpl)
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt (xl d') (valuationIff_14 _ cl d'))
    · have hmax' : ∀ z', existsMatrixTrace (C.S z') g t k ≤ existsMatrixTrace (C.S z) g t k := fun z' => (hmax z').trans hp.symm.le
      have hHmaxIdentity := relativeInequalityAt_15 C k hg0 ht0Impl hmax' hflatImpl hz hb hT hgl
      have x1 : ∀ d'', (C.S z).w d'' (g / m ^ k) ≤ 1 := fun d'' =>
        aLeOne (valuationLeOne _ x0) (by rw [(C.S z).size, hlg, hp]) (by rw [subgroupZMod_3, hHmaxIdentity])
      obtain ⟨c', hc'⟩ := (C.S z).regular _ x1
      have l' : ∀ d'', (C.S z).w d'' (g / m ^ k - (algebraMap K F) c') < 1 := fun d'' => oneStrictBound_2 (S := C.S z) d'' hc'
      have cd : (C.S z).w d ((algebraMap K F) (c' - c)) < 1 := by
        rw [map_sub, show (algebraMap K F) c' - (algebraMap K F) c = (g / m ^ k - (algebraMap K F) c) - (g / m ^ k - (algebraMap K F) c') by ring]
        exact (Valuation.map_sub _ _ _).trans_lt (max_lt hvImpl (l' d))
      have hContDiffOnEqBy := valuationIff_14 _ cd d'
      rw [map_sub] at hContDiffOnEqBy
      rw [show g / m ^ k - (algebraMap K F) c = (g / m ^ k - (algebraMap K F) c') + ((algebraMap K F) c' - (algebraMap K F) c) by ring]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt (l' d') hContDiffOnEqBy)
end steps

section mulEqCard
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {algebraMapIff : (F → F) → Set F}
  {C : Complex 2 K F D base algebraMapIff}

theorem completionIdentityGt (core : Core C) (hN : ∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) (hc : ∀ x, LevelSeven.PrimrecSuccBaseCondition (C.S x) ∅) {t : F}
    (hcov : ∀ w ∈ valuationInProof K t, ∃ x, (C.S x).finsuppStrictBound.IsEquiv w) (x0 : {x // ValuationCondition_21 C t x}) (G : Set (ℕ × F))
    (hD : D t ≠ 0) (h1 : (1 : F) ∈ base) (htbImpl : t ∈ base) (hBaseMembership : ∀ s ∈ G, s.2 ∈ base)
    (hT : ∀ δ, t ∈ algebraMapIff δ ∧ t⁻¹ ∈ algebraMapIff δ ∧ ∀ s ∈ G, s.2 ∈ algebraMapIff δ ∧ s.2 / t ^ s.1 ∈ algebraMapIff δ)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ algebraMapIff ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - (algebraMap K F) c) < 1 → (C.S e'.1).w e'.2 (g - (algebraMap K F) c) < 1) :
    (fieldIdentity hc hcov x0).SignIdentityWittVectorCondition G := by
  rintro ⟨k, g⟩ hs hgl hle
  dsimp only at hgl hle ⊢
  have ht0Impl : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  have tendstoFilter_6 : ∀ δ, t ∈ algebraMapIff δ ∧ t⁻¹ ∈ algebraMapIff δ := fun δ => ⟨(hT δ).1, (hT δ).2.1⟩
  have hDirRelation : ∀ {m : F}, m = 1 ∨ m = t → ∀ {e1 e2 : Σ x, (C.S x).Dir}, Relation.TransGen (MatrixTranslateIsSymmPhaseCases C t) e1 e2 →
      (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t) → (C.S e2.1).w e2.2 m = max 1 ((C.S e2.1).w e2.2 t) :=
by
    intro m hm e1 e2 p h
    exact singleTail (P := fun e : (Σ x, (C.S x).Dir) => (C.S e.1).w e.2 m = max 1 ((C.S e.1).w e.2 t))
      (fun _ _ s h => maxIdentity_31 C hN ht0Impl tendstoFilter_6 hm s h) p h
  have mem : ∀ {m : F}, m ∈ ({1, t} : Set F) → m = 1 ∨ m = t := fun hm => by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
  by_cases hg0 : g = 0
  · subst hg0
    refine ⟨fun x d => by rw [Valuation.map_zero]; exact zero_le, fun e e' he m hm h => ⟨hDirRelation (mem hm) he h, 0, ?_, ?_⟩⟩
    · rw [zero_div, map_zero, sub_zero, Valuation.map_zero]; exact zero_lt_one
    · rw [zero_div, map_zero, sub_zero, Valuation.map_zero]; exact zero_lt_one
  have hExpIdentity_3 : ∀ δ, g ∈ algebraMapIff δ ∧ t ∈ algebraMapIff δ ∧ t⁻¹ ∈ algebraMapIff δ := fun δ => ⟨((hT δ).2.2 _ hs).1, (hT δ).1, (hT δ).2.1⟩
  have hb : g ∈ base ∧ t ∈ base := ⟨hBaseMembership _ hs, htbImpl⟩
  have le1Impl : ∀ x, ValuationCondition_21 C t x → (C.S x).finsuppStrictBound g ≤ 1 := fun x hx => by
    have := hle _ hx 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this
  have hlg : ∀ x, ValuationCondition_21 C t x → logLeNatAbs ((C.S x).finsuppStrictBound g) ≤ 0 := fun x hx =>
    valueNonpos_10 ((Valuation.ne_zero_iff _).2 hg0) (le1Impl x hx)
  have hmax := isLocallyConstantInProof C core hN k hg0 hD h1 hb hExpIdentity_3 hgl hlg
  have g1 : ∀ (x : {x // ValuationCondition_21 C t x}) d, (C.S x.1).w d g ≤ max 1 ((C.S x.1).w d t) ^ k := fun x d =>
    maxBound_188 C k ht0Impl hg0 hb hExpIdentity_3 hgl hmax x.2 (le1Impl _ x.2) d
  refine ⟨fun x d => g1 x d, fun e e' he m hm h => ?_⟩
  change (C.S e.1.1).w e.2 m = max 1 ((C.S e.1.1).w e.2 t) at h
  change (C.S e'.1.1).w e'.2 m = max 1 ((C.S e'.1.1).w e'.2 t) ∧ ∃ c : K,
    (C.S e.1.1).w e.2 (g / m ^ k - (algebraMap K F) c) < 1 ∧ (C.S e'.1.1).w e'.2 (g / m ^ k - (algebraMap K F) c) < 1
  have hm' := mem hm
  have m0 : m ≠ 0 := by rcases hm' with rfl | rfl; exacts [one_ne_zero, ht0Impl]
  have hEvalGtInl : ∀ δ, g / m ^ k ∈ algebraMapIff δ := fun δ => by
    rcases hm' with rfl | rfl
    · rw [one_pow, div_one]; exact ((hT δ).2.2 _ hs).1
    · exact ((hT δ).2.2 _ hs).2
  have st : (C.S e.1.1).w e.2 (g / m ^ k) ≤ 1 := by
    have hw : (C.S e.1.1).w e.2 m ≠ 0 := (Valuation.ne_zero_iff _).2 m0
    rw [map_div₀, Valuation.map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ hw))]
    have := g1 e.1 e.2; rwa [← h] at this
  obtain ⟨c, hcvImpl⟩ := (C.S e.1.1).value e.2 _ st
  have hc : ‖c‖ ≤ 1 := by
    refine normLeOneInProof_21 (C.S e.1.1) (hN _) (d := e.2) ?_
    rw [show (algebraMap K F) c = g / m ^ k - (g / m ^ k - (algebraMap K F) c) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le st hcvImpl.le)
  have res := singleTail (P := fun e : (Σ x, (C.S x).Dir) => (C.S e.1).w e.2 m = max 1 ((C.S e.1).w e.2 t) ∧
      (C.S e.1).w e.2 (g / m ^ k - (algebraMap K F) c) < 1)
    (fun _ _ s ⟨hI, hvImpl⟩ => ⟨maxIdentity_31 C hN ht0Impl tendstoFilter_6 hm' s hI,
      powLtOne_15 C hN k ht0Impl hg0 hb hExpIdentity_3 hEvalGtInl hgl hmax hlast hm' hc s hI hvImpl⟩) he ⟨h, hcvImpl⟩
  exact ⟨res.1, c, hcvImpl, res.2⟩
end mulEqCard

end Arithmetic.TwoAdicEighthPowers.SupportMonomialCondition_2
end
end

/- Source module WronskianRatioBounds.ValuationNeZeroIffEq -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem bLeC {a b c : Γ} (ha : a ≠ 0) (h : a * b ≤ a * c) : b ≤ c := by
  have := mul_le_mul_of_nonneg_left h (zero_le : (0 : Γ) ≤ a⁻¹)
  rwa [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ ha] at this

theorem mulStrictBound_7 {a b c : Γ} (ha : a ≠ 0) (h : b < c) : a * b < a * c :=
  mul_lt_mul_of_pos_left h (zero_lt_iff.2 ha)

theorem mulBoundInProof_197 {a b c : Γ} (h : b ≤ c) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h (zero_le : (0 : Γ) ≤ a)

section
variable {F : Type} [Field F] (v : Valuation F Γ)

theorem maxIdentity_26 (c : Fin 4 → F) : maxCoordinateValuation v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := existsExistsMemEqSupUniv v c
    rw [← hi]
    fin_cases i <;> simp
  · exact max_le (max_le (leSupMemUnivLe_2 v c 0) (leSupMemUnivLe_2 v c 1)) (max_le (leSupMemUnivLe_2 v c 2) (leSupMemUnivLe_2 v c 3))

theorem tBound_23 {x y : F} {T : Γ} (h : T ≤ v (x + y)) (hy : v y < T) : T ≤ v x := by
  rcases le_max_iff.1 (h.trans (v.map_add x y)) with h1 | h1
  · exact h1
  · exact absurd h1 (not_le.2 hy)

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem tBound_17 {x y : F} {T : Γ} (h : T ≤ v (x + y)) (hx : v x < T) : T ≤ v y := by
  rw [add_comm] at h; exact tBound_23 v h hx

theorem bLtC {a b c : Γ} (h : a * b < a * c) : b < c :=
  not_le.1 fun h' => absurd h (not_lt.2 (mulBoundInProof_197 h'))

theorem valuationNeZeroIffEq [CharZero F] {c : Fin 4 → F} (hNeInProof : ∀ i, c i ≠ 0) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (algebraMapInProof_147 : ∀ i j, i ≠ j → coordinateWronskian D c i j ≠ 0) (hR : FourTermEighthPowers.ToMultisetCondition D v δ c) {i j : Fin 4} (hi : i = 0 ∨ i = 1)
    (hj : j = 2 ∨ j = 3) (hmi : v (c i) = max (v (c 0)) (v (c 1))) (hmjImpl : v (c j) = max (v (c 2)) (v (c 3))) :
    v (coordinateWronskian D c i j) = univSup_11 D v c := by
  set E := univSup_11 D v c with hBallIdentity_2
  set N := maxCoordinateValuation v c with hXIdentity_2
  have hvImpl : ∀ k, v (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (hNeInProof k)
  have hle := leSupMemUnivLe_2 v c
  have hN : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hvImpl 0)) (hle 0))
  have inlInr : (0 : Γ) < N := zero_lt_iff.2 hN
  have hE : E ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (algebraMapInProof_147 0 1 (by decide))))
    (univSupBound D v c 0 1))
  have hNmax : N = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := maxIdentity_26 v c
  have e2 : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -e
  have U : (∀ l, v (c l) * v (coordinateWronskian D c 0 1) < v (c i) * E) ∧ v (c i) * v (coordinateWronskian D c 2 3) < v (c j) * E ∧
      v (coordinateWronskian D c 0 1) < E ∧ v (coordinateWronskian D c 2 3) < E := by
    unfold FourTermEighthPowers.ToMultisetCondition at hR
    split_ifs at hR with hem
    · have hMaxEqDivLtOne : max (v (c 0)) (v (c 1)) < N := (div_lt_one₀ inlInr).1 (by simpa [FourTermEighthPowers.firstPairValuationRatio] using hem)
      have hMaxEqDivEqOneIffEq : max (v (c 2)) (v (c 3)) = N := by
        rw [hNmax] at hMaxEqDivLtOne ⊢
        rcases max_choice (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) with h | h
        · rw [h] at hMaxEqDivLtOne; exact absurd hMaxEqDivLtOne (lt_irrefl _)
        · rw [h]
      have hbe : v (c 2 ^ 8 - c 3 ^ 8) < N ^ 8 := by
        rw [e2]
        refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_) <;> rw [map_pow] <;>
          exact pow_lt_pow_left₀ (lt_of_le_of_lt (by simp) hMaxEqDivLtOne) zero_le (by norm_num)
      obtain ⟨p2, p3Impl⟩ := leMaxLeftLeMaxRightEq v hN hMaxEqDivEqOneIffEq hbe
      have hp := hR.1
      simp only [FourTermEighthPowers.firstWronskianRatio, FourTermEighthPowers.firstPairValuationRatio, maxWronskianRatio, ← hXIdentity_2] at hp
      have hp' : v (coordinateWronskian D c 0 1) < max (v (c 0)) (v (c 1)) / N * E := by
        have := (div_lt_iff₀ (pow_pos inlInr 2)).1 hp
        rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at this
        exact this
      have hMatrixBound_9 : N * (max (v (c 0)) (v (c 1)) / N * E) = max (v (c 0)) (v (c 1)) * E := by
        rw [div_eq_mul_inv]
        calc N * (max (v (c 0)) (v (c 1)) * N⁻¹ * E) = (N * N⁻¹) * (max (v (c 0)) (v (c 1)) * E) := by ac_rfl
          _ = _ := by rw [mul_inv_cancel₀ hN, one_mul]
      have hLtOfLtOfLeIdentity_7 : v (coordinateWronskian D c 0 1) < E := lt_of_lt_of_le hp'
        (mul_le_of_le_one_left zero_le ((div_le_one₀ inlInr).2 hMaxEqDivLtOne.le))
      have h23 : N ^ 7 * v (coordinateWronskian D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := by
        have hq := congrArg v (powIdentity_185 D c e)
        rw [map_mul, map_pow, p2] at hq
        rw [hq]
        refine (v.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_mul, map_pow] <;>
          exact mul_le_mul' (pow_le_pow_left₀ zero_le (by simp) 7) (univSupBound D v c _ _)
      have h8Impl : max (v (c 0)) (v (c 1)) ^ 8 * E < N ^ 8 * E :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMaxEqDivLtOne zero_le (by norm_num)) (zero_lt_iff.2 hE)
      refine ⟨fun l => ?_, ?_, hLtOfLtOfLeIdentity_7, ?_⟩
      · rw [hmi]
        calc v (c l) * v (coordinateWronskian D c 0 1) ≤ N * v (coordinateWronskian D c 0 1) := mul_le_mul_of_nonneg_right (hle l) zero_le
          _ < N * (max (v (c 0)) (v (c 1)) / N * E) := mulStrictBound_7 hN hp'
          _ = _ := hMatrixBound_9
      · rw [hmi, hmjImpl, hMaxEqDivEqOneIffEq]
        apply bLtC (a := N ^ 7)
        calc N ^ 7 * (max (v (c 0)) (v (c 1)) * v (coordinateWronskian D c 2 3))
            = max (v (c 0)) (v (c 1)) * (N ^ 7 * v (coordinateWronskian D c 2 3)) := mul_left_comm _ _ _
          _ ≤ max (v (c 0)) (v (c 1)) * (max (v (c 0)) (v (c 1)) ^ 7 * E) := mulBoundInProof_197 h23
          _ = max (v (c 0)) (v (c 1)) ^ 8 * E := by rw [← mul_assoc, ← pow_succ']
          _ < N ^ 8 * E := h8Impl
          _ = N ^ 7 * (N * E) := by rw [pow_succ, mul_assoc]
      · apply bLtC (a := N ^ 7)
        calc N ^ 7 * v (coordinateWronskian D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := h23
          _ < N ^ 7 * E := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMaxEqDivLtOne zero_le (by norm_num))
              (zero_lt_iff.2 hE)
    · obtain ⟨hac, hnb, hnn, -⟩ := hR
      have hMaxEqLeAntisymm : max (v (c 0)) (v (c 1)) = N := le_antisymm (max_le (hle 0) (hle 1))
        ((one_le_div₀ inlInr).1 (not_lt.1 (by simpa [FourTermEighthPowers.firstPairValuationRatio] using hem)))
      have hA := leAntisymmFinCasesEq v c
      have hMaxEqLeAntisymm_2 : max (v (c 2)) (v (c 3)) = N := by
        have := hac
        simp only [FourTermEighthPowers.firstPairValuationRatio, hA] at this
        have h' := (div_eq_one_iff_eq hN).1 this
        simpa [existsFrameFlat] using h'
      have hbe : v (c 0 ^ 8 - c 1 ^ 8) < N ^ 8 := by
        simp only [FourTermEighthPowers.eighthPowerGapRatio, FourTermEighthPowers.eighthPowerDifference] at hnb
        exact (div_lt_one₀ (pow_pos inlInr 8)).1 hnb
      obtain ⟨p0, p1⟩ := leMaxLeftLeMaxRightEq v hN hMaxEqLeAntisymm hbe
      obtain ⟨p2, p3Impl⟩ := leMaxLeftLeMaxRightEq v hN hMaxEqLeAntisymm_2 (by rw [e2]; exact hbe)
      simp only [maxWronskianRatio, ← hXIdentity_2] at hnn
      have hlt := (div_lt_div_iff_of_pos_right (pow_pos inlInr 2)).1 hnn
      have hAlgebraMapAlgebraicClosure : v (coordinateWronskian D c 0 1) < E := lt_of_le_of_lt (le_max_left _ _) hlt
      have hLtOfLeOfLtIdentity_3 : v (coordinateWronskian D c 2 3) < E := lt_of_le_of_lt (le_max_right _ _) hlt
      have hci : v (c i) = N := by rw [hmi, hMaxEqLeAntisymm]
      have hcj : v (c j) = N := by rw [hmjImpl, hMaxEqLeAntisymm_2]
      have hallImpl : ∀ l, v (c l) = N := fun l => by fin_cases l <;> assumption
      refine ⟨fun l => ?_, ?_, hAlgebraMapAlgebraicClosure, hLtOfLeOfLtIdentity_3⟩
      · rw [hallImpl l, hci]; exact mulStrictBound_7 hN hAlgebraMapAlgebraicClosure
      · rw [hci, hcj]; exact mulStrictBound_7 hN hLtOfLeOfLtIdentity_3
  obtain ⟨U1Impl, U2Impl, hAlgebraMapAlgebraicClosure, hLtOfLeOfLtIdentity_3⟩ := U
  have hE1 : ∀ k l, v (coordinateWronskian D c k l) ≤ E := fun k l => univSupBound D v c k l
  have hki : ∀ k, (k = 0 ∨ k = 1) → v (c k) ≤ v (c i) := fun k hk => by
    rw [hmi]; rcases hk with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  have hlj : ∀ l, (l = 2 ∨ l = 3) → v (c l) ≤ v (c j) := fun l hl => by
    rw [hmjImpl]; rcases hl with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  have S1 : ∀ k l, (k = 0 ∨ k = 1) → v (coordinateWronskian D c k l) = E → v (coordinateWronskian D c i l) = E := by
    intro k l hk existsDenCast
    by_cases hki' : k = i
    · rw [← hki']; exact existsDenCast
    have hp : v (coordinateWronskian D c k i) = v (coordinateWronskian D c 0 1) := by
      rcases hk with rfl | rfl <;> rcases hi with rfl | rfl
      · exact absurd rfl hki'
      · rfl
      · exact valuationMapNegEq D v c 1 0
      · exact absurd rfl hki'
    have h1 : v (c i) * E ≤ v (c k * coordinateWronskian D c i l + c l * coordinateWronskian D c k i) := by
      rw [← mulEqAdd_64 D c k l i, map_mul, existsDenCast]
    have h2 : v (c l * coordinateWronskian D c k i) < v (c i) * E := by rw [map_mul, hp]; exact U1Impl l
    have h3 := tBound_23 v h1 h2
    rw [map_mul] at h3
    have h4 : v (c i) * E ≤ v (c i) * v (coordinateWronskian D c i l) :=
      h3.trans (mul_le_mul_of_nonneg_right (hki k hk) zero_le)
    exact le_antisymm (hE1 _ _) (bLeC (hvImpl i) h4)
  have S2Impl : ∀ l, (l = 2 ∨ l = 3) → v (coordinateWronskian D c i l) = E → v (coordinateWronskian D c i j) = E := by
    intro l hl hilImpl
    by_cases hLEqJ : l = j
    · rw [← hLEqJ]; exact hilImpl
    have hp : v (coordinateWronskian D c j l) = v (coordinateWronskian D c 2 3) := by
      rcases hl with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hLEqJ
      · exact valuationMapNegEq D v c 3 2
      · rfl
      · exact absurd rfl hLEqJ
    have h1 : v (c j) * E ≤ v (c i * coordinateWronskian D c j l + c l * coordinateWronskian D c i j) := by
      rw [← mulEqAdd_64 D c i l j, map_mul, hilImpl]
    have h2 : v (c i * coordinateWronskian D c j l) < v (c j) * E := by rw [map_mul, hp]; exact U2Impl
    have h3 := tBound_17 v h1 h2
    rw [map_mul] at h3
    have h4 : v (c j) * E ≤ v (c j) * v (coordinateWronskian D c i j) :=
      h3.trans (mul_le_mul_of_nonneg_right (hlj l hl) zero_le)
    exact le_antisymm (hE1 _ _) (bLeC (hvImpl j) h4)
  have key : ∀ k l, (k = 0 ∨ k = 1) → (l = 2 ∨ l = 3) → v (coordinateWronskian D c k l) = E → v (coordinateWronskian D c i j) = E :=
    fun k l hk hl h => S2Impl l hl (S1 k l hk h)
  have hdiag : ∀ k, v (coordinateWronskian D c k k) = 0 := fun k => by simp [coordinateWronskian]
  obtain ⟨k, l, existsDenCast⟩ := univSupIdentity_3 D v c
  have hPowLeT_2 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  have hltInProof : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by fin_cases l <;> simp
  rcases hPowLeT_2 with rfl | rfl | rfl | rfl <;> rcases hltInProof with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (existsDenCast.symm.trans (hdiag _)) hE
    | exact key _ _ (by decide) (by decide) existsDenCast
    | exact key _ _ (by decide) (by decide) ((valuationMapNegEq D v c _ _).symm.trans existsDenCast)
    | exact absurd existsDenCast (ne_of_lt hAlgebraMapAlgebraicClosure)
    | exact absurd existsDenCast (ne_of_lt hLtOfLeOfLtIdentity_3)
    | exact absurd ((valuationMapNegEq D v c _ _).symm.trans existsDenCast) (ne_of_lt hAlgebraMapAlgebraicClosure)
    | exact absurd ((valuationMapNegEq D v c _ _).symm.trans existsDenCast) (ne_of_lt hLtOfLeOfLtIdentity_3)

end
end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module WronskianRatioBounds.NormedFieldDerivationCondition -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def algebraMapMvPolynomial_3 (D : Derivation K F F) (b : Fin 4 → F) (mvPolynomialInProof : K) (i j : Fin 4) : F :=
  coordinateWronskian D b j i / (b i * b j * algebraMap K F mvPolynomialInProof)

def MaxMvPolynomialCondition (D : Derivation K F F) (b : Fin 4 → F) (mvPolynomialInProof c : K) (w : Valuation F Γ) : Prop :=
  ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → w (b i) = max (w (b 0)) (w (b 1)) →
    w (b j) = max (w (b 2)) (w (b 3)) → w (algebraMapMvPolynomial_3 D b mvPolynomialInProof i j - algebraMap K F c) < 1

def EdgeAlgebraMapCondition {D : Derivation K F F} {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) : Prop :=
  ∀ e e', C.Edge e e' → ∀ g ∈ T ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
    (C.S e.1).w e.2 (g - algebraMap K F c) < 1 → (C.S e'.1).w e'.2 (g - algebraMap K F c) < 1
end

def binaryPolynomialBinaryPolynomial_4.NormedFieldIsUltrametricDist : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : K) (B : Set F)
  (C : Complex 2 K F D B fun δ => FourTermEighthPowers.algebraMapIff D δ a (algebraMap K F ζ)) (X L : Γ) (i : Fin 3),
  ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → PairSpaceCondition D → IsCurveFunctionField K F → FourTermEighthPowers.SubMatrixRelEqCases D a → FourTermEighthPowers.PlaceMaxCondition K a →
  FourTermEighthPowers.algebraMapIdentity D a ⊆ B → Core C → (∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) → FourTermEighthPowers.ValuationSubmonoidCondition → FourTermEighthPowers.Choice → FourTermEighthPowers.ForAllDataValCondition →
  (∀ x, FourTermEighthPowers.Flat (C.S x) (FourTermEighthPowers.evalEqZero_3 (algebraMap K F ζ) i a) X ∧
    FourTermEighthPowers.EtaleCoordinatesCondition_4 (C.S x) (FourTermEighthPowers.evalEqZero_3 (algebraMap K F ζ) i a) L) → (∀ x, (C.S x).finsuppStrictBound 2 * L ^ 2 ≤ X) →
  AtTopHQCondition K fun j => FourTermEighthPowers.evalEqZero_3 (algebraMap K F ζ) i a j / FourTermEighthPowers.evalEqZero_3 (algebraMap K F ζ) i a 3

def binaryPolynomialBinaryPolynomial_4.SupportMonomialCondition : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (B : Set F)
  (T : (F → F) → Set F) (C : Complex 2 K F D B T) (Θ : Type) (A : C.V → Θ → Prop)
  (P : (Σ x, (C.S x).Dir) → Θ → Prop) (R : Θ → Θ → Prop), Equivalence R →
  (∀ x θ θ', A x θ → R θ θ' → A x θ') → (∀ x, ∃ θ, A x θ ∧ ∀ d, P ⟨x, d⟩ θ) →
  (∀ e e' θ θ', C.Edge e e' → P e θ → P e' θ' → R θ θ') → ∃ θ, ∀ x, A x θ

def binaryPolynomialBinaryPolynomial_4.NormedFieldDerivationCondition_2 : Prop := ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F] (D : Derivation K F F)
  (B : Set F) (T : (F → F) → Set F) (C : Complex 2 K F D B T) (b : Fin 4 → F) (mvPolynomialInProof c c' : K)
  (e e' : Σ x, (C.S x).Dir), (∀ i, b i ≠ 0) → EdgeAlgebraMapCondition C → (∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) →
  (∀ δ i j, algebraMapMvPolynomial_3 D b mvPolynomialInProof i j ∈ T δ) → (∀ δ i j, b i / b j ∈ T δ) → ‖c‖ ≤ 1 → ‖c'‖ ≤ 1 → C.Edge e e' →
  MaxMvPolynomialCondition D b mvPolynomialInProof c ((C.S e.1).w e.2) → MaxMvPolynomialCondition D b mvPolynomialInProof c' ((C.S e'.1).w e'.2) → ‖c - c'‖ < 1

def binaryPolynomialBinaryPolynomial_4.NormedFieldDerivationCondition : Prop := ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F] (D : Derivation K F F)
  (B : Set F) (T : (F → F) → Set F) (C : Complex 2 K F D B T) (a : Fin 4 → F) (mvPolynomialInProof : K) (polynomialMvPolynomial padicValNatInProof : Fin 4 → K)
  (e e' : Σ x, (C.S x).Dir), (∀ i, a i ≠ 0) → EdgeAlgebraMapCondition C → (∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) →
  (∀ δ i j, la D a i j / algebraMap K F mvPolynomialInProof ∈ T δ) → (∀ δ i j, a i / a j ∈ T δ) →
  (∀ i, ‖polynomialMvPolynomial i‖ ≤ 1) → (∀ i, ‖padicValNatInProof i‖ ≤ 1) → polynomialMvPolynomial 3 = 0 → padicValNatInProof 3 = 0 → polynomialMvPolynomial 0 = polynomialMvPolynomial 1 + polynomialMvPolynomial 2 → padicValNatInProof 0 = padicValNatInProof 1 + padicValNatInProof 2 →
  (∀ q : Fin 4 × Fin 4, q.1 ≠ q.2 → max ((C.S e'.1).w e'.2 (a q.1)) ((C.S e'.1).w e'.2 (a q.2)) =
    maxCoordinateValuation ((C.S e'.1).w e'.2) a) → C.Edge e e' →
  AlgebraMapMvPolynomialCondition D a mvPolynomialInProof polynomialMvPolynomial ((C.S e.1).w e.2) → AlgebraMapMvPolynomialCondition D a mvPolynomialInProof padicValNatInProof ((C.S e'.1).w e'.2) → ∀ i, ‖polynomialMvPolynomial i - padicValNatInProof i‖ < 1

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicOcticApproximation.ForallSpeed -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F]
theorem mvPolynomialEqPow_2 (q : ℝ) (n m : ℕ) (h : q * n = m) : mvPolynomialInProof_3 q ^ n = (1 / 2) ^ m := by
  rw [mvPolynomialInProof_3, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]
theorem mPos_2 (q : ℝ) : 0 < mvPolynomialInProof_3 q := Real.rpow_pos_of_pos two_pos _

section
variable {t : F} [ValuationTacticClass K t]
def KillingFormToSubmoduleCondition.SrcCompatAevalIffTgtData (R : KillingFormToSubmoduleCondition K t) (L : List (ℕ × (subringInProof_32 K t))) : Prop :=
  R.ValuationCondition 1 (fun _ => 1) ∧ R.ValuationCondition 1 R.T ∧ L.Forall fun q => R.ValuationCondition q.1 fun x => R.ρ x q.2
def g0Impl (x z : (subringInProof_32 K t)) : (subringInProof_32 K t) := (x ^ 4 + 1 - (sumIffAeval K t) ^ 4 - z ^ 4) * (z ^ 4 - 1) + (x ^ 4 - (sumIffAeval K t) ^ 4) * (sumIffAeval K t) ^ 4 - (z ^ 4 - 1)
variable (K t) in
structure RealDepData where
  (x z x' t' z' p : (subringInProof_32 K t))
  hp : p = z * x' - x * z'
  mvPolynomialInProof_10 : subgroupEquiv 1 x
  existsIsUnitFactorial : subgroupEquiv 1 z
  subgroupEquiv_9 : subgroupEquiv 2 x'
  gt' : subgroupEquiv 2 t'
  subgroupEquiv_12 : subgroupEquiv 2 z'
  gp : subgroupEquiv 2 p
  subgroupEquiv_8 : subgroupEquiv 2 ((sumIffAeval K t) * x' - x * t')
  subgroupEquiv_10 : subgroupEquiv 2 (z * t' - (sumIffAeval K t) * z')
  eq : x ^ 8 + 1 = (sumIffAeval K t) ^ 8 + z ^ 8
  totalDegreeIdentity : x ^ 7 * x' = (sumIffAeval K t) ^ 7 * t' + z ^ 7 * z'
  speed : pairedWronskianRatio (p - x * z) < 1
  h2 : ‖(2 : K)‖ = 1 / 2
  spec : Spec K t
  red : ∀ L : List (ℕ × (subringInProof_32 K t)), (L.Forall fun q => subgroupEquiv q.1 q.2) → ∃ R : KillingFormToSubmoduleCondition K t, R.SrcCompatAevalIffTgtData L
  subInProof : ∀ (L : List (ℕ × (subringInProof_32 K t))) (μ π s y₀ y₁ : (subringInProof_32 K t)), (L.Forall fun q => subgroupEquiv q.1 q.2) → addSubgroupLam π → pairedWronskianRatio (2 : (subringInProof_32 K t)) ≤ pairedWronskianRatio (μ ^ 4) →
    pairedWronskianRatio (z - 1) ≤ pairedWronskianRatio μ → pairedWronskianRatio (x - (sumIffAeval K t)) ≤ pairedWronskianRatio μ → pairedWronskianRatio (2 * μ ^ 2) < pairedWronskianRatio π → subgroupEquiv 3 y₀ → subgroupEquiv 3 y₁ →
    pairedWronskianRatio (g0Impl x z * p - π * s - (sumIffAeval K t) ^ 7 * y₀ - y₁) < pairedWronskianRatio π → ∃ R : KillingFormToSubmoduleCondition K t, R.SrcCompatAevalIffTgtData L ∧ ∃ y y', R.ValuationCondition 3 y ∧ R.ValuationCondition 3 y' ∧
      ∀ v, R.ρ v s = R.T v ^ 7 * y v + y' v

variable {D : Derivation K F F}
def toFiniteUnion (L : List (ℕ × (subringInProof_32 K t))) : Set (ℕ × F) := {(1, 1), (1, t)} ∪ (fun q : ℕ × (subringInProof_32 K t) => (q.1, (q.2 : F))) '' {q | q ∈ L}
theorem toFiniteUnion_2 (L : List (ℕ × (subringInProof_32 K t))) : (toFiniteUnion L).Finite := (Set.toFinite _).union ((List.finite_toSet L).image _)
theorem Frame.hasImpl {Φ : Frame D t} {L : List (ℕ × (subringInProof_32 K t))} (h : Φ.SignIdentityWittVectorCondition (toFiniteUnion L)) (hL : L.Forall fun q => subgroupEquiv q.1 q.2) :
    ∃ o, (Φ.polynomialIdentity o).SrcCompatAevalIffTgtData L := by
  have o : Φ.ValuationCondition 1 fun _ => 1 := h (1, 1) (Or.inl (Or.inl rfl)) (placeMax.mono placeMax.ackMembership zero_le_one) (sqrtBoundLeRfl ackMembershipIdentity_3.le)
  refine ⟨o, (Frame.ValuationCondition.polynomialIdentity o o).congr fun x => submoduleEqW.symm,
    Frame.ValuationCondition.polynomialIdentity o (h (1, t) (Or.inl (Or.inr rfl)) placeMax.sumIffAeval (sqrtBoundLeRfl oneBound_82)), ?_⟩
  rw [List.forall_iff_forall_mem] at hL ⊢
  exact fun q hq => Frame.ValuationCondition.polynomialIdentity o (h _ (Or.inr ⟨q, hq, rfl⟩) (hL q hq) (sqrtBoundLeRfl q.2.2))

namespace RealDepData
variable (C : RealDepData K t)
include C
theorem n2Impl : pairedWronskianRatio (2 : (subringInProof_32 K t)) = 1 / 2 := nonnegativeEqNorm_2.trans C.h2
theorem valueNeZero_38 : (2 : (subringInProof_32 K t)) ≠ 0 := nonnegativeNeZero (by rw [C.n2Impl]; norm_num)
theorem eighthPowerDifference : (C.z ^ 8 - 1) * C.p = (sumIffAeval K t) ^ 7 * -(C.z * ((sumIffAeval K t) * C.x' - C.x * C.t')) + C.x * C.z' := by
  rw [C.hp]; linear_combination -C.z * C.x' * C.eq + C.z * C.x * C.totalDegreeIdentity
theorem matrixInProof_104 {y y' : (subringInProof_32 K t)} (hy : subgroupEquiv 3 y) (hy' : subgroupEquiv 3 y') : max (pairedWronskianRatio y) (pairedWronskianRatio y') ≤ pairedWronskianRatio ((sumIffAeval K t) ^ 7 * y + y') := by
  refine le_of_not_gt fun h => ?_
  obtain ⟨c, hc, e⟩ := primrecSuccNonneg_4 y y'
  have c0 : c ≠ 0 := nonnegativeNeZero (((isOfFinOrderLeSpan _).trans_lt h).trans_eq e.symm)
  obtain ⟨u, rfl, -, isUnitDet_2⟩ := hc.mulIdentity_10 ((le_max_left _ _).trans_eq e.symm)
  obtain ⟨u', rfl, -, hLogMax⟩ := hc.mulIdentity_10 ((le_max_right _ _).trans_eq e.symm)
  obtain ⟨R, -, -, h1, h2⟩ := C.red [(3, u), (3, u')] ⟨isUnitDet_2 _ hy, hLogMax _ hy'⟩
  have h3 : pairedWronskianRatio ((sumIffAeval K t) ^ 7 * u + u') < 1 := hc.nonnegativeLtOne (((congrArg pairedWronskianRatio (by ring)).trans_lt h).trans_eq e.symm)
  have h4 : ∀ v, R.ρ v u = 0 ∧ R.ρ v u' = 0 := fun v => by
    have := R.z h3 v
    simp only [map_add, map_mul, map_pow] at this
    have b : R.ρ v u = 0 := submoduleCompletion.aevalIff (j := 3) (y := R.ρ v u') (R.submoduleMembership_4 v) (submoduleCompletion.topInProof_8 7) (h1.1 v) (h2.1 v)
      (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G v).two, mul_zero, neg_zero])) this) (by decide)
    exact ⟨b, by simpa [b] using this⟩
  exact (max_lt (hc.valuationStrictBound_2 c0 ((R.ker _).2 fun v => (h4 v).1)) (hc.valuationStrictBound_2 c0 ((R.ker _).2 fun v => (h4 v).2))).ne e.symm
theorem subInProof_6 {π s y y' : (subringInProof_32 K t)} (hπ : addSubgroupLam π) (hy : subgroupEquiv 3 y) (hy' : subgroupEquiv 3 y') (h : pairedWronskianRatio (π * s - ((sumIffAeval K t) ^ 7 * y + y')) < pairedWronskianRatio π) :
    ∃ u u', subgroupEquiv 3 u ∧ subgroupEquiv 3 u' ∧ ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have h1 := (C.matrixInProof_104 hy hy').trans ((congrArg pairedWronskianRatio (by ring)).trans_le (nonnegativeLeR (nonnegativeBound π s) h.le))
  obtain ⟨u, rfl, -, isUnitDet_2⟩ := hπ.mulIdentity_10 ((le_max_left _ _).trans h1)
  obtain ⟨u', rfl, -, hLogMax⟩ := hπ.mulIdentity_10 ((le_max_right _ _).trans h1)
  refine ⟨u, u', isUnitDet_2 _ hy, hLogMax _ hy', fun R v => ?_⟩
  have := R.z (hπ.nonnegativeLtOne (g := s - ((sumIffAeval K t) ^ 7 * u + u')) ((congrArg pairedWronskianRatio (by ring)).trans_lt h)) v
  simp only [map_add, map_sub, map_mul, map_pow] at this
  exact sub_eq_zero.1 this
theorem logMax_2 {π s y y' : (subringInProof_32 K t)} (hπ : addSubgroupLam π) (hy : subgroupEquiv 3 y) (hy' : subgroupEquiv 3 y')
    (h : pairedWronskianRatio ((C.z ^ 8 - 1) * C.p - π * s - (sumIffAeval K t) ^ 7 * y - y') < pairedWronskianRatio π) :
    ∃ u u', subgroupEquiv 3 u ∧ subgroupEquiv 3 u' ∧ ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  refine C.subInProof_6 (y := -(C.z * ((sumIffAeval K t) * C.x' - C.x * C.t')) - y) (y' := C.x * C.z' - y') hπ
    (((C.existsIsUnitFactorial.mul C.subgroupEquiv_8).existsCharZeroIsAlgClosed).intermediateFieldGt hy) ((C.mvPolynomialInProof_10.mul C.subgroupEquiv_12).intermediateFieldGt hy') ?_
  rw [← nonnegativeIdentity]; exact (congrArg pairedWronskianRatio (by rw [C.eighthPowerDifference]; ring)).trans_lt h
theorem mvPolynomialIffMatrix {u g : (subringInProof_32 K t)} (h : ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v u ≠ 0) : pairedWronskianRatio (u * g) = pairedWronskianRatio g := by
  refine le_antisymm (nonnegativeBound_3 u g) (le_of_not_gt fun a => ?_)
  obtain ⟨c, hc, e⟩ := nonnegativeIdentity_4 g
  have c0 : c ≠ 0 := nonnegativeNeZero (((isOfFinOrderLeSpan _).trans_lt a).trans_eq e.symm)
  obtain ⟨r, rfl, -⟩ := hc.mulIdentity_10 e.ge
  obtain ⟨R, -⟩ := C.red [] trivial
  have h3 : pairedWronskianRatio (u * r) < 1 := hc.nonnegativeLtOne (((congrArg pairedWronskianRatio (by ring)).trans_lt a).trans_eq e.symm)
  refine (hc.valuationStrictBound_2 c0 ((R.ker r).2 fun v => ?_)).ne e.symm
  have := R.z h3 v
  rw [map_mul] at this
  exact (mul_eq_zero.1 this).resolve_left (h R v)
end RealDepData
end

variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}
theorem IndepCondition.adjugateEqDet (h : IndepCondition D a la) (i : Fin 4) : a i ∈ placeMax K (a 1) 1 := fun u hu => by
  have := h.filterInProof_10 u hu 3 1 (by decide)
  rw [h.one, map_one] at this
  rw [pow_one, this]; exact Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ i)
theorem IndepCondition.mvPolynomialIdentity_8 (h : IndepCondition D a la) (i j : Fin 4) : natDegreeEqEval D a la i j ∈ placeMax K (a 1) 2 := placeMax.evalLePow (fun u hu => by
  obtain ⟨m, m0, hm⟩ : ∃ m, m ≠ 0 ∧ u m = max 1 (u (a 1)) := by
    rcases le_total (u (a 1)) 1 with b | b
    · exact ⟨1, one_ne_zero, by simp [max_eq_left b]⟩
    · exact ⟨a 1, h.bindEqAdd.ne 1, (max_eq_right b).symm⟩
  have b : ∀ i, u (a i / m) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (u.ne_zero_iff.2 m0)), hm]; simpa using h.adjugateEqDet i u hu
  have e : coordinateWronskian D a j i = m ^ 2 * (a j / m * D (a i / m) - a i / m * D (a j / m)) := by
    obtain ⟨f, hf⟩ : ∃ f, a i = m * f := ⟨a i / m, by field_simp⟩
    obtain ⟨g, hg⟩ : ∃ g, a j = m * g := ⟨a j / m, by field_simp⟩
    rw [coordinateWronskian, hf, hg, mul_div_cancel_left₀ _ m0, mul_div_cancel_left₀ _ m0]
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  rw [e, map_mul, map_pow, hm]
  refine mul_le_of_le_one_right' (u.map_sub_le ?_ ?_) <;> rw [map_mul] <;>
    exact mul_le_one' (b _) (h.flow.reg u hu _ (b _))) la
theorem IntermediateFieldValMaskMaskData.fieldIdentity (h : IntermediateFieldValMaskMaskData D a la) (G : Set (ℕ × F)) (hG : G.Finite) : ∃ Φ : Frame D (a 1), Φ.SignIdentityWittVectorCondition G := by
  have l : ∀ i j, Le K (a 1) (a i - a j) 1 := fun i j w hw c hc =>
    w.map_sub_le ((h.1.le i i).1 w hw c hc) ((h.1.le j j).1 w hw c hc)
  have z : (0 : F) ∈ placeMax K (a 1) 3 := fun u _ => by simp
  obtain ⟨Φ, h1, -⟩ := h.2.2 G 1 0 1 0 0 hG (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)) le_rfl
    (by have := l 2 3; rwa [h.1.one] at this) (l 0 1) (by simp) z z (fun w _ c _ => by simp)
  exact ⟨Φ, h1⟩
theorem IntermediateFieldValMaskMaskData.comapIdentity_2 (h : IntermediateFieldValMaskMaskData D a la) : ValuationTacticClass K (a 1) := (h.fieldIdentity ∅ Set.finite_empty).choose.comapIdentity_2
theorem IntermediateFieldValMaskMaskData.basicInProof [IsAlgClosed K] [CharZero K] (h2 : ‖(2 : K)‖ = 1 / 2) (h : IntermediateFieldValMaskMaskData D a la) [ValuationTacticClass K (a 1)] :
    ∃ C : RealDepData K (a 1), (C.x : F) = a 0 ∧ (C.z : F) = a 2 ∧ (C.p : F) = natDegreeEqEval D a la 0 2 ∧ (C.z' : F) = natDegreeEqEval D a la 2 3 ∧
      ((sumIffAeval K (a 1) * C.x' - C.x * C.t' : subringInProof_32 K (a 1)) : F) = natDegreeEqEval D a la 0 1 := by
  have : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have hs := h.1
  have q : ∀ i j, a j * natDegreeEqEval D a la i 3 - a i * natDegreeEqEval D a la j 3 = natDegreeEqEval D a la i j := fun i j => by
    simp only [natDegreeEqEval, coordinateWronskian, hs.one, Derivation.map_one_eq_zero]; ring
  have e8 : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by simpa [hs.one] using hs.bindEqAdd.eq
  let X : Fin 4 → subringInProof_32 K (a 1) := fun i => ⟨a i, (hs.le i i).1.derivativeInProof_2⟩
  let P : Fin 4 → Fin 4 → subringInProof_32 K (a 1) := fun i j => ⟨natDegreeEqEval D a la i j, (hs.le i j).2.derivativeInProof_2⟩
  refine ⟨⟨X 0, X 2, P 0 3, P 1 3, P 2 3, P 0 2, Subtype.ext (q 0 2).symm, hs.adjugateEqDet 0, hs.adjugateEqDet 2, hs.mvPolynomialIdentity_8 0 3, hs.mvPolynomialIdentity_8 1 3,
    hs.mvPolynomialIdentity_8 2 3, hs.mvPolynomialIdentity_8 0 2, ?_, ?_, Subtype.ext e8, Subtype.ext ?_, hs.speed.isUnitIffEval h2 one_pos, h2, h.2.1, fun L hL => ?_,
    ?_⟩, rfl, rfl, rfl, rfl, q 0 1⟩
  · have := hs.mvPolynomialIdentity_8 0 1
    rw [← q 0 1] at this; exact this
  · have := hs.mvPolynomialIdentity_8 1 2
    rw [← q 1 2] at this; exact this
  · show a 0 ^ 7 * natDegreeEqEval D a la 0 3 = a 1 ^ 7 * natDegreeEqEval D a la 1 3 + a 2 ^ 7 * natDegreeEqEval D a la 2 3
    have := congrArg D e8
    simp only [map_add, Derivation.leibniz_pow, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Nat.add_one_sub_one] at this
    simp only [natDegreeEqEval, coordinateWronskian, hs.one, Derivation.map_one_eq_zero]
    linear_combination (1 / 8 * ((algebraMap K F) la)⁻¹) * this
  · obtain ⟨Φ, hΦ⟩ := h.fieldIdentity _ (toFiniteUnion_2 L)
    obtain ⟨o, b⟩ := Frame.hasImpl hΦ hL
    exact ⟨_, b⟩
  · rintro L μ π s y₀ y₁ hL ⟨c, hc⟩ m1 prodEqMul maxLeMaxRightMap modelInProof g1 g2 sizeInProof
    have notBallCountable : pairedWronskianRatio π = ‖c‖ := by rw [pairedWronskianRatio, hc, ofRealEqComapIdentity]
    have p0 : 0 < ‖c‖ := ((isOfFinOrderLeSpan _).trans_lt sizeInProof).trans_eq notBallCountable
    have c0 : (algebraMap K F) c ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 p0)
    have e : (algebraMap K F) (-1) * eeImpl a ^ 2 * natDegreeEqEval D a la 0 2 / 2 - a 1 ^ 7 * y₀ - y₁ =
        (g0Impl (X 0) (X 2) * P 0 2 - π * s - sumIffAeval K (a 1) ^ 7 * y₀ - y₁ : subringInProof_32 K (a 1)) + (algebraMap K F) c * s := by
      show _ = ((a 0 ^ 4 + 1 - a 1 ^ 4 - a 2 ^ 4) * (a 2 ^ 4 - 1) + (a 0 ^ 4 - a 1 ^ 4) * a 1 ^ 4 - (a 2 ^ 4 - 1)) *
        natDegreeEqEval D a la 0 2 - π * s - a 1 ^ 7 * y₀ - y₁ + _
      rw [hc, map_neg, map_one, eeImpl]
      linear_combination (-natDegreeEqEval D a la 0 2 / 2) * e8
    rw [primrecSuccNonneg_2, nonnegativeEqNorm_2, h2] at m1
    rw [(addSubgroupLam.contDiffAtEqFderiv_2 2).primrecSuccNonneg_3, primrecSuccNonneg_2, nonnegativeEqNorm_2, notBallCountable] at modelInProof
    obtain ⟨Φ, hΦ, y, y', h3, h4, h5⟩ := h.2.2 (toFiniteUnion L) (pairedWronskianRatio μ) (-1) c y₀ y₁ (toFiniteUnion_2 L)
      (le_of_pow_le_pow_left₀ four_ne_zero (isOfFinOrderLeSpan _) (by rw [mvPolynomialEqPow_2 _ 4 1 (by norm_num), pow_one]; exact m1))
      (succGt _) (sqrtBoundLeRfl prodEqMul) (sqrtBoundLeRfl maxLeMaxRightMap) (by rwa [mul_neg_one, norm_neg]) g1 g2
      (sqrtBoundLeRfl (by rw [e, ← notBallCountable, ← hc]; exact ad sizeInProof.le (nonnegativeBound π s)))
    obtain ⟨o, b⟩ := Frame.hasImpl hΦ hL
    refine ⟨_, b, _, _, Frame.ValuationCondition.polynomialIdentity o h3, Frame.ValuationCondition.polynomialIdentity o h4, fun v => ?_⟩
    have b1Impl := Φ.le v (sumIffAeval K (a 1) ^ 7)
    rw [KillingFormToSubmoduleCondition.T, ← map_pow]
    refine ((submoduleIffToR (Φ.le v s) (Valuation.map_add_le _ (eNNRealBound_2 b1Impl (h3.le v)) (h4.le v))).2 ?_).trans
      ((submoduleIdentity_15 (eNNRealBound_2 b1Impl (h3.le v)) (h4.le v)).trans (congrArg (· + _) (submoduleIdentity_6 b1Impl (h3.le v))))
    have b2Impl := valuationIff_32.1 (show isUnitIffEval K (a 1) (_ / (algebraMap K F) c) < 1 by rw [prodIdentity_29, div_lt_one p0, ← notBallCountable]; exact sizeInProof) _ (Φ.algebraicIndependentIdentity v)
    have b3Impl := Valuation.map_sub_lt _ (h5 v) b2Impl
    rw [e, add_div, mul_div_cancel_left₀ _ c0] at b3Impl
    convert b3Impl using 2
    show (s : F) - (a 1 ^ 7 * y v + y' v) = _
    ring

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module WronskianRatioBounds.MaxIdentity -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem mulStrictBound_15 [CharZero F] {c : Fin 4 → F} (hNeInProof : ∀ i, c i ≠ 0) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (algebraMapInProof_147 : ∀ i j, i ≠ j → coordinateWronskian D c i j ≠ 0) (hR : FourTermEighthPowers.ToMultisetCondition D v δ c) {i j : Fin 4} (_hi : i = 0 ∨ i = 1)
    (_hj : j = 2 ∨ j = 3) (hmi : v (c i) = max (v (c 0)) (v (c 1))) (hmjImpl : v (c j) = max (v (c 2)) (v (c 3))) :
    (∀ l, v (c l) * v (coordinateWronskian D c 0 1) < v (c i) * univSup_11 D v c) ∧
      v (c i) * v (coordinateWronskian D c 2 3) < v (c j) * univSup_11 D v c := by
  set E := univSup_11 D v c with hBallIdentity_2
  set N := maxCoordinateValuation v c with hXIdentity_2
  have hvImpl : ∀ k, v (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (hNeInProof k)
  have hle := leSupMemUnivLe_2 v c
  have hN : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hvImpl 0)) (hle 0))
  have inlInr : (0 : Γ) < N := zero_lt_iff.2 hN
  have hE : E ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (algebraMapInProof_147 0 1 (by decide))))
    (univSupBound D v c 0 1))
  have hNmax : N = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := maxIdentity_26 v c
  have e2 : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -e
  have U : (∀ l, v (c l) * v (coordinateWronskian D c 0 1) < v (c i) * E) ∧ v (c i) * v (coordinateWronskian D c 2 3) < v (c j) * E ∧
      v (coordinateWronskian D c 0 1) < E ∧ v (coordinateWronskian D c 2 3) < E := by
    unfold FourTermEighthPowers.ToMultisetCondition at hR
    split_ifs at hR with hem
    · have hMaxEqDivLtOne : max (v (c 0)) (v (c 1)) < N := (div_lt_one₀ inlInr).1 (by simpa [FourTermEighthPowers.firstPairValuationRatio] using hem)
      have hMaxEqDivEqOneIffEq : max (v (c 2)) (v (c 3)) = N := by
        rw [hNmax] at hMaxEqDivLtOne ⊢
        rcases max_choice (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) with h | h
        · rw [h] at hMaxEqDivLtOne; exact absurd hMaxEqDivLtOne (lt_irrefl _)
        · rw [h]
      have hbe : v (c 2 ^ 8 - c 3 ^ 8) < N ^ 8 := by
        rw [e2]
        refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_) <;> rw [map_pow] <;>
          exact pow_lt_pow_left₀ (lt_of_le_of_lt (by simp) hMaxEqDivLtOne) zero_le (by norm_num)
      obtain ⟨p2, p3Impl⟩ := leMaxLeftLeMaxRightEq v hN hMaxEqDivEqOneIffEq hbe
      have hp := hR.1
      simp only [FourTermEighthPowers.firstWronskianRatio, FourTermEighthPowers.firstPairValuationRatio, maxWronskianRatio, ← hXIdentity_2] at hp
      have hp' : v (coordinateWronskian D c 0 1) < max (v (c 0)) (v (c 1)) / N * E := by
        have := (div_lt_iff₀ (pow_pos inlInr 2)).1 hp
        rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at this
        exact this
      have hMatrixBound_9 : N * (max (v (c 0)) (v (c 1)) / N * E) = max (v (c 0)) (v (c 1)) * E := by
        rw [div_eq_mul_inv]
        calc N * (max (v (c 0)) (v (c 1)) * N⁻¹ * E) = (N * N⁻¹) * (max (v (c 0)) (v (c 1)) * E) := by ac_rfl
          _ = _ := by rw [mul_inv_cancel₀ hN, one_mul]
      have hLtOfLtOfLeIdentity_7 : v (coordinateWronskian D c 0 1) < E := lt_of_lt_of_le hp'
        (mul_le_of_le_one_left zero_le ((div_le_one₀ inlInr).2 hMaxEqDivLtOne.le))
      have h23 : N ^ 7 * v (coordinateWronskian D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := by
        have hq := congrArg v (powIdentity_185 D c e)
        rw [map_mul, map_pow, p2] at hq
        rw [hq]
        refine (v.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_mul, map_pow] <;>
          exact mul_le_mul' (pow_le_pow_left₀ zero_le (by simp) 7) (univSupBound D v c _ _)
      have h8Impl : max (v (c 0)) (v (c 1)) ^ 8 * E < N ^ 8 * E :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMaxEqDivLtOne zero_le (by norm_num)) (zero_lt_iff.2 hE)
      refine ⟨fun l => ?_, ?_, hLtOfLtOfLeIdentity_7, ?_⟩
      · rw [hmi]
        calc v (c l) * v (coordinateWronskian D c 0 1) ≤ N * v (coordinateWronskian D c 0 1) := mul_le_mul_of_nonneg_right (hle l) zero_le
          _ < N * (max (v (c 0)) (v (c 1)) / N * E) := mulStrictBound_7 hN hp'
          _ = _ := hMatrixBound_9
      · rw [hmi, hmjImpl, hMaxEqDivEqOneIffEq]
        apply bLtC (a := N ^ 7)
        calc N ^ 7 * (max (v (c 0)) (v (c 1)) * v (coordinateWronskian D c 2 3))
            = max (v (c 0)) (v (c 1)) * (N ^ 7 * v (coordinateWronskian D c 2 3)) := mul_left_comm _ _ _
          _ ≤ max (v (c 0)) (v (c 1)) * (max (v (c 0)) (v (c 1)) ^ 7 * E) := mulBoundInProof_197 h23
          _ = max (v (c 0)) (v (c 1)) ^ 8 * E := by rw [← mul_assoc, ← pow_succ']
          _ < N ^ 8 * E := h8Impl
          _ = N ^ 7 * (N * E) := by rw [pow_succ, mul_assoc]
      · apply bLtC (a := N ^ 7)
        calc N ^ 7 * v (coordinateWronskian D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := h23
          _ < N ^ 7 * E := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMaxEqDivLtOne zero_le (by norm_num))
              (zero_lt_iff.2 hE)
    · obtain ⟨hac, hnb, hnn, -⟩ := hR
      have hMaxEqLeAntisymm : max (v (c 0)) (v (c 1)) = N := le_antisymm (max_le (hle 0) (hle 1))
        ((one_le_div₀ inlInr).1 (not_lt.1 (by simpa [FourTermEighthPowers.firstPairValuationRatio] using hem)))
      have hA := leAntisymmFinCasesEq v c
      have hMaxEqLeAntisymm_2 : max (v (c 2)) (v (c 3)) = N := by
        have := hac
        simp only [FourTermEighthPowers.firstPairValuationRatio, hA] at this
        have h' := (div_eq_one_iff_eq hN).1 this
        simpa [existsFrameFlat] using h'
      have hbe : v (c 0 ^ 8 - c 1 ^ 8) < N ^ 8 := by
        simp only [FourTermEighthPowers.eighthPowerGapRatio, FourTermEighthPowers.eighthPowerDifference] at hnb
        exact (div_lt_one₀ (pow_pos inlInr 8)).1 hnb
      obtain ⟨p0, p1⟩ := leMaxLeftLeMaxRightEq v hN hMaxEqLeAntisymm hbe
      obtain ⟨p2, p3Impl⟩ := leMaxLeftLeMaxRightEq v hN hMaxEqLeAntisymm_2 (by rw [e2]; exact hbe)
      simp only [maxWronskianRatio, ← hXIdentity_2] at hnn
      have hlt := (div_lt_div_iff_of_pos_right (pow_pos inlInr 2)).1 hnn
      have hAlgebraMapAlgebraicClosure : v (coordinateWronskian D c 0 1) < E := lt_of_le_of_lt (le_max_left _ _) hlt
      have hLtOfLeOfLtIdentity_3 : v (coordinateWronskian D c 2 3) < E := lt_of_le_of_lt (le_max_right _ _) hlt
      have hci : v (c i) = N := by rw [hmi, hMaxEqLeAntisymm]
      have hcj : v (c j) = N := by rw [hmjImpl, hMaxEqLeAntisymm_2]
      have hallImpl : ∀ l, v (c l) = N := fun l => by fin_cases l <;> assumption
      refine ⟨fun l => ?_, ?_, hAlgebraMapAlgebraicClosure, hLtOfLeOfLtIdentity_3⟩
      · rw [hallImpl l, hci]; exact mulStrictBound_7 hN hAlgebraMapAlgebraicClosure
      · rw [hci, hcj]; exact mulStrictBound_7 hN hLtOfLeOfLtIdentity_3
  exact ⟨U.1, U.2.1⟩

theorem finCasesEq_17 (b : Fin 4 → F) (k l : Fin 4) :
    coordinateWronskian D (existsFrameFlat b) k l = coordinateWronskian D b (![2, 3, 0, 1] k) (![2, 3, 0, 1] l) := by
  fin_cases k <;> fin_cases l <;> rfl

theorem leAntisymmFinCasesEq_2 (b : Fin 4 → F) : univSup_11 D v (existsFrameFlat b) = univSup_11 D v b := by
  apply le_antisymm
  · obtain ⟨k, l, h⟩ := univSupIdentity_3 D v (existsFrameFlat b)
    rw [← h, finCasesEq_17]; exact univSupBound D v b _ _
  · obtain ⟨k, l, h⟩ := univSupIdentity_3 D v b
    rw [← h]
    have e : ∀ m : Fin 4, ![2, 3, 0, 1] (![2, 3, 0, 1] m) = m := fun m => by fin_cases m <;> rfl
    have := univSupBound D v (existsFrameFlat b) (![2, 3, 0, 1] k) (![2, 3, 0, 1] l)
    rwa [finCasesEq_17, e, e] at this

theorem maxIdentity_50 [CharZero F] {b : Fin 4 → F} (s : FourTermEighthPowers.SubMatrixRelEqCases D b) (side : Bool)
    (hR : FourTermEighthPowers.ToMultisetCondition D v δ (FourTermEighthPowers.resultantIffRoots side b)) :
    (∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → v (b i) = max (v (b 0)) (v (b 1)) →
      v (b j) = max (v (b 2)) (v (b 3)) → v (coordinateWronskian D b i j) = univSup_11 D v b) ∧
    max (v (b 2)) (v (b 3)) * v (coordinateWronskian D b 0 1) < max (v (b 0)) (v (b 1)) * univSup_11 D v b ∧
    max (v (b 0)) (v (b 1)) * v (coordinateWronskian D b 2 3) < max (v (b 2)) (v (b 3)) * univSup_11 D v b := by
  obtain ⟨e, hNeInProof, -, algebraMapInProof_147⟩ := s
  have expBound_6 : ∃ i, (i = 0 ∨ i = 1) ∧ v (b i) = max (v (b 0)) (v (b 1)) := by
    rcases max_choice (v (b 0)) (v (b 1)) with h | h
    · exact ⟨0, Or.inl rfl, h.symm⟩
    · exact ⟨1, Or.inr rfl, h.symm⟩
  have expBound_7 : ∃ j, (j = 2 ∨ j = 3) ∧ v (b j) = max (v (b 2)) (v (b 3)) := by
    rcases max_choice (v (b 2)) (v (b 3)) with h | h
    · exact ⟨2, Or.inl rfl, h.symm⟩
    · exact ⟨3, Or.inr rfl, h.symm⟩
  obtain ⟨i0, hi0Impl, hCoeffNeMemSupportIff⟩ := expBound_6
  obtain ⟨j0Impl, hj0, hExpBound_24⟩ := expBound_7
  cases side
  · have hs : FourTermEighthPowers.resultantIffRoots false b = b := by simp [FourTermEighthPowers.resultantIffRoots]
    rw [hs] at hR
    obtain ⟨U1Impl, U2Impl⟩ := mulStrictBound_15 D v δ hNeInProof e algebraMapInProof_147 hR hi0Impl hj0 hCoeffNeMemSupportIff hExpBound_24
    refine ⟨fun i j hi hj hmi hmjImpl => valuationNeZeroIffEq D v δ hNeInProof e algebraMapInProof_147 hR hi hj hmi hmjImpl, ?_, ?_⟩
    · have := U1Impl j0Impl; rwa [hExpBound_24, hCoeffNeMemSupportIff] at this
    · rwa [hCoeffNeMemSupportIff, hExpBound_24] at U2Impl
  · have hs : FourTermEighthPowers.resultantIffRoots true b = existsFrameFlat b := by simp [FourTermEighthPowers.resultantIffRoots]
    rw [hs] at hR
    have hne' : ∀ i, existsFrameFlat b i ≠ 0 := fun i => by fin_cases i <;> simp [existsFrameFlat, hNeInProof]
    have e' : existsFrameFlat b 0 ^ 8 + existsFrameFlat b 3 ^ 8 = existsFrameFlat b 1 ^ 8 + existsFrameFlat b 2 ^ 8 := by
      simp [existsFrameFlat]; linear_combination -e
    have hOfReal : ∀ i j, i ≠ j → coordinateWronskian D (existsFrameFlat b) i j ≠ 0 := fun i j hij => by
      rw [finCasesEq_17]; apply algebraMapInProof_147
      fin_cases i <;> fin_cases j <;> simp_all
    have hA0Impl : existsFrameFlat b 0 = b 2 := rfl
    have hA1 : existsFrameFlat b 1 = b 3 := rfl
    have hA2 : existsFrameFlat b 2 = b 0 := rfl
    have hA3 : existsFrameFlat b 3 = b 1 := rfl
    have tr : ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → v (b i) = max (v (b 0)) (v (b 1)) →
        v (b j) = max (v (b 2)) (v (b 3)) → v (coordinateWronskian D b i j) = univSup_11 D v b := by
      intro i j hi hj hmi hmjImpl
      have key : ∀ i' j', (i' = 0 ∨ i' = 1) → (j' = 2 ∨ j' = 3) → existsFrameFlat b i' = b j → existsFrameFlat b j' = b i →
          coordinateWronskian D (existsFrameFlat b) i' j' = -coordinateWronskian D b i j := by
        intro i' j' hi' hj' h1 h2
        simp only [coordinateWronskian, h1, h2]; ring
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      all_goals first
        | (have h := valuationNeZeroIffEq D v δ hne' e' hOfReal hR (i := 0) (j := 2) (Or.inl rfl) (Or.inl rfl)
              (by simpa [hA0Impl, hA1] using hmjImpl) (by simpa [hA2, hA3] using hmi)
           rw [key 0 2 (Or.inl rfl) (Or.inl rfl) rfl rfl, Valuation.map_neg, leAntisymmFinCasesEq_2] at h; exact h)
        | (have h := valuationNeZeroIffEq D v δ hne' e' hOfReal hR (i := 0) (j := 3) (Or.inl rfl) (Or.inr rfl)
              (by simpa [hA0Impl, hA1] using hmjImpl) (by simpa [hA2, hA3] using hmi)
           rw [key 0 3 (Or.inl rfl) (Or.inr rfl) rfl rfl, Valuation.map_neg, leAntisymmFinCasesEq_2] at h; exact h)
        | (have h := valuationNeZeroIffEq D v δ hne' e' hOfReal hR (i := 1) (j := 2) (Or.inr rfl) (Or.inl rfl)
              (by simpa [hA0Impl, hA1] using hmjImpl) (by simpa [hA2, hA3] using hmi)
           rw [key 1 2 (Or.inr rfl) (Or.inl rfl) rfl rfl, Valuation.map_neg, leAntisymmFinCasesEq_2] at h; exact h)
        | (have h := valuationNeZeroIffEq D v δ hne' e' hOfReal hR (i := 1) (j := 3) (Or.inr rfl) (Or.inr rfl)
              (by simpa [hA0Impl, hA1] using hmjImpl) (by simpa [hA2, hA3] using hmi)
           rw [key 1 3 (Or.inr rfl) (Or.inr rfl) rfl rfl, Valuation.map_neg, leAntisymmFinCasesEq_2] at h; exact h)
    refine ⟨tr, ?_, ?_⟩
    ·
      have sideInProof_7 : ∃ i', (i' = 0 ∨ i' = 1) ∧ v (existsFrameFlat b i') = max (v (existsFrameFlat b 0)) (v (existsFrameFlat b 1)) := by
        rcases max_choice (v (b 2)) (v (b 3)) with h | h
        · exact ⟨0, Or.inl rfl, by simpa [hA0Impl, hA1] using h.symm⟩
        · exact ⟨1, Or.inr rfl, by simpa [hA0Impl, hA1] using h.symm⟩
      have sideInProof_8 : ∃ j', (j' = 2 ∨ j' = 3) ∧ v (existsFrameFlat b j') = max (v (existsFrameFlat b 2)) (v (existsFrameFlat b 3)) := by
        rcases max_choice (v (b 0)) (v (b 1)) with h | h
        · exact ⟨2, Or.inl rfl, by simpa [hA2, hA3] using h.symm⟩
        · exact ⟨3, Or.inr rfl, by simpa [hA2, hA3] using h.symm⟩
      obtain ⟨i', hi', h1⟩ := sideInProof_7
      obtain ⟨j', hj', h2⟩ := sideInProof_8
      have U2Impl := (mulStrictBound_15 D v δ hne' e' hOfReal hR hi' hj' h1 h2).2
      rw [h1, h2, leAntisymmFinCasesEq_2, finCasesEq_17] at U2Impl
      simpa [hA0Impl, hA1, hA2, hA3] using U2Impl
    · have sideInProof_7 : ∃ i', (i' = 0 ∨ i' = 1) ∧ v (existsFrameFlat b i') = max (v (existsFrameFlat b 0)) (v (existsFrameFlat b 1)) := by
        rcases max_choice (v (b 2)) (v (b 3)) with h | h
        · exact ⟨0, Or.inl rfl, by simpa [hA0Impl, hA1] using h.symm⟩
        · exact ⟨1, Or.inr rfl, by simpa [hA0Impl, hA1] using h.symm⟩
      have sideInProof_8 : ∃ j', (j' = 2 ∨ j' = 3) ∧ v (existsFrameFlat b j') = max (v (existsFrameFlat b 2)) (v (existsFrameFlat b 3)) := by
        rcases max_choice (v (b 0)) (v (b 1)) with h | h
        · exact ⟨2, Or.inl rfl, by simpa [hA2, hA3] using h.symm⟩
        · exact ⟨3, Or.inr rfl, by simpa [hA2, hA3] using h.symm⟩
      obtain ⟨i', hi', h1⟩ := sideInProof_7
      obtain ⟨j', hj', h2⟩ := sideInProof_8
      have U1Impl := (mulStrictBound_15 D v δ hne' e' hOfReal hR hi' hj' h1 h2).1 j'
      rw [h1, h2, leAntisymmFinCasesEq_2, finCasesEq_17] at U1Impl
      simpa [hA0Impl, hA1, hA2, hA3] using U1Impl

end
end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module WronskianRatioBounds.Arithmetic -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem xEqY_51 {x y : Γ} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = y ^ n) : x = y := by
  rcases lt_trichotomy x y with hl | he | hg
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hl zero_le hn))
  · exact he
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hg zero_le hn))

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem mulIdentity_1463 (a u : Fin 4 → F) (σ : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0) (i j : Fin 4) :
    coordinateWronskian D (fun k => u k * a (σ k)) i j = u i * u j * coordinateWronskian D a (σ i) (σ j) := by
  simp only [coordinateWronskian, Derivation.leibniz, hu, smul_eq_mul]; ring

theorem mulIdentity_1151 (w : Valuation F Γ) (a u : Fin 4 → F) (σ τ : Fin 4 → Fin 4) (hστ : ∀ i, σ (τ i) = i)
    (hu : ∀ i, D (u i) = 0) (hw : ∀ i, w (u i) = 1) :
    maxCoordinateValuation w (fun k => u k * a (σ k)) = maxCoordinateValuation w a ∧ maxWronskianRatio D w (fun k => u k * a (σ k)) = maxWronskianRatio D w a := by
  have hvImpl : ∀ k, w (u k * a (σ k)) = w (a (σ k)) := fun k => by rw [map_mul, hw, one_mul]
  have hn : maxCoordinateValuation w (fun k => u k * a (σ k)) = maxCoordinateValuation w a := by
    apply le_antisymm
    · show (Finset.univ.sup fun i => w (u i * a (σ i))) ≤ _
      apply Finset.sup_le; intro i _; simp only [hvImpl]; exact leSupMemUnivLe_2 w a _
    · show (Finset.univ.sup fun i => w (a i)) ≤ _
      apply Finset.sup_le; intro i _
      have := leSupMemUnivLe_2 w (fun k => u k * a (σ k)) (τ i)
      simp only [hvImpl] at this
      rw [hστ] at this
      exact this
  refine ⟨hn, ?_⟩
  unfold maxWronskianRatio; rw [hn]; congr 1
  have hp : ∀ i j, w (coordinateWronskian D (fun k => u k * a (σ k)) i j) = w (coordinateWronskian D a (σ i) (σ j)) := fun i j => by
    rw [mulIdentity_1463 a u σ hu, map_mul, map_mul, hw, hw, one_mul, one_mul]
  apply le_antisymm
  · apply Finset.sup_le; intro q _; simp only [hp]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (σ q.1, σ q.2))
  · apply Finset.sup_le; intro q _
    show w (coordinateWronskian D a q.1 q.2) ≤ _
    calc w (coordinateWronskian D a q.1 q.2) = w (coordinateWronskian D (fun k => u k * a (σ k)) (τ q.1) (τ q.2)) := by rw [hp, hστ, hστ]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (fun k => u k * a (σ    k)) q.1 q.2))
        (Finset.mem_univ (τ q.1, τ q.2))

theorem powBoundOneBound_11 {a : Fin 4 → F} (s : FourTermEighthPowers.SubMatrixRelEqCases D a) : FourTermEighthPowers.SubMatrixRelEqCases D (existsFrameFlat a) := by
  obtain ⟨e, n, ⟨oneMemPow, powBoundInProof, oneBound⟩, m⟩ := s
  refine ⟨?_, fun k => ?_, ⟨?_, ?_, ?_⟩, fun k l existsDenCast => ?_⟩
  · show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
    linear_combination -e
  · fin_cases k <;> simp [existsFrameFlat, n]
  · show a 2 ^ 8 ≠ a 3 ^ 8
    intro h; exact oneMemPow (by linear_combination e + h)
  · show a 2 ^ 8 ≠ a 0 ^ 8
    exact fun h => powBoundInProof h.symm
  · show a 2 ^ 8 + a 1 ^ 8 ≠ 0
    intro h; exact oneBound (by linear_combination e + h)
  · have : coordinateWronskian D (existsFrameFlat a) k l = coordinateWronskian D a (![2, 3, 0, 1] k) (![2, 3, 0, 1] l) := by
      fin_cases k <;> fin_cases l <;> rfl
    rw [this]; apply m
    fin_cases k <;> fin_cases l <;> simp_all

theorem valueEqZero_1312 [CharZero F] {ζ : F} (hz : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hz
  rw [powIdentity_362 D, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  have hz0Impl : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have h8Impl : (8 : F) * ζ ^ 7 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 7 hz0Impl)
  exact (mul_eq_zero.1 h).resolve_left h8Impl

theorem oneIdentity_268 (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow]
  exact xEqY_51 (by norm_num) h

theorem mulIdentity_1549 (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) : ∃ (u : Fin 4 → F) (σ τ : Fin 4 → Fin 4),
    (∀ i, σ (τ i) = i) ∧ (∀ i, u i = 1 ∨ u i = ζ) ∧ FourTermEighthPowers.subMemSubmodule a ζ q = fun k => u k * a (σ k) := by
  rcases q with ⟨i, s⟩
  fin_cases i <;> cases s
  · exact ⟨![1, 1, 1, 1], ![0, 1, 2, 3], ![0, 1, 2, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [FourTermEighthPowers.subMemSubmodule, FourTermEighthPowers.resultantIffRoots, FourTermEighthPowers.evalEqZero_3]⟩
  · exact ⟨![1, 1, 1, 1], ![2, 3, 0, 1], ![2, 3, 0, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [FourTermEighthPowers.subMemSubmodule, FourTermEighthPowers.resultantIffRoots, FourTermEighthPowers.evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![1, 1, 1, 1], ![0, 2, 1, 3], ![0, 2, 1, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [FourTermEighthPowers.subMemSubmodule, FourTermEighthPowers.resultantIffRoots, FourTermEighthPowers.evalEqZero_3]⟩
  · exact ⟨![1, 1, 1, 1], ![1, 3, 0, 2], ![2, 0, 3, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [FourTermEighthPowers.subMemSubmodule, FourTermEighthPowers.resultantIffRoots, FourTermEighthPowers.evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![1, ζ, 1, ζ], ![0, 3, 2, 1], ![0, 3, 2, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [FourTermEighthPowers.subMemSubmodule, FourTermEighthPowers.resultantIffRoots, FourTermEighthPowers.evalEqZero_3]⟩
  · exact ⟨![1, ζ, 1, ζ], ![2, 1, 0, 3], ![2, 1, 0, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [FourTermEighthPowers.subMemSubmodule, FourTermEighthPowers.resultantIffRoots, FourTermEighthPowers.evalEqZero_3, existsFrameFlat]⟩

theorem valueNeZero_309 (w : Valuation F Γ) {c : Fin 4 → F} (hc : ∀ i, c i ≠ 0) : maxCoordinateValuation w c ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hc 0))) (leSupMemUnivLe_2 w c 0))

theorem valueNeZero_282 (w : Valuation F Γ) {c : Fin 4 → F} (s : FourTermEighthPowers.SubMatrixRelEqCases D c) : maxWronskianRatio D w c ≠ 0 := by
  unfold maxWronskianRatio
  refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (s.atTopAlgebraMap 0 1 (by decide))))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (0, 1))))) ?_
  exact pow_ne_zero 2 (valueNeZero_309 w s.ne)

theorem valueNeZero_470 (w : Valuation F Γ) {c : Fin 4 → F} (s : FourTermEighthPowers.SubMatrixRelEqCases D c) : FourTermEighthPowers.firstWronskianRatio D w c ≠ 0 :=
  div_ne_zero ((Valuation.ne_zero_iff w).2 (s.atTopAlgebraMap 0 1 (by decide))) (pow_ne_zero 2 (valueNeZero_309 w s.ne))

theorem powLeX_2 [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (h2 : w 2 < 1) (hz : ζ ^ 8 = -1) (s : FourTermEighthPowers.SubMatrixRelEqCases D a) (hO : FourTermEighthPowers.PostCarrier D w δ a ζ X) :
    (∀ q, ¬ FourTermEighthPowers.firstPairValuationRatio w (FourTermEighthPowers.subMemSubmodule a ζ q) < 1) ∧ maxWronskianRatio D w a ^ 2 ≤ X := by
  have hDz : D ζ = 0 := valueEqZero_1312 hz
  have hwz := oneIdentity_268 w hz
  have aevalElim_16 : ∀ q, FourTermEighthPowers.SubMatrixRelEqCases D (FourTermEighthPowers.subMemSubmodule a ζ q) := fun q => by
    rcases q with ⟨i, s'⟩
    cases s'
    · exact finCasesInProof_4 hz hDz s i
    · exact powBoundOneBound_11 (finCasesInProof_4 hz hDz s i)
  have hep : ∀ q, maxWronskianRatio D w (FourTermEighthPowers.subMemSubmodule a ζ q) = maxWronskianRatio D w a := fun q => by
    obtain ⟨u, σ, τ, hστ, hu, e⟩ := mulIdentity_1549 a ζ q
    rw [e]
    refine (mulIdentity_1151 w a u σ τ hστ (fun i => ?_) (fun i => ?_)).2
    · rcases hu i with h | h <;> rw [h]
      exacts [Derivation.map_one_eq_zero D, hDz]
    · rcases hu i with h | h <;> rw [h]
      exacts [map_one w, hwz]
  obtain ⟨hnR, hxi, residueEqZero_2⟩ := hO
  have hEvalLeSingle : ¬ ∃ q, FourTermEighthPowers.firstPairValuationRatio w (FourTermEighthPowers.subMemSubmodule a ζ q) < 1 := by
    intro hq
    unfold FourTermEighthPowers.xi2 at hxi
    rw [dite_eq_right hnR, dite_eq_left hq] at hxi
    unfold FourTermEighthPowers.padicIntIffValuation at residueEqZero_2
    rw [dite_eq_right hnR, dite_eq_left hq] at residueEqZero_2
    have hem : FourTermEighthPowers.firstPairValuationRatio w (FourTermEighthPowers.subMemSubmodule a ζ hq.choose) < 1 := hq.choose_spec
    have hsbImpl := aevalElim_16 hq.choose
    have detFinThree_15 := hep hq.choose
    have hmax := xEqY_51 two_ne_zero hxi
    have hX : X ≠ 0 := by
      intro h0
      rw [h0] at hmax
      exact (mul_ne_zero (valueNeZero_470 w hsbImpl) (valueNeZero_282 w s)) (le_antisymm (hmax ▸ le_max_left _ _) zero_le)
    have hR : ¬ FourTermEighthPowers.ToMultisetCondition D w δ (FourTermEighthPowers.subMemSubmodule a ζ hq.choose) := fun h => hnR ⟨hq.choose, h⟩
    unfold FourTermEighthPowers.ToMultisetCondition at hR
    rw [ite_eq_left hem, detFinThree_15] at hR
    have hsq : (FourTermEighthPowers.firstPairValuationRatio w (FourTermEighthPowers.subMemSubmodule a ζ hq.choose) * maxWronskianRatio D w a) ^ 2 ≤ X := by
      by_cases hp : FourTermEighthPowers.firstWronskianRatio D w (FourTermEighthPowers.subMemSubmodule a ζ hq.choose) < FourTermEighthPowers.firstPairValuationRatio w (FourTermEighthPowers.subMemSubmodule a ζ hq.choose) * maxWronskianRatio D w a
      · have hm := not_lt.1 (fun h => hR ⟨hp, h⟩)
        exact (pow_le_pow_left₀ zero_le hm 2).trans (hmax ▸ le_max_right _ _)
      · have hp' := not_lt.1 hp
        rw [pow_two]
        exact (mul_le_mul' hp' (mul_le_of_le_one_left' hem.le)).trans (hmax ▸ le_max_left _ _)
    have h3 : FourTermEighthPowers.univSup_4 D w δ (FourTermEighthPowers.subMemSubmodule a ζ hq.choose) < X :=
      lt_of_le_of_lt residueEqZero_2 (by simpa using mulStrictBound_3 h2 hX)
    obtain ⟨r1, r2⟩ := powLtMul w δ hsbImpl hem (by rw [detFinThree_15]; exact hsq)
      (by rw [detFinThree_15]; exact hmax ▸ le_max_left _ _) h3
    rw [detFinThree_15] at r2
    exact absurd hmax (ne_of_lt (max_lt r2 r1))
  refine ⟨fun q h => hEvalLeSingle ⟨q, h⟩, ?_⟩
  unfold FourTermEighthPowers.xi2 at hxi
  rw [dite_eq_right hnR, dite_eq_right hEvalLeSingle] at hxi
  have h4 : (max (maxWronskianRatio D w a) (FourTermEighthPowers.maxScaledMinorRatio D w δ a) ^ 2) ^ 2 = X ^ 2 := by rw [← pow_mul]; exact hxi
  have h5 := xEqY_51 two_ne_zero h4
  rw [← h5]
  exact pow_le_pow_left₀ zero_le (le_max_left _ _) 2

theorem arithmeticInProof_196 : binaryPolynomialBinaryPolynomial_4.colIdentityMemValuationSubring := by
  intro K F _ _ _ _ D w δ a ζ X h2 hz s hO
  exact powLeX_2 w δ h2 hz s hO

end
end Arithmetic.TwoAdicEighthPowers
end
end

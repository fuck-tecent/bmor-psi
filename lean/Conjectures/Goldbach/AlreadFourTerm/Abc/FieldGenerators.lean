import Conjectures.Goldbach.AlreadFourTerm.Abc.MatrixLimits
import Conjectures.Goldbach.AlreadFourTerm.Abc.FiltrationIntegrals
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M09399 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
def NumFieldFinrankCond_95 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)), NumFieldPolyRankNullData F d θ f Δ co
def NumFieldPolyCond_20 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
    NumFieldPolyRankNullData F d θ f Δ co → ∃ Nf : MvPolynomial (Fin d) ℤ, Nf.totalDegree ≤ d ∧
      (∀ a, intHt (Nf.coeff a) ≤ normFormConstant d * logDiscr_7 F) ∧
      ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))
def NumFieldPolyCond_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d k : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
    NumFieldPolyRankNullData F d θ f Δ co → ∀ (ι κ : Type) (ρ : κ → MvPolynomial ι (𝓞 F)) (B : ℝ),
    (∀ i, (ρ i).totalDegree ≤ k) → (∀ i a, Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ B) →
    ∃ ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ, (∀ q, (ρ' q).totalDegree ≤ k) ∧
      (∀ q a, intHt ((ρ' q).coeff a) ≤ B + kappa1 d k * logDiscr_7 F) ∧
      ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalNe2 (Δ : 𝓞 F) (k + 1) (ρ i))
def NumFieldPolyCond_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
    NumFieldPolyRankNullData F d θ f Δ co → ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ Δ →
    ∃ σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p)),
      ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))
def NumFieldPolyCond_19 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k J₀ Q : ℕ)
    (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    NumFieldPolyRankNullData F d θ f Δ co → Fintype.card ι ≤ k → Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k →
    Nf.totalDegree ≤ d → (∀ a, intHt (Nf.coeff a) ≤ normFormConstant d * logDiscr_7 F) →
    (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ q, (ρ' q).totalDegree ≤ k) →
    (∀ q a, intHt ((ρ' q).coeff a) ≤ J / (((Q + 1) * blockSize k : ℕ) : ℝ) + kappa1 d k * logDiscr_7 F) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalNe2 (Δ : 𝓞 F) (k + 1) (ρ i))) →
    IntegerPrimeVanishingCriterion (ι × Fin d) (κ × Fin d) Unit n s (blockSize k) J₀ Q →
    J₀ ≤ J → (((Q + 1) * blockSize k : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧
      (∀ a, (((Q + 1) * blockSize k : ℕ) : ℝ) * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ intHt (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (intHt (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → intHt M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M * Δ ∧ blockSize k < p ∧
      NullSubfieldCond_2 p n s (blockSize k) ρ' (fun q => τ q.1 + arithmeticAux_66 k) (fun j => γ j + arithmeticAux_66 k * k) (mvPolyAux_367 co Nf z u) g
        (fun q => co (z q.1) q.2)
def NumFieldPolyCond_15 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k : ℕ)
    (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (p : ℕ) [Fact p.Prime]
    (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))),
    NumFieldPolyRankNullData F d θ f Δ co → d ≤ k → 0 < n →
    (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ i, (ρ i).totalDegree ≤ k) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalNe2 (Δ : 𝓞 F) (k + 1) (ρ i))) →
    ¬ (p : ℤ) ∣ Δ → (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))) →
    NullSubfieldCond_2 p n s (blockSize k) ρ' (fun q => τ q.1 + arithmeticAux_66 k) (fun j => γ j + arithmeticAux_66 k * k) (mvPolyAux_367 co Nf z u) g
        (fun q => co (z q.1) q.2) →
    NullSubfieldCond_5 p n s k σ z ρ u g τ γ
end Arithmetic
end
end
/- P.M12133 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF MvPolynomial NumberField
def NumFieldFinrankCond_201 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
    ∃ θ : 𝓞 F, (minpoly ℚ (θ : F)).natDegree = d ∧ Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * logDiscr_7 F
def NumFieldFinrankCond_205 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F), Module.finrank ℚ F = d →
    (minpoly ℚ (θ : F)).natDegree = d → Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * logDiscr_7 F →
    ∃ f : Polynomial ℤ, f.Monic ∧ f.natDegree = d ∧ Polynomial.aeval θ f = 0 ∧
      LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) ∧ ∀ i, intHt (f.coeff i) ≤ primitiveElementConstant d * logDiscr_7 F
def NumFieldPolyCond_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ), Module.finrank ℚ F = d →
    f.Monic → f.natDegree = d → Polynomial.aeval θ f = 0 → LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) →
    Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * logDiscr_7 F →
    ∃ Δ : ℤ, Δ ≠ 0 ∧ (∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ) ∧
      intHt Δ ≤ 4 * (d + 1) ^ 3 * logDiscr_7 F ∧ ∀ x : 𝓞 F, ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ)
def NumFieldPolyCond_12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ), Module.finrank ℚ F = d →
    f.Monic → f.natDegree = d → Polynomial.aeval θ f = 0 → LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) →
    Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * logDiscr_7 F →
    Δ ≠ 0 → intHt Δ ≤ 4 * (d + 1) ^ 3 * logDiscr_7 F →
    ∀ (x : 𝓞 F) (v : Fin d → ℤ), (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) →
      ∀ a, intHt (v a) ≤ Real.log (max 1 (house (x : F))) + primitiveElementConstant d * logDiscr_7 F
def ArithCond_298 : Prop := NumFieldFinrankCond_201 → NumFieldFinrankCond_205 → NumFieldPolyCond_10 → NumFieldPolyCond_12 → NumFieldFinrankCond_95
end Arithmetic
end
end
/- P.M54439 -/
section
noncomputable section
namespace Arithmetic
open NumberField Module
lemma houseLeX_2 {F : Type} [Field F] [NumberField F] (x : F) (X : ℝ) (hX : 0 ≤ X)
    (h : ∀ w : InfinitePlace F, w x ≤ X) : house x ≤ X := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hX).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this
lemma mixedEmbeddingLeNNReal_2 (F : Type) [Field F] [NumberField F] :
    mixedEmbedding.minkowskiBound F 1 ≤
      ((NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F : NNReal) : ENNReal) := by
  rw [mixedEmbedding.minkowskiBound, mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
    Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
    mixedEmbedding.finrank, mixedEmbedding.volume_fundamentalDomain_latticeBasis,
    ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
  gcongr
  calc _ ≤ (1 : ENNReal) * _ := by
        gcongr
        exact pow_le_one₀ (by positivity) (ENNReal.inv_le_one.2 one_le_two)
    _ = _ := one_mul _
lemma intermediateFieldEqHouse_2 (F : Type) [Field F] [NumberField F] :
    ∃ θ : 𝓞 F, IntermediateField.adjoin ℚ {(θ : F)} = ⊤ ∧
      house (θ : F) ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2 := by
  set B : NNReal := NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F + 1 with hB
  have integerAux_17 : (B : ℝ) = Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 1 := by
    simp only [hB, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_one, NNReal.coe_ofNat,
      Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  have hB0 : (0 : ℝ) ≤ B := B.2
  have hlt : mixedEmbedding.minkowskiBound F 1 < (B : ENNReal) :=
    lt_of_le_of_lt (mixedEmbeddingLeNNReal_2 F) (ENNReal.coe_lt_coe.2 (lt_add_one _))
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  suffices h : ∃ θ : 𝓞 F, IntermediateField.adjoin ℚ {(θ : F)} = ⊤ ∧
      ∀ w : InfinitePlace F, w (θ : F) ≤ (B : ℝ) + 1 by
    obtain ⟨θ, h1, h2⟩ := h
    refine ⟨θ, h1, ?_⟩
    have := houseLeX_2 (θ : F) ((B : ℝ) + 1) (by linarith) h2
    rw [integerAux_17] at this; linarith
  rcases InfinitePlace.isReal_or_isComplex w₀ with h | h
  · obtain ⟨θ, h1, h2⟩ := mixedEmbedding.exists_primitive_element_lt_of_isReal F h (B := B)
      (lt_of_lt_of_le hlt (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2
        (mixedEmbedding.one_le_convexBodyLTFactor F))))
    refine ⟨θ, h1, fun w => ?_⟩
    have hm : max B 1 = B := max_eq_left (le_add_of_nonneg_left (by positivity))
    have := h2 w
    rw [hm] at this
    linarith
  · obtain ⟨θ, h1, h2⟩ := mixedEmbedding.exists_primitive_element_lt_of_isComplex F h (B := B)
      (lt_of_lt_of_le hlt (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2
        (mixedEmbedding.one_le_convexBodyLT'Factor F))))
    refine ⟨θ, h1, fun w => (h2 w).le.trans ?_⟩
    calc Real.sqrt (1 + (B : ℝ) ^ 2) ≤ Real.sqrt (((B : ℝ) + 1) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = (B : ℝ) + 1 := Real.sqrt_sq (by linarith)
lemma logBound_408 (d : ℕ) (A h : ℝ) (hA : 1 ≤ A) (hh : h ≤ Real.sqrt A * 2 ^ d + 2) :
    Real.log (max 1 h) ≤ 2 * (d + 1) * (1 + Real.log A) := by
  have h2Aux_3 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hS : Real.sqrt A ≤ A := by
    calc Real.sqrt A ≤ Real.sqrt (A ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = A := Real.sqrt_sq (by linarith)
  have hM : max 1 h ≤ 2 ^ (d + 2) * A := by
    have e : (2 : ℝ) ^ (d + 2) = 4 * 2 ^ d := by rw [pow_add]; norm_num; ring
    rw [e]
    refine max_le (by nlinarith) ?_
    nlinarith
  have diffExp : Real.log (max 1 h) ≤ Real.log (2 ^ (d + 2) * A) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hM
  rw [Real.log_mul (by positivity) (by linarith), Real.log_pow] at diffExp
  have hl2Aux : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hLogEqLogNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL : 0 ≤ Real.log A := Real.log_nonneg hA
  have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  push_cast at diffExp
  nlinarith [mul_nonneg hd0Aux hL, mul_le_mul_of_nonneg_left hl2Aux (by linarith : (0 : ℝ) ≤ (d : ℝ) + 2)]
theorem finrankEqSum : NumFieldFinrankCond_201 := by
  intro F _ _ d hd
  obtain ⟨θ, h1, h2⟩ := intermediateFieldEqHouse_2 F
  rw [hd] at h2
  refine ⟨θ, ?_, ?_⟩
  · rw [← hd]
    exact (Field.primitive_element_iff_minpoly_natDegree_eq _ _).1 h1
  · have hA : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    unfold logDiscr_7
    exact logBound_408 d _ _ hA h2
end Arithmetic
end
end
/- P.M89042 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF NumberField
theorem powLePrimitiveElementConstant (d : ℕ) : 4 * ((d : ℝ) + 1) ^ 3 ≤ (primitiveElementConstant d : ℝ) := by
  unfold primitiveElementConstant
  push_cast
  have : 0 ≤ ((d : ℝ) + 1) ^ 3 := by positivity
  linarith
theorem addLePrimitiveElementConstant (d : ℕ) : 2 * ((d : ℝ) + 1) ≤ (primitiveElementConstant d : ℝ) := by
  unfold primitiveElementConstant
  push_cast
  have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h2 : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith
theorem logDiscrZeroLeOne : ArithCond_298 := by
  intro coeToRingHomAux_2 hMin hMulEqBy_2 hAnalyticAtLeMax F _ _ d hd
  have hX : 0 ≤ logDiscr_7 F := zero_le_one.trans (oneLeLogDiscr F)
  obtain ⟨θ, hdegAux, hθ⟩ := coeToRingHomAux_2 F d hd
  obtain ⟨f, hmonAux, hfd, oneLeExpExp, hind, coeffAux_64⟩ := hMin F d θ hd hdegAux hθ
  obtain ⟨Δ, hNeA, hrootsAux_8, hArithLeAdd, hcoord⟩ := hMulEqBy_2 F d θ f hd hmonAux hfd oneLeExpExp hind hθ
  choose c hc using hcoord
  have huniq : ∀ v w : Fin d → ℤ,
      ∑ a : Fin d, v a • θ ^ (a : ℕ) = ∑ a : Fin d, w a • θ ^ (a : ℕ) → v = w := by
    intro v w h
    have h0 : ∑ a : Fin d, (v - w) a • θ ^ (a : ℕ) = 0 := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self]
    funext a
    have := Fintype.linearIndependent_iff.1 hind (v - w) h0 a
    simpa [sub_eq_zero] using this
  have haddAux : ∀ x y : 𝓞 F, c (x + y) = c x + c y := by
    intro x y
    apply huniq
    rw [← hc (x + y)]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [← hc x, ← hc y, mul_add]
  let co : 𝓞 F →+ (Fin d → ℤ) := AddMonoidHom.mk' c haddAux
  have hcoAux : ∀ x, co x = c x := fun _ => rfl
  refine ⟨θ, f, Δ, co, ?_⟩
  exact
    { rank := hd
      monic := hmonAux
      hNatDegreeEqD := hfd
      root := oneLeExpExp
      indep := hind
      norm2 := hrootsAux_8
      ne := hNeA
      hPrimitiveElementConstantBound := le_trans hArithLeAdd (mul_le_mul_of_nonneg_right (powLePrimitiveElementConstant d) hX)
      hCoeffLePrimitiveElementConstant := coeffAux_64
      hθ := le_trans hθ (mul_le_mul_of_nonneg_right (addLePrimitiveElementConstant d) hX)
      coord := fun x => by rw [hcoAux]; exact hc x
      hLogBound_22 := fun x a => by
        rw [hcoAux]
        exact hAnalyticAtLeMax F d θ f Δ hd hmonAux hfd oneLeExpExp hind hθ hNeA hArithLeAdd x (c x) (hc x) a }
end Arithmetic
end
end
/- P.M37527 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace NormMulLeNormSumLeTheory
open NumberField Polynomial
theorem aevalEqCoeff_4 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : S) (d : ℕ) (r : R[X])
    (h : r.natDegree < d) : aeval x r = ∑ a : Fin d, r.coeff a • x ^ (a : ℕ) := by
  rw [aeval_eq_sum_range' h, Finset.sum_range]
variable {F : Type} [Field F] [NumberField F]
theorem exteriorPowerEqPowersetCard (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (r : ℤ[X]) (h : r.natDegree < d) (i : Fin d) : b.repr (aeval θ r) i = (r.coeff i : ℚ) := by
  have e : aeval θ r = ∑ a : Fin d, ((r.coeff a : ℤ) : ℚ) • b a := by
    rw [aevalEqCoeff_4 θ d r h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]
theorem rEqZero_5 (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (r : ℤ[X]) (h : r.natDegree < d) (h0 : aeval θ r = 0) : r = 0 := by
  ext i
  by_cases hi : i < d
  · have := exteriorPowerEqPowersetCard d θ b hb r h ⟨i, hi⟩
    rw [h0, map_zero] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    simpa using this.symm
  · simp only [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
theorem fDvdR (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (f : ℤ[X]) (hmonAux : f.Monic) (hdegAux : f.natDegree = d) (hd : 0 < d) (hf : aeval θ f = 0)
    (R : ℤ[X]) (h0 : aeval θ R = 0) : f ∣ R := by
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at hdegAux; omega
  rw [← modByMonic_eq_zero_iff_dvd hmonAux]
  refine rEqZero_5 d θ b hb _ (hdegAux ▸ natDegree_modByMonic_lt R hmonAux hf1) ?_
  have e : Polynomial.modByMonic R f + f * (R /ₘ f) = R := by simpa using modByMonic_add_div (p := R) (q := f)
  have : aeval θ R = aeval θ (Polynomial.modByMonic R f) + aeval θ f * aeval θ (R /ₘ f) := by
    conv_lhs => rw [← e]
    rw [map_add, map_mul]
  rw [hf, zero_mul, add_zero, h0] at this
  exact this.symm
theorem polynomialEq_6 (θ : 𝓞 F) (p : ℤ[X]) : ((aeval θ p : 𝓞 F) : F) = aeval (θ : F) p := by
  have := aeval_algebraMap_apply F θ p
  exact this.symm
theorem xEqY_64 {x y : 𝓞 F} (h : (x : F) = (y : F)) : x = y := RingOfIntegers.ext h
theorem linearIndependentGtPow_4 (d : ℕ) (θ : 𝓞 F) (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))) :
    LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
  have h1 : LinearIndependent ℤ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
    have := hind.map' ((algebraMap (𝓞 F) F).toIntAlgHom.toLinearMap)
      (LinearMap.ker_eq_bot.2 (fun x y h => xEqY_64 h))
    convert this using 1
    funext a
    simp
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).1 h1
theorem minpolyEqAeval (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (f : ℤ[X]) (hmonAux : f.Monic) (hdegAux : f.natDegree = d) (hf : aeval θ f = 0) :
    minpoly ℚ θ = f.map (algebraMap ℤ ℚ) := by
  have hint : IsIntegral ℚ θ := IsIntegral.of_finite ℚ θ
  have hm := minpoly.monic hint
  have hdvd : minpoly ℚ θ ∣ f.map (algebraMap ℤ ℚ) := minpoly.dvd ℚ θ (by rw [aeval_map_algebraMap]; exact hf)
  have hdm : (f.map (algebraMap ℤ ℚ)).natDegree = d := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hdegAux]
  refine (eq_of_monic_of_dvd_of_natDegree_le hm (hmonAux.map _) hdvd ?_).symm
  rw [hdm]
  by_contra hlt
  push_neg at hlt
  have e := aevalEqCoeff_4 θ d (minpoly ℚ θ) hlt
  rw [minpoly.aeval] at e
  have := (Fintype.linearIndependent_iff.1 hind) (fun a => (minpoly ℚ θ).coeff a) e.symm ⟨_, hlt⟩
  simp only at this
  have h1 : (minpoly ℚ θ).coeff (minpoly ℚ θ).natDegree = 1 := hm
  rw [h1] at this
  exact one_ne_zero this
theorem aevalEq_738 {S : Type} [CommRing S] [Algebra ℤ S] (θ : S) (f : ℤ[X]) (hf : aeval θ f = 0) (p : ℤ[X]) :
    aeval θ (Polynomial.modByMonic p f) = aeval θ p := by
  have e : Polynomial.modByMonic p f + f * (p /ₘ f) = p := by simpa using modByMonic_add_div (p := p) (q := f)
  conv_rhs => rw [← e]
  rw [map_add, map_mul, hf, zero_mul, add_zero]
def powerBasisAux_2 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hdpImpl : 0 < d) : PowerBasis ℚ F where
  gen := θ
  dim := d
  basis := haveI : Nonempty (Fin d) := ⟨⟨0, hdpImpl⟩⟩; basisOfLinearIndependentOfCardEqFinrank hind (by simp [hd])
  basis_eq_pow := by intro i; simp
theorem powerBasisEqPow_2 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hdpImpl : 0 < d) (a : Fin d) : (powerBasisAux_2 d θ hind hd hdpImpl).basis a = θ ^ (a : ℕ) :=
  (powerBasisAux_2 d θ hind hd hdpImpl).basis_eq_pow a
theorem discrEqFinrank (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hdpImpl : 0 < d) (f : ℤ[X]) (hmonAux : f.Monic) (hdegAux : f.natDegree = d) (hf : aeval θ f = 0) :
    Algebra.discr ℚ (powerBasisAux_2 d θ hind hd hdpImpl).basis =
      (-1) ^ (d * (d - 1) / 2) * Algebra.norm ℚ (aeval θ (derivative f)) := by
  rw [Algebra.discr_powerBasis_eq_norm, hd]
  have hg : (powerBasisAux_2 d θ hind hd hdpImpl).gen = θ := rfl
  rw [hg, minpolyEqAeval d θ hind f hmonAux hdegAux hf, derivative_map, aeval_map_algebraMap]
theorem mulEqSum_26 (d : ℕ) (θ : 𝓞 F) (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hdpImpl : 0 < d) (f : ℤ[X]) (hmonAux : f.Monic) (hdegAux : f.natDegree = d)
    (hf : aeval θ f = 0) (Δ : ℤ) (hΔ : (Δ : ℚ) = Algebra.discr ℚ (powerBasisAux_2 d (θ : F) hind hd hdpImpl).basis)
    (x : 𝓞 F) : ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) := by
  have hFMemIntermediateField : aeval (θ : F) f = 0 := by rw [← polynomialEq_6, hf]; rfl
  have hg : IsIntegral ℤ (powerBasisAux_2 d (θ : F) hind hd hdpImpl).gen := RingOfIntegers.isIntegral_coe θ
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hg (RingOfIntegers.isIntegral_coe x)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at hdegAux; omega
  have hlt : (Polynomial.modByMonic p f).natDegree < d := hdegAux ▸ natDegree_modByMonic_lt p hmonAux hf1
  refine ⟨fun a => (Polynomial.modByMonic p f).coeff a, ?_⟩
  rw [← aevalEqCoeff_4 θ d _ hlt]
  apply xEqY_64
  rw [polynomialEq_6, aevalEq_738 (θ : F) f hFMemIntermediateField p]
  have hp' : aeval (θ : F) p = Algebra.discr ℚ (powerBasisAux_2 d (θ : F) hind hd hdpImpl).basis • (x : F) := hp
  rw [hp', ← hΔ, Algebra.smul_def, map_intCast]
  simp
def matrixAux_744 (d : ℕ) (f : ℤ[X]) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => (Polynomial.modByMonic (derivative f * X ^ (j : ℕ)) f).coeff i
theorem norm2 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hdpImpl : 0 < d) (f : ℤ[X]) (hmonAux : f.Monic) (hdegAux : f.natDegree = d)
    (hf : aeval θ f = 0) :
    ∃ N : ℤ, (N : ℚ) = Algebra.norm ℚ (aeval θ (derivative f)) ∧
      ∃ A B : ℤ[X], A * f + B * derivative f = C N := by
  have hb := powerBasisEqPow_2 d θ hind hd hdpImpl
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at hdegAux; omega
  have hM : Algebra.leftMulMatrix (powerBasisAux_2 d θ hind hd hdpImpl).basis (aeval θ (derivative f)) =
      (matrixAux_744 d f).map (algebraMap ℤ ℚ) := by
    refine Matrix.ext fun i j => ?_
    show _ = algebraMap ℤ ℚ ((Polynomial.modByMonic (derivative f * X ^ (j : ℕ)) f).coeff i)
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb j]
    have e : aeval θ (derivative f) * θ ^ (j : ℕ) = aeval θ (Polynomial.modByMonic (derivative f * X ^ (j : ℕ)) f) := by
      rw [aevalEq_738 θ f hf, map_mul, map_pow, aeval_X]
    have hlt : (Polynomial.modByMonic (derivative f * X ^ (j : ℕ)) f).natDegree < d := by
      have := natDegree_modByMonic_lt (derivative f * X ^ (j : ℕ)) hmonAux hf1
      omega
    rw [e]
    refine (exteriorPowerEqPowersetCard d θ _ hb _ hlt i).trans ?_
    simp
  have hP : aeval (aeval θ (derivative f)) (matrixAux_744 d f).charpoly = 0 := by
    have h1 : aeval (Algebra.leftMulMatrix (powerBasisAux_2 d θ hind hd hdpImpl).basis (aeval θ (derivative f)))
        ((matrixAux_744 d f).charpoly.map (algebraMap ℤ ℚ)) = 0 := by
      rw [hM, ← Matrix.charpoly_map]
      exact Matrix.aeval_self_charpoly _
    rw [aeval_algHom_apply] at h1
    have h2 := Algebra.leftMulMatrix_injective (powerBasisAux_2 d θ hind hd hdpImpl).basis (h1.trans (map_zero _).symm)
    rwa [aeval_map_algebraMap] at h2
  have hdetAux : (((matrixAux_744 d f).det : ℤ) : ℚ) = Algebra.norm ℚ (aeval θ (derivative f)) := by
    rw [Algebra.norm_eq_matrix_det (powerBasisAux_2 d θ hind hd hdpImpl).basis, hM, ← RingHom.mapMatrix_apply]
    exact RingHom.map_det (algebraMap ℤ ℚ) (matrixAux_744 d f)
  have hLtAux_10 : (matrixAux_744 d f).det = (-1) ^ d * (matrixAux_744 d f).charpoly.coeff 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]
  have hR : aeval θ (derivative f * (divX (matrixAux_744 d f).charpoly).comp (derivative f) +
      C ((matrixAux_744 d f).charpoly.coeff 0)) = 0 := by
    have e := X_mul_divX_add (matrixAux_744 d f).charpoly
    have : aeval θ (derivative f * (divX (matrixAux_744 d f).charpoly).comp (derivative f) +
        C ((matrixAux_744 d f).charpoly.coeff 0)) = aeval (aeval θ (derivative f)) (matrixAux_744 d f).charpoly := by
      conv_rhs => rw [← e]
      simp only [map_add, map_mul, aeval_comp, aeval_X, aeval_C]
    rw [this, hP]
  obtain ⟨g, hg⟩ := fDvdR d θ _ hb f hmonAux hdegAux hdpImpl hf _ hR
  refine ⟨(matrixAux_744 d f).det, hdetAux, C ((-1) ^ d) * g, -(C ((-1) ^ d) * (divX (matrixAux_744 d f).charpoly).comp (derivative f)), ?_⟩
  rw [hLtAux_10, C_mul]
  linear_combination (-(C ((-1 : ℤ) ^ d))) * hg
theorem houseBound_3 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _
theorem houseNonneg (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _
theorem scaleRootsIffEval {α : Type} (s : Finset α) (g : α → F) : house (∑ a ∈ s, g a) ≤ ∑ a ∈ s, house (g a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _
theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp
theorem honeA : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this
theorem hpowA (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using honeA
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (houseBound_3 _ _).trans (mul_le_mul_of_nonneg_right ih (houseNonneg _))
theorem houseLePow_7 (d : ℕ) (θ : F) (f : ℤ[X]) (hdegAux : f.natDegree = d) (hdpImpl : 0 < d) (M : ℝ) (hM0Aux : 0 ≤ M)
    (hc : ∀ i, |(f.coeff i : ℝ)| ≤ M) (H : ℝ) (exp149 : 1 ≤ H) (hθ : house θ ≤ H) :
    house (aeval θ (derivative f)) ≤ d * ((M * d) * H ^ (d - 1)) := by
  have hlt : (derivative f).natDegree < d := by
    have := natDegree_derivative_lt (p := f) (by omega)
    omega
  rw [aevalEqCoeff_4 θ d _ hlt]
  refine (scaleRootsIffEval _ _).trans ?_
  have htermA : ∀ a : Fin d, house ((derivative f).coeff a • θ ^ (a : ℕ)) ≤ (M * d) * H ^ (d - 1) := by
    intro a
    rw [zsmul_eq_mul]
    refine (houseBound_3 _ _).trans ?_
    apply mul_le_mul _ _ (houseNonneg _) (by positivity)
    · refine (hint _).trans ?_
      rw [coeff_derivative]
      push_cast
      rw [abs_mul]
      have ha : |((a : ℕ) : ℝ) + 1| ≤ d := by
        rw [abs_of_nonneg (by positivity)]
        have : (a : ℕ) + 1 ≤ d := a.2
        exact_mod_cast this
      exact mul_le_mul (hc _) ha (abs_nonneg _) hM0Aux
    · refine (hpowA _ _).trans ?_
      calc house θ ^ (a : ℕ) ≤ H ^ (a : ℕ) := pow_le_pow_left₀ (houseNonneg _) hθ _
        _ ≤ H ^ (d - 1) := pow_le_pow_right₀ exp149 (by have := a.2; omega)
  calc ∑ a : Fin d, house ((derivative f).coeff a • θ ^ (a : ℕ)) ≤ ∑ a : Fin d, (M * d) * H ^ (d - 1) :=
        Finset.sum_le_sum fun a _ => htermA a
    _ = d * ((M * d) * H ^ (d - 1)) := by simp
theorem normLeHouse_2 (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom
theorem evalLeMax (d : ℕ) (θ : F) (hd : Module.finrank ℚ F = d) (f : ℤ[X])
    (hminAux : minpoly ℚ θ = f.map (algebraMap ℤ ℚ)) (i : ℕ) :
    |(f.coeff i : ℝ)| ≤ (max 1 (house θ)) ^ d * 2 ^ d := by
  have hc := NumberField.Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := θ)
    (fun φ => (NumberField.canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
  rw [hminAux, Polynomial.coeff_map, hd] at hc
  have e : ‖(algebraMap ℤ ℚ) (f.coeff i)‖ = |(f.coeff i : ℝ)| := by
    simp [Int.norm_eq_abs]
  rw [e, max_comm] at hc
  refine hc.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast Nat.choose_le_two_pow d (d / 2)
theorem powBoundAux_1618 (d : ℕ) (hdpImpl : 0 < d) (N : ℤ) (H X : ℝ) (exp149 : 1 ≤ H) (hX : 1 ≤ X)
    (hL : Real.log H ≤ 2 * ((d : ℝ) + 1) * X)
    (hN : |(N : ℝ)| ≤ ((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) :
    intHt N ≤ 4 * ((d : ℝ) + 1) ^ 3 * X := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hdpImpl
  have hd0Aux : (d : ℝ) ≠ 0 := by positivity
  have hH0 : H ≠ 0 := by positivity
  have hM0Aux : H ^ d * 2 ^ d ≠ 0 := mul_ne_zero (pow_ne_zero _ hH0) (by norm_num)
  have hMdImpl : H ^ d * 2 ^ d * (d : ℝ) ≠ 0 := mul_ne_zero hM0Aux hd0Aux
  have hP : H ^ (d - 1) ≠ 0 := pow_ne_zero _ hH0
  have hX1 : H ^ d * 2 ^ d * (d : ℝ) * H ^ (d - 1) ≠ 0 := mul_ne_zero hMdImpl hP
  have hB1 : (1 : ℝ) ≤ (d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1)) := by
    have e1 : (1 : ℝ) ≤ H ^ d := one_le_pow₀ exp149
    have e2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have e3A : (1 : ℝ) ≤ H ^ (d - 1) := one_le_pow₀ exp149
    have e4 : (1 : ℝ) ≤ H ^ d * 2 ^ d := one_le_mul_of_one_le_of_one_le e1 e2
    have e5 : (1 : ℝ) ≤ H ^ d * 2 ^ d * d := one_le_mul_of_one_le_of_one_le e4 hdR
    exact one_le_mul_of_one_le_of_one_le hdR (one_le_mul_of_one_le_of_one_le e5 e3A)
  unfold intHt
  have h1 : Real.log (max 1 |(N : ℝ)|) ≤ Real.log (((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) :=
    Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB1) hN)
  have h2 : Real.log (((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) =
      (d : ℝ) * (2 * Real.log d + d * Real.log 2 + ((d : ℝ) + ((d - 1 : ℕ) : ℝ)) * Real.log H) := by
    rw [Real.log_pow, Real.log_mul hd0Aux hX1, Real.log_mul hMdImpl hP, Real.log_mul hM0Aux hd0Aux,
      Real.log_mul (pow_ne_zero _ hH0) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hdpImpl]; simp
  rw [hc] at h2
  have hLdNonneg : Real.log d ≤ (d : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hl2Aux : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hL0Aux : 0 ≤ Real.log H := Real.log_nonneg exp149
  have a1 : (2 * (d : ℝ) - 1) * Real.log H ≤ (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1) * X) :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have a2 : (d : ℝ) * Real.log 2 ≤ d := mul_le_of_le_one_right (by positivity) hl2Aux
  have a3 : (d : ℝ) ≤ d * X := le_mul_of_one_le_right (by positivity) hX
  have i1A : 2 * Real.log d + d * Real.log 2 + ((d : ℝ) + ((d : ℝ) - 1)) * Real.log H ≤
      (3 * (d : ℝ) + (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1))) * X := by
    nlinarith
  have i2A := mul_le_mul_of_nonneg_left i1A (show (0 : ℝ) ≤ d by positivity)
  have i3A : (d : ℝ) * (3 * (d : ℝ) + (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1))) ≤ 4 * ((d : ℝ) + 1) ^ 3 := by
    nlinarith
  have i4A := mul_le_mul_of_nonneg_right i3A (show (0 : ℝ) ≤ X by linarith)
  rw [h2] at h1
  nlinarith
end NormMulLeNormSumLeTheory
open NormMulLeNormSumLeTheory Polynomial NumberField in
theorem mvPolyDistinct_2 : NumFieldPolyCond_10 := by
  intro F _ _ d θ f hd hmonAux hdegAux oneLeExpExp hind hH
  have hdpImpl : 0 < d := hd ▸ Module.finrank_pos
  have hAlgIndependentEqRestrict := linearIndependentGtPow_4 d θ hind
  have hFMemIntermediateField : aeval (θ : F) f = 0 := by rw [← polynomialEq_6, oneLeExpExp]; rfl
  have hminAux := minpolyEqAeval d (θ : F) hAlgIndependentEqRestrict f hmonAux hdegAux hFMemIntermediateField
  obtain ⟨N, hN, A, B, hAB⟩ := norm2 d (θ : F) hAlgIndependentEqRestrict hd hdpImpl f hmonAux hdegAux hFMemIntermediateField
  have indepAux_45 : N = Algebra.norm ℤ (aeval θ (derivative f)) := by
    have h1 := Algebra.coe_norm_int (aeval θ (derivative f))
    rw [polynomialEq_6, ← hN] at h1
    exact_mod_cast h1.symm
  have hs : ((-1 : ℤ) ^ (d * (d - 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hAevalEq_108 : |(((-1 : ℤ) ^ (d * (d - 1) / 2) : ℤ) : ℝ)| = 1 := by simp
  refine ⟨(-1) ^ (d * (d - 1) / 2) * N, ?_, ⟨C ((-1) ^ (d * (d - 1) / 2)) * A, C ((-1) ^ (d * (d - 1) / 2)) * B, ?_⟩, ?_, ?_⟩
  · refine mul_ne_zero hs ?_
    intro inlInr
    have hY : aeval (θ : F) (derivative f) = 0 := by
      have : Algebra.norm ℚ (aeval (θ : F) (derivative f)) = 0 := by rw [← hN, inlInr]; simp
      exact (Algebra.norm_eq_zero_iff).1 this
    have hlt : (derivative f).natDegree < d := by
      have := natDegree_derivative_lt (p := f) (by omega)
      omega
    have h0 := rEqZero_5 d (θ : F) _ (powerBasisEqPow_2 d (θ : F) hAlgIndependentEqRestrict hd hdpImpl) _ hlt hY
    have hc := congrArg (fun p : ℤ[X] => p.coeff (d - 1)) h0
    simp only [coeff_derivative, coeff_zero] at hc
    have e : d - 1 + 1 = d := by omega
    rw [e] at hc
    have hlead : f.coeff d = 1 := by rw [← hdegAux]; exact hmonAux
    rw [hlead, one_mul] at hc
    have : ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) := by push_cast [Nat.cast_sub hdpImpl]; ring
    rw [this] at hc
    omega
  · rw [C_mul, ← hAB]
    ring
  · have hX := oneLeLogDiscr F
    have exp149 : (1 : ℝ) ≤ max 1 (house (θ : F)) := le_max_left _ _
    have hc := evalLeMax d (θ : F) hd f hminAux
    have logMax_18 := houseLePow_7 d (θ : F) f hdegAux hdpImpl _ (by positivity) hc _ exp149 (le_max_right _ _)
    have hnorm := normLeHouse_2 (aeval θ (derivative f))
    rw [polynomialEq_6, hd, ← indepAux_45] at hnorm
    have hN' : |(N : ℝ)| ≤ ((d : ℝ) * ((max 1 (house (θ : F)) ^ d * 2 ^ d * d) * max 1 (house (θ : F)) ^ (d - 1))) ^ d :=
      hnorm.trans (pow_le_pow_left₀ (houseNonneg _) logMax_18 _)
    have hb := powBoundAux_1618 d hdpImpl N _ _ exp149 hX hH hN'
    have e : intHt ((-1) ^ (d * (d - 1) / 2) * N) = intHt N := by
      unfold intHt
      rw [Int.cast_mul, abs_mul, hAevalEq_108, one_mul]
    rw [e]
    exact hb
  · refine mulEqSum_26 d θ hAlgIndependentEqRestrict hd hdpImpl f hmonAux hdegAux oneLeExpExp _ ?_
    rw [discrEqFinrank d (θ : F) hAlgIndependentEqRestrict hd hdpImpl f hmonAux hdegAux hFMemIntermediateField, ← hN]
    push_cast
    ring
end Arithmetic
end
end
/- P.M54797 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace EmbeddingsMatrixDiscrIsIntegralTheory
open NumberField
theorem detLeCard_28 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A.det‖ ≤ (Fintype.card n : ℝ) ^ Fintype.card n * c ^ Fintype.card n := by
  rw [Matrix.det_apply']
  have perm11 : (Fintype.card (Equiv.Perm n) : ℝ) ≤ (Fintype.card n : ℝ) ^ Fintype.card n := by
    have h : Fintype.card (Equiv.Perm n) ≤ Fintype.card (n → n) :=
      Fintype.card_le_of_injective (fun σ : Equiv.Perm n => (σ : n → n)) DFunLike.coe_injective
    rw [Fintype.card_fun] at h
    exact_mod_cast h
  calc ‖∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i‖
      ≤ ∑ σ : Equiv.Perm n, ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm n, c ^ Fintype.card n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [norm_mul, norm_prod]
        have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hs, one_mul]
        calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : n, c := by
              gcongr with i
              exact hc _ _
          _ = c ^ Fintype.card n := by simp
    _ = (Fintype.card (Equiv.Perm n) : ℝ) * c ^ Fintype.card n := by simp
    _ ≤ (Fintype.card n : ℝ) ^ Fintype.card n * c ^ Fintype.card n :=
        mul_le_mul_of_nonneg_right perm11 (pow_nonneg hc0 _)
theorem normLeMulHeight {F : Type} [Field F] [NumberField F] (φ : F →ₐ[ℚ] ℂ) (y : F) : ‖φ y‖ ≤ house y := by
  unfold house
  have := norm_le_pi_norm (canonicalEmbedding F y) (φ : F →+* ℂ)
  simpa using this
theorem aevalEqMvPowerSeries {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : (x : F) = algebraMap (𝓞 F) F x := rfl
end EmbeddingsMatrixDiscrIsIntegralTheory
open NumberField
theorem logDiscrMax : NumFieldPolyCond_12 := by
  intro F _ _ d θ f Δ hd hmonAux hfd oneLeExpExp hind hθ hΔ hArithLeAdd x v hx a
  have hX1 : 1 ≤ logDiscr_7 F := oneLeLogDiscr F
  have : Nonempty (Fin d) := ⟨a⟩
  set H : ℝ := max 1 (house (θ : F)) with hH
  set X : ℝ := max 1 (house (x : F)) with hAlgEqEval
  have exp149 : 1 ≤ H := le_max_left _ _
  have hLeMaxLeftEq_20 : 1 ≤ X := le_max_left _ _
  have hZImpl : LinearIndependent ℤ (fun a : Fin d => ((θ : F) ^ (a : ℕ))) := by
    have h := hind.map' ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
      (LinearMap.ker_eq_bot.2 (FaithfulSMul.algebraMap_injective (𝓞 F) F))
    convert h using 1
    funext j
    simp
  have hQ : LinearIndependent ℚ (fun a : Fin d => ((θ : F) ^ (a : ℕ))) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 hZImpl
  let b : Module.Basis (Fin d) ℚ F := basisOfLinearIndependentOfCardEqFinrank hQ (by simp [hd])
  have hb : ∀ j, b j = (θ : F) ^ (j : ℕ) := fun j => by simp [b]
  have hcard : Fintype.card (Fin d) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, hd, Fintype.card_fin]
  let e : Fin d ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  let M : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => e i ((θ : F) ^ (j : ℕ))
  have hM : Algebra.embeddingsMatrixReindex ℚ ℂ b e = M.transpose := by
    ext i j
    simp [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, M, hb]
  have hdisc := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  rw [hM, Matrix.det_transpose] at hdisc
  have hint : IsIntegral ℤ (Algebra.discr ℚ b) := by
    refine Algebra.discr_isIntegral ℚ (fun j => ?_)
    rw [hb]
    exact (RingOfIntegers.isIntegral_coe θ).pow _
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hn0Aux : n ≠ 0 := by
    rintro rfl
    apply Algebra.discr_not_zero_of_basis ℚ b
    rw [← hn]
    simp
  have hdetAux : 1 ≤ ‖M.det‖ := by
    have h2 : ‖M.det‖ ^ 2 = |(n : ℝ)| := by
      rw [← norm_pow, ← hdisc, ← hn]
      simp
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0Aux
    nlinarith [norm_nonneg M.det]
  have hEval6 : ∀ i, (Δ : ℂ) * e i (x : F) = ∑ j, M i j * (v j : ℂ) := by
    intro i
    have h := congrArg (fun y : 𝓞 F => e i (algebraMap (𝓞 F) F y)) hx
    simp only [map_mul, map_intCast, map_sum, zsmul_eq_mul, map_pow] at h
    rw [EmbeddingsMatrixDiscrIsIntegralTheory.aevalEqMvPowerSeries x, h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [M, mul_comm]
  have periodPair : M.mulVec (fun j => (v j : ℂ)) = fun i => (Δ : ℂ) * e i (x : F) := by
    funext i
    rw [hEval6 i]
    rfl
  have hcrAux : M.det • (fun j => (v j : ℂ)) = M.adjugate.mulVec (fun i => (Δ : ℂ) * e i (x : F)) := by
    rw [← periodPair, Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    simp [Matrix.smul_mulVec]
  have hca : M.det * (v a : ℂ) = ∑ i, M.adjugate a i * ((Δ : ℂ) * e i (x : F)) := by
    have h := congrFun hcrAux a
    simpa [Matrix.mulVec, dotProduct] using h
  have realAux_46 : 0 < H := lt_of_lt_of_le one_pos exp149
  have hXPos : 0 < X := lt_of_lt_of_le one_pos hLeMaxLeftEq_20
  have hNormLeX : ∀ i j, ‖M i j‖ ≤ H ^ d := by
    intro i j
    simp only [M, Matrix.of_apply, map_pow, norm_pow]
    calc ‖e i (θ : F)‖ ^ (j : ℕ) ≤ H ^ (j : ℕ) :=
          pow_le_pow_left₀ (norm_nonneg _) ((EmbeddingsMatrixDiscrIsIntegralTheory.normLeMulHeight (e i) _).trans (le_max_right _ _)) _
      _ ≤ H ^ d := pow_le_pow_right₀ exp149 (le_of_lt j.isLt)
  have hadj : ∀ i, ‖M.adjugate a i‖ ≤ (d : ℝ) ^ d * (H ^ d) ^ d := by
    intro i
    rw [Matrix.adjugate_apply]
    have hc : ∀ k l, ‖M.updateRow i (Pi.single a 1) k l‖ ≤ H ^ d := by
      intro k l
      by_cases hk : k = i
      · subst hk
        rw [Matrix.updateRow_self]
        have h1 : ‖(Pi.single a (1 : ℂ) : Fin d → ℂ) l‖ ≤ 1 := by
          by_cases hl : l = a
          · subst hl
            simp
          · simp [hl]
        exact h1.trans (one_le_pow₀ exp149)
      · rw [Matrix.updateRow_ne hk]
        exact hNormLeX k l
    have h := EmbeddingsMatrixDiscrIsIntegralTheory.detLeCard_28 _ (H ^ d) (le_of_lt (pow_pos realAux_46 _)) hc
    simpa [Fintype.card_fin] using h
  have hw : ∀ i, ‖(Δ : ℂ) * e i (x : F)‖ ≤ max 1 |(Δ : ℝ)| * X := by
    intro i
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul (le_max_right _ _) ((EmbeddingsMatrixDiscrIsIntegralTheory.normLeMulHeight (e i) _).trans (le_max_right _ _))
      (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _))
  have hbound : |(v a : ℝ)| ≤ (d : ℝ) * ((d : ℝ) ^ d * (H ^ d) ^ d) * (max 1 |(Δ : ℝ)| * X) := by
    have h1 : ‖M.det * (v a : ℂ)‖ ≤ (d : ℝ) * ((d : ℝ) ^ d * (H ^ d) ^ d) * (max 1 |(Δ : ℝ)| * X) := by
      rw [hca]
      calc ‖∑ i, M.adjugate a i * ((Δ : ℂ) * e i (x : F))‖
          ≤ ∑ i, ‖M.adjugate a i * ((Δ : ℂ) * e i (x : F))‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin d, ((d : ℝ) ^ d * (H ^ d) ^ d) * (max 1 |(Δ : ℝ)| * X) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul]
            exact mul_le_mul (hadj i) (hw i) (norm_nonneg _) (le_trans (norm_nonneg _) (hadj i))
        _ = (d : ℝ) * ((d : ℝ) ^ d * (H ^ d) ^ d) * (max 1 |(Δ : ℝ)| * X) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    rw [norm_mul, Complex.norm_intCast] at h1
    have h2 : |(v a : ℝ)| ≤ ‖M.det‖ * |(v a : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hdetAux
    linarith
  have hd1Aux : (1 : ℝ) ≤ d := by
    have : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact a.elim0)
    exact_mod_cast this
  have hDPos : (0 : ℝ) < d := lt_of_lt_of_le one_pos hd1Aux
  have hCPos : (0 : ℝ) < max 1 |(Δ : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hBLtP : (0 : ℝ) < (d : ℝ) ^ d := pow_pos hDPos _
  have hHp : (0 : ℝ) < (H ^ d) ^ d := pow_pos (pow_pos realAux_46 _) _
  have hR1 : (1 : ℝ) ≤ (d : ℝ) ^ d * (H ^ d) ^ d :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1Aux) (one_le_pow₀ (one_le_pow₀ exp149))
  have hmax : max 1 |(v a : ℝ)| ≤ (d : ℝ) * ((d : ℝ) ^ d * (H ^ d) ^ d) * (max 1 |(Δ : ℝ)| * X) :=
    max_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1Aux hR1)
      (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hLeMaxLeftEq_20)) hbound
  have hL : Real.log (max 1 |(v a : ℝ)|) ≤ Real.log (d : ℝ) + ((d : ℝ) * Real.log d + (d : ℝ) * ((d : ℝ) * Real.log H))
      + (Real.log (max 1 |(Δ : ℝ)|) + Real.log X) := by
    have h := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    rw [Real.log_mul (mul_ne_zero hDPos.ne' (mul_ne_zero hBLtP.ne' hHp.ne')) (mul_ne_zero hCPos.ne' hXPos.ne'),
      Real.log_mul hDPos.ne' (mul_ne_zero hBLtP.ne' hHp.ne'), Real.log_mul hBLtP.ne' hHp.ne',
      Real.log_mul hCPos.ne' hXPos.ne'] at h
    simp only [Real.log_pow] at h
    exact h
  have hLogEqBy : Real.log (d : ℝ) ≤ d := by
    have := Real.log_le_sub_one_of_pos hDPos
    linarith
  have hLogEqLogNonneg_19 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1Aux
  have logDiscr_22 : Real.log H ≤ 2 * ((d : ℝ) + 1) * logDiscr_7 F := hθ
  have hLogEq_185 : Real.log (max 1 |(Δ : ℝ)|) ≤ 4 * ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := hArithLeAdd
  have hc : (primitiveElementConstant d : ℝ) = 16 * ((d : ℝ) + 1) ^ 3 := by
    unfold primitiveElementConstant
    push_cast
    ring
  have hd0Aux : (0 : ℝ) ≤ d := le_of_lt hDPos
  have t1 : (d : ℝ) * Real.log d ≤ (d : ℝ) * d := mul_le_mul_of_nonneg_left hLogEqBy hd0Aux
  have t2 : (d : ℝ) * ((d : ℝ) * Real.log H) ≤ (d : ℝ) * ((d : ℝ) * (2 * ((d : ℝ) + 1) * logDiscr_7 F)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left logDiscr_22 hd0Aux) hd0Aux
  have t3A : (d : ℝ) + (d : ℝ) * d ≤ ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := by
    have h1 : (d : ℝ) + (d : ℝ) * d ≤ ((d : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg (d : ℝ)]
    have h2 : ((d : ℝ) + 1) ^ 3 ≤ ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := le_mul_of_one_le_right (by positivity) hX1
    linarith
  have univPiFinset : (d : ℝ) * ((d : ℝ) * (2 * ((d : ℝ) + 1) * logDiscr_7 F)) ≤ 2 * ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := by
    have h1 : (d : ℝ) * d ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : (0 : ℝ) ≤ 2 * ((d : ℝ) + 1) * logDiscr_7 F := mul_nonneg (by positivity) (by linarith)
    calc (d : ℝ) * ((d : ℝ) * (2 * ((d : ℝ) + 1) * logDiscr_7 F)) = ((d : ℝ) * d) * (2 * ((d : ℝ) + 1) * logDiscr_7 F) := by ring
      _ ≤ ((d : ℝ) + 1) ^ 2 * (2 * ((d : ℝ) + 1) * logDiscr_7 F) := mul_le_mul_of_nonneg_right h1 h2
      _ = 2 * ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := by ring
  show Real.log (max 1 |(v a : ℝ)|) ≤ Real.log X + (primitiveElementConstant d : ℝ) * logDiscr_7 F
  rw [hc]
  have ltOfLeOfNeSubAddCancel : 0 ≤ ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := mul_nonneg (by positivity) (by linarith)
  linarith
end Arithmetic
end
end
/- P.M26455 -/
section
noncomputable section
namespace Arithmetic
open NumberField
theorem logLePrimitiveElementConstant (d : ℕ) (X L : ℝ) (hX : 1 ≤ X) (hL : L ≤ 2 * (d + 1) * X) :
    (d : ℝ) * (Real.log 2 + L) ≤ ((primitiveElementConstant d : ℕ) : ℝ) * X := by
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hc : ((primitiveElementConstant d : ℕ) : ℝ) = 16 * ((d : ℝ) + 1) ^ 3 := by unfold primitiveElementConstant; push_cast; ring
  rw [hc]
  have e1 : (d : ℝ) * (Real.log 2 + L) ≤ (d : ℝ) * (X + 2 * (d + 1) * X) := by
    apply mul_le_mul_of_nonneg_left _ hd; linarith
  have e2 : (d : ℝ) * (X + 2 * (d + 1) * X) = ((d : ℝ) * (1 + 2 * (d + 1))) * X := by ring
  have e3A : (d : ℝ) * (1 + 2 * (d + 1)) ≤ 16 * ((d : ℝ) + 1) ^ 3 := by nlinarith
  have e4 : ((d : ℝ) * (1 + 2 * (d + 1))) * X ≤ 16 * ((d : ℝ) + 1) ^ 3 * X :=
    mul_le_mul_of_nonneg_right e3A (by linarith)
  linarith
theorem logBound_616 (c : ℤ) (d : ℕ) (H : ℝ) (hH : 1 ≤ H) (hc : |(c : ℝ)| ≤ H ^ d * 2 ^ d) :
    intHt c ≤ (d : ℝ) * (Real.log 2 + Real.log H) := by
  unfold intHt
  have hpos : (0 : ℝ) < 2 * H := by linarith
  have hgeAux : (1 : ℝ) ≤ (2 * H) ^ d := one_le_pow₀ (by linarith)
  have hm : max 1 |(c : ℝ)| ≤ (2 * H) ^ d := by
    rw [mul_pow]; apply max_le _ (by linarith)
    linarith [show (1:ℝ) ≤ 2 ^ d * H ^ d from by rw [← mul_pow]; exact hgeAux]
  calc Real.log (max 1 |(c : ℝ)|) ≤ Real.log ((2 * H) ^ d) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hm
    _ = (d : ℝ) * (Real.log 2 + Real.log H) := by
        rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)]
theorem isIntegralRingOfIntegers : NumFieldFinrankCond_205 := by
  intro F _ _ d θ hd hdegAux hH
  have hint : IsIntegral ℤ (θ : F) := RingOfIntegers.isIntegral_coe θ
  have hmapAux : minpoly ℚ (θ : F) = (minpoly ℤ (θ : F)).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hMinpolyEq_11 : (minpoly ℤ (θ : F)).natDegree = d := by
    rw [← hdegAux, hmapAux, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)]
  refine ⟨minpoly ℤ (θ : F), minpoly.monic hint, hMinpolyEq_11, ?_, ?_, ?_⟩
  · rw [RingOfIntegers.minpoly_coe]; exact minpoly.aeval ℤ θ
  · have h1 := linearIndependent_pow (K := ℚ) (θ : F)
    rw [hdegAux] at h1
    have h2 : LinearIndependent ℤ (fun a : Fin d => (θ : F) ^ (a : ℕ)) :=
      (LinearIndependent.iff_fractionRing ℤ ℚ).2 h1
    refine LinearIndependent.of_comp ((algebraMap (𝓞 F) F).toAddMonoidHom.toIntLinearMap) ?_
    convert h2 using 1
    funext a
    simp
  · intro i
    have hc := NumberField.Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := (θ : F))
      (fun φ => (NumberField.canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
    rw [hmapAux, Polynomial.coeff_map, hd] at hc
    have hc' : |((minpoly ℤ (θ : F)).coeff i : ℝ)| ≤ (max 1 (house (θ : F))) ^ d * 2 ^ d := by
      have e : ‖(algebraMap ℤ ℚ) ((minpoly ℤ (θ : F)).coeff i)‖ = |((minpoly ℤ (θ : F)).coeff i : ℝ)| := by
        simp [Int.norm_eq_abs]
      rw [e, max_comm] at hc
      refine hc.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast Nat.choose_le_two_pow d (d / 2)
    have exp149 : (1 : ℝ) ≤ max 1 (house (θ : F)) := le_max_left _ _
    exact (logBound_616 _ d _ exp149 hc').trans
      (logLePrimitiveElementConstant d (logDiscr_7 F) _ (oneLeLogDiscr F) hH)
end Arithmetic
end
end
/- P.M37816 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData}
theorem filterLeMul_4 (l l' : SubMatrixWordWordData A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    (Fintype.card (Fin (l.m J) ⊕ Fin (l'.m J)) : ℝ) ^ 3 ≤ c * σ.u J := by
  obtain ⟨c, hc⟩ := l.rank
  obtain ⟨c', hc'⟩ := l'.rank
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (l.m J)) (Nat.cast_nonneg (l'.m J)) 3
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  norm_num at this
  linarith
theorem existsFilterMatrix_2 (l l' : SubMatrixWordWordData A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLog2 (Matrix.fromCols (l.t J) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l.norm
  obtain ⟨c', hc'⟩ := l'.norm
  refine ⟨max c c', ?_⟩
  filter_upwards [hc, hc', σ.atTopA] with J h h' pos k i
  cases i with
  | inl i => exact (h k i).trans (by gcongr; exact le_max_left _ _)
  | inr i => exact (h' k i).trans (by gcongr; exact le_max_right _ _)
theorem existsFilterMatrix_3 (l l' : SubMatrixWordWordData A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLog2 (Matrix.fromCols (0 : Matrix Unit (Fin (l.m J)) ℚ) (l'.t J)) (Real.exp (c * σ.u J)) := by
  refine l'.norm.imp fun c hc => hc.mono fun J h k i => ?_
  cases i with
  | inl i => simpa using (Real.exp_pos _).le
  | inr i => exact h k i
def xGtCols (l l' : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  srMap (fun J => dirSp (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J => smsSubmodules (l.word J) (l'.word J)) (filterLeMul_4 l l') (existsFilterMatrix_2 l l')
def subAux_158 (l l' : SubMatrixWordWordData A σ) (J : ℕ) : A.M.Sub (Fin (l.m J) ⊕ Fin (l'.m J)) :=
  dirSp (l.S J) (l'.S J) ⊓ SMS.Sub.comap (Matrix.fromCols (l.t J) (l'.t J)) ⊥
theorem inlIff_5 {l l' : SubMatrixWordWordData A σ} {J : ℕ} {x} : x ∈ (subAux_158 l l' J).1 ↔
    (x ∘ .inl ∈ (l.S J).1 ∧ x ∘ .inr ∈ (l'.S J).1) ∧
      APF.arAct A.M.W (l.t J) (x ∘ .inl) + APF.arAct A.M.W (l'.t J) (x ∘ .inr) = 0 := by
  rw [subAux_158, SMS.Sub.iffIff, SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct6]
  rfl
theorem wordAux_5 (l l' : SubMatrixWordWordData A σ) (J : ℕ) : A.StepGen (subAux_158 l l' J) :=
  smsInf (smsSubmodules (l.word J) (l'.word J)) (comapSmSub _ sub21)
def cellLeExp (l l' : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  srMap (subAux_158 l l') (fun J => Matrix.fromCols 0 (l'.t J)) (wordAux_5 l l') (filterLeMul_4 l l') (existsFilterMatrix_3 l l')
theorem lBound_4 (l l' : SubMatrixWordWordData A σ) : l ≤ xGtCols l l' :=
  belowIff_7.2 ⟨_, (selGt fun _ => id).matrixGt_20 matrixGt_11, .of_forall fun J x hx => by
    rw [arEqElim, arAct7, arEqZero, arAct6]
    exact ⟨⟨hx, (l'.S J).1.zero_mem⟩, by simp [← Pi.zero_def]⟩⟩
theorem belowIffMatrixGtLe (l l' : SubMatrixWordWordData A σ) : l' ≤ xGtCols l l' :=
  belowIff_7.2 ⟨_, matrixGt_11.matrixGt_20 (selGt fun _ => id), .of_forall fun J x hx => by
    rw [arEqElim, arAct7, arEqZero, arAct6]
    exact ⟨⟨(l.S J).1.zero_mem, hx⟩, by simp [← Pi.zero_def]⟩⟩
theorem lBound_13 (l l' : SubMatrixWordWordData A σ) : cellLeExp l l' ≤ l :=
  belowIff_3.2 ⟨_, (selGt fun _ => .inl).exAlgClos, .of_forall fun J x hx => by
    rw [arAct11, arAct7, arAct6, arEqZero, zero_add, map_neg]
    exact ⟨(l.S J).1.neg_mem (inlIff_5.1 hx).1.1, eq_neg_of_add_eq_zero_right (inlIff_5.1 hx).2⟩⟩
theorem belowIffSelGtLe (l l' : SubMatrixWordWordData A σ) : cellLeExp l l' ≤ l' :=
  belowIff_3.2 ⟨_, selGt fun _ => .inr, .of_forall fun J x hx => by
    rw [arAct7, arAct6, arEqZero, zero_add]
    exact ⟨(inlIff_5.1 hx).1.2, rfl⟩⟩
theorem WordCond.mono {l l' : SubMatrixWordWordData A σ} (h : l.WordCond) (le : l ≤ l') : l'.WordCond :=
  h.imp fun _ hφ => hφ.trans le
theorem negZeroLBound : (o : SubMatrixWordWordData A σ).WordCond := ⟨0, by rw [neg_zero]; exact lBd o⟩
theorem lBoundSubNonnegLe (l : SubMatrixWordWordData A σ) {ϑ sumSubtypeAddSumSubtype : ℝ} (h : ϑ ≤ sumSubtypeAddSumSubtype) : mvPPoly2 ϑ l ≤ mvPPoly2 sumSubtypeAddSumSubtype l :=
  (lBd2 (sumSubtypeAddSumSubtype - ϑ) (sub_nonneg.2 h) _).trans (by simpa using (addBd27 ϑ (sumSubtypeAddSumSubtype - ϑ) l).1)
theorem WordCond.cellLeExp {l l' : SubMatrixWordWordData A σ} (h : l.WordCond) (h' : l'.WordCond) : (cellLeExp l l').WordCond := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨g, hg, e⟩ := belowIff.1 ((lBoundSubNonnegLe o (neg_le_neg (le_max_left φ φ'))).trans hφ)
  obtain ⟨g', hg', e'⟩ := belowIff.1 ((lBoundSubNonnegLe o (neg_le_neg (le_max_right φ φ'))).trans hφ')
  refine ⟨max φ φ', belowIff_2.2 ⟨_, hg.exAlgClos.matrixGt_20 hg', ?_⟩⟩
  filter_upwards [e, e'] with J e e' x hx
  rw [arEqElim, arAct11, inlIff_5, arAct6, arEqZero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
    map_neg, ← (e x hx).2, ← (e' x hx).2]
  exact ⟨⟨⟨(l.S J).1.neg_mem (e x hx).1, (e' x hx).1⟩, neg_add_cancel _⟩, (e' x hx).2⟩
theorem submodSystemEqMatrix_3 (d : ArakDeg A) {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.StepGen S) (hS' : A.StepGen S') {t : Matrix Unit ι ℚ} (t' : Matrix Unit ι' ℚ)
    (ht : (S.map t : A.M.Sub Unit) = ⊤) :
    d.ratDefect (dirSp S S' ⊓ SMS.Sub.comap (Matrix.fromCols t t') ⊥) (Matrix.fromCols 0 t') =
      d.ratDefect S t + d.ratDefect S' t' - d.ratDefect (dirSp S S') (Matrix.fromCols t t') := by
  classical
  set K : A.M.Sub (ι ⊕ ι') := dirSp S S' ⊓ SMS.Sub.comap (Matrix.fromCols t t') ⊥ with hK
  set pr : Matrix ι' (ι ⊕ ι') ℚ := Matrix.fromCols 0 1 with hpr
  have arithmeticActionEq_36 : ∀ x, APF.arAct A.M.W pr x = fun k => x (.inr k) := fun x => by
    rw [arAct6, arEqZero, arEqEval, zero_add]
  have wK : A.StepGen K := smsInf (smsSubmodules hS hS') (comapSmSub _ sub21)
  have mul : t' * pr = Matrix.fromCols 0 t' := by simp [hpr, Matrix.mul_fromCols]
  have gEqInl : (K.map pr : A.M.Sub ι') = S' := by
    refine SMS.Sub.ext fun y => ⟨fun ⟨x, hx, e⟩ => ?_, fun hy => ?_⟩
    · rw [← e, arithmeticActionEq_36]
      exact hx.1.2
    · obtain ⟨x, hx, e⟩ : -APF.arAct A.M.W t' y ∈ (S.map t).1 := ht ▸ SMS.Sub.xMemSub _
      refine ⟨Sum.elim x y, ⟨⟨hx, hy⟩, SMS.Sub.sysActIff.2 (SMS.Sub.subIff3.2 ?_)⟩, arithmeticActionEq_36 _⟩
      rw [arAct6]
      exact add_eq_zero_iff_eq_neg.2 e
  have ker : K ⊓ SMS.Sub.comap (t' * pr) ⊥ = dirSp (S ⊓ SMS.Sub.comap t ⊥) (S' ⊓ SMS.Sub.comap t' ⊥) := by
    refine SMS.Sub.ext fun x => ?_
    simp only [hK, SMS.Sub.iffIff, SMS.Sub.dirIffInl, SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct6, arActE, arithmeticActionEq_36]
    exact ⟨fun ⟨⟨h, e⟩, e'⟩ => ⟨⟨h.1, by simpa [e'] using e⟩, h.2, e'⟩,
      fun ⟨h, h'⟩ => ⟨⟨⟨h.1, h'.1⟩, by rw [h.2, h'.2, add_zero]⟩, h'.2⟩⟩
  have zero : ∀ {X : A.M.Sub ι} {X' : A.M.Sub ι'}, A.StepGen X → A.StepGen X' → d.ratDefect (dirSp X X') pr = 0 := by
    intro X X' hX hX'
    have := d.matEqSubmSys hX hX' (0 : Matrix Unit ι ℚ) 0 (by simp)
    rw [Matrix.fromCols_zero, d.valEqZero62 hX (by simp), d.valEqZero62 (smsSubmodules hX hX') (by simp),
      SMS.Sub.comapEqTop, inf_top_eq] at this
    linarith
  have h₁ := d.matEqSubmSys hS hS' t t' (ht ▸ le_top)
  have h₂ := d.smsEqSub2 wK t' pr
  rw [ker, zero (smsInf hS (comapSmSub _ sub21)) (smsInf hS' (comapSmSub _ sub21)), gEqInl, mul] at h₂
  linarith
variable {d : ArakDeg A} (R : (liEqInl d σ).Real)
theorem supLeMonoEq (l l' : SubMatrixWordWordData A σ) : R.U (xGtCols l l') = R.U l ⊔ R.U l' := by
  have le : R.U l ⊔ R.U l' ≤ R.U (xGtCols l l') := sup_le (R.mono (lBound_4 l l')) (R.mono (belowIffMatrixGtLe l l'))
  have mem := (R.C.C Unit).supClosed (R.mem l) (R.mem l')
  refine le_antisymm (CSys.sBd (R.mem _) mem fun φ => ?_) le
  refine le_sup_left.trans (ge_of_eq (b := R.C.subA φ (R.U (xGtCols l l'))) ?_)
  have intE : _ = R.C.toLatSys.logIdx (R.C.subA φ (R.U (xGtCols l l'))) :=
    tendsto_nhds_unique (tendstoGtMatrix_11 R φ l l') (tendstoGtMatrix_6 R φ)
  exact congrArg Subtype.val (RLat.aEqB3 (L := R.C.L Unit)
    (a := ⟨_, R.C.sup_scale_mem_L φ _ mem⟩) (b := ⟨_, R.C.sup_scale_mem_L φ _ (R.mem _)⟩) (sup_le_sup_right le _) intE.ge)
theorem leInfMonoEq {l l' : SubMatrixWordWordData A σ} (h : l.WordCond) (h' : l'.WordCond) : R.U (cellLeExp l l') = R.U l ⊓ R.U l' := by
  have le : R.U (cellLeExp l l') ≤ R.U l ⊓ R.U l' := le_inf (R.mono (lBound_13 l l')) (R.mono (belowIffSelGtLe l l'))
  obtain ⟨mem, -, lim⟩ := h.U R
  obtain ⟨mem', -, lim'⟩ := h'.U R
  obtain ⟨-, -, hMonoLBound⟩ := (h.mono (lBound_4 l l')).U R
  obtain ⟨hWord_4, -, colEqInl⟩ := (h.cellLeExp h').U R
  have intE := tendsto_nhds_unique colEqInl (((lim.add lim').sub hMonoLBound).congr' ?_)
  · have cNePow := LatSys.add78 (⟨_, mem⟩ : R.C.L Unit) ⟨_, mem'⟩
    rw [supLeMonoEq] at intE
    refine congrArg Subtype.val (RLat.aEqB3 (L := R.C.L Unit)
      (a := ⟨_, hWord_4⟩) (b := ⟨_, mem⟩ ⊓ ⟨_, mem'⟩) le ?_)
    exact (eq_sub_of_add_eq' cNePow).le.trans intE.ge
  · filter_upwards [h.subEqTop_9] with J hJA
    rw [cellLeExp, xGtCols, equivFinEquivEq, equivFinEquivEq, subAux_158, submodSystemEqMatrix_3 d (l.word J) (l'.word J) _ hJA, sub_div, add_div]
theorem monoActLe (g : ℕ → renamingGroup MAI) {l l' : SubMatrixWordWordData A σ} (h : l ≤ l') : valStrictBd g l ≤ valStrictBd g l' := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k, hk, e.mono fun J hJA => ⟨?_, ?_⟩⟩
  · exact ((A.act.hom (g J)).app_map _ _).ge.trans ((A.act.hom (g J)).mono hJA.1)
  · refine ((A.act.hom (g J)).mono hJA.2).trans_eq ?_
    rw [SMS.Hom.app_comap, SMS.Hom.appEqBot]
    rfl
theorem actEq_7 (g : ℕ → renamingGroup MAI) {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) :
    (valStrictBd g (midFldGt S h) : SubMatrixWordWordData A σ) = midFldGt (fun J => (A.act.hom (g J)).app Unit (S J)) fun J => actApp _ (h J) := by
  simp only [valStrictBd, midFldGt, srMap]
  congr
  exact funext fun J => (A.act.hom (g J)).app_map _ _
theorem oEq (g : ℕ → renamingGroup MAI) : (valStrictBd g o : SubMatrixWordWordData A σ) = o := by
  rw [o, actEq_7]
  simp only [SMS.Hom.appEqTop]
end SubMatrixWordWordData
end APF
end
end
/- P.M06998 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
theorem oneBound_193 (u : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) : expAux_19 u (-φ) ≤ 1 := by
  unfold expAux_19
  split_ifs with h
  · simp [le_antisymm (neg_nonneg.1 h) hφ]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_ceil_iff.2 (Real.exp_pos _))
theorem UltrafilterFilterAtTopExpNonnegData.tendstoGt_6 (σ : UltrafilterFilterAtTopExpNonnegData) (c : ℝ) : Tendsto (fun J => c / σ.u J) σ.𝒰 (𝓝 0) :=
  σ.tendstoGtHyperfilter.const_div_atTop c
theorem UltrafilterFilterAtTopExpNonnegData.tendstoGt_31 (σ : UltrafilterFilterAtTopExpNonnegData) {f g : ℕ → ℝ} {a c : ℝ}
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a)) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J - g J| ≤ c) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a) := by
  refine hg.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (σ.tendstoGt_6 c))
  filter_upwards [h, σ.atTopA] with J hJA pos
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos pos, abs_sub_comm]
  gcongr
theorem UltrafilterFilterAtTopExpNonnegData.tendstoGtLog_10 (σ : UltrafilterFilterAtTopExpNonnegData) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (expAux_19 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine σ.tendstoGt_31 (g := fun J => ϑ * σ.u J) (tendsto_const_nhds.congr' ?_)
    (σ.atTopA.mono fun J hJA => logBound_154 hJA.le ϑ)
  filter_upwards [σ.atTopA] with J hJA using (mul_div_cancel_right₀ _ hJA.ne').symm
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData}
theorem subMatrix_3 (d : ArakDeg A) {S : A.M.Sub Unit} (hS : A.StepGen S) {n : ℚ} (h₀ : 0 < n) (h₁ : n ≤ 1) :
    |d.ratDefect (dirSp S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) -
      (1 - FMS.rank S) * Real.log n| ≤ 3 * lamBinEnt 3 := by
  have unit : IsUnit n := h₀.ne'.isUnit
  have intE : ∀ {U : A.M.Sub Unit}, A.StepGen U → d.ratDefect U (n • (1 : Matrix Unit Unit ℚ)) = FMS.rank U * Real.log n :=
    fun hU => by rw [d.add31 hU _ h₀.ne', d.matEqZero11 hU, SMS.Sub.matEqS, zero_add, ← Rat.cast_abs, abs_of_pos h₀]
  have swap : d.ratDefect (dirSp S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) =
      d.ratDefect (dirSp (⊤ : A.M.Sub Unit) S) (Matrix.fromCols (n • (1 : Matrix Unit Unit ℚ)) ((1 : ℚ) • 1)) :=
    submodSystemSubEq d (Equiv.sumComm _ _) (smsSubmodules sub24 hS) (fun _ => and_comm) (by rintro _ (_ | _) <;> simp)
  have key := d.matLeCard2 (t := n • (1 : Matrix Unit Unit ℚ)) sub24
    (by rw [SMS.Sub.smulSmulEq unit, SMS.Sub.matEqS]) hS one_pos
    (fun _ _ => by
      simpa [abs_of_pos (show (0 : ℝ) < n by exact_mod_cast h₀)] using (show (n : ℝ) ≤ 1 by exact_mod_cast h₁))
  rw [ArakDeg.suppGtLog, top_inf_eq, SMS.Sub.comapSm6 unit, SMS.Sub.comapIffVal4, intE hS, intE sub24,
    ← swap] at key
  have mass : FMS.rank (⊤ : A.M.Sub Unit) = 1 := A.mass
  refine (congrArg abs ?_).trans_le key
  simp only [mass, Rat.cast_one, Real.log_one]
  ring
theorem selOfForallLe {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) (h' : ∀ J, A.StepGen (S' J))
    (le : ∀ J, S J ≤ S' J) : (midFldGt S h : SubMatrixWordWordData A σ) ≤ midFldGt S' h' :=
  belowIff_4.2 ⟨fun _ => selA ℚ id, selGt _, .of_forall fun J x hx => by
    rw [arAct7]
    exact ⟨le J hx, rfl⟩⟩
theorem oBound {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) : (midFldGt S h : SubMatrixWordWordData A σ) ≤ o :=
  selOfForallLe h _ fun _ => le_top
theorem tendstoGt9 (S : ℕ → A.M.Sub Unit) :
    Tendsto (fun J => FMS.rank (S J)) σ.𝒰 (𝓝 (ultralimit σ.𝒰 fun J => FMS.rank (S J))) :=
  tendstoTendstoGt σ.𝒰 (C := 1) (.of_forall fun J => by
    rw [abs_of_nonneg (FMS.valNonneg5 _), ← A.mass]
    exact FMS.powSucc le_top)
variable {d : ArakDeg A} (R : (liEqInl d σ).Real)
theorem closedMonoLe {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) : R.U (midFldGt S h) ≤ R.C.o.pow Unit := by
  rw [CSys.nId, ← R.unitA]
  exact R.mono (oBound h)
theorem mulEq_497 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.C.normLeN (R.U (midFldGt S h)) φ = φ * ultralimit σ.𝒰 fun J => FMS.rank (S J) := by
  have lim := σ.tendstoGt_31 (a := (1 - ultralimit σ.𝒰 fun J => FMS.rank (S J)) * -φ) ?_
    (.of_forall fun J => subMatrix_3 d (h J) (valuePos_42 (σ.u J) (-φ)) (oneBound_193 _ hφ))
  · have intE := tendsto_nhds_unique (tendstoGtMatrix_6 R φ (w := h) (r := filterLeMul2 σ) (n := existsFilterMatrix σ)) lim
    have hPrimrecSuccEqZero_10 := R.C.pow_mem Unit
    rw [CSys.normLeN, ← MSys.relE, CSys.relEqIntegralEq (R.C.sup_scale_mem_L φ _ (R.mem _))
      (CSys.hSTendstoMem φ hPrimrecSuccEqZero_10) le_sup_right, CSys.intE6 φ hPrimrecSuccEqZero_10, LatSys.intEqZero]
    refine (congrArg (· - _) intE).trans ?_
    simp only [Fintype.card_unit, Nat.cast_one]
    ring
  · simpa only [mul_div_assoc] using (tendsto_const_nhds.sub (tendstoGt9 S)).mul (σ.tendstoGtLog_10 (-φ))
theorem mulEqZeroLeOneGt {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) :
    R.C.locRank (R.U (midFldGt S h)) = ultralimit σ.𝒰 fun J => FMS.rank (S J) :=
  (mulEq_497 R h zero_le_one).trans (one_mul _)
theorem closedMem_2 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) : R.C.IsPure (R.U (midFldGt S h)) :=
  (CSys.mul63 (R.mem _) (closedMonoLe R h)).2 fun φ hφ => by rw [mulEq_497 R h hφ, mulEqZeroLeOneGt]
theorem closedMemMonoGt {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) (h' : ∀ J, A.StepGen (S' J))
    (e : Tendsto (fun J => RLat.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (midFldGt (fun J => S J ⊓ S' J) fun J => smsInf (h J) (h' J)) = R.U (midFldGt S h) := by
  refine (closedMem_2 R _).sId3 (closedMem_2 R h) (R.mono (selOfForallLe _ _ fun _ => inf_le_left)) ?_
  rw [mulEqZeroLeOneGt, mulEqZeroLeOneGt]
  exact (sub_eq_zero.1 (tendsto_nhds_unique ((tendstoGt9 S).sub (tendstoGt9 fun J => S J ⊓ S' J)) e)).le
end SubMatrixWordWordData
end APF
end
end
/- P.M38286 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {d : ArakDeg A} (R : (liEqInl d σ).Real)
theorem tendstoGt_14 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.StepGen (S J)) :
    R.C.IsPure (R.U (midFldGt S h)) ∧ Tendsto (fun J => FMS.rank (S J)) σ.𝒰 (𝓝 (R.C.locRank (R.U (midFldGt S h)))) :=
  ⟨closedMem_2 R h, mulEqZeroLeOneGt R h ▸ tendstoGt9 S⟩
theorem monoInfLeRightLe {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) (h' : ∀ J, A.StepGen (S' J))
    (e : Tendsto (fun J => RLat.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) : R.U (midFldGt S h) ≤ R.U (midFldGt S' h') :=
  (closedMemMonoGt R h h' e).ge.trans (R.mono (selOfForallLe _ _ fun _ => inf_le_right))
theorem lId3 {l : SubMatrixWordWordData A σ} (h : l.WordCond) (l' : SubMatrixWordWordData A σ) :
    ∃ l'' : SubMatrixWordWordData A σ, l''.WordCond ∧ R.U l'' = R.U l ⊔ R.U l' :=
  ⟨xGtCols l l', h.mono (lBound_4 l l'), supLeMonoEq R l l'⟩
theorem valEqS {l l' : SubMatrixWordWordData A σ} (h : l.WordCond) (h' : l'.WordCond) :
    ∃ l'' : SubMatrixWordWordData A σ, l''.WordCond ∧ R.U l'' = R.U l ⊓ R.U l' :=
  ⟨cellLeExp l l', h.cellLeExp h', leInfMonoEq R h h'⟩
theorem WordCond.mvPPoly2 {l : SubMatrixWordWordData A σ} (h : l.WordCond) (ϑ : ℝ) : (mvPPoly2 ϑ l).WordCond := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ - ϑ, (lBoundSubNonnegLe o (by linarith)).trans ((addBd27 (-φ) ϑ o).2.trans (monotone6 ϑ hφ))⟩
theorem WordCond.valStrictBd {l : SubMatrixWordWordData A σ} (h : l.WordCond) (g : ℕ → renamingGroup MAI) : (valStrictBd g l).WordCond := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, oEq (A := A) (σ := σ) g ▸ monoActLe g hφ⟩
def points : Set R.C.X := {x | ∃ l : SubMatrixWordWordData A σ, l.WordCond ∧ x.pt.1 = R.U l}
private theorem midNumbers : R.C.DerMid {n | ∃ l : SubMatrixWordWordData A σ, l.WordCond ∧ n = R.U l} where
  mem := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).1
  bdd := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).2.1
  sup := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', -, rfl⟩; exact (lId3 R h l').imp fun _ e => ⟨e.1, e.2.symm⟩
  inf := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', h', rfl⟩; exact (valEqS R h h').imp fun _ e => ⟨e.1, e.2.symm⟩
  rkEqSm := by rintro _ ⟨l, h, rfl⟩ ϑ; exact ⟨_, h.mvPPoly2 (-ϑ), (neg_neg ϑ ▸ R.hEq6 (-ϑ) l :).symm⟩
  ne := ⟨_, o, negZeroLBound, rfl⟩
theorem closurePoints : ClNonemp (closure (points R)) := (midNumbers R).closureMembership_2
theorem xMemClosure {x : R.C.X} (hx : x ∈ closure (points R)) (h0 : R.C.toLatSys.logIdx x.pt.1 = 0) :
    x ∈ closure {x' ∈ points R | R.C.toLatSys.logIdx x'.pt.1 = 0} :=
  (midNumbers R).xMemClosure hx h0
variable {𝔏 : Type} [CRL 𝔏] (𝔘 : CRL.UFProd σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
include 𝔘 in
theorem oneEq_196 : totalRank 𝔏 = 1 := by
  rw [totalRank, ← 𝔘.idealIncEqTop]
  exact tendsto_nhds_unique (𝔘.tendstoGtTop8 ⊤) (tendsto_const_nhds.congr fun _ => A.mass.symm)
theorem subEqS (S : 𝔏) : ∃ S' : ℕ → A.M.Sub Unit, (∀ J, A.StepGen (S' J)) ∧ 𝔘.cls S' = S := by
  obtain ⟨S₀, rfl⟩ := 𝔘.surj S
  choose S' word opTgt using fun J : ℕ => A.dense Unit (S₀ J) (1 / ((J : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨S', word, (RLat.aEqB5 (tendsto_nhds_unique (𝔘.tendstoGtStep2 S₀ S') ?_)).symm⟩
  exact squeeze_zero (fun _ => RLat.valNonneg8 _ _) (fun J => (opTgt J).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left σ.le)
theorem sub26 : ∃ grpOver : 𝔏 →o R.C.Sub Unit, (∀ S, R.C.IsPure (grpOver S)) ∧ (∀ S, R.C.locRank (grpOver S) = val S) ∧
    ∀ S (h : ∀ J, A.StepGen (S J)), grpOver (𝔘.cls S) = R.U (midFldGt S h) := by
  choose rep word cls using subEqS 𝔘
  refine ⟨⟨fun S => R.U (midFldGt (rep S) (word S)), fun S S' le => ?_⟩, fun S => (tendstoGt_14 R _ _).1, fun S => ?_,
    fun S h => le_antisymm ?_ ?_⟩
  · exact monoInfLeRightLe R _ _ (𝔘.clsIffTendsto.1 (by rwa [cls, cls]))
  · exact (tendsto_nhds_unique (tendstoGt_14 R _ (word S)).2 (𝔘.tendstoGtTop8 (rep S))).trans (congrArg val (cls S))
  · exact monoInfLeRightLe R _ _ (𝔘.clsIffTendsto.1 (cls _).le)
  · exact monoInfLeRightLe R _ _ (𝔘.clsIffTendsto.1 (cls _).ge)
def placeAux_13 : GeoPlace 𝔏 := GeoPlace.placeAux_4 R.C (oneEq_196 𝔘) (sub26 R 𝔘).choose (sub26 R 𝔘).choose_spec.1
  (sub26 R 𝔘).choose_spec.2.1
private theorem placeEq_7 (β : ℝ) (S : 𝔏) : ∃ l, R.C.scale (-β) ((placeAux_13 R 𝔘).realize S) = R.U l := by
  obtain ⟨S, h, rfl⟩ := subEqS 𝔘 S
  exact ⟨mvPPoly2 β (midFldGt S h), (congrArg (R.C.scale (-β)) ((sub26 R 𝔘).choose_spec.2.2 S h)).trans (R.hEq6 β _).symm⟩
private theorem placeMemClosure_2 {y : L2F 𝔏} (hy : (Set.range y.step).Finite) {r : ℝ} (hr : y.LowS r) :
    (placeAux_13 R 𝔘).realizeFiltration y ∈ closure (points R) := by
  have lub := (placeAux_13 R 𝔘).isLUB_realizeFilt y hy
  have low : R.U (mvPPoly2 (-r) o) ≤ ((placeAux_13 R 𝔘).realizeFiltration y).pt.1 := by
    refine le_of_eq_of_le ?_ (lub.1 ⟨-r, rfl⟩)
    have htop : ∀ v : GeoPlace 𝔏, v.realize ⊤ = v.T.o := fun v =>
      CSys.ClCmp.subE2 (T := v.T) (𝔏 := 𝔏) ⟨v.totalRank_eq_one, v.realize, v.pure, v.rank_realize⟩
    simp only [hr.low _ le_rfl, htop]
    exact (R.hEq6 (-r) o).trans (congrArg _ R.unitA)
  refine (midNumbers R).xIndep (φ := r) (lub.2 ?_) ⟨_, ⟨_, negZeroLBound.mvPPoly2 _, rfl⟩, low⟩ fun b hb => lub.2 ?_
  · rintro _ ⟨β, rfl⟩
    rcases le_or_gt β r with h | h
    · have pure := (placeAux_13 R 𝔘).pure (y.step β)
      exact ((CSys.monotoneA _ pure.1 CSys.lubMem).2 (pure.2.1.trans_eq (CSys.nId _))).trans
        (CSys.subNonnegLe (neg_le_neg h) CSys.lubMem)
    · simp only [hr.high _ h, GeoPlace.subEqBot, CSys.subEqBot4]
      exact bot_le
  · rintro _ ⟨β, rfl⟩
    obtain ⟨l, e⟩ := placeEq_7 R 𝔘 β (y.step β)
    obtain ⟨l', h', e'⟩ := lId3 R (negZeroLBound.mvPPoly2 (-r)) l
    exact (e.le.trans (le_sup_right.trans e'.ge)).trans
      (hb _ ⟨l', h', rfl⟩ (e'.le.trans (sup_le low (e.ge.trans (lub.1 ⟨β, rfl⟩)))))
theorem placeMemClosure (y : L2F 𝔏) : (placeAux_13 R 𝔘).realizeFiltration y ∈ closure (points R) := by
  have dense : y ∈ closure {y : L2F 𝔏 | (placeAux_13 R 𝔘).realizeFiltration y ∈ closure (points R)} :=
    Metric.mem_closure_iff.2 fun ε hε =>
      let ⟨y', _, fin, hr, opTgt⟩ := y.rangeStrictBd hε
      ⟨y', placeMemClosure_2 R 𝔘 fin hr, opTgt⟩
  exact (isClosed_closure.preimage (placeAux_13 R 𝔘).continuous_realizeFiltration).closure_subset dense
def surjIffVal : GeoPlace 𝔏 :=
  { placeAux_13 R 𝔘 with
    B := closure (points R), closedConvex := closurePoints R, realizeFiltration_mem := placeMemClosure R 𝔘 }
theorem grpOverEq_16 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.StepGen (S J)) : (surjIffVal R 𝔘).realize (𝔘.cls S) = R.U (midFldGt S h) :=
  (sub26 R 𝔘).choose_spec.2.2 S h
private theorem clsEqTop (g : ℕ → renamingGroup MAI) : ∃ γ₀ : 𝔏 →o 𝔏,
    (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧ (∀ S, val (γ₀ S) = val S) ∧
      γ₀ ⊤ = ⊤ ∧ ∀ S S', γ₀ (S ⊓ S') = γ₀ S ⊓ γ₀ S' := by
  have logAbs : ∀ J (S : A.M.Sub Unit), val ((A.act.hom (g J)).app Unit S : A.M.Sub Unit) = val S :=
    fun J => A.rank_act (g J) Unit
  obtain ⟨γ₀, cls, -⟩ := 𝔘.injEqIsPushout 𝔘 (fun J S => (A.act.hom (g J)).app Unit S) 1
    (.of_forall fun J => ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by rw [logAbs, logAbs, one_mul]⟩)
  refine ⟨γ₀, cls, fun S => ?_, ?_, fun S S' => ?_⟩
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [cls, 𝔘.hClsEqTendstoGt, logAbs]
  · rw [← 𝔘.idealIncEqTop, cls]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).appEqTop)
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    obtain ⟨S', rfl⟩ := 𝔘.surj S'
    rw [← InfHomClass.map_inf, cls, cls, cls, ← InfHomClass.map_inf]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).appE _ _)
theorem clsEq_4 (a : R.C.Action (ℕ → renamingGroup MAI)) (ha : ∀ g l, a.app g (R.U l) = R.U (valStrictBd g l)) (g : ℕ → renamingGroup MAI) :
    ∃ (γ₀ : 𝔏 → 𝔏) (γ : L2F 𝔏 → L2F 𝔏), (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
      (∀ y β, (γ y).step β = γ₀ (y.step β)) ∧ Isometry γ ∧
      ∀ y n, (surjIffVal R 𝔘).isUnitIffEval (γ y) = a.shiftBdSubty g ((surjIffVal R 𝔘).isUnitIffEval y) ∧
        (surjIffVal R 𝔘).b (γ y) (a.shiftBdSubty g n) = (surjIffVal R 𝔘).b y n := by
  obtain ⟨γ₀, cls, hvAux, ht, hi⟩ := clsEqTop 𝔘 g
  have iso : Isometry (L2F.mapRank γ₀ hvAux ht) := .of_dist_eq (L2F.dist30 γ₀ hvAux ht hi)
  have grpOver : ∀ S, (surjIffVal R 𝔘).realize (γ₀ S) = a.app g ((surjIffVal R 𝔘).realize S) := fun S => by
    obtain ⟨S, h, rfl⟩ := subEqS 𝔘 S
    rw [cls, grpOverEq_16 R 𝔘 S h, grpOverEq_16 R 𝔘 _ fun J => actApp _ (h J), ha, actEq_7]
  refine ⟨γ₀, L2F.mapRank γ₀ hvAux ht, cls, fun _ _ => rfl, iso, (surjIffVal R 𝔘).contPlaceEq _ (a.iso3 g) _
    iso.continuous (L2F.lipschitzOneEq γ₀ hvAux ht) (fun y => ?_) fun y hy => ?_⟩
  · rw [L2F.negShift, L2F.negShift, L2F.msSndEq]
    rfl
  · have lub := (surjIffVal R 𝔘).isLUB_realizeFilt (L2F.mapRank γ₀ hvAux ht y)
      ((hy.image γ₀).subset (Set.range_subset_iff.2 fun β => ⟨_, ⟨β, rfl⟩, rfl⟩))
    simp only [L2F.stepE2, grpOver] at lub
    refine L2Pt.ext (Subtype.ext (a.app16 g (fun β => R.C.scaleC _ _ ((surjIffVal R 𝔘).pure _).1)
      (R.C.L_le_C _ ((surjIffVal R 𝔘).realizeFiltration y).pt.2) (R.C.L_le_C _ ((surjIffVal R 𝔘).realizeFiltration _).pt.2) ((surjIffVal R 𝔘).isLUB_realizeFilt y hy) ?_))
    simp only [a.scale g _ _ ((surjIffVal R 𝔘).pure _).1]
    exact lub
theorem closureMembership (a : R.C.Action (ℕ → renamingGroup MAI)) (ha : ∀ g l, a.app g (R.U l) = R.U (valStrictBd g l)) (g : ℕ → renamingGroup MAI)
    {x : R.C.X} (hx : x ∈ closure (points R)) : a.shiftBdSubty g x ∈ closure (points R) :=
  map_mem_closure (a.iso3 g).continuous hx fun _ ⟨l, h, e⟩ =>
    ⟨valStrictBd g l, h.valStrictBd g, (congrArg (a.app g) e).trans (ha g l)⟩
end SubMatrixWordWordData
end APF
end
end
/- P.M34001 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace UltrafilterFilterAtTopExpNonnegData
variable {σ : UltrafilterFilterAtTopExpNonnegData} {m m' : ℕ → ℕ}
def FilterCond_3 (σ : UltrafilterFilterAtTopExpNonnegData) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
theorem oneBound_229 (σ : UltrafilterFilterAtTopExpNonnegData) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 1 ≤ σ.u J := σ.tendstoGtHyperfilter.eventually_ge_atTop 1
theorem FilterCond_3.mono (h : σ.FilterCond_3 m) (le : ∀ J, m' J ≤ m J) : σ.FilterCond_3 m' :=
  h.imp fun _ hc => hc.mono fun J hJA => (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (le J)) 3).trans hJA
theorem FilterCond_3.add (h : σ.FilterCond_3 m) (h' : σ.FilterCond_3 m') : σ.FilterCond_3 fun J => m J + m' J := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)) 3
  push_cast
  norm_num at this
  linarith
theorem FilterCond_3.algMapA6 (h : σ.FilterCond_3 m) (k : ℕ) : σ.FilterCond_3 fun J => k * m J := by
  obtain ⟨c, hc⟩ := h
  refine ⟨k ^ 3 * c, hc.mono fun J hJA => ?_⟩
  push_cast
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hJA (by positivity)
theorem filterCondGtOne (σ : UltrafilterFilterAtTopExpNonnegData) : σ.FilterCond_3 fun _ => 1 := ⟨1, σ.oneBound_229.mono fun J hJA => by simpa using hJA⟩
theorem FilterCond_3.tendstoGt_6 (h : σ.FilterCond_3 m) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J| ≤ C * (m J * lamBinEnt (m J))) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 0) := by
  have lim := (SubMatrixWordWordData.tendstoGtMul h).const_mul C
  rw [mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hf, σ.oneBound_229] with J hJA hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (a := σ.u J) (by linarith), ← mul_div_assoc]
  gcongr
theorem FilterCond_3.tendstoGtMul (h : σ.FilterCond_3 m) : Tendsto (fun J => lamBinEnt (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine h.tendstoGt_6 (C := 1) (.of_forall fun J => ?_)
  rw [abs_of_nonneg (valNonneg22 _), one_mul]
  rcases Nat.eq_zero_or_pos (m J) with e | e
  · simp [e, lamBinEnt]
  · exact le_mul_of_one_le_left (valNonneg22 _) (Nat.one_le_cast.2 e)
end UltrafilterFilterAtTopExpNonnegData
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {l : SubMatrixWordWordData A σ} {S : ℕ → A.M.Sub Unit}
theorem belowIff_8 {hS : ∀ J, A.StepGen (S J)} {ϑ : ℝ} :
    mvPPoly2 ϑ (midFldGt S hS) ≤ l ↔ BelowA σ S (fun J => expAux_19 (σ.u J) ϑ • 1) l.S l.t :=
  belowIff_5.trans (belowIff_6 (S' := S) (t' := fun J => expAux_19 (σ.u J) ϑ • 1) fun _ => Fintype.equivFin Unit)
variable {d : ArakDeg A} (R : (liEqInl d σ).Real)
theorem tendstoGtMatrix_13 (h : l.WordCond) (hS : ∀ J, A.StepGen (S J)) (φ : ℝ) :
    Tendsto (fun J => d.ratDefect (dirSp (l.S J) (S J)) (Matrix.fromCols (l.t J) (expAux_19 (σ.u J) φ • 1)) / σ.u J) σ.𝒰
      (𝓝 (R.C.toLatSys.logIdx (R.U l ⊔ R.C.scale (-φ) (R.U (midFldGt S hS))))) := by
  have lim := ((h.mono (lBound_4 l (mvPPoly2 φ (midFldGt S hS)))).U R).2.2
  rw [supLeMonoEq, show R.U (mvPPoly2 φ (midFldGt S hS)) = _ from R.hEq6 φ _] at lim
  refine lim.congr fun J => ?_
  rw [xGtCols, equivFinEquivEq]
  congr 1
  refine submodSystemSubEq d ((Equiv.refl _).sumCongr (Fintype.equivFin Unit)) (smsSubmodules (l.word J) (hS J))
    (fun x => and_congr Iff.rfl iffSub) ?_
  rintro k (i | i) <;> rfl
end SubMatrixWordWordData
end APF
end
end
/- P.M60125 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData}
theorem expLog_9 {x : ℚ} (hx : x ≠ 0) (i : ℤ) :
    |((x ^ i : ℚ) : ℝ)| = Real.exp (i * Real.log |(x : ℝ)|) := by
  rw [← Real.log_zpow, Real.exp_log (zpow_pos (by positivity) i), Rat.cast_zpow, abs_zpow]
def matrixAux_626 (x : ℚ) (r : ℕ) (a : ℝ) (N : ℚ) : Matrix (Fin (2 * r + 1)) Unit ℚ :=
  .of fun i _ => if ((i : ℕ) : ℤ) - r = max ⌈a⌉ (-r) then N * x ^ (-(((i : ℕ) : ℤ) - r)) else 0
theorem matrixExp_2 {x : ℚ} (hx : 1 ≤ |x|) (r : ℕ) (a : ℝ) {N : ℚ} (hN : 0 < N) :
    StepLog2 (matrixAux_626 x r a N) (Real.exp (Real.log N - a * Real.log |(x : ℝ)|)) := fun i _ => by
  have hx' : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [matrixAux_626, Matrix.of_apply]
  split_ifs with h
  · rw [Rat.cast_mul, abs_mul, expLog_9 (abs_pos.1 (one_pos.trans_le hx)), abs_of_pos hN',
      sub_eq_add_neg (Real.log N), Real.exp_add, Real.exp_log hN', ← neg_mul]
    gcongr
    · exact Real.log_nonneg hx'
    · rw [h, Int.cast_neg, neg_le_neg_iff]
      exact (Int.le_ceil a).trans (Int.cast_le.2 (le_max_left _ _))
  · simpa using (Real.exp_pos _).le
theorem nullCondMatrix_4 {z : A.M.F} {r : ℕ} (hz : BinFm.IntStep z r) {x : ℚ} (hx : x ≠ 0) (a : ℝ) (N : ℚ)
    {S : A.M.Sub Unit} (hS : S ≤ z.step a) :
    NullH (matrixAux_626 x r a N) S (N • 1) (sub37 z r) (mat110 x r) := fun w hw => by
  have col : ∀ i, arAct A.M.W (matrixAux_626 x r a N) w i = matrixAux_626 x r a N i () • w () := fun i => by simp [arEqSum]
  constructor
  · refine AnalyticKronecker.iffEquiv.2 fun i => ?_
    rw [col, matrixAux_626, Matrix.of_apply]
    split_ifs with h
    · have le : z.step a ≤ z.step (((i : ℕ) : ℝ) - r) := by
        have e : ((i : ℕ) : ℝ) - r = (max ⌈a⌉ (-r) : ℤ) := by exact_mod_cast h
        rcases max_choice ⌈a⌉ (-r) with h' | h' <;> rw [e, h']
        · exact (hz.1 a).le
        · exact_mod_cast hz.2.1.ge.trans' le_top
      exact Submodule.smul_mem _ _ (le (hS hw))
    · rw [zero_smul]
      exact Submodule.zero_mem _
  · rcases le_or_gt a r with h | h
    · have h' : ⌈a⌉ ≤ r := Int.ceil_le.2 (by exact_mod_cast h)
      let j : Fin (2 * r + 1) := ⟨(max ⌈a⌉ (-r) + r).toNat, by omega⟩
      have hj : ((j : ℕ) : ℤ) - r = max ⌈a⌉ (-r) := by simp only [j]; omega
      funext u
      rw [actE, arEqEval, arEqSum, Finset.sum_eq_single j (fun i _ hi => ?_) (by simp), col, smul_smul, matrixAux_626,
        Matrix.of_apply, ite_eq_left hj, mat110, mul_left_comm, ← zpow_add₀ hx, add_neg_cancel, zpow_zero, mul_one]
      · rfl
      · rw [col, matrixAux_626, Matrix.of_apply, ite_eq_right fun e => hi (Fin.ext (by omega)), zero_smul, smul_zero]
    · rw [AnalyticKronecker.subIff3.1 ((hz.exComputableCase.high a h).le (hS hw)), map_zero, map_zero, map_zero]
variable {lam r : ℕ → ℕ} {c : ℕ} {z : ℕ → A.M.F} {x : ℕ → ℚ} {ξ : ℝ}
theorem filterCondGtAdd (hl : σ.FilterCond_3 lam) (hr : ∀ J, r J ≤ c * lam J) : σ.FilterCond_3 fun J => 2 * r J + 1 :=
  (((hl.algMapA6 c).mono hr).algMapA6 2).add σ.filterCondGtOne
theorem existsFilterExp_2 (hr : ∀ J, r J ≤ c * lam J) (h₁ : ∀ J, 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ C : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (mat110 (x J) (r J)) (Real.exp (C * σ.u J)) := by
  refine ⟨c * (ξ + 1), ?_⟩
  filter_upwards [hx.eventually_le_const (lt_add_one ξ), σ.atTopA] with J hJA hu k i
  have log : 0 ≤ Real.log |(x J : ℝ)| := Real.log_nonneg (by exact_mod_cast h₁ J)
  have le : ((((i : ℕ) : ℤ) - r J : ℤ) : ℝ) ≤ c * lam J := by
    have := i.2
    have := hr J
    exact_mod_cast (by omega : ((i : ℕ) : ℤ) - r J ≤ (c * lam J : ℕ))
  rw [mat110, expLog_9 (abs_pos.1 (one_pos.trans_le (h₁ J))), Real.exp_le_exp]
  rw [div_le_iff₀ hu] at hJA
  refine (mul_le_mul_of_nonneg_right le log).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hJA c.cast_nonneg
structure LamFilterCondFinOneLeData (σ : UltrafilterFilterAtTopExpNonnegData) (lam : ℕ → ℕ) (c : ℕ) (z : ℕ → A.M.F) (r : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ) : Prop where
  ellipticAffinePoints : σ.FilterCond_3 lam
  fin : ∀ J, A.IsFinGenerated (z J)
  int : ∀ J, BinFm.IntStep (z J) (r J)
  range : ∀ J, r J ≤ c * lam J
  one_le : ∀ J, 1 ≤ |x J|
  lim : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)
namespace LamFilterCondFinOneLeData
variable (h : LamFilterCondFinOneLeData σ lam c z r x ξ)
def sub69 : SubMatrixWordWordData A σ :=
  ⟨fun J => 2 * r J + 1, fun J => sub37 (z J) (r J), fun J => mat110 (x J) (r J),
    fun J => rootSub (h.fin J) _, filterCondGtAdd h.ellipticAffinePoints h.range, existsFilterExp_2 h.range h.one_le h.lim⟩
theorem mulBoundAux_81 (b : ℝ) {S : ℕ → A.M.Sub Unit} (hS : ∀ J, A.StepGen (S J))
    (le : ∀ J, S J ≤ (z J).step (b * lam J)) : mvPPoly2 (ξ * b) (midFldGt S hS) ≤ h.sub69 := by
  refine belowIff_8.2 ⟨fun J => matrixAux_626 (x J) (r J) (b * lam J) (expAux_19 (σ.u J) (ξ * b)), fun ε hε => ?_,
    .of_forall fun J => nullCondMatrix_4 (h.int J) (abs_pos.1 (one_pos.trans_le (h.one_le J))) _ _ (le J)⟩
  have lim := (σ.tendstoGtLog_10 (ξ * b)).sub (h.lim.const_mul b)
  rw [mul_comm b ξ, sub_self] at lim
  filter_upwards [lim.eventually_le_const hε, σ.atTopA] with J hJA hu k i
  refine (matrixExp_2 (h.one_le J) _ _ (valuePos_42 _ _) k i).trans (Real.exp_le_exp.2 ?_)
  rwa [← mul_div_assoc, ← sub_div, div_le_iff₀ hu, ← mul_assoc] at hJA
theorem mulBoundAux_185 : mvPPoly2 (ξ * -c) o ≤ h.sub69 :=
  h.mulBoundAux_81 (-c) _ fun J => ((h.int J).exComputableCase.low _ (by
    rw [neg_mul, neg_le_neg_iff]
    exact_mod_cast h.range J)).ge
theorem mulNegMulBound : h.sub69.WordCond := ⟨ξ * c, by simpa only [mul_neg] using h.mulBoundAux_185⟩
theorem intLeEvalNe {d : ArakDeg A} (R : (liEqInl d σ).Real) {μ : ℝ}
    (hμ : Tendsto (fun J => (z J).mom1 * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 μ)) :
    R.C.toLatSys.logIdx (R.U h.sub69) ≤ μ := by
  obtain ⟨C, hC, sections2⟩ := d.oneLeLog4
  have err : Tendsto (fun J => C * (r J : ℝ) ^ 2 * Real.log (2 * r J) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine ((h.ellipticAffinePoints.algMapA6 c).mono h.range).tendstoGt_6 (C := C) (.of_forall fun J => le_of_eq ?_)
    rw [show C * (r J : ℝ) ^ 2 * Real.log (2 * r J) = C * (r J * lamBinEnt (r J)) by rw [lamBinEnt]; ring]
    exact abs_of_nonneg (mul_nonneg hC (mul_nonneg (r J).cast_nonneg (valNonneg22 _)))
  refine le_of_tendsto_of_tendsto (h.mulNegMulBound.U R).2.2 (add_zero μ ▸ hμ.add err) ?_
  filter_upwards [σ.atTopA] with J hu
  rw [← add_div]
  gcongr
  exact sections2 _ _ _ (h.fin J) (h.int J) (h.one_le J)
end LamFilterCondFinOneLeData
end SubMatrixWordWordData
end APF
end
end
/- P.M31322 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {d : ArakDeg A} (R : (liEqInl d σ).Real)
  {𝔏 : Type} [CRL 𝔏] (𝔘 : CRL.UFProd σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
theorem rangeLeAdd (A : AGG) (_J : ℕ) : totalRank (A.M.Sub Unit) ≤ 1 := A.mass.le
def idlInc (lam : ℕ → ℕ) (y : ℕ → A.M.F) : L2F 𝔏 :=
  (𝔘.filterEqLim 1 (rangeLeAdd A)).choose fun J => (lam J : ℝ≥0)⁻¹ • y J
structure SignVec (σ : UltrafilterFilterAtTopExpNonnegData) (lam : ℕ → ℕ) : Prop where
  tendstoGtHyperfilter : Tendsto lam σ.𝒰 atTop
  le : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (lam J : ℝ) ^ 3 ≤ c * σ.u J
variable {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}
theorem SignVec.lamNeZero (hl : SignVec σ lam) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lam J ≠ 0 := hl.tendstoGtHyperfilter.eventually_ne_atTop 0
private theorem matrixEq_209 (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) :
    cPair (idlInc 𝔘 lam y) (idlInc 𝔘 lam z) = ultralimit σ.𝒰 (fun J => cPair ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)) ∧
      (𝔘.filterEqLim 1 (rangeLeAdd A)).choose (fun J => (APF.RMA.box ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J))) =
        (APF.RMA.box (idlInc 𝔘 lam y) (idlInc 𝔘 lam z)) ∧
      ∀ a, (idlInc 𝔘 lam y).step a = ⨅ b ∈ Set.Iio a, 𝔘.cls fun J => ((lam J : ℝ≥0)⁻¹ • y J).step b :=
  (𝔘.filterEqLim 1 (rangeLeAdd A)).choose_spec _ _ fun ε hε => ⟨c, .of_forall fun J => by
    rw [L2F.LowS.lamE2 (hy.exComputableCase J), L2F.LowS.lamE2 (hz.exComputableCase J), dist_self, dist_self]
    exact ⟨hε.le, hε.le⟩⟩
theorem idealEqIio (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (β : ℝ) :
    (idlInc 𝔘 lam y).step β = ⨅ b ∈ Set.Iio β, 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [(matrixEq_209 𝔘 hy hy).2.2]
  exact iInf_congr fun b => iInf_congr fun _ =>
    𝔘.clsE (hl.lamNeZero.mono fun J hJA => L2F.stepEq_33 hJA _ _)
theorem idealInclusionLeCls (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) {b β : ℝ} (h : b < β) :
    (idlInc 𝔘 lam y).step β ≤ 𝔘.cls fun J => (y J).step (b * lam J) :=
  (idealEqIio 𝔘 hl hy β).le.trans (iInf₂_le b h)
theorem clsLeIdealInclusion (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (β : ℝ) :
    (𝔘.cls fun J => (y J).step (β * lam J)) ≤ (idlInc 𝔘 lam y).step β := by
  rw [idealEqIio 𝔘 hl hy]
  exact le_iInf₂ fun _ hb => OrderHomClass.mono 𝔘.cls fun J =>
    (y J).anti (mul_le_mul_of_nonneg_right (le_of_lt hb) (lam J).cast_nonneg)
theorem idealInclusionLam (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) : (idlInc 𝔘 lam y).LowS c where
  low a ha := by
    refine top_le_iff.1 (𝔘.idealIncEqTop.ge.trans (le_trans (𝔘.clsE ?_).le (clsLeIdealInclusion 𝔘 hl hy a)))
    filter_upwards [hl.lamNeZero] with J hJA
    rw [← L2F.stepEq_33 hJA, (hy.exComputableCase J).low a ha, Pi.top_apply]
  high a ha := by
    obtain ⟨b, h₁, h₂⟩ := exists_between ha
    refine le_bot_iff.1 ((idealInclusionLeCls 𝔘 hl hy h₂).trans ((𝔘.clsE ?_).trans 𝔘.clsEqBot).le)
    filter_upwards [hl.lamNeZero] with J hJA
    rw [← L2F.stepEq_33 hJA, (hy.exComputableCase J).high b h₁, Pi.bot_apply]
theorem tendstoGtMatrix_4 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) :
    Tendsto (fun J => cPair (y J) (z J) / (lam J : ℝ) ^ 2) σ.𝒰 (𝓝 (cPair (idlInc 𝔘 lam y) (idlInc 𝔘 lam z))) := by
  have bound : ∀ J, |cPair ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)| ≤ c * c := fun J =>
    (matLeMul _ _).trans (mul_le_mul ((hy.exComputableCase J).filterLeB c.cast_nonneg (rangeLeAdd A J))
      ((hz.exComputableCase J).filterLeB c.cast_nonneg (rangeLeAdd A J)) (valNN _) c.cast_nonneg)
  rw [(matrixEq_209 𝔘 hy hz).1]
  refine (tendstoTendstoGt σ.𝒰 (.of_forall bound)).congr' (hl.lamNeZero.mono fun J _ => ?_)
  simp only [mat9, NNReal.coe_inv, NNReal.coe_natCast]
  ring
private theorem idealInclusionEqConst (hl : SignVec σ lam) : (idlInc 𝔘 lam fun J => (L2F.const (lam J) : A.M.F)) = L2F.const 1 := by
  have hy := SmSmH2.const A lam
  refine L2F.ext (funext fun β => ?_)
  rcases le_or_gt β 1 with h | h
  · rw [L2F.constEqTop2 h]
    refine top_le_iff.1 (𝔘.idealIncEqTop.ge.trans (le_trans (congrArg _ (funext fun J => ?_)).ge (clsLeIdealInclusion 𝔘 hl hy β)))
    exact L2F.constEqTop2 (mul_le_of_le_one_left (lam J).cast_nonneg h)
  · rw [L2F.constEqBot3 h, (idealInclusionLam 𝔘 hl hy).high β (by simpa using h)]
theorem tendstoGtLam_10 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) :
    Tendsto (fun J => (y J).mom1 / lam J) σ.𝒰 (𝓝 (idlInc 𝔘 lam y).mom1) := by
  have lim := tendstoGtMatrix_4 𝔘 hl ((SmSmH2.const A lam).lam2 (Nat.le_add_left 1 c)) (hy.lam2 (Nat.le_add_right c 1))
  rw [idealInclusionEqConst 𝔘 hl, L2F.matEqMul, one_mul] at lim
  refine lim.congr' (hl.lamNeZero.mono fun J hJA => ?_)
  simp only [L2F.matEqMul]
  field_simp
theorem idealInclusionEq_7 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) :
    idlInc 𝔘 lam (fun J => (APF.RMA.box (y J) (z J))) = (APF.RMA.box (idlInc 𝔘 lam y) (idlInc 𝔘 lam z)) := by
  have _ := hl
  rw [← (matrixEq_209 𝔘 hy hz).2.1, idlInc]
  simp only [boxE]
theorem tendstoGtDist_4 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) (ξ : ℝ≥0) :
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) σ.𝒰 (𝓝 (dist (ξ • idlInc 𝔘 lam y) (idlInc 𝔘 lam z))) := by
  have expand : ∀ {L : Type} [CRL L] (a b : L2F L), dist (ξ • a) b ^ 2 = ξ ^ 2 * cPair a a + cPair b b - 2 * ξ * cPair a b :=
    fun a b => by rw [intIoi, val3, mat4, matEqPow, matEqPow]; ring
  have lim := ((((tendstoGtMatrix_4 𝔘 hl hy hy).const_mul ((ξ : ℝ) ^ 2)).add (tendstoGtMatrix_4 𝔘 hl hz hz)).sub
    ((tendstoGtMatrix_4 𝔘 hl hy hz).const_mul (2 * (ξ : ℝ)))).sqrt
  rw [← expand, Real.sqrt_sq dist_nonneg] at lim
  refine lim.congr fun J => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (lam J).cast_nonneg), div_pow, expand]
  congr 1
  ring
theorem idealInclusionEq_18 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (g : ℕ → renamingGroup MAI) {γ₀ : 𝔏 → 𝔏}
    (h : ∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) (β : ℝ) :
    (idlInc 𝔘 lam fun J => A.toGsGeo.actFil (g J) (y J)).step β = γ₀ ((idlInc 𝔘 lam y).step β) := by
  obtain ⟨γ, hγ, evalBd⟩ := 𝔘.injEqIsPushout 𝔘 (fun J => (A.act.hom (g J)).app Unit) 1 (.of_forall fun J =>
    ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by simp only [FMS.subCardEq, A.rank_act, one_mul, le_refl]⟩)
  obtain rfl : γ₀ = γ := funext fun S => by
    obtain ⟨S, rfl⟩ := 𝔘.surj S
    rw [h, hγ]
  have anti : Antitone fun b : Set.Iio β => 𝔘.cls fun J => (y J).step (b * lam J) := fun _ _ hb =>
    OrderHomClass.mono 𝔘.cls fun J => (y J).anti (mul_le_mul_of_nonneg_right hb (lam J).cast_nonneg)
  rw [idealEqIio 𝔘 hl hy, idealEqIio 𝔘 hl (hy.valStrictBd g), iInf_subtype', iInf_subtype',
    CRL.directedSupEq γ.mono evalBd anti.directed_ge]
  exact iInf_congr fun b => (hγ _).symm
theorem lamAux_36 {r : ℕ → ℕ} (hy : ∀ J, A.IsFinGenerated (y J) ∧ BinFm.IntStep (y J) (r J) ∧ r J ≤ c * lam J) :
    A.SmSmH2 lam c y := fun J => ⟨(hy J).1, (hy J).2.1.lam2 (hy J).2.2⟩
theorem tendstoGtLog_13 (hl : SignVec σ lam) (hz : A.SmSmH2 lam c z) {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => (z J).mom1 * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 (ξ • idlInc 𝔘 lam z).mom1) := by
  rw [L2F.mul2]
  refine (hx.mul (tendstoGtLam_10 𝔘 hl hz)).congr' (hl.lamNeZero.mono fun J hJA => ?_)
  field_simp
theorem exWittTruncate (hl : SignVec σ lam) {r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hz : ∀ J, A.IsFinGenerated (z J) ∧ BinFm.IntStep (z J) (r J) ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ l : SubMatrixWordWordData A σ, l.WordCond ∧ R.U l = ((surjIffVal R 𝔘).realizeFiltration (ξ • idlInc 𝔘 lam z)).pt.1 ∧
      ∀ J U, A.StepGen U →
        d.suppGtLog (l.S J) (l.t J) U = d.suppGtLog (sub37 (z J) (r J)) (mat110 (x J) (r J)) U := by
  have T : LamFilterCondFinOneLeData σ lam c z r x ξ :=
    ⟨hl.le, fun J => (hz J).1, fun J => (hz J).2.1, fun J => (hz J).2.2.1, fun J => (hz J).2.2.2, hx⟩
  have hs : A.SmSmH2 lam c z := lamAux_36 fun J => ⟨T.fin J, T.int J, T.range J⟩
  refine ⟨T.sub69, T.mulNegMulBound, ?_, fun _ _ _ => rfl⟩
  have mem := (T.mulNegMulBound.U R).1
  have subAux_140 := fun S => ((surjIffVal R 𝔘).pure S).1
  have low : ∀ b b', b' < b →
      R.C.scale (-(ξ * b')) ((surjIffVal R 𝔘).realize ((idlInc 𝔘 lam z).step b)) ≤ R.U T.sub69 := fun b b' hb => by
    have word := fun J => (T.fin J).2 (b' * lam J)
    refine ((CSys.monotoneA _ (subAux_140 _) (subAux_140 _)).2 ((surjIffVal R 𝔘).realize.mono (idealInclusionLeCls 𝔘 hl hs hb))).trans ?_
    rw [grpOverEq_16 R 𝔘 _ word]
    exact (R.hEq6 _ _).ge.trans (R.mono (T.mulBoundAux_81 b' word fun _ => le_rfl))
  have le : ((surjIffVal R 𝔘).realizeFiltration (ξ • idlInc 𝔘 lam z)).pt.1 ≤ R.U T.sub69 := by
    refine (surjIffVal R 𝔘).grpOverBound_3 ((idealInclusionLam 𝔘 hl hs).smul ξ) mem fun β => ?_
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [RMA.valEqZero3, L2F.stepEqBot]
      split_ifs with hβ
      · have := low (-c) (-c - 1) (sub_one_lt _)
        rw [(idealInclusionLam 𝔘 hl hs).low _ le_rfl] at this
        exact (CSys.subNonnegLe (by simpa using hβ) (subAux_140 _)).trans this
      · rw [GeoPlace.subEqBot, CSys.subEqBot4]
        exact bot_le
    · have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
      refine CSys.aLeN mem fun ε hε => ?_
      have := low (β / ξ) ((β - ε) / ξ) (by gcongr; linarith)
      rw [mul_div_cancel₀ _ pos.ne'] at this
      rw [L2F.stepBd hξ, show -β = -ε + -(β - ε) by ring, CSys.singleEqMul _ _ (subAux_140 _)]
      exact (CSys.monotoneA _ (R.C.scaleC _ _ (subAux_140 _)) (R.mem _)).2 this
  refine (CSys.aEqB_25 ((surjIffVal R 𝔘).realizeFiltration _).pt.2 mem le ?_).symm
  exact (T.intLeEvalNe R (tendstoGtLog_13 𝔘 hl hs hx)).trans ((surjIffVal R 𝔘).intE8 _).ge
theorem tendstoGt_30 {l : SubMatrixWordWordData A σ} (h : l.WordCond) (U : ℕ → A.M.Sub Unit) (hU : ∀ J, A.StepGen (U J)) :
    Tendsto (fun J => d.suppGtLog (l.S J) (l.t J) (U J) / σ.u J) σ.𝒰 (𝓝 (R.C.limTop2 (R.U (midFldGt U hU)) (R.U l))) := by
  obtain ⟨mem, ⟨φ₀, hφ₀⟩, intE⟩ := h.U R
  obtain ⟨pure, rk⟩ := tendstoGt_14 R U hU
  obtain ⟨C, hC⟩ := l.norm
  obtain ⟨φ, h₀, h₁, h₂⟩ : ∃ φ, 0 ≤ φ ∧ φ₀ ≤ φ ∧ C ≤ φ := ⟨max 0 (max φ₀ C), by simp, by simp, by simp⟩
  have value := (CSys.comapNeEqInt2 pure mem φ).2
  rw [← CSys.comapNeE pure mem (CSys.BddDegA.mono hφ₀ h₁).2, CSys.nId, mul_comm] at value
  have lim := (intE.sub (tendstoGtMatrix_13 R h hU φ)).add (rk.mul (σ.tendstoGtLog_10 φ))
  have err := (((UltrafilterFilterAtTopExpNonnegData.FilterCond_3.algMapA6 l.rank 2).add σ.filterCondGtOne).tendstoGtMul).const_mul 3
  rw [mul_zero] at err
  rw [value]
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err)
  filter_upwards [hC, h.subEqTop_9, σ.atTopA] with J hJA top hu
  have norm : StepLog2 (l.t J) (expAux_19 (σ.u J) φ) := fun k i => (hJA k i).trans <| by
    rw [expAux_19, ite_eq_left h₀, Rat.cast_intCast]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h₂ hu.le)).trans (Int.le_ceil _)
  have hWordEq := d.matLeCard2 (l.word J) top (hU J) (valuePos_42 (σ.u J) φ) norm
  rw [Fintype.card_fin] at hWordEq
  rw [Real.dist_eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, ← sub_div, abs_div, abs_of_pos hu,
    abs_sub_comm]
  gcongr
section Sum
variable {v : GeoPlace 𝔏} {n : v.T.toLatSys.X} {φ : ℝ} {χ : ℕ → A.M.Sub Unit → ℝ}
  (lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.StepGen (U J)) →
    Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (v.T.limTop2 (v.realize (𝔘.cls U)) n.pt.1)))
include lim
theorem stepBoundAux_54 (hy : ∀ J, A.IsFinGenerated (y J)) (hb : v.T.BddDegA n.pt.1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ a b, a ≤ b → |χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε := by
  have matrixInr : ∀ J, ∃ a b, a ≤ b ∧ (|χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε → ∀ a b, a ≤ b →
        |χ J ((y J).step a) - χ J ((y J).step b)| ≤ φ * (val ((y J).step a) - val ((y J).step b)) + ε) := fun J => by
    by_contra! h
    obtain ⟨-, a, b, hab, suppLeLog⟩ := h 0 0 le_rfl
    exact suppLeLog.not_ge (h a b hab).1
  choose a b hab matrixInr using matrixInr
  have left := ((lim _ fun J => (hy J).2 (a J)).sub (lim _ fun J => (hy J).2 (b J))).abs
  have right := (((𝔘.tendstoGtTop8 fun J => (y J).step (a J)).sub
    (𝔘.tendstoGtTop8 fun J => (y J).step (b J))).const_mul φ).add_const ε
  have lt := (v.grpOverClosed hb
    (OrderHomClass.mono 𝔘.cls fun J => (y J).anti (hab J))).trans_lt (lt_add_of_pos_right _ hε)
  exact (left.eventually_lt right lt).mono fun J hJA => matrixInr J hJA.le
theorem tendstoGtLam8 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hφ : 0 ≤ φ) (hb : v.T.BddDegA n.pt.1 φ)
    (h0 : v.intE n = 0) (bot : ∀ J, χ J ⊥ = 0) (top : ∀ J, χ J ⊤ = 0) :
    Tendsto (fun J => ∫ a, χ J (((lam J : ℝ≥0)⁻¹ • y J).step a)) σ.𝒰 (𝓝 (v.b (idlInc 𝔘 lam y) n)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, hK, small⟩ := ((eventually_ge_atTop (c + 1)).and ((tendsto_const_div_atTop_nhds_zero_nat
    ((c + 1) * (2 * dist n L2Pt.o + 2 * φ))).eventually_lt_const (show 0 < ε / 3 by positivity))).exists
  have hK' : (c : ℝ) + 1 ≤ K := by exact_mod_cast hK
  have hLtOfLtOfLeEq_26 : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK'
  obtain ⟨δ, hδ, hFieldSimp⟩ : ∃ δ : ℝ, 0 < δ ∧ K * δ = c + 1 := ⟨(c + 1) / K, by positivity, by field_simp⟩
  have δ₁ : δ ≤ 1 := le_of_mul_le_mul_left (by rw [hFieldSimp, mul_one]; exact hK') hLtOfLtOfLeEq_26
  rw [← hFieldSimp, mul_assoc, mul_div_cancel_left₀ _ hLtOfLtOfLeEq_26.ne'] at small
  have opTgt := v.iocGrpOver (idealInclusionLam 𝔘 hl hy) hδ hφ h0 hb
    (C := fun i => 𝔘.cls fun J => (y J).step (i * δ * lam J))
    (fun i => idealInclusionLeCls 𝔘 hl hy (by push_cast; linarith)) (fun i => clsLeIdealInclusion 𝔘 hl hy _) (K := K) (by linarith)
  have sumsA := (tendsto_finsetSum (Finset.Ioc (-(K : ℤ)) K) fun i _ =>
    lim _ fun J => (hy J).1.2 (i * δ * lam J)).const_mul δ
  have hη : 0 < ε / 3 / (2 * (c + 1)) := by positivity
  filter_upwards [Metric.tendsto_nhds.1 sumsA (ε / 3) (by positivity), hl.lamNeZero,
    stepBoundAux_54 𝔘 lim (fun J => (hy J).1.smul (lam J : ℝ≥0)⁻¹) hb hη] with J h₁ ne evalBd
  have h₂ := (hy.exComputableCase J).stepIoc ((hy J).1.smul _).1 hδ hφ (χ J) (bot J) (top J) evalBd (K := K)
    (by linarith)
  have e : δ * (2 * K * (ε / 3 / (2 * (c + 1)))) = ε / 3 := by rw [← hFieldSimp]; field_simp
  have m : totalRank (A.M.Sub Unit) = 1 := A.mass
  simp only [L2F.stepEq_33 ne _ (_ * δ), m, mul_add δ, e] at h₂
  rw [Real.dist_eq, abs_lt] at h₁ ⊢
  rw [abs_le] at h₂ opTgt
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, opTgt.1, opTgt.2]
end Sum
theorem tendstoGtIoc_3 (hl : SignVec σ lam) {r : ℕ → ℕ} (hr : ∀ J, r J ≤ c * lam J) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 0)) : Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), FMS.rank ((y J).step i) * a J) / (lam J * σ.u J)) σ.𝒰 (𝓝 0) := by
  have lim := ha.abs.const_mul (2 * c : ℝ)
  rw [abs_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hl.lamNeZero] with J hJA
  have pos : (0 : ℝ) < lam J := by positivity
  have bound : ∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), FMS.rank ((y J).step i) ≤ 2 * c * lam J := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => (CRL.leTopNonnegLe _).trans (rangeLeAdd A J)).trans ?_
    have := hr J
    rw [nsmul_eq_mul, mul_one, Int.card_Ioc, mul_assoc]
    exact_mod_cast (by omega : ((r J : ℤ) - -(r J : ℤ)).toNat ≤ 2 * (c * lam J))
  rw [← Finset.sum_mul, mul_div_mul_comm, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun i _ => FMS.valNonneg5 _) pos.le)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 bound) (abs_nonneg _)
theorem tendstoGtIoc_2 (hl : SignVec σ lam) {l : SubMatrixWordWordData A σ} (h : l.WordCond) {r : ℕ → ℕ}
    (hy : ∀ J, A.IsFinGenerated (y J) ∧ BinFm.IntStep (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.scale (R.C.toLatSys.logIdx (R.U l)) (R.U l)) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 (R.C.toLatSys.logIdx (R.U l)))) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.suppGtLog (l.S J) (l.t J) ((y J).step i) -
      FMS.rank ((y J).step i) * a J)) / (lam J * σ.u J)) σ.𝒰 (𝓝 ((surjIffVal R 𝔘).b (idlInc 𝔘 lam y) n)) := by
  obtain ⟨mem, ⟨φ, hφ⟩, intE⟩ := h.U R
  let χ : ℕ → A.M.Sub Unit → ℝ := fun J U =>
    (d.suppGtLog (l.S J) (l.t J) U - FMS.rank U * d.ratDefect (l.S J) (l.t J)) / σ.u J
  have bot : ∀ J, χ J ⊥ = 0 := fun J => by simp [χ, d.suppGtLog_bot (l.word J), FMS.rank_bot]
  have top : ∀ J, χ J ⊤ = 0 := fun J => by simp [χ, d.topEq_25, show FMS.rank (⊤ : A.M.Sub Unit) = 1 from A.mass]
  have lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.StepGen (U J)) →
      Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (R.C.limTop2 ((surjIffVal R 𝔘).realize (𝔘.cls U)) n.pt.1)) := fun U hU => by
    obtain ⟨pure, rk⟩ := tendstoGt_14 R U hU
    rw [grpOverEq_16 R 𝔘 U hU, hn, ← neg_neg (R.C.toLatSys.logIdx _), CSys.add30 pure mem, neg_mul, mul_comm]
    exact ((tendstoGt_30 R h U hU).sub (rk.mul intE)).congr fun J => by simp only [χ]; ring
  have hb : R.C.BddDegA n.pt.1 (|φ| + |R.C.toLatSys.logIdx (R.U l)|) :=
    hn ▸ (CSys.BddDegA.mono hφ (le_abs_self φ)).rkEqSm (R.mem l) _
  have h0 : (surjIffVal R 𝔘).intE n = 0 := by
    change R.C.toLatSys.logIdx n.pt.1 = 0
    rw [hn, CSys.intE6 _ mem]
    simp
  have main := tendstoGtLam8 𝔘 (v := surjIffVal R 𝔘) lim hl (lamAux_36 hy) (by positivity) hb h0 bot top
  have diff : Tendsto (fun J => (d.ratDefect (l.S J) (l.t J) - a J) / σ.u J) σ.𝒰 (𝓝 0) := by
    simpa only [sub_div, sub_self] using intE.sub ha
  have sum := main.add (tendstoGtIoc_3 (y := y) hl (fun J => (hy J).2.2) diff)
  rw [add_zero] at sum
  refine sum.congr' (hl.lamNeZero.mono fun J hJA => ?_)
  simp only [L2F.stepEq_33 hJA]
  rw [Measure.integral_comp_mul_right (fun a => χ J ((y J).step a)), (hy J).2.1.stepEqIoc _ (bot J) (top J),
    abs_of_nonneg (by positivity), smul_eq_mul, ← Finset.sum_div, ← div_eq_inv_mul, div_div, mul_comm (σ.u J),
    ← add_div, ← Finset.sum_add_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => by ring)
theorem tendstoGtIoc (hl : SignVec σ lam) {l : SubMatrixWordWordData A σ} (h : l.WordCond) {r : ℕ → ℕ}
    (hy : ∀ J, A.IsFinGenerated (y J) ∧ BinFm.IntStep (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.scale (R.C.toLatSys.logIdx (R.U l)) (R.U l)) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.suppGtLog (l.S J) (l.t J) ((y J).step i) -
      FMS.rank ((y J).step i) * (R.C.toLatSys.logIdx (R.U l) * σ.u J))) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((surjIffVal R 𝔘).b (idlInc 𝔘 lam y) n)) :=
  tendstoGtIoc_2 R 𝔘 hl h hy n hn <| tendsto_const_nhds.congr' <|
    σ.atTopA.mono fun _ hu => (mul_div_cancel_right₀ _ hu.ne').symm
end SubMatrixWordWordData
end APF
end
end
/- P.M33273 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {d : ArakDeg A} (R : (liEqInl d σ).Real)
  {𝔏 : Type} [CRL 𝔏] (𝔘 : CRL.UFProd σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
  {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}
theorem tendstoGtLam_13 (hl : SignVec σ lam) {r' r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (h : ∀ J, A.IsFinGenerated (y J) ∧ A.IsFinGenerated (z J) ∧ BinFm.IntStep (y J) (r' J) ∧ BinFm.IntStep (z J) (r J) ∧
      r' J ≤ c * lam J ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => d.logBd16 (y J) (z J) (r' J) (r J) (x J) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((surjIffVal R 𝔘).b (idlInc 𝔘 lam y) ((surjIffVal R 𝔘).isUnitIffEval (ξ • idlInc 𝔘 lam z)))) := by
  obtain ⟨l, mulNegMulBound, hU, hb⟩ := exWittTruncate (d := d) R 𝔘 hl (c := c)
    (fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2⟩) hx
  have intE : R.C.toLatSys.logIdx (R.U l) = (ξ • idlInc 𝔘 lam z).mom1 := hU ▸ (surjIffVal R 𝔘).intE8 _
  have hz : A.SmSmH2 lam c z := lamAux_36 fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1⟩
  refine (tendstoGtIoc_2 R 𝔘 hl mulNegMulBound (c := c) (fun J => ⟨(h J).1, (h J).2.2.1, (h J).2.2.2.2.1⟩) _
    (by rw [intE, hU]; exact (surjIffVal R 𝔘).negNegStepEq _) (intE ▸ tendstoGtLog_13 𝔘 hl hz hx)).congr fun J => ?_
  simp only [hb J _ ((h J).1.2 _), ArakDeg.logBd16]
theorem iocBound_10 {ι : Type} [Fintype ι] {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} (h₀ : A.StepGen S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {y z : A.M.F} {r : ℕ} (hr : 1 ≤ r) (xEqZero : A.IsFinGenerated y) (sr8 : A.IsFinGenerated z)
    (hy : BinFm.IntStep y r) (hz : BinFm.IntStep z r) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.suppGtLog S₀ t (y.step i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.suppGtLog S₀ t (z.step i) -
        d.primesLog y z - 24 * lamBinEnt r * (4 * Fintype.card ι) ≤
      ∑ i ∈ Finset.Ioc (-((r + r : ℕ) : ℤ)) (r + r : ℕ), d.suppGtLog S₀ t ((APF.RMA.box y z).step i) := by
  have merge := d.toRHEqRank one_pos (Nat.one_le_cast.2 hr) xEqZero sr8 (suppMonomialIff.2 hy) (suppMonomialIff.2 hz)
    (fun U => d.suppGtLog S₀ t U + d.deg U) (by rw [d.suppGtLog_bot h₀, d.degEqZero, add_zero]) (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) (4 * Fintype.card ι) (by positivity)
    fun _ _ => d.degBoundAux_3 h₀ ht
  have D : ∀ {w : A.M.F} {r : ℕ}, BinFm.IntStep w r → d.D w = -∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.deg (w.step i) :=
    fun hw => by rw [ArakDeg.D, hw.stepEqIoc _ d.degEqZero d.degEqZero2]
  simp only [div_one, Nat.floor_natCast, one_mul, mul_one, Finset.sum_add_distrib] at merge
  rw [ArakDeg.primesLog, D hy, D hz, D (hy.castBox hz), lamBinEnt, Nat.cast_add, ← two_mul]
  linarith
theorem idealInclusionBound_7 (hl : SignVec σ lam) (hc : 1 ≤ c) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.primesLog (y J) (z J) ≤ κ * (lam J * σ.u J))
    {n : R.C.X} (hn : n ∈ points R) (h0 : R.C.toLatSys.logIdx n.pt.1 = 0) :
    (surjIffVal R 𝔘).b (idlInc 𝔘 lam y) n + (surjIffVal R 𝔘).b (idlInc 𝔘 lam z) n - κ ≤
      (surjIffVal R 𝔘).b (APF.RMA.box (idlInc 𝔘 lam y) (idlInc 𝔘 lam z)) n := by
  obtain ⟨l, mulNegMulBound, hU⟩ := hn
  rw [hU] at h0
  have lim : ∀ {c : ℕ} {w : ℕ → A.M.F} {r : ℕ → ℕ}, (∀ J, r J = c * lam J) → A.SmSmH2 lam c w → Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), d.suppGtLog (l.S J) (l.t J) ((w J).step i)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((surjIffVal R 𝔘).b (idlInc 𝔘 lam w) n)) := fun hr hw => by
    simpa only [h0, zero_mul, mul_zero, sub_zero] using tendstoGtIoc R 𝔘 hl mulNegMulBound
      (fun J => ⟨(hw J).1, hr J ▸ (hw J).2, (hr J).le⟩) n (by rw [h0, CSys.sId (R.mem l), hU])
  have err : Tendsto (fun J => 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine (UltrafilterFilterAtTopExpNonnegData.FilterCond_3.add l.rank (UltrafilterFilterAtTopExpNonnegData.FilterCond_3.algMapA6 hl.le c)).tendstoGt_6 (C := 96 * c) ?_
    filter_upwards [hl.lamNeZero] with J hJA
    have one : (1 : ℝ) ≤ (c * lam J : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos hc (Nat.pos_of_ne_zero hJA))
    have m₀ : (0 : ℝ) ≤ l.m J := Nat.cast_nonneg _
    have log : 0 ≤ Real.log (2 * (c * lam J : ℕ)) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg (by positivity), lamBinEnt, Nat.cast_add, ← one_mul (Real.log _)]
    gcongr <;> linarith
  have left := (((lim (fun _ => rfl) hy).add (lim (fun _ => rfl) hz)).sub_const κ).sub err
  rw [sub_zero] at left
  rw [← idealInclusionEq_7 𝔘 hl hy hz]
  refine le_of_tendsto_of_tendsto left (lim (r := fun J => c * lam J + c * lam J) (fun _ => (add_mul ..).symm)
    (hy.box hz)) ?_
  filter_upwards [h, hl.lamNeZero, mulNegMulBound.subEqTop_9, σ.atTopA] with J hκ hJA top hu
  have pos : (0 : ℝ) < lam J := by positivity
  have step := iocBound_10 (d := d) (l.word J) top (Nat.mul_pos hc (Nat.pos_of_ne_zero hJA)) (hy J).1 (hz J).1
    (hy J).2 (hz J).2
  have e : 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J =
      24 * lamBinEnt (c * lam J) * (4 * Fintype.card (Fin (l.m J))) / (lam J * σ.u J) := by
    rw [lamBinEnt, Fintype.card_fin, Nat.cast_mul]
    field_simp
    ring
  rw [e, ← mul_div_cancel_right₀ κ (mul_pos pos hu).ne', ← add_div, ← sub_div, ← sub_div]
  gcongr
  linarith
theorem idealInclusionBound (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.primesLog (y J) (z J) ≤ κ * (lam J * σ.u J))
    (n) (hn : n ∈ (surjIffVal R 𝔘).B) (h0 : (surjIffVal R 𝔘).intE n = 0) :
    (surjIffVal R 𝔘).b (idlInc 𝔘 lam y) n + (surjIffVal R 𝔘).b (idlInc 𝔘 lam z) n - κ ≤
      (surjIffVal R 𝔘).b (APF.RMA.box (idlInc 𝔘 lam y) (idlInc 𝔘 lam z)) n := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 (xMemClosure R hn h0)
  have cont : ∀ w, Tendsto (fun i => (surjIffVal R 𝔘).b w (a i)) atTop (𝓝 ((surjIffVal R 𝔘).b w n)) := fun w => by
    have opTgt := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul (2 * radius w)
    rw [mul_zero] at opTgt
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (surjIffVal R 𝔘).distH0 w (ha i).2 h0) opTgt)
  exact le_of_tendsto_of_tendsto' (((cont _).add (cont _)).sub_const κ) (cont _) fun i => idealInclusionBound_7 R 𝔘 hl
    (Nat.le_add_left 1 c) (hy.lam2 (Nat.le_add_right c 1)) (hz.lam2 (Nat.le_add_right c 1)) h (ha i).1 (ha i).2
end SubMatrixWordWordData
end APF
end
end
/- P.M03955 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)
theorem tendstoGtLam20 {𝒰 : Filter ℕ} {u lam : ℕ → ℕ} (hlam : Tendsto lam 𝒰 atTop)
    (hu : ∃ c : ℝ, ∀ᶠ J in 𝒰, (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Tendsto (fun J => lam J * Real.log (u J)) 𝒰 atTop := by
  obtain ⟨c, hc⟩ := hu
  have h₁ : Tendsto (fun J => (lam J : ℝ) * (1 / (|c| + 1))) 𝒰 atTop :=
    (tendsto_natCast_atTop_atTop.comp hlam).atTop_mul_const (by positivity)
  refine tendsto_atTop_mono' _ ?_ h₁
  filter_upwards [hc, hlam.eventually_ge_atTop 1] with J hJA h1
  have h1Impl : (1 : ℝ) ≤ lam J := by exact_mod_cast h1
  have hl : 0 ≤ Real.log (u J) := Real.log_natCast_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self c]
theorem lamAux_34 (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u lam : ℕ → ℕ)
    (hlam : Tendsto lam 𝒰 atTop) (hu : ∃ c : ℝ, ∀ᶠ J in (𝒰 : Filter ℕ), (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Nonempty (d.UltrafilterLamPlaceClsData 𝒰 u lam) := by
  let σ : UltrafilterFilterAtTopExpNonnegData := ⟨𝒰, h𝒰, fun J => lam J * Real.log (u J), tendstoGtLam20 hlam hu⟩
  have hl : SubMatrixWordWordData.SignVec σ lam := ⟨hlam, hu.imp fun c hc => hc.mono fun J hJA => by
    have := mul_le_mul_of_nonneg_left hJA (Nat.cast_nonneg (α := ℝ) (lam J))
    change (lam J : ℝ) ^ 3 ≤ c * (lam J * Real.log (u J))
    nlinarith⟩
  have e : ∀ J, (lam J : ℝ) ^ 2 * Real.log (u J) = lam J * σ.u J := fun J => by simp only [σ]; ring
  obtain ⟨R⟩ := (SubMatrixWordWordData.liEqInl d σ).localNeZero2
  obtain ⟨𝔏, _, ⟨𝔘⟩⟩ := CRL.subGt σ.𝒰 (fun _ => A.M.Sub Unit) 1 (SubMatrixWordWordData.rangeLeAdd A)
  obtain ⟨a, ha⟩ := SubMatrixWordWordData.subEqApp R
  obtain ⟨mv, algMap147⟩ := a.existsToFunInvFun
  have zMod_5 : ∀ c y (g : ℕ → renamingGroup MAI), A.SmSmH2 lam c y → ∀ n,
      (SubMatrixWordWordData.surjIffVal R 𝔘).isUnitIffEval (SubMatrixWordWordData.idlInc 𝔘 lam fun J => A.toGsGeo.actFil (g J) (y J)) =
        a.shiftBdSubty g ((SubMatrixWordWordData.surjIffVal R 𝔘).isUnitIffEval (SubMatrixWordWordData.idlInc 𝔘 lam y)) ∧
      (SubMatrixWordWordData.surjIffVal R 𝔘).b (SubMatrixWordWordData.idlInc 𝔘 lam fun J => A.toGsGeo.actFil (g J) (y J)) (a.shiftBdSubty g n) =
        (SubMatrixWordWordData.surjIffVal R 𝔘).b (SubMatrixWordWordData.idlInc 𝔘 lam y) n := fun c y g hy n => by
    obtain ⟨γ₀, γ, h₀, h₁, -, h₂⟩ := SubMatrixWordWordData.clsEq_4 R 𝔘 a ha g
    have : (SubMatrixWordWordData.idlInc 𝔘 lam fun J => A.toGsGeo.actFil (g J) (y J)) = γ (SubMatrixWordWordData.idlInc 𝔘 lam y) :=
      L2F.ext (funext fun β => by rw [h₁, SubMatrixWordWordData.idealInclusionEq_18 𝔘 hl hy g h₀])
    rw [this]
    exact h₂ _ n
  refine ⟨{ 𝔏 := 𝔏, v := SubMatrixWordWordData.surjIffVal R 𝔘, cls := SubMatrixWordWordData.idlInc 𝔘 lam, mv := mv
            subsemiringDepMemOfEqOfMemMem := fun g n hn => (algMap147 g n).symm ▸ SubMatrixWordWordData.closureMembership R a ha g hn
            hIntegralEqEq := fun g n => (algMap147 g n).symm ▸ a.intE g n.pt.2
            oEq := fun g => (algMap147 g _).trans (a.baseActEq g)
            tendstoGtMatrix_4 := fun c y z => SubMatrixWordWordData.tendstoGtMatrix_4 𝔘 hl
            tendstoGtLam_10 := fun c y => SubMatrixWordWordData.tendstoGtLam_10 𝔘 hl
            idealInclusionEq_7 := fun c y z => SubMatrixWordWordData.idealInclusionEq_7 𝔘 hl
            tendstoGtDist_4 := fun c y z ξ hy hz => SubMatrixWordWordData.tendstoGtDist_4 𝔘 hl hy hz ξ
            artinLSeriesEq := fun c y g hy => (zMod_5 c y g hy L2Pt.o).1.trans (algMap147 g _).symm
            sumCongrEq := fun c y g n hy => (algMap147 g n).symm ▸ (zMod_5 c y g hy n).2
            naturalAux_18 := fun c y z r' r x ξ h hx => ?_
            lamAux_30 := fun c y z κ hy hz h => SubMatrixWordWordData.idealInclusionBound R 𝔘 hl hy hz (by simpa only [e] using h) }⟩
  simp only [e]
  refine SubMatrixWordWordData.tendstoGtLam_13 R 𝔘 hl h (hx.congr' ?_)
  filter_upwards [hlam.eventually_ge_atTop 1] with J h1
  have : (lam J : ℝ) ≠ 0 := by positivity
  simp only [σ]
  rw [mul_div_mul_left _ _ this]
end ArakDeg
end APF
end
end
/- P.M54562 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable {A : AGG} {k : ℕ}
end AGG
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) (C : ℝ)
private theorem logBound_121 {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr
theorem atTopLogCond : ∀ᶠ C in atTop, d.Log6 C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E ν e he
  linarith [RedEmptyLeft.logBd59 E d ν he, logBound_121 hC E.H e]
private theorem logBound_49 {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : SuppDeg A k) (hR : 1 ≤ E.sumR) {e : ℕ}
    (he : e ≤ 2 * E.sumR + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.localDefect P (RedEmptyLeft.generalAdj E e) (RedEmptyLeft.numSpan E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := by
  have law := RedEmptyLeft.logLeDeg E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (finA E.toData E.fin e), logBound_121 hC E.H E.sumR]
theorem atTopAux_5 : ∀ᶠ C in atTop, d.LogDeg C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E e he hR
  refine ⟨?_, fun P => A.localDefect P (RedEmptyLeft.generalAdj E e) (RedEmptyLeft.numSpan E e), fun _ => ENNReal.toReal_nonneg,
    d.logBound_49 hC E hR he, fun P E' h => RedEmptyLeft.subBd10 E d h e⟩
  have law := RedEmptyLeft.logLeDeg E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [logBound_121 hC E.H E.sumR]
theorem atTopAux_10 : ∀ᶠ C in atTop, d.EvalPrimes C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E
  refine ⟨RedEmptyLeft.evalA2 E, RedEmptyLeft.evalNonnegA E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => RedEmptyLeft.powEqEval E h hp hp', fun p hp => RedEmptyLeft.dist31 E h hp⟩⟩
  have powNeZero := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (RedEmptyLeft.evalLeRange E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at powNeZero
  rw [Finset.sum_comm] at powNeZero
  refine powNeZero.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj => d.logBound_49 hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
end ArakDeg
end APF
end
end
/- P.M40697 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA BinFm
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K}
private theorem submonoidEndBound_18 (x y : monEnd2 (Frobenius.ackMem K) M) (T : Finset K) :
    monEnd2.rHEqSupp (x ⊔ y) + monEnd2.rHEqSupp (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal
      (val (monEnd2.ev (s : OnePoint K) x ⊓ monEnd2.ev (s : OnePoint K) y) - val (x ⊓ y)) ≤ monEnd2.rHEqSupp x + monEnd2.rHEqSupp y := by
  have h := monEnd2.drop x y (T.map ⟨_, OnePoint.coe_injective⟩)
  rwa [Finset.sum_map] at h
private def push (φ : M.toSMS.Hom M.toSMS) (hφ : ∀ A : M.Sub Unit, FMS.rank (M := M) (φ.app Unit A) = FMS.rank A) :
    BoundedLatticeHom (monEnd2 (Frobenius.ackMem K) M) (monEnd2 (Frobenius.ackMem K) M) where
  toFun := monEnd2.hom φ hφ
  map_sup' := monEnd2.monotoneLeMapSupEq φ hφ
  map_inf' := monEnd2.monotoneMapInfLeEq φ hφ
  map_top' := monEnd2.sMonEqTop2 φ hφ
  map_bot' := CRL.aEqBot (by rw [monEnd2.sMonAppEq, CRL.val_bot])
private theorem submonoidEndEqStep (c : SaturatedFil M) (s : K) (a : ℝ) :
    monEnd2.ev (s : OnePoint K) ((c.sMonEnd3 (Frobenius.ackMem K) 0).step a) = (c.fiber (s, 1)).step a := rfl
private theorem submonoidEndLeENNReal (c : SaturatedFil M) :
    ∫⁻ a, monEnd2.rHEqSupp ((c.sMonEnd3 (Frobenius.ackMem K) 0).step a) ≤ ENNReal.ofReal c.rHEqSupp := by
  obtain ⟨fin, le⟩ := c.matRealLe (Λ := Frobenius.ackMem K) 0
  rw [Frobenius.ackMembershipEqOne, NNReal.coe_one, div_one] at le
  exact (ENNReal.ofReal_toReal fin).ge.trans (ENNReal.ofReal_le_ofReal le)
private theorem sMonEnd (s : OnePoint K) (U : M.Sub Unit) (x : monEnd2 (Frobenius.ackMem K) M) :
    monEnd2.intSubr s (L2F.ofLatEl U) x = val (U ⊓ monEnd2.ev s x) := by
  rw [monEnd2.matrixEq_154 s (a := 0) (L2F.stepEqTop U le_rfl)
    (fun b hb => L2F.stepEqBot3 U (by simpa using hb)), L2F.mat29, inf_comm]
  rfl
private theorem submonoidEndLeMatrix_6 {k : ℕ} (D : Data M k) (U : Fin k → M.Sub Unit) (c : Fin k → K)
    (hz : ∀ v, D.z v = L2F.ofLatEl (U v)) (hg : ∀ v, D.g v = toZeroMat (c v : OnePoint K)) {x : monEnd2 (Frobenius.ackMem K) M}
    (hx : monEnd2.rHEqSupp x ≠ ∞) : ∑ v, val (U v ⊓ monEnd2.ev (c v : OnePoint K) x) - (monEnd2.rHEqSupp x).toReal ≤
      cPair (L2F.ofLatEl x) (D.saturatedFil.sMonEnd3 (Frobenius.ackMem K) 0) := by
  classical
  let nd : Fin k → OnePoint K := fun v => c v
  have inj : Function.Injective nd := fun v w e => by
    by_contra ne
    exact D.pairwise_point_ne ne (by rw [hg, hg, show (c v : OnePoint K) = c w from e, mul_comm])
  have zero : ∀ v, D.degNeEval v (homCoords (nd v)) = 0 := fun v => by simp [Data.degNeEval, hg, nd, toZeroMat, homCoords]
  have H := D.eEnd (Frobenius.ackMem K) (Finset.univ.map ⟨nd, inj⟩) (Function.extend nd D.z fun _ => 0) nd
    (fun v => by simp) zero (fun v => (inj.extend_apply _ _ v).symm)
  have h := H.submonoidEndLeMatrix_3 hx
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, inj.extend_apply, hz, sMonEnd] at h
  exact h
theorem submonoidEndAckMembership {K : Type} [Field K] [Infinite K] (M : FMS.{0} K) (hM : M.mass = 1) :
    Nonempty (SubHom M hM) :=
  ⟨{ S := monEnd2 (Frobenius.ackMem K) M
     hOneEq_3 := monEnd2.matEqRange.trans hM
     ev := fun s => monEnd2.ev (s : OnePoint K)
     evalEqEval2 := fun s => monEnd2.evalEqEval2 (s : OnePoint K)
     specMapEq_4 := fun s => monEnd2.sMonEqTop (s : OnePoint K)
     coeffEqSupp := monEnd2.bddHomSub _ M
     hUEq := fun _ _ => rfl
     dg := monEnd2.rHEqSupp
     valEqZero43 := monEnd2.valEqZero43
     cBd2 := monEnd2.cBd2
     drop := submonoidEndBound_18
     push := fun φ hφ =>
       ⟨push φ (hφ Unit), monEnd2.sMonAppEq φ (hφ Unit), fun _ _ => rfl, monEnd2.genSubmonoidEndLe φ (hφ Unit)⟩
     hn := fun D => ⟨D.saturatedFil.sMonEnd3 (Frobenius.ackMem K) 0, submonoidEndEqStep D.saturatedFil, submonoidEndLeENNReal D.saturatedFil,
       fun U c hz hg _ hx => submonoidEndLeMatrix_6 D U c hz hg hx⟩ }⟩
end APF.ResGeo
end
end

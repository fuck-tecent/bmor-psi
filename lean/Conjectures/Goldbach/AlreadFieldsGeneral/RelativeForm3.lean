import Conjectures.Goldbach.AlreadFieldsGeneral.RelativeForm2

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M25800 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam
  Arithmetic.submoduleMatrix.RationalPointAux modularCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open AbcStatement (ht)
open Arithmetic.V.AlgOfSizeQuotOfSizeCond (specialize MvPDen MvPolyHomogCond_5 LeadInlCarrier InrInlCarrier XEqGetCond)
open Arithmetic.V.EffectiveForm (BddDegA NumberFieldQuotOfSizeCond)
open Fintype (card)
/-- 要求幂的上界。 -/
def EffectiveFormCond_2 : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), MatIsSymmCases a G G' → ∀ s n k c N : ℕ, n ≤ a → k ≤
    s → c ≤ s →
  N ≤ G (EffectiveForm.MatFld.EffectiveFormLiftCond.hcoverAux G (s + a) + (s + a) + n * k) →
  G (G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) + 8 * (s + a + 1) ^ 2) +
    (c + 3 + (4 * N + 1) * s + 1) ≤ G' s
/-- 要求B'。 -/
def IdealMvPolyCond_39 : Prop := NumberFieldLogFinrankCond → NumberFieldAbcStatementCond →
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e k' K B B' N : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ LeadInlCarrier (σ ⊕ ν) φ) ℤ)
    (num : InrInlCarrier ζ φ → MvPolynomial (Option γ ⊕ LeadInlCarrier (σ ⊕ ν) φ) ℤ) (δ C H r ρ ρ' : ℝ),
  XEqGetCond 𝒜 (n * k) e den cof num →
  (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, AevalCond_2 I c → SubfieldMvPolyCond 𝒜 p n k e c) →
  (Nonempty φ → ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (ResGeo.PFC p))
    (c : γ → WittVector p (ResGeo.PFC p)), (∀ g, c' (some g) = c' none * c g) →
        SubfieldMvPolyCond 𝒜 p n k e c →
    ∀ (τ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
        (∀ f, τ (.inl (LeadInlCarrier.polynomialMvPoly_5 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ K, MvPDen p _ n (specialize c' den) (fun l => specialize c' (num l)) LeadInlCarrier.isOfFinOrderEqValuationEq
        (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k'') →
  (∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), cfAux_2 F ≤ J →
        (∀ f i, ht (z f i) ≤ H * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ H * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n' : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (mes22 ν₁ : ℝ),
      (∀ f s, n' f s ≠ 0 ∧ localHeight (n' f s) ≤ mes22 ∧ ∀ i, (w f s i : F) = n' f s * z f i ∧
          localHeight (w f s i) ≤ mes22) ∧
      (∀ f, localHeight (y f) ≤ ν₁ ∧ localHeight (g f) ≤ N * J) ∧ mes22 ≤ N * J ∧ ν₁ ≤ N * J ∧ U ≠ 0 ∧ localHeight U ≤
          N * J ∧ M ≠ 0 ∧
      localHeight M ≤ N * cfAux_2 F ∧ localHeight μ ≤ N * J ∧ ∑ f, (y f : F) * n' f true ^ (n * k) / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n' f true ^ (n * k) / β f =
        U * (∑ f, (g f : F) * n' f false ^ (n * k) / β f + μ * ∑ f,
            (y f : F) * n' f true ^ (n * k) / β f) ∧
      ν₁ + (n * k : ℕ) * mes22 + infinitePlaceMult_2 β a b / finrank ℚ F ≤ normFinrank U + N * cfAux_2 F) →
  (∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : Option γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolyMonData den num k' B ρ' J c z τ M → 0 ≤ γ' → (γ' + 1 / k') * J ≤
        normFinrank (z (.inl (.inr (.inr 0)))) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittField p), k' < p → IsUnit (s M) →
      MvPDen p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) LeadInlCarrier.isOfFinOrderEqValuationEq
          (.inr (.inr 0))
        τ γ' e k') →
    MvPolyHomogCond_5 e (r * J) fun i => z (.inl (LeadInlCarrier.isOfFinOrderEqValuationEq i))) →
  (∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F), 1 ≤ J →
    (∀ g, ht (c g) ≤ J) → (∀ l, ht (t l) ≤ C * J) → ht ϑ ≤ C * J →
    (∀ f i, ht (evalOver c t ϑ (𝒜.z f i) / evalAt c t 𝒜.D) ≤ H * J) ∧
      ∀ f, ht (evalOver c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) ≤ H * J) →
  0 < B' → B ≤ B' → K ≤ k' → k + 1 ≤ k' → N ≤ k' → (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' → card γ + 2 ≤
      k' → 2 ≤ k' * δ →
  0 < ρ → ρ ≤ 1 → (card γ + 2) * ρ ≤ ρ' → 4 * N * ρ ≤ δ →
  ExplicitInequalitiesCore.NumberFieldInfinitePlaceCond_3 𝒜 I e B' δ C r ρ
/-- 要求该结论。 -/
def ArithRelativeFormCond_15 : Prop := EffectiveFormCond_2 → IdealMvPolyCond_39 → ExplicitInequalitiesEffectiveForm
end Arithmetic.RelativeForm
end
end

/- P.M41117 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam modularCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open Fintype (card)
/-- 由整数约束推出和式的上界。 -/
private theorem addBound_4 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : b + 2 ≤ G b := by
  have h : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (pow_pos (by omega : 0 < a + 10) 2).ne' _
  exact (by omega : b + 2 ≤ a + b + 2).trans (h.trans (hG.2 b))
/-- 由整数约束推出幂的上界。 -/
private theorem cardLeAnalyticAt {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (m : ℕ) : (m + 2) ^ 3 ≤ G m := by
  have h3 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      ((by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  exact h3.trans (h4.trans (hG.2 m))
/-- 由多项式不等式推出乘积的上界。 -/
private theorem logBound_6 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatIsSymmCases a G G') (y : ℕ) :
    (2 * y + 3) * G y + 1 ≤ G' y := by
  have hm := addBound_4 hS.1 y
  have hidAux : id ≤ G := fun x => (by omega : x ≤ x + 2).trans (addBound_4 hS.1 x)
  have e : (G y + 2) ^ 3 = G y ^ 3 + 6 * (G y * G y) + 12 * G y + 8 := by ring
  have h1 : (2 * y + 3) * G y + 1 ≤ (G y + 2) ^ 3 := by rw [e]; nlinarith [Nat.zero_le (G y ^ 3)]
  calc (2 * y + 3) * G y + 1 ≤ G (G y) := h1.trans (cardLeAnalyticAt hS.1 _)
    _ = G^[2] y := rfl
    _ ≤ G^[7] (G^[2] y) := Function.id_le_iterate_of_id_le hidAux 7 _
    _ = G^[9] y := (Function.iterate_add_apply G 7 2 y).symm
    _ ≤ G' y := hS.2 y
/-- 由多项式不等式推出G'的上界。 -/
private theorem hmonoLeTransLe {a : ℕ} {G G' : ℕ → ℕ} (hS : MatIsSymmCases a G G') (y : ℕ) : G y ≤ G' y := by
  have h := logBound_6 hS y
  nlinarith
/-- 由多项式不等式推出乘积的上界。 -/
private theorem cardLePow {k y : ℕ} (hk : 0 < k) : 4 * k * (y + k) + 2 ≤ (k + 2) ^ (2 * y + 3) := by
  have hA : y + 1 ≤ (k + 2) ^ y :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) y)
  have e : (k + 2) ^ (2 * y + 3) = (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hyk : y + k ≤ (y + 1) * (k + 1) := by nlinarith
  have hsq : 1 ≤ (y + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hk3 : 4 * k * (k + 1) + 2 ≤ (k + 2) ^ 3 := by
    have e3A : (k + 2) ^ 3 = k ^ 3 + 6 * (k * k) + 12 * k + 8 := by ring
    rw [e3A]
    nlinarith [Nat.zero_le (k ^ 3)]
  calc 4 * k * (y + k) + 2 ≤ 4 * k * ((y + 1) * (k + 1)) + 2 := by gcongr
    _ ≤ (4 * k * (k + 1) + 2) * (y + 1) ^ 2 := by
        have hy2 : y + 1 ≤ (y + 1) ^ 2 := by nlinarith
        have h4 := Nat.mul_le_mul_left (4 * k * (k + 1)) hy2
        have e4 : 4 * k * ((y + 1) * (k + 1)) = 4 * k * (k + 1) * (y + 1) := by ring
        rw [e4, add_mul]
        omega
    _ ≤ (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by gcongr
    _ = (k + 2) ^ (2 * y + 3) := e.symm
/-- 由多项式不等式推出幂的上界。 -/
private theorem finrankBound_8 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatIsSymmCases a G G') {k y : ℕ} (hk : 0 < k) :
    (4 * k * (y + k) + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := by
  have h1 : (4 * k * (y + k) + 2) ^ G y ≤ (k + 2) ^ ((2 * y + 3) * G y) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (cardLePow hk) _
  have h2 : (k + 2) ^ ((2 * y + 3) * G y) + 1 ≤ (k + 2) ^ ((2 * y + 3) * G y + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow ((2 * y + 3) * G y) (k + 2) (by omega)
    nlinarith
  exact (Nat.add_le_add_right h1 1).trans
    (h2.trans (Nat.pow_le_pow_right (by omega) (logBound_6 hS y)))
/-- 化简后证明秩为零。 -/
private theorem normFinrankEqZero (F : Type) [Field F] [NumberField F] : normFinrank (0 : 𝓞 F) = 0 := by
  simp [normFinrank, Arithmetic.intHt]
/-- 清分母后证明该结论。 -/
theorem hcalcCard_2 : ExplicitInequalitiesEffectiveForm_2 := by
  intro hframesAux a G G' hS hcalc ι κ _ _ n s k hn hk
  set y := card ι + card κ + n + s with cardAux_146
  set b := y + k with hcposAux_3
  set c := 4 * k with submAux_696
  have hc : 0 < c := by omega
  have hkbCore : k ≤ b := by omega
  have hKBound : k ≤ c * b := hkbCore.trans (Nat.le_mul_of_pos_left b hc)
  have hIsIntegralEq : y ≤ c * b := (by omega : y ≤ b).trans (Nat.le_mul_of_pos_left b hc)
  have hT : (c * b + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := finrankBound_8 hS hk
  set Q : ℕ := (c * b + 2) ^ G y with hcposAux_4
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ : (0 : ℝ) < Q + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hT
  intro F _ _ J z r u g τ γ M hslCore hz hr hg hM hMJ
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  obtain ⟨-, hPowEqMatrix⟩ := hframesAux F
  have hL1Aux : 1 ≤ logFinrank (G y) F := (hPowEqMatrix (G y)).1
  have hmono : logFinrank (G y) F ≤ logFinrank (G' y) F := (hPowEqMatrix (G y)).2.2 _ (hmonoLeTransLe hS y)
  have hMulEqLeMulOfOneLeRight_2 := scale _ hslCore
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have hJ0Aux : 0 < J := by linarith
  have hk1Aux : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 4 * k := by rw [submAux_696]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have hJJ : J ≤ c * J := by nlinarith
  have hbkAux : (k : ℝ) ≤ b := by exact_mod_cast hkbCore
  have hMulDistinct_2 : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  have hFieldTermLeMul : ((c * b + 2 : ℕ) : ℝ) ^ G y * logFinrank (G y) F ≤ c * J := by
    have e : ((c * b + 2 : ℕ) : ℝ) ^ G y = Q := by rw [hcposAux_4]; push_cast; ring
    rw [e]
    nlinarith
  have hC := hcalc F ι κ n s y (c * b) (c * J) le_rfl hIsIntegralEq hn (by exact_mod_cast hFieldTermLeMul)
  obtain ⟨p, hp, σ, hPDvdM, hkp, mvPolyAux_1019⟩ :=
    hC z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans hKBound, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ localHeight ((r i).coeff a) := Arithmetic.modularCard.valueNonneg_7 _
      have h2 : (Q : ℝ) * localHeight ((r i).coeff a) ≤ J := by nlinarith
      exact_mod_cast h2.trans hJJ)
    (fun j hj => by
      obtain ⟨hg1, hValueNonneg_24, hγ⟩ := hg j hj
      refine ⟨hg1.trans hKBound, fun h0 => ?_, div_nonneg hValueNonneg_24 hcpos.le, ?_⟩
      · rw [h0, normFinrankEqZero, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (normFinrank (z (u j)) / (c * J)) =
            (g j * (normFinrank (z (u j)) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [hMulDistinct_2]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hbkAux hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [hMulDistinct_2]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) hJJ hJ0Aux.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, hPDvdM, lt_of_le_of_lt hKBound hkp, fun P hP =>
    mvPolyAux_1019 P (Arithmetic.submoduleMatrix.Core.nullBound_2 p _ n hKBound hcpos _ _ γ _ s hP)⟩
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam
  Arithmetic.submoduleMatrix.RationalPointAux modularCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open Arithmetic.V.AlgOfSizeQuotOfSizeCond (specialize SubmDenCond MvPDen MvPolyHomogCond_5)
open Arithmetic.V.EffectiveForm (BddDegA)
open Fintype (card)
namespace EffectiveFormExplicitInequalities
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_231 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
        (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))
/-- 由多项式不等式推出乘积的上界。 -/
theorem mulBoundAux_164 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := powBoundAux_231 hG x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega
/-- 由多项式不等式推出乘积的上界。 -/
theorem addLePow_34 {k t y : ℕ} (hk : k ≤ y) (ht : t ≤ y) : k * (k * t + 1) ≤
    (y + 2) ^ 4 := by
  have h1 : k * t ≤ y * y := Nat.mul_le_mul hk ht
  have h2 : k * (k * t + 1) ≤ y * (y * y + 1) := Nat.mul_le_mul hk (by omega)
  refine h2.trans ?_
  nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]
end EffectiveFormExplicitInequalities
open EffectiveFormExplicitInequalities Arithmetic.V.EffectiveForm.MatFld.LiftCond_15 in
/-- 用反证法证明该结论。 -/
theorem hstepNumBound_2 : EffectiveFormExplicitInequalities := by
  intro hL a G G' hstepA numBoundAux bound filter2 γ α β σ _ _ _ _ den num e u n k κ g Q r hσ hn hk hg
      hden hnum hr
  classical
  have hG := hstepA.1
  have hmono := hG.1
  have hdegAux : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have coeffAux_54 : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, hkill⟩ := numBoundAux n g hn
  set A : ℕ := k * (k * t + 1) with hA
  obtain ⟨E, k', naturalAux_42, hk'⟩ := hkill k κ A
  set valLtIsAlg : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + A + A + κ + E + card γ + card α + card β + card σ ≤ valLtIsAlg := by omega
  obtain ⟨ρ, hρ, hmainA⟩ := filter2 γ α β σ den num e u n (max k k') A A κ E valLtIsAlg Q r hσ hn hsize
    (boundedDegree hden (by omega)) (fun l => boundedDegree (hnum l) (by omega)) hr
  have h1 := mulBoundAux_164 hG g
  have h2 := mulBoundAux_164 hG (G g)
  have h3 := mulBoundAux_164 hG (G (G g))
  have h4 := mulBoundAux_164 hG (G (G (G g)))
  have h5 := mulBoundAux_164 hG (G (G (G (G g))))
  have h6Aux := mulBoundAux_164 hG (G (G (G (G (G g)))))
  have h7 := mulBoundAux_164 hG (G (G (G (G (G (G g))))))
  have h8Aux := mulBoundAux_164 hG (G (G (G (G (G (G (G g)))))))
  have h9Aux := mulBoundAux_164 hG (G (G (G (G (G (G (G (G g))))))))
  have ht2Aux : t ≤ G (G g) := ht.trans (hmono (by omega))
  have hA3 : A ≤ G (G (G g)) := (addLePow_34 (by omega) ht2Aux).trans (powBoundAux_231 hG _)
  have hsum : n + g + k + κ + A ≤ G (G (G (G g))) := by omega
  have hAddEqHmono : E + k' ≤ G (G (G (G (G g)))) := naturalAux_42.trans (hmono hsum)
  have hPosOfMulPosRight : valLtIsAlg ≤ G (G (G (G (G (G g))))) := by omega
  have coefficientNormAux_5 : G valLtIsAlg ≤ G' g := by
    refine (hmono hPosOfMulPosRight).trans (le_trans ?_ (hstepA.2 g))
    have intermediateFieldIndepCondMap : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [intermediateFieldIndepCondMap]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G valLtIsAlg := by positivity
  have kAux : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) coefficientNormAux_5) kAux.le), ?_⟩
  intro F _ _ J γ' c z τ M hP hγ hnorm hfam
  have hJA : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.logA)) kAux.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (modularCard.valueNonneg_7 (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have hk0Aux : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine hmainA F J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (AllDegreesForm.IsCMCondIsAlgebraicCond.ExplicitInequalitiesCore.EffectiveFormLiftCond_3.denNum_9 hL hP (le_max_left _ _) coefficientNormAux_5 hJA.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (A : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp hPDvdM hProdEqDerivation
    exact denNum_2 (hk' p (ResGeo.PFC p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (hdegAux _ _)
          (fun l => coeffAux_54 l _ _) hProdEqDerivation hτ
      (hfam p s (lt_of_le_of_lt (le_max_left _ _) hp) hPDvdM)) (le_max_right _ _)
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux modularCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open AbcStatement (ht)
open Arithmetic.V.AlgOfSizeQuotOfSizeCond (specialize MvPDen MvPolyHomogCond_5 LeadInlCarrier InrInlCarrier XEqGetCond)
open Arithmetic.V.EffectiveForm (BddDegA NumberFieldQuotOfSizeCond)
open Arithmetic.V.EffectiveForm.MatFld.EffectiveFormLiftCond (hcoverAux boundedDegree boundedDegree_12 evalDerivationLeMul)
open Fintype (card)
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addLePow_119 {s : ℕ} (hs : 1 ≤ s) :
    s * s + 2 * s + 2 ≤ (s + 1) ^ 4 := by
  have h4 : 4 ≤ (s + 1) ^ 2 := by nlinarith
  have h : (s + 1) ^ 4 = (s + 1) ^ 2 * (s + 1) ^ 2 := by ring
  nlinarith [Nat.mul_le_mul_right ((s + 1) ^ 2) h4]
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addLePow_99 (s : ℕ) : 2 * (s * s) + 10 * s + 6 ≤ 8 * (s + 1) ^ 2 := by
  nlinarith
/-- 逐步推得幂的上界。 -/
private theorem powBoundAux_409 {P : ℝ} (hP : 2 ≤ P) (X : ℕ) : (X : ℝ) ≤ P ^ X :=
  calc (X : ℝ) ≤ 2 ^ X := by exact_mod_cast X.lt_two_pow_self.le
    _ ≤ P ^ X := pow_le_pow_left₀ (by norm_num) hP X
/-- 用反证法证明幂至少为一。 -/
private theorem oneLeMin {P ρ' δ : ℝ} {E T c N g : ℕ} (hP : 2 ≤ P)
    (hLamBd4 : 1 ≤ P ^ E * ρ') (hOneBound_51 : 1 ≤ (g : ℝ) * δ) (hT : E + (c + 3 + (4 * N + 1) * g + 1) ≤ T) :
    1 ≤ P ^ T * min 1 (min (ρ' / (c + 3)) (δ / (4 * N + 1))) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = c + 3 + (4 * N + 1) * g + 1 := ⟨_, rfl⟩
  rw [← hX] at hT
  have hP1 : 1 ≤ P := by linarith
  have hpreimageSub : 1 ≤ P ^ E := one_le_pow₀ hP1
  have hXR : (X : ℝ) = c + 3 + (4 * N + 1) * g + 1 := by rw [hX]; push_cast; ring
  have hPdimT : P ^ E * X ≤ P ^ T :=
    calc P ^ E * X ≤ P ^ E * P ^ X :=
          mul_le_mul_of_nonneg_left (powBoundAux_409 hP X) (by positivity)
      _ = P ^ (E + X) := (pow_add _ _ _).symm
      _ ≤ P ^ T := pow_le_pow_right₀ hP1 hT
  have hδ : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have hValuePos_38 : 0 < ρ' := by
    by_contra h
    have : P ^ E * ρ' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hT0Aux : 0 ≤ P ^ T := by positivity
  rw [mul_min_of_nonneg _ _ hT0Aux, mul_min_of_nonneg _ _ hT0Aux, mul_one]
  refine le_min (one_le_pow₀ hP1) (le_min ?_ ?_)
  · have hc : (0 : ℝ) < c + 3 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hc, one_mul]
    have h1 : P ^ E * X * ρ' ≤ P ^ T * ρ' := mul_le_mul_of_nonneg_right hPdimT hValuePos_38.le
    have h2 : (X : ℝ) * 1 ≤ X * (P ^ E * ρ') :=
      mul_le_mul_of_nonneg_left hLamBd4 (Nat.cast_nonneg X)
    have h3 : (0 : ℝ) ≤ (4 * N + 1) * g := by positivity
    linear_combination h1 + h2 + h3 - hXR
  · have hN : (0 : ℝ) < 4 * N + 1 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]
    have h1 : P ^ E * X * δ ≤ P ^ T * δ := mul_le_mul_of_nonneg_right hPdimT hδ.le
    have h2 : 1 * ((X : ℝ) * δ) ≤ P ^ E * (X * δ) :=
      mul_le_mul_of_nonneg_right hpreimageSub (by positivity)
    have h3 : (0 : ℝ) ≤ (c + 3 + 1) * δ := by positivity
    have h4 : ((4 : ℝ) * N + 1) * 1 ≤ (4 * N + 1) * (g * δ) :=
      mul_le_mul_of_nonneg_left hOneBound_51 hN.le
    have h5 : (X : ℝ) * δ = (c + 3 + 1) * δ + (4 * N + 1) * (g * δ) := by rw [hXR]; ring
    linear_combination h1 + h2 + h3 + h4 - h5
/-- 用反证法证明该结论。 -/
theorem levelsConclusion : ArithRelativeFormCond_15 := by
  intro levels conclusion scale denominator a G G' hS trueGt merge matrixCard input levelsConclusion_2 quot
    γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g Q δ C r hW hn hCardEq_20 hpostAux idealSpan_48 hsize hcover hδ hC hr
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have hValueNonneg : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g + a := by rw [Fintype.card_sum]; omega
  have hsq := addLePow_119 (s := g + a) (by omega)
  obtain ⟨den, cof, num, hDenCof, hInrEq_14, hBoundedDegreeEq_6, hpres⟩ :=
    matrixCard γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + n * k) hW (by omega) (boundedDegree_12 hcover (by omega))
  obtain ⟨infinitePlaceAux_43, hgICore⟩ : ∃ infinitePlaceAux_43 : ℕ, infinitePlaceAux_43 = G (g + n * k) + (g + a) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = hcoverAux G (g + a) := ⟨_, rfl⟩
  obtain ⟨N, hMulBound_25, hN⟩ := merge ζ φ (n * k) (H + (g + a) + n * k) (H : ℝ) (by omega)
    (by exact_mod_cast (show H ≤ H + (g + a) + n * k by omega))
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = G infinitePlaceAux_43 + N + (g + a + 1) ^ 4 := ⟨_, rfl⟩
  obtain ⟨intermediateFieldAux_7, hGLeM⟩ : ∃ intermediateFieldAux_7 : ℕ, intermediateFieldAux_7 = k' + G (g + n * k) + 8 * (g + a + 1) ^ 2 := ⟨_, rfl⟩
  have hlev := levels a G G' hS g n k (card γ) N (by omega) (by omega) (by omega) (hH ▸ hMulBound_25)
  rw [← hgICore, ← hk', ← hGLeM] at hlev
  have hCardEqMulLeMul : card φ * card ζ ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
  have h8Aux := addLePow_99 (g + a)
  obtain ⟨ρ', hWideEq, hTrueGtDen⟩ := trueGt (Option γ) (LeadInlCarrier (σ ⊕ ν) φ) (InrInlCarrier ζ φ) (Option σ)
    den num LeadInlCarrier.isOfFinOrderEqValuationEq (.inr (.inr 0)) n k' e intermediateFieldAux_7 Q r (by rw [Fintype.card_option]; omega) hn
    (by omega)
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      omega)
    (boundedDegree hDenCof (by omega)) (fun l => boundedDegree (hBoundedDegreeEq_6 l) (by omega)) hr
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min 1 (min (ρ' / (card γ + 3)) (δ / (4 * N + 1))) :=
    ⟨_, rfl⟩
  have hGBound_2 : 1 ≤ ((Q : ℝ) + 2) ^ G' g * ρ := by
    rw [hρ]
    exact oneLeMin (by linarith [Nat.cast_nonneg (α := ℝ) Q]) hWideEq hδ hlev
  have hValuePos_38 : 0 < ρ' := by
    by_contra h
    have : ((Q : ℝ) + 2) ^ G intermediateFieldAux_7 * ρ' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hToRealEqENNReal : (0 : ℝ) < card γ + 3 := by positivity
  have hToRealEqENNReal_2 : (0 : ℝ) < 4 * N + 1 := by positivity
  have kAux : 0 < ρ := by rw [hρ]; positivity
  have algMap148 : ρ ≤ 1 := by rw [hρ]; exact min_le_left _ _
  have hElimEq_14 : ((card γ : ℝ) + 2) * ρ ≤ ρ' := by
    have h1 : ρ ≤ ρ' / (card γ + 3) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ hToRealEqENNReal).mp h1
    linarith
  have hMulEqLeMulOfOneLeLeft : 4 * (N : ℝ) * ρ ≤ δ := by
    have h1 : ρ ≤ δ / (4 * N + 1) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ hToRealEqENNReal_2).mp h1
    linarith
  have hFinrankEqBy_2 : (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' := by
    have h1 : (card (σ ⊕ ν) : ℝ) * C ≤ card (σ ⊕ ν) * g :=
      mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
    have h2 : card (σ ⊕ ν) * g ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : ((card (σ ⊕ ν) * g + 2 : ℕ) : ℝ) ≤ k' := by
      exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ k' by omega)
    push_cast at h3
    linarith
  have hcomapAux_2 : 2 ≤ (k' : ℝ) * δ := by
    have h1 : ((2 * g : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show 2 * g ≤ k' by omega)
    push_cast at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 hValueNonneg.le]
  refine ⟨ρ, hGBound_2, conclusion scale denominator γ σ ν ζ φ 𝒜 I n k e k' (G infinitePlaceAux_43) (G intermediateFieldAux_7) (G' g) N den
    cof num δ C H r ρ ρ' hpres idealSpan_48 ?_ hN hTrueGtDen ?_ (by omega) (by omega) (by omega) (by omega)
    (by omega) hFinrankEqBy_2 (by omega) hcomapAux_2 kAux algMap148 hElimEq_14 hMulEqLeMulOfOneLeLeft⟩
  ·
    intro hφ p _ c' c hc himp τ s s' hs hτ k'' hk''
    exact input γ σ ν ζ φ 𝒜 n k e infinitePlaceAux_43 den cof num hn hW hpres (by omega)
      (boundedDegree_12 hcover (by omega)) (boundedDegree hDenCof (by omega))
      (boundedDegree hInrEq_14 (by omega)) (fun l => boundedDegree (hBoundedDegreeEq_6 l) (by omega)) p c' c
      hc himp τ s s' hs hτ k'' hk''
  ·
    intro F _ _ J c t ϑ hJA hc ht' hValuePos_4
    have hcov := boundedDegree_12 hcover (show g ≤ g + a by omega)
    have hJ0Aux : (0 : ℝ) ≤ J := by linarith
    have hs0 : (0 : ℝ) ≤ ((g + a : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : J ≤ (((g + a : ℕ) : ℝ) + 1) * J := le_mul_of_one_le_left hJ0Aux (by linarith)
    have hMulEqMulLeMulOfNonnegRight : C * J ≤ (((g + a : ℕ) : ℝ) + 1) * J := by
      have : C ≤ ((g + a : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]
      exact mul_le_mul_of_nonneg_right this hJ0Aux
    rw [hH]
    exact ⟨fun f i => evalDerivationLeMul quot (hcov.2.2.1 f i) hcov.1 hcard hJA c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans hMulEqMulLeMulOfNonnegRight) (hValuePos_4.trans hMulEqMulLeMulOfNonnegRight),
      fun f => evalDerivationLeMul quot (hcov.2.2.2 f) hcov.1 hcard hJA c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans hMulEqMulLeMulOfNonnegRight) (hValuePos_4.trans hMulEqMulLeMulOfNonnegRight)⟩
end Arithmetic.RelativeForm
end
end

/- P.M79485 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.submoduleMatrix.RationalPointAux
open modularCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open AbcStatement (ht)
open Arithmetic.V.AlgOfSizeQuotOfSizeCond (specialize MvPDen MvPolyHomogCond_5 LeadInlCarrier InrInlCarrier XEqGetCond)
open Fintype (card)
open Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond.ExplicitInequalitiesCore.EffectiveFormLiftCond Arithmetic.V.AlgOfSizeQuotOfSizeCond.MvPowerSeriesCond in
/-- 用反证法证明IdealMvPolyCond_39。 -/
theorem scaleDenominator_2 : IdealMvPolyCond_39 := by
  intro scale denominator γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e k' K B B' N den cof num δ C H r ρ ρ' hpres
    hquotHB_5 hquotHB_4 hCardEqBy_15 hTrueGtDen hquot hB' hBB' hAddEq_59 hkk' hPowEqBy_126 hHsome_2 hquotHB_2 hquotHB kAux algMap148 hLe_82 hquotHB_3
  classical
  have house := Arithmetic.V.AlgOfSizeQuotOfSizeCond.finrankFinrankPos
  intro F _ _ J c t ϑ a b hPowLeJ_5 hI hc httAux hValuePos_4 hD oneLeExpExp hβ hfin hinf horder
  have hs1 : 1 ≤ logFinrank B' F := ((scale F).2 B').1
  have hfE : cfAux_2 F ≤ logFinrank B' F := by
    rw [← (scale F).1]; exact ((scale F).2 1).2.2 _ hB'
  have hsB : logFinrank B F ≤ logFinrank B' F := ((scale F).2 B).2.2 _ hBB'
  have hJ0Aux : 0 < J := by
    by_contra h
    have : ρ * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos kAux.le (not_lt.mp h)
    linarith only [this, hPowLeJ_5, hs1]
  have hAckBoundEqMulLeOfLeOneLeft : ρ * J ≤ J := mul_le_of_le_one_left hJ0Aux.le algMap148
  have hJ1 : 1 ≤ J := by linarith only [hAckBoundEqMulLeOfLeOneLeft, hPowLeJ_5, hs1]
  have hMulEqLog : cfAux_2 F ≤ ρ * J := hfE.trans hPowLeJ_5
  have hRels_2 : cfAux_2 F ≤ J := hMulEqLog.trans hAckBoundEqMulLeOfLeOneLeft
  have hd0Aux : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have inj := IsFractionRing.injective (𝓞 F) F
  have hk0Aux : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have hCard18 : (card γ : ℝ) + 2 ≤ k' := by exact_mod_cast hquotHB_2
  have real33 : (N : ℝ) ≤ k' := by exact_mod_cast hPowEqBy_126
  have hMinLeLeftEq : ρ ≤ ρ' := by
    have : (0 : ℝ) ≤ (card γ + 1) * ρ := by positivity
    nlinarith only [hLe_82, this]
  have hByEq_19 : 1 / (k' : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hk0Aux two_pos]
    nlinarith only [hquotHB]
  obtain ⟨hz, formHeightAux_10⟩ := hquot F J c t ϑ hJ1 (fun g => (hc g).trans hAckBoundEqMulLeOfLeOneLeft) httAux hValuePos_4
  have hLiftLeEq : ∀ f, evalOver c t ϑ (𝒜.β f) / evalAt c t 𝒜.D ≠ 0 ∧
      ht (evalOver c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) ≤ H * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, formHeightAux_10 f⟩
  obtain ⟨mat8, pointSubm_2, hMatrixPointSubm_2, hMatrixPointSubm, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, isSymmOneUnivEq, hSubNeNormPosIff, hDenominatorUniv, hytCore⟩ := denominator F (σ ⊕ ν) Finset.univ t
  have hSc : ∑ g ∈ Finset.univ, ht (c g) ≤ card γ * (ρ * J) :=
    calc ∑ g ∈ Finset.univ, ht (c g) ≤ ∑ _g : γ, ρ * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card (σ ⊕ ν) * (C * J) :=
    calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : σ ⊕ ν, C * J := Finset.sum_le_sum fun l _ => httAux l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hCBd2 : ∑ g ∈ Finset.univ, ht (c g) + 2 * cfAux_2 F ≤ ρ' * J := by
    have := mul_le_mul_of_nonneg_right hLe_82 hJ0Aux.le
    nlinarith only [hSc, hMulEqLog, this]
  have hUnivEqBy_2 : ∑ g ∈ Finset.univ, ht (c g) + 2 * cfAux_2 F ≤ k' * J := by
    have h1 := mul_le_mul_of_nonneg_right hCard18 hJ0Aux.le
    have h2 : (card γ : ℝ) * (ρ * J) ≤ card γ * J :=
      mul_le_mul_of_nonneg_left hAckBoundEqMulLeOfLeOneLeft (Nat.cast_nonneg _)
    nlinarith only [hSc, hRels_2, h1, h2]
  have htBCore : ∑ l ∈ Finset.univ, ht (t l) + 2 * cfAux_2 F ≤ k' * J := by
    have := mul_le_mul_of_nonneg_right hHsome_2 hJ0Aux.le
    nlinarith only [hSt, hRels_2, this]
  obtain ⟨nn, ww, matrixAux_43, gg, U, M, μ, hSubPos, hMatrixHnorm_2, hLe_49, hyg, hNormEqLtOfLeOfLt_4, hMatrixHnorm, hU0Aux, hMem_28, hM0Aux, hValuePos_36, formHeightAux_9, hS0, hidAux,
      hnorm⟩ :=
    hCardEqBy_15 F J (fun f i => evalOver c t ϑ (𝒜.z f i) / evalAt c t 𝒜.D)
      (fun f => evalOver c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) a b hRels_2 hz hLiftLeEq hfin hinf
  obtain ⟨pairEq, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have hHouseEq : ∀ x : 𝓞 F, 0 ≤ localHeight x := fun x => ((house F).2 x 0).2.2.2.1
  have real32 : 0 ≤ hSubPos := (hHouseEq _).trans (hLe_49 pairEq true).2.1
  let x : LeadInlCarrier (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim mt isSymmOneUnivEq)
    (Sum.elim (fun q => if q.2 = 2 then matrixAux_43 q.1 else if q.2 = 3 then gg q.1
        else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : InrInlCarrier ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let zzA : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim mat8 pointSubm_2
  let τ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (k' : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then hMatrixHnorm_2 / J else if q.2 = 3 then (k' : ℝ) else hSubPos / J)
        (fun j => if j = 0 then (k' : ℝ) else localHeight M / J)))
    (fun o => o.elim (k' : ℝ) fun _ => hSubPos / J)
  have hxd : ∀ f s, x (LeadInlCarrier.polynomialMvPoly_5 f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = matrixAux_43 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (hytCore l (Finset.mem_univ _)).1) oneLeExpExp
  dsimp only at hP
  obtain ⟨hHpost_3, -, hHpost_4⟩ := hP
  have hBallMembership_2 := fun j s => inrInlEqInr (n * k) (fun v => algebraMap (𝓞 F) F (x v))
    (evalAt c t 𝒜.D) (fun f => evalOver c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (LeadInlCarrier.polynomialMvPoly_5 f true)) ^ (n * k) /
        (evalOver c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) =
      ∑ f, (matrixAux_43 f : F) * nn f true ^ (n * k) / (evalOver c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have frameAux_2 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (LeadInlCarrier.polynomialMvPoly_5 f false)) ^ (n * k) /
        (evalOver c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (evalOver c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have hprodA : ∏ f, evalOver c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have hNeA : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (evalAt (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine hHpost_3.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (hNeA hMatrixPointSubm_2)
    · exact isUnit_iff_ne_zero.mpr (hNeA hSubNeNormPosIff)
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (hNeA (hLe_49 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (hNeA hU0Aux)
      · exact isUnit_iff_ne_zero.mpr (hNeA hM0Aux)
    · rw [hBallMembership_2, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hprodA hS0)
  have hden : algebraMap (𝓞 F) F (evalAt c' x den) =
      evalAt (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    algebraMapEqDerivation _ _ _
  have hrel := (hHpost_4 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change evalAt c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (evalOver c t ϑ (𝒜.z f i) / evalAt c t 𝒜.D) := ((hLe_49 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [hBallMembership_2, hBallMembership_2, hS, frameAux_2]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, evalOver c t ϑ (𝒜.β f)) * hidAux⟩
  have hMatrixEqMulLeMulOfNonnegRight : (N : ℝ) * J ≤ k' * J := mul_le_mul_of_nonneg_right real33 hJ0Aux.le
  have hptAux : NumberFieldDenMvPolyMonData den num k' B ρ' J c' zzA τ mat8 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hsB.trans (hPowLeJ_5.trans (mul_le_mul_of_nonneg_right hMinLeLeftEq hJ0Aux.le))
    · intro o
      cases o with
      | none => exact hMatrixPointSubm.trans hCBd2
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans hCBd2
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none => exact ⟨hDenominatorUniv.trans htBCore, le_rfl⟩
        | some l => exact ⟨(hytCore l (Finset.mem_univ _)).2.trans htBCore, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change localHeight (nn f false) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact (hLe_49 f false).2.1
          · change hSubPos / J ≤ k'
            rw [div_le_iff₀ hJ0Aux]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · change localHeight (nn f true) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact (hLe_49 f true).2.1
          · change hSubPos / J ≤ k'
            rw [div_le_iff₀ hJ0Aux]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · change localHeight (matrixAux_43 f) ≤ hMatrixHnorm_2 / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact (hyg f).1
          · change hMatrixHnorm_2 / J ≤ k'
            rw [div_le_iff₀ hJ0Aux]; exact hMatrixHnorm.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, le_rfl⟩
          change localHeight (gg f) ≤ k' * J
          exact (hyg f).2.trans hMatrixEqMulLeMulOfNonnegRight
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change localHeight U ≤ k' * J
          exact hMem_28.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · change localHeight M ≤ localHeight M / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']
          · change localHeight M / J ≤ k'
            rw [div_le_iff₀ hJ0Aux]
            exact (hValuePos_36.trans (mul_le_mul_of_nonneg_left hRels_2 (Nat.cast_nonneg N))).trans hMatrixEqMulLeMulOfNonnegRight
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change localHeight μ ≤ k' * J
          exact formHeightAux_9.trans hMatrixEqMulLeMulOfNonnegRight
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change localHeight (ww f s i) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact ((hLe_49 f s).2.2 i).2
          · change hSubPos / J ≤ k'
            rw [div_le_iff₀ hJ0Aux]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
    · intro h0
      have h0Aux : evalAt c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h0Aux, map_zero])
    · intro l
      change evalAt c' x den * w' l = evalAt c' x (num l)
      apply inj
      rw [map_mul, hden, algebraMapEqDerivation]
      exact hrel l
    · exact ⟨hMatrixPointSubm_2, (finrankFinrankPosLe mat8).trans (hMatrixPointSubm.trans hUnivEqBy_2)⟩
  have hAddEqBy_3 : 0 ≤ localHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J) := by
    have := hHouseEq M
    have := (hHouseEq _).trans (hyg pairEq).1
    positivity
  have hNormEqInfinitePlace : (localHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J) + 1 / k') * J ≤
      normFinrank (zzA (.inl (.inr (.inr 0)))) := by
    change _ ≤ normFinrank U
    have expand : (localHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J) + 1 / k') * J =
        localHeight M + (hMatrixHnorm_2 + ((n * k : ℕ) : ℝ) * hSubPos) + 1 / k' * J := by
      field_simp
      ring
    rw [expand]
    have subgroupZMod_3 : δ * J ≤
        infinitePlaceMult_2 (fun f => evalOver c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) a b / finrank ℚ F := by
      rw [le_div_iff₀ hd0Aux]; linarith only [horder]
    have h_a : (N : ℝ) * cfAux_2 F ≤ N * (ρ * J) :=
      mul_le_mul_of_nonneg_left hMulEqLog (Nat.cast_nonneg N)
    have h_c : 4 * (N : ℝ) * ρ * J ≤ δ * J := mul_le_mul_of_nonneg_right hquotHB_3 hJ0Aux.le
    have h_e : 1 / (k' : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hByEq_19 hJ0Aux.le
    nlinarith only [hnorm, subgroupZMod_3, hValuePos_36, h_a, h_c, h_e]
  have hfam : ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittField p), k' < p → IsUnit (s mat8) →
      MvPDen p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) LeadInlCarrier.isOfFinOrderEqValuationEq
        (.inr (.inr 0)) τ (localHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J)) e k' := by
    intro p _ s hp hsN
    have hu : s mat8 * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have hsatAux := mulGt_16 hI mat8 pointSubm_2 (fun g => (hyc g (Finset.mem_univ _)).1) s _ hu
    have himp := hquotHB_5 p (by omega) _ hsatAux
    have hcWCore : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (pointSubm_2 g)) := fun g => by
      change s (pointSubm_2 g) = s mat8 * (↑hsN.unit⁻¹ * s (pointSubm_2 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (LeadInlCarrier.polynomialMvPoly_5 f true)) ≤ hSubPos / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ hMatrixHnorm_2 / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ hSubPos / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hquotHB_4 ⟨pairEq⟩ p (s ∘ c') _ hcWCore himp τ (hSubPos / J) (hMatrixHnorm_2 / J) (div_nonneg real32 hJ0Aux.le) hτ k' hAddEq_59
  have hform := hTrueGtDen F J _ c' zzA τ mat8 hptAux hAddEqBy_3 hNormEqInfinitePlace hfam
  exact supportDegree house _ mt hSubNeNormPosIff (fun l => isSymmOneUnivEq (.inl l)) (fun l => t (.inl l)) rfl
    (fun l => rfl) (fun l => (hytCore (.inl l) (Finset.mem_univ _)).1) hform
end Arithmetic.RelativeForm
end
namespace Arithmetic.RelativeForm
open Arithmetic.V.SubIffFam
section ContainsSpecialLinearTopCond
variable {M x y i j : ℕ}
/-- 由整数约束推出和式的上界。 -/
private theorem lamBd8 (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega
/-- 由pow_add推出乘积的上界。 -/
private theorem finrankLeMult (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy
/-- 由pow_mul推出幂的上界。 -/
private theorem powBoundAux_680 (hx : x ≤ M ^ i) (j : ℕ) : x ^ j ≤ M ^ (i * j) :=
  (pow_mul M i j).symm ▸ Nat.pow_le_pow_left hx j
end ContainsSpecialLinearTopCond
section CoeffH
variable {a s : ℕ} {G : ℕ → ℕ}
/-- 由整数约束推出大小关系。 -/
private theorem addBound_9 (hG : MonotoneCond a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have hmarkedCore : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans hmarkedCore)
    _ ≤ G b := hG.2 b
/-- 改写后证明幂的上界。 -/
private theorem xLePow_8 (hG : MonotoneCond a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact addBound_9 hG hE hx
/-- 由整数约束推出Monotone。 -/
private theorem monotoneGtPow_3 (hG : MonotoneCond a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => xLePow_8 hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega
/-- 改写后证明幂的上界。 -/
private theorem powBoundAux_277 (hG : MonotoneCond a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx
/-- 由整数约束推出幂的上界。 -/
private theorem lastBd {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega
/-- 由整数约束推出和式的上界。 -/
private theorem addLePow_111 {x i : ℕ} (hx : x ≤ G^[i] s) : x + 1 ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega
/-- 由整数约束推出幂的上界。 -/
private theorem xLePow_17 {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega
/-- 由整数约束推出幂的上界。 -/
private theorem xLePow_38 {x i : ℕ} (hx : x ≤ 4) : x ≤ (a + G^[i] s + 2) ^ 2 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 2
  norm_num at this
  omega
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_912 {i : ℕ} : 8 ≤ (a + G^[i] s + 2) ^ 3 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 3
  norm_num at this
  exact this
end CoeffH
/-- 由整数约束推出EffectiveFormCond_2。 -/
theorem monoLeRfl_5 : EffectiveFormCond_2 := by
  intro a G G' hS s n k c N hn hk hc hN
  have hG : MonotoneCond a G := hS.1
  have mono := monotoneGtPow_3 (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have hk0Aux : k ≤ G^[0] s := hk
  have hValuationEq_19 : s + a ≤ G^[1] s :=
    xLePow_8 hG 0 (by norm_num) (lamBd8 (by omega) (lastBd hs0) (xLePow_17 le_rfl))
  have hPowEq_83 : s + n * k ≤ G^[1] s :=
    xLePow_8 hG 0 (by norm_num) (lamBd8 (by omega) (lastBd hs0)
      (finrankLeMult (xLePow_17 hn) (lastBd hk0Aux)))
  have hPowEqPowBound_10 : G (s + a) ≤ G^[2] s := powBoundAux_277 hG hValuationEq_19
  have hPowEqPowBound_9 : G (s + n * k) ≤ G^[2] s := powBoundAux_277 hG hPowEq_83
  have hPowEqMono_5 : s + a ≤ G^[2] s := hValuationEq_19.trans (mono (by norm_num))
  have hk2Aux : k ≤ G^[2] s := hk0Aux.trans (mono (by norm_num))
  have B2Core : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := lastBd (a := a) hPowEqMono_5
  have hPowOne := addLePow_111 (a := a) hPowEqMono_5
  have morMvPolynomialGt := lastBd (a := a) hPowEqPowBound_10
  have ta := finrankLeMult morMvPolynomialGt (powBoundAux_680 hPowOne 2)
  have algMap3 := lamBd8 B2Core (lamBd8 B2Core p1 ta) (finrankLeMult pS hPowOne)
  have mapMulMulNeZeroEq := lamBd8 B2Core (finrankLeMult hPowOne algMap3) ta
  have hq3 : V.EffectiveForm.MatFld.EffectiveFormLiftCond.hcoverAux G (s + a) + (s + a) + n * k ≤ G^[3] s :=
    xLePow_8 hG 2 (by norm_num) (lamBd8 B2Core (lamBd8 B2Core mapMulMulNeZeroEq pS)
      (finrankLeMult (xLePow_17 hn) (lastBd hk2Aux)))
  have hPowEq_112 : G (s + n * k) + (s + a) ≤ G^[3] s :=
    xLePow_8 hG 2 (by norm_num) (lamBd8 B2Core (lastBd hPowEqPowBound_9) pS)
  have extAux_11 : N ≤ G^[4] s := hN.trans (powBoundAux_277 hG hq3)
  have hPowEqPowBound_11 : G (G (s + n * k) + (s + a)) ≤ G^[4] s := powBoundAux_277 hG hPowEq_112
  have hPowEqMono_2 : s + a ≤ G^[4] s := hValuationEq_19.trans (mono (by norm_num))
  have hPowEqMono_11 : G (s + n * k) ≤ G^[4] s := hPowEqPowBound_9.trans (mono (by norm_num))
  have hSBound_4 : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have hc4Core : c ≤ G^[4] s := hc.trans (hs0.trans (mono (by norm_num)))
  have MvPowerSeriesMonomialCond : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have hPowOne_2 := addLePow_111 (a := a) hPowEqMono_2
  have lamEqMatrix := lastBd (a := a) extAux_11
  have hSideEqBy_3 : G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) +
      8 * (s + a + 1) ^ 2 ≤ G^[5] s :=
    xLePow_8 hG 4 (by norm_num) (lamBd8 MvPowerSeriesMonomialCond (lamBd8 MvPowerSeriesMonomialCond (lamBd8 MvPowerSeriesMonomialCond
      (lamBd8 MvPowerSeriesMonomialCond (lastBd hPowEqPowBound_11) lamEqMatrix) (powBoundAux_680 hPowOne_2 4)) (lastBd hPowEqMono_11))
      (finrankLeMult powBoundAux_912 (powBoundAux_680 hPowOne_2 2)))
  have hPowEq_310 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[5] s :=
    xLePow_8 hG 4 (by norm_num) (lamBd8 MvPowerSeriesMonomialCond (lamBd8 MvPowerSeriesMonomialCond (lamBd8 MvPowerSeriesMonomialCond (lastBd hc4Core)
      (xLePow_38 (by norm_num))) (finrankLeMult (lamBd8 MvPowerSeriesMonomialCond
        (finrankLeMult (xLePow_38 (by norm_num)) lamEqMatrix) r1) (lastBd hSBound_4))) r1)
  have hPowBoundEq_11 := powBoundAux_277 hG hSideEqBy_3
  have hPowEqMono_12 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[6] s := hPowEq_310.trans (mono (by norm_num))
  have h7 := xLePow_8 hG 6 (by norm_num) (lamBd8 (by omega) (lastBd hPowBoundEq_11) (lastBd hPowEqMono_12))
  exact (h7.trans (mono (by norm_num : 7 ≤ 9))).trans (hS.2 s)
end Arithmetic.RelativeForm
end

/- P.M64825 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm.BinGauss
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
open ArithVariantsCond (derivationEqAeval aevalEq_44 quotOfSize boundedDegreeMvPoly_3
  boundedDegreeMvPoly_5 boundedDegreeRename)
open Arithmetic.VariantsCore.PrAxioms.MatFld
variable {F : Type} [Field F]
namespace MatrixCondCond_3
/-- 化简后证明BddDegA。 -/
theorem boundedDegreeMvPoly_2 (hB : PolyBounds) {τ : Type} (g : ℕ) : BddDegA g (1 : MvPolynomial τ ℤ) := by
  simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
/-- 由hB推出BddDegA。 -/
theorem boundedDegreeMvPoly (hB : PolyBounds) {τ : Type} (i : τ) : BddDegA 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ Empty 1 1 0 0).2.2.1 i
/-- 由hB推出BddDegA。 -/
theorem boundedDegreeCard (hB : PolyBounds) {τ ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial τ ℤ)) (h : ∀ i j, BddDegA g (M i j)) :
        BddDegA (card ι * (g + card ι)) M.det :=
  (hB τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h
/-- 由整数约束推出和式的上界。 -/
theorem addBound_195 (N g W D l' : ℕ) :
    arithVariants_2 N g + g + 1 ≤ arithVariants_4 N g W D l' ∧ ∀ n ≤ N, n * (2 * g + n) ≤
        arithVariants_4 N g W D l' := by
  have h1 : arithVariants_2 N g + g + 1 ≤ arithVariants_4 N g W D l' := by
    unfold arithVariants_4
    have := Nat.le_mul_of_pos_left (arithVariants_2 N g + g + 2)
      (by positivity : 0 < 100 * (arithAbelianHeights_6 N W D l' + arithVariants_2 N g + 3) * (N + 1) ^ 2)
    omega
  refine ⟨h1, fun n hn => ?_⟩
  have h2 : n * (2 * g + n) ≤ arithVariants_2 N g := by
    unfold arithVariants_2
    exact Nat.mul_le_mul (by omega) (by omega)
  omega
/-- 化简后证明QuotOfSizeCore。 -/
theorem quotOfSizeAeval (hB : PolyBounds) {τ : Type} {g : ℕ} (w : τ → F) {P : MvPolynomial τ ℤ}
    (hP : BddDegA g P) : QuotOfSizeCore g w (aeval w P) :=
  ⟨P, 1, hP, boundedDegreeMvPoly_2 hB g, by simp, by simp⟩
/-- 改写后证明QuotOfSizeCore。 -/
theorem quotOfSizeCard (hB : PolyBounds) {τ τ' : Type} {g : ℕ} (w : τ' → F) (f : τ → τ') {y : F}
    (hy : QuotOfSizeCore g (w ∘ f) y) : QuotOfSizeCore g w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨rename f a, rename f b, boundedDegreeRename hB ha f,
      boundedDegreeRename hB hb f, by rwa [aeval_rename],
    by rw [aeval_rename, aeval_rename, hab]⟩
/-- 清分母后证明QuotOfSizeCore。 -/
theorem quotOfSize_2 (hB : PolyBounds) {τ : Type} {g : ℕ} {w : τ → F} {y : F}
    (hy : QuotOfSizeCore g w y) (i : τ)
    (hi : w i ≠ 0) : QuotOfSizeCore (g + 1) w (y / w i) := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  refine ⟨a, b * X i, (hB τ τ g (g + 1) a a).1 (by omega) ha,
    (hB τ τ g 1 b (X i)).2.2.2.2.2.2.1 hb ((hB τ τ 1 1 b b).2.2.1 i), ?_, ?_⟩
  · simp [h0, hi]
  · rw [map_mul, aeval_X, ← hab]
    field_simp
variable {σ γ' : Type} [Fintype σ] [DecidableEq σ] {s r r' g : ℕ} (𝓛 : EliminationChart σ r) {c₀ : 𝓛.γ → F}
  (ε : Fin s ≃ σ) (c' : γ' → F)
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
/-- 逐点验证QuotOfSizeCore。 -/
theorem quotOfSizeCard_3 (hB : PolyBounds) (hT : MatrixRelativeInequalityAtCond) (hS : 𝓛.CardAbs g)
    (isInt181 : RelativeInequalityAt 𝓛 c₀ x V A)
    (hν : ∀ b l, QuotOfSizeCore g (Sum.elim c' x) (ν b l)) (k : ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') :
    QuotOfSizeCore (arithVariants_2 (card σ + r) g + g + 1) (Sum.elim (Sum.elim c₀ c') x)
      (evalEqUniv (arithRelativeForm ε x V A ν) k) := by
  have hc : Sum.elim c₀ x = Sum.elim (Sum.elim c₀ c') x ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hc' : Sum.elim c' x = Sum.elim (Sum.elim c₀ c') x ∘ Sum.map Sum.inr id := by
    funext k; rcases k with k | l <;> rfl
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩
  · refine quotOfSize hB (g := 1) (by omega) ?_
    exact ⟨X (Sum.inr l), 1, (hB _ Empty 1 1 0 0).2.2.1 _,
        boundedDegreeMvPoly_2 hB 1, by simp, by simp [evalEqUniv, arithRelativeForm]⟩
  · have h := (hT σ r g 𝓛 x V A hS isInt181 l).1 (ε a)
    rw [hc] at h
    exact quotOfSize hB (by omega) (quotOfSize_2 hB (quotOfSizeCard hB _ _ h) (Sum.inr l)
        (isInt181.ne_zero l))
  · have h := (hT σ r g 𝓛 x V A hS isInt181 l).2 a
    rw [hc] at h
    exact quotOfSize hB (by omega) (quotOfSize_2 hB (quotOfSizeCard hB _ _ h) (Sum.inr l)
        (isInt181.ne_zero l))
  · have h := hν a l
    rw [hc'] at h
    exact quotOfSize hB (by omega) (quotOfSize_2 hB (quotOfSizeCard hB _ _ h) (Sum.inr l)
        (isInt181.ne_zero l))
omit [DecidableEq σ] in
/-- 由多项式不等式推出card的上界。 -/
theorem cardBound_33 (hs : s = card σ) (hs' : 𝓛.s ≤ card σ) (hr' : r' ≤ card σ) :
    card (ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [ArHyperbolicCarrier, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h1 := Nat.mul_le_mul_left (card σ + r) hs'
  have h2 := Nat.mul_le_mul_left (card σ + r) hr'
  subst hs
  nlinarith
omit [DecidableEq σ] in
/-- 由多项式不等式推出card的上界。 -/
theorem cardBound_49 (hr' : r' ≤ card σ) :
    card (LeadCarrier (σ ⊕ Fin r) r' r) ≤ (card σ + r) * (card σ + r) + 4 * (card σ + r) + 2 := by
  simp only [LeadCarrier, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  have := Nat.mul_le_mul_left (card σ + r + 1) (show r' + r ≤ card σ + r by omega)
  nlinarith
/-- 由多项式不等式推出QuotOfSizeCore。 -/
theorem quotOfSizeCard_5 (hB : PolyBounds) (hT : MatrixRelativeInequalityAtCond) (hQ : MvPolyQuotOfSizeCond)
    (hS : 𝓛.CardAbs g)
    (isInt181 : RelativeInequalityAt 𝓛 c₀ x V A) (hν : ∀ b l, QuotOfSizeCore g (Sum.elim c' x) (ν b l)) (hr' : r' ≤ card σ)
    (W D l' b : ℕ)
    {y : F} (P Q : MvPolynomial (ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') ℤ) (hP : BddDegA b P)
    (hQb : BddDegA b Q)
    (hb : b ≤ arithAbelianHeights_6 (card σ + r) W D l' + arithVariants_2 (card σ + r) g)
    (hyP : y = aeval (evalEqUniv (arithRelativeForm ε x V A ν)) P / aeval (evalEqUniv (arithRelativeForm ε x V A ν)) Q)
    (hy : y ≠ 0) :
    QuotOfSizeCore (arithVariants_4 (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y := by
  subst hyP
  have h := hQ hB b (arithVariants_2 (card σ + r) g + g + 1) _ (ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') F
    (Sum.elim (Sum.elim c₀ c') x) (evalEqUniv (arithRelativeForm ε x V A ν)) (rename Sum.inr P) (rename Sum.inr Q)
    (quotOfSizeCard_3 𝓛 ε c' x V A ν hB hT hS isInt181 hν) (boundedDegreeRename hB hP _)
        (boundedDegreeRename hB hQb _)
    (by rw [aeval_rename, Sum.elim_comp_inr]; intro h0; exact hy (by rw [h0, div_zero]))
  rw [aeval_rename, aeval_rename, Sum.elim_comp_inr] at h
  refine quotOfSize hB ?_ h
  have hcard := cardBound_33 𝓛 (by simpa using Fintype.card_congr ε)
    (by simpa using Fintype.card_le_of_embedding 𝓛.e) hr'
  generalize card (ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') = m at hcard
  unfold arithVariants_4
  generalize card σ + r = N at *
  generalize arithAbelianHeights_6 N W D l' = C at *
  generalize arithVariants_2 N g = t at *
  have hM : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : m * (t + g + 1) + 1 ≤ 4 * (N + 1) ^ 2 * (t + g + 2) := by
    have := Nat.mul_le_mul_right (t + g + 1) hcard
    nlinarith
  have h3 : 2 * (b + 1) ≤ 2 * (C + t + 3) := by omega
  calc 2 * (b + 1) * (m * (t + g + 1) + 1) ≤ 2 * (C + t + 3) * (4 * (N + 1) ^ 2 * (t + g + 2)) :=
        Nat.mul_le_mul h3 h2
    _ = 8 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := by ring
    _ ≤ 100 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := Nat.mul_le_mul_right _ (by omega)
    _ = 100 * (C + t + 3) * (N + 1) ^ 2 * (t + g + 2) := by ring
/-- 改写后证明QuotOfSizeCore。 -/
theorem quotOfSizeCard_4 (hB : PolyBounds) (hT : MatrixRelativeInequalityAtCond) (hQ : MvPolyQuotOfSizeCond)
    (hN : EtaleCoordinatesEvalEq)
    (hC : EtaleCoordinatesCardCond_2) (hS : 𝓛.CardAbs g) (isInt181 : RelativeInequalityAt 𝓛 c₀ x V A)
    (hν : ∀ b l, QuotOfSizeCore g (Sum.elim c' x) (ν b l))
    (hr' : r' ≤ card σ) (D W l' : ℕ) (κ : EtaleCoordinates σ s 𝓛.s r)
    (hκ : κ.RegularCore (arithRelativeForm ε x V A ν) W) {y : F}
    (hy0 : y ≠ 0) (hy : y = κ.algMap (arithRelativeForm ε x V A ν) ∨
        (∃ i, y = κ.mvPolyAux_31 (arithRelativeForm ε x V A ν) i) ∨
      y = (κ.mvP4 (arithRelativeForm ε x V A ν) D W l').1 / (κ.mvP4 (arithRelativeForm ε x V A ν) D W l').2.1 ∨
      ∃ i, y = (κ.evalE2 (arithRelativeForm ε x V A ν) i).1 / (κ.evalE2 (arithRelativeForm ε x V A ν) i).2.1) :
    QuotOfSizeCore (arithVariants_4 (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y := by
  set z := arithRelativeForm ε x V A ν
  set gen := mvPolyAux_83 (σ ⊕ Fin r) s 𝓛.s r'
  have hgen : gen.map (aeval (evalEqUniv z) : MvPolynomial _ ℤ →ₐ[ℤ] F).toRingHom = z := by
    simp only [gen, PrimeSubfieldCond.map, mvPolyAux_83, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rfl
  obtain ⟨h1, h2, h3, h4⟩ := hN σ s 𝓛.s r r' D W l' κ _ F (aeval (evalEqUniv z)).toRingHom gen
  rw [hgen] at h1 h2 h3 h4
  obtain ⟨b1A, b2A, b3A, b4A, ptLePow⟩ :=
    hC hB σ s 𝓛.s r r' D W l' κ (by simpa using Fintype.card_le_of_embedding 𝓛.e) hκ.1
  have key := fun {y : F} P Q hP hQb => quotOfSizeCard_5 𝓛 ε c' x V A ν hB hT hQ hS isInt181 hν hr' W D
      l' _ (y := y)
    P Q hP hQb (Nat.le_add_right _ _)
  rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
  · exact key _ 1 b2A (boundedDegreeMvPoly_2 hB _) (by rw [map_one, div_one]; exact h2) hy0
  · exact key _ 1 (b1A i) (boundedDegreeMvPoly_2 hB _) (by rw [map_one, div_one]; exact h1 i) hy0
  · exact key _ _ b4A ptLePow (by rw [h4]; rfl) hy0
  · exact key _ _ (b3A i).1 (b3A i).2 (by rw [h3 i]; rfl) hy0
end MatrixCondCond_3
open MatrixCondCond_3 in
/-- 逐点验证MatrixCondCond_3。 -/
theorem spanHr : MatrixCondCond_3 := by
  intro hT hQ hN hC hL hB σ γ' _ _ _ s r r' g D W l' 𝓛 F _ c₀
    ε c' x V A ν span hS isInt181 hr' hν P
  have hs : s = card σ := by simpa using Fintype.card_congr ε
  have hs' : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨hAddBoundCard, hAddBoundCard_2⟩ := addBound_195 (card σ + r) g W D l'
  set z := arithRelativeForm ε x V A ν with hz
  set w := Sum.elim (Sum.elim c₀ c') x with hw
  have hc : Sum.elim c₀ x = w ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hcR : Sum.elim c₀ (x ∘ Sum.inl) = w ∘ Sum.map Sum.inl Sum.inl := by
    funext k; rcases k with k | l <;> rfl
  have poly : ∀ {n : ℕ} {y : F} (sm12 : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ), BddDegA n sm12 →
      n ≤ arithVariants_4 (card σ + r) g W D l' → y = aeval w sm12 →
          QuotOfSizeCore (arithVariants_4 (card σ + r) g W D l') w y := by
    rintro n y sm12 hP hn rfl
    exact quotOfSize hB hn (quotOfSizeAeval hB w hP)
  classical
  obtain ⟨hfin, hcountA⟩ := hL σ s 𝓛.s r W
  let T : EtaleCoordinates σ s 𝓛.s r → Finset F := fun κ => insert (κ.algMap z)
    (insert ((κ.mvP4 z D W l').1 / (κ.mvP4 z D W l').2.1)
      (Finset.univ.image (κ.mvPolyAux_31 z) ∪ Finset.univ.image fun i =>
          (κ.evalE2 z i).1 / (κ.evalE2 z i).2.1))
  let U : Finset F := (Finset.univ.image (evalEqUniv z) ∪ {aeval x (matrixDependent fun i => subst c₀ (𝓛.ρ i)),
      (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else evalAt c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det,
      (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det}) ∪
          hfin.toFinset.biUnion T
  have hsub : P ⊆ ↑U := by
    rintro y ⟨-, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨κ, hfin.mem_toFinset.2 hκ.1, ?_⟩)
      rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem
              (fun i => (κ.evalE2 z i).1 / (κ.evalE2 z i).2.1)
            (Finset.mem_univ i))))
  have isPreconnected12 : ∀ κ, (T κ).card ≤ card σ + r + 3 + card (LeadCarrier (σ ⊕ Fin r) r' r) := by
    intro κ
    refine (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))))).trans ?_)
    simp only [Finset.card_univ, Fintype.card_fin, hs]
    omega
  have hFc : U.card ≤ card (ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') + 3 +
      hfin.toFinset.card * (card σ + r + 3 + card (LeadCarrier (σ ⊕ Fin r) r' r)) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_le_three))
      (Finset.card_biUnion_le_card_mul _ _ _ fun κ _ => isPreconnected12 κ))
  refine ⟨U.finite_toSet.subset hsub, ?_, ?_⟩
  · refine (Set.ncard_le_ncard hsub U.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    refine hFc.trans ?_
    have hK : hfin.toFinset.card ≤ arithVariants_3 (card σ + r) 𝓛.s W := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcountA
    have h1 := cardBound_33 𝓛 hs hs' hr'
    have h2 := cardBound_49 (r := r) hr'
    have h3 : card σ + r + 3 + card (LeadCarrier (σ ⊕ Fin r) r' r) ≤ 8 * (card σ + r + 1) ^ 2 := by
      nlinarith
    have h4 := Nat.mul_le_mul hK h3
    unfold arithVariants_5
    generalize (card σ + r + 1) ^ 2 = M at *
    generalize arithVariants_3 (card σ + r) 𝓛.s W = K at *
    have h5 : 8 * M * (K + 1) = K * (8 * M) + 8 * M := by ring
    have h6Aux : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · simp [h] at h3
      · exact h
    omega
  · rintro y ⟨hy0, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact quotOfSize hB hAddBoundCard (quotOfSizeCard_3 𝓛 ε c' x V A ν hB hT hS isInt181 hν k)
    · refine poly (Matrix.of fun i j : Fin r =>
        rename (Sum.map Sum.inl id) (pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))).det
        (boundedDegreeCard hB _ fun i j => boundedDegreeRename hB (boundedDegreeMvPoly_5 hB (hS.2.2 i) _) _)
        (by simpa using hAddBoundCard_2 r (by omega)) ?_
      rw [matrixDependent, AlgHom.map_det, AlgHom.map_det]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_rename,
          aevalEq_44, ← hc]
    · refine poly (Matrix.of fun i j : σ => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else rename (Sum.map Sum.inl Sum.inl) (pderiv (Sum.inr j) (𝓛.R i)) :
          Matrix σ σ (MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)).det
        (boundedDegreeCard hB _ fun i j => ?_) (hAddBoundCard_2 _ (by omega)) ?_
      · dsimp only [Matrix.of_apply]
        split_ifs
        · exact boundedDegreeMvPoly_2 hB _
        · exact boundedDegreeMvPoly_3 hB _
        · exact boundedDegreeRename hB (boundedDegreeMvPoly_5 hB (hS.2.1 i) _) _
      · rw [AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        split_ifs <;> simp [aeval_rename, derivationEqAeval, ← hcR]
    · refine quotOfSizeCard_5 𝓛 ε c' x V A ν hB hT hQ hS isInt181 hν hr' W D l' _
        (Matrix.of fun i j : σ => Sum.elim (fun a => X (Sum.inr (Sum.inr (Sum.inl (Sum.inl i, a)))))
          (fun b => X (Sum.inr (Sum.inr (Sum.inr (Sum.inl i, b))))) (span j) :
            Matrix σ σ (MvPolynomial (ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') ℤ)).det 1
        (boundedDegreeCard hB (g := 1) _ fun i j => ?_) (boundedDegreeMvPoly_2 hB _) ?_ ?_ hy0
      · dsimp only [Matrix.of_apply]
        cases span j <;> exact boundedDegreeMvPoly hB _
      · have := Nat.mul_le_mul (show card σ ≤ card σ + r + 1 by omega)
          (show 1 + card σ ≤ 2 * g + (card σ + r) + 2 by omega)
        unfold arithVariants_2
        omega
      · rw [map_one, div_one, AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        cases span j <;> simp [evalEqUniv]
    · exact quotOfSizeCard_4 𝓛 ε c' x V A ν hB hT hQ hN hC hS isInt181 hν hr' D W l' κ hκ hy0 hy
end Arithmetic.RelativeForm.BinGauss
end
end

/- P.M21591 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
namespace Arithmetic.RelativeForm.NumberFieldFinrankCond_24
open Arithmetic.One Arithmetic.V.SubIffFam
/-- 由整数约束推出factorialAux_3的上界。 -/
theorem unfoldFactorialLe (d : ℕ) : 6 ≤ factorialAux_3 d := by
  unfold factorialAux_3
  have h : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  exact h.trans (Nat.le_self_pow (by norm_num) _)
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_191 (d : ℕ) : 16 * d ^ 2 ≤ factorialAux_3 d := by
  unfold factorialAux_3
  have h1 : d ≤ (d + 3).factorial := le_trans (by omega) (Nat.self_le_factorial _)
  have h2 : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have h3 : 16 ≤ (d + 3).factorial ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  calc 16 * d ^ 2 ≤ (d + 3).factorial ^ 4 * (d + 3).factorial ^ 2 :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left h1 2)
    _ = (d + 3).factorial ^ 6 := by ring
/-- 逐步推得factorialAux_3的上界。 -/
private lemma powBoundAux_334 (d : ℕ) : factorialAux_3 d ≤ 2 ^ (6 * ((d + 3) * (d + 3))) := by
  unfold factorialAux_3
  have h : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) :=
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ ((d + 3) * (d + 3)) := by rw [← pow_mul]
  calc (d + 3).factorial ^ 6 ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul, mul_comm]
/-- 由多项式不等式推出幂的上界。 -/
private lemma powBoundAux_297 (d L : ℕ) : 6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7 ≤
    2 ^ (L + 8 * (d + 3)) := by
  have hu : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul hu.le hu.le
  have h8Aux : 2 ^ (2 * (d + 3) + 4) ≤ 2 ^ (8 * (d + 3)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
  have exp148 : 6 * ((d + 3) * (d + 3)) + 10 ≤ 2 ^ (8 * (d + 3)) := by
    have h1 : 1 ≤ 2 ^ (2 * (d + 3)) := Nat.one_le_two_pow
    rw [pow_add] at h8Aux; omega
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [pow_add]; nlinarith
/-- 由整数约束推出幂的上界。 -/
private lemma maxLePow_14 (d L : ℕ) :
    max (2 ^ 2 ^ L) (factorialAux_3 d) ≤ 2 ^ (2 ^ L + 6 * ((d + 3) * (d + 3))) ∧
      2 ^ L + 6 * ((d + 3) * (d + 3)) + 7 ≤ 2 ^ (L + 8 * (d + 3)) := by
  refine ⟨max_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)) ?_, ?_⟩
  · exact (powBoundAux_334 d).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
  · have := powBoundAux_297 d L
    omega
/-- 由多项式不等式推出幂的上界。 -/
theorem addBound_61 (d n L : ℕ) :
    10 ^ 12 * (L + 8 * (d + 3) + 1) ≤ factorialAux_18 d n L ∧ 4 * (n + 2) * factorialAux_3 d ≤
        factorialAux_18 d n L := by
  have hC := unfoldFactorialLe d
  unfold factorialAux_18 arithOne_2
  have hA : factorialAux_3 d ≤ (factorialAux_3 d ^ 3 + 1) ^ 3 :=
    calc factorialAux_3 d ≤ factorialAux_3 d ^ 3 := Nat.le_self_pow (by norm_num) _
      _ ≤ factorialAux_3 d ^ 3 + 1 := Nat.le_succ _
      _ ≤ (factorialAux_3 d ^ 3 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hA1 : 1 ≤ (factorialAux_3 d ^ 3 + 1) ^ 3 := le_trans (by omega) hA
  constructor
  · calc 10 ^ 12 * (L + 8 * (d + 3) + 1) = 10 ^ 12 * 1 * 1 * (L + 8 * (d + 3) + 1) := by ring
      _ ≤ 10 ^ 12 * (factorialAux_3 d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) :=    by
        gcongr; omega
  · calc 4 * (n + 2) * factorialAux_3 d ≤ 10 ^ 12 * factorialAux_3 d * (2 * (n + 2)) * 1 := by
          nlinarith [Nat.zero_le ((n + 2) * factorialAux_3 d)]
      _ ≤ 10 ^ 12 * (factorialAux_3 d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) := by
        gcongr; omega
/-- 由整数约束推出幂的上界。 -/
theorem maxLePow_6 (d L : ℕ) :
    2 * max (2 ^ 2 ^ L) (factorialAux_3 d) + 1 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) := by
  obtain ⟨hg, hB⟩ := maxLePow_14 d L
  generalize max (2 ^ 2 ^ L) (factorialAux_3 d) = g at hg
  generalize 2 ^ L + 6 * ((d + 3) * (d + 3)) = B at hg hB
  have h1 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have h2 : 2 ^ (B + 2) = 2 ^ B * 4 := by rw [pow_add]; norm_num
  calc 2 * g + 1 ≤ 2 ^ (B + 2) := by omega
    _ ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
/-- 由多项式不等式推出幂的上界。 -/
theorem maxLePow_8 (bGt : MonotoneCondCond) (d n L : ℕ) :
    degreeError d 3 (max (2 ^ 2 ^ L) (factorialAux_3 d)) ≤ 2 ^ 2 ^ factorialAux_18 d n L := by
  have hlev : degreeError d 3 (max (2 ^ 2 ^ L) (factorialAux_3 d)) =
      (arithAux d)^[9 ^ 3] (max (2 ^ 2 ^ L) (factorialAux_3 d)) := rfl
  have hitAux := (bGt d).2.1 (9 ^ 3) (max (2 ^ 2 ^ L) (factorialAux_3 d))
  rw [← hlev] at hitAux
  have hS := (addBound_61 d n L).1
  obtain ⟨hg, hB⟩ := maxLePow_14 d L
  have hdB : d + 2 ≤ 2 ^ L + 6 * ((d + 3) * (d + 3)) := by
    have : d + 2 ≤ 6 * ((d + 3) * (d + 3)) := by nlinarith
    exact le_trans this (Nat.le_add_left _ _)
  generalize degreeError d 3 (max (2 ^ 2 ^ L) (factorialAux_3 d)) = v at hitAux ⊢
  generalize max (2 ^ 2 ^ L) (factorialAux_3 d) = g at hg hitAux
  generalize 2 ^ L + 6 * ((d + 3) * (d + 3)) = B at hg hB hdB
  generalize factorialAux_18 d n L = T at hS ⊢
  generalize hk : 2 * 9 ^ 3 = k at hitAux
  have hk' : k = 1458 := by rw [← hk]; norm_num
  have hNatDegreeEq_8 : B < 2 ^ B := Nat.lt_two_pow_self
  have hbase : d + g + 2 ≤ 2 ^ (B + 1) := by
    have : 2 ^ (B + 1) = 2 ^ B * 2 := pow_succ _ _
    omega
  have hE : (d + 11) ^ k ≤ 2 ^ ((d + 11) * k) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hB1 : B + 1 ≤ 2 ^ (L + 8 * (d + 3)) := by omega
  have hkT : L + 8 * (d + 3) + (d + 11) * k ≤ T := by subst hk'; omega
  have hexpAux : (B + 1) * (d + 11) ^ k ≤ 2 ^ T :=
    calc (B + 1) * (d + 11) ^ k ≤ 2 ^ (L + 8 * (d + 3)) * 2 ^ ((d + 11) * k) :=
          Nat.mul_le_mul hB1 hE
      _ = 2 ^ (L + 8 * (d + 3) + (d + 11) * k) := by rw [← pow_add]
      _ ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hkT
  calc v ≤ (d + g + 2) ^ (d + 11) ^ k := hitAux
    _ ≤ (2 ^ (B + 1)) ^ (d + 11) ^ k := Nat.pow_le_pow_left hbase _
    _ = 2 ^ ((B + 1) * (d + 11) ^ k) := by rw [← pow_mul]
    _ ≤ 2 ^ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hexpAux
/-- 由整数约束推出乘积的上界。 -/
theorem mulLePow_11 (d n L : ℕ) (h : d + n + 2 ≤ L) : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) :=
  calc 2 * (n + 2) ≤ 2 * 2 ^ (n + 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (n + 3) := by rw [pow_succ]; ring
    _ ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
/-- 由整数约束推出乘积的上界。 -/
private lemma addLePow_18 (m j : ℕ) : (m + 2) * (j + 1) ≤ (m + 2) ^ (j + 1) := by
  have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ j ≤ (m + 2) ^ j := Nat.pow_le_pow_left (by omega) j
  calc (m + 2) * (j + 1) ≤ (m + 2) * (m + 2) ^ j := Nat.mul_le_mul_left _ (h1.trans h2)
    _ = (m + 2) ^ (j + 1) := by rw [pow_succ, mul_comm]
/-- 改写后证明乘积的上界。 -/
theorem addLePow_22 {Q G M : ℕ} (h : G ≤ 2 ^ 2 ^ M) : (Q + 1) * G ≤ (Q + 2) ^ 2 ^ 2 ^ M := by
  have h1 : 1 ≤ 2 ^ 2 ^ M := Nat.one_le_two_pow
  have h2 := addLePow_18 Q (2 ^ 2 ^ M - 1)
  rw [Nat.sub_add_cancel h1] at h2
  exact le_trans (Nat.mul_le_mul (Nat.le_succ _) h) h2
/-- 由整数约束推出幂的上界。 -/
theorem mLePow (Q M : ℕ) : M ≤ (Q + 2) ^ 2 ^ 2 ^ M :=
  calc M ≤ 2 ^ M := Nat.lt_two_pow_self.le
    _ ≤ 2 ^ 2 ^ M := Nat.lt_two_pow_self.le
    _ ≤ 2 ^ 2 ^ 2 ^ M := Nat.lt_two_pow_self.le
    _ ≤ (Q + 2) ^ 2 ^ 2 ^ M := Nat.pow_le_pow_left (show 2 ≤ Q + 2 by omega) _
end Arithmetic.RelativeForm.NumberFieldFinrankCond_24
end

/- P.M46469 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
section hijAux
variable {k : Type} [Field k] {d : ℕ} (𝓛 : EliminationChart (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
/-- 按条件分段定义matrixAux_672。 -/
def matrixAux_672 : Matrix (Fin d) (Fin d) k := Matrix.of fun i l =>
  if i ∈ Finset.univ.map 𝓛.e then (if i = l then 1 else 0)
  else evalAt c a (pderiv (.inr l) (𝓛.R i))
/-- 用归纳法证明求值恒等式。 -/
theorem aevalEq_15 (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    aeval a (subst c P) = evalAt c a P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst, evalAt]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [evalAt]
/-- 用归纳法证明pderiv恒等式。 -/
theorem pderivEqAeval_2 (l : Fin d) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul, map_add, Derivation.leibniz, smul_eq_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [pderiv_X, Pi.single_apply, apply_ite (aeval _)]
/-- 改写后证明求值恒等式。 -/
theorem aevalEq_44 (i l : Fin d) :
    aeval a (pderiv l (subst c (𝓛.R i))) = evalAt c a (pderiv (.inr l) (𝓛.R i)) := by
  rw [pderivEqAeval_2, aevalEq_15]
/-- 改写后证明Function.Injective。 -/
theorem injectiveMatrix_26 (h : LamAevalCond 𝓛 c a) :
    Function.Injective (matrixAux_672 𝓛 c a).mulVecLin := by
  unfold LamAevalCond AevalPderivCond at h
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine h.2 w (fun l hl => ?_) (fun i hi => ?_)
  · have hl' := congrFun hw l
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matrixAux_672, Matrix.of_apply,
      hl, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      Pi.zero_apply] at hl'
    exact hl'
  · have hi' := congrFun hw i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matrixAux_672, Matrix.of_apply,
      hi, ↓reduceIte, Pi.zero_apply] at hi'
    rw [← hi']
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aevalEq_44, mul_comm]
end hijAux
/-- 改写后证明该结论。 -/
theorem basisCard : ArithRelativeFormCond_2 := by
  intro k _ d 𝓛 c a h
  have hs :=
    LinearMap.injective_iff_surjective.mp (injectiveMatrix_26 𝓛 c a h)
  choose v hvAux using fun b : Fin 𝓛.s => hs (Pi.single (𝓛.e b) 1)
  refine ⟨v, fun i j => ?_, fun b i hi => ?_⟩
  · have hij' := congrFun (hvAux i) (𝓛.e j)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matrixAux_672, Matrix.of_apply,
      Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ j), ↓reduceIte, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ] at hij'
    rw [hij']
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [𝓛.e.injective.ne (Ne.symm hij), hij]
  · have hNeA : i ≠ 𝓛.e b := fun h' =>
      hi (h' ▸ Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ b))
    have hb := congrFun (hvAux b) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matrixAux_672, Matrix.of_apply,
      hi, ↓reduceIte] at hb
    simp [hb, hNeA]
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial Arithmetic.V.EffectiveForm
open PowerSeries (constantCoeff coeff X_pow_dvd_iff X_dvd_iff coeff_X_pow_mul'
  coeff_zero_eq_constantCoeff_apply coeff_mk)
namespace MvPolyAevalCond_18
/-- 用归纳法证明aeval。 -/
theorem eDvdAeval {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S] (e : S)
    {x y : σ → S}
    (h : ∀ l, e ∣ x l - y l) (p : MvPolynomial σ R) : e ∣ aeval x p - aeval y p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have hpq : aeval x (p + q) - aeval y (p + q) =
        (aeval x p - aeval y p) + (aeval x q - aeval y q) := by
      simp only [map_add]; ring
    rw [hpq]
    exact dvd_add hp hq
  | mul_X p n hp =>
    have hpn : aeval x (p * X n) - aeval y (p * X n) =
        (aeval x p - aeval y p) * x n + aeval y p * (x n - y n) := by
      simp only [map_mul, aeval_X]; ring
    rw [hpn]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h n) _)
/-- 改写后证明和式恒等式。 -/
theorem aevalEq_123 {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype σ]
    (x h : σ → S)
    (n : σ) : ∑ l, h l * aeval x (pderiv l (X n : MvPolynomial σ R)) = h n := by
  classical
  rw [Finset.sum_eq_single n (fun l _ hl => by rw [pderiv_X_of_ne (Ne.symm hl), map_zero, mul_zero])
    (fun hn => absurd (Finset.mem_univ n) hn)]
  rw [pderiv_X_self, map_one, mul_one]
/-- 用归纳法证明aeval。 -/
theorem powDvdAeval {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype σ] (e : S)
    (x h : σ → S) (hh : ∀ l, e ∣ h l) (p : MvPolynomial σ R) :
    e ^ 2 ∣ aeval (x + h) p - aeval x p - ∑ l, h l * aeval x (pderiv l p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have hpq : aeval (x + h) (p + q) - aeval x (p + q) - ∑ l, h l * aeval x (pderiv l (p + q)) =
        (aeval (x + h) p - aeval x p - ∑ l, h l * aeval x (pderiv l p)) +
        (aeval (x + h) q - aeval x q - ∑ l, h l * aeval x (pderiv l q)) := by
      simp only [map_add, mul_add, Finset.sum_add_distrib]; ring
    rw [hpq]
    exact dvd_add hp hq
  | mul_X p n hp =>
    have hsum : ∑ l, h l * aeval x (pderiv l (p * X n)) =
        (∑ l, h l * aeval x (pderiv l p)) * x n + aeval x p * h n := by
      rw [← aevalEq_123 (R := R) x h n, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [pderiv_mul, map_add, map_mul, aeval_X]
      ring
    have hpn : aeval (x + h) (p * X n) - aeval x (p * X n) - ∑ l,
        h l * aeval x (pderiv l (p * X n)) =
        (aeval (x + h) p - aeval x p - ∑ l, h l * aeval x (pderiv l p)) * x n +
        (aeval (x + h) p - aeval x p) * h n := by
      rw [hsum]
      simp only [map_mul, aeval_X, Pi.add_apply]
      ring
    rw [hpn]
    refine dvd_add (dvd_mul_of_dvd_left hp _) ?_
    rw [sq]
    refine mul_dvd_mul ?_ (hh n)
    exact eDvdAeval e (fun l => by simpa using hh l) p
/-- 改写后证明求值恒等式。 -/
theorem powerSeriesEqMvPoly_2 {k σ : Type} [CommRing k] (x : σ → PowerSeries k)
    (p : MvPolynomial σ k) :
    constantCoeff (aeval x p) = aeval (fun l => constantCoeff (x l)) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
/-- 逐点验证所需的δ存在。 -/
theorem evalE30 {k ι : Type} [Field k] [Fintype ι] {T : Finset ι} {ρ : ι → MvPolynomial ι k}
    {a : ι → k}
    (ha : AevalPderivCond T ρ a) (c : ι → k) : ∃ δ : ι → k, ∀ i ∉ T, ∑ l, δ l * aeval a (pderiv l (ρ i)) =
        c i := by
  classical
  let M : Matrix {i // i ∉ T} {l // l ∉ T} k := Matrix.of fun i l => aeval a (pderiv (l : ι) (ρ i))
  let ext : ({l // l ∉ T} → k) → ι → k := fun w l => if hl : l ∈ T then 0 else w ⟨l, hl⟩
  have fEq : ∀ w l, l ∈ T → ext w l = 0 := fun w l hl => by simp [ext, hl]
  have hsum : ∀ w (i : {i // i ∉ T}), ∑ l, ext w l * aeval a (pderiv l (ρ i)) = (M.mulVec w) i := by
    intro w i
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
      Finset.sum_eq_zero (fun l _ => by rw [fEq w l l.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [ext, M, l.2, mul_comm]
  have hdetAux : M.det ≠ 0 := by
    intro hdetAux
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetAux
    have hvAux : ext w = 0 := ha.2 (ext w) (fEq w) fun i hi => by rw [hsum w ⟨i, hi⟩, hw]; rfl
    exact hw0 (funext fun l => by simpa [ext, l.2] using congrFun hvAux l)
  obtain ⟨w, hw⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdetAux))) fun i => c i
  exact ⟨ext w, fun i hi => by rw [hsum w ⟨i, hi⟩, hw]⟩
/-- 逐点验证所需的y存在。 -/
theorem polyE2 {k ι : Type} [Field k] [Fintype ι] {T : Finset ι} {ρ : ι → MvPolynomial ι k}
    {a : ι → k}
    (ha : AevalPderivCond T ρ a) {m : ℕ} (hm : 0 < m) (x : ι → PowerSeries k)
    (hx0 : ∀ l, constantCoeff (x l) = a l)
    (hx : ∀ i ∉ T, PowerSeries.X ^ m ∣ aeval x (ρ i)) : ∃ y : ι → PowerSeries k,
        (∀ l, PowerSeries.X ^ m ∣ y l - x l) ∧
      (∀ l, constantCoeff (y l) = a l) ∧ ∀ i ∉ T, PowerSeries.X ^ (m + 1) ∣ aeval y (ρ i) := by
  obtain ⟨δ, hδ⟩ := evalE30 ha fun i => -coeff m (aeval x (ρ i))
  have hxa : (fun l => constantCoeff (x l)) = a := funext hx0
  refine ⟨x + fun l => PowerSeries.C (δ l) * PowerSeries.X ^ m, fun l => ?_, fun l => ?_,
      fun i hi => ?_⟩
  · simp only [Pi.add_apply, add_sub_cancel_left]
    exact dvd_mul_left _ _
  · simp [hx0, hm.ne']
  · obtain ⟨A, hA⟩ := hx i hi
    obtain ⟨E, hE⟩ := powDvdAeval (PowerSeries.X ^ m) x
        (fun l => PowerSeries.C (δ l) * PowerSeries.X ^ m) (fun l => dvd_mul_left _ _) (ρ i)
    have key : aeval (x + fun l => PowerSeries.C (δ l) * PowerSeries.X ^ m) (ρ i) =
        PowerSeries.X ^ m * (A + ∑ l, PowerSeries.C (δ l) * aeval x
            (pderiv l (ρ i)) + PowerSeries.X ^ m * E) := by
      rw [sub_sub, sub_eq_iff_eq_add] at hE
      rw [hE, hA, mul_add, mul_add, Finset.mul_sum]
      have hs : ∑ l, PowerSeries.C (δ l) * PowerSeries.X ^ m * aeval x (pderiv l (ρ i)) =
          ∑ l, PowerSeries.X ^ m * (PowerSeries.C (δ l) * aeval x (pderiv l (ρ i))) :=
        Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      ring
    have hCNotMemAdjoin : constantCoeff A = coeff m (aeval x (ρ i)) := by
      rw [hA, coeff_X_pow_mul']
      simp
    rw [key, pow_succ]
    refine mul_dvd_mul_left _ (X_dvd_iff.mpr ?_)
    simp only [map_add, map_sum, map_mul, PowerSeries.constantCoeff_C, powerSeriesEqMvPoly_2, hxa,
        hCNotMemAdjoin, hδ i hi, map_pow,
      PowerSeries.constantCoeff_X, zero_pow hm.ne', zero_mul, add_zero]
    ring
end MvPolyAevalCond_18
open MvPolyAevalCond_18 in
/-- 用归纳法证明MvPolyAevalCond_18。 -/
theorem hstepPowerSeries : MvPolyAevalCond_18 := by
  intro k ι _ _ T ρ a u ha hu
  have hstepA : ∀ (n : ℕ) (x : ι → PowerSeries k),
      ((∀ l, constantCoeff (x l) = a l) ∧ ∀ i ∉ T, PowerSeries.X ^ (n + 2) ∣ aeval x (ρ i)) →
      ∃ y : ι → PowerSeries k, ((∀ l, constantCoeff (y l) = a l) ∧ ∀ i ∉ T,
          PowerSeries.X ^ (n + 3) ∣ aeval y (ρ i)) ∧
        ∀ l, PowerSeries.X ^ (n + 2) ∣ y l - x l := fun n x hx => by
    obtain ⟨y, h1, h2, h3⟩ := polyE2 ha (m := n + 2) (by omega) x hx.1 hx.2
    exact ⟨y, ⟨h2, h3⟩, h1⟩
  choose! next hnext using hstepA
  let x0 : ι → PowerSeries k := (fun l => PowerSeries.C (a l)) + fun l =>
      PowerSeries.C (u l) * PowerSeries.X
  have h0 : (∀ l, constantCoeff (x0 l) = a l) ∧ ∀ i ∉ T,
      PowerSeries.X ^ (0 + 2) ∣ aeval x0 (ρ i) := by
    refine ⟨fun l => by simp [x0], fun i hi => ?_⟩
    obtain ⟨E, hE⟩ := powDvdAeval (PowerSeries.X : PowerSeries k)
        (fun l => PowerSeries.C (a l)) (fun l => PowerSeries.C (u l) * PowerSeries.X)
      (fun l => dvd_mul_left _ _) (ρ i)
    have hC : ∀ p : MvPolynomial ι k, aeval (fun l => PowerSeries.C (a l)) p =
        PowerSeries.C (aeval a p) :=
      fun p => MvPolynomial.aeval_algebraMap_apply (R := k) (A := k) (B := PowerSeries k) a p
    have hs : ∑ l, PowerSeries.C (u l) * PowerSeries.X * aeval (fun l => PowerSeries.C (a l))
        (pderiv l (ρ i)) = 0 := by
      simp_rw [hC]
      rw [show ∑ l, PowerSeries.C (u l) * PowerSeries.X * PowerSeries.C (aeval a (pderiv l (ρ i))) =
          PowerSeries.X * PowerSeries.C (∑ l, u l * aeval a (pderiv l (ρ i))) by
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring, hu i hi, map_zero, mul_zero]
    rw [hC, ha.1 i hi, map_zero, hs, sub_zero, sub_zero] at hE
    exact ⟨E, hE⟩
  let s : ℕ → ι → PowerSeries k := fun n => Nat.rec x0 (fun n x => next n x) n
  have hs : ∀ n, (∀ l, constantCoeff (s n l) = a l) ∧ ∀ i ∉ T,
      PowerSeries.X ^ (n + 2) ∣ aeval (s n) (ρ i) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact (hnext n (s n) ih).1
  have hsucc : ∀ n l, PowerSeries.X ^ (n + 2) ∣ s (n + 1) l - s n l :=
      fun n => (hnext n (s n) (hs n)).2
  have hcoeff : ∀ j n l, j ≤ n → coeff j (s n l) = coeff j (s j l) := by
    intro j n l hjn
    induction n, hjn using Nat.le_induction with
    | base => rfl
    | succ n hjn ih =>
      rw [← ih]
      have h := X_pow_dvd_iff.mp (hsucc n l) j (by omega)
      rwa [map_sub, sub_eq_zero] at h
  let γ : ι → PowerSeries k := fun l => PowerSeries.mk fun j => coeff j (s j l)
  have hγ : ∀ n l, PowerSeries.X ^ (n + 1) ∣ γ l - s n l :=
      fun n l => X_pow_dvd_iff.mpr fun j hj => by
    rw [map_sub, coeff_mk, hcoeff j n l (by omega), sub_self]
  refine ⟨γ, fun l => ⟨?_, ?_⟩, fun i hi => ?_⟩
  · rw [coeff_mk]
    simp [s, x0]
  · rw [coeff_mk]
    have h := X_pow_dvd_iff.mp (hsucc 0 l) 1 (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [show (1 : ℕ) = 0 + 1 from rfl, h]
    simp [s, x0]
  · ext n
    have h1 := eDvdAeval _ (hγ n) (ρ i)
    have h2 := dvd_trans (pow_dvd_pow PowerSeries.X (Nat.le_succ (n + 1))) ((hs n).2 i hi)
    have h3 := X_pow_dvd_iff.mp (by simpa using dvd_add h1 h2) n (Nat.lt_succ_self n)
    simpa using h3
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.One Arithmetic.AllDegreesForm
  Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open AbcStatement (ht)
namespace NumberFieldFinrankCond_24
/-- 由div_nonneg推出ht非负。 -/
theorem valNonneg2 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 由线性关系推出heightCore至少为一。 -/
theorem oneLeHeight {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) : 1 ≤
    heightCore c := by
  unfold heightCore
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => valNonneg2 (c k)]
/-- 由h.1.trans推出BddDegA。 -/
theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Arithmetic.V.EffectiveForm.BddDegA g P)
    (hg : g ≤ g') :
    Arithmetic.V.EffectiveForm.BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
/-- 由h.1.trans推出CardAbs。 -/
theorem sizeBound_2 {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 : EliminationChart σ r} {g g' : ℕ}
    (h : 𝓛.CardAbs g)
    (hg : g ≤ g') : 𝓛.CardAbs g' :=
  ⟨h.1.trans hg, fun i => boundedDegree (h.2.1 i) hg, fun i => boundedDegree (h.2.2 i) hg⟩
/-- 由hH推出MvPolyAevalCond_2。 -/
theorem arithOne {σ K : Type} [Field K] [NumberField K] {e e' : ℕ} {r r' : ℝ} {t : σ → K}
    (h : MvPolyAevalCond_2 e r t) (he : e ≤ e') (hr : r ≤ r') : MvPolyAevalCond_2 e' r' t := by
  obtain ⟨H, hH, hdegAux, hc, htRank⟩ := h
  exact ⟨H, hH, hdegAux.trans he, fun α => (hc α).trans hr, htRank⟩
/-- 改写后证明MvPolyAevalCond_2。 -/
theorem xNeZeroTotalDegreeX {K : Type} [Field K] [NumberField K] {s e : ℕ} {r : ℝ}
    {t : Fin s → K} (i : Fin s)
    (hi : t i = 0) (he : 1 ≤ e) (hr : 0 ≤ r) : MvPolyAevalCond_2 e r t := by
  classical
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact he, fun α => ?_, by simp [hi]⟩
  rw [coeff_X]
  split_ifs <;> simp [AbcStatement.ht, Height.logHeight₁_one, Height.logHeight₁_zero, hr]
/-- 改写后证明LinearIndependent。 -/
theorem linearIndependentRow {k : Type} [Field k] {d : ℕ} {𝓛 : EliminationChart (Fin d) 0}
    {c : 𝓛.γ → k}
    {a : Fin d → k} {v : Matrix (Fin 𝓛.s) (Fin d) k} (hvAux : UnivDerivationCond 𝓛 c a v) :
        LinearIndependent k v.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 := congrFun hg (𝓛.e j)
  simp only [Matrix.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hvAux.1, Pi.zero_apply] at h0
  simpa using h0
/-- 清分母后证明乘积的上界。 -/
theorem subBound_2 {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (hJ0Aux : 0 ≤ J) (hvAux : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have hA0Core : 0 ≤ A := le_trans (div_nonneg hJ0Aux (by positivity)) hvAux
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left hA0Core hs1
  have hExpBd9 : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have hCLeSetoidSmul : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith
/-- 由多项式不等式推出和式的上界。 -/
theorem sumLePow_15 {ι : Type} [Fintype ι] (h : ι → ℝ) {C d : ℕ} {J : ℝ}
    (htermA : ∀ i, h i ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) (hcard : Fintype.card ι ≤ 2 * C)
    (hC : 6 ≤ C)
    (hD : 16 * d ^ 2 ≤ C) (hJA : 1 ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have hcardCore : (Fintype.card ι : ℝ) ≤ 2 * C := by exact_mod_cast hcard
  have hM0Aux : 0 ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have h1 : (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * C * J / 8 :=
    calc (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * (C / 16) * (2 * J) := by
          gcongr
          · linarith
          · linarith
      _ = C * C * J / 8 := by ring
  have h2 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 * J := by
    have hC3 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ (C : ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith
  have h3 : 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1)) ≤ 2 * C * (C * C * J / 8) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  push_cast
  calc ∑ i, h i ≤ ∑ _i : ι, ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) :=
        Finset.sum_le_sum fun i _ => htermA i
    _ = (Fintype.card ι : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := mul_le_mul_of_nonneg_right hcardCore hM0Aux
    _ ≤ (C : ℝ) ^ 3 * J := by nlinarith
/-- 由线性关系推出乘积的上界。 -/
theorem mulLeAdd_46 {G Q M : ℕ} {H S J : ℝ} (hG : G ≤ 2 ^ 2 ^ M) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (hJA : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (G : ℝ) * H ≤ J / (Q + 1) := by
  have h1 : (((Q + 1) * G : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by
    exact_mod_cast addLePow_22 hG
  push_cast at h1 hJA
  rw [le_div_iff₀ (by positivity)]
  calc (G : ℝ) * H * (Q + 1) = ((Q : ℝ) + 1) * G * H := by ring
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * H := mul_le_mul_of_nonneg_right h1 hH
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * (H + S) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ J := hJA
/-- 由线性关系推出大小关系。 -/
theorem oneLePowLeMulOfOneLeRightLe {Q M : ℕ} {H S J : ℝ} (hH : 1 ≤ H) (hS : 0 ≤ S)
    (hJA : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (M : ℝ) ≤ J ∧ 1 ≤ J := by
  have hP : (M : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast mLePow Q M
  have hP1 : (1 : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hle : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) * (H + S) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  exact ⟨by linarith, by linarith⟩
end NumberFieldFinrankCond_24
/-- 分情形证明该结论。 -/
theorem hsizePowBound : AbcRelativeFixedDegreeCond_2 := by
  intro hSLCore hSubmLeM hTB supportCoeff_37 factorialAux_190 hCLeH_2 hGLeMul withTopAux_4 htraceAux k F _ _ _ _ _ d n L Q x₀ 𝓛 c hd hx0 hx1 hsize ofPowerSeriesAux
      hs hL hContradiction
    hJA
  have toAffineAux_5 : 6 ≤ factorialAux_3 d := NumberFieldFinrankCond_24.unfoldFactorialLe d
  have carrierAux_16 : 16 * d ^ 2 ≤ factorialAux_3 d := NumberFieldFinrankCond_24.powBoundAux_191 d
  have hMC : 4 * (n + 2) * factorialAux_3 d ≤ factorialAux_18 d n L := (NumberFieldFinrankCond_24.addBound_61 d n L).2
  have hS0 : 0 ≤ logFinrank (2 ^ 2 ^ factorialAux_18 d n L) k := le_trans zero_le_one ((hSLCore k).2 _).1
  obtain ⟨argumentAux_8, hJ1⟩ := NumberFieldFinrankCond_24.oneLePowLeMulOfOneLeRightLe (NumberFieldFinrankCond_24.oneLeHeight c) hS0 hJA
  have hJ0Aux : 0 ≤ ht x₀ := by linarith
  by_cases hz : ∃ i, lmulCharpoly k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact NumberFieldFinrankCond_24.xNeZeroTotalDegreeX (t := lmulCharpoly k d x₀ ∘ 𝓛.e) i hi Nat.one_le_two_pow
      (div_nonneg hJ0Aux (by positivity))
  simp only [not_exists] at hz
  obtain ⟨v, hvAux⟩ := hTB k d 𝓛 c _ ofPowerSeriesAux
  obtain ⟨N, ξ, hN, hξ, hSphereMem⟩ := withTopAux_4 d
  have hg1 : 2 ^ 2 ^ L ≤ max (2 ^ 2 ^ L) (factorialAux_3 d) := le_max_left _ _
  have hg2 : factorialAux_3 d ≤ max (2 ^ 2 ^ L) (factorialAux_3 d) := le_max_right _ _
  have hsize' := NumberFieldFinrankCond_24.sizeBound_2 hsize hg1
  rcases supportCoeff_37 d k d _ N 𝓛 c _ v ξ le_rfl hsize' ofPowerSeriesAux hvAux fun i =>
      NumberFieldFinrankCond_24.boundedDegree (hξ i) hg2 with
    hrel | hHeightOneSpectrumAsIdeal
  ·
    have hlev := NumberFieldFinrankCond_24.maxLePow_8 hSubmLeM d n L
    exact NumberFieldFinrankCond_24.arithOne hrel hlev
      (NumberFieldFinrankCond_24.mulLeAdd_46 hlev (by linarith [NumberFieldFinrankCond_24.oneLeHeight c]) hS0 hJA)
  have hG := hSphereMem k F x₀ 𝓛.s v hd hx0 hx1 (NumberFieldFinrankCond_24.linearIndependentRow hvAux) hHeightOneSpectrumAsIdeal
  obtain ⟨r, renameAux_8, c', x, V, A, f, hr, hsr, hHc_3, hHc_2, hc', isInt181, hHr_2, hxf, hxP⟩ :=
    factorialAux_190 k d _ (factorialAux_3 d) N 𝓛 c _ v ξ (by omega) hg2 hsize' ofPowerSeriesAux hvAux hξ hz
  have hMulEqMulLeMulOfNonnegRight : 2 * ((n : ℝ) + 2) * (factorialAux_3 d : ℝ) ≤ ht x₀ := by
    have h4 : ((4 * (n + 2) * factorialAux_3 d : ℕ) : ℝ) ≤ (factorialAux_18 d n L : ℝ) := by exact_mod_cast hMC
    push_cast at h4
    have : 0 ≤ ((n : ℝ) + 2) * (factorialAux_3 d : ℝ) := by positivity
    linarith only [this, h4, argumentAux_8]
  have hle : ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤ 𝓛.s * intCoeff x₀ - factorialAux_3 d :=
    NumberFieldFinrankCond_24.subBound_2 hs hJ0Aux hContradiction hMulEqMulLeMulOfNonnegRight
  have hG' : FinitePlaceInfinitePlaceCond x V (ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
    refine hGLeMul k (Fin 𝓛.s) _ _ f x V _ _ hle ?_
    have e1 : x ∘ f = fun i : {i // aeval (lmulCharpoly k d x₀) (ξ i) ≠ 0} =>
        aeval (lmulCharpoly k d x₀) (ξ i) :=
      funext fun i => (hxf i).1
    have e2 : V.submatrix id f = Matrix.of fun b (i : {i // aeval (lmulCharpoly k d x₀) (ξ i) ≠ 0}) =>
        ∑ l, aeval (lmulCharpoly k d x₀) (pderiv l (ξ i)) * v b l := by
      ext b i
      simp [Matrix.submatrix_apply, (hxf i).2 b]
    rw [e1, e2]
    exact hG
  have htermA : ∀ l, ht (x l) ≤ (factorialAux_3 d : ℝ) * (d : ℝ) ^ 2 * (ht x₀ + 1) + factorialAux_3 d := by
    intro l
    obtain ⟨P, hP, hPx⟩ := hxP l
    rw [hPx]
    exact (hCLeH_2 k F d x₀ hd).2 _ P hP
  have hdd : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
  have hcard : Fintype.card (Fin 𝓛.s ⊕ Fin r) ≤ 2 * factorialAux_3 d := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hsum := NumberFieldFinrankCond_24.sumLePow_15 _ htermA hcard toAffineAux_5 carrierAux_16 hJ1
  have hC3 : 2 * factorialAux_3 d ≤ factorialAux_3 d ^ 3 := by
    have e : factorialAux_3 d ^ 3 = factorialAux_3 d * factorialAux_3 d * factorialAux_3 d := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.mul_le_mul toAffineAux_5 toAffineAux_5))
  have hrel := htraceAux k (factorialAux_3 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) Q 𝓛.s r renameAux_8 c' x V A (ht x₀)
      (by omega)
    (NumberFieldFinrankCond_24.mulLePow_11 d n L hL) hs hr (by omega) hHc_3
    (NumberFieldFinrankCond_24.sizeBound_2 hHc_2 (NumberFieldFinrankCond_24.maxLePow_6 d L)) isInt181
        (by rw [hc']; exact hJA) hsum hG'
  rw [hHr_2] at hrel
  exact hrel
end Arithmetic.RelativeForm
end
end

/- P.M17868 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
namespace Arithmetic.RelativeForm
open Polynomial Arithmetic.One Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
/-- 用归纳法证明该结论。 -/
private theorem hcongStep (hU : PowerSeriesMonicCond) (hT : PowerSeriesEvalCond) (hN : AbsoluteValueEvalCond)
    (hP : ArithVariantsCond_5)
    (hC : AbsoluteValuePrimeCond) (h₂ : AbsoluteValuePrimeCond_3) (h₃ : CharZeroAbsoluteValueCond_5) (hS : ArithRelativeFormCond_14) :
        ArithRelativeFormCond_13 := by
  intro subfieldInvFun hSp hB L _ _ _ w d n q N ρ g x hn hg hdegAux hx hx0 hsym hq hDLtQ hna hwq hN1 hρ hcong
  have step := hS hC hB hU hT hN (hP hSp subfieldInvFun hU) h₂ h₃
  have base : PowerSeriesMonicCond_2 w q N ρ 0 := by
    intro g hg hd _ _ x hx _
    rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
    exact absurd hx one_ne_zero
  have all : ∀ m ≤ d, PowerSeriesMonicCond_2 w q N ρ m := by
    intro m
    induction m with
    | zero => intro _; exact base
    | succ m ih => intro hm; exact step L w q m N ρ hq (by omega) hna hwq hN1 hρ (ih (by omega))
  exact all n hn g hg hdegAux (fun s hs => hsym s hs) (fun s hs h => hcong s hs h) x hx hx0
/-- 由hcongStep推出该结论。 -/
theorem hcongStepHunitOrder : ArithRelativeFormCond_13 :=
  hcongStep hunitOrder powerSeriesCoeff_2 subNeZeroPos hasseDerivEval applyIntCastLeOneMapNeg inlInrLtTrans
      rangeHGdef_2 inlInrOnePos
end Arithmetic.RelativeForm
noncomputable section
namespace Arithmetic.RelativeForm
open Polynomial Arithmetic.One
open Arithmetic.One.ArithRelativeFormCond_4 (monicEqD polynomialMapSumGt_2 rootsEqMultiset univEqMultiset
  existsCardCardSubtype powerSeriesDualNumber trivSqZeroExtEq evalEqDerivative_4 trivSqZeroExtEqDualNumber)
namespace ArithRelativeFormCond_4
/-- 改写后证明arithOne_3恒等式。 -/
theorem lmulCharpolyEqLmul_2 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    {d : ℕ} (x₀ : F) (hd : Module.finrank k F = d) :
    arithOne_3 (lmulCharpoly k d x₀) = (Algebra.lmul k F x₀).charpoly := by
  have hm := LinearMap.charpoly_monic (Algebra.lmul k F x₀)
  have hn : (Algebra.lmul k F x₀).charpoly.natDegree = d := by
    rw [LinearMap.charpoly_natDegree, hd]
  conv_rhs => rw [hm.as_sum, hn]
  rw [arithOne_3, ← Fin.sum_univ_eq_sum_range
      (fun i => C ((Algebra.lmul k F x₀).charpoly.coeff i) * X ^ i) d]
  rfl
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEq_170 {k F L : Type} [Field k] [Field F] [Algebra k F] [Field L]
    [Algebra k L]
    {d : ℕ} (σ : Fin d → (F →ₐ[k] L)) (e : Module.Basis (Fin d) k F) (x : F) :
    (Matrix.of fun i j => σ i (e j)) * (Algebra.leftMulMatrix e x).map (algebraMap k L) =
      Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j) := by
  ext i j
  have h : σ i (x * e j) = ∑ l, σ i (e l) * algebraMap k L (e.repr (x * e j) l) := by
    conv_lhs => rw [← e.sum_repr (x * e j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.of_apply, ← map_mul, h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  rfl
/-- 用外延性验证Matrix.of非零。 -/
theorem matrixNeZero_9 {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    [Field L] [Algebra k L] [IsAlgClosed L] {d : ℕ} (σ : Fin d ≃ (F →ₐ[k] L))
    (e : Module.Basis (Fin d) k F) :
    (Matrix.of fun i j => σ i (e j)).det ≠ 0 := by
  have hT : (Matrix.of fun i j => σ i (e j)) =
      (Algebra.embeddingsMatrixReindex k L e σ).transpose := by
    ext i j
    rfl
  rw [hT, Matrix.det_transpose]
  intro h0
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two k L e σ
  rw [h0, zero_pow two_ne_zero, ← map_zero (algebraMap k L)] at h
  exact Algebra.discr_not_zero_of_basis k e ((algebraMap k L).injective h)
/-- 改写后证明Algebra.lmul恒等式。 -/
theorem lmulEqProd {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    [Field L] [Algebra k L] [IsAlgClosed L] {d : ℕ} (σ : Fin d ≃ (F →ₐ[k] L)) (x : F)
    (hd : Module.finrank k F = d) :
    (Algebra.lmul k F x).charpoly.map (algebraMap k L) = ∏ i, (X - C (σ i x)) := by
  let e : Module.Basis (Fin d) k F := Module.finBasisOfFinrankEq k F hd
  have hQ : IsUnit (Matrix.of fun i j => σ i (e j)).det := (matrixNeZero_9 σ e).isUnit
  have hM : (Algebra.leftMulMatrix e x).map (algebraMap k L) =
      (Matrix.of fun i j => σ i (e j))⁻¹ *
        (Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j)) := by
    rw [← matrixEq_170 (fun i => σ i) e x, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul k F x) e, ← Algebra.leftMulMatrix_apply,
    ← Matrix.charpoly_map, hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hQ,
    Matrix.mul_one, Matrix.charpoly_diagonal]
end ArithRelativeFormCond_4
open ArithRelativeFormCond_4 in
set_option maxHeartbeats 350000 in
/-- 由整数约束推出该结论。 -/
theorem lmulCharpolyPowerSeries : ArithRelativeFormCond_4 := by
  intro ext4 hRootAux_3 k F L _ _ _ _ _ _ _ _ _ d x₀ σ u γ hd subgroupSubgroupEquiv_5
  classical
  set t := lmulCharpoly k d x₀ with ht
  set U : k[X] := ∑ l, C (u l) * X ^ (l : ℕ) with hU
  set G : (PowerSeries L)[X] := arithOne_3 (fun l => PowerSeries.map (algebraMap k L) (γ l)) with hG
  have hGLeSize : (arithOne_3 t).map (algebraMap k L) = ∏ i, (X - C (σ i x₀)) := by
    rw [ht, lmulCharpolyEqLmul_2 x₀ hd]
    exact Arithmetic.RelativeForm.ArithRelativeFormCond_4.lmulEqProd (k := k) (F := F) (L := L) σ x₀ hd
  have hsym : ∀ s ∈ rangeCoeff_2 d G, PowerSeries.coeff 0 s = 0 → s = 0 := by
    intro s hs h0
    let φ : PowerSeries k →ₐ[ℚ] PowerSeries L := (PowerSeries.map (algebraMap k L)).toRatAlgHom
    have hmem : s ∈ rangeCoeffSymbols (φ ∘ γ) := List.mem_append_left _ hs
    rw [ext4.1 _ _ φ d γ] at hmem
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    have rEqZero : PowerSeries.coeff 0 f = 0 := by
      apply (algebraMap k L).injective
      simpa [φ] using h0
    rw [subgroupSubgroupEquiv_5.2 f hf rEqZero, map_zero]
  obtain ⟨a, hPolyEqZero_2, -, hValuationIff⟩ := hRootAux_3 L d G (monicEqD _).1 (monicEqD _).2 hsym
  have hconst : ∏ j, (X - C (PowerSeries.coeff 0 (a j))) = ∏ i, (X - C (σ i x₀)) := by
    have h := congrArg (Polynomial.map (PowerSeries.constantCoeff (R := L))) hPolyEqZero_2
    have h1 : ∀ l, PowerSeries.constantCoeff (PowerSeries.map (algebraMap k L) (γ l)) =
        algebraMap k L (t l) :=
      fun l => by rw [← (subgroupSubgroupEquiv_5.1 l).1, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
                    PowerSeries.coeff_map]
    rw [hG, polynomialMapSumGt_2] at h
    simp only [h1] at h
    rw [← hGLeSize, polynomialMapSumGt_2, h]
    simp [Polynomial.map_prod]
  have hroots : Multiset.map (fun j => PowerSeries.coeff 0 (a j)) Finset.univ.val =
      Multiset.map (fun i => σ i x₀) Finset.univ.val := by
    rw [← rootsEqMultiset, hconst, rootsEqMultiset]
  obtain ⟨e, he⟩ := existsCardCardSubtype _ _ hroots.symm
  refine ⟨fun i => a (e i), ?_, fun i => ⟨he i, ?_⟩⟩
  · rw [hPolyEqZero_2]
    exact (Equiv.prod_comp e fun j => X - C (a j)).symm
  set y := σ i x₀ with hy
  set m := rootMultiplicity x₀ ((arithOne_3 t).map (algebraMap k F)) with hm
  have hLogLeL : m = Multiset.count y (Multiset.map (fun i => σ i x₀) Finset.univ.val) := by
    rw [← rootsEqMultiset, ← hGLeSize, count_roots, hm,
      eq_rootMultiplicity_map (σ i : F →+* L).injective x₀, Polynomial.map_map]
    congr 2
    exact (σ i).comp_algebraMap
  have hm1 : 1 ≤ m := by
    rw [hLogLeL]
    exact Multiset.one_le_count_iff_mem.2 (Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  have hdvd : (X - C (a (e i))) ^ m ∣ G := by
    rw [hPolyEqZero_2, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j => PowerSeries.coeff 0 (a j) = y)]
    refine Dvd.dvd.mul_right (dvd_of_eq ?_) _
    have h : ∀ j ∈ Finset.univ.filter (fun j => PowerSeries.coeff 0 (a j) = y),
        X - C (a j) = X - C (a (e i)) := fun j hj => by
      rw [hValuationIff j (e i) ((Finset.mem_filter.1 hj).2.trans (he i).symm)]
    rw [Finset.prod_congr rfl h, Finset.prod_const,
        univEqMultiset (fun j => PowerSeries.coeff 0 (a j)) y,
      hroots, ← hLogLeL]
  have oneLeExpExp : eval (a (e i)) (hasseDeriv (m - 1) G) = 0 := by
    have hG0Aux : G ≠ 0 := (monicEqD _).1.ne_zero
    have hlt : m - 1 < rootMultiplicity (a (e i)) G := by
      have := (le_rootMultiplicity_iff hG0Aux).2 hdvd
      omega
    have h1 := isRoot_iterate_derivative_of_lt_rootMultiplicity hlt
    rw [← factorial_smul_hasseDeriv, IsRoot.def, LinearMap.smul_apply, eval_smul,
        nsmul_eq_mul] at h1
    have hNeA : ((m - 1).factorial : PowerSeries L) ≠ 0 := fun h => by
      have h2 := congrArg (PowerSeries.coeff 0) h
      simp [Nat.factorial_ne_zero] at h2
    exact (mul_eq_zero.1 h1).resolve_left hNeA
  have hGEqMvPoly : G.map (powerSeriesDualNumber L) =
      ((arithOne_3 t).map (algebraMap k L)).map (TrivSqZeroExt.inlHom L L) +
        C DualNumber.eps * (U.map (algebraMap k L)).map (TrivSqZeroExt.inlHom L L) := by
    have h1 : ∀ l, powerSeriesDualNumber L (PowerSeries.map (algebraMap k L) (γ l)) =
        TrivSqZeroExt.inl (algebraMap k L (t l)) + DualNumber.eps * TrivSqZeroExt.inl
            (algebraMap k L (u l)) :=
      fun l => by rw [trivSqZeroExtEq, PowerSeries.coeff_map, PowerSeries.coeff_map, (subgroupSubgroupEquiv_5.1 l).1,
                    (subgroupSubgroupEquiv_5.1 l).2,
        trivSqZeroExtEqDualNumber]
    rw [hG, polynomialMapSumGt_2, polynomialMapSumGt_2, polynomialMapSumGt_2, hU]
    simp only [h1, arithOne_3, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X,
        map_C, C_add, C_mul,
      Finset.mul_sum]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [TrivSqZeroExt.inlHom_apply]
    ring
  have hfo := congrArg (fun z => (powerSeriesDualNumber L z).snd) oneLeExpExp
  simp only [map_zero, TrivSqZeroExt.snd_zero] at hfo
  rw [← eval_map_apply, ← hasseDeriv_map, hGEqMvPoly, trivSqZeroExtEq, he i, map_add, ← smul_eq_C_mul,
      map_smul,
    smul_eq_C_mul, hasseDeriv_map (TrivSqZeroExt.inlHom L L),
        hasseDeriv_map (TrivSqZeroExt.inlHom L L), evalEqDerivative_4,
    hasseDeriv_map, hasseDeriv_map, derivative_map,
    eval_map_algebraMap, eval_map_algebraMap] at hfo
  have hσ : ∀ P : k[X], aeval (σ i x₀) P = σ i (aeval x₀ P) :=
      fun P => aeval_algHom_apply (σ i) x₀ P
  rw [hσ, hσ] at hfo
  have hF0 : (arithOne_3 t).map (algebraMap k F) ≠ 0 := ((monicEqD t).1.map _).ne_zero
  have hD : aeval x₀ (derivative (hasseDeriv (m - 1) (arithOne_3 t))) ≠ 0 := by
    intro h0
    rw [← eval_map_algebraMap, ← derivative_map, ← hasseDeriv_map] at h0
    have hcomp := LinearMap.congr_fun (hasseDeriv_comp (R := F) 1 (m - 1))
        ((arithOne_3 t).map (algebraMap k F))
    rw [LinearMap.comp_apply, hasseDeriv_one', show 1 + (m - 1) = m by omega, Nat.choose_one_right,
      LinearMap.smul_apply] at hcomp
    rw [hcomp, eval_smul, smul_eq_zero] at h0
    have h3 := eval_iterate_derivative_rootMultiplicity (p := (arithOne_3 t).map (algebraMap k F))
        (t := x₀)
    rw [← hm, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul] at h3
    have h4 := eval_divByMonic_pow_rootMultiplicity_ne_zero x₀ hF0
    rw [← hm] at h4
    rcases h0 with h0 | h0
    · omega
    · rw [h0, smul_zero] at h3
      exact h4 (by simpa [Nat.factorial_ne_zero] using h3.symm)
  show PowerSeries.coeff 1 (a (e i)) =
    σ i (-aeval x₀ (hasseDeriv (m - 1) U) / aeval x₀ (derivative (hasseDeriv (m - 1) (arithOne_3 t))))
  rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero (σ i)).2 hD)]
  linear_combination hfo
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open Polynomial NumberField Arithmetic.One
namespace ArithRelativeFormCond_10
/-- 用归纳法证明求值恒等式。 -/
theorem powerSeriesEqMvPoly_2 {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.constantCoeff (MvPolynomial.aeval γ f) =
      MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (γ l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]
/-- 用归纳法证明系数恒等式。 -/
theorem powerSeriesEqMvPoly_3 {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (γ l)) (MvPolynomial.pderiv l f) *
        PowerSeries.coeff 1 (γ l) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    simp [PowerSeries.coeff_one]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, PowerSeries.coeff_mul]
    simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.map_singleton,
      Finset.sum_cons, Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          powerSeriesEqMvPoly_2]
    simp [hp, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, mul_comm]
    simp only [mul_add, Finset.sum_add_distrib, apply_ite (MvPolynomial.aeval _), map_zero, mul_ite,
        mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    ring_nf
/-- 逐点验证所需的f存在。 -/
theorem sEqPowerSeries (hS : MvPolyFactorialCond) {k L : Type} [Field k] [NumberField k] [Field L]
    [CharZero L] [Algebra k L]
    {d : ℕ} {t u : Fin d → k} {γ : Fin d → PowerSeries k} (hγ : PowerSeriesCoeffCond t u γ) {s : PowerSeries L}
    (hs : s ∈ rangeCoeffSymbols (fun l => PowerSeries.map (algebraMap k L) (γ l))) :
    ∃ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ PowerSeries.coeff 0 s =
          algebraMap k L (MvPolynomial.aeval t f) ∧
        powerSeriesCoeff s = algebraMap k L (valuationEq_9 t u f) := by
  have h₁ := hS.1 _ _ (PowerSeries.map (algebraMap k L)).toRatAlgHom d γ
  have h₂ := hS.1 (MvPolynomial (Fin d) ℚ) (PowerSeries k) (MvPolynomial.aeval γ) d MvPolynomial.X
  have hX : ⇑(MvPolynomial.aeval γ) ∘ (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) = γ :=
    funext fun l => MvPolynomial.aeval_X γ l
  rw [hX] at h₂
  have hγ' : ((PowerSeries.map (algebraMap k L)).toRatAlgHom ∘ γ) =
      fun l => PowerSeries.map (algebraMap k L) (γ l) := rfl
  rw [← hγ', h₁] at hs
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
  have hs₁ := hs₀
  rw [h₂] at hs₁
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs₁
  have hc : (fun l => PowerSeries.constantCoeff (γ l)) = t :=
    funext fun l => by simpa using (hγ.1 l).1
  have hu : ∀ l, PowerSeries.coeff 1 (γ l) = u l := fun l => (hγ.1 l).2
  have h0Aux : PowerSeries.coeff 0 (MvPolynomial.aeval γ f) = MvPolynomial.aeval t f := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeriesEqMvPoly_2, hc]
  have h1Core : PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l := by
    rw [powerSeriesEqMvPoly_3, hc]
    simp only [hu]
  have hm : ∀ n, PowerSeries.coeff n ((PowerSeries.map (algebraMap k L)).toRatAlgHom
      (MvPolynomial.aeval γ f)) =
      algebraMap k L (PowerSeries.coeff n (MvPolynomial.aeval γ f)) :=
          fun n => PowerSeries.coeff_map _ _ _
  refine ⟨f, hf, fun h0 => ?_, ?_, ?_⟩
  · rw [hm, h0Aux, map_eq_zero_iff _ (algebraMap k L).injective] at h0
    rw [hγ.2 _ hs₀ (h0Aux.trans h0), map_zero]
  · rw [hm, h0Aux]
  · rw [powerSeriesCoeff, hm, hm, h0Aux, h1Core, valuationEq_9, map_div₀]
/-- 改写后证明Monic等条件同时成立。 -/
theorem monicEqEval {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (a : Fin d → R) :
    (∏ i, (X - C (a i))).Monic ∧ (∏ i, (X - C (a i))).natDegree = d ∧
      ∀ i, (∏ j, (X - C (a j))).eval (a i) = 0 := by
  refine ⟨monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i), ?_, fun i => ?_⟩
  · rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i)]
    simp
  · rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
/-- 整理多项式得乘积恒等式。 -/
theorem prodEq_25 {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) :
    (-1) ^ d * (∏ i, (X - C (a i))).comp (1 - X) = ∏ i, (X - C (1 - a i)) := by
  rw [prod_comp]
  have : ((-1) ^ d : R[X]) = ∏ _i : Fin d, (-1) := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [sub_comp, X_comp, C_comp, map_sub, map_one]
  ring
/-- 改写后证明所需的L存在。 -/
theorem algebraMapDistinct (hE : Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond.NumberFieldAbsoluteValueCond_3) {F : Type} [Field F]
    [NumberField F]
    (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
        (w' : AbsoluteValue L ℝ),
      (∀ z, w' (ι z) = w z) ∧ (IsNonarchimedean w' ∨ ∀ n : ℕ, w (n : F) = n) := by
  rcases hw with hw | ⟨τ, hτ⟩
  · obtain ⟨L, i₁, i₂, i₃, ι, w', hw', h⟩ := hE F w hw
    exact ⟨L, i₁, i₂, i₃, ι, w', h, Or.inl hw'⟩
  · refine ⟨ℂ, inferInstance, inferInstance, inferInstance, τ, NormedField.toAbsoluteValue ℂ,
        fun z => ?_,
      Or.inr fun n => ?_⟩
    · rw [NormedField.toAbsoluteValue_apply, hτ]
    · rw [hτ, map_natCast]
      simp
/-- 由线性关系推出val5的上界。 -/
theorem normLeEval (hS : MvPolyFactorialCond) (hA : NumberFieldCharZeroCond_3) (hR : CharZeroIsAlgClosedCond_19) (hT : CharZeroIsAlgClosedCond_18)
    (hC : CharZeroIsAlgClosedCond_57) {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
        [Algebra k F]
    (w : AbsoluteValue F ℝ) {d : ℕ} (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k)
    (hd : Module.finrank k F = d) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1)
    (lmulCharpoly_4 : PowerSeriesCoeffCond (lmulCharpoly k d x₀) u γ)
    {L : Type} [Field L] [CharZero L] [IsAlgClosed L] (ι : F →+* L) (w' : AbsoluteValue L ℝ)
    (fEq : ∀ z, w' (ι z) = w z) (hna : IsNonarchimedean w' ∨ ∀ n : ℕ, w (n : F) = n)
    (diffExp : ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      w (algebraMap k F (valuationEq_9 (lmulCharpoly k d x₀) u f)) ≤ 1) :
    w (val5 x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (val5 x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 →
        (∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
          MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 →
          ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (lmulCharpoly k d x₀) f)) = N ^ (-e) ∧
            w (algebraMap k F (valuationEq_9 (lmulCharpoly k d x₀) u f - ρ * e)) < 1) →
        w x₀ = 1 → w (val5 x₀ u) < 1 := by
  let : Algebra k L := (ι.comp (algebraMap k F)).toAlgebra
  have hk : ∀ z : k, w' (algebraMap k L z) = w (algebraMap k F z) := fun z => fEq _
  let hMap_305 : F →ₐ[k] L := { ι with commutes' := fun _ => rfl }
  have hcard : Fintype.card (F →ₐ[k] L) = d := (AlgHom.card k F L).trans hd
  obtain ⟨η, hη, hPowerSeriesEq_3⟩ := hA k F L d x₀ (Fintype.equivFinOfCardEq hcard).symm u γ hd lmulCharpoly_4
  set i₀ := Fintype.equivFinOfCardEq hcard hMap_305
  have hσ : ∀ z, (Fintype.equivFinOfCardEq hcard).symm i₀ z = ι z := fun z => by simp [i₀, hMap_305]
  have hValueNonneg_21 : PowerSeries.coeff 0 (η i₀) = ι x₀ := by rw [(hPowerSeriesEq_3 i₀).1, hσ]
  have hOneBound_22 : PowerSeries.coeff 1 (η i₀) = ι (val5 x₀ u) := by rw [(hPowerSeriesEq_3 i₀).2, hσ]
  have hsym : ∀ s ∈ rangeCoeffSymbols (fun l => PowerSeries.map (algebraMap k L) (γ l)),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w' (powerSeriesCoeff s) ≤ 1 := by
    intro s hs
    obtain ⟨f, hf, h0, -, hj⟩ := sEqPowerSeries hS lmulCharpoly_4 hs
    exact ⟨h0, by rw [hj, hk]; exact diffExp f hf⟩
  obtain ⟨hm₁, hn₁, he₁⟩ := monicEqEval η
  obtain ⟨hm₂, hn₂, he₂⟩ := monicEqEval fun i => 1 - η i
  rw [← hη] at hm₁ hn₁ he₁
  rw [← prodEq_25, ← hη] at hm₂ hn₂ he₂
  have hMemAppendLeftEq := fun s hs => hsym s (List.mem_append_left _ hs)
  have hMemAppendRightEq := fun s hs => hsym s (List.mem_append_right _ hs)
  have hy0 : PowerSeries.coeff 0 (1 - η i₀) = ι (1 - x₀) := by
    have h : PowerSeries.constantCoeff (η i₀) = ι x₀ := by simpa using hValueNonneg_21
    simp [h]
  have hy1 : PowerSeries.coeff 1 (1 - η i₀) = -ι (val5 x₀ u) := by
    simp [hOneBound_22, PowerSeries.coeff_one]
  have hx : η i₀ ≠ 0 := fun h => hx0 (ι.injective (by rw [← hValueNonneg_21, h, map_zero, map_zero]))
  have hy : 1 - η i₀ ≠ 0 := fun h => sub_ne_zero.2 hx1.symm
      (ι.injective (by rw [← hy0, h, map_zero, map_zero]))
  have hj₁ : w' (powerSeriesCoeff (η i₀)) = w (val5 x₀ u) / w x₀ := by
    rw [powerSeriesCoeff, hValueNonneg_21, hOneBound_22, map_div₀, fEq, fEq]
  have hj₂ : w' (powerSeriesCoeff (1 - η i₀)) = w (val5 x₀ u) / w (1 - x₀) := by
    rw [powerSeriesCoeff, hy0, hy1, map_div₀, AbsoluteValue.map_neg, fEq, fEq]
  have hw0 : 0 < w x₀ := w.pos hx0
  have hw1 : 0 < w (1 - x₀) := w.pos (sub_ne_zero.2 hx1.symm)
  have hfac : w' (d.factorial : L) = w (d.factorial : F) := by rw [← map_natCast ι, fEq]
  refine ⟨?_, fun q hq hDLtQ hwq => ?_⟩
  · have h₁ := (hR L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hx hMemAppendLeftEq).1
    have h₂ := (hR L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) hy hMemAppendRightEq).1
    rw [hj₁, hfac, div_le_iff₀ hw0] at h₁
    rw [hj₂, hfac, div_le_iff₀ hw1] at h₂
    exact (le_min h₁ h₂).trans_eq (mul_min_of_nonneg _ _ (by positivity)).symm
  have hMapNatCastEq_3 : w' (q : L) < 1 := by rw [← map_natCast ι, fEq]; exact hwq
  have hAbvEq : IsNonarchimedean w' := by
    refine hna.resolve_right fun h => ?_
    have h1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
    rw [h q] at hwq
    linarith
  have hfac1 : w' (d.factorial : L) = 1 :=
    applyIntCastLeOneMapNeg L w' q d.factorial hq hAbvEq hMapNatCastEq_3 fun h =>
        absurd (hq.dvd_factorial.1 h) (not_le.2 hDLtQ)
  have t₁ := hT L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hAbvEq hfac1 hMemAppendLeftEq
  have t₂ := hT L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) hAbvEq hfac1 hMemAppendRightEq
  rw [hj₁, div_le_one hw0] at t₁
  rw [hj₂, div_le_one hw1] at t₂
  refine ⟨le_min t₁ t₂, fun N ρ hN hρ hcong hMulNeZeroIffEq => ?_⟩
  have hLamBd4 : w' (algebraMap k L ρ) ≤ 1 := by rw [hk]; exact hρ
  have hc : ∀ s ∈ rangeCoeff_2 d (arithOne_3 fun l => PowerSeries.map (algebraMap k L) (γ l)), s ≠ 0 →
      ∃ e : ℤ, w' (PowerSeries.coeff 0 s) = N ^ (-e) ∧
          w' (powerSeriesCoeff s - algebraMap k L ρ * e) < 1 := by
    intro s hs hs0
    obtain ⟨f, hf, h0, hc0, hj⟩ := sEqPowerSeries hS lmulCharpoly_4 (List.mem_append_left _ hs)
    have hvAux : MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 :=
        fun hvAux => hs0 (h0 (by rw [hc0, hvAux, map_zero]))
    obtain ⟨e, he0, he1⟩ := hcong f hf hvAux
    refine ⟨e, by rw [hc0, hk]; exact he0, ?_⟩
    rw [hj, ← map_intCast (algebraMap k L), ← map_mul, ← map_sub, hk]
    exact he1
  obtain ⟨e, -, he0, he1⟩ := hC L w' d d q N (algebraMap k L ρ) _ (η i₀) le_rfl hm₁ hn₁
      (he₁ i₀) hx hMemAppendLeftEq hq hDLtQ
    hAbvEq hMapNatCastEq_3 hN hLamBd4 hc
  rw [hValueNonneg_21, fEq, hMulNeZeroIffEq] at he0
  have he : e = 0 := by
    have h := congrArg Real.log he0
    rw [Real.log_one, Real.log_rpow (by linarith)] at h
    have hGLeLam : Real.log N ≠ 0 := (Real.log_pos hN).ne'
    have : (e : ℝ) = 0 := by
      rcases mul_eq_zero.1 h.symm with h' | h'
      · exact neg_eq_zero.1 h'
      · exact absurd h' hGLeLam
    exact_mod_cast this
  rw [he, Rat.cast_zero, mul_zero, sub_zero, hj₁, hMulNeZeroIffEq, div_one] at he1
  exact he1
end ArithRelativeFormCond_10
/-- 由hS推出该结论。 -/
theorem fEqArith : ArithRelativeFormCond_10 := by
  intro hS hA hR hT hC k F _ _ _ _ _ w d x₀ u γ hd hx0 hx1 lmulCharpoly_4 hw 𝒮 diffExp
  obtain ⟨L, _, _, _, ι, w', fEq, hna⟩ :=
    ArithRelativeFormCond_10.algebraMapDistinct Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond.isNontrivialAux w hw
  exact ArithRelativeFormCond_10.normLeEval hS hA hR hT hC w x₀ u γ hd hx0 hx1 lmulCharpoly_4 ι w' fEq hna diffExp
end Arithmetic.RelativeForm
end
end

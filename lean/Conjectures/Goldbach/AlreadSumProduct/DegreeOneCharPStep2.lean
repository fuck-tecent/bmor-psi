import Conjectures.Goldbach.AlreadSumProduct.DegreeOneTransfer
import Conjectures.Goldbach.AlreadSumProduct.BlowupSubstitution3
import Conjectures.Goldbach.AlreadSumProduct.SumProductEstimates2
import Conjectures.Goldbach.AlreadSumProduct.PlacesAndVarieties2

set_option maxHeartbeats 2000000 in
section

/-
原证明由 Levent Alpöge、匿名合作者与 Claude 完成。
原版 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
原始项目 Arithmetic/project-03/src，节首 P.M 编号对应 P 目录内的原文件。
本版按证明依赖合并文件，重命名并适配 4.36.0，补充中文说明。
完整许可与声明见 AlreadSumProduct.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 从和集与积集的基数界提取局部赋值信息。在正特征下检验一次转移所需的代换。通过雅可比矩阵构造平展坐标。 -/

/- P.M72507 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open Arithmetic Arithmetic.submoduleMatrix.Core MvPolynomial NumberField IsDedekindDomain
namespace OneLePowIffForallCongrRightTheory
/-- 证明 a = b⁻¹ ∨ a = -b⁻¹。 -/ theorem aEq_51 {L : Type} [Field L] {a b : L} (h : (a * b) ^ 2 = 1) : a = b⁻¹ ∨ a = -b⁻¹ := by
  rcases mul_self_eq_one_iff.1 ((sq (a * b)).symm.trans h) with h | h
  · exact .inl (eq_inv_of_mul_eq_one_left h)
  · exact .inr (neg_eq_iff_eq_neg.1 (eq_inv_of_mul_eq_one_left (by rw [neg_mul, h, neg_neg])))
/-- 证明 pMemIdeal w q a = -pMemIdeal w q b。 -/ theorem valuationAEqEq {L : Type} [Field L] [NumberField L] (w : PrA L) (q : ℕ) {a b : L} (h : (a * b) ^ 2 = 1) :
    pMemIdeal w q a = -pMemIdeal w q b := by
  have : w.valuation L a = (w.valuation L b)⁻¹ := by
    rcases aEq_51 h with rfl | rfl <;> simp
  rw [pMemIdeal, pMemIdeal, valIdL, this, WithZero.log_inv, ← neg_div, valIdL, valIdL]
  push_cast
  rfl
/-- 证明 Real.log ‖τ a‖ = -Real.log ‖τ b‖。 -/ theorem logEq_58 {L : Type} [Field L] (τ : L →+* ℂ) {a b : L} (h : (a * b) ^ 2 = 1) :
    Real.log ‖τ a‖ = -Real.log ‖τ b‖ := by
  rcases aEq_51 h with rfl | rfl <;> simp
/-- 证明两组条件等价。 -/ theorem valuationIff_22 {L : Type} [Field L] [NumberField L] (w : PrA L) (y : L) {N : ℕ} (hN : N ≠ 0) :
    w.valuation L (y ^ N) = 1 ↔ w.valuation L y = 1 := by
  rw [map_pow]
  exact ⟨fun h => le_antisymm ((pow_le_one_iff hN).1 h.le) ((one_le_pow_iff hN).1 h.ge), fun h => by rw [h, one_pow]⟩
/-- 证明 H.support.card ≤ (κ + 1) ^ s。 -/ theorem supportLeTotalDegree {s κ : ℕ} {H : MvPolynomial (Fin s) ℤ} (h : H.totalDegree ≤ κ) : H.support.card ≤ (κ + 1) ^ s := by
  have := Finset.card_le_card_of_injOn (s := H.support) (t := Fintype.piFinset fun _ : Fin s => Finset.range (κ + 1))
    (fun a => (a : Fin s → ℕ)) (fun a ha => ?_) fun a _ b _ e => DFunLike.coe_injective e
  · simpa using this
  · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ?_))
    exact (monomial_le_degreeOf i ha).trans ((degreeOf_le_totalDegree H i).trans h)
/-- 证明条件 MvPolyAevalCond_2 X (κ * s + 1) t。 -/ theorem leMulOfPosRightLeSucc {s κ m X : ℕ} {J : ℝ} {t : Fin s → ℚ} (hs : 0 < s) (hm : 0 < m) (hX : 2 ≤ X)
    (hJA : J ≤ m * Real.log X) (h : ValSMon κ m J t) : MvPolyAevalCond_2 X (κ * s + 1) t := by
  obtain ⟨H, H0, ⟨hd, hc⟩, expSym_6⟩ := h
  refine ⟨H, H0, ⟨hd.trans ((Nat.le_mul_of_pos_right κ hs).trans (Nat.le_succ _)), ?_⟩, expSym_6⟩
  have coef : ∀ a, (H.coeff a).natAbs ≤ X := fun a => by
    have h₁ : intHt (H.coeff a) ≤ Real.log X := le_of_mul_le_mul_left ((hc a).trans hJA) (Nat.cast_pos.2 hm)
    have h₂ := (le_max_right _ _).trans
      ((Real.log_le_log_iff (by positivity) (Nat.cast_pos.2 (by omega : 0 < X))).1 h₁)
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h₂
    exact_mod_cast h₂
  refine (Finset.sum_le_card_nsmul _ _ X fun a _ => coef a).trans ?_
  rw [smul_eq_mul, pow_succ, pow_mul]
  exact Nat.mul_le_mul_right X ((supportLeTotalDegree hd).trans
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hX κ)) s))
/-- 证明 J / b ≤ s * Y - 4 * (s + 1) * (c + 1) ^ 2。 -/ theorem powLeAdd {s b n c : ℕ} {J Y : ℝ} (hs : 0 < s) (hsbAux : s ≤ b) (hc : c ≤ b) (hn : 2 * (n + 2) ≤ b)
    (hY : J / (n + 2) ≤ Y) (hJA : 100 * ((b : ℝ) + 1) ^ 5 ≤ J) : J / b ≤ s * Y - 4 * (s + 1) * (c + 1) ^ 2 := by
  have b0A : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have J0A : 0 ≤ J := le_trans (by positivity) hJA
  have h1 : 2 * (J / b) ≤ J / (n + 2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ b0A (by positivity)]
    have : (2 * (n + 2) : ℝ) ≤ b := by exact_mod_cast hn
    nlinarith
  have ContainsSpecialLinearPtsCondition : 0 ≤ Y := le_trans (by positivity) hY
  have h2 : Y ≤ s * Y := le_mul_of_one_le_left ContainsSpecialLinearPtsCondition (Nat.one_le_cast.2 hs)
  have h3 : 4 * ((s : ℝ) + 1) * (c + 1) ^ 2 ≤ 4 * (b + 1) * (b + 1) ^ 2 := by gcongr
  have h4 : 4 * ((b : ℝ) + 1) * (b + 1) ^ 2 ≤ J / b := by
    rw [le_div_iff₀ b0A]
    refine le_trans ?_ hJA
    have : (0 : ℝ) ≤ (b + 1) ^ 3 := by positivity
    nlinarith [mul_nonneg this (sq_nonneg (b : ℝ)), mul_nonneg this b0A.le]
  linarith
variable {d : ℕ} {G : ℕ → ℕ} {rkBd3 : ℕ → ℕ → ℕ} {F : Type} [Field F] [NumberField F] {x₀ : F}
/-- 证明条件 MvPolyAevalCond_2。 -/ theorem factorizationRelation (hH : NumFieldLmulCharpolyCond_2 G) (hS : NumFieldLmulCharpolyCond_3 G) (hW : MvPolyCardCond_4 d G rkBd3) (hP : NumFieldIsGaloisCond_2) (hF : NumFieldIsPrimitiveRootCond)
    (hd : Module.finrank ℚ F = d) (h0 : x₀ ≠ 0) (h1 : x₀ ≠ 1) {X b s r m n : ℕ} (S₀ : MvPIsLeft X b s r (lmulCharpoly d x₀))
    (hsr : s + r = d) (hs : 0 < s) (hX : 2 ≤ X) (hb : d ≤ b) (hG : b ≤ G b) (hn : 2 * (n + 2) ≤ b)
    (hY : AbcStatement.ht x₀ / (n + 2) ≤ AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d)
    (hJA : 100 * ((G b : ℝ) + 1) ^ 5 ≤ AbcStatement.ht x₀) (hLogLeAbcStatement : Real.log X ≤ AbcStatement.ht x₀)
    (ht : rkBd3 (G b) m * Real.log X ≤ AbcStatement.ht x₀) :
    MvPolyAevalCond_2 X (G b) S₀.imEqLm ∨ ValSMon (G (G b)) m (AbcStatement.ht x₀) S₀.imEqLm := by
  refine (hS X b s r d F x₀ S₀ hd hsr h0 h1 hX hb hs).imp_right ?_
  rintro ⟨L, _, _, _, σ, ζ, ϑ, g, A, S, 𝓜, hsmImpl, hat, hgen, hdetAux, hfr⟩
  obtain ⟨w, H, τ, SmIndepH, hq, hi, -, hsum⟩ := hP L F σ x₀ ζ g A hd hgen hdetAux
  choose β π hβ hph using fun q => hfr (H q) (hq q).2.1
  obtain ⟨βi, -, -, hGenEq⟩ := hfr SmIndepH hi
  refine hW s S 𝓜 X (G b) m _ _ L ϑ w β τ βi hs (by omega) (hb.trans hG) hX hsmImpl ht hat
    (hH X b s r d F x₀ S₀ hd hX hb hLogLeAbcStatement) (fun q => ⟨(hq q).1, fun hlt i h hh => ?_⟩) ?_
  · obtain ⟨γ, ρ, hγ, hact, perm11⟩ := (hq q).2.2.2.2 (hat.card.trans_lt hlt)
    rw [hβ]
    have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H q (π q i)).val ζ fun i => σ i x₀) :=
      hF L ζ _ γ _ hgen.prim ((hq q).2.2.1 _) (by rwa [perm11])
    exact (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
  · have eps : ∀ q, 𝓜.inlEqOne Empty.elim S₀.imEqLm ϑ (w q) (β q) = valuationAux_6 ζ (fun i => σ i x₀) (w q) (H q) := fun q => by
      rw [BinGauss.inlEqOne, valuationAux_6]
      refine if_congr ?_ rfl rfl
      simp only [hβ, PermEquivPermData.val, valuationIff_22 _ _ d.factorial_ne_zero]
      exact (π q).forall_congr_right (q := fun a => (w q).valuation L ((H q a).algMap ζ fun i => σ i x₀) = 1)
    simp only [fun q => valuationAEqEq (w q) (q : Nat.Primes) (hph q), eps, logEq_58 τ hGenEq, sub_neg_eq_add]
    exact (powLeAdd hs (by omega) hat.card (hn.trans hG) hY hJA).trans hsum
/-- 选取 X' 使 X ≤ X'。 -/ theorem exRangeIndep {J : ℝ} {Q X : ℕ} (hQ : 0 < Q) (hX : 2 ≤ X) (h : 4 * Q * Real.log X ≤ J) :
    ∃ X' : ℕ, X ≤ X' ∧ Q * Real.log X' ≤ J ∧ J ≤ (2 * Q : ℕ) * Real.log X' := by
  have LatticeSubmoduleCondition : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  have logLeSubmod : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have l2A : Real.log 2 ≤ Real.log X := Real.log_le_log two_pos logLeSubmod
  have analyticAtA : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hy : 4 * Real.log X ≤ J / Q := (le_div_iff₀ LatticeSubmoduleCondition).2 (by linarith)
  have ec2 : X ≤ ⌊Real.exp (J / Q)⌋₊ := Nat.le_floor ((Real.log_le_iff_le_exp (by linarith)).1 (by linarith))
  have hExpEqCastLe : (2 : ℝ) ≤ ⌊Real.exp (J / Q)⌋₊ := logLeSubmod.trans (Nat.cast_le.2 ec2)
  refine ⟨_, ec2, ?_, ?_⟩
  · rw [← le_div_iff₀' LatticeSubmoduleCondition, Real.log_le_iff_le_exp (by linarith)]
    exact Nat.floor_le (Real.exp_pos _).le
  · have h₁ : J / Q ≤ Real.log 2 + Real.log ⌊Real.exp (J / Q)⌋₊ := by
      rw [← Real.log_mul two_ne_zero (by linarith), Real.le_log_iff_exp_le (by linarith)]
      linarith [Nat.lt_floor_add_one (Real.exp (J / Q))]
    have h₂ : J / Q ≤ 2 * Real.log ⌊Real.exp (J / Q)⌋₊ := by linarith
    rw [div_le_iff₀ LatticeSubmoduleCondition] at h₂
    push_cast
    linarith
/-- 用首一多项式定义 range5。 -/ def range5 (b : ℕ) (a : Fin d → ℚ) : MvPIsLeft 2 b d 0 a where
  left := (1 : Matrix (Fin d) (Fin d) ℤ).submatrix (Equiv.sumEmpty (Fin d) (Fin 0)) (Equiv.refl _)
  right := (1 : Matrix (Fin d) (Fin d) ℤ).submatrix (Equiv.refl _) (Equiv.sumEmpty (Fin d) (Fin 0))
  inv := by
    have one : ∀ i j : Fin d, ((1 : Matrix (Fin d) (Fin d) ℤ) i j).natAbs ≤ 2 ^ b := fun i j => by
      rw [Matrix.one_apply]
      split_ifs
      · exact Nat.one_le_two_pow
      · exact Nat.zero_le _
    exact ⟨by rw [Matrix.submatrix_mul_equiv, mul_one, Matrix.submatrix_one_equiv],
      by rw [Matrix.submatrix_mul_equiv, mul_one, Matrix.submatrix_one_equiv], fun _ _ => one _ _, fun _ _ => one _ _⟩
  scale := 1
  hScaleDistinct := ⟨one_ne_zero, Nat.one_le_two_pow⟩
  eqn := Fin.elim0
  eqnMonic := fun i => i.elim0
end OneLePowIffForallCongrRightTheory
open OneLePowIffForallCongrRightTheory
/-- 证明条件 FinrankBoundMonotoneCond。 -/ theorem finrankBoundNotLe : FinrankBoundMonotoneCond := by
  intro d G rkBd3 _ hG hD hZImpl hH hS hW hP hF hM n F _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have sq : ∀ b, b * b + b + 1 ≤ G b := fun b =>
    le_trans (by nlinarith [Nat.pow_le_pow_right (Nat.succ_pos b) (by norm_num : 2 ≤ 5)]) (hG b)
  have up : ∀ b, b < G b := fun b => by have := sq b; omega
  have pos : ∀ s b, 0 < finrankBound_11 G rkBd3 s b := by
    rintro (_ | s) b
    · exact (Nat.zero_le _).trans_lt (up b)
    · have := up (G b)
      rw [finrankBound_11]
      omega
  have ContainsSpecialLinearPtsCondition : 0 ≤ AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d :=
    (add_nonneg) (abcStatementNonneg x₀) (div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
      (Nat.cast_nonneg d))
  have C0 : (0 : ℝ) ≤ finrankBound_6 G rkBd3 d n := Nat.cast_nonneg _
  have hC : (finrankBound_6 G rkBd3 d n : ℝ) ≤ AbcStatement.ht x₀ := by
    have : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d) := by positivity
    linarith
  have hY : AbcStatement.ht x₀ / (n + 2) ≤ AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d := by
    have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
    have : (n + 2) / (n + 1) * (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d) ≤ AbcStatement.ht x₀ := by rw [← e]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ (by positivity)]
    linarith
  have binLam : ∀ s r b X : ℕ, s + r = d → d + 2 * n + 5 ≤ b → 2 ≤ X → MvPIsLeft X b s r (lmulCharpoly d x₀) →
      finrankBound_11 G rkBd3 s b * Real.log X ≤ AbcStatement.ht x₀ → False := by
    intro s
    induction s with
    | zero =>
      intro r b X hr hb hX S hJA
      obtain rfl : r = d := by omega
      exact (hZImpl X b r F x₀ hd hX (by omega) S).not_ge hJA
    | succ s ih =>
      intro r b X hr hb hX S hJA
      have e4 : G^[4] b = G (G (G (G b))) := rfl
      rw [finrankBound_11, e4] at hJA
      have LatticeSubmoduleCondition := pos s (G (G (G (G b))))
      generalize hQ : finrankBound_11 G rkBd3 s (G (G (G (G b)))) = Q at hJA LatticeSubmoduleCondition
      push_cast at hJA
      have l2A : 1 / 2 ≤ Real.log X :=
        le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (by exact_mod_cast hX))
      have analyticAtA : 0 ≤ Real.log X := by linarith
      have t1 : 0 ≤ rkBd3 (G b) (2 * Q) * Real.log X := by positivity
      have t2 : Real.log X ≤ Q * Real.log X := le_mul_of_one_le_left analyticAtA (Nat.one_le_cast.2 LatticeSubmoduleCondition)
      have t3A : (G (G b) : ℝ) * (1 / 2) ≤ G (G b) * Real.log X := mul_le_mul_of_nonneg_left l2A (Nat.cast_nonneg _)
      have univPiFinset : 100 * ((G b : ℝ) + 1) ^ 5 ≤ G (G b) := by exact_mod_cast hG (G b)
      have ltOfLeOfNeSubAddCancel : (0 : ℝ) ≤ G (G b) := Nat.cast_nonneg _
      obtain ⟨X', ec2, hX1, hX2⟩ := exRangeIndep (J := AbcStatement.ht x₀) LatticeSubmoduleCondition hX (by linarith)
      have u1 := up b
      have primrecGtUnpair := up (G b)
      have wittVec := up (G (G b))
      have u4 := up (G (G (G b)))
      have hrel : MvPolyAevalCond_2 X' (G (G (G b))) S.imEqLm := by
        rcases factorizationRelation (m := 2 * Q) hH hS hW hP hF hd h0 h1 S hr s.succ_pos hX (by omega) u1.le (by omega) hY
          (by linarith) (by linarith) (by linarith) with h | h
        · exact hM.2 _ _ _ _ _ _ hX ec2 (by omega) h
        · refine hM.2 _ _ _ _ _ _ (hX.trans ec2) le_rfl ?_ (leMulOfPosRightLeSucc s.succ_pos (by omega) (hX.trans ec2) hX2 h)
          have := Nat.mul_le_mul_left (G (G b)) (by omega : s + 1 ≤ G (G b))
          have := sq (G (G b))
          omega
      obtain ⟨S', hS'⟩ := hM.1 X X' b (G (G (G b))) _ _ _ _ S hX ec2 (by omega)
      obtain ⟨S''⟩ := hD X' _ s r d _ S' hr (hX.trans ec2) (by omega) (hS' ▸ hrel)
      exact ih (r + 1) _ X' (by omega) (by omega) (hX.trans ec2) S'' (hQ ▸ hX1)
  refine binLam d 0 _ 2 rfl le_rfl le_rfl (range5 _ _) (le_trans (mul_le_of_le_one_right C0 ?_) hC)
  push_cast
  linarith [Real.log_two_lt_d9]
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

/- P.M45836 -/
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.IntegersIsHomogMonomTheory
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.submoduleMatrix.RationalPointAux
open Arithmetic.modularCard (varLocalHeight logDiscr)
section Integers
/-- 证明 intHt a 非负。 -/ theorem valNonneg15 (a : ℤ) : 0 ≤ intHt a := Real.log_nonneg (le_max_left _ _)
/-- 证明 intHt (a * b) ≤ intHt a + intHt b。 -/ theorem arithmeticBound (a b : ℤ) : intHt (a * b) ≤ intHt a + intHt b := by
  unfold intHt
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))
/-- 证明 intHt a = Real.log |(a : ℝ)|。 -/ theorem logEq_67 {a : ℤ} (ha : a ≠ 0) : intHt a = Real.log |(a : ℝ)| := by
  unfold intHt
  rw [max_eq_right]
  have := Int.one_le_abs ha
  rw [← Int.cast_abs]
  exact_mod_cast this
/-- 证明 intHt (a * b) = intHt a + intHt b。 -/ theorem mulEqAdd_12 {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : intHt (a * b) = intHt a + intHt b := by
  rw [logEq_67 ha, logEq_67 hb, logEq_67 (mul_ne_zero ha hb)]
  push_cast
  rw [abs_mul, Real.log_mul (by positivity) (by positivity)]
/-- 归纳得 intHt (a ^ m) = m * intHt a。 -/ theorem powEqMul_7 {a : ℤ} (ha : a ≠ 0) (m : ℕ) : intHt (a ^ m) = m * intHt a := by
  induction m with
  | zero => simp [intHt]
  | succ m ih =>
    rw [pow_succ, mulEqAdd_12 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring
end Integers
section integersAux
variable (bGt : NumFieldMaxCond) {F : Type} [Field F] [NumberField F]
include bGt
/-- 估计 varLocalHeight (x * y) 的上界。 -/ theorem mulLeAdd_3 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := ((bGt F).2 x y).1
/-- 估计 varLocalHeight (x + y) 的上界。 -/ theorem addLeMax_5 (x y : 𝓞 F) : varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 := ((bGt F).2 x y).2.1
/-- 证明 varLocalHeight (-x) = varLocalHeight x。 -/ theorem houseCanonicalEmbeddingEq (x : 𝓞 F) : varLocalHeight (-x) = varLocalHeight x := ((bGt F).2 x x).2.2.1
/-- 证明 varLocalHeight x 非负。 -/ theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ varLocalHeight x := ((bGt F).2 x x).2.2.2.1
/-- 估计 varLocalHeight x 的上界。 -/ theorem finrankBound_18 (x y : 𝓞 F) (hy : y ≠ 0) : varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y :=
  ((bGt F).2 x y).2.2.2.2.1 hy
/-- 估计 intHt (Algebra.norm ℤ x) 的上界。 -/ theorem normLeFinrank (x : 𝓞 F) : intHt (Algebra.norm ℤ x) ≤ finrank ℚ F * varLocalHeight x := ((bGt F).2 x x).2.2.2.2.2.2.1
/-- 给出 intHt (Algebra.norm ℤ x) 的等价表达式。 -/ theorem normEqInfinitePlace (x : 𝓞 F) (hx : x ≠ 0) :
    intHt (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) :=
  ((bGt F).2 x x).2.2.2.2.2.2.2.1 hx
/-- 证明两组条件等价。 -/ theorem infinitePlaceIff (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) : varLocalHeight x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((bGt F).2 x x).2.2.2.2.2.2.2.2.1 L hL
/-- 证明 varLocalHeight (m : 𝓞 F) = intHt m。 -/ theorem arithmeticEqLog (m : ℤ) : varLocalHeight (m : 𝓞 F) = intHt m := ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 m
/-- 证明 varLocalHeight (1 : 𝓞 F) = 0。 -/ theorem endAux_5 : varLocalHeight (1 : 𝓞 F) = 0 := by
  have := arithmeticEqLog bGt (F := F) 1
  simp only [Int.cast_one] at this
  rw [this]; simp [intHt]
/-- 证明 varLocalHeight (0 : 𝓞 F) = 0。 -/ theorem valueEqZero_33 : varLocalHeight (0 : 𝓞 F) = 0 := by
  have := arithmeticEqLog bGt (F := F) 0
  simp only [Int.cast_zero] at this
  rw [this]; simp [intHt]
/-- 估计 varLocalHeight (x ^ m) 的上界。 -/ theorem powLeMul (x : 𝓞 F) (m : ℕ) : varLocalHeight (x ^ m) ≤ m * varLocalHeight x := by
  induction m with
  | zero => simp [endAux_5 bGt]
  | succ m ih =>
    rw [pow_succ]
    have := mulLeAdd_3 bGt (x ^ m) x
    push_cast
    linarith
/-- 估计 varLocalHeight (∏ i ∈ s, f i) 的上界。 -/ theorem prodLeCard {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) : varLocalHeight (∏ i ∈ s, f i) ≤ ∑ i ∈ s, varLocalHeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [endAux_5 bGt]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have := mulLeAdd_3 bGt (f a) (∏ i ∈ s, f i)
    linarith
/-- 估计 varLocalHeight (∑ i ∈ s, f i) 的上界。 -/ theorem sumLeLog {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, varLocalHeight (f i) ≤ B) :
    varLocalHeight (∑ i ∈ s, f i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_33 bGt, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := addLeMax_5 bGt (f a) (∑ i ∈ s, f i)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h4 : max (varLocalHeight (f a)) (varLocalHeight (∑ i ∈ s, f i)) ≤ B + s.card :=
      max_le (by have : (0 : ℝ) ≤ s.card := by positivity
                 linarith) h3
    push_cast
    linarith
/-- 估计 varLocalHeight A.det 的上界。 -/ theorem detLeCard_3 {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ (𝓞 F)) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ b i, varLocalHeight (A b i) ≤ B) : varLocalHeight A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have htermA : ∀ π : Equiv.Perm μ, varLocalHeight (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤ Fintype.card μ * B := by
    intro π
    have hprodA : varLocalHeight (∏ i, A (π i) i) ≤ Fintype.card μ * B := by
      refine (prodLeCard bGt _ _).trans ?_
      calc ∑ i, varLocalHeight (A (π i) i) ≤ ∑ _i : μ, B := Finset.sum_le_sum fun i _ => h _ _
        _ = Fintype.card μ * B := by simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rw [hs, one_smul]; exact hprodA
    · rw [hs, Units.neg_smul, one_smul, houseCanonicalEmbeddingEq bGt]; exact hprodA
  have := sumLeLog bGt Finset.univ _ (Fintype.card μ * B) (by positivity) fun π _ => htermA π
  simpa [Fintype.card_perm] using this
/-- 估计 varLocalHeight (eval f (monomial b 1)) 的上界。 -/ theorem evalLeDegree {σ : Type} [Fintype σ] (b : σ →₀ ℕ) (f : σ → 𝓞 F) (Y : ℝ) (hY : ∀ s, varLocalHeight (f s) ≤ Y) :
    varLocalHeight (eval f (monomial b 1)) ≤ b.degree * Y := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.degree_eq_sum]
  refine (prodLeCard bGt _ _).trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => (powLeMul bGt _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (hY s) (by positivity)
/-- 反证得 c = 0。 -/ theorem cEqZero_6 {σ : Type} [Fintype σ] (κ : ℕ) (R : ℝ) (hR : 0 ≤ R) (y : σ → 𝓞 F)
    (h : ¬ MvPolyIsHomogCond_5 κ R y) [Fintype {b : σ →₀ ℕ // b.degree = κ}] (c : {b : σ →₀ ℕ // b.degree = κ} → 𝓞 F)
    (hc : ∀ i, varLocalHeight (c i) ≤ R) (hsum : ∑ i, c i * eval y (monomial i.1 1) = 0) : c = 0 := by
  classical
  by_contra hNeA
  apply h
  refine ⟨∑ b, monomial b.1 (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hNeA
    intro H
    have := congrArg (fun P : MvPolynomial σ (𝓞 F) => P.coeff b₀.1) H
    rw [coeff_sum] at this
    simp only [coeff_monomial] at this
    rw [Finset.sum_eq_single b₀ (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl] at this
    exact hb₀ (by simpa using this)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial _ b.2
  · intro a
    rw [coeff_sum]
    simp only [coeff_monomial]
    by_cases ha : a.degree = κ
    · rw [Finset.sum_eq_single ⟨a, ha⟩ (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
      exact hc _
    · rw [Finset.sum_eq_zero fun b _ => if_neg fun (h' : b.1 = a) => ha (h' ▸ b.2), valueEqZero_33 bGt]
      exact hR
  · rw [map_sum]
    convert hsum using 2 with b
    simp [eval_monomial]
end integersAux
section inverseAux_5
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β S : Type} [CommRing S] [Algebra K S]
/-- 给出代入值的等价表达式。 -/ theorem denInlGt (hn : 0 < n) (den : MvPolynomial α (WittVector p K)) (x : Pt p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (aevalEqInl p K n (β := β) den) = (mvPolyWittVector p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [aevalEqInl, map_pow]
  congr 1
  have key : ∀ W : WittVector p (MatCoeffCarrier K n (α ⊕ β)),
      ev K (fun _ : α ⊕ β => n) x (W.coeff 0) = WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (MatCoeffCarrier K n (α ⊕ β)))) (fun a => aevalId p _ K (Sum.inl a)) den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp [WittVector.map_coeff, aevalId, ev, hn]
    exact aeval_X _ _
end inverseAux_5
end Arithmetic.V.DegreeOneTransfer.IntegersIsHomogMonomTheory
end
end

/- P.M49770 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.submoduleMatrix.IntegerPointTransfer
section grpPrimes2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}
/-- 取值为 ⟨(l, 0), Nat.succ_pos m⟩。 -/ def elimInr_16 (m : ℕ) (l : ι) : inrE fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩
/-- 化简左端为 X (elimInr_16 m l)。 -/ theorem aevalEqEqSuccPos (m : ℕ) (l : ι) :
    (aevalId p (fun _ : ι => m + 1) K l).coeff 0 = X (elimInr_16 m l) := by
  simp only [aevalId, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  rfl
/-- 化简左端为 X (elimInr_16 m l) ^ p ^ m。 -/ theorem grpOverEqSuccPos (m : ℕ) (l : ι) :
    grpOver p (fun _ : ι => m + 1) K (X l) = X (elimInr_16 m l) ^ p ^ m := by
  rw [grpOver, aeval_X, aevalEqEqSuccPos, Nat.add_sub_cancel]
/-- 化简左端为 τ l。 -/ theorem depAux_48 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * natBd p (elimInr_16 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [natBd, elimInr_16, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp
/-- 证明左端属于 sm15 p K (m + 1) k r。 -/ theorem coeffMemAdd (m : ℕ) {κ : Type} (r : Pt p κ (psIdl K fun _ : ι => m + 1)) (k : ℕ) (i : κ)
    (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ sm15 p K (m + 1) k r := by
  have hd : idlEqP p (1 : κ → ℝ)
      (Finsupp.single (elimInr_16 m i) (p ^ m)) = 1 := by
    rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul]
    exact depAux_48 m 1 i
  have hs : ∀ a ∈ (X (elimInr_16 m i) ^ p ^ m :
      psIdl K fun _ : κ => m + 1).support, a = Finsupp.single (elimInr_16 m i) (p ^ m) := by
    intro a ha
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (elimInr_16 m i) ^ p ^ m, Submodule.mem_inf.2 ⟨depIffSupp3.2 fun a ha => ?_, depIffSupp.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (elimInr_16 m i) ^ p ^ m) = (r i).coeff 0 ^ p ^ m
    rw [map_pow, ev, aeval_X]
    try rfl
/-- 证明左端属于 smDep p _ K τ (t₀ * F.totalDegree)。 -/ theorem grpOverMemSubmodDep_2 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    grpOver p (fun _ : ι => m + 1) K F ∈ smDep p _ K τ (t₀ * F.totalDegree) := by
  classical
  intro b hb
  change idlEqP p τ b ≤ t₀ * F.totalDegree
  obtain ⟨a, ha, rfl⟩ := FinsuppWt.bMonomial (φ := grpOver p (fun _ : ι => m + 1) K) (Q := F) (b := b)
    (f := fun l => elimInr_16 m l) (e := fun _ => p ^ m)
    (fun l => grpOverEqSuccPos m l) hb
  have hw : idlEqP p τ (FinsuppWt.up (fun l => elimInr_16 m l)
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    FinsuppWt.finsupp9 (f := elimInr_16 (ι := ι) m) (e := fun _ => p ^ m)
      (w := τ) (w' := fun v => τ v.1.1 * natBd p v) (fun l => depAux_48 m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars_iff_mem_support l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht
end grpPrimes2
section frobenius
variable {p : ℕ} [Fact p.Prime]
/-- 用维特向量定义 wittVector_25。 -/ def wittVector_25 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff
/-- 由定义得 wittVector_25 R m w = w.coeff 0 ^ p ^ m。 -/ theorem wittVectorEqCoeff_3 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    wittVector_25 R m w = w.coeff 0 ^ p ^ m := rfl
variable {K : Type} [Field K] [CharP K p]
/-- 给出 wittVector_25 的计算公式。 -/ theorem wittVectorEqGrpOver {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    wittVector_25 (psIdl K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => aevalId p (fun _ : ι => m + 1) K (y l)) P) =
      grpOver p (fun _ : ι => m + 1) K (rename y (map (wittVector_25 K m) P)) := by
  have h : (wittVector_25 (psIdl K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => aevalId p (fun _ : ι => m + 1) K (y l)) =
      (grpOver p (fun _ : ι => m + 1) K).toRingHom.comp ((rename y).toRingHom.comp (map (wittVector_25 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, wittVectorEqCoeff_3, WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, grpOver, aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', wittVectorEqCoeff_3, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, grpOver, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P
/-- 给出 aevalEqInl 的计算公式。 -/ theorem denGrpOver {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    aevalEqInl p K (m + 1) (β := β) den = grpOver p _ K (rename Sum.inl (map (wittVector_25 K m) den)) := by
  rw [← wittVectorEqGrpOver m Sum.inl den, wittVectorEqCoeff_3, aevalEqInl, mvPolyWittVector, MvPolynomial.algebraMap_eq, Nat.add_sub_cancel,
    coe_eval₂Hom]
/-- 化简左端为 grpOver p _ K (X (.inl a))。 -/ theorem grpOverInl {α β : Type} (n : ℕ) (a : α) : aevalEqInl_2 p K n (β := β) a = grpOver p _ K (X (.inl a)) := by
  rw [aevalEqInl_2, grpOver, aeval_X]
/-- 证明给定的归属条件。 -/ theorem grpOverMemEval {ι κ γ : Type} (m k : ℕ) (hk : 1 ≤ k) (Rel : κ → MvPolynomial γ (WittVector p K))
    (y : κ → γ → ι) (q : κ) :
    grpOver p (fun _ : ι => m + 1) K (rename (y q) (map (wittVector_25 K m) (Rel q))) ∈
      sm15 p K (m + 1) k
        (fun q => eval₂ (WittVector.map C) (fun l => aevalId p (fun _ : ι => m + 1) K (y q l)) (Rel q)) := by
  rw [← wittVectorEqGrpOver, wittVectorEqCoeff_3]
  exact coeffMemAdd m _ k q hk
/-- 证明 (map f P).totalDegree ≤ P.totalDegree。 -/ theorem mvPolyLeTotalDegree {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)
/-- 证明左端属于 smDep p _ K τ (τ l)。 -/ theorem depMembership_4 {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    grpOver p (fun _ : ι => m + 1) K (X l) ∈ smDep p _ K τ (τ l) := by
  have h := grpOverMemSubmodDep_2 (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius
section pull
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 证明 pull p K n e (C c) = C c。 -/ theorem pullEq_23 {σ ι : Type} (n : ℕ) (e : σ → ι) (c : K) : pull p K n e (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (pull p K n e).commutes c
/-- 给出维特向量映射的等价表达式。 -/ theorem wittVectorEqAevalEq_3 {σ ι : Type} (n : ℕ) (e : σ → ι) (l : σ) :
    WittVector.map (pull p K n e).toRingHom (aevalId p (fun _ : σ => n) K l) = aevalId p (fun _ : ι => n) K (e l) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · have hX : (aevalId p (fun _ : σ => n) K l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [aevalId, WittVector.coeff_mk, h, ↓reduceDIte]
    rw [hX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pull]
    exact depEqCoeff _ _
  · simp only [aevalId, WittVector.coeff_mk, h, ↓reduceDIte, map_zero]
/-- 将左端的维特向量映射写成右端的代入值。 -/ theorem wittVectorEqEval {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ) (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => aevalId p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => aevalId p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, pullEq_23]
  · funext l
    exact wittVectorEqAevalEq_3 n e (y l)
end pull
section sm82
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
/-- 归纳得左端属于 smDep p dep K ω (∑ i ∈ S, b i)。 -/ theorem prodMemDep {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → psIdl K dep) (b : ι' → ℝ)
    (h : ∀ i ∈ S, f i ∈ smDep p dep K ω (b i)) : ∏ i ∈ S, f i ∈ smDep p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact depMembership_2 le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mulDep (h j (Finset.mem_insert_self j S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 归纳得左端属于 M * smDep p dep K 1 (s + S.card * c)。 -/ theorem depMembership_11 {ι' : Type} {M : Submodule K (psIdl K dep)} (S : Finset ι') (f g : ι' → psIdl K dep) {c s : ℝ}
    (hc : 0 ≤ c) (hf : ∀ i ∈ S, f i ∈ smDep p dep K 1 c) (hg : ∀ i ∈ S, g i ∈ smDep p dep K 1 c)
    (hfg : ∀ i ∈ S, f i - g i ∈ M * smDep p dep K 1 s) :
    ∏ i ∈ S, f i - ∏ i ∈ S, g i ∈ M * smDep p dep K 1 (s + S.card * c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hf' : ∀ i ∈ S, f i ∈ smDep p dep K 1 c := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hg' : ∀ i ∈ S, g i ∈ smDep p dep K 1 c := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hfg' : ∀ i ∈ S, f i - g i ∈ M * smDep p dep K 1 s := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hgSImpl : ∏ i ∈ S, g i ∈ smDep p dep K 1 (S.card * c) := by
      have := prodMemDep S g (fun _ => c) hg'
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have e : f j * ∏ i ∈ S, f i - g j * ∏ i ∈ S, g i =
        (∏ i ∈ S, f i - ∏ i ∈ S, g i) * f j + (f j - g j) * ∏ i ∈ S, g i := by ring
    rw [e]
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    refine add_mem ?_ ?_
    · refine xMemDep le_rfl ?_ (mulMemDep_2 (ih hf' hg' hfg') (hf j (Finset.mem_insert_self j S)))
      push_cast
      linarith
    · refine xMemDep le_rfl ?_ (mulMemDep_2 (hfg j (Finset.mem_insert_self j S)) hgSImpl)
      push_cast
      linarith
/-- 证明左端属于 M * smDep p dep K 1 (2 * E * c)。 -/ theorem powMemDep_3 {M : Submodule K (psIdl K dep)} {x y : psIdl K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ smDep p dep K 1 c)
    (hy : y ∈ smDep p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) : x ^ E - y ^ E ∈ M * smDep p dep K 1 (2 * E * c) := by
  rw [← (Commute.all x y).geom_sum₂_mul E, mul_comm (∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i))]
  refine Submodule.mul_mem_mul hxy (Submodule.sum_mem _ fun i hi => ?_)
  have hi' : i ≤ E := (Finset.mem_range.1 hi).le
  refine depBound_5 ?_ (mulDep (powDep hx i) (powDep hy (E - 1 - i)))
  have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
  have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
  linarith
/-- 以 M * smDep p dep K 1 (s + t) 作为左端的上界。 -/ theorem submodBound_10 {M : Submodule K (psIdl K dep)} {y : psIdl K dep} {s t : ℝ} (hy : y ∈ M * smDep p dep K 1 s) :
    Submodule.span K {y} * smDep p dep K 1 t ≤ M * smDep p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (mulMemDep_2 hy hb)
/-- 给出 ∏ i, g i * Function.update z j y i 的等价表达式。 -/ theorem updateEq_17 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (g z : ι' → psIdl K dep) (j : ι') (y : psIdl K dep) :
    ∏ i, g i * Function.update z j y i = y * ∏ i, g i * Function.update z j 1 i := by
  have h1 : ∀ y' : psIdl K dep,
      ∏ i, g i * Function.update z j y' i = g j * y' * ∏ i ∈ Finset.univ.erase j, g i * z i := by
    intro y'
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h1 y, h1 1]
  ring
/-- 证明 ∏ i, g i * z i 属于右端集合。 -/ theorem submodDepMembership_12 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (psIdl K dep))
    (N Z : Submodule K (psIdl K dep)) (g : ι' → psIdl K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ smDep p dep K 1 c₁) (hg : ∀ i, g i ∈ smDep p dep K 1 c₂)
    (hZImpl : ∀ q : ι' → psIdl K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z) (S : Finset ι') :
    ∀ z : ι' → psIdl K dep, (∀ i, z i ∈ smDep p dep K 1 c₁) → (∀ i ∈ S, z i ∈ (V i ⊔ N) * smDep p dep K 1 c) →
      (∀ i ∉ S, z i ∈ V i) →
      ∏ i, g i * z i ∈ (Z ⊔ N) * smDep p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
  have hA : (0 : ℝ) ≤ Fintype.card ι' * (c₁ + c₂) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  induction S using Finset.induction_on with
  | empty =>
    intro z _ _ hz
    refine xMemDep_2 (by simpa using hA) (Submodule.mem_sup_left (hZImpl z fun i => hz i ?_))
    exact Finset.notMem_empty i
  | insert j S hj ih =>
    intro z hz₁ hCoeffMemS hzV
    have hφ : ∏ i, g i * Function.update z j 1 i ∈ smDep p dep K 1 (Fintype.card ι' * (c₁ + c₂)) := by
      have := prodMemDep Finset.univ (fun i => g i * Function.update z j 1 i) (fun _ => c₂ + c₁) fun i _ => by
        refine mulDep (hg i) ?_
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self]
          exact depMembership_2 hc₁
        · rw [Function.update_of_ne hij]
          exact hz₁ i
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      rwa [add_comm c₂] at this
    have hcard : ((insert j S).card : ℝ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hj]
      push_cast
      ring
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    have key : z j * ∏ i, g i * Function.update z j 1 i ∈
        (Z ⊔ N) * smDep p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)) := by
      refine Submodule.mul_induction_on (C := fun y => y * ∏ i, g i * Function.update z j 1 i ∈
          (Z ⊔ N) * smDep p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)))
        (hCoeffMemS j (Finset.mem_insert_self j S)) (fun v hvAux b hb => ?_) (fun x y hx hy => ?_)
      · obtain ⟨v₁, hv₁, n₁, hn₁, rfl⟩ := Submodule.mem_sup.1 hvAux
        have e : (v₁ + n₁) * b * ∏ i, g i * Function.update z j 1 i =
            (v₁ * ∏ i, g i * Function.update z j 1 i) * b + (n₁ * ∏ i, g i * Function.update z j 1 i) * b := by
          ring
        rw [e]
        refine add_mem ?_ ?_
        · have h1 : v₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * smDep p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
            rw [← updateEq_17]
            refine ih (Function.update z j v₁) (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hV i hv₁
              · rw [Function.update_of_ne hij]
                exact hz₁ i
            · have hij : i ≠ j := fun h => hj (h ▸ hi)
              rw [Function.update_of_ne hij]
              exact hCoeffMemS i (Finset.mem_insert_of_mem hi)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hv₁
              · rw [Function.update_of_ne hij]
                exact hzV i fun h => hi ((Finset.mem_insert.1 h).resolve_left hij)
          refine xMemDep le_rfl ?_ (mulMemDep_2 h1 hb)
          rw [hcard]
          linarith
        · have h2 : n₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * smDep p dep K 1 (Fintype.card ι' * (c₁ + c₂)) :=
            xMemDep le_sup_right le_rfl (Submodule.mul_mem_mul hn₁ hφ)
          refine xMemDep le_rfl ?_ (mulMemDep_2 h2 hb)
          rw [hcard]
          linarith
      · rw [add_mul]
        exact add_mem hx hy
    have e : ∏ i, g i * z i = z j * ∏ i, g i * Function.update z j 1 i := by
      rw [← updateEq_17, Function.update_eq_self]
    rw [e]
    exact key
/-- 证明 ∏ i, g i * z i 属于右端集合。 -/ theorem prodMemSubmodDep_3 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (psIdl K dep))
    (N Z : Submodule K (psIdl K dep)) (g z : ι' → psIdl K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ smDep p dep K 1 c₁) (hg : ∀ i, g i ∈ smDep p dep K 1 c₂)
    (hZImpl : ∀ q : ι' → psIdl K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z)
    (hz : ∀ i, z i ∈ (V i ⊔ N) * smDep p dep K 1 c) (hz₁ : ∀ i, z i ∈ smDep p dep K 1 c₁) :
    ∏ i, g i * z i ∈ (Z ⊔ N) * smDep p dep K 1 (Fintype.card ι' * (c + c₁ + c₂)) := by
  have h := submodDepMembership_12 V N Z g hc hc₁ hc₂ hV hg hZImpl Finset.univ z hz₁ (fun i _ => hz i)
    (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [Finset.card_univ] at h
  refine xMemDep le_rfl (le_of_eq ?_) h
  ring
end sm82
end Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory
end
end

/- P.M54734 -/
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.HboundsAbsNormTopTheory
open APF NumberField Module Arithmetic.V.DegreeOneTransfer.IntegersIsHomogMonomTheory
open Arithmetic.modularCard (varLocalHeight logDiscr)
/-- 证明 (x : F) 非零。 -/ theorem valueNeZero_409 {F : Type} [Field F] [NumberField F] {x : 𝓞 F} (hx : x ≠ 0) : (x : F) ≠ 0 := by
  first
  | exact_mod_cast hx
  | simpa using hx
/-- 选取 ζ 使 ζ ≠ 0。 -/ theorem uNeIdeal (bGt : NumFieldMaxCond) (finrankCastPos : NumFieldIdealCond) {F : Type} [Field F] [NumberField F] (D : 𝓞 F)
    (hD : D ≠ 0) : ∃ ζ : 𝓞 F, ζ ≠ 0 ∧ varLocalHeight (ζ * D) ≤ varLocalHeight D + 2 * finrank ℚ F * logDiscr F ∧
      finrank ℚ F * (varLocalHeight D - 2 * finrank ℚ F * logDiscr F) ≤ intHt (Algebra.norm ℤ (ζ * D)) := by
  classical
  set d : ℝ := (finrank ℚ F : ℝ) with hSubEqD
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hSubEqD, ← InfinitePlace.sum_mult_eq]; push_cast; rfl
  let t : InfinitePlace F → ℝ := fun w => varLocalHeight D - Real.log (w (D : F))
  have hsum : Real.log (Ideal.absNorm (⊤ : Ideal (𝓞 F))) ≤ ∑ w : InfinitePlace F, w.mult * t w := by
    rw [Ideal.absNorm_top]
    simp only [Nat.cast_one, Real.log_one, t, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hmult, ← normEqInfinitePlace bGt D hD]
    have := normLeFinrank bGt D
    linarith
  obtain ⟨ζ, -, hValueNonneg_2, hζ⟩ := finrankCastPos F ⊤ top_ne_bot t hsum
  have hOneLeLogDiscr : 1 ≤ logDiscr F := (bGt F).1
  have hd : 0 ≤ d := by positivity
  have hD' : (D : F) ≠ 0 := valueNeZero_409 hD
  have hζ' : (ζ : F) ≠ 0 := valueNeZero_409 hValueNonneg_2
  have diffExp : ∀ w : InfinitePlace F, Real.log (w ((ζ * D : 𝓞 F) : F)) = Real.log (w (ζ : F)) + Real.log (w (D : F)) := by
    intro w
    rw [show ((ζ * D : 𝓞 F) : F) = (ζ : F) * (D : F) by push_cast; rfl, map_mul,
      Real.log_mul (InfinitePlace.pos_iff.mpr hζ').ne' (InfinitePlace.pos_iff.mpr hD').ne']
  have hbounds : ∀ w : InfinitePlace F, varLocalHeight D - 2 * d * logDiscr F ≤ Real.log (w ((ζ * D : 𝓞 F) : F)) ∧
      Real.log (w ((ζ * D : 𝓞 F) : F)) ≤ varLocalHeight D + 2 * d * logDiscr F := by
    intro w
    have h := abs_le.mp (hζ w)
    rw [diffExp]
    simp only [t] at h
    constructor <;> linarith [h.1, h.2]
  have hPolyNeFindSpec : ζ * D ≠ 0 := mul_ne_zero hValueNonneg_2 hD
  refine ⟨ζ, hValueNonneg_2, ?_, ?_⟩
  · have hL : 0 ≤ varLocalHeight D + 2 * d * logDiscr F := by
      have := valueNonneg_7 bGt D
      positivity
    refine (infinitePlaceIff bGt _ _ hL).mpr fun w => ?_
    have hpos : 0 < w ((ζ * D : 𝓞 F) : F) := InfinitePlace.pos_iff.mpr (valueNeZero_409 hPolyNeFindSpec)
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (hbounds w).2
  · rw [normEqInfinitePlace bGt _ hPolyNeFindSpec]
    calc d * (varLocalHeight D - 2 * d * logDiscr F) = ∑ w : InfinitePlace F, (w.mult : ℝ) * (varLocalHeight D - 2 * d * logDiscr F) := by
          rw [← Finset.sum_mul, hmult]
      _ ≤ _ := Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hbounds w).1 (by positivity)
/-- 选取 w 使 1 ≤ w。 -/ theorem oneLeLog_12 (X : ℝ) (hX : 0 ≤ X) :
    ∃ w : ℕ, 1 ≤ w ∧ X ≤ Real.log w ∧ Real.log w ≤ X + 1 := by
  refine ⟨⌈Real.exp X⌉₊, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ Real.exp X := Real.one_le_exp hX
    exact_mod_cast (this.trans (Nat.le_ceil _))
  · rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _))]
    exact Nat.le_ceil _
  · have hpos : (0 : ℝ) < ⌈Real.exp X⌉₊ := lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _)
    rw [Real.log_le_iff_le_exp hpos, Real.exp_add]
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos X).le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h3 : 1 ≤ Real.exp X := Real.one_le_exp hX
    nlinarith
/-- 选取满足所列约束的 G。 -/ theorem heightOneSpectrumEqFilter (A W r : ℝ) (d : ℕ) (hA : 0 ≤ A) (hW : 0 ≤ W) (hr : 0 < r) :
    ∃ G : ℕ → ℕ, ∀ j, A + W * d * ∑ i ∈ Finset.range j, (G i : ℝ) ≤ r / 4 * G j := by
  set B : ℕ := ⌈4 * A / r⌉₊
  set Q : ℕ := ⌈1 + 4 * W * d / r⌉₊
  refine ⟨fun j => B * Q ^ j, fun j => ?_⟩
  have hB : 4 * A / r ≤ B := Nat.le_ceil _
  have hQ : 1 + 4 * W * d / r ≤ Q := Nat.le_ceil _
  have hB' : A ≤ r / 4 * B := by
    rw [div_le_iff₀ hr] at hB
    linarith
  have hQ' : W * d ≤ r / 4 * ((Q : ℝ) - 1) := by
    have : 4 * W * d / r ≤ (Q : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hr] at this
    linarith
  have hgeom : (∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1) = (Q : ℝ) ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, (Q : ℝ) ^ i := Finset.sum_nonneg fun i _ => by positivity
  push_cast
  rw [← Finset.mul_sum]
  have hLogEqLogNonneg_16 : (0 : ℝ) ≤ B := by positivity
  calc A + W * d * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i)
      ≤ r / 4 * B + r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) := by
        gcongr
    _ = r / 4 * (B * (Q : ℝ) ^ j) := by
        rw [show r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) =
          r / 4 * B * ((∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1)) by ring, hgeom]
        ring
end Arithmetic.V.DegreeOneTransfer.HboundsAbsNormTopTheory
end
end

/- P.M97451 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.V.EffectiveForm.MatFld.RelationsRenameRenameTheory
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.submoduleMatrix.IntegerPointTransfer Arithmetic.V.DegreeOneTransfer
  Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory
/-- 用维特向量定义 mvPolyAux_153。 -/ def mvPolyAux_153 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ}
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) :
    Pt p ((β ⊕ Bool ⊕ μ × μ) × Fin d) (psIdl K fun _ : ArithCarrier_2 α β μ × Fin d => n) :=
  fun q => eval₂ (WittVector.map C)
    (fun l => aevalId p (fun _ : ArithCarrier_2 α β μ × Fin d => n) K (l, q.2))
    (mvPolyAux_28 (den q.2) (num q.2) e u a E mon q.1)
/-- 由 inl 构造 inlAux_7。 -/ def inlAux_7 {α β μ : Type} {d : ℕ} (i : Fin d) : α ⊕ β → ArithCarrier_2 α β μ × Fin d :=
  fun l => (.inl l, i)
/-- 证明单射性。 -/ theorem injectiveInl {α β μ : Type} {d : ℕ} (i : Fin d) :
    Function.Injective (inlAux_7 (μ := μ) (α := α) (β := β) i) :=
  fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1
section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type} {d : ℕ}
  (den : Fin d → MvPolynomial α (WittVector p K))
  (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
  (mon : μ → σ →₀ ℕ)
/-- 证明给定的归属条件。 -/ theorem grpOverMemSubmod_12 (m k : ℕ) (hk : 1 ≤ k) (q : (β ⊕ Bool ⊕ μ × μ) × Fin d) :
    grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K
            (rename (fun l => (l, q.2))
                (map (wittVector_25 K m) (mvPolyAux_28 (den q.2) (num q.2) e u a E mon q.1))) ∈
      sm15 p K (m + 1) k (mvPolyAux_153 p K (m + 1) den num e u a E mon) := by
  have he : (mvPolyAux_153 p K (m + 1) den num e u a E mon q).coeff 0 ^ p ^ m =
      grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K
        (rename (fun l => (l, q.2))
            (map (wittVector_25 K m) (mvPolyAux_28 (den q.2) (num q.2) e u a E mon q.1))) := by
    rw [← wittVectorEqCoeff_3]
    exact wittVectorEqGrpOver m (fun l => (l, q.2)) _
  rw [← he]
  exact coeffMemAdd m _ k q hk
/-- 证明给定的归属条件。 -/ theorem grpOverGtInr_2 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) -
            grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inl 0), i)) *
              grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K
                (rename (fun l => inlAux_7 (μ := μ) i (Sum.inl l)) (map (wittVector_25 K m) (den i))) ∈
      sm15 p K (m + 1) k (mvPolyAux_153 p K (m + 1) den num e u a E mon) := by
  have h := grpOverMemSubmod_12 den num e u a E mon m k hk (.inr (.inl false), i)
  simpa only [mvPolyAux_28, map_sub, map_mul, map_X, map_rename, rename_rename, rename_X,
    Function.comp_def, inlAux_7] using h
/-- 证明给定的归属条件。 -/ theorem grpOverMemSubmod_3 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inl 2), i)) -
            grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K (X (.inl (.inl u), i)) ^ a *
              grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) ^ E ∈
      sm15 p K (m + 1) k (mvPolyAux_153 p K (m + 1) den num e u a E mon) := by
  have h := grpOverMemSubmod_12 den num e u a E mon m k hk (.inr (.inl true), i)
  simpa only [mvPolyAux_28, map_sub, map_mul, map_pow, map_X, rename_X] using h
/-- 证明给定的归属条件。 -/ theorem grpOverGtInr (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) (b j : μ) :
    grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b, j, true))), i)) -
            (grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inl b)), i)) *
                grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K
                  (rename (fun s => inlAux_7 (μ := μ) i (Sum.inl (e s))) (monomial (mon j) (1 : K))) +
              grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inl 3), i)) *
                grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K
                        (X (.inr (.inr (.inr (b, j, false))), i))) ∈
      sm15 p K (m + 1) k (mvPolyAux_153 p K (m + 1) den num e u a E mon) := by
  have h := grpOverMemSubmod_12 den num e u a E mon m k hk (.inr (.inr (b, j)), i)
  simpa only [mvPolyAux_28, map_sub, map_mul, map_add, map_X, map_rename, map_monomial, map_one,
    rename_rename, rename_X, Function.comp_def, inlAux_7] using h
omit [CharP K p] in
/-- 给出维特向量映射的等价表达式。 -/ theorem toRingHomEqEval (n : ℕ) (i : Fin d) (l : β) :
    WittVector.map (pull p K n (inlAux_7 (μ := μ) i)).toRingHom (rel p K n (den i) (num i) l) =
      mvPolyAux_153 p K n den num e u a E mon (.inl l, i) := by
  simp only [rel, mvPolyAux_153, mvPolyWittVector, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
    wittVectorEqEval, wittVectorEqAevalEq_3, mvPolyAux_28, eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X,
    Function.comp_def, inlAux_7]
variable [Finite α] [Finite β] [Finite μ]
omit [CharP K p] in
/-- 证明给定的数量界。 -/ theorem submodRel (n k : ℕ) (overAux_24 : InjectiveSubmodDepCond p K n) (i : Fin d) :
    (sm15 p K n k (rel p K n (den i) (num i))).map (pull p K n (inlAux_7 (μ := μ) i)).toLinearMap ≤
      sm15 p K n k (mvPolyAux_153 p K n den num e u a E mon) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  exact (overAux_24 (inlAux_7 i) (injectiveInl i)).2.2.2.2 (fun l => ((Sum.inl l : β ⊕ Bool ⊕ μ × μ), i))
    _ _ k (fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1) fun l j _ => by
      rw [toRingHomEqEval den num e u a E mon n i l]
omit [CharP K p] in
/-- 给出 pull 的计算公式。 -/ theorem pullInl_2 (n : ℕ) (overAux_24 : InjectiveSubmodDepCond p K n) (i : Fin d) {γ : Type} (g : γ → α ⊕ β)
    (P : MvPolynomial γ K) :
    pull p K n (inlAux_7 (μ := μ) i) (grpOver p _ K (rename g P)) =
      grpOver p _ K (rename (fun x => inlAux_7 (μ := μ) i (g x)) P) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  rw [(overAux_24 (inlAux_7 i) (injectiveInl i)).2.2.2.1, rename_rename]
  rfl
end relations
section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
omit [CharP K p] in
/-- 给出代入值的等价表达式。 -/ theorem grpOverEqAeval (m : ℕ) {ι : Type} (x : Pt p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (grpOver p (fun _ : ι => m + 1) K P) =
      eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (grpOver p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, grpOverEqSuccPos, map_pow, aeval_X]
    exact congrArg (· ^ p ^ m) (depEqCoeff _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl
/-- 给出 (eval z P).coeff 0 ^ p ^ m 的等价表达式。 -/ theorem evalEq_54 (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (wittVector_25 K m) P) := by
  have h : eval z P = eval₂ (RingHom.id _) z P := rfl
  rw [← wittVectorEqCoeff_3, h, eval₂_comp_left, eval_map]
  rfl
/-- 给出 h 的等价表达式。 -/ theorem hEqCoeff {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (hmonAux : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  ext s
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (hmonAux h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))
end values
end Arithmetic.V.EffectiveForm.MatFld.RelationsRenameRenameTheory
end
end

/- P.M12530 -/
section
noncomputable section
namespace Corollaries.SumProduct.IndepMultiply
open Finset Real SuppLamTheory NegMulLogEqOrLtOfLeTheory SumPropSumProductRightTheory
open scoped Classical
variable {Ω Ω₁ Ω₂ α β : Type}
/-- 证明 μ.massOf E 非负。 -/ private theorem valueNonneg_148 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.massOf E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω
/-- 证明 μ.massOf E ≤ μ.massOf F。 -/ private theorem unfoldMatrixLe_5 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.massOf E ≤ μ.massOf F := by
  unfold FiniteLaw.massOf
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)
/-- 化简左端为 1。 -/ private theorem oneEq_400 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) : μ.massOf (fun _ => True) = 1 := by
  unfold FiniteLaw.massOf
  simpa using hμ.2
/-- 证明非空性。 -/ private theorem suppAux_5 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) : μ.supp.Nonempty :=
  Finset.nonempty_of_sum_ne_zero (by rw [hμ.2]; exact one_ne_zero)
/-- 化简左端为 μ₁.massOf E * μ₂.massOf F。 -/ theorem mulEq_438 (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (E : Ω₁ → Prop) (F : Ω₂ → Prop) :
    (μ₁.productLaw μ₂).massOf (fun ω => E ω.1 ∧ F ω.2) = μ₁.massOf E * μ₂.massOf F := by
  simp only [FiniteLaw.massOf, FiniteLaw.productLaw]
  rw [Finset.filter_product, Finset.sum_product, Finset.sum_mul_sum]
/-- 化简左端为 μ₁.massOf E。 -/ theorem mulEqAndTrueGt (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (h₂ : μ₂.IsProbability) (E : Ω₁ → Prop) :
    (μ₁.productLaw μ₂).massOf (fun ω => E ω.1) = μ₁.massOf E := by
  have h := mulEq_438 μ₁ μ₂ E (fun _ => True)
  simp only [and_true] at h
  rw [h, oneEq_400 μ₂ h₂, mul_one]
/-- 化简左端为 μ₂.massOf F。 -/ theorem mulEqTrueAndGt (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (h₁ : μ₁.IsProbability) (F : Ω₂ → Prop) :
    (μ₁.productLaw μ₂).massOf (fun ω => F ω.2) = μ₂.massOf F := by
  have h := mulEq_438 μ₁ μ₂ (fun _ => True) F
  simp only [true_and] at h
  rw [h, oneEq_400 μ₁ h₁, one_mul]
/-- 证明权重非负且总和为一。 -/ theorem mulNonnegMatrix (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (h₁ : μ₁.IsProbability) (h₂ : μ₂.IsProbability) : (μ₁.productLaw μ₂).IsProbability := by
  refine ⟨fun ω => mul_nonneg (h₁.1 ω.1) (h₂.1 ω.2), ?_⟩
  simp only [FiniteLaw.productLaw]
  rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]
/-- 化简左端为 s.image h。 -/ private theorem imageEq_13 {δ : Type} (s : Finset Ω₁) (t : Finset Ω₂) (ht : t.Nonempty) (h : Ω₁ → δ) :
    (s ×ˢ t).image (fun ω => h ω.1) = s.image h := by
  ext x
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, -⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb⟩ := ht
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
/-- 化简左端为 t.image h。 -/ private theorem imageEq_11 {δ : Type} (s : Finset Ω₁) (t : Finset Ω₂) (hs : s.Nonempty) (h : Ω₂ → δ) :
    (s ×ˢ t).image (fun ω => h ω.2) = t.image h := by
  ext x
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨-, hb⟩, rfl⟩
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha⟩ := hs
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
/-- 化简左端为 μ₁.entropyOf h。 -/ private theorem hsuppSuppGt (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (h₂ : μ₂.IsProbability) {δ : Type} (h : Ω₁ → δ) :
    (μ₁.productLaw μ₂).entropyOf (fun ω => h ω.1) = μ₁.entropyOf h := by
  have hsupp : (μ₁.productLaw μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  simp only [FiniteLaw.entropyOf]
  rw [hsupp, imageEq_13 _ _ (suppAux_5 μ₂ h₂)]
  exact Finset.sum_congr rfl fun x _ => congrArg negMulLog (mulEqAndTrueGt μ₁ μ₂ h₂ (fun a => h a = x))
/-- 化简左端为 μ₂.entropyOf h。 -/ private theorem hsuppSuppGt_2 (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (h₁ : μ₁.IsProbability) {δ : Type} (h : Ω₂ → δ) :
    (μ₁.productLaw μ₂).entropyOf (fun ω => h ω.2) = μ₂.entropyOf h := by
  have hsupp : (μ₁.productLaw μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  simp only [FiniteLaw.entropyOf]
  rw [hsupp, imageEq_11 _ _ (suppAux_5 μ₁ h₁)]
  exact Finset.sum_congr rfl fun x _ => congrArg negMulLog (mulEqTrueAndGt μ₁ μ₂ h₁ (fun a => h a = x))
/-- 化简左端为 μ₁.condEntropy f g。 -/ theorem unfoldMatrixGt_6 (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (h₂ : μ₂.IsProbability) (f : Ω₁ → α) (g : Ω₁ → β) :
    (μ₁.productLaw μ₂).condEntropy (fun ω => f ω.1) (fun ω => g ω.1) = μ₁.condEntropy f g := by
  unfold FiniteLaw.condEntropy
  exact congrArg₂ (· - ·) (hsuppSuppGt μ₁ μ₂ h₂ (fun x => (f x, g x))) (hsuppSuppGt μ₁ μ₂ h₂ g)
/-- 化简左端为 μ₂.condEntropy f g。 -/ theorem unfoldMatrixGt_4 (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (h₁ : μ₁.IsProbability) (f : Ω₂ → α) (g : Ω₂ → β) :
    (μ₁.productLaw μ₂).condEntropy (fun ω => f ω.2) (fun ω => g ω.2) = μ₂.condEntropy f g := by
  unfold FiniteLaw.condEntropy
  exact congrArg₂ (· - ·) (hsuppSuppGt_2 μ₁ μ₂ h₁ (fun x => (f x, g x))) (hsuppSuppGt_2 μ₁ μ₂ h₁ g)
/-- 化简左端为 suppImage μ₁ Z lam t。 -/ theorem lamEq_25 (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (h₂ : μ₂.IsProbability) (Z : Ω₁ → ℤ) (lam : Ω₁ → α)
    (t : ℝ) : suppImage (μ₁.productLaw μ₂) (fun ω => Z ω.1) (fun ω => lam ω.1) t = suppImage μ₁ Z lam t := by
  have hsupp : (μ₁.productLaw μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  unfold suppImage
  rw [hsupp, imageEq_13 _ _ (suppAux_5 μ₂ h₂)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show ((μ₁.productLaw μ₂).massOf fun ω => lam ω.1 = l) = μ₁.massOf fun ω => lam ω = l from
      mulEqAndTrueGt μ₁ μ₂ h₂ (fun a => lam a = l),
    show ((μ₁.productLaw μ₂).massOf fun ω => lam ω.1 = l ∧ t < (Z ω.1 : ℝ)) = μ₁.massOf fun ω => lam ω = l ∧ t < (Z ω : ℝ)
      from mulEqAndTrueGt μ₁ μ₂ h₂ (fun a => lam a = l ∧ t < (Z a : ℝ))]
/-- 化简左端为 suppImage μ₂ Z lam t。 -/ theorem lamEq_27 (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (h₁ : μ₁.IsProbability) (Z : Ω₂ → ℤ) (lam : Ω₂ → α)
    (t : ℝ) : suppImage (μ₁.productLaw μ₂) (fun ω => Z ω.2) (fun ω => lam ω.2) t = suppImage μ₂ Z lam t := by
  have hsupp : (μ₁.productLaw μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  unfold suppImage
  rw [hsupp, imageEq_11 _ _ (suppAux_5 μ₁ h₁)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show ((μ₁.productLaw μ₂).massOf fun ω => lam ω.2 = l) = μ₂.massOf fun ω => lam ω = l from
      mulEqTrueAndGt μ₁ μ₂ h₁ (fun a => lam a = l),
    show ((μ₁.productLaw μ₂).massOf fun ω => lam ω.2 = l ∧ t < (Z ω.2 : ℝ)) = μ₂.massOf fun ω => lam ω = l ∧ t < (Z ω : ℝ)
      from mulEqTrueAndGt μ₁ μ₂ h₁ (fun a => lam a = l ∧ t < (Z a : ℝ))]
/-- 证明 a ≤ m * logAux_22 (a / m)。 -/ private theorem aLeLog_3 {a m : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) :
    a ≤ m * logAux_22 (a / m) := by
  rcases eq_or_lt_of_le (ha.trans ham) with hm | hm
  · have : a = 0 := le_antisymm (hm ▸ ham) ha
    rw [this, ← hm]
    simp
  · have h1 : a / m ≤ 1 := (div_le_one hm).mpr ham
    have h2 := ConcaveOnIdConcaveOnTheory.pLeLog (div_nonneg ha hm.le) h1
    calc a = m * (a / m) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hm.le
/-- 以 suppImage μ Z lam t 作为事件权重的上界。 -/ theorem lamBound_37 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    μ.massOf (fun ω => t < (Z ω : ℝ)) ≤ suppImage μ Z lam t := by
  unfold suppImage
  calc μ.massOf (fun ω => t < (Z ω : ℝ))
      = ∑ l ∈ μ.supp.image lam, μ.massOf (fun ω => lam ω = l ∧ t < (Z ω : ℝ)) := by
        rw [← ConcaveOnIdConcaveOnTheory.suppEq μ (fun ω => t < (Z ω : ℝ)) lam]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        funext ω
        exact propext and_comm
    _ ≤ _ := Finset.sum_le_sum fun l _ =>
        aLeLog_3 (valueNonneg_148 μ hμ _) (unfoldMatrixLe_5 μ hμ fun ω h => h.1)
/-- 估计 suppImage μ Z lam t' 的上界。 -/ theorem lamBound_70 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (Z : Ω → ℤ) (lam : Ω → α) {t t' : ℝ} (h : t ≤ t') :
    suppImage μ Z lam t' ≤ suppImage μ Z lam t := by
  unfold suppImage
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (valueNonneg_148 μ hμ _)
  have hm := valueNonneg_148 μ hμ (fun ω => lam ω = l)
  exact ConcaveOnIdConcaveOnTheory.logBound_95 (div_nonneg (valueNonneg_148 μ hμ _) hm)
    (div_le_div_of_nonneg_right (unfoldMatrixLe_5 μ hμ fun ω hω => ⟨hω.1, lt_of_le_of_lt h hω.2⟩) hm)
    (div_le_one_of_le₀ (unfoldMatrixLe_5 μ hμ fun ω hω => hω.1) hm)
/-- 证明 logAux_22 x ≤ 3 * Real.sqrt x。 -/ theorem logLeSqrt_10 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    logAux_22 x ≤ 3 * Real.sqrt x := by
  rcases eq_or_lt_of_le h0 with hx0 | hxpos
  · rw [← hx0]
    simp [logAux_22]
  have hsq := Real.sqrt_pos.mpr hxpos
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt h0
  have hle1 : Real.sqrt x ≤ 1 := by
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at this
  have diffExp : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt h0
  have hkeyAux : Real.sqrt x * (-Real.log (Real.sqrt x)) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hsq)
    rw [Real.log_inv] at h
    have e : Real.sqrt x * (Real.sqrt x)⁻¹ = 1 := mul_inv_cancel₀ hsq.ne'
    nlinarith
  have hneg : -(x * Real.log x) ≤ 2 * Real.sqrt x := by
    have e : -(x * Real.log x) = 2 * Real.sqrt x * (Real.sqrt x * (-Real.log (Real.sqrt x))) := by
      rw [diffExp]
      calc -(x * Real.log x) = -((Real.sqrt x * Real.sqrt x) * Real.log x) := by rw [hss]
        _ = _ := by ring
    rw [e]
    nlinarith
  have hxs : x ≤ Real.sqrt x := by nlinarith
  unfold logAux_22
  linarith
/-- 选取 θ 使 LogCond_28 ε θ。 -/ theorem existsLogLogNonneg {ε : ℝ} (hε : 0 < ε) (hSubMemPow : ε ≤ 1) : ∃ θ : ℝ, LogCond_28 ε θ := by
  have hL0Aux : 0 ≤ Real.log (256 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set τ := Real.exp (-(256 / ε) * Real.log (256 / ε)) with hτ
  have inl57 : 0 < τ := Real.exp_pos _
  have hτ1 : τ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ 256 / ε by positivity])
  set c := (ε / 9216) ^ 2 / 3 with hc
  have hc0 : 0 < c := by positivity
  have lamAux_81 : 3 * c = (ε / 9216) ^ 2 := by rw [hc]; ring
  have hε' : ε / 9216 ≤ 1 / 9216 := by linarith
  have hc1 : 3 * c ≤ 1 / 1000 := by
    rw [lamAux_81]
    have : 0 ≤ ε / 9216 := by positivity
    nlinarith
  have hφ : logAux_22 (3 * c) ≤ ε / 3072 := by
    calc logAux_22 (3 * c) ≤ 3 * Real.sqrt (3 * c) :=
          logLeSqrt_10 (by positivity) (by linarith)
      _ = ε / 3072 := by rw [lamAux_81, Real.sqrt_sq (by positivity)]; ring
  have hmono : ∀ y, 0 ≤ y → y ≤ 3 * c → logAux_22 y ≤ ε / 3072 := fun y hy h =>
    (ConcaveOnIdConcaveOnTheory.logBound_95 hy h (by linarith)).trans hφ
  have hdivAux : τ * c / τ = c := by field_simp
  refine ⟨τ * c, ?_⟩
  unfold LogCond_28
  refine ⟨by positivity, by nlinarith, ?_, τ, inl57, hτ1, ?_, ?_, ?_⟩
  · have := hmono (2 * (τ * c)) (by positivity) (by nlinarith)
    linarith
  · rw [one_div, Real.log_inv, hτ, Real.log_exp]
    apply le_of_eq
    field_simp
  · rw [hdivAux]
    nlinarith
  · rw [hdivAux]
    have := hmono (c + 2 * (τ * c)) (by positivity) (by nlinarith)
    linarith
end Corollaries.SumProduct.IndepMultiply
end
end

/- P.M44457 -/
section
noncomputable section
namespace Corollaries.SumProduct.SumPropEqIffIffTheory_2
open Finset Real SuppLamTheory
open scoped Classical
/-- 证明 μ.massOf E ≤ μ.massOf F。 -/ private lemma unfoldMatrixLe_2 {Ω : Type} (μ : FiniteLaw Ω) (hμ : μ.IsProbability) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.massOf E ≤ μ.massOf F := by
  unfold FiniteLaw.massOf
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)
/-- 证明 μ.massOf E 非负。 -/ private lemma valueNonneg_44 {Ω : Type} (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.massOf E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω
/-- 选取 θ 使 0 < θ。 -/ theorem suppPos (bGt : EntropyRules) (ε : ℝ) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∀ {Ω δ γ : Type} (μ : FiniteLaw Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.IsProbability →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.massOf (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.massOf (fun ω => A (c ω) (Z ω)) * μ.massOf (fun ω => B (V ω))) →
    μ.Determines W (fun ω => (c ω, Z ω + V ω)) →
    μ.massOf (fun ω => V ω < 0) ≤ θ → μ.massOf (fun ω => 0 < V ω) ≤ θ → ∀ η : ℝ, 0 < η →
    μ.condEntropy (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) W ≤
      3 * ε / 256 * (∑ l ∈ μ.supp.image c, μ.massOf (fun ω => c ω = l) *
        logAux_22 (μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) / μ.massOf (fun ω => c ω = l)) +
        μ.massOf (fun ω => 0 < V ω)) + η := by
  obtain ⟨θ, hθ, hLe_81, hW⟩ := NegMulLogZeroDivSqrtTheory.logPos6 ε hε hSubMemPow
  refine ⟨θ, hθ, hLe_81, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind hdetAux hneg hpos η hη
  set w := μ.massOf (fun ω => 0 < V ω) with algebraMapAux_188
  have hw0 : 0 ≤ w := valueNonneg_44 μ hμ _
  have hM : ∀ l, 0 ≤ μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) / μ.massOf (fun ω => c ω = l) ∧
      μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) / μ.massOf (fun ω => c ω = l) ≤ 1 := by
    intro l
    refine ⟨div_nonneg (valueNonneg_44 μ hμ _) (valueNonneg_44 μ hμ _), div_le_one_of_le₀ ?_ (valueNonneg_44 μ hμ _)⟩
    exact unfoldMatrixLe_2 μ hμ fun ω h => h.1
  have hex : ∀ l, ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * (μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) / μ.massOf (fun ω => c ω = l)) * -Real.log t + -Real.log (1 - t) +
        (μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) / μ.massOf (fun ω => c ω = l)) * -Real.log q +
        (2 * θ * (μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) / μ.massOf (fun ω => c ω = l)) + w) * -Real.log (1 - q) ≤
      3 * ε / 256 * (logAux_22 (μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) / μ.massOf (fun ω => c ω = l)) + w) + η :=
    fun l => hW _ w η (hM l).1 (hM l).2 hw0 hpos hη
  choose t q ht0Aux ht1Aux hq0Aux hq1Aux hbound using hex
  let x : Ω → Prop := fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)
  let Y : Ω → Prop × δ := fun ω => ((1 / 2 : ℝ) < ((Z ω + V ω : ℤ) : ℝ), c ω)
  let Q : Prop × δ → ℝ := fun y => if y.1 then q y.2 else t y.2
  have hQ : ∀ y, 0 < Q y ∧ Q y < 1 := by
    intro y; by_cases h : y.1 <;> simp [Q, h, ht0Aux, ht1Aux, hq0Aux, hq1Aux]
  have hdet' : μ.Determines W Y := by
    intro ω hω ω' hSc4 h
    have := hdetAux ω hω ω' hSc4 h
    simp only [Prod.mk.injEq] at this
    simp only [Y, this.1, this.2]
  have step1A : μ.condEntropy x W ≤ μ.condEntropy x Y := (bGt μ x Y W hμ).2.2.2.1 hdet'
  have step2Impl := FilterFilterSumFiberwiseOfMapsToTheory.suppBound μ hμ x Y Q hQ
  have hnl : ∀ y, 0 ≤ -Real.log (Q y) ∧ 0 ≤ -Real.log (1 - Q y) := by
    intro y
    have h1 := hQ y
    exact ⟨by linarith [Real.log_nonpos h1.1.le h1.2.le],
      by linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - Q y) (by linarith : 1 - Q y ≤ 1)]⟩
  have step3 : ∑ y ∈ μ.supp.image Y, ((μ.massOf fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.massOf fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) ≤
      ∑ y ∈ (Finset.univ : Finset Prop) ×ˢ μ.supp.image c, ((μ.massOf fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.massOf fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => ?_
    · intro y hy
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem c hω⟩
    · exact add_nonneg (mul_nonneg (valueNonneg_44 μ hμ _) (hnl y).1) (mul_nonneg (valueNonneg_44 μ hμ _) (hnl y).2)
  rw [Finset.sum_product_right] at step3
  have hExpBd9 : ∀ z : ℤ, (1 / 2 : ℝ) < (z : ℝ) ↔ 0 < z := by
    intro z
    constructor
    · intro h
      have : (0 : ℝ) < z := by linarith
      exact_mod_cast this
    · intro h
      have : (1 : ℝ) ≤ z := by exact_mod_cast h
      linarith
  have hLogBound_61 : ∑ l ∈ μ.supp.image c, μ.massOf (fun ω => c ω = l) = 1 := by
    have := ConcaveOnIdConcaveOnTheory.suppEq μ (fun _ => True) c
    simp only [true_and] at this
    rw [this]
    unfold FiniteLaw.massOf
    simpa using hμ.2
  have mapsToE : ∀ l ∈ μ.supp.image c, ∑ g : Prop, ((μ.massOf fun ω => x ω ∧ Y ω = (g, l)) * -Real.log (Q (g, l)) +
      (μ.massOf fun ω => ¬ x ω ∧ Y ω = (g, l)) * -Real.log (1 - Q (g, l))) ≤
      μ.massOf (fun ω => c ω = l) * (3 * ε / 256 * (logAux_22
        (μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) / μ.massOf (fun ω => c ω = l)) + w) + η) := by
    intro l _
    rw [Fintype.sum_Prop]
    set m := μ.massOf (fun ω => c ω = l) with hm
    set A := μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) with toFinsetAux_2
    set P := A / m with lmulCharpoly_5
    have hm0 : 0 ≤ m := valueNonneg_44 μ hμ _
    have isCoprimeAlgebraMap_2 : A ≤ m := unfoldMatrixLe_2 μ hμ fun ω h => h.1
    have hA : A = m * P := by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]; simp only [zero_mul]; exact le_antisymm (h0 ▸ isCoprimeAlgebraMap_2) (valueNonneg_44 μ hμ _)
      · rw [lmulCharpoly_5]; field_simp
    have hLogLePow_11 : Q (True, l) = q l := by simp [Q]
    have hQF : Q (False, l) = t l := by simp [Q]
    rw [hLogLePow_11, hQF]
    have e1 : (μ.massOf fun ω => x ω ∧ Y ω = (True, l)) ≤ A := unfoldMatrixLe_2 μ hμ fun ω h => by
      simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
      exact ⟨h.2.2, (hExpBd9 _).mp h.1⟩
    have e2 : (μ.massOf fun ω => ¬ x ω ∧ Y ω = (True, l)) ≤ m * w := by
      have := hind (fun l' _ => l' = l) (fun v => 0 < v)
      rw [algebraMapAux_188, ← this]
      refine unfoldMatrixLe_2 μ hμ fun ω h => ?_
      simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
      refine ⟨h.2.2, ?_⟩
      have h1 := (hExpBd9 _).mp h.2.1
      have h2 : ¬ 0 < Z ω := fun h' => h.1 ((hExpBd9 _).mpr h')
      omega
    have e3A : (μ.massOf fun ω => x ω ∧ Y ω = (False, l)) ≤ A * θ := by
      have := hind (fun l' z => l' = l ∧ 0 < z) (fun v => v < 0)
      calc _ ≤ μ.massOf (fun ω => (c ω = l ∧ 0 < Z ω) ∧ V ω < 0) := unfoldMatrixLe_2 μ hμ fun ω h => by
              simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_false] at h
              have h1 := (hExpBd9 _).mp h.1
              have h2 : ¬ 0 < Z ω + V ω := fun h' => h.2.1 ((hExpBd9 _).mpr h')
              exact ⟨⟨h.2.2, h1⟩, by omega⟩
        _ = A * μ.massOf (fun ω => V ω < 0) := this
        _ ≤ A * θ := mul_le_mul_of_nonneg_left hneg (valueNonneg_44 μ hμ _)
    have e4 : (μ.massOf fun ω => ¬ x ω ∧ Y ω = (False, l)) ≤ m := unfoldMatrixLe_2 μ hμ fun ω h => by
      simp only [Y, Prod.mk.injEq] at h
      exact h.2.2
    have n1 := hnl (True, l)
    have n2A := hnl (False, l)
    rw [hLogLePow_11] at n1
    rw [hQF] at n2A
    have f1 := mul_le_mul_of_nonneg_right e1 n1.1
    have f2 := mul_le_mul_of_nonneg_right e2 n1.2
    have f3A := mul_le_mul_of_nonneg_right e3A n2A.1
    have f4 := mul_le_mul_of_nonneg_right e4 n2A.2
    have hb := mul_le_mul_of_nonneg_left (hbound l) hm0
    rw [← toFinsetAux_2, ← hm, ← lmulCharpoly_5] at hb
    have hP0 : 0 ≤ P := div_nonneg (valueNonneg_44 μ hμ _) hm0
    have g1 : 0 ≤ m * (θ * P * -Real.log (t l)) := by have := n2A.1; positivity
    have g2 : 0 ≤ m * (2 * θ * P * -Real.log (1 - q l)) := by have := n1.2; positivity
    rw [hA] at f1 f3A
    nlinarith
  calc μ.condEntropy x W ≤ _ := step1A.trans step2Impl
    _ ≤ _ := by convert step3 using 3
    _ ≤ ∑ l ∈ μ.supp.image c, μ.massOf (fun ω => c ω = l) * (3 * ε / 256 * (logAux_22
        (μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) / μ.massOf (fun ω => c ω = l)) + w) + η) := Finset.sum_le_sum mapsToE
    _ = _ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hLogBound_61, one_mul, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun l _ => by ring
end Corollaries.SumProduct.SumPropEqIffIffTheory_2
end
end

/- P.M43052 -/
section
noncomputable section
namespace Corollaries.SumProduct.IseqvProductTheory
open Finset NumberField IsDedekindDomain SubringOrderCond MulEdivAddEmodEmodLtOfPosTheory
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
/-- 证明权重非负且总和为一。 -/ theorem matrixAux_584 {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (FiniteLaw.uniformLaw s).IsProbability := by
  refine ⟨fun _ => by simp [FiniteLaw.uniformLaw], ?_⟩
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [FiniteLaw.uniformLaw, this]
/-- 证明权重非负且总和为一。 -/ theorem isProbabilityMeasureAux {B C : Finset K} {σ : RefinementState K} (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    (σ.tripleLaw B C).IsProbability :=
  matrixAux_584 (hA.product (hB.product hC))
/-- 证明 μ.massOf E ≤ μ.massOf F。 -/ theorem unfoldMatrixLe_3 {Ω : Type} (μ : FiniteLaw Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) {E F : Ω → Prop}
    (h : ∀ ω ∈ μ.supp, E ω → F ω) : μ.massOf E ≤ μ.massOf F := by
  unfold FiniteLaw.massOf
  refine sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hμ ω
  intro ω hω
  rw [mem_filter] at hω ⊢
  exact ⟨hω.1, h ω hω.1 hω.2⟩
/-- 证明 (μ.fiberPairLaw W).w p 非负。 -/ theorem valueNonneg_72 {Ω γ : Type} (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (W : Ω → γ) (p : Ω × Ω) : 0 ≤ (μ.fiberPairLaw W).w p := by
  unfold FiniteLaw.fiberPairLaw
  exact div_nonneg (mul_nonneg (hμ.1 _) (hμ.1 _)) (sum_nonneg fun ω _ => hμ.1 ω)
/-- 给出 σ.fiberSize C ω.1 ω.2.2 的等价表达式。 -/ theorem submatrixEq_35 {C : Finset K} (σ : RefinementState K) {ω ω' : K × K × K} (h : σ.labeledProduct ω = σ.labeledProduct ω') :
    σ.fiberSize C ω.1 ω.2.2 = σ.fiberSize C ω'.1 ω'.2.2 := by
  simp only [RefinementState.labeledProduct, Prod.mk.injEq, Quotient.eq] at h
  obtain ⟨hz, hl, hm⟩ := h
  unfold RefinementState.fiberSize
  congr 1
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨hp, h1, h2, h3⟩
    exact ⟨hp, by rw [h1, hz], σ.lam.iseqv.trans (σ.lam.iseqv.symm hl) h2, σ.mu.iseqv.trans (σ.mu.iseqv.symm hm) h3⟩
  · rintro ⟨hp, h1, h2, h3⟩
    exact ⟨hp, by rw [h1, hz], σ.lam.iseqv.trans hl h2, σ.mu.iseqv.trans hm h3⟩
/-- 证明 κ' ^ 2 ≤ σ.closePairMass B C q Δ R₀。 -/ theorem powBoundAux_760 {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : RefinementState K}
    (hB : B.Nonempty) (hC : C.Nonempty) (muAux : (0 : K) ∉ C) (hvAux : σ.IsAdmissible P A C) (q : HeightOneSpectrum (𝓞 K))
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ) (R₀ : ℕ) (τ : Quotient σ.F → ℤ × Set K) {κ' : ℝ} (hκ' : 0 ≤ κ')
    (h : κ' ≤ (σ.tripleLaw B C).massOf fun ω =>
      (exLogCard q m Δ ω.2.2, addSubgroupAux_21 q (lift Δ + exLogCard q m Δ ω.2.2) ω.2.2) = τ (Quotient.mk σ.F (ω.1, ω.2.2)) ∧
        R₀ ≤ σ.fiberSize C ω.1 ω.2.2) :
    κ' ^ 2 ≤ σ.closePairMass B C q Δ R₀ := by
  set μ := σ.tripleLaw B C with fractionalIdeal_5
  have hμ : μ.IsProbability := isProbabilityMeasureAux hvAux.2.1 hB hC
  set T : K × K × K → ℤ × Set K := fun ω => (exLogCard q m Δ ω.2.2, addSubgroupAux_21 q (lift Δ + exLogCard q m Δ ω.2.2) ω.2.2)
  let rep : K × Quotient σ.lam × Quotient σ.mu → K × K × K := fun w =>
    if hw : ∃ ω ∈ μ.supp, σ.labeledProduct ω = w then hw.choose else (0, 0, 0)
  have hrep : ∀ ω ∈ μ.supp, rep (σ.labeledProduct ω) ∈ μ.supp ∧ σ.labeledProduct (rep (σ.labeledProduct ω)) = σ.labeledProduct ω := by
    intro ω hω
    have hw : ∃ ω' ∈ μ.supp, σ.labeledProduct ω' = σ.labeledProduct ω := ⟨ω, hω, rfl⟩
    simp only [rep, hw, ↓reduceDIte]
    exact hw.choose_spec
  let τ' : K × Quotient σ.lam × Quotient σ.mu → ℤ × Set K := fun w =>
    τ (Quotient.mk σ.F ((rep w).1, (rep w).2.2))
  let G : K × Quotient σ.lam × Quotient σ.mu → Prop := fun w => R₀ ≤ σ.fiberSize C (rep w).1 (rep w).2.2
  have hsupp : ∀ ω ∈ μ.supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := by
    intro ω hω
    simpa [fractionalIdeal_5, RefinementState.tripleLaw, FiniteLaw.uniformLaw, mem_product] using hω
  have hF : ∀ ω ∈ μ.supp, Quotient.mk σ.F ((rep (σ.labeledProduct ω)).1, (rep (σ.labeledProduct ω)).2.2) = Quotient.mk σ.F (ω.1, ω.2.2) := by
    intro ω hω
    obtain ⟨hr, hw⟩ := hrep ω hω
    have h1 := hsupp _ hr
    have h2 := hsupp ω hω
    simp only [RefinementState.labeledProduct, Prod.mk.injEq, Quotient.eq] at hw
    exact Quotient.sound (hvAux.2.2.2.1 _ h1.1 _ h2.1 _ h1.2.2 _ h2.2.2 hw.1 hw.2.2)
  have hG : ∀ ω ∈ μ.supp, G (σ.labeledProduct ω) ↔ R₀ ≤ σ.fiberSize C ω.1 ω.2.2 := by
    intro ω hω
    simp only [G]
    rw [submatrixEq_35 σ (hrep ω hω).2]
  have h' : κ' ≤ μ.massOf fun ω => T ω = τ' (σ.labeledProduct ω) ∧ G (σ.labeledProduct ω) := by
    refine h.trans (unfoldMatrixLe_3 μ hμ.1 fun ω hω hE => ?_)
    refine ⟨?_, (hG ω hω).2 hE.2⟩
    simp only [τ', T]
    rw [hF ω hω]
    exact hE.1
  have hsq := SqSumDivLeSumSqDivMonotoneFilterTheory.powEq_306 μ σ.labeledProduct T τ' G hμ hκ' h'
  refine hsq.trans (unfoldMatrixLe_3 _ (valueNonneg_72 μ hμ σ.labeledProduct) fun x hx hE => ?_)
  have hx' : x.1 ∈ μ.supp ∧ x.2 ∈ μ.supp := by
    simp only [FiniteLaw.fiberPairLaw, mem_filter, mem_product] at hx
    exact hx.1
  refine ⟨(hG x.1 hx'.1).1 hE.2, ?_⟩
  have hc0 : x.1.2.2 ≠ 0 := fun h0 => muAux (h0 ▸ (hsupp _ hx'.1).2.2)
  obtain ⟨hl, hs⟩ := Prod.mk.injEq _ _ _ _ ▸ hE.1
  have hmem : x.2.2.2 ∈ addSubgroupAux_21 q (lift Δ + exLogCard q m Δ x.1.2.2) x.1.2.2 := by
    rw [hs]
    simp [addSubgroupAux_21]
  exact valuationEqEq_44 q m hΔ hc0 hmem
end Corollaries.SumProduct.IseqvProductTheory
end
end

/- P.M44599 -/
section
noncomputable section
namespace Corollaries.SumProduct.FilterFilterProductTheory
open Finset NumberField IsDedekindDomain SubringOrderCond
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
/-- 估计 μ.massOf E 的上界。 -/ theorem addBound_697 {Ω : Type} (μ : FiniteLaw Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) (E F : Ω → Prop) :
    μ.massOf E ≤ μ.massOf (fun ω => E ω ∧ F ω) + μ.massOf (fun ω => ¬ F ω) := by
  unfold FiniteLaw.massOf
  rw [← sum_filter_add_sum_filter_not (μ.supp.filter E) F, filter_filter, filter_filter]
  refine add_le_add (le_of_eq (sum_congr (by ext; simp) fun _ _ => rfl)) (sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hμ ω)
  intro ω hω
  simp only [mem_filter] at hω ⊢
  exact ⟨hω.1, hω.2.2⟩
/-- 化简左端为 card s / card A'。 -/ theorem matrixEq_1211 {Ω : Type} (A' B C s : Finset Ω) (hs : s ⊆ A') (hB : B.Nonempty) (hC : C.Nonempty) :
    (FiniteLaw.uniformLaw (A' ×ˢ B ×ˢ C)).massOf (fun ω => ω.1 ∈ s) = #s / #A' := by
  have hf : ((A' ×ˢ B ×ˢ C).filter fun ω => ω.1 ∈ s) = s ×ˢ (B ×ˢ C) := by
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨_, hb, hc⟩, ha⟩; exact ⟨ha, hb, hc⟩
    · rintro ⟨ha, hb, hc⟩; exact ⟨⟨hs ha, hb, hc⟩, ha⟩
  have h0 : (#(B ×ˢ C) : ℝ) ≠ 0 := by exact_mod_cast (hB.product hC).card_pos.ne'
  have h2 : ((#((A' ×ˢ B ×ˢ C).filter fun ω => ω.1 ∈ s) : ℕ) : ℝ) = #s * #(B ×ˢ C) := by
    rw [hf, card_product]; push_cast; ring
  rw [SndSwapFstSwapTheory.matrixEqFilter]
  calc _ = (#s * #(B ×ˢ C) : ℝ) / #(A' ×ˢ B ×ˢ C) := by congr 1; convert h2 using 3; ext; simp
    _ = _ := by rw [card_product (s := A')]; push_cast; rw [mul_div_mul_right _ _ h0]
/-- 估计 (card C : ℝ) 的上界。 -/ theorem filterBound_4 {B C : Finset K} {σ : RefinementState K} (R₀ : ℕ) (hB : B.Nonempty) {a : K}
    (ha : a ∉ σ.thinFactors B C R₀) (haAAux : a ∈ σ.A') :
    (#C : ℝ) ≤ 2 * #(C.filter fun c => R₀ ≤ σ.fiberSize C a c) := by
  have hb : ¬ (#B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.fiberSize C a p.2 < R₀)) := by
    intro h; exact ha (mem_filter.2 ⟨haAAux, h⟩)
  have hf : ((B ×ˢ C).filter fun p => σ.fiberSize C a p.2 < R₀) = B ×ˢ C.filter fun c => σ.fiberSize C a c < R₀ := by
    ext ⟨b, c⟩
    simp only [mem_filter, mem_product]
    tauto
  rw [hf, card_product] at hb
  have hsplit := card_filter_add_card_filter_not (s := C) (fun c => σ.fiberSize C a c < R₀)
  have hpos := hB.card_pos
  have : #(C.filter fun c => σ.fiberSize C a c < R₀) * 2 < #C := by
    by_contra hc; push Not at hc
    exact hb (by nlinarith)
  have heq : (C.filter fun c => ¬ σ.fiberSize C a c < R₀) = C.filter fun c => R₀ ≤ σ.fiberSize C a c := by
    ext c; simp
  rw [heq] at hsplit
  have : #C ≤ 2 * #(C.filter fun c => R₀ ≤ σ.fiberSize C a c) := by omega
  exact_mod_cast this
/-- 证明所列各项商条件。 -/ theorem addSubgroupBound_6 {ε κ : ℝ} {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))}
    {A B C : Finset K} {σ : RefinementState K} (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.TerminalState P A B C ε κ R₀)
    (q : HeightOneSpectrum (𝓞 K)) (k : ℤ)
    (h1 : κ < ((σ.tripleLaw B C).fiberPairLaw fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)).massOf
      fun p => p.1.1 - p.2.1 ∉ addSubgroupAux_16 q k) :
    κ / 4 ≤ ((σ.tripleLaw B C).fiberPairLaw fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)).massOf
      fun x => x.1.1 - x.2.1 ∉ addSubgroupAux_16 q k ∧ R₀ ≤ σ.fiberSize C x.1.1 x.1.2.2 := by
  have hμ := IseqvProductTheory.isProbabilityMeasureAux hst.1.2.1 hB hC
  set ν := (σ.tripleLaw B C).fiberPairLaw fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1) with hν
  have hWiEqLeFloor := IseqvProductTheory.valueNonneg_72 (σ.tripleLaw B C) hμ fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)
  let good : K → Prop := fun a => a ∈ σ.A' ∧ a ∉ σ.thinFactors B C R₀
  have hg0 := AndFalseSumNbijTheory.matrixBound_186 σ.A' B C (fun p : K × K => (p.1 + p.2, localBalls P σ.n p.1))
    (fun a (_ : K) a' (_ : K) => a - a' ∉ addSubgroupAux_16 q k) (fun a c => R₀ ≤ σ.fiberSize C a c) good
    (fun a ha => by
      have h := filterBound_4 R₀ hB ha.2 ha.1
      convert h using 4
      ext; simp)
  have hg : ν.massOf (fun x => x.1.1 - x.2.1 ∉ addSubgroupAux_16 q k ∧ good x.1.1) ≤
      2 * ν.massOf (fun x => x.1.1 - x.2.1 ∉ addSubgroupAux_16 q k ∧ R₀ ≤ σ.fiberSize C x.1.1 x.1.2.2) := hg0
  have hsplit := addBound_697 ν hWiEqLeFloor (fun x => x.1.1 - x.2.1 ∉ addSubgroupAux_16 q k) (fun x => good x.1.1)
  have hUnivGtGood : ν.massOf (fun x => ¬ good x.1.1) ≤ #(σ.thinFactors B C R₀) / #σ.A' := by
    rw [hν, SndSwapFstSwapTheory.unfoldMatrixGt_3 (σ.tripleLaw B C) _ hμ (fun ω => ¬ good ω.1)]
    rw [← matrixEq_1211 σ.A' B C (σ.thinFactors B C R₀) (filter_subset _ _) hB hC]
    refine IseqvProductTheory.unfoldMatrixLe_3 _ hμ.1 fun ω hω h => ?_
    have hSc4 : ω.1 ∈ σ.A' := by simpa [RefinementState.tripleLaw, FiniteLaw.uniformLaw, mem_product] using (mem_product.1 hω).1
    by_contra hb
    exact h ⟨hSc4, hb⟩
  have hA : (0 : ℝ) < #σ.A' := by exact_mod_cast hst.1.2.1.card_pos
  have hlt : (#(σ.thinFactors B C R₀) : ℝ) / #σ.A' < κ / 2 := by
    rw [div_lt_iff₀ hA]; exact hst.2.2.1
  linarith
end Corollaries.SumProduct.FilterFilterProductTheory
end
end

/- P.M30001 -/
section
noncomputable section
namespace Corollaries.SumProduct
open Finset NumberField IsDedekindDomain Height Module
variable {K : Type} [Field K] [NumberField K]
/-- 给出 FinitePlace.mk q x 的等价表达式。 -/ private lemma finitePlaceEqIdeal_9 (q : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    FinitePlace.mk q x = (Ideal.absNorm q.asIdeal : ℝ) ^ (-signedOrder q x) := by
  have h0 : q.valuation K x ≠ 0 := by simpa using hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ h0]
  simp [signedOrder]
/-- 给出 Real.posLog (FinitePlace.mk q x) 的等价表达式。 -/ private lemma posLogEqMax_4 (q : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    Real.posLog (FinitePlace.mk q x) = max 0 (-signedOrder q x) * logNorm q := by
  have hN : (0 : ℝ) ≤ logNorm q := Real.log_natCast_nonneg _
  rw [finitePlaceEqIdeal_9 q hx]
  change max 0 (Real.log _) = _
  rw [Real.log_zpow, Int.cast_max, Int.cast_zero, max_mul_of_nonneg _ _ hN, zero_mul]
  rfl
/-- 给出 signedOrder q (x / y) 的等价表达式。 -/ private lemma valuationEqEq_2 (q : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    signedOrder q (x / y) = signedOrder q x - signedOrder q y := by
  have hx0 : q.valuation K x ≠ 0 := by simpa using hx
  have hy0 : q.valuation K y ≠ 0 := by simpa using hy
  simp only [signedOrder, map_div₀, WithZero.log_div hx0 hy0]
  ring
/-- 证明条件 NumFieldMonicCond_2。 -/ theorem hcDivNeZero : NumFieldMonicCond_2 := by
  intro K _ _ S c c' hc hc' hordAux hExpBound_8
  set x := c' / c with gramSchmidtNormedAux
  have hx : x ≠ 0 := div_ne_zero hc' hc
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hinf : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x) ≤ finrank ℚ K * Real.log 2 := by
    have hw : ∀ w : InfinitePlace K, Real.posLog (w x) ≤ Real.log 2 := fun w => by
      have hpos : 0 < w c := w.pos_iff.mpr hc
      have hlt : w x < 2 := by
        rw [gramSchmidtNormedAux, map_div₀, div_lt_iff₀ hpos]
        exact hExpBound_8 w
      calc Real.posLog (w x) ≤ Real.posLog 2 :=
            Real.posLog_le_posLog (by linarith [apply_nonneg w x]) hlt.le
        _ = Real.log 2 := Real.posLog_eq_log (by norm_num)
    calc ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x)
        ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log 2 :=
          sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hw w) (Nat.cast_nonneg _)
      _ = finrank ℚ K * Real.log 2 := by
          rw [← sum_mul]; exact_mod_cast congrArg (fun n : ℕ => (n : ℝ) * Real.log 2) InfinitePlace.sum_mult_eq
  have hoff : ∀ q ∉ S, Real.posLog (FinitePlace.mk q x) = 0 := fun q hq => by
    rw [posLogEqMax_4 q hx, valuationEqEq_2 q hc' hc, hordAux q hq]
    simp
  have hfin : ∑ᶠ v : FinitePlace K, Real.posLog (v x) ≤
      ∑ q ∈ S, |(signedOrder q c' : ℝ) - signedOrder q c| * logNorm q := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    calc ∑ᶠ q : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk q x)
        = ∑ q ∈ S, Real.posLog (FinitePlace.mk q x) :=
          finsum_eq_sum_of_support_subset _ fun q hq => by
            by_contra hS
            exact hq (hoff q hS)
      _ ≤ ∑ q ∈ S, |(signedOrder q c' : ℝ) - signedOrder q c| * logNorm q := by
          refine sum_le_sum fun q _ => ?_
          rw [posLogEqMax_4 q hx, valuationEqEq_2 q hc' hc]
          refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
          push_cast
          exact max_le (abs_nonneg _) (by rw [← abs_neg]; exact le_abs_self _)
  have coeff52 : logHeight₁ x ≤ finrank ℚ K * Real.log 2 + ∑ q ∈ S, |(signedOrder q c' : ℝ) - signedOrder q c| * logNorm q := by
    rw [NumberField.logHeight₁_eq]
    exact add_le_add hinf hfin
  rw [affineHeight, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith
end Corollaries.SumProduct
end
end

end

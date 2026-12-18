import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldAtomBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.RankDimensionComparison2
import Conjectures.Goldbach.AlreadFieldsGeneral.Ultralimits3
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials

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

/- P.M10481 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm
open MvPolynomial Finset
variable {σ τ : Type}
/-- 以求和定义supportCoeff_2。 -/
private def supportCoeff_2 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 由定义得BddDegA的等价刻画。 -/
private theorem boundedDegreeIffTotalDegree {g : ℕ} {P : MvPolynomial σ ℤ} :
    BddDegA g P ↔ P.totalDegree ≤ g ∧ supportCoeff_2 P ≤ 2 ^ g := Iff.rfl
/-- 改写后证明supportCoeff_2恒等式。 -/
private theorem supportCoeffEqCoeff {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : supportCoeff_2 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]
/-- 改写后证明和式的上界。 -/
private theorem supportCoeffBound_6 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  rw [supportCoeffEqCoeff (support_add (p := P) (q := Q)),
    supportCoeffEqCoeff (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)
/-- 化简后证明supportCoeff_2恒等式。 -/
private theorem supportCoeffEq_2 (P : MvPolynomial σ ℤ) : supportCoeff_2 (-P) = supportCoeff_2 P := by
  simp [supportCoeff_2, support_neg, Int.natAbs_neg]
/-- 改写后证明supportCoeff_2恒等式。 -/
private theorem supportCoeffLeNatAbs_2 (m : σ →₀ ℕ) (c : ℤ) :
    supportCoeff_2 (monomial m c) = c.natAbs := by
  classical
  unfold supportCoeff_2
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]
/-- 改写后证明supportCoeff_2为一。 -/
private theorem supportCoeffEqOne_3 : supportCoeff_2 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, supportCoeffLeNatAbs_2]; rfl
/-- 改写后证明和式的上界。 -/
private theorem supportCoeffBound_4 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, supportCoeff_2 (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeff_2]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (supportCoeffBound_6 _ _).trans (Nat.add_le_add_left ih _)
/-- 逐步推得乘积的上界。 -/
private theorem supportCoeffBound_8 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P * Q) ≤ supportCoeff_2 P * supportCoeff_2 Q := by
  calc supportCoeff_2 (P * Q)
      = supportCoeff_2 (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
    _ ≤ ∑ a ∈ P.support, supportCoeff_2 (∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := supportCoeffBound_4 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (supportCoeffBound_4 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => supportCoeffLeNatAbs_2 _ _))
    _ = supportCoeff_2 P * supportCoeff_2 Q := by
        unfold supportCoeff_2
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]
/-- 用归纳法证明幂的上界。 -/
private theorem supportCoeffBound_10 (P : MvPolynomial σ ℤ) (k : ℕ) :
    supportCoeff_2 (P ^ k) ≤ supportCoeff_2 P ^ k := by
  induction k with
  | zero => simp [supportCoeffEqOne_3]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (supportCoeffBound_8 _ _).trans (Nat.mul_le_mul_right _ ih)
/-- 改写后证明乘积的上界。 -/
private theorem supportCoeffLeCard {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, supportCoeff_2 (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeffEqOne_3]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (supportCoeffBound_8 _ _).trans (Nat.mul_le_mul_left _ ih)
/-- 逐步推得supportCoeff_2的上界。 -/
private theorem supportCoeffBound_18 {P : MvPolynomial τ ℤ} {R : MvPolynomial σ ℤ}
    {e : (τ →₀ ℕ) → σ →₀ ℕ} (he : Function.Injective e) (h : ∀ d, P.coeff d = R.coeff (e d)) :
    supportCoeff_2 P ≤ supportCoeff_2 R := by
  classical
  calc supportCoeff_2 P = ∑ m ∈ P.support.image e, (R.coeff m).natAbs := by
        rw [Finset.sum_image fun a _ b _ hab => he hab]
        exact Finset.sum_congr rfl fun d _ => by rw [h]
    _ ≤ supportCoeff_2 R := Finset.sum_le_sum_of_subset fun m hm => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
        rw [mem_support_iff, ← h]
        exact mem_support_iff.mp hd
/-- 改写后证明f.sum的上界。 -/
private theorem sumBound_45 {f g : σ →₀ ℕ} (h : f ≤ g) :
    (f.sum fun _ e => e) ≤ g.sum fun _ e => e := by
  have hg : g = f + (g - f) := (add_tsub_cancel_of_le h).symm
  conv_rhs => rw [hg]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_right _ _
/-- 由定义得m.sum的上界。 -/
private theorem degreeBoundAux (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  have h := sumBound_45 (Finsupp.single_le_iff.mpr (le_refl (m i)))
  rwa [Finsupp.sum_single_index rfl] at h
/-- 分情形证明monomial的上界。 -/
private theorem monomialLeSum (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [totalDegree_monomial _ hc]
/-- 改写后证明和式的上界。 -/
private theorem totalDegreeLeSupportCoeff {ι : Type} {g : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, BddDegA g (f i)) :
    (∑ i ∈ s, f i).totalDegree ≤ g ∧ supportCoeff_2 (∑ i ∈ s, f i) ≤ s.card * 2 ^ g := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (hf i hi).1), ?_⟩
  refine (supportCoeffBound_4 _ _).trans ?_
  rw [← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).2
/-- 逐步推得求值的上界。 -/
private theorem aevalLeSum_2 {b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, BddDegA b (Q i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      supportCoeff_2 (aeval Q (monomial m c)) ≤ c.natAbs * 2 ^ (b * m.sum fun _ e => e) := by
  rw [aeval_monomial, algebraMap_eq]
  have hprodA : m.prod (fun i k => Q i ^ k) = ∏ i ∈ m.support, Q i ^ m i := rfl
  have hdegAux : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [hprodA, hdegAux]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finset.mul_sum]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul_left _ (hQ i).1
  · refine (supportCoeffBound_8 _ _).trans ?_
    rw [C_apply, supportCoeffLeNatAbs_2]
    refine Nat.mul_le_mul_left _ ((supportCoeffLeCard _ _).trans ?_)
    calc ∏ i ∈ m.support, supportCoeff_2 (Q i ^ m i) ≤ ∏ i ∈ m.support, (2 ^ b) ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (supportCoeffBound_10 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _))
      _ = 2 ^ (b * ∑ i ∈ m.support, m i) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
/-- 改写后证明sumAlgEquiv恒等式。 -/
private theorem sumAlgEquivEqMonomial (m : σ ⊕ τ →₀ ℕ) (c : ℤ) :
    sumAlgEquiv ℤ σ τ (monomial m c) =
      monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn)
        (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) c) := by
  simp only [sumAlgEquiv, AlgEquiv.trans_apply, ← single_eq_monomial]
  rw [AddMonoidAlgebra.domCongr_single, AddMonoidAlgebra.curryAlgEquiv_single]
  rfl
/-- 用归纳法证明系数恒等式。 -/
private theorem sumAlgEquivEqCoeff (R : MvPolynomial (σ ⊕ τ) ℤ) (a : σ →₀ ℕ)
    (b : τ →₀ ℕ) : ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b = R.coeff (a.sumElim b) := by
  classical
  induction R using MvPolynomial.induction_on' with
  | monomial m c =>
    have key : m = a.sumElim b ↔ m.comapDomain Sum.inl Sum.inl_injective.injOn = a ∧
        m.comapDomain Sum.inr Sum.inr_injective.injOn = b := by
      constructor
      · rintro rfl
        constructor <;> ext <;> simp
      · rintro ⟨rfl, rfl⟩
        ext (i | i) <;> simp
    rw [sumAlgEquivEqMonomial, coeff_monomial]
    by_cases h1 : m.comapDomain Sum.inl Sum.inl_injective.injOn = a <;>
      by_cases h2 : m.comapDomain Sum.inr Sum.inr_injective.injOn = b <;>
      simp [key, h1, h2, coeff_monomial]
  | add p q hp hq => simp [hp, hq]
/-- 用归纳法证明optionEquivLeft恒等式。 -/
private theorem mvPolyEqPoly_2 (p : MvPolynomial σ ℤ) :
    optionEquivLeft ℤ σ (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, optionEquivLeft_X_some]
/-- 化简后证明和式恒等式。 -/
private theorem rEqRange_2 (R : MvPolynomial (Option σ) ℤ) {n : ℕ}
    (hn : (optionEquivLeft ℤ σ R).natDegree < n) :
    R = ∑ k ∈ range n, rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k := by
  apply (optionEquivLeft ℤ σ).injective
  simp only [map_sum, map_mul, map_pow, mvPolyEqPoly_2, optionEquivLeft_X_none]
  exact Polynomial.as_sum_range_C_mul_X_pow' _ hn
/-- 由le推出幂的上界。 -/
private theorem sLePow (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
variable {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
/-- 由hP.1.trans推出BddDegA。 -/
private theorem boundedDegree_8 (h : g ≤ g') (hP : BddDegA g P) : BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩
/-- 由mpr推出BddDegA。 -/
private theorem boundedDegreeDegree (m : σ →₀ ℕ) (c : ℤ) (hm : (m.sum fun _ e => e) ≤ g)
    (hc : c.natAbs ≤ 2 ^ g) : BddDegA g (monomial m c) :=
  boundedDegreeIffTotalDegree.mpr ⟨(monomialLeSum m c).trans hm, by rwa [supportCoeffLeNatAbs_2]⟩
/-- 化简后证明BddDegA。 -/
private theorem boundedDegreeMvPoly_3 : BddDegA g (0 : MvPolynomial σ ℤ) := by
  simpa using boundedDegreeDegree (σ := σ) (g := g) 0 0 (by simp) (by simp)
/-- 化简后证明BddDegA。 -/
private theorem boundedDegreeMvPoly (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) :=
  boundedDegreeDegree _ _ (by simp) (by simp)
/-- 化简后证明BddDegA。 -/
private theorem boundedDegreeMvPoly_4 (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : BddDegA g (C m : MvPolynomial σ ℤ) :=
  boundedDegreeDegree _ _ (by simp) hm
/-- 改写后证明BddDegA。 -/
private theorem boundedDegree_5 (hP : BddDegA g P) : BddDegA g (-P) := by
  rw [boundedDegreeIffTotalDegree] at *
  exact ⟨by rw [totalDegree_neg]; exact hP.1, by rw [supportCoeffEq_2]; exact hP.2⟩
/-- 由整数约束推出BddDegA。 -/
private theorem boundedDegree_6 (hP : BddDegA g P) (hQ : BddDegA g Q) : BddDegA (g + 1) (P + Q) := by
  rw [boundedDegreeIffTotalDegree] at *
  refine ⟨(totalDegree_add _ _).trans (max_le (hP.1.trans g.le_succ) (hQ.1.trans g.le_succ)),
    (supportCoeffBound_6 P Q).trans ?_⟩
  rw [pow_succ]
  omega
/-- 改写后证明BddDegA。 -/
private theorem boundedDegree_3 (hP : BddDegA g P) (hQ : BddDegA g' Q) : BddDegA (g + g') (P * Q) := by
  rw [boundedDegreeIffTotalDegree] at *
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1), (supportCoeffBound_8 _ _).trans ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2
/-- 改写后证明BddDegA。 -/
private theorem boundedDegree_4 (hP : BddDegA g P) (k : ℕ) : BddDegA (k * g) (P ^ k) := by
  rw [boundedDegreeIffTotalDegree] at *
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (supportCoeffBound_10 P k).trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)⟩
  rw [← pow_mul, mul_comm]
/-- 由整数约束推出BddDegA。 -/
private theorem boundedDegreeMvPoly_5 (hP : BddDegA g P) (i : σ) : BddDegA (2 * g) (pderiv i P) := by
  rw [boundedDegreeIffTotalDegree] at *
  have hsum : pderiv i P =
      ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (monomialLeSum _ _).trans ((sumBound_45 tsub_le_self).trans ?_)
    exact (le_totalDegree hm).trans (hP.1.trans (by omega))
  · refine (supportCoeffBound_4 _ _).trans ?_
    calc ∑ m ∈ P.support, supportCoeff_2 (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * g := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [supportCoeffLeNatAbs_2, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((degreeBoundAux m i).trans ((le_totalDegree hm).trans hP.1))
      _ = supportCoeff_2 P * g := by rw [supportCoeff_2, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hP.2 (sLePow g)
      _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]
/-- 改写后证明BddDegA。 -/
private theorem boundedDegreeRename (f : σ → τ) (hP : BddDegA g P) : BddDegA g (rename f P) := by
  rw [boundedDegreeIffTotalDegree] at *
  refine ⟨(totalDegree_rename_le f P).trans hP.1, le_trans ?_ hP.2⟩
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportCoeffBound_4 _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, supportCoeffLeNatAbs_2]
/-- 改写后证明基数的上界。 -/
private theorem supportLeSupportCoeff (P : MvPolynomial σ ℤ) :
    P.support.card ≤ supportCoeff_2 P := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.mpr (mem_support_iff.mp hm)
/-- 逐步推得BddDegA。 -/
private theorem aevalLeSupportCoeff (hP : BddDegA g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, BddDegA g' (f i)) : BddDegA (g + g * g') (aeval f P) := by
  have hsum : aeval f P = ∑ m ∈ P.support, aeval f (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  have hm : ∀ m ∈ P.support, g' * (m.sum fun _ e => e) ≤ g * g' := fun m hm => by
    rw [mul_comm g]
    exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hP.1)
  rw [boundedDegreeIffTotalDegree] at *
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hmem => ?_)
    exact ((aevalLeSum_2 f hf m _).1.trans (hm m hmem)).trans (Nat.le_add_left _ _)
  · refine (supportCoeffBound_4 _ _).trans ?_
    calc ∑ m ∈ P.support, supportCoeff_2 (aeval f (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ (g * g') :=
          Finset.sum_le_sum fun m hmem => (aevalLeSum_2 f hf m _).2.trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (hm m hmem)))
      _ = supportCoeff_2 P * 2 ^ (g * g') := by rw [supportCoeff_2, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ (g * g') := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + g * g') := by rw [pow_add]
/-- 改写后证明BddDegA。 -/
private theorem boundedDegreeMembership_2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, BddDegA g (f i)) : BddDegA (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨h1, h2⟩ := totalDegreeLeSupportCoeff s f hf
  refine boundedDegreeIffTotalDegree.mpr ⟨h1.trans (Nat.le_add_right _ _), h2.trans ?_⟩
  rw [pow_add, mul_comm (2 ^ g)]
  exact Nat.mul_le_mul_right _ (sLePow _)
/-- 逐步推得BddDegA。 -/
private theorem boundedDegreeMembership_3 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, BddDegA g (f i)) : BddDegA (s.card * g) (∏ i ∈ s, f i) := by
  refine boundedDegreeIffTotalDegree.mpr ⟨(totalDegree_finsetProd _ _).trans ?_, (supportCoeffLeCard _ _).trans ?_⟩
  · rw [← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).1
  · calc ∏ i ∈ s, supportCoeff_2 (f i) ≤ ∏ _i ∈ s, 2 ^ g :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i hi => (hf i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]
/-- 逐步推得BddDegA。 -/
private theorem boundedDegreeCard [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, BddDegA g (M i j)) : BddDegA (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  have htermA : ∀ p : Equiv.Perm τ,
      BddDegA (Fintype.card τ * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := by
    intro p
    have hprodA := boundedDegreeMembership_3 Finset.univ (fun i => M (p i) i) fun i _ => hM _ _
    rw [Finset.card_univ] at hprodA
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
    · simpa using hprodA
    · rw [Units.neg_smul, one_smul]
      exact boundedDegree_5 hprodA
  rw [Matrix.det_apply]
  obtain ⟨h1, h2⟩ := totalDegreeLeSupportCoeff Finset.univ _ fun p _ => htermA p
  refine boundedDegreeIffTotalDegree.mpr ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)), h2.trans ?_⟩
  rw [Finset.card_univ, Fintype.card_perm]
  set n := Fintype.card τ
  calc n.factorial * 2 ^ (n * g) ≤ 2 ^ (n * n) * 2 ^ (n * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left (sLePow n) n
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add, mul_add, add_comm]
/-- 用外延性验证BddDegA。 -/
private theorem boundedDegreeSumAlgEquiv (R : MvPolynomial (σ ⊕ τ) ℤ) (hR : BddDegA g R)
    (a : σ →₀ ℕ) : BddDegA g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
  rw [boundedDegreeIffTotalDegree] at *
  refine ⟨Finset.sup_le fun b hb => ?_,
    (supportCoeffBound_18 (e := a.sumElim) ?_ (sumAlgEquivEqCoeff R a)).trans hR.2⟩
  · have hmem : a.sumElim b ∈ R.support := by
      rw [mem_support_iff, ← sumAlgEquivEqCoeff]
      exact mem_support_iff.mp hb
    refine le_trans ?_ ((le_totalDegree hmem).trans hR.1)
    rw [Finsupp.sum_sumElim]
    exact Nat.le_add_left _ _
  · intro b b' h
    ext i
    simpa using DFunLike.congr_fun h (Sum.inr i)
/-- 用外延性验证PolyDegreeBound。 -/
private theorem optionEquivLeftAux (R : MvPolynomial (Option σ) ℤ) (hR : BddDegA g R) :
    PolyDegreeBound g (optionEquivLeft ℤ σ R) := by
  rw [boundedDegreeIffTotalDegree] at hR
  refine ⟨?_, fun k => boundedDegreeIffTotalDegree.mpr
    ⟨(totalDegree_coeff_optionEquivLeft_le (p := R) (i := k)).trans hR.1,
      (supportCoeffBound_18 (e := fun d => d.optionElim k) ?_
      fun d => optionEquivLeft_coeff_coeff (p := R) (m := k) (d := d)).trans hR.2⟩⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree R none).trans hR.1
  · intro d d' h
    ext i
    simpa using DFunLike.congr_fun h (some i)
/-- 由整数约束推出BddDegA。 -/
private theorem boundedDegree_16 (R : MvPolynomial (Option σ) ℤ)
    (hq : PolyDegreeBound g (optionEquivLeft ℤ σ R)) : BddDegA (2 * g + 1) R := by
  rw [rEqRange_2 R (n := g + 1) (Nat.lt_succ_of_le hq.1), boundedDegreeIffTotalDegree]
  have hX : ∀ k, supportCoeff_2 (X none ^ k : MvPolynomial (Option σ) ℤ) = 1 := fun k => by
    rw [X_pow_eq_monomial, supportCoeffLeNatAbs_2]
    rfl
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    have := (totalDegree_rename_le some _).trans (hq.2 k).1
    have := Finset.mem_range.mp hk
    omega
  · refine (supportCoeffBound_4 _ _).trans ?_
    calc ∑ k ∈ range (g + 1),
          supportCoeff_2 (rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k)
        ≤ ∑ _k ∈ range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => by
          refine (supportCoeffBound_8 _ _).trans ?_
          rw [hX, mul_one]
          exact (boundedDegreeIffTotalDegree.mp (boundedDegreeRename some (hq.2 k))).2
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (sLePow _)
      _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf
/-- 由g'推出PolyBounds。 -/
theorem boundedDegree_2 : PolyBounds := by
  intro σ τ g g' P Q
  refine ⟨boundedDegree_8, boundedDegreeMvPoly_3, boundedDegreeMvPoly, boundedDegreeMvPoly_4, boundedDegree_5, boundedDegree_6, boundedDegree_3,
    boundedDegree_4, boundedDegreeMvPoly_5, fun hP f => boundedDegreeRename f hP,
    fun hP => (supportLeSupportCoeff P).trans (boundedDegreeIffTotalDegree.mp hP).2, aevalLeSupportCoeff,
    fun s f hf => ⟨boundedDegreeMembership_2 s f hf, boundedDegreeMembership_3 s f hf⟩, fun M hM => boundedDegreeCard M hM,
    boundedDegreeSumAlgEquiv, optionEquivLeftAux, boundedDegree_16⟩
end Arithmetic.V.EffectiveForm
end
end
end

/- P.M51896 -/
/- 为消元与特化选取一致的次数界。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm
open MvPolynomial
namespace PolyBounds
variable {σ τ : Type}
/-- 以求和定义supportCoeff。 -/
def supportCoeff (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 化简后证明supportCoeff恒等式。 -/
theorem supportCoeffEqCoeff_2 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    supportCoeff P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold supportCoeff
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]
/-- 化简后证明supportCoeff为零。 -/
theorem supportCoeffEqZero : supportCoeff (0 : MvPolynomial σ ℤ) = 0 := by
  simp [supportCoeff]
/-- 化简后证明supportCoeff恒等式。 -/
theorem supportCoeffEq (P : MvPolynomial σ ℤ) : supportCoeff (-P) = supportCoeff P := by
  simp [supportCoeff, support_neg, Int.natAbs_neg]
/-- 改写后证明和式的上界。 -/
theorem supportCoeffBound_3 (P Q : MvPolynomial σ ℤ) : supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := by
  classical
  rw [supportCoeffEqCoeff_2 (P + Q) (P.support ∪ Q.support) support_add,
    supportCoeffEqCoeff_2 P (P.support ∪ Q.support) Finset.subset_union_left,
    supportCoeffEqCoeff_2 Q (P.support ∪ Q.support) Finset.subset_union_right,
        ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
/-- 用归纳法证明和式的上界。 -/
theorem supportCoeffBound {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeffEqZero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_3 _ _).trans (Nat.add_le_add_left ih _)
/-- 分情形证明supportCoeff恒等式。 -/
theorem supportCoeffLeNatAbs (m : σ →₀ ℕ) (c : ℤ) : supportCoeff (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, supportCoeffEqZero]
  · simp [supportCoeff, support_monomial, hc]
/-- 改写后证明乘积的上界。 -/
theorem supportCoeffBound_2 (P Q : MvPolynomial σ ℤ) : supportCoeff (P * Q) ≤ supportCoeff P * supportCoeff Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (supportCoeffBound _ _).trans ?_
  unfold supportCoeff
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (supportCoeffBound _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, supportCoeffLeNatAbs, Int.natAbs_mul]
/-- 改写后证明supportCoeff为一。 -/
theorem supportCoeffEqOne : supportCoeff (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', supportCoeffLeNatAbs]
  rfl
/-- 用归纳法证明乘积的上界。 -/
theorem supportCoeffBound_5 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff (∏ i ∈ s, f i) ≤ ∏ i ∈ s, supportCoeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeffEqOne]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul_left _ ih)
/-- 化简后证明幂的上界。 -/
theorem supportCoeffBound_7 (P : MvPolynomial σ ℤ) (n : ℕ) : supportCoeff (P ^ n) ≤ supportCoeff P ^ n := by
  simpa using supportCoeffBound_5 (Finset.range n) fun _ => P
/-- 改写后证明supportCoeff的上界。 -/
theorem supportCoeffBound_9 (f : σ → τ) (P : MvPolynomial σ ℤ) : supportCoeff (rename f P) ≤ supportCoeff P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportCoeffBound _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, supportCoeffLeNatAbs]
/-- 分情形证明P.totalDegree的上界。 -/
theorem totalDegreeBound (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]
/-- 逐步推得pderiv的上界。 -/
theorem pderivEqZero (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤
    P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub
/-- 改写后证明supportCoeff的上界。 -/
theorem supportCoeffLeTotalDegree (P : MvPolynomial σ ℤ) (i : σ) :
    supportCoeff (pderiv i P) ≤ P.totalDegree * supportCoeff P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportCoeffBound _ _).trans ?_
  change _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, supportCoeffLeNatAbs, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (totalDegreeBound P ha i)
/-- 逐步推得和式的上界。 -/
theorem infLeHt {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {d L : ℕ}
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d ∧ supportCoeff (f i) ≤ L) :
    (∑ i ∈ s, f i).totalDegree ≤ d ∧ supportCoeff (∑ i ∈ s, f i) ≤ s.card * L := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (h i hi).1), ?_⟩
  calc supportCoeff (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff (f i) := supportCoeffBound _ _
    _ ≤ ∑ _i ∈ s, L := Finset.sum_le_sum fun i hi => (h i hi).2
    _ = s.card * L := by rw [Finset.sum_const, smul_eq_mul]
/-- 由hP.1.trans推出BddDegA。 -/
theorem boundedDegree {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : BddDegA g P) :
    BddDegA g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
/-- 化简后证明BddDegA。 -/
theorem boundedDegreeMvPoly_3 (g : ℕ) : BddDegA g (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩
/-- 改写后证明BddDegA。 -/
theorem boundedDegreeMvPoly (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  change supportCoeff (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, supportCoeffLeNatAbs]
  norm_num
/-- 由totalDegree_C推出BddDegA。 -/
theorem boundedDegreeMvPoly_4 {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : BddDegA g (C m : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_C m).le.trans (Nat.zero_le _), ?_⟩
  change supportCoeff (C m : MvPolynomial σ ℤ) ≤ 2 ^ g
  rwa [C_apply, supportCoeffLeNatAbs]
/-- 由totalDegree_neg推出BddDegA。 -/
theorem boundedDegree_5 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) : BddDegA g (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, (supportCoeffEq P).le.trans hP.2⟩
/-- 整理多项式得BddDegA。 -/
theorem boundedDegree_6 {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA g P) (hQ : BddDegA g Q) :
    BddDegA (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add _ _).trans ((max_le hP.1 hQ.1).trans (Nat.le_succ _)), ?_⟩
  calc supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := supportCoeffBound_3 _ _
    _ ≤ 2 ^ g + 2 ^ g := Nat.add_le_add hP.2 hQ.2
    _ = 2 ^ (g + 1) := by ring
/-- 由totalDegree_mul推出BddDegA。 -/
theorem boundedDegree_3 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA g P) (hQ : BddDegA g' Q) :
    BddDegA (g + g') (P * Q) :=
  ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1),
    (supportCoeffBound_2 _ _).trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add _ _ _).symm)⟩
/-- 逐步推得BddDegA。 -/
theorem boundedDegree_4 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (k : ℕ) :
    BddDegA (k * g) (P ^ k) := by
  refine ⟨(totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hP.1), ?_⟩
  calc supportCoeff (P ^ k) ≤ supportCoeff P ^ k := supportCoeffBound_7 _ _
    _ ≤ (2 ^ g) ^ k := Nat.pow_le_pow_left hP.2 _
    _ = 2 ^ (k * g) := by rw [← pow_mul, mul_comm]
/-- 由整数约束推出BddDegA。 -/
theorem boundedDegreeMvPoly_5 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (i : σ) :
    BddDegA (2 * g) (pderiv i P) := by
  refine ⟨(pderivEqZero P i).trans (hP.1.trans (by omega)), ?_⟩
  calc supportCoeff (pderiv i P) ≤ P.totalDegree * supportCoeff P := supportCoeffLeTotalDegree P i
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) hP.2
    _ = 2 ^ (2 * g) := by ring
/-- 由trans推出BddDegA。 -/
theorem boundedDegreeRename {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (f : σ → τ) :
    BddDegA g (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (supportCoeffBound_9 f P).trans hP.2⟩
/-- 整理多项式得BddDegA。 -/
theorem boundedDegreeMembership_2 {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, BddDegA g (f i)) :
    BddDegA (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨h1, h2⟩ := infLeHt s f h
  refine ⟨h1.trans (Nat.le_add_right _ _), h2.trans ?_⟩
  calc s.card * 2 ^ g ≤ 2 ^ s.card * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (g + s.card) := by ring
/-- 用归纳法证明BddDegA。 -/
theorem boundedDegreeMembership_3 {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, BddDegA g (f i)) :
    BddDegA (s.card * g) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact boundedDegree_3 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 逐步推得乘积的上界。 -/
theorem idealEqCard {a b : ℕ} (P : MvPolynomial σ ℤ) (ha : P.totalDegree ≤ a)
    (Q : σ → MvPolynomial τ ℤ) (hQ : ∀ i, BddDegA b (Q i)) {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree ≤ a * b ∧
      supportCoeff (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i) ≤ (P.coeff d).natAbs * 2 ^ (a * b) := by
  have hsum : ∑ i ∈ d.support, d i ≤ a := (le_totalDegree hd).trans ha
  constructor
  · calc (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree
        ≤ (C (P.coeff d)).totalDegree + (∏ i ∈ d.support, Q i ^ d i).totalDegree :=
            totalDegree_mul _ _
      _ ≤ 0 + ∑ i ∈ d.support, d i * b := by
        rw [totalDegree_C]
        refine Nat.add_le_add_left ((totalDegree_finsetProd _ _).trans
          (Finset.sum_le_sum fun i _ => ?_)) _
        exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hQ i).1)
      _ ≤ a * b := by
        rw [zero_add, ← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ hsum
  · calc supportCoeff (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ supportCoeff (C (P.coeff d)) * supportCoeff (∏ i ∈ d.support, Q i ^ d i) := supportCoeffBound_2 _ _
      _ ≤ (P.coeff d).natAbs * ∏ i ∈ d.support, 2 ^ (b * d i) := by
        rw [C_apply, supportCoeffLeNatAbs]
        refine Nat.mul_le_mul_left _ ((supportCoeffBound_5 _ _).trans
            (Finset.prod_le_prod fun i _ => ?_))
        rw [pow_mul]
        exact (supportCoeffBound_7 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)
      _ ≤ (P.coeff d).natAbs * 2 ^ (a * b) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, mul_comm a b]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
            (Nat.mul_le_mul_left _ hsum))
/-- 逐步推得BddDegA。 -/
theorem aevalLeSupportCoeff {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P)
    (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, BddDegA g' (Q i)) : BddDegA (g + g * g') (aeval Q P) := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (idealEqCard P hP.1 Q hQ hd).1.trans (Nat.le_add_left _ _)
  · calc supportCoeff (∑ d ∈ P.support, C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ ∑ d ∈ P.support, (P.coeff d).natAbs * 2 ^ (g * g') :=
          (supportCoeffBound _ _).trans (Finset.sum_le_sum fun d hd => (idealEqCard P hP.1 Q hQ hd).2)
      _ = supportCoeff P * 2 ^ (g * g') := by rw [← Finset.sum_mul]; rfl
      _ ≤ 2 ^ g * 2 ^ (g * g') := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + g * g') := (pow_add _ _ _).symm
/-- 化简后证明BddDegA。 -/
theorem boundedDegree_30 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (u : ℤˣ) :
    BddDegA g (u • P) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hP
  · simpa using boundedDegree_5 hP
/-- 逐步推得BddDegA。 -/
theorem boundedDegreeCard {g : ℕ} [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, BddDegA g (M i j)) : BddDegA (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  set n := Fintype.card τ
  have htermA : ∀ p : Equiv.Perm τ, BddDegA (n * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := fun p =>
    boundedDegree_30 (boundedDegreeMembership_3 Finset.univ _ fun i _ => hM (p i) i) _
  rw [Matrix.det_apply]
  obtain ⟨h1, h2⟩ := infLeHt Finset.univ _ fun p (_ : p ∈ Finset.univ) => htermA p
  refine ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)), h2.trans ?_⟩
  have hfactCore : n.factorial ≤ 2 ^ (n * n) := calc
    n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (n * n) := (pow_mul _ _ _).symm
  rw [Finset.card_univ, Fintype.card_perm]
  calc n.factorial * 2 ^ (n * g) ≤ 2 ^ (n * n) * 2 ^ (n * g) := Nat.mul_le_mul_right _ hfactCore
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add]; ring_nf
/-- 逐步推得BddDegA。 -/
theorem boundedDegree_24 {ρ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} {Q : MvPolynomial ρ ℤ}
    (φ : (ρ →₀ ℕ) → (σ →₀ ℕ)) (hφ : Function.Injective φ) (hc : ∀ b, Q.coeff b = P.coeff (φ b))
    (hd : ∀ b, b.degree ≤ (φ b).degree) (hP : BddDegA g P) : BddDegA g Q := by
  classical
  have hmem : ∀ b ∈ Q.support, φ b ∈ P.support := fun b hb => by
    rw [mem_support_iff, ← hc]; exact mem_support_iff.mp hb
  refine ⟨Finset.sup_le fun b hb => (hd b).trans ((le_totalDegree (hmem b hb)).trans hP.1), ?_⟩
  refine le_trans ?_ hP.2
  calc ∑ b ∈ Q.support, (Q.coeff b).natAbs = ∑ b ∈ Q.support, (P.coeff (φ b)).natAbs :=
        Finset.sum_congr rfl fun b _ => by rw [hc]
    _ = ∑ x ∈ Q.support.image φ, (P.coeff x).natAbs :=
        (Finset.sum_image (f := fun x => (P.coeff x).natAbs) fun _ _ _ _ h => hφ h).symm
    _ ≤ ∑ x ∈ P.support, (P.coeff x).natAbs :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmem)
/-- 化简后证明sumAlgEquiv恒等式。 -/
theorem sumAlgEquivEqMonomial (m : σ ⊕ τ →₀ ℕ) (c : ℤ) :
    sumAlgEquiv ℤ σ τ (monomial m c) = monomial (Finsupp.sumFinsuppAddEquivProdFinsupp m).1
      (monomial (Finsupp.sumFinsuppAddEquivProdFinsupp m).2 c) := by
  simp [sumAlgEquiv, monomial]
/-- 用归纳法证明系数恒等式。 -/
theorem sumAlgEquivEqCoeff (R : MvPolynomial (σ ⊕ τ) ℤ) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b = R.coeff (Finsupp.sumElim a b) := by
  induction R using MvPolynomial.induction_on' with
  | monomial m c =>
    classical
    have key : m = Finsupp.sumElim a b ↔ Finsupp.sumFinsuppAddEquivProdFinsupp m = (a, b) := by
      rw [← AddEquiv.eq_symm_apply]
      rfl
    rw [sumAlgEquivEqMonomial, coeff_monomial, coeff_monomial]
    simp only [key]
    generalize Finsupp.sumFinsuppAddEquivProdFinsupp m = x
    obtain ⟨p, q⟩ := x
    by_cases h1 : p = a <;> by_cases h2 : q = b <;> simp [h1, h2, coeff_monomial]
  | add p q hp hq => simp [hp, hq]
/-- 用外延性验证BddDegA。 -/
theorem boundedDegreeSumAlgEquiv {g : ℕ} {R : MvPolynomial (σ ⊕ τ) ℤ} (hR : BddDegA g R)
    (a : σ →₀ ℕ) :
    BddDegA g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
  refine boundedDegree_24 (Finsupp.sumElim a) (fun b b' h => ?_) (sumAlgEquivEqCoeff R a)
      (fun b => ?_) hR
  · ext i
    simpa using DFunLike.congr_fun h (Sum.inr i)
  · have hb : b = (Finsupp.sumElim a b).comapDomain Sum.inr Sum.inr_injective.injOn := by
      ext i; simp
    conv_lhs => rw [hb]
    exact Finsupp.degree_comapDomain_le_of_canonicallyOrderedAdd _
/-- 改写后证明PolyDegreeBound。 -/
theorem optionEquivLeftAux {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (hR : BddDegA g R) :
    PolyDegreeBound g (optionEquivLeft ℤ σ R) := by
  refine ⟨(natDegree_optionEquivLeft ℤ R).le.trans ((degreeOf_le_totalDegree R none).trans hR.1),
      fun k => ?_⟩
  refine boundedDegree_24 (fun d => d.optionElim k) (fun d d' h => ?_)
    (fun d => optionEquivLeft_coeff_coeff ℤ R k d) (fun d => ?_) hR
  · simpa using congrArg Finsupp.some h
  · have hd : d = (d.optionElim k).some := (Finsupp.some_optionElim k d).symm
    conv_lhs => rw [hd]
    exact Finsupp.degree_comapDomain_le_of_canonicallyOrderedAdd _
/-- 改写后证明和式恒等式。 -/
theorem rEqRange (R : MvPolynomial (Option σ) ℤ) :
    R = ∑ k ∈ Finset.range ((optionEquivLeft ℤ σ R).natDegree + 1),
      rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k := by
  conv_lhs => rw [← (optionEquivLeft ℤ σ).symm_apply_apply R]
  rw [optionEquivLeft_symm_apply, Polynomial.aevalTower, Polynomial.eval₂AlgHom_apply,
    Polynomial.eval₂_eq_sum_range]
  rfl
/-- 由整数约束推出BddDegA。 -/
theorem boundedDegree_16 {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : PolyDegreeBound g (optionEquivLeft ℤ σ R)) : BddDegA (2 * g + 1) R := by
  set q := optionEquivLeft ℤ σ R
  rw [rEqRange R]
  have htermA : ∀ k ∈ Finset.range (q.natDegree + 1),
      (rename some (q.coeff k) * X none ^ k).totalDegree ≤ 2 * g ∧
        supportCoeff (rename some (q.coeff k) * X none ^ k) ≤ 2 ^ g := fun k hk => by
    have hk' : k ≤ g := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hR.1
    have hq := boundedDegreeRename (hR.2 k) (some : σ → Option σ)
    refine ⟨(totalDegree_mul _ _).trans ?_, (supportCoeffBound_2 _ _).trans ?_⟩
    · rw [totalDegree_X_pow]
      have := hq.1
      omega
    · rw [X_pow_eq_monomial, supportCoeffLeNatAbs, Int.natAbs_one, mul_one]
      exact hq.2
  obtain ⟨h1, h2⟩ := infLeHt _ _ htermA
  refine ⟨h1.trans (Nat.le_succ _), h2.trans ?_⟩
  rw [Finset.card_range]
  calc (q.natDegree + 1) * 2 ^ g ≤ 2 ^ (g + 1) * 2 ^ g :=
        Nat.mul_le_mul_right _ ((Nat.succ_le_succ hR.1).trans Nat.lt_two_pow_self.le)
    _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf
end PolyBounds
end Arithmetic.V.EffectiveForm
end
end
end

/- P.M80674 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
namespace Arithmetic.V.EffectiveForm
variable {G G' : ℕ → ℕ}
namespace ValH
/-- 由整数约束推出和式的上界。 -/
theorem addBound_4 (h : ValH G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (h.2 b)
/-- 由整数约束推出大小关系。 -/
theorem valStrictBd2 (h : ValH G) (b : ℕ) : b < G b := by have := h.addBound_4 b; omega
/-- 用归纳法证明和式的上界。 -/
theorem addLeMax (h : ValH G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; have := h.valStrictBd2 (G^[i] b); omega
/-- 由le_add_right推出幂的上界。 -/
theorem bLePow (h : ValH G) (i b : ℕ) : b ≤ G^[i] b :=
  le_trans (Nat.le_add_right _ _) (h.addLeMax i b)
/-- 改写后证明幂的上界。 -/
theorem powLeSize (h : ValH G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤
    G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.bLePow k b'))
/-- 由hx.trans推出幂的上界。 -/
theorem up (h : ValH G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (h.powLeSize hij le_rfl)
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_33 (h : ValH G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (h.2 _)
/-- 由整数约束推出幂的上界。 -/
theorem derivle (h : ValH G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x ^ y ≤
    G^[i + 1] b :=
  h.powBoundAux_33 (by omega) (by omega)
/-- 由多项式不等式推出和式的上界。 -/
theorem addmem (h : ValH G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x + y ≤
    G^[i + 1] b :=
  le_trans (by nlinarith) (h.powBoundAux_33 (i := i) (b := b) (y := 2) le_rfl (by omega))
/-- 由trans推出x.factorial的上界。 -/
theorem factorialLeExp (h : ValH G) {i b x : ℕ} (hx : x ≤ G^[i] b) : x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (h.derivle hx hx)
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_7 (h : ValH G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := le_trans (by norm_num)
      (h.powBoundAux_33 (i := 0) (b := b) (x := 2) (y := 2) (by omega) (by omega))
  exact le_trans (by norm_num) (h.powBoundAux_33 (i := 1) (b := b) (x := 6) (y := 6) (by omega)
      (by omega))
/-- 由h.1.iterate推出ValH。 -/
theorem iterate (h : ValH G) {i : ℕ} (hi : 0 < i) : ValH G^[i] :=
  ⟨h.1.iterate i, fun b => (h.2 b).trans (h.powLeSize (i := 1) hi le_rfl)⟩
/-- 由h.powLeSize推出幂的上界。 -/
theorem powLeJump_2 (h : ValH G) {n b : ℕ} (hn : n ≤ G^[99] b) : G^[n] b ≤ jumpCore G b :=
  h.powLeSize hn le_rfl
/-- 由整数约束推出幂的上界。 -/
theorem powLeJump (h : ValH G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[99 ^ i] b ≤ jumpCore G b :=
  h.powLeJump_2 (h.up (h.derivle (le_trans (by norm_num) (h.powBoundAux_7 b))
    (le_trans (by omega) (h.powBoundAux_7 b))) (by norm_num))
/-- 由h.powLeJump推出jumpCore的上界。 -/
theorem xLeJump (h : ValH G) (b : ℕ) : G b ≤ jumpCore G b := h.powLeJump (i := 0) (by norm_num) b
/-- 由hb推出ValH。 -/
theorem jumpCore (h : ValH G) : ValH (jumpCore G) :=
  ⟨fun _ _ hb => h.powLeSize (h.powLeSize le_rfl hb) hb, fun b => (h.2 b).trans (h.xLeJump b)⟩
/-- 用归纳法证明ValH。 -/
theorem valuationCondEffectiveForm (h : ValH G) (i : ℕ) : ValH (EffectiveForm.jumpCore^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.jumpCore
/-- 用归纳法证明幂的上界。 -/
theorem jumpLeRoot (h : ValH G) (i j b : ℕ) : EffectiveForm.jumpCore^[i] G b ≤ EffectiveForm.jumpCore^[i + j] G b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((h.valuationCondEffectiveForm _).xLeJump b)
/-- 由h.powLeSize推出幂的上界。 -/
theorem degreeErrorLeDiscriminant (h : ValH G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[99 ^ i] b ≤ G^[99 ^ j] b :=
  h.powLeSize (Nat.pow_le_pow_right (by norm_num) hij) le_rfl
end ValH
/-- 由h.1.up推出G'的上界。 -/
theorem Lift.le (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b :=
  (h.1.up hx hi).trans (h.2 b)
/-- 改写后证明Lift。 -/
theorem ClosedCondDimCond.lift {i : ℕ} (h : ClosedCondDimCond (i + 1) G G') : Lift G G' :=
  ⟨h.1, fun b => (h.1.powLeJump (i := 1) (by norm_num) b).trans
    ((h.1.jumpLeRoot 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩
end Arithmetic.V.EffectiveForm
end
end

/- P.M79781 -/
/- 把消失阶和次数界编码成格运算规则。 -/
section
section
namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module MvPolynomial
/-- 汇集K、M等数据。 -/
structure Pair : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  hIntermediateFieldEqTop : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  n : ℕ
  evalEqPoly : Basis (Fin n) K (Derivation ℚ K K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (M + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  proper : ∃ j, aeval x (g j) ≠ 0
/-- 给出Field的实例。 -/
instance (obj : Pair) : Field obj.K := obj.field
/-- 给出CharZero的实例。 -/
instance (obj : Pair) : CharZero obj.K := obj.charZero
namespace Pair
variable (P : Pair)
/-- 逐点定义chartA。 -/
def chartA (b : Fin (P.M + 1)) : Subalgebra ℚ P.K :=
  Algebra.adjoin ℚ (Set.range fun i => P.x i / P.x b)
/-- 逐点定义matrixDet。 -/
noncomputable def matrixDet (u : Fin P.n → P.K) : P.K :=
  (Matrix.of fun i j => P.evalEqPoly j (u i) / u i).det
end Pair
end AbcStatement
end
end

/- P.M19936 -/
/- 把消失阶和次数界编码成格运算规则。 -/
section
section
namespace Arithmetic.V.BddDegA
open AbcStatement NumberField Height MvPolynomial Module
/-- 要求对数高度的上界。 -/
def NumberFieldPolyCond_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : Polynomial F) (α : F), p ≠ 0 → p.eval α = 0 →
    logHeight₁ α ≤ logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) + finrank ℚ F * Real.log 2
/-- 要求对数高度的上界。 -/
def NumberFieldLogHeightCond_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {n : ℕ} (y : Fin (n + 1) → F), y 0 = 1 →
    logHeight y ≤ ∑ i, logHeight₁ (y i)
end Arithmetic.V.BddDegA
end
end

/- P.M74411 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
noncomputable section
namespace Arithmetic.V
open NumberField Height Module AbcStatement
/-- 逐点定义logJacobian。 -/
def logJacobian {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (d : ι → Derivation ℚ K K) (u : ι → K) :
    K := (Matrix.of fun a i => d a (u i) / u i).det
/-- 汇集A、φ等数据。 -/
structure Specialization (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F
open Classical in
/-- 按条件分段定义val。 -/
def Specialization.val {K F : Type} [Field K] [Field F] (z : Specialization K F) (y : K) : F :=
  if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0
open Classical in
/-- 按条件分段定义placeSum。 -/
def placeSum {F B ι : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F)
    (a : InfinitePlace F → B)
    (b : FinitePlace F → B) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
/-- 汇集K、κ等数据。 -/
structure DifferentialFieldData : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  κ : IntermediateField ℚ K
  contractionAux : κ.FG
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0
/-- 给出Field的实例。 -/
instance (obj : DifferentialFieldData) : Field obj.K := obj.field
/-- 给出CharZero的实例。 -/
instance (obj : DifferentialFieldData) : CharZero obj.K := obj.charZero
/-- 要求所需的S存在。 -/
def MatFld (𝒟 : Set ℕ) : Prop := ∀ (X : DifferentialFieldData), 0 < X.s →
    ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, logJacobian X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ,
        ∃ e : ℕ,
      ∀ d ∈ 𝒟, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F],
          finrank ℚ F = d →
        ∀ (z : Specialization X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) → 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          (∀ y ∈ S, ht (z.val y) ≤ ρ * J) → (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
          δ * d * J ≤ placeSum (fun β => z.val (logJacobian X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧
              (∀ α, ht (H.coeff α) ≤ c * J) ∧
            MvPolynomial.eval (fun i => z.val (X.T i)) H = 0
end Arithmetic.V
end
end
end

/- P.M44987 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
noncomputable section
namespace Arithmetic.V.CosDist
open NumberField Module AbcStatement Filter Matrix
/-- 汇集L、val等数据。 -/
structure BoundedHeightField (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] :
    Type 1 where
  L : Type
  [field : Field L]
  [charZero : CharZero L]
  val : ∀ i, L → F i
  val_one : ∀ᶠ i in U, val i 1 = 1
  val_add : ∀ x y, ∀ᶠ i in U, val i (x + y) = val i x + val i y
  val_mul : ∀ x y, ∀ᶠ i in U, val i (x * y) = val i x * val i y
  bounded : ∀ x, ∃ C : ℝ, ∀ᶠ i in U, ht (val i x) ≤ C * J i
  complete : ∀ (a : ∀ i, F i) (C : ℝ), (∀ᶠ i in U, ht (a i) ≤ C * J i) → ∃ x, ∀ᶠ i in U,
      val i x = a i
/-- 给出Field的实例。 -/
instance {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)] (obj : BoundedHeightField U J F) : Field obj.L := obj.field
/-- 给出CharZero的实例。 -/
instance {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)] (obj : BoundedHeightField U J F) : CharZero obj.L := obj.charZero
/-- 要求ht的上界。 -/
def BoundedHeightField.CharZeroH {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)]
    (𝔸 : BoundedHeightField U J F) (x : 𝔸.L) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ i in U, ht (𝔸.val i x) ≤ ε * J i
/-- 逐点定义elimPadicNorm。 -/
def elimPadicNorm (w : Option Nat.Primes) (x : ℚ) : ℝ := w.elim |(x : ℝ)| fun q => (padicNorm q x : ℚ)
/-- 汇集U、J等数据。 -/
structure LimitFamily : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : BoundedHeightField U J fun _ => ℚ
  E : ℕ → Finset Nat.Primes
  η : ℝ
  mass : ∀ᶠ i in U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * J i
/-- 汇集K、ι等数据。 -/
structure DifferentialSubfield (𝒮 : LimitFamily) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  ι : K →+* 𝒮.𝔸.L
  κ : IntermediateField ℚ K
  mem_iff : ∀ x, x ∈ κ ↔ 𝒮.𝔸.CharZeroH (ι x)
  gEqInl : ∀ y, 𝒮.𝔸.CharZeroH y → ∃ x, ι x = y
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0
/-- 给出Field的实例。 -/
instance {𝒮 : LimitFamily} (obj : DifferentialSubfield 𝒮) : Field obj.K := obj.field
/-- 给出CharZero的实例。 -/
instance {𝒮 : LimitFamily} (obj : DifferentialSubfield 𝒮) : CharZero obj.K := obj.charZero
namespace DifferentialSubfield
variable {𝒮 : LimitFamily} (X : DifferentialSubfield 𝒮)
/-- 要求elimPadicNorm为一。 -/
def CharZero4 (i : ℕ) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ 𝒮.E i → elimPadicNorm w (𝒮.𝔸.val i (X.ι f)) = 1
/-- 逐点定义coeffEq_2。 -/
def coeffEq_2 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : X.K) : Fin r → 𝒮.𝔸.L :=
  fun a => X.ι (v a f / f)
/-- 用上确界定义matrixDet_6。 -/
def matrixDet_6 {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (i : ℕ)
    (w : Option Nat.Primes) : ℝ :=
  ⨆ f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.CharZero4 i w (f k)},
    elimPadicNorm w (𝒮.𝔸.val i (Matrix.of fun a k => m (f.1 k) a).det)
/-- 以求和定义intE。 -/
def intE {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) : ℝ :=
  limsup (fun i => (∑ᶠ w, Real.log (X.matrixDet_6 Φ m i w)) / 𝒮.J i) 𝒮.U
/-- 由X.intE构造intCoeff。 -/
def intCoeff {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.intE Φ (X.coeffEq_2 X.D) - X.intE Φ (X.coeffEq_2 v)
end DifferentialSubfield
/-- 要求Nonempty。 -/
def UltrafilterNumberFieldCond : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)], Tendsto J U atTop → Nonempty (BoundedHeightField U J F)
end Arithmetic.V.CosDist
end
end
end

/- P.M02031 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.V.MatrixLinearIndependentCond
open AbcStatement NumberField Height Real Module MvPolynomial
/-- 逐点定义specEq_3。 -/
def specEq_3 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p
/-- 汇集msLeVolume、algMapIff等数据。 -/
structure UniformlyEncardCond (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  msLeVolume : ℕ
  algMapIff : ℕ
  chartA : Fin msLeVolume → Fin (P.M + 1)
  s : Fin msLeVolume → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin msLeVolume → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  den_pos : 0 < den
  partition : ∀ b, ∑ t with chartA t = b, specEq_3 P b (r t * s t) = den
  c : Fin msLeVolume → Fin N → Fin algMapIff → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin msLeVolume → Fin algMapIff → Fin m → Fin P.n → P.K
  expand : ∀ t i, specEq_3 P (chartA t) (s t) * (f i / P.x (chartA t) ^ k) =
    ∑ a, specEq_3 P (chartA t) (c t i a) * ∏ l, P.matrixDet (u t a l)
  unit : ∀ t a l i, u t a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
    specEq_3 P (chartA t) (s t * P.g j ^ n) * u t a l i = specEq_3 P (chartA t) p ∧
    specEq_3 P (chartA t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = specEq_3 P (chartA t) p'
/-- 由log构造normFinrank。 -/
def normFinrank {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)
/-- 汇集ι、z等数据。 -/
structure BinGauss {K : Type} [Field K] (P : Pair) (F : MvPolynomial (Fin (P.n + 2)) K) where
  ι : K →+* P.K
  z : Fin (P.n + 2) → P.K
  z_zero : z 0 = 1
  e : Fin (P.M + 1) → Fin (P.n + 2)
  γ : Fin (P.M + 1) → K
  aevalIffSumAlgEquiv : e 0 = 0
  inlEqValueNonpos_2 : ∀ b, P.x b = ι (γ b) * z (e b)
  gEqInl : ∀ i, ∃ b, e b = i
  algebraMapMembership : ∀ b c, ι c ∈ P.chartA b
  empty : ∀ j, P.g j = 1
  specIdentity : ∀ (d : ℕ) (p : MvPolynomial (Fin (P.n + 2)) K), p.IsHomogeneous d →
      (eval₂ ι z p = 0 ↔ F ∣ p)
  dual : ∀ i j : Fin P.n, P.evalEqPoly j (z i.succ.castSucc) = if i = j then 1 else 0
end Arithmetic.V.MatrixLinearIndependentCond
end
end
end

/- P.M80816 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.V.CharZeroH
open NumberField Height Module AbcStatement MvPolynomial
/-- 汇集B、u等数据。 -/
structure Frames (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  valueNeZero_18 : ∀ β, P.matrixDet (u β) ≠ 0
/-- 给出Fintype的实例。 -/
instance {P : Pair} (obj : Frames P) : Fintype obj.B := obj.fintype
/-- 逐点定义evalIff。 -/
def evalIff (P : Pair) {F : Type} [Field F] [NumberField F] (z : Specialization P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F
/-- 要求aeval等条件同时成立。 -/
def AevalElimCond_2 {γ σ L : Type} [CommRing L] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ))
    (h : MvPolynomial (γ ⊕ σ) ℤ)
    (c : γ → L) (v : σ → L) : Prop :=
  (∀ f ∈ I, aeval (Sum.elim c v) f = 0) ∧ aeval (Sum.elim c v) h ≠ 0
/-- 要求AlgebraicIndependent。 -/
def CharZeroAlgebraicIndependent_2 {γ σ : Type} (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ)
    (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (c : γ → L) (v : σ → L), AevalElimCond_2 I h c v →
    ∀ T : Fin s → σ, ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (v ∘ T)
/-- 要求属于aeval。 -/
def DominatesCore {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0
namespace Frames
variable {P : Pair} (𝒰 : Frames P)
/-- 由Fin构造CardCarrier。 -/
abbrev CardCarrier : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B
/-- 逐点定义gen。 -/
def gen : 𝒰.CardCarrier → P.K := Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β =>
    P.matrixDet (𝒰.u β))
end Frames
end Arithmetic.V.CharZeroH
end
end
section
noncomputable section
namespace Arithmetic.V.CharZeroH
open NumberField Height Module AbcStatement
variable {F : Type} [Field F] [NumberField F]
/-- 用反证法证明属于Real.log。 -/
theorem infinitePlaceEqZero_3 (ψ : F) (hψ : ψ ≠ 0) (S : Finset (FinitePlace F))
    (hS : ∀ w : FinitePlace F, w ∉ S → w ψ = 1) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) + ∑ w ∈ S, Real.log (w ψ) = 0 := by
  have hvAux : ∀ v : InfinitePlace F, 0 < v ψ := fun v => v.1.pos hψ
  have hw : ∀ w : FinitePlace F, 0 < w ψ := fun w => w.1.pos hψ
  have hfin : ∏ᶠ w : FinitePlace F, w ψ = ∏ w ∈ S, w ψ := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw'
    by_contra h
    exact hw' (hS w h)
  have hprodA := NumberField.prod_abs_eq_one hψ
  rw [hfin] at hprodA
  have h := congrArg Real.log hprodA
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hvAux v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (hvAux v) _).ne'
end Arithmetic.V.CharZeroH
end
end
end

/- P.M36356 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.V.CosDist.ZModPointsCond
open Module AbcStatement Filter
/-- 按条件分段定义mvPIffEval。 -/
def mvPIffEval {𝒮 : LimitFamily} (X : DifferentialSubfield 𝒮) {κ : Type} (Φ : Finset X.K) (m : X.K → κ → 𝒮.𝔸.L) (i : ℕ)
    (w : Option Nat.Primes) :
    Φ → κ → ℚ := fun f a => by classical exact if X.CharZero4 i w f then 𝒮.𝔸.val i (m f a) else 0
/-- 逐点定义surjIffVal。 -/
def surjIffVal (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime :=
      ⟨q.2⟩; Rat.AbsoluteValue.padic q
end Arithmetic.V.CosDist.ZModPointsCond
end
end
end

/- P.M65388 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
namespace IsWeightedHomogeneousLogHeight
open NumberField Height MvPolynomial Module
/-- 要求Pi.single等条件同时成立。 -/
def MatDer {ι B : Type} [DecidableEq B] (β : ι → B) (n : ℕ) (G : MvPolynomial ι ℤ) : Prop :=
  (∃ k : B → ℕ, G.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) ∧ G.totalDegree ≤ n ∧
    ∀ α, (G.coeff α).natAbs ≤ n
/-- 逐点定义logHeightAux。 -/
noncomputable def logHeightAux {ι B F : Type} [Field F] [NumberField F] (β : ι → B) (x : ι → F)
    (b : B) : ℝ :=
  logHeight fun l : {l // β l = b} => x l
end IsWeightedHomogeneousLogHeight
end
end

/- P.M00680 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.V.valAuxL
open IsWeightedHomogeneousLogHeight AbcStatement NumberField Height MvPolynomial Module
/-- 汇集σ、ν等数据。 -/
structure CoordinateSystem : Type 1 where
  σ : Type
  ν : Type
  B : Type
  [leadAux_10 : Fintype σ]
  [leadAux_12 : DecidableEq σ]
  [leadAux_11 : Fintype ν]
  [leadAux_15 : DecidableEq ν]
  [leadAux_13 : Fintype B]
  [leadAux_14 : DecidableEq B]
  β : σ ⊕ ν → B
  ρ : ν → MvPolynomial (σ ⊕ ν) ℤ
  homogeneous : ∀ i, ∃ k : B → ℕ, (ρ i).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k
/-- 给出Fintype的实例。 -/
instance (obj : CoordinateSystem) : Fintype obj.σ := obj.leadAux_10
/-- 给出DecidableEq的实例。 -/
instance (obj : CoordinateSystem) : DecidableEq obj.σ := obj.leadAux_12
/-- 给出Fintype的实例。 -/
instance (obj : CoordinateSystem) : Fintype obj.ν := obj.leadAux_11
/-- 给出DecidableEq的实例。 -/
instance (obj : CoordinateSystem) : DecidableEq obj.ν := obj.leadAux_15
/-- 给出Fintype的实例。 -/
instance (obj : CoordinateSystem) : Fintype obj.B := obj.leadAux_13
/-- 给出DecidableEq的实例。 -/
instance (obj : CoordinateSystem) : DecidableEq obj.B := obj.leadAux_14
namespace CoordinateSystem
variable (S : CoordinateSystem)
/-- 由比值定义LeadInlCarrier。 -/
abbrev LeadInlCarrier (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}
/-- 汇集P、X等数据。 -/
structure BinGauss (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  leadEqSubmatrix : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  inlEqValueNonpos_2 : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.LeadInlCarrier lead
  dual : ∀ j s, P.evalEqPoly j (X (.inl s)) = if (free j).1 = s then 1 else 0
/-- 组合各分量定义gen。 -/
def BinGauss.gen {S : CoordinateSystem} {lead : S.B → S.σ} (M : S.BinGauss lead) (l : S.σ ⊕ S.ν) :
    Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩
end CoordinateSystem
open CoordinateSystem
end Arithmetic.V.valAuxL
end
end
end

/- P.M77818 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
noncomputable section
namespace Arithmetic.MvPDen
open NumberField Height MvPolynomial Module
section
variable {F : Type} [Field F]
open Classical in
/-- 按条件分段定义finitePlaceLog。 -/
def finitePlaceLog [NumberField F] {ι B : Type} (β : ι → B) (Λ : Set ι) (x : ι → F) : ℝ :=
  ∑ᶠ w : FinitePlace F, if ∃ l ∈ Λ, ∃ l', β l' = β l ∧ w (x l) < w (x l') then
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0
/-- 逐点定义coeffHeightCore。 -/
def coeffHeightCore [NumberField F] {ι τ : Type} (f : ι → MvPolynomial τ F) : ℝ :=
  logHeight fun p : Σ i, (f i).support => (f p.1).coeff p.2
/-- 要求和式为零。 -/
def EqnH {ι τ L : Type} [Fintype τ] [Field L] [Algebra F L] (ρ : ι → MvPolynomial τ F)
    (x y : τ → L) : Prop :=
  ∀ i, ∑ l, y l * aeval x (pderiv l (ρ i)) = 0
open Classical in
/-- 汇集m、W等数据。 -/
structure MvPolyPosHomogeneousTrueData (F : Type) [Field F] {τ : Type} (Λ : Set τ) where
  m : ℕ
  W : ℕ
  k : ℕ
  N : ℕ
  σ : Fin N × τ → MvPolynomial (τ ⊕ τ) F
  pos : 0 < m
  homogeneous : ∀ p, (σ p).IsWeightedHomogeneous
    (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun l => (if l ∈ Λ then 0 else 1, 1)) (W, m)
open Classical in
/-- 按条件分段定义valueAux。 -/
def MvPolyPosHomogeneousTrueData.valueAux {τ L : Type} {Λ : Set τ} (s : MvPolyPosHomogeneousTrueData F Λ) [Field L] [Algebra F L]
    (a : Fin s.N) (b : τ)
    (x y : τ → L) : L := aeval (Sum.elim x fun l => if l ∈ Λ then y l / x l else y l) (s.σ (a, b))
/-- 汇集glue、polyAux_2等数据。 -/
structure MvPolyPosHomogeneousTrueData.MvPolyGlueEqnCondTrueData {ι τ : Type} [Fintype τ] {Λ : Set τ} (s : MvPolyPosHomogeneousTrueData F Λ)
    (ρ : ι → MvPolynomial τ F) (z : τ → F) : Prop where
  glue : ∀ y, EqnH ρ z y → ∀ a b c, z c ^ (s.W + s.k) * s.valueAux a b z y =
      z b ^ (s.W + s.k) * s.valueAux a c z y
  polyAux_2 : ∀ y, EqnH ρ z y → ∀ a b (t : F), s.valueAux a b z (y + t • z) = s.valueAux a b z y
  free : ∀ y : τ → AlgebraicClosure F, EqnH ρ (algebraMap F _ ∘ z) y →
    (∀ a b, s.valueAux a b (algebraMap F _ ∘ z) y = 0) → ∃ t : AlgebraicClosure F, y =
        t • (algebraMap F _ ∘ z)
/-- 要求所需的c存在。 -/
def AlgebraicClosureAevalCond (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) : Prop :=
  ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 → aeval P G = 0 → ∃ c, aeval P (pderiv c G) ≠ 0 ∧
      (c ∈ Λ → P c ≠ 0)
end
/-- 要求rangeNonunits等条件至少一项成立。 -/
def NumberFieldMvPolyCond_20 (rangeNonunits : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ)
      (ρ : ι → MvPolynomial τ F)
    (s : MvPolyPosHomogeneousTrueData F Λ) (z : τ → F), finrank ℚ F ∈ 𝒟 → rangeNonunits ∨ Λ = ∅ → Fintype.card ι ≤ n →
        Fintype.card τ ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → s.m ≤ n → s.W ≤ n → s.k ≤ n →
    (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) → s.MvPolyGlueEqnCondTrueData ρ z →
      (s.k / s.m - 1 / (n + 1) : ℝ) * logHeight z ≤ finitePlaceLog (fun _ => ()) Λ z +
        A n * (coeffHeightCore ρ + coeffHeightCore s.σ + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)
/-- 要求rangeNonunits等条件至少一项成立。 -/
def NumberFieldMvPolyCond_18 (rangeNonunits : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F)
      (z : Fin 3 → F),
    finrank ℚ F ∈ 𝒟 → rangeNonunits ∨ Λ = ∅ → N ≤ n → G.IsHomogeneous N → AlgebraicClosureAevalCond Λ G →
        (∀ l ∈ Λ, z l ≠ 0) → eval z G = 0 →
      (N - 3 + Λ.card - 1 / (n + 1) : ℝ) * logHeight z ≤
          finitePlaceLog (fun _ => ()) (Λ : Set (Fin 3)) z +
        A n * (coeffHeightCore (fun _ : Unit => G) + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)
end Arithmetic.MvPDen
end
namespace Arithmetic.MvPDen
/-- 取matEqPlace为n + (e n + 1) ^ (e n + 1)。 -/
def matEqPlace (e : ℕ → ℕ) (n : ℕ) : ℕ := n + (e n + 1) ^ (e n + 1)
/-- 取mvPolyAux_105为(matEqPlace e)^[j] n。 -/
def mvPolyAux_105 (e : ℕ → ℕ) (n j : ℕ) : ℕ := (matEqPlace e)^[j] n
/-- 逐点定义rangeSup_4。 -/
def rangeSup_4 (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun j => B (mvPolyAux_105 e n j) d
/-- 取factorialMvPoly为(n + 2) ^ (2 * (n + 2) ^ 2)。 -/
def factorialMvPoly (n : ℕ) : ℕ := (n + 2) ^ (2 * (n + 2) ^ 2)
/-- 用幂运算定义factorialMvPoly_2。 -/
def factorialMvPoly_2 (n : ℕ) : ℕ := (n + 3) * (n + 4) ^ (n + 3) + n + 4
/-- 取factorialAux_4为q * m ^ 2 ^ q + 1。 -/
def factorialAux_4 (q m : ℕ) : ℕ := q * m ^ 2 ^ q + 1
/-- 用幂运算定义factorialMvPoly_4。 -/
def factorialMvPoly_4 (q m : ℕ) : ℕ := (factorialAux_4 q m + 1) ^ (2 * q)
/-- 用幂运算定义val5。 -/
def val5 (e : ℕ → ℕ) (n : ℕ) : ℕ :=
  (n + 1) * factorialMvPoly (mvPolyAux_105 e (factorialMvPoly_2 n) (factorialMvPoly_2 n)) + factorialMvPoly_2 n + 1 + 8 *
      (n + 1) ^ 3 +
    factorialMvPoly_4 3 (n + 2) * (n + 1)
/-- 由rangeSup_4构造lift。 -/
def lift (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ := rangeSup_4 e B (factorialMvPoly_2 n) d
end Arithmetic.MvPDen
noncomputable section
namespace Arithmetic.MvPDen
open NumberField Height MvPolynomial Module IsWeightedHomogeneousLogHeight
open Classical in
/-- 按条件分段定义matrixAux_80。 -/
def matrixAux_80 {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] (Λ : Set ι) (x : ι → F)
    (v : σ → ι → F)
    (I J : σ → ι) : F := (Matrix.of fun s t => v s (I t)).det * ∏ t,
        if I t ∈ Λ then x (J t) / x (I t) else 1
/-- 要求rangeNonunits等条件至少一项成立。 -/
def MvPolyCardCond_21 (rangeNonunits : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (σ ν L : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype L]
      [DecidableEq L]
    (β : σ ⊕ ν → L) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (Λ : Set (σ ⊕ ν)), rangeNonunits ∨ Λ = ∅ →
        Fintype.card (σ ⊕ ν) ≤ n →
    (∀ i, MatDer β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), finrank ℚ F ∈ 𝒟 →
      (∀ l ∈ Λ, x l ≠ 0) → (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) →
          (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ MatDer (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun p : {p : (σ → σ ⊕ ν) × (σ → σ ⊕ ν) // β ∘ p.1 = β ∘ .inl ∧ β ∘ p.2 =
            β ∘ .inl} =>
          matrixAux_80 Λ x v p.1.1 p.1.2) ≤
          ∑ s, logHeightAux β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b,
              logHeightAux β x b + finitePlaceLog β Λ x +
            B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)
section State
variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]
end State
end Arithmetic.MvPDen
end
end

/- P.M19430 -/
/- 为消元与特化选取一致的次数界。 -/
section
section
namespace Arithmetic.V.BddDegA
open Height MvPolynomial NumberField Module
section Integer
variable {σ : Type*}
/-- 用归纳法证明大小关系。 -/
theorem succAddLeLe {F : Type*} [Field F] (v : AbsoluteValue F ℝ) (n : ℤ) :
    v (n : F) ≤ |(n : ℝ)| := by
  have hnatCore : ∀ m : ℕ, v (m : F) ≤ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      calc v ((m : F) + 1) ≤ v (m : F) + v 1 := v.add_le _ _
        _ ≤ m + 1 := by rw [map_one]; linarith
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hnatCore m
  · simpa using hnatCore m
end Integer
section Homogenize
variable {ι : Type*}
/-- 以求和定义mvPolyAux_150。 -/
noncomputable def mvPolyAux_150 (D : ℕ) (b : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ s ∈ b.support, monomial (Finsupp.single none (D - s.degree)) (b.coeff s) * rename some
      (monomial s 1)
/-- 由定义得mvPolyAux_150。 -/
theorem mvPolyHomog_4 {D : ℕ} {b : MvPolynomial ι ℤ}
    (hb : ∀ s ∈ b.support, s.degree ≤ D) : (mvPolyAux_150 D b).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  have hs' : s.degree ≤ D := hb s hs
  have h := (isHomogeneous_monomial (b.coeff s) (Finsupp.degree_single none (D - s.degree))).mul
    ((isHomogeneous_monomial (1 : ℤ) (rfl : s.degree = s.degree)).rename_isHomogeneous (f := some))
  rwa [Nat.sub_add_cancel hs'] at h
/-- 改写后证明eval₂恒等式。 -/
theorem evalEq_43 {F : Type*} [CommRing F] (f : ℤ →+* F) (D : ℕ) (b : MvPolynomial ι ℤ)
    (r : ι → F) : eval₂ f (fun o : Option ι => o.elim 1 r) (mvPolyAux_150 D b) =
        eval₂ f r b := by
  conv_rhs => rw [b.as_sum]
  simp only [mvPolyAux_150, eval₂_sum, eval₂_mul, eval₂_rename, eval₂_monomial]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.prod_single_index (by simp)]
  simp
end Homogenize
section primeAlgebraicNumbers
variable {F : Type*} [Field F]
/-- 逐步推得系数的上界。 -/
theorem castRingHomLeSupport {σ : Type*} (v : AbsoluteValue F ℝ) (q : MvPolynomial σ ℤ) :
    ((map (Int.castRingHom F) q).coeff.sum fun _ c => v c) ≤
        ∑ s ∈ q.support, |(q.coeff s : ℝ)| := by
  calc ((map (Int.castRingHom F) q).coeff.sum fun _ c => v c)
      = ∑ s ∈ (map (Int.castRingHom F) q).support, v ((map (Int.castRingHom F) q).coeff s) := rfl
    _ ≤ ∑ s ∈ q.support, v ((map (Int.castRingHom F) q).coeff s) :=
      Finset.sum_le_sum_of_subset_of_nonneg (support_map_subset _ _) fun _ _ _ => v.nonneg _
    _ ≤ ∑ s ∈ q.support, |(q.coeff s : ℝ)| := Finset.sum_le_sum fun s _ => by
      simpa [coeff_map] using succAddLeLe v (q.coeff s)
/-- 分情形证明乘积至多为一。 -/
theorem prodLeOne {α : Type*} {f : α → ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    ∏ᶠ x, f x ≤ 1 := by
  by_cases hf : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod f hf]
    exact Finset.prod_le_one₀ (fun x _ => h0 x) fun x _ => h1 x
  · rw [finprod_of_infinite_mulSupport hf]
variable [NumberField F]
/-- 由线性关系推出max的上界。 -/
theorem maxLeFinrank {κ σ : Type*} (h : κ → MvPolynomial σ ℤ) {A : ℝ} (hA : 1 ≤ A)
    (hsum : ∀ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)| ≤ A) :
    max (mulHeightBound fun j => map (Int.castRingHom F) (h j)) 1 ≤ A ^ finrank ℚ F := by
  refine max_le ?_ (one_le_pow₀ hA)
  rw [mulHeightBound_eq, prod_archAbsVal_eq]
  have houseNonneg : ∀ (v : AbsoluteValue F ℝ) j,
      0 ≤ (map (Int.castRingHom F) (h j)).coeff.sum fun _ c => v c :=
    fun v j => Finsupp.sum_nonneg fun _ _ => v.nonneg _
  refine (mul_le_mul ?_ ?_ (finprod_nonneg fun v => Real.iSup_nonneg fun j => le_max_of_le_right
    zero_le_one) (pow_nonneg (by linarith) _)).trans_eq (mul_one _)
  · rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (Real.iSup_nonneg fun j => houseNonneg _ j) _)
      fun v _ => pow_le_pow_left₀ (Real.iSup_nonneg fun j => houseNonneg _ j) ?_ _
    exact Real.iSup_le (fun j => (castRingHomLeSupport _ _).trans (hsum j)) (by linarith)
  · refine prodLeOne (fun v => Real.iSup_nonneg fun j =>
        le_max_of_le_right zero_le_one)
      fun v => Real.iSup_le (fun j => max_le (Real.iSup_le (fun s => ?_) zero_le_one) le_rfl)
          zero_le_one
    rw [coeff_map, eq_intCast]
    exact IsNonarchimedean.apply_intCast_le_one (by simp) (by simp) (fun a => by simp)
      (AdmissibleAbsValues.isNonarchimedean _ v.2)
end primeAlgebraicNumbers
end Arithmetic.V.BddDegA
end
section
namespace Arithmetic.V.BddDegA
open Height
variable {K : Type*} [Field K]
/-- 改写后证明乘积恒等式。 -/
theorem prodEqSingleEq {n : ℕ} (y : Fin n → K) (i : Fin n) :
    ∏ a, (![y a, 1] : Fin 2 → K) (if a = i then 0 else 1) = y i := by
  rw [Finset.prod_eq_single i (fun a _ ha => by simp [ha]) (by simp)]
  simp
/-- 逐点验证对数高度的上界。 -/
theorem heightBound_2 [AdmissibleAbsValues K] {n : ℕ} (y : Fin n → K) :
    logHeight y ≤ ∑ i, logHeight₁ (y i) := by
  have hx : ∀ a : Fin n, (![y a, 1] : Fin 2 → K) ≠ 0 := fun a h => by
    simpa using congrFun h 1
  have hy : y = (fun I : Fin n → Fin 2 => ∏ a, (![y a, 1] : Fin 2 → K) (I a)) ∘
      fun i a => if a = i then 0 else 1 := by
    funext i
    exact (prodEqSingleEq y i).symm
  calc logHeight y
      = logHeight ((fun I : Fin n → Fin 2 => ∏ a, (![y a, 1] : Fin 2 → K) (I a)) ∘
          fun i a => if a = i then 0 else 1) := by rw [← hy]
    _ ≤ logHeight (fun I : Fin n → Fin 2 => ∏ a, (![y a, 1] : Fin 2 → K) (I a)) :=
        logHeight_comp_le _ _
    _ = ∑ a, logHeight (![y a, 1] : Fin 2 → K) := logHeight_fun_prod_eq hx
    _ = ∑ i, logHeight₁ (y i) := by simp [logHeight₁_eq_logHeight]
/-- 由heightBound_2推出该结论。 -/
theorem heightBound_6 : NumberFieldLogHeightCond_8 := fun _ _ _ _ y _ => heightBound_2 y
end Arithmetic.V.BddDegA
end
section
namespace Arithmetic.V.BddDegA
open Height Finset Module
section PlaceA
variable {K : Type*} [Field K]
/-- 化简后证明上确界至少为一。 -/
theorem oneLeAdd_2 (v : AbsoluteValue K ℝ) {N : ℕ} {c : ℕ → K} (hc : c N = 1) :
    1 ≤ ⨆ i : Fin (N + 1), v (c i) := by
  have h := le_ciSup (Finite.bddAbove_range fun i : Fin (N + 1) => v (c i)) (Fin.last N)
  simpa [hc] using h
/-- 由整数约束推出上确界的上界。 -/
theorem addBound_232 (v : AbsoluteValue K ℝ) {N : ℕ} (c : ℕ → K) {i : ℕ} (hi : i ≤ N) :
    v (c i) ≤ ⨆ j : Fin (N + 1), v (c j) :=
  le_ciSup (f := fun j : Fin (N + 1) => v (c j)) (Finite.bddAbove_range _) ⟨i, by omega⟩
/-- 改写后证明幂恒等式。 -/
theorem powEqRange_3 {N : ℕ} {c : ℕ → K} (hc : c N = 1) {α : K}
    (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) : α ^ N = -∑ i ∈ range N, c i * α ^ i := by
  rw [sum_range_succ, hc, one_mul] at h
  linear_combination h
/-- 用反证法证明max的上界。 -/
theorem maxLeAdd_3 (v : AbsoluteValue K ℝ) {N : ℕ} {c : ℕ → K} (hc : c N = 1) {α : K}
    (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) :
    max (v α) 1 ≤ 2 * ⨆ i : Fin (N + 1), v (c i) := by
  have hM := oneLeAdd_2 v hc
  set M := ⨆ i : Fin (N + 1), v (c i)
  rcases le_or_gt (v α) 1 with hr | hr
  · rw [max_eq_right hr]
    linarith
  rw [max_eq_left hr.le]
  set r := v α
  have hbound : r ^ N ≤ M * ∑ i ∈ range N, r ^ i :=
    calc r ^ N = v (α ^ N) := (v.map_pow α N).symm
      _ = v (∑ i ∈ range N, c i * α ^ i) := by rw [powEqRange_3 hc h, v.map_neg]
      _ ≤ ∑ i ∈ range N, v (c i * α ^ i) := v.sum_le _ _
      _ = ∑ i ∈ range N, v (c i) * r ^ i := sum_congr rfl fun i _ => by rw [v.map_mul, v.map_pow]
      _ ≤ ∑ i ∈ range N, M * r ^ i := sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_right (addBound_232 v c (by simp at hi; omega)) (by positivity)
      _ = M * ∑ i ∈ range N, r ^ i := (mul_sum _ _ _).symm
  have hrN : 0 < r ^ N := pow_pos (by linarith) N
  have hgeom : r ^ N * (r - 1) ≤ M * (r ^ N - 1) :=
    calc r ^ N * (r - 1) ≤ (M * ∑ i ∈ range N, r ^ i) * (r - 1) :=
          mul_le_mul_of_nonneg_right hbound (by linarith)
      _ = M * (r ^ N - 1) := by rw [mul_assoc, geom_sum_mul]
  have hlt : r - 1 < M := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hrN.le
    linarith
  linarith
/-- 由多项式不等式推出max的上界。 -/
theorem maxLeAdd_2 (v : AbsoluteValue K ℝ) (hvAux : IsNonarchimedean v)
    {N : ℕ} {c : ℕ → K} (hc : c N = 1) {α : K} (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) :
    max (v α) 1 ≤ ⨆ i : Fin (N + 1), v (c i) := by
  have hM := oneLeAdd_2 v hc
  set M := ⨆ i : Fin (N + 1), v (c i)
  rcases le_or_gt (v α) 1 with hr | hr
  · rw [max_eq_right hr]
    exact hM
  rw [max_eq_left hr.le]
  have oneLeExpExp := powEqRange_3 hc h
  set r := v α
  rcases N with _ | N
  · simp at oneLeExpExp
  obtain ⟨i, hi, hle⟩ :=
    hvAux.finset_image_add_of_nonempty (fun i => c i * α ^ i) (s := range (N + 1)) ⟨0, by simp⟩
  have hi' : i ≤ N := by simp at hi; omega
  have hbound : r ^ (N + 1) ≤ M * r ^ N :=
    calc r ^ (N + 1) = v (α ^ (N + 1)) := (v.map_pow α _).symm
      _ = v (∑ i ∈ range (N + 1), c i * α ^ i) := by rw [oneLeExpExp, v.map_neg]
      _ ≤ v (c i * α ^ i) := hle
      _ = v (c i) * r ^ i := by rw [v.map_mul, v.map_pow]
      _ ≤ M * r ^ N := mul_le_mul (addBound_232 v c (by omega))
          (pow_le_pow_right₀ hr.le hi') (by positivity) (by linarith)
  have hrN : 0 < r ^ N := pow_pos (by linarith) N
  rw [pow_succ] at hbound
  nlinarith
end PlaceA
section primeAlgebraicNumbers
variable {K : Type*} [Field K] [AdmissibleAbsValues K]
/-- 化简后证明HasFiniteMulSupport。 -/
theorem hasFiniteMulSupportAdmissibleAbs_2 (x : K) :
    Function.HasFiniteMulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
      max ((v : AbsoluteValue K ℝ) x) 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  · exact (AdmissibleAbsValues.hasFiniteMulSupport hx).comp (g := fun t : ℝ => max t 1) (by simp)
/-- 逐点验证HasFiniteMulSupport。 -/
theorem hasFiniteMulSupportAdmissibleAbs {N : ℕ} {c : ℕ → K} (hc : c N = 1) :
    Function.HasFiniteMulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
      ⨆ i : Fin (N + 1), (v : AbsoluteValue K ℝ) (c i) := by
  have heq : (fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
      ⨆ i : Fin (N + 1), (v : AbsoluteValue K ℝ) (c i)) =
      fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
        ⨆ i : Fin (N + 1), max ((v : AbsoluteValue K ℝ) (c i)) 1 := by
    funext v
    have h1 := oneLeAdd_2 (v : AbsoluteValue K ℝ) hc
    exact le_antisymm (ciSup_mono (Finite.bddAbove_range _) fun i => le_max_left _ _)
      (ciSup_le fun i => max_le (addBound_232 (v : AbsoluteValue K ℝ) c i.is_le) h1)
  rw [heq]
  exact Function.HasFiniteMulSupport.iSup fun i => hasFiniteMulSupportAdmissibleAbs_2 (c i)
/-- 逐步推得mulHeight₁的上界。 -/
theorem mulHeightLeTotalWeight_2 {N : ℕ} {c : ℕ → K} (hc : c N = 1) {α : K}
    (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) :
    mulHeight₁ α ≤ 2 ^ totalWeight K * mulHeight (fun e : Fin (N + 1) => c e) := by
  have hb : (fun e : Fin (N + 1) => c e) ≠ 0 := fun h0 => by
    have := congrFun h0 (Fin.last N)
    simp [hc] at this
  rw [mulHeight₁_eq, mulHeight_eq hb]
  have hnn : ∀ v : AbsoluteValue K ℝ, 0 ≤ ⨆ i : Fin (N + 1), v (c i) := fun v =>
    zero_le_one.trans (oneLeAdd_2 v hc)
  have hExpBound_8 : (Multiset.map (fun v : AbsoluteValue K ℝ => max (v α) 1)
      AdmissibleAbsValues.archAbsVal).prod ≤ 2 ^ totalWeight K *
      (Multiset.map (fun v : AbsoluteValue K ℝ => ⨆ i : Fin (N + 1), v (c i))
        AdmissibleAbsValues.archAbsVal).prod :=
    calc _ ≤ (Multiset.map (fun v : AbsoluteValue K ℝ => 2 * ⨆ i : Fin (N + 1), v (c i))
          AdmissibleAbsValues.archAbsVal).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => zero_le_one.trans (le_max_right _ _))
            (fun v _ => maxLeAdd_3 v hc h)
      _ = _ := by
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
          rfl
  have hnon : ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), max ((v : AbsoluteValue K ℝ) α) 1 ≤
      ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i : Fin (N + 1),
          (v : AbsoluteValue K ℝ) (c i) :=
    finprod_le_finprod₀ (hasFiniteMulSupportAdmissibleAbs_2 α)
      (fun v => zero_le_one.trans (le_max_right _ _)) (hasFiniteMulSupportAdmissibleAbs hc)
      (fun v => maxLeAdd_2 _
        (AdmissibleAbsValues.isNonarchimedean _ v.2) hc h)
  have hprodA : 0 ≤ (Multiset.map (fun v : AbsoluteValue K ℝ => ⨆ i : Fin (N + 1), v (c i))
      AdmissibleAbsValues.archAbsVal).prod :=
    Multiset.prod_nonneg fun x hx => by
      obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hx
      exact hnn v
  calc _ ≤ (2 ^ totalWeight K * (Multiset.map
        (fun v : AbsoluteValue K ℝ => ⨆ i : Fin (N + 1), v (c i))
          AdmissibleAbsValues.archAbsVal).prod) *
        ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i : Fin (N + 1),
            (v : AbsoluteValue K ℝ) (c i) :=
        mul_le_mul hExpBound_8 hnon (finprod_nonneg fun v => zero_le_one.trans (le_max_right _ _))
          (mul_nonneg (by positivity) hprodA)
    _ = _ := mul_assoc _ _ _
end primeAlgebraicNumbers
/-- 由线性关系推出对数高度的上界。 -/
theorem logHeightLeTotalWeight {F : Type*} [Field F] [NumberField F] {N : ℕ} {c : ℕ → F}
    (hc : c N = 1) {α : F} (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) :
    logHeight₁ α ≤ logHeight (fun e : Fin (N + 1) => c e) + finrank ℚ F * Real.log 2 := by
  have key := mulHeightLeTotalWeight_2 hc h
  rw [NumberField.totalWeight_eq_finrank] at key
  have h1 := one_le_mulHeight₁ α
  have h2 : (0 : ℝ) < 2 ^ finrank ℚ F := by positivity
  have hpos : 0 < mulHeight (fun e : Fin (N + 1) => c e) :=
    pos_of_mul_pos_right (by linarith) h2.le
  rw [logHeight₁_eq_log_mulHeight₁, logHeight_eq_log_mulHeight]
  calc Real.log (mulHeight₁ α) ≤ Real.log
        (2 ^ finrank ℚ F * mulHeight (fun e : Fin (N + 1) => c e)) :=
        Real.log_le_log (by linarith) key
    _ = _ := by
        rw [Real.log_mul h2.ne' hpos.ne', Real.log_pow]
        ring
/-- 逐点验证该结论。 -/
theorem leadingCoeffPoly : NumberFieldPolyCond_5 := by
  intro F _ _ p α hp htRank
  have ha : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  set c : ℕ → F := fun i => p.leadingCoeff⁻¹ * p.coeff i
  have hc : c p.natDegree = 1 := by
    simp only [c, Polynomial.coeff_natDegree]
    exact inv_mul_cancel₀ ha
  have hsum : ∑ i ∈ range (p.natDegree + 1), c i * α ^ i = 0 := by
    have : ∑ i ∈ range (p.natDegree + 1), c i * α ^ i =
        p.leadingCoeff⁻¹ * ∑ i ∈ range (p.natDegree + 1), p.coeff i * α ^ i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by simp only [c, mul_assoc]
    rw [this, ← Polynomial.eval_eq_sum_range, htRank, mul_zero]
  have hsmulA : (p.leadingCoeff⁻¹ • fun e : Fin (p.natDegree + 1) => p.coeff e) =
      fun e : Fin (p.natDegree + 1) => c e := by
    funext e
    simp [c, smul_eq_mul]
  rw [← logHeight_smul_eq_logHeight _ (inv_ne_zero ha), hsmulA]
  exact logHeightLeTotalWeight hc hsum
end Arithmetic.V.BddDegA
end
end

/- P.M05325 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
noncomputable section
namespace Arithmetic.MvPDen
open IsWeightedHomogeneousLogHeight AbcStatement NumberField Height MvPolynomial Module V V.valAuxL
/-- 要求rangeNonunits等条件同时成立。 -/
def ExplicitInequalitiesCore : Prop := ∀ rangeNonunits 𝒟 e B C, MvPolyCardCond_21 rangeNonunits 𝒟 e B C →
  NumberFieldMvPolyCond_20 rangeNonunits 𝒟 (val5 e) (lift e B) (lift e C) ∧
      NumberFieldMvPolyCond_18 rangeNonunits 𝒟 (val5 e) (lift e B) (lift e C)
end Arithmetic.MvPDen
end
end

/- P.M30413 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam.AevalEqBindAlgHomC
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreCondCond Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 逐点定义finsuppWeight_4。 -/
def finsuppWeight_4 (p m : ℕ) {κ : Type} (a : ProjH fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : inrE fun _ : κ => m + 1 => depAux_2 p m v.1.2) a
/-- 逐点定义sumElimAux。 -/
def sumElimAux (p m : ℕ) {μ ν : Type} (a : ProjH fun _ : μ ⊕ ν => m + 1) : ℕ :=
  Finsupp.weight
    (fun v : inrE fun _ : μ ⊕ ν => m + 1 => Sum.elim (fun _ => 0) (fun _ => p ^ v.1.2) v.1.1) a
/-- 组合各分量定义idealAux_9。 -/
def idealAux_9 (p m : ℕ) (μ ν Ω : Type) [Field Ω] (t d : ℕ) :
    Ideal (psIdl Ω fun _ : μ ⊕ ν => m + 1) := {
  carrier := {P | ∀ a ∈ P.support, d ≤ sumElimAux p m a ∨ t ≤ finsuppWeight_4 p m a}
  zero_mem' := by simp, add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    rcases hP a' ha' with h | h
    · left
      exact h.trans (by unfold sumElimAux; rw [map_add]; exact Nat.le_add_left _ _)
    · right
      exact h.trans (by unfold finsuppWeight_4; rw [map_add]; exact Nat.le_add_left _ _) }
/-- 组合各分量定义idealAux_11。 -/
def idealAux_11 (p m : ℕ) (κ S : Type) [CommRing S] (t : ℕ) : Ideal (psIdl S fun _ : κ => m + 1) := {
  carrier := {P | HermiteH p m t P}
  zero_mem' := by simp [HermiteH], add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans (by rw [map_add]; exact Nat.le_add_left _ _) }
/-- 取elimInr_23为⟨(.inl v.1.1, v.1.2), v.2⟩。 -/
def elimInr_23 {μ ν : Type} (v : inrE fun _ : μ => m + 1) : inrE fun _ : μ ⊕ ν => m + 1 :=
  ⟨(.inl v.1.1, v.1.2), v.2⟩
/-- 逐点定义polynomialAux_21。 -/
def polynomialAux_21 (p m : ℕ) (μ ν Ω : Type) [Field Ω] :
    (psIdl Ω fun _ : μ ⊕ ν => m + 1) →ₐ[Ω] Polynomial (psIdl Ω fun _ : μ ⊕ ν => m + 1) :=
  aeval fun v =>
    Polynomial.X ^ Sum.elim (fun _ => 0) (fun _ => p ^ v.1.2) v.1.1 * Polynomial.C (X v)
/-- 逐点定义mvPolyWittVector_10。 -/
def mvPolyWittVector_10 {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p Ω) :=
  Sum.elim 0 fun i => (ρ i).map (WittVector.map (algebraMap K Ω))
omit [Fact p.Prime] in
/-- 由定义得属于idealAux_9。 -/
theorem idealIffSupport {μ ν Ω : Type} [Field Ω] {t d : ℕ}
    {P : psIdl Ω fun _ : μ ⊕ ν => m + 1} :
    P ∈ idealAux_9 p m μ ν Ω t d ↔ ∀ a ∈ P.support, d ≤ sumElimAux p m a ∨ t ≤ finsuppWeight_4 p m a :=
  Iff.rfl
omit [Fact p.Prime] in
/-- 由整数约束推出属于idealAux_9。 -/
theorem mulMemIdeal_2 {μ ν Ω : Type} [Field Ω] {t d e : ℕ} {P P' : psIdl Ω fun _ : μ ⊕ ν => m + 1}
    (hP : P ∈ idealAux_9 p m μ ν Ω t d) (hP' : P' ∈ idealAux_9 p m μ ν Ω t e) :
    P * P' ∈ idealAux_9 p m μ ν Ω t (d + e) := by
  classical
  rw [idealIffSupport] at hP hP' ⊢
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P P' ha)
  have hr : sumElimAux p m (b + c) = sumElimAux p m b + sumElimAux p m c := by
    simp only [sumElimAux, map_add]
  have hl : finsuppWeight_4 p m (b + c) = finsuppWeight_4 p m b + finsuppWeight_4 p m c := by
    simp only [finsuppWeight_4, map_add]
  rcases hP b hb with h1 | h1 <;> rcases hP' c hc with h2 | h2 <;>
    first | (left; omega) | (right; omega)
omit [Fact p.Prime] in
/-- 由mpr推出属于idealAux_9。 -/
theorem pMemIdeal_3 {μ ν Ω : Type} [Field Ω] {t : ℕ} (P : psIdl Ω fun _ : μ ⊕ ν => m + 1) :
    P ∈ idealAux_9 p m μ ν Ω t 0 :=
  idealIffSupport.mpr fun _ _ => Or.inl (Nat.zero_le _)
omit [Fact p.Prime] in
/-- 改写后证明idealAux_9的上界。 -/
theorem idealBound_17 {μ ν Ω : Type} [Field Ω] {t d d' : ℕ} (h : d' ≤ d) :
    idealAux_9 p m μ ν Ω t d ≤ idealAux_9 p m μ ν Ω t d' := by
  intro P hP
  rw [idealIffSupport] at hP ⊢
  intro a ha
  rcases hP a ha with h1 | h1
  · exact Or.inl (h.trans h1)
  · exact Or.inr h1
omit [Fact p.Prime] in
/-- 改写后证明sumElimAux恒等式。 -/
theorem sumElimEqInr {μ ν : Type} [Fintype ν] [DecidableEq μ] [DecidableEq ν]
    (a : ProjH fun _ : μ ⊕ ν => m + 1) : sumElimAux p m a = ∑ k, domDeg p a (.inr k) := by
  simp only [sumElimAux, domDeg, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rcases v with ⟨⟨l | k, j⟩, hj⟩
  · simp
  · simp
omit [Fact p.Prime] in
/-- 用归纳法证明属于idealAux_9。 -/
theorem powMemIdeal_2 {μ ν Ω : Type} [Field Ω] {t d : ℕ} {P : psIdl Ω fun _ : μ ⊕ ν => m + 1}
    (h : P ∈ idealAux_9 p m μ ν Ω t d) (e : ℕ) : P ^ e ∈ idealAux_9 p m μ ν Ω t (e * d) := by
  induction e with
  | zero => simpa using pMemIdeal_3 (p := p) (t := t) (1 : psIdl Ω fun _ : μ ⊕ ν => m + 1)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mulMemIdeal_2 ih h
omit [Fact p.Prime] in
/-- 用归纳法证明属于idealAux_9。 -/
theorem prodMemIdeal {μ ν ν' Ω : Type} [Field Ω] {t : ℕ}
    (g : (inrE fun _ : ν' => m + 1) → psIdl Ω fun _ : μ ⊕ ν => m + 1)
    (hg : ∀ u, g u ∈ idealAux_9 p m μ ν Ω t (p ^ u.1.2)) (a : ProjH fun _ : ν' => m + 1) :
    a.prod (fun u e => g u ^ e) ∈ idealAux_9 p m μ ν Ω t (a.sum fun u e => e * p ^ u.1.2) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  induction a.support using Finset.induction_on with
  | empty => simpa using pMemIdeal_3 (p := p) (t := t) (1 : psIdl Ω fun _ : μ ⊕ ν => m + 1)
  | insert u s hu ih =>
    rw [Finset.prod_insert hu, Finset.sum_insert hu]
    exact mulMemIdeal_2 (powMemIdeal_2 (hg u) _) ih
/-- 清分母后证明属于idealAux_9。 -/
theorem aevalMemIdeal {K μ ν ν' Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {t θ : ℕ}
    (g : (inrE fun _ : ν' => m + 1) → psIdl Ω fun _ : μ ⊕ ν => m + 1)
    (hg : ∀ u, g u ∈ idealAux_9 p m μ ν Ω t (p ^ u.1.2))
    {P : psIdl K fun _ : ν' => m + 1} (hP : P ∈ smDep3 p (fun _ : ν' => m + 1) K 1 θ) :
    aeval g P ∈ idealAux_9 p m μ ν Ω t (θ * p ^ m) := by
  classical
  unfold smDep3 at hP
  rw [mem_restrictSupport_iff] at hP
  rw [P.as_sum, map_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  rw [aeval_monomial]
  refine Ideal.mul_mem_left _ _ (idealBound_17 ?_ (prodMemIdeal g hg a))
  have hdegAux : (θ : ℝ) ≤ idlEqP p (1 : ν' → ℝ) a := hP (Finset.mem_coe.2 ha)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : idlEqP p (1 : ν' → ℝ) a * (p : ℝ) ^ m = ((a.sum fun u e => e * p ^ u.1.2 : ℕ) : ℝ) := by
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum, Nat.cast_mul,
      Nat.cast_pow, natBd, Pi.one_apply, one_mul, nsmul_eq_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    field_simp
    ring
  have h2 : (θ : ℝ) * (p : ℝ) ^ m ≤ ((a.sum fun u e => e * p ^ u.1.2 : ℕ) : ℝ) := by
    rw [← key]; exact mul_le_mul_of_nonneg_right hdegAux (by positivity)
  exact_mod_cast h2
/-- 用归纳法证明属于给定集合。 -/
theorem evalMemI {A B ι : Type} [CommRing A] [CommRing B] (c : A →+* B) (a h : ι → B)
    (I : Ideal B) (hh : ∀ l, h l ∈ I) (f : MvPolynomial ι A) :
    eval₂ c (a + h) f - eval₂ c a f ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg =>
    have : eval₂ c (a + h) (f + g) - eval₂ c a (f + g) =
        (eval₂ c (a + h) f - eval₂ c a f) + (eval₂ c (a + h) g - eval₂ c a g) := by
      simp only [eval₂_add]; ring
    rw [this]
    exact I.add_mem hf hg
  | mul_X f n hf =>
    have : eval₂ c (a + h) (f * X n) - eval₂ c a (f * X n) =
        (eval₂ c (a + h) f - eval₂ c a f) * a n + eval₂ c (a + h) f * h n := by
      simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ hf) (I.mul_mem_left _ (hh n))
/-- 用外延性验证系数恒等式。 -/
theorem coeffEq_28 {S : Type} [CommRing S] (a b : WittVector p S) (j : ℕ)
    (h : ∀ r ≤ j, a.coeff r = 0) : (a + b).coeff j = b.coeff j := by
  have ha : WittVector.truncate (j + 1) a = 0 := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
    exact h i (Nat.lt_succ_iff.mp i.2)
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
    (map_add (WittVector.truncate (p := p) (R := S) (j + 1)) a b)
  rw [ha, zero_add, WittVector.coeff_truncate, WittVector.coeff_truncate] at this
  exact this
/-- 逐点验证系数恒等式。 -/
theorem evalEq_79 {A S ι : Type} [CommRing A] [CommRing S] (c : A →+* WittVector p S)
    (x y : Pt p ι S) (f : MvPolynomial ι A) (j : ℕ)
    (h : ∀ l, ∀ r ≤ j, (x l).coeff r = (y l).coeff r) :
    (eval₂ c x f).coeff j = (eval₂ c y f).coeff j := by
  have hxy : (⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ x) =
      ⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ y := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, WittVector.coeff_truncate]
    exact h l i (Nat.lt_succ_iff.mp i.2)
  have key : WittVector.truncate (j + 1) (eval₂ c x f) =
      WittVector.truncate (j + 1) (eval₂ c y f) := by
    rw [eval₂_comp_left, eval₂_comp_left, hxy]
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this
/-- 用外延性验证系数恒等式。 -/
theorem aevalEqEqCoeff {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : Pt p ι S) (f : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j ≤ m) :
    ev K (fun _ : ι => m + 1) x ((mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) f).coeff j) =
      (mvPolyWittVector p K x f).coeff j := by
  set φ := APF.PPM.WCP.ev (p := p) K (fun _ : ι => m + 1) x with hφ
  have hmapAux : (WittVector.map (p := p) φ.toRingHom).comp
      (WittVector.map (algebraMap K (psIdl K fun _ : ι => m + 1))) =
        WittVector.map (p := p) (algebraMap K S) := by
    refine RingHom.ext fun a => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have h1 :
      φ ((mvPolyWittVector p K (APF.PPM.WCP.aevalId p (fun _ : ι => m + 1) K) f).coeff j) =
      (WittVector.map (p := p) φ.toRingHom
        (mvPolyWittVector p K (APF.PPM.WCP.aevalId p (fun _ : ι => m + 1) K) f)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  simp only [Arithmetic.submoduleMatrix.RationalPointAux.mvPolyWittVector, coe_eval₂Hom]
  rw [eval₂_comp_left, hmapAux]
  refine evalEq_79 _ _ _ f j fun l r hr => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, APF.PPM.WCP.aevalId,
    WittVector.coeff_mk]
  split
  · rw [hφ, APF.PPM.WCP.ev]
    exact MvPolynomial.aeval_X _ _
  · omega
omit [Fact p.Prime] in
/-- 用外延性验证Function.Injective。 -/
theorem injectiveElimInr_4 {μ ν : Type} : Function.Injective (elimInr_23 (m := m) (μ := μ) (ν := ν)) := by
  intro a b h
  have h' := congrArg Subtype.val h
  simp only [elimInr_23, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)
omit [Fact p.Prime] in
/-- 改写后证明HermiteH。 -/
theorem renameElimInr_2 {μ ν S : Type} [CommRing S] {t : ℕ} {P : psIdl S fun _ : μ => m + 1}
    (h : HermiteH p m t P) : HermiteH p m t (rename (elimInr_23 (m := m) (ν := ν)) P) := by
  classical
  intro a ha
  rw [support_rename_of_injective injectiveElimInr_4, Finset.mem_image] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  have := h b hb
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  simpa [Finsupp.weight_apply, elimInr_23] using this
/-- 用外延性验证Sum.elim。 -/
theorem wittVectorGt_2 {ι μ ν S : Type} [CommRing S] [Fintype μ] [Fintype ν] (x : Pt p ι S)
    (J : ι → μ → S) (x₀ : Pt p ι (psIdl S fun _ : μ => m + 1)) (h : CharZeroIntermediateFieldCond_2 p m x J x₀) :
    CharZeroIntermediateFieldCond_2 p m x (fun l => Sum.elim (J l) (0 : ν → S))
      fun l => WittVector.map (rename (elimInr_23 (m := m) (ν := ν))).toRingHom (x₀ l) := by
  intro v
  have hvAux := renameElimInr_2 (ν := ν) (h v)
  have hC : WittVector.map (C : S →+* psIdl S fun _ : μ ⊕ ν => m + 1) (x v.1.1) =
      WittVector.map (rename (elimInr_23 (m := m) (ν := ν))).toRingHom
        (WittVector.map C (x v.1.1)) := by
    ext n; simp [WittVector.map_coeff]
  rw [hC, ← map_sub, WittVector.map_coeff]
  convert hvAux using 1
  rw [map_sub]
  congr 1
  simp only [degNeEval, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, C_0,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zero_mul, Finset.sum_const_zero,
    (add_zero), aeval_eq_bind₁, bind₁_X_right, map_sum, map_mul, map_pow, algHom_C, algebraMap_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact (rename_X (R := S) (elimInr_23 (m := m) (ν := ν))
    (⟨(k, v.1.2), v.2⟩ : inrE fun _ : μ => m + 1)).symm
omit [Fact p.Prime] in
/-- 由degNeEval推出degNeEval恒等式。 -/
theorem sumEq_35 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (v : inrE fun _ : ι => m + 1) :
    degNeEval p m J (X v) = ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ := by
  unfold degNeEval
  exact aeval_X _ _
/-- 逐点验证J₀。 -/
theorem ofFiniteElim (hlength : PrimeCharPCond_4) {ι κ S : Type} [CommRing S] [CharP S p] [Finite ι]
    [Fintype κ] (x : Pt p ι S) (J₀ J₁ : ι → κ → S) (x₁ y : Pt p ι (psIdl S fun _ : κ => m + 1))
    (h₁ : CharZeroIntermediateFieldCond_2 p m x J₀ x₁) (h₂ : CharZeroIntermediateFieldCond_2 p m 0 J₁ y) : CharZeroIntermediateFieldCond_2 p m x (J₀ + J₁) (x₁ + y) := by
  classical
  have := Fintype.ofFinite ι
  have hz : CharZeroIntermediateFieldCond_2 p m (Sum.elim x 0) (Sum.elim J₀ J₁) (Sum.elim x₁ y) := by
    rintro ⟨⟨l | l, j⟩, hj⟩
    · have := h₁ ⟨(l, j), hj⟩
      erw [sumEq_35] at this ⊢
      simpa using this
    · have := h₂ ⟨(l, j), hj⟩
      erw [sumEq_35] at this ⊢
      simpa using this
  have h := (hlength p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim J₀ J₁)).2 _ hz ι
    (fun l => X (.inl l) + X (.inr l))
  have e1 : (fun i => eval (Sum.elim x 0)
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S))) = x := by
    funext i; simp
  have e2 : (fun i k => ∑ l, (eval (Sum.elim x 0) (pderiv l
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S)))).coeff 0 *
        Sum.elim J₀ J₁ l k) = J₀ + J₁ := by
    funext i k
    have hc : ∀ a : ι,
        (if i = a then (1 : WittVector p S) else 0).coeff 0 = if i = a then 1 else 0 :=
      fun a => by split_ifs <;> simp
    simp [pderiv_X, Pi.single_apply, Fintype.sum_sum_type, hc]
  have e3A : (fun i => eval₂ (WittVector.map C) (Sum.elim x₁ y)
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S))) = x₁ + y := by
    funext i; simp
  rw [e1, e2, e3A] at h
  exact h
/-- 用反证法证明系数恒等式。 -/
theorem constantCoeffEqCoeff_2 {K ι κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype κ]
    (x : Pt p ι Ω) (J : ι → κ → Ω) (x' : Pt p ι (psIdl Ω fun _ : κ => m + 1)) (h : CharZeroIntermediateFieldCond_2 p m x J x')
    (f : MvPolynomial ι (WittVector p K)) :
    constantCoeff ((mvPolyWittVector p K x' f).coeff 0) = (mvPolyWittVector p K x f).coeff 0 := by
  have h0 : ∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0 := by
    intro l
    have hA := h ⟨(l, 0), Nat.succ_pos m⟩
    have hc : constantCoeff ((x' l - WittVector.map C (x l)).coeff 0 -
        degNeEval p m J (X ⟨(l, 0), Nat.succ_pos m⟩)) = 0 := by
      by_contra hNeA
      have := hA 0 (by rw [mem_support_iff, ← constantCoeff_eq]; exact hNeA)
      simp at this
    have hs : ∀ a b : WittVector p (psIdl Ω fun _ : κ => m + 1),
        (a - b).coeff 0 = a.coeff 0 - b.coeff 0 := fun a b => by
      simpa [WittVector.constantCoeff_apply] using map_sub WittVector.constantCoeff a b
    erw [sumEq_35] at hc
    rw [hs] at hc
    simp only [WittVector.map_coeff, pow_zero, pow_one, map_sub, constantCoeff_C, map_sum,
      map_mul] at hc
    rw [Finset.sum_eq_zero (fun k _ => by erw [constantCoeff_X]; exact mul_zero _)] at hc
    rw [sub_zero] at hc
    exact sub_eq_zero.mp hc
  have hmapAux : (WittVector.map (p := p) (constantCoeff : (psIdl Ω fun _ : κ => m + 1) →+* Ω)).comp
      (WittVector.map (algebraMap K (psIdl Ω fun _ : κ => m + 1))) =
        WittVector.map (p := p) (algebraMap K Ω) := by
    ext a n
    simp [WittVector.map_coeff]
  calc constantCoeff ((mvPolyWittVector p K x' f).coeff 0)
      = (WittVector.map (p := p) (constantCoeff : (psIdl Ω fun _ : κ => m + 1) →+* Ω)
          (mvPolyWittVector p K x' f)).coeff 0 := by
        rw [WittVector.map_coeff]
    _ = (eval₂ (WittVector.map (algebraMap K Ω))
          (fun l => WittVector.map constantCoeff (x' l)) f).coeff 0 := by
        simp only [mvPolyWittVector, coe_eval₂Hom]
        rw [eval₂_comp_left, hmapAux]
        rfl
    _ = (mvPolyWittVector p K x f).coeff 0 := by
        simp only [mvPolyWittVector, coe_eval₂Hom]
        refine evalEq_79 _ _ _ _ 0 fun l r hr => ?_
        obtain rfl := Nat.le_zero.mp hr
        rw [WittVector.map_coeff, h0]
end Arithmetic.V.SubIffFam.AevalEqBindAlgHomC
end
end
end

/- P.M10684 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreCondCond Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Arithmetic.V.SubIffFam.AevalEqBindAlgHomC
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
omit [Fact p.Prime] in
/-- 由定义得属于idealAux_11。 -/
private theorem iffIff_4 {κ S : Type} [CommRing S] {t : ℕ} {P : psIdl S fun _ : κ => m + 1} :
    P ∈ idealAux_11 p m κ S t ↔ HermiteH p m t P :=
  Iff.rfl
omit [Fact p.Prime] in
/-- 用归纳法证明polynomialAux_21恒等式。 -/
private theorem renameAux_3 {μ ν Ω : Type} [Field Ω] (q : psIdl Ω fun _ : μ => m + 1) :
    polynomialAux_21 p m μ ν Ω (rename (elimInr_23 (m := m) (ν := ν)) q) =
      Polynomial.C (rename (elimInr_23 (m := m) (ν := ν)) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [polynomialAux_21]
  | add q r hq hr => simp only [map_add, hq, hr]
  | mul_X q v hq =>
    rw [map_mul, map_mul, hq, rename_X, map_mul]
    congr 1
    rw [polynomialAux_21, aeval_X]
    simp [elimInr_23]
/-- 用外延性验证和式恒等式。 -/
private theorem wittVectorEq_66 {μ ν Ω : Type} [Field Ω] (k : ν) :
    WittVector.map (polynomialAux_21 p m μ ν Ω).toRingHom
        (APF.PPM.WCP.aevalId p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) =
      WittVector.teichmuller p Polynomial.X *
        WittVector.map Polynomial.C
          (APF.PPM.WCP.aevalId p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) := by
  ext n
  rw [WVD.wittEqCoeff, WittVector.map_coeff, WittVector.map_coeff]
  simp only [APF.PPM.WCP.aevalId, WittVector.coeff_mk]
  split_ifs with h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, polynomialAux_21]
    erw [aeval_X]
    rfl
  · simp
/-- 用外延性验证WittVector.map恒等式。 -/
private theorem wittVector_74 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) :
    (WittVector.map (p := p) g).comp (WittVector.map f) = WittVector.map (g.comp f) := by
  ext w n
  simp [WittVector.map_coeff]
/-- 改写后证明WittVector.map恒等式。 -/
private theorem wittVectorEqSubfield {K ι A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (φ : A →+* B) (hφ : φ.comp (algebraMap K A) = algebraMap K B) (z : Pt p ι A)
    (f : MvPolynomial ι (WittVector p K)) :
    WittVector.map φ (mvPolyWittVector p K z f) = mvPolyWittVector p K (fun l => WittVector.map φ (z l)) f := by
  simp only [mvPolyWittVector, coe_eval₂Hom]
  rw [eval₂_comp_left, wittVector_74, hφ]
  rfl
omit [Fact p.Prime] in
/-- 整理多项式得polynomialAux_21恒等式。 -/
private theorem monomialEqPoly {μ ν Ω : Type} [Field Ω] (b : ProjH fun _ : μ ⊕ ν => m + 1)
    (c : Ω) :
    polynomialAux_21 p m μ ν Ω (monomial b c) = Polynomial.monomial (sumElimAux p m b) (monomial b c) := by
  classical
  rw [polynomialAux_21, aeval_monomial, monomial_eq, sumElimAux, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp only [map_pow, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring
omit [Fact p.Prime] in
/-- 用归纳法证明系数恒等式。 -/
private theorem coeffEq_104 {μ ν Ω : Type} [Field Ω] (P : psIdl Ω fun _ : μ ⊕ ν => m + 1)
    (k : ℕ)
    (a : ProjH fun _ : μ ⊕ ν => m + 1) :
    ((polynomialAux_21 p m μ ν Ω P).coeff k).coeff a = if sumElimAux p m a = k then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [monomialEqPoly, Polynomial.coeff_monomial, Finsupp.single_apply, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      by_cases hk : sumElimAux p m b = k <;> simp [hk]
    · split_ifs <;> simp_all [MvPolynomial.coeff_monomial]
  | add P P' hP hP' =>
    simp only [map_add, Polynomial.coeff_add] at hP hP' ⊢
    split_ifs with hk <;> simp_all
/-- 逐点验证属于idealAux_9。 -/
private theorem wittVectorGt_6 {K μ ν ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype ν]
    (f : MvPolynomial ι (WittVector p K)) (x₀ : Pt p ι (psIdl Ω fun _ : μ => m + 1)) (c' : ι → ν → Ω)
    (t j : ℕ) (hj : j ≤ m) (hx₀ : ∀ r ≤ m, HermiteH p m t ((mvPolyWittVector p K x₀ f).coeff r)) :
    (mvPolyWittVector p K (fun l => WittVector.map (rename (elimInr_23 (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
        aevalId p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) f).coeff j ∈
      idealAux_9 p m μ ν Ω t (p ^ j) := by
  classical
  set R := psIdl Ω fun _ : μ ⊕ ν => m + 1
  set suppAlg : (psIdl Ω fun _ : μ => m + 1) →ₐ[Ω] R := rename (elimInr_23 (m := m) (ν := ν))
  set x₁ : Pt p ι R := fun l => WittVector.map suppAlg.toRingHom (x₀ l) with hx₁
  set y : Pt p ι R := fun l => ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
    aevalId p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k) with hy
  have hToRingHomEq : (polynomialAux_21 p m μ ν Ω).toRingHom.comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    refine RingHom.ext fun a => ?_
    change polynomialAux_21 p m μ ν Ω (algebraMap K R a) = _
    rw [IsScalarTower.algebraMap_apply K Ω R, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have hCK : (Polynomial.C : R →+* Polynomial R).comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    ext a
    simp [Polynomial.algebraMap_apply]
  have hRK : suppAlg.toRingHom.comp (algebraMap K (psIdl Ω fun _ : μ => m + 1)) = algebraMap K R := by
    ext a
    simp [suppAlg, IsScalarTower.algebraMap_apply K Ω R]
  have hptAux : (fun l => WittVector.map (polynomialAux_21 p m μ ν Ω).toRingHom (x₁ l + y l)) =
      (fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l) := by
    funext l
    rw [map_add, Pi.add_apply]
    congr 1
    · refine WittVector.ext fun n => ?_
      simp only [x₁, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact renameAux_3 _
    · simp only [y, map_sum, map_mul, WittVector.map_teichmuller, wittVectorEq_66,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : (polynomialAux_21 p m μ ν Ω).toRingHom (C (c' l k)) = Polynomial.C (C (c' l k)) := by
        simp [polynomialAux_21, Polynomial.algebraMap_apply]
      rw [hc, mul_left_comm]
  set A : WittVector p (Polynomial R) :=
    eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      (fun l => WittVector.map Polynomial.C (x₁ l)) f
  set B : WittVector p (Polynomial R) :=
    WittVector.map (polynomialAux_21 p m μ ν Ω).toRingHom (mvPolyWittVector p K (x₁ + y) f)
  have hB : B = eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      ((fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l)) f := by
    simp only [B]
    rw [wittVectorEqSubfield _ hToRingHomEq, ← hptAux]
    rfl
  have hdiff : B - A ∈ Ideal.span {WittVector.teichmuller p (Polynomial.X : Polynomial R)} := by
    rw [hB]
    exact evalMemI _ _ _ _
      (fun l => Ideal.mem_span_singleton'.2 ⟨_, mul_comm _ _⟩) f
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 hdiff
  have hA : A = WittVector.map Polynomial.C
      (WittVector.map suppAlg.toRingHom (mvPolyWittVector p K x₀ f)) := by
    rw [wittVectorEqSubfield _ hRK, wittVectorEqSubfield _ hCK]
    rfl
  set I := Ideal.map (Polynomial.C : R →+* Polynomial R) (idealAux_11 p m (μ ⊕ ν) Ω t)
  have hALeAdd : ∀ r ≤ j, (WittVector.map (Ideal.Quotient.mk I) A).coeff r = (0 : Polynomial R ⧸ I) := by
    intro r hr
    rw [hA, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ (iffIff_4.2 (renameElimInr_2 (hx₀ r (hr.trans hj))))
  have hQExpansionEq : Ideal.Quotient.mk I (B.coeff j) =
      Ideal.Quotient.mk I (Polynomial.X ^ p ^ j * g.coeff j) := by
    have hBA : B = A + WittVector.teichmuller p Polynomial.X * g := by
      rw [mul_comm, hg]; ring
    change (WittVector.map (S := Polynomial R ⧸ I) (Ideal.Quotient.mk I) B).coeff j = _
    rw [hBA, map_add, coeffEq_28 _ _ _ hALeAdd,
      WittVector.map_coeff, WVD.wittEqCoeff]
  have hmem : B.coeff j - Polynomial.X ^ p ^ j * g.coeff j ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hQExpansionEq, sub_self]
  have castAux_95 : B.coeff j = polynomialAux_21 p m μ ν Ω ((mvPolyWittVector p K (x₁ + y) f).coeff j) := by
    simp only [B, WittVector.map_coeff]
    rfl
  rw [idealIffSupport]
  intro a ha
  rcases le_or_gt (p ^ j) (sumElimAux p m a) with hle | hlt
  · exact Or.inl hle
  right
  have hc := coeffEq_104 (p := p) ((mvPolyWittVector p K (x₁ + y) f).coeff j) (sumElimAux p m a) a
  simp only [ite_true] at hc
  have hk : (polynomialAux_21 p m μ ν Ω ((mvPolyWittVector p K (x₁ + y) f).coeff j)).coeff (sumElimAux p m a) =
      (B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (sumElimAux p m a) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', castAux_95]
    simp [not_le.2 hlt]
  have hab : HermiteH p m t ((B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (sumElimAux p m a)) :=
    iffIff_4.1 (Ideal.mem_map_C_iff.1 hmem _)
  refine hab a ?_
  rw [mem_support_iff, ← hk, hc]
  exact mem_support_iff.1 ha
/-- 改写后证明系数恒等式。 -/
private theorem aevalEqCoeff_3 {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : Pt p ι Ω) (P : MvPolynomial ι (WittVector p K)) :
    aeval (fun l => (x l).coeff 0)
        ((P.map (WittVector.map (algebraMap K Ω))).map WittVector.constantCoeff) =
      (mvPolyWittVector p K x P).coeff 0 := by
  rw [aeval_def, eval₂_map, eval₂_map, ← WittVector.constantCoeff_apply, mvPolyWittVector, coe_eval₂Hom,
    eval₂_comp_left, Algebra.algebraMap_self, RingHom.id_comp]
  rfl
/-- 逐点验证AevalPderivCond。 -/
private theorem univGt_4 {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype σ]
    [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) Ω) (h0 : ∀ i, (mvPolyWittVector p K x (ρ i)).coeff 0 = 0)
    (hJA : (mvPolyWittVector p K x (matrixDependent ρ)).coeff 0 ≠ 0) :
    AevalPderivCond (Finset.univ.map Function.Embedding.inl)
      (fun i => (mvPolyWittVector_10 (Ω := Ω) ρ i).map WittVector.constantCoeff) fun l => (x l).coeff 0 := by
  refine ⟨fun i hi => ?_, fun v hvAux hsum => ?_⟩
  · cases i with
    | inl s => exact absurd (by simp) hi
    | inr i => simpa [mvPolyWittVector_10, aevalEqCoeff_3] using h0 i
  · let φ : MvPolynomial (σ ⊕ ν) (WittVector p K) →+* Ω :=
      WittVector.constantCoeff.comp (mvPolyWittVector p K x)
    let N : Matrix ν ν Ω := Matrix.of fun i j => φ (pderiv (.inr j) (ρ i))
    have hdetAux : N.det ≠ 0 := by
      have h1 : φ (matrixDependent ρ) = N.det := by
        rw [matrixDependent, RingHom.map_det]
        rfl
      rw [← h1]
      simpa [φ, WittVector.constantCoeff_apply] using hJA
    have hN : N.mulVec (fun j => v (.inr j)) = 0 := by
      funext i
      have h := hsum (.inr i) (by simp)
      simp only [mvPolyWittVector_10, Sum.elim_inr, pderiv_map, Fintype.sum_sum_type,
        aevalEqCoeff_3] at h
      have hl : ∀ s, v (.inl s) = 0 := fun s => hvAux _ (by simp)
      simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at h
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, N, φ, RingHom.coe_comp,
        Function.comp_apply, WittVector.constantCoeff_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hz := Matrix.eq_zero_of_mulVec_eq_zero hdetAux hN
    funext l
    cases l with
    | inl s => exact hvAux _ (by simp)
    | inr j => exact congrFun hz j
/-- 由整数约束推出depAux_2至少为一。 -/
private theorem oneLeDep {μ ν : Type} (v : inrE fun _ : μ ⊕ ν => m + 1) :
    1 ≤ depAux_2 p m v.1.2 := by
  have h2 : v.1.2 < m + 1 := v.2
  have hp := (Fact.out : p.Prime).pos
  unfold depAux_2
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_pos hp _).ne' (by omega))
/-- 逐步推得和式至少为一。 -/
private theorem oneLeFinsupp_3 {μ ν : Type} {b : ProjH fun _ : μ ⊕ ν => m + 1}
    (hb : b ≠ 0) :
    1 ≤ Finsupp.weight (fun v : inrE fun _ : μ ⊕ ν => m + 1 => depAux_2 p m v.1.2) b := by
  obtain ⟨v, hvAux⟩ := Finsupp.ne_iff.mp hb
  have hv0Aux : b v ≠ 0 := by simpa using hvAux
  have hv' : v ∈ b.support := Finsupp.mem_support_iff.mpr hv0Aux
  rw [Finsupp.weight_apply, Finsupp.sum]
  calc 1 ≤ b v • depAux_2 p m v.1.2 := by
        simp only [smul_eq_mul]
        exact Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero hv0Aux (Nat.pos_iff_ne_zero.mp (oneLeDep v)))
    _ ≤ ∑ x ∈ b.support, b x • depAux_2 p m x.1.2 :=
        Finset.single_le_sum (f := fun x => b x • depAux_2 p m x.1.2)
          (fun _ _ => Nat.zero_le _) hv'
/-- 用反证法证明sumElimAux的上界。 -/
private theorem dBound_4 {μ ν Ω : Type} [Field Ω] {w d E : ℕ}
    (F u : psIdl Ω fun _ : μ ⊕ ν => m + 1) (hF : HermiteH p m w F) (hu : constantCoeff u ≠ 0)
    (h : u ^ E * F ∈ idealAux_9 p m μ ν Ω (w + 1) d) :
    ∀ a ∈ (zRange p m w F).support, d ≤ sumElimAux p m a := by
  classical
  intro a ha
  set wt : ProjH (fun _ : μ ⊕ ν => m + 1) →+ ℕ :=
    Finsupp.weight (fun v : inrE fun _ : μ ⊕ ν => m + 1 => depAux_2 p m v.1.2) with hwt
  have hmem : ∀ b ∈ (u ^ E * F).support, d ≤ sumElimAux p m b ∨ w + 1 ≤ finsuppWeight_4 p m b := h
  have hpa := mem_support_iff.mp ha
  rw [zRange, coeff_weightedHomogeneousComponent] at hpa
  have hwa :
      (Finsupp.weight fun v : inrE fun _ : μ ⊕ ν => m + 1 => depAux_2 p m v.1.2) a = w := by
    by_contra hc
    exact hpa (ite_eq_right hc)
  rw [ite_eq_left hwa] at hpa
  have hcoeff : (u ^ E * F).coeff a = constantCoeff u ^ E * F.coeff a := by
    rw [coeff_mul, Finset.sum_eq_single (0, a)]
    · change (u ^ E).coeff 0 * F.coeff a = _
      rw [← map_pow]
      rfl
    · rintro ⟨b, c⟩ hbc hNeA
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hbc
      simp only at hbc
      by_cases hc : F.coeff c = 0
      · simp [hc]
      · exfalso
        have hb : b ≠ 0 := by
          rintro rfl
          rw [zero_add] at hbc
          exact hNeA (by rw [hbc])
        have h1 : 1 ≤ wt b := oneLeFinsupp_3 (p := p) hb
        have h2 : w ≤ wt c := hF c (mem_support_iff.mpr hc)
        have h3 : wt a = wt b + wt c := by rw [← hbc, map_add]
        have h4 : wt a = w := hwa
        omega
    · intro h0
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add a)) h0
  have hNeA : (u ^ E * F).coeff a ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (pow_ne_zero _ hu) hpa
  rcases hmem a (mem_support_iff.mpr hNeA) with h1 | h1
  · exact h1
  · exfalso
    have h4 : finsuppWeight_4 p m a = w := hwa
    omega
/-- 改写后证明求值恒等式。 -/
private theorem evalEq_129 {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω] (x : Pt p ι Ω)
    (P : MvPolynomial ι (WittVector p K)) :
    eval x (P.map (WittVector.map (algebraMap K Ω))) = mvPolyWittVector p K x P := by
  rw [MvPolynomial.eval_map]
  rfl
/-- 改写后证明eval₂恒等式。 -/
private theorem evalEq_148 {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (y : Pt p ι (psIdl Ω fun _ : κ => m + 1)) (P : MvPolynomial ι (WittVector p K)) :
    eval₂ (WittVector.map C) y (P.map (WittVector.map (algebraMap K Ω))) = mvPolyWittVector p K y P := by
  rw [MvPolynomial.eval₂_map, wittVector_74]
  change _ = eval₂ (WittVector.map (algebraMap K _)) y P
  rw [IsScalarTower.algebraMap_eq K Ω (psIdl Ω fun _ : κ => m + 1), MvPolynomial.algebraMap_eq]
/-- 逐点验证ArithCond_59。 -/
theorem hlengthCharP : ArithCond_59 := by
  intro hlength hENNRealBound hWittVecGt p _ m θ K Ω σ ν μ _ _ _ _ _ _ _ _ _ _ ρ Q x v c w hV hEqCore reflAux_10 hSubmCompletionWitt hAb I hI
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have h0 : ∀ i, (mvPolyWittVector p K x (ρ i)).coeff 0 = 0 := fun i =>
    (hEqCore i 0 (Nat.succ_pos m)).trans (WittVector.zero_coeff _ _ _)
  obtain ⟨x₀, hUnivEmbedding, finsuppSingle_53⟩ := hWittVecGt p m (w + 1) Ω (σ ⊕ ν) μ (Finset.univ.map Function.Embedding.inl)
    (mvPolyWittVector_10 (Ω := Ω) ρ) x v (by
      rintro (s | i) hi
      · exact absurd (by simp) hi
      · simp only [mvPolyWittVector_10, Sum.elim_inr, evalEq_129]
        exact hEqCore i)
    (univGt_4 ρ x h0 reflAux_10) (by
      rintro (s | i) hi k
      · exact absurd (by simp) hi
      · simp only [mvPolyWittVector_10, Sum.elim_inr, MvPolynomial.pderiv_map, evalEq_129]
        exact hSubmCompletionWitt i k)
  have hIsUnitEq_2 : ∀ i, ∀ r ≤ m, HermiteH p m (w + 1) ((mvPolyWittVector p K x₀ (ρ i)).coeff r) := by
    intro i r hr
    have := finsuppSingle_53 (.inr i) (by simp) r hr
    simp only [mvPolyWittVector_10, Sum.elim_inr, evalEq_148] at this
    exact this
  let J₁ : σ ⊕ ν → μ ⊕ ν → Ω := fun l => Sum.elim 0 fun k => if l = .inr k then c k else 0
  have hHlengthEq := (hlength p m Ω (σ ⊕ ν) (μ ⊕ ν) 0 J₁).1
  have hlinAux := ofFiniteElim hlength x (fun l => Sum.elim (v l) (0 : ν → Ω)) J₁ _ _
    (wittVectorGt_2 (ν := ν) x v x₀ hUnivEmbedding) hHlengthEq
  let x'' : Pt p (σ ⊕ ν) (psIdl Ω fun _ : μ ⊕ ν => m + 1) := fun l =>
    WittVector.map (rename (elimInr_23 (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (if l = .inr k then c k else 0)) *
        aevalId p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)
  have hx'' : ((fun l => WittVector.map (rename (elimInr_23 (m := m) (ν := ν))).toRingHom (x₀ l)) +
      fun l => WittVector.map C ((0 : Pt p (σ ⊕ ν) Ω) l) +
        ∑ k, WittVector.teichmuller p (C (J₁ l k)) *
        aevalId p (fun _ : μ ⊕ ν => m + 1) Ω k) = x'' := by
    funext l
    simp [x'', J₁, Fintype.sum_sum_type]
  have hJA : ((fun l => Sum.elim (v l) (0 : ν → Ω)) + J₁) =
      fun l => Sum.elim (v l) fun k => if l = .inr k then c k else 0 := by
    funext l k
    rcases k with a | k <;> simp [J₁]
  rw [hx'', hJA] at hlinAux
  obtain ⟨hXAux_24, nonnegativeLeMax⟩ := hENNRealBound p m K Ω (σ ⊕ ν) (μ ⊕ ν) Q x _ x'' w hAb hlinAux
  rw [← nonnegativeLeMax] at hI
  obtain ⟨E, hE⟩ := hV
  have hEImpl := Ideal.mem_map_of_mem (ev K (fun _ : σ ⊕ ν => m + 1) x'') hE
  rw [Ideal.map_span] at hEImpl
  have hsub : Ideal.span (⇑(ev K (fun _ : σ ⊕ ν => m + 1) x'') ''
      (⇑(ev K (fun _ : ν => m + 1)
          fun i => mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
        {P | P ∈ smDep3 p (fun _ : ν => m + 1) K 1 θ})) ≤ idealAux_9 p m μ ν Ω (w + 1) (θ * p ^ m) := by
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    have hcomp : ev K (fun _ : σ ⊕ ν => m + 1) x''
        (ev K (fun _ : ν => m + 1)
          (fun i => mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P) =
        aeval (fun u : inrE fun _ : ν => m + 1 => (mvPolyWittVector p K x'' (ρ u.1.1)).coeff u.1.2) P := by
      have htRank : ev K (fun _ : ν => m + 1)
          (fun i => mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P = aeval (fun u :
            inrE fun _ : ν => m + 1 =>
              (mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (ρ u.1.1)).coeff u.1.2) P := rfl
      rw [htRank, MvPolynomial.comp_aeval_apply]
      refine congrArg (fun g => aeval g P) (funext fun u => ?_)
      exact aevalEqEqCoeff x'' (ρ u.1.1) (Nat.lt_succ_iff.mp u.2)
    rw [hcomp]
    exact aevalMemIdeal _ (fun u => wittVectorGt_6 (ρ u.1.1) x₀ _ (w + 1) u.1.2
      (Nat.lt_succ_iff.mp u.2) (hIsUnitEq_2 u.1.1)) hP
  have hmem := hsub hEImpl
  rw [map_mul, map_pow, aevalEqEqCoeff x'' (matrixDependent ρ) (Nat.zero_le m)] at hmem
  have hu : constantCoeff ((mvPolyWittVector p K x'' (matrixDependent ρ)).coeff 0) ≠ 0 := by
    rw [constantCoeffEqCoeff_2 x _ x'' hlinAux]
    exact reflAux_10
  have := dBound_4 _ _ hXAux_24 hu hmem I hI
  rwa [sumElimEqInr] at this
end Arithmetic.V.SubIffFam
end
end
end

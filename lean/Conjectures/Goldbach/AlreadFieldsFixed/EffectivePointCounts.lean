import Conjectures.Goldbach.AlreadFieldsFixed.WittUnitsAndDerivatives
import Conjectures.Goldbach.AlreadFieldsFixed.SquareZeroLifts
import Conjectures.Goldbach.AlreadFieldsFixed.EliminationCoefficients
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldGeometry2

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 整理有效方程组的参数，利用有限集合的基数界控制点的数量。 -/

/- P.M13424 -/
/- 控制消元所需的次数和系数的增长。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm Arithmetic.V.WittTaylorExpansion Arithmetic.V.MvPolyPolyRootClsData
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst CharZeroPointCond)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)
/-- 要求所需的y存在。 -/
def MvPolyCardCond_10 : Prop := ∀ (g : ℕ) (κ π μ ι : Type) [Field κ] [Fintype ι] (p : π → κ)
    (A : μ → ι → MvPolynomial π ℤ),
  card ι ≤ g → (∀ m l, BddDegA g (A m l)) →
      (∃ y : ι → κ, y ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * y l = 0) →
    ∃ y : ι → MvPolynomial π ℤ, (∀ l, BddDegA (G g) (y l)) ∧ (∃ l, aeval p (y l) ≠ 0) ∧
      ∀ m, ∑ l, aeval p (A m l) * aeval p (y l) = 0
/-- 要求所需的P存在。 -/
def CharZeroMvPolyCond_4 : Prop := ∀ (g : ℕ) (κ K π ι : Type) [Field κ] [Field K] [CharZero K]
    [Algebra κ K] [Fintype ι]
  (p : π → κ) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ)
  (x : ι → K),
  card ι ≤ 2 * a → (∀ i, BddDegA g (ρ i)) → BddDegA g h → AevalPderivCond T (fun i => subst p (ρ i)) x →
    ∃ P : MvPolynomial (π ⊕ Option T) ℤ, BddDegA (G g) P ∧ subst p P ≠ 0 ∧
      aeval (fun o : Option T => o.elim (aeval x (subst p h)) fun t => x t) (subst p P) = 0
/-- 要求系数的上界。 -/
def NumFieldMvPolyCond_21 : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι]
    (P W : MvPolynomial ι F) (h : ℝ),
  card ι ≤ 2 * a + 1 → P ≠ 0 → P.totalDegree ≤ g → (∀ α, ht (P.coeff α) ≤ h) → W ∣ P →
      (∃ α, W.coeff α = 1) →
    ∀ α, ht (W.coeff α) ≤ G g * (1 + h)
/-- 要求c'恒等式。 -/
def CardCond_44 {γ γ' F : Type} [Fintype γ'] [Field F] [NumberField F] (c : γ → F) (c' : γ' → F)
    (j : γ → γ') (e : ℕ)
    (h : ℝ) : Prop := c' ∘ j = c ∧ card γ' ≤ e ∧ ∀ k, ht (c' k) ≤ h
/-- 要求所需的γ'存在。 -/
def IsHomogGenCond_2 : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [NumberField F] [Field K]
    [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
      card γ ≤ g →
  (∀ i, BddDegA g (ρ i)) → AevalPderivCond (Finset.univ.map e) (fun i => subst c (ρ i)) x →
      AlgebraicIndependent F (x ∘ e) →
    ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (j : γ → γ') (θ : MvPolynomial (γ' ⊕ ι) ℤ)
      (W B : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ))
      (A : ι → Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ)),
      CardCond_44 c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧ BddDegA (G g) θ ∧ NatDegreeBddDegreeCond (G g) W ∧
          NatDegreeBddDegreeCond (G g) B ∧
      (∀ l, NatDegreeBddDegreeCond (G g) (A l)) ∧ W.Monic ∧
      let c'' := algebraMap F K ∘ c'
      let ϑ := derivationAux_2 c'' x θ
      evalDerivation c'' (x ∘ e) ϑ W = 0 ∧ DegreeEvalDerivationCond c'' (x ∘ e) ϑ W ∧ evalDerivation c'' (x ∘ e) ϑ B ≠ 0 ∧
        ∀ l, evalDerivation c'' (x ∘ e) ϑ B * x l = evalDerivation c'' (x ∘ e) ϑ (A l)
/-- 要求所需的q存在。 -/
def PolyMvPolyCond_3 : Prop := ∀ (g : ℕ) (K γ ι : Type) [Field K] (c : γ → K) (t : ι → K) (ϑ : K)
  (W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic → NatDegreeBddDegreeCond g W → NatDegreeBddDegreeCond g b →
      evalDerivation c t ϑ W = 0 →
  DegreeEvalDerivationCond c t ϑ W → evalDerivation c t ϑ b ≠ 0 →
      ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (b' : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
    BddDegA (G g) q ∧ NatDegreeBddDegreeCond (G g) b' ∧ derivationAux_2 c t q ≠ 0 ∧ derivationAux_2 c t q =
        evalDerivation c t ϑ b' * evalDerivation c t ϑ b
/-- 要求MvPolyAevalCond_2等条件至少一项成立。 -/
def NumFieldMvPolyCond_7 : Prop := ∀ (g s : ℕ) (F γ ι Ψ : Type) [Field F] [NumberField F] [Fintype γ]
    [Fintype ι] [Fintype Ψ]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ)
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  0 < s → card ι ≤ a → card γ + card Ψ ≤ g → (∀ i, BddDegA g (ρ i)) →
  AevalPderivCond (Finset.univ.map e) (fun i => subst c (ρ i)) x → (∀ l, x l ≠ 0) →
  (∀ f, BddDegA g (num f) ∧ BddDegA g (den f) ∧ derivationAux_2 c x (num f) ≠ 0 ∧ derivationAux_2 c x (den f) ≠ 0) →
    MvPolyAevalCond_2 (G g) (G g * (1 + ∑ k, ht (c k))) (x ∘ e) ∨
    ∃ (γ' Φ : Type) (_ : Fintype γ') (_ : Fintype Φ) (𝓜 : BinGauss γ' s Φ Unit) (c' : γ' → F)
        (j : γ → γ') (ϑ : F)
      (v : Φ → F) (co : ι → Φ) (sym : Ψ → Φ), CardCond_44 c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧
      IsAdmissible (G g) 𝓜 (evalEqZero_4 c') ∧ IsPointAux 𝓜 c' (x ∘ e) ϑ v ∧ v ∘ co = x ∧
      (∀ f, ht (v f) ≤ G g * (1 + ∑ k, ht (c k) + ∑ l, ht (x l))) ∧
      ∀ (S : Type) [CommRing S] (c'' : γ' → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
          AevalCond_2 (evalEqZero_4 c') c'' →
        IsPointAux 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (derivationAux_2 (c'' ∘ j) (v' ∘ co) (den f)) ∧
            v' (sym f) * derivationAux_2 (c'' ∘ j) (v' ∘ co) (den f) = derivationAux_2 (c'' ∘ j) (v' ∘ co) (num f)) ∧
          ∀ h, BddDegA g h → derivationAux_2 c x h = 0 → derivationAux_2 (c'' ∘ j) (v' ∘ co) h = 0
/-- 要求CharZeroMvPolyCond_4。 -/
def LangCond_4 : Prop := ∀ a G G', MatIsSymmCases a G G' → MvPolyCardCond_10 G → CharZeroMvPolyCond_4 a G'
/-- 要求G'。 -/
def LangCond_5 : Prop := ∀ a G G', MatIsSymmCases a G G' → Lang.NumFieldPolyCond G → NumFieldQuotOfSizeCond G →
    NumFieldMvPolyCond_21 a G'
/-- 要求IsHomogGenCond_2。 -/
def ArithCond_10 : Prop := ∀ a G G', MatIsSymmCases a G G' → NumFieldQuotOfSizeCond G → CharZeroMvPolyCond_4 a G →
    NumFieldMvPolyCond_21 a G → IsHomogGenCond_2 a G'
/-- 要求NumFieldMvPolyCond_7。 -/
def ArithCond_21 : Prop := CharZeroPointCond → CharZeroIntermediateFieldCond_8 → MvPolyPolyCond → ∀ a G G',
    MatIsSymmCases a G G' → NumFieldQuotOfSizeCond G →
  CharZeroMvPolyCond_4 a G → IsHomogGenCond_2 a G → PolyMvPolyCond_3 G → NumFieldMvPolyCond_7 a G'
end Arithmetic.V.SubIffFam
end
end
end

/- P.M49986 -/
/- 控制消元所需的次数和系数的增长。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm Module Height
/-- 逐点验证对数高度恒等式。 -/
private lemma logHeightEqFinrank (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (x : F) :
    logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
  have periodPair : (fun k => algebraMap F L (![x, 1] k)) = ![algebraMap F L x, 1] := by
    funext k
    fin_cases k <;> simp
  have hmul : mulHeight₁ (algebraMap F L x) = mulHeight₁ x ^ finrank F L := by
    rw [mulHeight₁_eq_mulHeight, mulHeight₁_eq_mulHeight, ← periodPair,
      Arithmetic.Roth.Subspace.heightEq]
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, hmul, Real.log_pow]
/-- 清分母后证明ht恒等式。 -/
private lemma algebraMapEq_142 (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (x : F) : ht (algebraMap F L x) = ht x := by
  have _ : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hSubmodLeM : (0 : ℝ) < finrank F L := by exact_mod_cast finrank_pos
  have hdegAux : (finrank ℚ L : ℝ) = finrank ℚ F * finrank F L := by
    exact_mod_cast (finrank_mul_finrank ℚ F L).symm
  unfold ht
  rw [logHeightEqFinrank, hdegAux]
  field_simp
/-- 由div_nonneg推出ht非负。 -/
private lemma valueNonneg_54 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 化简后证明ht为零。 -/
private lemma valueEqZero_381 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, logHeight₁_zero]
/-- 逐点验证和式恒等式。 -/
private lemma dEq_6 {B : ℕ} : ∀ {n : ℕ} (d d' : Fin n → ℕ), (∀ j, d j < B) →
    (∀ j, d' j < B) →
    ∑ j, d j * B ^ (j : ℕ) = ∑ j, d' j * B ^ (j : ℕ) → d = d'
  | 0, _, _, _, _, _ => funext fun j => j.elim0
  | n + 1, d, d', hd, hd', hs => by
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hd 0)
    have split : ∀ e : Fin (n + 1) → ℕ, ∑ j, e j * B ^ (j : ℕ) = e 0 + B * ∑ j : Fin n,
        e j.succ * B ^ (j : ℕ) := by
      intro e
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [split, split] at hs
    have h0 : d 0 = d' 0 := by
      have := congrArg (· % B) hs
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0),
          Nat.mod_eq_of_lt (hd' 0)] at this
      exact this
    have hS := Nat.eq_of_mul_eq_mul_left hB (by omega : B * ∑ j : Fin n, d j.succ * B ^ (j : ℕ) =
      B * ∑ j : Fin n, d' j.succ * B ^ (j : ℕ))
    have ih := dEq_6 (fun j => d j.succ) (fun j => d' j.succ) (fun j => hd _)
        (fun j => hd' _) hS
    funext j
    exact Fin.cases h0 (fun j => congrFun ih j) j
/-- 由整数约束推出和式的上界。 -/
private lemma sumLtPow {B : ℕ} : ∀ {n : ℕ} (d : Fin n → ℕ), (∀ j, d j < B) → ∑ j,
    d j * B ^ (j : ℕ) < B ^ n
  | 0, _, _ => by simp
  | n + 1, d, hd => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    have e1 : ∑ j : Fin n, d j.succ * (B * B ^ (j : ℕ)) = B * ∑ j : Fin n,
        d j.succ * B ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    have ih := Nat.mul_le_mul_left B (Nat.succ_le_of_lt
        (sumLtPow (fun j => d j.succ) (fun j => hd _)))
    have := hd 0
    rw [Nat.mul_succ] at ih
    omega
section Substitution
variable {F ι : Type} [Field F] [Fintype ι]
/-- 以求和定义equivFinAux_4。 -/
private def equivFinAux_4 (g : ℕ) (m : ι →₀ ℕ) : ℕ := ∑ i, m i * (g + 1) ^ (Fintype.equivFin ι i : ℕ)
/-- 逐点定义suppLeCard。 -/
private def suppLeCard (g : ℕ) : MvPolynomial ι F →ₐ[F] Polynomial F :=
  aeval fun i => Polynomial.X ^ ((g + 1) ^ (Fintype.equivFin ι i : ℕ))
/-- 改写后证明suppLeCard恒等式。 -/
private lemma mvPolyEqPoly_7 (g : ℕ) (m : ι →₀ ℕ) (c : F) :
    suppLeCard g (monomial m c) = Polynomial.C c * Polynomial.X ^ equivFinAux_4 g m := by
  rw [suppLeCard, aeval_monomial, Polynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, equivFinAux_4]
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
/-- 改写后证明系数恒等式。 -/
private lemma coeffEqSupport_5 (g : ℕ) (Q : MvPolynomial ι F) (k : ℕ) :
    (suppLeCard g Q).coeff k = ∑ m ∈ Q.support, if k = equivFinAux_4 g m then Q.coeff m else 0 := by
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun m _ => by rw [mvPolyEqPoly_7, Polynomial.coeff_C_mul_X_pow]
/-- 化简后证明equivFinAux_4恒等式。 -/
private lemma equivFinEq_4 (g : ℕ) (m : ι →₀ ℕ) :
    equivFinAux_4 g m = ∑ j, m ((Fintype.equivFin ι).symm j) * (g + 1) ^ (j : ℕ) := by
  have := Equiv.sum_comp (Fintype.equivFin ι) fun j =>
      m ((Fintype.equivFin ι).symm j) * (g + 1) ^ (j : ℕ)
  simp only [Equiv.symm_apply_apply] at this
  exact this
/-- 用外延性验证m'恒等式。 -/
private lemma mEq_6 (g : ℕ) {m m' : ι →₀ ℕ} (hm : ∀ i, m i ≤ g) (hm' : ∀ i, m' i ≤ g)
    (h : equivFinAux_4 g m = equivFinAux_4 g m') : m = m' := by
  rw [equivFinEq_4, equivFinEq_4] at h
  have hd := dEq_6 _ _ (fun j => Nat.lt_succ_of_le (hm _))
      (fun j => Nat.lt_succ_of_le (hm' _)) h
  ext i
  simpa using congrFun hd (Fintype.equivFin ι i)
/-- 改写后证明equivFinAux_4的上界。 -/
private lemma equivFinLtCard (g : ℕ) {m : ι →₀ ℕ} (hm : ∀ i, m i ≤ g) :
    equivFinAux_4 g m < (g + 1) ^ Fintype.card ι := by
  rw [equivFinEq_4]
  exact sumLtPow _ fun j => Nat.lt_succ_of_le (hm _)
omit [Fintype ι] in
/-- 由hm推出大小关系。 -/
private lemma logBound_6 {Q : MvPolynomial ι F} {g : ℕ} (hQ : Q.totalDegree ≤ g) :
    ∀ m ∈ Q.support, ∀ i, m i ≤ g :=
  fun _ hm i => (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree Q i).trans hQ)
/-- 改写后证明系数恒等式。 -/
private lemma coeffEq_98 (g : ℕ) {Q : MvPolynomial ι F} (hQ : ∀ m ∈ Q.support, ∀ i, m i ≤ g)
    {m : ι →₀ ℕ} (hm : m ∈ Q.support) : (suppLeCard g Q).coeff (equivFinAux_4 g m) = Q.coeff m := by
  rw [coeffEqSupport_5, Finset.sum_eq_single m]
  · simp
  · intro m' hm' hNeA
    rw [ite_eq_right_iff]
    intro h
    exact absurd (mEq_6 g (hQ m' hm') (hQ m hm) h.symm) hNeA
  · intro h
    exact absurd hm h
/-- 分情形证明系数恒等式。 -/
private lemma coeffEqSupport_6 (g : ℕ) {Q : MvPolynomial ι F} (hQ : ∀ m ∈ Q.support, ∀ i, m i ≤ g)
    (k : ℕ) :
    (suppLeCard g Q).coeff k = 0 ∨ ∃ m ∈ Q.support, k = equivFinAux_4 g m ∧ (suppLeCard g Q).coeff k = Q.coeff m := by
  by_cases h : ∃ m ∈ Q.support, k = equivFinAux_4 g m
  · obtain ⟨m, hm, rfl⟩ := h
    exact Or.inr ⟨m, hm, rfl, coeffEq_98 g hQ hm⟩
  · left
    rw [coeffEqSupport_5]
    exact Finset.sum_eq_zero fun m hm => ite_eq_right_iff.mpr fun hk => absurd ⟨m, hm, hk⟩ h
end Substitution
/-- 以求和定义polynomialMvPoly_28。 -/
private def polynomialMvPoly_28 (D : ℕ) : Polynomial (MvPolynomial (Fin (D + 1)) ℤ) :=
  ∑ k : Fin (D + 1), Polynomial.monomial (k : ℕ) (X k)
/-- 用外延性验证系数恒等式。 -/
private lemma coeffEqAdd_2 (D j : ℕ) :
    (polynomialMvPoly_28 D).coeff j = if h : j < D + 1 then X ⟨j, h⟩ else 0 := by
  rw [polynomialMvPoly_28, Polynomial.finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro k _ hk
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
      intro hkj
      exact absurd (Fin.ext hkj) hk
    · simp
  · exact Finset.sum_eq_zero fun k _ => by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
      intro hkj
      have := k.isLt
      omega
/-- 改写后证明BddDegA。 -/
private lemma boundedDegreeMvPoly {σ : Type} {D : ℕ} (hD : 1 ≤ D) (k : σ) :
    BddDegA D (X k : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hD, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow
/-- 由整数约束推出polynomialMvPoly_28。 -/
private lemma polynomialNatDegreeLeIffCoeffEq {D : ℕ} (hD : 1 ≤ D) : NatDegreeBddDegreeCond D (polynomialMvPoly_28 D) := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_, fun j => ?_⟩
  · rw [coeffEqAdd_2]
    split_ifs
    · omega
    · rfl
  · rw [coeffEqAdd_2]
    split_ifs
    · exact boundedDegreeMvPoly hD _
    · exact ⟨by simp, by simp⟩
/-- 由整数约束推出ht的上界。 -/
private lemma logBound_39 {G : ℕ → ℕ} (hR : Lang.NumFieldPolyCond G) {D : ℕ} (hD : 1 ≤ D) {L : Type}
    [Field L]
    [NumberField L] (q : Polynomial L) (hq : q ≠ 0) (hdegAux : q.natDegree ≤ D) {x : L}
        (hx : q.IsRoot x) :
    ht x ≤ G D * (1 + ∑ k : Fin (D + 1), ht (q.coeff k)) := by
  refine hR D L (Fin (D + 1)) (fun k => q.coeff k) x (polynomialMvPoly_28 D)
      (polynomialNatDegreeLeIffCoeffEq hD) ?_ ?_
  · refine ⟨q.natDegree, ?_⟩
    rw [coeffEqAdd_2]
    split_ifs
    · rw [aeval_X]
      exact Polynomial.leadingCoeff_ne_zero.mpr hq
    · omega
  · rw [polynomialMvPoly_28, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rw [Fin.sum_univ_eq_sum_range (fun k => q.coeff k * x ^ k),
        ← Polynomial.eval_eq_sum_range' (by omega)]
    exact hx
/-- 逐步推得属于support。 -/
private lemma supportBound {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      simp only [MvPolynomial.mem_support_iff, not_not] at ha
      simp [ha]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      simp only [MvPolynomial.mem_support_iff, not_not] at ha
      simp [ha]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact Int.natAbs_add_le _ _
/-- 用归纳法证明属于support。 -/
private lemma supportBound_2 {σ α : Type} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ t ∈ s, f t).support, ((∑ t ∈ s, f t).coeff a).natAbs ≤
      ∑ t ∈ s, ∑ a ∈ (f t).support, ((f t).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (supportBound _ _).trans (Nat.add_le_add_left ih _)
/-- 化简后证明esymm。 -/
private lemma esymmIsHomog (σ : Type) [Fintype σ] (j : ℕ) :
    (esymm σ ℤ j).IsHomogeneous j := by
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  simpa [(Finset.mem_powersetCard.mp hs).2] using
    IsHomogeneous.prod s (fun i => (X i : MvPolynomial σ ℤ)) (fun _ => 1) fun i _ =>
        isHomogeneous_X ℤ i
/-- 逐步推得BddDegA。 -/
private lemma boundedDegreeMvPoly_16 {σ : Type} [Fintype σ] {D j : ℕ} (hσ : Fintype.card σ ≤ D)
    (hj : j ≤ D) :
    BddDegA D (esymm σ ℤ j) := by
  classical
  refine ⟨(esymmIsHomog σ j).totalDegree_le.trans hj, ?_⟩
  rw [esymm_eq_sum_monomial]
  refine (supportBound_2 _ _).trans ?_
  calc _ ≤ ∑ _t ∈ Finset.powersetCard j (Finset.univ : Finset σ), 1 :=
        Finset.sum_le_sum fun t _ => by simp [support_monomial]
    _ = (Fintype.card σ).choose j := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, mul_one]
    _ ≤ 2 ^ Fintype.card σ := Nat.choose_le_two_pow _ _
    _ ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hσ
/-- 改写后证明BddDegA。 -/
private lemma boundedDegreeEsymm {σ : Type} [Fintype σ] {D j : ℕ} (hσ : Fintype.card σ ≤ D)
    (hj : j ≤ D) :
    BddDegA D ((-1) ^ j * esymm σ ℤ j) := by
  obtain ⟨h1, h2⟩ := boundedDegreeMvPoly_16 (j := j) hσ hj
  rcases neg_one_pow_eq_or (MvPolynomial σ ℤ) j with h | h <;> rw [h]
  · rw [one_mul]
    exact ⟨h1, h2⟩
  · rw [neg_one_mul]
    exact ⟨by rwa [totalDegree_neg], by simpa [support_neg, coeff_neg] using h2⟩
/-- 改写后证明乘积不等。 -/
private lemma bNeMul {L : Type} [Field L] {c b a x : L} (h1 : 1 = c * b)
    (hx : x = c * a) :
    b ≠ 0 ∧ b * x = a := by
  refine ⟨fun hb => ?_, ?_⟩
  · rw [hb, mul_zero] at h1
    exact one_ne_zero h1
  · rw [hx, ← mul_assoc, mul_comm b c, ← h1, one_mul]
/-- 用反证法证明系数的上界。 -/
private lemma coeffLeAdd_2 {G : ℕ → ℕ} (hR : Lang.NumFieldPolyCond G) (hQ : NumFieldQuotOfSizeCond G) {D : ℕ}
    (hD : 1 ≤ D)
    {F : Type} [Field F] [NumberField F] (p w : Polynomial F) {h : ℝ} (hp : p ≠ 0)
    (hdegAux : p.natDegree ≤ D)
    (hh : ∀ k, ht (p.coeff k) ≤ h) (hwp : w ∣ p) {k₀ : ℕ} (hk₀ : w.coeff k₀ = 1) (k : ℕ) :
    ht (w.coeff k) ≤ G D * (1 + D * (G D * (1 + (D + 1) * h))) := by
  classical
  have : CharZero p.SplittingField :=
    charZero_of_injective_algebraMap (algebraMap F p.SplittingField).injective
  have : FiniteDimensional ℚ p.SplittingField := Module.Finite.trans F p.SplittingField
  have : NumberField p.SplittingField := ⟨⟩
  have h0 : 0 ≤ h := (valueNonneg_54 _).trans (hh 0)
  have mDifferentiableAt : (0 : ℝ) ≤ G D := Nat.cast_nonneg _
  have hAlgebraMapMvPoly : (0 : ℝ) ≤ G D * (1 + (D + 1) * h) := by positivity
  have hpL : p.map (algebraMap F p.SplittingField) ≠ 0 := Polynomial.map_ne_zero hp
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hk₀
  have hAlgebraMapEq_73 : w.map (algebraMap F p.SplittingField) ∣ p.map (algebraMap F p.SplittingField) :=
    Polynomial.map_dvd _ hwp
  have hsplit : (w.map (algebraMap F p.SplittingField)).Splits :=
    (Polynomial.SplittingField.splits p).of_dvd hpL hAlgebraMapEq_73
  have oneLeExpExp : ∀ x ∈ (p.map (algebraMap F p.SplittingField)).roots, ht x ≤
      G D * (1 + (D + 1) * h) := by
    intro x hx
    have hAlgebraMapEqBy_2 : (p.map (algebraMap F p.SplittingField)).natDegree ≤ D := by
      rw [Polynomial.natDegree_map]
      exact hdegAux
    refine (logBound_39 hR hD _ hpL hAlgebraMapEqBy_2 ((Polynomial.mem_roots hpL).mp hx)).trans ?_
    gcongr
    calc ∑ k : Fin (D + 1), ht ((p.map (algebraMap F p.SplittingField)).coeff k) ≤ ∑ _k :
          Fin (D + 1), h :=
          Finset.sum_le_sum fun k _ => by
            rw [Polynomial.coeff_map, algebraMapEq_142]
            exact hh k
      _ = (D + 1) * h := by simp
  have algebraMapAux_159 : w.natDegree ≤ D := (Polynomial.natDegree_le_of_dvd hwp hp).trans hdegAux
  by_cases hk : k ≤ w.natDegree
  swap
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), valueEqZero_381]
    positivity
  have hNatDegreeEqBy_4 : k₀ ≤ w.natDegree := by
    by_contra hc
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at hk₀
    exact zero_ne_one hk₀
  have hnatImpl : (w.map (algebraMap F p.SplittingField)).natDegree = w.natDegree :=
      Polynomial.natDegree_map _
  have hcard : (w.map (algebraMap F p.SplittingField)).roots.card =
      (w.map (algebraMap F p.SplittingField)).natDegree := hsplit.natDegree_eq_card_roots.symm
  set l := (w.map (algebraMap F p.SplittingField)).roots.toList with hl
  have hvAux : Finset.univ.val.map l.get = (w.map (algebraMap F p.SplittingField)).roots := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hlen : l.length = w.natDegree := by
    rw [hl, Multiset.length_toList, hcard, hnatImpl]
  have hcoeff : ∀ j ≤ w.natDegree, algebraMap F p.SplittingField (w.coeff j) =
      (w.map (algebraMap F p.SplittingField)).leadingCoeff *
        aeval l.get ((-1) ^ (w.natDegree - j) * esymm (Fin l.length) ℤ (w.natDegree - j)) := by
    intro j hj
    rw [← Polynomial.coeff_map, Polynomial.coeff_eq_esymm_roots_of_card hcard (by rwa [hnatImpl]), hnatImpl,
        map_mul,
      map_pow, map_neg, map_one, aeval_esymm_eq_multiset_esymm, hvAux, mul_assoc]
  have hσ : Fintype.card (Fin l.length) ≤ D := by
    rw [Fintype.card_fin, hlen]
    exact algebraMapAux_159
  have hquot : QuotOfSize D l.get (algebraMap F p.SplittingField (w.coeff k)) := by
    have h1 := hcoeff k₀ hNatDegreeEqBy_4
    rw [hk₀, map_one] at h1
    refine ⟨(-1) ^ (w.natDegree - k) * esymm (Fin l.length) ℤ (w.natDegree - k),
      (-1) ^ (w.natDegree - k₀) * esymm (Fin l.length) ℤ (w.natDegree - k₀),
      boundedDegreeEsymm hσ (by omega), boundedDegreeEsymm hσ (by omega), ?_, ?_⟩
    · exact (bNeMul h1 (hcoeff k hk)).1
    · exact (bNeMul h1 (hcoeff k hk)).2
  have hsum : ∑ i, ht (l.get i) ≤ D * (G D * (1 + (D + 1) * h)) := by
    calc ∑ i, ht (l.get i) ≤ ∑ _i : Fin l.length, (G D * (1 + (D + 1) * h) : ℝ) :=
          Finset.sum_le_sum fun i _ => oneLeExpExp _
              (Multiset.mem_of_le (Polynomial.roots.le_of_dvd hpL hAlgebraMapEq_73)
            (Multiset.mem_toList.mp (List.get_mem _ _)))
      _ = l.length * (G D * (1 + (D + 1) * h)) := by simp
      _ ≤ D * (G D * (1 + (D + 1) * h)) := by
          gcongr
          rw [hlen]
          exact_mod_cast algebraMapAux_159
  rw [← algebraMapEq_142 F p.SplittingField]
  refine (hQ D p.SplittingField (Fin l.length) l.get _ hquot).trans ?_
  gcongr
/-- 用归纳法证明乘积的上界。 -/
private lemma addBound_249 {a : ℕ} {G G' : ℕ → ℕ} (hs : MatIsSymmCases a G G') {g D : ℕ} (hD : D ≤ arithmeticAux a g) :
    G D * (1 + D * (D + 1) * G D) ≤ G' g := by
  obtain ⟨⟨hmono, hcastAux⟩, h9Aux⟩ := hs
  have hidAux : ∀ b, b ≤ G b := fun b =>
    ((show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (hcastAux b)
  have hiterImpl : ∀ k b, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => exact fun b => le_rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans (hidAux _)
  have hDy : D ≤ G (G g) := hD.trans ((hcastAux g).trans (hidAux _))
  have mDifferentiableAt : G D ≤ G (G g) := hmono (hD.trans (hcastAux g))
  have aevalEqEvalEval : G (G g) * (1 + G (G g) * (G (G g) + 1) * G (G g)) ≤ (G (G g) + 2) ^ 4 := by
    have : (G (G g) + 2) ^ 4 = G (G g) * (1 + G (G g) * (G (G g) + 1) * G (G g)) +
        (7 * G (G g) ^ 3 + 24 * G (G g) ^ 2 + 31 * G (G g) + 16) := by ring
    rw [this]
    exact Nat.le_add_right _ _
  have hfy : (G (G g) + 2) ^ 4 ≤ arithmeticAux a (G (G g)) := by
    unfold arithmeticAux
    calc (G (G g) + 2) ^ 4 ≤ (a + G (G g) + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (a + G (G g) + 2) ^ (a + 10) ^ 2 :=
        Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
            (Nat.pow_le_pow_left (show 2 ≤ a + 10 by omega) 2))
  calc G D * (1 + D * (D + 1) * G D) ≤ G (G g) *
        (1 + G (G g) * (G (G g) + 1) * G (G g)) := by gcongr
    _ ≤ G (G (G g)) := aevalEqEvalEval.trans (hfy.trans (hcastAux _))
    _ = G^[3] g := rfl
    _ ≤ G^[9] g := by
        rw [show 9 = 6 + 3 from rfl, Function.iterate_add_apply]
        exact hiterImpl 6 _
    _ ≤ G' g := h9Aux g
/-- 由多项式不等式推出乘积的上界。 -/
private lemma addBound_233 {a : ℕ} {G G' : ℕ → ℕ} (hs : MatIsSymmCases a G G') {g D : ℕ}
    (hD : D ≤ arithmeticAux a g) {h : ℝ}
    (hh : 0 ≤ h) : (G D : ℝ) * (1 + D * (G D * (1 + (D + 1) * h))) ≤ G' g * (1 + h) := by
  have hn : ((G D * (1 + D * (D + 1) * G D) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast addBound_249 hs hD
  push_cast at hn
  have hG : (0 : ℝ) ≤ G D := Nat.cast_nonneg _
  have hDr : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  calc (G D : ℝ) * (1 + D * (G D * (1 + (D + 1) * h))) ≤
        (G D : ℝ) * (1 + D * (D + 1) * G D) * (1 + h) := by
        nlinarith [mul_nonneg hG hh, sq_nonneg ((D : ℝ) * G D)]
    _ ≤ G' g * (1 + h) := mul_le_mul_of_nonneg_right hn (by linarith)
/-- 由多项式不等式推出幂的上界。 -/
private lemma powBoundAux_428 (a g : ℕ) : (g + 1) ^ (2 * a + 1) ≤ arithmeticAux a g := by
  unfold arithmeticAux
  calc (g + 1) ^ (2 * a + 1) ≤ (a + g + 2) ^ (2 * a + 1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)
/-- 用反证法证明LangCond_5。 -/
theorem langCond_2 : LangCond_5 := by
  intro a G G' hstepA hR hQ g F ι _ _ _ P W h hι hP hdegAux hcoefA hWP honeA α
  classical
  obtain ⟨α₀, hα₀⟩ := honeA
  have hD : 1 ≤ (g + 1) ^ (2 * a + 1) := Nat.one_le_pow _ _ (Nat.succ_pos g)
  have hPolyGtMap : W ≠ 0 := by
    rintro rfl
    simp at hα₀
  have hNatDegreeEq : W.totalDegree ≤ g := by
    obtain ⟨V, hV⟩ := hWP
    have hV0 : V ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hV
      exact hP hV
    rw [hV, totalDegree_mul_of_isDomain hPolyGtMap hV0] at hdegAux
    omega
  have hPb := logBound_6 hdegAux
  have hsizeAux_2 := logBound_6 hNatDegreeEq
  have hexpAux : ∀ m : ι →₀ ℕ, (∀ i, m i ≤ g) → equivFinAux_4 g m < (g + 1) ^ (2 * a + 1) := fun m hm =>
    (equivFinLtCard g hm).trans_le (Nat.pow_le_pow_right (Nat.succ_pos g) hι)
  have hp : suppLeCard (F := F) g P ≠ 0 := by
    obtain ⟨m, hm⟩ : ∃ m, m ∈ P.support := by
      by_contra hc
      push Not at hc
      exact hP (MvPolynomial.ext _ _ fun m => by simpa using hc m)
    intro h0
    have := coeffEq_98 g hPb hm
    rw [h0, Polynomial.coeff_zero] at this
    exact (MvPolynomial.mem_support_iff.mp hm) this.symm
  have hpdeg : (suppLeCard (F := F) g P).natDegree ≤ (g + 1) ^ (2 * a + 1) := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rcases coeffEqSupport_6 g hPb N with h0 | ⟨m, hm, rfl, _⟩
    · exact h0
    · exact absurd hN (not_lt.mpr (hexpAux m (hPb m hm)).le)
  have listHeightLog : 0 ≤ h := (valueNonneg_54 _).trans (hcoefA 0)
  have hph : ∀ k, ht ((suppLeCard (F := F) g P).coeff k) ≤ h := fun k => by
    rcases coeffEqSupport_6 g hPb k with h0 | ⟨m, _, _, he⟩
    · rw [h0, valueEqZero_381]
      exact listHeightLog
    · rw [he]
      exact hcoefA m
  have hSupportEqMvPoly : α₀ ∈ W.support := MvPolynomial.mem_support_iff.mpr (by rw [hα₀]; exact one_ne_zero)
  have hk₀ : (suppLeCard (F := F) g W).coeff (equivFinAux_4 g α₀) = 1 := by
    rw [coeffEq_98 g hsizeAux_2 hSupportEqMvPoly, hα₀]
  have key := coeffLeAdd_2 hR hQ hD _ _ hp hpdeg hph (map_dvd (suppLeCard g) hWP) hk₀
  have hnum := addBound_233 hstepA (powBoundAux_428 a g) listHeightLog
  by_cases hα : α ∈ W.support
  · rw [← coeffEq_98 g hsizeAux_2 hα]
    exact (key _).trans (by exact_mod_cast hnum)
  · rw [MvPolynomial.notMem_support_iff.mp hα, valueEqZero_381]
    positivity
end Arithmetic.V.SubIffFam
end
end
end

/- P.M25510 -/
/- 估计本原元与范数形式所需的参数。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial AbcStatement Arithmetic.V.EffectiveForm Arithmetic.One
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Arithmetic.V.RationalAbc (elimPadicNorm)
open Fintype (card)
/-- 汇集γ、c等数据。 -/
structure IsAlgClosedCharZeroCond_2 (σ : Type) (r : ℕ) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  c : γ → ℚ
  s : ℕ
  e : Fin s ↪ σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ
  ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ
/-- 取projectionType25510为T。 -/
private abbrev projectionType25510 {T : Sort*} (_ : T) := T
/-- 给出projectionType25510的实例。 -/
instance : projectionType25510 @IsAlgClosedCharZeroCond_2.fintype := @IsAlgClosedCharZeroCond_2.fintype
namespace IsAlgClosedCharZeroCond_2
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : IsAlgClosedCharZeroCond_2 σ r)
/-- 要求card的上界。 -/
def CardAbs (g : ℕ) : Prop := card 𝓛.γ ≤ g ∧ (∀ i, BddDegA g (𝓛.R i)) ∧ ∀ i, BddDegA g (𝓛.ρ i)
/-- 取height为1 + ∑ k, ht (𝓛.c k)。 -/
def height : ℝ := 1 + ∑ k, ht (𝓛.c k)
end IsAlgClosedCharZeroCond_2
variable (a : ℕ) (G : ℕ → ℕ)
end Arithmetic.V.SubIffFam
end
end
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm
open Arithmetic.V.RationalAbc (elimPadicNorm)
open Fintype (card)
/-- 汇集W、B等数据。 -/
structure FldZeroZero (γ : Type) (s : ℕ) (ι : Type) where
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  monic : W.Monic
namespace FldZeroZero
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ}
  (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)
/-- 以求和定义val5。 -/
def val5 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  let d := fun h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) =>
    ∑ k, z k * evalDerivation c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))
  d f - evalDerivation c t ϑ (Polynomial.derivative f) * d 𝒮.W / evalDerivation c t ϑ
      (Polynomial.derivative 𝒮.W)
/-- 由比值定义valuationEq_9。 -/
def valuationEq_9 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) : S :=
  𝒮.val5 c t ϑ z (𝒮.A l) / evalDerivation c t ϑ (𝒮.A l) - 𝒮.val5 c t ϑ z 𝒮.B / evalDerivation c t ϑ 𝒮.B
/-- 逐点定义adjugateEqPerm。 -/
def adjugateEqPerm (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) : S :=
  (Matrix.of fun j i => 𝒮.valuationEq_9 c t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det
end FldZeroZero
variable (a : ℕ) (G : ℕ → ℕ)
end Arithmetic.V.SubIffFam
end
end
end

/- P.M31144 -/
/- 估计本原元与范数形式所需的参数。 -/
section
namespace Arithmetic.V.SubIffFam
open Arithmetic.V.EffectiveForm
/-- 汇集bGt、height等数据。 -/
structure BGtHeightRootFramesData : Prop where
  bGt : MonotoneCondCond
  height : IntermediateFieldSubmodMatrixData NumFieldQuotOfSizeCond
  root : IntermediateFieldSubmodMatrixData Lang.NumFieldPolyCond
  kernel : IntermediateFieldSubmodMatrixData MvPolyCardCond_10
  inverse : IntermediateFieldSubmodMatrixData PolyMvPolyCond_3
  parameters : LangCond_4
  factor : LangCond_5
  generator : ArithCond_10
  model : ArithCond_21
variable (s : BGtHeightRootFramesData) (a : ℕ)
include s
/-- 由s.bGt推出exLogCard。 -/
theorem bGtSuccPos {P : (ℕ → ℕ) → Prop} (h : IntermediateFieldSubmodMatrixData P) (j : ℕ) : P (exLogCard a (j + 1)) :=
  h a _ _ (bGtPowLePowRight s.bGt j.succ_pos)
/-- 由整数约束推出CharZeroMvPolyCond_4。 -/
theorem parametersBGt (j : ℕ) : CharZeroMvPolyCond_4 a (exLogCard a (j + 2)) :=
  s.parameters a _ _ (bGtPowLePowRight (i := 1) s.bGt (by omega)) (bGtSuccPos s a s.kernel 0)
/-- 由s.generator推出IsHomogGenCond_2。 -/
theorem generatorBGt : IsHomogGenCond_2 a (exLogCard a 3) :=
  s.generator a _ _ (bGtPowLePowRight (i := 2) s.bGt) (bGtSuccPos s a s.height 1)
      (parametersBGt s a 0)
    (s.factor a _ _ (bGtPowLePowRight (i := 1) s.bGt) (bGtSuccPos s a s.root 0)
        (bGtSuccPos s a s.height 0))
/-- 由s.model推出ChainValid。 -/
theorem arithmeticAux_32 (lift : EffectiveLogDerivatives.TopologicalSpaceENNRealCond.CharZeroPointCond)
    (free : MvPolyPolyRootClsData.CharZeroIntermediateFieldCond_8)
    (covers : MvPolyPolyRootClsData.MvPolyPolyCond) : ChainValid (exLogCard a 4) (NumFieldMvPolyCond_7 a) := fun _ h =>
  s.model lift free covers a _ _ (stepEqTop_2 s.bGt h) (bGtSuccPos s a s.height 2)
      (parametersBGt s a 1)
    (generatorBGt s a) (bGtSuccPos s a s.inverse 2)
end Arithmetic.V.SubIffFam
end

/- P.M53365 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.One
open MvPolynomial NumberField APF APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
open Arithmetic.V.WittTaylorExpansion (IsPointAux)
open Arithmetic.submoduleMatrix.Core (BinGauss)
section MatrixDetCarrier
variable {ι S : Type} [CommRing S] {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι)
/-- 由M.submatrix构造lead。 -/
def lead (i : Fin (n + 1)) : S := (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)).det
/-- 由lead构造adjugateEqPerm。 -/
def adjugateEqPerm (i : Fin n) (l : ι) : S := lead M (Function.update τ i l) i.succ
end MatrixDetCarrier
/-- 要求所需的τ存在。 -/
def AbsValMatrixCond : Prop := ∀ (L ι : Type) [Field L] (w : AbsoluteValue L ℝ) (n : ℕ)
    (M : Matrix ι (Fin n) L) (τ₀ : Fin n ≃ ι),
  lead M τ₀ (Fin.last n) ≠ 0 → ∃ τ : Fin n ≃ ι, (∀ i, lead M τ i ≠ 0) ∧ ∀ i : Fin n,
    (∀ l, w (adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ)) ∧ ∀ B : ℝ, (∀ l, w (M l i) ≤ B) →
      w (lead M τ i.succ) ≤ 2 ^ n * B * w (lead M τ i.castSucc) ∧
        (IsNonarchimedean w → w (lead M τ i.succ) ≤ B * w (lead M τ i.castSucc))
/-- 要求所需的c存在。 -/
def MatrixLeadCond_2 : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L) (τ : Fin n → ι)
    (i : Fin n),
  lead M τ i.castSucc ≠ 0 → ∃ c : Fin n → L, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧
    ∀ l, adjugateEqPerm M τ i l = lead M τ i.castSucc * ∑ j, M l j * c j
/-- 汇集x、V等数据。 -/
structure PrimeSubfieldCond (ι : Type) (s s' r' : ℕ) (S : Type) where
  x : ι → S
  V : ι → Fin s → S
  A : ι → Fin s' → S
  ν : ι → Fin r' → S
/-- 逐点定义map。 -/
def PrimeSubfieldCond.map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : PrimeSubfieldCond ι s s' r' S) :
    PrimeSubfieldCond ι s s' r' S' :=
  ⟨fun l => f (z.x l), fun l a => f (z.V l a), fun l a => f (z.A l a), fun l a => f (z.ν l a)⟩
/-- 汇集kind、real等数据。 -/
structure EtaleCoord (σ : Type) (s s' r : ℕ) where
  kind : Fin 3
  real : Bool
  e : σ ⊕ Fin r → ℤ
  i₀ : σ ⊕ Fin r
  τ : Fin (s + r) ≃ σ ⊕ Fin r
  B : Fin s' → σ ⊕ Fin r
namespace EtaleCoord
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : EtaleCoord σ s s' r) {S : Type}
  [CommRing S]
  (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' S)
/-- 要求κ.e等条件同时成立。 -/
def ShiftCond (W : ℕ) : Prop := (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧
    (κ.kind = 1 → κ.e κ.i₀ ≠ 0)
/-- 以求和定义valuationEqOne_2。 -/
def valuationEqOne_2 (D W : ℕ) : ℕ := ![0, D + 2 * ∑ l, (κ.e l).natAbs, W + ∑ l, (κ.e l).natAbs] κ.kind
/-- 按条件分段定义fmA。 -/
def fmA : Matrix (σ ⊕ Fin r) (Fin (s + r)) S := fun l c =>
  let col := fun l => Fin.append (z.V l) (fun j => if l = .inr j then (1 : S) else 0) c
  if κ.kind = 1 ∧ l ≠ κ.i₀ then κ.e κ.i₀ * col l - κ.e l * col κ.i₀ else col l
/-- 取mvPolyAux_31为lead (κ.fmA z) κ.τ i。 -/
def mvPolyAux_31 (i : Fin (s + r + 1)) : S := lead (κ.fmA z) κ.τ i
/-- 逐点定义algMap。 -/
def algMap : S := (Matrix.of fun i j => z.A (κ.B i) j).det
/-- 按条件分段定义radial。 -/
def radial (i : ℕ) : ℤ := if κ.kind = 1 ∧ (κ.τ.symm κ.i₀ : ℕ) < i then 1 else 0
/-- 定义evalE2的取值规则。 -/
def evalE2 : LeadCarrier (σ ⊕ Fin r) r' r → S × S × ℤ × ℤ
  | .inl (.inl (.inl none)) => (1, 1, 1, 0)
  | .inl (.inl (.inl (some l))) => (z.x l, 1, -κ.e l, 0)
  | .inl (.inl (.inr l)) => (1, z.x l, κ.e l + if κ.kind = 2 then 1 else 0, 0)
  | .inl (.inr (none, .inl _)) => (0, 1, 0, 0)
  | .inl (.inr (some l, .inl a)) => ((if κ.kind = 1 then (κ.e κ.i₀ : S) else 1) *
      lead (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a))
        (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _), κ.algMap z, 0, 1)
  | .inl (.inr (none, .inr j)) => (if κ.kind =
                                    1 then adjugateEqPerm (κ.fmA z) κ.τ (j.natAdd s) κ.i₀ else 0,
      κ.mvPolyAux_31 z (j.natAdd s).succ, 1 - κ.radial (s + j + 1), 0)
  | .inl (.inr (some l, .inr j)) => (if κ.kind = 1 ∧ l =
                                      κ.i₀ then 0 else adjugateEqPerm (κ.fmA z) κ.τ (j.natAdd s) l,
      κ.mvPolyAux_31 z (j.natAdd s).succ, κ.radial (s + j) - κ.radial (s + j + 1), 0)
  | .inr none => (1, 1, 0, 1)
  | .inr (some j) => (κ.mvPolyAux_31 z (j.natAdd s).succ,
                       (if κ.real then 2 ^ (s + r) else 1) * κ.mvPolyAux_31 z (j.natAdd s).castSucc,
      κ.radial (s + j + 1) - κ.radial (s + j), 0)
/-- 以乘积定义mvP4。 -/
def mvP4 (D W l' : ℕ) : S × S × ℤ × ℤ :=
  ((∏ l, z.x l) ^ D * κ.mvPolyAux_31 z (Fin.last _) ^ l', κ.mvPolyAux_31 z ⟨s, by omega⟩ ^ l',
    l' * (κ.radial (s + r) - κ.radial s) - κ.valuationEqOne_2 D W, -(card (σ ⊕ Fin r) * (D + 1) : ℕ))
/-- 要求κ.ShiftCond等条件同时成立。 -/
def Regular (W : ℕ) : Prop := κ.ShiftCond W ∧ IsUnit (κ.algMap z) ∧ ∀ i, IsUnit (κ.mvPolyAux_31 z i)
end EtaleCoord
/-- 汇集ε、name等数据。 -/
structure NameKind (σ : Type) (s s' r r' : ℕ) (Φ ψ : Type) where
  ε : Fin s ≃ σ
  name : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' (Option Φ)
  span : σ → Fin s' ⊕ Fin r'
  chartA : ψ → EtaleCoord σ s s' r
  classes : WittVectorData Φ (Bool × Bool) ψ (LeadCarrier (σ ⊕ Fin r) r' r)
/-- 要求乘积恒等式。 -/
def IdealSpanCond {Φ S : Type} [CommRing S] (v : Φ → S) (b : Bool) (μ : Option (Φ × (Bool × Bool → ℤ)))
    (y : S × S × ℤ × ℤ) :
    Prop := μ.elim (y.1 = 0) fun μ =>
  y.2.1 * v μ.1 = y.1 ∧ μ.2 = Pi.single (false, b) y.2.2.1 + Pi.single (true, b) y.2.2.2
/-- 要求和式恒等式。 -/
def NameKind.MatPosBits {σ Φ ψ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r r' : ℕ} (𝓛 : IsAlgClosedCharZeroCond_2 σ r)
    (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (δ D W l' : ℕ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
    (v : Φ → S) : Prop :=
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      derivationAux_2 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  ((∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, derivationAux_2 c z.x (𝓛.ρ i) = 0 ∧ (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) ∧
    IsUnit (eval z.x (matrixDependent fun i => subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, derivationAux_2 c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else derivationAux_2 c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det) ∧
  ((∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
      (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, derivationAux_2 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det) ∧
  ∀ f, (𝒩.chartA f).Regular z W ∧ IdealSpanCond v (𝒩.chartA f).real (some (𝒩.classes.β f))
      ((𝒩.chartA f).mvP4 z D W l') ∧
    ∀ i, IdealSpanCond v (𝒩.chartA f).real (𝒩.classes.z f i) ((𝒩.chartA f).evalE2 z i)
/-- 要求InjectiveAlgeCond。 -/
def ModelIdealCond_8 : Prop := ∀ (σ γ Φ ψ : Type) [Fintype σ] [DecidableEq σ] (s r r' K δ l y l' : ℕ)
    (𝓛 : IsAlgClosedCharZeroCond_2 σ r)
  (𝓜 : BinGauss γ 𝓛.s Φ Unit) (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (j : 𝓛.γ → γ)
  (I : Ideal (MvPolynomial γ ℤ)),
  let D := l + 10 * K + 10
  let W := K * 2 ^ l * D
  0 < r → s + r ≤ K → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → l' + (r - 1) * (D + 1) =
      r * (l - y - 4) →
  (∀ (S : Type) [CommRing S] (c : γ → S) T Θ (v : Φ → S), AevalCond_2 I c → IsPointAux 𝓜 c T Θ v →
    𝒩.MatPosBits 𝓛 δ D W l' (c ∘ j) T v) →
  ∀ (p : ℕ) [Fact p.Prime], W < p → ∀ c, AevalCond_2 I c →
      InjectiveAlgeCond 𝓜 𝒩.classes p (2 ^ l + 1) c (20 * K * W)
/-- 要求ModelIdealCond_8。 -/
def EtaleCoordinatesCond_6 : Prop :=
  UniformlyEncardCond.PrimeCharPCond_2 → MatrixLeadCond_2 → PrimeCharPCond_24 → PrimeCharPCond_9 → PrimeCharPCond_7 → ModelIdealCond_8
end Arithmetic.One
end
end
section
namespace Arithmetic.One
open Matrix
section
variable {L ι : Type} [Field L] {n : ℕ} (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (i : Fin n)
/-- 由定义得和式恒等式。 -/
theorem castLEEqSum {m : ℕ} (h : m ≤ n) (f : Fin n → L) (hf : ∀ j : Fin n, m ≤ j → f j = 0) :
    ∑ b : Fin m, f (b.castLE h) = ∑ j, f j :=
  Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _
    (fun j hj => hf j (not_lt.1 fun hl => hj ⟨⟨j, hl⟩, rfl⟩)) fun _ => rfl
/-- 用外延性验证adjugateEqPerm恒等式。 -/
theorem evalEq_15 {c : Fin n → L} (h₁ : c i = 1) (h₂ : ∀ j, i < j → c j = 0)
    (h₃ : ∀ a < i, ∑ j, M (τ a) j * c j = 0) (l : ι) :
    adjugateEqPerm M τ i l = lead M τ i.castSucc * ∑ j, M l j * c j := by
  let P : Matrix (Fin (i + 1)) (Fin (i + 1)) L :=
      M.submatrix (Function.update τ i l ∘ Fin.castLE i.2) (Fin.castLE i.2)
  have key := det_updateCol_sum P (Fin.last i) fun b => c (b.castLE i.2)
  have row : ∀ a : Fin i, Function.update τ i l (Fin.castLE i.2 a.castSucc) =
      τ (Fin.castLE i.2.le a) := fun a =>
    Function.update_of_ne (Fin.ne_of_val_ne a.2.ne) _ _
  have col : ∀ a, ∑ b, c (Fin.castLE i.2 b) • P a b = ∑ j,
      M (Function.update τ i l (Fin.castLE i.2 a)) j * c j := fun a => by
    rw [← castLEEqSum i.2 _ fun j hj => by rw [h₂ j hj, mul_zero]]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [show c (Fin.castLE i.2 (Fin.last i)) = 1 from h₁, one_smul, det_succ_column _ (Fin.last _),
      Fin.sum_univ_castSucc,
    Finset.sum_eq_zero fun a _ => by rw [updateCol_self, col, row, h₃ _ a.2, mul_zero, zero_mul],
                                       zero_add, updateCol_self,
    col, show Fin.castLE i.2 (Fin.last i) = i from rfl, Function.update_self,
        Even.neg_one_pow ⟨_, rfl⟩, one_mul,
    Fin.succAbove_last] at key
  refine key.symm.trans ((mul_comm _ _).trans (congrArg (· * _) (congrArg det ?_)))
  ext a b
  rw [submatrix_apply, updateCol_ne (Fin.castSucc_lt_last b).ne]
  exact congrArg (M · _) (row a)
/-- 改写后证明adjugateEqPerm恒等式。 -/
theorem leadEq_4 : adjugateEqPerm M τ i (τ i) = lead M τ i.succ := by rw [adjugateEqPerm, Function.update_eq_self]
/-- 改写后证明所需的c存在。 -/
theorem sumEq_31 (h : lead M τ i.castSucc ≠ 0) :
    ∃ c : Fin n → L, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧ ∀ a < i, ∑ j, M (τ a) j * c j = 0 := by
  let N : Matrix (Fin i) (Fin i) L := M.submatrix (τ ∘ Fin.castLE i.2.le) (Fin.castLE i.2.le)
  obtain ⟨d, hd⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 (Ne.isUnit h))
    fun a => -M (τ (a.castLE i.2.le)) i
  refine ⟨fun j => (if h : j < i then d ⟨j, h⟩ else 0) + if j = i then 1 else 0, by simp,
    fun j hj => by simp [hj.ne', hj.not_gt], fun a ha => ?_⟩
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  rw [← castLEEqSum i.2.le _ fun j hj => by
      rw [dif_neg (show ¬ j < i from not_lt.2 hj), mul_zero], add_eq_zero_iff_eq_neg]
  exact (Finset.sum_congr rfl fun b _ => by
      rw [dif_pos (show Fin.castLE i.2.le b < i from b.2)]; rfl).trans (congrFun hd ⟨a, ha⟩)
end
/-- 由h₁推出MatrixLeadCond_2。 -/
theorem sumEqEvalEq : MatrixLeadCond_2 := fun _ _ _ _ M τ i h =>
  let ⟨c, h₁, h₂, h₃⟩ := sumEq_31 M τ i h
  ⟨c, h₁, h₂, evalEq_15 M τ i h₁ h₂ h₃⟩
/-- 用归纳法证明AbsValMatrixCond。 -/
theorem aEqEmpty : AbsValMatrixCond := by
  classical
  intro L ι _ w n M τ₀ h₀
  have := Finite.of_equiv _ τ₀
  have : Nonempty (Fin n ≃ ι) := ⟨τ₀⟩
  obtain ⟨τ, hτ⟩ := Finite.exists_max fun τ : Fin n ≃ ι => toLex fun i : Fin n =>
      w (lead M τ i.succ)
  have congr : ∀ (τ τ' : Fin n → ι) (i : Fin (n + 1)), (∀ a : Fin n, (a : ℕ) < i → τ a = τ' a) →
      lead M τ i = lead M τ' i :=
    fun τ τ' i h => congrArg (fun f => (M.submatrix f _).det) (funext fun a => h _ a.2)
  have mLeN_3 : ∀ i a : Fin n, i ≤ a → w (adjugateEqPerm M τ i (τ a)) ≤ w (lead M τ i.succ) :=
      fun i a hia => by
    have low : ∀ b < i, ((Equiv.swap i a).trans τ) b = τ b := fun b hb => by
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hb.ne (hb.trans_le hia).ne]
    refine not_lt.1 fun hlt => (hτ ((Equiv.swap i a).trans τ)).not_gt ⟨i, fun j hj => congrArg w
      (congr _ _ _ fun b hb => (low b (lt_of_le_of_lt (Nat.le_of_lt_succ hb) hj)).symm),
          hlt.trans_eq (congrArg w ?_)⟩
    refine congr _ _ _ fun b hb => ?_
    rcases (show b ≤ i from Nat.le_of_lt_succ hb).eq_or_lt with rfl | hb
    · rw [Function.update_self, Equiv.trans_apply, Equiv.swap_apply_left]
    · rw [Function.update_of_ne hb.ne, low b hb]
  have step : ∀ i : Fin n, lead M τ i.castSucc ≠ 0 → lead M τ i.succ ≠ 0 ∧ ∀ l, w (adjugateEqPerm M τ i l) ≤
      w (lead M τ i.succ) := by
    intro i h
    obtain ⟨c, h₁, h₂, h₃⟩ := sumEq_31 M τ i h
    have le : ∀ l, w (adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ) := fun l => by
      obtain ⟨a, rfl⟩ := τ.surjective l
      rcases lt_or_ge a i with ha | ha
      · rw [evalEq_15 M τ i h₁ h₂ h₃, h₃ a ha, mul_zero, map_zero]
        exact w.nonneg _
      · exact mLeN_3 i a ha
    refine ⟨fun e => one_ne_zero (h₁.symm.trans
        (congrFun (eq_zero_of_mulVec_eq_zero h₀ (v := c) (funext fun a => ?_)) i)), le⟩
    have := le (τ₀ a)
    rw [e, map_zero, evalEq_15 M τ i h₁ h₂ h₃] at this
    exact (mul_eq_zero.1 (w.eq_zero.1 (le_antisymm this (w.nonneg _)))).resolve_left h
  have ne : ∀ i, lead M τ i ≠ 0 := Fin.induction (det_fin_zero.trans_ne one_ne_zero) fun i h =>
      (step i h).1
  refine ⟨τ, ne, fun i => ⟨(step i (ne _)).2, fun B hB => ?_⟩⟩
  have red : ∀ j : ℕ, j ≤ i → ∃ c : Fin n → L, c i = 1 ∧ (∀ k, i < k → c k = 0) ∧
      (∀ a : Fin n, (a : ℕ) < j → ∑ k, M (τ a) k * c k = 0) ∧ ∀ l, w (∑ k, M l k * c k) ≤
          2 ^ j * B ∧
        (IsNonarchimedean w → w (∑ k, M l k * c k) ≤ B) := by
    intro j
    induction j with
    | zero =>
      exact fun _ => ⟨Pi.single i 1, by simp, fun k hk => by simp [hk.ne'], fun _ h =>
          absurd h (Nat.not_lt_zero _),
        fun l => by simp [Pi.single_apply, hB l]⟩
    | succ j ih =>
      intro hj
      obtain ⟨c, h₁, h₂, h₃, h₄⟩ := ih (by omega)
      let j' : Fin n := ⟨j, by omega⟩
      obtain ⟨d, d₁, d₂, d₃⟩ := sumEq_31 M τ j' (ne _)
      have hd := evalEq_15 M τ j' d₁ d₂ d₃
      have e : ∀ l, ∑ k, M l k * (c k - (∑ k, M (τ j') k * c k) *
          (lead M τ j'.castSucc / lead M τ j'.succ) * d k) =
          ∑ k, M l k * c k + -((∑ k, M (τ j') k * c k) * (adjugateEqPerm M τ j' l / lead M τ j'.succ)) :=
              fun l => by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (M l _), ← Finset.mul_sum, hd]
        ring
      have b : ∀ l, w (-((∑ k, M (τ j') k * c k) * (adjugateEqPerm M τ j' l / lead M τ j'.succ))) ≤
          w (∑ k, M (τ j') k * c k) :=
        fun l => by
          rw [w.map_neg, map_mul, map_div₀]
          exact mul_le_of_le_one_right (w.nonneg _)
              (div_le_one_of_le₀ ((step j' (ne _)).2 l) (w.nonneg _))
      refine ⟨fun k => c k - (∑ k, M (τ j') k * c k) *
          (lead M τ j'.castSucc / lead M τ j'.succ) * d k,
        by simp only [h₁, d₂ i hj, mul_zero, sub_zero],
        fun k hk => by simp only [h₂ k hk, d₂ k (lt_trans hj hk), mul_zero, sub_zero], fun a ha =>
                         ?_, fun l => ?_⟩
      · rw [e]
        rcases (show a ≤ j' from Nat.le_of_lt_succ ha).eq_or_lt with rfl | ha
        · rw [leadEq_4, div_self (ne _), mul_one, add_neg_cancel]
        · rw [h₃ a ha, hd, d₃ a ha, mul_zero, zero_div, mul_zero, neg_zero, add_zero]
      · rw [e, pow_succ]
        exact ⟨(w.add_le _ _).trans (by linarith [(h₄ l).1, (h₄ (τ j')).1, b l]),
          fun hw => (hw _ _).trans (max_le ((h₄ l).2 hw) ((b l).trans ((h₄ _).2 hw)))⟩
  obtain ⟨c, h₁, h₂, h₃, h₄⟩ := red i le_rfl
  rw [← leadEq_4, evalEq_15 M τ i h₁ h₂ h₃, map_mul, mul_comm]
  exact ⟨mul_le_mul_of_nonneg_right ((h₄ _).1.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two i.2.le)
    ((w.nonneg _).trans (hB (τ i))))) (w.nonneg _), fun hw =>
        mul_le_mul_of_nonneg_right ((h₄ _).2 hw) (w.nonneg _)⟩
end Arithmetic.One
end
end

/- P.M25236 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.MatFld
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.One
/-- 要求求值为零。 -/
def MvPolyBddDegreeCond_3 (g : ℕ) {ι K S : Type} [CommRing K] [CommRing S] (y : ι → K) (w : ι → S) : Prop :=
  ∀ h : MvPolynomial ι ℤ, BddDegA g h → aeval y h = 0 → aeval w h = 0
/-- 由Fin构造ArHyperbolicCarrier。 -/
abbrev ArHyperbolicCarrier (ι : Type) (s s' r' : ℕ) : Type := ι ⊕ ι × Fin s ⊕ ι × Fin s' ⊕ ι × Fin r'
/-- 定义evalEqUniv的取值规则。 -/
def evalEqUniv {ι S : Type} {s s' r' : ℕ} (z : PrimeSubfieldCond ι s s' r' S) : ArHyperbolicCarrier ι s s' r' → S
  | .inl l => z.x l
  | .inr (.inl (l, a)) => z.V l a
  | .inr (.inr (.inl (l, a))) => z.A l a
  | .inr (.inr (.inr (l, a))) => z.ν l a
/-- 逐点定义mvPolyAux_83。 -/
def mvPolyAux_83 (ι : Type) (s s' r' : ℕ) : PrimeSubfieldCond ι s s' r' (MvPolynomial (ArHyperbolicCarrier ι s s' r') ℤ) :=
  ⟨fun l => X (.inl l), fun l a => X (.inr (.inl (l, a))), fun l a => X (.inr (.inr (.inl (l, a)))),
    fun l a => X (.inr (.inr (.inr (l, a))))⟩
/-- 用幂运算定义arithmeticVariants_3。 -/
def arithmeticVariants_3 (N s' W : ℕ) : ℕ := 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1)
/-- 由l'构造该量。 -/
def arithmeticAbelianHeights_6 (N W D l' : ℕ) : ℕ := (N + 2) * (W + N + 2) * (D + l' + 2)
/-- 取arithmeticVariants_2为(N + 1) * (2 * g + N + 2)。 -/
def arithmeticVariants_2 (N g : ℕ) : ℕ := (N + 1) * (2 * g + N + 2)
/-- 由l'构造arithmeticVariants。 -/
def arithmeticVariants (N g W D l' : ℕ) : ℕ := 4 * (arithmeticAbelianHeights_6 N W D l' + arithmeticVariants_2 N g + N * N + 4)
end Arithmetic.Variants.PrAxioms.MatFld
end
end
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.MatFld
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
/-- 要求QuotOfSize。 -/
def MvPolyQuotOfSizeCond : Prop := MvPolyBddDegreeCond →
    ∀ (g e : ℕ) (τ Ψ K : Type) [Fintype Ψ] [Field K] (w : τ → K)
  (q : Ψ → K) (P Q : MvPolynomial (τ ⊕ Ψ) ℤ), (∀ f, QuotOfSize e w (q f)) → BddDegA g P →
      BddDegA g Q →
  aeval (Sum.elim w q) Q ≠ 0 →
    QuotOfSize (2 * (g + 1) * (card Ψ * e + 1)) w (aeval (Sum.elim w q) P / aeval (Sum.elim w q) Q)
/-- 要求Sum.elim。 -/
def NumDenCond : Prop := MvPolyBddDegreeCond →
    ∀ (g e : ℕ) (τ Ψ K S : Type) [Fintype Ψ] [Field K] [CommRing S]
  (y : τ → K) (w : τ → S) (num den : Ψ → MvPolynomial τ ℤ) (q : Ψ → K) (q' : Ψ → S),
  (∀ f, BddDegA e (num f) ∧ BddDegA e (den f)) →
      (∀ f, aeval y (den f) ≠ 0 ∧ aeval y (den f) * q f = aeval y (num f)) →
  (∀ f, IsUnit (aeval w (den f)) ∧ aeval w (den f) * q' f = aeval w (num f)) →
  MvPolyBddDegreeCond_3 (2 * (g + 1) * (card Ψ * e + 1)) y w → MvPolyBddDegreeCond_3 g (Sum.elim y q) (Sum.elim w q')
/-- 要求QuotOfSize。 -/
def MatrixMvPolyCond_2 : Prop := MvPolyBddDegreeCond → ∀ (g : ℕ) (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Field K]
    (w : τ → K)
  (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (y : ι → K),
      (∀ i j, BddDegA g (M i j)) →
  (∀ i, BddDegA g (b i)) → (∀ u : ι → K, (∀ i, ∑ j, aeval w (M i j) * u j = 0) → u = 0) →
  (∀ i, ∑ j, aeval w (M i j) * y j = aeval w (b i)) → ∀ j,
      QuotOfSize ((card ι + 1) * (g + card ι + 1)) w (y j)
/-- 要求κ.mvPolyAux_31等条件同时成立。 -/
def EtaleCoordinatesEvalEq : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ)
    (κ : EtaleCoord σ s s' r)
  (S S' : Type) [CommRing S] [CommRing S'] (f : S →+* S') (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' S),
  (∀ i, κ.mvPolyAux_31 (z.map f) i = f (κ.mvPolyAux_31 z i)) ∧ κ.algMap (z.map f) = f (κ.algMap z) ∧
    (∀ i, κ.evalE2 (z.map f) i = Prod.map f (Prod.map f id) (κ.evalE2 z i)) ∧
    κ.mvP4 (z.map f) D W l' = Prod.map f (Prod.map f id) (κ.mvP4 z D W l')
/-- 要求mvPolyAux_83等条件同时成立。 -/
def EtaleCoordinatesCardCond_2 : Prop := MvPolyBddDegreeCond → ∀ (σ : Type) [Fintype σ] [DecidableEq σ]
    (s s' r r' D W l' : ℕ)
  (κ : EtaleCoord σ s s' r), s' ≤ card σ → κ.ShiftCond W →
  let z := mvPolyAux_83 (σ ⊕ Fin r) s s' r'
  let b := arithmeticAbelianHeights_6 (card σ + r) W D l'
  (∀ i, BddDegA b (κ.mvPolyAux_31 z i)) ∧ BddDegA b (κ.algMap z) ∧
    (∀ i, BddDegA b (κ.evalE2 z i).1 ∧ BddDegA b (κ.evalE2 z i).2.1) ∧
    BddDegA b (κ.mvP4 z D W l').1 ∧ BddDegA b (κ.mvP4 z D W l').2.1
/-- 要求EtaleCoord等条件同时成立。 -/
def EtaleCoordinatesShiftCond : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ),
  {κ : EtaleCoord σ s s' r | κ.ShiftCond W}.Finite ∧
    Set.ncard {κ : EtaleCoord σ s s' r | κ.ShiftCond W} ≤ arithmeticVariants_3 (card σ + r) s' W
end Arithmetic.Variants.PrAxioms.MatFld
end
end
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.MatFld
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One Arithmetic.V.WittTaylorExpansion
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)
/-- 用幂运算定义arithmeticVariants_5。 -/
def arithmeticVariants_5 (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (arithmeticVariants_3 N s' W + 1)
/-- 用幂运算定义arithmeticVariants_4。 -/
def arithmeticVariants_4 (N g W D l' : ℕ) : ℕ :=
  100 * (arithmeticAbelianHeights_6 N W D l' + arithmeticVariants_2 N g + 3) * (N + 1) ^ 2 * (arithmeticVariants_2 N g + g + 2)
/-- 定义mvPolyAux_104的取值规则。 -/
def mvPolyAux_104 {σ : Type} {r : ℕ} (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)
end Arithmetic.Variants.PrAxioms.MatFld
end
end
section
namespace Arithmetic.Variants.PrAxioms.MatFld
open Arithmetic.V.SubIffFam Arithmetic.One
/-- 取arithmeticVariants_6为(a + g + 2) ^ (6 * a + 50)。 -/
def arithmeticVariants_6 (a g : ℕ) : ℕ := (a + g + 2) ^ (6 * a + 50)
/-- 要求乘积的上界。 -/
def ArithVariantsCond_3 : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + arithmeticVariants_5 N s' W ≤ arithmeticVariants_6 a g ∧ arithmeticVariants_4 N g W D l' ≤ arithmeticVariants_6 a g ∧
    2 * (arithmeticVariants N g W D l' + 1) * (arithmeticVariants_5 N s' W * arithmeticVariants_4 N g W D l' + 1) ≤ arithmeticVariants_6 a g ∧
    arithmeticVariants_3 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ arithmeticVariants_6 a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤
        arithmeticVariants_6 a g ∧
    arithmeticVariants_6 a g ≤ arithmeticAux a g
end Arithmetic.Variants.PrAxioms.MatFld
end
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.MatFld
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.One
open Fintype (card)
namespace EtaleCoordinatesCardCond_2
section Laws
variable {ι : Type} (hB : MvPolyBddDegreeCond)
include hB
/-- 由hB推出BddDegA。 -/
theorem boundedDegree {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : BddDegA g P) (hg : g ≤ g') :
    BddDegA g' P :=
  (hB ι ι g g' P 0).1 hg h
/-- 由hB推出BddDegA。 -/
theorem boundedDegreeMvPoly_3 (g : ℕ) : BddDegA g (0 : MvPolynomial ι ℤ) := (hB ι ι g g 0 0).2.1
/-- 由hB推出BddDegA。 -/
theorem boundedDegreeMvPoly (i : ι) : BddDegA 1 (X i : MvPolynomial ι ℤ) := (hB ι ι 1 1 0 0).2.2.1 i
/-- 改写后证明BddDegA。 -/
theorem boundedDegreeMvPoly_19 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    BddDegA g (m : MvPolynomial ι ℤ) := by
  rw [← eq_intCast C m]
  exact (hB ι ι g g 0 0).2.2.2.1 m hm
/-- 化简后证明BddDegA。 -/
theorem boundedDegreeMvPoly_2 (g : ℕ) : BddDegA g (1 : MvPolynomial ι ℤ) := by
  simpa using boundedDegreeMvPoly_19 hB (g := g) 1 (by simpa using Nat.one_le_two_pow)
/-- 由hB推出BddDegA。 -/
theorem boundedDegree_5 {g : ℕ} {P : MvPolynomial ι ℤ} (h : BddDegA g P) : BddDegA g (-P) :=
  (hB ι ι g g P 0).2.2.2.2.1 h
/-- 由hB推出BddDegA。 -/
theorem boundedDegree_6 {g : ℕ} {P Q : MvPolynomial ι ℤ} (hP : BddDegA g P) (hQ : BddDegA g Q) :
    BddDegA (g + 1) (P + Q) :=
  (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ
/-- 由hB推出BddDegA。 -/
theorem boundedDegree_3 {g g' : ℕ} {P Q : MvPolynomial ι ℤ} (hP : BddDegA g P) (hQ : BddDegA g' Q) :
    BddDegA (g + g') (P * Q) :=
  (hB ι ι g g' P Q).2.2.2.2.2.2.1 hP hQ
/-- 由hB推出BddDegA。 -/
theorem boundedDegree_4 {g : ℕ} {P : MvPolynomial ι ℤ} (h : BddDegA g P) (k : ℕ) :
    BddDegA (k * g) (P ^ k) :=
  (hB ι ι g g P 0).2.2.2.2.2.2.2.1 h k
/-- 改写后证明BddDegA。 -/
theorem boundedDegreeLead_2 {κ : Type} {n g : ℕ} (M : Matrix κ (Fin n) (MvPolynomial ι ℤ))
    (hM : ∀ l j, BddDegA g (M l j))
    (τ : Fin n → κ) (i : Fin (n + 1)) : BddDegA (n * (g + n)) (lead M τ i) := by
  have h := (hB ι (Fin i) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)) fun _ _ => hM _ _
  rw [Fintype.card_fin] at h
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.is_lt
  exact boundedDegree hB h (Nat.mul_le_mul hi (Nat.add_le_add_left hi g))
end Laws
variable {σ : Type} [DecidableEq σ] {s s' r r' W : ℕ} (hB : MvPolyBddDegreeCond)
include hB
/-- 用归纳法证明BddDegA。 -/
theorem boundedDegreeForms (κ : EtaleCoord σ s s' r) (hL : κ.ShiftCond W) (l : σ ⊕ Fin r) (c : Fin (s + r)) :
    BddDegA (W + 2) (κ.fmA (mvPolyAux_83 (σ ⊕ Fin r) s s' r') l c) := by
  have hcol : ∀ l, BddDegA 1 (Fin.append ((mvPolyAux_83 (σ ⊕ Fin r) s s' r').V l)
      (fun j => if l = .inr j then (1 : MvPolynomial (ArHyperbolicCarrier (σ ⊕ Fin r) s s' r') ℤ) else 0) c) := by
    intro l
    induction c using Fin.addCases with
    | left a => rw [Fin.append_left]; exact boundedDegreeMvPoly hB _
    | right j =>
      rw [Fin.append_right]
      split_ifs
      · exact boundedDegreeMvPoly_2 hB 1
      · exact boundedDegreeMvPoly_3 hB 1
  have he : ∀ l, BddDegA W ((κ.e l : ℤ) : MvPolynomial (ArHyperbolicCarrier (σ ⊕ Fin r) s s' r') ℤ) := fun l =>
    boundedDegreeMvPoly_19 hB _ ((hL.1 l).trans Nat.lt_two_pow_self.le)
  simp only [EtaleCoord.fmA]
  split_ifs
  · rw [sub_eq_add_neg]
    exact boundedDegree_6 hB (boundedDegree_3 hB (he _) (hcol _))
        (boundedDegree_5 hB (boundedDegree_3 hB (he _) (hcol _)))
  · exact boundedDegree hB (hcol l) (by omega)
/-- 由hB推出BddDegA等条件同时成立。 -/
theorem boundedDegreeMvPoly_32 (κ : EtaleCoord σ s s' r) (hL : κ.ShiftCond W) :
    (∀ i, BddDegA ((s + r) * (W + 2 + (s + r))) (κ.mvPolyAux_31 (mvPolyAux_83 (σ ⊕ Fin r) s s' r') i)) ∧
    ∀ i l, BddDegA ((s + r) * (W + 2 + (s + r)))
        (adjugateEqPerm (κ.fmA (mvPolyAux_83 (σ ⊕ Fin r) s s' r')) κ.τ i l) :=
  ⟨fun i => boundedDegreeLead_2 hB _ (boundedDegreeForms hB κ hL) _ i,
    fun i _ => boundedDegreeLead_2 hB _ (boundedDegreeForms hB κ hL) _ i.succ⟩
omit [DecidableEq σ] in
/-- 由hB推出BddDegA。 -/
theorem boundedDegree_48 (κ : EtaleCoord σ s s' r) :
    BddDegA (s' * (1 + s')) (κ.algMap (mvPolyAux_83 (σ ⊕ Fin r) s s' r')) := by
  have h := (hB (ArHyperbolicCarrier (σ ⊕ Fin r) s s' r') (Fin s') 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i j => (mvPolyAux_83 (σ ⊕ Fin r) s s' r').A (κ.B i) j) fun _ _ =>
        boundedDegreeMvPoly hB _
  rwa [Fintype.card_fin] at h
omit [DecidableEq σ] in
/-- 用归纳法证明BddDegA。 -/
theorem boundedDegreeGtSnoc (κ : EtaleCoord σ s s' r) (a : Fin r') (l : σ ⊕ Fin r) :
    BddDegA ((s' + 1) * (1 + (s' + 1))) (lead
        (Matrix.of fun l' => Fin.snoc (α := fun _ => MvPolynomial
      (ArHyperbolicCarrier (σ ⊕ Fin r) s s' r') ℤ) ((mvPolyAux_83 (σ ⊕ Fin r) s s' r').A l')
        ((mvPolyAux_83 (σ ⊕ Fin r) s s' r').ν l' a)) (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l)
            (Fin.last _)) := by
  refine boundedDegreeLead_2 hB _ (fun l' j => ?_) _ _
  induction j using Fin.lastCases with
  | last => simp only [Matrix.of_apply, Fin.snoc_last]; exact boundedDegreeMvPoly hB _
  | cast j => simp only [Matrix.of_apply, Fin.snoc_castSucc]; exact boundedDegreeMvPoly hB _
/-- 由多项式不等式推出该结论。 -/
theorem sqrtBd [Fintype σ] (κ : EtaleCoord σ s s' r) (D l' : ℕ) (hs : s' ≤ s + r)
    (hN : card (σ ⊕ Fin r) = s + r)
    (hL : κ.ShiftCond W) :
    let z := mvPolyAux_83 (σ ⊕ Fin r) s s' r'
    let b := arithmeticAbelianHeights_6 (s + r) W D l'
    (∀ i, BddDegA b (κ.mvPolyAux_31 z i)) ∧ BddDegA b (κ.algMap z) ∧
      (∀ i, BddDegA b (κ.evalE2 z i).1 ∧ BddDegA b (κ.evalE2 z i).2.1) ∧
      BddDegA b (κ.mvP4 z D W l').1 ∧ BddDegA b (κ.mvP4 z D W l').2.1 := by
  intro z b
  set N := s + r with hXEq_2
  have hQ : (N + 2) * (W + N + 2) ≤ b := Nat.le_mul_of_pos_right _ (by omega)
  have hP : N * (W + 2 + N) ≤ b := le_trans (Nat.mul_le_mul (by omega) (by omega)) hQ
  have h1 : 1 ≤ b := le_trans (by nlinarith) hQ
  have hbase : s' * (1 + s') ≤ b := le_trans (Nat.mul_le_mul hs (by omega)) hP
  have hAddEqBy_10 : W + (s' + 1) * (1 + (s' + 1)) ≤ b := by
    have : (s' + 1) * (1 + (s' + 1)) ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
    exact le_trans (by nlinarith) hQ
  have hRealEqTrue : N + N * (W + 2 + N) ≤ b := le_trans (by nlinarith) hQ
  have hSphereMem : D * (N * 1) + l' * (N * (W + 2 + N)) ≤ b := by
    have h2 : N * (W + 2 + N) ≤ (N + 2) * (W + N + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : N * 1 ≤ (N + 2) * (W + N + 2) := by nlinarith
    have hb : b = (N + 2) * (W + N + 2) * (D + l' + 2) := rfl
    rw [hb]
    nlinarith [Nat.mul_le_mul_left D h3, Nat.mul_le_mul_left l' h2]
  have hden : l' * (N * (W + 2 + N)) ≤ b := le_trans (by omega) hSphereMem
  obtain ⟨sumApply, hminAux⟩ := boundedDegreeMvPoly_32 (r' := r') hB κ hL
  have honeA : BddDegA b (1 : MvPolynomial (ArHyperbolicCarrier (σ ⊕ Fin r) s s' r') ℤ) := boundedDegreeMvPoly_2 hB b
  have hx : ∀ l, BddDegA b (z.x l) := fun l => boundedDegree hB (boundedDegreeMvPoly hB _) h1
  refine ⟨fun i => boundedDegree hB (sumApply i) hP, boundedDegree hB (boundedDegree_48 hB κ) hbase, fun i =>
      ?_, ?_, ?_⟩
  · rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | _ | j
    · exact ⟨honeA, honeA⟩
    · exact ⟨hx l, honeA⟩
    · exact ⟨honeA, hx l⟩
    · exact ⟨boundedDegreeMvPoly_3 hB b, honeA⟩
    · refine ⟨?_, boundedDegree hB (sumApply _) hP⟩
      dsimp only [EtaleCoord.evalE2]
      split_ifs
      · exact boundedDegree hB (hminAux _ _) hP
      · exact boundedDegreeMvPoly_3 hB b
    · refine ⟨boundedDegree hB (boundedDegree_3 hB (g := W) ?_ (boundedDegreeGtSnoc hB κ a l)) hAddEqBy_10,
        boundedDegree hB (boundedDegree_48 hB κ) hbase⟩
      split_ifs
      · exact boundedDegreeMvPoly_19 hB _ ((hL.1 _).trans Nat.lt_two_pow_self.le)
      · exact boundedDegreeMvPoly_2 hB W
    · refine ⟨?_, boundedDegree hB (sumApply _) hP⟩
      dsimp only [EtaleCoord.evalE2]
      split_ifs
      · exact boundedDegreeMvPoly_3 hB b
      · exact boundedDegree hB (hminAux _ _) hP
    · exact ⟨honeA, honeA⟩
    · refine ⟨boundedDegree hB (sumApply _) hP,
          boundedDegree hB (boundedDegree_3 hB (g := N) ?_ (sumApply _)) hRealEqTrue⟩
      split_ifs
      · have h := boundedDegreeMvPoly_19 hB (ι := ArHyperbolicCarrier (σ ⊕ Fin r) s s' r') (g := N) (2 ^ N) (by simp)
        push_cast at h
        exact h
      · exact boundedDegreeMvPoly_2 hB N
  · have hprodA := ((hB (ArHyperbolicCarrier (σ ⊕ Fin r) s s' r') (σ ⊕ Fin r) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ (fun l => z.x l) fun l _ => boundedDegreeMvPoly hB _).2
    rw [Finset.card_univ, hN] at hprodA
    exact boundedDegree hB (boundedDegree_3 hB (boundedDegree_4 hB hprodA D)
        (boundedDegree_4 hB (sumApply _) l')) hSphereMem
  · exact boundedDegree hB (boundedDegree_4 hB (sumApply _) l') hden
end EtaleCoordinatesCardCond_2
/-- 由整数约束推出该结论。 -/
theorem cardCardCongr : EtaleCoordinatesCardCond_2 := by
  intro hB σ _ _ s s' r r' D W l' κ hs hL
  have hN : card (σ ⊕ Fin r) = s + r := by
    simpa using (Fintype.card_congr κ.τ).symm
  have hN' : card σ + r = s + r := by simpa using hN
  rw [hN']
  exact EtaleCoordinatesCardCond_2.sqrtBd hB κ D l' (by omega) hN hL
end Arithmetic.Variants.PrAxioms.MatFld
end
end
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.MatFld
open MvPolynomial Arithmetic.V.EffectiveForm Matrix
open Fintype (card)
namespace MatrixMvPolyCond_2
variable {ι τ K : Type} [Fintype ι] [DecidableEq ι] [Field K]
/-- 改写后证明求值恒等式。 -/
theorem aevalEqMatrix (w : τ → K) (M : Matrix ι ι (MvPolynomial τ ℤ)) :
    aeval w M.det = (M.map (aeval w)).det := by
  rw [AlgHom.map_det]
  rfl
omit [Fintype ι] in
/-- 改写后证明BddDegA。 -/
theorem boundedDegreeUpdateCol {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (b : ι → MvPolynomial τ ℤ) (j : ι)
    (hM : ∀ i k, BddDegA g (M i k)) (hb : ∀ i, BddDegA g (b i)) (i k : ι) :
    BddDegA g (M.updateCol j b i k) := by
  rw [updateCol_apply]
  split_ifs
  · exact hb i
  · exact hM i k
/-- 由多项式不等式推出BddDegA。 -/
theorem boundedDegreeCard (hL : MvPolyBddDegreeCond) {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (hM : ∀ i k, BddDegA g (M i k)) :
    BddDegA ((card ι + 1) * (g + card ι + 1)) M.det := by
  have h := (hL τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM
  refine (hL τ ι _ _ M.det 0).1 ?_ h
  nlinarith
/-- 由hvAux推出A.det非零。 -/
theorem matNeZero4 (A : Matrix ι ι K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨v, hvAux, hAv⟩ := exists_mulVec_eq_zero_iff.2 h
  exact hvAux (hA v hAv)
/-- 改写后证明乘积恒等式。 -/
theorem detEqUpdateCol (A : Matrix ι ι K) (c y : ι → K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0)
    (hy : A *ᵥ y = c)
    (j : ι) : A.det * y j = (A.updateCol j c).det := by
  have h : A.det • y = A.cramer c := by
    have := hA (A.det • y - A.cramer c)
    rw [mulVec_sub, mulVec_smul, mulVec_cramer, hy, sub_self] at this
    exact sub_eq_zero.1 (this rfl)
  rw [← cramer_apply, ← h]
  rfl
end MatrixMvPolyCond_2
open MatrixMvPolyCond_2 in
/-- 用外延性验证MatrixMvPolyCond_2。 -/
theorem matrixEq_53 : MatrixMvPolyCond_2 := by
  intro hL g ι τ K _ _ _ w M b y hM hb hinj hy j
  set A := M.map (aeval w)
  have hmul : ∀ u : ι → K, A *ᵥ u = fun i => ∑ k, aeval w (M i k) * u k := fun u => by
    ext i
    simp [A, mulVec, dotProduct]
  have hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0 := fun u hu =>
    hinj u fun i => by rw [← congrFun (hmul u) i, hu]; rfl
  refine ⟨(M.updateCol j b).det, M.det, boundedDegreeCard hL _ (boundedDegreeUpdateCol M b j hM hb),
      boundedDegreeCard hL M hM, ?_, ?_⟩
  · rw [aevalEqMatrix]
    exact matNeZero4 A hA
  · rw [aevalEqMatrix, aevalEqMatrix, Matrix.map_updateCol]
    exact detEqUpdateCol A _ y hA (by rw [hmul]; ext i; exact hy i) j
end Arithmetic.Variants.PrAxioms.MatFld
end
end
end

/- P.M98817 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
section
noncomputable section
namespace Arithmetic.One
open MvPolynomial APF APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.V.UniformlyEncardCond
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Arithmetic.V.WittTaylorExpansion (IsPointAux)
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (mvPolyWittVector)
open APF.ResGeo (PFC)
section CharZeroDerivationCond
variable {γ ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
/-- 由congr_fun推出derivationAux_2恒等式。 -/
theorem wittVectorEqDerivation (c : γ → S) (x : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) : f (derivationAux_2 c x P) =
    derivationAux_2 (f ∘ c) (f ∘ x) P :=
  RingHom.congr_fun (derivationEq_2 f c x) P
/-- 用归纳法证明eval₂恒等式。 -/
theorem evalEqZero_26 (c : γ → S) (x : ι → S') (P : MvPolynomial (γ ⊕ ι) ℤ) : eval₂ f x (subst c P) =
    derivationAux_2 (f ∘ c) x P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [eq_intCast C a, subst, map_intCast, map_intCast, ← coe_eval₂Hom, map_intCast]
  | add P Q hP hQ => simp only [subst, map_add, eval₂_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul, eval₂_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [derivationAux_2]
/-- 用归纳法证明subst恒等式。 -/
theorem unfoldMvPolyGt (c : γ → S) (P : MvPolynomial (γ ⊕ ι) ℤ) : (subst c P).map f =
    subst (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul] at *
    rw [hP]
    rcases v with v | v <;> simp
/-- 用归纳法证明pderiv恒等式。 -/
theorem pderivEqAeval_2 (c : γ → S) (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) : pderiv l (subst c P) =
    subst c (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul, map_add, Derivation.leibniz, smul_eq_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [pderiv_X, Pi.single_apply, apply_ite (aeval _)]
/-- 用外延性验证eval₂恒等式。 -/
theorem evalEqMatrix_3 {σ ν : Type} [Fintype ν] [DecidableEq ν] (c : γ → S) (x : σ ⊕ ν → S')
    (ρ : ν → MvPolynomial (γ ⊕ σ ⊕ ν) ℤ) : eval₂ f x (matrixDependent fun i => subst c (ρ i)) =
      (Matrix.of fun i j => derivationAux_2 (f ∘ c) x (pderiv (.inr (.inr j)) (ρ i))).det := by
  rw [matrixDependent, ← coe_eval₂Hom, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j =>
      (congrArg (eval₂ f x) (pderivEqAeval_2 c _ _)).trans (evalEqZero_26 f c x _))
/-- 改写后证明IsPointAux。 -/
theorem isPointGt {Φ : Type} {s : ℕ} {𝓜 : BinGauss γ s Φ Unit} {c : γ → S} {T : Fin s → S} {Θ : S}
    {v : Φ → S}
    (h : IsPointAux 𝓜 c T Θ v) : IsPointAux 𝓜 (f ∘ c) (f ∘ T) (f Θ) (f ∘ v) := by
  have root : ∀ a, f (evalDerivation c T Θ a) = evalDerivation (f ∘ c) (f ∘ T) (f Θ) a := fun a => by
    rw [evalDerivation, Polynomial.hom_eval₂, derivationEq_2]
    rfl
  exact ⟨wittVectorEqDerivation f c T _ ▸ h.1.map f, by rw [← root, h.2.1, map_zero],
    fun g => by rw [← root, ← h.2.2, map_mul, wittVectorEqDerivation]; rfl⟩
/-- 由hg推出AevalCond_2。 -/
theorem wittVectorGt {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (h : AevalCond_2 I c) :
    AevalCond_2 I (f ∘ c) := fun g hg => by
  have := congrArg f.toIntAlgHom (h g hg)
  rwa [map_zero, comp_aeval_apply] at this
/-- 逐点验证derivationAux_2恒等式。 -/
theorem derivationEq_8 {σ ν : Type} (c : γ → S) (x : σ ⊕ ν → S) (R : MvPolynomial (γ ⊕ σ) ℤ) :
    derivationAux_2 c x (rename (Sum.map id .inl) R) = derivationAux_2 c (x ∘ .inl) R := by
  rw [derivationAux_2, coe_eval₂Hom, eval₂_rename]
  exact congrArg (eval₂ _ · R) (funext fun v => by rcases v with v | v <;> rfl)
/-- 改写后证明和式恒等式。 -/
theorem derivationEq_13 {σ ν : Type} [Fintype σ] [Fintype ν] (c : γ → S) (x w : σ ⊕ ν → S)
    (R : MvPolynomial (γ ⊕ σ) ℤ) :
    ∑ l, derivationAux_2 c x (pderiv (.inr l) (rename (Sum.map id .inl) R)) * w l =
      ∑ l, derivationAux_2 c (x ∘ .inl) (pderiv (.inr l) R) * w (.inl l) := by
  classical
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (f := fun l : ν => _) fun l _ => ?_, add_zero]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [← derivationEq_8, ← pderiv_rename (Sum.map_injective.2
        ⟨Function.injective_id, Sum.inl_injective⟩)]
    rfl
  · rw [pderiv_eq_zero_of_notMem_vars fun h => ?_, map_zero, zero_mul]
    obtain ⟨_ | _, -, e⟩ := mem_vars_rename _ _ h <;> cases e
/-- 改写后证明乘积恒等式。 -/
theorem IdealSpanCond.spec {Φ : Type} {v : Φ → S} {b : Bool} {μ : Option (Φ × (Bool × Bool → ℤ))}
    {y : S × S × ℤ × ℤ}
    (h : IdealSpanCond v b μ y) (u : Bool × Bool → Sˣ) :
    y.2.1 * μ.elim 0 (wittVector_13 v u) = y.1 *
        (u (false, b) ^ y.2.2.1 * u (true, b) ^ y.2.2.2 : Sˣ) := by
  have one : ∀ i (a : ℤ), ∏ j, u j ^ (Pi.single i a : Bool × Bool → ℤ) j = u i ^ a := fun i a => by
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero]) (by simp),
        Pi.single_eq_same]
  rcases μ with _ | μ
  · rw [show y.1 = 0 from h, zero_mul]
    exact mul_zero _
  · simp only [Option.elim, wittVector_13, h.2, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, one,
        ← mul_assoc, h.1]
/-- 化简后证明μ.elim恒等式。 -/
theorem elimEq_4 {Φ η : Type} [Fintype η] (v : Φ → S) (u : η → Sˣ) (μ : Option (Φ × (η → ℤ))) :
    f (μ.elim 0 (wittVector_13 v u)) = μ.elim 0
        (wittVector_13 (f ∘ v) fun j => Units.map (f : S →* S') (u j)) := by
  rcases μ with _ | μ
  · exact map_zero f
  · simp only [Option.elim, wittVector_13, map_mul, ← map_zpow, ← map_prod, Units.coe_map,
        MonoidHom.coe_coe, Function.comp]
/-- 验证乘积恒等式。 -/
theorem telescope : ∀ {r : ℕ} (P : Fin (r + 1) → S) (π : Fin r → S),
    (∀ j, P j.castSucc * π j = P j.succ) →
    P 0 * ∏ j, π j = P (Fin.last r)
  | 0, P, _, _ => by simp
  | r + 1, P, π, h => by
    rw [Fin.prod_univ_castSucc, ← mul_assoc, show P 0 = (P ∘ Fin.castSucc) 0 from rfl,
      telescope (P ∘ Fin.castSucc) (fun j => π j.castSucc) fun j => h j.castSucc]
    exact h (Fin.last r)
end CharZeroDerivationCond
/-- 逐点验证所需的R'存在。 -/
theorem wittVectorEq_14 (hS : PrimeCharPCond_2) {p : ℕ} [Fact p.Prime] {K ζ : Type} [Field K] [CharP K p]
    {n : ℕ} {k : ℝ} (a : ζ → ℤ)
    {R : psIdl K fun _ : ζ => n} (hR : R ∈ smDep p _ K 1 k) : ∃ R' ∈ smDep p (fun _ : ζ => n) K 1 k,
      ∀ (S : Type) [CommRing S] [Algebra K S] (z : Pt p ζ S), ev K _ z R' =
          ev K _ (fun i => (a i : WittVector p S) * z i) R := by
  obtain ⟨-, -, -, gen, int, -, mul, sub⟩ := hS p K n ζ _ (aevalId p (fun _ : ζ => n) K)
  obtain ⟨R', h₁, h₂⟩ := sub ζ (fun i => (a i : WittVector p _) * aevalId p (fun _ : ζ => n) K i) 1 k
    (fun i => mul 0 1 _ _ (by simpa using int (a i)) (by simpa using gen i)) ⟨R, hR, rfl⟩
  refine ⟨R', by simpa using h₁, fun S _ _ z => ?_⟩
  rw [show R' = ev K _ (fun i => (a i : WittVector p _) * aevalId p (fun _ : ζ => n) K i) R from
      (depEqQ R').symm.trans h₂, sfE]
  refine congrArg (aeval · R) (funext fun v => ?_)
  have e : WittVector.truncate n (WittVector.map
      (ev K (fun _ : ζ => n) z : (psIdl K fun _ : ζ => n) →+* S)
      (aevalId p (fun _ : ζ => n) K v.1.1)) =
      WittVector.truncate n (z v.1.1) := TruncatedWittVector.ext fun j => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, aevalId,
        WittVector.coeff_mk, dif_pos j.2]
    exact aeval_X _ _
  refine (WittVector.coeff_truncate _ ⟨_, v.2⟩).symm.trans
      (Eq.trans ?_ (WittVector.coeff_truncate _ ⟨_, v.2⟩))
  rw [Pt.map, map_mul, map_intCast, map_mul, map_mul, e]
section FieldOfModuli
variable {σ L : Type} [Fintype σ] [DecidableEq σ] [Field L] {s s' r r' : ℕ}
/-- 逐点验证两项为零。 -/
theorem uEqZero_2 {γ : Type} {c : γ → L} {x w : σ ⊕ Fin r → L}
    {ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ}
    (hJA : IsUnit (eval x (matrixDependent fun i => subst c (ρ i)))) (h₀ : ∀ i, w (.inl i) = 0)
    (h : ∀ i, ∑ l, derivationAux_2 c x (pderiv (.inr l) (ρ i)) * w l = 0) : w = 0 := by
  have := Matrix.eq_zero_of_mulVec_eq_zero
      ((evalEqMatrix_3 (RingHom.id L) c x ρ).symm.trans_ne hJA.ne_zero)
    (v := fun j => w (.inr j))
    (funext fun i => by simpa [Fintype.sum_sum_type, h₀, Matrix.mulVec, dotProduct] using h i)
  exact funext fun l => l.rec h₀ (congrFun this)
/-- 改写后证明所需的b存在。 -/
theorem combEq {A : σ → Fin s' → L} {ν : σ → Fin r' → L} {span : σ → Fin s' ⊕ Fin r'}
    (h : IsUnit (Matrix.of fun i j => Sum.elim (A i) (ν i) (span j)).det) (y : σ → L) :
    ∃ (b : Fin s' → L) (b' : Fin r' → L), ∀ i, y i = ∑ k, A i k * b k + ∑ a, ν i a * b' a := by
  classical
  obtain ⟨d, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h) y
  refine ⟨fun k => ∑ j with span j = .inl k, d j, fun a => ∑ j with span j = .inr a, d j,
      fun i => ?_⟩
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_fiberwise _ span, Fintype.sum_sum_type]
  simp only [Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun j hj => ?_ <;>
    rw [Matrix.of_apply, (Finset.mem_filter.1 hj).2] <;> rfl
/-- 分情形证明IsAdaptedBasis。 -/
theorem inlGtElim (κ : EtaleCoord σ s s' r) (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' L) {W : ℕ}
    (hκ : κ.Regular z W) (u lam : Lˣ)
    (E : LeadCarrier (σ ⊕ Fin r) r' r → L) {e₀ : L} (he : e₀ = if κ.kind = 1 then (κ.e κ.i₀ : L) else 1)
    (he₀ : e₀ ≠ 0)
    (hE : ∀ i, (κ.evalE2 z i).2.1 * E i =
        (κ.evalE2 z i).1 * (u ^ (κ.evalE2 z i).2.2.1 * lam ^ (κ.evalE2 z i).2.2.2 : Lˣ))
    (hV : ∀ a, ∃ (b : Fin s' → L) (b' : Fin r' → L), ∀ l, z.V l a = ∑ k, z.A l k * b k + ∑ a,
        z.ν l a * b' a) :
    IsAdaptedBasis z.A z.ν (fun l a => (E (.inl (.inr (some l, a))) + κ.e l * E
        (.inl (.inr (none, a))) / u) / e₀)
      fun o => o.elim 1 (fun _ => if κ.real then 2 ^ (s + r) else 1) * E (.inr o) := by
  have u0 := u.ne_zero
  refine ⟨fun a => ?_, fun j => ?_⟩
  · let M : Matrix (σ ⊕ Fin r) (Fin (s' + 1)) L :=
        Matrix.of fun l' => Fin.snoc (α := fun _ => L) (z.A l') (z.ν l' a)
    have base : lead M (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B κ.i₀) (Fin.last s').castSucc =
        κ.algMap z :=
      congrArg Matrix.det (Matrix.ext fun i k : Fin s' => by
        change M (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B κ.i₀ i.castSucc) k.castSucc = _
        simp [M])
    obtain ⟨c, c₁, c₂, c₃⟩ := sumEq_31 M _ _ (base ▸ hκ.2.1.ne_zero)
    refine ⟨fun k => lam * c k.castSucc, fun l => ?_⟩
    have h₁ := hE (.inl (.inr (some l, .inl a)))
    have h₂ := hE (.inl (.inr (none, .inl a)))
    have h₃ := hE (.inr none)
    have h₄ := evalEq_15 M _ _ c₁ c₂ c₃ l
    rw [adjugateEqPerm, Fin.update_snoc_last, base, Fin.sum_univ_castSucc, c₁] at h₄
    simp only [EtaleCoord.evalE2, ← he, zpow_zero, zpow_one, one_mul, zero_mul] at h₁ h₂ h₃
    simp only [M, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last] at h₄
    simp only [h₂, h₃, Option.elim, one_mul, mul_zero, zero_div, add_zero,
        mul_left_comm _ (lam : L), ← Finset.mul_sum]
    rw [div_eq_iff he₀]
    refine mul_left_cancel₀ hκ.2.1.ne_zero (h₁.trans ?_)
    erw [h₄]
    ring
  · obtain ⟨c, c₁, c₂, c₃⟩ := sumEq_31 (κ.fmA z) κ.τ (j.natAdd s) (hκ.2.2 _).ne_zero
    have hm := evalEq_15 (κ.fmA z) κ.τ _ c₁ c₂ c₃
    choose b b' hb using hV
    obtain ⟨C, hC⟩ : ∃ C : σ ⊕ Fin r → L, ∀ l, C l =
      ∑ k, Fin.append (z.V l) (fun j => if l = .inr j then (1 : L) else 0) k * c k :=
          ⟨_, fun _ => rfl⟩
    have hF : ∀ l, ∑ k, κ.fmA z l k * c k = if κ.kind = 1 ∧
        l ≠ κ.i₀ then κ.e κ.i₀ * C l - κ.e l * C κ.i₀ else C l := by
      intro l
      simp only [EtaleCoord.fmA, hC]
      split_ifs
      · simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      · rfl
    refine ⟨fun k => ∑ a, b a k * c (a.castAdd r), fun k => ∑ a, b' a k * c (a.castAdd r), fun i =>
        c (i.natAdd s), c₁,
      fun i hi => c₂ _ (by simpa using hi), fun l => Eq.trans (b := C l) ?_ ?_⟩
    · have h₁ := hE (.inl (.inr (some l, .inr j)))
      have h₂ := hE (.inl (.inr (none, .inr j)))
      have h₃ := hE (.inr (some j))
      have p₀ := (hκ.2.2 (j.natAdd s).castSucc).ne_zero
      have p₁ := (hκ.2.2 (j.natAdd s).succ).ne_zero
      have idealMem : κ.radial (s + j) = 0 ∨ C κ.i₀ = 0 := by
        rw [EtaleCoord.radial]
        split_ifs with h
        · have := c₃ _ h.2
          rw [Equiv.apply_symm_apply, hF, if_neg fun h => h.2 rfl] at this
          exact .inr this
        · exact .inl rfl
      simp only [EtaleCoord.evalE2, hm, hF, zpow_zero, mul_one, Units.val_zpow_eq_zpow_val, zpow_sub₀ u0,
          zpow_one,
        ne_eq, not_true, and_false, if_false] at h₁ h₂ h₃
      simp only [Option.elim]
      rw [mul_right_comm] at h₃
      change lead (κ.fmA z) κ.τ _ ≠ 0 at p₀
      have a₀ := zpow_ne_zero (κ.radial (s + j)) u0
      have a₁ := zpow_ne_zero (κ.radial (s + j + 1)) u0
      rw [eq_div_of_mul_eq p₀ h₃, eq_div_of_mul_eq p₁ ((mul_comm _ _).trans h₁),
          eq_div_of_mul_eq p₁ ((mul_comm _ _).trans h₂)]
      by_cases hk : κ.kind = 1
      · rw [if_pos hk] at he
        subst he
        by_cases hl : l = κ.i₀ <;> rcases idealMem with h | h <;>
            simp only [hk, hl, h, true_and, if_true, if_false,
          not_false_eq_true, zpow_zero] <;> field_simp <;> ring
      · rw [if_neg hk] at he
        simp only [hk, he, false_and, if_false]
        field_simp
        ring
    · rw [hC, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, hb, add_mul, Finset.sum_add_distrib,
          Finset.sum_mul, Finset.mul_sum,
        mul_assoc]
      rw [Finset.sum_comm, Finset.sum_comm (γ := Fin s)]
      rcases l with l | l <;> simp
end FieldOfModuli
end Arithmetic.One
end
end
section
noncomputable section
namespace Arithmetic.One
open MvPolynomial APF APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.V.UniformlyEncardCond
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Arithmetic.V.WittTaylorExpansion (IsPointAux)
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (mvPolyWittVector)
open APF.ResGeo (PFC)
/-- 整理多项式得幂恒等式。 -/
theorem powEq_162 {S : Type} [CommRing S] {U Λ : Sˣ} {P P' X π β : S} {a a' : ℤ} {l θ N : ℕ}
    (hP : IsUnit P)
    (h₁ : P * (U ^ a : Sˣ) * π = P' * (U ^ a' : Sˣ))
    (h₂ : P ^ l * β = X * P' ^ l * (U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) : Sˣ)) :
        β * Λ ^ θ * U ^ N = X * π ^ l := by
  refine (((hP.mul (U ^ a).isUnit).pow l).mul_right_inj).1 ?_
  have e : U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) * ((U ^ a) ^ l * U ^ N * Λ ^ θ) =
      (U ^ a') ^ l := by
    rw [zpow_neg, zpow_natCast, mul_mul_mul_comm, inv_mul_cancel, mul_one, ← zpow_natCast,
        ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
    congr 1
    ring
  generalize U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) = Z at h₂ e
  have e' := congrArg Units.val e
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at e'
  rw [mul_left_comm _ X, ← mul_pow, h₁, mul_pow, mul_pow, ← e']
  linear_combination (((U ^ a : Sˣ) : S) ^ l * U ^ N * Λ ^ θ) * h₂
/-- 分情形证明该结论。 -/
theorem cardCardSum : EtaleCoordinatesCond_6 := by
  classical
  intro hS _ naturalAux_51 toBlocksAux_2 hT σ γ Φ ψ _ _ s r r' K δ l y l' 𝓛 𝓜 𝒩 j I D W hr hK hy hl elimSym_2 p _ hp c hc
      Ω _ _ T Θ v hptAux hinj
  have hCardEqBy_13 : Fintype.card (σ ⊕ Fin r) ≤ K := by
    rwa [Fintype.card_sum, ← Fintype.card_congr 𝒩.ε, Fintype.card_fin, Fintype.card_fin]
  have two : 0 < 2 ^ l := by positivity
  have SupportMonomCond_2 : K * D ≤ W := Nat.mul_le_mul_right D (Nat.le_mul_of_pos_right K two)
  have K1 : 1 ≤ K := by omega
  have D2 : 2 ≤ D := by omega
  have hPowEqLeMulOfPosLeft : D ≤ W := (Nat.le_mul_of_pos_left D K1).trans SupportMonomCond_2
  have EffectiveEliminationInputs : W ≤ K * W := Nat.le_mul_of_pos_left W K1
  have hCardEqMulLeMul_4 : Fintype.card (σ ⊕ Fin r) * (D + 1) ≤ 2 * W :=
      (Nat.mul_le_mul hCardEqBy_13 (by omega : D + 1 ≤ 2 * D)).trans (by linarith)
  let φ := WittVector.map (p := p) (algebraMap (PFC p) Ω)
  let cc := WittVector.constantCoeff (p := p) (R := Ω)
  have name : ∀ {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (v : Φ → S) (o : Option Φ),
      f (o.elim 0 v) = o.elim 0 (f ∘ v) := fun f v o => o.rec (map_zero f) fun _ => rfl
  obtain ⟨⟨-, a₂, a₃, -, a₅, -⟩, ⟨-, -, -, a₇, -⟩, a₈⟩ := elimSym_2 _ _ T Θ v (wittVectorGt φ hc) hptAux
  obtain ⟨⟨b₁, -, b₃, b₄, hLe_60, b₆⟩, ⟨-, -, hPowEqPowLeOne, -, b₈, hPowEqNormIff⟩, -⟩ :=
    elimSym_2 _ _ _ _ _ (wittVectorGt cc (wittVectorGt φ hc)) (isPointGt cc hptAux)
  simp only [PrimeSubfieldCond.map, ← name cc] at a₂ a₃ a₅ a₇ b₁ b₃ b₄ hLe_60 b₆ hPowEqPowLeOne b₈ hPowEqNormIff
  set x : Pt p (σ ⊕ Fin r) Ω := fun l => (𝒩.name.x l).elim 0 v
  have mvPolyAddBound : ∀ P, mvPolyWittVector p (PFC p) x (subst (c ∘ j) P) = derivationAux_2 (φ ∘ c ∘ j) x P := evalEqZero_26 φ _ x
  obtain ⟨Q, hQ⟩ := naturalAux_51 p (PFC p) σ (Fin r) (fun i => subst (c ∘ j) (𝓛.ρ i)) K δ l y
      (by simpa using hr) hCardEqBy_13
    (fun i => by
      have := (a₃ i).2
      rwa [Function.comp_assoc, ← unfoldMvPolyGt, totalDegree, support_map_of_injective _
        (WittVector.map_injective _ (algebraMap (PFC p) Ω).injective)] at this)
    ((mul_comm _ _).trans_le ((Nat.mul_le_mul (Nat.le_mul_of_pos_left _ K1) D2).trans hp.le)) hy
  rw [Fintype.card_fin, ← hl] at hQ
  let P : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
      Sum.elim (fun i => rename (Sum.map id .inl) (𝓛.R i)) 𝓛.ρ
  have mem : ∀ i, Sum.inl i ∉ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) →
      i ∉ Finset.univ.map 𝓛.e := fun i h h' => h (by simpa using h')
  have gateAux := toBlocksAux_2 p (2 ^ l) (PFC p) Ω _ _ (Finset.univ.map (𝓛.e.trans Function.Embedding.inl))
    (fun i => subst (c ∘ j) (P i)) x (fun l k => (x l).coeff 0 * cc ((𝒩.name.A l k).elim 0 v))
    (by
      rintro (i | i) hi k _ <;> rw [mvPolyAddBound] <;> refine congrArg (WittVector.coeff · k) ?_
      exacts [(derivationEq_8 _ _ _).trans (a₅ i (mem i hi)), (a₃ i).1])
    (by
      have e : ∀ P, aeval (fun l => (x l).coeff 0) (subst (WittVector.constantCoeff ∘ c ∘ j) P) =
          derivationAux_2 ((cc ∘ φ ∘ c) ∘ j) (fun l => cc (x l)) P := evalEqZero_26 _ _ _
      simp only [AevalPderivCond, unfoldMvPolyGt, pderivEqAeval_2, e]
      refine ⟨?_, fun w h₀ h => uEqZero_2 b₄
          (congrFun (Matrix.eq_zero_of_mulVec_eq_zero b₆.ne_zero
        (v := fun i => w (.inl i)) (funext fun i => ?_))) fun i => ?_⟩
      · rintro (i | i) hi
        exacts [(derivationEq_8 _ _ _).trans (hLe_60 i (mem i hi)), (b₃ i).1]
      · by_cases hi : i ∈ Finset.univ.map 𝓛.e
        · simpa [Matrix.mulVec, dotProduct, -Finset.mem_map, hi] using h₀ (.inl i)
              (by simpa using hi)
        · have := h (.inl i) (by simpa using hi)
          simp only [mul_comm (w _)] at this
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, if_neg hi]
          exact (derivationEq_13 _ _ _ _).symm.trans this
      · exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (h (.inr i) (by simp)))
    (by
      have ex : ∀ l : Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))), ∃ i,
          .inl (𝓛.e i) = l.1 :=
        fun l => let ⟨i, _, h⟩ := Finset.mem_map.1 l.2; ⟨i, h⟩
      choose g hg using ex
      let G : (inrE fun _ : Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) =>
          2 ^ l + 1) →
        inrE fun _ : Fin 𝓛.s => 2 ^ l + 1 := fun w => ⟨(g w.1.1, w.1.2), w.2⟩
      have inj : Function.Injective G := fun w w' h => Subtype.ext (Prod.ext
        (Subtype.ext ((hg _).symm.trans ((congrArg (fun t => Sum.inl (𝓛.e t.1.1)) h).trans (hg _))))
            (congrArg (·.1.2) h))
      intro A A' h
      refine rename_injective G inj (hinj ?_)
      have e : (fun w => (T w.1.1).coeff w.1.2) ∘ G = fun w => (x w.1.1).coeff w.1.2 :=
        funext fun w => congrArg (·.coeff w.1.2) ((a₂ _).symm.trans (congrArg x (hg _)))
      rw [ev, aeval_rename, aeval_rename, e]
      exact h)
    (by
      simp only [pderivEqAeval_2, mvPolyAddBound]
      rintro (i | i) hi k
      · exact (Finset.sum_congr rfl fun l _ => congrArg (· * _) (wittVectorEqDerivation cc _ _ _)).trans
          ((derivationEq_13 _ _ _ _).trans (b₈ k i (mem i hi)))
      · exact (Finset.sum_congr rfl fun l _ => congrArg (· * _) (wittVectorEqDerivation cc _ _ _)).trans
            (hPowEqPowLeOne k i))
  obtain ⟨Q', hSubfieldName_2, hSubfieldName, hR⟩ := hT p (2 ^ l) (PFC p) Ω σ _ r' r D W l' _ Q x
      (fun l k => cc ((𝒩.name.A l k).elim 0 v))
    (fun q => (𝒩.name.ν q.1 q.2).elim 0 v) hQ (fun i => (mvPolyAddBound _).trans (a₃ i).1)
    (by
      refine ne_of_eq_of_ne ?_ b₄.ne_zero
      exact (eval₂_comp_left cc φ x _).trans
          ((evalEqMatrix_3 _ _ _ _).trans (evalEqMatrix_3 (RingHom.id Ω) _ _ _).symm))
    (fun l => (b₁ l).ne_zero) gateAux
    (fun i a => by
      simp only [pderivEqAeval_2, mvPolyAddBound, mul_assoc]
      exact (map_sum cc _ _).symm.trans ((congrArg cc (a₇ a i)).trans (map_zero cc)))
    (combEq hPowEqNormIff)
  obtain ⟨-, -, -, gen, -, -, -, sub⟩ := hS p (PFC p) (2 ^ l + 1) Φ Ω v
  have ins : ∀ o : Option Φ, OfEquivEquivCond p (PFC p) (2 ^ l + 1) v (1 : ℕ) (o.elim 0 v) := fun o =>
    o.rec (fun _ _ => by simp) fun a => by simpa using gen a
  obtain ⟨Q₀, hElimName, e₁⟩ := sub _ (Sum.elim x fun q => (𝒩.name.ν q.1 q.2).elim 0 v) 1 _
    (fun i => i.rec (fun _ => ins _) fun _ => ins _) ⟨Q', hSubfieldName_2, rfl⟩
  change ev _ _ v Q₀ = ev _ _ _ Q' at e₁
  refine ⟨Q₀, depIffSupp.2 fun a ha => (depIffSupp.1 hElimName a ha).trans ?_, e₁ ▸ hSubfieldName, fun f => ?_⟩
  · rw [Nat.cast_one, one_mul]
    exact Nat.cast_le.2 (by linarith)
  obtain ⟨L₁, L₂, L₃⟩ := (a₈ f).1.1
  generalize hκ : 𝒩.chartA f = κ at L₁ L₂ L₃
  have e0 : ¬ (p : ℤ) ∣ if κ.kind = 1 then κ.e κ.i₀ else 1 := fun h => by
    split_ifs at h with hk
    · exact L₃ hk (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h ((L₁ _).trans_lt hp))
    · exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 h))
  obtain ⟨R, hHformKind, hform⟩ := hR κ.e (if κ.kind = 2 then 1 else 0) (κ.valuationEqOne_2 D W) _ (by
    rcases (by omega : κ.kind = 0 ∨ κ.kind = 1 ∨ κ.kind = 2) with h | h | h <;> rw [EtaleCoord.valuationEqOne_2, h]
    exacts [.inl ⟨L₂ h, rfl, rfl⟩, .inr (.inl ⟨⟨κ.i₀, by rwa [if_pos h] at e0⟩, rfl, rfl⟩),
        .inr (.inr ⟨rfl, rfl⟩)]) e0
  obtain ⟨R', hHR_3, hR'⟩ := wittVectorEq_14 hS
    (Sum.elim 1 fun o : Option (Fin r) => o.elim 1 fun _ => if κ.real then 2 ^ (s + r) else 1) hHformKind
  refine ⟨R', depIffSupp.2 fun a ha => (depIffSupp.1 hHR_3 a ha).trans (Nat.cast_le.2 ?_),
      fun Ω' _ _ _ _ u => ?_⟩
  · have := (Finset.sum_le_card_nsmul _ _ W fun l _ => L₁ l).trans (Nat.mul_le_mul_right W hCardEqBy_13)
    linarith
  clear gateAux hR hQ gen sub ins a₂ a₃ a₅ a₇ a₈ b₁ b₃ b₄ hLe_60 b₆ hPowEqPowLeOne b₈ hPowEqNormIff mem mvPolyAddBound hinj hy hl
      naturalAux_51 toBlocksAux_2 hT
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap (PFC p) Ω').injective p
  let χ := WittVector.map (p := p) (algebraMap Ω Ω')
  let cc' := WittVector.constantCoeff (p := p) (R := Ω')
  have sat := wittVectorGt χ (wittVectorGt φ hc)
  obtain ⟨⟨c₁, -⟩, -, c₂⟩ := elimSym_2 _ _ _ _ _ sat (isPointGt χ hptAux)
  obtain ⟨⟨d₁, -, -, d₂, -⟩, ⟨-, d₃, rat4, hRed3, -, rationalAux_5⟩, hIntegralEq_2⟩ :=
    elimSym_2 _ _ _ _ _ (wittVectorGt cc' sat) (isPointGt cc' (isPointGt χ hptAux))
  obtain ⟨reg, hβ, hE⟩ := c₂ f
  obtain ⟨hCc_2, -, dist12⟩ := hIntegralEq_2 f
  rw [hκ] at reg hβ hE hCc_2 dist12
  replace hβ := hβ.spec u
  replace hE := fun i => (hE i).spec u
  have ad := inlGtElim κ _ hCc_2 _ _ _ (e₀ := ((if κ.kind = 1 then κ.e κ.i₀ else 1 : ℤ) : Ω'))
      (by split_ifs <;> simp)
    (fun h => e0 ((CharP.intCast_eq_zero_iff Ω' p _).1 h))
    (fun i => (dist12 i).spec fun j => Units.map (cc' : _ →* Ω') (u j)) fun a => by
      generalize (𝒩.name.map fun o => o.elim 0 (cc' ∘ χ ∘ v)) = z at d₁ d₂ d₃ rat4 hRed3 rationalAux_5
      obtain ⟨b, b', h⟩ := combEq rationalAux_5 fun i => z.V (.inl i) a
      refine ⟨b, b', fun l => sub_eq_zero.1 ((mul_eq_zero.1 (congrFun (uEqZero_2 d₂
        (w := fun l => z.x l * (z.V l a - (∑ k, z.A l k * b k + ∑ a, z.ν l a * b' a)))
        (fun i => by rw [← h, sub_self, mul_zero]) fun i => ?_) l)).resolve_left (d₁ l).ne_zero)⟩
      simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← mul_assoc _ _ (b _),
        ← mul_assoc _ _ (b' _)]
      rw [Finset.sum_comm (γ := σ ⊕ Fin r), Finset.sum_comm (γ := σ ⊕ Fin r)]
      simp only [← Finset.sum_mul, d₃ _ i, rat4 _ i, hRed3 _ i, zero_mul, Finset.sum_const_zero,
          (add_zero), sub_zero]
  simp only [← elimEq_4 cc', PrimeSubfieldCond.map, ← name cc', ← name χ] at ad
  have hx : Pt.map (algebraMap Ω Ω') x = (𝒩.name.map fun o => o.elim 0 (χ ∘ v)).x :=
      funext fun l => name χ v _
  generalize (𝒩.name.map fun o => o.elim 0 (χ ∘ v)) = z at c₁ reg hβ hE hx
  obtain ⟨E, hEImpl⟩ : ∃ E, E = 𝒩.classes.evalE2 (χ ∘ v) u f := ⟨_, rfl⟩
  have hE'' : ∀ i, (𝒩.classes.z f i).elim 0 (wittVector_13 (χ ∘ v) u) = E i := fun i => by rw [hEImpl]; rfl
  simp only [hE''] at hE ad
  have h₁ : E (.inl (.inl (.inl none))) = u (false, κ.real) := by
    simpa [EtaleCoord.evalE2] using hE (.inl (.inl (.inl none)))
  have h₂ := fun l => hE (.inl (.inl (.inl (some l))))
  have h₃ := fun l => hE (.inl (.inl (.inr l)))
  have h₄ : E (.inr none) = u (true, κ.real) := by simpa [EtaleCoord.evalE2] using hE (.inr none)
  have h₅ := fun j => hE (.inr (some j))
  simp only [EtaleCoord.evalE2, EtaleCoord.mvP4, one_mul, zpow_zero, mul_one] at h₂ h₃ h₅ hβ
  generalize u (false, κ.real) = U at h₁ h₂ h₃ h₅ hβ hE ad
  generalize u (true, κ.real) = Λ at h₄ hβ hE
  clear d₁ d₂ d₃ rat4 hRed3 rationalAux_5 hIntegralEq_2 c₂ hCc_2 dist12 elimSym_2 hS name hE'' sat hSubfieldName_2 hElimName hHformKind hHR_3 two SupportMonomCond_2 K1 D2
      hPowEqLeMulOfPosLeft EffectiveEliminationInputs hCardEqMulLeMul_4 hCardEqBy_13 hK hr
  clear hSubfieldName e0 L₁ L₂ L₃ hptAux hc hp hκ P Q
  let π : Option (Fin r) → WittVector p Ω' :=
      fun o => o.elim 1 (fun _ => if κ.real then 2 ^ (s + r) else 1) * E (.inr o)
  have rangeEqSub : ∀ j : Fin r, κ.mvPolyAux_31 z (j.natAdd s).castSucc * (U ^ κ.radial (s + j) : _ˣ) * π
      (some j) =
      κ.mvPolyAux_31 z (j.natAdd s).succ * (U ^ κ.radial (s + j + 1) : _ˣ) := fun j => by
    rw [← sub_add_cancel (κ.radial (s + j + 1)) (κ.radial (s + j)), zpow_add, Units.val_mul,
        ← mul_assoc (κ.mvPolyAux_31 z (j.natAdd s).succ),
      ← h₅]
    simp only [π, Option.elim]
    ring
  rw [e₁, mvPolyIteratedPreimage, hR', hform Ω' (fun l => E (.inl (.inl (.inl (some l)))))
      (fun l => E (.inl (.inl (.inr l)))) U
    (𝒩.classes.mvP4 (χ ∘ v) u f) (fun q => E (.inl (.inr q))) π
        (U.isUnit.map cc').ne_zero ?_ ?_ ?_ ?_ ?_ ?_]
  · refine congrArg (_ * ev _ _ · R) (funext ?_)
    rintro ((((_ | l) | l) | q) | (_ | j)) <;> simp [← h₁, hEImpl, π, apply_ite Int.cast] <;> rfl
  · rintro (_ | j)
    · simp only [π, h₄, Option.elim, one_mul]
      exact (Λ.isUnit.map cc').ne_zero
    · have := (reg.2.2 (j.natAdd s).succ).mul (U ^ κ.radial (s + j + 1)).isUnit
      rw [← rangeEqSub] at this
      exact ((isUnit_of_mul_isUnit_right this).map cc').ne_zero
  · intro l
    rw [h₂, ← mul_assoc, mul_comm _ (z.x l), h₃, ← Units.val_mul, ← zpow_add]
    split_ifs <;> simp
  · intro l
    rw [hx, h₂, mul_left_comm, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
        ← Units.val_mul, ← zpow_natCast,
      ← zpow_natCast, ← zpow_add]
    congr 3
    omega
  · intro hε a
    have hk : κ.kind ≠ 1 := fun h => hε (by rw [h]; rfl)
    rcases a with a | j
    · simpa [EtaleCoord.evalE2] using hE (.inl (.inr (none, .inl a)))
    · simpa [EtaleCoord.evalE2, hk, (reg.2.2 _).ne_zero] using hE (.inl (.inr (none, .inr j)))
  · refine (congrArg (IsAdaptedBasis _ _ _) (funext fun o =>
        (map_mul cc' _ _).trans (congrArg (· * _) ?_))).mpr ad
    rcases o with _ | j <;> simp only [Option.elim, apply_ite cc', map_pow, map_ofNat, map_one]
  · have := telescope (fun j : Fin (r + 1) =>
        κ.mvPolyAux_31 z ⟨s + j, by omega⟩ * (U ^ κ.radial (s + j) : _ˣ)) _ rangeEqSub
    change κ.mvPolyAux_31 z ⟨s, _⟩ * (U ^ κ.radial s : _ˣ) * _ =
        κ.mvPolyAux_31 z (Fin.last _) * (U ^ κ.radial (s + r) : _ˣ) at this
    rw [hx, show π none = Λ from (one_mul _).trans h₄]
    exact powEq_162 (reg.2.2 _) this hβ
end Arithmetic.One
end
end
end

/- P.M04402 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.MatFld
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond
open Fintype (card)
namespace MvPolyQuotOfSizeCond
variable {τ Ψ : Type}
/-- 由sumAlgEquiv构造split。 -/
def split (P : MvPolynomial (τ ⊕ Ψ) ℤ) : MvPolynomial Ψ (MvPolynomial τ ℤ) :=
  sumAlgEquiv ℤ Ψ τ (rename Sum.swap P)
/-- 以求和定义domainGtForm。 -/
def domainGtForm [Fintype Ψ] (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ β ∈ (split P).support, (split P).coeff β * ∏ f, num f ^ β f * den f ^ (g - β f)
/-- 化简后证明求值恒等式。 -/
theorem evalEqAeval_10 {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q (split P) = aeval (Sum.elim w q) P := by
  have key : (eval₂Hom (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q).comp
      ((sumAlgEquiv ℤ Ψ τ).toRingHom.comp (rename Sum.swap).toRingHom) =
      (aeval (Sum.elim w q) : MvPolynomial (τ ⊕ Ψ) ℤ →ₐ[ℤ] K).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) ?_
    · simp
    · rintro (t | f) <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact RingHom.congr_fun key P
/-- 改写后证明P.totalDegree的上界。 -/
theorem logBound_6 {P : MvPolynomial (τ ⊕ Ψ) ℤ} {β : Ψ →₀ ℕ} (hβ : β ∈ (split P).support) (f : Ψ) :
    β f ≤ P.totalDegree := by
  obtain ⟨γ, hγ⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hβ)
  rw [split, sumAlgEquivEqCoeff] at hγ
  have h := totalDegreeBound _ (mem_support_iff.mpr hγ) (Sum.inl f)
  simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h
  exact h.trans (totalDegree_rename_le _ _)
/-- 用外延性验证属于support。 -/
theorem supportLeSupportCoeff_2 (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    ∑ β ∈ (split P).support, supportCoeff ((split P).coeff β) ≤ supportCoeff P := by
  classical
  set R := rename Sum.swap P
  have hinj : Set.InjOn (fun x : (_ : Ψ →₀ ℕ) × (τ →₀ ℕ) => Finsupp.sumElim x.1 x.2)
      ((split P).support.sigma fun β => ((split P).coeff β).support) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    have h1 : a = a' := by ext i; simpa using DFunLike.congr_fun h (Sum.inl i)
    have h2 : b = b' := by ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
    subst h1 h2
    rfl
  refine le_trans ?_ (supportCoeffBound_9 Sum.swap P)
  unfold supportCoeff
  rw [Finset.sum_sigma']
  calc _ = ∑ x ∈ (split P).support.sigma (fun β => ((split P).coeff β).support),
        (R.coeff (Finsupp.sumElim x.1 x.2)).natAbs :=
        Finset.sum_congr rfl fun x _ => by rw [split, sumAlgEquivEqCoeff]
    _ = ∑ y ∈ ((split P).support.sigma (fun β => ((split P).coeff β).support)).image
        (fun x => Finsupp.sumElim x.1 x.2), (R.coeff y).natAbs :=
            (Finset.sum_image (f := fun y => (R.coeff y).natAbs) hinj).symm
    _ ≤ ∑ y ∈ R.support, (R.coeff y).natAbs := by
        refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun x hx => ?_)
        rw [Finset.mem_sigma] at hx
        have h := mem_support_iff.mp hx.2
        rw [split, sumAlgEquivEqCoeff] at h
        exact mem_support_iff.mpr h
/-- 逐步推得BddDegA。 -/
theorem boundedDegreeCard_5 [Fintype Ψ] {g e : ℕ} {num den : Ψ → MvPolynomial τ ℤ}
    (hnd : ∀ f, BddDegA e (num f) ∧ BddDegA e (den f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : BddDegA g P) :
    BddDegA (g + card Ψ * (g * e)) (domainGtForm g num den P) := by
  have htermA : ∀ β ∈ (split P).support,
      BddDegA (card Ψ * (g * e)) (∏ f, num f ^ β f * den f ^ (g - β f)) := by
    intro β hβ
    have h := boundedDegreeMembership_3 Finset.univ (fun f => num f ^ β f * den f ^ (g - β f))
        (g := g * e) fun f _ => by
      have hb := boundedDegree_3 (boundedDegree_4 (hnd f).1 (β f)) (boundedDegree_4 (hnd f).2 (g - β f))
      rwa [← add_mul, Nat.add_sub_cancel' ((logBound_6 hβ f).trans hP.1)] at hb
    simpa [Finset.card_univ] using h
  have hcoeff : ∀ β, BddDegA g ((split P).coeff β) := fun β =>
    boundedDegreeSumAlgEquiv (boundedDegreeRename hP Sum.swap) β
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hcoeff β).1 (htermA β hβ).1)
  · change supportCoeff _ ≤ _
    calc supportCoeff (domainGtForm g num den P)
        ≤ ∑ β ∈ (split P).support, supportCoeff ((split P).coeff β) * 2 ^ (card Ψ * (g * e)) :=
          (supportCoeffBound _ _).trans (Finset.sum_le_sum fun β hβ =>
            (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul_left _ (htermA β hβ).2))
      _ ≤ supportCoeff P * 2 ^ (card Ψ * (g * e)) := by
          rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (supportLeSupportCoeff_2 P)
      _ ≤ 2 ^ g * 2 ^ (card Ψ * (g * e)) := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + card Ψ * (g * e)) := (pow_add _ _ _).symm
/-- 整理多项式得求值恒等式。 -/
theorem aevalEq_83 [Fintype Ψ] {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) {g : ℕ}
    {num den : Ψ → MvPolynomial τ ℤ}
    (hq : ∀ f, aeval w (den f) * q f = aeval w (num f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : P.totalDegree ≤ g) :
    aeval w (domainGtForm g num den P) = (∏ f, aeval w (den f)) ^ g * aeval (Sum.elim w q) P := by
  rw [← evalEqAeval_10, eval₂_eq', domainGtForm, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [map_mul, map_prod, ← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  congr 1
  refine Finset.prod_congr rfl fun f _ => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ((logBound_6 hβ f).trans hP)
  rw [map_mul, map_pow, map_pow, ← hq f, hm, Nat.add_sub_cancel_left]
  ring
end MvPolyQuotOfSizeCond
open MvPolyQuotOfSizeCond in
/-- 清分母后证明MvPolyQuotOfSizeCond。 -/
theorem numDen_3 : MvPolyQuotOfSizeCond := by
  intro _ g e τ Ψ K _ _ w q P Q hq hP hQ hAevalGtElim
  choose num den hnum hden hNeA hrel using hq
  have hnd : ∀ f, BddDegA e (num f) ∧ BddDegA e (den f) := fun f => ⟨hnum f, hden f⟩
  have hsize : g + card Ψ * (g * e) ≤ 2 * (g + 1) * (card Ψ * e + 1) := by
    nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le g]
  have hD : (∏ f, aeval w (den f)) ^ g ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun f _ => hNeA f)
  refine ⟨domainGtForm g num den P, domainGtForm g num den Q, boundedDegree hsize (boundedDegreeCard_5 hnd hP),
    boundedDegree hsize (boundedDegreeCard_5 hnd hQ), ?_, ?_⟩
  · rw [aevalEq_83 w q hrel hQ.1]
    exact mul_ne_zero hD hAevalGtElim
  · rw [aevalEq_83 w q hrel hQ.1, aevalEq_83 w q hrel hP.1]
    field_simp
end Arithmetic.Variants.PrAxioms.MatFld
end
end
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.MatFld
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond
open Fintype (card)
namespace NumDenCond
variable {τ Ψ : Type} [Fintype Ψ]
/-- 以求和定义domainGtForm。 -/
def domainGtForm (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (h : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ a ∈ h.support, C (h.coeff a) * (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1 1 *
    ∏ f, num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f)))
/-- 改写后证明属于a.support。 -/
theorem supportEqFinsupp {R : Type} [CommRing R] (a : τ ⊕ Ψ →₀ ℕ) (x : τ ⊕ Ψ → R) :
    ∏ i ∈ a.support, x i ^ a i =
      ((Finsupp.sumFinsuppEquivProdFinsupp a).1.prod fun i k => x (Sum.inl i) ^ k) *
        ∏ f, x (Sum.inr f) ^ a (Sum.inr f) := by
  change a.prod (fun i k => x i ^ k) = _
  obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
  rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.prod_sumElim]
  simp only [Function.comp_def, Finsupp.sumElim_inr]
  rw [Finsupp.prod_fintype p.2 _ fun _ => pow_zero _]
/-- 整理多项式得求值恒等式。 -/
theorem aevalEq_83 {R : Type} [CommRing R] {g : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g) (u : τ → R) (z : Ψ → R)
    (hz : ∀ f, aeval u (den f) * z f = aeval u (num f)) :
    aeval u (domainGtForm g num den h) = (∏ f, aeval u (den f)) ^ g * aeval (Sum.elim u z) h := by
  classical
  conv_rhs => rw [h.as_sum]
  rw [domainGtForm, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : ∀ f, a (Sum.inr f) ≤ g := fun f => (totalDegreeBound h ha _).trans hg
  have hf : ∀ f, aeval u (num f) ^ a (Sum.inr f) * aeval u (den f) ^ (g - a (Sum.inr f)) =
      z f ^ a (Sum.inr f) * aeval u (den f) ^ g := fun f => by
    rw [← hz, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hle f), mul_comm]
  simp only [map_mul, map_prod, map_pow, aeval_C, aeval_monomial, map_one, one_mul, hf]
  change _ = _ * (_ * ∏ i ∈ a.support, Sum.elim u z i ^ a i)
  rw [supportEqFinsupp, Finset.prod_mul_distrib, Finset.prod_pow]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring
omit [Fintype Ψ] in
/-- 改写后证明BddDegA。 -/
theorem boundedDegreeMonom {g : ℕ} {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g)
    {a : τ ⊕ Ψ →₀ ℕ}
    (ha : a ∈ h.support) : BddDegA g (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1
        (1 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · rw [totalDegree_monomial _ one_ne_zero]
    refine le_trans ?_ ((le_totalDegree ha).trans hg)
    obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
    rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.sum_sumElim]
    exact Nat.le_add_right _ _
  · change supportCoeff _ ≤ _
    rw [supportCoeffLeNatAbs]
    simpa using Nat.one_le_two_pow
/-- 由boundedDegree_3推出BddDegA。 -/
theorem boundedDegreeNum {g e k : ℕ} {num den : MvPolynomial τ ℤ} (hn : BddDegA e num)
    (hd : BddDegA e den)
    (hk : k ≤ g) : BddDegA (g * e) (num ^ k * den ^ (g - k)) := by
  have := boundedDegree_3 (boundedDegree_4 hn k) (boundedDegree_4 hd (g - k))
  rwa [← add_mul, Nat.add_sub_cancel' hk] at this
/-- 逐步推得BddDegA。 -/
theorem boundedDegreeMemMul {ι σ : Type} {g G : ℕ} (s : Finset ι) (c : ι → ℤ)
    (T : ι → MvPolynomial σ ℤ)
    (hc : ∑ a ∈ s, (c a).natAbs ≤ 2 ^ g) (hT : ∀ a ∈ s, BddDegA G (T a)) :
    BddDegA (g + G) (∑ a ∈ s, C (c a) * T a) := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hT a ha).1.trans (Nat.le_add_left _ _)
  · change supportCoeff _ ≤ _
    have htermA : ∀ a ∈ s, supportCoeff (C (c a) * T a) ≤ (c a).natAbs * 2 ^ G := fun a ha => by
      refine (supportCoeffBound_2 _ _).trans ?_
      rw [C_apply, supportCoeffLeNatAbs]
      exact Nat.mul_le_mul_left _ (hT a ha).2
    calc supportCoeff (∑ a ∈ s, C (c a) * T a) ≤ ∑ a ∈ s, (c a).natAbs * 2 ^ G :=
          (supportCoeffBound _ _).trans (Finset.sum_le_sum htermA)
      _ = (∑ a ∈ s, (c a).natAbs) * 2 ^ G := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ g * 2 ^ G := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (g + G) := (pow_add _ _ _).symm
/-- 由h.support推出BddDegA。 -/
theorem boundedDegreeCard_5 {g e : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    (hnd : ∀ f, BddDegA e (num f) ∧ BddDegA e (den f)) {h : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hh : BddDegA g h) :
    BddDegA (g + (g + card Ψ * (g * e))) (domainGtForm g num den h) := by
  refine boundedDegreeMemMul h.support (fun a => h.coeff a) _ hh.2 fun a ha =>
    boundedDegree_3 (boundedDegreeMonom hh.1 ha) ?_
  have := boundedDegreeMembership_3 (Finset.univ : Finset Ψ)
    (fun f => num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f))) fun f _ =>
      boundedDegreeNum (hnd f).1 (hnd f).2 ((totalDegreeBound h ha _).trans hh.1)
  rwa [Finset.card_univ] at this
end NumDenCond
/-- 由多项式不等式推出NumDenCond。 -/
theorem numDen_2 : NumDenCond := by
  intro _ g e τ Ψ K S _ _ _ y w num den q q' hnd hy hw cardAux_136 h hh h0
  have hK := NumDenCond.aevalEq_83 num den hh.1 y q fun f => (hy f).2
  have hS := NumDenCond.aevalEq_83 num den hh.1 w q' fun f => (hw f).2
  have hB : BddDegA (2 * (g + 1) * (card Ψ * e + 1)) (NumDenCond.domainGtForm g num den h) :=
    boundedDegree (by nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le (card Ψ * g * e)])
      (NumDenCond.boundedDegreeCard_5 num den hnd hh)
  have h1 := cardAux_136 _ hB (by rw [hK, h0, mul_zero])
  rw [hS] at h1
  exact ((IsUnit.prod_iff.mpr fun f _ => (hw f).1).pow g).mul_right_eq_zero.mp h1
end Arithmetic.Variants.PrAxioms.MatFld
end
end
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.MatFld
open Arithmetic.One
namespace EtaleCoordinatesEvalEq
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
/-- 改写后证明lead恒等式。 -/
theorem leadEq {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (M.map f) τ i = f (lead M τ i) := by
  unfold lead
  rw [RingHom.map_det]
  rfl
/-- 由leadEq推出adjugateEqPerm恒等式。 -/
theorem unfoldRingHomEq {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin n) (l : ι) :
    adjugateEqPerm (M.map f) τ i l = f (adjugateEqPerm M τ i l) :=
  leadEq f M _ _
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : EtaleCoord σ s s' r)
  (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' S)
omit [Fintype σ] in
/-- 用外延性验证κ.fmA恒等式。 -/
theorem hahnSeriesMemForms : κ.fmA (z.map f) = (κ.fmA z).map f := by
  ext l c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp only [EtaleCoord.fmA, PrimeSubfieldCond.map, Matrix.map_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> simp
omit [Fintype σ] in
/-- 改写后证明κ.mvPolyAux_31恒等式。 -/
theorem mvPolyEq_159 (i : Fin (s + r + 1)) : κ.mvPolyAux_31 (z.map f) i = f (κ.mvPolyAux_31 z i) := by
  unfold EtaleCoord.mvPolyAux_31
  rw [hahnSeriesMemForms, leadEq]
omit [Fintype σ] [DecidableEq σ] in
/-- 改写后证明κ.algMap恒等式。 -/
theorem intermediateFieldEqAlgebraMap_2 : κ.algMap (z.map f) = f (κ.algMap z) := by
  unfold EtaleCoord.algMap
  rw [RingHom.map_det]
  rfl
omit [Fintype σ] [DecidableEq σ] in
/-- 由定义得z.map恒等式。 -/
theorem mapMatrixEq_3 (l : σ ⊕ Fin r) : (z.map f).x l = f (z.x l) := rfl
omit [Fintype σ] [DecidableEq σ] in
/-- 用外延性验证Matrix.of恒等式。 -/
theorem matrixGtSnoc (a : Fin r') : (Matrix.of fun l' =>
    Fin.snoc (α := fun _ => S') ((z.map f).A l') ((z.map f).ν l' a)) =
    (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a)).map f := by
  ext l c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [PrimeSubfieldCond.map]
end EtaleCoordinatesEvalEq
open EtaleCoordinatesEvalEq in
/-- 化简后证明该结论。 -/
theorem etaleCoordinatesEvalEq : EtaleCoordinatesEvalEq := by
  intro σ _ _ s s' r r' D W l' κ S S' _ _ f z
  refine ⟨mvPolyEq_159 f κ z, intermediateFieldEqAlgebraMap_2 f κ z, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨(_ | l), (a | j)⟩) | (_ | j)) <;>
      simp [EtaleCoord.evalE2, mapMatrixEq_3, mvPolyEq_159, intermediateFieldEqAlgebraMap_2, hahnSeriesMemForms, unfoldRingHomEq, matrixGtSnoc, leadEq,
          apply_ite f, map_ofNat]
  · simp [EtaleCoord.mvP4, mapMatrixEq_3, mvPolyEq_159, map_prod]
end Arithmetic.Variants.PrAxioms.MatFld
end
end
namespace Arithmetic.Variants.PrAxioms.MatFld
open Arithmetic.One
open Fintype (card)
namespace EtaleCoordinatesShiftCond
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r : ℕ}
/-- 由κ.kind构造analyticAtEq_3。 -/
def analyticAtEq_3 (κ : EtaleCoord σ s s' r) :
    Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r) :=
  (κ.kind, κ.real, κ.e, κ.i₀, κ.τ, κ.B)
omit [Fintype σ] [DecidableEq σ] in
/-- 化简后证明Function.Injective。 -/
theorem injectiveEtaleCoordinates : Function.Injective (analyticAtEq_3 : EtaleCoord σ s s' r → _) := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [analyticAtEq_3, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl
/-- 逐点定义univPiFinset_3。 -/
def univPiFinset_3 (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ) :
    Finset (Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r)) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(W : ℤ)) W) ×ˢ
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ
/-- 由整数约束推出属于univPiFinset_3。 -/
theorem memProductMemUnivMem {W : ℕ} {κ : EtaleCoord σ s s' r} (h : κ.ShiftCond W) :
    analyticAtEq_3 κ ∈ univPiFinset_3 σ s s' r W := by
  simp only [univPiFinset_3, analyticAtEq_3, Finset.mem_product, Finset.mem_univ, Fintype.mem_piFinset,
      Finset.mem_Icc, true_and,
    and_true]
  intro l
  have := h.1 l
  omega
/-- 改写后证明和式的上界。 -/
theorem cardBound_110 : card (Fin (s + r) ≃ σ ⊕ Fin r) ≤ (card σ + r).factorial := by
  rcases isEmpty_or_nonempty (Fin (s + r) ≃ σ ⊕ Fin r) with _ | ⟨⟨τ⟩⟩
  · simp
  · rw [Fintype.card_equiv τ, Fintype.card_congr τ, Fintype.card_sum, Fintype.card_fin]
/-- 由整数约束推出基数的上界。 -/
theorem cardBound_127 (W : ℕ) : (univPiFinset_3 σ s s' r W).card ≤ arithmeticVariants_3 (card σ + r) s' W := by
  set N := card σ + r
  have hN : card (σ ⊕ Fin r) = N := by simp [N]
  have hIccEqIco : (Finset.Icc (-(W : ℤ)) W).card = 2 * W + 1 := by
    rw [Int.card_Icc]; omega
  have hpi : (Fintype.piFinset fun _ : σ ⊕ Fin r => Finset.Icc (-(W : ℤ)) W).card =
      (2 * W + 1) ^ N := by
    rw [Fintype.card_piFinset, hIccEqIco, Finset.prod_const, Finset.card_univ, hN]
  simp only [univPiFinset_3, Finset.card_product, Finset.card_univ, hpi, Fintype.card_fin,
      Fintype.card_bool,
    Fintype.card_fun, hN]
  have hf : N.factorial ≤ (N + 1) ^ N :=
    (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
  have hs : N ^ s' ≤ (N + 1) ^ s' := Nat.pow_le_pow_left (Nat.le_succ N) s'
  have he := cardBound_110 (σ := σ) (s := s) (r := r)
  have key : N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) ^ (N + s' + 1) := by
    calc N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) * (N + 1) ^ N * (N + 1) ^ s' := by
          gcongr
          · exact Nat.le_succ N
          · exact he.trans hf
      _ = (N + 1) ^ (N + s' + 1) := by ring
  unfold arithmeticVariants_3
  calc 3 * (2 * ((2 * W + 1) ^ N * (N * (card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s'))))
      = 6 * (2 * W + 1) ^ N * (N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s') := by ring
    _ ≤ 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) := by gcongr
end EtaleCoordinatesShiftCond
open EtaleCoordinatesShiftCond in
/-- 逐步推得该结论。 -/
theorem etaleCoordinatesInjOn : EtaleCoordinatesShiftCond := by
  intro σ _ _ s s' r W
  have hsub : analyticAtEq_3 '' {κ : EtaleCoord σ s s' r | κ.ShiftCond W} ⊆ ↑(univPiFinset_3 σ s s' r W) := by
    rintro _ ⟨κ, hκ, rfl⟩
    exact memProductMemUnivMem hκ
  have hinj : Set.InjOn analyticAtEq_3 {κ : EtaleCoord σ s s' r | κ.ShiftCond W} := injectiveEtaleCoordinates.injOn
  refine ⟨Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj, ?_⟩
  rw [← hinj.ncard_image]
  calc (analyticAtEq_3 '' {κ : EtaleCoord σ s s' r | κ.ShiftCond W}).ncard ≤
        (↑(univPiFinset_3 σ s s' r W) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (univPiFinset_3 σ s s' r W).card := Set.ncard_coe_finset _
    _ ≤ arithmeticVariants_3 (card σ + r) s' W := cardBound_127 W
end Arithmetic.Variants.PrAxioms.MatFld
end

/- P.M24732 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.LeadInlCarrier
open APF MvPolynomial NumberField Height Module AbcStatement V V.FinitePlaceCoreTheory
open Arithmetic.submoduleMatrix.Core (BinGauss)
/-- 要求所需的C存在。 -/
def NumFieldFinitePlaceCond_42 : Prop := ∀ d : ℕ, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ),
  finrank ℚ F = d → 0 < A → (Function.support n).Finite →
  (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ ht (u : F) ≤
      C * (1 + ∑ᶠ w, n w + Real.log |(discr F : ℝ)|) ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A
/-- 要求该结论。 -/
def ArithCond_105 : Prop := NumFieldFinrankCond_45 → NumFieldFinitePlaceCond_10 → NumFieldFinitePlaceCond_42
end Arithmetic.LeadInlCarrier
end
end

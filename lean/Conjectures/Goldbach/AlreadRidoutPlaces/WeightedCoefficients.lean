import Mathlib
import Conjectures.Goldbach.AlreadRationalRadical.LocalColumnRankConditions
import Conjectures.Goldbach.AlreadRidoutPlaces.NullCertificates
import Conjectures.Goldbach.AlreadRidoutPlaces.SquarefreeReduction
import Conjectures.Goldbach.AlreadRidoutPlaces.WeightedFactorization
import Conjectures.Goldbach.AlreadRidoutPlaces.WeightedInduction
import Conjectures.Goldbach.AlreadRidoutPlaces.WeightedMonomials

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 在剩余类上求值，将权重限制反映在系数中。 -/

/- P.M65000 → P.AbcPolynomialMethod.WeightedBinaryForms.RangeZMod
   直接导入 P.M98945、P.M32204、P.M06681、P.M53451、P.M36884、P.M91808、P.M70931、P.M25969、P.M36271、P.M38086、P.M97866、P.M99400、P.M33950、P.M44218、P.M32171、P.M74201、P.M08227、P.M77233、P.M65731、P.M75078、P.M23865、P.M36091、P.M37631、P.M05638、P.M09549、P.M97888、P.M49439、P.M97224、P.M24534、P.M17753、P.M05866、P.M82601、P.M33284、P.M80893、P.M25564、P.M54191。-/
section
namespace Arithmetic.Roth.WittDerivationOperator
/-- 组合各项代数引理，取得点值非零且阶足够大的辅助式。 原名 w439130.v447140.w851393.w144981。-/
theorem existenceAtPoint : AuxiliaryNonzero :=
  nonvanishingAuxiliary weightProductDivides (deriveParameterBound countLowerByInduction) (auxiliaryByDimension constructPowerTest shiftedWeights shiftedFactors)
    (combineOrderBounds (jetNonzero derivationCycle derivationRules) (jetDivisibility (derivativeOrder derivationRules) derivationRules) (jetDegreeBound derivationRules) sumOfFactorWeights)
    orderAtZero (derivativeOrder derivationRules) raiseOrderByFactor
    (exactOrderEvaluation evaluateConstant (linearLiftIdentity baseCoordinate (nextCoordinate baseCoordinate)) baseCoordinate derivationRules derivativeOfLinear (derivativeOrder derivationRules))
    derivationRules (directionAdapted derivativeOfLinear) (adaptPointForm derivativeOfLinear) pointCoprime evaluateConstant baseCoordinate
/-- 组合消元和方向变换，得到用头两个坐标表示的展开式。 原名 w439130.v447140.w851393.w576995。-/
theorem expansionAtPoint : LiftedExpansion :=
  expandLiftedAuxiliary weightProductDivides shiftedWeights shiftedFactors collectPowerExpansion eliminateVariablePower (chooseDirections weightProductDivides) (linearLiftIdentity baseCoordinate (nextCoordinate baseCoordinate))
    baseCoordinate (nextCoordinate baseCoordinate) restrictMultiplierWeights provePrimeSupIdentity (directionAdapted derivativeOfLinear)
end Arithmetic.Roth.WittDerivationOperator
end

/- P.M37643 → P.AbcPolynomialMethod.AllDegreesAbc.ComputableMonotoneCondition
   直接导入 P.M44363。-/
section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 把规则系统的整体大小限制传给每条规则及其各个分量。 原名 w439130.E.w541061.w746893。-/
def RuleBoundsTransfer : Prop := ∀ (T : Arithmetic.FinRules), T.ArBd → ∀ k' : ℕ, T.k ≤ k' → ∀ r ∈ T.rules,
  r.S.ForAllA (Arithmetic.IhCases.SrLam k') ∧ (r.K T.o).ForAllA (Arithmetic.IhCases.SrLam k') ∧ saMvP2 (r.K T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.ForAllA (Arithmetic.IhCases.SrLam k') ∧ saMvP2 f.P ≤ T.k ∧
    (sm6.atom (Arithmetic.IhCases.t r.z {f.ϖ} r.θ) : sm6 (Arithmetic.IhCases T.ι T.V)).ForAllA (Arithmetic.IhCases.SrLam k')
/-- 非负且逐项有上界的列表，其和介于零与长度界乘单项界之间。 原名 w439130.E.w541061.w814446。-/
def ListSumBound : Prop := ∀ {α : Type} (pl : List α) (c : α → ℝ) (k : ℕ) (b : ℝ),
  pl.length ≤ k → 0 ≤ b → (∀ f ∈ pl, 0 ≤ c f ∧ c f ≤ b) → 0 ≤ (pl.map c).sum ∧ (pl.map c).sum ≤ k * b
end Arithmetic.E.AtomRulesTh
end

/- P.M64596 → P.AbcPolynomialMethod.AtomRules.RelativeInequalityAt
   直接导入 P.M44363。-/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
variable (T : Arithmetic.FinRules)
/-- 遍历规则，收集提升后的前提以及与各局部约束相交所得的表达式。 原名 w439130.E.w541061.w395860。-/
def liftedConstraints (s : UFRep) : List (sm6 (RelativeAt T)) := T.rules.flatMap fun r =>
  up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]
/-- 要求存在避开指定整数的小素数，并为允许的数据构造相对不等式模型。 原名 w439130.E.w541061.w436298。-/
def PrimeComparison (s : UFRep) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → Arithmetic.intHt M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, Arithmetic.E.AdmRules T Q J q y e →
    ∃ L : RelativeAr T s m (fun v l => Arithmetic.intHt (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : ResGeo.ResGG p) (ζ : Ultralimits.BotCases W T.n) (σ : ℝ)
          (E : G.mat2 T.dep → ResGeo.MSS → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ PPM.ValMvP ζ (σ ^ 2) ∧
          ResGeo.LocU (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, Arithmetic.E.ZMODH q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.DepAll2 T (liftedConstraints T s) ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))
variable {T}
variable (T)
end Arithmetic.E.AtomRulesTh
end
end

/- P.M00308 → P.AbcPolynomialMethod.DerivativeIdealElimination.MvPolynomialPolynomial3
   直接导入 P.M58536。-/
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 将第二变量置为一的代数同态。 原名 w439130.v447140.w738292。-/
def dehomogenize (R : Type) [CommRing R] : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  aeval ![Polynomial.X, 1]
variable {R : Type} [CommRing R]
/-- 对齐次式先取仿射切片再按原次数齐次化，恢复原式。 原名 w439130.v447140.w251517。-/
theorem homogenizeInverse {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (dehomogenize R F).homogenize d = F :=
  Polynomial.homogenize_eq_of_isHomogeneous hF rfl
/-- 齐次二元式中每项的两个指数之和等于总次数。 原名 w439130.v447140.w354489。-/
theorem binaryDegreeSum {F : MvPolynomial (Fin 2) R} {d : ℕ}
    (hF : F.IsHomogeneous d) {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h
/-- 按第一变量的指数汇总切片上各系数。 原名 w439130.v447140.w057426。-/
theorem sliceCoefficient (F : MvPolynomial (Fin 2) R) (k : ℕ) :
    (dehomogenize R F).coeff k = ∑ m ∈ F.support, if m 0 = k then F.coeff m else 0 := by
  rw [dehomogenize, aeval_def, eval₂_eq', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases eq_or_ne (m 0) k with h | h
  · subst h
    simp [Fin.prod_univ_two, Polynomial.algebraMap_eq]
  · simp [Fin.prod_univ_two, Polynomial.algebraMap_eq, h, h.symm]
/-- 齐次式的切片系数等于原式的互补指数项系数。 原名 w439130.v447140.w662543。-/
theorem homogeneousSliceCoeff {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d)
    {k : ℕ} (hk : k ≤ d) :
    (dehomogenize R F).coeff k = F.coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) := by
  have h := Polynomial.coeff_homogenize (dehomogenize R F) d
    (Finsupp.single 0 k + Finsupp.single 1 (d - k))
  rw [homogenizeInverse hF] at h
  rw [h]
  simp [Nat.add_sub_cancel' hk]
/-- 切片的一元次数不超过原齐次次数。 原名 w439130.v447140.w051364。-/
theorem sliceDegree {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (dehomogenize R F).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [sliceCoefficient]
  refine Finset.sum_eq_zero fun m hm => ?_
  have h := binaryDegreeSum hF hm
  rw [ite_eq_right_iff]
  intro
  omega
/-- 同次齐次式若有相同的仿射切片则相等。 原名 w439130.v447140.w263773。-/
theorem equalBySlice {F G : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d)
    (hG : G.IsHomogeneous d) (h : dehomogenize R F = dehomogenize R G) : F = G := by
  rw [← homogenizeInverse hF, ← homogenizeInverse hG, h]
/-- 齐次式在第一坐标轴单位点的值等于最高纯幂项的系数。 原名 w439130.v447140.w428813。-/
theorem leadingValue {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    eval ![1, 0] F = F.coeff (Finsupp.single 0 d) := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 0 d)]
  · simp [Fin.prod_univ_two]
  · intro m hm hNeInProof
    have h := binaryDegreeSum hF hm
    have h1 : m 1 ≠ 0 := by
      intro h1
      apply hNeInProof
      ext i
      fin_cases i <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h1]
  · intro hm
    simp [notMem_support_iff.mp hm]
/-- 先改变系数环再取仿射切片，等于对切片改变系数环。 原名 w439130.v447140.w028091。-/
theorem mapSlice {S : Type} [CommRing S] (φ : R →+* S) (F : MvPolynomial (Fin 2) R) :
    dehomogenize S (MvPolynomial.map φ F) = (dehomogenize R F).map φ := by
  have h : (dehomogenize S).toRingHom.comp (MvPolynomial.map φ) =
      (Polynomial.mapRingHom φ).comp (dehomogenize R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [dehomogenize]
    · intro i
      fin_cases i <;> simp [dehomogenize]
  exact RingHom.congr_fun h F
/-- 无重因子的齐次式取仿射切片后仍无重因子。 原名 w439130.v447140.w175216。-/
theorem squarefreeSlice {K : Type} [Field K] {F : MvPolynomial (Fin 2) K} {d : ℕ}
    (hF : F.IsHomogeneous d) (hsq : Squarefree F) : Squarefree (dehomogenize K F) := by
  have hF' := homogenizeInverse hF
  have rEqZero : dehomogenize K F ≠ 0 := by
    intro h0
    apply hsq.ne_zero
    rw [← hF', h0, Polynomial.homogenize_zero]
  intro g ⟨h, hgh⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact rEqZero (by simpa using hgh)
  have listHeightLog : h ≠ 0 := by
    rintro rfl
    exact rEqZero (by simpa using hgh)
  have hdegImpl : g.natDegree + g.natDegree + h.natDegree ≤ d := by
    have := sliceDegree hF
    rwa [hgh, Polynomial.natDegree_mul (mul_ne_zero hg0 hg0) listHeightLog,
      Polynomial.natDegree_mul hg0 hg0] at this
  obtain ⟨k, hdk, hk⟩ : ∃ k, d = g.natDegree + g.natDegree + k ∧ h.natDegree ≤ k :=
    ⟨d - (g.natDegree + g.natDegree), by omega, by omega⟩
  have hprodImpl : F = g.homogenize g.natDegree * g.homogenize g.natDegree * h.homogenize k := by
    rw [← hF', hgh, hdk, Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le hk,
      Polynomial.homogenize_mul _ _ le_rfl le_rfl]
  have hu := (hsq _ ⟨_, hprodImpl⟩).map (dehomogenize K)
  rwa [show dehomogenize K (g.homogenize g.natDegree) = g from
    Polynomial.aeval_homogenize_X_one g le_rfl] at hu
end Arithmetic.Roth
end
end

/- P.M05637 → P.AbcPolynomialMethod.DerivativeIdealElimination.DepSingleLeSum
   直接导入 P.M58536、P.M58801、P.M08473。-/
section
namespace Arithmetic.Roth
open APF.PPM.WCP MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- 计算普通变量在指定深度的提升中所对应的底层坐标幂。 原名 w439130.v447140.w744804。-/
private theorem baseVariableFormula (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    grpOver p dep K (X l) = X (FinsuppWt.numEqOne h0 l) ^ p ^ (dep l - 1) := by
  rw [grpOver, aeval_X, ← FinsuppWt.aevalIdEqZero (p := p) (FinsuppWt.numEqOne h0 l)]
  rfl
omit [DecidableEq ι] in
/-- 深度均为一时，从坐标齐次式恢复同次数的普通齐次式。 原名 w439130.v447140.w595817。-/
private theorem depthOneDescent (h1 : ∀ l, dep l = 1) {Q : psIdl K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ smDep2 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ grpOver p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := FinsuppWt.supp3 (baseVariableFormula (p := p) h0) (R := Q) fun b _ =>
    FinsuppWt.neZeroLeLog (fun l l' hl => congrArg (fun w : inrE dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have hNeInProof : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have hdegImpl : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← FinsuppWt.depFinsupp (p := p) h0]
    exact depIffSupp2.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 hNeInProof
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, hNeInProof, fun b hb => ?_, hdegImpl a ha, hh⟩
  exact_mod_cast (hdegImpl b (mem_support_iff.2 hb)).trans (hdegImpl a ha).symm
/-- 在导数理想内下降一层，控制非零齐次式的新权上界。 原名 w439130.v447140.w638294。-/
private theorem descendStep [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : psIdl K dep} {γ : ℝ}
    {N₁ : ℕ} (hQ : Q ≠ 0) (hγ : Q ∈ smDep2 p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : psIdl K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ smDep2 p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ raiseDepth p dep _ K Q' ∈ idealDep p 2 Q := by
  let y : inrE dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, hSymplecticGroupMembership, hle₁, hPowBound_73, hs₁⟩ := eliminateLast hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := lowerOneDepth hy hy0 hQ₁ hSymplecticGroupMembership hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := FinsuppWt.valNonneg67 hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact idealTrans hPowBound_73 hD'
/-- 反复平方所得的尺度不小于初值。 原名 w439130.v447140.w880056。-/
private theorem scaleDominates (S N : ℕ) : N ≤ squaredScale S N :=
  (Nat.le_succ N).trans (Nat.le_self_pow (by positivity) _)
/-- 将一步降层产生的二次增长吸收到下一层的平方界。 原名 w439130.v447140.w385201。-/
private theorem scaleRecursion (S N : ℕ) : squaredScale S ((N + 1) * N) ≤ squaredScale (S + 1) N := by
  unfold squaredScale
  rw [pow_succ', pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  rw [sq, mul_add_one]
  exact Nat.add_le_add_left (Nat.le_add_left 1 N) _
/-- 按总深度递降至一层，得到次数受控的底层非零齐次式。 原名 w439130.v447140.w517179。-/
theorem homogeneousDescent : HomogeneousDescent := by
  intro S
  induction S with
  | zero =>
    intro N₁ p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := depthOneDescent h1 hQ hγ
    exact ⟨h, δ, hh, hδ, (Nat.cast_le.1 (hLe_74.trans_le hN)).trans (scaleDominates _ _),
      FinsuppWt.selfInIdeal (by positivity) _⟩
  | succ S ih =>
    intro N₁ p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := depthOneDescent h1 hQ hγ
      exact ⟨h, δ, hh, hδ, (Nat.cast_le.1 (hLe_74.trans_le hN)).trans (scaleDominates _ _),
        FinsuppWt.selfInIdeal (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have hl2Impl : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ :=
      descendStep hl2Impl hQ hγ hN ((scaleDominates _ _).trans_lt hp)
    obtain ⟨hle, h0Impl, hS'⟩ := FinsuppWt.decreaseDepth h0 hl2Impl hS
    obtain ⟨h, δ, hh, hδ, hMulBound_30, hb⟩ :=
      ih ((N₁ + 1) * N₁) p ((scaleRecursion S N₁).trans_lt hp) K ι _ Q' γ' h0Impl hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, hMulBound_30.trans (scaleRecursion S N₁), ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← raiseBaseForm hle h0Impl h, h2]
    exact idealTrans hD (raiseDepthIdeal hle hb)
end Arithmetic.Roth
end

/- P.M10984 → P.AbcPolynomialMethod.DerivativeIdealElimination.UnfoldMulLeMu2
   直接导入 P.M26281、P.M22441。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 整系数二元式的系数总量取对数后非负。 原名 w439130.v447140.w659939。-/
theorem logFormBound (F : MvPolynomial (Fin 2) ℤ) : 0 ≤ Real.log (formMass F) := by
  rcases F.support.eq_empty_or_nonempty with h | ⟨m, hm⟩
  · simp [formMass, h]
  · refine Real.log_nonneg ?_
    have hc : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
      have := mem_support_iff.1 hm
      exact_mod_cast Int.one_le_abs this
    exact hc.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)
end Arithmetic.Roth
end
end

/- P.M18430 → P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialCondition
   直接导入 P.M28530、P.M98778。-/
section
namespace Arithmetic.WittVan
/-- 将迭代次数、层数和初始权代入降层次数估计。 原名 w439130.w846084.w220699。-/
def descentBound (s m l : ℕ) : ℕ := fac5 2 m (2 * (8 * (m + 1) ^ 2 * (l + s)))
/-- 固定迭代次数和层容量后得到关于单个参数的界。 原名 w439130.w846084.w634447。-/
def specializedDescent (l : ℕ) : ℕ := descentBound (E.MonicCondition.firstThreshold + 2) (E.MonicCondition.capacityAtLevel l) l
end Arithmetic.WittVan
open MvPolynomial
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 对小于特征的参数要求消失子空间含非零多项式。 原名 w439130.w846084.w647950。-/
def VanishingFormExistence (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p →
    ∃ P, P ≠ 0 ∧ P ∈ sm14 p K m r l (8 * (m + 1) ^ 2 : ℕ) s
/-- 把非零消失式的存在转化为带有显式降层界的判据。 原名 w439130.w846084.w874774。-/
def DescentCriterion : Prop := ∀ s m l : ℕ, 0 < s → VanishingFormExistence s m l → modularCard.IsDomIsUnit (s + 1) l m (descentBound s m l)
end Arithmetic.WittVan
end
end

/- P.M20967 → P.AbcPolynomialMethod.DerivativeIdealElimination.PrimeMvPolynomialCondition
   直接导入 P.M58536。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 要求第 j 个提升坐标的归一化权按素数的幂随层级变化。 原名 w439130.v447140.w780991。-/
def LiftCoordinateWeight : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℕ) (n d j : ℕ) (G : MvPolynomial ι ℤ),
    G.IsWeightedHomogeneous w d → j < n →
    (aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) G).coeff j ∈
      smDep2 p (fun _ : ι => n) (ResGeo.PFC p) (fun l => (w l : ℝ)) ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
end Arithmetic.Roth
end
end

/- P.M28895 → P.AbcPolynomialMethod.DerivativeIdealElimination.EvalEqCoeff
   直接导入 P.M58536。-/
section
noncomputable section
namespace Arithmetic.Roth
namespace PrimeCharPCondition_82
open Polynomial
variable (p : ℕ) [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p]
/-- 乘以素数的 n 次幂使前 n 个坐标为零，并对后续坐标升幂移位。 原名 w439130.v447140.w665081.w843543。-/
theorem wittShift (y : WittVector p k) : ∀ n : ℕ,
    (∀ i < n, (y * (p : WittVector p k) ^ n).coeff i = 0) ∧
      ∀ i, (y * (p : WittVector p k) ^ n).coeff (i + n) = y.coeff i ^ p ^ n := by
  intro n
  induction n with
  | zero => exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i => by simp⟩
  | succ n ih =>
    have e : y * (p : WittVector p k) ^ (n + 1) =
        WittVector.verschiebung (WittVector.frobenius (y * (p : WittVector p k) ^ n)) := by
      rw [WittVector.verschiebung_frobenius, pow_succ, mul_assoc]
    rw [e]
    refine ⟨fun i hi => ?_, fun i => ?_⟩
    · cases i with
      | zero => exact WittVector.verschiebung_coeff_zero _
      | succ j =>
        rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_frobenius_charP, ih.1 j (by omega),
          zero_pow hp.out.ne_zero]
    · rw [show i + (n + 1) = (i + n) + 1 by omega, WittVector.verschiebung_coeff_succ,
        WittVector.coeff_frobenius_charP, ih.2 i, ← pow_mul, ← pow_succ]
variable [PerfectRing k p]
/-- 素数幂整除向量等价于起始若干坐标全为零。 原名 w439130.v447140.w665081.w383297。-/
theorem wittPowerDvd (n : ℕ) (x : WittVector p k) :
    (p : WittVector p k) ^ n ∣ x ↔ ∀ i < n, x.coeff i = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i hi
    rw [mul_comm]
    exact (wittShift p y n).1 i hi
  · intro h
    by_cases hx : x = 0
    · rw [hx]; exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
    by_cases hmn : n ≤ m
    · exact (pow_dvd_pow _ hmn).mul_right _
    · exfalso
      have h1 := h m (by omega)
      have h2 := (wittShift p b m).2 0
      rw [zero_add, mul_comm] at h2
      rw [h2] at h1
      exact hb (pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.mp h1)
/-- 用前 n 个坐标的消失刻画素数理想幂的成员关系。 原名 w439130.v447140.w665081.w835477。-/
theorem adicMemCoords (n : ℕ) (x : WittVector p k) :
    x ∈ ((Ideal.span {(p : WittVector p k)}) ^ n • ⊤ : Submodule (WittVector p k) (WittVector p k)) ↔
      ∀ i < n, x.coeff i = 0 := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact wittPowerDvd p n x
omit [PerfectRing k p] in
/-- 截断向量相等当且仅当前 n 个坐标逐个相等。 原名 w439130.v447140.w665081.w763967。-/
theorem truncationCoords (n : ℕ) (x y : WittVector p k) :
    WittVector.truncate n x = WittVector.truncate n y ↔ ∀ i < n, x.coeff i = y.coeff i := by
  constructor
  · intro h i hi
    have := congrArg (fun t => TruncatedWittVector.coeff ⟨i, hi⟩ t) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    ext i
    simp [WittVector.coeff_truncate, h i i.2]
omit [PerfectRing k p] in
/-- 以差向量的首段消失刻画两向量首段一致。 原名 w439130.v447140.w665081.w506843。-/
theorem subtractionCoords (n : ℕ) (x y : WittVector p k) :
    (∀ i < n, (x - y).coeff i = 0) ↔ ∀ i < n, x.coeff i = y.coeff i := by
  rw [← truncationCoords p n x y, ← sub_eq_zero, ← map_sub, ← (WittVector.truncate n).map_zero,
    truncationCoords p n (x - y) 0]
  simp
/-- 模理想幂同余恰好等价于前 n 个坐标相同。 原名 w439130.v447140.w665081.w271837。-/
theorem adicCongruence (n : ℕ) (x y : WittVector p k) :
    x ≡ y [SMOD ((Ideal.span {(p : WittVector p k)}) ^ n • ⊤ : Submodule (WittVector p k) (WittVector p k))] ↔
      ∀ i < n, x.coeff i = y.coeff i := by
  rw [SModEq.sub_mem, adicMemCoords, subtractionCoords]
/-- 由截断与同余的对应证明向量环关于素数理想完备。 原名 w439130.v447140.w665081.v628151。-/
theorem wittComplete : IsAdicComplete (Ideal.span {(p : WittVector p k)}) (WittVector p k) where
  haus' x hx := by
    ext i
    have := (adicCongruence p (i + 1) x 0).1 (hx (i + 1)) i (Nat.lt_succ_self i)
    simpa using this
  prec' f hf := by
    refine ⟨WittVector.mk p (fun i => (f (i + 1)).coeff i), fun n => ?_⟩
    rw [adicCongruence]
    intro i hi
    exact ((adicCongruence p (i + 1) _ _).1 (hf (Nat.succ_le_of_lt hi)) i (Nat.lt_succ_self i)).symm
/-- 提升约化多项式的单根，指定提升根的首坐标。 原名 w439130.v447140.w665081.w673075。-/
theorem liftSimpleRoot (f : Polynomial (WittVector p k)) (hf : IsUnit f.leadingCoeff)
    (a : k) (ha : (f.map WittVector.constantCoeff).eval a = 0)
    (hd : (f.map WittVector.constantCoeff).derivative.eval a ≠ 0) :
    ∃ ρ : WittVector p k, f.eval ρ = 0 ∧ ρ.coeff 0 = a := by
  haveI := wittComplete p (k := k)
  haveI := IsAdicComplete.henselianRing (WittVector p k) (Ideal.span {(p : WittVector p k)})
  have hφ : ∀ x : WittVector p k, WittVector.constantCoeff x = x.coeff 0 := fun _ => rfl
  have c0 : ∀ (g : Polynomial (WittVector p k)) (x : WittVector p k),
      (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
    intro g x
    rw [← hφ, ← hφ, Polynomial.eval_map, Polynomial.eval₂_hom]
  have h1 : ∀ z : WittVector p k, z ∈ Ideal.span {(p : WittVector p k)} ↔ z.coeff 0 = 0 := by
    intro z
    rw [Ideal.mem_span_singleton, ← pow_one (p : WittVector p k), wittPowerDvd]
    exact ⟨fun h => h 0 Nat.one_pos, fun h i hi => by rw [Nat.lt_one_iff.mp hi]; exact h⟩
  obtain ⟨u, hu⟩ := hf
  have hmonImpl : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  have hgm : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).map WittVector.constantCoeff =
      Polynomial.C (WittVector.constantCoeff (↑u⁻¹ : WittVector p k)) * f.map WittVector.constantCoeff := by
    rw [Polynomial.map_mul, Polynomial.map_C]
  have hcu : WittVector.constantCoeff (↑u⁻¹ : WittVector p k) ≠ 0 :=
    (u⁻¹.isUnit.map WittVector.constantCoeff).ne_zero
  obtain ⟨ρ, hρ, hTsupportEqBallSubsetBall⟩ := HenselianRing.is_henselian _ hmonImpl (WittVector.teichmuller p a) (by
      rw [h1, c0, WittVector.teichmuller_coeff_zero, hgm, Polynomial.eval_mul, Polynomial.eval_C, ha,
        mul_zero]) (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := k) _ ?_)
      rw [c0, WittVector.teichmuller_coeff_zero, ← Polynomial.derivative_map, hgm,
        Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
      exact mul_ne_zero hcu hd)
  refine ⟨ρ, ?_, ?_⟩
  · have e : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).eval ρ = 0 := hρ
    rw [Polynomial.eval_mul, Polynomial.eval_C] at e
    exact (u⁻¹.isUnit.mul_right_eq_zero).1 e
  · have e := (h1 _).1 hTsupportEqBallSubsetBall
    rw [← hφ, map_sub, hφ, hφ, WittVector.teichmuller_coeff_zero, sub_eq_zero] at e
    exact e
end PrimeCharPCondition_82
end Arithmetic.Roth
end
end

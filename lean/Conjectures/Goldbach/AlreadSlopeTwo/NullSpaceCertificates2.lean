import Conjectures.Goldbach.AlreadSlopeTwo.NullSpaceCertificates
import Conjectures.Goldbach.AlreadSlopeTwo.RankComparison2

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 用维特坐标记录方程的消失条件，考察弗罗贝尼乌斯作用下的零空间。 -/

section -- P.M80970
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
/-- 用乘方定义 mvPolyAux_269。 -/
def mvPolyAux_269 (r : ℕ) : MvPolynomial (LtA r) ℤ := rkEqSm r 0 * (rkEqSm r 2 * X (LtA.q 1) + X LtA.equivPerm_2 ^ r * rkEqSm r 1 * X (LtA.q 2))
/-- 用乘方定义 mvPolyAux_246。 -/
def mvPolyAux_246 (r : ℕ) : MvPolynomial (LtA r) ℤ := rkEqSm r 1 * (rkEqSm r 2 * X (LtA.q 0) - X LtA.coeffGt ^ r * rkEqSm r 0 * X (LtA.q 2))
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
/-- 根据条件分段定义 isoLin。 -/ def isoLin : psIdl K (arithmeticAux_2 r m) →ₐ[K] psIdl K (arithmeticAux_2 r m) :=
  ev (p := p) K (arithmeticAux_2 r m) fun y => if y = LtA.aevalEqCoeff then aevalId p (arithmeticAux_2 r m) K LtA.aevalEqCoeff + aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_269 r)
    else if y = LtA.b0A then aevalId p (arithmeticAux_2 r m) K LtA.b0A + aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_246 r) else aevalId p (arithmeticAux_2 r m) K y
/-- 根据条件分段定义 mvPolyAux_72。 -/ def mvPolyAux_72 : psIdl K (arithmeticAux_2 r m) →ₐ[K] psIdl K (arithmeticAux_2 r m) :=
  ev (p := p) K (arithmeticAux_2 r m) fun y => if y = LtA.aevalEqCoeff then aevalId p (arithmeticAux_2 r m) K LtA.aevalEqCoeff - aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_269 r)
    else if y = LtA.b0A then aevalId p (arithmeticAux_2 r m) K LtA.b0A - aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_246 r) else aevalId p (arithmeticAux_2 r m) K y
end
/-- 以 ⟨(y, 0), Nat.succ_pos m⟩ 定义此量。 -/ def elimInr_44 {r m : ℕ} (y : LtA r) : inrE (arithmeticAux_2 r m) := ⟨(y, 0), Nat.succ_pos m⟩
/-- 规定乘方所需满足的全称条件。 -/ def SubmodElimInrCond (p r s l m : ℕ) (a : ProjH (arithmeticAux_2 r m)) : Prop :=
  1 ≤ idlEqP p (valLtOne2 {LtA.aevalEqCoeff, LtA.b0A}) a ∨ ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory.ex r j →
      (APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory.ex r j - 1) * (sm26 m * (l - (2 * s + 1))) * p ^ m ≤ a (elimInr_44 (LtA.u v j))
/-- 规定系数所需满足的全称条件。 -/ def PrimeMvPolyCond_57 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m : ℕ), 2 ≤ r →
  (∀ Q, mvPolyAux_72 p (APF.ResGeo.PFC p) r m (isoLin p (APF.ResGeo.PFC p) r m Q) = Q) ∧
  (∀ (j : ℕ) (hj : j < m + 1), mvPolyAux_72 p (APF.ResGeo.PFC p) r m (X ⟨(LtA.aevalEqCoeff, j), hj⟩) = (aevalAevalEq p _ r m 0).coeff j ∧
    mvPolyAux_72 p (APF.ResGeo.PFC p) r m (X ⟨(LtA.b0A, j), hj⟩) = (aevalAevalEq p _ r m 1).coeff j) ∧
  (∀ (y : LtA r) (j : ℕ) (hj : j < m + 1), y ≠ LtA.aevalEqCoeff → y ≠ LtA.b0A → mvPolyAux_72 p (APF.ResGeo.PFC p) r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩) ∧
  (∀ (x : ℝ) (Q : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)), 0 ≤ x → Q ∈ smDep p (arithmeticAux_2 r m) _ 1 x →
    mvPolyAux_72 p (APF.ResGeo.PFC p) r m Q ∈ smDep p (arithmeticAux_2 r m) _ 1 (6 * r ^ 4 * x)) ∧
  ∀ (x y : ℝ) (Q : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)), 0 ≤ y → Q ∈ smDep p (arithmeticAux_2 r m) _ 1 x →
    Q ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.aevalEqCoeff, LtA.b0A}) y →
    isoLin p (APF.ResGeo.PFC p) r m Q ∈ smDep p (arithmeticAux_2 r m) _ 1 (x + 6 * r ^ 4 * y) ∧
      isoLin p (APF.ResGeo.PFC p) r m Q ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.aevalEqCoeff, LtA.b0A}) y
/-- 要求满足 SubmodElimInrCond p r s l m a。 -/
def PrimeSubfieldCond_39 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : psIdl (APF.ResGeo.PFC p) (depA 2 (m + 1)))
  (Pt : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ sm14 p (APF.ResGeo.PFC p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (APF.ResGeo.PFC p) (depA 2 (m + 1)) (aevalEqCoeffGt p (APF.ResGeo.PFC p) r m) P =
      (grpOver_2 p _ r m LtA.coeffGt * grpOver_2 p _ r m LtA.equivPerm_2) ^ submodUniv_2 r s l m * Pt →
  ∀ a ∈ (isoLin p (APF.ResGeo.PFC p) r m Pt).support, SubmodElimInrCond p r s l m a
/-- 规定子模所需满足的全称条件。 -/
def PrimeSubfieldCond_34 : Prop := PrimeCharPCond_15 → PrimeMvPolyCond_57 → ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (Q : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)),
  2 ≤ r → 2 * s + 1 ≤ l → submodUniv_3 r s l m ≤ k → Q ∈ smDep p (arithmeticAux_2 r m) _ 1 (((r + 1) * (2 * sm26 m * (l + s)) : ℕ) : ℝ) →
  Q ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.aevalEqCoeff, LtA.b0A}) ((2 * sm26 m * (l + s) : ℕ) : ℝ) →
  (∀ a ∈ (isoLin p (APF.ResGeo.PFC p) r m Q).support, SubmodElimInrCond p r s l m a) →
  Q ∈ (Submodule.span (APF.ResGeo.PFC p) {grpOver_2 p _ r m LtA.maxLeRange ^ (sm26 m * (l - (2 * s + 1)))} ⊔
    submodAux_76 p (APF.ResGeo.PFC p) r m k) * smDep p (arithmeticAux_2 r m) _ 1 (submodUniv_3 r s l m)
/-- 规定和所需满足的全称条件。 -/ def PrimeSubfieldCond_35 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (Pt : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)),
  2 ≤ r → 2 * s + 1 ≤ l → Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.aevalEqCoeff}) ((sm26 m * (l + s) : ℕ) : ℝ) →
  Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.b0A}) ((sm26 m * (l + s) : ℕ) : ℝ) →
  Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.coeffGt}) ((sm26 m * (l + 2 * s * r) : ℕ) : ℝ) →
  Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.equivPerm_2}) ((sm26 m * (l + 2 * s * r) : ℕ) : ℝ) →
  Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ)) 0 →
  Pt ∈ smDep p (arithmeticAux_2 r m) _ 1 (((r + 1) * (2 * sm26 m * (l + s)) : ℕ) : ℝ) ∧
    Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.aevalEqCoeff, LtA.b0A}) ((2 * sm26 m * (l + s) : ℕ) : ℝ)
/-- 要求 Pt = succPos_3。 -/ def PrimeSubfieldCond_37 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m g : ℕ) (Pt succPos_3 : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)),
  (grpOver_2 p _ r m LtA.coeffGt * grpOver_2 p _ r m LtA.equivPerm_2) ^ g * Pt = (grpOver_2 p _ r m LtA.coeffGt * grpOver_2 p _ r m LtA.equivPerm_2) ^ g * succPos_3 → Pt = succPos_3
/-- 逐步推得条件 PrimeSubfieldCond_24。 -/
theorem hESubmodUniv (hR : PrimeCharPCond_15) (depAux_133 : PrimeMvPolyCond_57) (factAux_2 : PrimeSubfieldCond_39) (hA : PrimeSubfieldCond_34) (hF : PrimeSubfieldCond_19) (hcomapEq : PrimeSubfieldCond_35)
    (hU : PrimeSubfieldCond_37) : PrimeSubfieldCond_24 := by
  intro p _ r s l m k P Pt hr hl hp hk hP hE
  obtain ⟨succPos_3, hEImpl, h1, h2, h3, h4, h5⟩ := hF p r s l m P hr hl hp hP
  have e : Pt = succPos_3 := hU p r m (submodUniv_2 r s l m) Pt succPos_3 (hE.symm.trans hEImpl)
  subst e
  obtain ⟨hAlgebraMapEqHd, hDistGtInl⟩ := hcomapEq p r s l m Pt hr hl h1 h2 h3 h4 h5
  exact hA hR depAux_133 p r s l m k Pt hr hl hk hAlgebraMapEqHd hDistGtInl (factAux_2 p r s l m P Pt hr hl hp hP hE)
end Arithmetic.A
end
end

section -- P.M58091
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
namespace FilterPosAddFilterNegSupportFilterTheory
section deg
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
omit [Fact p.Prime] in
/-- 改写后证明 idlEqP p ω a = idlEqP p ω' a。 -/ theorem finsuppWeightApplyEq {ω ω' : ι → ℝ} {a : ProjH dep} (h : ∀ v ∈ a.support, ω v.1.1 = ω' v.1.1) :
    idlEqP p ω a = idlEqP p ω' a := by
  simp only [idlEqP, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v hvAux => by rw [h v hvAux]
omit [Fact p.Prime] in
/-- 化简后得到 idlEqP p (0 : ι → ℝ) a = 0。 -/ theorem valueEqZero_753 (a : ProjH dep) : idlEqP p (0 : ι → ℝ) a = 0 := by
  simp [idlEqP, Finsupp.weight_apply, Finsupp.sum]
/-- 改写后证明左端元素属于 smDep p dep K ω γ。 -/ theorem monomialMemSubmodDep_9 {K : Type} [Field K] (ω : ι → ℝ) (a : ProjH dep) {γ : ℝ} (h : idlEqP p ω a ≤ γ) :
    (monomial a (1 : K) : psIdl K dep) ∈ smDep p dep K ω γ := depIffSupp.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]; exact h
/-- 逐步推得 Q ∈ smDep p dep K ω γ'。 -/ theorem qMemDep_5 {K : Type} [Field K] {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : psIdl K dep}
    (hQ : Q ∈ smDep p dep K ω γ) : Q ∈ smDep p dep K ω γ' := depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
end deg
/-- 根据条件分段定义 mvPolyAux_143。 -/ def mvPolyAux_143 {r m : ℕ} (w : inrE (arithmeticAux_2 r m)) : inrE (fun _ : Fin 7 => m + 1) :=
  ⟨(if w.1.1 = LtA.b0A then 1 else 0, w.1.2), w.2⟩
/-- 改写后证明左端表达式等于 idlEqP p (1 : LtA r → ℝ) A。 -/ theorem finsuppMapDomain_6 (p : ℕ) {r m : ℕ} (A : ProjH (arithmeticAux_2 r m)) :
    idlEqP p (1 : Fin 7 → ℝ) (Finsupp.mapDomain mvPolyAux_143 A) = idlEqP p (1 : LtA r → ℝ) A := by
  simp only [idlEqP, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index]
  · rfl
  · intro b; simp
  · intro b m1 prodEqMul; exact add_smul _ _ _
/-- 用和式定义 E1Impl。 -/ def E1Impl (p r m : ℕ) : ProjH (arithmeticAux_2 r m) :=
  ∑ v : Fin 3, ∑ j : Fin (r ^ 2 + 1), Finsupp.single (elimInr_44 (LtA.u v j)) ((ex r j - 1) * p ^ m)
/-- 化简后得到elimInr_44的等价条件。 -/ theorem elimInr_72 {r m : ℕ} {v v' : Fin 3} {j j' : Fin (r ^ 2 + 1)} :
    (elimInr_44 (m := m) (LtA.u v' j') : inrE (arithmeticAux_2 r m)) = elimInr_44 (LtA.u v j) ↔ v' = v ∧ j' = j := by
  constructor
  · intro h
    have := congrArg (fun w : inrE (arithmeticAux_2 r m) => w.1.1) h
    simpa [elimInr_44] using this
  · rintro ⟨rfl, rfl⟩; rfl
/-- 求出 E1Impl p r m (elimInr_44 (LtA.u v j)) 的等价表达式。 -/ theorem powEq_844 (p : ℕ) {r m : ℕ} (v : Fin 3) (j : Fin (r ^ 2 + 1)) :
    E1Impl p r m (elimInr_44 (LtA.u v j)) = (ex r j - 1) * p ^ m := by
  simp [E1Impl, Finsupp.finsetSum_apply, Finsupp.single_apply, elimInr_72, ite_and]
/-- 化简后得到 E1Impl p r m w = 0。 -/ theorem valueEqZero_1418 (p : ℕ) {r m : ℕ} (w : inrE (arithmeticAux_2 r m)) (hw : ∀ v j, elimInr_44 (LtA.u v j) ≠ w) :
    E1Impl p r m w = 0 := by
  simp [E1Impl, Finsupp.finsetSum_apply, Finsupp.single_apply, hw]
/-- 改写后证明左端表达式等于 monomial (E1Impl p r m) 1。 -/ theorem grpOverEqMonom_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) :
    grpOver p (arithmeticAux_2 r m) K (map (Int.castRingHom K) (mvP4 r)) = monomial (E1Impl p r m) 1 := by
  simp only [E1Impl, monomial_sum_one, ← X_pow_eq_monomial, mvP4, map_prod, map_pow, map_X]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [grpOver, aeval_X, aevalId, WittVector.coeff_mk, arithmeticAux_2, Nat.add_sub_cancel, dif_pos (Nat.succ_pos m)]
  rw [← pow_mul, mul_comm]
  rfl
end FilterPosAddFilterNegSupportFilterTheory
open FilterPosAddFilterNegSupportFilterTheory in
/-- 分情况证明条件 PrimeSubfieldCond_34。 -/ theorem submodAux_440 : PrimeSubfieldCond_34 := by
  intro hR depAux_133 p _ r s l m k Q hr hl hk hQ1Aux hEvalEvalEq hZImpl
  obtain ⟨h1, h2, h3, h4, h5⟩ := depAux_133 p r m hr
  set D1 : ℝ := ((2 * sm26 m * (l + s) : ℕ) : ℝ) with hD1
  set EvalEvalCondition : ℕ := sm26 m * (l - (2 * s + 1)) with linearCombinationAux_4
  have hr2Aux : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have he0 : (r : ℝ) + 2 ≤ 6 * (r : ℝ) ^ 4 := by
    have h3Aux : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have h4Impl : (r : ℝ) ^ 4 = r * r ^ 3 := by ring
    nlinarith
  have hD0 : (0 : ℝ) ≤ D1 := Nat.cast_nonneg _
  have hG0Aux : (EvalEvalCondition : ℝ) ≤ D1 := by
    rw [hD1]
    exact_mod_cast (show EvalEvalCondition ≤ 2 * sm26 m * (l + s) by
      calc EvalEvalCondition ≤ sm26 m * (2 * (l + s)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * sm26 m * (l + s) := by ring)
  have hKBound : ((submodUniv_3 r s l m : ℕ) : ℝ) = 3 * (6 * (r : ℝ) ^ 4) * D1 := by
    rw [hD1]; simp only [submodUniv_3]; push_cast; ring
  have hkkImpl : ((submodUniv_3 r s l m : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  have hx : ((((r + 1) * (2 * sm26 m * (l + s)) : ℕ) : ℝ)) = ((r : ℝ) + 1) * D1 := by
    rw [hD1]; push_cast; ring
  have hk1Aux : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold submodUniv_3
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)))
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (by unfold sm26; positivity)) (by omega))
  have colEqMemValSubring : ((r : ℝ) + 2) * D1 ≤ 6 * (r : ℝ) ^ 4 * D1 := mul_le_mul_of_nonneg_right he0 hD0
  have hRangeEq_4 : 0 ≤ (r : ℝ) * D1 := mul_nonneg (Nat.cast_nonneg _) hD0
  have honeA : ∀ l' : LtA r, (0 : ℝ) ≤ (1 : LtA r → ℝ) l' := fun _ => by simp
  have hfix : ∀ b : ProjH (arithmeticAux_2 r m), (∀ w ∈ b.support, w.1.1 ∉ ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r))) →
      mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial b 1) = monomial b 1 := by
    intro b hb
    rw [aeval_unique (mvPolyAux_72 p (APF.ResGeo.PFC p) r m), aeval_monomial, monomial_eq, map_one, C_1, one_mul, one_mul]
    refine Finsupp.prod_congr fun w hw => ?_
    have hy := hb _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact congrArg (· ^ b w) (h3 w.1.1 w.1.2 w.2 hy.1 hy.2)
  have hab : (LtA.aevalEqCoeff : LtA r) ≠ LtA.b0A := by simp [LtA.aevalEqCoeff, LtA.b0A]
  have key : ∀ a ∈ (isoLin p (APF.ResGeo.PFC p) r m Q).support, mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial a 1) ∈
        (Submodule.span (APF.ResGeo.PFC p) {grpOver_2 p _ r m LtA.maxLeRange ^ EvalEvalCondition} ⊔
          submodAux_76 p (APF.ResGeo.PFC p) r m k) * smDep p (arithmeticAux_2 r m) _ 1 (submodUniv_3 r s l m) := by
    intro a ha
    obtain ⟨hs1, hs2Aux⟩ := h5 _ _ Q hD0 hQ1Aux hEvalEvalEq
    have hSupportFilter_2 := depIffSupp.1 hs1 a ha
    have hDist8 := depIffSupp.1 hs2Aux a ha
    rw [hx] at hSupportFilter_2
    obtain ⟨A, hA⟩ : ∃ A, A = a.filter (fun w => w.1.1 ∈ ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r))) := ⟨_, rfl⟩
    obtain ⟨R, hSmEqMaxSm⟩ : ∃ R, R = a.filter (fun w => ¬ w.1.1 ∈ ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r))) := ⟨_, rfl⟩
    have hAddEqFinsupp : A + R = a := by rw [hA, hSmEqMaxSm]; exact Finsupp.filter_pos_add_filter_neg a _
    have hByEq_575 : ∀ w ∈ A.support, w.1.1 ∈ ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r)) := by
      intro w hw; rw [hA, Finsupp.support_filter, Finset.mem_filter] at hw; exact hw.2
    have hSupportEqBy_10 : ∀ w ∈ R.support, w.1.1 ∉ ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r)) := by
      intro w hw; rw [hSmEqMaxSm, Finsupp.support_filter, Finset.mem_filter] at hw; exact hw.2
    have hSupportFilter : idlEqP p 1 A = idlEqP p (valLtOne2 {LtA.aevalEqCoeff, LtA.b0A}) a := by
      rw [← hAddEqFinsupp, mLeAdd, finsuppWeightApplyEq (ω' := 0) (a := R) (fun w hw => by simp [valLtOne2, hSupportEqBy_10 w hw]), valueEqZero_753, add_zero]
      exact finsuppWeightApplyEq fun w hw => by simp [valLtOne2, hByEq_575 w hw]
    have sumSm : idlEqP p 1 a = idlEqP p 1 A + idlEqP p 1 R := by rw [← hAddEqFinsupp, mLeAdd]
    have hToNNRealEqCoeToNNReal_4 : 0 ≤ idlEqP p 1 A := degNonneg honeA A
    have hDegreeNonnegEq_3 : 0 ≤ idlEqP p 1 R := degNonneg honeA R
    have hdA : idlEqP p 1 A ≤ D1 := hSupportFilter ▸ hDist8
    have hsplit : mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial a 1) = mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial A 1) * monomial R 1 := by
      have : (monomial a (1 : APF.ResGeo.PFC p) : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)) =
          monomial A 1 * monomial R 1 := by rw [monomial_mul, one_mul, hAddEqFinsupp]
      rw [this, map_mul, hfix R hSupportEqBy_10]
    have hFinrankEqNatDegree_2 : mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial A 1) ∈
        smDep p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) 1 (6 * r ^ 4 * idlEqP p 1 A) := h4 _ _ hToNNRealEqCoeToNNReal_4 (monomialMemSubmodDep_9 _ _ le_rfl)
    have hCoeffBound_2 : ev (APF.ResGeo.PFC p) (fun _ : Fin 7 => m + 1) (aevalAevalEq p (APF.ResGeo.PFC p) r m)
        (monomial (Finsupp.mapDomain mvPolyAux_143 A) 1) = mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial A 1) := by
      rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_mapDomain_index,
        aeval_unique (mvPolyAux_72 p (APF.ResGeo.PFC p) r m), aeval_monomial, map_one, one_mul]
      · refine Finsupp.prod_congr fun w hw => ?_
        have hy := hByEq_575 _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        show ((aevalAevalEq p _ r m (mvPolyAux_143 w).1.1).coeff w.1.2) ^ A w = mvPolyAux_72 p _ r m (X w) ^ A w
        rcases hy with hy | hy
        · have hw2Aux : w = (⟨(LtA.aevalEqCoeff, w.1.2), w.2⟩ : inrE (arithmeticAux_2 r m)) := Subtype.ext (Prod.ext hy rfl)
          have e := (h2 w.1.2 w.2).1
          rw [← hw2Aux] at e
          rw [e]
          simp only [mvPolyAux_143, hy, if_neg hab]
        · have hw2Aux : w = (⟨(LtA.b0A, w.1.2), w.2⟩ : inrE (arithmeticAux_2 r m)) := Subtype.ext (Prod.ext hy rfl)
          have e := (h2 w.1.2 w.2).2
          rw [← hw2Aux] at e
          rw [e]
          simp only [mvPolyAux_143, hy, if_true]
      · intro b; simp
      · intro b m1 prodEqMul; exact pow_add _ _ _
    rcases hZImpl a ha with hz | hz
    ·
      have hmem : mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial A 1) ∈ submodAux_76 p (APF.ResGeo.PFC p) r m k := by
        rw [← hCoeffBound_2]
        unfold submodAux_76 sm15
        refine Submodule.mem_map.2 ⟨monomial (Finsupp.mapDomain mvPolyAux_143 A) 1, Submodule.mem_inf.2 ⟨?_, ?_⟩, rfl⟩
        · exact depIffSupp3.2 fun b hb => by
            rw [Finset.mem_singleton.1 (support_monomial_subset hb), finsuppMapDomain_6, hSupportFilter]; exact hz
        · refine monomialMemSubmodDep_9 _ _ ?_
          rw [finsuppMapDomain_6]
          linarith
      rw [hsplit]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_right hmem) (monomialMemSubmodDep_9 _ _ ?_)
      linarith
    ·
      obtain ⟨g, hgdef⟩ : ∃ g, g = grpOver p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) (map (Int.castRingHom _) (mvP4 r)) :=
        ⟨_, rfl⟩
      have hle : EvalEvalCondition • E1Impl p r m ≤ R := by
        refine Finsupp.le_def.2 fun w => ?_
        rw [Finsupp.smul_apply, smul_eq_mul]
        by_cases hw : ∃ v j, elimInr_44 (LtA.u v j) = w
        · obtain ⟨v, j, rfl⟩ := hw
          rw [powEq_844, hSmEqMaxSm, Finsupp.filter_apply, if_pos (by simp [elimInr_44])]
          by_cases he : 2 ≤ ex r j
          · calc EvalEvalCondition * ((ex r j - 1) * p ^ m) = (ex r j - 1) * EvalEvalCondition * p ^ m := by ring
              _ ≤ _ := hz v j he
          · have : ex r j - 1 = 0 := by omega
            simp [this]
        · push_neg at hw
          rw [valueEqZero_1418 p w hw, mul_zero]
          exact Nat.zero_le _
      obtain ⟨R', hR'⟩ : ∃ R', R' = R - EvalEvalCondition • E1Impl p r m := ⟨_, rfl⟩
      have hAddEqHR : EvalEvalCondition • E1Impl p r m + R' = R := by rw [hR']; exact add_tsub_cancel_of_le hle
      have hMonomEq_3 : (monomial R (1 : APF.ResGeo.PFC p) : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)) = g ^ EvalEvalCondition * monomial R' 1 := by
        rw [hgdef, grpOverEqMonom_2, monomial_pow, one_pow, monomial_mul, one_mul, hAddEqHR]
      have inrGt : idlEqP p 1 R = EvalEvalCondition * idlEqP p 1 (E1Impl p r m) + idlEqP p 1 R' := by
        rw [← hAddEqHR, mLeAdd]
        simp only [idlEqP, map_nsmul, nsmul_eq_mul]
      have hAlgebraMapEq_83 : 0 ≤ idlEqP p 1 (E1Impl p r m) := degNonneg honeA _
      have hDegreeNonnegEq : 0 ≤ idlEqP p 1 R' := degNonneg honeA _
      have hContinuousEqBy : grpOver_2 p (APF.ResGeo.PFC p) r m LtA.maxLeRange ∈ smDep p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) 1 1 := by
        have := grpDep (p := p) (dep := arithmeticAux_2 r m) (K := APF.ResGeo.PFC p) (fun _ => Nat.le_add_left 1 m)
          (isHomogeneous_X (APF.ResGeo.PFC p) (LtA.maxLeRange : LtA r))
        exact depIffSupp.2 fun b hb => by rw [depIffSupp2.1 this b hb]; simp
      have hg : g ∈ smDep p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) 1 (idlEqP p 1 (E1Impl p r m)) := by
        rw [hgdef, grpOverEqMonom_2]; exact monomialMemSubmodDep_9 _ _ le_rfl
      obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Finset.range EvalEvalCondition, grpOver_2 p (APF.ResGeo.PFC p) r m LtA.maxLeRange ^ i * g ^ (EvalEvalCondition - 1 - i) :=
        ⟨_, rfl⟩
      have hgeom : S * (grpOver_2 p (APF.ResGeo.PFC p) r m LtA.maxLeRange - g) = grpOver_2 p (APF.ResGeo.PFC p) r m LtA.maxLeRange ^ EvalEvalCondition - g ^ EvalEvalCondition := by
        rw [hS]; exact geom_sum₂_mul _ _ _
      have hNatDegreeEq_15 : S ∈ smDep p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) 1 (EvalEvalCondition + EvalEvalCondition * idlEqP p 1 (E1Impl p r m)) := by
        rw [hS]
        refine Submodule.sum_mem _ fun i mvPolyAux_63 => ?_
        have hi' : i < EvalEvalCondition := Finset.mem_range.1 mvPolyAux_63
        refine qMemDep_5 ?_ (mulDep (powDep hContinuousEqBy i) (powDep hg (EvalEvalCondition - 1 - i)))
        have e1 : (i : ℝ) ≤ EvalEvalCondition := by exact_mod_cast hi'.le
        have e2 : ((EvalEvalCondition - 1 - i : ℕ) : ℝ) ≤ EvalEvalCondition := by exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
        have e3A := mul_le_mul_of_nonneg_right e2 hAlgebraMapEq_83
        linarith
      have hrel : grpOver_2 p (APF.ResGeo.PFC p) r m LtA.maxLeRange - g ∈ submodAux_76 p (APF.ResGeo.PFC p) r m k := by
        have := hR p r m k 6 hk1Aux
        have e6 : rel r 6 = X LtA.maxLeRange - mvP4 r := rfl
        rw [e6] at this
        simp only [map_sub, map_X] at this
        rw [hgdef]
        exact this
      have hc : mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial A 1) * monomial R' 1 ∈
          smDep p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) 1 (6 * r ^ 4 * idlEqP p 1 A + idlEqP p 1 R') :=
        mulDep hFinrankEqNatDegree_2 (monomialMemSubmodDep_9 _ _ le_rfl)
      have heq : mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial a 1) =
          grpOver_2 p (APF.ResGeo.PFC p) r m LtA.maxLeRange ^ EvalEvalCondition * (mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial A 1) * monomial R' 1) -
          (grpOver_2 p (APF.ResGeo.PFC p) r m LtA.maxLeRange - g) * (S * (mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial A 1) * monomial R' 1)) := by
        rw [hsplit, hMonomEq_3]
        linear_combination (mvPolyAux_72 p (APF.ResGeo.PFC p) r m (monomial A 1) * monomial R' 1) * hgeom
      have IsNoetherianRingIsAlgCond : 6 * (r : ℝ) ^ 4 * idlEqP p 1 A ≤ 6 * (r : ℝ) ^ 4 * D1 := mul_le_mul_of_nonneg_left hdA (by positivity)
      have valuationSubringAux_4 : (6 * (r : ℝ) ^ 4 - 1) * idlEqP p 1 A ≤ (6 * (r : ℝ) ^ 4 - 1) * D1 := mul_le_mul_of_nonneg_left hdA (by linarith)
      have MatrixIntermediateFieldCond_4 : 0 ≤ (EvalEvalCondition : ℝ) * idlEqP p 1 (E1Impl p r m) := mul_nonneg (Nat.cast_nonneg _) hAlgebraMapEq_83
      rw [heq]
      refine Submodule.sub_mem _
        (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) (qMemDep_5 ?_ hc))
        (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) (qMemDep_5 ?_ (mulDep hNatDegreeEq_15 hc)))
      · rw [hKBound]; nlinarith
      · rw [hKBound]; nlinarith
  rw [← h1 Q, (isoLin p (APF.ResGeo.PFC p) r m Q).as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hmonAux : (monomial a ((isoLin p (APF.ResGeo.PFC p) r m Q).coeff a) : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)) =
      (isoLin p (APF.ResGeo.PFC p) r m Q).coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hmonAux, map_smul]
  exact Submodule.smul_mem _ _ (key a ha)
end Arithmetic.A
end
end

section -- P.M37946
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
namespace MainPredTheory
section AnalyticAtH
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ}
/-- 用归纳法证明关于维特向量的断言。 -/ theorem wittVec34 (c : ℤ) : WVD.AnalyticAtH Φ 0 m ((c : WittVector p S)) := by
  induction c using Int.induction_on with
  | zero => rw [Int.cast_zero]; exact WVD.AnalyticAtH.aevalIff
  | succ i ih => push_cast; exact ih.add WVD.AnalyticAtH.ackMem
  | pred i ih =>
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact ih.add WVD.AnalyticAtH.ackMem.exAlgClos
/-- 用归纳法证明和式的归属条件。 -/ theorem cardMembership_6 {ι : Type} (t : Finset ι) {c : ι → WittVector p S} {γ : ι → ℤ}
    (h : ∀ i ∈ t, WVD.AnalyticAtH Φ (γ i) m (c i)) : WVD.AnalyticAtH Φ (∑ i ∈ t, γ i) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact WVD.AnalyticAtH.ackMem
  | insert i t mvPolyAux_63 ih =>
    rw [Finset.prod_insert mvPolyAux_63, Finset.sum_insert mvPolyAux_63]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))
/-- 改写后证明关于代入值的断言。 -/ theorem totalEval (hm : Monotone Φ.F) {σ : Type} {U : σ → WittVector p S} {e : ℤ} (he : 0 ≤ e)
    (hU : ∀ s, WVD.AnalyticAtH Φ e m (U s)) (f : MvPolynomial σ ℤ) : WVD.AnalyticAtH Φ (f.totalDegree * e) m (aeval U f) := by
  classical
  have hs : aeval U f = ∑ a ∈ f.support, aeval U (monomial a (f.coeff a)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [hs]
  refine WVD.AnalyticAtH.mprA fun a ha => ?_
  rw [aeval_monomial]
  have h1 : WVD.AnalyticAtH Φ (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) m (∏ n ∈ a.support, U n ^ a n) := cardMembership_6 _ fun n _ => (hU n).pow (a n)
  have h2 := (wittVec34 (Φ := Φ) (p := p) (m := m) (f.coeff a)).mul h1
  rw [zero_add] at h2
  have h3 : (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) ≤ f.totalDegree * e := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ he
    have := le_totalDegree ha
    simp only [Finsupp.sum] at this
    exact_mod_cast this
  refine WVD.AnalyticAtH.mono hm ?_ h3
  simpa [algebraMap_int_eq, Finsupp.prod] using h2
omit [Fact p.Prime] in
/-- 用归纳法证明 φ (aeval g f) = aeval (fun s => φ (g s)) f。 -/ theorem mvP7 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval g f) = aeval (fun s => φ (g s)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [algebraMap_int_eq]
  | add f f' hf hf' => simp [hf, hf']
  | mul_X f s hf => simp [hf]
end AnalyticAtH
section MvPolyAevalCond
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
/-- 根据条件分段定义 aevalEqAeval。 -/
def aevalEqAeval : Pt p (LtA r) (psIdl K (arithmeticAux_2 r m)) := fun y => if y = LtA.aevalEqCoeff then aevalId p (arithmeticAux_2 r m) K LtA.aevalEqCoeff + aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_269 r)
    else if y = LtA.b0A then aevalId p (arithmeticAux_2 r m) K LtA.b0A + aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_246 r) else aevalId p (arithmeticAux_2 r m) K y
/-- 根据条件分段定义 wittLow。 -/
def wittLow : Pt p (LtA r) (psIdl K (arithmeticAux_2 r m)) := fun y => if y = LtA.aevalEqCoeff then aevalId p (arithmeticAux_2 r m) K LtA.aevalEqCoeff - aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_269 r)
    else if y = LtA.b0A then aevalId p (arithmeticAux_2 r m) K LtA.b0A - aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_246 r) else aevalId p (arithmeticAux_2 r m) K y
/-- 由定义直接得到isoLin的等式。 -/ theorem mvPolyEq : isoLin p K r m = ev (p := p) K (arithmeticAux_2 r m) (aevalEqAeval p K r m) := rfl
/-- 由定义直接得到mvPolyAux_72的等式。 -/ theorem mvPolyEq_663 : mvPolyAux_72 p K r m = ev (p := p) K (arithmeticAux_2 r m) (wittLow p K r m) := rfl
end MvPolyAevalCond
/-- 求出 rel r 0 的等价表达式。 -/ theorem mvPolyDistinct_3 (r : ℕ) : rel r 0 = X LtA.aevalEqCoeff - mvPolyAux_269 r := rfl
/-- 由定义直接得到 rel r 1 = X LtA.b0A - mvPolyAux_246 r。 -/ theorem relEqSub_6 (r : ℕ) : rel r 1 = X LtA.b0A - mvPolyAux_246 r := rfl
/-- 化简后得到代入值的等式。 -/ theorem aevalEq_432 {r : ℕ} {A : Type} [CommRing A] {f f' : LtA r → A}
    (h : ∀ y, y ≠ LtA.aevalEqCoeff → y ≠ LtA.b0A → f y = f' y) : aeval f (mvPolyAux_269 r) = aeval f' (mvPolyAux_269 r) ∧ aeval f (mvPolyAux_246 r) = aeval f' (mvPolyAux_246 r) := by
  have hu : ∀ v j, f (LtA.u v j) = f' (LtA.u v j) := fun v j => h _ (by simp) (by simp)
  have hq : ∀ i, f (LtA.q i) = f' (LtA.q i) := fun i => h _ (by simp) (by simp)
  have halAux : f LtA.coeffGt = f' LtA.coeffGt := h _ (by simp) (by simp)
  have hbe : f LtA.equivPerm_2 = f' LtA.equivPerm_2 := h _ (by simp) (by simp)
  constructor <;> simp [mvPolyAux_269, mvPolyAux_246, rkEqSm, map_prod, hu, hq, halAux, hbe]
end MainPredTheory
namespace MainPredTheory
section Main
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
/-- 以 {LtA.aevalEqCoeff, LtA.b0A} 定义此量。 -/ def truncateAux_5 (r : ℕ) : Finset (LtA r) := {LtA.aevalEqCoeff, LtA.b0A}
/-- 根据条件分段定义 truncateAux_6。 -/ def truncateAux_6 (r : ℕ) (l : LtA r) : ℕ := if l ∈ truncateAux_5 r then 1 + 6 * r ^ 4 else 1
/-- 以 if l ∈ truncateAux_5 r then 1 else 0 定义此量。 -/ def truncateAux_4 (r : ℕ) (l : LtA r) : ℕ := if l ∈ truncateAux_5 r then 1 else 0
/-- 化简后得到 (LtA.b0A : LtA r) ≠ LtA.aevalEqCoeff。 -/ theorem truncateNe : (LtA.b0A : LtA r) ≠ LtA.aevalEqCoeff := by simp
/-- 求出 wittLow p K r m y 的等价表达式。 -/
theorem aevalEqEq_103 {y : LtA r} (ha : y ≠ LtA.aevalEqCoeff) (hb : y ≠ LtA.b0A) : wittLow p K r m y = aevalId p (arithmeticAux_2 r m) K y := by
  simp [wittLow, ha, hb]
/-- 求出 aevalEqAeval p K r m y 的等价表达式。 -/
theorem aevalEqEq_102 {y : LtA r} (ha : y ≠ LtA.aevalEqCoeff) (hb : y ≠ LtA.b0A) : aevalEqAeval p K r m y = aevalId p (arithmeticAux_2 r m) K y := by
  simp [aevalEqAeval, ha, hb]
/-- 求出 wittLow p K r m LtA.aevalEqCoeff 的等价表达式。 -/
theorem aevalEq_542 : wittLow p K r m LtA.aevalEqCoeff = aeval (aevalId p (arithmeticAux_2 r m) K) (rel r 0) := by
  simp [wittLow, mvPolyDistinct_3, map_sub]
/-- 求出 wittLow p K r m LtA.b0A 的等价表达式。 -/ theorem aevalEq_575 : wittLow p K r m LtA.b0A = aeval (aevalId p (arithmeticAux_2 r m) K) (rel r 1) := by
  simp [wittLow, relEqSub_6, map_sub, truncateNe]
/-- 求出 aevalEqAeval p K r m LtA.aevalEqCoeff 的等价表达式。 -/
theorem aevalEqEq_112 : aevalEqAeval p K r m LtA.aevalEqCoeff = aevalId p (arithmeticAux_2 r m) K LtA.aevalEqCoeff + aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_269 r) := by
  simp [aevalEqAeval]
/-- 求出 aevalEqAeval p K r m LtA.b0A 的等价表达式。 -/
theorem aevalEqEq_143 : aevalEqAeval p K r m LtA.b0A = aevalId p (arithmeticAux_2 r m) K LtA.b0A + aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_246 r) := by
  simp [aevalEqAeval, truncateNe]
/-- 分情况证明 mvPolyAux_72 p K r m (isoLin p K r m Q) = Q。 -/
theorem mvPolyEqQ_4 (Q : psIdl K (arithmeticAux_2 r m)) : mvPolyAux_72 p K r m (isoLin p K r m Q) = Q := by
  set φ : psIdl K (arithmeticAux_2 r m) →+* psIdl K (arithmeticAux_2 r m) := (mvPolyAux_72 p K r m : psIdl K (arithmeticAux_2 r m) →+* psIdl K (arithmeticAux_2 r m)) with hφ
  set U := aevalId p (arithmeticAux_2 r m) K
  have hT : ∀ l, WittVector.truncate (m + 1) (WittVector.map φ (U l)) =
      WittVector.truncate (m + 1) (wittLow p K r m l) := fun l => wittVecE2 (K := K) (dep := arithmeticAux_2 r m) (wittLow p K r m) l
  have hR : ∀ R : MvPolynomial (LtA r) ℤ, aeval (wittLow p K r m) R = aeval U R →
      WittVector.truncate (m + 1) (WittVector.map φ (aeval U R)) = WittVector.truncate (m + 1) (aeval U R) := by
    intro R toExt20
    rw [mvP7 (WittVector.map φ) U R, mvP7 (WittVector.truncate (m + 1)) _ R]
    simp only [hT]
    rw [← mvP7 (WittVector.truncate (m + 1)) (wittLow p K r m) R, toExt20]
  have hRLeA := (aevalEq_432 (f := wittLow p K r m) (f' := U) fun y ha hb => aevalEqEq_103 ha hb)
  have h : ∀ l, WittVector.truncate (arithmeticAux_2 r m l) (Pt.map φ (aevalEqAeval p K r m) l) = WittVector.truncate (arithmeticAux_2 r m l) (U l) := by
    intro l
    show WittVector.truncate (m + 1) (WittVector.map φ (aevalEqAeval p K r m l)) = WittVector.truncate (m + 1) (U l)
    by_cases ha : l = LtA.aevalEqCoeff
    · subst ha
      rw [aevalEqEq_112, map_add, map_add, hR _ hRLeA.1, hT]
      rw [show wittLow p K r m LtA.aevalEqCoeff = U LtA.aevalEqCoeff - aeval U (mvPolyAux_269 r) by simp [wittLow, U], map_sub, sub_add_cancel]
    by_cases hb : l = LtA.b0A
    · subst hb
      rw [aevalEqEq_143, map_add, map_add, hR _ hRLeA.2, hT]
      rw [show wittLow p K r m LtA.b0A = U LtA.b0A - aeval U (mvPolyAux_246 r) by simp [wittLow, U, truncateNe], map_sub, sub_add_cancel]
    rw [aevalEqEq_102 ha hb, hT, aevalEqEq_103 ha hb]
  calc mvPolyAux_72 p K r m (isoLin p K r m Q) = ev K (arithmeticAux_2 r m) (Pt.map φ (aevalEqAeval p K r m)) Q := by
        rw [mvPolyEq]; exact sfE _ _ _
    _ = ev K (arithmeticAux_2 r m) U Q := by rw [evalId5L h]
    _ = Q := depEqQ Q
/-- 逐步推得左端表达式等于 (aevalAevalEq p K r m 0).coeff j。 -/ theorem mvPolyEqCoeff_42 (j : ℕ) (hj : j < m + 1) :
    mvPolyAux_72 p K r m (X ⟨(LtA.aevalEqCoeff, j), hj⟩) = (aevalAevalEq p K r m 0).coeff j := by
  rw [mvPolyEq_663]
  refine (depEqCoeff (p := p) (K := K) (dep := arithmeticAux_2 r m) (wittLow p K r m) ⟨(LtA.aevalEqCoeff, j), hj⟩).trans ?_
  show (wittLow p K r m LtA.aevalEqCoeff).coeff j = _
  rw [aevalEq_542]; rfl
/-- 逐步推得左端表达式等于 (aevalAevalEq p K r m 1).coeff j。 -/ theorem mvPolyEqCoeff_20 (j : ℕ) (hj : j < m + 1) :
    mvPolyAux_72 p K r m (X ⟨(LtA.b0A, j), hj⟩) = (aevalAevalEq p K r m 1).coeff j := by
  rw [mvPolyEq_663]
  refine (depEqCoeff (p := p) (K := K) (dep := arithmeticAux_2 r m) (wittLow p K r m) ⟨(LtA.b0A, j), hj⟩).trans ?_
  show (wittLow p K r m LtA.b0A).coeff j = _
  rw [aevalEq_575]; rfl
/-- 求出 mvPolyAux_72 p K r m (X ⟨(y, j), hj⟩) 的等价表达式。 -/ theorem mvPolyEq_363 (y : LtA r) (j : ℕ) (hj : j < m + 1) (ha : y ≠ LtA.aevalEqCoeff) (hb : y ≠ LtA.b0A) :
    mvPolyAux_72 p K r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩ := by
  rw [mvPolyEq_663]
  refine (depEqCoeff (p := p) (K := K) (dep := arithmeticAux_2 r m) (wittLow p K r m) ⟨(y, j), hj⟩).trans ?_
  show (wittLow p K r m y).coeff j = _
  rw [aevalEqEq_103 ha hb]
  exact APF.PPM.WCP.DepVec.aevalIdL (p := p) (K := K) (dep := arithmeticAux_2 r m) (l := y) hj
end Main
end MainPredTheory
namespace MainPredTheory
section TotalTop
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
/-- 逐步推得ev的归属条件。 -/ theorem submodDepOut_2 {T : Finset (LtA r)} {g : LtA r → ℕ} {z : Pt p (LtA r) (psIdl K (arithmeticAux_2 r m))}
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) T) (g l) m (z l))
    {A : psIdl K (arithmeticAux_2 r m)} {γ : ℝ} (hA : A ∈ smDep p (arithmeticAux_2 r m) K (fun l => (g l : ℝ)) γ) :
    ev (p := p) K (arithmeticAux_2 r m) z A ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 T) γ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := depMem7 (Q := A) (dep4 p (arithmeticAux_2 r m) K (m + 1) T) SigDep.monotoneDep SigDep.algDep (z := z)
    (g := fun l => (g l : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊γ * (p : ℝ) ^ (m + 1) / p⌋) fun a ha => by
      have h2 := depIffSupp.1 hA a ha
      rw [depE] at h2
      have e : ∑ l, (g l : ℝ) * ((domDeg p a l : ℝ) * p / (p : ℝ) ^ (arithmeticAux_2 r m l)) = (∑ l, (g l : ℝ) * (domDeg p a l : ℝ)) * p / (p : ℝ) ^ (m + 1) := by
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [arithmeticAux_2]; ring
      rw [e, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp]
      push_cast
      linarith
  have h3 := SigDep.qDep4 (fun _ => le_rfl) h1
  refine depIffSupp.2 fun a ha => (depIffSupp.1 h3 a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _
/-- 分情况证明和的归属条件。 -/ theorem univGt (T : Finset (LtA r)) (l : LtA r) :
    WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) T) (if l ∈ T then 1 else 0) m (aevalId p (arithmeticAux_2 r m) K l) :=
  (depMem3 (p := p) (dep := arithmeticAux_2 r m) (K := K) (n := m + 1) T l m).ofeqA (by split_ifs <;> simp)
/-- 化简后得到关于和的断言。 -/ theorem depUniv_4 (l : LtA r) :
    WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) Finset.univ) 1 m (aevalId p (arithmeticAux_2 r m) K l) :=
  (univGt (p := p) (K := K) Finset.univ l).ofeqA (by simp)
/-- 逐步推得 (mvPolyAux_269 r).totalDegree ≤ 6 * r ^ 4 等条件。 -/
theorem totalDegreeBound_61 (hr : 2 ≤ r) : (mvPolyAux_269 r).totalDegree ≤ 6 * r ^ 4 ∧ (mvPolyAux_246 r).totalDegree ≤ 6 * r ^ 4 := by
  have h1 : 1 ≤ 6 * r ^ 4 := by have : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega); omega
  have singleIdentity : mvPolyAux_269 r = X LtA.aevalEqCoeff - rel r 0 := by rw [mvPolyDistinct_3]; ring
  have evalIdentity : mvPolyAux_246 r = X LtA.b0A - rel r 1 := by rw [relEqSub_6]; ring
  constructor
  · rw [singleIdentity]; refine (totalDegree_sub _ _).trans (max_le ?_ (relAux_5 hr 0).1); rw [totalDegree_X]; exact h1
  · rw [evalIdentity]; refine (totalDegree_sub _ _).trans (max_le ?_ (relAux_5 hr 1).1); rw [totalDegree_X]; exact h1
/-- 改写后证明关于代入值的断言。 -/ theorem depUniv_7 (f : MvPolynomial (LtA r) ℤ) {c : ℕ} (hf : f.totalDegree ≤ c) :
    WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) Finset.univ) (c : ℤ) m (aeval (aevalId p (arithmeticAux_2 r m) K) f) :=
  (totalEval SigDep.monotoneDep zero_le_one depUniv_4 f).mono SigDep.monotoneDep
    (by rw [mul_one]; exact_mod_cast hf)
/-- 分情况证明乘方的归属条件。 -/ theorem mvPolyMemSubmodDep_8 (hr : 2 ≤ r) (x : ℝ) (Q : psIdl K (arithmeticAux_2 r m)) (hQ : Q ∈ smDep p (arithmeticAux_2 r m) K 1 x) :
    mvPolyAux_72 p K r m Q ∈ smDep p (arithmeticAux_2 r m) K 1 (6 * r ^ 4 * x) := by
  have h1 : (1 : ℤ) ≤ ((6 * r ^ 4 : ℕ) : ℤ) := by
    have : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega); push_cast; zify at this; linarith
  have hz : ∀ l, WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) Finset.univ) ((6 * r ^ 4 : ℕ) : ℤ) m (wittLow p K r m l) := by
    intro l
    by_cases ha : l = LtA.aevalEqCoeff
    · subst ha; rw [aevalEq_542]; exact depUniv_7 _ (relAux_5 hr 0).1
    by_cases hb : l = LtA.b0A
    · subst hb; rw [aevalEq_575]; exact depUniv_7 _ (relAux_5 hr 1).1
    rw [aevalEqEq_103 ha hb]
    exact (depUniv_4 l).mono SigDep.monotoneDep h1
  have := SigDep.depMemDep (fun _ => le_rfl) hz hQ
  rw [mvPolyEq_663]
  convert this using 2
  push_cast; ring
/-- 分情况证明乘方的归属条件。 -/
theorem natDegreeLeTotalDegree_3 (hr : 2 ≤ r) (x y : ℝ) (Q : psIdl K (arithmeticAux_2 r m)) (hy : 0 ≤ y) (hx : Q ∈ smDep p (arithmeticAux_2 r m) K 1 x)
    (hab : Q ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 {LtA.aevalEqCoeff, LtA.b0A}) y) :
    isoLin p K r m Q ∈ smDep p (arithmeticAux_2 r m) K 1 (x + 6 * r ^ 4 * y) ∧
      isoLin p K r m Q ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 {LtA.aevalEqCoeff, LtA.b0A}) y := by
  set U := aevalId p (arithmeticAux_2 r m) K
  obtain ⟨hRLeA, hRb⟩ := totalDegreeBound_61 hr
  have h6Aux : (0 : ℤ) ≤ 6 * (r : ℤ) ^ 4 := by positivity
  constructor
  · have hz : ∀ l, WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) Finset.univ) (truncateAux_6 r l) m (aevalEqAeval p K r m l) := by
      intro l
      by_cases ha : l = LtA.aevalEqCoeff
      · subst ha
        have hg : ((truncateAux_6 r LtA.aevalEqCoeff : ℕ) : ℤ) = 1 + 6 * r ^ 4 := by simp [truncateAux_6, truncateAux_5]
        rw [hg, aevalEqEq_112]
        refine ((depUniv_4 _).mono SigDep.monotoneDep (by linarith)).add
          ((depUniv_7 (mvPolyAux_269 r) hRLeA).mono SigDep.monotoneDep (by push_cast; linarith))
      by_cases hb : l = LtA.b0A
      · subst hb
        have hg : ((truncateAux_6 r LtA.b0A : ℕ) : ℤ) = 1 + 6 * r ^ 4 := by simp [truncateAux_6, truncateAux_5]
        rw [hg, aevalEqEq_143]
        refine ((depUniv_4 _).mono SigDep.monotoneDep (by linarith)).add
          ((depUniv_7 (mvPolyAux_246 r) hRb).mono SigDep.monotoneDep (by push_cast; linarith))
      have hg : ((truncateAux_6 r l : ℕ) : ℤ) = 1 := by simp [truncateAux_6, truncateAux_5, ha, hb]
      rw [hg, aevalEqEq_102 ha hb]
      exact depUniv_4 l
    have hA : Q ∈ smDep p (arithmeticAux_2 r m) K (fun l => ((truncateAux_6 r l : ℕ) : ℝ)) (x + 6 * r ^ 4 * y) := by
      refine depIffSupp.2 fun a ha => ?_
      have h1 := depIffSupp.1 hx a ha
      have h2 := depIffSupp.1 hab a ha
      have e : idlEqP p (fun l => ((truncateAux_6 r l : ℕ) : ℝ)) a = idlEqP p 1 a + 6 * (r : ℝ) ^ 4 * idlEqP p (valLtOne2 {LtA.aevalEqCoeff, LtA.b0A}) a := by
        rw [depE, depE, depE, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r)) <;> simp [truncateAux_6, truncateAux_5, valLtOne2, hl] <;> ring
      rw [e]
      have : (0 : ℝ) ≤ 6 * (r : ℝ) ^ 4 := by positivity
      nlinarith
    have := submodDepOut_2 hz hA
    rw [SigDep.univEqOne] at this
    rw [mvPolyEq]; exact this
  · set U' : LtA r → WittVector p (psIdl K (arithmeticAux_2 r m)) := fun s => if s ∈ truncateAux_5 r then 0 else U s
    have hU' : ∀ s, WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) (truncateAux_5 r)) 0 m (U' s) := by
      intro s
      by_cases hs : s ∈ truncateAux_5 r
      · simp only [U', if_pos hs]; exact WVD.AnalyticAtH.aevalIff
      · simp only [U', if_neg hs]; exact (univGt (truncateAux_5 r) s).ofeqA (by simp [hs])
    have hcong : ∀ y, y ≠ LtA.aevalEqCoeff → y ≠ LtA.b0A → U y = U' y := fun y ha hb => by simp [U', truncateAux_5, ha, hb]
    have h0 : ∀ R : MvPolynomial (LtA r) ℤ, aeval U R = aeval U' R →
        WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) (truncateAux_5 r)) 1 m (aeval U R) := by
      intro R hR
      rw [hR]
      exact (totalEval SigDep.monotoneDep le_rfl hU' R).mono SigDep.monotoneDep (by simp)
    have hc := aevalEq_432 hcong
    have hz : ∀ l, WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) (truncateAux_5 r)) (truncateAux_4 r l) m (aevalEqAeval p K r m l) := by
      intro l
      by_cases ha : l = LtA.aevalEqCoeff
      · subst ha
        have hg : ((truncateAux_4 r LtA.aevalEqCoeff : ℕ) : ℤ) = 1 := by simp [truncateAux_4, truncateAux_5]
        rw [hg, aevalEqEq_112]
        exact ((univGt (truncateAux_5 r) _).ofeqA (by simp [truncateAux_5])).add (h0 _ hc.1)
      by_cases hb : l = LtA.b0A
      · subst hb
        have hg : ((truncateAux_4 r LtA.b0A : ℕ) : ℤ) = 1 := by simp [truncateAux_4, truncateAux_5]
        rw [hg, aevalEqEq_143]
        exact ((univGt (truncateAux_5 r) _).ofeqA (by simp [truncateAux_5])).add (h0 _ hc.2)
      rw [aevalEqEq_102 ha hb]
      exact (univGt (truncateAux_5 r) l).ofeqA (by simp [truncateAux_4])
    have hw : (fun l => ((truncateAux_4 r l : ℕ) : ℝ)) = valLtOne2 (truncateAux_5 r) := by
      funext l; simp only [truncateAux_4, valLtOne2]; split_ifs <;> simp
    have := submodDepOut_2 hz (hw ▸ hab)
    rw [mvPolyEq]; exact this
end TotalTop
end MainPredTheory
/-- 由 p 推出 PrimeMvPolyCond_57。 -/ theorem truncateAux_3 : PrimeMvPolyCond_57 := by
  intro p _ r m hr
  refine ⟨fun Q => MainPredTheory.mvPolyEqQ_4 Q, fun j hj => ⟨MainPredTheory.mvPolyEqCoeff_42 j hj, MainPredTheory.mvPolyEqCoeff_20 j hj⟩,
    fun y j hj ha hb => MainPredTheory.mvPolyEq_363 y j hj ha hb, fun x Q _ hQ => MainPredTheory.mvPolyMemSubmodDep_8 hr x Q hQ,
    fun x y Q hy hx hab => MainPredTheory.natDegreeLeTotalDegree_3 hr x y Q hy hx hab⟩
end Arithmetic.A
end
end

section -- P.M50418
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
/-- 求出 idlEqP p (fun l => ω₁ l + ω₂ l) a 的等价表达式。 -/ theorem addEq_978 {p : ℕ} {ι : Type} {dep : ι → ℕ} (ω₁ ω₂ : ι → ℝ) (a : ProjH dep) :
    idlEqP p (fun l => ω₁ l + ω₂ l) a = idlEqP p ω₁ a + idlEqP p ω₂ a := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring
/-- 分情况证明 valLtOne2 T l 非负。 -/ theorem valueNonneg_392 {ι : Type} [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ valLtOne2 T l := by
  unfold valLtOne2; split_ifs <;> norm_num
/-- 证明 idlEqP p ω a ≤ γ。 -/ theorem arithmeticLe_2 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {Q : psIdl K dep} {ω : ι → ℝ} {γ : ℝ}
    (h : Q ∈ smDep p dep K ω γ) {a : ProjH dep} (ha : a ∈ Q.support) : idlEqP p ω a ≤ γ := h ha
/-- 以 (r + 1) * (2 * T * (l + s)) 为上界。 -/ theorem addBound_570 (r s l T : ℕ) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) :
    T * (l + s) + T * (l + s) + T * (l + 2 * s * r) + T * (l + 2 * s * r) ≤ (r + 1) * (2 * T * (l + s)) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl
  have key : (2 * s + 1 + l') + 2 * s * (2 + r') ≤ (2 + r') * (2 * s + 1 + l') + (2 + r') * s := by
    ring_nf; nlinarith [Nat.zero_le (r' * s), Nat.zero_le (r' * l'), Nat.zero_le r', Nat.zero_le l']
  nlinarith [Nat.zero_le T, Nat.mul_le_mul_left (2 * T) key]
/-- 分情况证明条件 PrimeSubfieldCond_35。 -/ theorem arithmeticLe : PrimeSubfieldCond_35 := by
  intro p _ r s l m Pt hr hl h1 h2 h3 h4 h5
  constructor
  · rw [depIffSupp]
    intro a ha
    have e1 := arithmeticLe_2 h1 ha
    have e2 := arithmeticLe_2 h2 ha
    have e3A := arithmeticLe_2 h3 ha
    have e4 := arithmeticLe_2 h4 ha
    have e5 := arithmeticLe_2 h5 ha
    have hw : ∀ y : LtA r, (1 : LtA r → ℝ) y ≤
        valLtOne2 {LtA.aevalEqCoeff} y + valLtOne2 {LtA.b0A} y + valLtOne2 {LtA.coeffGt} y + valLtOne2 {LtA.equivPerm_2} y +
          valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ) y := by
      intro y
      have n1 := valueNonneg_392 ({LtA.aevalEqCoeff} : Finset (LtA r)) y
      have n2A := valueNonneg_392 ({LtA.b0A} : Finset (LtA r)) y
      have toNNRealSubm := valueNonneg_392 ({LtA.coeffGt} : Finset (LtA r)) y
      have powBdA3 := valueNonneg_392 ({LtA.equivPerm_2} : Finset (LtA r)) y
      have addLePow := valueNonneg_392 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ : Finset (LtA r)) y
      simp only [Pi.one_apply]
      by_cases hy : y ∈ ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2} : Finset (LtA r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · have : valLtOne2 ({LtA.aevalEqCoeff} : Finset (LtA r)) LtA.aevalEqCoeff = 1 := by simp [valLtOne2]
          linarith
        · have : valLtOne2 ({LtA.b0A} : Finset (LtA r)) LtA.b0A = 1 := by simp [valLtOne2]
          linarith
        · have : valLtOne2 ({LtA.coeffGt} : Finset (LtA r)) LtA.coeffGt = 1 := by simp [valLtOne2]
          linarith
        · have : valLtOne2 ({LtA.equivPerm_2} : Finset (LtA r)) LtA.equivPerm_2 = 1 := by simp [valLtOne2]
          linarith
      · have : valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ : Finset (LtA r)) y = 1 := by
          unfold valLtOne2; rw [if_pos (Finset.mem_compl.2 hy)]
        linarith
    have hm := suppLeSumLe (p := p) hw a
    rw [addEq_978, addEq_978, addEq_978, addEq_978] at hm
    have hA := addBound_570 r s l (sm26 m) hr hl
    have hA' : ((sm26 m * (l + s) : ℕ) : ℝ) + ((sm26 m * (l + s) : ℕ) : ℝ) + ((sm26 m * (l + 2 * s * r) : ℕ) : ℝ) +
        ((sm26 m * (l + 2 * s * r) : ℕ) : ℝ) ≤ (((r + 1) * (2 * sm26 m * (l + s)) : ℕ) : ℝ) := by
      exact_mod_cast hA
    linarith
  · rw [depIffSupp]
    intro a ha
    have e1 := arithmeticLe_2 h1 ha
    have e2 := arithmeticLe_2 h2 ha
    have hw : ∀ y : LtA r, valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r)) y ≤ valLtOne2 {LtA.aevalEqCoeff} y + valLtOne2 {LtA.b0A} y := by
      intro y
      have n1 := valueNonneg_392 ({LtA.aevalEqCoeff} : Finset (LtA r)) y
      have n2A := valueNonneg_392 ({LtA.b0A} : Finset (LtA r)) y
      by_cases hy : y ∈ ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · have : valLtOne2 ({LtA.aevalEqCoeff} : Finset (LtA r)) LtA.aevalEqCoeff = 1 := by simp [valLtOne2]
          have : valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r)) LtA.aevalEqCoeff = 1 := by simp [valLtOne2]
          linarith
        · have : valLtOne2 ({LtA.b0A} : Finset (LtA r)) LtA.b0A = 1 := by simp [valLtOne2]
          have : valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r)) LtA.b0A = 1 := by simp [valLtOne2]
          linarith
      · have : valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r)) y = 0 := by
          unfold valLtOne2; rw [if_neg hy]
        linarith
    have hm := suppLeSumLe (p := p) hw a
    rw [addEq_978] at hm
    have hA' : ((sm26 m * (l + s) : ℕ) : ℝ) + ((sm26 m * (l + s) : ℕ) : ℝ) = ((2 * sm26 m * (l + s) : ℕ) : ℝ) := by
      push_cast; ring
    linarith
end Arithmetic.A
end
end

section -- P.M75735
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
/-- 改写后证明 grpOver_2 p K r m y 非零。 -/ theorem grpOverNeZero_4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : LtA r) :
    grpOver_2 p K r m y ≠ 0 := by
  have hvAux : (aevalId p (arithmeticAux_2 r m) K y).coeff 0 = X (⟨(y, 0), Nat.succ_pos m⟩ : inrE (arithmeticAux_2 r m)) :=
    DepVec.aevalIdEqZero (p := p) (K := K) (⟨(y, 0), Nat.succ_pos m⟩ : inrE (arithmeticAux_2 r m))
  have hx : grpOver_2 p K r m y = (aevalId p (arithmeticAux_2 r m) K y).coeff 0 ^ p ^ (arithmeticAux_2 r m y - 1) := by
    simp only [grpOver_2, grpOver, aeval_X]
  rw [hx, hvAux]
  exact pow_ne_zero _ (X_ne_zero _)
/-- 由 p 推出 PrimeSubfieldCond_37。 -/ theorem grpOverSubfield : PrimeSubfieldCond_37 := by
  intro p _ r m g Pt succPos_3 h
  have h0 : (grpOver_2 p (APF.ResGeo.PFC p) r m LtA.coeffGt * grpOver_2 p (APF.ResGeo.PFC p) r m LtA.equivPerm_2) ^ g ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (grpOverNeZero_4 p _ r m _) (grpOverNeZero_4 p _ r m _))
  exact mul_left_cancel₀ h0 h
end Arithmetic.A
end
end

section -- P.M05060
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
open APF.PPM (sig)
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex mulMemBall)
namespace SigCoeffMonomMulTheory
/-- 用归纳法证明 φ (aeval u f) = aeval (fun i => φ (u i)) f。 -/
theorem mvPolyEq_26 {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A) (f : MvPolynomial ι ℤ) : φ (aeval u f) = aeval (fun i => φ (u i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 逐点验证代入值的等式。 -/ theorem depEq_18 {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : Pt p ι S) (f : κ → MvPolynomial ι ℤ)
    (Q : psIdl K fun _ : κ => n) : ev K (fun _ : ι => n) z (ev K (fun _ : κ => n) (fun k => aeval (aevalId p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [sfE]
  refine DFunLike.congr_fun (evalId5L fun k => ?_) Q
  rw [Pt.map, mvPolyEq_26, mvPolyEq_26, mvPolyEq_26]
  congr 2
  funext i
  exact wittVecE2 (K := K) (dep := fun _ : ι => n) z i
/-- 改写后证明 M ≤ a v。 -/ theorem mBound_7 {ι : Type} {dep : ι → ℕ} {A : psIdl K dep} {v : inrE dep} {M : ℕ} (h : X v ^ M ∣ A) {a : ProjH dep}
    (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := suppEqAdd ha
  rw [X_pow_eq_monomial] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp
/-- 改写后证明左端元素属于 (X v ^ k * Q).support。 -/ theorem finsuppMemSupport_2 {ι : Type} {dep : ι → ℕ} {Q : psIdl K dep} (v : inrE dep) (k : ℕ) {a : ProjH dep}
    (ha : a ∈ Q.support) : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  exact mem_support_iff.1 ha
/-- 逐点验证系数的等式。 -/ theorem coeffDvdSig {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3} {g : ℝ} (z : Pt p (Fin 3) S)
    {Q : psIdl K (depA 2 (m + 1))} (hQ : ev K _ (sigA p K m v e) Q ∈ sm101 p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (depA 2 (m + 1)) (fun k => sig v e z (SigDep.differentiableOnE k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (succPos m) ^ M ∣ ev K _ (sigA p K m v e) Q := SigDep.powDvdA2 fun a ha => by
    have h2 : g ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have h2 := map_dvd (ev K (depA 3 (m + 1)) z) h1
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (SigDep.differentiableOnE k)) = sig v e y (SigDep.differentiableOnE k) := by
    intro A _ y k
    have := SigDep.sigE v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] A).toRingHom X k
    simpa using this
  have h3 : sigA p K m v e = fun k => aeval (aevalId p (depA 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (SigDep.differentiableOnE k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  rw [map_pow, depEqCoeff, h3, depEq_18] at h2
  simp only [key] at h2
  exact h2
variable {r m : ℕ}
/-- 化简后得到左端表达式等于 X (elimInr_44 y)。 -/ theorem aevalEqEq_51 (y : LtA r) : (aevalId p (arithmeticAux_2 r m) K y).coeff 0 = X (elimInr_44 y) := by
  simp [aevalId, WittVector.coeff_mk, elimInr_44]
/-- 求出 grpOver_2 p K r m y 的等价表达式。 -/ theorem powEq_367 (y : LtA r) : grpOver_2 p K r m y = X (elimInr_44 y) ^ p ^ m := by
  rw [grpOver_2, grpOver, aeval_X, aevalEqEq_51]
  rfl
/-- 求出 isoLin p K r m (X (elimInr_44 y)) 的等价表达式。 -/
theorem polynomialEq_85 {y : LtA r} (h0 : y ≠ LtA.aevalEqCoeff) (h1 : y ≠ LtA.b0A) : isoLin p K r m (X (elimInr_44 y)) = X (elimInr_44 y) := by
  rw [isoLin, depEqCoeff]
  show (if y = LtA.aevalEqCoeff then _ else if y = LtA.b0A then _ else aevalId p (arithmeticAux_2 r m) K y).coeff 0 = _
  rw [if_neg h0, if_neg h1, aevalEqEq_51]
variable (p K r m) in
/-- 用代入值定义 algMap。 -/ def algMap : Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m)) :=
  ![aevalId p (arithmeticAux_2 r m) K LtA.coeffGt ^ r * aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_269 r),
    aevalId p (arithmeticAux_2 r m) K LtA.equivPerm_2 ^ r * aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_246 r)]
/-- 逐点验证和的等式。 -/ theorem addEq_1272 (P : psIdl K (depA 2 (m + 1))) :
    isoLin p K r m (ev K (depA 2 (m + 1)) (aevalEqCoeffGt p K r m) P) = ev K (depA 2 (m + 1)) (algMap p K r m + aevalEqCoeffGt p K r m) P := by
  have h1 : aevalEqCoeffGt p K r m = fun k => aeval (aevalId p (arithmeticAux_2 r m) K)
      ((![X LtA.coeffGt ^ r * X LtA.aevalEqCoeff, X LtA.equivPerm_2 ^ r * X LtA.b0A] : Fin 2 → MvPolynomial (LtA r) ℤ) k) := by
    funext k
    fin_cases k <;> simp [aevalEqCoeffGt]
  conv_lhs => rw [h1, isoLin, depEq_18]
  congr 2
  funext k
  fin_cases k
  · simp [algMap, aevalEqCoeffGt]
    ring
  · simp [algMap, aevalEqCoeffGt]
    ring
/-- 化简后得到关于和的断言。 -/ theorem univAux_27 (k : Fin 2) :
    WVD.AnalyticAtH (dep10 (arithmeticAux_2 r m) K (m + 1) {LtA.aevalEqCoeff, LtA.b0A} (0 : Pt p (LtA r) K)) (-1) m (aevalEqCoeffGt p K r m k) := by
  have h : ∀ y : LtA r, WVD.AnalyticAtH (dep10 (arithmeticAux_2 r m) K (m + 1) {LtA.aevalEqCoeff, LtA.b0A} (0 : Pt p (LtA r) K))
      (if y ∈ ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r)) then -1 else 0) m (aevalId p (arithmeticAux_2 r m) K y) := fun y => by
    have := depMem9 (dep := arithmeticAux_2 r m) (K := K) (n := m + 1) {LtA.aevalEqCoeff, LtA.b0A} (0 : Pt p (LtA r) K) y
      (Nat.lt_succ_self m)
    simpa [Pt.map] using this
  fin_cases k
  · exact (((h LtA.coeffGt).pow r).mul (h LtA.aevalEqCoeff)).ofeqA (by simp)
  · exact (((h LtA.equivPerm_2).pow r).mul (h LtA.b0A)).ofeqA (by simp)
/-- 逐点验证乘方的等式。 -/ theorem sigEq_7 {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (SigDep.differentiableOnE k)) = ![y ^ e * z, x] ∧ (fun k => sig 1 e ![x, y, z] (SigDep.differentiableOnE k)) = ![x, y ^ e * z] ∧
    (fun k => sig 2 e ![x, y, z] (SigDep.differentiableOnE k)) = ![y ^ e * z - x, x] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl
/-- 借助整数运算证明 A, z 1 = w (LtA.u v j) 等条件。 -/ theorem aevalEq_835 {A : Type} [CommRing A] (w : LtA r → A) (v : Fin 3) (j : Fin (r ^ 2 + 1)) : ∃ z : Fin 3 → A,
    z 1 = w (LtA.u v j) ∧ ![w LtA.coeffGt ^ r * aeval w (mvPolyAux_269 r), w LtA.equivPerm_2 ^ r * aeval w (mvPolyAux_246 r)] =
      fun k => sig v (ex r j) z (SigDep.differentiableOnE k) := by
  have h3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  obtain ⟨c, hc⟩ : ∃ c, aeval w (rkEqSm r v) = w (LtA.u v j) ^ ex r j * c := by
    rw [rkEqSm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_pow, aeval_X]
    exact ⟨_, rfl⟩
  have singleIdentity : aeval w (mvPolyAux_269 r) = aeval w (rkEqSm r 0) *
      (aeval w (rkEqSm r 2) * w (LtA.q 1) + w LtA.equivPerm_2 ^ r * aeval w (rkEqSm r 1) * w (LtA.q 2)) := by
    simp only [mvPolyAux_269, map_mul, map_add, map_pow, aeval_X]
  have evalIdentity : aeval w (mvPolyAux_246 r) = aeval w (rkEqSm r 1) *
      (aeval w (rkEqSm r 2) * w (LtA.q 0) - w LtA.coeffGt ^ r * aeval w (rkEqSm r 0) * w (LtA.q 2)) := by
    simp only [mvPolyAux_246, map_mul, map_sub, map_pow, aeval_X]
  rcases h3 with rfl | rfl | rfl
  · refine ⟨![w LtA.equivPerm_2 ^ r * aeval w (mvPolyAux_246 r), w (LtA.u 0 j), c * w LtA.coeffGt ^ r *
      (aeval w (rkEqSm r 2) * w (LtA.q 1) + w LtA.equivPerm_2 ^ r * aeval w (rkEqSm r 1) * w (LtA.q 2))], rfl, ?_⟩
    rw [(sigEq_7 _ _ _ _).1]
    congr 1
    rw [singleIdentity, hc]
    ring
  · refine ⟨![w LtA.coeffGt ^ r * aeval w (mvPolyAux_269 r), w (LtA.u 1 j), c * w LtA.equivPerm_2 ^ r *
      (aeval w (rkEqSm r 2) * w (LtA.q 0) - w LtA.coeffGt ^ r * aeval w (rkEqSm r 0) * w (LtA.q 2))], rfl, ?_⟩
    rw [(sigEq_7 _ _ _ _).2.1]
    congr 2
    rw [evalIdentity, hc]
    ring
  · refine ⟨![w LtA.equivPerm_2 ^ r * aeval w (mvPolyAux_246 r), w (LtA.u 2 j), c *
      (w LtA.coeffGt ^ r * aeval w (rkEqSm r 0) * w (LtA.q 1) + w LtA.equivPerm_2 ^ r * aeval w (rkEqSm r 1) * w (LtA.q 0))], rfl, ?_⟩
    rw [(sigEq_7 _ _ _ _).2.2]
    congr 1
    rw [singleIdentity, evalIdentity, hc]
    ring
/-- 证明与z有关的存在性结论。 -/ theorem volumeEq (v : Fin 3) (j : Fin (r ^ 2 + 1)) : ∃ z : Pt p (Fin 3) (psIdl K (arithmeticAux_2 r m)),
    z 1 = aevalId p (arithmeticAux_2 r m) K (LtA.u v j) ∧ algMap p K r m = fun k => sig v (ex r j) z (SigDep.differentiableOnE k) :=
  aevalEq_835 (aevalId p (arithmeticAux_2 r m) K) v j
/-- 给出 (e - 1) * (T * (l - (2 * s + 1))) 的上界。 -/
theorem logNonneg_22 {T e l s m x : ℝ} (hT : T = 8 * (m + 1) ^ 2) (he : 2 ≤ e) (hs : 0 ≤ s) (hm : 0 ≤ m) (hx : x ≤ 1) :
    (e - 1) * (T * (l - (2 * s + 1))) ≤ T * ((e - 1) * l - s * e) - (e + m + 1) * x := by
  have h1 : (e + m + 1) * x ≤ e + m + 1 := mul_le_of_le_one_right (by linarith) hx
  have h2 : 8 * m + 8 ≤ T := by nlinarith
  have h3 : (8 * m + 8) * (e - 1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : 0 ≤ T * (s * (e - 2)) := mul_nonneg (by linarith) (mul_nonneg hs (by linarith))
  have h5 : 0 ≤ m * (e - 2) := mul_nonneg hm (by linarith)
  nlinarith
/-- 改写后证明 SubmodElimInrCond p r s l m a。 -/
theorem SubmodElimInrCond.equivEqZero {s l : ℕ} {y : LtA r} (h0 : y ∉ ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r))) (h1 : ∀ v j, y ≠ LtA.u v j)
    {N : ℕ} {a : ProjH (arithmeticAux_2 r m)} (h : SubmodElimInrCond p r s l m (Finsupp.single (elimInr_44 y) N + a)) : SubmodElimInrCond p r s l m a := by
  rcases h with h | h
  · left
    have e : idlEqP p (valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r))) (Finsupp.single (elimInr_44 (m := m) y) N) = 0 := by
      rw [idlEqP, Finsupp.weight_single]
      show N • (valLtOne2 _ y * _) = 0
      rw [valLtOne2, if_neg h0, zero_mul, smul_zero]
    rwa [mLeAdd, e, zero_add] at h
  · right
    intro v j hj
    have ne : elimInr_44 (m := m) (LtA.u v j) ≠ elimInr_44 y := fun e => h1 v j (congrArg (fun x => x.1.1) e).symm
    have := h v j hj
    rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne ne, zero_add] at this
end SigCoeffMonomMulTheory
open SigCoeffMonomMulTheory
/-- 分情况证明条件 PrimeSubfieldCond_39。 -/ theorem outPrime_21 : PrimeSubfieldCond_39 := by
  classical
  intro p _ r s l m P Pt hr hl _ hP hE a ha
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := congrArg (isoLin p (APF.ResGeo.PFC p) r m) hE
  rw [addEq_1272, eval10 _ _ P subset_rfl, powEq_367, powEq_367, map_mul, map_pow, map_mul, map_pow, map_pow,
    polynomialEq_85 (by simp) (by simp), polynomialEq_85 (by simp) (by simp), mul_pow, ← pow_mul, ← pow_mul, mul_assoc] at h1
  have h2 := finsuppMemSupport_2 (elimInr_44 LtA.coeffGt) (p ^ m * submodUniv_2 r s l m)
    (finsuppMemSupport_2 (elimInr_44 LtA.equivPerm_2) (p ^ m * submodUniv_2 r s l m) ha)
  rw [← h1] at h2
  refine SubmodElimInrCond.equivEqZero (y := LtA.equivPerm_2) (N := p ^ m * submodUniv_2 r s l m) (by simp) (by simp)
    (SubmodElimInrCond.equivEqZero (y := LtA.coeffGt) (N := p ^ m * submodUniv_2 r s l m) (by simp) (by simp) ?_)
  generalize Finsupp.single (elimInr_44 LtA.coeffGt) (p ^ m * submodUniv_2 r s l m) + (Finsupp.single (elimInr_44 LtA.equivPerm_2) (p ^ m * submodUniv_2 r s l m) + a) = a'
    at h2 ⊢
  obtain ⟨I, -, hI⟩ := Finset.mem_biUnion.1 (support_sum h2)
  -- 按条件 hd 是否成立分支。
  by_cases hd : 1 ≤ idlEqP p 1 I
  · left
    obtain ⟨b, -, c, hc, rfl⟩ := suppEqAdd hI
    have h3 := SigDep.depMemSubmodDep_5 (dep := arithmeticAux_2 r m) (fun _ => le_rfl) (univAux_27 (p := p)
      (K := APF.ResGeo.PFC p) (r := r) (m := m)) I
    rw [depEqHom, AlgHom.id_apply] at h3
    have h4 := depIffSupp3.1 h3 c hc
    have h5 := degNonneg (p := p) (SigDep.valNonneg21 ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r))) b
    rw [mLeAdd]
    linarith
  · right
    intro v j hj
    obtain ⟨z, hz, hb⟩ := volumeEq (p := p) (K := APF.ResGeo.PFC p) (m := m) v j
    have h3 := smIffSig.1 ((pMemSm.1 hP).2 v (ex r j) (by omega) (mulMemBall (by omega) j).2) I
    have h4 := coeffDvdSig (M := (ex r j - 1) * (sm26 m * (l - (2 * s + 1))) * p ^ m) z h3 (by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hl]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := logNonneg_22 (T := sm26 m) (e := ex r j) (l := l) (s := s) (m := m) (x := idlEqP p 1 I)
        (by rw [sm26]; push_cast; ring) (by exact_mod_cast hj) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (not_le.1 hd).le
      rw [sm26] at this ⊢
      push_cast at this ⊢
      linarith)
    rw [hz, aevalEqEq_51, ← hb] at h4
    exact mBound_7 (h4.mul_right _) hI
end Arithmetic.A
end
end

section -- P.M09696
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
open APF.PPM (sig)
namespace CoeffMonomMulSigTheory
/-- 用归纳法证明 φ (aeval u f) = aeval (fun i => φ (u i)) f。 -/
theorem mvPolyEq_26 {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A) (f : MvPolynomial ι ℤ) : φ (aeval u f) = aeval (fun i => φ (u i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 逐点验证代入值的等式。 -/ theorem depEq_18 {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : Pt p ι S) (f : κ → MvPolynomial ι ℤ)
    (Q : psIdl K fun _ : κ => n) : ev K (fun _ : ι => n) z (ev K (fun _ : κ => n) (fun k => aeval (aevalId p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [sfE]
  refine DFunLike.congr_fun (evalId5L fun k => ?_) Q
  rw [Pt.map, mvPolyEq_26, mvPolyEq_26, mvPolyEq_26]
  congr 2
  funext i
  exact wittVecE2 (K := K) (dep := fun _ : ι => n) z i
/-- 改写后证明 M ≤ a v。 -/ theorem mBound_7 {ι : Type} {dep : ι → ℕ} {A : psIdl K dep} {v : inrE dep} {M : ℕ} (h : X v ^ M ∣ A) {a : ProjH dep}
    (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := suppEqAdd ha
  rw [X_pow_eq_monomial] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp
/-- 改写后证明左端元素属于 (X v ^ k * Q).support。 -/ theorem finsuppMemSupport_2 {ι : Type} {dep : ι → ℕ} {Q : psIdl K dep} (v : inrE dep) (k : ℕ) {a : ProjH dep}
    (ha : a ∈ Q.support) : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  exact mem_support_iff.1 ha
/-- 逐点验证系数的等式。 -/ theorem coeffDvdSig {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3} {g : ℝ} (z : Pt p (Fin 3) S)
    {Q : psIdl K (depA 2 (m + 1))} (hQ : ev K _ (sigA p K m v e) Q ∈ sm101 p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (depA 2 (m + 1)) (fun k => sig v e z (SigDep.differentiableOnE k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (succPos m) ^ M ∣ ev K _ (sigA p K m v e) Q := SigDep.powDvdA2 fun a ha => by
    have h2 : g ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have h2 := map_dvd (ev K (depA 3 (m + 1)) z) h1
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (SigDep.differentiableOnE k)) = sig v e y (SigDep.differentiableOnE k) := by
    intro A _ y k
    have := SigDep.sigE v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] A).toRingHom X k
    simpa using this
  have h3 : sigA p K m v e = fun k => aeval (aevalId p (depA 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (SigDep.differentiableOnE k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  rw [map_pow, depEqCoeff, h3, depEq_18] at h2
  simp only [key] at h2
  exact h2
/-- 逐点验证乘方的等式。 -/ theorem sigEq_7 {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (SigDep.differentiableOnE k)) = ![y ^ e * z, x] ∧
    (fun k => sig 1 e ![x, y, z] (SigDep.differentiableOnE k)) = ![x, y ^ e * z] := by
  refine ⟨?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl
variable {r m : ℕ}
/-- 以 ⟨(y, 0), Nat.succ_pos m⟩ 定义此量。 -/ def evalIff_4 (y : LtA r) : inrE (arithmeticAux_2 r m) := ⟨(y, 0), Nat.succ_pos m⟩
/-- 化简后得到左端表达式等于 X (evalIff_4 y)。 -/ theorem aevalEqEq_51 (y : LtA r) : (aevalId p (arithmeticAux_2 r m) K y).coeff 0 = X (evalIff_4 y) := by
  simp [aevalId, WittVector.coeff_mk, evalIff_4]
/-- 求出 grpOver_2 p K r m y 的等价表达式。 -/ theorem powEq_367 (y : LtA r) : grpOver_2 p K r m y = X (evalIff_4 y) ^ p ^ m := by
  rw [grpOver_2, grpOver, aeval_X, aevalEqEq_51]
  rfl
/-- 化简后得到evalIff_4的不等关系。 -/ theorem evalIff_54 : (evalIff_4 (r := r) (m := m) LtA.coeffGt) ≠ evalIff_4 LtA.equivPerm_2 := by
  intro h
  have := congrArg (fun v : inrE (arithmeticAux_2 r m) => v.1.1) h
  simp [evalIff_4] at this
/-- 改写后证明关于乘方的断言。 -/ theorem evalIffDvdAdd_2 {M : ℕ} {g : ℝ} {P : psIdl K (depA 2 (m + 1))} (hvAux : P ∈ sm122 p K m 0 r g)
    (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) : X (evalIff_4 LtA.coeffGt) ^ M ∣ ev K (depA 2 (m + 1)) (aevalEqCoeffGt p K r m) P := by
  have h0 := smIffSig.1 hvAux 0
  have hd : idlEqP p (1 : Fin 2 → ℝ) (0 : ProjH (depA 2 (m + 1))) = 0 := map_zero _
  rw [depEqOne, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := coeffDvdSig (![aevalEqCoeffGt p K r m 1, aevalId p (arithmeticAux_2 r m) K LtA.coeffGt, aevalId p (arithmeticAux_2 r m) K LtA.aevalEqCoeff] :
    Pt p (Fin 3) (psIdl K (arithmeticAux_2 r m))) h0 hM
  rw [(sigEq_7 r _ _ _).1] at h
  rw [← aevalEqEq_51 (p := p) (K := K)]
  exact h
/-- 改写后证明关于乘方的断言。 -/ theorem evalIffDvdAdd {M : ℕ} {g : ℝ} {P : psIdl K (depA 2 (m + 1))} (hvAux : P ∈ sm122 p K m 1 r g)
    (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) : X (evalIff_4 LtA.equivPerm_2) ^ M ∣ ev K (depA 2 (m + 1)) (aevalEqCoeffGt p K r m) P := by
  have h0 := smIffSig.1 hvAux 0
  have hd : idlEqP p (1 : Fin 2 → ℝ) (0 : ProjH (depA 2 (m + 1))) = 0 := map_zero _
  rw [depEqOne, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := coeffDvdSig (![aevalEqCoeffGt p K r m 0, aevalId p (arithmeticAux_2 r m) K LtA.equivPerm_2, aevalId p (arithmeticAux_2 r m) K LtA.b0A] :
    Pt p (Fin 3) (psIdl K (arithmeticAux_2 r m))) h0 hM
  rw [(sigEq_7 r _ _ _).2] at h
  rw [← aevalEqEq_51 (p := p) (K := K)]
  exact h
/-- 化简后得到和的归属条件。 -/ theorem depAevalEq (U : Finset (LtA r)) (y : LtA r) :
    WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) U) (if y ∈ U then 1 else 0) m (aevalId p (arithmeticAux_2 r m) K y) := by
  have h := depMem3 (p := p) (dep := arithmeticAux_2 r m) (K := K) (n := m + 1) U y m
  simpa [arithmeticAux_2] using h
/-- 证明乘方的归属条件。 -/ theorem depMemAevalEq (U : Finset (LtA r)) (y y' : LtA r) :
    WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) U) ((r : ℤ) * (if y ∈ U then 1 else 0) + (if y' ∈ U then 1 else 0)) m
      (aevalId p (arithmeticAux_2 r m) K y ^ r * aevalId p (arithmeticAux_2 r m) K y') := ((depAevalEq U y).pow r).mul (depAevalEq U y')
/-- 逐步推得和的归属条件。 -/ theorem addMembership_63 (U : Finset (LtA r)) (c0 c1 : ℕ)
    (h0 : WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) U) (c0 : ℤ) m (aevalEqCoeffGt p K r m 0))
    (h1 : WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) U) (c1 : ℤ) m (aevalEqCoeffGt p K r m 1))
    {B : ℝ} {P : psIdl K (depA 2 (m + 1))} (hP : ∀ i : Fin 2, P ∈ smDep p _ K (valLtOne2 {i}) B) :
    ev K (depA 2 (m + 1)) (aevalEqCoeffGt p K r m) P ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 U) (((c0 + c1 : ℕ) : ℝ) * B) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have hc : ∀ i : Fin 2, WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) U) ((![(c0 : ℤ), (c1 : ℤ)] : Fin 2 → ℤ) i) m
      (aevalEqCoeffGt p K r m i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have htwAux : ∀ a ∈ P.support, ∀ i : Fin 2, (domDeg p a i : ℝ) ≤ B * (p : ℝ) ^ m := by
    intro a ha i
    have h := depIffSupp.1 (hP i) a ha
    rw [depE, Finset.sum_eq_single i (fun b _ hb => by simp [valLtOne2, hb]) (by simp)] at h
    simp only [valLtOne2, Finset.mem_singleton_self, ↓reduceIte, one_mul, depA] at h
    rw [div_le_iff₀ (pow_pos hp _), pow_succ] at h
    nlinarith
  have hfil := depMem7 (Q := P) (dep4 p (arithmeticAux_2 r m) K (m + 1) U) SigDep.monotoneDep SigDep.algDep
    (z := aevalEqCoeffGt p K r m) (g := ![(c0 : ℤ), (c1 : ℤ)]) (fun l j hj => hc l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m⌋) fun a ha => by
      rw [Int.le_floor, Fin.sum_univ_two]
      have pairIdentity := mul_le_mul_of_nonneg_left (htwAux a ha 0) (Nat.cast_nonneg (α := ℝ) c0)
      have f1 := mul_le_mul_of_nonneg_left (htwAux a ha 1) (Nat.cast_nonneg (α := ℝ) c1)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      push_cast
      nlinarith
  have h3 := SigDep.qDep4 (fun _ => le_refl _) hfil
  refine depIffSupp.2 fun a ha => (depIffSupp.1 h3 a ha).trans ?_
  have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m)) hp.le
  rw [div_le_iff₀ (pow_pos hp _), pow_succ]
  nlinarith
/-- 清除分母后证明乘方的等式。 -/ theorem finsuppSingle_38 (ω : LtA r → ℝ) (y : LtA r) (g : ℕ) :
    idlEqP p ω (Finsupp.single (evalIff_4 (m := m) y) (p ^ m * g)) = ω y * g := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [SigDep.finsuppEqMul, natBd]
  simp only [evalIff_4, arithmeticAux_2, zero_add, pow_one]
  push_cast
  field_simp
  ring
end CoeffMonomMulSigTheory
open CoeffMonomMulSigTheory
/-- 用多项式估计证明条件 PrimeSubfieldCond_19。 -/ theorem outPrime_27 : PrimeSubfieldCond_19 := by
  classical
  intro p _ r s l m P hr hl _ hP
  obtain ⟨hPi, hvAux⟩ := pMemSm.1 hP
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr1 : 1 ≤ r := by omega
  have hle : s * r ≤ (r - 1) * l := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith [Nat.mul_le_mul_left (k + 1) hl]
  have hg : ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * (l : ℝ) - (s : ℝ) * (r : ℝ)) = (submodUniv_2 r s l m : ℝ) := by
    simp only [submodUniv_2, sm26]
    push_cast [Nat.cast_sub hle, Nat.cast_sub hr1]
    ring
  have hv0Aux := hvAux 0 r hr1 (by nlinarith)
  have hv1 := hvAux 1 r hr1 (by nlinarith)
  rw [hg] at hv0Aux hv1
  have hM : ((p ^ m * submodUniv_2 r s l m : ℕ) : ℝ) ≤ (submodUniv_2 r s l m : ℝ) * (p : ℝ) ^ m := by
    push_cast
    rw [mul_comm]
  obtain ⟨F, hF⟩ := evalIffDvdAdd_2 hv0Aux hM
  have distCone : ∀ b ∈ F.support, p ^ m * submodUniv_2 r s l m ≤ b (evalIff_4 LtA.equivPerm_2) := by
    intro b hb
    have h := mBound_7 (evalIffDvdAdd hv1 hM) (by rw [hF]; exact finsuppMemSupport_2 (evalIff_4 LtA.coeffGt) _ hb)
    rwa [Finsupp.add_apply, Finsupp.single_apply, if_neg evalIff_54, zero_add] at h
  obtain ⟨Pt, hEvalGtElim⟩ := SigDep.powDvdA2 distCone
  rw [hEvalGtElim] at hF
  have hsupp : ∀ b ∈ Pt.support, Finsupp.single (evalIff_4 LtA.coeffGt) (p ^ m * submodUniv_2 r s l m) +
      (Finsupp.single (evalIff_4 LtA.equivPerm_2) (p ^ m * submodUniv_2 r s l m) + b) ∈
        (ev (p := p) (APF.ResGeo.PFC p) (depA 2 (m + 1)) (aevalEqCoeffGt p (APF.ResGeo.PFC p) r m) P).support := by
    intro b hb
    rw [hF]
    exact finsuppMemSupport_2 _ _ (finsuppMemSupport_2 _ _ hb)
  have hB : ∀ (U : Finset (LtA r)) (c0 c1 : ℕ),
      WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) (m + 1) U) (c0 : ℤ) m (aevalEqCoeffGt p (APF.ResGeo.PFC p) r m 0) →
      WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) (m + 1) U) (c1 : ℤ) m (aevalEqCoeffGt p (APF.ResGeo.PFC p) r m 1) →
      ∀ b ∈ Pt.support, valLtOne2 U LtA.coeffGt * (submodUniv_2 r s l m : ℝ) + (valLtOne2 U LtA.equivPerm_2 * (submodUniv_2 r s l m : ℝ) + idlEqP p (valLtOne2 U) b) ≤
        ((c0 + c1 : ℕ) : ℝ) * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + (s : ℝ))) := by
    intro U c0 c1 h0 h1 b hb
    have h := depIffSupp.1 (addMembership_63 U c0 c1 h0 h1 hPi) _ (hsupp b hb)
    rwa [mLeAdd, mLeAdd, finsuppSingle_38, finsuppSingle_38] at h
  have eT : ∀ x : ℕ, ((sm26 m * x : ℕ) : ℝ) = ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (x : ℝ) := by
    intro x; rw [sm26, Nat.cast_mul]
  refine ⟨Pt, by rw [hF, powEq_367, powEq_367, mul_pow, ← pow_mul, ← pow_mul, mul_assoc], ?_, ?_, ?_, ?_, ?_⟩
  · refine depIffSupp.2 fun b hb => ?_
    have h := hB {LtA.aevalEqCoeff} 1 0 ((depMemAevalEq _ LtA.coeffGt LtA.aevalEqCoeff).ofeqA (by simp)) ((depMemAevalEq _ LtA.equivPerm_2 LtA.b0A).ofeqA (by simp)) b hb
    have i1A : valLtOne2 ({LtA.aevalEqCoeff} : Finset (LtA r)) LtA.coeffGt = 0 := by simp [valLtOne2]
    have i2A : valLtOne2 ({LtA.aevalEqCoeff} : Finset (LtA r)) LtA.equivPerm_2 = 0 := by simp [valLtOne2]
    rw [i1A, i2A] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine depIffSupp.2 fun b hb => ?_
    have h := hB {LtA.b0A} 0 1 ((depMemAevalEq _ LtA.coeffGt LtA.aevalEqCoeff).ofeqA (by simp)) ((depMemAevalEq _ LtA.equivPerm_2 LtA.b0A).ofeqA (by simp)) b hb
    have i1A : valLtOne2 ({LtA.b0A} : Finset (LtA r)) LtA.coeffGt = 0 := by simp [valLtOne2]
    have i2A : valLtOne2 ({LtA.b0A} : Finset (LtA r)) LtA.equivPerm_2 = 0 := by simp [valLtOne2]
    rw [i1A, i2A] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine depIffSupp.2 fun b hb => ?_
    have h := hB {LtA.coeffGt} r 0 ((depMemAevalEq _ LtA.coeffGt LtA.aevalEqCoeff).ofeqA (by simp)) ((depMemAevalEq _ LtA.equivPerm_2 LtA.b0A).ofeqA (by simp)) b hb
    have i1A : valLtOne2 ({LtA.coeffGt} : Finset (LtA r)) LtA.coeffGt = 1 := by simp [valLtOne2]
    have i2A : valLtOne2 ({LtA.coeffGt} : Finset (LtA r)) LtA.equivPerm_2 = 0 := by simp [valLtOne2]
    rw [i1A, i2A, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine depIffSupp.2 fun b hb => ?_
    have h := hB {LtA.equivPerm_2} 0 r ((depMemAevalEq _ LtA.coeffGt LtA.aevalEqCoeff).ofeqA (by simp)) ((depMemAevalEq _ LtA.equivPerm_2 LtA.b0A).ofeqA (by simp)) b hb
    have i1A : valLtOne2 ({LtA.equivPerm_2} : Finset (LtA r)) LtA.coeffGt = 0 := by simp [valLtOne2]
    have i2A : valLtOne2 ({LtA.equivPerm_2} : Finset (LtA r)) LtA.equivPerm_2 = 1 := by simp [valLtOne2]
    rw [i1A, i2A, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine depIffSupp.2 fun b hb => ?_
    have h := hB {LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ 0 0 ((depMemAevalEq _ LtA.coeffGt LtA.aevalEqCoeff).ofeqA (by simp))
      ((depMemAevalEq _ LtA.equivPerm_2 LtA.b0A).ofeqA (by simp)) b hb
    have i1A : valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ : Finset (LtA r)) LtA.coeffGt = 0 := by simp [valLtOne2]
    have i2A : valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ : Finset (LtA r)) LtA.equivPerm_2 = 0 := by simp [valLtOne2]
    rw [i1A, i2A] at h
    push_cast at h
    linarith
end Arithmetic.A
end
end

section -- P.M05198
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
open APF.PPM.WCP.SuppWt (isHomEqPow)
section totalDegreeMul_4
variable {K : Type} [Field K]
/-- 分情况证明 φ.totalDegree ≤ n。 -/ theorem totalDegreeLeN_5 {σ : Type} {φ : MvPolynomial σ K} {n : ℕ} (h : φ.IsHomogeneous n) :
    φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (h.totalDegree h0).le
/-- 逐步推得 (∑ i ∈ s, f i).totalDegree ≤ n。 -/ theorem totalDegreeLeN_4 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n := (totalDegree_finsetSum _ _).trans (Finset.sup_le h)
/-- 改写后证明 ((n : MvPolynomial σ K)).totalDegree = 0。 -/ theorem mvPolyEqZero_105 {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _
/-- 以 aeval ![X 0, X 1 - X 0] h 定义此量。 -/ def mvPolyAux_944 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := aeval ![X 0, X 1 - X 0] h
/-- 改写后证明 mvPolyAux_944 h 非零。 -/ theorem mvPolyNeZero_57 {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : mvPolyAux_944 h ≠ 0 := by
  have hidAux : (aeval ![X 0, X 0 + X 1] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K).comp
      (aeval ![X 0, X 1 - X 0]) = AlgHom.id K _ := algHom_ext fun j => by
    fin_cases j <;> simp
  intro e
  apply h0
  have := DFunLike.congr_fun hidAux h
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
  rw [← this]
  unfold mvPolyAux_944 at e
  rw [e, map_zero]
/-- 化简后得到 (mvPolyAux_944 h).IsHomogeneous δ。 -/ theorem mvPolyIsHomog_55 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (mvPolyAux_944 h).IsHomogeneous δ := by
  have := hh.aeval (![X 0, X 1 - X 0] : Fin 2 → MvPolynomial (Fin 2) K) (n := 1) fun j => by
    fin_cases j
    · exact isHomogeneous_X K 0
    · exact (isHomogeneous_X K 1).sub (isHomogeneous_X K 0)
  simpa [mvPolyAux_944] using this
/-- 以 ![(LtA.a, i), (LtA.c, i)] 定义此量。 -/ def arithmeticAux_286 {d : ℕ} (r : ℕ) (i : Fin d) : Fin 2 → LtA r × Fin d := ![(LtA.a, i), (LtA.c, i)]
/-- 化简后得到左端表达式等于 mvPolyAux_63 K d r h i。 -/ theorem renameEq_34 {d r : ℕ} (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (arithmeticAux_286 r i) (mvPolyAux_944 h) = mvPolyAux_63 K d r h i := by
  have : (rename (arithmeticAux_286 r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp (aeval ![X 0, X 1 - X 0]) =
      aeval ![X (LtA.a, i), X (LtA.c, i) - X (LtA.a, i)] := algHom_ext fun j => by
    fin_cases j <;> simp [arithmeticAux_286]
  exact DFunLike.congr_fun this h
end totalDegreeMul_4
section totalDegreeMul_3
variable (K : Type) [Field K] {d : ℕ} (r : ℕ) (i : Fin d)
/-- 用和定义 mvPolyAux_823。 -/ def mvPolyAux_823 : MvPolynomial (LtA r × Fin d) K :=
  X (LtA.t, i) * X (LtA.a, i) + X (LtA.s, i) * (X (LtA.c, i) - X (LtA.a, i))
/-- 用多元多项式定义 mvPolyAux_785。 -/ def mvPolyAux_785 (G k : ℕ) : MvPolynomial (LtA r × Fin d) K :=
  X (LtA.t, i) ^ k * X (LtA.s, i) ^ (G - k) * (G.choose k : MvPolynomial (LtA r × Fin d) K)
/-- 用和式定义 mvPolyAux_731。 -/ def mvPolyAux_731 (G : ℕ) : MvPolynomial (LtA r × Fin d) K :=
  ∑ j ∈ Finset.range G, X (LtA.m, i) ^ j * mvPolyAux_823 K r i ^ (G - 1 - j)
/-- 逐步推得 (mvPolyAux_823 K r i).totalDegree ≤ 2。 -/ theorem mvPolyBound_59 : (mvPolyAux_823 K r i).totalDegree ≤ 2 := by
  unfold mvPolyAux_823
  have h1 := totalDegree_mul (X (LtA.t, i) : MvPolynomial (LtA r × Fin d) K) (X (LtA.a, i))
  have h2 := totalDegree_mul (X (LtA.s, i) : MvPolynomial (LtA r × Fin d) K) (X (LtA.c, i) - X (LtA.a, i))
  have h3 := totalDegree_sub (X (LtA.c, i) : MvPolynomial (LtA r × Fin d) K) (X (LtA.a, i))
  have h4 := totalDegree_add (X (LtA.t, i) * X (LtA.a, i) : MvPolynomial (LtA r × Fin d) K)
    (X (LtA.s, i) * (X (LtA.c, i) - X (LtA.a, i)))
  simp only [totalDegree_X, max_self] at h1 h2 h3
  have h5 : max (X (LtA.t, i) * X (LtA.a, i) : MvPolynomial (LtA r × Fin d) K).totalDegree
      (X (LtA.s, i) * (X (LtA.c, i) - X (LtA.a, i))).totalDegree ≤ 2 := max_le (by omega) (by omega)
  exact h4.trans h5
/-- 借助整数运算证明 (mvPolyAux_785 K r i G k).totalDegree ≤ G。 -/ theorem mvPolyLeG_2 {G k : ℕ} (hk : k ≤ G) : (mvPolyAux_785 K r i G k).totalDegree ≤ G := by
  unfold mvPolyAux_785
  have h1 := totalDegree_mul (X (LtA.t, i) ^ k * X (LtA.s, i) ^ (G - k) : MvPolynomial (LtA r × Fin d) K)
    (G.choose k : MvPolynomial (LtA r × Fin d) K)
  have h2 := totalDegree_mul (X (LtA.t, i) ^ k : MvPolynomial (LtA r × Fin d) K) (X (LtA.s, i) ^ (G - k))
  rw [mvPolyEqZero_105] at h1
  simp only [totalDegree_X_pow] at h2
  omega
/-- 借助整数运算证明多元多项式的比较关系。 -/ theorem mvPolyBound_68 (G j : ℕ) (hj : j < G) :
    (X (LtA.s, i) * (X (LtA.m, i) ^ j * mvPolyAux_823 K r i ^ (G - 1 - j)) : MvPolynomial (LtA r × Fin d) K).totalDegree
      ≤ 2 * G - 1 - j ∧ (X (LtA.m, i) ^ j * mvPolyAux_823 K r i ^ (G - 1 - j) : MvPolynomial (LtA r × Fin d) K).totalDegree ≤ 2 * G := by
  have h1 := totalDegree_mul (X (LtA.s, i) : MvPolynomial (LtA r × Fin d) K)
    (X (LtA.m, i) ^ j * mvPolyAux_823 K r i ^ (G - 1 - j))
  have h2 := totalDegree_mul (X (LtA.m, i) ^ j : MvPolynomial (LtA r × Fin d) K) (mvPolyAux_823 K r i ^ (G - 1 - j))
  have h3 := totalDegree_pow (mvPolyAux_823 K r i) (G - 1 - j)
  have h4 := Nat.mul_le_mul_left (G - 1 - j) (mvPolyBound_59 K r i)
  simp only [totalDegree_X, totalDegree_X_pow] at h1 h2
  constructor <;> omega
/-- 给出 (mvPolyAux_731 K r i G).totalDegree 的上界。 -/ theorem mvPolyLeMul_10 (G : ℕ) : (mvPolyAux_731 K r i G).totalDegree ≤ 2 * G :=
  totalDegreeLeN_4 _ _ _ fun j hj => (mvPolyBound_68 K r i G j (Finset.mem_range.mp hj)).2
/-- 以 2 * G 为上界。 -/ theorem mvPolyLeMul_13 (G : ℕ) : (X (LtA.s, i) * mvPolyAux_731 K r i G).totalDegree ≤ 2 * G := by
  unfold mvPolyAux_731
  rw [Finset.mul_sum]
  exact totalDegreeLeN_4 _ _ _ fun j hj => (mvPolyBound_68 K r i G j (Finset.mem_range.mp hj)).1.trans (by omega)
end totalDegreeMul_3
section totalDegreeMul_5
variable {K : Type} [Field K] {d r : ℕ}
/-- 求出 mvPolyAux_297 K d r 4 i 的等价表达式。 -/ theorem addEq_877 (i : Fin d) :
    mvPolyAux_297 K d r 4 i = X (LtA.c, i) - (X (LtA.a, i) + X (LtA.b, i)) := by
  have : rel r 4 = X LtA.c - (X LtA.a + X LtA.b) := rfl
  simp [mvPolyAux_297, this]
/-- 求出 mvPolyAux_297 K d r 5 i 的等价表达式。 -/ theorem addEq_692 (i : Fin d) :
    mvPolyAux_297 K d r 5 i = X (LtA.m, i) - (X (LtA.s, i) * X (LtA.b, i) + X (LtA.t, i) * X (LtA.a, i)) := by
  have : rel r 5 = X LtA.m - (X LtA.s * X LtA.b + X LtA.t * X LtA.a) := rfl
  simp [mvPolyAux_297, this]
/-- 求出 X (LtA.c, i) ^ δ * X (LtA.m, i) ^ G 的等价表达式。 -/
theorem powEqMvPoly_3 (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (Q₁ Q₂ : MvPolynomial (LtA r × Fin d) K)
    (hsum : mvPolyAux_63 K d r h i * Q₁ + X (LtA.c, i) ^ G * Q₂ = X (LtA.c, i) ^ δ * mvPolyAux_823 K r i ^ G) :
    X (LtA.c, i) ^ δ * X (LtA.m, i) ^ G = mvPolyAux_63 K d r h i * Q₁ + X (LtA.c, i) ^ G * Q₂ +
      mvPolyAux_297 K d r 4 i * (-(X (LtA.c, i) ^ δ * (X (LtA.s, i) * mvPolyAux_731 K r i G))) +
      mvPolyAux_297 K d r 5 i * (X (LtA.c, i) ^ δ * mvPolyAux_731 K r i G) := by
  have hg : mvPolyAux_731 K r i G * (X (LtA.m, i) - mvPolyAux_823 K r i) = X (LtA.m, i) ^ G - mvPolyAux_823 K r i ^ G := geom_sum₂_mul _ _ _
  rw [addEq_877, addEq_692]
  unfold mvPolyAux_823 at hsum hg
  linear_combination (-1 : MvPolynomial (LtA r × Fin d) K) * hsum - X (LtA.c, i) ^ δ * hg
/-- 构造满足总次数条件的 Q₁、Q₂。 -/ theorem totalDegreeEqMvPoly_5 (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (LtA r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      mvPolyAux_63 K d r h i * Q₁ + X (LtA.c, i) ^ G * Q₂ = X (LtA.c, i) ^ δ * mvPolyAux_823 K r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 0 ^ k * (X 1 - X 0) ^ (G - k)) = mvPolyAux_944 h * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 0 ^ k * (X 1 - X 0) ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) k).mul
          (((isHomogeneous_X K (1 : Fin 2)).sub (isHomogeneous_X K 0)).pow (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := isHomEqPow (mvPolyNeZero_57 h0) (mvPolyIsHomog_55 hh) hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), mvPolyAux_785 K r i G k * rename (arithmeticAux_286 r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), mvPolyAux_785 K r i G k * rename (arithmeticAux_286 r i) (q₂ k), ?_, ?_, ?_⟩
  · refine totalDegreeLeN_4 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvPolyLeG_2 K r i hk')
      ((totalDegree_rename_le _ _).trans (totalDegreeLeN_5 (h₁ k)))).trans (by omega))
  · refine totalDegreeLeN_4 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvPolyLeG_2 K r i hk')
      ((totalDegree_rename_le _ _).trans (totalDegreeLeN_5 (h₂ k)))).trans (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mvPolyAux_823, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have algMap6 := congrArg (rename (arithmeticAux_286 r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have pairIdentity : arithmeticAux_286 r i 0 = (LtA.a, i) := rfl
    have f1 : arithmeticAux_286 r i 1 = (LtA.c, i) := rfl
    simp only [map_mul, map_add, map_pow, map_sub, rename_X, renameEq_34, pairIdentity, f1] at algMap6
    unfold mvPolyAux_785
    simp only [mul_pow]
    linear_combination (-(X (LtA.t, i) ^ k * X (LtA.s, i) ^ (G - k) * (G.choose k : MvPolynomial (LtA r × Fin d) K))) * algMap6
/-- 逐步推得条件 MvPolyIsHomogCond_16。 -/ theorem depthAux_2 : MvPolyIsHomogCond_16 := by
  intro K _ d r h δ G i h0 hh
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := totalDegreeEqMvPoly_5 (r := r) h δ G i h0 hh
  refine ⟨Q₁, Q₂, -(X (LtA.c, i) ^ δ * (X (LtA.s, i) * mvPolyAux_731 K r i G)), X (LtA.c, i) ^ δ * mvPolyAux_731 K r i G,
    hQ₁, hQ₂.trans (by omega), ?_, ?_, powEqMvPoly_3 h δ G i Q₁ Q₂ hsum⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (LtA.c, i) ^ δ : MvPolynomial (LtA r × Fin d) K) (X (LtA.s, i) * mvPolyAux_731 K r i G)
    have := mvPolyLeMul_13 K r i G
    simp only [totalDegree_X_pow] at *
    omega
  · have := totalDegree_mul (X (LtA.c, i) ^ δ : MvPolynomial (LtA r × Fin d) K) (mvPolyAux_731 K r i G)
    have := mvPolyLeMul_10 K r i G
    simp only [totalDegree_X_pow] at *
    omega
end totalDegreeMul_5
end Arithmetic.A
end
end

section -- P.M04267
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
section gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
/-- 化简后得到 (1 : psIdl K dep) ∈ smDep p dep K ω 0。 -/ theorem depMembership_36 (ω : ι → ℝ) : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
  simpa using powDep (Submodule.zero_mem (smDep p dep K ω 0)) 0
/-- 逐步推得 Q ∈ smDep p dep K ω γ'。 -/ theorem qMemDep_14 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω γ) :
    Q ∈ smDep p dep K ω γ' := depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 改写后证明左端元素属于 smDep p dep K ω (∑ i ∈ s, g i)。 -/ theorem prodMemDep_5 {σ : Type} (s : Finset σ) (f : σ → psIdl K dep) (g : σ → ℝ) {ω : ι → ℝ}
    (h : ∀ i ∈ s, f i ∈ smDep p dep K ω (g i)) : (∏ i ∈ s, f i) ∈ smDep p dep K ω (∑ i ∈ s, g i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using depMembership_36 (p := p) (K := K) (dep := dep) ω
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mulDep (h a (Finset.mem_insert_self a s)) (ih fun i mvPolyAux_63 => h i (Finset.mem_insert_of_mem mvPolyAux_63))
/-- 改写后证明 φ f ∈ smDep p dep K ω (δ * M)。 -/ theorem depMembership_37 {σ : Type} (φ : MvPolynomial σ K →ₐ[K] psIdl K dep) {ω : ι → ℝ} {M : ℝ}
    (hX : ∀ i, φ (X i) ∈ smDep p dep K ω M) {f : MvPolynomial σ K} {δ : ℕ} (hf : f.IsHomogeneous δ) : φ f ∈ smDep p dep K ω (δ * M) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  have hdegAux : ∑ i ∈ e.support, (e i : ℝ) = δ := by
    have h1 := hf (mem_support_iff.1 he)
    have h2 : ∑ i ∈ e.support, e i = δ := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using h1
    exact_mod_cast h2
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [← hdegAux, Finset.sum_mul]
  exact prodMemDep_5 _ _ _ fun i _ => by rw [map_pow]; exact powDep (hX i) (e i)
omit [Fact p.Prime] in
/-- 求出 idlEqP p ω (Finsupp.single v k) 的等价表达式。 -/ theorem finsuppEqMul_6 (ω : ι → ℝ) (v : inrE dep) (k : ℕ) :
    idlEqP p ω (Finsupp.single v k) = k * (ω v.1.1 * natBd p v) := by
  rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul]
variable {m : ℕ}
/-- 清除分母后证明左端元素属于 smDep p (fun _ : ι => m + 1) K ω (ω l)。 -/ theorem addMembership_34 (ω : ι → ℝ) (l : ι) :
    grpOver p (fun _ : ι => m + 1) K (X l) ∈ smDep p (fun _ : ι => m + 1) K ω (ω l) := by
  have hvAux : (0 : ℕ) < (fun _ : ι => m + 1) l := Nat.succ_pos m
  have e : grpOver p (fun _ : ι => m + 1) K (X l) = X (⟨(l, 0), hvAux⟩ : inrE (fun _ : ι => m + 1)) ^ p ^ (m + 1 - 1) := by
    rw [grpOver, aeval_X, DepVec.aevalIdL (p := p) (K := K) (dep := fun _ : ι => m + 1) (l := l) hvAux]
    rfl
  rw [e]
  refine depIffSupp.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  have ha' := Finset.mem_singleton.1 (support_monomial_subset ha)
  subst ha'
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine le_of_eq ?_
  refine (finsuppEqMul_6 (p := p) ω _ _).trans ?_
  simp only [natBd, Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  field_simp
  ring
end gen
section F
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ}
/-- 化简后得到积的归属条件。 -/ theorem mulMembership_60 (ω : LtA r × Fin d → ℝ) {M : ℝ} (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hh : h.IsHomogeneous δ)
    (i : Fin d) (ha : ω (LtA.a, i) ≤ M) (hc : ω (LtA.c, i) ≤ M) :
    grpOver p (arithmeticAux_59 d r m) K (mvPolyAux_63 K d r h i) ∈ smDep p (arithmeticAux_59 d r m) K ω (δ * M) := by
  refine depMembership_37 ((grpOver p (arithmeticAux_59 d r m) K).comp (aeval ![X (LtA.a, i), X (LtA.c, i) - X (LtA.a, i)])) ?_ hh
  intro j
  fin_cases j
  · simpa using qMemDep_14 ha (addMembership_34 (p := p) (K := K) (m := m) ω (LtA.a, i))
  · simpa using Submodule.sub_mem _ (qMemDep_14 hc (addMembership_34 (p := p) (K := K) (m := m) ω (LtA.c, i)))
      (qMemDep_14 ha (addMembership_34 (p := p) (K := K) (m := m) ω (LtA.a, i)))
/-- 化简后得到和式的归属条件。 -/ theorem univMembership_10 (ω : LtA r × Fin d → ℝ) (κ δ : ℕ) (i : Fin d) :
    grpOver p (arithmeticAux_59 d r m) K (mvPolyAux_82 K d r κ δ i) ∈ smDep p (arithmeticAux_59 d r m) K ω
      (δ * ω (LtA.c, i) + (subgroupEquivMvPoly d κ i : ℝ) * (ω (LtA.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (LtA.c, i'))) := by
  simp only [mvPolyAux_82, map_mul, map_pow, map_prod]
  have hP := prodMemDep_5 (p := p) (Finset.univ.erase i) (fun i' => grpOver p (arithmeticAux_59 d r m) K (X (LtA.c, i')))
    (fun i' => ω (LtA.c, i')) fun i' _ => addMembership_34 (p := p) (K := K) (m := m) ω (LtA.c, i')
  have := mulDep (mulDep (powDep (addMembership_34 (p := p) (K := K) (m := m) ω (LtA.c, i)) δ)
    (powDep (addMembership_34 (p := p) (K := K) (m := m) ω (LtA.m, i)) (subgroupEquivMvPoly d κ i))) (powDep hP (subgroupEquivMvPoly d κ i))
  convert this using 2
  ring
/-- 利用外延性证明左端表达式等于 ∑ i ∈ Finset.range j, f i。 -/ theorem univEqRange_3 {d j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), f i = ∑ i ∈ Finset.range j, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0) d, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega
/-- 求出 ∑ _i' ∈ Finset.univ.erase i, c 的等价表达式。 -/ theorem univEqMul_4 {d : ℕ} (hd : 1 ≤ d) (i : Fin d) (c : ℝ) :
    ∑ _i' ∈ Finset.univ.erase i, c = ((d : ℝ) - 1) * c := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]
/-- 分情况证明左端表达式等于 d * c。 -/ theorem univEqMul_5 {d j : ℕ} (c : ℝ) :
    ∑ _i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), c + ∑ _i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), c = d * c := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun (i : Fin d) _ => show (if j ≤ (i : ℕ) then c else 0) + (if (i : ℕ) < j then c else 0) = c by
    split_ifs <;> first | omega | simp]
  simp
/-- 改写后证明和式的归属条件。 -/ theorem univMembership_11 (ω : LtA r × Fin d → ℝ) {M E : ℝ} (κ : ℕ) (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hh : h.IsHomogeneous δ) (ha : ∀ i, ω (LtA.a, i) ≤ M) (hc : ∀ i, ω (LtA.c, i) ≤ M)
    (hE : ∀ i, ω (LtA.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (LtA.c, i') ≤ E) (j : ℕ) :
    grpOver p (arithmeticAux_59 d r m) K (mvPolyAux_43 K d r h κ δ j) ∈ smDep p (arithmeticAux_59 d r m) K ω
      (d * δ * M + E * ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), (subgroupEquivMvPoly d κ i : ℝ)) := by
  rw [mvPolyAux_43, map_mul, map_prod, map_prod]
  have h1 := prodMemDep_5 (p := p) (Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ))
    (fun i => grpOver p (arithmeticAux_59 d r m) K (mvPolyAux_63 K d r h i)) (fun _ => (δ : ℝ) * M)
    fun i _ => mulMembership_60 ω h hh i (ha i) (hc i)
  have h2 := prodMemDep_5 (p := p) (Finset.univ.filter fun i : Fin d => (i : ℕ) < j)
    (fun i => grpOver p (arithmeticAux_59 d r m) K (mvPolyAux_82 K d r κ δ i)) (fun i => (δ : ℝ) * M + (subgroupEquivMvPoly d κ i : ℝ) * E)
    fun i _ => qMemDep_14 (add_le_add (mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (hE i) (Nat.cast_nonneg _))) (univMembership_10 ω κ δ i)
  refine qMemDep_14 (le_of_eq ?_) (mulDep h1 h2)
  rw [Finset.sum_add_distrib, ← add_assoc, univEqMul_5, ← Finset.sum_mul]
  ring
end F
/-- 逐步推得条件 PrimeMvPolyCond_48。 -/ theorem univFilter_46 : PrimeMvPolyCond_48 := by
  intro s l m κ d r hd hr p _ h δ hh hδ τ hτ j hj1 hjd
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j + 1), (subgroupEquivMvPoly d κ i : ℝ) =
      ∑ k ∈ Finset.range (j + 1), (sgEquiv d κ (k + 1) : ℝ) := univEqRange_3 hjd (fun k => (sgEquiv d κ (k + 1) : ℝ))
  refine ⟨?_, ?_⟩
  · have H := univMembership_11 (p := p) (K := APF.ResGeo.PFC p) (r := r) (m := m) (1 : LtA r × Fin d → ℝ) (M := 1)
      (E := d) κ h hh (fun _ => by simp) (fun _ => by simp)
      (fun i => by simp only [Pi.one_apply]; rw [univEqMul_4 hd]; linarith) (j + 1)
    refine qMemDep_14 ?_ H
    rw [hsum]
    have h1 := rangeLeSubgroupEquiv hd κ (j + 1)
    have h2 := subgroupEquivBound hd κ (show j + 1 + 1 ≤ d + 1 by omega)
    have h3 := addLeSubgroupEquiv hd κ d
    have h4 : d * δ ≤ d * κ := Nat.mul_le_mul_left d hδ
    have h5 : 2 * sgEquiv d κ (d + 1) ≤ powEqMul d r s l m κ := by
      have h6Aux : 0 < d * r ^ 4 := Nat.mul_pos (by omega) (by positivity)
      have h7 := Nat.mul_le_mul_right (sm26 m * (l + s + 1) + sgEquiv d κ (d + 1)) h6Aux
      unfold powEqMul
      nlinarith
    have hN : d * δ + d * ∑ k ∈ Finset.range (j + 1), sgEquiv d κ (k + 1) ≤ powEqMul d r s l m κ := by nlinarith
    have hR : ((d * δ + d * ∑ k ∈ Finset.range (j + 1), sgEquiv d κ (k + 1) : ℕ) : ℝ) ≤ (powEqMul d r s l m κ : ℝ) := by
      exact_mod_cast hN
    push_cast at hR
    linarith
  · have hM : 0 ≤ max (τ LtA.a) (max (τ LtA.b) (τ LtA.c)) := (hτ _).trans (le_max_left _ _)
    have H := univMembership_11 (p := p) (K := APF.ResGeo.PFC p) (d := d) (r := r) (m := m) (fun x => τ x.1)
      (M := max (τ LtA.a) (max (τ LtA.b) (τ LtA.c))) (E := ((d : ℝ) - 1) * τ LtA.c + τ LtA.m) κ h hh
      (fun _ => le_max_left _ _) (fun _ => (le_max_right _ _).trans (le_max_right _ _))
      (fun (i : Fin d) => by simp only [univEqMul_4 hd i]; linarith) (j + 1)
    refine qMemDep_14 ?_ H
    simp only [gam]
    rw [hsum]
    have h1 : (d : ℝ) * δ * max (τ LtA.a) (max (τ LtA.b) (τ LtA.c)) ≤ d * κ * max (τ LtA.a) (max (τ LtA.b) (τ LtA.c)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hδ) (Nat.cast_nonneg d)) hM
    linarith
end Arithmetic.A
end
end

section -- P.M82742
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
section alg
variable {K : Type} [Field K] {d r : ℕ}
/-- 根据条件分段定义 singleEqFactorial。 -/ def singleEqFactorial (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) (i : Fin d) : MvPolynomial (LtA r × Fin d) K :=
  if j ≤ (i : ℕ) then mvPolyAux_63 K d r h i else mvPolyAux_82 K d r κ δ i
/-- 利用外延性证明连乘积的等式。 -/ theorem mvPolyEqProd_8 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) :
    mvPolyAux_43 K d r h κ δ j = ∏ i, singleEqFactorial (r := r) h κ δ j i := by
  unfold mvPolyAux_43 singleEqFactorial
  rw [Finset.prod_ite]
  congr 2
  ext i
  simp [not_le]
/-- 分情况证明连乘积的归属条件。 -/ theorem mvPolyEq_558 (h : MvPolynomial (Fin 2) K) (κ δ : ℕ) {j : ℕ} (hj : j < d) :
    mvPolyAux_43 K d r h κ δ j = mvPolyAux_63 K d r h ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, singleEqFactorial (r := r) h κ δ j i ∧
    mvPolyAux_43 K d r h κ δ (j + 1) = mvPolyAux_82 K d r κ δ ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, singleEqFactorial (r := r) h κ δ j i := by
  constructor
  · rw [mvPolyEqProd_8, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    simp [singleEqFactorial]
  · rw [mvPolyEqProd_8, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    · simp [singleEqFactorial]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have hNeA : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [singleEqFactorial]
      by_cases h1 : j ≤ (i : ℕ)
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]
/-- 以 s.card 为上界。 -/ theorem mvPolyLeCard_10 (s : Finset (Fin d)) (y : LtA r) :
    (∏ i ∈ s, (X (y, i) : MvPolynomial (LtA r × Fin d) K)).totalDegree ≤ s.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [totalDegree_X]
/-- 改写后证明 (mvPolyAux_63 K d r h i).totalDegree ≤ δ。 -/ theorem mvPolyBound_40 (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hh : h.IsHomogeneous δ) (i : Fin d) :
    (mvPolyAux_63 K d r h i).totalDegree ≤ δ := by
  have H : (mvPolyAux_63 K d r h i).IsHomogeneous (1 * δ) := by
    unfold mvPolyAux_63
    rw [aeval_def]
    refine hh.eval₂ _ _ (fun c => isHomogeneous_C _ c) (fun k => ?_)
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  rw [one_mul] at H
  exact H.totalDegree_le
/-- 给出 (mvPolyAux_82 K d r κ δ i).totalDegree 的上界。 -/ theorem mvPolyLeAdd_26 (κ δ : ℕ) (i : Fin d) :
    (mvPolyAux_82 K d r κ δ i).totalDegree ≤ δ + subgroupEquivMvPoly d κ i + subgroupEquivMvPoly d κ i * d := by
  unfold mvPolyAux_82
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((mvPolyLeCard_10 _ _).trans ?_))
    exact (Finset.card_le_univ _).trans (by simp)
end alg
/-- 逐步推得左端元素属于 smDep p dep K 1 (N : ℝ)。 -/ theorem grpOverMemDep {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {N : ℕ} (hf : f.totalDegree ≤ N) : grpOver p dep K f ∈ smDep p dep K 1 (N : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine depIffSupp.2 fun b hb => ?_
  rw [depIffSupp2.1 (grpDep (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)
/-- 以 powEqMul d r s l m κ / 2 为上界。 -/ theorem subgroupEquivBound_4 {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : 2 ≤ r) (s l m κ : ℕ) {j : ℕ} (hj : j < d) :
    d * (κ + (d + 1) * sgEquiv d κ j) + sgEquiv d κ (j + 1) * d + 3 * sgEquiv d κ (j + 1) + κ ≤ powEqMul d r s l m κ / 2 := by
  have hG : sgEquiv d κ (j + 1) = 8 * d * sgEquiv d κ j := by unfold sgEquiv; ring
  have hgeAux := addLeSubgroupEquiv hd κ j
  have hmono := subgroupEquivBound hd κ (show j + 1 ≤ d + 1 by omega)
  have h1r : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hkA : 50 * d * sgEquiv d κ (d + 1) ≤ powEqMul d r s l m κ / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have e1 := Nat.mul_le_mul_right (sgEquiv d κ (d + 1)) (Nat.mul_le_mul_left (100 * d) h1r)
    have e2 : 100 * d * r ^ 4 * sgEquiv d κ (d + 1) ≤ powEqMul d r s l m κ := by
      unfold powEqMul
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    calc 50 * d * sgEquiv d κ (d + 1) * 2 = 100 * d * 1 * sgEquiv d κ (d + 1) := by ring
      _ ≤ _ := e1.trans e2
  have ha : (d + 1) * sgEquiv d κ j ≤ sgEquiv d κ (j + 1) := by
    rw [hG]; exact Nat.mul_le_mul_right _ (by omega)
  have hb := Nat.mul_le_mul_left d ha
  have hc : sgEquiv d κ (j + 1) ≤ d * sgEquiv d κ (j + 1) := Nat.le_mul_of_pos_left _ hd
  have hDLeCard := Nat.mul_le_mul_left (50 * d) hmono
  nlinarith
/-- 分情况证明条件 PrimeMvPolyCond_41。 -/ theorem subfieldSubgroupEquiv : PrimeMvPolyCond_41 := by
  intro arithmeticAllDegreesForm depAux_139 hL0Aux s l m κ d r k hd hr hl hk p _ hkp h δ listHeightLog hh hδ j hj
  have hB := subgroupEquivBound_4 hd hr s l m κ hj
  obtain ⟨Q₁, Q₂, Q₃, Q₄, h1, h2, h3, h4, hE⟩ :=
    hL0Aux (APF.ResGeo.PFC p) d r h δ (sgEquiv d κ (j + 1)) ⟨j, hj⟩ listHeightLog hh
  obtain ⟨subfieldAux_128, hAddEqPow_3⟩ := mvPolyEq_558 (K := APF.ResGeo.PFC p) (r := r) h κ δ hj
  set i0 : Fin d := ⟨j, hj⟩ with hi0Aux
  set G := sgEquiv d κ (j + 1) with hGdef
  set R := ∏ i ∈ Finset.univ.erase i0, singleEqFactorial (K := APF.ResGeo.PFC p) (r := r) h κ δ j i with hR
  set C' := (∏ i' ∈ Finset.univ.erase i0, (X (LtA.c, i') : MvPolynomial (LtA r × Fin d) (APF.ResGeo.PFC p))) ^ G with hC'
  have hmi : mvPolyAux_82 (APF.ResGeo.PFC p) d r κ δ i0 = X (LtA.c, i0) ^ δ * X (LtA.m, i0) ^ G * C' := rfl
  have rangeConst : (X (LtA.c, i0) : MvPolynomial (LtA r × Fin d) (APF.ResGeo.PFC p)) ^ G * C' = (∏ i, X (LtA.c, i)) ^ G := by
    rw [hC', ← mul_pow]
    exact congrArg (· ^ G) (Finset.mul_prod_erase Finset.univ
      (fun i => (X (LtA.c, i) : MvPolynomial (LtA r × Fin d) (APF.ResGeo.PFC p))) (Finset.mem_univ i0))
  have key : mvPolyAux_43 (APF.ResGeo.PFC p) d r h κ δ (j + 1) = mvPolyAux_43 (APF.ResGeo.PFC p) d r h κ δ j * (C' * Q₁) + (∏ i, X (LtA.c, i)) ^ G * (R * Q₂) +
      mvPolyAux_297 (APF.ResGeo.PFC p) d r 4 i0 * (R * C' * Q₃) + mvPolyAux_297 (APF.ResGeo.PFC p) d r 5 i0 * (R * C' * Q₄) := by
    rw [hAddEqPow_3, subfieldAux_128, hmi, hE, ← rangeConst]; ring
  have hk1Aux : 1 ≤ k := by
    have := (powLeAdd_13 s l m κ hd hr).2.1
    omega
  have hrel : ∀ t : Fin 7, grpOver p (arithmeticAux_59 d r m) _ (mvPolyAux_297 (APF.ResGeo.PFC p) d r t i0) ∈ submodAux_128 p (APF.ResGeo.PFC p) d r m k := by
    intro t
    have a1 := arithmeticAllDegreesForm p r m k t hk1Aux
    obtain ⟨b1A, b2A, -⟩ := depAux_139 p d r m k i0
    have a2 := b1A (Submodule.mem_map_of_mem a1)
    rw [AlgHom.toLinearMap_apply, b2A] at a2
    exact a2
  have hTopEq_6 : ∀ i : Fin d, (singleEqFactorial (K := APF.ResGeo.PFC p) (r := r) h κ δ j i).totalDegree ≤ κ + (d + 1) * sgEquiv d κ j := by
    intro i
    unfold singleEqFactorial
    split_ifs with hji
    · exact (mvPolyBound_40 h hh i).trans (by omega)
    · refine (mvPolyLeAdd_26 κ δ i).trans ?_
      have : subgroupEquivMvPoly d κ i ≤ sgEquiv d κ j := subgroupEquivBound hd κ (by omega)
      have := Nat.mul_le_mul_right d this
      unfold subgroupEquivMvPoly at *
      nlinarith
  have hInsertNotMem : R.totalDegree ≤ d * (κ + (d + 1) * sgEquiv d κ j) := by
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hTopEq_6 i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have carrierAux_16 : C'.totalDegree ≤ G * d := by
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((mvPolyLeCard_10 _ _).trans ?_))
    exact (Finset.card_le_univ _).trans (by simp)
  have h0 : ∀ l : LtA r × Fin d, 1 ≤ arithmeticAux_59 d r m l := fun _ => Nat.succ_pos m
  have hD : ∀ y : MvPolynomial (LtA r × Fin d) (APF.ResGeo.PFC p), y.totalDegree ≤ powEqMul d r s l m κ / 2 →
      grpOver p (arithmeticAux_59 d r m) _ y ∈ smDep p (arithmeticAux_59 d r m) _ 1 ((powEqMul d r s l m κ / 2 : ℕ) : ℝ) := fun y hy => grpOverMemDep h0 y hy
  rw [key, map_add, map_add, map_add]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> rw [map_mul] <;> refine Submodule.mul_mem_mul ?_ (hD _ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · exact (totalDegree_mul _ _).trans (by omega)
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow, map_prod]
    exact Submodule.mem_span_singleton_self _
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 4))
  · have e1 := totalDegree_mul (R * C') Q₃
    have e2 := totalDegree_mul R C'
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 5))
  · have e1 := totalDegree_mul (R * C') Q₄
    have e2 := totalDegree_mul R C'
    omega
end Arithmetic.A
end
end

section -- P.M14841
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : Pt p κ (psIdl K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → psIdl K fun _ : ι => n}
/-- 给出 smDep p (fun _ : ι => n) K ω a 的上界。 -/ theorem submodDepBound_4 {ω : ι → ℝ} {a b : ℝ} (h : a ≤ b) :
    smDep p (fun _ : ι => n) K ω a ≤ smDep p (fun _ : ι => n) K ω b := by
  intro Q hQ
  exact depIffSupp.2 fun x hx => (depIffSupp.1 hQ x hx).trans h
/-- 以 smDep p (fun _ : ι => n) K ω (a + b) 为上界。 -/ theorem mulLeAdd_48 {ω : ι → ℝ} {a b : ℝ} :
    smDep p (fun _ : ι => n) K ω a * smDep p (fun _ : ι => n) K ω b ≤ smDep p (fun _ : ι => n) K ω (a + b) := Submodule.mul_le.2 fun _ hQ _ hR => mulDep hQ hR
/-- 证明 M * N ≤ P * Q。 -/ theorem mulBoundAux_241 {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A} (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q := Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)
/-- 改写后证明左端元素属于 Arithmetic.null p K n k rr τ γ U (j + 1)。 -/ theorem xMemArith_3 {j : ℕ} {x : psIdl K fun _ : ι => n} (h1 : x ∈ smDep p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ smDep p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U j) * smDep p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)
/-- 用归纳法证明左端元素属于 Arithmetic.null p K n k rr τ γ U (d + 1)。 -/
theorem arithmeticMembership {d kkA : ℕ} (F : ℕ → psIdl K fun _ : ι => n) (hd : 1 ≤ d) (hk : 2 * kkA ≤ k)
    (h0 : F 0 ∈ (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) * smDep p (fun _ : ι => n) K 1 (kkA : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Submodule.span K {F j}) * smDep p (fun _ : ι => n) K 1 (kkA : ℝ))
    (hdegAux : ∀ j, 1 ≤ j → j ≤ d → F j ∈ smDep p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ smDep p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ Arithmetic.null p K n k rr τ γ U (d + 1) := by
  have hkkImpl : (kkA : ℝ) ≤ k := by exact_mod_cast (by omega : kkA ≤ k)
  have h2 : (kkA : ℝ) + kkA ≤ k := by exact_mod_cast (by omega : kkA + kkA ≤ k)
  have hD : smDep p (fun _ : ι => n) K 1 (kkA : ℝ) ≤ smDep p (fun _ : ι => n) K 1 (k : ℝ) := submodDepBound_4 hkkImpl
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hjd
      obtain ⟨hd1Aux, hd2Impl⟩ := hdegAux (j + 1) (by omega) hjd
      refine xMemArith_3 hd1Aux hd2Impl fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤ Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : sm15 p K n k rr ≤ Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) := le_sup_right.trans le_sup_left
      have hC : Arithmetic.null p K n k rr τ γ U (j + 1) ≤ Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * smDep p (fun _ : ι => n) K 1 (kkA : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1)) * smDep p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤ (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) * smDep p (fun _ : ι => n) K 1 (kkA : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * smDep p (fun _ : ι => n) K 1 (kkA : ℝ)
              ≤ (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) * smDep p (fun _ : ι => n) K 1 (kkA : ℝ) *
                  smDep p (fun _ : ι => n) K 1 (kkA : ℝ) := mulBoundAux_241 hs0 le_rfl
            _ = (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) * (smDep p (fun _ : ι => n) K 1 (kkA : ℝ) *
                  smDep p (fun _ : ι => n) K 1 (kkA : ℝ)) := mul_assoc _ _ _
            _ ≤ _ := mulBoundAux_241 (sup_le hC hB) (mulLeAdd_48.trans (submodDepBound_4 h2))
        · have hs1 : Submodule.span K {F j} ≤ Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact mulBoundAux_241 hs1 hD
      have hallAux : (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Submodule.span K {F j}) * smDep p (fun _ : ι => n) K 1 (kkA : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1)) * smDep p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (mulBoundAux_241 hA hD) (mulBoundAux_241 hB hD)) hF
      exact hallAux (hs j (by omega) f)
  exact key d hd le_rfl
end
/-- 由 p 推出 PrimeSubfieldCond_28。 -/ theorem subfieldGrpOver : PrimeSubfieldCond_28 := by
  intro p _ d r m k kkA τ γ g F hd hk h0 hs hdegAux
  exact arithmeticMembership (rr := aevalAevalEq_8 p (APF.ResGeo.PFC p) d r m) (τ := fun x => τ x.1) (γ := γ)
    (U := fun j (_ : Unit) => (∏ i, grpOver p (arithmeticAux_59 d r m) (APF.ResGeo.PFC p) (X (mvPIffVal r j, i))) ^ g j)
    F hd hk h0 (fun j hj _ => hs j hj) hdegAux
end Arithmetic.A
end
end

section -- P.M35531
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
/-- 证明 Q ∈ smDep p dep K ω γ'。 -/ theorem qMemDep_6 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ}
    {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω γ) (h : γ ≤ γ') : Q ∈ smDep p dep K ω γ' := fun _ ha => le_trans (hQ ha) h
/-- 借助整数运算证明条件 CardPrimeCond。 -/
theorem hcertSubfield (dep135 : SubmodUnivCond_2) (hR : PrimeCharPCond_15) (depAux_139 : PrimeSubmodCond_2) (depAux_134 : PrimeSubfieldCond_19) (depAux_136 : PrimeSubfieldCond_24)
    (hS1 : PrResolution) (hL0Aux : MvPolyIsHomogCond_16) (hSt : PrimeMvPolyCond_41) (lKCond : PrimeMvPolyCond_48) (pderiv11 : PrimeSubfieldCond_28) (hOrderOfEqP : MvPolyMvPolyCond) : CardPrimeCond := by
  intro s l m κ d r k hC hd hr hl hk p _ hp τ hτ
  obtain ⟨h1, h2, -⟩ := dep135 s l m κ d r hd hr
  obtain ⟨h, δ, h0, hh, hδ, hcert⟩ := hC p (APF.ResGeo.PFC p) (r ^ 2) (by omega) (by omega)
  refine ⟨univErase_4 d κ δ, arithmeticAux_115 d κ, ?_⟩
  rw [← hOrderOfEqP (APF.ResGeo.PFC p) d r κ δ h]
  exact pderiv11 p d r m k (powEqMul d r s l m κ / 2) τ (gam d r s l m κ τ) (germFilter d s l m κ)
    (fun j => grpOver p (arithmeticAux_59 d r m) _ (mvPolyAux_43 (APF.ResGeo.PFC p) d r h κ δ j)) hd (by omega)
    (hS1 dep135 hR depAux_139 depAux_134 depAux_136 s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ hcert τ hτ)
    (fun j hj => hSt hR depAux_139 hL0Aux s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ j hj)
    (fun j hj1 hj2 => ⟨qMemDep_6 (lKCond s l m κ d r hd hr p h δ hh hδ τ hτ j hj1 hj2).1 (by exact_mod_cast hk),
      (lKCond s l m κ d r hd hr p h δ hh hδ τ hτ j hj1 hj2).2⟩)
end Arithmetic.A
end
end

section -- P.M64894
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
/-- 分情况证明和式的归属条件。 -/ theorem univEq_48 {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (f : ι → M) (g : ι → ℕ) : ∏ i, (∏ j ∈ Finset.univ.erase i, f j) ^ g i = ∏ j, f j ^ (∑ i ∈ Finset.univ.erase j, g i) := by
  simp_rw [← Finset.prod_pow]
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  have e : ∀ a : ι, Finset.univ.erase a = Finset.univ.filter (fun b => b ≠ a) := fun a => by
    ext b; simp
  simp_rw [e, Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]
/-- 借助整数运算证明条件 MvPolyMvPolyCond。 -/ theorem univFilter_28 : MvPolyMvPolyCond := by
  intro K _ d r κ δ h
  have h0 : Finset.univ.filter (fun i : Fin d => d ≤ (i : ℕ)) = ∅ := Finset.filter_false_of_mem fun i _ => by have := i.isLt; omega
  have h1 : Finset.univ.filter (fun i : Fin d => (i : ℕ) < d) = Finset.univ := Finset.filter_true_of_mem fun i _ => i.isLt
  unfold mvPolyAux_43
  rw [h0, h1, Finset.prod_empty, one_mul]
  unfold mvPolyAux_82 univErase_4 arithmeticAux_115
  simp_rw [Finset.prod_mul_distrib, pow_add, Finset.prod_mul_distrib]
  rw [univEq_48 (fun i => (X (LtA.c, i) : MvPolynomial (LtA r × Fin d) K)) (subgroupEquivMvPoly d κ)]
  ring
end Arithmetic.A
end
end

section -- P.M57411
namespace Arithmetic.A
open Arithmetic.modularCard
/-- 借助整数运算证明条件 SubmodUnivCond_2。 -/ theorem submodSubgroupEquiv : SubmodUnivCond_2 := by
  intro s l m κ d r hd hr
  obtain ⟨X, hX⟩ : ∃ X, X = sm26 m * (l + s + 1) + sgEquiv d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = d * r ^ 4 := ⟨_, rfl⟩
  have hA : powEqMul d r s l m κ = 100 * (Q * X) := by rw [powEqMul, hX, hQ]; ring
  have hK : submodUniv_3 r s l m = 36 * (r ^ 4 * (sm26 m * (l + s))) := by rw [submodUniv_3]; ring
  have hG : κ + 1 ≤ sgEquiv d κ (d + 1) := by
    rw [sgEquiv]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hGX : sgEquiv d κ (d + 1) ≤ X := by rw [hX]; exact Nat.le_add_left _ _
  have hX1 : 1 ≤ X := by omega
  have hr2Aux : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by omega)
  have zModCastHom_3 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have matrixAux_965 : r ^ 4 ≤ Q := by rw [hQ]; exact Nat.le_mul_of_pos_left _ hd
  have hQLeX : Q ≤ Q * X := Nat.le_mul_of_pos_right _ hX1
  have hCoeffEqConstantCoeff : X ≤ Q * X := Nat.le_mul_of_pos_left _ (by omega)
  have hY : sm26 m * (l + s) ≤ X := by
    rw [hX]
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
  have hKQ : r ^ 4 * (sm26 m * (l + s)) ≤ Q * X := le_trans (Nat.mul_le_mul_left _ hY) (Nat.mul_le_mul_right _ matrixAux_965)
  rw [hA, hK]
  refine ⟨?_, ?_, ?_⟩ <;> omega
end Arithmetic.A
end

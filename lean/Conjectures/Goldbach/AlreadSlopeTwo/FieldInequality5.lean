import Conjectures.Goldbach.AlreadSlopeTwo.WittVectorReduction
import Conjectures.Goldbach.AlreadSlopeTwo.FieldInequality3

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

/-! 通过整基把数域上的线性作用写成有理矩阵，比较限制标量前后的秩与大小。 在超乘积的商空间上比较代表元，检查标量作用能否下降到商。 以域的次数和理想的包含关系比较矩阵及饱和格的界。 -/

section -- P.M99236
open scoped ENNReal
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
section Regular
variable {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n] [DecidableEq ι]
/-- 分情况证明矩阵的等式。 -/ private theorem matrixEq_207 (b : Basis n R S) (c : S) :
    funcGtCardEq b (c • (1 : Matrix ι ι S)) = Matrix.of fun k i => if k.1 = i.1 then Algebra.leftMulMatrix b c k.2 i.2 else 0 := by
  ext k i
  by_cases h : k.1 = i.1 <;> simp [funcGtCardEq, h, Matrix.one_apply]
/-- 分情况证明矩阵的等式。 -/ private theorem matrixEq_651 [Fintype ι] (b : Basis n R S) (c c' : S) :
    funcGtCardEq b (c • (1 : Matrix ι ι S)) * funcGtCardEq b (c' • (1 : Matrix ι ι S)) = funcGtCardEq b ((c * c') • (1 : Matrix ι ι S)) := by
  rw [matrixEq_207, matrixEq_207, matrixEq_207, map_mul]
  ext k i
  by_cases h : k.1 = i.1 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, Finset.sum_ite_eq', h]
/-- 分情况证明左端表达式等于 r • (1 : Matrix (ι × n) (ι × n) R)。 -/ private theorem algebraMapEqMatrix [Fintype ι] (b : Basis n R S) (r : R) :
    funcGtCardEq b (algebraMap R S r • (1 : Matrix ι ι S)) = r • (1 : Matrix (ι × n) (ι × n) R) := by
  rw [matrixEq_207, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  ext k i
  by_cases h : k.1 = i.1 <;> by_cases h' : k.2 = i.2 <;> simp [Matrix.one_apply, h, h', Prod.ext_iff]
end Regular
section Cast
variable {𝔽 n ι κ : Type} [Field 𝔽] [NumberField 𝔽] [Fintype n]
/-- 改写后证明 b.repr (y : 𝔽) k = (ω.repr y k : ℚ)。 -/ private theorem reprEq_3 (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽) (k : n) :
    b.repr (y : 𝔽) k = (ω.repr y k : ℚ) := by
  have e : (y : 𝔽) = ∑ j, (ω.repr y j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]
/-- 求出 matZ ℚ (funcGtCardEq ω t) 的等价表达式。 -/ private theorem matrixEq_607 [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j)
    (t : Matrix κ ι (𝓞 𝔽)) : matZ ℚ (funcGtCardEq ω t) = funcGtCardEq b (mvPolyFractionRing t) := by
  ext k i
  simp only [matZ, funcGtCardEq, mvPolyFractionRing, Matrix.map_apply, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  rw [← map_mul, reprEq_3 ω b hb]
end Cast
/-- 分情况证明左端表达式等于 (c : 𝔽) • (1 : Matrix ι ι 𝔽)。 -/ private theorem matrixEq_269 {𝔽 ι : Type} [Field 𝔽] [DecidableEq ι] (c : 𝓞 𝔽) :
    mvPolyFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽))) = (c : 𝔽) • (1 : Matrix ι ι 𝔽) := by
  ext k i
  by_cases h : k = i <;> simp [mvPolyFractionRing, h]
/-- 求出 matZ ℚ (q • (1 : Matrix ι ι ℤ)) 的等价表达式。 -/ private theorem matrixEq_165 {ι : Type} [DecidableEq ι] (q : ℤ) :
    matZ ℚ (q • (1 : Matrix ι ι ℤ)) = (q : ℚ) • (1 : Matrix ι ι ℚ) := by
  ext k i
  by_cases h : k = i <;>
    simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, h, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, Int.cast_zero]
section Index
variable {A : AGG} {κ : Type} [Fintype κ] [DecidableEq κ] (ℓ : Nat.Primes)
/-- 求出 A.realize ℓ S 的等价表达式。 -/ private theorem grpOverEq_26 {q : ℤ} (hq : q ≠ 0) (S : A.M.Sub κ) :
    A.realize ℓ S = (A.pl ℓ).T.o.pow κ ⊓ (A.realize ℓ S).comap (q • (1 : Matrix κ κ ℤ)) := by
  have h := A.realize_inf_comap ℓ (q • (1 : Matrix κ κ ℤ)) ⊤ S
  rwa [matrixEq_165, SMS.Sub.comapSm6 (Int.cast_ne_zero.2 hq).isUnit, SMS.Sub.comapIffVal4, top_inf_eq, APF.AGG.subE2] at h
/-- 求出 A.localReal ℓ t S 的等价表达式。 -/ private theorem relEq_83 {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1) (S : A.M.Sub κ)
    (ht : S.map (matZ ℚ t) = S) (hs : S.map (matZ ℚ s) = S) : A.localReal ℓ t S = (A.pl ℓ).T.rel (A.realize ℓ S) (((A.pl ℓ).T.o.pow κ).map t) := by
  have algebraicClosureAux_18 : (A.realize ℓ S).map t ≤ A.realize ℓ S := (A.map_realize_le ℓ t S).trans_eq (by rw [ht])
  have hXs : (A.realize ℓ S).map s ≤ A.realize ℓ S := (A.map_realize_le ℓ s S).trans_eq (by rw [hs])
  have hPrimrecSuccEqZero_3 : A.realize ℓ S ≤ (A.pl ℓ).T.o.pow κ := ((A.isPurerank ℓ S).1).2.1
  have range117 : (A.realize ℓ S).map t = A.realize ℓ S ⊓ ((A.pl ℓ).T.o.pow κ).map t := by
    refine le_antisymm (le_inf algebraicClosureAux_18 (SMS.Sub.monoE t hPrimrecSuccEqZero_3)) ?_
    have hc : (A.realize ℓ S).comap t ≤ (A.realize ℓ S).comap (q • (1 : Matrix κ κ ℤ)) := by
      rw [← hst, ← SMS.Sub.comapEqV]
      exact SMS.Sub.monotoneSetoid t (SMS.Sub.comapSmIff.1 hXs)
    have hinAux : (A.pl ℓ).T.o.pow κ ⊓ (A.realize ℓ S).comap t ≤ A.realize ℓ S := (inf_le_inf_left _ hc).trans (grpOverEq_26 ℓ hq S).ge
    rw [inf_comm, ← SMS.Sub.comapSm2]
    exact SMS.Sub.monoE t hinAux
  rw [APF.AGG.localReal, ht]
  refine RelEdist.rel3 (A.pl ℓ).T.toMSys ?_
  rw [inf_eq_right.2 algebraicClosureAux_18, range117]
/-- 求出 A.localReal ℓ s S + A.localReal ℓ t S 的等价表达式。 -/ private theorem addEqENNReal {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1)
    (htsAux : t * s = q • 1) (S : A.M.Sub κ) (ht : S.map (matZ ℚ t) = S) : A.localReal ℓ s S + A.localReal ℓ t S = ENNReal.ofReal (padicValInt ℓ q * FMS.rank S) := by
  have hkerAux : SMS.Sub.comap (matZ ℚ s) (⊥ : A.M.Sub κ) = ⊥ := by
    refine le_antisymm ?_ bot_le
    calc SMS.Sub.comap (matZ ℚ s) ⊥ ≤ SMS.Sub.comap (matZ ℚ s) (SMS.Sub.comap (matZ ℚ t) ⊥) := SMS.Sub.monotoneSetoid _ bot_le
      _ = SMS.Sub.comap (matZ ℚ (t * s)) ⊥ := by
          rw [SMS.Sub.comapEqV]
          congr 1
          ext i j
          simp [matZ, Matrix.mul_apply]
      _ = ⊥ := by
        rw [htsAux, matrixEq_165, SMS.Sub.comapSm6 (Int.cast_ne_zero.2 hq).isUnit, SMS.Sub.comapIffVal4]
  have h := APF.AGG.relEqEvalNe ℓ s t S
  have himgAux : APF.AGG.ratIm t S = S := ht
  have honeA : A.localReal ℓ (1 : Matrix κ κ ℤ) S = 0 := APF.AGG.localImInverse ℓ (Matrix.mul_one 1) S
  have himg1 : APF.AGG.ratIm (1 : Matrix κ κ ℤ) S = S := by
    show S.map (matZ ℚ 1) = S
    rw [matZ, Matrix.map_one _ Int.cast_zero Int.cast_one, SMS.Sub.matEqS]
  have hk : APF.AGG.restrictedKernel s S = ⊥ := by
    show S ⊓ _ = ⊥
    rw [hkerAux, inf_bot_eq]
  rw [himgAux, hk, APF.AGG.subEqBot, (A.pl ℓ).T.rel_eq_zero_of_le bot_le, add_zero, hst, APF.AGG.localzsmul ℓ hq, honeA, zero_add, himg1] at h
  exact h.symm
end Index
section Lipschitz
variable {L : Type} [Lattice L] [RLat L]
/-- 逐步推得 |F x - F y| ≤ c * RLat.rkDist x y。 -/ private theorem subLeMul_7 {F G : L → ℝ} {c : ℝ} (hF : Monotone F) (hG : Monotone G)
    (hsum : ∀ x, F x + G x = c * val x) (x y : L) : |F x - F y| ≤ c * RLat.rkDist x y := by
  have key : ∀ u w : L, u ≤ w → F w - F u ≤ c * (val w - val u) := fun u w h => by
    have := hG h
    have hu := hsum u
    have hw := hsum w
    linarith
  have h₁ : F x - F y ≤ c * RLat.rkDist x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_left : x ≤ x ⊔ y)
    have := hF (inf_le_right : x ⊓ y ≤ y)
    rw [RLat.rkDist]
    linarith
  have h₂ : F y - F x ≤ c * RLat.rkDist x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_right : y ≤ x ⊔ y)
    have := hF (inf_le_left : x ⊓ y ≤ x)
    rw [RLat.rkDist]
    linarith
  exact abs_sub_le_iff.2 ⟨h₁, h₂⟩
/-- 用多项式估计证明 F x = v * val x。 -/ private theorem leLePosLeAddEq {F : L → ℝ} {c v : ℝ} (hc : 0 ≤ c) (hvAux : 0 ≤ v)
    (hlip : ∀ x y, |F x - F y| ≤ c * RLat.rkDist x y) (P : L → Prop) (hP : ∀ y, P y → F y = v * val y)
    (hd : ∀ x, ∀ ε > 0, ∃ y, P y ∧ RLat.rkDist x y < ε) (x : L) : F x = v * val x := by
  have key : ∀ ε : ℝ, 0 < ε → |F x - v * val x| ≤ 0 + ε := fun ε hε => by
    have hK : 0 < c + v + 1 := by linarith
    obtain ⟨y, hy, hxy⟩ := hd x (ε / (c + v + 1)) (div_pos hε hK)
    have h₁ := hlip x y
    have h₂ : |val y - val x| ≤ RLat.rkDist x y := (RLat.subBd y x).trans_eq (RLat.supInfCommEq y x)
    have h₃ : |F x - v * val x| ≤ |F x - F y| + v * |val y - val x| := by
      have e : F x - v * val x = (F x - F y) + v * (val y - val x) := by rw [hP y hy]; ring
      rw [e]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hvAux])
    have h₄ : (c + v + 1) * (ε / (c + v + 1)) = ε := mul_div_cancel₀ _ hK.ne'
    have h₅ := RLat.valNonneg8 x y
    nlinarith [mul_le_mul_of_nonneg_left h₂ hvAux]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add key))
end Lipschitz
/-- 改写后证明条件 ArithAllDegreesFormCond_43。 -/ theorem normNatAbs : ArithAllDegreesFormCond_43 := by
  intro unifEqRoot hw A 𝔽 _ _ ω E ℓ ι _ _ S a _ ha
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ) with circleMapAux_6
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [circleMapAux_6] using hN
  have hdvd : a ∣ (q : 𝓞 𝔽) := by
    have h := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton] at h
    simpa [circleMapAux_6] using h
  obtain ⟨a', ha'⟩ := hdvd
  have hSubtypeDistinct : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at ha'
    exact hq (Int.cast_eq_zero.1 ha')
  have hvAux : padicValInt ℓ q = padicValInt ℓ (Algebra.norm ℤ a) := by simp [circleMapAux_6, padicValInt, Int.natAbs_abs]
  set t := funcGtCardEq ω (a • (1 : Matrix ι ι (𝓞 𝔽))) with adicAbvAddLeMax_2
  set s := funcGtCardEq ω (a' • (1 : Matrix ι ι (𝓞 𝔽))) with hs_defImpl
  have hqc : (q : 𝓞 𝔽) = algebraMap ℤ (𝓞 𝔽) q := (eq_intCast _ q).symm
  have hst : s * t = q • 1 := by
    rw [hs_defImpl, adicAbvAddLeMax_2, matrixEq_651, mul_comm, ← ha', hqc, algebraMapEqMatrix]
  have htsAux : t * s = q • 1 := by
    rw [hs_defImpl, adicAbvAddLeMax_2, matrixEq_651, ← ha', hqc, algebraMapEqMatrix]
  have edgeAux_6 : ∀ c : 𝓞 𝔽, c ≠ 0 → ∀ S : E.B.M.Sub ι, (E.st.e ι S).map (matZ ℚ (funcGtCardEq ω (c • (1 : Matrix ι ι (𝓞 𝔽))))) = E.st.e ι S := by
    intro c hc S
    have hc' : (c : 𝔽) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hc
    rw [matrixEq_607 ω E.b E.b_eq, matrixEq_269, ← E.st.map, SMS.Sub.smulSmulEq hc'.isUnit, SMS.Sub.matEqS]
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) = finrank ℚ 𝔽 := by simp
  have hsum : ∀ S : E.B.M.Sub ι, A.localReal ℓ s (E.st.e ι S) + A.localReal ℓ t (E.st.e ι S) = ENNReal.ofReal (padicValInt ℓ q * finrank ℚ 𝔽 * FMS.rank S) := by
    intro S
    rw [addEqENNReal ℓ hq hst htsAux _ (edgeAux_6 a ha S), E.st.logAbs, hd, mul_assoc]
  have hSubAux_3 : ∀ S : E.B.M.Sub ι, A.localReal ℓ t (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, add_top] at this
    exact ENNReal.ofReal_ne_top this.symm
  have hSubAux_2 : ∀ S : E.B.M.Sub ι, A.localReal ℓ s (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, top_add] at this
    exact ENNReal.ofReal_ne_top this.symm
  have hmono : ∀ {u : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}
      {w : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}, w * u = q • 1 → (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (matZ ℚ u) = E.st.e ι S) →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (matZ ℚ w) = E.st.e ι S) → Monotone fun S : E.B.M.Sub ι => A.localReal ℓ u (E.st.e ι S) := by
    intro u w hwu hu hw' S S' h
    simp only
    rw [relEq_83 ℓ hq hwu _ (hu S) (hw' S), relEq_83 ℓ hq hwu _ (hu S') (hw' S')]
    exact RelEdist.relBd3 _ ((A.realize ℓ).monotone (OrderHomClass.mono (E.st.e ι) h)) _
  have hHmonoEq_6 := hmono hst (edgeAux_6 a ha) (edgeAux_6 a' hSubtypeDistinct)
  have hHmonoEq_10 := hmono htsAux (edgeAux_6 a' hSubtypeDistinct) (edgeAux_6 a ha)
  set F : E.B.M.Sub ι → ℝ := fun S => (A.localReal ℓ t (E.st.e ι S)).toReal with hF
  set G : E.B.M.Sub ι → ℝ := fun S => (A.localReal ℓ s (E.st.e ι S)).toReal with hG
  have monicAux_34 : Monotone F := fun S S' h => ENNReal.toReal_mono (hSubAux_3 S') (hHmonoEq_6 h)
  have monicAux_33 : Monotone G := fun S S' h => ENNReal.toReal_mono (hSubAux_2 S') (hHmonoEq_10 h)
  have hc : 0 ≤ (padicValInt ℓ q : ℝ) * finrank ℚ 𝔽 := by positivity
  have hFG : ∀ S, F S + G S = (padicValInt ℓ q * finrank ℚ 𝔽) * val S := by
    intro S
    have h := congrArg ENNReal.toReal (hsum S)
    rw [ENNReal.toReal_add (hSubAux_2 S) (hSubAux_3 S), ENNReal.toReal_ofReal (mul_nonneg hc (FMS.valNonneg5 S))] at h
    rw [FMS.subCardEq, ← h, hF, hG]
    ring
  have hlip := subLeMul_7 monicAux_34 monicAux_33 hFG
  have injectiveWord : ∀ S', E.B.StepGen S' → F S' = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * val S' := by
    intro S' hS'
    rw [hF]
    simp only
    rw [hw A 𝔽 ω E ℓ ι S' a hS' ha, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FMS.valNonneg5 S')), FMS.subCardEq]
  have key := leLePosLeAddEq hc (Nat.cast_nonneg _) hlip _ injectiveWord (fun S ε hε => (unifEqRoot A 𝔽 ω E).2.2 ι S ε hε) S
  rw [← ENNReal.ofReal_toReal (hSubAux_3 S)]
  change ENNReal.ofReal (F S) = _
  rw [key, FMS.subCardEq]
end Arithmetic.AllDegreesForm
end

section -- P.M50576
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
open scoped TensorProduct
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 改写后证明结构映射的等式。 -/ private lemma algebraMapEqN {I : Ideal ℤ} {X : Type*} [Ring X] [Algebra (ℤ ⧸ I) X] (n : ℤ) :
    algebraMap (ℤ ⧸ I) X (Ideal.Quotient.mk I n) = n := by
  rw [← RingHom.comp_apply, RingHom.ext_int ((algebraMap (ℤ ⧸ I) X).comp (Ideal.Quotient.mk I)) (Int.castRingHom X)]
  rfl
/-- 利用外延性证明特征多项式的等式。 -/ private lemma linearMapEq_26 (I : Ideal ℤ) (S : Type*) [CommRing S] [Module.Free ℤ S]
    [Module.Finite ℤ S] [Module.Free (ℤ ⧸ I) (S ⧸ I.map (algebraMap ℤ S))]
    [Module.Finite (ℤ ⧸ I) (S ⧸ I.map (algebraMap ℤ S))] (θ : S) : (LinearMap.mul ℤ S θ).charpoly.map (Int.castRingHom (ℤ ⧸ I)) =
      (LinearMap.mul (ℤ ⧸ I) (S ⧸ I.map (algebraMap ℤ S)) (Ideal.Quotient.mk _ θ)).charpoly := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I
  rw [← algebraMap_int_eq, ← LinearMap.charpoly_baseChange, ← e.symm.toLinearEquiv.charpoly_conj]
  congr 1
  refine LinearMap.ext fun x => ?_
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : e (Ideal.Quotient.mk _ s) = (1 : ℤ ⧸ I) ⊗ₜ[ℤ] s := rfl
  have h2 : e.symm ((1 : ℤ ⧸ I) ⊗ₜ[ℤ] (θ * s)) = Ideal.Quotient.mk _ (θ * s) := e.symm_apply_eq.mpr rfl
  rw [LinearEquiv.conj_apply_apply]
  erw [h1, LinearMap.baseChange_tmul, LinearMap.mul_apply', h2]
  rw [LinearMap.mul_apply', map_mul]
/-- 用反证法证明特征多项式的不等关系。 -/ theorem linearMapNeZero (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* AlgClosZMod P) (J : Ideal (𝓞 𝔽)) (θ : 𝓞 𝔽)
    (hJA : Ideal.span {((P : ℕ) : 𝓞 𝔽)} = RingHom.ker ψ * J) (hRingHomBound : ¬ J ≤ RingHom.ker ψ) (hθ : θ ∈ J) (hValueNeZero_46 : ψ θ ≠ 0)
    (hgen : ∀ x, ∃ q : ℤ[X], ψ x = ψ (aeval θ q)) : ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (AlgClosZMod P))).IsRoot (ψ θ) ∧
      ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (AlgClosZMod P))).derivative.eval (ψ θ) ≠ 0 := by
  classical
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set I : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hI
  have : I.IsMaximal := Int.ideal_span_isMaximal_of_prime P
  let : Field (ℤ ⧸ I) := Ideal.Quotient.field I
  have : Finite (ℤ ⧸ I) := Finite.of_equiv _ (Int.quotientSpanNatEquivZMod P).symm.toEquiv
  set 𝔭 := RingHom.ker ψ with hWeightedHomogComponent
  have hmem : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 * J := by
    rw [← hJA]
    exact Ideal.mem_span_singleton_self _
  have hIdealEq_26 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := (Ideal.mul_le_left (I := 𝔭) (J := J)) hmem
  have hP0 : ((P : ℕ) : 𝓞 𝔽) ≠ 0 := fun h => by
    have h' := congrArg (algebraMap (𝓞 𝔽) 𝔽) h
    rw [map_natCast, map_zero] at h'
    exact P.2.ne_zero (Nat.cast_eq_zero.mp h')
  have hIsMaximalEqBy : 𝔭.IsMaximal := by
    refine Ideal.IsPrime.isMaximal (RingHom.ker_isPrime ψ) fun h => hP0 ?_
    rwa [h, Ideal.mem_bot] at hIdealEq_26
  have hsup : 𝔭 ⊔ J = ⊤ := by
    by_contra h
    exact hRingHomBound ((hIsMaximalEqBy.eq_of_le h le_sup_left) ▸ le_sup_right)
  have hcop : IsCoprime 𝔭 J := Ideal.isCoprime_iff_sup_eq.mpr hsup
  have hIS : I.map (algebraMap ℤ (𝓞 𝔽)) = 𝔭 ⊓ J := by
    rw [hI, Ideal.map_span, Set.image_singleton, map_natCast, hJA, Ideal.mul_eq_inf_of_isCoprime hcop]
  let : Algebra (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) := Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (hIS ▸ inf_le_left))
  let : Algebra (ℤ ⧸ I) (𝓞 𝔽 ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (hIS ▸ inf_le_right))
  let e : (𝓞 𝔽 ⧸ I.map (algebraMap ℤ (𝓞 𝔽))) ≃ₐ[ℤ ⧸ I] (𝓞 𝔽 ⧸ 𝔭) × (𝓞 𝔽 ⧸ J) := AlgEquiv.ofRingEquiv (f := (Ideal.quotEquivOfEq hIS).trans
      (Ideal.quotientInfEquivQuotientProd 𝔭 J hcop)) fun x => by
      obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [algebraMapEqN, algebraMapEqN, map_intCast]
  have : Module.Finite (ℤ ⧸ I) (𝓞 𝔽 ⧸ I.map (algebraMap ℤ (𝓞 𝔽))) := Module.Finite.equiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (𝓞 𝔽) I).symm.toLinearEquiv
  have : Module.Finite (ℤ ⧸ I) ((𝓞 𝔽 ⧸ 𝔭) × (𝓞 𝔽 ⧸ J)) := Module.Finite.equiv e.toLinearEquiv
  have : Module.Finite (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) := Module.Finite.of_surjective (LinearMap.fst (ℤ ⧸ I) _ (𝓞 𝔽 ⧸ J)) Prod.fst_surjective
  have : Module.Finite (ℤ ⧸ I) (𝓞 𝔽 ⧸ J) := Module.Finite.of_surjective (LinearMap.snd (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) _) Prod.snd_surjective
  let : Field (𝓞 𝔽 ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  set t : 𝓞 𝔽 ⧸ 𝔭 := Ideal.Quotient.mk 𝔭 θ with ht
  have ht0Aux : t ≠ 0 := fun h => hValueNeZero_46 <| by
    rwa [ht, Ideal.Quotient.eq_zero_iff_mem, hWeightedHomogComponent, RingHom.mem_ker] at h
  have htJ : Ideal.Quotient.mk J θ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hθ
  have hint : IsIntegral (ℤ ⧸ I) t := IsIntegral.of_finite _ t
  have hadj : Algebra.adjoin (ℤ ⧸ I) {t} = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, hq⟩ := hgen y
    have hy : Ideal.Quotient.mk 𝔭 y = aeval t q := by
      rw [ht, ← Ideal.Quotient.mkₐ_eq_mk ℤ, Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, RingHom.mem_ker, map_sub, hq, sub_self]
    rw [hy, ← Polynomial.aeval_map_algebraMap (ℤ ⧸ I)]
    exact Polynomial.aeval_mem_adjoin_singleton _ _
  have hF : (LinearMap.mul (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) t).charpoly = minpoly (ℤ ⧸ I) t := by
    have h := charpoly_leftMulMatrix (PowerBasis.ofAdjoinEqTop hint hadj)
    rwa [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix, PowerBasis.ofAdjoinEqTop_gen, Algebra.coe_lmul_eq_mul] at h
  have hχ : (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (ℤ ⧸ I)) = minpoly (ℤ ⧸ I) t * X ^ finrank (ℤ ⧸ I) (𝓞 𝔽 ⧸ J) := by
    rw [linearMapEq_26, ← e.toLinearEquiv.charpoly_conj]
    have hconj : e.toLinearEquiv.conj (LinearMap.mul (ℤ ⧸ I) _ (Ideal.Quotient.mk _ θ)) = (LinearMap.mul (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) t).prodMap 0 := by
      have he : e (Ideal.Quotient.mk _ θ) = (t, 0) := by
        refine Prod.ext ?_ ?_
        · exact Ideal.quotientInfEquivQuotientProd_fst 𝔭 J hcop _
        · exact (Ideal.quotientInfEquivQuotientProd_snd 𝔭 J hcop _).trans htJ
      refine LinearMap.ext fun x => ?_
      rw [LinearEquiv.conj_apply_apply]
      simp only [AlgEquiv.toLinearEquiv_apply, LinearMap.mul_apply']
      rw [map_mul, he]
      erw [AlgEquiv.apply_symm_apply]
      exact Prod.ext rfl (zero_mul _)
    rw [hconj, LinearMap.charpoly_prodMap, hF, LinearMap.charpoly_zero]
  let φ : 𝓞 𝔽 ⧸ 𝔭 →+* AlgClosZMod P := RingHom.kerLift ψ
  have hcast : Int.castRingHom (AlgClosZMod P) = (φ.comp (algebraMap (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭))).comp (Int.castRingHom (ℤ ⧸ I)) := RingHom.ext_int _ _
  have hAddEqSubmod : ψ θ = φ t := (RingHom.kerLift_mk ψ θ).symm
  have hmapAux : (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (AlgClosZMod P)) = ((minpoly (ℤ ⧸ I) t * X ^ finrank (ℤ ⧸ I) (𝓞 𝔽 ⧸ J)).map
        (algebraMap (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭))).map φ := by
    rw [hcast, ← Polynomial.map_map, ← Polynomial.map_map, hχ]
  have hsep : (minpoly (ℤ ⧸ I) t).Separable := PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  rw [hmapAux, hAddEqSubmod]
  constructor
  · refine Polynomial.IsRoot.map φ ?_
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, map_mul, minpoly.aeval, zero_mul]
  · rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom, map_ne_zero_iff _ φ.injective, Polynomial.derivative_map, Polynomial.eval_map,
      ← Polynomial.aeval_def, Polynomial.derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero, map_pow, Polynomial.aeval_X]
    exact mul_ne_zero (hsep.aeval_derivative_ne_zero (minpoly.aeval _ _)) (pow_ne_zero _ ht0Aux)
end Arithmetic.AllDegreesForm
end
end

section -- P.M57323
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 改写后证明 q.IsPrime 等条件。 -/ private theorem isPrimeMemQ (P : Nat.Primes) {q : Ideal (𝓞 𝔽)}
    (hq : q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽)) : q.IsPrime ∧ q.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) ∧ ((P : ℕ) : 𝓞 𝔽) ∈ q := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hp0 : Ideal.span {((P : ℕ) : ℤ)} ≠ ⊥ := by simp [P.2.ne_zero]
  obtain ⟨hpr, hlo⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽)).mp hq
  refine ⟨hpr, hlo, ?_⟩
  have h : ((P : ℕ) : ℤ) ∈ q.under ℤ := by
    rw [← Ideal.over_def q (Ideal.span {((P : ℕ) : ℤ)})]
    exact Ideal.mem_span_singleton_self _
  simpa using h
/-- 改写后证明 ((P : ℕ) : 𝓞 𝔽) ∉ q ^ 2。 -/ private theorem powNotMem_2 (P : Nat.Primes) {q : Ideal (𝓞 𝔽)}
    (hq : q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽))
    (he : q.ramificationIdx ℤ = 1) : ((P : ℕ) : 𝓞 𝔽) ∉ q ^ 2 := by
  obtain ⟨hpr, hlo, hP⟩ := isPrimeMemQ P hq
  have hS : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 𝔽)) = Ideal.span {((P : ℕ) : 𝓞 𝔽)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have hS0 : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 𝔽)) ≠ ⊥ := by
    rw [hS]
    simp [P.2.ne_zero]
  have hq0Aux : q ≠ ⊥ := by
    rintro rfl
    simp [P.2.ne_zero] at hP
  intro hsq
  have hdvd : q ^ 2 ∣ (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 𝔽)) := by
    rw [hS, Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
    exact hsq
  have h2 := le_emultiplicity_of_pow_dvd hdvd
  rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors (Ideal.prime_of_isPrime hq0Aux hpr).irreducible hS0,
    normalize_eq, ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count _ q hS0, he] at h2
  norm_num at h2
/-- 选取 s 使 s.card = q.inertiaDeg ℤ。 -/ private theorem cardEqInertiaDeg (lift : NumFieldPrimesCond_3) (P : Nat.Primes) {q : Ideal (𝓞 𝔽)}
    (hq : q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽))
    (he : q.ramificationIdx ℤ = 1) : ∃ s : Finset (𝓞 𝔽 →+* WittVectorSubfieldCarrier P), s.card = q.inertiaDeg ℤ ∧ ∀ τ ∈ s, RingHom.ker (Pair.rkBd ⟨P, τ⟩) = q := by
  classical
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hsq := powNotMem_2 P hq he
  obtain ⟨hpr, hlo, hP⟩ := isPrimeMemQ P hq
  have hq0Aux : q ≠ ⊥ := by
    rintro rfl
    simp [P.2.ne_zero] at hP
  have : q.IsMaximal := hpr.isMaximal hq0Aux
  let : Field (𝓞 𝔽 ⧸ q) := Ideal.Quotient.field q
  have : CharP (𝓞 𝔽 ⧸ q) P := by
    refine (CharP.charP_iff_prime_eq_zero P.2).mpr ?_
    simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hP
  let : Algebra (ZMod P) (𝓞 𝔽 ⧸ q) := ZMod.algebra _ _
  have : Module.Finite (ZMod P) (𝓞 𝔽 ⧸ q) := Module.Finite.of_finite
  have hf : Module.finrank (ZMod P) (𝓞 𝔽 ⧸ q) = q.inertiaDeg ℤ := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod P) (V := 𝓞 𝔽 ⧸ q)
    have h2 := Ideal.pow_inertiaDeg (P : ℕ) q
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, h1, Nat.card_zmod] at h2
    exact Nat.pow_right_injective P.2.two_le h2.symm
  let ψ : (𝓞 𝔽 ⧸ q →ₐ[ZMod P] AlgClosZMod P) → (𝓞 𝔽 →+* AlgClosZMod P) := fun φ =>
    (φ : 𝓞 𝔽 ⧸ q →+* AlgClosZMod P).comp (Ideal.Quotient.mk q)
  have hkerAux : ∀ φ, RingHom.ker (ψ φ) = q := by
    intro φ
    rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot (φ : 𝓞 𝔽 ⧸ q →+* AlgClosZMod P)).mp (RingHom.injective _), ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hψ : Function.Injective ψ := by
    intro φ₁ φ₂ h
    refine AlgHom.coe_ringHom_injective (RingHom.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun h y
  have hlift : ∀ φ, ∃ τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P, Pair.rkBd ⟨P, τ⟩ = ψ φ := fun φ =>
    lift 𝔽 P (ψ φ) (by rw [hkerAux]; exact hsq)
  choose t ht using hlift
  have hInjectiveEq_9 : Function.Injective t := fun φ₁ φ₂ h => hψ (by rw [← ht, ← ht, h])
  refine ⟨Finset.univ.image t, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hInjectiveEq_9, Finset.card_univ, AlgHom.card, hf]
  · intro τ hτ
    obtain ⟨φ, -, rfl⟩ := Finset.mem_image.mp hτ
    rw [ht, hkerAux]
/-- 构造满足理想条件的 s。 -/ theorem isDedekindDomainLeCard (lift : NumFieldPrimesCond_3) (P : Nat.Primes) :
    ∃ s : Finset (𝓞 𝔽 →+* WittVectorSubfieldCarrier P), ∑ q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽),
        (if q.ramificationIdx ℤ = 1 then q.inertiaDeg ℤ else 0) ≤ s.card := by
  classical
  let S := (IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽)).filter
    (fun q => q.ramificationIdx ℤ = 1)
  have key : ∀ q ∈ S, ∃ s : Finset (𝓞 𝔽 →+* WittVectorSubfieldCarrier P), s.card = q.inertiaDeg ℤ ∧ ∀ τ ∈ s, RingHom.ker (Pair.rkBd ⟨P, τ⟩) = q := fun q hq =>
    cardEqInertiaDeg lift P (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  choose F hF using key
  refine ⟨S.attach.biUnion fun q => F q.1 q.2, ?_⟩
  rw [Finset.card_biUnion, ← Finset.sum_filter, ← Finset.sum_attach S]
  · exact le_of_eq (Finset.sum_congr rfl fun q _ => (hF q.1 q.2).1.symm)
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun τ h1 h2 => hab (Subtype.ext ?_)
    rw [← (hF a.1 a.2).2 τ h1, (hF b.1 b.2).2 τ h2]
end Arithmetic.AllDegreesForm
end
end

section -- P.M68386
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 改写后证明判别式的归属条件。 -/ private lemma isDedekindDomainDvdDiscr (P : Nat.Primes) :
    ((P : ℕ) : ℤ) ^ (∑ q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽), q.inertiaDeg ℤ * (q.ramificationIdx ℤ - 1)) ∣ discr 𝔽 := by
  set p : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hSpanEq
  have hp0 : p ≠ ⊥ := by simpa [hSpanEq] using P.2.ne_zero
  have hIsMaxEqIdeal : p.IsMaximal := (Ideal.span_singleton_prime (by simpa using P.2.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp P.2) |>.isMaximal hp0
  have hmem : ∀ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.IsPrime ∧ q.LiesOver p := fun q hq => (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽)).mp hq
  have hNeA : ∀ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q ≠ ⊥ := fun q hq => by
    obtain ⟨_, _⟩ := hmem q hq
    exact Ideal.ne_bot_of_liesOver_of_ne_bot hp0 q
  have hmax : ∀ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.IsMaximal := fun q hq =>
    (hmem q hq).1.isMaximal (hNeA q hq)
  have hdvd : ∏ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q ^ (q.ramificationIdx ℤ - 1) ∣ differentIdeal ℤ (𝓞 𝔽) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a ha b hb hab
      have := hmax a ha
      have := hmax b hb
      exact (Ideal.isCoprime_of_isMaximal hab).pow
    · intro q hq
      obtain ⟨_, _⟩ := hmem q hq
      refine pow_sub_one_dvd_differentIdeal ℤ q _ hp0 ?_
      rw [Ideal.dvd_iff_le, ← Ideal.ramificationIdx'_eq_ramificationIdx p q hp0]
      exact Ideal.le_pow_ramificationIdx'
  have hnorm := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  rw [NumberField.absNorm_differentIdeal 𝔽 (𝓞 𝔽), map_prod] at hnorm
  rw [Finset.prod_congr rfl (g := fun q => (P : ℕ) ^ (q.inertiaDeg ℤ * (q.ramificationIdx ℤ - 1)))
    (fun q hq => by
      obtain ⟨_, hlo⟩ := hmem q hq
      have : q.LiesOver (Ideal.span {(((P : ℕ) : ℕ) : ℤ)}) := hlo
      rw [map_pow, ← Ideal.pow_inertiaDeg (P : ℕ) q, ← pow_mul]), Finset.prod_pow_eq_pow_sum] at hnorm
  exact_mod_cast Int.natCast_dvd.mpr hnorm
/-- 以 2 * padicValInt P (discr 𝔽) 为上界。 -/ theorem isDedekindDomainLePadicValInt (P : Nat.Primes) :
    ∑ q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽),
      (if q.ramificationIdx ℤ = 1 then 0 else q.ramificationIdx ℤ * q.inertiaDeg ℤ) ≤ 2 * padicValInt P (discr 𝔽) := by
  set p : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hSpanEq
  have hp0 : p ≠ ⊥ := by simpa [hSpanEq] using P.2.ne_zero
  have hIsMaxEqIdeal : p.IsMaximal := (Ideal.span_singleton_prime (by simpa using P.2.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp P.2) |>.isMaximal hp0
  have hpS : p.map (algebraMap ℤ (𝓞 𝔽)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp0
  have hvalAux : ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.inertiaDeg ℤ * (q.ramificationIdx ℤ - 1) ≤ padicValInt P (discr 𝔽) := by
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    exact ((padicValInt_dvd_iff _ _).mp (isDedekindDomainDvdDiscr P)).resolve_left
      (NumberField.discr_ne_zero 𝔽)
  refine le_trans (Finset.sum_le_sum fun q hq => ?_) ((Finset.mul_sum _ _ _).symm.le.trans
    (Nat.mul_le_mul_left 2 hvalAux))
  have : q.LiesOver p := ((IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽)).mp hq).2
  have he : q.ramificationIdx ℤ ≠ 0 := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_factors_count p q hpS]
    exact (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hq)).ne'
  generalize q.ramificationIdx ℤ = e at *
  split_ifs with h
  · exact Nat.zero_le _
  · obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith [Nat.zero_le (k * q.inertiaDeg ℤ)]
end Arithmetic.AllDegreesForm
end
end

section -- P.M80429
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 构造满足判别式条件的 s。 -/ theorem finrankLeCard_6 (lift : NumFieldPrimesCond_3) (P : Nat.Primes) :
    ∃ s : Finset (𝓞 𝔽 →+* WittVectorSubfieldCarrier P), finrank ℚ 𝔽 ≤ s.card + 2 * padicValInt P (discr 𝔽) := by
  classical
  obtain ⟨s, hs⟩ := isDedekindDomainLeCard (𝔽 := 𝔽) lift P
  refine ⟨s, ?_⟩
  have hr := isDedekindDomainLePadicValInt (𝔽 := 𝔽) P
  set p : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hp
  have hprime : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
  have hp0 : p ≠ ⊥ := by
    rw [hp, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast P.2.ne_zero
  have : p.IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).2 hprime
  have : p.IsMaximal := this.isMaximal hp0
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 𝔽)
  rw [RingOfIntegers.rank] at hsum
  rw [← hsum]
  have hsub : ∑ q : p.primesOver (𝓞 𝔽), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ =
      ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.ramificationIdx ℤ * q.inertiaDeg ℤ := by
    rw [Finset.sum_subtype (IsDedekindDomain.primesOverFinset p (𝓞 𝔽))
      (fun q => IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽))]
  rw [hsub]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.ramificationIdx ℤ * q.inertiaDeg ℤ
      ≤ ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), ((if q.ramificationIdx ℤ = 1 then q.inertiaDeg ℤ else 0) +
            (if q.ramificationIdx ℤ = 1 then 0 else q.ramificationIdx ℤ * q.inertiaDeg ℤ)) := by
        refine Finset.sum_le_sum fun q _ => ?_
        split_ifs with h
        · simp [h]
        · simp
    _ = _ := Finset.sum_add_distrib
    _ ≤ s.card + 2 * padicValInt P (discr 𝔽) := Nat.add_le_add hs hr
end Arithmetic.AllDegreesForm
end
end

section -- P.M04641
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 利用外延性证明 (P : ℕ) ^ s.card ∣ Ideal.absNorm 𝔭。 -/ theorem cardDvdIdeal (P : Nat.Primes) (𝔭 : Ideal (𝓞 𝔽)) (s : Finset (𝓞 𝔽 →+* AlgClosZMod P))
    (hs : ∀ ψ ∈ s, RingHom.ker ψ = 𝔭) : (P : ℕ) ^ s.card ∣ Ideal.absNorm 𝔭 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨mat953, hEvalEqZero_2⟩
  · simp
  have hPf : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hle : ∀ ψ ∈ s, 𝔭 ≤ RingHom.ker ψ := fun ψ hψ => (hs ψ hψ).ge
  set g₀ : 𝓞 𝔽 ⧸ 𝔭 →+* AlgClosZMod P := Ideal.Quotient.lift 𝔭 mat953 (fun a ha => hle mat953 hEvalEqZero_2 ha)
  have hInjectiveEqBy_13 : Function.Injective g₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hs mat953 hEvalEqZero_2]
    exact hx
  have hchar : CharP (𝓞 𝔽 ⧸ 𝔭) (P : ℕ) := ⟨fun x => by
    rw [← map_eq_zero_iff g₀ hInjectiveEqBy_13, map_natCast, CharP.cast_eq_zero_iff (AlgClosZMod P) (P : ℕ)]⟩
  have hMvPolyEq_4 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero]
  have hNeA : 𝔭 ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at hMvPolyEq_4
    exact P.2.ne_zero hMvPolyEq_4
  have hnorm : Ideal.absNorm 𝔭 = Nat.card (𝓞 𝔽 ⧸ 𝔭) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 𝔽 ⧸ 𝔭) := Nat.finite_of_card_ne_zero (by
    rw [← hnorm]; exact (Ideal.absNorm_eq_zero_iff).not.mpr hNeA)
  let : Algebra (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭) := (ZMod.castHom dvd_rfl (𝓞 𝔽 ⧸ 𝔭)).toAlgebra
  have : Module.Finite (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭) := Module.Finite.of_finite
  let F : s → (𝓞 𝔽 ⧸ 𝔭) →ₐ[ZMod (P : ℕ)] AlgClosZMod P := fun ψ =>
    { Ideal.Quotient.lift 𝔭 ψ.1 (fun a ha => hle ψ.1 ψ.2 ha) with
      commutes' := fun r => RingHom.congr_fun (RingHom.ext_zmod
        ((Ideal.Quotient.lift 𝔭 ψ.1 (fun a ha => hle ψ.1 ψ.2 ha)).comp
          (algebraMap (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭))) (algebraMap (ZMod (P : ℕ)) (AlgClosZMod P))) r }
  have hF : Function.Injective F := by
    intro ψ φ h
    apply Subtype.ext
    ext a
    have := congrArg (fun f : (𝓞 𝔽 ⧸ 𝔭) →ₐ[ZMod (P : ℕ)] AlgClosZMod P => f (Ideal.Quotient.mk 𝔭 a)) h
    exact this
  have hcard : s.card ≤ Module.finrank (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭) := by
    rw [← Nat.card_eq_finsetCard]
    exact (Nat.card_le_card_of_injective F hF).trans (card_algHom_le_finrank _ _ _)
  rw [hnorm, Module.natCard_eq_pow_finrank (K := ZMod (P : ℕ)), Nat.card_zmod]
  exact Nat.pow_dvd_pow _ hcard
end Arithmetic.AllDegreesForm
end
end

section -- P.M23642
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
omit [NumberField 𝔽] in
/-- 用反证法证明 Pair.rkBd ⟨P, τ⟩ a = 0。 -/ private lemma pairEqZero (P : Nat.Primes) (τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P) (a : 𝓞 𝔽)
    (h : ¬ IsUnit (τ a)) : Pair.rkBd ⟨P, τ⟩ a = 0 := by
  by_contra h'
  exact h (WittVector.isUnit_of_coeff_zero_ne_zero (τ a) (by simpa [Pair.rkBd] using h'))
/-- 给出 s.card 的上界。 -/ theorem cardLePadicValInt (prime : NumFieldPrimesCond_2) (P : Nat.Primes) (a : 𝓞 𝔽) (s : Finset (𝓞 𝔽 →+* WittVectorSubfieldCarrier P))
    (ha : a ≠ 0) (hs : ∀ τ ∈ s, ¬ IsUnit (τ a)) : s.card ≤ padicValInt P (Algebra.norm ℤ a) := by
  classical
  let ψ : (𝓞 𝔽 →+* WittVectorSubfieldCarrier P) → (𝓞 𝔽 →+* AlgClosZMod P) := fun τ => Pair.rkBd ⟨P, τ⟩
  have hinj : Set.InjOn ψ s := fun τ _ τ' _ h => (prime 𝔽 P).2 τ τ' fun x => by
    simpa [ψ, Pair.rkBd] using congrArg (fun f => f x) h
  let K := s.image fun τ => RingHom.ker (ψ τ)
  have hmem : ∀ 𝔭 ∈ K, a ∈ 𝔭 ∧ Prime 𝔭 := by
    intro 𝔭 hWeightedHomogComponent
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hWeightedHomogComponent
    have hRingHomEq_7 : a ∈ RingHom.ker (ψ τ) := RingHom.mem_ker.2 (pairEqZero P τ a (hs τ hτ))
    refine ⟨hRingHomEq_7, Ideal.prime_of_isPrime ?_ (RingHom.ker_isPrime _)⟩
    intro hbot
    rw [hbot, Ideal.mem_bot] at hRingHomEq_7
    exact ha hRingHomEq_7
  have hcard : s.card = ∑ 𝔭 ∈ K, (s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).card := Finset.card_eq_sum_card_image _ s
  have hdivAux : ∀ 𝔭 ∈ K, (P : ℕ) ^ (s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).card ∣ Ideal.absNorm 𝔭 := by
    intro 𝔭 _
    have h := cardDvdIdeal P 𝔭 ((s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).image ψ) (by
      intro φ hφ
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hφ
      exact (Finset.mem_filter.1 hτ).2)
    rwa [Finset.card_image_of_injOn (hinj.mono fun τ hτ => (Finset.mem_filter.1 hτ).1)] at h
  have hprodA : ∏ 𝔭 ∈ K, 𝔭 ∣ Ideal.span {a} := Finset.prod_primes_dvd _ (fun 𝔭 h => (hmem 𝔭 h).2)
      fun 𝔭 h => Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (hmem 𝔭 h).1)
  have hnorm : (P : ℕ) ^ s.card ∣ (Algebra.norm ℤ a).natAbs := by
    rw [hcard, ← Finset.prod_pow_eq_pow_sum, ← Ideal.absNorm_span_singleton]
    refine (Finset.prod_dvd_prod_of_dvd _ _ hdivAux).trans ?_
    rw [← map_prod]
    exact map_dvd Ideal.absNorm hprodA
  have hNeA : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  exact ((padicValInt_dvd_iff s.card _).1 (Int.natCast_dvd.2 (by simpa using hnorm))).resolve_left hNeA
end Arithmetic.AllDegreesForm
end
end

section -- P.M91360
open APF
open scoped ENNReal
namespace Arithmetic.AllDegreesForm
/-- 求出 matrixAux_109 n (selA ℤ f) 的等价表达式。 -/ private theorem selectionOnProduct {ι κ : Type} (n : Type) [DecidableEq n] (f : κ → ι) :
    matrixAux_109 n (selA ℤ f) = selA ℤ (Prod.map f id : κ × n → ι × n) := by
  classical
  ext k i
  obtain ⟨k, j⟩ := k
  obtain ⟨i, j'⟩ := i
  by_cases hj : j = j' <;> by_cases hi : i = f k <;> simp [matrixAux_109, selA, Prod.ext_iff, hj, hi, eq_comm]
/-- 逐点验证下确界的等式。 -/ private theorem comapSubmodEqDirectSum_2 {M : SMS ℤ} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n]
    [DecidableEq n] (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) : X.comap (matrixAux_109 n (selA ℤ Sum.inl)) ⊓ Y.comap (matrixAux_109 n (selA ℤ Sum.inr)) =
      (X.directSum Y).map (selA ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [selectionOnProduct, selectionOnProduct]
  refine SMS.Sub.ext fun y => ?_
  simp only [SMS.Sub.subMatEq, Submodule.mem_inf, SMS.Sub.comapSmIff2, SMS.Sub.selIff, SMS.Sub.dirIffInl]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨y ∘ (Equiv.sumProdDistrib ι κ n).symm, ⟨h1, h2⟩, funext fun p => by simp⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩
section Power
variable {T T' : CSys} {n : Type} [Fintype n] [DecidableEq n] (h : ClosedSubMatrixActData T T' n) (a : T.Action (renamingGroup MAI))
/-- 以 (h.e ι).symm (a.app g (h.e ι S)) 定义此量。 -/ private def subAux_169 (g : renamingGroup MAI) {ι : Type} [Fintype ι] (S : T'.Sub ι) : T'.Sub ι :=
  (h.e ι).symm (a.app g (h.e ι S))
/-- 求出 h.e ι (subAux_169 h a g S) 的等价表达式。 -/ private theorem appEq_51 (g : renamingGroup MAI) {ι : Type} [Fintype ι] (S : T'.Sub ι) :
    h.e ι (subAux_169 h a g S) = a.app g (h.e ι S) := (h.e ι).apply_symm_apply _
/-- 求出 h.e (ι ⊕ κ) (S.directSum B) 的等价表达式。 -/ private theorem directSumSubmodsEqEquiv {ι κ : Type} [Fintype ι] [Fintype κ] (S : T'.Sub ι) (B : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.directSum B) = ((h.e ι S).directSum (h.e κ B)).map (selA ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [SMS.Sub.dirEqComap, OrderIso.map_inf, h.comap, h.comap, comapSubmodEqDirectSum_2]
end Power
/-- 改写后证明条件 ClosedSubgroupEquivCond。 -/ theorem cardCardNeZero : ClosedSubgroupEquivCond := by
  intro T T' n _ _ _ h a
  have card : (Fintype.card n : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hC : ∀ {ι : Type} [Fintype ι] {S : T'.Sub ι}, S ∈ T'.C ι → h.e ι S ∈ T.C (ι × n) := fun hS => (h.mem _).1 hS
  refine ⟨{
    app := subAux_169 h a
    mem := ?_, one := ?_, mul := ?_, rel := ?_, o := ?_, sup := ?_, map := ?_, inf_comap := ?_, directSum := ?_, scale := ?_ }, fun g ι _ S => appEq_51 h a g S⟩
  · intro g ι _ S hS
    exact (h.mem _).2 (by rw [appEq_51]; exact a.mem g _ (hC hS))
  · intro ι _ S hS
    apply (h.e ι).injective
    rw [appEq_51, a.one _ (hC hS)]
  · intro g k ι _ S hS
    apply (h.e ι).injective
    simp only [appEq_51]
    exact a.mul g k _ (hC hS)
  · intro g ι _ S hS S' hS'
    have e := h.rel (subAux_169 h a g S) (subAux_169 h a g S')
    rw [appEq_51, appEq_51, a.rel g _ (hC hS) _ (hC hS'), ← h.rel S S'] at e
    exact (ENNReal.mul_right_inj card (ENNReal.natCast_ne_top _)).1 e
  · intro g ι _
    apply (h.e ι).injective
    rw [appEq_51, h.o, a.o]
  · intro g ι _ S hS S' hS'
    apply (h.e ι).injective
    simp only [appEq_51, OrderIso.map_sup]
    exact a.sup g _ (hC hS) _ (hC hS')
  · intro g ι κ _ _ t S hS
    apply (h.e κ).injective
    simp only [appEq_51, h.map]
    exact a.map g _ _ (hC hS)
  · intro g ι κ _ _ t S hS B hB
    apply (h.e ι).injective
    simp only [appEq_51, OrderIso.map_inf, h.comap]
    exact a.inf_comap g _ _ (hC hS) _ (hC hB)
  · intro g ι κ _ _ S hS B hB
    apply (h.e (ι ⊕ κ)).injective
    simp only [appEq_51, directSumSubmodsEqEquiv]
    rw [a.map g _ _ (T.directSum_mem_C _ (hC hS) _ (hC hB)), a.directSum g _ (hC hS) _ (hC hB)]
  · intro g t ι _ S hS
    apply (h.e ι).injective
    simp only [appEq_51, h.rkEqSm]
    exact a.scale g t _ (hC hS)
end Arithmetic.AllDegreesForm
end

section -- P.M33674
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 求出 (Matrix.blockDiagonal M).charpoly 的等价表达式。 -/ private lemma matrixEqCharpoly {R n o : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] [Fintype o] [DecidableEq o] (M : o → Matrix n n R) : (Matrix.blockDiagonal M).charpoly = ∏ k, (M k).charpoly := by
  have h : (Matrix.blockDiagonal M).charmatrix = Matrix.blockDiagonal fun k => (M k).charmatrix := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    simp only [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply, Matrix.diagonal_apply]
    by_cases hk : k = k'
    · subst hk
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · simp [hk]
  rw [Matrix.charpoly, h, Matrix.det_blockDiagonal]
  rfl
open IntermediateField in
/-- 构造满足特征多项式条件的 r。 -/ private lemma linearMapEqMinpoly_2 (x : 𝔽) :
    ∃ r : ℕ, (LinearMap.mul ℚ 𝔽 x).charpoly = minpoly ℚ x ^ r := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let pb := IntermediateField.adjoin.powerBasis hx
  let c := Module.Free.chooseBasis ℚ⟮x⟯ 𝔽
  refine ⟨Fintype.card (Module.Free.ChooseBasisIndex ℚ⟮x⟯ 𝔽), ?_⟩
  have hgen : algebraMap ℚ⟮x⟯ 𝔽 pb.gen = x := by
    simp [pb, IntermediateField.adjoin.powerBasis_gen]
  have hminAux : minpoly ℚ pb.gen = minpoly ℚ x := by
    simp [pb, IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
  rw [← LinearMap.charpoly_toMatrix _ (pb.basis.smulTower c)]
  have hmat : LinearMap.toMatrix (pb.basis.smulTower c) (pb.basis.smulTower c)
      (LinearMap.mul ℚ 𝔽 x) = Algebra.leftMulMatrix (pb.basis.smulTower c) x := rfl
  have hSumEqZero : Algebra.leftMulMatrix (pb.basis.smulTower c) x = Matrix.blockDiagonal fun _ => Algebra.leftMulMatrix pb.basis pb.gen := by
    rw [← Algebra.smulTower_leftMulMatrix_algebraMap (S := ℚ⟮x⟯) (T := 𝔽), hgen]
  rw [hmat, hSumEqZero, matrixEqCharpoly, Finset.prod_const, Finset.card_univ, charpoly_leftMulMatrix, hminAux]
/-- 利用外延性证明特征多项式的等式。 -/ private lemma linearMapEq_28 (θ : 𝓞 𝔽) :
    (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom ℚ) = (LinearMap.mul ℚ 𝔽 (θ : 𝔽)).charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ (RingOfIntegers.basis 𝔽), ← LinearMap.charpoly_toMatrix _ (integralBasis 𝔽), ← Matrix.charpoly_map]
  congr 1
  ext i j
  simp only [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.mul_apply', integralBasis_apply]
  rw [show (θ : 𝔽) * algebraMap (𝓞 𝔽) 𝔽 (RingOfIntegers.basis 𝔽 j) = algebraMap (𝓞 𝔽) 𝔽 (θ * RingOfIntegers.basis 𝔽 j) by simp, integralBasis_repr_apply]
  simp
/-- 求出 (minpoly ℚ (θ : 𝔽)).natDegree 的等价表达式。 -/ theorem minpolyEqFinrank_2 (P : Nat.Primes) (θ : 𝓞 𝔽) (y : AlgClosZMod P)
    (hy : ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (AlgClosZMod P))).IsRoot y)
    (hy' : ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (AlgClosZMod P))).derivative.eval y ≠ 0) : (minpoly ℚ (θ : 𝔽)).natDegree = finrank ℚ 𝔽 := by
  obtain ⟨r, hr⟩ := linearMapEqMinpoly_2 (θ : 𝔽)
  set m := minpoly ℤ (θ : 𝔽)
  have hMLeIntermediateField : minpoly ℚ (θ : 𝔽) = m.map (Int.castRingHom ℚ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (RingOfIntegers.isIntegral_coe θ)]
    rfl
  have hχ : (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly = m ^ r := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
    rw [linearMapEq_28, hr, hMLeIntermediateField, Polynomial.map_pow]
  rw [hχ, Polynomial.map_pow] at hy hy'
  set smAux8 := m.map (Int.castRingHom (AlgClosZMod P))
  have hr1 : r = 1 := by
    rcases Nat.lt_or_ge r 2 with h | h
    · interval_cases r
      · simp at hy
      · rfl
    · exfalso
      apply hy'
      have subringEq_57 : smAux8.eval y = 0 := by
        rw [IsRoot, eval_pow] at hy
        exact pow_eq_zero_iff (by omega) |>.mp hy
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
      simp [derivative_pow, subringEq_57]
  subst hr1
  rw [← LinearMap.charpoly_natDegree (LinearMap.mul ℚ 𝔽 (θ : 𝔽)), hr, pow_one]
end Arithmetic.AllDegreesForm
end
end

section -- P.M02761
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 化简后得到 CharZero (WittVectorSubfieldCarrier P)。 -/ private lemma charZeroAux_4 (P : Nat.Primes) : CharZero (WittVectorSubfieldCarrier P) := by
  refine ⟨fun m n h => ?_⟩
  have hf : Function.Injective (WittVector.map (algebraMap (ZMod P) _) : WittVector P (ZMod P) → WittVectorSubfieldCarrier P) :=
    WittVector.map_injective _ (algebraMap (ZMod P) _).injective
  apply Nat.cast_injective (R := ℤ_[(P : ℕ)])
  apply (WittVector.equiv (P : ℕ)).symm.injective
  apply hf
  simpa only [map_natCast] using h
/-- 改写后证明左端表达式等于 minpoly ℚ (θ : 𝔽)。 -/ private lemma linearMapEqMinpoly (θ : 𝓞 𝔽) (hθ : (minpoly ℚ (θ : 𝔽)).natDegree = finrank ℚ 𝔽) :
    (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (algebraMap ℤ ℚ) = minpoly ℚ (θ : 𝔽) := by
  set χ := (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly with linearMapCharpoly
  have hχ : χ.Monic := LinearMap.charpoly_monic _
  have oneLeExpExp : aeval θ χ = 0 := by
    have h := LinearMap.aeval_self_charpoly (LinearMap.mul ℤ (𝓞 𝔽) θ)
    have h' : Algebra.lmul ℤ (𝓞 𝔽) (aeval θ χ) = 0 := by
      rw [← aeval_algHom_apply]
      exact h
    simpa using congrArg (fun g => g 1) h'
  have hint : IsIntegral ℚ (θ : 𝔽) := Algebra.IsIntegral.isIntegral _
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (hχ.map _) ?_ ?_
  · apply minpoly.dvd
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, oneLeExpExp, map_zero]
  · rw [hχ.natDegree_map, LinearMap.charpoly_natDegree, RingOfIntegers.rank, hθ]
/-- 改写后证明 +* WittVectorSubfieldCarrier P, τ θ = β。 -/ theorem existsCharZeroFractionRing (P : Nat.Primes) (θ : 𝓞 𝔽) (hθ : (minpoly ℚ (θ : 𝔽)).natDegree = finrank ℚ 𝔽)
    (β : WittVectorSubfieldCarrier P) (hβ : aeval β (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly = 0) : ∃ τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P, τ θ = β := by
  have := charZeroAux_4 P
  let L := FractionRing (WittVectorSubfieldCarrier P)
  have hint : IsIntegral ℚ (θ : 𝔽) := Algebra.IsIntegral.isIntegral _
  have htop : Algebra.adjoin ℚ {(θ : 𝔽)} = ⊤ := by
    have h1 : IntermediateField.adjoin ℚ {(θ : 𝔽)} = ⊤ := (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (θ : 𝔽)).2 hθ
    rw [← IntermediateField.adjoin_toSubalgebra, h1, IntermediateField.top_toSubalgebra]
  let pb := PowerBasis.ofAdjoinEqTop' hint htop
  have hgen : pb.gen = θ := PowerBasis.ofAdjoinEqTop'_gen hint htop
  have hMulMemLattice_3 : aeval (algebraMap (WittVectorSubfieldCarrier P) L β) (minpoly ℚ pb.gen) = 0 := by
    rw [hgen, ← linearMapEqMinpoly θ hθ, aeval_def, eval₂_map, Subsingleton.elim ((algebraMap ℚ L).comp (algebraMap ℤ ℚ)) (algebraMap ℤ L), ← aeval_def,
      aeval_algebraMap_apply, hβ, map_zero]
  let φ : 𝔽 →ₐ[ℚ] L := pb.lift _ hMulMemLattice_3
  have hAevalEq_50 : φ θ = algebraMap (WittVectorSubfieldCarrier P) L β := by
    rw [← hgen]
    exact pb.lift_gen _ hMulMemLattice_3
  have hmem : ∀ x : 𝓞 𝔽, ∃ w : WittVectorSubfieldCarrier P, algebraMap (WittVectorSubfieldCarrier P) L w = φ x := by
    intro x
    obtain ⟨p, hp, hpx⟩ := RingOfIntegers.isIntegral_coe x
    refine IsIntegrallyClosed.isIntegral_iff.mp ⟨p.map (Int.castRingHom (WittVectorSubfieldCarrier P)), hp.map _, ?_⟩
    have h := Polynomial.hom_eval₂ p (algebraMap ℤ 𝔽) (φ : 𝔽 →+* L) (x : 𝔽)
    rw [hpx, map_zero] at h
    rw [eval₂_map, Subsingleton.elim ((algebraMap (WittVectorSubfieldCarrier P) L).comp (Int.castRingHom (WittVectorSubfieldCarrier P)))
      ((φ : 𝔽 →+* L).comp (algebraMap ℤ 𝔽))]
    exact h.symm
  choose g hg using hmem
  have inj := IsFractionRing.injective (WittVectorSubfieldCarrier P) L
  refine ⟨{ toFun := g, map_one' := inj (by rw [hg]; simp), map_mul' := fun x y => inj (by rw [map_mul, hg, hg, hg]; simp), map_zero' := inj (by rw [hg]; simp),
             map_add' := fun x y => inj (by rw [map_add, hg, hg, hg]; simp) }, inj ?_⟩
  change algebraMap (WittVectorSubfieldCarrier P) L (g θ) = _
  rw [hg, hAevalEq_50]
end Arithmetic.AllDegreesForm
end
end

section -- P.M46739
open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module
namespace Arithmetic.AllDegreesForm
variable {F : Type} [Field F] [NumberField F]
/-- 用反证法证明 InfinitePlaceDiscrCond x ε J。 -/ theorem resolveLeftMapZero {J : FractionalIdeal (𝓞 F)⁰ F} {x : mixedSpace F} {ε : ℝ} (hε : 0 < ε)
    (hD : √|(discr F : ℝ)| ≤ (6 / ε) ^ finrank ℚ F) (hx : x ∉ mixedSpaceAux J ε) : InfinitePlaceDiscrCond x ε J := by
  intro a ha b hb hab
  by_cases ha0 : a = 0
  · subst ha0
    have hb0Aux : b ≠ 0 := hab.resolve_left (by simp)
    obtain ⟨w, hw⟩ := fractionalIdealLeFinrank hb hb0Aux
    refine ⟨w, ?_⟩
    simp only [map_zero, mul_zero, add_zero, normAtPlace_apply]
    calc √|(discr F : ℝ)| * ((FractionalIdeal.absNorm J : ℚ) : ℝ) ≤ (6 / ε) ^ finrank ℚ F * w b ^ finrank ℚ F :=
          mul_le_mul hD hw (by exact_mod_cast FractionalIdeal.absNorm_nonneg J) (by positivity)
      _ = (6 * (w b / ε)) ^ finrank ℚ F := by rw [← mul_pow]; ring_nf
      _ ≤ (6 * max 0 (w b / ε)) ^ finrank ℚ F := by gcongr; exact le_max_right _ _
  · by_contra h
    push Not at h
    exact hx ⟨a, ha, ha0, b, hb, h⟩
/-- 用反证法证明条件 NumFieldFractionalIdealCond_4。 -/ theorem hIDiscr : NumFieldFractionalIdealCond_4 := by
  intro F _ _ I I' hI hI'
  obtain ⟨ε₁, hε₁, h₁⟩ := volumeBound_3 hI
  obtain ⟨ε₂, hε₂, h₂⟩ := volumeBound_3 hI'
  set s := √|(discr F : ℝ)|
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  set ε := min ε₁ (min ε₂ (6 / (s + 1)))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (by positivity))
  have hD : s ≤ (6 / ε) ^ finrank ℚ F := by
    have h6Aux : s + 1 ≤ 6 / ε := by
      rw [le_div_iff₀ hε]
      calc (s + 1) * ε ≤ (s + 1) * (6 / (s + 1)) := by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ = 6 := by field_simp
    calc s ≤ 6 / ε := by linarith
      _ ≤ (6 / ε) ^ finrank ℚ F := le_self_pow₀ (by linarith) finrank_pos.ne'
  set D := fundamentalDomain (latticeBasis F)
  have hA := h₁ ε hε (min_le_left _ _)
  have hB := h₂ ε hε ((min_le_right _ _).trans (min_le_left _ _))
  have hlt : volume ((mixedSpaceAux I ε ∪ mixedSpaceAux I' ε) ∩ D) < volume D := by
    have hle : volume ((mixedSpaceAux I ε ∪ mixedSpaceAux I' ε) ∩ D) ≤ volume (mixedSpaceAux I ε ∩ D) + volume (mixedSpaceAux I' ε ∩ D) := by
      rw [Set.union_inter_distrib_right]; exact measure_union_le _ _
    refine hle.trans_lt ?_
    have hDt : volume D ≠ ⊤ := (fundamentalDomain_isBounded (latticeBasis F)).measure_lt_top.ne
    have hA' : volume (mixedSpaceAux I ε ∩ D) ≠ ⊤ := ne_top_of_le_ne_top hDt (measure_mono Set.inter_subset_right)
    have hB' : volume (mixedSpaceAux I' ε ∩ D) ≠ ⊤ := ne_top_of_le_ne_top hDt (measure_mono Set.inter_subset_right)
    rw [← ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.2 ⟨hA', hB'⟩) hDt, ENNReal.toReal_add hA' hB']
    rw [← ENNReal.toReal_lt_toReal (by finiteness) hDt, ENNReal.toReal_mul] at hA hB
    norm_num at hA hB
    linarith
  obtain ⟨x, hxD, hx⟩ : ∃ x ∈ D, x ∉ mixedSpaceAux I ε ∪ mixedSpaceAux I' ε := by
    by_contra h
    push Not at h
    exact (lt_irrefl _) (hlt.trans_le (measure_mono fun y hy => ⟨h y hy, hy⟩))
  rw [Set.mem_union, not_or] at hx
  exact ⟨x, ε, hε, resolveLeftMapZero hε hD hx.1, resolveLeftMapZero hε hD hx.2⟩
end Arithmetic.AllDegreesForm
end

section -- P.M95494
namespace Arithmetic.AllDegreesForm
open APF
/-- 化简后得到与秩有关的存在性结论。 -/ theorem existsMatrixSub_3 (A : AGG) (P : Nat.Primes) :
    ∃ r : NumRk A.toGsGeo (A.grpPrimes2 P) (AlgClosZMod P), ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι (AlgClosZMod P)) (S : A.M.Sub ι), FMS.rank (M := r.res.M) ((r.red S).map (t.map fun x => x ^ (P : ℕ))) =
          FMS.rank (M := r.res.M) ((r.red S).map t) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r, hr⟩ := existsMatrixSub_2 (K' := AlgClosZMod P)
      (resResMonotone (ZMod P) (resRed_3 A P))
  exact ⟨r, fun t S => by simpa only [ZMod.card] using hr t S⟩
/-- 以 (existsMatrixSub_3 A P).choose 定义此量。 -/ noncomputable def arithmeticAllDegreesForm_60 (A : AGG) (P : Nat.Primes) :
    NumRk A.toGsGeo (A.grpPrimes2 P) (AlgClosZMod P) := (existsMatrixSub_3 A P).choose
end Arithmetic.AllDegreesForm
open Arithmetic.AllDegreesForm APF
/-- 给出 resRed_7 的逐点定义。 -/ noncomputable def APF.AGG.resRed_7 (A : AGG) : AGG :=
  { A with
    res := fun P => (arithmeticAllDegreesForm_60 A P).res
    red := fun P => (arithmeticAllDegreesForm_60 A P).red
    rank_red := fun P => (arithmeticAllDegreesForm_60 A P).finrankBoundPolynomialIdentity
    red_step_F := fun P => (arithmeticAllDegreesForm_60 A P).polynomialIdentityMemResidueField
    red_act := fun P => (arithmeticAllDegreesForm_60 A P).polynomialIdentityEqFinrankBound
    red_directSum := fun P => (arithmeticAllDegreesForm_60 A P).poly3
    map_red_le_and_rel_le := fun P => (arithmeticAllDegreesForm_60 A P).polyIdBd }
namespace Arithmetic.AllDegreesForm
/-- 证明 IsFrobeniusRankInvariant A.resRed_7。 -/ theorem resRed_6 (A : AGG) : IsFrobeniusRankInvariant A.resRed_7 :=
  fun P _ _ _ _ t S => (existsMatrixSub_3 A P).choose_spec t S
end Arithmetic.AllDegreesForm
/-- 以 { d with } 定义此量。 -/ def APF.ArakDeg.resRed_7 {A : AGG} (d : ArakDeg A) : ArakDeg A.resRed_7 :=
  { d with }
namespace Arithmetic.AllDegreesForm
/-- 由 A 推出 DegCond。 -/ theorem resRed_2 : DegCond :=
  fun ⟨A⟩ => ⟨A.resRed_7, resRed_6 A⟩
end Arithmetic.AllDegreesForm
end

section -- P.M71205
namespace Arithmetic.AllDegreesForm
open InnerProductSpace Module Submodule
/-- 用反证法证明条件 ClosedCondSubCondCond。 -/ theorem upperLower : ClosedCondSubCondCond := by
  intro mulLeCast upper lower _ E _ _ n b ρ ρ' hb hminAux hSpanGtWithLp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨b, rfl, fun j => j.elim0, fun _ i => i.elim0⟩
  obtain ⟨b₁, hb₁, hspanA, hLogLeZ_2⟩ := mulLeCast E n b hb
  have hSpanEq_4 : span ℝ (Set.range b₁) = span ℝ (Set.range b) := by
    rw [← span_span_of_tower ℤ ℝ (Set.range b₁), hspanA, span_span_of_tower]
  have hupAux : ∀ k, ‖gramSchmidt ℝ b₁ k‖ ≤ n * ρ' := upper E n b₁ ρ' hb₁ hLogLeZ_2 fun y hy hy0 hy' => hSpanGtWithLp y (hSpanEq_4 ▸ hy) hy0 (hspanA ▸ hy')
  set Λ := Real.exp (Real.log n * (1 + Real.log n / 2))
  have hLtOfLtOfLeEq_4 : 0 < Λ := Real.exp_pos _
  have h0 := gramSchmidt_def'' ℝ b₁ ⟨0, hn⟩
  rw [Finset.sum_eq_zero fun i hi => absurd (Fin.lt_def.1 (Finset.mem_Iio.1 hi)) (Nat.not_lt_zero _), add_zero] at h0
  have h1 : 1 ≤ ρ * ‖gramSchmidt ℝ b₁ ⟨0, hn⟩‖ := by
    rw [← h0]
    exact hminAux _ (hspanA ▸ subset_span ⟨⟨0, hn⟩, rfl⟩) (hb₁.ne_zero _)
  have hρ : 0 < ρ := by
    by_contra h
    nlinarith [norm_nonneg (gramSchmidt ℝ b₁ ⟨0, hn⟩)]
  have hlowAux : ∀ k, 1 / (ρ * Λ) ≤ ‖gramSchmidt ℝ b₁ k‖ := by
    intro k
    have h2 := lower E n b₁ hb₁ hLogLeZ_2 ⟨0, hn⟩ k (Fin.le_def.2 (Nat.zero_le _))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hρ.le]
  obtain ⟨U, hU, mulLeAdd, hcoord⟩ := clogBound b₁ (by positivity) hupAux hlowAux
  set L := span ℤ (Set.range b₁)
  have hZImpl : LinearIndependent ℤ b₁ := hb₁.restrict_scalars' ℤ
  obtain ⟨ω, hω⟩ := sumEq_54 L.subtype.toAddMonoidHom Subtype.val_injective
    (Basis.span hZImpl) b₁ hb₁ (by congr 2; funext i; exact (Basis.coe_span_apply hZImpl i).symm) U hU
  have hrows : (fun i => ∑ j, (U i j : ℝ) • b₁ j) = L.subtype ∘ ω := funext fun i => (hω i).symm
  refine ⟨fun i => ∑ j, (U i j : ℝ) • b₁ j, ?_, fun j => ?_, fun c i => ?_⟩
  · rw [hrows, Set.range_comp, ← map_span, ω.span_eq, map_subtype_top, hspanA]
  · calc ‖∑ k, (U j k : ℝ) • b₁ k‖ ≤ n * (n : ℝ) ^ Nat.clog 2 n * (n * ρ') := mulLeAdd j
      _ = (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ' := by ring
  · calc |c i| ≤ n * (n : ℝ) ^ Nat.clog 2 n * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ / (1 / (ρ * Λ)) := hcoord c i
      _ = (n : ℝ) ^ (Nat.clog 2 n + 1) * Λ * ρ * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ := by
        field_simp
        ring
end Arithmetic.AllDegreesForm
end

section -- P.M50924
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 选取 c 使 (c : 𝓞 F) = a。 -/ private theorem aEq_78 (h : finrank ℚ F = 1) (a : 𝓞 F) : ∃ c : ℤ, (c : 𝓞 F) = a := by
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  have : Subsingleton (Fin (finrank ℚ F)) := by rw [h]; infer_instance
  let k : Fin (finrank ℚ F) := ⟨0, by omega⟩
  refine ⟨ω.repr (a * ω k) k, ?_⟩
  have hs := ω.sum_repr (a * ω k)
  rw [Fintype.sum_subsingleton _ k] at hs
  have h0 : ((ω.repr (a * ω k) k : ℤ) : 𝓞 F) * ω k = a * ω k := by rw [← zsmul_eq_mul]; exact hs
  exact mul_right_cancel₀ (ω.ne_zero k) h0
/-- 选取 e 使 ReprExpCond e。 -/ theorem existsBasisFinrank_2 (h : finrank ℚ F = 1) :
    ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), ReprExpCond e := by
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  refine ⟨ω.prod ω, fun a i j => ?_⟩
  obtain ⟨c, rfl⟩ := aEq_78 h a
  have hsmulA : ((c : 𝓞 F)) • (ω.prod ω) j = c • (ω.prod ω) j := Int.cast_smul_eq_zsmul (𝓞 F) c _
  rw [hsmulA, map_zsmul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply]
  have hl : Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) = Real.exp 8 := by
    rw [h, Nat.cast_one, Real.log_one, add_zero, one_pow, mul_one]
  rw [hl]
  have hc : house (((c : 𝓞 F) : F)) = |(c : ℝ)| := by
    have : (((c : 𝓞 F)) : F) = (c : F) := rfl
    rw [this, house_intCast, Int.cast_abs]
  rw [hc]
  have he : (1 : ℝ) ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
  have ha : (0 : ℝ) ≤ |(c : ℝ)| := abs_nonneg _
  split_ifs
  · simp only [smul_eq_mul, mul_one]
    nlinarith
  · simp only [smul_eq_mul, mul_zero, Int.cast_zero, abs_zero]
    positivity
end Arithmetic.AllDegreesForm
end
end

section -- P.M51316
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 构造满足理想条件的 J。 -/ theorem idealEqRingHom_2 (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* AlgClosZMod P) (hP : ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker ψ ^ 2) :
    ∃ (J : Ideal (𝓞 𝔽)) (θ : 𝓞 𝔽), Ideal.span {((P : ℕ) : 𝓞 𝔽)} = RingHom.ker ψ * J ∧ ¬ J ≤ RingHom.ker ψ ∧ θ ∈ J ∧ ψ θ ≠ 0 ∧ ∀ x, ∃ q : ℤ[X], ψ x = ψ (aeval θ q) := by
  classical
  set 𝔭 := RingHom.ker ψ with hWeightedHomogComponent
  have hMvPolyEq_4 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := by
    rw [RingHom.mem_ker, map_natCast]
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    exact CharP.cast_eq_zero (AlgClosZMod P) (P : ℕ)
  have hP0 : ((P : ℕ) : 𝓞 𝔽) ≠ 0 := by exact_mod_cast P.2.ne_zero
  have hNeA : 𝔭 ≠ ⊥ := fun h => hP0 (by rw [h] at hMvPolyEq_4; simpa using hMvPolyEq_4)
  obtain ⟨J, hJA⟩ : 𝔭 ∣ Ideal.span {((P : ℕ) : 𝓞 𝔽)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hMvPolyEq_4)
  have hPair : ¬ J ≤ 𝔭 := by
    intro h
    apply hP
    have : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ 𝔭 ^ 2 := by
      rw [hJA, pow_two]; exact Ideal.mul_mono_right h
    exact this (Ideal.subset_span rfl)
  obtain ⟨j, hjJImpl, hj⟩ := IsConcreteLE.not_le_iff_exists.mp hPair
  have hj0 : ψ j ≠ 0 := fun h => hj (RingHom.mem_ker.mpr h)
  have : Finite (𝓞 𝔽 ⧸ 𝔭) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭 hNeA
  have : Finite ψ.range := Finite.of_equiv _ (RingHom.quotientKerEquivRange ψ).toEquiv
  have hF : IsField ψ.range := Finite.isField_of_domain _
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ψ.range)ˣ)
  have hRangeNeSubtype : (⟨ψ j, j, rfl⟩ : ψ.range) ≠ 0 := fun h => hj0 (congrArg Subtype.val h)
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel hRangeNeSubtype
  obtain ⟨t, ht⟩ := RingHom.mem_range.mp ((g : ψ.range) * u).2
  have hgjAux : ψ (t * j) = (g : ψ.range) := by
    rw [map_mul, ht]
    have := congrArg Subtype.val hu
    simp only [Subring.coe_mul, Subring.coe_one] at this
    rw [Subring.coe_mul, mul_assoc, mul_comm (u : AlgClosZMod P), this, mul_one]
  refine ⟨J, t * j, hJA, hPair, J.mul_mem_left t hjJImpl, ?_, fun x => ?_⟩
  · rw [hgjAux]; exact fun h => g.ne_zero (Subtype.ext h)
  · by_cases hx : ψ x = 0
    · exact ⟨0, by simp [hx]⟩
    · have hxF : (⟨ψ x, x, rfl⟩ : ψ.range) ≠ 0 := fun h => hx (congrArg Subtype.val h)
      obtain ⟨v, hvAux⟩ := hF.mul_inv_cancel hxF
      obtain ⟨k, hk⟩ :=
        (mem_powers_iff_mem_zpowers).mpr (hg (Units.mkOfMulEqOne _ _ hvAux))
      refine ⟨X ^ k, ?_⟩
      have := congrArg (fun w : (ψ.range)ˣ => ((w : ψ.range) : AlgClosZMod P)) hk
      simp only [Units.val_pow_eq_pow_val, Units.val_mkOfMulEqOne, Subring.coe_pow] at this
      simp [map_pow, hgjAux, this]
end Arithmetic.AllDegreesForm
end
end

section -- P.M80448
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
/-- 选取 b 使 aeval b f = 0。 -/ theorem aevalEqCoeff_5 (P : Nat.Primes) (f : ℤ[X]) (hf : f.Monic) (y : AlgClosZMod P)
    (hy : (f.map (Int.castRingHom (AlgClosZMod P))).IsRoot y)
    (hy' : (f.map (Int.castRingHom (AlgClosZMod P))).derivative.eval y ≠ 0) : ∃ b : WittVectorSubfieldCarrier P, aeval b f = 0 ∧ b.coeff 0 = y := by
  have hcc : ∀ (h : ℤ[X]) (b : WittVectorSubfieldCarrier P), ((h.map (Int.castRingHom (WittVectorSubfieldCarrier P))).eval b).coeff 0 =
      (h.map (Int.castRingHom (AlgClosZMod P))).eval (b.coeff 0) := by
    intro h b
    have key := Polynomial.hom_eval₂ h (Int.castRingHom (WittVectorSubfieldCarrier P)) (WittVector.constantCoeff) b
    rw [RingHom.ext_int (WittVector.constantCoeff.comp (Int.castRingHom (WittVectorSubfieldCarrier P)))
      (Int.castRingHom (AlgClosZMod P))] at key
    rw [eval_map, eval_map]
    exact key
  set g : (WittVectorSubfieldCarrier P)[X] := f.map (Int.castRingHom (WittVectorSubfieldCarrier P)) with hg
  obtain ⟨a₀, ha₀⟩ := WittVector.constantCoeff_surjective (p := (P : ℕ)) (R := AlgClosZMod P) y
  have ha₀' : a₀.coeff 0 = y := ha₀
  have h₁ : g.eval a₀ ∈ Ideal.span {((P : ℕ) : WittVectorSubfieldCarrier P)} := by
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, hg, hcc, ha₀']
    exact hy
  have h₂ : IsUnit (Ideal.Quotient.mk (Ideal.span {((P : ℕ) : WittVectorSubfieldCarrier P)}) (g.derivative.eval a₀)) := by
    refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero _ ?_)
    rw [hg, derivative_map, hcc, ha₀', ← derivative_map]
    exact hy'
  obtain ⟨a, ha, haI⟩ := HenselianRing.is_henselian g (hf.map _) a₀ h₁ h₂
  refine ⟨a, ?_, ?_⟩
  · rw [aeval_def, ← eval_map]
    exact ha
  · rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero] at haI
    have hsub : WittVector.constantCoeff (a - a₀) = 0 := haI
    rw [map_sub, sub_eq_zero] at hsub
    rw [← ha₀']
    exact hsub
end Arithmetic.AllDegreesForm
end
end

section -- P.M63563
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
omit [NumberField 𝔽] in
/-- 利用外延性证明 φ = ψ。 -/ theorem mapNatCastCharPEq (P : Nat.Primes) (φ ψ : 𝓞 𝔽 →+* AlgClosZMod P) (J : Ideal (𝓞 𝔽)) (θ : 𝓞 𝔽)
    (hJA : Ideal.span {((P : ℕ) : 𝓞 𝔽)} = RingHom.ker ψ * J) (hθ : θ ∈ J) (hValueNeZero_46 : ψ θ ≠ 0)
    (hgen : ∀ x, ∃ q : ℤ[X], ψ x = ψ (aeval θ q)) (h : φ θ = ψ θ) : φ = ψ := by
  have hP : φ ((P : ℕ) : 𝓞 𝔽) = 0 := by
    rw [map_natCast]
    exact CharP.cast_eq_zero (AlgClosZMod P) (P : ℕ)
  have hprime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hspanA : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ RingHom.ker φ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (RingHom.mem_ker).2 hP
  rw [hJA, hprime.mul_le] at hspanA
  have hle : RingHom.ker ψ ≤ RingHom.ker φ := by
    rcases hspanA with h1 | h2
    · exact h1
    · exact absurd (h ▸ (RingHom.mem_ker).1 (h2 hθ)).symm (Ne.symm hValueNeZero_46)
  have hcomm : ∀ q : ℤ[X], φ (aeval θ q) = ψ (aeval θ q) := by
    intro q
    rw [show φ (aeval θ q) = φ.toIntAlgHom (aeval θ q) from rfl, ← aeval_algHom_apply, show ψ (aeval θ q) = ψ.toIntAlgHom (aeval θ q) from rfl, ← aeval_algHom_apply]
    exact congrArg (fun t => aeval t q) h
  ext x
  obtain ⟨q, hq⟩ := hgen x
  have hmem : x - aeval θ q ∈ RingHom.ker φ := hle ((RingHom.mem_ker).2 (by rw [map_sub, hq, sub_self]))
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
  rw [hmem, hcomm, hq]
end Arithmetic.AllDegreesForm
end
end

section -- P.M76813
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
/-- 改写后证明条件 NumFieldPrimesCond_3。 -/ theorem linearMapCharpolyMonic : NumFieldPrimesCond_3 := by
  intro 𝔽 _ _ P ψ hP
  obtain ⟨J, θ, hJA, hRingHomBound, hθ, hValueNeZero_46, hgen⟩ := idealEqRingHom_2 P ψ hP
  obtain ⟨hr, hd⟩ := linearMapNeZero P ψ J θ hJA hRingHomBound hθ hValueNeZero_46 hgen
  obtain ⟨β, hβ, filter54⟩ := aevalEqCoeff_5 P _ (LinearMap.charpoly_monic _) (ψ θ) hr hd
  obtain ⟨τ, hτ⟩ := existsCharZeroFractionRing P θ (minpolyEqFinrank_2 P θ (ψ θ) hr hd) β hβ
  refine ⟨τ, mapNatCastCharPEq P _ ψ J θ hJA hθ hValueNeZero_46 hgen ?_⟩
  change (τ θ).coeff 0 = ψ θ
  rw [hτ, filter54]
end Arithmetic.AllDegreesForm
end
end

section -- P.M36907
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace BasisENNRealTheory
section Cut
variable {A : AGG} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
/-- 逐点验证SMS.Sub.comap的等式。 -/ private theorem submodSystemEqFlat (X : A.M.Sub ((ι ⊕ κ) × n)) :
    SMS.Sub.comap (matZ ℚ (matrixAux_109 n (inclRightMat ι κ))) X = AGG.flat (AGG.reindexSp (Equiv.sumProdDistrib ι κ n) X) := by
  refine SMS.Sub.aEqB fun y => ?_
  simp only [SMS.Sub.sysActIff, StableProdCongrApplyTheory.arithmeticActionEq_70, MatCalculus.arHom, MatCalculus.iffSub]
  refine Iff.of_eq (congrArg (fun z => z ∈ X.1) ?_)
  funext p
  rcases p with ⟨i | k, c⟩ <;> rfl
/-- 逐点验证AGG.ratIm的等式。 -/ private theorem evalDistinctEqElim (X : A.M.Sub ((ι ⊕ κ) × n)) :
    AGG.ratIm (matrixAux_109 n (projLeftMat ι κ)) X = AGG.firstProj (AGG.reindexSp (Equiv.sumProdDistrib ι κ n) X) := by
  refine SMS.Sub.aEqB fun y => ?_
  dsimp only [AGG.ratIm]
  rw [SMS.Sub.specIffTop, SMS.Sub.specIffTop]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun q => x ((Equiv.sumProdDistrib ι κ n).symm q), MatCalculus.iffSub.2 (by simpa using hx), ?_⟩
    funext ⟨i, c⟩
    simp [StableProdCongrApplyTheory.arithmeticActionEq_70, MatCalculus.arEqInl]
  · rintro ⟨x, hx, rfl⟩
    rw [MatCalculus.iffSub] at hx
    refine ⟨_, hx, ?_⟩
    funext ⟨i, c⟩
    simp [StableProdCongrApplyTheory.arithmeticActionEq_70, MatCalculus.arEqInl]
end Cut
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumFieldPrimesPlaceDegData A F} (parAux_2 : NumFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]
/-- 逐点验证左端表达式等于 2 * finrank ℚ F * B.rankLeMinpoly t S。 -/ private theorem finrankEq_48 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.globalDefect (matrixAux_109 (ComputableIrr F) t) (subAux_51 parAux_2 e S) = 2 * finrank ℚ F * B.rankLeMinpoly t S := by
  simp only [AGG.globalDefect, AGG.toRealE, matrixEqFinrank_3, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, NumFieldPrimesPlaceDegData.rankLeMinpoly, ← tsum_mul_left]
  congr 1
  funext ℓ
  ring
/-- 给出 degFinrank 的逐点定义。 -/ def degFinrank (d : ArakDeg A) (he : ReprExpCond e) : NumFieldDegSubDegData d B where
  deg S := d.deg (subAux_51 parAux_2 e S) / (2 * finrank ℚ F)
  summable t S hS := StableProdCongrApplyTheory.summRankNe parAux_2 d t S hS
  nonpos S hS := div_nonpos_of_nonpos_of_nonneg (d.nonpos _ (wordAux_2 parAux_2 e hS)) (by positivity)
  dirSubmodules S S' hS hS' := by
    rw [directSumSubmodsEqEquiv_2, d.reindex _ _ (AGG.smsSubmodules (wordAux_2 parAux_2 e hS) (wordAux_2 parAux_2 e hS')),
      d.directSum _ _ (wordAux_2 parAux_2 e hS) (wordAux_2 parAux_2 e hS'), add_div]
  reindex f S hS := by
    rw [matrixEqProdCongr, d.reindex _ _ (wordAux_2 parAux_2 e hS)]
  act g := fun S hS => by
    rw [actEq_8, d.act _ _ (wordAux_2 parAux_2 e hS)]
  evalNe g S hS hg := by
    have hD := StableProdCongrApplyTheory.finrankStrictBound_4 (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have : Nonempty (ComputableIrr F) := ⟨Sum.inl ⟨0, Module.finrank_pos⟩⟩
    have h := d.ratIm (matrixAux_109 (ComputableIrr F) g) (subAux_51 parAux_2 e S) (wordAux_2 parAux_2 e hS)
      (StableProdCongrApplyTheory.injectiveMulVec_6 hg)
    rw [← matrixEqEvalDistinct_2, StableProdCongrApplyTheory.leAntisymmSupLeEq_3, StableProdCongrApplyTheory.cardEq_50,
      finrankEq_48, finrankEq_10, Fintype.card_sum, Fintype.card_fin] at h
    push_cast at h
    rw [div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  cut S hS := by
    have hD := StableProdCongrApplyTheory.finrankStrictBound_4 (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have hX := wordAux_2 parAux_2 e hS
    have h := d.cut _ (AGG.sub16 (reindexMat ℚ (Equiv.sumProdDistrib _ _ (ComputableIrr F))) hX)
    rw [d.reindex _ _ hX, StableProdCongrApplyTheory.equivEq_11, finrankEq_48, ← submodSystemEqFlat,
      ← evalDistinctEqElim, ← comapSubmodEqSubmodSystem, ← matrixEqEvalDistinct_2] at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] at h ⊢
    rw [← add_div, div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  matrixSub_7 g S c hS hg hc := degBoundAux_9 parAux_2 e d he g S c hS hg hc
  hDegEq U hU := by
    rw [submodSystemEq_25, MatCalculus.subEqDeg d _ _ fun _ => hU]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    have hD := StableProdCongrApplyTheory.finrankStrictBound_4 (𝔽 := F)
    push_cast
    field_simp
    ring
/-- 求出 (degFinrank parAux_2 e d he).deg S 的等价表达式。 -/ theorem degFinrankEqDeg (d : ArakDeg A) (he : ReprExpCond e) (S : B.M.Sub ι) :
    (degFinrank parAux_2 e d he).deg S = d.deg (subAux_51 parAux_2 e S) / (2 * finrank ℚ F) := rfl
end BasisENNRealTheory
end Arithmetic.AllDegreesForm
end
end

section -- P.M03700
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace BasisENNRealTheory
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumFieldPrimesPlaceDegData A F} {e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F)}
/-- 给出 lamBinEnt (m * (2 * n)) 的上界。 -/ private theorem mulLeLog_12 (m n : ℕ) (hn : 0 < n) :
    lamBinEnt (m * (2 * n)) ≤ 2 * n * (lamBinEnt m + m * (1 + Real.log n)) := by
  unfold lamBinEnt
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have diffExp : Real.log (2 * ((m * (2 * n) : ℕ) : ℝ)) = Real.log 2 + Real.log (2 * m) + Real.log n := by
    push_cast
    rw [show (2 : ℝ) * (m * (2 * n)) = 2 * (2 * m) * n by ring, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  rw [diffExp]
  have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  have hmn : (0 : ℝ) ≤ m * n := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2 hmn]
/-- 给出 (matrixAux_198 e t k i).natAbs 的上界。 -/ private theorem natAbsLeExp_2 (he : ReprExpCond e) {ι κ : Type}
    (t : Matrix κ ι (𝓞 F)) {c : ℝ} (ht : ∀ k i, varLocalHeight (t k i) ≤ c) (k : κ × ComputableIrr F) (i : ι × ComputableIrr F) :
    (matrixAux_198 e t k i).natAbs ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
  have hh : house ((t k.1 i.1 : 𝓞 F) : F) ≤ Real.exp (varLocalHeight (t k.1 i.1)) := by
    rw [varLocalHeight, Real.exp_log (by positivity)]
    exact le_max_right _ _
  have h := (matrixExp e he t k i).trans
    (mul_le_mul_of_nonneg_left (hh.trans (Real.exp_le_exp.2 (ht k.1 i.1))) (Real.exp_pos _).le)
  rw [← Real.exp_add, add_comm (8 * _)] at h
  have h' : ((matrixAux_198 e t k i).natAbs : ℝ) ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h.trans (Nat.le_ceil _)
  exact_mod_cast h'
/-- 给出 Real.log (⌈Real.exp x⌉₊ : ℝ) 的上界。 -/ private theorem logBd106 {x : ℝ} (hx : 0 ≤ x) : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ x + Real.log 2 := by
  have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (by linarith)
  have hle : (⌈Real.exp x⌉₊ : ℝ) ≤ 2 * Real.exp x := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans h1)
    linarith
  calc Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ Real.log (2 * Real.exp x) := Real.log_le_log hpos hle
    _ = x + Real.log 2 := by rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne', Real.log_exp, add_comm]
/-- 清除分母后证明关于矩阵的断言。 -/ theorem finrankFinrankPos_15 (d : ArakDeg A) (rkEqSm : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (he : ReprExpCond e) :
    MatrixSubCond_2 (degFinrank rkEqSm.toNumFieldBasisFinrankActData_2 e d he) := by
  intro ι κ _ _ t S c s hS hc ht
  set parAux_2 := rkEqSm.toNumFieldBasisFinrankActData_2
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD' : (finrank ℚ F : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  set Y := subAux_51 parAux_2 e S
  have hY : A.StepGen Y := wordAux_2 parAux_2 e hS
  have hsum := d.summable (matrixAux_198 e t) Y hY
  have hidx : ∀ ℓ, A.localReal ℓ (matrixAux_198 e t) Y = 2 * ((finrank ℚ F : ℝ≥0∞) * B.relGrpOver_4 ℓ t S) := fun ℓ => by
    rw [matrixEqMul_32, primesMatrix_4 rkEqSm]
  have hfin : ∀ ℓ, B.relGrpOver_4 ℓ t S ≠ ∞ := fun ℓ htop => AGG.matNe ℓ hsum (by
    rw [hidx, htop, ENNReal.mul_top hD', ENNReal.mul_top two_ne_zero])
  refine ⟨hfin, ?_⟩
  have hRealEqTrue : ∀ ℓ, A.localDefect ℓ (matrixAux_198 e t) Y = 2 * finrank ℚ F * (B.relGrpOver_4 ℓ t S).toReal := fun ℓ => by
    rw [AGG.toRealE, hidx, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, mul_assoc]
  have hs : ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (matrixAux_198 e t) Y ≤ A.globalDefect (matrixAux_198 e t) Y := (AGG.summGtLog hsum).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs' : ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (matrixAux_198 e t) Y = 2 * finrank ℚ F * ∑ ℓ ∈ s, Real.log ℓ * (B.relGrpOver_4 ℓ t S).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [hRealEqTrue]
    ring
  set x : ℝ := c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2
  have hx : 0 ≤ x := by positivity
  have hq : ⌈Real.exp x⌉₊ ≠ 0 := (Nat.ceil_pos.2 (Real.exp_pos x)).ne'
  have hvol := MatCalculus.intLeEvalNe d hY hq (natAbsLeExp_2 he t ht)
  rw [ArakDeg.intDefect, ← submodSystemEqMatrix parAux_2 e t S, ← subEqEvalDistinct parAux_2 e t S, finrankEq_10] at hvol
  have diffExp := logBd106 hx
  have hl : Real.log 2 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 := by
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
    have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_natCast_nonneg _
    nlinarith
  have logAux_150 : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ c + logFinrank_6 F := by
    unfold logFinrank_6
    linarith
  have hlg := FMS.valNonneg5 (S.map (mvPolyFractionRing t) : B.M.Sub κ)
  have hprodA := mul_le_mul_of_nonneg_left logAux_150 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ F) hlg)
  have hcard : Fintype.card (ι × ComputableIrr F) + Fintype.card (κ × ComputableIrr F) = (Fintype.card ι + Fintype.card κ) * (2 * finrank ℚ F) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring
  have hmgAux := mulLeLog_12 (Fintype.card ι + Fintype.card κ) (finrank ℚ F) Module.finrank_pos
  rw [← hcard] at hmgAux
  push_cast at hmgAux
  simp only [degFinrankEqDeg]
  set D : ℝ := (finrank ℚ F : ℝ)
  set σ := ∑ ℓ ∈ s, Real.log ℓ * (B.relGrpOver_4 ℓ t S).toReal
  set R := FMS.rank (S.map (mvPolyFractionRing t) : B.M.Sub κ) * (c + logFinrank_6 F) +
      2 * (lamBinEnt (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))
  have key : 2 * D * (d.deg Y / (2 * D) - d.deg (subAux_51 parAux_2 e (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) ⊥)) / (2 * D) -
      d.deg (subAux_51 parAux_2 e (S.map (mvPolyFractionRing t))) / (2 * D) + σ) ≤ 2 * D * R := by
    have e1 : 2 * D * (d.deg Y / (2 * D) - d.deg (subAux_51 parAux_2 e (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) ⊥)) / (2 * D) -
        d.deg (subAux_51 parAux_2 e (S.map (mvPolyFractionRing t))) / (2 * D) + σ) = d.deg Y - d.deg (subAux_51 parAux_2 e (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) ⊥)) -
        d.deg (subAux_51 parAux_2 e (S.map (mvPolyFractionRing t))) + 2 * D * σ := by
      field_simp
    rw [e1]
    have eRImpl : 2 * D * R = 2 * D * FMS.rank (S.map (mvPolyFractionRing t) : B.M.Sub κ) * (c + logFinrank_6 F) +
        2 * (2 * D * (lamBinEnt (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))) := by
      ring
    rw [eRImpl]
    linarith
  exact le_of_mul_le_mul_left key (by positivity)
end BasisENNRealTheory
end Arithmetic.AllDegreesForm
end
end

section -- P.M25882
noncomputable section
namespace Arithmetic.AllDegreesForm
/-- 由 _A 推出 NumFieldBasisCond_3。 -/ theorem degFinrank_2 : NumFieldBasisCond_3 := fun _A d _F _ _ _ω e _B he rkEqSm =>
  ⟨BasisENNRealTheory.degFinrank rkEqSm.toNumFieldBasisFinrankActData_2 e d he, BasisENNRealTheory.finrankFinrankPos_15 d rkEqSm he⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M87854
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
/-- 根据条件分段定义 mat255。 -/ private def mat255 {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (ι : Type) [DecidableEq ι] :
    Matrix ι (ι × n) 𝔽 := Matrix.of fun i p => if i = p.1 then b p.2 else 0
/-- 证明矩阵的等式。 -/ private theorem restrictRationalBlockDiagonal {𝔽 n ι κ : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n]
    (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℚ) : funcGtCardEq b (t.map (algebraMap ℚ 𝔽)) = Matrix.blockDiagonal fun _ : n => t := BasisProd.mat234 b t
/-- 利用外延性证明矩阵的等式。 -/ private theorem submodSystemEq_50 {M : FMS.{0} ℚ} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq J]
    (t : Matrix κ ι ℚ) (B : M.Sub κ) : (SMS.Sub.pi fun _ : J => B).comap (Matrix.blockDiagonal fun _ : J => t) = SMS.Sub.pi fun _ : J => B.comap t :=
  SMS.Sub.ext fun x => by simp only [SMS.Sub.sysActIff, SMS.Sub.smsIff, BasisProd.arAct46]
namespace NumFieldBasisFinrankActData
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω)
/-- 给出 (0 : ℝ) 的上界。 -/ private theorem cardPos : (0 : ℝ) < Fintype.card (Fin (finrank ℚ 𝔽)) := by
  rw [Fintype.card_fin]; exact_mod_cast Module.finrank_pos
/-- 改写后证明 E.st.e ι S ≤ E.st.e ι T ↔ S ≤ T。 -/ private theorem iffOrderHomClassMono {ι : Type} [Fintype ι] {S T : E.B.M.Sub ι} : E.st.e ι S ≤ E.st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (E.st.e ι) h⟩
  have h1 : E.st.e ι (S ⊓ T) = E.st.e ι S := by rw [map_inf, inf_eq_left.2 h]
  have h2 : FMS.rank (S ⊓ T) = FMS.rank S := by
    have h3 := congrArg FMS.rank h1
    rw [E.st.logAbs, E.st.logAbs] at h3
    exact mul_left_cancel₀ cardPos.ne' h3
  exact inf_eq_left.1 (inf_le_left.eq_of_not_lt fun hlt => (FMS.strictrank hlt).ne h2)
/-- 由双向不等式得到 (E.st.e ι) 的单射性。 -/ private theorem injectiveAux_7 {ι : Type} [Fintype ι] : Function.Injective (E.st.e ι) := fun _ _ h =>
  le_antisymm (E.iffOrderHomClassMono.1 h.le) (E.iffOrderHomClassMono.1 h.ge)
/-- 改写后证明 E.ext ι ⊥ = ⊥。 -/ private theorem botEq_17 {ι : Type} [Fintype ι] : E.ext ι ⊥ = ⊥ :=
  E.injectiveAux_7 (by rw [map_bot (E.st.e ι), E.zEqW]; exact SMS.Sub.subEqBot10)
/-- 求出 E.ext ι (U ⊓ V) 的等价表达式。 -/ private theorem algebraMapEq_42 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊓ V) = E.ext ι U ⊓ E.ext ι V :=
  E.injectiveAux_7 (by rw [map_inf (E.st.e ι), E.zEqW, E.zEqW, E.zEqW]; exact SMS.Sub.subE8 (fun _ => U) fun _ => V)
/-- 求出 E.ext ι (U ⊔ V) 的等价表达式。 -/ private theorem injectiveMapSupEq {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊔ V) = E.ext ι U ⊔ E.ext ι V :=
  E.injectiveAux_7 (by rw [map_sup (E.st.e ι), E.zEqW, E.zEqW, E.zEqW]; exact SMS.Sub.sub10 (fun _ => U) fun _ => V)
/-- 求出 E.ext κ (U.map t) 的等价表达式。 -/ private theorem evalEqEq_2 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub ι) :
    E.ext κ (U.map t) = (E.ext ι U).map (t.map (algebraMap ℚ 𝔽)) := E.injectiveAux_7 (by rw [E.st.map, E.zEqW, E.zEqW, restrictRationalBlockDiagonal, BasisProd.subE30])
/-- 求出 E.ext ι (U.comap t) 的等价表达式。 -/ private theorem comapSubmodEq_51 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub κ) :
    E.ext ι (U.comap t) = (E.ext κ U).comap (t.map (algebraMap ℚ 𝔽)) :=
  E.injectiveAux_7 (by rw [E.st.comap, E.zEqW, E.zEqW, restrictRationalBlockDiagonal, submodSystemEq_50])
/-- 利用外延性证明 FMS.rank (E.ext ι U) = FMS.rank U。 -/ private theorem keySumConstEq {ι : Type} [Fintype ι] (U : A.M.Sub ι) : FMS.rank (E.ext ι U) = FMS.rank U := by
  have h := E.st.logAbs (E.ext ι U)
  rw [E.zEqW, FMS.smsEqSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ cardPos.ne' h).symm
/-- 求出 RLat.rkDist (E.ext ι U) (E.ext ι V) 的等价表达式。 -/
private theorem reprEq {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : RLat.rkDist (E.ext ι U) (E.ext ι V) = RLat.rkDist U V := by
  rw [RLat.rkDist, RLat.rkDist, ← E.injectiveMapSupEq, ← E.algebraMapEq_42, FMS.subCardEq, FMS.subCardEq, FMS.subCardEq, FMS.subCardEq, E.keySumConstEq, E.keySumConstEq]
/-- 改写后证明 S.map (c • (1 : Matrix ι ι 𝔽)) ≤ S。 -/ private theorem matrixLeS_2 {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝔽) (S : E.B.M.Sub ι) :
    S.map (c • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [actE, arEqEval]
  exact S.1.smul_mem c hx
/-- 改写后证明和式的等式。 -/ private theorem reprEq_26 {n : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (j k : n) :
    ∑ m, b.repr 1 m * b.repr (b j * b m) k = if j = k then 1 else 0 := by
  have h : ∑ m, b.repr 1 m • (b j * b m) = b j := by
    simp_rw [← mul_smul_comm, ← Finset.mul_sum, b.sum_repr, mul_one]
  have h2 := congrArg (fun y => b.repr y k) h
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply] at h2
  exact h2
/-- 求出 (E.ext _ (E.st.e ι S)).map (mat255 E.b ι) 的等价表达式。 -/ private theorem matrixEqS_3 {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) :
    (E.ext _ (E.st.e ι S)).map (mat255 E.b ι) = S := by
  refine E.injectiveAux_7 ?_
  rw [E.st.map, E.zEqW]
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, hvAux, rfl⟩
    have key : APF.arAct A.M.W (funcGtCardEq E.b (mat255 E.b ι)) v = ∑ m, APF.arAct A.M.W (funcGtCardEq E.b (E.b m • (1 : Matrix ι ι 𝔽))) fun p => v (p, m) := by
      funext ⟨i, k⟩
      simp only [arEqSum, Finset.sum_apply, funcGtCardEq, mat255, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply,
        zero_smul, apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    rw [key]
    refine (E.st.e ι S).1.sum_mem fun m _ => ?_
    have hle : (E.st.e ι S).map (funcGtCardEq E.b (E.b m • (1 : Matrix ι ι 𝔽))) ≤ E.st.e ι S := by
      rw [← E.st.map]; exact OrderHomClass.mono _ (E.matrixLeS_2 _ S)
    exact hle ⟨_, SMS.Sub.smsIff.1 hvAux m, rfl⟩
  · refine ⟨fun q => E.b.repr 1 q.2 • x q.1, SMS.Sub.smsIff.2 fun m => (E.st.e ι S).1.smul_mem (E.b.repr 1 m) hx, ?_⟩
    funext ⟨i, k⟩
    simp only [arEqSum, funcGtCardEq, mat255, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul,
      apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, smul_smul, ← Finset.sum_smul]
    simp only [mul_comm _ (E.b.repr 1 _), reprEq_26, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
/-- 用归纳法证明关于维数的断言。 -/ private theorem submodSystemFinrank {ι : Type} [Fintype ι] {S : E.B.M.Sub ι} (h : SMS.GeneratedBy E.B.stepSubsps ι S) :
    SMS.GeneratedBy A.stepSubsps (ι × Fin (finrank ℚ 𝔽)) (E.st.e ι S) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [E.step, E.zEqW]
    exact SMS.GeneratedBy.prodSubms fun _ => SMS.GeneratedBy.gen ⟨x, a, hx, rfl⟩
  | bot => rw [map_bot]; exact SMS.GeneratedBy.bot _
  | inf _ _ a b => rw [map_inf]; exact a.inf b
  | sup _ _ a b => rw [map_sup]; exact a.sup b
  | map t _ a => rw [E.st.map]; exact a.map _
  | comap t _ a => rw [E.st.comap]; exact a.comap _
/-- 用归纳法证明关于SMS.GeneratedBy的断言。 -/ private theorem submodSystem_3 {ι : Type} [Fintype ι] {U : A.M.Sub ι} (h : SMS.GeneratedBy A.stepSubsps ι U) :
    SMS.GeneratedBy E.B.stepSubsps ι (E.ext ι U) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← E.step]
    exact SMS.GeneratedBy.gen ⟨x, a, hx, rfl⟩
  | bot => rw [E.botEq_17]; exact SMS.GeneratedBy.bot _
  | inf _ _ a b => rw [E.algebraMapEq_42]; exact a.inf b
  | sup _ _ a b => rw [E.injectiveMapSupEq]; exact a.sup b
  | map t _ a => rw [E.evalEqEq_2]; exact a.map _
  | comap t _ a => rw [E.comapSubmodEq_51]; exact a.comap _
/-- 选取 S' 使 SMS.GeneratedBy E.B.stepSubsps ι S'。 -/ private theorem smsStrictBd {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ S', SMS.GeneratedBy E.B.stepSubsps ι S' ∧ RLat.rkDist S S' < ε := by
  classical
  obtain ⟨Y, hY, hd⟩ := A.dense _ (E.st.e ι S) ε hε
  refine ⟨(E.ext _ Y).map (mat255 E.b ι), (E.submodSystem_3 hY).map _, ?_⟩
  calc RLat.rkDist S ((E.ext _ Y).map (mat255 E.b ι))
      = RLat.rkDist ((E.ext _ (E.st.e ι S)).map (mat255 E.b ι)) ((E.ext _ Y).map (mat255 E.b ι)) := by
        rw [E.matrixEqS_3]
    _ ≤ RLat.rkDist (E.ext _ (E.st.e ι S)) (E.ext _ Y) := FMS.subBd7 _ _ _
    _ = RLat.rkDist (E.st.e ι S) Y := E.reprEq _ _
    _ < ε := hd
end NumFieldBasisFinrankActData
/-- 由 E 推出 SubCondCond。 -/ theorem submodSystem_10 : SubCondCond := fun _ _ _ _ _ E =>
  ⟨fun _ _ _ h => E.submodSystemFinrank h, fun _ _ _ h => E.submodSystem_3 h, fun _ _ S ε hε => E.smsStrictBd S ε hε⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M52121
namespace Arithmetic.AllDegreesForm
open NumberField Module NumberField.mixedEmbedding modularCard
open scoped nonZeroDivisors
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 求出 minkowskiBound 𝔽 I 的等价表达式。 -/ private lemma minkowskiBoundEqENNReal (I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ) :
    minkowskiBound 𝔽 I = ENNReal.ofReal (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽)) * minkowskiBound 𝔽 1 := by
  rw [minkowskiBound, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis, volume_fundamentalDomain_fractionalIdealLatticeBasis]
  simp only [Units.val_one, map_one, Rat.cast_one, ENNReal.ofReal_one, one_mul, mul_assoc]
/-- 以 (minkowskiBound 𝔽 1).toReal + 1 定义此量。 -/ private noncomputable def minkowskiBoundToReal (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : ℝ :=
  (minkowskiBound 𝔽 1).toReal + 1
/-- 用线性估计证明 1 ≤ minkowskiBoundToReal 𝔽。 -/ private lemma oneBound_144 : 1 ≤ minkowskiBoundToReal 𝔽 := by
  unfold minkowskiBoundToReal
  linarith [ENNReal.toReal_nonneg (a := minkowskiBound 𝔽 1)]
/-- 给出 (1 : ℝ) 的上界。 -/ private lemma normBoundAux_11 {x : 𝓞 𝔽} (hx : x ≠ 0) : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := (Algebra.norm_ne_zero_iff).2 hx
  have : (1 : ℤ) ≤ |Algebra.norm ℤ x| := Int.one_le_abs h
  exact_mod_cast this
/-- 选取 y 使 y ≠ 0。 -/ private lemma yNeHouse {x : 𝓞 𝔽} (hx : x ≠ 0) :
    ∃ y : 𝓞 𝔽, y ≠ 0 ∧ x ∣ y ∧ house (y : 𝔽) ≤ (minkowskiBoundToReal 𝔽 * |((Algebra.norm ℤ x : ℤ) : ℝ)|) ^ ((finrank ℚ 𝔽 : ℝ)⁻¹) := by
  classical
  set N : ℝ := |((Algebra.norm ℤ x : ℤ) : ℝ)| with hXEq_2
  have hN : 1 ≤ N := normBoundAux_11 hx
  set M := minkowskiBoundToReal 𝔽
  have hM : 1 ≤ M := oneBound_144
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  set t : ℝ := (M * N) ^ ((finrank ℚ 𝔽 : ℝ)⁻¹) with htdef
  have ht0Aux : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have htd : t ^ finrank ℚ 𝔽 = M * N := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd.ne', Real.rpow_one]
  have hx' : ((x : 𝔽)) ≠ 0 := by exact_mod_cast hx
  let I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ := Units.mk0 (FractionalIdeal.spanSingleton _ (x : 𝔽)) (by rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hx')
  have habs : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽) : ℚ) : ℝ) = N := by
    rw [Units.val_mk0, FractionalIdeal.absNorm_span_singleton, ← Algebra.coe_norm_int, hXEq_2]
    push_cast
    rfl
  have hvol : minkowskiBound 𝔽 I < MeasureTheory.volume (convexBodyLT 𝔽 fun _ => t.toNNReal) := by
    rw [minkowskiBoundEqENNReal, convexBodyLT_volume, habs, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.toNNReal_pow ht0Aux, htd]
    have hB : minkowskiBound 𝔽 1 ≠ ⊤ := (minkowskiBound_lt_top 𝔽 1).ne
    calc ENNReal.ofReal N * minkowskiBound 𝔽 1 = ENNReal.ofReal (N * (minkowskiBound 𝔽 1).toReal) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hB]
      _ < ENNReal.ofReal (M * N) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          have : M = (minkowskiBound 𝔽 1).toReal + 1 := rfl
          rw [this]
          nlinarith
      _ = 1 * ((M * N).toNNReal : ENNReal) := by rw [one_mul]; rfl
      _ ≤ (convexBodyLTFactor 𝔽 : ENNReal) * ((M * N).toNNReal : ENNReal) := by
          gcongr
          exact_mod_cast one_le_convexBodyLTFactor 𝔽
  obtain ⟨y, hyI, hy0, hyw⟩ := exists_ne_zero_mem_ideal_lt 𝔽 I hvol
  rw [Units.val_mk0, FractionalIdeal.mem_spanSingleton] at hyI
  obtain ⟨z, rfl⟩ := hyI
  have hzx : ((z * x : 𝓞 𝔽) : 𝔽) = z • (x : 𝔽) := by
    rw [Algebra.smul_def]; rfl
  refine ⟨z * x, ?_, dvd_mul_left x z, ?_⟩
  · intro h
    apply hy0
    rw [← hzx, h]
    rfl
  · rw [hzx, house, canonicalEmbedding.norm_le_iff]
    intro φ
    have := hyw (InfinitePlace.mk φ)
    rw [InfinitePlace.apply, Real.coe_toNNReal _ ht0Aux] at this
    exact this.le
/-- 用线性估计证明乘方的等式。 -/ private lemma powEqMul_28 (χ : 𝓞 𝔽 → ℝ) (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    {a : 𝓞 𝔽} (ha : a ≠ 0) : ∀ k : ℕ, χ (a ^ k) = k * χ a
  | 0 => by
      have h := hmul 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at h
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      linarith
  | k + 1 => by
      rw [pow_succ, hmul _ _ (pow_ne_zero k ha) ha, powEqMul_28 χ hmul ha k]
      push_cast
      ring
/-- 改写后证明 intHt q = Real.log |(q : ℝ)|。 -/ private lemma logEq_20 {q : ℤ} (hq : (1 : ℝ) ≤ |(q : ℝ)|) : intHt q = Real.log |(q : ℝ)| := by
  rw [intHt, max_eq_right hq]
/-- 用反证法证明 χ a ≤ c * logNorm a。 -/ private lemma normFinrankBound (χ : 𝓞 𝔽 → ℝ) (c C : ℝ) (hc : 0 ≤ c)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    (hbdAux : ∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * varLocalHeight a + C) {a : 𝓞 𝔽} (ha : a ≠ 0) : χ a ≤ c * logNorm a := by
  set d : ℝ := (finrank ℚ 𝔽 : ℝ)
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  set N : ℝ := |((Algebra.norm ℤ a : ℤ) : ℝ)|
  have hN : 1 ≤ N := normBoundAux_11 ha
  set M := minkowskiBoundToReal 𝔽
  have hM : 1 ≤ M := oneBound_144
  have diffExp : logNorm a = Real.log N / d := by
    rw [logNorm, logEq_20 hN]
  set K : ℝ := c * Real.log M / d + C
  have key : ∀ k : ℕ, (k : ℝ) * (χ a - c * (Real.log N / d)) ≤ K := by
    intro k
    obtain ⟨y, hy0, ⟨z, hz⟩, hy⟩ := yNeHouse (pow_ne_zero k ha)
    have hz0Aux : z ≠ 0 := by rintro rfl; exact hy0 (by rw [hz, mul_zero])
    have h1 : (k : ℝ) * χ a ≤ χ y := by
      rw [hz, hmul _ _ (pow_ne_zero k ha) hz0Aux, powEqMul_28 χ hmul ha k]
      linarith [(hbdAux z hz0Aux).1]
    have integerAux_15 : |((Algebra.norm ℤ (a ^ k) : ℤ) : ℝ)| = N ^ k := by
      rw [map_pow]; push_cast; rw [abs_pow]
    rw [integerAux_15] at hy
    have hMN : 0 < M * N ^ k := by positivity
    have honeA : 1 ≤ (M * N ^ k) ^ d⁻¹ := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hN)) (inv_nonneg.2 hd.le)
    have h2 : varLocalHeight y ≤ (Real.log M + k * Real.log N) / d := by
      rw [varLocalHeight]
      calc Real.log (max 1 (house (y : 𝔽))) ≤ Real.log ((M * N ^ k) ^ d⁻¹) := Real.log_le_log (by positivity) (max_le honeA hy)
        _ = (Real.log M + k * Real.log N) / d := by
            rw [Real.log_rpow hMN, Real.log_mul (by positivity) (by positivity), Real.log_pow]
            field_simp
    have h3 := (hbdAux y hy0).2
    have h4 : c * varLocalHeight y ≤ c * ((Real.log M + k * Real.log N) / d) := mul_le_mul_of_nonneg_left h2 hc
    have : c * ((Real.log M + k * Real.log N) / d) = c * Real.log M / d + k * (c * (Real.log N / d)) := by
      field_simp
    nlinarith
  rw [diffExp]
  -- 假设相反的条件 hlt，以下推出矛盾。
  by_contra hlt
  push Not at hlt
  set ε := χ a - c * (Real.log N / d)
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (K / ε)
  have := key k
  rw [div_lt_iff₀ hε] at hk
  linarith
/-- 由双向不等式得到条件 NumFieldNormFinrankCond_2。 -/ theorem normNormNeZeroIff : NumFieldNormFinrankCond_2 := by
  intro 𝔽 _ _ χ c C hc hmul hbdAux hint a ha
  set n : ℤ := Algebra.norm ℤ a with hn
  have hn0Aux : n ≠ 0 := (Algebra.norm_ne_zero_iff).2 ha
  have hN : (1 : ℝ) ≤ |(n : ℝ)| := normBoundAux_11 ha
  set d : ℕ := finrank ℚ 𝔽 with hd
  have hDPos : 0 < d := Module.finrank_pos
  obtain ⟨b, hb⟩ : a ∣ (n : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hb0Aux : b ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hb
    exact hn0Aux hb
  have hnb : Algebra.norm ℤ b = n ^ (d - 1) := by
    have h := congrArg (Algebra.norm ℤ) hb
    rw [map_mul, ← hn, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank] at h
    have hd' : d = (d - 1) + 1 := (Nat.succ_pred_eq_of_pos hDPos).symm
    rw [← hd, hd', pow_succ'] at h
    exact (mul_left_cancel₀ hn0Aux h).symm
  have hsum : χ a + χ b = c * Real.log |(n : ℝ)| := by
    rw [← hmul a b ha hb0Aux, ← hb, hint n hn0Aux, logEq_20 hN]
  have hMinkowskiBound := normFinrankBound χ c C hc hmul hbdAux hb0Aux
  have hLeRflEq_11 := normFinrankBound χ c C hc hmul hbdAux ha
  have hlb : logNorm b = (((d - 1 : ℕ) : ℝ) * Real.log |(n : ℝ)|) / d := by
    rw [logNorm, hnb, logEq_20 (by push_cast; rw [abs_pow]; exact one_le_pow₀ hN)]
    push_cast
    rw [abs_pow, Real.log_pow]
  have hla : logNorm a = Real.log |(n : ℝ)| / d := by
    rw [logNorm, ← hn, logEq_20 hN]
  rw [hlb] at hMinkowskiBound
  rw [hla] at hLeRflEq_11 ⊢
  have hdR : (0 : ℝ) < d := by exact_mod_cast hDPos
  have hcast : (((d - 1 : ℕ) : ℝ)) = d - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hMinkowskiBound
  have e1 : c * ((((d : ℝ) - 1) * Real.log |(n : ℝ)|) / d) = c * Real.log |(n : ℝ)| - c * (Real.log |(n : ℝ)| / d) := by
    field_simp
  apply le_antisymm hLeRflEq_11
  linarith
end Arithmetic.AllDegreesForm
end

section -- P.M58867
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} {B : NumFieldPrimesPlaceDegData A F}
namespace BasisFinrankSubMixedEmbeddingData
/-- 以 (B.pl ℓ).T.rel X Y 为上界。 -/ theorem primesMatrix (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (X Y : (B.pl ℓ).T.toSMS.Sub ι) : (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y := by
  set P := h.pow ℓ
  have hd : ((Fintype.card (Fin (finrank ℚ F)) : ℕ) : ℝ≥0∞) ≠ 0 := by
    simpa using (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have key := P.rel (B.op ℓ t X) (B.op ℓ t Y)
  rw [h.e_op, h.e_op] at key
  have base := P.rel X Y
  have hle := (A.pl ℓ).T.relBd5 (funcGtCardEq ω t) (P.e ι X) (P.e ι Y)
  rw [← key, ← base] at hle
  exact (ENNReal.mul_le_mul_iff_right hd (ENNReal.natCast_ne_top _)).1 hle
/-- 求出 B.op ℓ t ((B.pl ℓ).T.scale s X) 的等价表达式。 -/
theorem primesMatrix_2 (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (s : ℝ) {X : (B.pl ℓ).T.toSMS.Sub ι} (hX : X ∈ (B.pl ℓ).T.C ι) : B.op ℓ t ((B.pl ℓ).T.scale s X) = (B.pl ℓ).T.scale s (B.op ℓ t X) := by
  set P := h.pow ℓ
  apply (P.e κ).injective
  rw [h.e_op, P.rkEqSm, P.rkEqSm, h.e_op, ← EvalNeZero.mapEqUnits (t := funcGtCardEq ω t) (hX := (P.mem X).1 hX)]
end BasisFinrankSubMixedEmbeddingData
end Arithmetic.AllDegreesForm
end
end

section -- P.M73833
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} {B : NumFieldPrimesPlaceDegData A F}
namespace BasisFinrankSubMixedEmbeddingData
/-- 利用外延性证明 B.IsStable ℓ ((B.pl ℓ).isUnitIffEval y)。 -/
theorem primesMatrixCond (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) (y : B.M.F) (hy : B.IsFinGenerated y) :
    B.IsStable ℓ ((B.pl ℓ).isUnitIffEval y) := by
  intro a
  set v := B.pl ℓ
  set t : Matrix Unit Unit (𝓞 F) := Matrix.of fun _ _ => a
  set P := h.pow ℓ
  have hRangeStepEq := v.isLUB_realizeFilt y.negShift (L2F.rangeAbs hy.1 _)
  change B.op ℓ t (v.realizeFiltration y.negShift).pt.1 ≤ (v.realizeFiltration y.negShift).pt.1
  set N := (v.realizeFiltration y.negShift).pt.1
  have hS : ∀ S, B.op ℓ t (v.realize S) ≤ v.realize S := fun S => by
    rw [← B.realize_eq_pl ℓ S]
    refine (B.matrixSub_2 ℓ t S).trans (B.grpOver ℓ |>.monotone ?_)
    have ht : mvPolyFractionRing t = (algebraMap (𝓞 F) F a) • (1 : Matrix Unit Unit F) := by
      ext i j; simp [t, mvPolyFractionRing]
    rw [ht]
    exact (SMS.Sub.matLeS _ _ S).trans_eq (SMS.Sub.matEqS S)
  have hC : ∀ S, B.op ℓ t (v.realize S) ∈ v.T.C Unit := fun S => by
    rw [P.mem, h.e_op]
    exact (A.pl ℓ).T.map_mem_C _ _ ((P.mem _).1 (v.pure S).1)
  have hX : ∀ β : ℝ, B.op ℓ t (v.T.scale (-β) (v.realize (y.negShift.step β))) ≤ N := fun β => by
    rw [h.primesMatrix_2 ℓ t (-β) (v.pure _).1]
    exact ((v.T.monotoneA (-β) (hC _) (v.pure _).1).2 (hS _)).trans (hRangeStepEq.1 ⟨β, rfl⟩)
  rw [← (P.e Unit).le_iff_le, h.e_op]
  have h1 := ((P.e Unit).isLUB_image' (s := Set.range _)).2 hRangeStepEq
  have h2 := (SMS.Sub.galConnectionSub2 (funcGtCardEq ω t)).isLUB_l_image h1
  refine h2.2 ?_
  rintro _ ⟨_, ⟨_, ⟨β, rfl⟩, rfl⟩, rfl⟩
  rw [← h.e_op, (P.e Unit).le_iff_le]
  exact hX β
end BasisFinrankSubMixedEmbeddingData
end Arithmetic.AllDegreesForm
end
end

section -- P.M14290
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
/-- 由 prime 推出 SubCondCond_2。 -/ theorem primeLift : SubCondCond_2 := fun prime lift _ _ _ =>
  ⟨fun P s => cardLeFinrank_6 P s, fun P => finrankLeCard_6 lift P, fun P a s ha hs => cardLePadicValInt prime P a s ha hs⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M42486
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
omit [NumberField 𝔽] in
/-- 改写后证明左端元素不属于 RingHom.ker (Pair.rkBd ⟨P, τ⟩) ^ 2。 -/ theorem ringHomNotMem (P : Nat.Primes) (τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P) :
    ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.rkBd ⟨P, τ⟩) ^ 2 := by
  intro hP
  have hmapAux : (RingHom.ker (Pair.rkBd ⟨P, τ⟩)).map τ ≤ Ideal.span {((P : ℕ) : WittVectorSubfieldCarrier P)} := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, WittVectorSubfieldCarrier.idealIffCoeff]
    exact RingHom.mem_ker.mp hx
  have hsq : τ ((P : ℕ) : 𝓞 𝔽) ∈ Ideal.span {((P : ℕ) : WittVectorSubfieldCarrier P)} ^ 2 := by
    have h := Ideal.mem_map_of_mem τ hP
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono hmapAux 2 h
  rw [map_natCast, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hsq
  obtain ⟨w, hw⟩ := hsq
  have hz : ((P : ℕ) : WittVectorSubfieldCarrier P).coeff 0 = 0 := (WittVectorSubfieldCarrier.idealIffCoeff P _).mp (Ideal.mem_span_singleton_self _)
  have hNeA : ((P : ℕ) : WittVectorSubfieldCarrier P) ≠ 0 := WittVector.p_nonzero (P : ℕ) _
  have honeA : ((P : ℕ) : WittVectorSubfieldCarrier P) * w = 1 := by
    refine (mul_left_cancel₀ hNeA ?_).symm
    rw [mul_one, ← mul_assoc, ← sq]
    exact hw
  exact (WittVectorSubfieldCarrier.isUnitIffCoeff P _).mp (IsUnit.of_mul_eq_one _ honeA) hz
end Arithmetic.AllDegreesForm
end
end

section -- P.M89822
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.PPM
/-- 逐点验证条件 ArithAllDegreesFormCond_33。 -/ theorem subZeroLeAntisymm : ArithAllDegreesFormCond_33 := by
  intro L _ x y h
  obtain ⟨hxy, hyx⟩ := h
  refine L2F.ext (funext fun a => ?_)
  have h₁ := hxy a
  have h₂ := hyx a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

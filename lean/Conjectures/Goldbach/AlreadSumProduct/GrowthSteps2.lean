import Conjectures.Goldbach.AlreadSumProduct.GrowthSteps
import Conjectures.Goldbach.AlreadSumProduct.UniformEffectiveAlgebra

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

/-! 研究正则参数化在代入和求导下的变化。 -/

/- P.M53352 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases
open MvPolynomial AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond
open Fintype (card)
open scoped Matrix
namespace MvPolyCharZeroCond_2
/-- 给出 (P * Q).det 的等价表达式。 -/ theorem aevalEq_68 {ι κ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]
    (P : Matrix ι κ R) (Q : Matrix κ ι R) :
    (P * Q).det = ∑ J : ι → κ, (∏ i, P i (J i)) * (Q.submatrix J id).det := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Finset.mul_sum, Finset.prod_mul_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr p (Equiv.refl κ)) _ _ fun J => ?_
  have h := (Equiv.prod_comp p (fun i => P i (J (p.symm i)))).symm
  simp only [Equiv.symm_apply_apply] at h
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.symm_apply_apply, h]
  ring
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
/-- 用多元多项式定义 polynomialMvPoly_66。 -/ def polynomialMvPoly_66 (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  f.sum fun n b => Polynomial.monomial n (pderiv k b)
omit [Fintype γ] in
/-- 给出 (polynomialMvPoly_66 k f).coeff n 的等价表达式。 -/ theorem coeffEqPderiv_3 (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (n : ℕ) :
    (polynomialMvPoly_66 k f).coeff n = pderiv k (f.coeff n) := by
  simp only [polynomialMvPoly_66, Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.1 hn, map_zero]
/-- 证明外层次数与各系数的规模界。 -/ theorem boundedDegree_7 {τ : Type} {g g' : ℕ} {f : Polynomial (MvPolynomial τ ℤ)} (hg : g ≤ g')
    (hf : NatDegreeBddDegreeCond g f) : NatDegreeBddDegreeCond g' f :=
  ⟨hf.1.trans hg, fun k => boundedDegree hg (hf.2 k)⟩
omit [Fintype γ] in
/-- 证明外层次数与各系数的规模界。 -/ theorem polynomialNatDegreeLeIffCoeffEq_3 {g : ℕ} {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : NatDegreeBddDegreeCond g f)
    (k : γ ⊕ Fin s) : NatDegreeBddDegreeCond (2 * g) (polynomialMvPoly_66 k f) := by
  refine ⟨?_, fun n => by rw [coeffEqPderiv_3]; exact boundedDegreeMvPoly_5 (hf.2 n) k⟩
  refine (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_).trans (hf.1.trans (by omega))
  rw [coeffEqPderiv_3, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), map_zero]
/-- 证明 (P - Q) 满足规模界 (g + 1)。 -/ theorem boundedDegree_21 {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : BddDegA g P) (hQ : BddDegA g Q) :
    BddDegA (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact boundedDegree_6 hP (boundedDegree_5 hQ)
/-- 用导数定义 polynomialMvPoly_4。 -/ def polynomialMvPoly_4 (k : γ ⊕ Fin s) (l : σ ⊕ Fin r) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  Polynomial.derivative 𝒮.W * (polynomialMvPoly_66 k (𝒮.A l) * 𝒮.B - polynomialMvPoly_66 k 𝒮.B * 𝒮.A l) -
    polynomialMvPoly_66 k 𝒮.W * (Polynomial.derivative (𝒮.A l) * 𝒮.B - Polynomial.derivative 𝒮.B * 𝒮.A l)
/-- 用导数定义 valuationEqSubring。 -/ def valuationEqSubring {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) : S :=
  evalDerivation c t ϑ (𝒮.A l) * evalDerivation c t ϑ 𝒮.B * evalDerivation c t ϑ (Polynomial.derivative 𝒮.W)
omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
/-- 证明 valuationEqSubring 𝒮 c t ϑ l 非零。 -/ theorem conjNeZero {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.Regular c t ϑ)
    (l : σ ⊕ Fin r) : valuationEqSubring 𝒮 c t ϑ l ≠ 0 := by
  obtain ⟨-, hW, hcoAux⟩ := hreg
  have h := div_ne_zero_iff.1 (hcoAux l)
  exact mul_ne_zero (mul_ne_zero h.1 h.2) hW
omit [Fintype σ] [DecidableEq σ] in
/-- 给出 𝒮.valuationEq_9 c t ϑ w l 的等价表达式。 -/ theorem valuationEqEqSum_2 {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.Regular c t ϑ)
    (w : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 c t ϑ w l = (∑ k, w k * evalDerivation c t ϑ (polynomialMvPoly_4 𝒮 k l)) / valuationEqSubring 𝒮 c t ϑ l := by
  obtain ⟨-, hW, hcoAux⟩ := hreg
  obtain ⟨hA, hB⟩ := div_ne_zero_iff.1 (hcoAux l)
  rw [CharZeroIsAlgClosedCond_60.valuationEqEqElim, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [CharZeroIsAlgClosedCond_60.sumPolyAux_2, polynomialMvPoly_4, valuationEqSubring, evalDerivation, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
    polynomialMvPoly_66] at hA hB hW ⊢
  field_simp
  ring
/-- 用导子定义 injEqMap。 -/ def injEqMap {S : Type} [Field S] {n : ℕ} (c : γ → S) (t : Fin s → S) (ϑ : S) (z : Fin n → γ → S) :
    Matrix σ (Fin n ⊕ Fin s) S :=
  Matrix.of fun i => Sum.elim (fun b => ∑ k, z b k * evalDerivation c t ϑ (polynomialMvPoly_4 𝒮 (.inl k) (.inl i)))
    fun j => evalDerivation c t ϑ (polynomialMvPoly_4 𝒮 (.inr j) (.inl i))
omit [Fintype σ] [DecidableEq σ] in
/-- 给出 valuationEq_9 的计算公式。 -/ theorem valuationEqEqElim_2 {S : Type} [Field S] {n : ℕ} {c : γ → S} {t : Fin s → S} {ϑ : S}
    (hreg : 𝒮.Regular c t ϑ) (z : Fin n → γ → S) (y' : Fin n → S) (y : Fin s → S) (i : σ) :
    𝒮.valuationEq_9 c t ϑ (Sum.elim (∑ b, y' b • z b) y) (.inl i) =
      (injEqMap 𝒮 c t ϑ z *ᵥ Sum.elim y' y) i / valuationEqSubring 𝒮 c t ϑ (.inl i) := by
  rw [valuationEqEqSum_2 𝒮 hreg]
  congr 1
  simp only [Matrix.mulVec, dotProduct, injEqMap, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by ring
/-- 证明两组条件等价。 -/ theorem submodMembership_25 {S : Type} [Field S] {n : ℕ} {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.Regular c t ϑ)
    (z : Fin n → γ → S) :
    𝒮.ValEqElimCond c t ϑ z ↔ ∃ J : σ → Fin n ⊕ Fin s, ((injEqMap 𝒮 c t ϑ z).submatrix id J).det ≠ 0 := by
  have hD := conjNeZero 𝒮 hreg
  constructor
  · intro hspanA
    choose y y' hy using fun i' => hspanA (Pi.single i' 1)
    let R : Matrix (Fin n ⊕ Fin s) σ S := Matrix.of fun col i' => Sum.elim (y' i') (y i') col
    have natural41 : injEqMap 𝒮 c t ϑ z * R = Matrix.diagonal fun i => valuationEqSubring 𝒮 c t ϑ (.inl i) := by
      ext i i'
      have h1 := hy i' i
      rw [valuationEqEqElim_2 𝒮 hreg, eq_div_iff (hD _)] at h1
      rw [Matrix.mul_apply, Matrix.diagonal_apply]
      change (injEqMap 𝒮 c t ϑ z *ᵥ Sum.elim (y' i') (y i')) i = _
      rw [← h1, Pi.single_apply]
      split_ifs <;> simp
    have hdetAux : (injEqMap 𝒮 c t ϑ z * R).det ≠ 0 := by
      rw [natural41, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => hD _
    by_contra hallAux
    push Not at hallAux
    apply hdetAux
    rw [← Matrix.det_transpose, Matrix.transpose_mul, aevalEq_68]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [← Matrix.transpose_submatrix, Matrix.det_transpose, hallAux J, mul_zero]
  · rintro ⟨J, hJA⟩ v
    set P := (injEqMap 𝒮 c t ϑ z).submatrix id J
    set u := P⁻¹ *ᵥ fun i => v i * valuationEqSubring 𝒮 c t ϑ (.inl i)
    let x : Fin n ⊕ Fin s → S := fun col => ∑ i, if J i = col then u i else 0
    have hx : injEqMap 𝒮 c t ϑ z *ᵥ x = P *ᵥ u := by
      ext i
      simp only [Matrix.mulVec, dotProduct, x, P, Matrix.submatrix_apply, id, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i' _ => by rw [Finset.sum_ite_eq]; simp
    have hu : P *ᵥ u = fun i => v i * valuationEqSubring 𝒮 c t ϑ (.inl i) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hJA), Matrix.one_mulVec]
    refine ⟨x ∘ Sum.inr, x ∘ Sum.inl, fun i => ?_⟩
    rw [valuationEqEqElim_2 𝒮 hreg, Sum.elim_comp_inl_inr, hx, hu, mul_div_cancel_right₀ _ (hD _)]
/-- 用有限和定义 evalE2。 -/ def evalE2 (n : ℕ) (i : σ) : Fin n ⊕ Fin s → MvPolynomial (Option ((γ ⊕ (Fin n × γ)) ⊕ Fin s)) ℤ :=
  Sum.elim (fun b => ∑ k : γ, X (some (.inl (.inr (b, k)))) *
      rename (Option.map (Sum.map Sum.inl id)) ((optionEquivLeft ℤ _).symm (polynomialMvPoly_4 𝒮 (.inl k) (.inl i))))
    fun j => rename (Option.map (Sum.map Sum.inl id)) ((optionEquivLeft ℤ _).symm (polynomialMvPoly_4 𝒮 (.inr j) (.inl i)))
/-- 用行列式定义 polynomialMvPoly_23。 -/ def polynomialMvPoly_23 {n : ℕ} (J : σ → Fin n ⊕ Fin s) : Polynomial (MvPolynomial ((γ ⊕ (Fin n × γ)) ⊕ Fin s) ℤ) :=
  optionEquivLeft ℤ _ (Matrix.of fun i j => evalE2 𝒮 n i (J j)).det
/-- 给出 evalDerivation 的计算公式。 -/ theorem elimEqSubmatrix {S : Type} [Field S] {n : ℕ} (c : γ → S) (z : Fin n → γ → S) (t : Fin s → S) (ϑ : S)
    (J : σ → Fin n ⊕ Fin s) :
    evalDerivation (Sum.elim c fun p => z p.1 p.2) t ϑ (polynomialMvPoly_23 𝒮 J) = ((injEqMap 𝒮 c t ϑ z).submatrix id J).det := by
  rw [polynomialMvPoly_23, UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.evalDerivationEqAeval_2, AlgHom.map_det]
  congr 1
  ext i j
  have hvAux : (fun o : Option ((γ ⊕ (Fin n × γ)) ⊕ Fin s) => o.elim ϑ (Sum.elim (Sum.elim c fun p => z p.1 p.2) t)) ∘
      Option.map (Sum.map Sum.inl id) = fun o => o.elim ϑ (Sum.elim c t) := by
    funext o
    rcases o with _ | k | k <;> rfl
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, id]
  rcases J j with b | j' <;>
    simp [evalE2, injEqMap, aeval_rename, hvAux, UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.aevalEqEvalDerivation]
/-- 证明外层次数与各系数的规模界。 -/ theorem renameToRingHom_2 {τ τ' : Type} {g : ℕ} (e : τ → τ') {f : Polynomial (MvPolynomial τ ℤ)}
    (hf : NatDegreeBddDegreeCond g f) : NatDegreeBddDegreeCond g (f.map (rename e).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans hf.1, fun k => by
    rw [Polynomial.coeff_map]
    exact boundedDegreeRename (hf.2 k) e⟩
omit [Fintype σ] [DecidableEq σ] in
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeCard_15 {g : ℕ} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (hsize : 𝒮.CardAbs ρ g) (k : γ ⊕ Fin s)
    (l : σ ⊕ Fin r) : BddDegA (12 * g + 5) ((optionEquivLeft ℤ _).symm (polynomialMvPoly_4 𝒮 k l)) := by
  obtain ⟨-, hW, hB, hA, -⟩ := hsize
  have hpiece : ∀ f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), NatDegreeBddDegreeCond (2 * g) f →
      BddDegA (4 * g + 1) ((optionEquivLeft ℤ _).symm f) := fun f hf =>
    boundedDegree (by omega) (UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.boundedDegreeOptionEquivLeft_3 hf)
  have distAux_16 := hpiece _ (UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.polynomialDerivative hW)
  have hdA := hpiece _ (UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.polynomialDerivative (hA l))
  have hdB := hpiece _ (UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.polynomialDerivative hB)
  have hAddEq_12 := hpiece _ (polynomialNatDegreeLeIffCoeffEq_3 hW k)
  have hkA := hpiece _ (polynomialNatDegreeLeIffCoeffEq_3 (hA l) k)
  have hKLePow := hpiece _ (polynomialNatDegreeLeIffCoeffEq_3 hB k)
  have hA' := hpiece _ (boundedDegree_7 (by omega) (hA l))
  have hB' := hpiece _ (boundedDegree_7 (by omega) hB)
  rw [polynomialMvPoly_4]
  simp only [map_sub, map_mul]
  exact boundedDegree (by omega) (boundedDegree_21 (boundedDegree_3 distAux_16 (boundedDegree_21 (boundedDegree_3 hkA hB') (boundedDegree_3 hKLePow hA')))
    (boundedDegree_3 hAddEq_12 (boundedDegree_21 (boundedDegree_3 hdA hB') (boundedDegree_3 hdB hA'))))
/-- 证明外层次数与各系数的规模界。 -/ theorem cardAux_64 {g n : ℕ} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (hsize : 𝒮.CardAbs ρ g)
    (J : σ → Fin n ⊕ Fin s) : NatDegreeBddDegreeCond (card σ * (13 * g + 6 + card σ)) (polynomialMvPoly_23 𝒮 J) := by
  refine optionEquivLeftAux (boundedDegreeCard _ fun i j => ?_)
  simp only [Matrix.of_apply]
  rcases J j with b | j'
  · refine boundedDegree ?_ (boundedDegreeMembership_2 Finset.univ _ fun k _ =>
      boundedDegree_3 (boundedDegreeMvPoly _) (boundedDegreeRename (boundedDegreeCard_15 𝒮 hsize _ _) _))
    have := hsize.1
    rw [Finset.card_univ]
    omega
  · exact boundedDegree (by omega) (boundedDegreeRename (boundedDegreeCard_15 𝒮 hsize _ _) _)
/-- 用多元多项式定义 specialise。 -/ def specialise {n : ℕ} (z : Fin n → γ → ℤ) :
    MvPolynomial ((γ ⊕ (Fin n × γ)) ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ Fin s) ℤ :=
  eval₂Hom C (Sum.elim (Sum.elim (fun k => X (.inl k)) fun p => C (z p.1 p.2)) fun j => X (.inr j))
omit [Fintype γ] in
/-- 证明含导子的等式。 -/ theorem derivationEq_121 {S : Type} [CommRing S] {n : ℕ} (z : Fin n → γ → ℤ) (c : γ → S) (t : Fin s → S) :
    (derivationAux_2 c t).comp (specialise z) = derivationAux_2 (Sum.elim c fun p : Fin n × γ => (z p.1 p.2 : S)) t := by
  refine MvPolynomial.ringHom_ext (fun m => by simp [specialise, derivationAux_2]) fun i => ?_
  rcases i with (k | p) | j <;> simp [specialise, derivationAux_2]
  exact map_intCast (eval₂Hom (Int.castRingHom S) (Sum.elim c t)) _
omit [Fintype γ] in
/-- 化简左端为 evalDerivation c t Θ W。 -/ theorem elimEq_42 {S : Type} [CommRing S] {n : ℕ} (c : γ → S) (u : Fin n × γ → S) (t : Fin s → S) (Θ : S)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalDerivation (Sum.elim c u) t Θ (W.map (rename (Sum.map Sum.inl id)).toRingHom) = evalDerivation c t Θ W := by
  unfold evalDerivation
  rw [Polynomial.eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun m => by simp [derivationAux_2]) fun i => ?_
  rcases i with k | j <;> simp [derivationAux_2]
omit [Fintype γ] in
/-- 证明条件 DegreeEvalDerivationCond。 -/ theorem elimGtRename {S : Type} [CommRing S] {n : ℕ} (z : Fin n → γ → ℤ) {c : γ → S} {t : Fin s → S} {Θ : S}
    {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hW : W.Monic) (hminAux : MvPolyPolyRootClsData.DegreeEvalDerivationCond c t Θ W) :
    MvPolyPolyRootClsData.DegreeEvalDerivationCond (Sum.elim c fun p : Fin n × γ => (z p.1 p.2 : S)) t Θ (W.map (rename (Sum.map Sum.inl id)).toRingHom) := by
  intro f hf oneLeExpExp k
  have hcomp := derivationEq_121 z c t
  have h1 := hminAux (f.map (specialise z)) (Polynomial.degree_map_le.trans_lt (hf.trans_eq (hW.degree_map _)))
    (by rw [evalDerivation, Polynomial.eval₂_map, hcomp]; exact oneLeExpExp) k
  rwa [Polynomial.coeff_map, ← RingHom.comp_apply, hcomp] at h1
/-- 证明左端非零。 -/ theorem algebraMapNeZero_14 {τ K E : Type} [Field K] [CharZero K] [Field E] [CharZero E] (c : τ → ℚ)
    {W : Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ)} (f : Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ)) (hW : W.Monic)
    {T : Fin s → K} {Θ : K} (hT : AlgebraicIndependent ℚ T) (oneLeExpExp : evalDerivation (algebraMap ℚ K ∘ c) T Θ W = 0)
    (hminAux : MvPolyPolyRootClsData.DegreeEvalDerivationCond (algebraMap ℚ K ∘ c) T Θ W) {t₀ : Fin s → E} {germAux_16 : E}
    (monic36 : evalDerivation (algebraMap ℚ E ∘ c) t₀ germAux_16 W = 0) (hf₀ : evalDerivation (algebraMap ℚ E ∘ c) t₀ germAux_16 f ≠ 0) :
    evalDerivation (algebraMap ℚ K ∘ c) T Θ f ≠ 0 := by
  intro hf
  have hdivAux := Polynomial.modByMonic_add_div f W
  have hR : evalDerivation (algebraMap ℚ K ∘ c) T Θ (Polynomial.modByMonic f W) = 0 := by
    have h1 := congrArg (evalDerivation (algebraMap ℚ K ∘ c) T Θ) hdivAux
    simp only [evalDerivation, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h1 oneLeExpExp hf ⊢
    rw [oneLeExpExp, hf, zero_mul, add_zero] at h1
    exact h1
  have hsatAux : AevalCond_2 (MvPolyPolyRootClsData.evalEqZero_4 c) (algebraMap ℚ E ∘ c) := fun q hq => by
    have h0 : aeval c q = 0 := RingHom.mem_ker.1 hq
    have h1 := congrArg (algebraMap ℚ E) h0
    rw [map_zero] at h1
    rw [← h1, ← AlgHom.coe_toRingHom, ← AlgHom.coe_toRingHom, ← RingHom.comp_apply]
    congr 1
    exact MvPolynomial.ringHom_ext (fun m => by simp) fun i => by simp
  have hcoefA : ∀ k, derivationAux_2 (algebraMap ℚ E ∘ c) t₀ ((Polynomial.modByMonic f W).coeff k) = 0 := fun k =>
    UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.derivationEqZero c T hT _ t₀ hsatAux
      (hminAux _ (Polynomial.degree_modByMonic_lt f hW) hR k)
  have hRE : evalDerivation (algebraMap ℚ E ∘ c) t₀ germAux_16 (Polynomial.modByMonic f W) = 0 := by
    unfold evalDerivation
    rw [Polynomial.eval₂_eq_sum_range]
    exact Finset.sum_eq_zero fun k _ => by rw [hcoefA k, zero_mul]
  apply hf₀
  have h2 := congrArg (evalDerivation (algebraMap ℚ E ∘ c) t₀ germAux_16) hdivAux
  simp only [evalDerivation, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h2 monic36 hRE ⊢
  rw [← h2, hRE, monic36, zero_mul, add_zero]
/-- 估计 n * (13 * g + 6 + n) + (g + n * g) 的上界。 -/ theorem addBound_68 {a g n : ℕ} (hn : n ≤ a) : n * (13 * g + 6 + n) + (g + n * g) ≤ arithmeticAux a g := by
  have hy : 2 ≤ a + g + 2 := by omega
  have h9Aux : (a + g + 2) ^ 9 ≤ arithmeticAux a g := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h7 : 2 ^ 7 ≤ (a + g + 2) ^ 7 := Nat.pow_le_pow_left hy 7
  have hsplit : (a + g + 2) ^ 9 = (a + g + 2) ^ 7 * (a + g + 2) ^ 2 := by ring
  have hsq : n * (13 * g + 6 + n) + (g + n * g) ≤ 2 ^ 7 * (a + g + 2) ^ 2 := by
    have := Nat.mul_le_mul_right g hn
    have := Nat.mul_le_mul_right (13 * g + 6 + n) hn
    nlinarith
  calc n * (13 * g + 6 + n) + (g + n * g) ≤ 2 ^ 7 * (a + g + 2) ^ 2 := hsq
    _ ≤ (a + g + 2) ^ 7 * (a + g + 2) ^ 2 := Nat.mul_le_mul_right _ h7
    _ ≤ arithmeticAux a g := hsplit ▸ h9Aux
/-- 证明 G^[3] (G g) ≤ G^[6] g。 -/ theorem powLeSize {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (g : ℕ) : G^[3] (G g) ≤ G^[6] g := by
  have hself : ∀ b, b ≤ G b := fun b => by
    have := UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.powBoundAux_50 hG b
    nlinarith
  calc G^[3] (G g) = G^[4] g := (Function.iterate_succ_apply G 3 g).symm
    _ ≤ G^[4] (G^[2] g) := (hG.1.iterate 4) ((hself g).trans (hself (G g)))
    _ = G^[6] g := (Function.iterate_add_apply G 4 2 g).symm
end MvPolyCharZeroCond_2
open MvPolyCharZeroCond_2 in
/-- 证明条件 MonotoneCondCond_11。 -/ theorem hnormHcard : MonotoneCondCond_11 := by
  intro a G hG hnorm γ σ _ _ _ s r g 𝒮 ρ c t ϑ H K _ _ T Θ hcard hsize hH hc hreg hT oneLeExpExp hminAux E _ _ z t₀ germAux_16 h hz
    hspecAux_2 hSubmodEqTop
  set ctbleAlgNums : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with hBddDeg3
  have hmapAux : ∀ (F : Type) [Field F] [CharZero F], algebraMap ℚ F ∘ ctbleAlgNums =
      Sum.elim (algebraMap ℚ F ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : F) := by
    intro F _ _
    rw [hBddDeg3, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, hJA⟩ := (submodMembership_25 𝒮 hspecAux_2 _).1 hSubmodEqTop
  have hE : evalDerivation (algebraMap ℚ E ∘ ctbleAlgNums) t₀ germAux_16 (polynomialMvPoly_23 𝒮 J) ≠ 0 := by
    rw [hmapAux E]
    exact (elimEqSubmatrix 𝒮 _ (fun b k => (z b k : E)) t₀ germAux_16 J).trans_ne hJA
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have hAlgebraMapNeNeEq : evalDerivation (algebraMap ℚ K ∘ ctbleAlgNums) T Θ W' = 0 := by
    rw [hmapAux K, elimEq_42]
    exact oneLeExpExp
  have hMinpolyEq_12 : MvPolyPolyRootClsData.DegreeEvalDerivationCond (algebraMap ℚ K ∘ ctbleAlgNums) T Θ W' := by
    rw [hmapAux K]
    exact elimGtRename z 𝒮.monic hminAux
  have withTopAux_5 : evalDerivation (algebraMap ℚ E ∘ ctbleAlgNums) t₀ germAux_16 W' = 0 := by
    rw [hmapAux E, elimEq_42]
    exact hspecAux_2.1
  have hK := algebraMapNeZero_14 ctbleAlgNums (polynomialMvPoly_23 𝒮 J) (𝒮.monic.map _) hT hAlgebraMapNeNeEq hMinpolyEq_12 withTopAux_5 hE
  have hcastAux := addBound_68 (g := g) (show card σ ≤ a by omega)
  have hFAux := hG.2 g
  have hγ := hsize.1
  have hCardEqBy_29 : card (γ ⊕ (Fin (card σ) × γ)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_left (card σ) hγ
    omega
  have hsizeAux_2 : NatDegreeBddDegreeCond (G g) W' := boundedDegree_7 (by nlinarith) (renameToRingHom_2 _ hsize.2.1)
  have hfb : NatDegreeBddDegreeCond (G g) (polynomialMvPoly_23 𝒮 J) := boundedDegree_7 (by omega) (cardAux_64 𝒮 hsize J)
  have hHAux : 1 ≤ H + |h| := by linarith [abs_nonneg h]
  have hc' : ∀ k, ht (ctbleAlgNums k) ≤ H + |h| := by
    rintro (k | p)
    · exact (hc k).trans (by linarith [abs_nonneg h])
    · exact (hz p.1 p.2).trans (by linarith [le_abs_self h])
  have hWLePow : evalDerivation ctbleAlgNums t ϑ W' = 0 := by
    rw [hBddDeg3, elimEq_42]
    exact hreg.1
  rcases hnorm _ s (G g) W' (polynomialMvPoly_23 𝒮 J) ctbleAlgNums (H + |h|) K T Θ t ϑ hCardEqBy_29 (𝒮.monic.map _) hsizeAux_2 hfb hHAux hc' hT hAlgebraMapNeNeEq
    hMinpolyEq_12 hK hWLePow with hrel | hNeA
  · left
    obtain ⟨P, hP, hdegAux, hcoefA, htRank⟩ := hrel
    have hitAux := powLeSize hG g
    refine ⟨P, hP, hdegAux.trans hitAux, fun α => (hcoefA α).trans ?_, htRank⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hitAux) (by linarith)
  · right
    exact (submodMembership_25 𝒮 hreg _).2 ⟨J, (elimEqSubmatrix 𝒮 c (fun b k => (z b k : ℚ)) t ϑ J).symm.trans_ne hNeA⟩
end Arithmetic.Variants.TowerComparisons.SubEqCases
end
end

/- P.M60914 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.CharZeroIsAlgClosedCond_42.DegreeBoundCond
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open Fintype (card)
open Arithmetic.Variants.TowerComparisons.SubEqCases.CharZeroIsAlgClosedCond_42.LocLocalTensorTensorData
section Degrees
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ} (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
  (mat23 : γ → k)
omit [Fintype γ] in
/-- 以 b.totalDegree 作为总次数的上界。 -/ theorem evalLeTotalDegree_4 (b : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (eval₂Hom (Int.castRingHom (MvPolynomial (Option (Fin s)) k))
      (Sum.elim (fun g => C (mat23 g)) (fun i => X (some i))) b).totalDegree ≤ b.totalDegree := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((Int.castRingHom (MvPolynomial (Option (Fin s)) k)) (b.coeff d)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : k →+* MvPolynomial (Option (Fin s)) k), totalDegree_C]
  rw [h1, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => totalDegree_pow _ _).trans ?_)
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd)
  show _ ≤ d i
  calc d i * (Sum.elim (fun g => C (mat23 g)) (fun i => (X (some i) : MvPolynomial (Option (Fin s)) k)) i).totalDegree
      ≤ d i * 1 := by
        gcongr
        rcases i with g | i
        · simp
        · simp [totalDegree_X]
    _ = d i := mul_one _
omit [Fintype γ] in
/-- 证明 (subst mat23 h).totalDegree ≤ e。 -/ theorem totalDegreeBound_2 (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (e : ℕ)
    (he : ∀ n, h.coeff n ≠ 0 → n + (h.coeff n).totalDegree ≤ e) : (subst mat23 h).totalDegree ≤ e := by
  rw [subst, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun n hn => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have hn' := he n (Polynomial.mem_support_iff.mp hn)
  have := evalLeTotalDegree_4 mat23 (h.coeff n)
  have hX : ((X none : MvPolynomial (Option (Fin s)) k) ^ n).totalDegree ≤ n :=
    (totalDegree_pow _ _).trans (by simp [totalDegree_X])
  omega
omit [Fintype γ] in
/-- 证明 (subst mat23 h).totalDegree ≤ 2 * g。 -/ theorem matrixLeMul_17 {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : NatDegreeBddDegreeCond g h) : (subst mat23 h).totalDegree ≤ 2 * g := by
  refine totalDegreeBound_2 mat23 h _ fun n hn => ?_
  have h1 : n ≤ g := (Polynomial.le_natDegree_of_ne_zero hn).trans hh.1
  have h2 := (hh.2 n).1
  omega
omit [Fintype γ] in
/-- 以 2 * g 作为总次数的上界。 -/ theorem matrixLeMul_26 {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : NatDegreeBddDegreeCond g h) : (subst mat23 (Polynomial.derivative h)).totalDegree ≤ 2 * g := by
  refine totalDegreeBound_2 mat23 _ _ fun n hn => ?_
  rw [Polynomial.coeff_derivative] at hn ⊢
  have hn1 : h.coeff (n + 1) ≠ 0 := fun h0 => hn (by simp [h0])
  have h1 : n + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero hn1).trans hh.1
  have h2 : (h.coeff (n + 1) * ((n : MvPolynomial (γ ⊕ Fin s) ℤ) + 1)).totalDegree ≤ g := by
    refine (totalDegree_mul _ _).trans ?_
    have : ((n : MvPolynomial (γ ⊕ Fin s) ℤ) + 1).totalDegree = 0 := by
      rw [show ((n : MvPolynomial (γ ⊕ Fin s) ℤ) + 1) = C ((n : ℤ) + 1) by simp, totalDegree_C]
    rw [this, add_zero]
    exact (hh.2 (n + 1)).1
  omega
/-- 证明 (pderiv m b).totalDegree ≤ b.totalDegree。 -/ theorem pderivEqZero {τ : Type} (m : τ) (b : MvPolynomial τ ℤ) :
    (pderiv m b).totalDegree ≤ b.totalDegree := by
  classical
  conv_lhs => rw [b.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hd))
  change Finsupp.degree (d - Finsupp.single m 1) ≤ Finsupp.degree d
  exact Finsupp.degree_mono tsub_le_self
omit [Fintype γ] in
/-- 化简左端为 pderiv m (h.coeff n)。 -/ theorem sumEqPderiv (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (m : γ ⊕ Fin s) (n : ℕ) :
    (h.sum fun n b => Polynomial.monomial n (pderiv m b)).coeff n = pderiv m (h.coeff n) := by
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
omit [Fintype γ] in
/-- 以 2 * g 作为总次数的上界。 -/ theorem matrixLeMul_21 {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : NatDegreeBddDegreeCond g h)
    (m : γ ⊕ Fin s) : (subst mat23 (h.sum fun n b => Polynomial.monomial n (pderiv m b))).totalDegree ≤ 2 * g := by
  refine totalDegreeBound_2 mat23 _ _ fun n hn => ?_
  rw [sumEqPderiv] at hn ⊢
  have hn1 : h.coeff n ≠ 0 := fun h0 => hn (by simp [h0])
  have h1 : n ≤ g := (Polynomial.le_natDegree_of_ne_zero hn1).trans hh.1
  have h2 := (pderivEqZero m (h.coeff n)).trans (hh.2 n).1
  omega
/-- 估计 (mvPolyAux_657 mat23 ζ h).totalDegree 的上界。 -/ theorem matrixLeMul_24 {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : NatDegreeBddDegreeCond g h)
    (ζ : γ ⊕ Fin s → k) : (mvPolyAux_657 mat23 ζ h).totalDegree ≤ 2 * g := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact matrixLeMul_21 mat23 hh m
omit [Fintype σ] [DecidableEq σ] in
/-- 以 4 * g 作为总次数的上界。 -/ theorem matrixLeMul_28 {g : ℕ} (hW : NatDegreeBddDegreeCond g 𝒮.W) {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : NatDegreeBddDegreeCond g h) (ζ : γ ⊕ Fin s → k) : (polynomialMvPoly_48 𝒮 mat23 ζ h).totalDegree ≤ 4 * g := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have := matrixLeMul_24 mat23 hh ζ
    have := matrixLeMul_26 mat23 hW
    omega
  · refine (totalDegree_mul _ _).trans ?_
    have := matrixLeMul_26 mat23 hh
    have := matrixLeMul_24 mat23 hW ζ
    omega
omit [Fintype γ] [DecidableEq σ] in
/-- 估计 (mvPolyAux_356 𝒮 mat23).totalDegree 的上界。 -/ theorem matrixLeCard_18 {g : ℕ} (hW : NatDegreeBddDegreeCond g 𝒮.W) (hB : NatDegreeBddDegreeCond g 𝒮.B)
    (hA : ∀ l, NatDegreeBddDegreeCond g (𝒮.A l)) : (mvPolyAux_356 𝒮 mat23).totalDegree ≤ (card (σ ⊕ Fin r) + 2) * (2 * g) := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 := totalDegree_mul (subst mat23 (Polynomial.derivative 𝒮.W)) (subst mat23 𝒮.B)
  have h2 := matrixLeMul_26 mat23 hW
  have h3 := matrixLeMul_17 mat23 hB
  have h4 : (∏ l, subst mat23 (𝒮.A l)).totalDegree ≤ card (σ ⊕ Fin r) * (2 * g) := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => matrixLeMul_17 mat23 (hA l)).trans ?_
    simp
  nlinarith
/-- 以 (card (σ ⊕ Fin r) + 2) * (2 * g) 作为总次数的上界。 -/ theorem matrixLeCard_19 {g : ℕ} (hW : NatDegreeBddDegreeCond g 𝒮.W) (hB : NatDegreeBddDegreeCond g 𝒮.B)
    (hA : ∀ l, NatDegreeBddDegreeCond g (𝒮.A l)) (ζ : γ ⊕ Fin s → k) (l : σ ⊕ Fin r) :
    (polynomialMvPoly_24 𝒮 mat23 ζ l).totalDegree ≤ (card (σ ⊕ Fin r) + 2) * (2 * g) := by
  have hN : 1 ≤ card (σ ⊕ Fin r) := Fintype.card_pos_iff.mpr ⟨l⟩
  obtain ⟨N, hN'⟩ : ∃ N, card (σ ⊕ Fin r) = N + 1 := ⟨_, (Nat.sub_add_cancel hN).symm⟩
  refine (totalDegree_mul _ _).trans ?_
  have h1 : (polynomialMvPoly_48 𝒮 mat23 ζ (𝒮.A l) * subst mat23 𝒮.B - polynomialMvPoly_48 𝒮 mat23 ζ 𝒮.B * subst mat23 (𝒮.A l)).totalDegree ≤
      6 * g := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := matrixLeMul_28 𝒮 mat23 hW (hA l) ζ
      have := matrixLeMul_17 mat23 hB
      omega
    · refine (totalDegree_mul _ _).trans ?_
      have := matrixLeMul_28 𝒮 mat23 hW hB ζ
      have := matrixLeMul_17 mat23 (hA l)
      omega
  have h2 : (∏ l' ∈ Finset.univ.erase l, subst mat23 (𝒮.A l')).totalDegree ≤ N * (2 * g) := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun l' _ => matrixLeMul_17 mat23 (hA l')).trans ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hN', smul_eq_mul]
    simp
  rw [hN']
  nlinarith
/-- 估计总次数的上界。 -/ theorem matrixLeCard_20 {g : ℕ} (hW : NatDegreeBddDegreeCond g 𝒮.W) (hB : NatDegreeBddDegreeCond g 𝒮.B)
    (hA : ∀ l, NatDegreeBddDegreeCond g (𝒮.A l)) (I : Fin s → σ ⊕ Fin r) :
    (mvPolyAux_359 𝒮 mat23 I).totalDegree ≤ s * ((card (σ ⊕ Fin r) + 2) * (2 * g)) := by
  rw [mvPolyAux_359, Matrix.det_apply']
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have h0 : ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Option (Fin s)) k).totalDegree = 0 := by
    rw [← map_intCast (C : k →+* MvPolynomial (Option (Fin s)) k), totalDegree_C]
  rw [h0, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => matrixLeCard_19 𝒮 mat23 hW hB hA _ _).trans ?_
  simp
/-- 以 arithmeticAux a g 作为左端的上界。 -/ theorem addBound_559 {a g s N : ℕ} (hs : s ≤ a) (hN : N ≤ a) :
    (N + 2) * (2 * g) + s * ((N + 2) * (2 * g)) ≤ arithmeticAux a g := by
  have h1 : (N + 2) * (2 * g) + s * ((N + 2) * (2 * g)) = (s + 1) * (N + 2) * (2 * g) := by ring
  have h2 : (s + 1) * (N + 2) * (2 * g) ≤ (a + 2) * (a + 2) * ((g + 2) * (g + 2)) := by
    gcongr
    · omega
    · omega
    · nlinarith
  have h3 : (a + 2) * (g + 2) ≤ (a + g + 2) ^ 2 := by nlinarith
  have h4 : (a + 2) * (a + 2) * ((g + 2) * (g + 2)) ≤ (a + g + 2) ^ 4 := by
    calc (a + 2) * (a + 2) * ((g + 2) * (g + 2)) = ((a + 2) * (g + 2)) ^ 2 := by ring
      _ ≤ ((a + g + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = (a + g + 2) ^ 4 := by ring
  have h5 : (a + g + 2) ^ 4 ≤ (a + g + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  rw [h1]
  exact h2.trans (h4.trans (h5.trans (le_of_eq rfl)))
/-- 证明所列各项总次数条件。 -/ theorem matrixBound_87 {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {a g : ℕ} (hg : 𝒮.CardAbs ρ g) (hs : s ≤ card σ)
    (ha : card σ + r ≤ a) (derivationMvPoly : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    (subst mat23 𝒮.W).totalDegree ≤ arithmeticAux a g ∧ (mvPolyAux_356 𝒮 mat23 * mvPolyAux_359 𝒮 mat23 I).totalDegree ≤ arithmeticAux a g ∧
      (mvPolyAux_352 𝒮 mat23 derivationMvPoly I l).totalDegree ≤ arithmeticAux a g := by
  obtain ⟨-, hW, hB, hA, -⟩ := hg
  have hN : card (σ ⊕ Fin r) ≤ a := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hcastAux := addBound_559 (g := g) (hs.trans (by omega)) hN
  have hD := matrixLeCard_18 𝒮 mat23 hW hB hA
  have hM := fun I => matrixLeCard_20 𝒮 mat23 hW hB hA I
  have hL := fun ζ l => matrixLeCard_19 𝒮 mat23 hW hB hA ζ l
  refine ⟨?_, ?_, ?_⟩
  · refine (matrixLeMul_17 mat23 hW).trans (le_trans ?_ hcastAux)
    nlinarith
  · exact (totalDegree_mul _ _).trans ((add_le_add hD (hM I)).trans hcastAux)
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans ((add_le_add (hL _ l) (hM I)).trans hcastAux)
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      exact (totalDegree_mul _ _).trans ((add_le_add (hL _ (I i)) (hM _)).trans hcastAux)
end Degrees
end Arithmetic.Variants.TowerComparisons.SubEqCases.CharZeroIsAlgClosedCond_42.DegreeBoundCond
end
end

/- P.M28443 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.CharZeroIsAlgClosedCond_42
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open Fintype (card)
open Arithmetic.Variants.TowerComparisons.SubEqCases.CharZeroIsAlgClosedCond_42.LocLocalTensorTensorData Arithmetic.Variants.TowerComparisons.SubEqCases.CharZeroIsAlgClosedCond_42.DegreeBoundCond Arithmetic.Variants.TowerComparisons.SubEqCases.CharZeroIsAlgClosedCond_42.FilterH
section MvPowerSeriesCond
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ}
  (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (mat23 : γ → k)
/-- 用导子定义 mvPolyAux_922。 -/ def mvPolyAux_922 (derivationMvPoly : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Option (Fin s → σ ⊕ Fin r) → MvPolynomial (Option (Fin s)) k :=
  fun o => Option.elim o (mvPolyAux_352 𝒮 mat23 derivationMvPoly I l) fun I' => mvPolyAux_356 𝒮 mat23 * mvPolyAux_359 𝒮 mat23 I'
/-- 用积定义 mvPolyAux_807。 -/ def mvPolyAux_807 (I : Fin s → σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k := mvPolyAux_356 𝒮 mat23 * mvPolyAux_359 𝒮 mat23 I
omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
/-- 化简左端为 aeval (val4 t ϑ) p。 -/ theorem optionEquivLeftEqAeval_4 {S : Type} [CommRing S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (p : MvPolynomial (Option (Fin s)) k) :
    (optionEquivLeft k (Fin s) p).eval₂ (aeval t).toRingHom ϑ = aeval (val4 t ϑ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p n hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases n with
    | none => simp [optionEquivLeft_X_none, val4]
    | some i => simp [optionEquivLeft_X_some, val4]
omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
/-- 化简左端为 aeval (val4 algebraMapMvPoly_6 ϑ) p。 -/ theorem optionEquivLeftEqAeval_7 (ϑ : AlgClosureFractionRingCarrier k s) (p : MvPolynomial (Option (Fin s)) k) :
    Polynomial.aeval ϑ (optionEquivLeft k (Fin s) p) = aeval (val4 algebraMapMvPoly_6 ϑ) p := by
  have hmapAux : algebraMap (MvPolynomial (Fin s) k) (AlgClosureFractionRingCarrier k s) = (aeval algebraMapMvPoly_6).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => by simp [algebraMapMvPoly_6])
    simp [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin s) k) (AlgClosureFractionRingCarrier k s)]
  rw [Polynomial.aeval_def, hmapAux, optionEquivLeftEqAeval_4]
omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
/-- 给出 optionEquivLeft 的计算公式。 -/ theorem optionEquivLeftEq_2 (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    optionEquivLeft k (Fin s) (subst mat23 h) =
      h.map (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (mat23 g)) X)) := by
  have hc : (optionEquivLeft k (Fin s)).toRingHom.comp
      (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (mat23 g)) (fun i => X (some i)))) =
      Polynomial.C.comp (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (mat23 g)) X)) := by
    refine MvPolynomial.ringHom_ext (fun n => by simp) (fun i => ?_)
    cases i <;> simp [optionEquivLeft_C, optionEquivLeft_X_some]
  have := Polynomial.hom_eval₂ h
    (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (mat23 g)) (fun i => X (some i))))
    (optionEquivLeft k (Fin s)).toRingHom (X none)
  simp only [subst]
  rw [show (optionEquivLeft k (Fin s)) _ = (optionEquivLeft k (Fin s)).toRingHom _ from rfl, this, hc]
  simp [optionEquivLeft_X_none, Polynomial.map]
omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
/-- 证明首项系数为一。 -/ theorem optionEquivLeftMatrix : (optionEquivLeft k (Fin s) (subst mat23 𝒮.W)).Monic := by
  rw [optionEquivLeftEq_2]
  exact 𝒮.monic.map _
omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
/-- 以 𝒮.W.natDegree 作为多项式次数的上界。 -/ theorem optionEquivLeftLeNatDegree : (optionEquivLeft k (Fin s) (subst mat23 𝒮.W)).natDegree ≤ 𝒮.W.natDegree := by
  rw [optionEquivLeftEq_2]
  exact Polynomial.natDegree_map_le
omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
/-- 证明代数无关性。 -/ theorem algebraicIndependent_31 : AlgebraicIndependent k (algebraMapMvPoly_6 : Fin s → AlgClosureFractionRingCarrier k s) := by
  have hinj : Function.Injective (IsScalarTower.toAlgHom k (MvPolynomial (Fin s) k) (AlgClosureFractionRingCarrier k s)) := by
    rw [IsScalarTower.coe_toAlgHom', IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) k)
      (FractionRing (MvPolynomial (Fin s) k)) (AlgClosureFractionRingCarrier k s), RingHom.coe_comp]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) k)) (AlgClosureFractionRingCarrier k s)).injective.comp
      (IsFractionRing.injective _ _)
  have h := (MvPolynomial.algebraicIndependent_X (Fin s) k).map' hinj
  have he : (IsScalarTower.toAlgHom k (MvPolynomial (Fin s) k) (AlgClosureFractionRingCarrier k s)) ∘ X = algebraMapMvPoly_6 := by
    funext i
    simp [algebraMapMvPoly_6]
  rwa [he] at h
/-- 证明 b ≤ G b ∧ b * b ≤ G b。 -/ theorem powBoundAux_50 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : b ≤ G b ∧ b * b ≤ G b := by
  have h1 : 1 ≤ a + b + 2 := by omega
  have h2 : 2 ≤ (a + 10) ^ 2 := by nlinarith
  have hsq : b * b ≤ (a + b + 2) ^ 2 := by nlinarith
  have hp : (a + b + 2) ^ 2 ≤ arithmeticAux a b := Nat.pow_le_pow_right h1 h2
  refine ⟨?_, hsq.trans (hp.trans (hG.2 b))⟩
  have : b ≤ (a + b + 2) ^ 2 := by nlinarith
  exact this.trans (hp.trans (hG.2 b))
/-- 证明 g * G (arithmeticAux a g) ≤ G' g。 -/ theorem mulBoundAux_105 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatIsSymmCases a G G') (g : ℕ) : g * G (arithmeticAux a g) ≤ G' g := by
  have hF := hS.1
  have hmono : Monotone fun n => G^[n] g := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Function.iterate_succ_apply']
    exact (powBoundAux_50 hF _).1
  have h1 : arithmeticAux a g ≤ G g := hF.2 g
  have h2 : G (arithmeticAux a g) ≤ G (G g) := hF.1 h1
  have h3 : g ≤ G (G g) := (powBoundAux_50 hF g).1.trans (powBoundAux_50 hF (G g)).1
  have h4 : G (G g) * G (G g) ≤ G (G (G g)) := (powBoundAux_50 hF _).2
  have h5 : G (G (G g)) ≤ G' g := by
    have : G^[3] g ≤ G^[9] g := hmono (by norm_num)
    exact this.trans (hS.2 g)
  calc g * G (arithmeticAux a g) ≤ G (G g) * G (G g) := Nat.mul_le_mul h3 h2
    _ ≤ G' g := h4.trans h5
/-- 证明 (map f p).totalDegree ≤ p.totalDegree。 -/ theorem mvPolyLeTotalDegree {ι R T : Type} [CommSemiring R] [CommSemiring T] (f : R →+* T) (p : MvPolynomial ι R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  classical
  exact Finset.sup_mono (support_map_subset f p)
omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
/-- 证明条件 (⊤ : IntermediateField ℚ κ).FG。 -/ theorem intermediateFieldAux_114 {Ω : Type} [Field Ω] [CharZero Ω] {κ : IntermediateField ℚ Ω} (h : κ.FG) :
    (⊤ : IntermediateField ℚ κ).FG :=
  IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr h)
end MvPowerSeriesCond
section Relation
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] [CharZero k] {s r : ℕ}
  (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (mat23 : γ → k)
/-- 选取 q 使 q.Monic。 -/ theorem monicEqZero_8 {a : ℕ} {G : ℕ → ℕ} (lKCond : CharZeroDenCond a G) (hLog : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_14)
    (finrankAux_22 : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_5) (sumElimAux_5 : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3) (optionEquivLeftAux_7 : DerivationPolyCond)
    (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k) {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ}
    {g : ℕ} (hg : 𝒮.CardAbs ρ g) (hs : s ≤ card σ) (ha : card σ + r ≤ a) (ϑ : AlgClosureFractionRingCarrier k s)
    (hW : aeval (val4 algebraMapMvPoly_6 ϑ) (subst mat23 𝒮.W) = 0) (I : Fin s → σ ⊕ Fin r)
    (hd : aeval (val4 algebraMapMvPoly_6 ϑ) (mvPolyAux_807 𝒮 mat23 I) ≠ 0) (l : σ ⊕ Fin r) :
    ∃ q : Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k), q.Monic ∧ q.natDegree ≤ G (arithmeticAux a g) ∧
      (∀ n, (q.coeff n).totalDegree ≤ G (arithmeticAux a g)) ∧
      q.eval₂ (aeval fun i => aeval (val4 algebraMapMvPoly_6 ϑ) (mvPolyAux_922 𝒮 mat23 (fun x => D (mat23 x)) I l (some i)) /
          aeval (val4 algebraMapMvPoly_6 ϑ) (mvPolyAux_807 𝒮 mat23 I)).toRingHom
        (aeval (val4 algebraMapMvPoly_6 ϑ) (mvPolyAux_922 𝒮 mat23 (fun x => D (mat23 x)) I l none) /
          aeval (val4 algebraMapMvPoly_6 ϑ) (mvPolyAux_807 𝒮 mat23 I)) = 0 := by
  set pt := val4 algebraMapMvPoly_6 ϑ
  set f : Option (Fin s → σ ⊕ Fin r) → AlgClosureFractionRingCarrier k s :=
    fun o => aeval pt (mvPolyAux_922 𝒮 mat23 (fun x => D (mat23 x)) I l o) / aeval pt (mvPolyAux_807 𝒮 mat23 I) with hf
  have hsa : s ≤ a := by omega
  have hPolyGtMap : subst mat23 𝒮.W ≠ 0 := by
    intro h0
    have := (optionEquivLeftMatrix 𝒮 mat23).ne_zero
    rw [h0, map_zero] at this
    exact this rfl
  have hdegAux := fun I' => matrixBound_87 𝒮 mat23 hg hs ha (fun x => D (mat23 x)) I' l
  have hP : aeval pt (mvPolyAux_356 𝒮 mat23) ≠ 0 := by
    intro h0; apply hd; simp [mvPolyAux_807, h0]
  have hnum : ∀ o, (mvPolyAux_922 𝒮 mat23 (fun x => D (mat23 x)) I l o).totalDegree ≤ arithmeticAux a g ∧
      aeval pt (mvPolyAux_807 𝒮 mat23 I) * f o = aeval pt (mvPolyAux_922 𝒮 mat23 (fun x => D (mat23 x)) I l o) := by
    intro o
    refine ⟨?_, mul_div_cancel₀ _ hd⟩
    cases o with
    | none => exact (hdegAux I).2.2
    | some I' => exact (hdegAux I').2.1
  have infPlace41 : (f ∘ some) = fun I' => aeval pt (mvPolyAux_359 𝒮 mat23 I') / aeval pt (mvPolyAux_359 𝒮 mat23 I) := by
    funext I'
    simp only [Function.comp, hf, mvPolyAux_922, mvPolyAux_807, Option.elim, map_mul]
    exact mul_div_mul_left _ _ hP
  have hint := isIntegralGtAeval 𝒮 mat23 hLog finrankAux_22 sumElimAux_5 optionEquivLeftAux_7 hfg D ϑ hW I hd l
  obtain ⟨q, hq, hNatDegreeStrictBound, hqc, hqe⟩ := lKCond (arithmeticAux a g) s k (AlgClosureFractionRingCarrier k s) (Fin s → σ ⊕ Fin r) pt (subst mat23 𝒮.W)
    (mvPolyAux_807 𝒮 mat23 I) (mvPolyAux_922 𝒮 mat23 (fun x => D (mat23 x)) I l) f hsa hPolyGtMap (hdegAux I).1 hW (hdegAux I).2.1 hd hnum
    (algebraicIndependent_31 (k := k)) (by rw [infPlace41]; exact hint)
  exact ⟨q, hq, hNatDegreeStrictBound, hqc, hqe⟩
/-- 选取 Q 使 Q.Monic。 -/ theorem aevalNeEval_4 {a : ℕ} {G G' : ℕ → ℕ} (stepsA : MatIsSymmCases a G G') (lKCond : CharZeroDenCond a G)
    (hLog : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_14) (finrankAux_22 : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_5) (sumElimAux_5 : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3)
    (optionEquivLeftAux_7 : DerivationPolyCond) (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k)
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g : ℕ} (hg : 𝒮.CardAbs ρ g) (hs : s ≤ card σ) (ha : card σ + r ≤ a)
    (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    ∃ Q : Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k), Q.Monic ∧ Q.natDegree = G' g ∧
      (∀ n, (Q.coeff n).totalDegree ≤ G' g) ∧ ∀ ϑ : AlgClosureFractionRingCarrier k s,
        aeval (val4 algebraMapMvPoly_6 ϑ) (subst mat23 𝒮.W) = 0 → aeval (val4 algebraMapMvPoly_6 ϑ) (mvPolyAux_807 𝒮 mat23 I) ≠ 0 →
        Q.eval₂ (aeval fun i => aeval (val4 algebraMapMvPoly_6 ϑ) (mvPolyAux_922 𝒮 mat23 (fun x => D (mat23 x)) I l (some i)) /
            aeval (val4 algebraMapMvPoly_6 ϑ) (mvPolyAux_807 𝒮 mat23 I)).toRingHom
          (aeval (val4 algebraMapMvPoly_6 ϑ) (mvPolyAux_922 𝒮 mat23 (fun x => D (mat23 x)) I l none) /
            aeval (val4 algebraMapMvPoly_6 ϑ) (mvPolyAux_807 𝒮 mat23 I)) = 0 := by
  classical
  set DetSubmodCond := optionEquivLeft k (Fin s) (subst mat23 𝒮.W)
  set roots := (DetSubmodCond.map (algebraMap (MvPolynomial (Fin s) k) (AlgClosureFractionRingCarrier k s))).roots.toFinset
  have hNeA : DetSubmodCond.map (algebraMap (MvPolynomial (Fin s) k) (AlgClosureFractionRingCarrier k s)) ≠ 0 :=
    ((optionEquivLeftMatrix 𝒮 mat23).map _).ne_zero
  have hmem : ∀ ϑ, ϑ ∈ roots ↔ aeval (val4 algebraMapMvPoly_6 ϑ) (subst mat23 𝒮.W) = 0 := by
    intro ϑ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hNeA, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def, optionEquivLeftEqAeval_7]
  have hcard : roots.card ≤ g :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans
      ((optionEquivLeftLeNatDegree 𝒮 mat23).trans hg.2.1.1)))
  let good : AlgClosureFractionRingCarrier k s → Prop := fun ϑ =>
    aeval (val4 algebraMapMvPoly_6 ϑ) (subst mat23 𝒮.W) = 0 ∧ aeval (val4 algebraMapMvPoly_6 ϑ) (mvPolyAux_807 𝒮 mat23 I) ≠ 0
  let liftAlgebraMap : AlgClosureFractionRingCarrier k s → Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k) := fun ϑ =>
    if h : good ϑ then Classical.choose
      (monicEqZero_8 𝒮 mat23 lKCond hLog finrankAux_22 sumElimAux_5 optionEquivLeftAux_7 hfg D hg hs ha ϑ h.1 I h.2 l) else 1
  have hq : ∀ ϑ, (liftAlgebraMap ϑ).Monic ∧ (liftAlgebraMap ϑ).natDegree ≤ G (arithmeticAux a g) ∧
      ∀ n, ((liftAlgebraMap ϑ).coeff n).totalDegree ≤ G (arithmeticAux a g) := by
    intro ϑ
    by_cases h : good ϑ
    · have := Classical.choose_spec
        (monicEqZero_8 𝒮 mat23 lKCond hLog finrankAux_22 sumElimAux_5 optionEquivLeftAux_7 hfg D hg hs ha ϑ h.1 I h.2 l)
      simp only [liftAlgebraMap, dite_eq_left h]
      exact ⟨this.1, this.2.1, this.2.2.1⟩
    · simp only [liftAlgebraMap, dite_eq_right h]
      refine ⟨Polynomial.monic_one, by simp, fun n => ?_⟩
      rw [Polynomial.coeff_one]
      split_ifs <;> simp
  set Q₀ := ∏ ϑ ∈ roots, liftAlgebraMap ϑ
  have inrAux_38 : Q₀.Monic := Polynomial.monic_prod_of_monic _ _ fun ϑ _ => (hq ϑ).1
  have hbound : roots.card * G (arithmeticAux a g) ≤ G' g :=
    (Nat.mul_le_mul_right _ hcard).trans (mulBoundAux_105 stepsA g)
  have hNatDegreeEqBy_14 : Q₀.natDegree ≤ G' g := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun ϑ _ => (hq ϑ).1]
    refine (Finset.sum_le_sum fun ϑ _ => (hq ϑ).2.1).trans ?_
    simpa using hbound
  have hCoeffEqBy_11 : ∀ n, (Q₀.coeff n).totalDegree ≤ G' g := by
    intro n
    refine (coeffLeSum_2 roots liftAlgebraMap (fun _ => G (arithmeticAux a g)) (fun ϑ _ => (hq ϑ).2.2) n).trans ?_
    simpa using hbound
  obtain ⟨isMaxAux12, hNatDegreeEqLeAntisymm⟩ := polynomialEqN inrAux_38 hNatDegreeEqBy_14
  refine ⟨Q₀ * Polynomial.X ^ (G' g - Q₀.natDegree), isMaxAux12, hNatDegreeEqLeAntisymm,
    polynomialLeA_4 hCoeffEqBy_11 _, fun ϑ hW hd => ?_⟩
  have hgood : good ϑ := ⟨hW, hd⟩
  have oneLeExpExp : ϑ ∈ roots := (hmem ϑ).2 hW
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_finsetProd]
  refine mul_eq_zero_of_left (Finset.prod_eq_zero oneLeExpExp ?_) _
  have := Classical.choose_spec
    (monicEqZero_8 𝒮 mat23 lKCond hLog finrankAux_22 sumElimAux_5 optionEquivLeftAux_7 hfg D hg hs ha ϑ hgood.1 I hgood.2 l)
  simp only [liftAlgebraMap, dite_eq_left hgood]
  exact this.2.2.2
end Relation
end Arithmetic.Variants.TowerComparisons.SubEqCases.CharZeroIsAlgClosedCond_42
namespace Arithmetic.Variants.TowerComparisons.SubEqCases
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam CharZeroIsAlgClosedCond_42
open Arithmetic.Variants.TowerComparisons.SubEqCases.CharZeroIsAlgClosedCond_42.LocLocalTensorTensorData Arithmetic.Variants.TowerComparisons.SubEqCases.CharZeroIsAlgClosedCond_42.DegreeBoundCond Arithmetic.Variants.TowerComparisons.SubEqCases.CharZeroIsAlgClosedCond_42.FilterH
/-- 证明条件 ArithVariantsCond_47。 -/ theorem matrixIntermediateField : ArithVariantsCond_47 := by
  intro hLog finrankAux_22 sumElimAux_5 optionEquivLeftAux_7 argumentAux_26 a G G' stepsA lKCond γ σ Ω _ _ _ _ _ _ s r g 𝒮 ρ c κ hc D hκ hs ha hg
  classical
  set mat23 : γ → κ := fun x => ⟨c x, hc x⟩ with hTotalLePow
  set derivationMvPoly : γ → κ := fun x => D (mat23 x) with hdk
  have hfg : (⊤ : IntermediateField ℚ κ).FG := intermediateFieldAux_114 hκ
  choose Q isMaxAux12 hNatDegreeEqLeAntisymm hQc hQe using
    fun I l => aevalNeEval_4 𝒮 mat23 stepsA lKCond hLog finrankAux_22 sumElimAux_5 optionEquivLeftAux_7 hfg D hg hs ha I l
  refine ⟨fun I l k => MvPolynomial.map (algebraMap κ Ω) ((Q I l).coeff k),
    fun I l k => (mvPolyLeTotalDegree _ _).trans (hQc I l k), ?_⟩
  intro S' _ _ t ϑ
  intro c' hreg I y hminAux v hvAux l
  have he : ∀ h, evalDerivation c' t ϑ h = aeval (val4 t ϑ) (subst mat23 h) := fun h => evalDerivationEqAeval mat23 t ϑ h
  have hB : evalDerivation c' t ϑ 𝒮.B ≠ 0 := fun h0 => hreg.2.2 l (by simp [FldZeroZero.coordVar, h0])
  have hA : ∀ l', evalDerivation c' t ϑ (𝒮.A l') ≠ 0 := fun l' h0 => hreg.2.2 l' (by simp [FldZeroZero.coordVar, h0])
  have hP : aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23) ≠ 0 := by
    simp only [mvPolyAux_356, map_mul, map_prod, ← he]
    exact mul_ne_zero (mul_ne_zero hreg.2.1 hB) (Finset.prod_ne_zero_iff.mpr fun l' _ => hA l')
  have hMatrixGt : ∀ I', 𝒮.adjugateEqPerm c' t ϑ I' * aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23) ^ s = aeval (val4 t ϑ) (mvPolyAux_359 𝒮 mat23 I') :=
    fun I' => algebraMapEqAeval_9 𝒮 mat23 t ϑ hP I'
  have hμ : aeval (val4 t ϑ) (mvPolyAux_359 𝒮 mat23 I) ≠ 0 := by
    rw [← hMatrixGt I]
    exact mul_ne_zero hminAux (pow_ne_zero _ hP)
  have hd : aeval (val4 t ϑ) (mvPolyAux_807 𝒮 mat23 I) ≠ 0 := by
    simp only [mvPolyAux_807, map_mul]
    exact mul_ne_zero hP hμ
  have hvl : v l = aeval (val4 t ϑ) (mvPolyAux_922 𝒮 mat23 derivationMvPoly I l none) / aeval (val4 t ϑ) (mvPolyAux_807 𝒮 mat23 I) :=
    eq_div_of_mul_eq hd (valuationEqEqAeval_4 𝒮 mat23 t ϑ derivationMvPoly hP I y hvAux l)
  have infPlace41 : (fun I' => 𝒮.adjugateEqPerm c' t ϑ I' / 𝒮.adjugateEqPerm c' t ϑ I) =
      fun I' => aeval (val4 t ϑ) (mvPolyAux_922 𝒮 mat23 derivationMvPoly I l (some I')) / aeval (val4 t ϑ) (mvPolyAux_807 𝒮 mat23 I) := by
    funext I'
    simp only [mvPolyAux_922, mvPolyAux_807, Option.elim, map_mul]
    rw [mul_div_mul_left _ _ hP, ← hMatrixGt I', ← hMatrixGt I, mul_div_mul_right _ _ (pow_ne_zero _ hP)]
  set F := mvPolyAux_807 𝒮 mat23 I * domainGtForm (Q I l) (G' g) (G' g) (mvPolyAux_922 𝒮 mat23 derivationMvPoly I l) (mvPolyAux_807 𝒮 mat23 I) with hF
  have hgen : ∀ θ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)),
      Polynomial.aeval θ (optionEquivLeft κ (Fin s) (subst mat23 𝒮.W)) = 0 →
        Polynomial.aeval θ (optionEquivLeft κ (Fin s) F) = 0 := by
    intro θ hθ
    rw [optionEquivLeftEqAeval_7] at hθ ⊢
    by_cases h0 : aeval (val4 algebraMapMvPoly_6 θ) (mvPolyAux_807 𝒮 mat23 I) = 0
    · simp [F, h0]
    · rw [hF, map_mul, numEqEval _ (Q I l) _ _ (hNatDegreeEqLeAntisymm I l).le (hQc I l) _ _ h0, hQe I l θ hθ h0]
      simp
  have hspec := argumentAux_26 κ s _ _ (optionEquivLeftMatrix 𝒮 mat23) hgen S' t ϑ
    (by rw [optionEquivLeftEqAeval_4, ← he]; exact hreg.1)
  rw [optionEquivLeftEqAeval_4, hF, map_mul, numEqEval _ (Q I l) _ _ (hNatDegreeEqLeAntisymm I l).le (hQc I l) _ _ hd] at hspec
  have hzeroA := (mul_eq_zero.mp ((mul_eq_zero.mp hspec).resolve_left hd)).resolve_left (pow_ne_zero _ hd)
  rw [evalEqCoeff_18 _ (isMaxAux12 I l) (hNatDegreeEqLeAntisymm I l), ← infPlace41, ← hvl] at hzeroA
  simpa [MvPolynomial.aeval_map_algebraMap] using hzeroA
end Arithmetic.Variants.TowerComparisons.SubEqCases
end
end

/- P.M67967 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.NumFieldCardCond_3
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open Arithmetic.V.RationalAbc (elimPadicNorm)
open Fintype (card)
open Arithmetic.Variants.TowerComparisons.SubEqCases.NumFieldCardCond_3.UniformlyEncardCond_2 Arithmetic.Variants.TowerComparisons.SubEqCases.NumFieldCardCond_3.DetMulRowPadicNormTheory
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}
/-- 证明 (a + b + 2) ^ 100 ≤ G b。 -/ theorem powBoundAux_295 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : (a + b + 2) ^ 100 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticAux
  refine Nat.pow_le_pow_right (by omega) ?_
  calc 100 = 10 ^ 2 := by norm_num
    _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
/-- 证明 b + 2 ≤ G b。 -/ theorem addBound_4 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 := powBoundAux_295 hG b
  have h2 : a + b + 2 ≤ (a + b + 2) ^ 100 := Nat.le_self_pow (by norm_num) _
  omega
/-- 证明 1000 ≤ G b。 -/ theorem powBoundAux_7 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : 1000 ≤ G b := by
  have h1 := powBoundAux_295 hG b
  have h2 : 2 ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100
  have h3 : 1000 ≤ 2 ^ 100 := by norm_num
  omega
/-- 估计 b 的上界。 -/ theorem bLePow {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) : ∀ (k b : ℕ), b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply]
    exact (show b ≤ G b by have := addBound_4 hG b; omega).trans (bLePow hG k (G b))
/-- 证明 G^[i] b ≤ G' b。 -/ theorem powBoundAux_1902 {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') {i : ℕ} (hi : i ≤ 9) (b : ℕ) :
    G^[i] b ≤ G' b := by
  have e : G^[9] b = G^[i] (G^[9 - i] b) := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  calc G^[i] b ≤ G^[i] (G^[9 - i] b) := (h.1.1.iterate i) (bLePow h.1 _ _)
    _ = G^[9] b := e.symm
    _ ≤ G' b := h.2 b
/-- 证明 G b ≤ G' b。 -/ theorem hmonoLeTransLe {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (b : ℕ) : G b ≤ G' b :=
  powBoundAux_1902 h (i := 1) (by norm_num) b
/-- 证明 b ^ k ≤ 2 ^ (b * k)。 -/ theorem powBd127 (b k : ℕ) : b ^ k ≤ 2 ^ (b * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k
/-- 整理不等式得 v + 4 ≤ (v + 2) ^ 2。 -/ theorem addLePow_218 (v : ℕ) : v + 4 ≤ (v + 2) ^ 2 := by nlinarith
/-- 整理不等式得 x + y ≤ x * y。 -/ theorem addLeMul_40 {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) : x + y ≤ x * y := by nlinarith
/-- 证明 (a + G (G (G g)) + 4) ^ 8 ≤ G' g。 -/ theorem powBoundAux_585 {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (g : ℕ) :
    (a + G (G (G g)) + 4) ^ 8 ≤ G' g := by
  have h3 : a + G (G (G g)) + 4 ≤ (a + G (G (G g)) + 2) ^ 2 := addLePow_218 _
  have h1 := powBoundAux_295 h.1 (G (G (G g)))
  have h2 : G (G (G (G g))) ≤ G' g := powBoundAux_1902 h (i := 4) (by norm_num) g
  calc (a + G (G (G g)) + 4) ^ 8 ≤ ((a + G (G (G g)) + 2) ^ 2) ^ 8 := Nat.pow_le_pow_left h3 8
    _ = (a + G (G (G g)) + 2) ^ 16 := by ring
    _ ≤ (a + G (G (G g)) + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ G' g := h1.trans h2
/-- 以 2 ^ (8 * Q ^ 4) 作为左端的上界。 -/ theorem powBoundAux_1739 (M Q : ℕ) (hQ : M + 4 ≤ Q) :
    PolynomialElimination.arithmeticAux_13 M M ≤ 2 ^ (8 * Q ^ 4) := by
  unfold PolynomialElimination.arithmeticAux_13
  refine (powBd127 _ _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have := Nat.pow_le_pow_left (show M + 2 ≤ Q by omega) 3
  calc (M + M + 3) * (4 * (M + 2) ^ 3) ≤ (2 * Q) * (4 * Q ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    _ = 8 * Q ^ 4 := by ring
/-- 以 2 ^ G' g 作为左端的上界。 -/ theorem powBoundAux_506 {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (g : ℕ) :
    PolynomialElimination.arithmeticAux_182 (G (G (G g))) (G (G (G g))) ≤ 2 ^ G' g := by
  set M := G (G (G g)) with hMdefA
  set Q := a + M + 4 with hQEqAdd
  have hM : 1000 ≤ M := powBoundAux_7 h.1 _
  have hPowEqPowBound_6 : Q ^ 8 ≤ G' g := powBoundAux_585 h g
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) hPowEqPowBound_6)
  have triMapIntCastEq := powBoundAux_1739 M Q (by omega)
  have hByEq_635 : 2 ≤ PolynomialElimination.arithmeticAux_13 M M := by
    unfold PolynomialElimination.arithmeticAux_13
    exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)
  have hq4 : Q ≤ Q ^ 4 := Nat.le_self_pow (by norm_num) Q
  have realAux_66 : 36 * Q ^ 7 ≤ Q ^ 8 := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have e3A : (8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3) ≤ Q ^ 8 :=
    calc (8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3) ≤ (9 * Q ^ 4) * (4 * Q ^ 3) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 36 * Q ^ 7 := by ring
      _ ≤ Q ^ 8 := realAux_66
  have hbase : PolynomialElimination.arithmeticAux_13 M M + (M + 1) + 3 ≤ 2 ^ (8 * Q ^ 4 + (M + 4)) :=
    calc PolynomialElimination.arithmeticAux_13 M M + (M + 1) + 3 ≤ PolynomialElimination.arithmeticAux_13 M M * (M + 4) := by
          have := addLeMul_40 hByEq_635 (show 2 ≤ M + 4 by omega)
          omega
      _ ≤ 2 ^ (8 * Q ^ 4) * 2 ^ (M + 4) := Nat.mul_le_mul triMapIntCastEq Nat.lt_two_pow_self.le
      _ = 2 ^ (8 * Q ^ 4 + (M + 4)) := (pow_add _ _ _).symm
  have e2 : 4 * (M + 1 + 2) ^ 3 ≤ 4 * Q ^ 3 := by
    have := Nat.pow_le_pow_left (show M + 1 + 2 ≤ Q by omega) 3
    omega
  unfold PolynomialElimination.arithmeticAux_182
  conv_lhs => unfold PolynomialElimination.arithmeticAux_13
  calc (PolynomialElimination.arithmeticAux_13 M M + (M + 1) + 3) ^ (4 * (M + 1 + 2) ^ 3)
        ≤ (2 ^ (8 * Q ^ 4 + (M + 4))) ^ (4 * (M + 1 + 2) ^ 3) := Nat.pow_le_pow_left hbase _
    _ ≤ (2 ^ (8 * Q ^ 4 + (M + 4))) ^ (4 * Q ^ 3) := Nat.pow_le_pow_right (by positivity) e2
    _ = 2 ^ ((8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3)) := by rw [← pow_mul]
    _ ≤ 2 ^ (Q ^ 8) := Nat.pow_le_pow_right (by norm_num) e3A
/-- 以 2 ^ G' g 作为左端的上界。 -/ theorem powBoundAux_342 {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (g m r s : ℕ) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    G g * (1 + ((PolynomialElimination.arithmeticAux_13 (G (G (G g))) (G (G (G g)))) ^ G (G (G g)) + G (G (G g)) +
      (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 *
      PolynomialElimination.arithmeticAux_13 (G (G (G g))) (G (G (G g))) ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g := by
  have hFAux : G g ≤ G (G (G g)) := bLePow h.1 2 (G g)
  have hHvalid : G (G g) ≤ G (G (G g)) := bLePow h.1 1 (G (G g))
  have hPowEqPowBound_6 := powBoundAux_585 h g
  set M := G (G (G g)) with hMdefA
  set Q := a + M + 4 with hQEqAdd
  have hM : 1000 ≤ M := powBoundAux_7 h.1 _
  set eSA := PolynomialElimination.arithmeticAux_13 M M with arithmeticAux_381
  have triMapIntCastEq : eSA ≤ 2 ^ (8 * Q ^ 4) := powBoundAux_1739 M Q (by omega)
  have hexpAux : (m + r) ^ s + 1 ≤ Q := by
    have h1 : (m + r) ^ s ≤ (m + r + 1) ^ s := Nat.pow_le_pow_left (by omega) s
    have h2 : (m + r + 1) ^ s ≤ (m + r + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hq1Aux : 1 ≤ Q := by omega
  have hq2Aux : Q ^ 2 ≤ Q ^ 5 := Nat.pow_le_pow_right hq1Aux (by norm_num)
  have hq4 : Q ^ 4 ≤ Q ^ 5 := Nat.pow_le_pow_right hq1Aux (by norm_num)
  have hPowEqLeSelfPow_4 : Q ≤ Q ^ 5 := Nat.le_self_pow (by norm_num) Q
  have hMulEq_105 : 13 ≤ Q ^ 5 := by omega
  have realAux_66 : 87 * Q ^ 5 ≤ Q ^ 8 := by
    have hc : 87 ≤ Q ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) Q)
    calc 87 * Q ^ 5 ≤ Q ^ 3 * Q ^ 5 := Nat.mul_le_mul_right _ hc
      _ = Q ^ 8 := by ring
  have hA : eSA ^ M ≤ 2 ^ (8 * Q ^ 5) := by
    calc eSA ^ M ≤ (2 ^ (8 * Q ^ 4)) ^ M := Nat.pow_le_pow_left triMapIntCastEq M
      _ = 2 ^ (8 * Q ^ 4 * M) := by rw [← pow_mul]
      _ ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by
          calc 8 * Q ^ 4 * M ≤ 8 * Q ^ 4 * Q := Nat.mul_le_mul_left _ (by omega)
            _ = 8 * Q ^ 5 := by ring)
  have hB : (G (G g) + 1) ^ ((m + r) ^ s + 1) ≤ 2 ^ (8 * Q ^ 5) := by
    calc (G (G g) + 1) ^ ((m + r) ^ s + 1) ≤ Q ^ ((m + r) ^ s + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ Q ^ Q := Nat.pow_le_pow_right hq1Aux hexpAux
      _ ≤ 2 ^ (Q * Q) := powBd127 Q Q
      _ ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by rw [← sq]; omega)
  have hC : M + 2 ≤ 2 ^ (8 * Q ^ 5) := by
    have : Q < 2 ^ Q := Nat.lt_two_pow_self
    have : 2 ^ Q ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hN : eSA ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2 ≤ 2 ^ (8 * Q ^ 5 + 2) := by
    have e4 : 2 ^ (8 * Q ^ 5 + 2) = 4 * 2 ^ (8 * Q ^ 5) := by
      rw [pow_add, mul_comm, show (2 : ℕ) ^ 2 = 4 by norm_num]
    omega
  have h6Aux : (eSA ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 ≤ 2 ^ ((8 * Q ^ 5 + 2) * 6) :=
    (Nat.pow_le_pow_left hN 6).trans_eq (by rw [← pow_mul])
  have h3 : eSA ^ 3 ≤ 2 ^ (8 * Q ^ 4 * 3) := (Nat.pow_le_pow_left triMapIntCastEq 3).trans_eq (by rw [← pow_mul])
  have hsq : 1 + G g ^ 2 ≤ 2 ^ (Q ^ 2) := by
    have : G g ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : Q ^ 2 < 2 ^ (Q ^ 2) := Nat.lt_two_pow_self
    omega
  set E := (8 * Q ^ 5 + 2) * 6 + 8 * Q ^ 4 * 3 + Q ^ 2 with hBall2
  have hP : (eSA ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 * eSA ^ 3 * (1 + G g ^ 2) ≤ 2 ^ E := by
    calc _ ≤ 2 ^ ((8 * Q ^ 5 + 2) * 6) * 2 ^ (8 * Q ^ 4 * 3) * 2 ^ (Q ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul h6Aux h3) hsq
      _ = 2 ^ E := by rw [hBall2, pow_add, pow_add]
  have h1P : 1 + (eSA ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 * eSA ^ 3 * (1 + G g ^ 2) ≤
      2 ^ (E + 1) := by
    have : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    have e2 : 2 ^ (E + 1) = 2 * 2 ^ E := by rw [pow_succ, mul_comm]
    omega
  have hGLeLam : G g ≤ 2 ^ Q := by
    have : Q < 2 ^ Q := Nat.lt_two_pow_self
    omega
  have hInjectiveEqBy : Q + (E + 1) ≤ G' g := by
    have : Q + (E + 1) ≤ 87 * Q ^ 5 := by rw [hBall2]; omega
    omega
  calc _ ≤ 2 ^ Q * 2 ^ (E + 1) := Nat.mul_le_mul hGLeLam h1P
    _ = 2 ^ (Q + (E + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) hInjectiveEqBy
/-- 证明所列各项幂条件。 -/ theorem cardLePow {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (g k m r s : ℕ) (hk : k ≤ G g) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    100 * (k + s + 1) * (2 * G g + 2) ^ 3 ≤ G' g ∧ k + m * k ≤ G' g := by
  have h1 := powBoundAux_295 h.1 (G g)
  have h2 : G (G g) ≤ G' g := powBoundAux_1902 h (i := 2) (by norm_num) g
  have hG := powBoundAux_7 h.1 g
  have charZeroSubEqZero : m + r + 1 ≤ a := le_trans (Nat.le_self_pow (by omega) _) ha
  set u := a + G g + 2 with hudef
  have hOneDivEq_2 : u ^ 5 ≤ u ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
  constructor
  · calc 100 * (k + s + 1) * (2 * G g + 2) ^ 3 ≤ 100 * u * (2 * u) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (by omega) 3)
      _ = 800 * u ^ 4 := by ring
      _ ≤ u ^ 5 := by
          rw [pow_succ, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ G' g := hOneDivEq_2.trans (h1.trans h2)
  · calc k + m * k = (m + 1) * k := by ring
      _ ≤ u * u := Nat.mul_le_mul (by omega) (by omega)
      _ = u ^ 2 := (sq u).symm
      _ ≤ u ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ G' g := hOneDivEq_2.trans (h1.trans h2)
/-- 证明条件 MvPolyAevalCond_2 e' R' t。 -/ theorem arithmeticOne {ι : Type} {e e' : ℕ} {R R' : ℝ} {t : ι → ℚ} (he : e ≤ e') (hR : R ≤ R')
    (h : MvPolyAevalCond_2 e R t) : MvPolyAevalCond_2 e' R' t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hR, hz⟩
/-- 证明有界非零多项式关系的存在性。 -/ theorem exceptionalAux {ι F : Type} [CommRing F] {e e' : ℕ} {t : ι → F} (he : e ≤ e')
    (h : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, MvPolyBddDegreeCond.boundedDegree he hb, hz⟩
omit [Fintype σ] [DecidableEq σ] in
/-- 证明条件 𝒮.CardAbs ρ g'。 -/ theorem polynomialMvPoly_44 (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {g g' : ℕ}
    (hg : g ≤ g') (h : 𝒮.CardAbs ρ g) : 𝒮.CardAbs ρ g' := by
  obtain ⟨hγ, hW, hB, hA, hρ⟩ := h
  have hP : ∀ q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), NatDegreeBddDegreeCond g q → NatDegreeBddDegreeCond g' q :=
    fun q hq => ⟨hq.1.trans hg, fun k => MvPolyBddDegreeCond.boundedDegree hg (hq.2 k)⟩
  exact ⟨hγ.trans hg, hP _ hW, hP _ hB, fun l => hP _ (hA l), fun i => MvPolyBddDegreeCond.boundedDegree hg (hρ i)⟩
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSizeCard {τ τ' : Type} {g : ℕ} {w : τ → ℚ} (f : τ' → τ) {v : ℚ}
    (h : QuotOfSize g (w ∘ f) v) : QuotOfSize g w v := by
  obtain ⟨p, q, hp, hq, hNeA, heq⟩ := h
  refine ⟨rename f p, rename f q, MvPolyBddDegreeCond.boundedDegreeRename hp f, MvPolyBddDegreeCond.boundedDegreeRename hq f, ?_, ?_⟩
  · rwa [aeval_rename]
  · rwa [aeval_rename, aeval_rename]
/-- 证明 ht q 非负。 -/ theorem valNonneg2 (q : ℚ) : 0 ≤ ht q :=
  div_nonneg (Height.zero_le_logHeight₁ q) (Nat.cast_nonneg _)
end Arithmetic.Variants.TowerComparisons.SubEqCases.NumFieldCardCond_3
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm
open Fintype (card)
open Arithmetic.Variants.TowerComparisons.SubEqCases.NumFieldCardCond_3 Arithmetic.Variants.TowerComparisons.SubEqCases.NumFieldCardCond_3.UniformlyEncardCond_2
  Arithmetic.Variants.TowerComparisons.SubEqCases.NumFieldCardCond_3.DetMulRowPadicNormTheory
/-- 证明条件 HeightTransferCond_4。 -/ theorem hstepHcoordHcoordHspan : HeightTransferCond_4 := by
  intro hT hS schemeAux_21 a G G' hstepA dvdTrans_5 hAevalNeZero_5 hBallMembership_2 hadmissible σ _ _ r 𝓛 g x V A ha hρ hsize isInt181
  choose ρ hρ using hρ
  have hG : ∀ b, b + 2 ≤ G b := addBound_4 hstepA.1
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have carrier15 : 1 ≤ 𝓛.height := by
    unfold IsAlgClosedCharZeroCond_2.height
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => valNonneg2 (𝓛.c k)]
  have hgg : G g ≤ G' g := hmonoLeTransLe hstepA g
  have hpowA : (G' g : ℝ) ≤ 2 ^ G' g := by exact_mod_cast (Nat.lt_two_pow_self).le
  rcases dvdTrans_5 σ r 𝓛 g x V A ρ ha' hρ hsize isInt181 with hrel | ⟨γ, _, 𝒮, c, ϑ, hLogLeZ, hc, hvalAux, hreg, hcoord, hq,
    hstepHcoord_2, hlast⟩
  · exact Or.inr (Or.inl (arithmeticOne hgg
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hgg.trans Nat.lt_two_pow_self.le)) (by linarith)) hrel))
  set t : Fin 𝓛.s → ℚ := fun i => x (.inl (𝓛.e i)) with adicAbvAddLeMax_2
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  set m := G (G (G g)) with hm
  have monicAux_33 : Monotone G := hstepA.1.1
  have h1 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (hG _)
  have h2 : G (G g) ≤ m := (Nat.le_add_right _ 2).trans (hG _)
  have hEvalDistinct_2 : 𝒮.CardAbs ρ (G (G g)) := polynomialMvPoly_44 𝒮 ρ h1 hLogLeZ
  obtain ⟨κ, _, V', hHVHadmissible, hV'⟩ := hadmissible γ σ 𝓛.s r (G g) 𝒮 ρ 𝓛.e ha' hLogLeZ
  obtain ⟨ι, κ₂, _, _, Y, hι, hYbEqLam, hY⟩ := hBallMembership_2 γ σ 𝓛.s r (G (G g)) (G (G g)) 𝒮 ρ hs ha le_rfl hEvalDistinct_2
  let Y' : κ₂ → MvPolynomial ((γ ⊕ Bool) ⊕ ι) ℤ := fun i => rename (Sum.map Sum.inl id) (Y i)
  have measurableAux_42 : card (γ ⊕ Bool) ≤ m := by
    have := hLogLeZ.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG (G g)
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ₂ κ m m V' Y' measurableAux_42 hι (fun i => MvPolyBddDegreeCond.boundedDegree h2 (hHVHadmissible i))
    (fun i => MvPolyBddDegreeCond.boundedDegreeRename (hYbEqLam i) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, hIdealEqBy_3, hcoAux⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, germAux_16, hw⟩ := hAevalNeZero_5 γ σ Ω 𝓛.s r (G g) 𝒮 ρ 𝓛.e (c' ∘ Sum.inl) (t' ∘ 𝓛.e) (c' (.inr true))
        ha' hLogLeZ hvalid hIdealEqBy_3 (by rw [hcoAux]; exact hind)
      obtain ⟨y, hy⟩ := (hY Ω (c' ∘ Sum.inl)).1 z q t₀ germAux_16 hw
      refine ⟨y, fun i => ?_⟩
      simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id]
      exact hy i)
  obtain ⟨y₀, hy₀⟩ := (hV' ℚ (x ∘ Sum.inl) c ϑ).2 ⟨hvalAux, hreg, by
    show 𝒮.coordVar c t ϑ ∘ Sum.inl = x ∘ Sum.inl
    rw [hcoord]⟩
  set Ω := AlgebraicClosure ℚ
  rcases hT' Ω (algebraMap ℚ Ω ∘ (x ∘ Sum.inl)) (algebraMap ℚ Ω ∘ Sum.elim c fun b => cond b ϑ y₀) (by
      intro i
      rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]) with hexc | ⟨compElimAevalAlgebraMapApply, hIntermediateFieldEqBy⟩
  · left
    refine exceptionalAux (powBoundAux_506 hstepA g) ?_
    obtain ⟨H, hH, hb, hz⟩ := hexc
    refine ⟨H, hH, hb, (algebraMap ℚ Ω).injective ?_⟩
    rw [map_zero, ← aeval_algebraMap_apply]
    exact hz
  have aevalElim_16 : PolynomialElimination.AevalElimCond Y (algebraMap ℚ (AlgebraicClosure ℚ) ∘ c) := by
    refine ⟨compElimAevalAlgebraMapApply, fun i => ?_⟩
    have := hIntermediateFieldEqBy i
    simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id] at this
    exact this
  obtain ⟨E, _, _, hNormBound_12, normBoundAux, hdegAux, hNormBound_7, isAlgAux148⟩ := hS γ ι κ₂ ℚ m m Y c hι (fun i => hYbEqLam i) aevalElim_16
  obtain rfl : hNormBound_12 = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨z, q, t₀, germAux_16, hw, hzy, hqyImpl⟩ := (hY E (algebraMap ℚ E ∘ c)).2 normBoundAux isAlgAux148
  classical
  set eSA := PolynomialElimination.arithmeticAux_13 m m
  set N := eSA ^ m + m + (G (G g) + 1) ^ ((card σ + r) ^ 𝓛.s + 1)
  set h := (eSA : ℝ) ^ 3 * (1 + ∑ j, ht (c j))
  have hsum : ∑ j, ht (c j) ≤ G g * (G g * 𝓛.height) := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, (G g * 𝓛.height) := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * (G g * 𝓛.height) := by simp
      _ ≤ G g * (G g * 𝓛.height) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hLogLeZ.1) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have triMapIntCastEq : 1 ≤ eSA := Nat.one_le_pow _ _ (by omega)
  have hh : 1 ≤ h := by
    have : (1 : ℝ) ≤ (eSA : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast triMapIntCastEq)
    have : 0 ≤ ∑ j, ht (c j) := Finset.sum_nonneg fun j _ => valNonneg2 (c j)
    nlinarith
  obtain ⟨z', m₀, m₁, h0, h1Impl, diffExp, hH1, hIdealEqBot, hzHspan_2⟩ := schemeAux_21 γ σ E 𝓛.s r (G (G g)) N 𝒮 ρ c h
    (Finset.univ.image normBoundAux) z q t₀ germAux_16 hw (hdegAux.trans (by simp only [N]; omega)) ((Finset.card_image_le).trans (by
      simp only [Finset.card_univ, N]; omega)) (by simp only [N]; omega) hh
    (by simpa using fun l => hNormBound_7 l) (fun b k => by simpa using hzy b k)
    (fun b I l k α => by simpa using hqyImpl b I l k α)
  have hK : G g * (1 + (N + 2) ^ 6 * eSA ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g :=
    powBoundAux_342 hstepA g (card σ) r 𝓛.s hs ha
  set K : ℕ := (N + 2) ^ 6 * eSA ^ 3 * (1 + G g ^ 2) with derivAux_4
  have hHEqSum : h = (eSA : ℝ) ^ 3 * (1 + ∑ j, ht (c j)) := rfl
  clear_value K h N eSA
  have hLeAddLeftEq_3 : (1 : ℝ) ≤ G g := by exact_mod_cast (Nat.le_add_left 1 1).trans ((Nat.le_add_left _ _).trans (hG g))
  have hKr : (G g : ℝ) * (1 + K) ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast hK
  have hh' : ((N : ℝ) + 2) ^ 6 * h ≤ K * 𝓛.height := by
    have hsum' : 1 + ∑ j, ht (c j) ≤ (1 + (G g : ℝ) ^ 2) * 𝓛.height := by nlinarith
    calc ((N : ℝ) + 2) ^ 6 * h = ((N : ℝ) + 2) ^ 6 * eSA ^ 3 * (1 + ∑ j, ht (c j)) := by rw [hHEqSum]; ring
      _ ≤ ((N : ℝ) + 2) ^ 6 * eSA ^ 3 * ((1 + (G g : ℝ) ^ 2) * 𝓛.height) := by gcongr
      _ = K * 𝓛.height := by rw [derivAux_4]; push_cast; ring
  have listHeightLog : 0 ≤ ((N : ℝ) + 2) ^ 6 * h := mul_nonneg (by positivity) (by linarith)
  have hΛ : ((N : ℝ) + 2) ^ 6 * h ≤ ((2 ^ G' g : ℕ) : ℝ) * 𝓛.height := by
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have h3 : (K : ℝ) * 𝓛.height ≤ G g * (1 + K) * 𝓛.height :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have h4 : (G g : ℝ) * (1 + K) * 𝓛.height ≤ ((2 ^ G' g : ℕ) : ℝ) * 𝓛.height :=
      mul_le_mul_of_nonneg_right hKr (by linarith)
    linarith
  rcases hlast E z' t₀ germAux_16 _ hH1 hw.2.1 hIdealEqBot with hrel | hspanA
  · refine Or.inr (Or.inl (arithmeticOne hgg ?_ hrel))
    rw [abs_of_nonneg listHeightLog]
    calc (G g : ℝ) * (𝓛.height + ((N : ℝ) + 2) ^ 6 * h) ≤ G g * (𝓛.height + K * 𝓛.height) := by gcongr
      _ = G g * (1 + K) * 𝓛.height := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKr (by linarith)
  refine Or.inr (Or.inr ⟨γ ⊕ (Fin (card σ) × γ), inferInstance, Sum.elim c fun p => (z' p.1 p.2 : ℚ), card σ,
    fun b l => x l * 𝒮.valuationEq_9 c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) 0) l, ?_, ?_, le_rfl, ?_, ?_⟩)
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (cardLePow hstepA g (card γ) (card σ) r 𝓛.s hLogLeZ.1 hs ha).2
  · rintro (k | ⟨b, k⟩)
    · refine (hc k).trans ?_
      push_cast
      gcongr
      exact (Nat.cast_le.mpr hgg).trans hpowA
    · exact (hH1 b k).trans hΛ
  · intro b l
    refine quotOfSize (cardLePow hstepA g (card γ) (card σ) r 𝓛.s hLogLeZ.1 hs ha).1 ?_
    refine quotOfSizeCard_10 𝒮 c t ϑ _ l _ (G g) (Sum.elim (fun k => .inl (.inl k)) fun j => .inr (.inl (𝓛.e j)))
      ?_ (fun k => .inl (.inr (b, k))) rfl (.inr l) hLogLeZ.2.1 hLogLeZ.2.2.1 (hLogLeZ.2.2.2.1 l)
      (quotOfSizeCard (Sum.map Sum.inl id) ?_) hreg
    · funext k
      rcases k with k | j <;> rfl
    · convert hq using 2
      funext k
      rcases k with k | j <;> rfl
  · exact valuationEqGt_4 𝓛 x V A isInt181 ρ hρ 𝒮 c ϑ hcoord hstepHcoord_2 z' m₀ m₁ h0 h1Impl _ (diffExp.trans hΛ) hspanA
      (hzHspan_2 t ϑ hreg)
end Arithmetic.V.SubIffFam
end
end

/- P.M20123 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst CharZeroPointCond)
open Fintype (card)
open FinsetProdPowSubTheory InverseInverseMulCancelRightTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (LiftCond_6.valNonneg2)
namespace DegreeMapDomainDegreeDerivativeLtTheory
/-- 证明 (b + 2) ^ 2 ≤ G b。 -/ theorem powBoundAux_429 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : (b + 2) ^ 2 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticAux
  calc (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
/-- 证明所列各项积条件。 -/ theorem expBound_33 {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (g : ℕ) :
    G (G (G (G g))) * (1 + G g * G g) ≤ G' g ∧ G (G (G g)) ≤ G' g ∧ G g ≤ G' g := by
  have hsq := powBoundAux_429 h.1
  have hle : ∀ b, b ≤ G b := fun b => le_trans (by nlinarith) (hsq b)
  have hmono := h.1.1
  have h9Aux := h.2 g
  have i1A : G g ≤ G (G g) := hle _
  have i2A : G (G g) ≤ G (G (G g)) := hle _
  have i4A : G (G (G g)) ≤ G (G (G (G g))) := hle _
  have i3A : G (G (G (G g))) * (1 + G g * G g) ≤ G (G (G (G (G g)))) := by
    refine le_trans ?_ (hsq _)
    have : 1 + G g * G g ≤ G (G (G (G g))) + 2 := by nlinarith [hsq (G g)]
    nlinarith
  have chain : ∀ n, G (G (G (G (G g)))) ≤ G^[n + 5] g := by
    intro n
    induction n with
    | zero => simp [Function.iterate_succ_apply']
    | succ n ih =>
      rw [show n + 1 + 5 = (n + 5) + 1 by omega, Function.iterate_succ_apply']
      exact ih.trans (hle _)
  have h4 := chain 4
  refine ⟨le_trans i3A (h4.trans h9Aux), le_trans (i4A.trans (le_trans ?_ i3A)) (h4.trans h9Aux),
    le_trans i1A (le_trans i2A (le_trans ?_ i3A) |>.trans (h4.trans h9Aux))⟩
  · nlinarith
  · nlinarith
/-- 证明外层次数与各系数的规模界。 -/ theorem boundedDegree_7 {γ : Type} {n n' : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (h : NatDegreeBddDegreeCond n P) (hn : n ≤ n') :
    NatDegreeBddDegreeCond n' P :=
  ⟨h.1.trans hn, fun k => MvPolyBddDegreeCond.boundedDegree hn (h.2 k)⟩
/-- 证明外层次数与各系数的规模界。 -/ theorem polynomialDerivative {γ : Type} {n : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (h : NatDegreeBddDegreeCond n P) :
    NatDegreeBddDegreeCond (2 * n) (Polynomial.derivative P) := by
  refine ⟨(Polynomial.natDegree_derivative_le P).trans (by have := h.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ n
  · have hC : BddDegA n (MvPolynomial.C ((k : ℤ) + 1) : MvPolynomial γ ℤ) :=
      MvPolyBddDegreeCond.boundedDegreeMvPoly_4 (by
        have : k + 1 < 2 ^ n := Nat.lt_two_pow_self.trans_le' hk |>.trans_le le_rfl
        omega)
    have := MvPolyBddDegreeCond.boundedDegree_3 (h.2 (k + 1)) hC
    rw [two_mul]
    convert this using 1
    simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := h.1; omega), zero_mul]
    exact MvPolyBddDegreeCond.boundedDegreeMvPoly_3 _
/-- 证明左端非零。 -/ theorem derivativeNeZero {γ ι K : Type} [Field K] [CharZero K] (c : γ → K) (T : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hmonAux : W.Monic) (hPolyGtMap : evalDerivation c T ϑ W = 0)
    (hminAux : Arithmetic.V.MvPolyPolyRootClsData.DegreeEvalDerivationCond c T ϑ W) : evalDerivation c T ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : 1 ≤ W.natDegree := by
    by_contra h0
    have hW1Impl : W = 1 := hmonAux.natDegree_eq_zero.1 (by omega)
    subst hW1Impl
    simp [evalDerivation] at hPolyGtMap
  have := hminAux _ (Polynomial.degree_derivative_lt hmonAux.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, hmonAux.coeff_natDegree, one_mul] at this
  simp only [derivationAux_2, map_add, map_natCast, map_one] at this
  norm_cast at this
/-- 证明 Q 满足规模界 g。 -/ theorem boundedDegree_69 {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {Q : MvPolynomial σ ℤ}
    (h : BddDegA g (rename f Q)) : BddDegA g Q :=
  MvPolyBddDegreeCond.boundedDegree_24 (Finsupp.mapDomain f) (Finsupp.mapDomain_injective hf)
    (fun b => (coeff_rename_mapDomain f hf Q b).symm) (fun b => by rw [Finsupp.degree_mapDomain]) h
/-- 证明两侧 evalDerivation 的值相同。 -/ theorem totalDegreeEq_6 {γ ι S : Type} {s : ℕ} [CommRing S] (c : γ → S) (t : Fin s → S) (θ : S)
    (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (f : MvPolynomial ι ℤ) (hB : IsUnit (evalDerivation c t θ B)) :
    evalDerivation c t θ (domainGtForm B A f) = evalDerivation c t θ B ^ f.totalDegree *
      aeval (fun l => evalDerivation c t θ (A l) * Ring.inverse (evalDerivation c t θ B)) f := by
  set b := evalDerivation c t θ B
  have hbv : b * Ring.inverse b = 1 := Ring.mul_inverse_cancel _ hB
  simp only [domainGtForm, evalDerivation, Polynomial.eval₂_finsetSum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle : α.degree ≤ f.totalDegree := le_totalDegree hα
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_finsetProd,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp only [derivationAux_2, coe_eval₂Hom, eval₂_C]
  simp only [algebraMap_int_eq, eq_intCast]
  have hdegAux : ∑ i ∈ α.support, α i = α.degree := rfl
  rw [hdegAux]
  have key : b ^ f.totalDegree * Ring.inverse b ^ α.degree = b ^ (f.totalDegree - α.degree) := by
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, ← mul_pow, hbv, one_pow, mul_one]
  change _ * b ^ (f.totalDegree - α.degree) = _
  rw [← key]
  ring
/-- 证明条件 HeightTransferCond_2。 -/ theorem hstepHsize_4 (hJA : NumFieldRelativeInequalityAt_3) (hS : NumFieldRelativeInequalityAt_5) (hP : MvPolyCardCond_29) : HeightTransferCond_2 := by
  intro injectiveAlgebraMap_25 a G G' hstepA diteEqLeftOfEqTrue numAux_6 leMaxRight hInv σ _ _ r 𝓛 g x V A ρ ha hρ hsize isInt181 t
  let z₀ : Arithmetic.V.PtA ℚ ℚ := ⟨⊤, (⊤ : Subring ℚ).subtype⟩
  have hvalAux : z₀.val ∘ 𝓛.c = 𝓛.c := funext fun k => by simp [Arithmetic.V.PtA.val, z₀]
  have het := hJA σ r 𝓛 x V A isInt181
  obtain ⟨K', _, _, x', z', -, hF, hx', hzeroA, hind, -⟩ := injectiveAlgebraMap_25 ℚ ℚ 𝓛.γ (σ ⊕ Fin r) z₀ 𝓛.c
    (Finset.univ.map (vEqAlgIndependent 𝓛)) (matrixCard 𝓛) x (fun k => trivial) (by simp [z₀]) (by rw [hvalAux]; exact het)
  set T := Finset.univ.map (vEqAlgIndependent 𝓛) with hT
  have hφ : ∀ {y : K'} (h : y ∈ z'.A), z'.φ ⟨y, h⟩ = z'.val y := fun h => by
    simp [Arithmetic.V.PtA.val, h]
  let xA : σ ⊕ Fin r → z'.A := fun l => ⟨x' l, (hx' l).1⟩
  have hxA : ∀ l, z'.φ (xA l) = x l := fun l => by rw [hφ]; exact (hx' l).2
  have hq : ∀ q : ℚ, algebraMap ℚ K' q ∈ z'.A ∧ z'.val (algebraMap ℚ K' q) = q := fun q => by
    have := hF q trivial; simpa [Arithmetic.V.PtA.val, z₀] using this
  let adjoinMembership : ℚ → z'.A := fun q => ⟨algebraMap ℚ K' q, (hq q).1⟩
  have hqA : ∀ q, z'.φ (adjoinMembership q) = q := fun q => by rw [hφ]; exact (hq q).2
  have hMatrixCardEqBy_2 : AevalPderivCond T (fun i => subst 𝓛.c (matrixCard 𝓛 i)) x' := by
    refine derivationPderivGt z'.A z'.φ 𝓛.c (adjoinMembership ∘ 𝓛.c) (fun k => rfl) (fun k => hqA _) T (matrixCard 𝓛) xA x hxA
      (fun i hi => ?_) het
    rw [← derivationEqAeval_2]
    exact hzeroA i hi
  have hAlgIndependentEq_2 : AlgebraicIndependent ℚ (x' ∘ vEqAlgIndependent 𝓛) :=
    hind.comp (fun j => ⟨vEqAlgIndependent 𝓛 j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩)
      (fun i j h => (vEqAlgIndependent 𝓛).injective (congrArg Subtype.val h))
  have hEval6 : ∀ i, BddDegA g (matrixCard 𝓛 i) := by
    rintro (i | i)
    · exact MvPolyBddDegreeCond.boundedDegreeRename (hsize.2.1 i) _
    · exact hsize.2.2 i
  obtain ⟨γ', _, c', j, θ, W, B, A', hHspec_3, hθ, hsizeAux_2, hBBound_6, hAb, hmonAux, hgen⟩ := leMaxRight g 𝓛.s ℚ K' 𝓛.γ (σ ⊕ Fin r) 𝓛.c
    (vEqAlgIndependent 𝓛) (matrixCard 𝓛) x' (by simpa [Fintype.card_sum] using ha) hsize.1 hEval6 hMatrixCardEqBy_2 hAlgIndependentEq_2
  obtain ⟨hPolyGtMap, hminAux, hB0, hAx⟩ := hgen
  set sumSubtypeAddSumSubtype := derivationAux_2 (algebraMap ℚ K' ∘ c') x' θ with hNNRealEq_4
  set ϑ : ℚ := derivationAux_2 c' x θ with hValuePos_4
  let isAdicIdeal2 : γ' → z'.A := fun k => adjoinMembership (c' k)
  let derivationAux_139 : z'.A := derivationAux_2 isAdicIdeal2 xA θ
  have hsub : ∀ P, ((evalDerivation isAdicIdeal2 (xA ∘ vEqAlgIndependent 𝓛) derivationAux_139 P : z'.A) : K') =
      evalDerivation (algebraMap ℚ K' ∘ c') (x' ∘ vEqAlgIndependent 𝓛) sumSubtypeAddSumSubtype P := fun P => by
    have h1 := elimEq z'.A.subtype isAdicIdeal2 (xA ∘ vEqAlgIndependent 𝓛) derivationAux_139 P
    have h2 := wittVectorEqDerivation z'.A.subtype isAdicIdeal2 xA θ
    simp only [Subring.coe_subtype] at h1 h2
    rw [h1, h2]; rfl
  have hCNotMemAdjoin : z'.φ ∘ isAdicIdeal2 = c' := funext fun k => hqA _
  have hxφ : z'.φ ∘ xA = x := funext hxA
  have hspec : ∀ P, z'.φ (evalDerivation isAdicIdeal2 (xA ∘ vEqAlgIndependent 𝓛) derivationAux_139 P) = evalDerivation c' t ϑ P := fun P => by
    rw [elimEq, wittVectorEqDerivation, hCNotMemAdjoin, ← Function.comp_assoc, hxφ]; rfl
  have hspec0 : ∀ P, evalDerivation (algebraMap ℚ K' ∘ c') (x' ∘ vEqAlgIndependent 𝓛) sumSubtypeAddSumSubtype P = 0 → evalDerivation c' t ϑ P = 0 := by
    intro P h
    have : evalDerivation isAdicIdeal2 (xA ∘ vEqAlgIndependent 𝓛) derivationAux_139 P = 0 := Subtype.ext (by rw [hsub]; exact h)
    rw [← hspec, this, map_zero]
  have hordle : ∀ l, evalDerivation c' t ϑ B * x l = evalDerivation c' t ϑ (A' l) := fun l => by
    have : evalDerivation isAdicIdeal2 (xA ∘ vEqAlgIndependent 𝓛) derivationAux_139 B * xA l = evalDerivation isAdicIdeal2 (xA ∘ vEqAlgIndependent 𝓛) derivationAux_139 (A' l) :=
      Subtype.ext (by push_cast; rw [hsub, hsub]; exact hAx l)
    have := congrArg z'.φ this
    rwa [map_mul, hspec, hspec, hxA] at this
  have hCEq_4 : evalDerivation c' t ϑ W = 0 := hspec0 W hPolyGtMap
  have hDerivationEq_6 : ∀ q, ((derivationAux_2 isAdicIdeal2 (xA ∘ vEqAlgIndependent 𝓛) q : z'.A) : K') = derivationAux_2 (algebraMap ℚ K' ∘ c') (x' ∘ vEqAlgIndependent 𝓛) q :=
    fun q => by rw [← Subring.coe_subtype, wittVectorEqDerivation]; rfl
  have hDerivationEq_7 : ∀ q, z'.φ (derivationAux_2 isAdicIdeal2 (xA ∘ vEqAlgIndependent 𝓛) q) = derivationAux_2 c' t q := fun q => by
    rw [wittVectorEqDerivation, hCNotMemAdjoin, ← Function.comp_assoc, hxφ]; rfl
  have carrier15 : 1 ≤ 𝓛.height := by
    unfold IsAlgClosedCharZeroCond_2.height
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => LiftCond_6.valNonneg2 (𝓛.c k)
    linarith
  have hc' : ∀ k, ht (c' k) ≤ G g * 𝓛.height := hHspec_3.2.2
  have hsum' : 1 + ∑ k, ht (c' k) ≤ (1 + G g * G g) * 𝓛.height := by
    have h1 : ∑ k, ht (c' k) ≤ card γ' * (G g * 𝓛.height) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => hc' k
    have hcard : (card γ' : ℝ) ≤ G g := by exact_mod_cast hHspec_3.2.1
    have h0 : (0 : ℝ) ≤ G g * 𝓛.height := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hcard h0]
  have hb := expBound_33 hstepA g
  have hmono := hstepA.1.1
  have hrel : ∀ n b, G g ≤ n → n ≤ G (G g) → NatDegreeBddDegreeCond n b →
      evalDerivation (algebraMap ℚ K' ∘ c') (x' ∘ vEqAlgIndependent 𝓛) sumSubtypeAddSumSubtype b ≠ 0 →
      evalDerivation c' t ϑ b = 0 → MvPolyAevalCond_2 (G' g) (G' g * 𝓛.height) t := by
    intro n b hn1 hn2 hb' hNeA hz
    obtain ⟨q, b'', hqb, -, hq0Aux, hqe⟩ := hInv n K' γ' (Fin 𝓛.s) _ _ sumSubtypeAddSumSubtype W b hmonAux (boundedDegree_7 hsizeAux_2 hn1) hb'
      hPolyGtMap hminAux hNeA
    have hqt : derivationAux_2 c' t q = 0 := by
      have e1 : derivationAux_2 isAdicIdeal2 (xA ∘ vEqAlgIndependent 𝓛) q = evalDerivation isAdicIdeal2 (xA ∘ vEqAlgIndependent 𝓛) derivationAux_139 b'' * evalDerivation isAdicIdeal2 (xA ∘ vEqAlgIndependent 𝓛) derivationAux_139 b :=
        Subtype.ext (by push_cast; rw [hDerivationEq_6, hsub, hsub]; exact hqe)
      have e2 := congrArg z'.φ e1
      rwa [map_mul, hspec, hspec, hz, mul_zero, hDerivationEq_7] at e2
    obtain ⟨H, h0, hd, hc, hz'⟩ := mapZeroOneLeTwoPow diteEqLeftOfEqTrue c' hqb hq0Aux hqt
    have hPolyDvdG : G (G n) ≤ G (G (G (G g))) := hmono (hmono hn2)
    refine ⟨H, h0, hd.trans ((hmono hn2).trans hb.2.1), fun α => (hc α).trans ?_, hz'⟩
    calc (G (G n) : ℝ) * (1 + ∑ k, ht (c' k)) ≤ G (G (G (G g))) * ((1 + G g * G g) * 𝓛.height) :=
          mul_le_mul (by exact_mod_cast hPolyDvdG) hsum'
            (by have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => LiftCond_6.valNonneg2 (c' k); linarith)
            (by positivity)
      _ = ((G (G (G (G g))) * (1 + G g * G g) : ℕ) : ℝ) * 𝓛.height := by push_cast; ring
      _ ≤ G' g * 𝓛.height := mul_le_mul_of_nonneg_right (by exact_mod_cast hb.1) (by linarith)
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap ℚ K').injective
  have hSquarefreeEq := powBoundAux_429 hstepA.1 (G g)
  have hDerivativeEq_2 : g ≤ G g := by nlinarith [powBoundAux_429 hstepA.1 g]
  by_cases hunitAux_5 : evalDerivation c' t ϑ B = 0
  · exact Or.inl (hrel (G g) B le_rfl (by nlinarith) hBBound_6 hB0 hunitAux_5)
  by_cases hCommuteEq : evalDerivation c' t ϑ (Polynomial.derivative W) = 0
  · exact Or.inl (hrel (2 * G g) _ (by omega) (by nlinarith) (polynomialDerivative hsizeAux_2)
      (derivativeNeZero _ _ _ hmonAux hPolyGtMap hminAux) hCommuteEq)
  right
  have hcoord : FldZeroZero.coordVar ⟨W, B, A', hmonAux⟩ c' t ϑ = x :=
    funext fun l => by rw [FldZeroZero.coordVar, ← hordle l, mul_div_cancel_left₀ _ hunitAux_5]
  have boundedDegree_142 : ∀ i, BddDegA g (ρ i) := fun i => boundedDegree_69 Sum.inr_injective (hρ i ▸ hsize.2.2 i)
  have hreg : FldZeroZero.Regular ⟨W, B, A', hmonAux⟩ c' t ϑ := ⟨hCEq_4, hCommuteEq, fun l => by rw [hcoord]; exact isInt181.ne_zero l⟩
  have aevalAux_83 : ∀ i, aeval x' (ρ i) = 0 := fun i => by
    have := hzeroA (.inr i) (by simp [hT, vEqAlgIndependent])
    simpa [matrixCard, hρ i, aeval_rename] using this
  refine ⟨γ', inferInstance, ⟨W, B, A', hmonAux⟩, c', ϑ, ⟨hHspec_3.2.1.trans hb.2.2, boundedDegree_7 hsizeAux_2 hb.2.2,
    boundedDegree_7 hBBound_6 hb.2.2, fun l => boundedDegree_7 (hAb l) hb.2.2,
    fun i => MvPolyBddDegreeCond.boundedDegree (le_trans hDerivativeEq_2 hb.2.2) (boundedDegree_142 i)⟩, fun k => (hc' k).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hb.2.2) (by linarith)),
    isAdmissibleAux_9 _ ρ c' 𝓛.e x' sumSubtypeAddSumSubtype hAlgIndependentEq_2 hminAux hPolyGtMap hB0 hAx aevalAux_83, hreg, hcoord,
    ⟨θ, 1, MvPolyBddDegreeCond.boundedDegree hb.2.2 hθ, ⟨by simp, by simp; exact Nat.one_le_two_pow⟩, by simp, by
      simp [ϑ, derivationAux_2, aeval_def]⟩, ?_, ?_⟩
  · refine hS σ r 𝓛 x V A γ' ⟨W, B, A', hmonAux⟩ c' j ϑ hHspec_3.1 isInt181 hreg hcoord ?_
    intro S _ _ t' θ hAlgebraMapEq_22 hBuImpl
    let A₂ : γ' ⊕ (σ ⊕ Fin r) → Polynomial (MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ) :=
      Sum.elim (fun k => B * Polynomial.C (X (.inl k))) A'
    have hgenericImage : (fun l => evalDerivation (algebraMap ℚ K' ∘ c') (x' ∘ vEqAlgIndependent 𝓛) sumSubtypeAddSumSubtype (A₂ l) /
        evalDerivation (algebraMap ℚ K' ∘ c') (x' ∘ vEqAlgIndependent 𝓛) sumSubtypeAddSumSubtype B) = Sum.elim (algebraMap ℚ K' ∘ c') x' := by
      funext l
      rcases l with k | l
      · simp only [A₂, Sum.elim_inl, evalDerivation, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hB0 ⊢
        rw [mul_div_cancel_left₀ _ hB0]; simp [derivationAux_2]
      · simp only [A₂, Sum.elim_inr]; rw [← hAx l, mul_div_cancel_left₀ _ hB0]
    have hAlgebraMapGt : (fun l => evalDerivation (algebraMap ℚ S ∘ c') t' θ (A₂ l) *
        Ring.inverse (evalDerivation (algebraMap ℚ S ∘ c') t' θ B)) = Sum.elim (algebraMap ℚ S ∘ c')
          (fun l => evalDerivation (algebraMap ℚ S ∘ c') t' θ (A' l) *
            Ring.inverse (evalDerivation (algebraMap ℚ S ∘ c') t' θ B)) := by
      funext l
      rcases l with k | l
      · have hvAux := Ring.mul_inverse_cancel _ hBuImpl
        simp only [A₂, Sum.elim_inl, evalDerivation, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hvAux ⊢
        rw [mul_comm (Polynomial.eval₂ _ _ B), mul_assoc, hvAux, mul_one]; simp [derivationAux_2]
      · rfl
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ Set.range (vEqAlgIndependent 𝓛)
      · exact Or.inr hi
      left
      have hiTImpl : i ∉ T := by
        rw [hT, Finset.mem_map]; rintro ⟨b, -, hb'⟩; exact hi ⟨b, hb'⟩
      have rEqZero : aeval (Sum.elim (algebraMap ℚ K' ∘ c') x') (rename (Sum.map j id) (matrixCard 𝓛 i)) = 0 := by
        rw [aeval_rename]
        have heq : Sum.elim (algebraMap ℚ K' ∘ c') x' ∘ Sum.map j id = Sum.elim (algebraMap ℚ K' ∘ 𝓛.c) x' := by
          funext l; rcases l with k | l
          · simp [← hHspec_3.1]
          · rfl
        rw [heq]; exact hzeroA i hiTImpl
      have hgen : evalDerivation (algebraMap ℚ K' ∘ c') (x' ∘ vEqAlgIndependent 𝓛) sumSubtypeAddSumSubtype
          (domainGtForm B A₂ (rename (Sum.map j id) (matrixCard 𝓛 i))) = 0 := by
        rw [mvPolyEq_73 _ _ _ _ _ _ hB0, hgenericImage, rEqZero, mul_zero]
      have h := algebraMapEqZero_22 c' hAlgIndependentEq_2 hmonAux hminAux hPolyGtMap hgen t' θ hAlgebraMapEq_22
      rw [totalDegreeEq_6 _ _ _ _ _ _ hBuImpl, hAlgebraMapGt] at h
      exact (hBuImpl.pow _).mul_right_eq_zero.1 h
    · have hgen : evalDerivation (algebraMap ℚ K' ∘ c') (x' ∘ vEqAlgIndependent 𝓛) sumSubtypeAddSumSubtype
          (A' (vEqAlgIndependent 𝓛 i) - B * Polynomial.C (X (.inr i))) = 0 := by
        have := hAx (vEqAlgIndependent 𝓛 i)
        simp only [evalDerivation, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at this ⊢
        rw [← this]; simp [derivationAux_2]
      have h := algebraMapEqZero_22 c' hAlgIndependentEq_2 hmonAux hminAux hPolyGtMap hgen t' θ hAlgebraMapEq_22
      simp only [evalDerivation, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
      have hvAux := Ring.mul_inverse_cancel _ hBuImpl
      simp only [evalDerivation] at hvAux ⊢
      rw [sub_eq_zero.1 h, mul_right_comm, hvAux, one_mul]
      simp [derivationAux_2]
  · intro E _ _ z t₀ germAux_16 h hz hspecAux_2 hSubmodEqTop
    exact hP a G G' hstepA diteEqLeftOfEqTrue hInv γ' σ K' 𝓛.s r g ⟨W, B, A', hmonAux⟩ ρ c' (x' ∘ vEqAlgIndependent 𝓛) sumSubtypeAddSumSubtype t ϑ 𝓛.height
      ha ⟨hHspec_3.2.1, hsizeAux_2, hBBound_6, hAb, fun i => MvPolyBddDegreeCond.boundedDegree hDerivativeEq_2 (boundedDegree_142 i)⟩ carrier15 hc' hAlgIndependentEq_2
      hPolyGtMap hminAux hreg E z t₀ germAux_16 h hz hspecAux_2 hSubmodEqTop
end DegreeMapDomainDegreeDerivativeLtTheory
end Arithmetic.V.SubIffFam
end
end

/- P.M19351 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst CharZeroPointCond)
open Fintype (card)
open FinsetProdPowSubTheory InverseInverseMulCancelRightTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (LiftCond_6.valNonneg2)
namespace EtaleVarsRenameTheory
/-- 给出 subst c (rename (Sum.map id f) P) 的等价表达式。 -/ theorem elimEq_9 {γ ι κ F : Type} [CommRing F] (c : γ → F) (f : ι → κ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst c (rename (Sum.map id f) P) = rename f (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, subst] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    rcases k with k | k <;> simp [subst, hp]
/-- 证明条件 NumFieldRelativeInequalityAt_3。 -/ theorem inlUniv : NumFieldRelativeInequalityAt_3 := by
  intro σ _ _ r 𝓛 x V A isInt181
  classical
  have hT : ∀ i, Sum.inl (𝓛.e i) ∈ Finset.univ.map (vEqAlgIndependent 𝓛) := fun i =>
    Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩
  have hSubmodLeH : ∀ i, Sum.inl i ∈ Finset.univ.map (vEqAlgIndependent 𝓛) ↔ i ∈ Finset.univ.map 𝓛.e := fun i => by
    simp [vEqAlgIndependent]
  have hTr : ∀ k, Sum.inr k ∉ Finset.univ.map (vEqAlgIndependent 𝓛) := fun k => by simp [vEqAlgIndependent]
  have hMatrixCardEqRename : ∀ i, subst 𝓛.c (matrixCard 𝓛 (.inl i)) = rename Sum.inl (subst 𝓛.c (𝓛.R i)) := fun i =>
    elimEq_9 _ _ _
  have hMvPoly_15 : ∀ (y : σ ⊕ Fin r → ℚ) (P : MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ),
      aeval y (subst 𝓛.c P) = derivationAux_2 𝓛.c y P := fun y P => by
    exact (derivationEqAeval_2 (S := ℚ) 𝓛.c y P).symm
  refine ⟨?_, fun v hvT hvAux => ?_⟩
  · rintro (i | k) hi
    · beta_reduce
      rw [hMatrixCardEqRename, aeval_rename]
      exact isInt181.etale.1 i (by rwa [← hSubmodLeH])
    · beta_reduce
      exact (hMvPoly_15 x _).trans (isInt181.zero k)
  have hl : v ∘ Sum.inl = 0 := by
    refine isInt181.etale.2 (v ∘ Sum.inl) (fun l hl => hvT _ ((hSubmodLeH l).2 hl)) (fun i hi => ?_)
    have h := hvAux (.inl i) (by rwa [hSubmodLeH])
    beta_reduce at h ⊢
    rw [hMatrixCardEqRename, Fintype.sum_sum_type] at h
    simp only [pderiv_rename Sum.inl_injective, aeval_rename] at h
    have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst 𝓛.c (𝓛.R i)) : MvPolynomial (σ ⊕ Fin r) ℚ) = 0 :=
      fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
        exact Sum.inl_ne_inr ha
    simpa [h0] using h
  have hr : v ∘ Sum.inr = 0 := by
    let M : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun j k => aeval x (pderiv (.inr k) (subst 𝓛.c (𝓛.ρ j)))
    have hM : M.det ≠ 0 := by
      have h := isInt181.hAevalNeZero
      rw [matrixDependent, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
      exact h
    refine Matrix.eq_zero_of_mulVec_eq_zero hM (funext fun j => ?_)
    have h := hvAux (.inr j) (hTr j)
    beta_reduce at h
    rw [Fintype.sum_sum_type] at h
    simp only [show ∀ l, v (.inl l) = 0 from fun l => congrFun hl l, zero_mul, Finset.sum_const_zero,
      zero_add] at h
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  funext l
  rcases l with l | l
  · exact congrFun hl l
  · exact congrFun hr l
end EtaleVarsRenameTheory
end Arithmetic.V.SubIffFam
end
end

/- P.M97246 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases
open Polynomial
/-- 证明 g ∣ f ^ g.natDegree。 -/ private theorem gDvdNatDegree {L : Type*} [Field L] [IsAlgClosed L] {g f : L[X]} (hg : g.Monic)
    (hf : ∀ α, g.eval α = 0 → f.eval α = 0) : g ∣ f ^ g.natDegree :=
  calc g = (g.roots.map fun a => X - C a).prod := (IsAlgClosed.splits g).eq_prod_roots_of_monic hg
    _ ∣ (g.roots.map fun _ => f).prod := Multiset.prod_dvd_prod_of_dvd _ _ fun a ha =>
        dvd_iff_isRoot.mpr (hf a ((mem_roots hg.ne_zero).mp ha))
    _ = f ^ Multiset.card g.roots := by simp
    _ ∣ f ^ g.natDegree := pow_dvd_pow f (card_roots' g)
/-- 证明条件 PolyMvPolyCond_22。 -/ theorem mvPolyAlgClosure : PolyMvPolyCond_22 := by
  intro κ _ s W f hW hf S _ _ t ϑ hEvalDerivationEqZero
  let φ : MvPolynomial (Fin s) κ →+* AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)) := algebraMap _ _
  have hφ : Function.Injective φ := by
    change Function.Injective (algebraMap _ _)
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) κ) (FractionRing (MvPolynomial (Fin s) κ))]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) κ)) (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)))).injective.comp
      (IsFractionRing.injective _ _)
  have hdvd : W.map φ ∣ (f ^ (W.map φ).natDegree).map φ := by
    rw [Polynomial.map_pow]
    refine gDvdNatDegree (hW.map φ) fun α hα => ?_
    rw [eval_map, ← aeval_def] at hα ⊢
    exact hf α hα
  have hmodAux : Polynomial.modByMonic (f ^ (W.map φ).natDegree) W = 0 := by
    apply Polynomial.map_injective φ hφ
    rw [Polynomial.map_modByMonic φ hW, Polynomial.map_zero, modByMonic_eq_zero_iff_dvd (hW.map φ)]
    exact hdvd
  obtain ⟨q, hq⟩ := (modByMonic_eq_zero_iff_dvd hW).mp hmodAux
  have h := congrArg (Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom ϑ) hq
  rw [eval₂_pow, eval₂_mul, hEvalDerivationEqZero, zero_mul] at h
  exact eq_zero_of_pow_eq_zero h
end Arithmetic.Variants.TowerComparisons.SubEqCases
end
end

/- P.M95796 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases
open Arithmetic.V.SubIffFam
open Fintype (card)
/-- 证明条件 DenCond_2。 -/ theorem placeMulEq (equationA : DerivationPolyCond) (hroots : PolyMvPolyCond_22) (hspanA : ArithVariantsCond_49)
    (htan : ArithVariantsCond_42) (hint : ArithVariantsCond_47) : DenCond_2 := by
  intro place mulEq_31 ext a G G' hstepA hdegAux γ σ Ω _ _ _ _ _ _ s r g 𝒮 ρ e c t ϑ hcard hsize hvalid hreg hind
  obtain ⟨κ, hc, D, hfg, hspImpl⟩ := hspanA mulEq_31 equationA γ σ Ω s r 𝒮 c t ϑ hreg hind
  have hs : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  choose q hq using fun b => hint place mulEq_31 ext equationA hroots a G G' hstepA hdegAux γ σ Ω s r g 𝒮 ρ c κ hc (D b) hfg
    hs hcard hsize
  refine ⟨fun b k => (D b ⟨c k, hc k⟩ : Ω), q, t, ϑ, fun b I l k => (hq b).1 I l k, hreg, hspImpl, ?_⟩
  intro S' _ _ t' sumSubtypeAddSumSubtype _ hIdealEqBy_3 b
  exact ⟨htan mulEq_31 ext equationA hroots γ σ Ω s r 𝒮 ρ e c κ hc (D b) hfg hvalid S' t' sumSubtypeAddSumSubtype hIdealEqBy_3,
    fun I y hI hvAux l => (hq b).2 S' t' sumSubtypeAddSumSubtype hIdealEqBy_3 I y hI hvAux l⟩
end Arithmetic.Variants.TowerComparisons.SubEqCases
end
end

end

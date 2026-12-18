import Conjectures.Goldbach.AlreadSumProduct.SharpInequalityAssembly2
import Conjectures.Goldbach.AlreadSumProduct.ChartSizes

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

/-! 按导子个数下降，估计导数矩阵的行空间。估计局部坐标变换的分子和分母。 -/

/- P.M87979 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.MatFld
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One
open Fintype (card)
namespace MatrixCondCond_4
/-- 给出 derivationAux_2 c x P 的等价表达式。 -/ private theorem derivationEqAeval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : derivationAux_2 c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl
/-- 由 elim 构造 zMod8。 -/ private def zMod8 {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)
/-- 证明条件 MvPolyBddDegreeCond_3。 -/ private theorem elimSym (hB : MvPolyBddDegreeCond) (hIQ : NumDenCond) {κ γ' ι Ψ Φ S : Type} [Fintype Ψ]
    [CommRing S] (F e : ℕ) (algMapA : κ → ℚ) (c' : γ' → ℚ) (x : ι → ℚ) (cS : κ ⊕ γ' → S) (q : Φ → ℚ) (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (hXEq_9 : q ∘ co = x)
    (hsym : ∀ f, BddDegA e (num f) ∧ BddDegA e (den f) ∧ derivationAux_2 (Sum.elim algMapA c') x (den f) ≠ 0 ∧
      derivationAux_2 (Sum.elim algMapA c') x (den f) * q (sym f) = derivationAux_2 (Sum.elim algMapA c') x (num f))
    (hunit : ∀ f, IsUnit (derivationAux_2 cS (v ∘ co) (den f)) ∧
      v (sym f) * derivationAux_2 cS (v ∘ co) (den f) = derivationAux_2 cS (v ∘ co) (num f))
    (cardAux_136 : ∀ h, BddDegA (2 * (F + 1) * (card Ψ * e + 1)) h → derivationAux_2 (Sum.elim algMapA c') x h = 0 →
      derivationAux_2 cS (v ∘ co) h = 0) :
    MvPolyBddDegreeCond_3 F (Sum.elim algMapA (q ∘ Sum.elim co sym)) (Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym)) := by
  have key := hIQ hB F e ((κ ⊕ γ') ⊕ ι) Ψ ℚ S (Sum.elim (Sum.elim algMapA c') x) (Sum.elim cS (v ∘ co)) num den
    (q ∘ sym) (v ∘ sym) (fun f => ⟨(hsym f).1, (hsym f).2.1⟩)
    (fun f => by
      rw [← derivationEqAeval, ← derivationEqAeval]
      exact ⟨(hsym f).2.2.1, (hsym f).2.2.2⟩)
    (fun f => by
      rw [← derivationEqAeval, ← derivationEqAeval, mul_comm]
      exact hunit f)
    (fun h hb h0 => by
      rw [← derivationEqAeval] at h0 ⊢
      exact cardAux_136 h hb h0)
  have hy : Sum.elim (Sum.elim (Sum.elim algMapA c') x) (q ∘ sym) ∘ zMod8 = Sum.elim algMapA (q ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f
    · rfl
    · exact (congrFun hXEq_9 l).symm
    · rfl
  have hw : Sum.elim (Sum.elim cS (v ∘ co)) (v ∘ sym) ∘ zMod8 =
      Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f <;> rfl
  intro h hb h0
  have hb' : BddDegA F (rename (zMod8 (γ' := γ')) h) :=
    (hB (κ ⊕ (ι ⊕ Ψ)) (((κ ⊕ γ') ⊕ ι) ⊕ Ψ) F F h 0).2.2.2.2.2.2.2.2.2.1 hb _
  have := key _ hb' (by rw [aeval_rename, hy]; exact h0)
  rwa [aeval_rename, hw] at this
/-- 证明 (𝒩.name.x l).elim 0 v = v (co l)。 -/ private theorem nameEq_2 (hB : MvPolyBddDegreeCond) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : IsAlgClosedCharZeroCond_2 σ r} {𝒩 : NameKind σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → ℚ}
    {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ} {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ}
    {q : Φ → ℚ} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (elimSym_2 : MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (hXEq_9 : q ∘ co = x)
    (cardAux_136 : MvPolyBddDegreeCond_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let F := arithmeticVariants (card σ + r) g W D l'
  have hF : 2 ≤ F := by simp only [F, arithmeticVariants]; omega
  have mono : ∀ (P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ) (a b : ℕ), a ≤ b → BddDegA a P → BddDegA b P :=
    fun P a b => (hB _ Empty a b P 0).1
  have hX : ∀ i : 𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ), BddDegA 1 (X i : MvPolynomial _ ℤ) := (hB _ Empty 0 0 0 0).2.2.1
  have hx : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg PrimeSubfieldCond.x elimSym_2.names) l
  have algebraMapAux_162 : q (co l) = x l := congrFun hXEq_9 l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hx
    have h0 : aeval (Sum.elim 𝓛.c (q ∘ Sum.elim co sym)) (X (.inr (.inl l)) : MvPolynomial (𝓛.γ ⊕ _) ℤ) = 0 := by
      rw [aeval_X]
      exact algebraMapAux_162.trans hx.symm
    have := cardAux_136 _ (mono _ 1 F (by omega) (hX _)) h0
    rw [aeval_X] at this
    exact this.symm
  | some φ =>
    rw [hn] at hx
    obtain ⟨p, hp⟩ := elimSym_2.named (.inl l) φ hn
    subst hp
    let P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p) - X (.inr (.inl l))
    have hb : BddDegA F P := by
      let Y : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr (.inl l))
      let Z : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p)
      have hneg : BddDegA 1 (-Y) := (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Y 0).2.2.2.2.1 (hX _)
      have haddAux : BddDegA 2 (Z + -Y) :=
        (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Z (-Y)).2.2.2.2.2.1 (hX _) hneg
      have hP : P = Z + -Y := sub_eq_add_neg _ _
      rw [hP]
      exact mono _ 2 F hF haddAux
    have h0 : aeval (Sum.elim 𝓛.c (q ∘ Sum.elim co sym)) P = 0 := by
      simp only [P, map_sub, aeval_X]
      exact sub_eq_zero.mpr (hx.trans algebraMapAux_162.symm)
    have := cardAux_136 P hb h0
    simp only [P, map_sub, aeval_X] at this
    exact sub_eq_zero.mp this
end MatrixCondCond_4
open MatrixCondCond_4 in
/-- 证明条件 MatrixCondCond_4。 -/ theorem numDen : MatrixCondCond_4 := by
  intro hB hIQ hE hC pderiv11 hN σ γ' γ Φ ψ Ψ _ _ _ s r r' δ g e W D l' 𝓛 𝒩 𝓜 I c' matrixMvPoly x V A ν q num den co sym hM
    hXEq_9 elimSym_2 hsym S _ c T Θ v hI hP hT hunit cardAux_136
  have hElimSymEq := elimSym hB hIQ (arithmeticVariants (card σ + r) g W D l') e 𝓛.c c' x (c ∘ matrixMvPoly) q v co sym num den
    hXEq_9 hsym hunit cardAux_136
  have hu : ∀ φ, IsUnit (v φ) := fun φ =>
    IsUnit.of_mul_eq_one _ ((hM S c T Θ v hI hP.1 hP.2.1 hP.2.2).2.1 φ)
  have hT' : ∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i := fun i =>
    (nameEq_2 hB elimSym_2 hXEq_9 hElimSymEq (.inl (𝓛.e i))).trans (hT i)
  exact ⟨hE hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ matrixMvPoly ∘ Sum.inl) T v elimSym_2 hElimSymEq hu hT',
    hC hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ matrixMvPoly ∘ Sum.inl) v elimSym_2 hElimSymEq hu,
    pderiv11 hB hN σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ matrixMvPoly ∘ Sum.inl) v elimSym_2 hElimSymEq hu⟩
end Arithmetic.Variants.TowerComparisons.MatFld
end
end

/- P.M09733 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.MatFld
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond
open Fintype (card)
namespace MvPolyQuotOfSizeCond
variable {τ Ψ : Type}
/-- 取值为 sumAlgEquiv ℤ Ψ τ (rename Sum.swap P)。 -/ def split (P : MvPolynomial (τ ⊕ Ψ) ℤ) : MvPolynomial Ψ (MvPolynomial τ ℤ) :=
  sumAlgEquiv ℤ Ψ τ (rename Sum.swap P)
/-- 用有限和定义 domainGtForm。 -/ def domainGtForm [Fintype Ψ] (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (P : MvPolynomial (τ ⊕ Ψ) ℤ) : MvPolynomial τ ℤ :=
  ∑ β ∈ (split P).support, (split P).coeff β * ∏ f, num f ^ β f * den f ^ (g - β f)
/-- 化简左端为 aeval (Sum.elim w q) P。 -/ theorem evalEqAeval_10 {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q (split P) = aeval (Sum.elim w q) P := by
  have key : (eval₂Hom (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q).comp
      ((sumAlgEquiv ℤ Ψ τ).toRingHom.comp (rename Sum.swap).toRingHom) =
      (aeval (Sum.elim w q) : MvPolynomial (τ ⊕ Ψ) ℤ →ₐ[ℤ] K).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) ?_
    · simp
    · rintro (t | f) <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact RingHom.congr_fun key P
/-- 证明 β f ≤ P.totalDegree。 -/ theorem logBound_6 {P : MvPolynomial (τ ⊕ Ψ) ℤ} {β : Ψ →₀ ℕ} (hβ : β ∈ (split P).support) (f : Ψ) :
    β f ≤ P.totalDegree := by
  obtain ⟨γ, hγ⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hβ)
  rw [split, sumAlgEquivEqCoeff] at hγ
  have h := totalDegreeBound _ (mem_support_iff.mpr hγ) (Sum.inl f)
  simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h
  exact h.trans (totalDegree_rename_le _ _)
/-- 以 supportCoeff P 作为有限和的上界。 -/ theorem supportLeSupportCoeff_2 (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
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
        (fun x => Finsupp.sumElim x.1 x.2), (R.coeff y).natAbs := (Finset.sum_image (f := fun y => (R.coeff y).natAbs) hinj).symm
    _ ≤ ∑ y ∈ R.support, (R.coeff y).natAbs := by
        refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun x hx => ?_)
        rw [Finset.mem_sigma] at hx
        have h := mem_support_iff.mp hx.2
        rw [split, sumAlgEquivEqCoeff] at h
        exact mem_support_iff.mpr h
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeCard_5 [Fintype Ψ] {g e : ℕ} {num den : Ψ → MvPolynomial τ ℤ}
    (hnd : ∀ f, BddDegA e (num f) ∧ BddDegA e (den f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ} (hP : BddDegA g P) :
    BddDegA (g + card Ψ * (g * e)) (domainGtForm g num den P) := by
  have htermA : ∀ β ∈ (split P).support,
      BddDegA (card Ψ * (g * e)) (∏ f, num f ^ β f * den f ^ (g - β f)) := by
    intro β hβ
    have h := boundedDegreeMembership_3 Finset.univ (fun f => num f ^ β f * den f ^ (g - β f)) (g := g * e) fun f _ => by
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
/-- 给出 aeval w (domainGtForm g num den P) 的等价表达式。 -/ theorem aevalEq_83 [Fintype Ψ] {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) {g : ℕ} {num den : Ψ → MvPolynomial τ ℤ}
    (hq : ∀ f, aeval w (den f) * q f = aeval w (num f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ} (hP : P.totalDegree ≤ g) :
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
/-- 证明条件 MvPolyQuotOfSizeCond。 -/ theorem numDen_3 : MvPolyQuotOfSizeCond := by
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
end Arithmetic.Variants.TowerComparisons.MatFld
end
end

/- P.M91567 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.MatFld
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond
open Fintype (card)
namespace NumDenCond
variable {τ Ψ : Type} [Fintype Ψ]
/-- 用有限和定义 domainGtForm。 -/ def domainGtForm (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (h : MvPolynomial (τ ⊕ Ψ) ℤ) : MvPolynomial τ ℤ :=
  ∑ a ∈ h.support, C (h.coeff a) * (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1 1 *
    ∏ f, num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f)))
/-- 给出 ∏ i ∈ a.support, x i ^ a i 的等价表达式。 -/ theorem supportEqFinsupp {R : Type} [CommRing R] (a : τ ⊕ Ψ →₀ ℕ) (x : τ ⊕ Ψ → R) :
    ∏ i ∈ a.support, x i ^ a i =
      ((Finsupp.sumFinsuppEquivProdFinsupp a).1.prod fun i k => x (Sum.inl i) ^ k) *
        ∏ f, x (Sum.inr f) ^ a (Sum.inr f) := by
  change a.prod (fun i k => x i ^ k) = _
  obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
  rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.prod_sumElim]
  simp only [Function.comp_def, Finsupp.sumElim_inr]
  rw [Finsupp.prod_fintype p.2 _ fun _ => pow_zero _]
/-- 给出 aeval u (domainGtForm g num den h) 的等价表达式。 -/ theorem aevalEq_83 {R : Type} [CommRing R] {g : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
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
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeMonom {g : ℕ} {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g) {a : τ ⊕ Ψ →₀ ℕ}
    (ha : a ∈ h.support) : BddDegA g (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1 (1 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · rw [totalDegree_monomial _ one_ne_zero]
    refine le_trans ?_ ((le_totalDegree ha).trans hg)
    obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
    rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.sum_sumElim]
    exact Nat.le_add_right _ _
  · change supportCoeff _ ≤ _
    rw [supportCoeffLeNatAbs]
    simpa using Nat.one_le_two_pow
/-- 证明 (num ^ k * den ^ (g - k)) 满足规模界 (g * e)。 -/ theorem boundedDegreeNum {g e k : ℕ} {num den : MvPolynomial τ ℤ} (hn : BddDegA e num) (hd : BddDegA e den)
    (hk : k ≤ g) : BddDegA (g * e) (num ^ k * den ^ (g - k)) := by
  have := boundedDegree_3 (boundedDegree_4 hn k) (boundedDegree_4 hd (g - k))
  rwa [← add_mul, Nat.add_sub_cancel' hk] at this
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeMemMul {ι σ : Type} {g G : ℕ} (s : Finset ι) (c : ι → ℤ) (T : ι → MvPolynomial σ ℤ)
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
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeCard_5 {g e : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    (hnd : ∀ f, BddDegA e (num f) ∧ BddDegA e (den f)) {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hh : BddDegA g h) :
    BddDegA (g + (g + card Ψ * (g * e))) (domainGtForm g num den h) := by
  refine boundedDegreeMemMul h.support (fun a => h.coeff a) _ hh.2 fun a ha =>
    boundedDegree_3 (boundedDegreeMonom hh.1 ha) ?_
  have := boundedDegreeMembership_3 (Finset.univ : Finset Ψ)
    (fun f => num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f))) fun f _ =>
      boundedDegreeNum (hnd f).1 (hnd f).2 ((totalDegreeBound h ha _).trans hh.1)
  rwa [Finset.card_univ] at this
end NumDenCond
/-- 证明条件 NumDenCond。 -/ theorem numDen_2 : NumDenCond := by
  intro _ g e τ Ψ K S _ _ _ y w num den q q' hnd hy hw cardAux_136 h hh h0
  have hK := NumDenCond.aevalEq_83 num den hh.1 y q fun f => (hy f).2
  have hS := NumDenCond.aevalEq_83 num den hh.1 w q' fun f => (hw f).2
  have hB : BddDegA (2 * (g + 1) * (card Ψ * e + 1)) (NumDenCond.domainGtForm g num den h) :=
    boundedDegree (by nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le (card Ψ * g * e)])
      (NumDenCond.boundedDegreeCard_5 num den hnd hh)
  have h1 := cardAux_136 _ hB (by rw [hK, h0, mul_zero])
  rw [hS] at h1
  exact ((IsUnit.prod_iff.mpr fun f _ => (hw f).1).pow g).mul_right_eq_zero.mp h1
end Arithmetic.Variants.TowerComparisons.MatFld
end
end

/- P.M00411 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.MatFld
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
/-- 证明 (rename f P) 满足规模界 g。 -/ private theorem boundedDegreeMvPoly_13 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (h : BddDegA g P) : BddDegA g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2
/-- 化简左端为 rename Sum.inl (subst c P)。 -/ private theorem renameEq_7 {σ γ γ' : Type} {r : ℕ} (c : γ → ℚ) (c' : γ' → ℚ)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl (Sum.inl : σ → σ ⊕ Fin r)) P) =
      rename Sum.inl (subst c P) := by
  simp only [subst, aeval_rename]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rcases i with k | l <;> simp [hp]
/-- 化简左端为 subst c P。 -/ private theorem elimEq_35 {ι γ γ' : Type} (c : γ → ℚ) (c' : γ' → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl id) P) = subst c P := by
  have h : (Sum.elim (fun k => C (Sum.elim c c' k)) X ∘ Sum.map Sum.inl id : γ ⊕ ι → MvPolynomial ι ℚ) =
      Sum.elim (fun k => C (c k)) X := by
    funext i
    rcases i with k | l <;> rfl
  simp only [subst, aeval_rename, h]
/-- 证明 aeval x (subst c P) = derivationAux_2 c x P。 -/ private theorem aevalEq_15 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c P) = derivationAux_2 c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* ℚ) = derivationAux_2 c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [derivationAux_2]
    · rintro (k | l) <;> simp [derivationAux_2]
  exact RingHom.congr_fun h P
/-- 化简左端为 0。 -/ private theorem pderivEqZero_4 {σ ν : Type} (Q : MvPolynomial σ ℚ) (j : ν) :
    pderiv (Sum.inr j : σ ⊕ ν) (rename Sum.inl Q) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (vars_rename _ _ h)
  exact Sum.inl_ne_inr hk
/-- 证明条件 RelativeInequalityAtBddDegree。 -/ theorem elimInl_2 : RelativeInequalityAtBddDegree := by
  intro σ γ' _ _ r g 𝓛 c' x V A hS hA
  classical
  have hF : ∀ l, subst (Sum.elim 𝓛.c c') (mvPolyAux_104 𝓛 γ' (.inl l)) = rename Sum.inl (subst 𝓛.c (𝓛.R l)) :=
    fun l => renameEq_7 𝓛.c c' (𝓛.R l)
  have hG : ∀ i, subst (Sum.elim 𝓛.c c') (mvPolyAux_104 𝓛 γ' (.inr i)) = subst 𝓛.c (𝓛.ρ i) :=
    fun i => elimEq_35 𝓛.c c' (𝓛.ρ i)
  have hT : ∀ l, Sum.inl l ∈ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) ↔ l ∈ Finset.univ.map 𝓛.e := by
    intro l; simp [Finset.mem_map]
  have hT' : ∀ i, Sum.inr i ∉ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) := by
    intro i; simp [Finset.mem_map]
  refine ⟨?_, ?_, ?_⟩
  · rintro (l | i)
    · exact boundedDegreeMvPoly_13 (Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩) (hS.2.1 l)
    · exact boundedDegreeMvPoly_13 (Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩)
        (hS.2.2 i)
  · rintro (l | i) hi <;> dsimp only
    · rw [hF, aeval_rename]
      exact hA.etale.1 l fun h => hi ((hT l).2 h)
    · rw [hG, aevalEq_15]
      exact hA.zero i
  · intro v hvAux hsum
    have h1 : v ∘ Sum.inl = 0 := by
      apply hA.etale.2
      · intro l hl
        exact hvAux _ ((hT l).2 hl)
      · intro l hl
        dsimp only
        have := hsum (.inl l) fun h => hl ((hT l).1 h)
        dsimp only at this
        rw [hF, Fintype.sum_sum_type] at this
        simpa [pderiv_rename Sum.inl_injective, aeval_rename, pderivEqZero_4] using this
    have h2 : v ∘ Sum.inr = 0 := by
      have hdetAux := hA.hAevalNeZero
      rw [matrixDependent, AlgHom.map_det] at hdetAux
      by_contra hNeA
      refine hdetAux (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hNeA, ?_⟩)
      funext i
      have := hsum (.inr i) (hT' i)
      dsimp only at this
      rw [hG, Fintype.sum_sum_type] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm, show ∀ l, v (.inl l) = 0 from congrFun h1] using this
    funext l
    rcases l with l | j
    · exact congrFun h1 l
    · exact congrFun h2 j
end Arithmetic.Variants.TowerComparisons.MatFld
end
end

/- P.M11141 -/
section
namespace Arithmetic.Variants.TowerComparisons.MatFld
open Arithmetic.One
open Fintype (card)
namespace EtaleCoordinatesShiftCond
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r : ℕ}
/-- 用和定义 analyticAtEq_3。 -/ def analyticAtEq_3 (κ : EtaleCoord σ s s' r) :
    Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) × (Fin s' → σ ⊕ Fin r) :=
  (κ.kind, κ.real, κ.e, κ.i₀, κ.τ, κ.B)
omit [Fintype σ] [DecidableEq σ] in
/-- 证明单射性。 -/ theorem injectiveEtaleCoordinates : Function.Injective (analyticAtEq_3 : EtaleCoord σ s s' r → _) := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [analyticAtEq_3, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl
/-- 用和定义 univPiFinset_3。 -/ def univPiFinset_3 (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ) :
    Finset (Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) × (Fin s' → σ ⊕ Fin r)) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(W : ℤ)) W) ×ˢ
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ
/-- 证明左端属于 univPiFinset_3 σ s s' r W。 -/ theorem memProductMemUnivMem {W : ℕ} {κ : EtaleCoord σ s s' r} (h : κ.ShiftCond W) : analyticAtEq_3 κ ∈ univPiFinset_3 σ s s' r W := by
  simp only [univPiFinset_3, analyticAtEq_3, Finset.mem_product, Finset.mem_univ, Fintype.mem_piFinset, Finset.mem_Icc, true_and,
    and_true]
  intro l
  have := h.1 l
  omega
/-- 估计 card (Fin (s + r) ≃ σ ⊕ Fin r) 的上界。 -/ theorem cardBound_110 : card (Fin (s + r) ≃ σ ⊕ Fin r) ≤ (card σ + r).factorial := by
  rcases isEmpty_or_nonempty (Fin (s + r) ≃ σ ⊕ Fin r) with _ | ⟨⟨τ⟩⟩
  · simp
  · rw [Fintype.card_equiv τ, Fintype.card_congr τ, Fintype.card_sum, Fintype.card_fin]
/-- 估计 (univPiFinset_3 σ s s' r W).card 的上界。 -/ theorem cardBound_127 (W : ℕ) : (univPiFinset_3 σ s s' r W).card ≤ arithmeticVariants_3 (card σ + r) s' W := by
  set N := card σ + r
  have hN : card (σ ⊕ Fin r) = N := by simp [N]
  have hIccEqIco : (Finset.Icc (-(W : ℤ)) W).card = 2 * W + 1 := by
    rw [Int.card_Icc]; omega
  have hpi : (Fintype.piFinset fun _ : σ ⊕ Fin r => Finset.Icc (-(W : ℤ)) W).card = (2 * W + 1) ^ N := by
    rw [Fintype.card_piFinset, hIccEqIco, Finset.prod_const, Finset.card_univ, hN]
  simp only [univPiFinset_3, Finset.card_product, Finset.card_univ, hpi, Fintype.card_fin, Fintype.card_bool,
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
/-- 证明条件 EtaleCoordinatesShiftCond。 -/ theorem etaleCoordinatesInjOn : EtaleCoordinatesShiftCond := by
  intro σ _ _ s s' r W
  have hsub : analyticAtEq_3 '' {κ : EtaleCoord σ s s' r | κ.ShiftCond W} ⊆ ↑(univPiFinset_3 σ s s' r W) := by
    rintro _ ⟨κ, hκ, rfl⟩
    exact memProductMemUnivMem hκ
  have hinj : Set.InjOn analyticAtEq_3 {κ : EtaleCoord σ s s' r | κ.ShiftCond W} := injectiveEtaleCoordinates.injOn
  refine ⟨Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj, ?_⟩
  rw [← hinj.ncard_image]
  calc (analyticAtEq_3 '' {κ : EtaleCoord σ s s' r | κ.ShiftCond W}).ncard ≤ (↑(univPiFinset_3 σ s s' r W) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (univPiFinset_3 σ s s' r W).card := Set.ncard_coe_finset _
    _ ≤ arithmeticVariants_3 (card σ + r) s' W := cardBound_127 W
end Arithmetic.Variants.TowerComparisons.MatFld
end

/- P.M76590 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.MatFld
open Arithmetic.One
namespace EtaleCoordinatesEvalEq
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
/-- 证明 lead (M.map f) τ i = f (lead M τ i)。 -/ theorem leadEq {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (M.map f) τ i = f (lead M τ i) := by
  unfold lead
  rw [RingHom.map_det]
  rfl
/-- 给出 adjugateEqPerm (M.map f) τ i l 的等价表达式。 -/ theorem unfoldRingHomEq {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin n) (l : ι) :
    adjugateEqPerm (M.map f) τ i l = f (adjugateEqPerm M τ i l) :=
  leadEq f M _ _
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : EtaleCoord σ s s' r)
  (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' S)
omit [Fintype σ] in
/-- 由外延性得 κ.fmA (z.map f) = (κ.fmA z).map f。 -/ theorem hahnSeriesMemForms : κ.fmA (z.map f) = (κ.fmA z).map f := by
  ext l c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp only [EtaleCoord.fmA, PrimeSubfieldCond.map, Matrix.map_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> simp
omit [Fintype σ] in
/-- 给出 κ.mvPolyAux_31 (z.map f) i 的等价表达式。 -/ theorem mvPolyEq_159 (i : Fin (s + r + 1)) : κ.mvPolyAux_31 (z.map f) i = f (κ.mvPolyAux_31 z i) := by
  unfold EtaleCoord.mvPolyAux_31
  rw [hahnSeriesMemForms, leadEq]
omit [Fintype σ] [DecidableEq σ] in
/-- 证明 κ.algMap (z.map f) = f (κ.algMap z)。 -/ theorem intermediateFieldEqAlgebraMap_2 : κ.algMap (z.map f) = f (κ.algMap z) := by
  unfold EtaleCoord.algMap
  rw [RingHom.map_det]
  rfl
omit [Fintype σ] [DecidableEq σ] in
/-- 由定义得 (z.map f).x l = f (z.x l)。 -/ theorem mapMatrixEq_3 (l : σ ⊕ Fin r) : (z.map f).x l = f (z.x l) := rfl
omit [Fintype σ] [DecidableEq σ] in
/-- 由外延性得含矩阵的等式。 -/ theorem matrixGtSnoc (a : Fin r') : (Matrix.of fun l' => Fin.snoc (α := fun _ => S') ((z.map f).A l') ((z.map f).ν l' a)) =
    (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a)).map f := by
  ext l c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [PrimeSubfieldCond.map]
end EtaleCoordinatesEvalEq
open EtaleCoordinatesEvalEq in
/-- 证明条件 EtaleCoordinatesEvalEq。 -/ theorem etaleCoordinatesEvalEq : EtaleCoordinatesEvalEq := by
  intro σ _ _ s s' r r' D W l' κ S S' _ _ f z
  refine ⟨mvPolyEq_159 f κ z, intermediateFieldEqAlgebraMap_2 f κ z, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨(_ | l), (a | j)⟩) | (_ | j)) <;>
      simp [EtaleCoord.evalE2, mapMatrixEq_3, mvPolyEq_159, intermediateFieldEqAlgebraMap_2, hahnSeriesMemForms, unfoldRingHomEq, matrixGtSnoc, leadEq, apply_ite f, map_ofNat]
  · simp [EtaleCoord.mvP4, mapMatrixEq_3, mvPolyEq_159, map_prod]
end Arithmetic.Variants.TowerComparisons.MatFld
end
end

/- P.M41903 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.MatFld
open MvPolynomial Arithmetic.V.EffectiveForm Matrix
open Fintype (card)
namespace MatrixMvPolyCond_2
variable {ι τ K : Type} [Fintype ι] [DecidableEq ι] [Field K]
/-- 证明 aeval w M.det = (M.map (aeval w)).det。 -/ theorem aevalEqMatrix (w : τ → K) (M : Matrix ι ι (MvPolynomial τ ℤ)) :
    aeval w M.det = (M.map (aeval w)).det := by
  rw [AlgHom.map_det]
  rfl
omit [Fintype ι] in
/-- 证明 (M.updateCol j b i k) 满足规模界 g。 -/ theorem boundedDegreeUpdateCol {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (j : ι)
    (hM : ∀ i k, BddDegA g (M i k)) (hb : ∀ i, BddDegA g (b i)) (i k : ι) :
    BddDegA g (M.updateCol j b i k) := by
  rw [updateCol_apply]
  split_ifs
  · exact hb i
  · exact hM i k
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeCard (hL : MvPolyBddDegreeCond) {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ)) (hM : ∀ i k, BddDegA g (M i k)) :
    BddDegA ((card ι + 1) * (g + card ι + 1)) M.det := by
  have h := (hL τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM
  refine (hL τ ι _ _ M.det 0).1 ?_ h
  nlinarith
/-- 证明 A.det 非零。 -/ theorem matNeZero4 (A : Matrix ι ι K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨v, hvAux, hAv⟩ := exists_mulVec_eq_zero_iff.2 h
  exact hvAux (hA v hAv)
/-- 证明 A.det * y j = (A.updateCol j c).det。 -/ theorem detEqUpdateCol (A : Matrix ι ι K) (c y : ι → K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) (hy : A *ᵥ y = c)
    (j : ι) : A.det * y j = (A.updateCol j c).det := by
  have h : A.det • y = A.cramer c := by
    have := hA (A.det • y - A.cramer c)
    rw [mulVec_sub, mulVec_smul, mulVec_cramer, hy, sub_self] at this
    exact sub_eq_zero.1 (this rfl)
  rw [← cramer_apply, ← h]
  rfl
end MatrixMvPolyCond_2
open MatrixMvPolyCond_2 in
/-- 证明条件 MatrixMvPolyCond_2。 -/ theorem matrixEq_53 : MatrixMvPolyCond_2 := by
  intro hL g ι τ K _ _ _ w M b y hM hb hinj hy j
  set A := M.map (aeval w)
  have hmul : ∀ u : ι → K, A *ᵥ u = fun i => ∑ k, aeval w (M i k) * u k := fun u => by
    ext i
    simp [A, mulVec, dotProduct]
  have hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0 := fun u hu =>
    hinj u fun i => by rw [← congrFun (hmul u) i, hu]; rfl
  refine ⟨(M.updateCol j b).det, M.det, boundedDegreeCard hL _ (boundedDegreeUpdateCol M b j hM hb), boundedDegreeCard hL M hM, ?_, ?_⟩
  · rw [aevalEqMatrix]
    exact matNeZero4 A hA
  · rw [aevalEqMatrix, aevalEqMatrix, Matrix.map_updateCol]
    exact detEqUpdateCol A _ y hA (by rw [hmul]; ext i; exact hy i) j
end Arithmetic.Variants.TowerComparisons.MatFld
end
end

/- P.M51477 -/
section
namespace Arithmetic.Variants.TowerComparisons.MatFld
open Arithmetic.V.EffectiveForm Arithmetic.One
/-- 汇集 intermediateFieldAux_23、inherit 等数据。 -/ structure IntermediateFieldInheritCramerData : Prop where
  intermediateFieldAux_23 : MvPolyQuotOfSizeCond
  inherit : NumDenCond
  cramer : MatrixMvPolyCond_2
  tangent : ArithVariantsCond
  natural : EtaleCoordinatesEvalEq
  sizes : EtaleCoordinatesCardCond_2
  chartShiftCond : EtaleCoordinatesShiftCond
  span : MatrixVecMulCond
  equations : MatrixCond_10
  matrixAux_75 : MatrixCond_11
  valuationCondIff : MatrixCond_12
  values : MatrixCondCond_3
  etale : RelativeInequalityAtBddDegree
  model : MatrixCondCond_4
  gate : ArithVariantsCond_3
  sumNeClosedBall : ArithVariantsCond_2
/-- 由 sumNeClosedBall 推出 ArithRelativeFormCond。 -/ theorem etaleValues (t : IntermediateFieldInheritCramerData) (bounded : MvPolyBddDegreeCond) : ArithRelativeFormCond :=
  t.sumNeClosedBall t.etale (t.values (t.tangent bounded t.cramer) t.intermediateFieldAux_23 t.natural t.sizes t.chartShiftCond) t.span t.chartShiftCond
    (t.model bounded t.inherit t.equations t.matrixAux_75 t.valuationCondIff t.natural) t.gate
end Arithmetic.Variants.TowerComparisons.MatFld
end

/- P.M87101 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Arithmetic.submoduleMatrix.NumberFieldSide
/-- 证明 supportCoeff (rename f P) = supportCoeff P。 -/ private theorem supportCoeffEq_16 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) : supportCoeff (rename f P) = supportCoeff P := by
  classical
  unfold supportCoeff
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]
/-- 证明函数属于指定子环且规模受控。 -/ private theorem injectiveMapInjective_2 {F₀ F : Type} [Field F₀] [Field F] [Algebra F₀ F] {𝒢 : Germ F₀} {𝒢' : Germ F}
    (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') {X L : ℕ} {f : 𝒢.K} (h : 𝒢.CoeffEvalH X L f) : 𝒢'.CoeffEvalH X L (ε.j f) := by
  obtain ⟨hA, P, hP, hS, hP0⟩ := h
  have hinj : Function.Injective (Option.map ε.e) := Option.map_injective ε.e.injective
  refine ⟨(ε.val f hA).1, rename (Option.map ε.e) P, fun h0 => hP (rename_injective _ hinj ?_), ?_, ?_⟩
  · rw [h0, map_zero]
  · exact ⟨(totalDegree_rename_le _ _).trans hS.1, (supportCoeffEq_16 hinj P).le.trans hS.2⟩
  · have hcomp : (fun o : Option (Fin 𝒢'.s) => o.elim (ε.j f) 𝒢'.T) ∘ Option.map ε.e =
        fun o : Option (Fin 𝒢.s) => ε.j.toIntAlgHom (o.elim f 𝒢.T) := by
      funext o
      cases o <;> simp [ε.coord]
    rw [aeval_rename, hcomp, ← comp_aeval_apply, hP0, map_zero]
/-- 取值为 ⟨⊤, (⊤ : Subring ℚ).subtype⟩。 -/ private def arithmeticPoint : Arithmetic.V.PtA ℚ ℚ := ⟨⊤, (⊤ : Subring ℚ).subtype⟩
/-- 证明条件 IsTranscendenceBasis。 -/ private theorem isTranscendenceBasisAux_24 :
    IsTranscendenceBasis ℚ (Fin.elim0 : Fin 0 → ℚ) := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨algebraicIndependent_empty_type, ⟨fun y => ?_⟩⟩
  exact isAlgebraic_algebraMap (⟨y, Subalgebra.algebraMap_mem _ y⟩ : Algebra.adjoin ℚ (Set.range Fin.elim0))
/-- 用函数芽定义 germAux_11。 -/ private def germAux_11 : Germ ℚ where
  K := ℚ
  s := 0
  T := Fin.elim0
  basis := isTranscendenceBasisAux_24
  D := Fin.elim0
  dual i := Fin.elim0 i
  z := arithmeticPoint
  isLocal _ _ _ := Subring.mem_top _
  mvPolyEqEval := by simp [arithmeticPoint, Subfield.closure_univ]
  mem i := Fin.elim0 i
/-- 证明 aeval x H 非零。 -/ private theorem aevalNeZero_36 {K : Type} [Field K] [CharZero K] (x : Fin 0 → K)
    {H : MvPolynomial (Fin 0) ℤ} (hH : H ≠ 0) : aeval x H ≠ 0 := by
  have hc : H.coeff 0 ≠ 0 := fun h0 => hH (by rw [eq_C_of_isEmpty H, h0, map_zero])
  rw [eq_C_of_isEmpty H, aeval_C, algebraMap_int_eq, eq_intCast]
  exact Int.cast_ne_zero.mpr hc
/-- 证明条件 GermSizeCond。 -/ theorem zeroLeLeRfl : GermSizeCond := by
  refine ⟨fun F₀ F _ _ _ 𝒢 𝒢' ε X L f h => injectiveMapInjective_2 ε h, germAux_11, rfl, fun a L L' J ha hL hJA => ?_⟩
  refine ⟨Nat.zero_le a, ha, hL, le_rfl, 0, ?_, fun H hH _ => aevalNeZero_36 _ hH⟩
  have diffExp : Real.log ((2 : ℕ) : ℝ) ≤ 1 := by
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have hpos : (0 : ℝ) ≤ ((2 ^ size L' : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [zero_add]
  calc ((2 ^ size L' : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤ ((2 ^ size L' : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left diffExp hpos
    _ ≤ J := by rw [mul_one]; exact hJA
end Arithmetic.V.SharpForm
end
end

/- P.M80974 -/
section
namespace Arithmetic.Variants.TowerComparisons.MatFld
/-- 由 etaleValues 推出 Arithmetic.One.ArithRelativeFormCond。 -/ theorem arithmeticOne_4 : Arithmetic.One.ArithRelativeFormCond :=
  etaleValues ⟨numDen_3, numDen_2, matrixEq_53, hsizeCard, etaleCoordinatesEvalEq, cardCardCongr,
    etaleCoordinatesInjOn, hspanExistsLinearIndependent, nameEqName, evalEqTangent, hunitCard, spanHr, elimInl_2, numDen, unfoldHBdef,
    hrHl⟩ Arithmetic.V.EffectiveForm.boundedDegree_2
end Arithmetic.Variants.TowerComparisons.MatFld
end

/- P.M86713 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Arithmetic.V.EffectiveForm
open Fintype (card)
/-- 用有限积定义 polynomialAux_39。 -/ def polynomialAux_39 {R : Type} [CommRing R] {n : ℕ} (b : ℕ) (g : Polynomial R) (e : Fin n → ℕ) : Polynomial R :=
  Polynomial.resultant (g.map Polynomial.C)
    (1 - Polynomial.C Polynomial.X * (∏ m : Fin n, Polynomial.hasseDeriv m g ^ e m).map Polynomial.C) n b
/-- 要求存在 l 等，使所列约束同时成立。 -/ def IsDomainCardCond : Prop := ∀ (R μ : Type) [CommRing R] [IsDomain R] [Fintype μ] (x y : μ → R), (∀ m, x m ≠ 0) →
  (∀ m, y m ≠ 0) → x ≠ y → ∃ (l : ℕ) (u : μ → ℕ), l ≤ (card μ).factorial + 1 ∧ (∀ m, u m < l) ∧ u ≠ 0 ∧
    ∀ T : Finset μ, ∏ m ∈ T, x m = ∏ m ∈ T, y m → l ∣ ∑ m ∈ T, u m
/-- 要求存在 𝓕 使 𝓕.card ≤ N。 -/ def GoodCardCond : Prop := ∀ (α δ : Type) [Fintype α] [Nonempty α] (N : ℕ) (S : Finset δ) (good : δ → Finset α),
  S.card < 2 ^ N → (∀ d ∈ S, card α ≤ 2 * (good d).card) → ∃ 𝓕 : Finset α, 𝓕.card ≤ N ∧ ∀ d ∈ S, ∃ a ∈ 𝓕, a ∈ good d
/-- 要求存在 𝓕 使 𝓕.card ≤ (n + 1) ^ 6。 -/ def LogCardCond_5 : Prop := ∀ (n : ℕ) (M : Finset (Fin n)), ∃ 𝓕 : Finset (Fin (2 * Nat.log 2 n + 3) → Finset (Fin n)),
  𝓕.card ≤ (n + 1) ^ 6 ∧ (∀ T ∈ 𝓕, ∀ j, T j ⊆ M) ∧ ∀ (R : Type) [CommRing R] [IsDomain R] (x : Fin n → Fin n → R)
    (S : Finset (Fin n)), (∀ i ∈ S, ∀ m ∈ M, x i m ≠ 0) → ∃ T ∈ 𝓕, ∀ i ∈ S, ∀ k ∈ S,
      (∀ j, ∏ m ∈ T j, x i m = ∏ m ∈ T j, x k m) → ∀ m ∈ M, x i m = x k m
/-- 要求存在 𝒜 使 𝒜.card ≤ 2 ^ c * n ^ 4。 -/ def CardCond_37 : Prop := ∀ n c : ℕ, ∃ 𝒜 : Finset (Fin c → ℕ), 𝒜.card ≤ 2 ^ c * n ^ 4 ∧ (∀ a ∈ 𝒜, ∑ j, a j ≤ 2 * n) ∧
  ∀ ν a : Fin c → ℕ, ∏ j, ν j ≤ n → (∀ j, a j + 2 ≤ 2 * ν j) → a ∈ 𝒜
/-- 要求存在满足所列约束的 i。 -/ def OpenImmersionRestriction : Prop := ∀ (R ι : Type) [CommRing R] [IsDomain R] (c : ℕ) (S : Finset ι) (z : ι → Fin c → DualNumber R),
  S.Nonempty → ∃ i ∈ S, ∃ (ν : Fin c → ℕ) (P : MvPolynomial (Fin c) R), ∏ j, ν j ≤ S.card ∧
    (∀ a ∈ P.support, ∀ j, a j + 2 ≤ 2 * ν j) ∧ (MvPolynomial.aeval (z i) P).fst ≠ 0 ∧
      ∀ k ∈ S, (∀ j, (z k j).fst = (z i j).fst) ∨ MvPolynomial.aeval (z k) P = 0
/-- 要求存在 R 等，使所列约束同时成立。 -/ def CharZeroDerivationCond_5 : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (O : ValuationSubring Ω),
  ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (ρ : O →+* R) (χ : Ω →*₀ R),
    (∀ y : O, ρ y = 0 ↔ O.valuation y < 1) ∧ ∀ y y', y' ≠ 0 → (χ y = χ y' ↔ O.valuation (y / y' - 1) < 1)
/-- 规定所列各项次数条件。 -/ def PolyPolyCond : Prop := (∀ (Ω : Type) [Field Ω] (n b : ℕ) (a : Ω) (x : Fin n → Ω) (e : Fin n → ℕ), a ≠ 0 →
    n * ∑ m, e m ≤ b → polynomialAux_39 b (polynomialAux_23 a x) e =
      Polynomial.C (a ^ b) * ∏ i, (1 - Polynomial.X * Polynomial.C (∏ m : Fin n, polynomialHasseDeriv a x m i ^ e m))) ∧
  (∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (n b : ℕ) (g : Polynomial R) (e : Fin n → ℕ),
    polynomialAux_39 b (g.map φ) e = (polynomialAux_39 b g e).map φ) ∧
  ∀ (γ : Type) (n b : ℕ) (g : Polynomial (MvPolynomial γ ℤ)) (e : Fin n → ℕ), n ≤ b → ∑ m, e m ≤ b → NatDegreeBddDegreeCond b g →
    (polynomialAux_39 b g e).natDegree ≤ n ∧ ∀ k, BddDegA (9 * b ^ 3) ((polynomialAux_39 b g e).coeff k)
/-- 要求存在 ℰ 使 ℰ.card ≤ (n + 1) ^ 17。 -/ def CharZeroIsAlgClosedCond_98 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (n : ℕ) (p : Fin n → Fin n → Ω),
  ∃ ℰ : Finset (Fin n → ℕ), ℰ.card ≤ (n + 1) ^ 17 ∧ (∀ e ∈ ℰ, ∑ m, e m ≤ 4 * n ^ 2) ∧
    ∀ (O : ValuationSubring Ω) (N : ℕ) (𝒲 : ValSubringNeZeroUnitGermData O N) (D : Derivation ℚ Ω Ω), n ≤ N →
      (∀ i k, p i = p k ∨ ∃ m, p i m ≠ p k m ∧ O.valuation (p i m) ≤ O.valuation (p i m - p k m)) →
      (∀ e ∈ ℰ, ∀ j, 𝒲.SuccH D ((∏ i, (1 - Polynomial.X * Polynomial.C (∏ m, p i m ^ e m))).coeff j)) →
        ∀ i m, 𝒲.SuccH D (p i m)
/-- 规定条件 LogCardCond_5。 -/ def CardCondOpenImmersionCond : Prop := IsDomainCardCond → GoodCardCond → LogCardCond_5
/-- 规定条件 CharZeroIsAlgClosedCond_98。 -/ def CardCondOpenImmersionCond_2 : Prop := CharZeroValSubringCond_17 → CharZeroIsAlgClosedCond_52 → LogCardCond_5 → CardCond_37 → OpenImmersionRestriction → CharZeroDerivationCond_5 → CharZeroIsAlgClosedCond_98
/-- 规定条件 CharZeroIsAlgClosedCond_85。 -/ def ArithCond_292 : Prop := CharZeroValSubringCond_17 → CharZeroValSubringCond_18 → PolyPolyCond → CharZeroIsAlgClosedCond_98 → CharZeroValSubringCond_29 → CharZeroIsAlgClosedCond_85
end Arithmetic.V.SharpForm
end
end

/- P.M02011 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.SndOneProdIteEqTheory
open Finset
/-- 证明 y 非零。 -/ theorem yNeZero_3 {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {N : ℕ}
    (𝒲 : ValSubringNeZeroUnitGermData O N) {y : Ω} (h : y ∈ 𝒲.H) : y ≠ 0 :=
  fun h0 => 𝒲.ne_zero (h0 ▸ h)
/-- 证明含系数的等式。 -/ theorem mvPolyEqPoly_25 {Ω : Type} [Field Ω] {n : ℕ} (F : Fin n → Ω) (α : Fin 1 →₀ ℕ) :
    (∏ l, (1 - ∑ j : Fin 1, MvPolynomial.X j * MvPolynomial.C (F l)) :
      MvPolynomial (Fin 1) Ω).coeff α =
      (∏ l, (1 - Polynomial.X * Polynomial.C (F l))).coeff (α 0) := by
  set P : MvPolynomial (Fin 1) Ω :=
    ∏ l, (1 - ∑ j : Fin 1, MvPolynomial.X j * MvPolynomial.C (F l)) with hPdef
  have hC : ∀ r : Ω, MvPolynomial.finSuccEquiv Ω 0 (MvPolynomial.C r) =
      Polynomial.C (MvPolynomial.C r) := fun r => by simp [MvPolynomial.finSuccEquiv_apply]
  have hg : (MvPolynomial.finSuccEquiv Ω 0 P).map MvPolynomial.constantCoeff =
      ∏ l, (1 - Polynomial.X * Polynomial.C (F l)) := by
    simp [hPdef, hC, Polynomial.map_prod, MvPolynomial.finSuccEquiv_X_zero]
  have hα : α = Finsupp.cons (α 0) 0 := by
    refine Finsupp.ext fun j => ?_
    rw [Fin.fin_one_eq_zero j, Finsupp.cons_zero]
  rw [← hg, Polynomial.coeff_map, MvPolynomial.constantCoeff_eq,
    MvPolynomial.finSuccEquiv_coeff_coeff, ← hα]
/-- 证明 D (y * y') / (y * y') = D y / y + D y' / y'。 -/ theorem mulEqAdd_10 {Ω : Type} [Field Ω] [CharZero Ω] (D : Derivation ℚ Ω Ω) {y y' : Ω}
    (hy : y ≠ 0) (hy' : y' ≠ 0) : D (y * y') / (y * y') = D y / y + D y' / y' := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, div_add_div _ _ hy hy']
  congr 1
  ring
/-- 给出 (∏ i ∈ s, f i).fst 的等价表达式。 -/ theorem prodEq_72 {R ι : Type} [CommRing R] (s : Finset ι) (f : ι → DualNumber R) :
    (∏ i ∈ s, f i).fst = ∏ i ∈ s, (f i).fst :=
  map_prod (TrivSqZeroExt.fstHom R R R) f s
section Dual
variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {N : ℕ}
  {R : Type} [CommRing R] (ρ : O →+* R) (χ : Ω →*₀ R) (𝒲 : ValSubringNeZeroUnitGermData O N)
  (D : Derivation ℚ Ω Ω)
open Classical in
/-- 区分条件成立与否，分段定义 huHcard。 -/ def huHcard (y : Ω) : R := if h : y ∈ O then ρ ⟨y, h⟩ else 0
/-- 取值为 D y / y - 𝒲.ch y。 -/ def polyMvP2 (y : Ω) : Ω := D y / y - 𝒲.ch y
/-- 规定 y = 0 ∨ y ∈ 𝒲.H ∧ D y / y ∈ O。 -/ def ArithCond_13 (y : Ω) : Prop := y = 0 ∨ y ∈ 𝒲.H ∧ D y / y ∈ O
/-- 用基数定义 basisFinrank。 -/ def basisFinrank (y : Ω) : DualNumber R :=
  TrivSqZeroExt.inl (χ y) + TrivSqZeroExt.inr (χ y * huHcard ρ (polyMvP2 𝒲 D y))
omit [CharZero Ω] in
/-- 证明 huHcard ρ y = ρ ⟨y, h⟩。 -/ theorem huHcardEq_8 {y : Ω} (h : y ∈ O) : huHcard ρ y = ρ ⟨y, h⟩ := by simp [huHcard, h]
omit [CharZero Ω] in
/-- 给出 huHcard ρ (y + y') 的等价表达式。 -/ theorem huHcardEq_5 {y y' : Ω} (hy : y ∈ O) (hy' : y' ∈ O) :
    huHcard ρ (y + y') = huHcard ρ y + huHcard ρ y' := by
  rw [huHcardEq_8 ρ hy, huHcardEq_8 ρ hy', huHcardEq_8 ρ (add_mem hy hy'),
    ← map_add]
  rfl
omit [CharZero Ω] in
/-- 给出 huHcard ρ (∑ i ∈ s, f i) 的等价表达式。 -/ theorem huHcardEq_7 {ι : Type} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, f i ∈ O) :
    huHcard ρ (∑ i ∈ s, f i) = ∑ i ∈ s, huHcard ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, huHcardEq_8 ρ O.zero_mem]; exact map_zero ρ
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, huHcardEq_5 ρ (h a (mem_insert_self a s))
      (sum_mem fun i hi => h i (mem_insert_of_mem hi)), ih fun i hi => h i (mem_insert_of_mem hi)]
omit [CharZero Ω] in
/-- 证明两组条件等价。 -/ theorem huHcardIffVal (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y : Ω}
    (h : y ∈ O) : huHcard ρ y = 0 ↔ O.valuation y < 1 := by
  rw [huHcardEq_8 ρ h, hρ]
/-- 证明 polyMvP2 𝒲 D y ∈ O。 -/ theorem oMembership_13 {y : Ω} (hy : y ∈ 𝒲.H) (hD : D y / y ∈ O) : polyMvP2 𝒲 D y ∈ O :=
  sub_mem hD (𝒲.integral y hy)
/-- 证明条件 ArithCond_13 𝒲 D 1。 -/ theorem inrUnit : ArithCond_13 𝒲 D 1 :=
  Or.inr ⟨(𝒲.unit 1 (map_one _)).1, by simp⟩
/-- 证明条件 ArithCond_13 𝒲 D (y * y')。 -/ theorem inlZeroMul {y y' : Ω} (hy : ArithCond_13 𝒲 D y)
    (hy' : ArithCond_13 𝒲 D y') : ArithCond_13 𝒲 D (y * y') := by
  rcases hy with rfl | ⟨fractionAux, hyO⟩
  · exact Or.inl (zero_mul _)
  rcases hy' with rfl | ⟨hHy_12, hByEq_24⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨(𝒲.mul y fractionAux y' hHy_12).1, ?_⟩
  rw [mulEqAdd_10 D (yNeZero_3 𝒲 fractionAux) (yNeZero_3 𝒲 hHy_12)]
  exact add_mem hyO hByEq_24
/-- 证明 (basisFinrank ρ χ 𝒲 D y).fst = χ y。 -/ @[simp] theorem basisFinrankEq_3 (y : Ω) : (basisFinrank ρ χ 𝒲 D y).fst = χ y := by simp [basisFinrank]
/-- 给出 (basisFinrank ρ χ 𝒲 D y).snd 的等价表达式。 -/ @[simp] theorem basisFinrankEqHuHcard (y : Ω) :
    (basisFinrank ρ χ 𝒲 D y).snd = χ y * huHcard ρ (polyMvP2 𝒲 D y) := by simp [basisFinrank]
/-- 证明 basisFinrank ρ χ 𝒲 D 0 = 0。 -/ theorem basisFinrankEqZero : basisFinrank ρ χ 𝒲 D 0 = 0 :=
  TrivSqZeroExt.ext (by simp) (by simp)
/-- 证明 basisFinrank ρ χ 𝒲 D 1 = 1。 -/ theorem basisFinrankEqOne_2 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) :
    basisFinrank ρ χ 𝒲 D 1 = 1 := by
  have hu := 𝒲.unit 1 (map_one _)
  have hm : polyMvP2 𝒲 D 1 = -𝒲.ch 1 := by simp [polyMvP2]
  have hO : -𝒲.ch 1 ∈ O := neg_mem (𝒲.integral 1 hu.1)
  refine TrivSqZeroExt.ext (by simp) ?_
  rw [basisFinrankEqHuHcard, hm, (huHcardIffVal ρ hρ hO).2 (by rw [Valuation.map_neg]; exact hu.2),
    mul_zero, TrivSqZeroExt.snd_one]
/-- 给出 basisFinrank ρ χ 𝒲 D (y * y') 的等价表达式。 -/ theorem basisFinrankEq_6 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y y' : Ω}
    (hy : ArithCond_13 𝒲 D y) (hy' : ArithCond_13 𝒲 D y') :
    basisFinrank ρ χ 𝒲 D (y * y') = basisFinrank ρ χ 𝒲 D y * basisFinrank ρ χ 𝒲 D y' := by
  rcases hy with rfl | ⟨fractionAux, hyO⟩
  · rw [zero_mul, basisFinrankEqZero, zero_mul]
  rcases hy' with rfl | ⟨hHy_12, hByEq_24⟩
  · rw [mul_zero, basisFinrankEqZero, mul_zero]
  obtain ⟨hH, hκ⟩ := 𝒲.mul y fractionAux y' hHy_12
  have hl := mulEqAdd_10 D (yNeZero_3 𝒲 fractionAux) (yNeZero_3 𝒲 hHy_12)
  have hAlgebraMapEqAlgebraMapMem : 𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y' ∈ O := (O.valuation_le_one_iff _).1 hκ.le
  have hd : polyMvP2 𝒲 D (y * y') + (𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y') =
      polyMvP2 𝒲 D y + polyMvP2 𝒲 D y' := by
    simp only [polyMvP2, hl]; ring
  have h1 : polyMvP2 𝒲 D (y * y') ∈ O := oMembership_13 𝒲 D hH (by rw [hl]; exact add_mem hyO hByEq_24)
  have hres := congrArg (huHcard ρ) hd
  rw [huHcardEq_5 ρ h1 hAlgebraMapEqAlgebraMapMem, (huHcardIffVal ρ hρ hAlgebraMapEqAlgebraMapMem).2 hκ, add_zero,
    huHcardEq_5 ρ (oMembership_13 𝒲 D fractionAux hyO) (oMembership_13 𝒲 D hHy_12 hByEq_24)] at hres
  refine TrivSqZeroExt.ext (by simp) ?_
  rw [DualNumber.snd_mul, basisFinrankEqHuHcard, basisFinrankEqHuHcard, basisFinrankEqHuHcard, basisFinrankEq_3, basisFinrankEq_3, hres,
    map_mul]
  ring
/-- 归纳得 ArithCond_13 𝒲 D (∏ i ∈ s, f i) 等条件。 -/ theorem basisFinrankEq_7 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {ι : Type}
    (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, ArithCond_13 𝒲 D (f i)) :
    ArithCond_13 𝒲 D (∏ i ∈ s, f i) ∧
      basisFinrank ρ χ 𝒲 D (∏ i ∈ s, f i) = ∏ i ∈ s, basisFinrank ρ χ 𝒲 D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨inrUnit 𝒲 D, by rw [prod_empty, prod_empty, basisFinrankEqOne_2 ρ χ 𝒲 D hρ]⟩
  | @insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hf i (mem_insert_of_mem hi)
    have ha' := hf a (mem_insert_self a s)
    rw [prod_insert ha, prod_insert ha, basisFinrankEq_6 ρ χ 𝒲 D hρ ha' h1, h2]
    exact ⟨inlZeroMul 𝒲 D ha' h1, rfl⟩
/-- 归纳得 ArithCond_13 𝒲 D (y ^ k) 等条件。 -/ theorem basisFinrankEq_5 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y : Ω}
    (hy : ArithCond_13 𝒲 D y) (k : ℕ) :
    ArithCond_13 𝒲 D (y ^ k) ∧ basisFinrank ρ χ 𝒲 D (y ^ k) = basisFinrank ρ χ 𝒲 D y ^ k := by
  induction k with
  | zero =>
    refine ⟨by rw [pow_zero]; exact inrUnit 𝒲 D, ?_⟩
    rw [pow_zero, pow_zero, basisFinrankEqOne_2 ρ χ 𝒲 D hρ]
  | succ k ih =>
    rw [pow_succ, pow_succ, basisFinrankEq_6 ρ χ 𝒲 D hρ ih.1 hy, ih.2]
    exact ⟨inlZeroMul 𝒲 D ih.1 hy, rfl⟩
/-- 证明 ArithCond_13 𝒲 D (∏ m, q m ^ e m) 等条件。 -/ theorem basisFinrankEq_4 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {n : ℕ}
    (q : Fin n → Ω) (hq : ∀ m, ArithCond_13 𝒲 D (q m)) (e : Fin n → ℕ) :
    ArithCond_13 𝒲 D (∏ m, q m ^ e m) ∧
      basisFinrank ρ χ 𝒲 D (∏ m, q m ^ e m) = ∏ m, basisFinrank ρ χ 𝒲 D (q m) ^ e m := by
  obtain ⟨h1, h2⟩ := basisFinrankEq_7 ρ χ 𝒲 D hρ univ (fun m => q m ^ e m)
    fun m _ => (basisFinrankEq_5 ρ χ 𝒲 D hρ (hq m) (e m)).1
  exact ⟨h1, h2.trans (prod_congr rfl fun m _ => (basisFinrankEq_5 ρ χ 𝒲 D hρ (hq m) (e m)).2)⟩
/-- 化简左端为 0。 -/ theorem basisFinrankEqZero_2 [Nontrivial R] [IsAlgClosed Ω] (trivSqZeroExt_11 : CharZeroIsAlgClosedCond_52)
    (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1)
    (hχ : ∀ y y' : Ω, y' ≠ 0 → (χ y = χ y' ↔ O.valuation (y / y' - 1) < 1)) {n : ℕ}
    (F : Fin n → Ω) (hF : ∀ l, ArithCond_13 𝒲 D (F l))
    (hP : ∀ j, 𝒲.SuccH D ((∏ l, (1 - Polynomial.X * Polynomial.C (F l))).coeff j)) :
    ∑ l, (basisFinrank ρ χ 𝒲 D (F l)).snd = 0 := by
  classical
  simp only [basisFinrankEqHuHcard]
  rw [← sum_fiberwise_of_maps_to (t := univ.image fun l => χ (F l)) (g := fun l => χ (F l))
    (fun l _ => mem_image_of_mem _ (mem_univ l))]
  refine sum_eq_zero fun c hc => ?_
  obtain ⟨l₀, -, rfl⟩ := mem_image.1 hc
  by_cases h0 : F l₀ = 0
  · refine sum_eq_zero fun l hl => ?_
    rw [(mem_filter.1 hl).2, h0, map_zero, zero_mul]
  have hH := (hF l₀).resolve_left h0
  have hcan := trivSqZeroExt_11 Ω O N n 1 𝒲 D (fun l _ => F l) (fun _ => F l₀) l₀ 0 (fun l _ => hF l)
    (fun _ => ⟨hH.1, by rw [div_self h0]; exact O.one_mem⟩) (by rw [div_self h0, map_one])
    (fun α => by
      have := hP (α 0)
      rw [← mvPolyEqPoly_25] at this
      exact this)
  obtain ⟨T, hT, hcan⟩ : ∃ T : Finset (Fin n),
      (∀ l, l ∈ T ↔ ∀ _ : Fin 1, O.valuation ((F l - F l₀) / F l₀) < 1) ∧
        O.valuation (∑ l ∈ T, (D (F l) / F l - 𝒲.ch (F l))) < 1 :=
    ⟨_, fun l => by simp, hcan⟩
  have hTeqImpl : T = univ.filter fun l => χ (F l) = χ (F l₀) := by
    ext l
    rw [hT, mem_filter, hχ _ _ h0, sub_div, div_self h0]
    simp
  have hTne : ∀ l ∈ T, F l ≠ 0 := by
    intro l hl hAlgNeZero
    rw [hTeqImpl, mem_filter, hAlgNeZero, map_zero] at hl
    exact (map_ne_zero χ).2 h0 hl.2.symm
  have hMvPolyEval_3 : ∀ l ∈ T, polyMvP2 𝒲 D (F l) ∈ O := fun l hl =>
    oMembership_13 𝒲 D ((hF l).resolve_left (hTne l hl)).1 ((hF l).resolve_left (hTne l hl)).2
  have hrw : ∀ l ∈ univ.filter (fun l => χ (F l) = χ (F l₀)),
      χ (F l) * huHcard ρ (polyMvP2 𝒲 D (F l)) = χ (F l₀) * huHcard ρ (polyMvP2 𝒲 D (F l)) :=
    fun l hl => by rw [(mem_filter.1 hl).2]
  rw [sum_congr rfl hrw, ← mul_sum, ← hTeqImpl, ← huHcardEq_7 ρ T _ hMvPolyEval_3,
    (huHcardIffVal ρ hρ (sum_mem hMvPolyEval_3)).2 hcan, mul_zero]
end Dual
/-- 用有限和定义 arithmeticAux_123。 -/ def arithmeticAux_123 {n c : ℕ} (M : Finset (Fin n)) (T : Fin c → Finset (Fin n)) (a : Fin c → ℕ)
    (o : Option (Fin n)) (m : Fin n) : ℕ :=
  (if m ∈ M then 1 else 0) + (if o = some m then 1 else 0) + ∑ j, if m ∈ T j then a j else 0
/-- 给出有限积的等价表达式。 -/ theorem prodEqElim {A : Type} [CommMonoid A] {n c : ℕ} (M : Finset (Fin n))
    (T : Fin c → Finset (Fin n)) (a : Fin c → ℕ) (o : Option (Fin n)) (z : Fin n → A) :
    ∏ m, z m ^ arithmeticAux_123 M T a o m =
      (∏ m ∈ M, z m) * o.elim 1 z * ∏ j, (∏ m ∈ T j, z m) ^ a j := by
  classical
  simp only [arithmeticAux_123, pow_add, prod_mul_distrib]
  congr 1
  · congr 1
    · simp [pow_ite, prod_ite_mem]
    · cases o <;> simp [pow_ite, prod_ite_eq]
  · simp_rw [← prod_pow_eq_pow_sum]
    rw [prod_comm]
    refine prod_congr rfl fun j _ => ?_
    simp [pow_ite, prod_ite_mem, prod_pow]
/-- 化简左端为 0。 -/ theorem elimEqZero_5 {R : Type} [CommRing R] {n c : ℕ}
    (z : Fin n → Fin n → DualNumber R) (M : Finset (Fin n)) (T : Fin c → Finset (Fin n))
    (o : Option (Fin n)) (P : MvPolynomial (Fin c) R)
    (h : ∀ a ∈ P.support, ∑ l, (∏ m, z l m ^ arithmeticAux_123 M T (⇑a) o m).snd = 0) :
    ∑ l, ((∏ m ∈ M, z l m) * o.elim 1 (z l) *
      MvPolynomial.aeval (fun j => ∏ m ∈ T j, z l m) P).snd = 0 := by
  have hl : ∀ l, ((∏ m ∈ M, z l m) * o.elim 1 (z l) *
      MvPolynomial.aeval (fun j => ∏ m ∈ T j, z l m) P).snd =
        ∑ a ∈ P.support, P.coeff a * (∏ m, z l m ^ arithmeticAux_123 M T (⇑a) o m).snd := by
    intro l
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', mul_sum, TrivSqZeroExt.snd_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [prodEqElim, mul_left_comm, TrivSqZeroExt.algebraMap_eq_inl, DualNumber.snd_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_mul, add_zero]
  rw [sum_congr rfl fun l _ => hl l, sum_comm]
  exact sum_eq_zero fun a ha => by rw [← mul_sum, h a ha, mul_zero]
end Arithmetic.V.SharpForm.SndOneProdIteEqTheory
end
end

/- P.M88515 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Finset SndOneProdIteEqTheory
/-- 用幂定义 neZeroUnit_2。 -/ private def neZeroUnit_2 {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {N : ℕ} (𝒲 : ValSubringNeZeroUnitGermData O N) :
    ValSubringNeZeroUnitGermData O N where
  H := {y | y ≠ 0}
  ch := fun _ => 0
  ne_zero := by simp
  unit := fun y hy => ⟨fun h => by simp [h] at hy, by simp⟩
  mul := fun y hy y' hy' => ⟨mul_ne_zero hy hy', by simp⟩
  inv := fun y hy => inv_ne_zero hy
  root := fun y j hj _ h h0 => h (by rw [h0, zero_pow hj.ne'])
  integral := fun _ _ => O.zero_mem
  nat := 𝒲.nat
/-- 分类得 w i = 0 ∨ w i ∈ 𝒲.H。 -/ private theorem inlPolyMem (hL : CharZeroValSubringCond_17) {Ω : Type} [Field Ω] [CharZero Ω]
    {O : ValuationSubring Ω} {N n : ℕ} (𝒲 : ValSubringNeZeroUnitGermData O N) (D : Derivation ℚ Ω Ω) (w : Fin n → Ω)
    (hnN : n ≤ N)
    (hP : ∀ j, 𝒲.SuccH D ((∏ l, (1 - Polynomial.X * Polynomial.C (w l))).coeff j))
    (i : Fin n) : w i = 0 ∨ w i ∈ 𝒲.H := by
  by_cases hw : w i = 0
  · exact Or.inl hw
  right
  set g : Polynomial Ω := ∏ l, (1 - Polynomial.X * Polynomial.C (w l)) with hg
  have hg0 : g ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp [hg, Polynomial.eval_prod] at this
  have hdegAux : g.natDegree ≤ N := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 1) fun l _ => ?_).trans ?_
    · compute_degree
    · simpa using hnN
  have oneLeExpExp := (hL Ω O N 𝒲 D).2.2.2 g (w i)⁻¹ hg0 hdegAux (fun k => (hP k).imp_right And.left)
    (by
      rw [hg, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hw]))
  rcases oneLeExpExp with h | h
  · exact absurd (inv_eq_zero.mp h) hw
  · simpa using 𝒲.inv _ h
open Classical in
/-- 由 filter 构造 univFilter_60。 -/ private def univFilter_60 {Ω : Type} [Field Ω] {n : ℕ} (p : Fin n → Fin n → Ω) (i : Fin n) :
    Finset (Fin n) :=
  univ.filter fun m => p i m ≠ 0
/-- 取值为 Classical.choose (hSub n M)。 -/ private def logAux_28 (hSub : LogCardCond_5) (n : ℕ) (M : Finset (Fin n)) :
    Finset (Fin (2 * Nat.log 2 n + 3) → Finset (Fin n)) :=
  Classical.choose (hSub n M)
/-- 取值为 Classical.choose (cardCond_61 n c)。 -/ private def arithmeticAux_288 (cardCond_61 : CardCond_37) (n c : ℕ) : Finset (Fin c → ℕ) :=
  Classical.choose (cardCond_61 n c)
open Classical in
/-- 用基数定义 univImage_36。 -/ private def univImage_36 (hSub : LogCardCond_5) (cardCond_61 : CardCond_37) {Ω : Type} [Field Ω] {n : ℕ}
    (p : Fin n → Fin n → Ω) : Finset (Fin n → ℕ) :=
  univ.image (fun m => (Pi.single m 1 : Fin n → ℕ)) ∪ univ.biUnion fun i =>
    (logAux_28 hSub n (univFilter_60 p i) ×ˢ arithmeticAux_288 cardCond_61 n (2 * Nat.log 2 n + 3) ×ˢ
      (univ : Finset (Option (Fin n)))).image
      fun q => arithmeticAux_123 (univFilter_60 p i) q.1 q.2.1 q.2.2
/-- 以 (n + 1) ^ 17 作为左端的上界。 -/ private theorem finsuppLeCard (n : ℕ) :
    n + n * ((n + 1) ^ 6 * (2 ^ (2 * Nat.log 2 n + 3) * n ^ 4 * (n + 1))) ≤ (n + 1) ^ 17 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h2 : 2 ^ (2 * Nat.log 2 n + 3) ≤ 8 * n ^ 2 := by
    have := Nat.pow_log_le_self 2 hn.ne'
    calc 2 ^ (2 * Nat.log 2 n + 3) = 8 * (2 ^ Nat.log 2 n) ^ 2 := by ring
      _ ≤ 8 * n ^ 2 := by gcongr
  have h8Aux : 8 ≤ (n + 1) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (n + 1) ^ 3 := by gcongr; omega
  have h6Aux : n ^ 6 ≤ (n + 1) ^ 6 := by gcongr; omega
  have hX : n ≤ (n + 1) ^ 6 * (2 ^ (2 * Nat.log 2 n + 3) * n ^ 4 * (n + 1)) := by
    have h1 : 0 < 2 ^ (2 * Nat.log 2 n + 3) * n ^ 4 * (n + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (pow_pos hn 4)) (Nat.succ_pos n)
    calc n ≤ (n + 1) ^ 6 := by
          calc n ≤ n + 1 := by omega
            _ ≤ (n + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
      _ ≤ _ := Nat.le_mul_of_pos_right _ h1
  calc n + n * ((n + 1) ^ 6 * (2 ^ (2 * Nat.log 2 n + 3) * n ^ 4 * (n + 1)))
      ≤ (n + 1) * ((n + 1) ^ 6 * (2 ^ (2 * Nat.log 2 n + 3) * n ^ 4 * (n + 1))) := by
        rw [add_mul, one_mul, add_comm]; exact Nat.add_le_add_left hX _
    _ ≤ (n + 1) * ((n + 1) ^ 6 * (8 * n ^ 2 * n ^ 4 * (n + 1))) := by gcongr
    _ = (n + 1) ^ 8 * (8 * n ^ 6) := by ring
    _ ≤ (n + 1) ^ 8 * ((n + 1) ^ 3 * (n + 1) ^ 6) := by gcongr
    _ = (n + 1) ^ 17 := by ring
/-- 估计 (univImage_36 hSub cardCond_61 p).card 的上界。 -/ private theorem univImageLePow_3 (hSub : LogCardCond_5) (cardCond_61 : CardCond_37) {Ω : Type}
    [Field Ω] {n : ℕ} (p : Fin n → Fin n → Ω) : (univImage_36 hSub cardCond_61 p).card ≤ (n + 1) ^ 17 := by
  classical
  refine (card_union_le _ _).trans (le_trans ?_ (finsuppLeCard n))
  refine Nat.add_le_add ((card_image_le).trans (by simp)) ?_
  refine (card_biUnion_le).trans ?_
  have hi : ∀ i : Fin n, (((logAux_28 hSub n (univFilter_60 p i) ×ˢ arithmeticAux_288 cardCond_61 n
      (2 * Nat.log 2 n + 3) ×ˢ (univ : Finset (Option (Fin n)))).image
        fun q => arithmeticAux_123 (univFilter_60 p i) q.1 q.2.1 q.2.2)).card ≤
      (n + 1) ^ 6 * (2 ^ (2 * Nat.log 2 n + 3) * n ^ 4 * (n + 1)) := by
    intro i
    refine (card_image_le).trans ?_
    rw [card_product, card_product, card_univ, Fintype.card_option, Fintype.card_fin]
    obtain ⟨h1, -, -⟩ := Classical.choose_spec (hSub n (univFilter_60 p i))
    obtain ⟨h2, -, -⟩ := Classical.choose_spec (cardCond_61 n (2 * Nat.log 2 n + 3))
    exact Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h2)
  refine (sum_le_sum fun i _ => hi i).trans ?_
  simp
/-- 证明 ∑ m, e m ≤ 4 * n ^ 2。 -/ private theorem sumLePow_29 (hSub : LogCardCond_5) (cardCond_61 : CardCond_37) {Ω : Type}
    [Field Ω] {n : ℕ} (p : Fin n → Fin n → Ω) (e : Fin n → ℕ) (he : e ∈ univImage_36 hSub cardCond_61 p) :
    ∑ m, e m ≤ 4 * n ^ 2 := by
  classical
  rcases mem_union.1 he with he | he
  · obtain ⟨m, -, rfl⟩ := mem_image.1 he
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Fin.pos m).ne'
    rw [Fintype.sum_eq_single m fun m' hm' => by simp [hm']]
    simp only [Pi.single_eq_same]
    nlinarith
  · obtain ⟨i, -, he⟩ := mem_biUnion.1 he
    obtain ⟨⟨T, a, o⟩, hq, rfl⟩ := mem_image.1 he
    have ha : a ∈ arithmeticAux_288 cardCond_61 n (2 * Nat.log 2 n + 3) := (mem_product.1 (mem_product.1 hq).2).1
    have hsa : ∑ j, a j ≤ 2 * n := (Classical.choose_spec (cardCond_61 n (2 * Nat.log 2 n + 3))).2.1 a ha
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
    have hptAux : ∀ m, arithmeticAux_123 (univFilter_60 p i) T a o m ≤ 2 + 2 * n := by
      intro m
      unfold arithmeticAux_123
      have h1 : (if m ∈ univFilter_60 p i then 1 else 0) ≤ 1 := by split_ifs <;> simp
      have h2 : (if o = some m then 1 else 0) ≤ 1 := by split_ifs <;> simp
      have h3 : ∑ j, (if m ∈ T j then a j else 0) ≤ ∑ j, a j :=
        sum_le_sum fun j _ => by split_ifs <;> simp
      omega
    calc ∑ m, arithmeticAux_123 (univFilter_60 p i) T a o m ≤ ∑ _m : Fin n, (2 + 2 * n) :=
          sum_le_sum fun m _ => hptAux m
      _ = n * (2 + 2 * n) := by simp
      _ ≤ 4 * n ^ 2 := by nlinarith
/-- 化简左端为 q m。 -/ private theorem powEq_21 {Ω : Type} [Field Ω] {n : ℕ} (q : Fin n → Ω) (m : Fin n) :
    ∏ m', q m' ^ (Pi.single m 1 : Fin n → ℕ) m' = q m := by
  rw [Fintype.prod_eq_single m fun m' hm' => by simp [hm']]
  simp
/-- 反证得条件 𝒲.SuccH D (p i m)。 -/ private theorem dualNumberBasisFinrank (trivSqZeroExt_11 : CharZeroIsAlgClosedCond_52) (hSub : LogCardCond_5)
    (cardCond_61 : CardCond_37) (hIso : OpenImmersionRestriction) (hi'0Aux : CharZeroDerivationCond_5) {Ω : Type} [Field Ω]
    [CharZero Ω] [IsAlgClosed Ω] {O : ValuationSubring Ω} {N n : ℕ} (𝒲 : ValSubringNeZeroUnitGermData O N)
    (D : Derivation ℚ Ω Ω) (p : Fin n → Fin n → Ω) (hnN : n ≤ N)
    (hH : ∀ l m, ArithCond_13 𝒲 D (p l m))
    (hsep : ∀ i k, p i = p k ∨
      ∃ m, p i m ≠ p k m ∧ O.valuation (p i m) ≤ O.valuation (p i m - p k m))
    (hE : ∀ e ∈ univImage_36 hSub cardCond_61 p, ∀ j,
      𝒲.SuccH D ((∏ i, (1 - Polynomial.X * Polynomial.C (∏ m, p i m ^ e m))).coeff j))
    (i m : Fin n) : 𝒲.SuccH D (p i m) := by
  classical
  by_contra hnot
  obtain ⟨R, _, _, ρ, χ, hρ, hχ⟩ := hi'0Aux Ω O
  obtain ⟨z, hz⟩ : ∃ z : Fin n → Fin n → DualNumber R, ∀ l m, z l m = basisFinrank ρ χ 𝒲 D (p l m) :=
    ⟨_, fun _ _ => rfl⟩
  have hmemM : ∀ l m, m ∈ univFilter_60 p l ↔ p l m ≠ 0 := fun l m => by simp [univFilter_60]
  set sig := univ.filter fun l => ∃ m, p l m ≠ 0 ∧ huHcard ρ (polyMvP2 𝒲 D (p l m)) ≠ 0
    with hsigAux
  have hi : i ∈ sig := by
    have h0 : p i m ≠ 0 := fun h0 => hnot (Or.inl h0)
    refine mem_filter.2 ⟨mem_univ _, m, h0, fun hr => hnot (Or.inr ?_)⟩
    obtain ⟨hCoeffEqZero, hO⟩ := (hH i m).resolve_left h0
    exact ⟨hCoeffEqZero, (huHcardIffVal ρ hρ (oMembership_13 𝒲 D hCoeffEqZero hO)).1 hr⟩
  obtain ⟨l₁, hl₁, hmax⟩ := exists_max_image sig (fun l => (univFilter_60 p l).card) ⟨i, hi⟩
  set M := univFilter_60 p l₁ with hM
  set sigFilter := sig.filter fun l => univFilter_60 p l = M with sigFilter_2
  have hMemFilterEq_21 : l₁ ∈ sigFilter := mem_filter.2 ⟨hl₁, rfl⟩
  obtain ⟨-, -, hcov⟩ := Classical.choose_spec (hSub n M)
  obtain ⟨T, hT, hHi'0_2⟩ := hcov R (fun l m => χ (p l m)) sigFilter (fun l hl m hm => by
    rw [← (mem_filter.1 hl).2] at hm
    exact (map_ne_zero χ).2 ((hmemM l m).1 hm))
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Fin n → Fin (2 * Nat.log 2 n + 3) → DualNumber R,
      ∀ l, Z l = fun j => ∏ m ∈ T j, z l m := ⟨_, fun _ => rfl⟩
  obtain ⟨i', hi', ν, P, hν, hPa, hfst, hiso⟩ := hIso R (Fin n) _ sigFilter Z ⟨l₁, hMemFilterEq_21⟩
  have hSigEqMemFilter : i' ∈ sig := (mem_filter.1 hi').1
  have hUnivFilterEqMemFilter : univFilter_60 p i' = M := (mem_filter.1 hi').2
  obtain ⟨-, -, hexpAux⟩ := Classical.choose_spec (cardCond_61 n (2 * Nat.log 2 n + 3))
  have hA : ∀ a ∈ P.support, (⇑a : Fin (2 * Nat.log 2 n + 3) → ℕ) ∈
      arithmeticAux_288 cardCond_61 n (2 * Nat.log 2 n + 3) := fun a ha =>
    hexpAux ν a (hν.trans ((card_le_univ _).trans_eq (Fintype.card_fin n))) (hPa a ha)
  have hC : ∀ e ∈ univImage_36 hSub cardCond_61 p, ∑ l, (∏ m, z l m ^ e m).snd = 0 := by
    intro e he
    have := basisFinrankEqZero_2 ρ χ 𝒲 D trivSqZeroExt_11 hρ hχ (fun l => ∏ m, p l m ^ e m)
      (fun l => (basisFinrankEq_4 ρ χ 𝒲 D hρ (p l) (hH l) e).1) (hE e he)
    rw [← this]
    refine sum_congr rfl fun l _ => ?_
    rw [(basisFinrankEq_4 ρ χ 𝒲 D hρ (p l) (hH l) e).2]
    simp only [hz]
  have hsum : ∀ o : Option (Fin n), ∑ l, ((∏ m ∈ M, z l m) * o.elim 1 (z l) *
      MvPolynomial.aeval (Z l) P).snd = 0 := by
    intro o
    simp only [hZImpl]
    refine elimEqZero_5 z M T o P fun a ha => hC _ (mem_union_right _ (mem_biUnion.2
      ⟨l₁, mem_univ _, mem_image.2 ⟨(T, ⇑a, o), mem_product.2 ⟨hT, mem_product.2
        ⟨hA a ha, mem_univ _⟩⟩, rfl⟩⟩))
  have htermA : ∀ (o : Option (Fin n)) l, p l ≠ p i' →
      ((∏ m ∈ M, z l m) * o.elim 1 (z l) * MvPolynomial.aeval (Z l) P).snd = 0 := by
    intro o l hNeA
    by_cases hzeroA : ∃ m ∈ M, p l m = 0
    · obtain ⟨m, hm, h0⟩ := hzeroA
      rw [prod_eq_zero hm (by rw [hz, h0, basisFinrankEqZero]), zero_mul, zero_mul]
      rfl
    push Not at hzeroA
    have hsub : M ⊆ univFilter_60 p l := fun m hm => (hmemM l m).2 (hzeroA m hm)
    by_cases hls : l ∈ sig
    · have lam80 : univFilter_60 p l = M := (eq_of_subset_of_card_le hsub (hmax l hls)).symm
      have hl₀ : l ∈ sigFilter := mem_filter.2 ⟨hls, lam80⟩
      rcases hiso l hl₀ with hMvPoly_12 | h0
      · exfalso
        have hNormEqCard := hHi'0_2 l hl₀ i' hi' fun j => by
          have := hMvPoly_12 j
          rw [hZImpl, hZImpl] at this
          simpa only [prodEq_72, hz, basisFinrankEq_3] using this
        apply hNeA
        rcases hsep i' l with h | ⟨m, hm, hvAux⟩
        · exact h.symm
        exfalso
        have hi'0 : p i' m ≠ 0 := by
          intro h0
          have hAlgNeZero : p l m ≠ 0 := fun h1 => hm (h0.trans h1.symm)
          have hmM : m ∈ M := lam80 ▸ (hmemM l m).2 hAlgNeZero
          rw [← hUnivFilterEqMemFilter] at hmM
          exact (hmemM i' m).1 hmM h0
        have hmM : m ∈ M := hUnivFilterEqMemFilter ▸ (hmemM i' m).2 hi'0
        have hlt := (hχ _ _ hi'0).1 (hNormEqCard m hmM)
        have key : O.valuation (p l m / p i' m - 1) =
            O.valuation ((p i' m - p l m) * (p i' m)⁻¹) := by
          rw [← Valuation.map_neg, div_sub_one hi'0, neg_div', neg_sub, div_eq_mul_inv]
        have h2 : O.valuation (p i' m) * O.valuation (p i' m)⁻¹ ≤
            O.valuation (p i' m - p l m) * O.valuation (p i' m)⁻¹ := by gcongr
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hi'0, map_one, ← key] at h2
        exact absurd hlt (not_lt.2 h2)
      · rw [h0, mul_zero]
        rfl
    · have hinl : ∀ m, z l m = algebraMap R (DualNumber R) (χ (p l m)) := by
        intro m
        rw [hz, TrivSqZeroExt.algebraMap_eq_inl]
        refine TrivSqZeroExt.ext (by simp) ?_
        rw [basisFinrankEqHuHcard, TrivSqZeroExt.snd_inl]
        by_cases h0 : p l m = 0
        · rw [h0, map_zero, zero_mul]
        · have hr : huHcard ρ (polyMvP2 𝒲 D (p l m)) = 0 := by
            by_contra hr
            exact hls (mem_filter.2 ⟨mem_univ _, m, h0, hr⟩)
          rw [hr, mul_zero]
      have locAux_66 : Z l = algebraMap R (DualNumber R) ∘ fun j => ∏ m ∈ T j, χ (p l m) := by
        rw [hZImpl]
        funext j
        simp only [Function.comp, hinl, map_prod]
      have ho : o.elim 1 (z l) = algebraMap R (DualNumber R) (o.elim 1 fun m => χ (p l m)) := by
        cases o <;> simp [hinl]
      rw [locAux_66, MvPolynomial.aeval_algebraMap_apply, ho, prod_congr rfl fun m _ => hinl m,
        ← map_prod, ← map_mul, ← map_mul, TrivSqZeroExt.algebraMap_eq_inl,
        TrivSqZeroExt.snd_inl]
  have hK : ∀ o : Option (Fin n), ((univ.filter fun l => p l = p i').card : R) *
      ((∏ m ∈ M, z i' m) * o.elim 1 (z i') * MvPolynomial.aeval (Z i') P).snd = 0 := by
    intro o
    rw [← hsum o, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun l _ => ?_
    split_ifs with h
    · have hzlImpl : z l = z i' := funext fun m => by rw [hz, hz, h]
      rw [hzlImpl, hZImpl, hZImpl, hzlImpl]
    · exact (htermA o l h).symm
  have hcard : ((univ.filter fun l => p l = p i').card : R) ≠ 0 := by
    have hk0Aux : 0 < (univ.filter fun l => p l = p i').card :=
      card_pos.2 ⟨i', mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    have hknAux : (univ.filter fun l => p l = p i').card ≤ N :=
      ((card_le_univ _).trans_eq (Fintype.card_fin n)).trans hnN
    have hvAux := 𝒲.nat _ hk0Aux hknAux
    intro h0
    have h1 : ρ ((univ.filter fun l => p l = p i').card : O) = 0 := by
      rw [map_natCast]; exact h0
    rw [hρ] at h1
    push_cast at h1
    rw [hvAux] at h1
    exact lt_irrefl _ h1
  set U := (∏ m ∈ M, z i' m) * MvPolynomial.aeval (Z i') P with hU
  have hU0Aux : U.snd = 0 := by
    have := (mul_eq_zero.1 (hK none)).resolve_left hcard
    rwa [Option.elim_none, mul_one] at this
  have hHi'0 : U.fst ≠ 0 := by
    rw [hU, TrivSqZeroExt.fst_mul, prodEq_72]
    refine mul_ne_zero (prod_ne_zero_iff.2 fun m hm => ?_) hfst
    rw [hz, basisFinrankEq_3]
    rw [← hUnivFilterEqMemFilter] at hm
    exact (map_ne_zero χ).2 ((hmemM i' m).1 hm)
  obtain ⟨m₀, hm₀, hr₀⟩ := (mem_filter.1 hSigEqMemFilter).2
  have hHmemMEq : m₀ ∈ M := hUnivFilterEqMemFilter ▸ (hmemM i' m₀).2 hm₀
  have h1 := (mul_eq_zero.1 (hK (some m₀))).resolve_left hcard
  have h2 : (∏ m ∈ M, z i' m) * (some m₀).elim 1 (z i') * MvPolynomial.aeval (Z i') P =
      U * z i' m₀ := by
    rw [Option.elim_some, hU]
    ring
  rw [h2, DualNumber.snd_mul, hU0Aux, zero_mul, add_zero, hz, basisFinrankEqHuHcard] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · exact hHi'0 h
  rcases mul_eq_zero.1 h with h | h
  · exact (map_ne_zero χ).2 hm₀ h
  · exact hr₀ h
/-- 证明条件 CardCondOpenImmersionCond_2。 -/ theorem singleAux_13 : CardCondOpenImmersionCond_2 := by
  classical
  intro hL trivSqZeroExt_11 hSub cardCond_61 hIso hi'0Aux Ω _ _ _ n p
  refine ⟨univImage_36 hSub cardCond_61 p, univImageLePow_3 hSub cardCond_61 p,
    fun e he => sumLePow_29 hSub cardCond_61 p e he, ?_⟩
  intro O N 𝒲 D hnN hsep hE
  have hmem : ∀ l m, p l m = 0 ∨ p l m ∈ 𝒲.H := by
    intro l m
    have hm : (Pi.single m 1 : Fin n → ℕ) ∈ univImage_36 hSub cardCond_61 p :=
      mem_union_left _ (mem_image_of_mem _ (mem_univ m))
    refine inlPolyMem hL 𝒲 D (fun l => p l m) hnN (fun j => ?_) l
    have := hE _ hm j
    simpa only [powEq_21] using this
  have hint : ∀ l m, p l m ≠ 0 → D (p l m) / p l m ∈ O := by
    by_contra hcon
    push Not at hcon
    obtain ⟨l, m, hw, hnot⟩ := hcon
    obtain ⟨q, hq, hmax⟩ := exists_max_image
      (univ.filter fun q : Fin n × Fin n => p q.1 q.2 ≠ 0)
      (fun q => O.valuation (D (p q.1 q.2) / p q.1 q.2)) ⟨(l, m), by simp [hw]⟩
    have hw₀ : p q.1 q.2 ≠ 0 := (mem_filter.1 hq).2
    set ℓ := D (p q.1 q.2) / p q.1 q.2 with contDiffAtAux_19
    have hℓ : 1 < O.valuation ℓ := by
      have h1 : 1 < O.valuation (D (p l m) / p l m) := by
        rw [← not_le, O.valuation_le_one_iff]; exact hnot
      exact h1.trans_le (hmax (l, m) (by simp [hw]))
    have hValueNonneg_25 : ℓ ≠ 0 := by
      rintro h
      rw [h, map_zero] at hℓ
      simp at hℓ
    have hValEq_119 : O.valuation ℓ⁻¹ < 1 := (O.valuation.one_lt_val_iff hValueNonneg_25).1 hℓ
    have hD' : ∀ y, (ℓ⁻¹ • D) y / y = ℓ⁻¹ * (D y / y) := fun y => by
      rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc]
    have key := dualNumberBasisFinrank trivSqZeroExt_11 hSub cardCond_61 hIso hi'0Aux (neZeroUnit_2 𝒲) (ℓ⁻¹ • D) p hnN
      ?_ hsep ?_ q.1 q.2
    · rcases key with h | ⟨-, h⟩
      · exact hw₀ h
      · change O.valuation ((ℓ⁻¹ • D) (p q.1 q.2) / p q.1 q.2 - 0) < 1 at h
        rw [sub_zero, hD', ← contDiffAtAux_19, inv_mul_cancel₀ hValueNonneg_25, map_one] at h
        exact lt_irrefl _ h
    · intro l' m'
      by_cases hw' : p l' m' = 0
      · exact Or.inl hw'
      refine Or.inr ⟨hw', ?_⟩
      rw [← O.valuation_le_one_iff, hD', map_mul]
      calc O.valuation ℓ⁻¹ * O.valuation (D (p l' m') / p l' m')
          ≤ O.valuation ℓ⁻¹ * O.valuation ℓ := by gcongr; exact hmax (l', m') (by simp [hw'])
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hValueNonneg_25, map_one]
    · intro e he j
      rcases hE e he j with h | ⟨realAux_43, h⟩
      · exact Or.inl h
      set s := (∏ i, (1 - Polynomial.X * Polynomial.C (∏ m, p i m ^ e m))).coeff j
      have hs0 : s ≠ 0 := yNeZero_3 𝒲 realAux_43
      have hSMemO : D s / s ∈ O := by
        have := O.add_mem _ _ ((O.valuation_le_one_iff _).1 h.le) (𝒲.integral s realAux_43)
        rwa [sub_add_cancel] at this
      refine Or.inr ⟨hs0, ?_⟩
      change O.valuation ((ℓ⁻¹ • D) s / s - 0) < 1
      rw [sub_zero, hD', map_mul]
      calc O.valuation ℓ⁻¹ * O.valuation (D s / s) ≤ O.valuation ℓ⁻¹ * 1 :=
            by gcongr; exact (O.valuation_le_one_iff _).2 hSMemO
        _ < 1 := by rwa [mul_one]
  exact dualNumberBasisFinrank trivSqZeroExt_11 hSub cardCond_61 hIso hi'0Aux 𝒲 D p hnN
    (fun l m => (hmem l m).imp_right fun h => ⟨h, hint l m (yNeZero_3 𝒲 h)⟩) hsep hE
end Arithmetic.V.SharpForm
end
end

/- P.M07263 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Arithmetic.V.EffectiveForm
/-- 证明 P 满足规模界 g'。 -/ private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : BddDegA g P) : BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩
/-- 化简左端为 p。 -/ private theorem leadingCoeffEqP {Ω : Type} [Field Ω] [IsAlgClosed Ω] (p : Polynomial Ω) :
    polynomialAux_23 p.leadingCoeff p.roots.toList.get = p := by
  have hprodA : ∏ i, (Polynomial.X - Polynomial.C (p.roots.toList.get i)) =
      (p.roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
    simp only [List.get_eq_getElem]
    rw [Fin.prod_univ_fun_getElem p.roots.toList fun a => Polynomial.X - Polynomial.C a]
    conv_rhs => rw [← Multiset.coe_toList p.roots]
    rw [Multiset.map_coe, Multiset.prod_coe]
  rw [polynomialAux_23, hprodA,
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree]
/-- 证明 O.valuation z ≤ 1。 -/ private theorem valuationLeOne_102 {Ω : Type} [Field Ω] (O : ValuationSubring Ω)
    {z : Ω} (h : O.valuation (z - 1) < 1) : O.valuation z ≤ 1 := by
  rw [← sub_add_cancel z 1]
  exact (O.valuation.map_add _ _).trans (max_le h.le (by simp))
/-- 证明 O.valuation (y * z) < 1。 -/ private theorem valuationLtOne_26 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {y z : Ω}
    (hy : O.valuation y ≤ 1) (hz : O.valuation z < 1) : O.valuation (y * z) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' hy) hz
/-- 归纳得 O.valuation (∏ k ∈ s, f k - 1) < 1。 -/ private theorem valuationLtOne_144 {Ω ι : Type} [Field Ω] (O : ValuationSubring Ω)
    (s : Finset ι) (f : ι → Ω)
    (hf : ∀ k ∈ s, O.valuation (f k - 1) < 1) : O.valuation (∏ k ∈ s, f k - 1) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk]
    have h1 := hf k (Finset.mem_insert_self k s)
    have h2 := ih fun k' hk' => hf k' (Finset.mem_insert_of_mem hk')
    have h3 : f k * ∏ k ∈ s, f k - 1 = f k * (∏ k ∈ s, f k - 1) + (f k - 1) := by ring
    rw [h3]
    exact lt_of_le_of_lt (O.valuation.map_add _ _)
      (max_lt (valuationLtOne_26 O (valuationLeOne_102 O h1) h2) h1)
/-- 归纳得条件 𝒲.SuccH D (y ^ (k + 1))。 -/ private theorem succPowSucc_7 {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {N : ℕ}
    {𝒲 : ValSubringNeZeroUnitGermData O N} {D : Derivation ℚ Ω Ω}
    (hmul : ∀ y y', 𝒲.SuccH D y → 𝒲.SuccH D y' → 𝒲.SuccH D (y * y')) {y : Ω}
    (hy : 𝒲.SuccH D y) (k : ℕ) : 𝒲.SuccH D (y ^ (k + 1)) := by
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    rw [pow_succ]
    exact hmul _ _ ih hy
/-- 证明条件 𝒲.SuccH D c。 -/ private theorem invMulCancelLeftPowNeZero {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω}
    {N : ℕ} {𝒲 : ValSubringNeZeroUnitGermData O N} {D : Derivation ℚ Ω Ω}
    (hmul : ∀ y y', 𝒲.SuccH D y → 𝒲.SuccH D y' → 𝒲.SuccH D (y * y'))
    (hinv : ∀ y, 𝒲.SuccH D y → 𝒲.SuccH D y⁻¹) {a c : Ω} (ha : a ≠ 0) (hNa : 𝒲.SuccH D a)
    (k : ℕ) (h : 𝒲.SuccH D (a ^ (k + 1) * c)) : 𝒲.SuccH D c := by
  have := hmul _ _ (hinv _ (succPowSucc_7 hmul hNa k)) h
  rwa [inv_mul_cancel_left₀ (pow_ne_zero _ ha)] at this
/-- 选取满足所列不等式的 m。 -/ private theorem cardNeOne (hD : CharZeroValSubringCond_18) {Ω : Type} [Field Ω] [CharZero Ω]
    (O : ValuationSubring Ω) {n : ℕ} {a : Ω} (x : Fin n → Ω) (ha : a ≠ 0)
    (hn : ∀ j : ℕ, 0 < j → j ≤ n → O.valuation (j : Ω) = 1) (i k : Fin n) (hik : x i ≠ x k) :
    ∃ m : Fin n, polynomialHasseDeriv a x m i ≠ polynomialHasseDeriv a x m k ∧
      O.valuation (polynomialHasseDeriv a x m i) ≤ O.valuation (polynomialHasseDeriv a x m i - polynomialHasseDeriv a x m k) := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = x i - x k := ⟨_, rfl⟩
  have kAux : ρ ≠ 0 := by rw [hρ]; exact sub_ne_zero.2 hik
  have shiftAux_7 : 0 < O.valuation ρ := (Valuation.pos_iff _).mpr kAux
  have hki : O.valuation (x i - x k) ≤ O.valuation ρ := by rw [hρ]
  have hii : O.valuation (x i - x i) ≤ O.valuation ρ := by rw [sub_self, map_zero]; exact zero_le
  let U : Finset (Fin n) := Finset.univ.filter fun j => O.valuation (x i - x j) ≤ O.valuation ρ
  have hU : ∀ l, O.valuation (x i - x l) ≤ O.valuation ρ →
      ∀ j, j ∈ U ↔ O.valuation (x l - x j) ≤ O.valuation ρ := by
    intro l hl j
    have hl' : O.valuation (x l - x i) ≤ O.valuation ρ := by rwa [Valuation.map_sub_swap]
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      rw [← sub_add_sub_cancel (x l) (x i) (x j)]
      exact (O.valuation.map_add _ _).trans (max_le hl' hj)
    · intro hj
      rw [← sub_add_sub_cancel (x i) (x l) (x j)]
      exact (O.valuation.map_add _ _).trans (max_le hl hj)
  have hiU : i ∈ U := (hU i hii i).mpr hii
  obtain ⟨m, hm⟩ : ∃ m, U.card = m + 1 :=
    ⟨U.card - 1, by have := Finset.card_pos.mpr ⟨i, hiU⟩; omega⟩
  have hmn : m < n := by
    have := Finset.card_le_univ U
    simp only [Fintype.card_fin] at this
    omega
  have hu : O.valuation ((m : Ω) + 1) = 1 := by
    have := hn (m + 1) (by omega) (by omega)
    rwa [Nat.cast_succ] at this
  obtain ⟨w, hw⟩ : ∃ w : Fin n → Ω, ∀ l, polynomialHasseDeriv a x m l = w l := ⟨_, fun _ => rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : Fin n → Ω, ∀ l, P l = ∏ j ∈ Uᶜ, (x l - x j) := ⟨_, fun _ => rfl⟩
  obtain ⟨σ, hRoots_5⟩ : ∃ σ : Fin n → Ω, ∀ l, σ l = ∑ j ∈ U, (x l - x j) / ρ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨E, hBall2⟩ : ∃ E : Fin n → Ω, ∀ l, E l = w l / (a * ρ * P l) - σ l :=
    ⟨_, fun _ => rfl⟩
  have hE : ∀ l, O.valuation (x i - x l) ≤ O.valuation ρ → O.valuation (E l) < 1 := by
    intro l hl
    rw [hBall2, hPdef, hRoots_5, ← hw]
    exact (hD Ω O n m a ρ x U l ha kAux (hU l hl) hm).1
  have hP : ∀ l, O.valuation (x i - x l) ≤ O.valuation ρ → P l ≠ 0 := by
    intro l hl
    rw [hPdef]
    refine Finset.prod_ne_zero_iff.mpr fun j hj h0 => ?_
    have := (hU l hl j).not.mp (Finset.mem_compl.mp hj)
    rw [h0, map_zero] at this
    exact this zero_le
  have hValBound_7 : ∀ l, O.valuation (x i - x l) ≤ O.valuation ρ →
      O.valuation (P l / P i - 1) < 1 := by
    intro l hl
    rw [hPdef, hPdef, ← Finset.prod_div_distrib]
    refine valuationLtOne_144 O _ _ fun j hj => ?_
    have hj' := (hU i hii j).not.mp (Finset.mem_compl.mp hj)
    rw [not_le] at hj'
    have hNeA : x i - x j ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hj'
      exact not_lt.mpr zero_le hj'
    rw [div_sub_one hNeA, sub_sub_sub_cancel_right, map_div₀,
      div_lt_one₀ ((Valuation.pos_iff _).mpr hNeA), Valuation.map_sub_swap]
    exact lt_of_le_of_lt hl hj'
  have hσ : ∀ l, O.valuation (x i - x l) ≤ O.valuation ρ → O.valuation (σ l) ≤ 1 := by
    intro l hl
    rw [hRoots_5]
    refine Valuation.map_sum_le _ fun j hj => ?_
    rw [map_div₀, div_le_one₀ shiftAux_7]
    exact (hU l hl j).mp hj
  have hSqrtEq : σ i - σ k = (m : Ω) + 1 := by
    rw [hRoots_5, hRoots_5, ← Finset.sum_sub_distrib]
    have h1 : ∀ j ∈ U, (x i - x j) / ρ - (x k - x j) / ρ = 1 := fun j _ => by
      rw [← sub_div, sub_sub_sub_cancel_right, ← hρ, div_self kAux]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hm, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have matrixZMod_47 : ∀ l, O.valuation (x i - x l) ≤ O.valuation ρ → O.valuation (σ l + E l) ≤ 1 :=
    fun l hl => (O.valuation.map_add _ _).trans (max_le (hσ l hl) (hE l hl).le)
  obtain ⟨t, ht⟩ : ∃ t, t = a * ρ * P i := ⟨_, rfl⟩
  have ht0Aux : t ≠ 0 := by rw [ht]; exact mul_ne_zero (mul_ne_zero ha kAux) (hP i hii)
  have hwE : ∀ l, O.valuation (x i - x l) ≤ O.valuation ρ →
      w l = t * (P l / P i * (σ l + E l)) := by
    intro l hl
    have h1 : σ l + E l = w l / (a * ρ * P l) := by rw [hBall2]; ring
    have := hP l hl
    have := hP i hii
    rw [h1, ht]
    field_simp
  have hValEqBy_2 : O.valuation (w i) ≤ O.valuation t := by
    rw [hwE i hii, map_mul]
    refine mul_le_of_le_one_right' ?_
    rw [map_mul]
    exact mul_le_one' (valuationLeOne_102 O (hValBound_7 i hii)) (matrixZMod_47 i hii)
  have hdiff : O.valuation (w i - w k) = O.valuation t := by
    have hZImpl : w i - w k =
        t * ((m : Ω) + 1 + (E i - E k - (P k / P i - 1) * (σ k + E k))) := by
      rw [hwE i hii, hwE k hki, div_self (hP i hii)]
      linear_combination t * hSqrtEq
    have finsuppSingle_53 : O.valuation (E i - E k - (P k / P i - 1) * (σ k + E k)) <
        O.valuation ((m : Ω) + 1) := by
      rw [hu]
      refine lt_of_le_of_lt (O.valuation.map_sub _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (O.valuation.map_sub _ _) (max_lt (hE i hii) (hE k hki))
      · rw [mul_comm]
        exact valuationLtOne_26 O (matrixZMod_47 k hki) (hValBound_7 k hki)
    rw [hZImpl, map_mul, add_comm, O.valuation.map_add_eq_of_lt_right finsuppSingle_53, hu, mul_one]
  have hvt : O.valuation t ≠ 0 := (Valuation.ne_zero_iff _).mpr ht0Aux
  refine ⟨⟨m, hmn⟩, ?_⟩
  simp only [hw]
  rw [hdiff]
  refine ⟨fun h => hvt ?_, hValEqBy_2⟩
  rw [← hdiff, h, sub_self, map_zero]
/-- 证明条件 ArithCond_292。 -/ theorem mvPolyAeval_31 : ArithCond_292 := by
  intro hNlt hD hML naturalAux_44 dvdTrans_3 Ω γ _ _ _ y b g hb hg
  classical
  set φ : MvPolynomial γ ℤ →+* Ω := (MvPolynomial.aeval y).toRingHom
  have hasCompactSupportAux_6 : ∀ s, φ s = MvPolynomial.aeval y s := fun _ => rfl
  set p := g.map φ with hp
  have hpb : p.natDegree ≤ b := Polynomial.natDegree_map_le.trans hg.1
  have hlen : p.roots.toList.length = p.natDegree := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree]
  have hroots : ∀ z ∈ p.roots, ∃ i, p.roots.toList.get i = z := fun z hz =>
    List.mem_iff_get.1 (Multiset.mem_toList.2 hz)
  have hnb : p.roots.toList.length ≤ b := hlen.trans_le hpb
  set n := p.roots.toList.length
  set x : Fin n → Ω := p.roots.toList.get
  set a := p.leadingCoeff
  set B := 4 * b ^ 3 with hB
  have hStepEqLeISup : b ≤ B := by
    have := Nat.le_self_pow (by norm_num : 3 ≠ 0) b
    omega
  obtain ⟨ℰ, hRoots_6, hRoots_7, hRoots_8⟩ := naturalAux_44 Ω n (fun i m => polynomialHasseDeriv a x m i)
  have hgB : NatDegreeBddDegreeCond B g := ⟨hg.1.trans hStepEqLeISup, fun k => boundedDegree hStepEqLeISup (hg.2 k)⟩
  have hRangeEqInfinitePlace : ∀ e ∈ ℰ, ∑ m, e m ≤ B := by
    intro e he
    have h1 := hRoots_7 e he
    have h2 : n ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hnb 2
    have h3 : b ^ 2 ≤ b ^ 3 := Nat.pow_le_pow_right hb (by norm_num)
    omega
  have hdegAux : ∀ e ∈ ℰ, n * ∑ m, e m ≤ B := by
    intro e he
    calc n * ∑ m, e m ≤ n * (4 * n ^ 2) := Nat.mul_le_mul_left _ (hRoots_7 e he)
      _ = 4 * n ^ 3 := by ring
      _ ≤ 4 * b ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnb 3)
  have hPowEqMatrix := fun e (he : e ∈ ℰ) => hML.2.2 γ n B g e (hnb.trans hStepEqLeISup) (hRangeEqInfinitePlace e he) hgB
  refine ⟨insert (g.coeff n) (ℰ.biUnion fun e =>
    (Finset.range (n + 1)).image fun k => (polynomialAux_39 B g e).coeff k), ?_, ?_, ?_⟩
  · have h1 : (ℰ.biUnion fun e =>
        (Finset.range (n + 1)).image fun k => (polynomialAux_39 B g e).coeff k).card ≤
          (b + 1) ^ 18 := by
      calc _ ≤ ∑ e ∈ ℰ, ((Finset.range (n + 1)).image fun k =>
              (polynomialAux_39 B g e).coeff k).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ ℰ, (n + 1) :=
            Finset.sum_le_sum fun e _ => Finset.card_image_le.trans (by simp)
        _ = ℰ.card * (n + 1) := by simp
        _ ≤ (n + 1) ^ 17 * (n + 1) := Nat.mul_le_mul_right _ hRoots_6
        _ = (n + 1) ^ 18 := by ring
        _ ≤ (b + 1) ^ 18 := Nat.pow_le_pow_left (by omega) _
    have h2 : 1 ≤ (b + 1) ^ 18 := Nat.one_le_pow _ _ (by omega)
    have h3 : (b + 1) ^ 18 + 1 ≤ (b + 1) ^ 19 := by
      have h4 := Nat.mul_le_mul_left ((b + 1) ^ 18) (show 2 ≤ b + 1 by omega)
      rw [pow_succ]
      linarith
    exact (Finset.card_insert_le _ _).trans (by omega)
  · intro s hs
    rw [Finset.mem_insert, Finset.mem_biUnion] at hs
    rcases hs with rfl | ⟨e, he, hs⟩
    · have := Nat.le_self_pow (by norm_num : 9 ≠ 0) b
      exact boundedDegree (by omega) (hg.2 n)
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs
      have h1 := (hPowEqMatrix e he).2 k
      rwa [show 9 * B ^ 3 = 576 * b ^ 9 by rw [hB]; ring] at h1
  · intro O N 𝒲 D hN hS g'
    change 𝒲.SuccH D a ∧ ∀ z ∈ p.roots, ∀ z' ∈ p.roots, 𝒲.SuccH D (z - z')
    have hNa : 𝒲.SuccH D a := by
      have h1 : a = φ (g.coeff n) := by
        change p.coeff p.natDegree = _
        rw [← hlen]
        exact Polynomial.coeff_map _ _
      rw [h1, hasCompactSupportAux_6]
      exact hS _ (Finset.mem_insert_self _ _)
    refine ⟨hNa, ?_⟩
    by_cases hp0 : p = 0
    · intro z hz
      rw [hp0] at hz
      simp at hz
    have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp0
    have hxp : polynomialAux_23 a x = p := leadingCoeffEqP p
    have hnN : n ≤ N := hnb.trans hN
    have hunit : ∀ j : ℕ, 0 < j → j ≤ n → O.valuation (j : Ω) = 1 :=
      fun j h0 hj => 𝒲.nat j h0 (hj.trans hnN)
    have hmul : ∀ z z', 𝒲.SuccH D z → 𝒲.SuccH D z' → 𝒲.SuccH D (z * z') :=
      fun z z' hz hz' => ((hNlt Ω O N 𝒲 D).1 z z' hz hz').1
    have hinv : ∀ z, 𝒲.SuccH D z → 𝒲.SuccH D z⁻¹ :=
      fun z hz => ((hNlt Ω O N 𝒲 D).1 z z hz hz).2.1
    have hsep : ∀ i k : Fin n, (fun m : Fin n => polynomialHasseDeriv a x m i) =
        (fun m : Fin n => polynomialHasseDeriv a x m k) ∨ ∃ m : Fin n, polynomialHasseDeriv a x m i ≠
          polynomialHasseDeriv a x m k ∧
          O.valuation (polynomialHasseDeriv a x m i) ≤
            O.valuation (polynomialHasseDeriv a x m i - polynomialHasseDeriv a x m k) := by
      intro i k
      by_cases hik : x i = x k
      · left
        funext m
        simp only [polynomialHasseDeriv, hik]
      · exact Or.inr (cardNeOne hD O x ha hunit i k hik)
    have hcoefA : ∀ e ∈ ℰ, ∀ j, 𝒲.SuccH D ((∏ i, (1 - Polynomial.X *
        Polynomial.C (∏ m : Fin n, polynomialHasseDeriv a x m i ^ e m))).coeff j) := by
      intro e he j
      have hmapAux : (polynomialAux_39 B g e).map φ = Polynomial.C (a ^ B) * ∏ i, (1 - Polynomial.X *
          Polynomial.C (∏ m : Fin n, polynomialHasseDeriv a x m i ^ e m)) := by
        rw [← hML.2.1 (MvPolynomial γ ℤ) Ω φ n B g e, ← hp, ← hxp]
        exact hML.1 Ω n B a x e ha (hdegAux e he)
      have hc := congrArg (fun q => q.coeff j) hmapAux
      simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at hc
      refine invMulCancelLeftPowNeZero hmul hinv ha hNa (B - 1) ?_
      rw [Nat.sub_add_cancel (by omega : 1 ≤ B), ← hc]
      by_cases hj : j ≤ n
      · rw [hasCompactSupportAux_6]
        exact hS _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.2
          ⟨e, he, Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩⟩))
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hPowEqMatrix e he).1 (by omega)),
          map_zero]
        exact Or.inl rfl
    have hvAux := hRoots_8 O N 𝒲 D hnN hsep hcoefA
    intro z hz z' hz'
    obtain ⟨i, rfl⟩ := hroots z hz
    obtain ⟨k, rfl⟩ := hroots z' hz'
    exact dvdTrans_3 Ω O N n 𝒲 D a x hnN ha hNa (fun m i => hvAux i m) i k
end Arithmetic.V.SharpForm
end
end

/- P.M27395 -/
section
namespace Arithmetic.V.SharpForm
open Fintype (card)
/-- 给出 ∑ d ∈ S, (good d).card 的等价表达式。 -/ private theorem goodEqFilter {α δ : Type} [Fintype α] [DecidableEq α]
    (S : Finset δ) (good : δ → Finset α) :
    ∑ d ∈ S, (good d).card = ∑ a : α, (S.filter fun d => a ∈ good d).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
/-- 选取满足所列不等式的 a。 -/ private theorem cardLeFilter_2 {α δ : Type} [Fintype α] [Nonempty α]
    [DecidableEq α] (S : Finset δ) (good : δ → Finset α)
    (hgood : ∀ d ∈ S, card α ≤ 2 * (good d).card) :
    ∃ a : α, S.card ≤ 2 * (S.filter fun d => a ∈ good d).card := by
  by_contra! h
  have hlowAux : S.card * card α ≤ 2 * ∑ d ∈ S, (good d).card := by
    rw [Finset.mul_sum]
    simpa using Finset.card_nsmul_le_sum S (fun d => 2 * (good d).card) (card α) hgood
  have hAddBd17 : 2 * ∑ a : α, (S.filter fun d => a ∈ good d).card < card α * S.card := by
    rw [Finset.mul_sum]
    calc ∑ a : α, 2 * (S.filter fun d => a ∈ good d).card < ∑ _a : α, S.card :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => h a
      _ = card α * S.card := by simp [Finset.card_univ]
  rw [goodEqFilter] at hlowAux
  rw [Nat.mul_comm] at hlowAux
  exact absurd hAddBd17 (not_lt.mpr hlowAux)
/-- 证明条件 GoodCardCond。 -/ theorem goodCardEqZero : GoodCardCond := by
  intro α δ _ _ N
  induction N with
  | zero =>
    intro S good hS _
    refine ⟨∅, by simp, fun d hd => ?_⟩
    have : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
    simp [this] at hd
  | succ N ih =>
    intro S good hS hgood
    classical
    obtain ⟨a, ha⟩ := cardLeFilter_2 S good hgood
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun d => a ∈ good d)
    have hFilterEqBy_5 : (S.filter fun d => a ∉ good d).card < 2 ^ N := by
      rw [pow_succ] at hS
      omega
    obtain ⟨𝓕, hGood_2, h𝓕⟩ := ih _ good hFilterEqBy_5
      fun d hd => hgood d (Finset.filter_subset _ _ hd)
    refine ⟨insert a 𝓕, (Finset.card_insert_le a 𝓕).trans (by omega), fun d hd => ?_⟩
    by_cases sumBound : a ∈ good d
    · exact ⟨a, Finset.mem_insert_self a 𝓕, sumBound⟩
    · obtain ⟨b, hb, hbdAux⟩ := h𝓕 d (Finset.mem_filter.mpr ⟨hd, sumBound⟩)
      exact ⟨b, Finset.mem_insert_of_mem hb, hbdAux⟩
end Arithmetic.V.SharpForm
end

end

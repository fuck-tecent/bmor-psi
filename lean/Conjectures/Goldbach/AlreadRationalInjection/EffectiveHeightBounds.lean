import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants2
import Conjectures.Goldbach.AlreadRationalInjection.RestrictionOfScalars
import Conjectures.Goldbach.AlreadRationalInjection.FormHeights3
import Conjectures.Goldbach.AlreadRationalInjection.FormHeights4
import Conjectures.Goldbach.AlreadRationalInjection.AbcStatementSettings
import Conjectures.Goldbach.AlreadRationalInjection.RestrictionOfScalars2
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants8
import Conjectures.Goldbach.AlreadRationalInjection.SubspaceAuxiliaryPolynomial2
import Conjectures.Goldbach.AlreadRationalInjection.SubspaceAuxiliaryPolynomial3
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants11
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants13

/-!
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
从 Arithmetic/project-03/src 移植到 4.36.0，沿用可读版命名及已验证的基础结构。
每节编号给出原路径。重组依赖、更改名称与局部实例、展开记号并补充中文说明。
在维特坐标中验证消失条件与加权次数界。用素分解及无穷位估计理想的对数范数。研究维特坐标多项式的求值及平移。比较迭代常数与显式幂塔。对齐次线性式的高度求界，并控制例外子空间。
-/

/- P.M11137 -/
/- 在维特坐标中验证消失条件与加权次数界。 -/
section
namespace Arithmetic.E.MonicCond
open Arithmetic Arithmetic.E.PosMatSubD
/-- 由hdivAux推出Computable。 -/
theorem computableAux_105 (b : ℕ) : Computable (mBImpl b) := by
  have hdivAux : Computable fun l : ℕ => (l + b + 1) / 2 :=
    Primrec.nat_div.to_comp.comp (coeffEq (coeffEq Computable.id (computableGtC b)) (computableGtC 1)) (computableGtC 2)
  exact (coeffEqPrimrec ℕ _ _ (computableGtPow (computableGtC 4) hdivAux) (computableGtC 1)).2.2.2.2
/-- 由coeffMemW推出Computable。 -/
theorem computableAux_51 : Computable inlA2 := coeffMemW (coeffEq Computable.id (computableGtC 1)) Computable.id
/-- 验证Computable。 -/
theorem computableAux_14 : Computable inlAux_6 := computableAux_105 boundedDegreeMvPoly_6
/-- 由hm推出Computable。 -/
theorem computableAux_11 : Computable inlAux_18 := by
  have hm := computableAux_14
  have h1 : Computable fun l => 2 * inlAux_6 l := coeffMemW (computableGtC 2) hm
  have h2 : Computable fun l => 2 * (8 * (inlAux_6 l + 1) ^ 2 * (l + (isAdicIdeal2 + 2))) :=
    coeffMemW (computableGtC 2) (coeffMemW (coeffMemW (computableGtC 8) (computableGtPow (coeffEq hm (computableGtC 1)) (computableGtC 2))) (coeffEq Computable.id (computableGtC (isAdicIdeal2 + 2))))
  exact keyRec ℕ inlA2 _ _ computableAux_51 h1 h2
/-- 由Nat.succ_pos推出inlA2的上界。 -/
theorem nBound_21 (N : ℕ) : N ≤ inlA2 N := Nat.le_mul_of_pos_left N (Nat.succ_pos N)
/-- 用归纳法证明inlAux_14的上界。 -/
theorem nBound_35 (S N : ℕ) : N ≤ inlAux_14 S N := by
  induction S generalizing N with
  | zero => exact le_rfl
  | succ S ih =>
    rw [inlAux_14, Function.iterate_succ_apply]
    exact (nBound_21 N).trans (ih _)
/-- 改写后证明和式恒等式。 -/
theorem addEqMax_3 (S N : ℕ) : inlAux_14 (S + 1) N = max N (inlAux_14 S (inlA2 N)) := by
  rw [max_eq_right ((nBound_21 N).trans (nBound_35 _ _)), inlAux_14, inlAux_14, Function.iterate_succ_apply]
end Arithmetic.E.MonicCond
end

/- P.M67024 -/
/- 在维特坐标中验证消失条件与加权次数界。 -/
section
noncomputable section
namespace Arithmetic.E.MonicCond.WinWt
open MvPolynomial APF.PPM.WCP Arithmetic.E.MonicCond
section exMatDiagonal
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- 改写后证明grpOver恒等式。 -/
private theorem grpEqDep (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    grpOver p dep K (X l) = X (FinsuppWt.numEqOne h0 l) ^ p ^ (dep l - 1) := by
  rw [grpOver, aeval_X, ← FinsuppWt.aevalIdEqZero (p := p) (FinsuppWt.numEqOne h0 l)]
  rfl
omit [DecidableEq ι] in
/-- 用外延性验证所需的h存在。 -/
private theorem hNeIsHomog_2 (h1 : ∀ l, dep l = 1) {Q : psIdl K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ smDep2 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ grpOver p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := FinsuppWt.supp3 (grpEqDep (p := p) h0) (R := Q) fun b _ =>
    FinsuppWt.neZeroLeLog (fun l l' hl => congrArg (fun w : inrE dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have hNeA : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have hdegAux : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← FinsuppWt.depFinsupp (p := p) h0]
    exact depIffSupp2.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 hNeA
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, hNeA, fun b hb => ?_, hdegAux a ha, hh⟩
  exact_mod_cast (hdegAux b (mem_support_iff.2 hb)).trans (hdegAux a ha).symm
/-- 由多项式不等式推出所需的Q'存在。 -/
private theorem elimEq_18 [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : psIdl K dep} {γ : ℝ} {N₁ : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ smDep2 p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : psIdl K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ smDep2 p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ depAux_49 p dep _ K Q' ∈ idealDep p 2 Q := by
  let y : inrE dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, hSymplecticGroupMembership, hle₁, hPowBd73, hs₁⟩ := depDistinct hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := submodDepDistinct hy hy0 hQ₁ hSymplecticGroupMembership hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := FinsuppWt.valNonneg67 hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact idealDepBound_2 hPowBd73 hD'
end exMatDiagonal
/-- 用归纳法证明FacMonic2。 -/
theorem algebraicClosureCharP : FacMonic2 := by
  unfold FacMonic2
  intro S
  induction S with
  | zero =>
    intro N₁
    show PrimeCharPCond_46 0 N₁ N₁
    intro p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomog_2 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (hLe_74.trans_le hN), FinsuppWt.qMemIdealDep (by positivity) _⟩
  | succ S ih =>
    intro N₁
    rw [addEqMax_3]
    have hκ := ih (inlA2 N₁)
    intro p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomog_2 h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (hLe_74.trans_le hN)), FinsuppWt.qMemIdealDep (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have hl2Aux : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := elimEq_18 hl2Aux hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, h0Aux, hS'⟩ := FinsuppWt.updateLeS h0 hl2Aux hS
    obtain ⟨h, δ, hh, hδ, hMulBound_30, hb⟩ := hκ p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' h0Aux hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right hMulBound_30, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← depEqGrpOver hle h0Aux h, h2]
    exact idealDepBound_2 hD (depLiftMem hle hb)
/-- 由多项式不等式推出MonicCondCond_2。 -/
theorem submodDistinctSupportNonempty_2 : MonicCondCond_2 := by
  intro s m l κ hm hκ p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := submodDistinct hP hP0
  have hExpLeN : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := depIffSupp.1 (submodLeAdd h1) a ha
    rw [depIffSupp2.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, listHeightLog, hh, hδ, hI⟩ := hκ p hp K (Fin 2) (depA 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ hExpLeN
  refine ⟨h, δ, listHeightLog, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (rMemSm hγ (grpDep (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := submodMembership_23 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this
end Arithmetic.E.MonicCond.WinWt
end
end

/- P.M50812 -/
/- 研究高度估计所需的辅助条件。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Height
/-- 改写后证明InfinitePlace.mk。 -/
theorem infinitePlaceEq_4 {K : Type} [Field K] [NumberField K]
    (G : InfinitePlace K → ℝ) :
    ∏ w : InfinitePlace K, G w ^ w.mult = ∏ φ : K →+* ℂ, G (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => G (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => G w) (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, InfinitePlace.card_filter_mk_eq]
/-- 改写后证明relativeLogHeight为零。 -/
theorem valueEqZero_355 {K : Type} [Field K] [NumberField K] (n : ℕ) : relativeLogHeight (0 : Fin n → K) = 0 := by
  have h : ∀ w : InfinitePlace K, infiniteNorm w (0 : Fin n → K) = 0 := fun w => by simp [infiniteNorm]
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rw [relativeLogHeight, Finset.prod_eq_zero (Finset.mem_univ w) (by rw [h, zero_pow w.mult_ne_zero]),
    zero_mul]
/-- 改写后证明relativeLogHeight恒等式。 -/
theorem relativeLogHeightEqHeight_2 {K : Type} [Field K] [NumberField K] {n : ℕ} {x : Fin n → K}
    (hx : x ≠ 0) : relativeLogHeight x = mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl
section Extension
variable {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]
open scoped Classical in
/-- 用外延性验证基数恒等式。 -/
theorem univEqFinrank_2 (ψ : F →+* ℂ) :
    (Finset.univ.filter fun φ : M →+* ℂ => φ.comp (algebraMap F M) = ψ).card =
      Module.finrank F M := by
  classical
  let _ : Algebra F ℂ := ψ.toAlgebra
  have _ : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  rw [← AlgHom.natCard_of_splits F M ℂ (fun _ => IsAlgClosed.splits _), ← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun := fun φ =>
        { toRingHom := φ.1
          commutes' := fun r => RingHom.congr_fun (Finset.mem_filter.mp φ.2).2 r }
      invFun := fun f => ⟨(f : M →+* ℂ), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        RingHom.ext fun r => f.commutes r⟩⟩
      left_inv := fun φ => rfl
      right_inv := fun f => rfl }
/-- 改写后证明乘积恒等式。 -/
theorem infinitePlaceEq_7 {n : ℕ} (x : Fin n → F) :
    ∏ w : InfinitePlace M, infiniteNorm w (fun i => algebraMap F M (x i)) ^ w.mult =
      (∏ v : InfinitePlace F, infiniteNorm v x ^ v.mult) ^ Module.finrank F M := by
  classical
  rw [infinitePlaceEq_4, infinitePlaceEq_4, ← Finset.prod_pow]
  have hG : ∀ φ : M →+* ℂ, infiniteNorm (InfinitePlace.mk φ) (fun i => algebraMap F M (x i)) =
      infiniteNorm (InfinitePlace.mk (φ.comp (algebraMap F M))) x := fun φ => by
    simp only [infiniteNorm, InfinitePlace.apply, RingHom.comp_apply]
  simp_rw [hG]
  rw [← Finset.prod_fiberwise Finset.univ (fun φ : M →+* ℂ => φ.comp (algebraMap F M))
    (fun φ => infiniteNorm (InfinitePlace.mk (φ.comp (algebraMap F M))) x)]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => infiniteNorm (InfinitePlace.mk ψ) x)
    (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const]
  congr 1
  convert univEqFinrank_2 (M := M) ψ
/-- 逐点验证乘积恒等式。 -/
theorem finitePlaceEq {n : ℕ} (y : Fin n → 𝓞 F) (hy : y ≠ 0) :
    ∏ᶠ w : FinitePlace M, ⨆ i, w (algebraMap F M (y i : F)) =
      (∏ᶠ v : FinitePlace F, ⨆ i, v (y i : F)) ^ Module.finrank F M := by
  have hz : (fun i => algebraMap (𝓞 F) (𝓞 M) (y i)) ≠ 0 := by
    intro h
    apply hy
    funext i
    exact RingOfIntegers.algebraMap.injective F M (by simpa using congr_fun h i)
  have hF := absNorm_mul_finprod_finitePlace_eq_one hy
  have hM := absNorm_mul_finprod_finitePlace_eq_one hz
  have hspanA : Ideal.span (Set.range fun i => algebraMap (𝓞 F) (𝓞 M) (y i)) =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 F) (𝓞 M)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [hspanA, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 M) M] at hM
  push_cast at hM
  have overAux_24 := eq_inv_of_mul_eq_one_right hF
  have hPowBound_76 := eq_inv_of_mul_eq_one_right hM
  rw [← inv_pow, ← overAux_24] at hPowBound_76
  exact hPowBound_76
/-- 分情形证明mulHeight恒等式。 -/
theorem heightEq {n : ℕ} (x : Fin n → F) :
    mulHeight (fun i => algebraMap F M (x i)) = mulHeight x ^ Module.finrank F M := by
  classical
  by_cases hx : x = 0
  · subst hx
    have h0 : (fun i => algebraMap F M ((0 : Fin n → F) i)) = 0 := funext fun i => by simp
    rw [h0, mulHeight_zero, mulHeight_zero, one_pow]
  have halg : ∀ a : F, IsAlgebraic ℤ a := fun a =>
    IsFractionRing.isAlgebraic_iff ℤ _ _ |>.mpr (.of_finite ℚ a)
  set N : ℕ := ∏ i, Algebra.natDenominator (x i)
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (halg (x i)).natDenominator_ne_zero
  have hint : ∀ i, IsIntegral ℤ (N • x i) := fun i =>
    Algebra.natDenominator_dvd_iff.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  let y : Fin n → 𝓞 F := fun i => ⟨N • x i, hint i⟩
  have hy : ∀ i, (y i : F) = (N : F) * x i := fun i => by
    simp [y, nsmul_eq_mul]
  have hNF : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hNM : (N : M) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hyx : (fun i => (y i : F)) = (N : F) • x := funext fun i => by simp [hy i]
  have hMulVecEqZero : (fun i => algebraMap F M (y i : F)) = (N : M) • fun i => algebraMap F M (x i) :=
    funext fun i => by simp [hy i]
  have hy0 : (fun i => (y i : F)) ≠ 0 := by
    rw [hyx]
    exact smul_ne_zero hNF hx
  have toExt19 : (fun i => algebraMap F M (y i : F)) ≠ 0 := by
    rw [hMulVecEqZero]
    refine smul_ne_zero hNM fun h => hx (funext fun i => ?_)
    exact (algebraMap F M).injective (by simpa using congr_fun h i)
  have hyO : y ≠ 0 := fun h => hy0 (by rw [h]; rfl)
  rw [← mulHeight_smul_eq_mulHeight x hNF, ← hyx,
    ← mulHeight_smul_eq_mulHeight (fun i => algebraMap F M (x i)) hNM, ← hMulVecEqZero,
    NumberField.mulHeight_eq hy0, NumberField.mulHeight_eq toExt19, mul_pow,
    ← finitePlaceEq y hyO]
  congr 1
  exact infinitePlaceEq_7 (fun i => (y i : F))
/-- 分情形证明relativeLogHeight恒等式。 -/
theorem relativeLogHeightEq {n : ℕ} (x : Fin n → F) :
    relativeLogHeight (fun i => algebraMap F M (x i)) = relativeLogHeight x ^ Module.finrank F M := by
  have _ : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  by_cases hx : x = 0
  · subst hx
    have h0 : (fun i => algebraMap F M ((0 : Fin n → F) i)) = 0 := funext fun i => by simp
    rw [h0, valueEqZero_355, valueEqZero_355, zero_pow Module.finrank_pos.ne']
  have hx' : (fun i => algebraMap F M (x i)) ≠ 0 := fun h =>
    hx (funext fun i => (algebraMap F M).injective (by simpa using congr_fun h i))
  rw [relativeLogHeightEqHeight_2 hx, relativeLogHeightEqHeight_2 hx', heightEq]
/-- 改写后证明affHt恒等式。 -/
theorem affineHeightEq_7 {n : ℕ} (x : Fin n → F) :
    affHt (fun i => algebraMap F M (x i)) = affHt x := by
  have _ : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  have hk : (0 : ℝ) < Module.finrank F M := Nat.cast_pos.mpr Module.finrank_pos
  rw [affHt, affHt, relativeLogHeightEq, Real.log_pow, ← Module.finrank_mul_finrank ℚ F M]
  push_cast
  rw [mul_comm (Module.finrank ℚ F : ℝ)]
  exact mul_div_mul_left _ _ hk.ne'
end Extension
/-- 由Algebra推出该结论。 -/
theorem toAlgebraAux : NumFieldAffineHeightCond_4 := by
  intro F M _ _ _ _ ι n x
  let _ : Algebra F M := ι.toAlgebra
  exact affineHeightEq_7 (M := M) x
/-- 由toAlgebraAux推出该结论。 -/
theorem toAlgebraAux_2 : NumFieldAffineHeightCond_6 := fun M _ _ g n x =>
  toAlgebraAux M M (g : M →+* M) n x
end Arithmetic.Roth.Subspace
end
end

/- P.M12169 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic.modularCard
/-- 由多项式不等式推出该结论。 -/
theorem arithmeticAux_232 (hP : PrimrecCond) (hC : PrimcodableComputableCond) (hK : ComputableLamEqCond) (hA : ComputableMatrixCond_7) : Arithmetic.E.BlockSizeComputableCond := by
  intro blockSize cF blockSizeAux_15 hcF hO hF extraAux hG mvPolyAux_1030 placeCarrier_2
  obtain ⟨s, memSupportIffCoeffSum, kf, hmf, hkf, hc⟩ := mvPolyAux_1030
  obtain ⟨F, hFc, hF'⟩ := placeCarrier_2
  have hk : Computable₂ fun d t => powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t)) :=
    hK hP hC s memSupportIffCoeffSum kf hmf hkf
  have hS : Computable₂ fun d t => blockSize (powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t))) :=
    blockSizeAux_15.comp₂ hk
  have hJA : Computable₂ fun d t => F (blockSize (powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t)))) :=
    hFc.comp₂ hS
  have hJ1 := (hC (ℕ × ℕ) _ _ hJA (Computable.const 1)).1
  have hQ : Computable₂ fun d t => (F (blockSize (powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t)))) + 1) *
      blockSize (powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t))) := (hC (ℕ × ℕ) _ _ hJ1 hS).2.1
  refine ⟨_, hA hP hC cF _ _ hcF hJA hQ, fun d t => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact mvPEqZero2 _ _
  obtain ⟨h1, h2, h3, h4⟩ := cardLeAdd_4 s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t)) hd (unfoldLe d t)
  obtain ⟨k, hk⟩ : ∃ k, k = powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t)) := ⟨_, rfl⟩
  rw [← hk] at h1 h2 h3 h4
  have hs := hO.1 k
  have hkkImpl : k ≤ blockSize k := le_trans (by nlinarith) hs
  have hcalc := hF' (LtA (lamEqMatrix d t) × Fin d) (Fin 7 × Fin d) Unit (memSupportIffCoeffSum (lamE s d t) + 1) (d + 1) (blockSize k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
    (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h4.trans hkkImpl) (h3.trans hkkImpl)
  have hOneBound_27 := hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3 hcalc
  rw [hk] at hOneBound_27
  exact hG cF hF extraAux s (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t)) d t _ _ hd (hc _) hOneBound_27
/-- 由hA推出该结论。 -/
theorem arithmeticAux_221 (hP : PrimrecCond) (hH : CoprimeAbcStatementCond) (hV : HeightOneSpectrumIdealCond) (hI : InjectiveHeightOneSpectrumCond) (hN : ArithCond_185) (hQ : AbcStatementRelativeInequalityAt_6) :
    Arithmetic.E.AbcStatementComputableRelativeAbc := by
  rintro ⟨A, hA, h⟩
  refine ⟨fun n => 3 ^ A 1 n, hP.to_comp.comp (Computable.const 3) (hA.comp (Computable.const 1) Computable.id),
    fun n => ?_⟩
  exact hQ hH (hN hV hI) _ (A 1 n) (by positivity) (h 1 n)
end Arithmetic.E.PosMatSubD
end

/- P.M04713 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial
/-- 用外延性验证该结论。 -/
theorem mvPolyAlgHomExt : PrimeWittVectorCond_25 := by
  intro p _ K _ ι d n c S _ _ z
  refine MvPolynomial.algHom_ext fun v => ?_
  obtain ⟨⟨q, j⟩, hj⟩ := v
  have hjn : j < n := hj
  rw [AlgHom.comp_apply]
  have e1 := depEqCoeff (K := K) (dep := fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a)) ⟨(q, j), hj⟩
  rw [e1]
  unfold wittVectorAevalEq_2
  have e2 := depEqCoeff (K := K) (dep := fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c q.2 a) * aevalId p (fun _ : ι × Fin d => n) K (q.1, a)) ⟨(q, j), hj⟩
  rw [e2]
  let f : psIdl K (fun _ : ι × Fin d => n) →+* S := (ev K (fun _ : ι × Fin d => n) z : psIdl K _ →+* S)
  have h1 : ev K (fun _ : ι × Fin d => n) z
      ((∑ a : Fin d, WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c q.2 a) *
        aevalId p (fun _ : ι × Fin d => n) K (q.1, a)).coeff j) =
      (WittVector.map f (∑ a : Fin d, WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c q.2 a) *
        aevalId p (fun _ : ι × Fin d => n) K (q.1, a))).coeff j := by
    rw [WittVector.map_coeff]
    rfl
  rw [h1]
  refine (DepVec.wittIffCoeff (n := n)).1 ?_ j hjn
  simp only [map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  · congr 1
    ext i
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
    exact MvPolynomial.aeval_C _ _
  · exact wittVecE2 (K := K) (dep := fun _ : ι × Fin d => n) z (q.1, a)
end Arithmetic
end
end

/- P.M79380 -/
/- 比较迭代常数与显式幂塔。 -/
section
namespace Arithmetic.DepZMODTheory
open E
/-- 取sizeMvPoly为2 ^ (k + 2) ^ 80。 -/
def sizeMvPoly (k : ℕ) : ℕ := 2 ^ (k + 2) ^ 80
/-- 由整数约束推出AbcPoly.towerSz的上界。 -/
theorem arithmeticBound_10 {s n k : ℕ} (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) :
    AbcPoly.towerSz AbcPoly.ar7 k s n k ≤ sizeMvPoly k := by
  have expE : k + 2 ≤ (k + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
  have prod : k + 2 ≤ (k + 2) * n := Nat.le_mul_of_pos_right _ hn
  refine (AbcPoly.arithmeticLePow (P := k + 2) (by omega) (by omega) (by omega) hn
    (le_trans (by omega) Nat.lt_two_pow_self.le) (le_trans (by omega) Nat.lt_two_pow_self.le)).trans
    (Nat.pow_le_pow_right two_pos ?_)
  have h₁ : n ≤ k + 2 := by omega
  have h₂ : 2 ^ 85 ≤ (k + 2) ^ 70 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 3 ≤ k + 2 by omega) 70)
  generalize k + 2 = x at h₁ h₂
  exact (Nat.mul_le_mul h₂ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 2)) h₁)).trans_eq (by ring)
/-- 由hι推出CardCond_5。 -/
theorem cardCond_18 : CardCond_5 sizeMvPoly := fun ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs =>
  (AbcPoly.cardCondArith_2 ι κ φ n s k k hι hκ hφ (hn.trans_le hnk) le_rfl hn hnk hs).mono
    (arithmeticBound_10 hn hnk hs) (arithmeticBound_10 hn hnk hs)
/-- 由hk.add推出LamStmt.BelowA。 -/
theorem belowAux_24 {h y k : ℕ} (hy : 20 ≤ y) (hk : LamStmt.BelowA h y 0 k) :
    LamStmt.BelowA (h + 1) y 130 (sizeMvPoly k) :=
  ((hk.add (LamStmt.belowBelow hy 2)).pow 80).exp.mono (by decide)
end Arithmetic.DepZMODTheory
end

/- P.M94072 -/
/- 研究高度估计所需的辅助条件。 -/
section
noncomputable section
namespace Arithmetic.V.RationalAbc.ContinuousDifferentiableAtCond
open NumberField
/-- 利用有理数域整数环与整数环的同构，给出素理想的正整数生成元。 -/
private lemma asIdealEqIdeal_2 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal = Ideal.span {((Rat.HeightOneSpectrum.natGenerator v : ℕ) : 𝓞 ℚ)} := by
  ext x
  rw [Ideal.mem_span_singleton,
    ← Ideal.apply_mem_of_equiv_iff (I := v.asIdeal) (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)),
    ← Rat.HeightOneSpectrum.span_natGenerator, Ideal.mem_span_singleton,
    ← map_dvd_iff (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), map_natCast]
/-- 主理想的绝对范数是正生成元的次数次幂，这里的域次数为一。 -/
private lemma idealEqHeightOneSpectrum (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal = Rat.HeightOneSpectrum.natGenerator v := by
  rw [asIdealEqIdeal_2, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
/-- 与素理想对应的素数在该处的绝对值恰为它的倒数。 -/
private lemma heightOneSpectrumEq_2 (w : FinitePlace ℚ) :
    w (Rat.HeightOneSpectrum.natGenerator w.maximalIdeal : ℚ) =
      ((Rat.HeightOneSpectrum.natGenerator w.maximalIdeal : ℕ) : ℝ)⁻¹ := by
  have hp := Rat.HeightOneSpectrum.prime_natGenerator w.maximalIdeal
  have hNeA : ((Rat.HeightOneSpectrum.natGenerator w.maximalIdeal : ℕ) : 𝓞 ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 hp.ne_zero
  rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding_int,
    IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ hNeA (asIdealEqIdeal_2 _),
    WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  simp [idealEqHeightOneSpectrum]
/-- 不同素数不相互整除，故在所选有限处其余素数的绝对值都是一。 -/
private lemma oneEq_143 (w : FinitePlace ℚ) {q : ℕ} (hq : q.Prime)
    (hNeA : q ≠ Rat.HeightOneSpectrum.natGenerator w.maximalIdeal) : w (q : ℚ) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), ← FinitePlace.norm_embedding_eq, FinitePlace.norm_eq_one_iff_notMem,
    asIdealEqIdeal_2, Ideal.mem_span_singleton]
  intro h
  have h' := map_dvd (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) h
  rw [map_natCast, map_natCast, Int.natCast_dvd_natCast] at h'
  exact hNeA ((Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator _) hq).1 h').symm
/-- 按素因子分解做乘法归纳，只需验证零、一和素数的绝对值。 -/
private lemma padicNormEq_3 (w : FinitePlace ℚ) (n : ℕ) :
    w (n : ℚ) = (padicNorm (Rat.HeightOneSpectrum.natGenerator w.maximalIdeal) n : ℝ) := by
  have := Fact.mk (Rat.HeightOneSpectrum.prime_natGenerator w.maximalIdeal)
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime q hq =>
    have hq' : q.Prime := hq
    by_cases h : q = Rat.HeightOneSpectrum.natGenerator w.maximalIdeal
    · rw [h, heightOneSpectrumEq_2, padicNorm.padicNorm_p_of_prime]
      push_cast
      rfl
    · have := Fact.mk hq'
      rw [oneEq_143 w hq' h, padicNorm.padicNorm_of_prime_of_ne (Ne.symm h)]
      simp
  | mul a b ha hb => simp only [Nat.cast_mul, map_mul, padicNorm.mul, Rat.cast_mul, ha, hb]
/-- 先处理正负整数，再将有理数写成分子与分母之商。 -/
private lemma withZeroMulIntEq (w : FinitePlace ℚ) (x : ℚ) :
    w x = (padicNorm (Rat.HeightOneSpectrum.natGenerator w.maximalIdeal) x : ℝ) := by
  have := Fact.mk (Rat.HeightOneSpectrum.prime_natGenerator w.maximalIdeal)
  have hint (m : ℤ) : w (m : ℚ) = (padicNorm (Rat.HeightOneSpectrum.natGenerator w.maximalIdeal) m : ℝ) := by
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · simpa only [Int.cast_natCast] using padicNormEq_3 w n
    · simpa only [Int.cast_neg, Int.cast_natCast, map_neg_eq_map, padicNorm.neg] using padicNormEq_3 w n
  rw [← Rat.num_div_den x, map_div₀, padicNorm.div, Rat.cast_div, hint, padicNormEq_3]
/-- 合成有限处到高度一素理想以及素理想到素数的双射，并验证两项相容性。原编号见 P.M94072。 -/
theorem finitePlaceEquivHeightOneSpectrum : FinitePlacePrimesCond :=
  ⟨FinitePlace.equivHeightOneSpectrum.trans Rat.HeightOneSpectrum.primesEquiv,
    fun w => ⟨idealEqHeightOneSpectrum w.maximalIdeal, fun x => withZeroMulIntEq w x⟩⟩
end Arithmetic.V.RationalAbc.ContinuousDifferentiableAtCond
end
end

/- P.M32891 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 给每个有限处指定一个素数。整数在该处是单位当且仅当它不被这个素数整除。 -/
private lemma primeIff_6 (v : FinitePlace ℚ) :
    ∃ p : ℕ, p.Prime ∧ ∀ k : ℤ, v (k : ℚ) = 1 ↔ ¬ (p : ℤ) ∣ k := by
  obtain ⟨e, he⟩ := Arithmetic.V.RationalAbc.ContinuousDifferentiableAtCond.finitePlaceEquivHeightOneSpectrum
  refine ⟨e v, (e v).2, fun k => ?_⟩
  have := Fact.mk (e v).2
  rw [(he v).2]
  simp only [Arithmetic.V.RationalAbc.elimPadicNorm, Option.elim_some]
  rw [← Rat.cast_one (α := ℝ), Rat.cast_inj, padicNorm.int_eq_one_iff]
/-- 本原性排除所有坐标同被该素数整除。因此坐标绝对值的最大值为一。 -/
private lemma finiteNormEqOne_4 {n : ℕ} (v : FinitePlace ℚ) (a : Fin (n + 1) → ℤ)
    (hg : Finset.univ.gcd a = 1) : finiteNorm v (fun i => (a i : ℚ)) = 1 := by
  obtain ⟨p, hp, hvAux⟩ := primeIff_6 v
  obtain ⟨i₀, hi₀⟩ : ∃ i, v (a i : ℚ) = 1 := by
    by_contra h
    simp only [not_exists] at h
    have hdvd : (p : ℤ) ∣ Finset.univ.gcd a :=
      Finset.dvd_gcd fun i _ => not_not.1 fun hn => h i ((hvAux _).2 hn)
    rw [hg] at hdvd
    have h1 : p ∣ 1 := by exact_mod_cast hdvd
    exact hp.not_dvd_one h1
  apply le_antisymm
  · exact ciSup_le fun i => oneBound_154 v (a i)
  · have h := le_ciSup (Set.finite_range fun i => v (a i : ℚ)).bddAbove i₀
    rw [hi₀] at h
    exact h
/-- 取与 m 的不同素因子相应的有限处。集合外，素因子均来自 m 的非零整数是单位。 -/
private lemma oneEq_317 (m : ℕ) (hm0 : m ≠ 0) :
    ∃ T : Finset (FinitePlace ℚ), idealAbsNorm T = (primeFactorsAux m : ℝ) ∧
      ∀ v : FinitePlace ℚ, v ∉ T → ∀ k : ℤ,
        (∀ p : ℕ, p.Prime → p ∣ k.natAbs → p ∣ m) → v (k : ℚ) = 1 := by
  obtain ⟨e, he⟩ := Arithmetic.V.RationalAbc.ContinuousDifferentiableAtCond.finitePlaceEquivHeightOneSpectrum
  -- 借助双射，把素因子有限集无重复地移到有限处。
  let f : {p // p ∈ m.primeFactors} ↪ FinitePlace ℚ :=
    ⟨fun p => e.symm ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩,
      fun p q h => Subtype.ext (congrArg (fun r : Nat.Primes => (r : ℕ)) (e.symm.injective h))⟩
  refine ⟨m.primeFactors.attach.map f, ?_, ?_⟩
  · unfold idealAbsNorm primeFactorsAux
    rw [Finset.prod_map, Nat.cast_prod, ← Finset.prod_attach m.primeFactors]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [(he _).1]
    exact congrArg (fun r : Nat.Primes => ((r : ℕ) : ℝ)) (e.apply_symm_apply _)
  · intro v hvAux k hdivAux
    have hp : (e v : ℕ).Prime := (e v).2
    have := Fact.mk hp
    rw [(he v).2]
    simp only [Arithmetic.V.RationalAbc.elimPadicNorm, Option.elim_some]
    have hnd : ¬ ((e v : ℕ) : ℤ) ∣ k := by
      intro h
      apply hvAux
      have hn : (e v : ℕ) ∣ m := hdivAux _ hp (Int.natCast_dvd.1 h)
      exact Finset.mem_map.2 ⟨⟨e v, Nat.mem_primeFactors.2 ⟨hp, hn, hm0⟩⟩,
        Finset.mem_attach _ _, e.symm_apply_eq.2 rfl⟩
    rw [(padicNorm.int_eq_one_iff k).2 hnd]
    simp
/-- 素理想绝对范数大于一，故其对数非负。 -/
private lemma logNonneg_90 (v : FinitePlace ℚ) :
    0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
/-- 本原性把对数高度化为无穷处的最大值的对数。其余有限处的对数根基由素因子集合控制。原编号 w397538。 -/
theorem natAbsProdNeZeroIff : UnivGcdCond_7 := by
  intro n a hg ha0
  have hm0 : (∏ j, (a j).natAbs) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => Int.natAbs_ne_zero.2 (ha0 j)
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  -- 无穷处只有一个，有限处的最大值全部为一。
  · have hw : ∀ w : InfinitePlace ℚ, infiniteNorm w (fun i => (a i : ℚ)) ^ w.mult = arithmeticRoth_4 a := fun w => by
      rw [multEqOne_2, pow_one, infiniteNormEq_2]
    unfold affHt relativeLogHeight
    rw [finprod_congr fun v => finiteNormEqOne_4 v a hg, finprod_one, mul_one,
      Finset.prod_congr rfl fun w _ => hw w, Finset.prod_const, Finset.card_univ,
      cardEqOne, pow_one, Module.finrank_self, Nat.cast_one, div_one]
  -- 在 T 之外所有坐标都是单位，故有限支撑和可限制到 T 上。
  · obtain ⟨T, hT, hout⟩ := oneEq_317 _ hm0
    have honeA : ∀ v : FinitePlace ℚ, v ∉ T → ∀ j, v (a j : ℚ) = 1 := fun v hvAux j =>
      hout v hvAux (a j) fun p _ h =>
        h.trans (Finset.dvd_prod_of_mem (fun j => (a j).natAbs) (Finset.mem_univ j))
    have hsupp : Function.support (fun v : FinitePlace ℚ =>
        if ∃ i j, v (a i : ℚ) ≠ v (a j : ℚ) then
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) ⊆ ↑T := by
      intro v hvAux
      by_contra hvT
      apply hvAux
      refine ite_eq_right_iff.2 fun h => absurd h ?_
      simp only [not_exists, not_not]
      intro i j
      rw [honeA v hvT i, honeA v hvT j]
    -- 逐项放大后将对数和合为有限乘积的对数。
    unfold logRadical
    rw [Module.finrank_self, Nat.cast_one, div_one, finsum_eq_sum_of_support_subset _ hsupp]
    calc _ ≤ ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
          Finset.sum_le_sum fun v _ => by
            split_ifs
            exacts [le_rfl, logNonneg_90 v]
      _ = Real.log (idealAbsNorm T) := by
          unfold idealAbsNorm
          rw [Real.log_prod]
          intro v _
          exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)).ne'
      _ = Real.log (primeFactorsAux (∏ j, (a j).natAbs)) := by rw [hT]
  · have h : 0 < primeFactorsAux (∏ j, (a j).natAbs) :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact_mod_cast h
  · exact le_ciSup (Finite.bddAbove_range fun i => |(a i : ℝ)|) i
end Arithmetic.Roth.Subspace
end
end

/- P.M23531 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 二项零和的两项互为相反数，各自都整除最大公因数一。再并入有理数域的判别式计算。原编号 w358349。 -/
theorem natAbsForallFinTwo : UnivGcdCond_6 := by
  refine ⟨fun a h0 hg i => ?_, logEqZero_11⟩
  have h1 : a 1 = -a 0 := by omega
  have hallAux : ∀ j : Fin 2, (a j).natAbs = (a 0).natAbs :=
    Fin.forall_fin_two.2 ⟨rfl, by rw [h1, Int.natAbs_neg]⟩
  have hd : a i ∣ Finset.univ.gcd a :=
    Finset.dvd_gcd fun j _ => Int.natAbs_dvd_natAbs.1 (by rw [hallAux i, hallAux j])
  rw [hg] at hd
  exact Int.isUnit_iff_abs_eq.1 (isUnit_of_dvd_one hd)
end Arithmetic.Roth.Subspace
end
end

/- P.M62478 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
noncomputable section
namespace Arithmetic
/-- 由blockSizeAux_8推出BlockSizeCardCond。 -/
theorem blockSizeAux :
    BlockSizeCardCond blockSize :=
  blockSizeAux_8 (logDiscrZeroLeOne) (finrankEqSum) (isIntegralRingOfIntegers) (mvPolyDistinct_2) (logDiscrMax) (finrankFinrankPos_28) (mvPolyEqAeval_13) (monicInjective) (haveICharP_8) (pairEq_10) (inlInr_74) (aevalMonomMapOne) (mvPolyAlgHomExt) (aevalEqCoeff) (keyNull_2) (submodMemInf_2) (algHomToLinearMapApply aevalMonomMapOne mvPolyAlgHomExt) (hunitWittVector) (charZeroWittVector)
end Arithmetic
end
end

/- P.M45646 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
/-- 由定义得和式恒等式。 -/
theorem addEq_486 (N q d t u j : ℕ) :
    arithmeticRoth_6 N q d t u (j + 1) = 4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u := rfl
/-- 由定义得和式恒等式。 -/
theorem addEq_371 (N q d t u j : ℕ) :
    kappa18 N q d t u (j + 2) = kappa18 N q d t u (j + 1) + kappa16 N q d t + (d - 1) * arithmeticRoth_6 N q d t u (j + 1) := rfl
/-- 清分母后证明kappa17恒等式。 -/
theorem addEq_420 (N q d t u : ℕ) (hd : 1 ≤ d) :
    (kappa17 N q d t u : ℝ) = 2 * N * ((u : ℝ) + 1) * ((d : ℝ) * (kappa12 N q d t * ((2 * kappa11 N q d t +
      1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t) + kappa16 N q d t * N)) := by
  have he : 0 < kappa13 N q d t := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have heAux : (kappa13 N q d t : ℝ) ≠ 0 := by positivity
  simp only [kappa17]; push_cast; field_simp; ring
/-- 由定义得和式恒等式。 -/
theorem addEq_602 (N q d t u j : ℕ) (h' : ℝ) :
    arithmeticRoth_5 N q d t u h' (j + 1) = (d : ℝ) * (kappa12 N q d t * ((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) *
      kappa13 N q d t + 2 * kappa11 N q d t) + kappa16 N q d t * N) + (1 + 1 / (4 * d)) * h' * kappa18 N q d t u (j + 2) :=
  rfl
/-- 由positivity推出乘积的上界。 -/
theorem addBound_246 (d T A e κ N : ℕ) :
    (0 : ℝ) ≤ (d : ℝ) * (T * ((2 * A + 1 / (2 * e)) * e + 2 * A) + κ * N) := by
  positivity
/-- 由整数约束推出乘积的上界。 -/
theorem addBound_328 (N q d t u : ℕ) : (u + 1) * N ≤ kappa22 N q d t u := by
  unfold kappa22
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 8))
  rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
/-- 清分母后证明乘积的上界。 -/
theorem addLeMul_14 {d N u h' X γ E κ G K : ℝ} (hd : 1 ≤ d) (hValueNonneg_24 : 0 ≤ γ) (hE0 : 0 ≤ E + κ)
    (hG : G = 4 * (E + κ) + 2 + 2 * N * (u + 1) * γ) (hNu : 1 ≤ N * (u + 1) * h') (hLe_64 : 1 / K ≤ h')
    (listHeightLog : 0 < h') (hX : (d - 1 / 4) * h' ≤ X) :
    γ + (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) + 1 / K ≤ G * X := by
  have hG0Aux : 0 ≤ G := by rw [hG]; nlinarith
  have hw : (1 + 1 / (4 * d)) * (d - 1) = d - 1 / 4 - 1 / 2 - 1 / (4 * d) := by
    field_simp; ring
  have hc : 1 + 1 / (4 * d) ≤ 2 := by
    have : 1 / (4 * d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have e1 : (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) =
      (1 + 1 / (4 * d)) * (h' * (E + κ)) + (d - 1 / 4 - 1 / 2 - 1 / (4 * d)) * (h' * G) := by
    rw [← hw]; ring
  have e2 : h' * G = 4 * (h' * (E + κ)) + 2 * h' + 2 * (N * (u + 1) * h') * γ := by rw [hG]; ring
  have e3A : γ ≤ (N * (u + 1) * h') * γ := le_mul_of_one_le_left hValueNonneg_24 hNu
  have e4 : (1 + 1 / (4 * d)) * (h' * (E + κ)) ≤ 2 * (h' * (E + κ)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have e5 : 0 ≤ 1 / (4 * d) * (h' * G) := by
    have : 0 ≤ h' * G := by positivity
    positivity
  have e6 : G * ((d - 1 / 4) * h') ≤ G * X := mul_le_mul_of_nonneg_left hX hG0Aux
  rw [e1]
  nlinarith [e2, e3A, e4, e5, e6, hLe_64]
/-- 由多项式不等式推出ArithRothCond_25。 -/
theorem hNHd : ArithRothCond_25 := by
  intro N q d t u h' x J hN hd hJA hh _ hx j hj1 _
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hP : (0 : ℝ) < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have listHeightLog : 0 < h' := by nlinarith
  have hNu : 1 ≤ (N : ℝ) * ((u : ℝ) + 1) * h' := by nlinarith
  have hK : ((u : ℝ) + 1) * N ≤ kappa22 N q d t u := by exact_mod_cast addBound_328 N q d t u
  have hKpAux : (0 : ℝ) < kappa22 N q d t u := by nlinarith
  have hLe_64 : 1 / (kappa22 N q d t u : ℝ) ≤ h' := by
    rw [div_le_iff₀ hKpAux]; nlinarith [mul_le_mul_of_nonneg_left hK listHeightLog.le]
  have hxJ : ((d : ℝ) - 1 / 4) * h' ≤ x / J := by rw [le_div_iff₀ hJA]; exact hx
  have hMulEqJ : (kappa18 N q d t u (j + 2) : ℝ) =
      kappa18 N q d t u (j + 1) + kappa16 N q d t + ((d : ℝ) - 1) * arithmeticRoth_6 N q d t u (j + 1) := by
    rw [addEq_371]; push_cast [Nat.cast_sub hd]; ring
  have hOneLeMul_4 : (arithmeticRoth_6 N q d t u (j + 1) : ℝ) =
      4 * ((kappa18 N q d t u (j + 1) : ℝ) + kappa16 N q d t) + 2 + kappa17 N q d t u := by
    rw [addEq_486]; push_cast; ring
  rw [addEq_420 N q d t u hd] at hOneLeMul_4
  refine ⟨?_, ?_⟩
  · rw [addEq_602]
    exact add_nonneg (addBound_246 _ _ _ _ _ _) (mul_nonneg (mul_nonneg (by positivity) listHeightLog.le) (Nat.cast_nonneg _))
  · rw [addEq_602, hMulEqJ]
    exact addLeMul_14 hd' (addBound_246 _ _ _ _ _ _) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (hOneLeMul_4.trans (by ring)) hNu hLe_64 listHeightLog hxJ
end Arithmetic.Roth.Subspace
end
end

/- P.M02023 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 分情形证明Height.mulHeight的上界。 -/
theorem heightMulHeight {N : ℕ} {F : Type} [Field F] [NumberField F]
    (ξ : Fin N → F) (j₁ : Fin N) (h₁ : ξ j₁ ≠ 0) :
    Height.mulHeight ξ ≤
      ∏ j ∈ Finset.univ.erase j₁, Height.mulHeight (![ξ j₁, ξ j] : Fin 2 → F) := by
  have hc : (ξ j₁)⁻¹ ≠ 0 := inv_ne_zero h₁
  let x : {j : Fin N // j ≠ j₁} → Fin 2 → F := fun a => ![1, (ξ j₁)⁻¹ * ξ a]
  have hx : ∀ a, x a ≠ 0 := fun a h => one_ne_zero (congrFun h 0)
  let f : Fin N → {j : Fin N // j ≠ j₁} → Fin 2 := fun i a => if (a : Fin N) = i then 1 else 0
  have hy : (ξ j₁)⁻¹ • ξ = (fun I : {j : Fin N // j ≠ j₁} → Fin 2 => ∏ a, x a (I a)) ∘ f := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, f, x]
    by_cases hi : i = j₁
    · subst hi
      rw [Finset.prod_eq_one]
      · exact inv_mul_cancel₀ h₁
      · intro a _
        simp [a.2]
    · rw [Finset.prod_eq_single (⟨i, hi⟩ : {j : Fin N // j ≠ j₁})]
      · simp
      · intro a _ ha
        have hai : (a : Fin N) ≠ i := fun h => ha (Subtype.ext h)
        simp [hai]
      · intro h
        exact absurd (Finset.mem_univ _) h
  calc Height.mulHeight ξ = Height.mulHeight ((ξ j₁)⁻¹ • ξ) :=
        (Height.mulHeight_smul_eq_mulHeight ξ hc).symm
    _ ≤ Height.mulHeight (fun I : {j : Fin N // j ≠ j₁} → Fin 2 => ∏ a, x a (I a)) := by
        rw [hy]
        exact Height.mulHeight_comp_le _ _
    _ = ∏ a, Height.mulHeight (x a) := Height.mulHeight_fun_prod_eq hx
    _ = ∏ a : {j : Fin N // j ≠ j₁}, Height.mulHeight (![ξ j₁, ξ a] : Fin 2 → F) := by
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [← Height.mulHeight_smul_eq_mulHeight (![ξ j₁, ξ a] : Fin 2 → F) hc]
        congr 1
        funext k
        fin_cases k <;> simp [x, h₁]
    _ = ∏ j ∈ Finset.univ.erase j₁, Height.mulHeight (![ξ j₁, ξ j] : Fin 2 → F) :=
        (Finset.prod_subtype (Finset.univ.erase j₁) (fun j => by simp)
          (fun j => Height.mulHeight (![ξ j₁, ξ j] : Fin 2 → F))).symm
/-- 由整数约束推出该结论。 -/
theorem neIffHcard : NumFieldAffineHeightCond_3 := by
  intro N F _ _ hN ξ hξ
  obtain ⟨j₁, h₁⟩ := Function.ne_iff.mp hξ
  have hcard : (Finset.univ.erase j₁).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hNeA : (Finset.univ.erase j₁).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨j₂, hj₂, hmax⟩ := (Finset.univ.erase j₁).exists_max_image
    (fun j => affHt (![ξ j₁, ξ j] : Fin 2 → F)) hNeA
  refine ⟨j₁, j₂, (Finset.ne_of_mem_erase hj₂).symm, h₁, ?_⟩
  have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  have hrel : ∀ {m : ℕ} (x : Fin m → F), x ≠ 0 → relativeLogHeight x = Height.mulHeight x := by
    intro m x hx
    rw [NumberField.mulHeight_eq hx]
    rfl
  have pair27 : ∀ j, (![ξ j₁, ξ j] : Fin 2 → F) ≠ 0 := fun j h => h₁ (by simpa using congrFun h 0)
  have diffExp : ∑ j ∈ Finset.univ.erase j₁, Real.log (relativeLogHeight (![ξ j₁, ξ j] : Fin 2 → F)) =
      Real.log (∏ j ∈ Finset.univ.erase j₁, Height.mulHeight (![ξ j₁, ξ j] : Fin 2 → F)) := by
    rw [Real.log_prod (fun j _ => Height.mulHeight_ne_zero _)]
    exact Finset.sum_congr rfl fun j _ => by rw [hrel _ (pair27 j)]
  have hsum : affHt ξ ≤ ∑ j ∈ Finset.univ.erase j₁, affHt (![ξ j₁, ξ j] : Fin 2 → F) := by
    unfold affHt
    rw [← Finset.sum_div, diffExp, hrel ξ hξ]
    exact (div_le_div_iff_of_pos_right hd).2
      (Real.log_le_log (Height.mulHeight_pos _) (heightMulHeight ξ j₁ h₁))
  calc affHt ξ ≤ ∑ j ∈ Finset.univ.erase j₁, affHt (![ξ j₁, ξ j] : Fin 2 → F) := hsum
    _ ≤ (Finset.univ.erase j₁).card • affHt (![ξ j₁, ξ j₂] : Fin 2 → F) :=
        Finset.sum_le_card_nsmul _ _ _ hmax
    _ = ((N : ℝ) - 1) * affHt (![ξ j₁, ξ j₂] : Fin 2 → F) := by
        rw [nsmul_eq_mul, hcard, Nat.cast_sub (by omega), Nat.cast_one]
end Arithmetic.Roth.Subspace
end
end

/- P.M04364 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open Matrix Module
/-- 用外延性验证和式恒等式。 -/
theorem succAboveEq {m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    inrCarrier (N := m + 1) j i = j.succAbove i := by
  ext
  simp only [inrCarrier, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc]
  split_ifs <;> simp_all
/-- 用外延性验证和式恒等式。 -/
theorem subgroupAux_78 {R : Type} [CommRing R] {m : ℕ} (y : Fin m → Fin (m + 1) → R)
    (v : Fin (m + 1) → R) :
    ∑ j, sg22 (N := m + 1) y j * v j =
      (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → R)).det := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → R)).submatrix Fin.succ j.succAbove
      = Matrix.of fun b i => y b (inrCarrier (N := m + 1) j i) := by
    ext b i
    simp [succAboveEq]
  rw [h]
  simp only [sg22, Matrix.of_apply, Fin.cons_zero]
  exact mul_right_comm _ _ _
/-- 逐点验证和式为零。 -/
theorem subgroupAux_71 {R : Type} [CommRing R] {m : ℕ} (y : Fin m → Fin (m + 1) → R)
    (b : Fin m) : sg22 (N := m + 1) y ⬝ᵥ y b = 0 := by
  rw [dotProduct, subgroupAux_78]
  refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero b).symm ?_
  funext k
  simp
/-- 用反证法证明和式非零。 -/
theorem subgroupAux_81 {F : Type} [Field F] {m : ℕ} (y : Fin m → Fin (m + 1) → F)
    (hy : LinearIndependent F y) : sg22 (N := m + 1) y ≠ 0 := by
  have hlt : finrank F (Submodule.span F (Set.range y)) < finrank F (Fin (m + 1) → F) := by
    rw [finrank_span_eq_card hy, Module.finrank_fin_fun]
    simp
  obtain ⟨v, hvAux⟩ : ∃ v, v ∉ Submodule.span F (Set.range y) := by
    by_contra h
    push Not at h
    have htop : Submodule.span F (Set.range y) = ⊤ := eq_top_iff.2 fun v _ => h v
    rw [htop, finrank_top] at hlt
    exact lt_irrefl _ hlt
  have hli : LinearIndependent F (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F) :=
    linearIndependent_finCons.2 ⟨hy, hvAux⟩
  have hunit : IsUnit (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F)) :=
    Matrix.linearIndependent_row_iff_isUnit.1 hli
  have hdetAux : (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
  intro h0
  apply hdetAux
  rw [← subgroupAux_78, h0]
  simp
/-- 逐点验证该结论。 -/
theorem matrixMulVecLin : LinearIndependentSubgroupCond := by
  intro N F _ hN y hy ξ hξ hGt_13
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let L := (Matrix.of y : Matrix (Fin m) (Fin (m + 1)) F).mulVecLin
  have hrank : finrank F (LinearMap.range L) = m := by
    have h := Matrix.rank_eq_finrank_span_row (Matrix.of y : Matrix (Fin m) (Fin (m + 1)) F)
    unfold Matrix.rank at h
    rw [h]
    exact (finrank_span_eq_card hy).trans (Fintype.card_fin m)
  have hkerAux : finrank F (LinearMap.ker L) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [hrank, Module.finrank_fin_fun] at h
    omega
  have hmem : ∀ v : Fin (m + 1) → F, (∀ b, v ⬝ᵥ y b = 0) → v ∈ LinearMap.ker L := by
    intro v hvAux
    rw [LinearMap.mem_ker]
    funext b
    change y b ⬝ᵥ v = 0
    rw [dotProduct_comm]
    exact hvAux b
  have hPowEqDivPow := hmem ξ hGt_13
  have hxk := hmem (sg22 (N := m + 1) y) (subgroupAux_71 y)
  have hNeA : (⟨ξ, hPowEqDivPow⟩ : LinearMap.ker L) ≠ 0 := fun h => hξ (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hNeA).1 hkerAux ⟨_, hxk⟩
  have hc' : c • ξ = sg22 (N := m + 1) y := congrArg Subtype.val hc
  refine ⟨c, ?_, fun j => ?_⟩
  · rintro rfl
    apply subgroupAux_81 y hy
    rw [← hc', zero_smul]
  · rw [← hc']
    simp
end Arithmetic.Roth.Subspace
end
end

/- P.M17975 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
/-- 清分母后证明乘积的上界。 -/
theorem addLeX_2 {N q d t : ℕ} {S E restrictDegreeAux_2 submodCompletionLen x J : ℝ} (hN : 2 ≤ N) (hd : 1 ≤ d) (hJA : 0 < J)
    (hvol : S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)))
    (hψ : ((d : ℝ) * (2 * kappa11 N q d t * kappa13 N q d t + kappa11 N q d t) - kappa9 N q t * S - d * N * kappa8 N q - d) * J ≤ restrictDegreeAux_2)
    (hu : kappa9 N q t * E - kappa9 N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * kappa8 N q * J ≤ submodCompletionLen)
    (hx : restrictDegreeAux_2 + submodCompletionLen ≤ x) :
    ((d : ℝ) * (2 * kappa11 N q d t * kappa13 N q d t + kappa11 N q d t + 1) + 1) * J ≤ x := by
  have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hl : (kappa9 N q t : ℝ) = 16 * N * kappa8 N q * ((t : ℝ) + 1) := by
    simp only [kappa9]; push_cast; ring
  have hEquivEq : (1 : ℝ) ≤ kappa8 N q := by
    have : 0 < kappa8 N q := by unfold kappa8; positivity
    exact_mod_cast this
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (kappa9 N q t : ℝ) * (S * J + d * J / ((t : ℝ) + 1)) ≤ kappa9 N q t * E :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : (kappa9 N q t : ℝ) * (d * J / ((t : ℝ) + 1)) = 16 * N * kappa8 N q * d * J := by
    rw [hl]; field_simp
  have h3 : (kappa9 N q t : ℝ) * d * J / (4 * ((t : ℝ) + 1)) = 4 * N * kappa8 N q * d * J := by
    rw [hl]; field_simp; ring
  have hNsImpl : (2 : ℝ) ≤ N * kappa8 N q := by nlinarith
  have h4 : 2 * ((d : ℝ) * J) ≤ (N * kappa8 N q) * ((d : ℝ) * J) :=
    mul_le_mul_of_nonneg_right hNsImpl (by positivity)
  have h5 : J ≤ (d : ℝ) * J := by nlinarith
  nlinarith [h1, h2, h3, h4, h5]
/-- 由多项式不等式推出ArithRothCond_28。 -/
theorem unfoldAux_6 : ArithRothCond_28 := by
  intro N q d t u S E restrictDegreeAux_2 submodCompletionLen x J hN hd hJA hvol hψ hu hx
  have hkeyAux := addLeX_2 hN hd hJA hvol hψ hu hx
  have hT : (1 : ℝ) ≤ kappa12 N q d t := by
    have : 0 < kappa12 N q d t := by unfold kappa12; positivity
    exact_mod_cast this
  have hK : (1 : ℝ) ≤ kappa22 N q d t u := by
    have : 0 < kappa22 N q d t u := by unfold kappa22; positivity
    exact_mod_cast this
  have hxJ : (d : ℝ) * (2 * kappa11 N q d t * kappa13 N q d t + kappa11 N q d t + 1) + 1 ≤ x / J := by
    rw [le_div_iff₀ hJA]; exact hkeyAux
  have hk1Aux : 1 / (kappa22 N q d t u : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hK
  have hm := mul_le_mul_of_nonneg_left hxJ (by linarith : (0 : ℝ) ≤ kappa12 N q d t)
  refine ⟨by simp only [arithmeticRoth_5]; positivity, ?_⟩
  simp only [arithmeticRoth_5, arithmeticRoth_6]
  nlinarith [hm, hk1Aux, hT]
end Arithmetic.Roth.Subspace
end
end

/- P.M80792 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 由多项式不等式推出kappa32的上界。 -/
theorem unfoldLe_8 (d : ℕ) : kappa32 d ≤ kappa3 d := by
  unfold kappa32 kappa3
  nlinarith
/-- 由线性关系推出该结论。 -/
theorem numberFieldEqInfinitePlace : NumFieldFinrankCond_73 := by
  intro d F _ _ hd x
  obtain ⟨a, ha, aevalAux_80⟩ := minpolyNatDegree d F hd
    (fun w => w.embedding x) (fun w hw => by
      rw [← InfinitePlace.embedding_of_isReal_apply hw, Complex.ofReal_im])
  refine ⟨⟨a, ha⟩, fun w => ?_⟩
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have diffExp : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have := Real.log_nonneg hD
    linarith
  have hC : (kappa32 d : ℝ) ≤ kappa3 d := by exact_mod_cast unfoldLe_8 d
  calc w (x - ((⟨a, ha⟩ : 𝓞 F) : F))
      = ‖w.embedding x - w.embedding a‖ := by
        rw [← InfinitePlace.norm_embedding_eq, map_sub]
    _ ≤ Real.exp (kappa32 d * (1 + Real.log |(discr F : ℝ)|)) := aevalAux_80 w
    _ ≤ Real.exp (logDiscr_4 F d) := by
        rw [Real.exp_le_exp, logDiscr_4]
        exact mul_le_mul_of_nonneg_right hC diffExp
end Arithmetic.Roth.Subspace
end
end

/- P.M42606 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
namespace Arithmetic.Roth.Subspace
/-- 由N₁推出PrimeCharPCond_104。 -/
theorem fac5 : PrimeCharPCond_104 := fun S N₁ =>
  ⟨Arithmetic.E.MonicCond.inlAux_14 S N₁, Arithmetic.E.LamStmt.monicCondLePow S N₁, Arithmetic.E.MonicCond.WinWt.algebraicClosureCharP S N₁⟩
/-- 由monotoneDep_4推出PrimeCharPCond_95。 -/
theorem monotoneDepFactorial : PrimeCharPCond_95 := monotoneDep_4 fac5 mvPolyCoeff_12 depSubfield_5 wittVectorConstantCoeff_6 sumMemUnfold
end Arithmetic.Roth.Subspace
end

/- P.M94946 -/
/- 在维特向量坐标中重命名变量，控制代入二元多项式后的次数与子模归属。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial Arithmetic BinaryAevalXLeftTheory
/-- 由线性关系推出乘积的上界。 -/
private theorem arithmeticRothBound {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * arithmeticRoth_15 N q d t ≤ kappa22 N q d t u ∧
    d * (kappa12 N q d t + arithmeticRoth_15 N q d t) ≤ kappa22 N q d t u ∧
    d * (kappa12 N q d t + kappa14 N q d t + arithmeticRoth_15 N q d t) + d * arithmeticRoth_69 N (kappa10 N q t) (kappa14 N q d t) +
      d * kappa16 N q d t ≤ arithmeticRoth_22 N q d t u ∧
    d * ((N + 1) * kappa16 N q d t) + d * (kappa12 N q d t + kappa16 N q d t) ≤ arithmeticRoth_22 N q d t u ∧
    kappa16 N q d t ≤ kappa22 N q d t u ∧ kappa5 N t ≤ kappa22 N q d t u ∧ 1 ≤ kappa22 N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + kappa10 N q t + kappa5 N t + kappa11 N q d t + kappa12 N q d t + kappa13 N q d t + kappa15 N q t +
    kappa14 N q d t + kappa16 N q d t + kappa17 N q d t u + kappa18 N q d t u (d + 1) + kappa19 N q d t u (d + 1) +
    kappa21 N q d t + kappa20 N q t + 10 := ⟨_, rfl⟩
  have hk : kappa22 N q d t u = S ^ 8 := by rw [hS]; rfl
  have hkkImpl : arithmeticRoth_22 N q d t u = S ^ 8 / 2 := by rw [← hk]; rfl
  have hPowEqLeTrans_10 : 10 ≤ S := by omega
  have hNS : N ≤ S := by omega
  have hdSImpl : d ≤ S := by omega
  have hTS : kappa12 N q d t ≤ S := by omega
  have hDS : kappa14 N q d t ≤ S := by omega
  have hIntermediateFieldEqTop_4 : kappa16 N q d t ≤ S := by omega
  have hmSImpl : kappa10 N q t ≤ S := by omega
  have hrS : kappa5 N t ≤ S := by omega
  have hA1 : 1 ≤ kappa11 N q d t := by unfold kappa11; omega
  have hc2Aux : kappa12 N q d t * (kappa13 N q d t + 1) ≤ kappa17 N q d t u := by
    unfold kappa17
    have h1 : kappa12 N q d t * (kappa13 N q d t + 1) ≤
        2 * kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) + kappa12 N q d t +
          2 * kappa16 N q d t * N := by
      have h1a : kappa13 N q d t ≤ 2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t := by
        have : kappa13 N q d t ≤ kappa11 N q d t * kappa13 N q d t := Nat.le_mul_of_pos_left _ hA1
        rw [mul_assoc]
        omega
      have h1b : kappa12 N q d t * (kappa13 N q d t + 1) ≤
          kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) + kappa12 N q d t := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h1a) _
      have lamAux_88 : kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) ≤
          2 * kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) := by
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      omega
    have h2 : 1 ≤ d * N * (u + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_left _ h2
  have hbase : kappa12 N q d t * (kappa13 N q d t + 1) + kappa14 N q d t + kappa15 N q t + kappa20 N q t + 4 ≤ S := by omega
  have hValuedStrictBound : arithmeticRoth_15 N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have hbdAux : arithmeticRoth_69 N (kappa10 N q t) (kappa14 N q d t) ≤ 4 * S * (S + 1) * (S + S + 1) := by
    have e : kappa2 (kappa10 N q t) (kappa14 N q d t) = kappa16 N q d t := rfl
    unfold arithmeticRoth_69
    rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hNS) (by omega)) (by omega)
  have hPowEqPowSucc_8 : 10 * S ^ 4 ≤ S ^ 5 := by rw [pow_succ' S 4]; exact Nat.mul_le_mul_right _ hPowEqLeTrans_10
  have hPowEqPowSucc_9 : 10 * S ^ 3 ≤ S ^ 4 := by rw [pow_succ' S 3]; exact Nat.mul_le_mul_right _ hPowEqLeTrans_10
  have hPowEqPowSucc_3 : 10 * S ^ 2 ≤ S ^ 3 := by rw [pow_succ' S 2]; exact Nat.mul_le_mul_right _ hPowEqLeTrans_10
  have hPowEqBy_108 : 1000 * S ^ 5 ≤ S ^ 8 := by
    have h3 : 1000 ≤ S ^ 3 := by simpa using Nat.pow_le_pow_left hPowEqLeTrans_10 3
    calc 1000 * S ^ 5 ≤ S ^ 3 * S ^ 5 := Nat.mul_le_mul_right _ h3
      _ = S ^ 8 := by ring
  have frameAux_11 : S ≤ S ^ 8 := Nat.le_self_pow (by norm_num) S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk]
    calc d * arithmeticRoth_15 N q d t ≤ S * S ^ 4 := Nat.mul_le_mul hdSImpl hValuedStrictBound
      _ = S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [hPowEqPowSucc_8, hPowEqPowSucc_9, hPowEqPowSucc_3, hPowEqBy_108, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]
    calc d * (kappa12 N q d t + arithmeticRoth_15 N q d t) ≤ S * (S + S ^ 4) := Nat.mul_le_mul hdSImpl (by omega)
      _ = S ^ 2 + S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [hPowEqPowSucc_8, hPowEqPowSucc_9, hPowEqPowSucc_3, hPowEqBy_108, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hkkImpl, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * (kappa12 N q d t + kappa14 N q d t + arithmeticRoth_15 N q d t) ≤ S * (S + S + S ^ 4) :=
      Nat.mul_le_mul hdSImpl (by omega)
    have h2 : d * arithmeticRoth_69 N (kappa10 N q t) (kappa14 N q d t) ≤ S * (4 * S * (S + 1) * (S + S + 1)) :=
      Nat.mul_le_mul hdSImpl hbdAux
    have h3 : d * kappa16 N q d t ≤ S * S := Nat.mul_le_mul hdSImpl hIntermediateFieldEqTop_4
    have e : (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 =
        2 * S ^ 5 + 16 * S ^ 4 + 24 * S ^ 3 + 14 * S ^ 2 := by ring
    calc _ ≤ (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 :=
          Nat.mul_le_mul_right 2 (add_le_add (add_le_add h1 h2) h3)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [hPowEqPowSucc_8, hPowEqPowSucc_9, hPowEqPowSucc_3, hPowEqBy_108, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hkkImpl, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * ((N + 1) * kappa16 N q d t) ≤ S * ((S + 1) * S) :=
      Nat.mul_le_mul hdSImpl (Nat.mul_le_mul (by omega) hIntermediateFieldEqTop_4)
    have h2 : d * (kappa12 N q d t + kappa16 N q d t) ≤ S * (S + S) := Nat.mul_le_mul hdSImpl (by omega)
    have e : (S * ((S + 1) * S) + S * (S + S)) * 2 = 2 * S ^ 3 + 6 * S ^ 2 := by ring
    calc _ ≤ (S * ((S + 1) * S) + S * (S + S)) * 2 := Nat.mul_le_mul_right 2 (add_le_add h1 h2)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [hPowEqPowSucc_8, hPowEqPowSucc_9, hPowEqPowSucc_3, hPowEqBy_108, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]; exact hIntermediateFieldEqTop_4.trans frameAux_11
  · rw [hk]; exact hrS.trans frameAux_11
  · rw [hk]; exact (by omega : 1 ≤ S).trans frameAux_11
section depAux_153
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]
/-- 改写后证明grpOver恒等式。 -/
private theorem grpOverEq_5 {K : Type} [Field K] {κ : Type} (dep : κ → ℕ) (c : K) : grpOver p dep K (C c) = C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
/-- 用外延性验证map恒等式。 -/
private theorem renameGtMvPoly {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : InrCarrierCarrier N q d (kappa5 N t) => (l, i)) (mvPolyAux_134 (N := N) (q := q) (d := d) (r₁ := kappa5 N t) R j)) =
      mvPolyAux_38 K (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j := by
  rw [mvPolyAux_134, mvPolyAux_38, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one, AlgHom.map_det,
    RingHom.map_det]
  congr 2
  ext b i'
  simp
/-- 化简后证明属于sm15。 -/
private theorem grpOverMemSubmod_4 (hbrAux : PrimeWittVectorCond_10) (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (hk : 1 ≤ kappa22 N q d t u) :
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (C (M₀ : ResGeo.PFC p) * mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁ -
            X (InrCarrierCarrier.g, i) * X (InrCarrierCarrier.a, i)) ∈ sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
              (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) ∧
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (C (M₀ : ResGeo.PFC p) * (mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂ +
            C (jjImpl : ResGeo.PFC p) * mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁) - X (InrCarrierCarrier.g, i) * X (InrCarrierCarrier.comapE, i)) ∈ sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
              (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) := by
  have key := fun x => hbrAux N q d t u p R σ B finIdx15 M M₀ jjImpl j₁ j₂ x i hk
  constructor
  · convert key (.inr (.inr (.inr (.inr 1)))) using 2
    simp [mvPolyAux_40, mvPolyAux_65, renameGtMvPoly]
  · convert key (.inr (.inr (.inr (.inr 2)))) using 2
    simp [mvPolyAux_40, mvPolyAux_65, renameGtMvPoly]
end depAux_153
section depAux_155
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]
/-- 逐点验证属于sm15。 -/
private theorem grpOverGtSubfield (hN : 2 ≤ N) (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (hr1 : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (C (M₀ : (ResGeo.PFC p)) * mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁ - X (InrCarrierCarrier.g, i) * X (InrCarrierCarrier.a, i)) ∈ sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)))
    (hr2Aux : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (C (M₀ : (ResGeo.PFC p)) * (mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂ + C (jjImpl : (ResGeo.PFC p)) * mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁) -
        X (InrCarrierCarrier.g, i) * X (InrCarrierCarrier.comapE, i)) ∈ sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)))
    (h : MvPolynomial (Fin 2) (ResGeo.PFC p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) ^ δ *
            aeval ![grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.a, i)), grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.comapE, i))] (mvPolyAux_46 (jjImpl : (ResGeo.PFC p)) h) -
      C (M₀ : (ResGeo.PFC p)) ^ δ * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (aeval ![mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁, mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂] h) ∈
      sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) * smDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) 1 (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, grpOverEq_5] at hr1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, grpOverEq_5, grpOverEq_5] at hr2Aux
  have evalIdentity : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (aeval ![mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁, mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂] h) =
      aeval ![grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁), grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) ((![mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁, mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂] : Fin 2 → MvPolynomial _ (ResGeo.PFC p)) j)) =
        ![grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁), grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂)] := by
      funext j
      fin_cases j <;> rfl
    rw [e]
  rw [aevalEq_84, evalIdentity, ← aevalEqAlgebraMap_3 hh, ← aevalEqAlgebraMap_3 hh]
  have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
    have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
    linarith
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hX1 : ∀ l, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X l) ∈ smDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) 1 1 := fun l => depMembership_4 (p := p) (K := (ResGeo.PFC p)) (kappa10 N q t) l
  refine xMemDep _ (aevalMemDep_2 (b := 0) (c := (N : ℝ) + 1) _ _ _ (by positivity) ?_ ?_ ?_ h
    hh.totalDegree_le) (by simp)
  · intro j
    fin_cases j
    · refine xMemDep_2 _ le_rfl ?_
      show grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.a, i)) -
        C (M₀ : (ResGeo.PFC p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁) ∈ _
      have e : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.a, i)) -
          C (M₀ : (ResGeo.PFC p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁) =
          -(C (M₀ : (ResGeo.PFC p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁) - grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.a, i))) := by
        ring
      rw [e]
      exact neg_mem hr1
    · refine xMemDep_2 _ le_rfl ?_
      show grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) * (grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.comapE, i)) -
          algebraMap (ResGeo.PFC p) _ (jjImpl : (ResGeo.PFC p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.a, i))) -
        C (M₀ : (ResGeo.PFC p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂) ∈ _
      have e : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) * (grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.comapE, i)) -
          algebraMap (ResGeo.PFC p) _ (jjImpl : (ResGeo.PFC p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.a, i))) -
          C (M₀ : (ResGeo.PFC p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂) =
          -(C (M₀ : (ResGeo.PFC p)) * (grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂) + C (jjImpl : (ResGeo.PFC p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁)) -
            grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.comapE, i))) +
          (jjImpl : (ResGeo.PFC p)) • (C (M₀ : (ResGeo.PFC p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁) -
            grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.a, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem hr2Aux) (Submodule.smul_mem _ _ hr1)
  · intro j
    fin_cases j
    · show grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.a, i)) ∈ _
      exact qMemDep2 (mulDep (hX1 _) (hX1 _)) (by linarith)
    · show grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) * (grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.comapE, i)) -
          algebraMap (ResGeo.PFC p) _ (jjImpl : (ResGeo.PFC p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.a, i))) ∈ _
      rw [← Algebra.smul_def]
      exact qMemDep2 (mulDep (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _)))) (by linarith)
  · intro j
    fin_cases j
    · show C (M₀ : (ResGeo.PFC p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁) ∈ _
      exact qMemDep2 (mulDep (depMembership_5 le_rfl _) (grpOverMemSubmodDep_4 (kappa10 N q t) N _ j₁)) (by linarith)
    · show C (M₀ : (ResGeo.PFC p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂) ∈ _
      exact qMemDep2 (mulDep (depMembership_5 le_rfl _) (grpOverMemSubmodDep_4 (kappa10 N q t) N _ j₂)) (by linarith)
end depAux_155
/-- 由depIffSupp3.2推出属于smDep3。 -/
private theorem qMemDep_4 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}
    {x y : ℝ} {Q : psIdl K dep} (hQ : Q ∈ smDep3 p dep K ω x) (h : y ≤ x) : Q ∈ smDep3 p dep K ω y :=
  depIffSupp3.2 fun a ha => h.trans (depIffSupp3.1 hQ a ha)
/-- 改写后证明属于submodAux_130。 -/
private theorem qMemSubmod_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ} {x y : ℝ}
    {Q : psIdl K fun _ : Fin (N + 1) => m + 1} (hQ : Q ∈ submodAux_130 p K m N x) (h : y ≤ x) : Q ∈ submodAux_130 p K m N y := by
  rw [submodAux_130, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => h.trans (hQ ha)
/-- 改写后证明系数非零。 -/
private theorem detNeZero_30 {p : ℕ} [Fact p.Prime] {N q d : ℕ} {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (i : Fin d)
    (f : Fin q) (h : (σ i (B f).det).coeff 0 ≠ 0) : (matrixWittVector p N q d σ B i f).det.coeff 0 ≠ 0 := by
  have hu : IsUnit (σ i (B f).det) := WittVector.isUnit_of_coeff_zero_ne_zero _ h
  have e1 : ((B f).map (σ i)).det = σ i (B f).det := (RingHom.map_det (σ i) (B f)).symm
  rw [matrixWittVector, Matrix.det_nonsing_inv, e1, ← hu.unit_spec, Ring.inverse_unit]
  intro h0
  have e2 := congrArg (fun w : WittVector p (ResGeo.PFC p) => w.coeff 0) (Units.mul_inv hu.unit)
  simp only [WittVector.mul_coeff_zero, h0, mul_zero, WittVector.one_coeff_zero] at e2
  exact zero_ne_one e2
/-- 改写后证明求值恒等式。 -/
private theorem grpOverEqAeval_2 {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {K : Type} [Field K]
    (f : Fin 2 → MvPolynomial ι K) (h : MvPolynomial (Fin 2) K) :
    grpOver p dep K (aeval f h) = aeval (fun j => grpOver p dep K (f j)) h := by
  rw [← AlgHom.comp_apply, comp_aeval]
set_option maxHeartbeats 1500000 in
/-- 逐点验证属于submodSubfield_14。 -/
private theorem subfieldMemSubmodSubfield {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R] (hN : 2 ≤ N)
    (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q)
    (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) (integerAux_17 : PrimeWittVectorCond_10)
    (hk1Aux : 1 ≤ kappa22 N q d t u) (h : Fin d → MvPolynomial (Fin 2) (ResGeo.PFC p)) (δ : Fin d → ℕ)
    (hhom : ∀ i, (h i).IsHomogeneous (δ i)) (hle : ∀ i, δ i ≤ kappa16 N q d t) {δ₁ : ℝ}
    (hkeyAux : ∏ i, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.maxLeRange, i)) ^ kappa12 N q d t * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (aeval ![mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁, mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂] (h i)) ∈
      (submodSubfield_14 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u) (mvPolyAux_40 N q d t R B finIdx15 M M₀ jjImpl j₁ j₂)
          (inlInr_10 N q d t c h') (arithmeticRoth_5 N q d t u h') (arithmeticRoth_6 N q d t u) 1 ⊔ sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))) * smDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) 1 δ₁) :
    subfieldAux_40 p N q d t * subfieldAux_60 p N q d t (fun i => mvPolyAux_46 (jjImpl : (ResGeo.PFC p)) (h i)) ∈
      (submodSubfield_14 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u) (mvPolyAux_40 N q d t R B finIdx15 M M₀ jjImpl j₁ j₂)
          (inlInr_10 N q d t c h') (arithmeticRoth_5 N q d t u h') (arithmeticRoth_6 N q d t u) 1 ⊔ sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))) * smDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) 1
        (max (δ₁ + d * kappa16 N q d t) (0 + d * ((N + 1) * kappa16 N q d t) + d * (kappa12 N q d t + kappa16 N q d t))) := by
  classical
  have pair27 := fun i => grpOverMemSubmod_4 integerAux_17 σ B finIdx15 M M₀ jjImpl j₁ j₂ i hk1Aux
  have hX1 : ∀ l, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X l) ∈ smDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) 1 1 := fun l => depMembership_4 (p := p) (K := (ResGeo.PFC p)) (kappa10 N q t) l
  have hValueNonneg_22 : (0 : ℝ) ≤ kappa16 N q d t := Nat.cast_nonneg _
  have hT0Aux : (0 : ℝ) ≤ kappa12 N q d t := Nat.cast_nonneg _
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hMulBound_30 : ∀ i, (δ i : ℝ) ≤ kappa16 N q d t := fun i => by exact_mod_cast hle i
  have mvP12 : subfieldAux_40 p N q d t = ∏ i, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.maxLeRange, i)) ^ kappa12 N q d t * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) ^ kappa16 N q d t := by
    simp only [subfieldAux_40, map_prod, map_mul, map_pow]
  have ePImpl : subfieldAux_60 p N q d t (fun i => mvPolyAux_46 (jjImpl : (ResGeo.PFC p)) (h i)) =
      ∏ i, aeval (fun j => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) ((![X (InrCarrierCarrier.a, i), X (InrCarrierCarrier.comapE, i)] : Fin 2 → MvPolynomial _ (ResGeo.PFC p)) j))
        (mvPolyAux_46 (jjImpl : (ResGeo.PFC p)) (h i)) := by
    simp only [subfieldAux_60, map_prod, grpOverEqAeval_2]
  have eA : ∀ i, (fun j => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) ((![X (InrCarrierCarrier.a, i), X (InrCarrierCarrier.comapE, i)] : Fin 2 → MvPolynomial _ (ResGeo.PFC p)) j)) =
      ![grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.a, i)), grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.comapE, i))] := by
    intro i; funext j; fin_cases j <;> rfl
  simp only [eA] at ePImpl
  rw [mvP12, ePImpl, ← Finset.prod_mul_distrib]
  have eT : ∀ i, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.maxLeRange, i)) ^ kappa12 N q d t * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) ^ kappa16 N q d t *
      aeval ![grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.a, i)), grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.comapE, i))] (mvPolyAux_46 (jjImpl : (ResGeo.PFC p)) (h i)) =
      (grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.maxLeRange, i)) ^ kappa12 N q d t * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) ^ (kappa16 N q d t - δ i)) *
      (grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) ^ δ i *
        aeval ![grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.a, i)), grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.comapE, i))] (mvPolyAux_46 (jjImpl : (ResGeo.PFC p)) (h i))) := by
    intro i
    have e : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) ^ kappa16 N q d t =
        grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) ^ (kappa16 N q d t - δ i) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) ^ δ i := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [e]; ring
  rw [Finset.prod_congr rfl fun i _ => eT i, Finset.prod_mul_distrib]
  set α : Fin d → psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1 := fun i => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) ^ δ i *
    aeval ![grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.a, i)), grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.comapE, i))] (mvPolyAux_46 (jjImpl : (ResGeo.PFC p)) (h i)) with hα
  set β : Fin d → psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1 := fun i => C (M₀ : (ResGeo.PFC p)) ^ δ i *
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (aeval ![mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁, mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂] (h i)) with hβ
  set colEqMemValSubring : Fin d → psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1 := fun i => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.maxLeRange, i)) ^ kappa12 N q d t *
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) ^ (kappa16 N q d t - δ i) with hP1
  have hMvPolyEq_22 : ∀ i, α i ∈ smDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) 1 (((N : ℝ) + 1) * kappa16 N q d t) := by
    intro i
    have h1 := aevalMemDep (p := p) (ω := 1) ![grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.a, i)), grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.comapE, i))]
      zero_le_one (fun j => by fin_cases j <;> exact hX1 _) (mvPolyAux_46 (jjImpl : (ResGeo.PFC p)) (h i))
      (mvPolyIsHomog_5 _ (hhom i)).totalDegree_le
    refine qMemDep2 (mulDep (grpOverMemSubmodDep_5 (kappa10 N q t) _ (δ i)) h1) ?_
    nlinarith [hMulBound_30 i, Nat.cast_nonneg (α := ℝ) (δ i)]
  have hSqrtBound_3 : ∀ i, β i ∈ smDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) 1 (((N : ℝ) + 1) * kappa16 N q d t) := by
    intro i
    have h1 := aevalMemDep (p := p) (ω := 1) (fun j => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) ((![mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁, mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂] :
      Fin 2 → MvPolynomial _ (ResGeo.PFC p)) j)) (Nat.cast_nonneg (N - 1)) (fun j => by
        fin_cases j
        · show grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁) ∈ _
          exact grpOverMemSubmodDep_4 (p := p) (K := (ResGeo.PFC p)) (kappa10 N q t) N _ j₁
        · show grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂) ∈ _
          exact grpOverMemSubmodDep_4 (p := p) (K := (ResGeo.PFC p)) (kappa10 N q t) N _ j₂) (h i) (hhom i).totalDegree_le
    rw [← grpOverEqAeval_2] at h1
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
      linarith
    refine qMemDep2 (mulDep (powDep (depMembership_5 le_rfl (M₀ : (ResGeo.PFC p))) (δ i)) h1) ?_
    have : (δ i : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ kappa16 N q d t * ((N : ℝ) + 1) :=
      mul_le_mul (hMulBound_30 i) hN1 (Nat.cast_nonneg _) hValueNonneg_22
    nlinarith
  have hdiff := depMembership_11 (sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u) (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))) α β 0 (fun _ : Fin d => ((N : ℝ) + 1) * (kappa16 N q d t : ℝ)) Finset.univ
    (fun _ _ => mul_nonneg (by linarith) hValueNonneg_22)
    (fun i _ => xMemDep _ (grpOverGtSubfield hN σ B finIdx15 M M₀ jjImpl j₁ j₂ i (pair27 i).1 (pair27 i).2 (h i) (hhom i))
      (by nlinarith [hMulBound_30 i]))
    (fun i _ => hMvPolyEq_22 i) (fun i _ => hSqrtBound_3 i)
  have hProdMemSubmodDep : ∏ i, colEqMemValSubring i ∈ smDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) 1 (∑ _i : Fin d, ((kappa12 N q d t : ℝ) + kappa16 N q d t)) :=
    prodMemDep _ _ _ fun i _ => qMemDep2 (mulDep (grpOverMemSubmodDep_5 (kappa10 N q t) _ _)
      (grpOverMemSubmodDep_5 (kappa10 N q t) _ _)) (by
        have : ((kappa16 N q d t - δ i : ℕ) : ℝ) ≤ kappa16 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
        linarith)
  have eSA : ∀ x : ℝ, ∑ _i : Fin d, x = d * x := fun x => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [eSA] at hProdMemSubmodDep
  rw [eSA] at hdiff
  have e2 : (∏ i, colEqMemValSubring i) * ∏ i, α i = (∏ i, colEqMemValSubring i) * (∏ i, α i - ∏ i, β i) +
      (∏ i, (C (M₀ : (ResGeo.PFC p)) ^ δ i * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) ^ (kappa16 N q d t - δ i))) *
        ∏ i, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.maxLeRange, i)) ^ kappa12 N q d t *
          grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (aeval ![mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁, mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂] (h i)) := by
    have : (∏ i, colEqMemValSubring i) * ∏ i, β i = (∏ i, (C (M₀ : (ResGeo.PFC p)) ^ δ i * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) ^ (kappa16 N q d t - δ i))) *
        ∏ i, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.maxLeRange, i)) ^ kappa12 N q d t * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (aeval ![mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁, mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂] (h i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [hP1, hβ]; ring
    rw [mul_sub, this]; ring
  rw [e2]
  refine add_mem ?_ ?_
  · exact xMemMul le_sup_right (depBound (le_max_of_le_right (le_of_eq (by ring))))
      (mulMemDep_7 _ hProdMemSubmodDep hdiff)
  · have hQ : ∏ i, (C (M₀ : (ResGeo.PFC p)) ^ δ i * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.g, i)) ^ (kappa16 N q d t - δ i)) ∈
        smDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) 1 (∑ _i : Fin d, (kappa16 N q d t : ℝ)) :=
      prodMemDep _ _ _ fun i _ => qMemDep2 (mulDep (powDep (depMembership_5 le_rfl (M₀ : (ResGeo.PFC p))) (δ i))
        (grpOverMemSubmodDep_5 (kappa10 N q t) _ _)) (by
          have : ((kappa16 N q d t - δ i : ℕ) : ℝ) ≤ kappa16 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
          simp only [mul_zero, zero_add]; linarith)
    rw [eSA] at hQ
    exact xMemDep _ (mulMemDep_7 _ hQ hkeyAux) (le_max_left _ _)
set_option maxHeartbeats 1500000 in
/-- 将二元多项式代入余子式，利用维特向量的坐标关系与次数界证明子模归属。 -/
theorem hcomapEqHh : ArithRothCond_21 := by
  intro naturalAux_51 wittVector_119 hcomapEq hprimAux_4 integerAux_17 modelCond_11 hDiv
  intro N q d t u hN hd p _ hp R _ σ B finIdx15 M M₀ jjImpl j₁ j₂ hjj hj hM hOneBound_23 hdetAux c h' hc hh'
  classical
  obtain ⟨n1, n2A, toNNRealSubm, powBdA3, hOnePointDistinct_2, finrankEqProd, hNormAddLe⟩ := arithmeticRothBound (N := N) (q := q) (d := d) (t := t) (u := u) hN hd
  have hT0Aux : (0 : ℝ) ≤ kappa12 N q d t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ kappa10 N q t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ kappa5 N t := Nat.cast_nonneg _
  have hr1 : 1 ≤ kappa5 N t := Nat.one_le_iff_ne_zero.2 (by unfold kappa5 kappa4; positivity)
  have hAddEqUnfold : (4 * kappa10 N q t + 1) * (kappa10 N q t + 1) * (kappa5 N t + 1) ≤ kappa12 N q d t := by unfold kappa12; omega
  have hTm : ((4 * kappa10 N q t + 1) * (kappa10 N q t + 1) * (kappa5 N t + 1) : ℝ) ≤ kappa12 N q d t := by exact_mod_cast hAddEqUnfold
  have hcoordEach_2 : (4 * kappa10 N q t + 1 : ℝ) ≤ kappa12 N q d t := by
    have h1 : 4 * kappa10 N q t + 1 ≤ (4 * kappa10 N q t + 1) * ((kappa10 N q t + 1) * (kappa5 N t + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← mul_assoc] at h1
    exact_mod_cast h1.trans hAddEqUnfold
  have hMulLeT : (kappa10 N q t + 1) * (kappa10 N q t + 2) ≤ kappa12 N q d t := by
    have h1 : kappa10 N q t + 2 ≤ (4 * kappa10 N q t + 1) * (kappa5 N t + 1) := by
      nlinarith only [hr1, Nat.zero_le (kappa10 N q t), Nat.zero_le (kappa10 N q t * kappa5 N t)]
    have h2 : (kappa10 N q t + 1) * (kappa10 N q t + 2) ≤ (4 * kappa10 N q t + 1) * (kappa10 N q t + 1) * (kappa5 N t + 1) :=
      calc _ ≤ (kappa10 N q t + 1) * ((4 * kappa10 N q t + 1) * (kappa5 N t + 1)) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    exact h2.trans hAddEqUnfold
  have hb : 8 * (q + 1) * N ≤ 2 ^ kappa6 N q := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hc' : 8 * (q + 1) * N * 2 ^ N * 2 ^ ((kappa6 N q + 1) * N) ≤ 2 ^ kappa7 N q := by
    have e : 2 ^ kappa7 N q = 2 ^ kappa6 N q * 2 ^ N * 2 ^ ((kappa6 N q + 1) * N) := by
      rw [kappa7, pow_add, pow_add]; ring
    rw [e]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)
  choose P0 γ hEvalNeMapZero hMvPolyOptionEquivPolyAdjoin depAux_161 depAux_158 depAux_163 using fun i : Fin d =>
    naturalAux_51 p (ResGeo.PFC p) N q (kappa5 N t) (kappa6 N q) (kappa7 N q) (kappa9 N q t) (kappa10 N q t) (kappa12 N q d t)
      (matrixWittVector p N q d σ B i) (by omega) (lt_of_le_of_lt finrankEqProd hp) hb hc' rfl hMulLeT
  have hds : ∀ i, γ i ≤ kappa14 N q d t := by
    intro i
    have e : ((kappa14 N q d t : ℕ) : ℝ) = N * (kappa9 N q t + 3 + (kappa6 N q + 1 + 2 * kappa7 N q)) * kappa12 N q d t := by
      simp only [kappa14, kappa8]; push_cast; ring
    have := depAux_161 i
    rw [e]; linarith
  have hByEq_12 : ∀ I : ProjH fun _ : Fin N => kappa10 N q t + 1, 0 ≤ idlEqP p 1 I :=
    fun I => degNonneg (fun _ => zero_le_one) I
  have hframe : ∀ i f (I : ProjH fun _ : Fin N => kappa10 N q t + 1), idlEqP p 1 I ≤ 4 * (kappa10 N q t : ℝ) → ∀ j,
      ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1) (wittVectorAevalEq p (ResGeo.PFC p) (kappa10 N q t) N (matrixWittVector p N q d σ B i f))
          (D p (ResGeo.PFC p) I (P0 i)) ∈ smDep3 p (fun _ : Fin N => kappa10 N q t + 1) (ResGeo.PFC p) (valLtOne2 {j}) (kappa9 N q t * kappa12 N q d t) := by
    intro i f I hI j
    exact qMemDep_4 (hcomapEq p (ResGeo.PFC p) N _ _ (P0 i) _ _ (detNeZero_30 σ B i f (hdetAux i f)) (depAux_158 i f) I hI j) (by linarith)
  have hchart : ∀ i f (I : ProjH fun _ : Fin N => kappa10 N q t + 1), idlEqP p 1 I ≤ 4 * (kappa10 N q t : ℝ) →
      ∀ (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ kappa5 N t) →
      ev (ResGeo.PFC p) _ (aevalEqSucc p (ResGeo.PFC p) (kappa10 N q t) N e)
          (ev (ResGeo.PFC p) _ (wittVectorAevalEq p (ResGeo.PFC p) (kappa10 N q t) N (matrixWittVector p N q d σ B i f)) (D p (ResGeo.PFC p) I (P0 i))) ∈
        submodAux_130 p (ResGeo.PFC p) (kappa10 N q t) N ((kappa9 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - kappa8 N q) * kappa12 N q d t +
          (kappa10 N q t + 1) * (kappa5 N t + 1)) := by
    intro i f I hI e he hle
    have hI' : idlEqP p 1 I ≤ ((4 * kappa10 N q t : ℕ) : ℝ) := by push_cast; exact hI
    have h1 := wittVector_119 p (ResGeo.PFC p) N (kappa5 N t) (kappa10 N q t) (4 * kappa10 N q t) (matrixWittVector p N q d σ B i f) e (P0 i) _
      (detNeZero_30 σ B i f (hdetAux i f)) hle (depAux_163 i f e he hle) I hI'
    refine qMemSubmod_2 h1 ?_
    have hE : (1 : ℝ) ≤ ((∑ j, e j : ℕ) : ℝ) := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 he
      rw [Pi.zero_apply] at hj
      have : e j ≤ ∑ j, e j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      exact_mod_cast (by omega : 1 ≤ ∑ j, e j)
    have hEquivEq : (kappa8 N q : ℝ) = kappa6 N q + 2 * kappa7 N q + 4 := by simp [kappa8]
    rw [show ((4 * kappa10 N q t : ℕ) : ℝ) = 4 * (kappa10 N q t : ℝ) by push_cast; ring, hEquivEq]
    nlinarith [mul_le_mul_of_nonneg_right hE hT0Aux, hTm]
  have hElim3 : ∀ i (I : ProjH fun _ : Fin N => kappa10 N q t + 1) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)),
      idlEqP p 1 I ≤ 4 * (kappa10 N q t : ℝ) →
      (∃ R' : psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1, R' ∈ smDep p _ _ 1 (arithmeticRoth_15 N q d t) ∧
        R' ∈ smDep p _ _ (fun x => inlInr_10 N q d t c h' x.1) (arithmeticRoth_5 N q d t u h' 0 / d) ∧
        subfieldAux_24 p N q d t (kappa10 N q t + 1) i a (D p (ResGeo.PFC p) I (P0 i)) - R' ∈ sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) * smDep p _ _ 1 (arithmeticRoth_15 N q d t)) ∧
      subfieldAux_24 p N q d t (kappa10 N q t + 1) i a (D p (ResGeo.PFC p) I (P0 i)) ∈
        (Submodule.span (ResGeo.PFC p) {grpOver p _ (ResGeo.PFC p) (X (InrCarrierCarrier.exMatTr, i)) ^ kappa12 N q d t} ⊔ sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))) * smDep p _ _ 1 (arithmeticRoth_15 N q d t) ∧
      subfieldAux_24 p N q d t (kappa10 N q t + 1) i a (D p (ResGeo.PFC p) I (P0 i)) ∈
        smDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) 1 (kappa12 N q d t + (kappa14 N q d t : ℝ)) := by
    intro i I a hI
    have hEqAux := depMem10 I (hMvPolyOptionEquivPolyAdjoin i)
    have hγ' : γ i - idlEqP p 1 I ≤ kappa14 N q d t := by linarith [hds i, hByEq_12 I]
    exact ⟨modelCond_11 N q d t u hN hd p hp R σ B finIdx15 M M₀ jjImpl j₁ j₂ hdetAux c h' hc hh' i a _ _ hEqAux hγ'
        (fun f j => hframe i f I hI j),
      hDiv wittVector_119 N q d t u hN hd p hp R σ B finIdx15 M M₀ jjImpl j₁ j₂ hM hdetAux i a _ _ hEqAux hγ'
        (fun f e he hle => hchart i f I hI e he hle),
      qMemDep2 (subfieldMemSubmodDep_5 i a hEqAux) (by linarith [hByEq_12 I])⟩
  choose R' hR1 hR2Impl hR3 using fun i I a hI => (hElim3 i I a hI).1
  have hk1' : (d : ℝ) * arithmeticRoth_15 N q d t ≤ kappa22 N q d t u := by exact_mod_cast n1
  have hMapMulEq_2 : (d : ℝ) * (kappa12 N q d t + arithmeticRoth_15 N q d t) ≤ kappa22 N q d t u := by exact_mod_cast n2A
  have hstepA : ∀ ch : Fin d → (ProjH (fun _ : Fin N => kappa10 N q t + 1) × (Fin (N - 1) → WittVector p (ResGeo.PFC p))),
      (∀ i, idlEqP p 1 (ch i).1 ≤ 4 * (kappa10 N q t : ℝ)) →
      ∏ i, subfieldAux_24 p N q d t (kappa10 N q t + 1) i (ch i).2 (D p (ResGeo.PFC p) (ch i).1 (P0 i)) ∈
        (submodSubfield_14 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u) (mvPolyAux_40 N q d t R B finIdx15 M M₀ jjImpl j₁ j₂)
          (inlInr_10 N q d t c h') (arithmeticRoth_5 N q d t u h') (arithmeticRoth_6 N q d t u) 1 ⊔ sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))) * smDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) 1 (d * (kappa12 N q d t + (kappa14 N q d t : ℝ) + arithmeticRoth_15 N q d t)) := by
    intro ch hch
    exact prodMemSubmodSubfield hd σ B finIdx15 M M₀ jjImpl j₁ j₂ c h' (Nat.cast_nonneg _) hk1' hMapMulEq_2 _
      (fun i => R' i (ch i).1 (ch i).2 (hch i)) (fun i => hR1 _ _ _ _) (fun i => hR2Impl _ _ _ _)
      (fun i => hR3 _ _ _ _) (fun i => (hElim3 i _ _ (hch i)).2.1) (fun i => (hElim3 i _ _ (hch i)).2.2)
  have hinj : ∀ i : Fin d,
      Function.Injective (fun x : Fin (N - 1) × Fin N => ((InrCarrierCarrier.y x.1 x.2 : InrCarrierCarrier N q d (kappa5 N t)), i)) := by
    intro i x y hxy
    have h1 := congrArg Prod.fst hxy
    simp only [InrCarrierCarrier.y, Sum.inl.injEq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2
  obtain ⟨h, hG, hkeyAux⟩ := mvPolyMemSubmodDep (p := p) (dep := (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) (K := (ResGeo.PFC p)) (submodSubfield_14 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u) (mvPolyAux_40 N q d t R B finIdx15 M M₀ jjImpl j₁ j₂)
          (inlInr_10 N q d t c h') (arithmeticRoth_5 N q d t u h') (arithmeticRoth_6 N q d t u) 1 ⊔ sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)))
    (fun ch : ProjH (fun _ : Fin N => kappa10 N q t + 1) × (Fin (N - 1) → WittVector p (ResGeo.PFC p)) =>
      idlEqP p 1 ch.1 ≤ 4 * (kappa10 N q t : ℝ))
    (fun i => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.maxLeRange, i)) ^ kappa12 N q d t)
    (fun i ch => ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1) (subfieldAux_14 p N q d t (kappa10 N q t + 1) i ch.2)
      (D p (ResGeo.PFC p) ch.1 (P0 i)))
    (fun _ => {h | h ≠ 0 ∧ ∃ δ, h.IsHomogeneous δ ∧ δ ≤ kappa16 N q d t})
    (fun i h => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (aeval ![mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁, mvPolyAux_38 (ResGeo.PFC p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂] h))
    (δ₀ := d * (kappa12 N q d t + (kappa14 N q d t : ℝ) + arithmeticRoth_15 N q d t)) (b := arithmeticRoth_69 N (kappa10 N q t) (kappa14 N q d t))
    (fun ch hch => hstepA ch hch) ⟨(0, 0), by simp [idlEqP]⟩
    (fun i nonUnitalSubalgebra hNN => by
      obtain ⟨hb, hSubfield_6, complexAux_10, tendsto16, hMulEqLeMulOfOneLeLeft_4, hbmImpl⟩ := hprimAux_4 p (ResGeo.PFC p) (InrCarrierCarrier N q d (kappa5 N t) × Fin d) N (kappa10 N q t)
        (kappa14 N q d t) (fun b j => ((InrCarrierCarrier.y b j : InrCarrierCarrier N q d (kappa5 N t)), i)) hN (hinj i)
        (lt_of_le_of_lt hOnePointDistinct_2 hp) (P0 i) (γ i) (hEvalNeMapZero i) (hMvPolyOptionEquivPolyAdjoin i) (hds i) nonUnitalSubalgebra
        (fun a I hI => hNN (I, a) hI) j₁ j₂ hj
      exact ⟨hb, ⟨complexAux_10, hSubfield_6, tendsto16, hMulEqLeMulOfOneLeLeft_4⟩, hbmImpl⟩)
  choose δ hMinLeRightEq hPowEqLeSelfPow_2 using fun i => (hG i).2
  refine ⟨fun i => mvPolyAux_46 (jjImpl : (ResGeo.PFC p)) (h i), δ,
    fun i => ⟨mvPolyNeZero_8 _ (hG i).1, mvPolyIsHomog_5 _ (hMinLeRightEq i), hPowEqLeSelfPow_2 i⟩, ?_⟩
  have key := subfieldMemSubmodSubfield hN σ B finIdx15 M M₀ jjImpl j₁ j₂ c h' integerAux_17 hNormAddLe h δ hMinLeRightEq hPowEqLeSelfPow_2 hkeyAux
  refine xMemDep _ key ?_
  have hn3 : ((d * (kappa12 N q d t + kappa14 N q d t + arithmeticRoth_15 N q d t) + d * arithmeticRoth_69 N (kappa10 N q t) (kappa14 N q d t) +
      d * kappa16 N q d t : ℕ) : ℝ) ≤ arithmeticRoth_22 N q d t u := by exact_mod_cast toNNRealSubm
  have hLeTrans : ((d * ((N + 1) * kappa16 N q d t) + d * (kappa12 N q d t + kappa16 N q d t) : ℕ) : ℝ) ≤ arithmeticRoth_22 N q d t u := by
    exact_mod_cast powBdA3
  push_cast at hn3 hLeTrans
  exact max_le (by linarith) (by linarith)
end Arithmetic.Roth.Subspace
end
end

/- P.M25399 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
/-- 由kappa23构造kappa28。 -/
def kappa28 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa23 kappa25 kappa26 kappa27
/-- 要求Computable。 -/
def ComputableCond_39 : Prop :=
  Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => kappa28 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
end Arithmetic.Roth.Subspace
end
end

/- P.M29449 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
section Constants
variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}
/-- 由定义得Computable。 -/
private theorem computableGt_76 (hd : Computable d) : Computable fun a => kappa3 (d a) :=
  (coeffMemW (computableGtC 16) (computableGtPow (coeffEq hd (computableGtC 1)) (computableGtC 2))).of_eq fun _ => rfl
/-- 由定义得Computable。 -/
private theorem computableGt_86 (hN : Computable N) (hd : Computable d) :
    Computable fun a => kappa24 (N a) (d a) :=
  have hd1Aux := coeffEq hd (computableGtC 1)
  (coeffEq (coeffEq (coeffEq (coeffEq (coeffEq (coeffMemW (computableGtC 16) (computableGtPow hd1Aux (computableGtC 2))) (coeffMemW hd1Aux (computableGtPow hN (computableGtC 2))))
    (coeffMemW hd1Aux hN)) (coeffMemW (computableGtC 2) hN)) hd) (computableGtC 3)).of_eq fun _ => rfl
/-- 由定义得Computable。 -/
private theorem computableGt_117 (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => kappa25 (N a) (q a) (d a) (t a) (u a) :=
  (coeffMemW (coeffMemW (coeffMemW (computableGtC 8) (coeffEq hN (computableGtC 1))) (coeffEq (computableGt_28 hN hq hd ht) (computableGtC 1)))
    (computableGt_86 hN hd)).of_eq fun _ => rfl
/-- 由定义得Computable。 -/
private theorem computableGt_109 (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => kappa26 (N a) (q a) (d a) (t a) (u a) :=
  have hn := computableGt_22 hN hq ht
  have hg := computableGt_31 hN hq ht
  have hr := computableGt_32 hN ht
  (coeffEq (coeffEq (coeffMemW (computableGt_76 hd)
    (coeffEq (coeffEq (coeffEq (coeffEq (coeffEq (coeffEq (computableGtC 2) (coeffMemW hn hd)) (coeffMemW (coeffMemW (coeffEq hd (computableGtC 2)) hg) hn))
      (coeffMemW (coeffMemW hg hn) hd)) hn) (coeffMemW (coeffMemW hr hn) hd)) (coeffMemW hr hd))) hN) (computableGtC 1)).of_eq fun _ => rfl
/-- 由定义得Computable。 -/
private theorem computableGt_62 (hN : Computable N) (hd : Computable d) (hu : Computable u) :
    Computable fun a => kappa27 (N a) (q a) (d a) (t a) (u a) :=
  (coeffEq (coeffMemW (computableGtC 2) (computableGtFactorial_4 hN))
    (coeffMemW (coeffMemW (coeffMemW (computableGtC 64) (computableGtPow (coeffEq hd (computableGtC 1)) (computableGtC 3))) (coeffEq hu (computableGtC 1))) hN)).of_eq
    fun _ => rfl
end Constants
/-- 由定义得ComputableCond_39。 -/
theorem computableCond_11 : ComputableCond_39 := by
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  exact (coeffMemW (coeffEq (coeffEq (coeffEq (coeffEq (computableGt_31 hN hq ht) (computableGt_32 hN ht))
      (coeffMemW (computableGt_28 hN hq hd ht) hd)) hd) (computableGtC 4))
    (coeffEq (coeffEq (coeffEq (computableGt_117 (u := fun p => p.2.2.2.2) hN hq hd ht)
      (computableGt_109 (u := fun p => p.2.2.2.2) hN hq hd ht))
      (computableGt_62 (q := fun p => p.2.1) (t := fun p => p.2.2.2.1) hN hd hu)) (computableGtC 1))).of_eq
    fun _ => rfl
end Arithmetic.Roth.Subspace
end
end

/- P.M99166 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
/-- 由整数约束推出乘积的上界。 -/
theorem addLePow_46 (S a b c e g : ℕ) (hS : 10 ≤ S) (ha : a ≤ S) (hbc : b + c ≤ S)
    (hAddLeS_2 : e + g + c + 2 ≤ S) :
    a * (b + c) + 4 * (e + g + c + 2) ≤ S ^ 8 / 2 ∧ 2 * (S ^ 8 / 2) ≤ S ^ 8 := by
  refine ⟨?_, Nat.mul_div_le (S ^ 8) 2⟩
  rw [Nat.le_div_iff_mul_le two_pos]
  have h1 : a * (b + c) ≤ S * S := Nat.mul_le_mul ha hbc
  have h4 : 4 * S ≤ S * S := Nat.mul_le_mul_right S (by omega)
  have h6Aux : 4 ≤ S ^ 6 := le_trans (by norm_num) (Nat.pow_le_pow_left hS 6)
  have h8Aux : S * S * 4 ≤ S ^ 8 := by
    calc S * S * 4 ≤ S * S * S ^ 6 := Nat.mul_le_mul_left _ h6Aux
      _ = S ^ 8 := by ring
  omega
/-- 由整数约束推出ArithRothCond_26。 -/
theorem arithmeticRoth_41 : ArithRothCond_26 := by
  intro N q d t u _ _
  simp only [arithmeticRoth_22, kappa22]
  refine addLePow_46 _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> omega
end Arithmetic.Roth.Subspace
end
end

/- P.M45667 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial
section degrees
variable {p : ℕ} [Fact p.Prime] {σ : Type} {m : ℕ} {K : Type} [Field K] {ω : σ → ℝ}
/-- 把变量映到维特向量的第零坐标的幂。幂指数抵消坐标权重中的分母。 -/
private theorem grpOverMemSubmodDep_10 (l : σ) {b : ℝ} (hb : ω l ≤ b) :
    grpOver p (fun _ : σ => m + 1) K (X l) ∈ smDep p (fun _ : σ => m + 1) K ω b := by
  have e : grpOver p (fun _ : σ => m + 1) K (X l) =
      monomial (Finsupp.single (⟨(l, 0), Nat.succ_pos m⟩ : inrE fun _ : σ => m + 1) (p ^ m)) 1 := by
    rw [grpOver, aeval_X, ← X_pow_eq_monomial]
    simp only [aevalId, WittVector.coeff_mk]
    rw [dite_eq_left (Nat.succ_pos m)]
    rfl
  rw [e]
  refine depIffSupp.2 fun x hx => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hx)]
  refine le_trans (le_of_eq ?_) hb
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine (SigDep.finsuppEqMul (p := p) (ω := ω) _ _).trans ?_
  show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1))) = ω l
  rw [zero_add, pow_one, Nat.cast_pow, pow_succ]
  field_simp
omit [Fact p.Prime] in
/-- 常数一的加权次数为零。 -/
private theorem depMembership_8 : (1 : psIdl K fun _ : σ => m + 1) ∈ smDep p (fun _ : σ => m + 1) K ω 0 := by
  refine depIffSupp.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [idlEqP]
omit [Fact p.Prime] in
/-- 把次数界为 a 的多项式提升到 n 次幂，所得次数界为 n 乘以 a。 -/
private theorem powMemDep_6 {Q : psIdl K fun _ : σ => m + 1} {a : ℝ} (hQ : Q ∈ smDep p (fun _ : σ => m + 1) K ω a)
    (n : ℕ) : Q ^ n ∈ smDep p (fun _ : σ => m + 1) K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact depMembership_8
  | succ n ih =>
    rw [pow_succ]
    have h := mulDep ih hQ
    have e : (n : ℝ) * a + a = ((n + 1 : ℕ) : ℝ) * a := by push_cast; ring
    rwa [e] at h
omit [Fact p.Prime] in
/-- 有限乘积的加权次数不超过各因子的上界之和。 -/
private theorem prodMemSubmodDep_10 {ι : Type} (s : Finset ι) (f : ι → psIdl K fun _ : σ => m + 1) (a : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ smDep p (fun _ : σ => m + 1) K ω (a i)) :
    ∏ i ∈ s, f i ∈ smDep p (fun _ : σ => m + 1) K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact depMembership_8
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulDep (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end degrees
/-- 改写后证明属于smDep。 -/
private theorem grpOverMemSubmodDep_11 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m d : ℕ} {ι : Type}
    (ω : ι × Fin d → ℝ) (u v : ι) (T κ : ℕ) {b : ℝ}
    (hb : ∑ i : Fin d, ((T : ℝ) * ω (u, i) + κ * ω (v, i)) ≤ b) :
    grpOver p (fun _ : ι × Fin d => m + 1) K (∏ i : Fin d, X (u, i) ^ T * X (v, i) ^ κ) ∈
      smDep p (fun _ : ι × Fin d => m + 1) K ω b := by
  rw [map_prod]
  have h := prodMemSubmodDep_10 (p := p) (K := K) (m := m) (ω := ω) Finset.univ
    (fun i : Fin d => grpOver p (fun _ : ι × Fin d => m + 1) K (X (u, i) ^ T * X (v, i) ^ κ))
    (fun i => (T : ℝ) * ω (u, i) + κ * ω (v, i)) fun i _ => by
      rw [map_mul, map_pow, map_pow]
      exact mulDep (powMemDep_6 (grpOverMemSubmodDep_10 _ le_rfl) T) (powMemDep_6 (grpOverMemSubmodDep_10 _ le_rfl) κ)
  exact depIffSupp.2 fun x hx => (depIffSupp.1 h x hx).trans hb
section addLtCard
variable (N q d t u : ℕ)
/-- 验证arithmeticRoth_33恒等式。 -/
theorem arithmeticRothEq_2 : ∀ j, arithmeticRoth_33 d (kappa16 N q d t) (kappa19 N q d t u) j = kappa18 N q d t u j
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    rw [arithmeticRoth_33, kappa18, arithmeticRothEq_2 (j + 1)]
    rfl
/-- 由整数约束推出kappa22至少为一。 -/
theorem oneBound_92 : 1 ≤ kappa22 N q d t u := by
  unfold kappa22
  exact Nat.one_le_pow _ _ (by omega)
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addBound_340 (hd : 1 ≤ d) :
    N * (kappa9 N q t + kappa8 N q) ≤ kappa11 N q d t ∧ d * N ≤ kappa11 N q d t ∧ 1 ≤ kappa9 N q t + kappa8 N q := by
  have hs : 1 ≤ kappa8 N q := by unfold kappa8; omega
  refine ⟨?_, ?_, by omega⟩
  swap
  · have a2 : d * N ≤ d * N ^ 2 := Nat.mul_le_mul_left d (Nat.le_self_pow (by norm_num) N)
    have a3 : d * N ^ 2 * 1 ≤ d * N ^ 2 * (2 * (kappa9 N q t + kappa8 N q)) := Nat.mul_le_mul_left _ (by omega)
    have e : d * N ^ 2 * (2 * (kappa9 N q t + kappa8 N q)) = 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) := by ring
    unfold kappa11
    omega
  unfold kappa11
  have h1 : N ≤ 2 * d * N ^ 2 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  have := Nat.mul_le_mul_right (kappa9 N q t + kappa8 N q) h1
  omega
/-- 由多项式不等式推出inlInr_10非负。 -/
theorem valueNonneg_229 (hd : 1 ≤ d) (c : Fin d → Fin N → ℝ) (h' : ℝ)
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) (hh : 0 ≤ h') (x : InrCarrierCarrier N q d (kappa5 N t)) :
    0 ≤ inlInr_10 N q d t c h' x := by
  obtain ⟨hA, hdA, hls⟩ := addBound_340 N q d t hd
  have hA' : (N : ℝ) * (kappa9 N q t + kappa8 N q) ≤ kappa11 N q d t := by exact_mod_cast hA
  have hLiftKaehlerDifferentialEq : (d : ℝ) * N ≤ kappa11 N q d t := by exact_mod_cast hdA
  have hAddEq_26 : (1 : ℝ) ≤ kappa9 N q t + kappa8 N q := by exact_mod_cast hls
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have inlInr : (0 : ℝ) ≤ N := by positivity
  have he : (0 : ℝ) ≤ 1 / (2 * kappa13 N q d t) := by positivity
  have hl : (0 : ℝ) ≤ kappa9 N q t := by positivity
  have hs : (0 : ℝ) ≤ kappa8 N q := by positivity
  rcases x with _ | _ | ⟨ρ, i, b⟩ | ρ | _ | _ | _ | k
  · simp only [inlInr_10]; norm_num
  · simp only [inlInr_10]; positivity
  · simp only [inlInr_10]
    have h1 := (hc ρ i).1
    have h2 : (2 * d * N : ℝ) ≤ 2 * kappa11 N q d t := by nlinarith
    linarith
  · simp only [inlInr_10]
    have hsum : ∑ i, c ρ i ≤ N := by
      calc ∑ i, c ρ i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hc ρ i).2
        _ = N := by simp
    have h1 : (kappa9 N q t : ℝ) * ∑ i, c ρ i ≤ kappa9 N q t * N := mul_le_mul_of_nonneg_left hsum hl
    nlinarith
  · simp only [inlInr_10]; positivity
  · simp only [inlInr_10]; positivity
  · simp only [inlInr_10]; positivity
  · fin_cases k <;> simp [inlInr_10] <;> positivity
end addLtCard
/-- 改写后证明属于sm15。 -/
theorem grpOverMemSubmod_6 (hR : PrimeWittVectorCond_10) (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) (R : Type) [CommRing R]
    (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q)
    (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p)
            (X (InrCarrierCarrier.submodAux_50, i) * X (InrCarrierCarrier.a, i) + X (InrCarrierCarrier.tendstoAtTop, i) * X (InrCarrierCarrier.comapE, i) - C (M₀ : ResGeo.PFC p)) ∈
      sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
        (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) := by
  have h := hR N q d t u p R σ B finIdx15 M M₀ jjImpl j₁ j₂ (.inr (.inr (.inr (.inr 3)))) i (oneBound_92 N q d t u)
  have hx : mvPolyAux_40 N q d t R B finIdx15 M M₀ jjImpl j₁ j₂ (.inr (.inr (.inr (.inr 3)))) =
      X InrCarrierCarrier.submodAux_50 * X InrCarrierCarrier.a + X InrCarrierCarrier.tendstoAtTop * X InrCarrierCarrier.comapE - C (M₀ : R) := rfl
  rw [hx] at h
  simpa only [map_sub, map_add, map_mul, rename_X, map_X, rename_C, map_C, RingHom.coe_comp, Function.comp_apply,
    map_intCast] using h
/-- 由整数约束推出ArithRothCond_29。 -/
theorem inlInr_52 : ArithRothCond_29 := by
  intro hS hC hquotAux_2 hR N q d t u hN hd p _ hp R _ σ B finIdx15 M M₀ jjImpl j₁ j₂ hjj hj hM hOneBound_23 hdetAux c h' hc hh
  obtain ⟨h, δ, hDegrees, hF⟩ := hS N q d t u hN hd p hp R σ B finIdx15 M M₀ jjImpl j₁ j₂ hjj hj hM hOneBound_23 hdetAux c h' hc hh
  obtain ⟨hkkImpl, hk⟩ := hquotAux_2 N q d t u hN hd
  have hwa : inlInr_10 N q d t c h' InrCarrierCarrier.a = (1 + 1 / (4 * d)) * h' := rfl
  have hwc : inlInr_10 N q d t c h' InrCarrierCarrier.comapE = (1 + 1 / (4 * d)) * h' := rfl
  have hInlInrEq_2 : inlInr_10 N q d t c h' InrCarrierCarrier.maxLeRange =
      (2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t := rfl
  have hMem_25 : inlInr_10 N q d t c h' InrCarrierCarrier.g = N := rfl
  obtain ⟨ex, hex⟩ := hC p (InrCarrierCarrier N q d (kappa5 N t)) (InrCarrierCarrier_2 N q d (kappa5 N t)) d (kappa10 N q t) (kappa22 N q d t u)
    (arithmeticRoth_22 N q d t u) (kappa16 N q d t) (d * (kappa12 N q d t + kappa16 N q d t))
    (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) comapEq_9 (inlInr_10 N q d t c h') (arithmeticRoth_5 N q d t u h')
    (arithmeticRoth_6 N q d t u) (kappa19 N q d t u) InrCarrierCarrier.a InrCarrierCarrier.comapE InrCarrierCarrier.submodAux_50 InrCarrierCarrier.tendstoAtTop M₀ (subfieldAux_40 p N q d t)
    (d * (kappa12 N q d t * ((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t) +
      kappa16 N q d t * N)) h δ hd (by simp [InrCarrierCarrier.a, InrCarrierCarrier.comapE, InrCarrierCarrier.ackMem]) hOneBound_23
    (valueNonneg_229 N q d t hd c h' hc hh)
    (fun j hj1 _ => by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine ⟨rfl, rfl, ?_⟩
      rw [hwa, hwc, max_self, arithmeticRothEq_2]
      exact le_rfl)
    (by rw [arithmeticRothEq_2]; exact hkkImpl) hk
    (fun i => grpOverMemSubmod_6 hR p N q d t u R σ B finIdx15 M M₀ jjImpl j₁ j₂ i) hDegrees
    (grpOverMemSubmodDep_11 _ _ _ _ _ (by
      simp only [Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact le_rfl))
    (grpOverMemSubmodDep_11 _ _ _ _ _ (by
      simp only [hInlInrEq_2, hMem_25, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_rfl))
    hF
  refine ⟨ex, ?_⟩
  rw [Finset.prod_mul_distrib, map_mul]
  exact hex
end Arithmetic.Roth.Subspace
end
end

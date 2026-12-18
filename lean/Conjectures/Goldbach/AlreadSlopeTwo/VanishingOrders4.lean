import Conjectures.Goldbach.AlreadSlopeTwo.IntegralRestriction2
import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders2
import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders3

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

/-! 迭代多项式的消失条件，寻找使零空间中各式同时消失的素数。 用维特坐标记录方程的消失条件，考察弗罗贝尼乌斯作用下的零空间。 证明幂塔随初值单调，并给出乘方、乘积和求和所需的参数增量。 -/

section -- P.M05968
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
open ContainsSpecialLinearNumField
/-- 改写后证明 ψ B ∈ Z。 -/
theorem ContainsSpecialLinearNumField.tensorProductMemAdjoin {K σ A : Type} [Field K] [CommRing A] [Algebra K A] (ψ : MvPolynomial σ K →ₐ[K] A)
    {Z : Submodule K A} {B : MvPolynomial σ K} (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) : ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  have e : (monomial a (B.coeff a) : MvPolynomial σ K) = B.coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact Z.smul_mem _ (h a ha)
/-- 用归纳法证明条件 ArithConstantTupleCond。 -/ theorem hkOneLeCast : ArithConstantTupleCond := by
  intro h1f _ mulNegOfNegOfPos_3 mulNegOfNegOfPos_2 mulNegOfNegOfPos_4 mulNegOfNegOfPos_5 mulNegOfNegOfPos_6 ι κ φ _ _ _ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u g τ γ x p _ N y' hA hρ hu hp hN _ hy
  have hk : 1 ≤ k := by omega
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := intermediateFieldPos (s := s) hk
  have hNBound_7 : 3 ≤ intermediateFieldAux_2 k s * N := (intermediateFieldBound_6 hk dvdRflAlg).trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have inlInr : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : mvPolyGt k = k * k + k := by rw [mvPolyGt]; ring
  have hkkImpl : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨logDetGt, derivationAddSubmonoid⟩ := mulNegOfNegOfPos_2 ι κ φ n s k ρ u p ofNatH hρ hu
  obtain ⟨r, hr⟩ : ∃ r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n),
    r = fun c => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n,
    U = fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f := ⟨_, rfl⟩
  have hY := mulNegOfNegOfPos_4 h1f ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p N y' hρ hp hN hy
  have hπ := mulNegOfNegOfPos_5 h1f ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p N y' hu hp hN hy
  have hcp := mulNegOfNegOfPos_6 h1f ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p N y' hp hN hy
  have hCutEqMin := mulNegOfNegOfPos_3 ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg g τ γ x p N hA hN
  rw [← hr] at derivationAddSubmonoid hY ⊢
  rw [← hU]
  have hm : ∀ j, (max6 k s (j + 1) N : ℝ) ≤ mvPolyBound k s (j + 1) * N := fun j =>
    Nat.floor_le (mul_pos (valuePos_24 hk j) inlInr).le
  have hprodA : ∀ (j : ℕ) (P : Fin (max6 k s (j + 1) N) → psIdl (ResGeo.PFC p) fun _ : ι => n), (∀ a, P a ∈ submodSubfield_8 p n k r τ γ U j) →
      ∏ a, supId (κ := κ) (φ := φ) (s := s) p n (P a) ∈ smDep p (subgroupAux_11 ι κ φ n s) _ 1 (N / 4) := fun j P hP => by
    rw [← map_prod, supEq_3]
    refine depBound_3 ?_ (powLeDep (infLeLeftNullLe j) _ (prodMemPow hP))
    have h1 := mul_le_mul_of_nonneg_right (mulBoundAux_25 (s := s) hk (j + 1)) inlInr.le
    have h2 := mul_le_mul (hm j) (show (k : ℝ) ≤ mvPolyGt k by linarith) (by linarith) (mul_pos (valuePos_24 hk j) inlInr).le
    linarith
  have hI : sm15 p (ResGeo.PFC p) n k r ≤ smDep p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine ContainsSpecialLinearNumField.tensorProductMemAdjoin (ev (ResGeo.PFC p) (fun _ : κ => n) r) fun a ha => depBound_3 ?_ (supEq_3.1 (derivationAddSubmonoid a))
    exact mul_le_mul_of_nonneg_left (depIffSupp.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (max6 k s (i + 1) N) → psIdl (ResGeo.PFC p) fun _ : ι => n, (∀ a, P a ∈ submodSubfield_8 p n k r τ γ U i) →
      ∀ R : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s), R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
        R ∈ smDep p _ _ 1 (intermediateFieldIoc_2 k s (i + 1) * N) →
        (∏ a, supId (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ VecPow p (subgroupAux_11 ι κ φ n s) N y' (sgElim κ n x i) from
    fun i P hP R h1 h2 => submodSubfieldIffDep.1 (H _ i rfl P hP R h1 h2)
  intro j
  -- 对 j 作归纳，分别处理初始情形与归纳步骤。
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 hR2Impl
  subst hij
  have hs : 0 < s := i.pos
  have hNe2 := mul_le_mul_of_nonneg_right (sqrtBound_5 hk hs (show (i : ℕ) + 1 ≤ s from i.2)) inlInr.le
  have hValuePos_28 := mul_le_mul_of_nonneg_right (sqrtBound_5 hk hs i.2.le) inlInr.le
  have hqm : mvPolyGt k * max6 k s (i + 1) N + intermediateFieldIoc_2 k s (i + 1) * N ≤ intermediateFieldIoc_2 k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (valuePos_40 hk).le
    rw [addEq_93 i.2]
    linarith
  have hOT : (∏ a, supId (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ smDep5 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) N :=
    SigDep.qDep3 (mulDep (hprodA i P hP) hR2Impl) (by linarith)
  refine qMemSubmodSubfield_2 (submodSubfieldIffDep.2 ⟨hOT, hCutEqMin i _ P (hm i) (fun a => (hP a).1) R hR1⟩) fun w hw => ?_
  obtain ⟨pl, hplAux, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hplAux
  obtain ⟨hDLeG, submonoidAux⟩ := hA.1 i f (List.mem_filter.1 hf).2
  have matrixAux_61 : g i f ≤ k := hDLeG ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have hOneLeCastEq : (1 : ℝ) ≤ g i f := Nat.one_le_cast.2 submonoidAux
  have hCastLeEq : (g i f : ℝ) ≤ k := Nat.cast_le.2 matrixAux_61
  show _ ∈ VecPow p (subgroupAux_11 ι κ φ n s) N y' (((subgroupElim_3 κ n x i ⊓ singleLe κ n i) ⊓ natAddZeta κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (maxIntermediateField k s (i + 1) (x.2.2.1 i f) + intermediateFieldAux_2 k s)))
  rw [submodSubfieldEq_2, submodSubfieldEq_2, submodSubfieldEq_2, hDLeG]
  obtain ⟨Z₀, dependsOnAux_13⟩ : ∃ Z₀, Z₀ = VecPow p (subgroupAux_11 ι κ φ n s) N y' (subgroupElim_3 κ n x i) ⊔ VecPow p (subgroupAux_11 ι κ φ n s) N y' (singleLe κ n i) ⊔
    VecPow p (subgroupAux_11 ι κ φ n s) N y' (natAddZeta κ n) ⊔ VecPow p (subgroupAux_11 ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (maxIntermediateField k s (i + 1) (g i f) + intermediateFieldAux_2 k s))) := ⟨_, rfl⟩
  have aevalEqAeval : VecPow p (subgroupAux_11 ι κ φ n s) N y' (subgroupElim_3 κ n x i) ≤ Z₀ :=
    dependsOnAux_13 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have hLeSupOfLeLeftEq_2 : VecPow p (subgroupAux_11 ι κ φ n s) N y' (singleLe κ n i) ≤ Z₀ := dependsOnAux_13 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have hLeSupOfLeLeftEq : VecPow p (subgroupAux_11 ι κ φ n s) N y' (natAddZeta κ n) ≤ Z₀ := dependsOnAux_13 ▸ le_sup_of_le_left le_sup_right
  have valueNonpos : VecPow p (subgroupAux_11 ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (maxIntermediateField k s (i + 1) (g i f) + intermediateFieldAux_2 k s))) ≤ Z₀ := dependsOnAux_13 ▸ le_sup_right
  rw [← dependsOnAux_13]
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ supId (κ := κ) (φ := φ) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (supId (κ := κ) (φ := φ) (s := s) p n).toLinearMap), fun _ => Iff.rfl⟩
  rw [← map_prod, ← hZImpl]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * intermediateFieldAux_2 k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, max6 k s (a + 1) N := ⟨_, rfl⟩
  have b1A : 3 * intermediateFieldAux_2 k s * N < b := by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have b2A : (b : ℝ) ≤ 3 * intermediateFieldAux_2 k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * intermediateFieldAux_2 k s * N by positivity)]
  have hAddEqBy : (c : ℝ) ≤ 1 + 2 * mvPolyBound k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (rangeLeMul hk i.2.le) inlInr.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : mvPolyBound k s (i + 1) * N < max6 k s (i + 1) N + 1 := Nat.lt_floor_add_one _
  have s1 := mulLeAdd_8 hk i.2
  have s2 := lamBound_18 hk i.2
  have hMulLeMulOfNonnegRightEq_7 := mul_le_mul_of_nonneg_right s1 inlInr.le
  have hMulLeMulOfNonnegRightEq_8 := mul_le_mul_of_nonneg_right s2 inlInr.le
  obtain ⟨E, hE⟩ : ∃ E, max6 k s (i + 1) N = E + b + c := by
    have : b + c ≤ max6 k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ max6 k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨max6 k s (i + 1) N - (b + c), by omega⟩
  have hEImpl : (max6 k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have subalgebraAux_4 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have b0A : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [hEImpl, hq] at hqm
  have hle : ((Submodule.span _ {U i f} ⊔ sm15 p _ n k r ⊔ null p _ n k r τ γ U i) * smDep p _ _ 1 k) ^ max6 k s (i + 1) N ≤ Z := by
    rw [hE]
    refine pSExpand (y := k * k) ?_ hI ((nullBound_3 i).trans (depBound_3 hkkImpl)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact depBound_3 (mul_le_mul_of_nonneg_right hCastLeEq (by linarith)) (powDep (supEq_3.1 (logDetGt i i.2 f)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((hZImpl _).2 ?_)
      have hg : maxIntermediateField k s (i + 1) (g i f) = g i f * (mvPolyBound k s (i + 1) - 2 * mvPolyBound k s i - 4 * intermediateFieldAux_2 k s) - 4 * intermediateFieldAux_2 k s := by
        rw [maxIntermediateField, maxAux_7, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤ mvPolyBound k s (i + 1) - 2 * mvPolyBound k s i - 4 * intermediateFieldAux_2 k s by linarith) hOneLeCastEq
        linarith
      have := submodSubfieldIffDep.2 (hπ i f (maxIntermediateField k s (i + 1) (g i f)) (g i f * E) _ _ (le_max_left _ _) (by
        have h1 : (mvPolyBound k s (i + 1) - 2 * mvPolyBound k s i - 4 * intermediateFieldAux_2 k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i f)
        rw [hg]; push_cast; linarith) (mulDep (supEq_3.2 hC) hR2Impl) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCastLeEq subalgebraAux_4) (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [submodSubfieldEq_2] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le hLeSupOfLeLeftEq_2 valueNonpos this
    · rw [sm15, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine ContainsSpecialLinearNumField.tensorProductMemAdjoin (ev (ResGeo.PFC p) (fun _ : κ => n) r) (Z := Z.comap (LinearMap.mulRight _ C))
        fun a ha => (hZImpl _).2 ?_
      have h1 := depIffSupp3.1 (powLeDep_2 inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (depIffSupp.1 (powLeDep inf_le_right b hB) a ha) (by linarith : (0 : ℝ) ≤ k)
      have := submodSubfieldIffDep.2 (hY i a _ _ (by linarith) (mulDep (supEq_3.2 hC) hR2Impl) (by push_cast; linarith))
      rw [submodSubfieldEq_2] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le hLeSupOfLeLeftEq_2 hLeSupOfLeLeftEq this
    · rw [hc]
      refine nullLeZ (fun a => max6 k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine powLeZ (Z := Z.comap (LinearMap.mulRight _ C)) (fun P' hP' => (hZImpl _).2 ?_) ha
      have hC' : C ∈ smDep p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine depBound_3 ?_ hC
        have := mul_le_mul_of_nonneg_left hkkImpl c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _ (by omega) hC' (mulDep (hprodA j P' hP') hR2Impl) (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (supId p n C), mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem fun J hJA => ?_)).1 (hLeSupOfLeLeftEq_2 (submodSubfieldIffDep.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine aevalEqAeval (submodSubfieldBound_2 x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ (⟨j, hjs⟩ : Fin s))) (intermediateFieldIoc k s (i + 1) * N) := depIffSupp.2 fun a ha =>
          (suppLeSumLe (memFilterMemUnivLe (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans (depIffSupp.1 hR1 a ha)
        refine depBound_3 ?_ (mulDep ((hS J hJA).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (intermediateFieldBound_4 hk (show j + 1 < i + 1 by omega) i.2) inlInr.le
        show _ ≤ intermediateFieldIoc k s (j + 1) * N
        linarith
      · refine depBound_3 ?_ (mulDep (hS J hJA).2.1 hR2Impl)
        have := mul_le_mul_of_nonneg_right (leInductionBaseLe hk (show j + 1 ≤ i from hj) i.2.le) inlInr.le
        show _ ≤ intermediateFieldIoc_2 k s (j + 1) * N
        linarith
  exact hle (prodMemPow fun a => (Submodule.mem_iInf _).1 (hP a).2 f)
end Arithmetic.ConstTuple
end
end

section -- P.M79082
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open ContainsSpecialLinearNumField
namespace PlaceA
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}
/-- 以 ⟨(l, 0), h⟩ 定义此量。 -/ def bottomA (l : L) (h : 0 < dep l) : inrE dep := ⟨(l, 0), h⟩
/-- 求出 (aevalId p dep K l).coeff 0 的等价表达式。 -/ theorem aevalEqEqBottom (l : L) (h : 0 < dep l) : (aevalId p dep K l).coeff 0 = X (bottomA l h) := by
  simp only [aevalId, WittVector.coeff_mk]
  exact dif_pos h
/-- 改写后证明左端表达式等于 (y l : psIdl K dep) + X (bottomA l h)。 -/ theorem depEq_35 (y : L → ℤ) (l : L) (h : 0 < dep l) :
    algIndepEqZero dep K (wittVec2 p K y) (X (bottomA l h)) = (y l : psIdl K dep) + X (bottomA l h) := by
  rw [algIndepEqZero, Pt.wittVecE4, depEqCoeff]
  show ((wittVec2 p (psIdl K dep) y + aevalId p dep K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, wittVecE8, aevalEqEqBottom l h]
/-- 用归纳法证明左端元素属于 smDep3 p dep K ω 1。 -/ theorem evalMemSubmodDep_2 {ι : Type} (hω : ∀ l, 0 ≤ ω l) (ψ : MvPolynomial ι ℤ →+* psIdl K dep) (g : ι → ℤ)
    (h : ∀ l, ψ (X l) - (g l : psIdl K dep) ∈ smDep3 p dep K ω 1) (F : MvPolynomial ι ℤ) : ψ F - ((eval g F : ℤ) : psIdl K dep) ∈ smDep3 p dep K ω 1 := by
  have mul : ∀ {Q : psIdl K dep} (R : psIdl K dep), Q ∈ smDep3 p dep K ω 1 → Q * R ∈ smDep3 p dep K ω 1 := fun R hQ => by
    simpa using mulDep4 hQ (depIffSupp3.2 fun a _ => degNonneg hω a : R ∈ smDep3 p dep K ω 0)
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG =>
    rw [map_add, map_add, Int.cast_add, add_sub_add_comm]
    exact Submodule.add_mem _ hF hG
  | mul_X F l hF =>
    have e : ψ (F * X l) - ((eval g (F * X l) : ℤ) : psIdl K dep) =
        (ψ F - ((eval g F : ℤ) : psIdl K dep)) * ψ (X l) + (ψ (X l) - (g l : psIdl K dep)) * ((eval g F : ℤ) : psIdl K dep) := by
      rw [map_mul, map_mul, eval_X, Int.cast_mul]
      ring
    rw [e]
    exact Submodule.add_mem _ (mul _ hF) (mul _ (h l))
/-- 清除分母后证明左端元素属于 smDep2 p dep K ω (j * ω l)。 -/ theorem depMembership_13 {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1) (j : ℕ) :
    ((X (bottomA l h) ^ p ^ m) ^ j : psIdl K dep) ∈ smDep2 p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := SigDep.depDep2 (p := p) (K := K) (ω := ω) (bottomA l h) (p ^ m)
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * natBd p (bottomA l h)) = ω l := by
    show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact powDep2 (e ▸ h1) j
/-- 改写后证明 R * Q ^ a * R' ∈ smDep4 dep K y ω θ。 -/
theorem powMemSubmodDep [Fintype L] [DecidableEq L] (hω : ∀ l, 0 ≤ ω l) {y : Pt p L K} {Q : psIdl K dep} (h : algIndepEqZero dep K y Q ∈ smDep3 p dep K ω 1) {a : ℕ}
    {θ : ℝ} (hθ : θ < a) (R R' : psIdl K dep) : R * Q ^ a * R' ∈ smDep4 dep K y ω θ := by
  rw [mul_comm R, mul_assoc]
  refine mulDep5 hω ?_ _
  rw [smDep4, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact SigDep.qDep2 (powDep5 h a) (by rwa [mul_one])
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ}
/-- 改写后证明左端元素属于 smDep3 p _ _ (valLtOne2 T) 1。 -/ theorem subgroupMemSubmodDep {T : Finset (sgA ι κ φ s)} (hT : ∀ l, Sum.inl l ∈ T) (y : sgA ι κ φ s → ℤ)
    (F : MvPolynomial ι ℤ) :
    algIndepEqZero (subgroupAux_11 ι κ φ (m + 1) s) _ (wittVec2 p _ y) (supId p (m + 1) (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) F))) -
      ((eval (fun l => y (.inl l)) F : ℤ) : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) ∈ smDep3 p _ _ (valLtOne2 T) 1 := by
  refine evalMemSubmodDep_2 (SigDep.valNonneg21 T)
    ((((algIndepEqZero (subgroupAux_11 ι κ φ (m + 1) s) _ (wittVec2 p _ y)).comp ((supId p (m + 1)).comp
      (grpOver p (fun _ : ι => m + 1) (ResGeo.PFC p)))).toRingHom).comp (MvPolynomial.map (Int.castRingHom _))) _
    (fun l => ?_) F
  have h0 : 0 < subgroupAux_11 ι κ φ (m + 1) s (.inl l) := Nat.succ_pos m
  have e2 : supId (κ := κ) (φ := φ) (s := s) p (m + 1) ((aevalId p (fun _ : ι => m + 1) (ResGeo.PFC p) l).coeff 0) = X (bottomA _ h0) := by
    rw [aevalEqEqBottom l (Nat.succ_pos m)]
    exact rename_X _ _
  have e3A : ((y (.inl l) : ℤ) : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) ^ p ^ m = y (.inl l) :=
    map_intCast (iterateFrobenius (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) p m) _
  show algIndepEqZero (subgroupAux_11 ι κ φ (m + 1) s) _ (wittVec2 p _ y) (supId p (m + 1) (grpOver p (fun _ : ι => m + 1) (ResGeo.PFC p)
    (MvPolynomial.map (Int.castRingHom _) (X l)))) - _ ∈ _
  rw [map_X, grpOver, aeval_X, map_pow, map_pow, e2, depEq_35, Nat.add_sub_cancel, add_pow_char_pow, e3A, (add_sub_cancel_left)]
  have := SigDep.qDep5 (depMembership_13 (p := p) (K := ResGeo.PFC p) (ω := valLtOne2 T) h0 rfl 1)
  rwa [pow_one, Nat.cast_one, one_mul, valLtOne2, if_pos (hT l)] at this
end PlaceA
open PlaceA
/-- 分情况证明条件 CardMvPolyCond_7。 -/ theorem sizedSupLeSupRight_2 : CardMvPolyCond_7 := by
  intro h1f ι κ φ _ _ _ n s k _ _ _ ofNatH ofNat2 _ z ρ u p _ N y' hu _ _ hy i f gg E A DA _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have idealEq_2 : ∀ v l, eisensteinSeriesUpperHalfPlane (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ subgroupAux_11 ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold subgroupAux_11; split <;> omega))
  have logDetGt := (mvPolyCastRingHom ι κ φ (m + 1) s k (fun _ => 0) u p ofNatH (fun _ => by simp) hu).1 i i.2 f
  have iU := fun y : sgA ι κ φ s → ℤ => subgroupMemSubmodDep (p := p) (m := m) (T := subgroupAux_10 (ι := ι) (φ := φ) κ i)
    (fun l => by simp [subgroupAux_10]) y (u i f)
  -- 用 U 代表上式，随后只需处理这个新变量。
  generalize supId (κ := κ) (φ := φ) (s := s) p (m + 1) (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U
    at logDetGt iU ⊢
  have h0 : 0 < subgroupAux_11 ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have hSubfieldEq_8 := fun y => depEq_35 (p := p) (K := ResGeo.PFC p) y _ h0
  have hDepMembershipEq := fun ω j => depMembership_13 (p := p) (K := ResGeo.PFC p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at hDepMembershipEq
  generalize (X (bottomA _ h0) : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) = π at hSubfieldEq_8 hDepMembershipEq
  have hBottomEqBy : π ∈ smDep p _ _ 1 k := by
    have := SigDep.qDep (hDepMembershipEq 1 1)
    rw [pow_one] at this
    exact depBound_3 (by simpa using hk) this
  refine submodSubfieldIffDep.1 ?_
  have toFunFinsupp : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [submodSubfieldEq_2, toFunFinsupp, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjE : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hOT : π ^ j * (U - π) ^ (E - j) * A ∈ smDep5 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) N :=
    SigDep.qDep3 (mulDep (mulDep (powDep hBottomEqBy j) (powDep (Submodule.sub_mem _ logDetGt hBottomEqBy) _)) hA) (by
      rw [Nat.cast_sub hjE]
      linarith)
  by_cases hj' : (gg + intermediateFieldAux_2 k s) * N < j
  · refine Submodule.mem_sup_right (submodSubfieldIffDep.2 ⟨hOT, h1f p _ _ _ _ _ _ (fun l _ => idealEq_2 (.inl ()) l) subset_rfl ?_⟩)
    have e : wittVec2 p (ResGeo.PFC p) (eisensteinSeriesUpperHalfPlane (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 := funext fun _ => Int.cast_zero
    show π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, depE9, mul_assoc]
    refine SigDep.mulSmDep (SigDep.valNonneg21 _)
      (SigDep.qDep2 (SigDep.qDep5 (hDepMembershipEq _ j)) ?_) _
    rwa [valLtOne2, if_pos (Finset.mem_singleton_self _), mul_one]
  · have idx : ∀ y : sgA ι κ φ s → ℤ, y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f) →
        π ^ j * (U - π) ^ (E - j) * A ∈ smDep4 (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) y)
          (valLtOne2 (subgroupAux_10 κ i)) (2 * intermediateFieldAux_2 k s * N) := fun y e => by
      have h1 := SigDep.qDep5 (hDepMembershipEq (valLtOne2 (subgroupAux_10 κ i)) 1)
      rw [pow_one, Nat.cast_one, one_mul, valLtOne2, if_pos (by simp [subgroupAux_10])] at h1
      refine powMemSubmodDep (SigDep.valNonneg21 _) ?_ ?_ _ _
      · rw [map_sub, hSubfieldEq_8, ← sub_sub, e]
        exact Submodule.sub_mem _ (iU y) h1
      · rw [Nat.cast_sub hjE]
        linarith
    have normLePow : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ VecPow p (subgroupAux_11 ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (subgroupAux_10 κ i) (2 * intermediateFieldAux_2 k s))) := fun g =>
      submodSubfieldIffDep.2 ⟨hOT, h1f p _ _ _ _ _ _ (fun l _ => idealEq_2 (.inr (.inr (i, g))) l) subset_rfl
        (idx _ (by simp only [eisensteinSeriesUpperHalfPlane]))⟩
    refine Submodule.mem_sup_left (qMemSubmodSubfield_2 (normLePow _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact normLePow g
end Arithmetic.ConstTuple
end
end

section -- P.M70548
namespace Arithmetic.E
open modularCard
/-- 用derivativeConstant定义 constZeroA。 -/ def constZeroA : ℕ → ℕ := derivativeConstant ConstantFamily.comparisonConstantDiagonal auxiliaryConstant
/-- 用matrixBlockSize定义 A0A。 -/
def A0A : ℕ → ℕ → ℕ := matrixBlockSize constZeroA blockSize F.arithmeticAux_18 MonicCond.submodAux_50 MonicCond.inlAux_6 MonicCond.inlAux_18
/-- 以 arithmeticAux_246 A0A 定义此量。 -/ def smMat5 : ℕ → ℕ := arithmeticAux_246 A0A
/-- 记录与MvPMonic有关的约束。 -/ def MonicCondSubmodCond : Prop := MvPMonic MonicCond.submodAux_50 MonicCond.inlAux_6 MonicCond.inlAux_18
section
variable (hD : DepCardCond_2 ConstantFamily.comparisonConstantDiagonal) (hP : ConstantMCond auxiliaryConstant) (h₁ : ConstantMCondConstantMCond) (h₂ : ConstantCConstantHCond) (h₃ : ConstStmt) (hO : BlockSizeCardCond blockSize)
  (hF : NumFieldLmulCharpolyCond F.arithmeticAux_18) (hA : CardPrimeCond) (hc : MonicCondSubmodCond)
include hD hP h₁ h₂ h₃ hO hF hA hc
/-- 证明关于商的断言。 -/ theorem abcStatementRelativeInequalityAt_7 (d n : ℕ) : AbcStatement.RelativeAt d (1 / (n + 1)) (A0A d n) :=
  abcStatementRelativeInequalityAt_3 (derivativeConstantAux hD hP h₁ h₂ h₃) hO hF hA hc d n
/-- 证明关于商的断言。 -/
theorem abcStatementNaturalInequalityAt_7 (hN : NaturalInequalityAtOfLogRadicalBound) (n : ℕ) : AbcStatement.NaturalInequalityAt (1 / (n + 1)) (smMat5 n) :=
  hN n _ (abcStatementRelativeInequalityAt_7 hD hP h₁ h₂ h₃ hO hF hA hc 1 n)
/-- 证明 AbcStatement.ComputableRelativeAbc 等条件。 -/
theorem abcStatementComputableRelativeAbc_5 (continuousGtFderiv : Computable ConstantFamily.comparisonConstantDiagonal) (cBImpl : ComputableAuxConstantCond) (isAdicCompleteSpan : Computable blockSize) (cF : Computable₂ F.arithmeticAux_18)
    (cm : Computable MonicCond.inlAux_6) (mat23 : Computable MonicCond.inlAux_18) (hN : NaturalInequalityAtOfLogRadicalBound) : AbcStatement.ComputableRelativeAbc ∧ AbcStatement.ComputableNaturalAbc :=
  have isAdicIdeal2 : Computable₂ A0A := computableBlockSize_2 _ (cBImpl.2 _ _ continuousGtFderiv cBImpl.1) isAdicCompleteSpan cF cm mat23
  ⟨⟨A0A, isAdicIdeal2, abcStatementRelativeInequalityAt_7 hD hP h₁ h₂ h₃ hO hF hA hc⟩, smMat5, computableAux_25 isAdicIdeal2, abcStatementNaturalInequalityAt_7 hD hP h₁ h₂ h₃ hO hF hA hc hN⟩
end
end Arithmetic.E
end

section -- P.M26213
namespace Arithmetic.E
open modularCard AbcStatement
namespace LamStmt
/-- 将加法移到幂塔底层，证明数值只会增大。 -/ theorem towerBoundAux_2 (h y c : ℕ) : tower h y + c ≤ tower h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ tower h y := Nat.two_pow_pos _
    rw [tower, pow_add]
    nlinarith
/-- 对幂塔的层数归纳，证明它随初值单调。 -/ theorem monotoneTower (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : tower h y ≤ tower h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (towerBoundAux_2 h y c)
/-- 以初值给出幂塔的下界。 -/ theorem yLeTower (h y : ℕ) : y ≤ tower h y := by
  simpa using (Nat.le_add_left y _).trans (towerBoundAux_2 h 0 y)
/-- 用附加两层指数的幂塔作上界，并保留可调整的偏移量。 -/ def BelowA (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ tower h (y + c)
variable {h y c c' a b : ℕ}
/-- 增大偏移量时，原来的上界条件仍然成立。 -/ theorem BelowA.mono (ha : BelowA h y c a) (hc : c ≤ c') : BelowA h y c' a :=
  ha.trans (monotoneTower (h + 2) (Nat.add_le_add_left hc y))
/-- 较小的数沿用较大的数的幂塔界。 -/ theorem BelowA.lam2 (ha : BelowA h y c a) (hb : b ≤ a) : BelowA h y c b := hb.trans ha
/-- 把一次指数的上界嵌入两层指数的界。 -/ theorem belowAux (ha : a ≤ 2 ^ (y + c)) : BelowA h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (yLeTower (h + 1) _))
/-- 初值至少为二十时可吸收不超过二的二十次幂的常数。 -/ theorem belowBelow (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : BelowA h y 0 a :=
  belowAux (ha.trans (Nat.pow_le_pow_right two_pos hy))
/-- 以幂指数作为偏移量的增量，控制已有界的数的乘方。 -/ theorem BelowA.pow (ha : BelowA h y c a) (e : ℕ) : BelowA h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos (towerBoundAux_2 h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
/-- 取两个偏移量的最大值再加二，控制乘积。 -/ theorem BelowA.mul (ha : BelowA h y c a) (hb : BelowA h y c' b) : BelowA h y (max c c' + 2) (a * b) :=
  (BelowA.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).lam2
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
/-- 放宽公共的偏移量以控制和。 -/ theorem BelowA.add (ha : BelowA h y c a) (hb : BelowA h y c' b) : BelowA h y (max c c' + 2) (a + b) := by
  refine (BelowA.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).lam2
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
/-- 把偏移量并入初值，保持原幂塔不变。 -/ theorem BelowA.exp (ha : BelowA h y c a) : BelowA (h + 1) y c (2 ^ a) := Nat.pow_le_pow_right two_pos ha
/-- 证明 BelowA (h + 1) y c a。 -/ theorem BelowA.up (ha : BelowA h y c a) : BelowA (h + 1) y c a := ha.exp.lam2 Nat.lt_two_pow_self.le
/-- 逐步推得 BelowA (h + 1) y (max c c' + 2) (a ^ b)。 -/
theorem BelowA.belowMax (ha : BelowA (h + 1) y c a) (hb : BelowA h y c' b) : BelowA (h + 1) y (max c c' + 2) (a ^ b) :=
  (BelowA.mul (a := 2 ^ 2 ^ tower h (y + c)) le_rfl hb).exp.lam2
    ((Nat.pow_le_pow_left ha b).trans (pow_mul 2 _ b).ge)
/-- 证明 BelowA h (y + c) 0 a。 -/ theorem BelowA.isTranscendenceBasisA (ha : BelowA h y c a) : BelowA h (y + c) 0 a := ha
/-- 改写后证明 BelowA h y (c + c') a。 -/ theorem BelowA.belowAux_5 (ha : BelowA h (y + c) c' a) : BelowA h y (c + c') a := by
  rwa [BelowA, ← add_assoc]
variable (hy : 20 ≤ y) {k : ℕ} (hk : BelowA h y 0 k)
include hy hk
/-- 证明 BelowA h y 30 (blockSize k)。 -/ theorem belowBlockSize : BelowA h y 30 (blockSize k) := by
  have n := @belowBelow h y hy
  have k1A := hk.add (n 1)
  have k2A := hk.add (n 2)
  exact (((n 32).mul (k1A.pow 2)).mul (((((n 128).mul (k2A.pow 2)).mul (k2A.pow 5)).add ((n 16).mul (k2A.pow 5))).add
    ((n 16).mul (k1A.pow 3)))).mono (by decide)
/-- 证明关于和的断言。 -/ theorem belowConstantFamily_2 : BelowA (h + 1) y 80 (ConstantFamily.comparisonConstantDiagonal k) := by
  have n₀ := @belowBelow h y hy
  have n := @belowBelow (h + 1) y hy
  have b₀ := hk.pow 2
  have b := b₀.up
  have k' := hk.up
  have E := ((((n 100).mul (b.add (n 1))).mul k').mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul
    (((n 2).mul b).belowMax b₀)).mul k').add (n 1)))).mono (c' := 20) (by decide)
  have A := (((n 4).mul k').mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := ((((n 3).belowMax ((n₀ 25).add b₀)).mul (E.belowMax (b₀.add (n₀ 2)))).belowMax ((n₀ 8).mul (hk.pow 2))).mono
    (c' := 30) (by decide)
  have Y := ((((((n 7).mul k').mul H).mul b).mul (E.pow 3)).mul (A.pow 2)).mono (c' := 50) (by decide)
  exact (((((((n 100).mul b).mul k').mul (E.pow 3)).mul A).mul (Y.belowMax ((n₀ 2).mul b₀))).add (n 100)).mono (by decide)
/-- 证明关于和的断言。 -/ theorem belowConstantM : BelowA (h + 3) y 100 (constantM ConstantFamily.comparisonConstantDiagonal auxiliaryConstant k) := by
  have n := @belowBelow (h + 1) y hy
  have D := (belowConstantFamily_2 (le_add_right hy) ((belowBelow hy 20).mul (hk.pow 4)).isTranscendenceBasisA).belowAux_5
  exact (((n 100000).mul (((n 2).mul hk.up).mul D)).add (n 100000)).exp.exp.mono (by decide)
/-- 证明 BelowA (h + 6) y 130 (constZeroA k)。 -/ theorem belowConstantZero : BelowA (h + 6) y 130 (constZeroA k) := by
  have n := @belowBelow (h + 6) y hy
  have S : BelowA (h + 3) y 12 (ConstTuple.constantSizeC (1000 * k ^ 8)) :=
    (((belowBelow hy 1000).mul (hk.pow 8)).add (belowBelow hy 4)).exp.exp.exp.mono (by decide)
  have M := (belowConstantM (le_add_right hy) S.isTranscendenceBasisA).belowAux_5
  exact ((((n (10 ^ 4)).mul (hk.up.up.up.up.up.up.pow 8)).mul
    (((M.add (n 1)).mul S.up.up.up).add (n 1))).pow 2).mono (by decide)
omit hy hk
/-- 给出 MonicCond.inlAux_14 S N + 1 的上界。 -/ theorem monicCondLePow (S N : ℕ) : MonicCond.inlAux_14 S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S with
  | zero => simp [MonicCond.inlAux_14]
  | succ S ih =>
    rw [MonicCond.inlAux_14, Function.iterate_succ_apply', pow_succ 2, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    rw [MonicCond.inlA2, MonicCond.inlAux_14]
    nlinarith
/-- 借助整数运算证明关于BelowA的断言。 -/ theorem belowLamEq (d t : ℕ) : BelowA 7 (lamE MonicCond.submodAux_50 d t) 300 (A0A d t) := by
  have e : lamE MonicCond.submodAux_50 d t = 100 * lamEqMatrix d t := by rw [lamE, lamEqMatrix, MonicCond.submodEq_49]; ring
  have h1 := unfoldLe d t
  have h2 := mulBoundAux_88 d t
  rw [A0A, matrixBlockSize, lamEqBlockSize, matrixAux_63]
  -- 用 l 代表上式，随后只需处理这个新变量。
  generalize lamE MonicCond.submodAux_50 d t = l at e ⊢
  generalize lamEqMatrix d t = r at e h1 h2 ⊢
  have hy : 20 ≤ l := by omega
  have n₀ := @belowBelow 0 l hy
  have n := @belowBelow 1 l hy
  have L : BelowA 0 l 0 l := belowAux Nat.lt_two_pow_self.le
  have R : BelowA 0 l 0 r := L.lam2 (by omega)
  have D : BelowA 0 l 0 d := L.lam2 (by omega)
  have m0 : 2 * MonicCond.inlAux_6 l ≤ 2 ^ (l + 8) := by
    have : 4 ^ ((l + 6 + 1) / 2) ≤ 2 ^ (l + 7) := by
      rw [show 4 = 2 ^ 2 from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [MonicCond.inlAux_6, MonicCond.mBImpl, MonicCond.boundedDegreeMvPoly_6, pow_succ]
    omega
  have M : BelowA 0 l 8 (MonicCond.inlAux_6 l) := belowAux (by omega)
  have T := (n₀ 8).mul ((M.add (n₀ 1)).pow 2)
  have S : BelowA 0 l 8 (2 ^ (2 * MonicCond.inlAux_6 l)) := Nat.pow_le_pow_right two_pos m0
  have κ : BelowA 1 l 30 (MonicCond.inlAux_18 l + 1) :=
    (((((n₀ 2).mul (T.mul (L.add (n₀ (MonicCond.isAdicIdeal2 + 2) (by decide))))).add (n₀ 1)).up.belowMax S).lam2 (monicCondLePow _ _)).mono
      (by decide)
  have K : BelowA 1 l 40 (powEqMul d r MonicCond.submodAux_50 l (MonicCond.inlAux_6 l) (MonicCond.inlAux_18 l)) :=
    ((((n 100).mul D.up).mul (R.up.pow 4)).mul ((T.mul ((L.add (n₀ MonicCond.submodAux_50 (by decide))).add (n₀ 1))).up.add
      ((((n 8).mul D.up).belowMax (D.add (n₀ 1))).mul κ))).mono (by decide)
  have O := (belowBlockSize (le_add_right hy) K.isTranscendenceBasisA).belowAux_5
  have B := (belowConstantZero (le_add_right hy) O.isTranscendenceBasisA).belowAux_5
  have C : BelowA 0 l 20 (r * F.arithmeticAux_18 d r) :=
    (R.mul ((n₀ 100).mul (((n₀ 100).mul ((D.add (n₀ 1)).pow 3)).add ((D.add (n₀ 1)).mul (R.pow 4))))).mono (by decide)
  have one := @belowBelow 7 l hy 1
  exact (((C.up.up.up.up.up.up.up.add B).add ((B.add one).mul O.up.up.up.up.up.up)).add one).mono (by decide)
/-- 给出 lamE MonicCond.submodAux_50 d t + 302 的上界。 -/ theorem lamEqLePow_2 (d t : ℕ) : lamE MonicCond.submodAux_50 d t + 302 ≤ 2 ^ (d + 14) * (t + 2) := by
  have h : 0 < 2 ^ d * (t + 2) := by positivity
  have e : lamE MonicCond.submodAux_50 d t = 8800 * (2 ^ d * (t + 2)) := by rw [lamE, MonicCond.submodEq_49]; ring
  have e' : 2 ^ (d + 14) * (t + 2) = 16384 * (2 ^ d * (t + 2)) := by ring
  omega
end LamStmt
open LamStmt
/-- 逐步推得 A0A d n ≤ tower 9 (2 ^ (d + 14) * (n + 2))。 -/ theorem towerBoundAux_4 (d n : ℕ) : A0A d n ≤ tower 9 (2 ^ (d + 14) * (n + 2)) :=
  le_trans (belowLamEq d n) (monotoneTower 9 ((Nat.add_le_add_left (by decide) _).trans (lamEqLePow_2 d n)))
/-- 借助整数运算证明 smMat5 n ≤ tower 10 (2 ^ 15 * (n + 2))。 -/ theorem towerBoundAux_22 (n : ℕ) : smMat5 n ≤ tower 10 (2 ^ 15 * (n + 2)) := by
  have h3 : BelowA 8 (lamE MonicCond.submodAux_50 1 n) 2 3 := belowAux (by rw [pow_add]; have := Nat.two_pow_pos (lamE MonicCond.submodAux_50 1 n); omega)
  exact le_trans ((h3.belowMax (belowLamEq 1 n)).mono (c' := 302) (by decide)) (monotoneTower 10 (lamEqLePow_2 1 n))
/-- 逐步推得条件 RelativeAbcWithCoarseTower。 -/
theorem relativeAbcWithCoarseTower (h : ∀ d n : ℕ, RelativeAt d (1 / (n + 1)) (A0A d n)) : RelativeAbcWithCoarseTower := fun d n F _ _ hF x h0 h1 =>
  (h d n F hF x h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (towerBoundAux_4 d n)) (zero_le_one.trans (oneBound_5 F))))
/-- 逐步推得条件 NaturalAbcWithCoarseTower。 -/
theorem naturalAbcWithCoarseTower (h : ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (smMat5 n)) : NaturalAbcWithCoarseTower := fun n a b c ha hb hab e =>
  (h n a b c ha hb hab e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (towerBoundAux_22 n)) (by positivity))
end Arithmetic.E
end

section -- P.M98974
open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCond
open APF.PPM.WCP
/-- 用存在条件刻画与和式有关的性质。 -/ def ArithMonicCondCond_4 (n q c m l : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ T : ℕ, (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
    (q : ℝ≥0∞) * (∑ i : Fin n, WVD.eNNRealLeMetric (m := m) x (WVD.wittVector_10 p) (fun a => WVD.ProjH.wt (WVD.wittVector_8 p i) a < l * T)
      + ∑ i : Fin n, WVD.eNNRealLeMetric (m := m) x (WVD.wittVector_10 p) (fun a => (l + c) * T < WVD.ProjH.wt (WVD.wittVector_8 p i) a)
      + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, WVD.eNNRealLeMetric (m := m) x (WVD.wittVector_18 p)
          (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < WVD.ProjH.wt (WVD.wyA p i0) a))
    < WVD.eNNRealLeMetric (n := n) (m := m) x (WVD.wittVector_10 p) (fun _ => True)
/-- 规定乘方所需满足的全称条件。 -/ def ArithMonicCondCond_6 (n q b c' : ℕ) : Prop :=
  8 * q * n ≤ 2 ^ b → 8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) ≤ 2 ^ c' → ∀ l : ℕ, ArithMonicCondCond_4 n q (b + 1 + 2 * c') (mBImpl b l) l
/-- 要求满足 ArithMonicCondCond_6 n q b c'。 -/ def LiftCountCond : Prop := ∀ n q b c' : ℕ, ArithMonicCondCond_6 n q b c'
/-- 要求存在 P 使 WVD.elim2 B' m (l * T) ((l + c) * T) T P。 -/ def PrimeCharPCond_189 (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P, WVD.elim2 B' m (l * T) ((l + c) * T) T P
/-- 要求满足 PrimeCharPCond_189 n q c m l。 -/ def ArithMonicCondCond_3 : Prop := ∀ n q c m l : ℕ, ArithMonicCondCond_4 n (q + 1) c m l → PrimeCharPCond_189 n q c m l
/-- 要求存在 P 使 P ≠ 0。 -/ def PrimeInfiniteCond_3 (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r T : ℕ), r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ sm14 p K m r l T s
/-- 要求满足 PrimeInfiniteCond_3 (c + 2) m l。 -/ def ArithMonicCondCond_2 : Prop := ∀ c m l : ℕ, PrimeCharPCond_189 2 3 c m l → PrimeInfiniteCond_3 (c + 2) m l
/-- 要求存在 h 使 h ≠ 0。 -/ def PrimeCharPCond_46 (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p → ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : psIdl K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ smDep2 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ grpOver p dep K h ∈ idealDep p (2 * S) Q
/-- 要求满足 PrimeCharPCond_46 S N₁ (inlAux_14 S N₁)。 -/ def FacMonic2 : Prop := ∀ S N₁ : ℕ, PrimeCharPCond_46 S N₁ (inlAux_14 S N₁)
/-- 要求满足 modularCard.IsDomIsUnit (s + 1) l m κ。 -/
def MonicCondCond_2 : Prop := ∀ s m l κ : ℕ, PrimeInfiniteCond_3 s m l → PrimeCharPCond_46 (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
  modularCard.IsDomIsUnit (s + 1) l m κ
end Arithmetic.E.MonicCond
end
end

section -- P.M40608
open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCond.ExpBd
open Arithmetic.E.MonicCond
open WVD WVD.Count
/-- 用反证法证明条件 LiftCountCond。 -/ theorem arithmeticBddDegree : LiftCountCond := by
  intro n q b c' hb hc' l p hp T hT
  classical
  have h1 : l + b ≤ 2 * ((l + b + 1) / 2) := by omega
  have h2 : 2 * ((l + b + 1) / 2) ≤ l + b + 1 := by omega
  unfold mBImpl at hT ⊢
  generalize (l + b + 1) / 2 = h at h1 h2 hT ⊢
  set m := 4 ^ h - 1 with hm
  have h4 : m + 1 = 4 ^ h := by have := Nat.one_le_pow h 4 (by norm_num); omega
  have h4Impl : (4 : ℕ) ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
  have hT0Aux : 0 < T := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos hp _)) hT
  set z : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((1 : ℝ) / ((2 * T : ℕ) : ℝ)) with ratFunc_83
  have hz : z ^ (2 * T) = 2⁻¹ := by
    rw [ratFunc_83, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have : (1 : ℝ) / ((2 * T : ℕ) : ℝ) * ((2 * T : ℕ) : ℝ) = 1 := by
      rw [div_mul_cancel₀]; exact_mod_cast (by omega : 2 * T ≠ 0)
    rw [this, ENNReal.rpow_one]
  have hz0Aux : 0 < z := ENNReal.rpow_pos (by simp) (by simp)
  have hz1Aux : z < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num))
    (div_pos one_pos (by exact_mod_cast (by omega : 0 < 2 * T)))
  have hx0 : 0 < z ^ 2 := pos_iff_ne_zero.2 (pow_ne_zero 2 hz0Aux.ne')
  have hx1 : z ^ 2 < 1 := pow_lt_one₀ (by positivity) hz1Aux two_ne_zero
  have hxTAux : (z ^ 2) ^ T = 2⁻¹ := by rw [← pow_mul]; exact hz
  obtain ⟨hF0, hFtImpl⟩ := valueNeZero_59 (n := n) (m := m) hp hx1
  set F := eNNRealLeMetric (n := n) (m := m) (z ^ 2) (wittVector_10 p) (fun _ => True) with hArgEq
  refine ⟨z ^ 2, hx0, hx1, ?_⟩
  have t1 : ∀ i : Fin n, 2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => a.wt (wittVector_8 p i) < l * T) ≤ 2 * F := by
    intro i
    have hl := addGeMul (l := l) hp hxTAux hT i
    apply equivEqZero l
    have hc : (2 : ℝ≥0∞) ^ (l + b) ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
      have : 2 ^ (l + b) ≤ m + 2 := by
        calc 2 ^ (l + b) ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) h1
          _ = m + 1 := by rw [h4, h4Impl]
          _ ≤ m + 2 := by omega
      exact_mod_cast this
    calc 2 ^ l * (2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T))
        = 2 ^ (l + b) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T) := by
          rw [pow_add, mul_assoc]
      _ ≤ ((m + 2 : ℕ) : ℝ≥0∞) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T) := by gcongr
      _ ≤ 2 * 2 ^ l * F := hl
      _ = 2 ^ l * (2 * F) := by ring
  have t2 : ∀ i : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) ≤ 2 * F := by
    intro i
    have hu := mat88 (u := h + c') hp hz h4.le i
    apply equivEqZero h
    have hmono := sumLeSumOfSubsetOfNonnegLogNonnegLe (m := m) (z ^ 2) (wittVector_10 p)
      (A := fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))
      (B := fun a => 2 * (h + c') * T < a.wt (wittVector_8 p i)) (fun a ha => lt_of_le_of_lt (by
        calc 2 * (h + c') * T = 2 * h * T + 2 * c' * T := by ring
          _ ≤ (l + b + 1) * T + 2 * c' * T := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T := by ring) ha)
    calc 2 ^ h * (2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)))
        = 2 ^ (h + c') * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) := by rw [pow_add, mul_assoc]
      _ ≤ 2 ^ (h + c') * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => 2 * (h + c') * T < a.wt (wittVector_8 p i)) := by gcongr
      _ ≤ 2 * 2 ^ h * F := hu
      _ = 2 ^ h * (2 * F) := by ring
  have hcast : ((m + 1 : ℕ) : ℝ≥0∞) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
    have : (m + 1) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
      rw [h4, h4Impl, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num)
        (le_of_le_of_eq (Nat.mul_le_mul_right n h2) (by ring))
    exact_mod_cast this
  have t3A : ∀ (e : Fin n → ℕ) (i0 : Fin n), 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))
      ≤ (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
    intro e i0
    set E := ∑ i, e i with hE
    have hu := wittVector_35 (u := h + c' + E) (l := l) hp hz h4.le i0
    have hmono := sumLeSumOfSubsetOfNonnegLogNonnegLe (m := m) (z ^ 2) (wittVector_18 p)
      (A := fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (wyA p i0))
      (B := fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (wyA p i0))
      (fun a ha => ⟨ha.1, lt_of_le_of_lt (by
        calc 2 * (h + c' + E) * T = 2 * h * T + (2 * c' * T + 2 * T * E) := by ring
          _ ≤ (l + b + 1) * T + (2 * c' * T + 2 * T * E) := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T + 2 * T * E := by ring) ha.2⟩)
    set S := eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (wyA p i0)) with hS
    have hE2Aux : 2 ^ E * (2 ^ c' * S) ≤ 2 * 2 ^ ((b + 1) * n) * F := by
      apply equivEqZero (h + l * n)
      calc 2 ^ (h + l * n) * (2 ^ E * (2 ^ c' * S)) = 2 ^ (h + c' + E) * 2 ^ (l * n) * S := by ring
        _ ≤ 2 ^ (h + c' + E) * 2 ^ (l * n) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (wyA p i0)) := by
          gcongr
        _ ≤ 2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * F := hu
        _ ≤ 2 * 2 ^ h * (2 ^ (l * n) * 2 ^ ((b + 1) * n)) * F := by gcongr
        _ = 2 ^ (h + l * n) * (2 * 2 ^ ((b + 1) * n) * F) := by ring
    calc 2 ^ c' * S = (2⁻¹) ^ E * (2 ^ E * (2 ^ c' * S)) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
      _ ≤ _ := by gcongr
  have s1 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => a.wt (wittVector_8 p i) < l * T)) ≤ F := by
    apply equivEqZero b
    calc 2 ^ b * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T)))
        = 4 * q * ∑ i : Fin n, 2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T) := by rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t1 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ b * F := by gcongr; exact_mod_cast hb
  have s2 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))) ≤ F := by
    apply equivEqZero c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))))
        = 4 * q * ∑ i : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t2 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ c' * F := by
          gcongr
          exact_mod_cast le_trans (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
            (Nat.le_mul_of_pos_right _ (by positivity))) hc'
  have s3A : 4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))) ≤ F := by
    apply equivEqZero c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2)
          (wittVector_18 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))))
        = 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2)
          (wittVector_18 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0)) := by
          simp_rw [← Finset.mul_sum]; rw [ENNReal.tsum_mul_left]; ring
      _ ≤ 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
          gcongr 4 * q * ?_
          exact ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i0 _ => t3A e i0
      _ = 4 * q * (n * (2 * 2 ^ ((b + 1) * n) * F) * ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun e => by ring
      _ = ((8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) : ℕ) : ℝ≥0∞) * F := by
          rw [sumEqPow_3]; push_cast; ring
      _ ≤ 2 ^ c' * F := by gcongr; exact_mod_cast hc'
  have key := add_le_add (add_le_add s1 s2) s3A
  have ltTransPolyEqLt : 3 * F < 4 * F := by
    rw [mul_comm 3, mul_comm 4]; exact ENNReal.mul_lt_mul_right hF0 hFtImpl (by norm_num)
  -- 假设相反的条件 hNeA，以下推出矛盾。
  by_contra hNeA
  push Not at hNeA
  have : 4 * F ≤ 3 * F := by
    calc 4 * F ≤ 4 * ((q : ℝ≥0∞) * (∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T)
        + ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0)))) := by
          gcongr
      _ = _ := by ring
      _ ≤ F + F + F := key
      _ = 3 * F := by ring
  exact absurd ltTransPolyEqLt (not_lt.2 this)
end Arithmetic.E.MonicCond.ExpBd
end
end

section -- P.M60974
open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCond.ExpBd
open Arithmetic.E.MonicCond
open WVD WVD.EmbDomainInjectiveTsumSumTheory in
/-- 逐步推得条件 ArithMonicCondCond_3。 -/ theorem outPrime_3 : ArithMonicCondCond_3 := by
  classical
  intro n q c m l hm p _ T hT k _ _ B'
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := actEqY (A := ProjH n m) (C := Option (Fin q) × IsCMCond_2 p n m l c T)
    (k := k) (fun a => a.wt (wittVector_10 p)) (fun cc => subMemL p n m l c T cc.2) hx0 hx1
    (by rw [isCMCondEqSum]; simpa [eNNRealLeMetric] using hx)
    (fun cc a' => algebraMapLeMul p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => subMembershipBound_2 _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T (B' b) cc a) = 0 := fun b cc => hu (some b, cc)
  refine ⟨starRingEndEqPadicAlgCl u, valueNeZero_61 hu0, supportedMembership_4 u, ?_, fun b i => polynomialCondArith (hsome b) i,
    fun b e i0 i => arithmeticActionChart (B' b) e i0 i (insertGtMul (hsome b) i), fun b e i0 => polynomialCondArith_2 (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := supEqEqD (supportedMembership_4 u) hd
  have hupAux : ∀ i, a.wt (wittVector_8 p i) ≤ (l + c) * T := fun i => by
    have := polynomialCondArith hnone i (supId a) (by rwa [arEqEval, depEqQ])
    rwa [finsuppEq_24] at this
  rw [finsuppEq_24, depEqSum]
  calc ∑ i, a.wt (wittVector_8 p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => hupAux i
    _ = n * ((l + c) * T) := by simp
open APF.PPM.WCP in
/-- 逐步推得条件 ArithMonicCondCond_2。 -/ theorem mulLeMulRightMatrix : ArithMonicCondCond_2 := by
  intro c m l hm p _ K _ _ _ r T hr hT
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (XNeZeroWt.mat227 (WittVector p K))
  obtain ⟨Q, rfl⟩ := XNeZeroWt.elimInrIffLab hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hT0Aux : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), pMemSm.2 ⟨fun i => depIffSupp.2 fun a ha => ?_, ?_⟩⟩
  · have hupAux := hP.up 0 i
    rw [show XNeZeroWt.mat227 (WittVector p K) 0 = 1 from rfl, WVD.arEqEval, WVD.depEqQ] at hupAux
    have hinj : Function.Injective fun v : inrE (depA 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hupAux _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [XNeZeroWt.finsuppEq_14, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · intro v e he torsionPoints_2
    refine smIffSig.2 fun I a ha => ?_
    have h := XNeZeroWt.addLeSuccPos hP v (Nat.not_dvd_of_pos_of_lt he (torsionPoints_2.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) := mul_nonneg hT0Aux (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [XNeZeroWt.sum14, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith
end Arithmetic.E.MonicCond.ExpBd
end
end

section -- P.M95937
namespace Arithmetic.ConstTuple
/-- 证明 CardConstantSizeCCond constantSizeC。 -/ theorem constantSizeCAux_8 (h : CardMvPolyCond_6) : CardConstantSizeCCond constantSizeC :=
  constantSizeCAux_4 coeffEqConstantCoeff depSubmodDep depAux_27 coeffEq_3 (constantSizeCAux_2 arithmeticConstantTuple_3) oneLePow_2 cardConstantSizeC_2 leTransMulNonneg hkOneLeCast ltOfLtOfLeUnfold mvPolyCastRingHom h sizedSupLeSupRight_2 hcongSupEq valuePosOneNeZero hcongAux arithmeticConstantTuple_3
/-- 证明 CardConstantSizeCCond constantSizeC。 -/ theorem constantSizeCAux_3 : CardConstantSizeCCond constantSizeC := constantSizeCAux_8 sizedSupLeSupRight
end Arithmetic.ConstTuple
end

section -- P.M01952
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
/-- 用多项式估计证明条件 MonicReduction。 -/ theorem monicCondInl : MonicReduction := by
  intro hc l
  have hpc : E.MonicCond.PrimeInfiniteCond_3 (E.MonicCond.isAdicIdeal2 + 2) (E.MonicCond.inlAux_6 l) l :=
    E.MonicCond.ExpBd.mulLeMulRightMatrix _ _ _ (E.MonicCond.ExpBd.outPrime_3 2 3 _ _ _ (E.MonicCond.ExpBd.arithmeticBddDegree 2 4 E.MonicCond.boundedDegreeMvPoly_6 E.MonicCond.mvPolyBound
      (by norm_num [E.MonicCond.boundedDegreeMvPoly_6]) (by norm_num [E.MonicCond.boundedDegreeMvPoly_6, E.MonicCond.mvPolyBound]) l))
  refine hc (E.MonicCond.isAdicIdeal2 + 2) (E.MonicCond.inlAux_6 l) l (Nat.succ_pos _) fun p _ K _ _ _ r hr => ?_
  exact hpc p K r _ hr (by nlinarith)
end Arithmetic.WittVan
end
end

section -- P.M85002
noncomputable section
namespace Arithmetic.WittVan
/-- 由 elim 推出 FactorialCond。 -/ theorem supportNonemptySubmod : FactorialCond := submodDistinctSupportNonempty elim
/-- 证明关于MvPMonic的断言。 -/ theorem monicCondSubmod : MvPMonic E.MonicCond.submodAux_50 E.MonicCond.inlAux_6 factorialAux_7 := monicCondInl supportNonemptySubmod
/-- 证明 PrIsCl3 d。 -/ theorem arithmeticAux_132 (d : ℕ) : PrIsCl3 d := by
  have hp := hshiftHcoeff (mvPPoly6 mvPMvP asSumMem leftNeZeroRightNeZeroMul2
    (hnormHcomapEq cardinalLeMvP finIffFg)) coeffZero
  have hz := hdropHstart hp (dvdTwo suppSubalg leftNeZeroRightNeZeroMul2 idealSubsetSpan wtFinsupp
    hp baseEqAddLe (outPr5 wtFinsupp) pushNot2)
  exact wittSupp amEquiv (leNonneg hz baseEqAddLe elimInrPoly) d
end Arithmetic.WittVan
end
end

section -- P.M39848
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.Sized
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
open Arithmetic.E Arithmetic.E.ConstStmt
/-- 规定有限类型的基数所需满足的全称条件。 -/ def CardMvPolyCond_6 : Prop := PrimeDepCond_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) → CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : ProjH (fun _ : κ => n)) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) (DA : ℝ),
      3 * intermediateFieldAux_2 k s * N < idlEqP p 1 B → A ∈ smDep p _ _ 1 DA → k * idlEqP p 1 B + DA < N →
      IsSuppBelow p N y' (singleLe κ n i ⊓ natAddZeta κ n) (supId (κ := κ) (φ := φ) (s := s) p n
        (ev (ResGeo.PFC p) (fun _ : κ => n) (fun c => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c))
          (monomial B 1)) * A)
/-- 规定有限类型的基数所需满足的全称条件。 -/ def CardMvPolyCond_7 : Prop := PrimeDepCond_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ), (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) (DA : ℝ),
      0 ≤ gg → (gg + 3 * intermediateFieldAux_2 k s) * N < E → A ∈ smDep p _ _ 1 DA → k * (E : ℝ) + DA < N →
      IsSuppBelow p N y' (singleLe κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + intermediateFieldAux_2 k s)))
        (supId (κ := κ) (φ := φ) (s := s) p n (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)
/-- 用存在条件刻画与有限类型的基数有关的性质。 -/ def CardMvPolyCond_8 : Prop := PrimeDepCond_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ), CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : psIdl (ResGeo.PFC p) (fun _ : ι => n)) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) (ElimCardValSubringCond DA : ℝ),
      0 < (i : ℕ) → C ∈ smDep p _ _ 1 ElimCardValSubringCond → A ∈ smDep p _ _ 1 DA → ElimCardValSubringCond + DA < N →
      ∃ S : Finset (ProjH (fun _ : ι => n)), (∀ J ∈ S, idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N ∧
          subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈ smDep p _ _ 1 ElimCardValSubringCond ∧
          ∀ i' : Fin s, i' < i → subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈
              smDep p _ _ (valLtOne2 (subgroupAux_10 κ i')) (2 * intermediateFieldAux_2 k s * N)) ∧
        IsSuppBelow p N y' (singleLe κ n i) (supId (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) * A)
variable [CardAbs]
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
/-- 规定商所需满足的全称条件。 -/ def MaxSubgroupCond (x : CardZModCond ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + eCImpl k / k ≤ maxSubgroup x l ∧ (maxSubgroup x l : ℝ) ≤ τ l + eCImpl k / k + 3 / CardAbs.sz k) ∧ (∀ i : Fin s, γ i + 2 * eCImpl k ≤ subEvalEq x i)
open Classical in
/-- 规定和式所需满足的全称条件。 -/ def HeightGap (x : CardZModCond ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, intermediateFieldAux_14 k s (i + 1) (subEvalEq x i) + mvPolyBound k s (i + 1) * eCImpl k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) ≤ mvPolyBound k s (i + 1) * (k : ℝ) ^ 2 / 3)
end
/-- 要求 k < CardAbs.sz k 等条件。 -/ def CardSubgroupElimCond : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ φ n s k →
  k < CardAbs.sz k ∧ ∀ x : CardZModCond ι φ s k, (subgroupElim_2 ι κ φ n s k x).ArBd
/-- 要求存在 x 使 MaxSubgroupCond x g τ γ。 -/
def CardCond_14 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (natIdealEq_2 : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ natIdealEq_2 j f ∧ natIdealEq_2 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * natIdealEq_2 j f) →
    ∃ x : CardZModCond ι φ s k, MaxSubgroupCond x g τ γ ∧ HeightGap x (fun i f => natIdealEq_2 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (CardAbs.sz k : ℝ) ≤ natIdealEq_2 i f)
/-- 用存在条件刻画与有限类型的基数有关的性质。 -/ def CardMvPolyCond : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ), MaxSubgroupCond x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    CardAbs.sz k < p → (CardAbs.sz k : ℝ) ≤ N → N ^ 3 ≤ p → CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (max6 k s (i + 1) N) → psIdl (ResGeo.PFC p) (fun _ : ι => n)),
      (∀ a, P a ∈ submodSubfield_8 p n k (fun c => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c)) τ γ
          (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s), R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
        R ∈ smDep p _ _ 1 (intermediateFieldIoc_2 k s (i + 1) * N) →
        ∃ h : (∏ a, supId (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ smDep5 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) N,
          (⟨_, h⟩ : smDep5 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) N) ∈ smSm3 p (subgroupAux_11 ι κ φ n s) N y' (sgElim κ n x i)
/-- 要求以 arTuple k s i / CardAbs.sz k 为上界。 -/
def evalDistinct_5 : Prop := MvPolyAlgNumbers → PrimeDepCond_5 → C2Impl → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (x : CardZModCond ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ) (dp : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ), (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    CardAbs.sz k < p → (CardAbs.sz k : ℝ) ≤ N → N ^ 3 ≤ p → CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → HeightGap x dq → (subgroupElim_2 ι κ φ n s k x).RulesSumCond_2 p N y' dp →
    ∀ i : Fin s, comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (sgElim κ n x i) ≤ arTuple k s i / CardAbs.sz k
/-- 要求满足 NullSF n s k p z ρ u g τ γ。 -/
def EvalDistinctCardCond : Prop := MvPolyAlgNumbers → PrimeDepCond_11 → PrimeDepCond_5 → C2Impl → CardMvPolyCond → evalDistinct_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ) (dp : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ), (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    CardAbs.sz k < p → (CardAbs.sz k : ℝ) ≤ N → N ^ 3 ≤ p → CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → HeightGap x dq → (subgroupElim_2 ι κ φ n s k x).RulesSumCond_2 p N y' dp →
    MaxSubgroupCond x g τ γ → NullSF n s k p z ρ u g τ γ
/-- 规定有限类型的基数所需满足的全称条件。 -/ def CardPrimeCond_2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    MaxSubgroupCond x g τ γ → (CardAbs.sz k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → psIdl (ResGeo.PFC p) (fun _ : ι => n)),
    (m : ℝ) ≤ mvPolyBound k s (i + 1) * N → (∀ a, P a ∈ smDep p _ _ 1 k ⊓ smDep p _ _ τ (γ i)) →
    ∀ R : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s), R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
      (∏ a, supId (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        smDep6 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (fun l => (subgroupAux_25 κ x i l : ℝ)) (intermediateFieldAux_14 k s (i + 1) (subEvalEq x i) * N)
/-- 要求满足 CardMvPolyCond。 -/
def ArithConstantTupleCond : Prop := PrimeDepCond_5 → CardPrimeCond_2 → MvPolyPrimeCond_2 → CardMvPolyCond_6 → CardMvPolyCond_7 → CardMvPolyCond_8 → CardMvPolyCond
/-- 要求 (subgroupElim_2 ι κ φ n s k x).τ l ≤ 1。 -/
def SubgroupElimCond : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (x : CardZModCond ι φ s k), 1 ≤ k →
  ∀ l, (subgroupElim_2 ι κ φ n s k x).τ l ≤ 1
/-- 规定对数所需满足的全称条件。 -/ def CardMvPoCond : Prop := MvPolyCardCond_23 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ φ n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : CardZModCond ι φ s k), (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ intHt (w j f) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) → ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) * (intHt (y l) - e l * Real.log q) ≤ J) →
    (∀ i, CharZeroH k ((Q + 1) * CardAbs.sz k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) → MaxSubgroupCond x g τ γ →
    AdmRules (subgroupElim_2 ι κ φ n s k x) Q J q (elimTraceEnd_4 (s := s) (k := k) n y w ρ pl) (elimTraceEnd_5 (s := s) (k := k) n e pl)
end Arithmetic.ConstTuple.Sized
end
end

section -- P.M70878
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.Sized
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
/-- 用归纳法证明 q ∈ smSm3 p dep N y (sm6.sm45 x₀ l)。 -/
private theorem qMemSubmodSubmod {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : smDep5 p dep (ResGeo.PFC p) N} (x₀ : sm6 (IhCases ι V)) (l : List (sm6 (IhCases ι V)))
    (h0 : q ∈ smSm3 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ smSm3 p dep N y w) : q ∈ smSm3 p dep N y (sm6.sm45 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ smSm3 p dep N y a ⊓ smSm3 p dep N y (sm6.sm45 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩
/-- 给出 subgroupAux_11 ι κ φ (m + 1) s t 的上界。 -/ private theorem depthLeMin {ι κ φ : Type} {m s : ℕ} : ∀ t, subgroupAux_11 ι κ φ (m + 1) s t ≤ m + 1 := by
  intro t
  unfold subgroupAux_11
  split <;> omega
open OfDvdSumNonposTheory in
/-- 分情况证明条件 CardMvPolyCond_6。 -/ theorem sizedSupLeSupRight : CardMvPolyCond_6 := by
  intro hcongAux_6 ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ hcong i B A DA hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (sgA ι κ φ s)) l, 0 ≤ valLtOne2 T l := fun T l => by unfold valLtOne2; split_ifs <;> norm_num
  have hmodAux : ∀ v l, eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ subgroupAux_11 ι κ φ n s l] := fun v l =>
    ((hcong v l).symm).of_dvd (pow_dvd_pow _ (addBound_32 hn l))
  rw [← subfieldEqSupEq_2 p ρ B, mulEqSupp2 _ _ A (fun a => intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_12 κ)) a)]
  set G := ev (ResGeo.PFC p) (fun _ : κ => n) (sinA κ n p) (monomial B 1) with hG
  set σ := ev (ResGeo.PFC p) (depAux_75 κ n) (subfieldSubgroup_3 (n := n) φ s p ρ) with hσ
  have hdegAux : ∀ a ∈ G.support, idlEqP p (valLtOne2 (Finset.univ : Finset (Bool × κ))) a = idlEqP p 1 B := fun a ha => by
    have e1 : idlEqP p (1 : κ → ℝ) B = idlEqP p (valLtOne2 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [valLtOne2]
    rw [e1, finsuppEq_92 (p := p) (dep := depAux_75 κ n) (n := n) (fun _ => le_rfl) _ a,
      finsuppEq_92 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, finsuppEq_63 p B a ha]
  have hOT : ∀ S : Finset (ProjH (depAux_75 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ smDep5 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) N := fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := subfieldSubfieldSubgroup_3 (φ := φ) (s := s) p hn hk ρ hρ a
      rw [hdegAux a (hS ha)] at h1
      have h2 := mulDep (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact depIffSupp4.2 fun b hb => (depIffSupp.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_12 κ)) a), G.coeff a • σ (monomial a 1) * A ∈
      smDep4 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) (y' (.inl ())))
        (valLtOne2 (subgroupAux_29 (ι := ι) (φ := φ) (s := s) κ)) (intermediateFieldAux_2 k s * N) := by
    refine hcongAux_6 p (subgroupAux_11 ι κ φ n s) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inl ())) (y' (.inl ())) _ _ (intermediateFieldAux_2 k s * N)
      (fun l _ => hmodAux _ l) subset_rfl ?_
    have h0 : wittVec2 p (ResGeo.PFC p) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inl ())) = 0 :=
      funext fun l => by simp [wittVec2, eisensteinSeriesUpperHalfPlane]
    rw [h0, depE9]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ha2Aux := (Finset.mem_filter.1 ha).2
    have h1 := subfieldSubfieldSubgroup_4 (φ := φ) (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ smDep7 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p)
        (valLtOne2 (subgroupAux_29 (ι := ι) (φ := φ) (s := s) κ)) (intermediateFieldAux_2 k s * N) :=
      depIffSupp5.2 fun b hb => ha2Aux.trans_le (depIffSupp3.1 h1 b hb)
    have h3 := mulDep6 h2 (depIffSupp3.2 fun b _ => degNonneg (hω _) b : A ∈ smDep3 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have hspecA : ∀ g : ι → Fin (trEnd ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_12 κ)) a), G.coeff a • σ (monomial a 1) * A ∈
        smDep4 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) (y' (.inr (.inr (i, g)))))
          (valLtOne2 (subgroupAux_10 (ι := ι) (φ := φ) κ i)) (2 * intermediateFieldAux_2 k s * N) := by
    intro g
    refine hcongAux_6 p (subgroupAux_11 ι κ φ n s) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) (y' (.inr (.inr (i, g)))) _ _
      (2 * intermediateFieldAux_2 k s * N) (fun l _ => hmodAux _ l) subset_rfl ?_
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨ha1Aux, ha2Aux⟩ := Finset.mem_filter.1 ha
    have hsplit : idlEqP p (valLtOne2 (Finset.univ : Finset (Bool × κ))) a = idlEqP p (valLtOne2 (univFilter_12 κ)) a + idlEqP p (valLtOne2 (EsImpl κ)) a := by
      rw [← addEq_540]; congr 1; funext toAffPt
      rcases toAffPt with ⟨b, c⟩; cases b <;> simp [valLtOne2, univFilter_12, EsImpl]
    have hE : 2 * intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (EsImpl κ)) a := by
      have := hdegAux a ha1Aux; push_neg at ha2Aux; linarith
    have h1 := subgroupSubfield_3 (p := p) (φ := φ) (s := s) hn z ρ u i g a
    have h2 : σ (monomial a 1) ∈ smDep4 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p)
        (wittVec2 p (ResGeo.PFC p) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (valLtOne2 (subgroupAux_10 (ι := ι) (φ := φ) κ i)) (2 * intermediateFieldAux_2 k s * N) :=
      Submodule.mem_comap.2 (depIffSupp5.2 fun b hb => hE.trans_le (depIffSupp3.1 h1 b hb))
    have h3 := mulDep5 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold IsSuppBelow
  refine ⟨add_mem (hOT _ (Finset.filter_subset _ _)) (hOT _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ smSm3 p (subgroupAux_11 ι κ φ n s) N y' (singleLe κ n i) ⊔ smSm3 p (subgroupAux_11 ι κ φ n s) N y' (natAddZeta κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, hOT _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, hOT _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold singleLe
  refine qMemDep_11 p _ N y' _ _ (hspecA _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hspecA g
section
open ContainsSpecialLinearNumField
open PlaceA
/-- 分情况证明条件 CardMvPolyCond_7。 -/ theorem sizedSupLeSupRight_2 : CardMvPolyCond_7 := by
  intro h1f ι κ φ _ _ _ n s k _ _ _ ofNatH ofNat2 _ z ρ u p _ N y' hu hy i f gg E A DA _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have idealEq_2 : ∀ v l, eisensteinSeriesUpperHalfPlane (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ subgroupAux_11 ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold subgroupAux_11; split <;> omega))
  have logDetGt := (mvPolyCastRingHom ι κ φ (m + 1) s k (fun _ => 0) u p ofNatH (fun _ => by simp) hu).1 i i.2 f
  have iU := fun y : sgA ι κ φ s → ℤ => subgroupMemSubmodDep (p := p) (m := m) (T := subgroupAux_10 (ι := ι) (φ := φ) κ i)
    (fun l => by simp [subgroupAux_10]) y (u i f)
  -- 用 U 代表上式，随后只需处理这个新变量。
  generalize supId (κ := κ) (φ := φ) (s := s) p (m + 1) (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U
    at logDetGt iU ⊢
  have h0 : 0 < subgroupAux_11 ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have hSubfieldEq_8 := fun y => depEq_35 (p := p) (K := ResGeo.PFC p) y _ h0
  have hDepMembershipEq := fun ω j => depMembership_13 (p := p) (K := ResGeo.PFC p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at hDepMembershipEq
  generalize (X (bottomA _ h0) : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) = π at hSubfieldEq_8 hDepMembershipEq
  have hBottomEqBy : π ∈ smDep p _ _ 1 k := by
    have := SigDep.qDep (hDepMembershipEq 1 1)
    rw [pow_one] at this
    exact depBound_3 (by simpa using hk) this
  refine submodSubfieldIffDep.1 ?_
  have toFunFinsupp : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [submodSubfieldEq_2, toFunFinsupp, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjE : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hOT : π ^ j * (U - π) ^ (E - j) * A ∈ smDep5 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) N :=
    SigDep.qDep3 (mulDep (mulDep (powDep hBottomEqBy j) (powDep (Submodule.sub_mem _ logDetGt hBottomEqBy) _)) hA) (by
      rw [Nat.cast_sub hjE]
      linarith)
  by_cases hj' : (gg + intermediateFieldAux_2 k s) * N < j
  · refine Submodule.mem_sup_right (submodSubfieldIffDep.2 ⟨hOT, h1f p _ _ _ _ _ _ (fun l _ => idealEq_2 (.inl ()) l) subset_rfl ?_⟩)
    have e : wittVec2 p (ResGeo.PFC p) (eisensteinSeriesUpperHalfPlane (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 := funext fun _ => Int.cast_zero
    show π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, depE9, mul_assoc]
    refine SigDep.mulSmDep (SigDep.valNonneg21 _)
      (SigDep.qDep2 (SigDep.qDep5 (hDepMembershipEq _ j)) ?_) _
    rwa [valLtOne2, if_pos (Finset.mem_singleton_self _), mul_one]
  · have idx : ∀ y : sgA ι κ φ s → ℤ, y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f) →
        π ^ j * (U - π) ^ (E - j) * A ∈ smDep4 (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) y)
          (valLtOne2 (subgroupAux_10 κ i)) (2 * intermediateFieldAux_2 k s * N) := fun y e => by
      have h1 := SigDep.qDep5 (hDepMembershipEq (valLtOne2 (subgroupAux_10 κ i)) 1)
      rw [pow_one, Nat.cast_one, one_mul, valLtOne2, if_pos (by simp [subgroupAux_10])] at h1
      refine powMemSubmodDep (SigDep.valNonneg21 _) ?_ ?_ _ _
      · rw [map_sub, hSubfieldEq_8, ← sub_sub, e]
        exact Submodule.sub_mem _ (iU y) h1
      · rw [Nat.cast_sub hjE]
        linarith
    have normLePow : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ VecPow p (subgroupAux_11 ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (subgroupAux_10 κ i) (2 * intermediateFieldAux_2 k s))) := fun g =>
      submodSubfieldIffDep.2 ⟨hOT, h1f p _ _ _ _ _ _ (fun l _ => idealEq_2 (.inr (.inr (i, g))) l) subset_rfl
        (idx _ (by simp only [eisensteinSeriesUpperHalfPlane]))⟩
    refine Submodule.mem_sup_left (qMemSubmodSubfield_2 (normLePow _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact normLePow g
end
open APF.PPM.WCP.SuppWt (qMemDep2 valNonneg21) in
/-- 逐步推得条件 CardMvPolyCond_8。 -/ theorem hcongSupEq : CardMvPolyCond_8 := by
  intro hcongAux_5 ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' hcong i C A ElimCardValSubringCond DA _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have hZModEq_7 : supId (κ := κ) (φ := φ) (s := s) p (m + 1) C = ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support,
        subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
          ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) := by
    rw [← RenameXSupportMonomSubsetTheory.inlGt_2 (κ := κ) (φ := φ) (m := m) (s := s) (p := p) C,
      ← RenameXSupportMonomSubsetTheory.pointSubmod_3 (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i, eval10 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [RenameXSupportMonomSubsetTheory.pointSubmodGt]
  have hdegAux : ∀ J : ProjH (fun _ : ι => m + 1), subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
        ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈ smDep p _ _ 1 ElimCardValSubringCond := by
    intro J
    have hB := RenameXSupportMonomSubsetTheory.depMembership_18 (depthLeMin (ι := ι) (κ := κ) (φ := φ) (s := s)) zero_le_one
      (RenameXSupportMonomSubsetTheory.depUniv (p := p) i) (depMem J hC)
    have hH := RenameXSupportMonomSubsetTheory.monomialMemDep_2 (depthLeMin (ι := ι) (κ := κ) (φ := φ) (s := s))
      (RenameXSupportMonomSubsetTheory.depAux_42 (p := p) Finset.univ i) J 1
    rw [RenameXSupportMonomSubsetTheory.pointSubmodGt, APF.PPM.WCP.SuppWt.univEqOne] at hB
    rw [APF.PPM.WCP.SuppWt.univEqOne] at hH
    exact qMemDep2 (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mulDep hB hH)
  have hoff : ∀ J : ProjH (fun _ : ι => m + 1), idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N → ∀ i' : Fin s, i' < i →
      subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
        ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        smDep p _ _ (valLtOne2 (subgroupAux_10 κ i')) (2 * intermediateFieldAux_2 k s * N) := by
    intro J hJA i' hi'
    have hB := RenameXSupportMonomSubsetTheory.depMembership_18 (depthLeMin (ι := ι) (κ := κ) (φ := φ) (s := s)) le_rfl
      (RenameXSupportMonomSubsetTheory.depPointSubmod (p := p) hi') (depMem J hC)
    have hH := RenameXSupportMonomSubsetTheory.monomialMemDep_2 (depthLeMin (ι := ι) (κ := κ) (φ := φ) (s := s))
      (RenameXSupportMonomSubsetTheory.depAux_42 (p := p) (subgroupAux_10 κ i') i) J 1
    rw [RenameXSupportMonomSubsetTheory.pointSubmodGt] at hB
    exact qMemDep2 (fun _ => le_rfl) (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact hJA)
      (mulDep hB hH)
  refine ⟨(isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter (fun J => idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N), fun J hJA => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hJA).2
    exact ⟨hJ', hdegAux J, hoff J hJ'⟩
  ·
    have hsplit : supId (κ := κ) (φ := φ) (s := s) p (m + 1) C * A - ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N), subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => ¬ idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N), subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A := by
      rw [hZModEq_7, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support (fun J => idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have hOT : ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => ¬ idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N), subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        smDep5 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) N :=
      Submodule.sum_mem _ fun J _ => depIffSupp4.2 fun a ha => (depIffSupp.1 (mulDep (hdegAux J) hA) a ha).trans_lt hN
    have hptAux : ∀ g : ι → Fin (trEnd ι (m + 1) s k + 1), ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => ¬ idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N), subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        smDep4 (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (wittVec2 p _ (y' (.inr (.inr (i, g))))) (valLtOne2 (subgroupAux_10 κ i))
          (2 * intermediateFieldAux_2 k s * N) := by
      intro g
      have hy : ∀ l, y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
          y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
        intro l
        have h1 := hcong (.inr (.inr (i, g))) (.inl l)
        have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
        have e : eisensteinSeriesUpperHalfPlane (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
            eisensteinSeriesUpperHalfPlane (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inl l) := by
          simp [eisensteinSeriesUpperHalfPlane]
        rw [e] at h2
        exact h2.trans h1.symm
      refine Submodule.sum_mem _ fun J hJA => ?_
      have hJ' : 2 * intermediateFieldAux_2 k s * N < idlEqP p 1 J := not_le.1 (Finset.mem_filter.1 hJA).2
      have hI := RenameXSupportMonomSubsetTheory.monomialMemDep (depthLeMin (ι := ι) (κ := κ) (φ := φ) (s := s))
        (RenameXSupportMonomSubsetTheory.depInl (p := p) i _ hy) hJ'
      have := mulDep5 (valNonneg21 _) hI (subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) * A)
      convert this using 1
      ring
    refine ⟨hOT, ?_⟩
    unfold singleLe
    refine qMemSubmodSubmod _ _ (hptAux _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hptAux g
end Arithmetic.ConstTuple.Sized
end
end

section -- P.M62585
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial ConstTuple
open APF.PPM (sm6)
namespace CardPrimeCond_8
section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
/-- 求出 idlEqP p (fun l => ω₁ l + ω₂ l) a 的等价表达式。 -/ theorem addEq_111 (ω₁ ω₂ : ι → ℝ) (a : ProjH dep) :
    idlEqP p (fun l => ω₁ l + ω₂ l) a = idlEqP p ω₁ a + idlEqP p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb => rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
  | single v c => simp only [idlEqP, Finsupp.weight_single, nsmul_eq_mul]; ring
/-- 求出 idlEqP p (valLtOne2 T) a 的等价表达式。 -/ theorem finsuppEq_12 [DecidableEq ι] {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : ProjH dep) :
    idlEqP p (valLtOne2 T) a = (Finsupp.weight (dep3 p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  have h := finsuppEqPow (p := p) hn T a
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  rw [h]; field_simp
omit [Fact p.Prime] in
/-- 改写后证明左端元素属于 Φ.F (Finsupp.weight u a)。 -/ theorem depMemFinsupp {S : Type} [CommRing S] [Algebra K S] (Φ : WVD.MulSubgroups S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : inrE dep → ℤ) (z : Pt p ι S)
    (hz : ∀ v : inrE dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : ProjH dep) : ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  WVD.MulSubgroups.mvPEqMap2 Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
/-- 化简后得到左端元素属于 (WVD.mvP14 K fun v => -(w v : ℤ)).F 0。 -/ theorem pMembership_6 {σ : Type} (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (WVD.mvP14 K fun v => -(w v : ℤ)).F 0 := WVD.mvPIffSupp.2 fun a _ => by
  simp only [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonpos fun v _ => by simp; positivity
end gen
section weights
variable {σ : Type}
/-- 求出 Finsupp.weight (fun v => -(w v : ℤ)) a 的等价表达式。 -/ theorem finsupp16 (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← WVD.finsupp2]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
/-- 求出 Finsupp.weight (fun v => c * (w v : ℤ)) a 的等价表达式。 -/ theorem finsuppEq_36 (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← WVD.finsupp2]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
end weights
section subst
variable {p : ℕ} [Fact p.Prime] {S R σ : Type} [CommRing S] [CommRing R] {Φ : WVD.MulSubgroups S} {m : ℕ}
/-- 用归纳法证明关于积的断言。 -/ theorem mvPolyEval_10 (hm : Monotone Φ.F) (f : R →+* WittVector p S) (hf : ∀ a, WVD.AnalyticAtH Φ 0 m (f a))
    {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, WVD.AnalyticAtH Φ γ m (u i))
    {P : MvPolynomial σ R} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) : WVD.AnalyticAtH Φ (e₀ * γ) m (eval₂ f u P) := by
  rw [eval₂_eq]
  refine WVD.AnalyticAtH.mprA fun a ha => ?_
  have hprodA : ∀ t : Finset σ, WVD.AnalyticAtH Φ (((∑ i ∈ t, a i : ℕ) : ℤ) * γ) m (∏ i ∈ t, u i ^ a i) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using WVD.AnalyticAtH.ackMem
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).ofeqA (by push_cast; ring)
  refine ((hf _).mul (hprodA a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ
/-- 用归纳法证明关于差的断言。 -/ theorem mvPolySubmod (hm : Monotone Φ.F) (f : R →+* WittVector p S) (hf : ∀ a, WVD.AnalyticAtH Φ 0 m (f a))
    {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, WVD.AnalyticAtH Φ 0 m (c i))
    (hu : ∀ i, WVD.AnalyticAtH Φ γ m (u i - c i)) (P : MvPolynomial σ R) : WVD.AnalyticAtH Φ γ m (eval₂ f u P - eval₂ f c P) := by
  have hu0 : ∀ i, WVD.AnalyticAtH Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using WVD.AnalyticAtH.aevalIff
  | add P Q hP hQ =>
    have e : eval₂ f u (P + Q) - eval₂ f c (P + Q) = (eval₂ f u P - eval₂ f c P) + (eval₂ f u Q - eval₂ f c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ f u (P * X i) - eval₂ f c (P * X i) = (eval₂ f u P - eval₂ f c P) * u i + eval₂ f c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    have hcP : WVD.AnalyticAtH Φ 0 m (eval₂ f c P) := by
      simpa using mvPolyEval_10 hm f hf le_rfl hc (le_refl P.totalDegree)
    rw [e]
    exact ((hP.mul (hu0 i)).ofeqA (add_zero γ)).add ((hcP.mul (hu i)).ofeqA (zero_add γ))
end subst
section pointsFin
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]
/-- 以 fun _ => n 定义此量。 -/ def depAux_58 (κ : Type) (n : ℕ) : Bool × κ → ℕ := fun _ => n
omit [Fintype ι] [Fintype κ] in
variable {p} in
/-- 借助整数运算证明 subgroupAux_11 ι κ Unit n s l ≤ n。 -/ theorem addBound_32 (hn : 0 < n) (l : sgA ι κ Unit s) : subgroupAux_11 ι κ Unit n s l ≤ n := by
  unfold subgroupAux_11; split <;> omega
variable (s) in
/-- 根据条件分段定义 subfieldSubgroup_2。 -/
def subfieldSubgroup_2 (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) : Pt p (Bool × κ) (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) :=
  fun toAffPt =>
  if toAffPt.1 then eval₂ (WittVector.map C) (fun m => aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inl m)) (ρ toAffPt.2) -
      aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inr (.inl toAffPt.2))
  else aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inr (.inl toAffPt.2))
/-- 化简后得到关于WVD.AnalyticAtH的断言。 -/ theorem depSubfield {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    WVD.AnalyticAtH (dep4 p dep (ResGeo.PFC p) n Finset.univ) 1 m (aevalId p dep (ResGeo.PFC p) l) := by
  have h := depMem3 (p := p) (K := ResGeo.PFC p) (dep := dep) (n := n) Finset.univ l m
  simpa [hl] using h
/-- 改写后证明关于维特向量的断言。 -/ theorem depSubfield_6 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (m : ℕ) (a : WittVectorSubfieldCarrier p) :
    WVD.AnalyticAtH (dep4 p dep (ResGeo.PFC p) n Finset.univ) 0 m
      (WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) dep) a) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact WVD.mvPMem _ _
/-- 分情况证明关于WVD.AnalyticAtH的断言。 -/
theorem depSubgroup {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (hρ : ∀ c, (ρ c).totalDegree ≤ k) (toAffPt : Bool × κ) (m : ℕ) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) n Finset.univ) (k : ℤ) m (subfieldSubgroup_2 s p ρ toAffPt) := by
  have hm : Monotone (dep4 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) n Finset.univ).F := WVD.monotoneMvP _
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hy := (depSubfield (τ := sgA ι κ Unit s) (dep := subgroupAux_11 ι κ Unit n s) p (.inr (.inl toAffPt.2)) rfl m).mono hm hk'
  unfold subfieldSubgroup_2
  split_ifs
  · have hr := mvPolyEval_10 hm _ (depSubfield_6 p m) zero_le_one
      (fun l => depSubfield (τ := sgA ι κ Unit s) (dep := subgroupAux_11 ι κ Unit n s) p (.inl l) rfl m) (hρ toAffPt.2)
    rw [sub_eq_add_neg]
    exact (hr.ofeqA (by ring)).add hy.exAlgClos
  · exact hy
end pointsFin
section split
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]
variable (κ) in
/-- 给出 univFilter_23 的逐点定义。 -/ def univFilter_23 : Finset (Bool × κ) := Finset.univ.filter fun toAffPt => toAffPt.1 = false
variable (κ) in
/-- 给出 univFilter_24 的逐点定义。 -/ def univFilter_24 : Finset (Bool × κ) := Finset.univ.filter fun toAffPt => toAffPt.1 = true
/-- 求出 (aevalId p dep (ResGeo.PFC p) l).coeff j 的等价表达式。 -/ theorem aevalEqEqElimInr_4 {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : j < dep l) :
    (aevalId p dep (ResGeo.PFC p) l).coeff j = X (⟨(l, j), hj⟩ : inrE dep) := by
  simp only [aevalId, WittVector.coeff_mk]; exact dite_eq_left hj
/-- 化简后得到 (aevalId p dep (ResGeo.PFC p) l).coeff j = 0。 -/ theorem aevalEqEqZero_8 {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : ¬ j < dep l) :
    (aevalId p dep (ResGeo.PFC p) l).coeff j = 0 := by
  simp only [aevalId, WittVector.coeff_mk]; exact dite_eq_right hj
/-- 分情况证明WVD.AnalyticAtH的等式。 -/ theorem subfieldGtDep {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 (ResGeo.PFC p) fun v : inrE dep => -(dep3 p n Finset.univ v : ℤ)) (-1) m
      (aevalId p dep (ResGeo.PFC p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [aevalEqEqElimInr_4 p l hj]
    have hw : -1 * (p : ℤ) ^ j = -(dep3 p n Finset.univ (⟨(l, j), hj⟩ : inrE dep) : ℤ) := by
      simp [dep3, hl]
    rw [hw]; exact WVD.mvPMem2 _ _
  · rw [aevalEqEqZero_8 p l hj]; exact zero_mem _
/-- 改写后证明系数的归属条件。 -/ theorem subfieldSubgroupMemSubfield (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (v : inrE (depAux_58 κ n)) :
    (subfieldSubgroup_2 s p ρ v.1.1).coeff v.1.2 ∈ (WVD.mvP14 (ResGeo.PFC p) fun w : inrE (subgroupAux_11 ι κ Unit n s) =>
        -(dep3 p n (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ) w : ℤ)).F (-(dep3 p n (univFilter_23 κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hj' : j < subgroupAux_11 ι κ Unit n s (.inr (.inl c)) := hj
    have hc : (subfieldSubgroup_2 s p ρ (false, c)).coeff j = X (⟨(.inr (.inl c), j), hj'⟩ : inrE (subgroupAux_11 ι κ Unit n s)) :=
      aevalEqEqElimInr_4 p (dep := subgroupAux_11 ι κ Unit n s) (.inr (.inl c)) hj'
    have h1 : (false, c) ∈ univFilter_23 κ := by simp [univFilter_23]
    have h2 : (.inr (.inl c) : sgA ι κ Unit s) ∈ subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ := by simp [subgroupAux_29]
    have hw : (dep3 p n (univFilter_23 κ) (⟨((false, c), j), hj⟩ : inrE (depAux_58 κ n)) : ℤ) =
        dep3 p n (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ) (⟨(.inr (.inl c), j), hj'⟩ : inrE (subgroupAux_11 ι κ Unit n s)) := by
      simp only [dep3]; rw [ite_eq_left h1, ite_eq_left h2]; rfl
    rw [hc, hw]; exact WVD.mvPMem2 _ _
  · have hw : (dep3 p n (univFilter_23 κ) (⟨((true, c), j), hj⟩ : inrE (depAux_58 κ n)) : ℤ) = 0 := by
      simp [dep3, univFilter_23]
    rw [hw]; exact pMembership_6 _ _
/-- 证明 (dep10 dep (ResGeo.PFC p) n T y).F 的单调性。 -/ theorem monotoneDep_2 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (ResGeo.PFC p)) : Monotone (dep10 dep (ResGeo.PFC p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (WVD.monotoneMvP _ h (AddSubgroup.mem_comap.1 hP))
/-- 证明 P ∈ (dep10 dep (ResGeo.PFC p) n T y).F 0。 -/ theorem pMemDep_5 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (ResGeo.PFC p)) (P : psIdl (ResGeo.PFC p) dep) : P ∈ (dep10 dep (ResGeo.PFC p) n T y).F 0 := AddSubgroup.mem_comap.2 (pMembership_6 _ _)
/-- 改写后证明关于WVD.AnalyticAtH的断言。 -/ theorem depSubfield_10 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (ResGeo.PFC p)) (m : ℕ) (w : WittVector p (psIdl (ResGeo.PFC p) dep)) : WVD.AnalyticAtH (dep10 dep (ResGeo.PFC p) n T y) 0 m w := fun j _ => by
  rw [zero_mul]; exact pMemDep_5 p T y _
omit [Fintype κ] [DecidableEq κ] in
variable {p} in
/-- 化简后得到valuesAux的等式。 -/ theorem valuesAux_4 {k : ℕ} (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (v : elim6 ι s (trEnd ι n s k)) (l : sgA ι κ Unit s) (hl : subgroupAux_11 ι κ Unit n s l = n) :
    valuesAux (s := s) (k := k) n z ρ pl v l = elimTraceEnd_2 (s := s) (k := k) n z ρ pl v l := by
  simp only [valuesAux, Pt.valBd3, hl, Nat.sub_self, Function.iterate_zero, id]
variable {p} in
/-- 借助整数运算证明系数的归属条件。 -/
theorem subfieldSubgroupMemDep {k : ℕ} (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (i : Fin s) (g : ι → Fin (trEnd ι n s k + 1)) (v : inrE (depAux_58 κ n)) : (subfieldSubgroup_2 s p ρ v.1.1).coeff v.1.2 ∈
      (dep10 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) n (subgroupAux_10 (ι := ι) (φ := Unit) κ i)
        (valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))))).F
        (-(dep3 p n (univFilter_24 κ) v : ℤ)) := by
  set y := valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) with hy
  have hmI := monotoneDep_2 p (n := n) (dep := subgroupAux_11 ι κ Unit n s) (subgroupAux_10 (ι := ι) (φ := Unit) κ i) y
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hw : (dep3 p n (univFilter_24 κ) (⟨((false, c), j), hj⟩ : inrE (depAux_58 κ n)) : ℤ) = 0 := by
      simp [dep3, univFilter_24]
    rw [hw]; exact pMemDep_5 p _ _ _
  · have hn : 0 < n := by have : j < n := hj; omega
    have hU : ∀ l : sgA ι κ Unit s, l ∈ subgroupAux_10 (ι := ι) (φ := Unit) κ i → subgroupAux_11 ι κ Unit n s l = n →
        WVD.AnalyticAtH (dep10 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) n (subgroupAux_10 (ι := ι) (φ := Unit) κ i) y) (-1) (n - 1)
          (aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) l -
            Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) y l) := fun l hl hd => by
      have h := depMem9 (p := p) (K := ResGeo.PFC p) (dep := subgroupAux_11 ι κ Unit n s) (n := n)
        (subgroupAux_10 (ι := ι) (φ := Unit) κ i) y l (m := n - 1) (by rw [hd]; omega)
      simpa [hl, hd] using h
    have h3 : eval₂ (WittVector.map C)
        (fun m => Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) y (.inl m)) (ρ c) =
        Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) y (.inr (.inl c)) := by
      simp only [Pt.map, hy, valuesAux_4 z ρ pl _ (.inl _) rfl, valuesAux_4 z ρ pl _ (.inr (.inl c)) rfl, elimTraceEnd_2, MvPolynomial.eval, coe_eval₂Hom]
      rw [hom_eval₂, RingHom.comp_id]
    have hsub := mvPolySubmod hmI (WittVector.map C) (fun _ => depSubfield_10 p _ y _ _) (by norm_num : (-1 : ℤ) ≤ 0)
      (c := fun m => Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) y (.inl m))
      (u := fun m => aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inl m))
      (fun m => depSubfield_10 p _ y _ _)
      (fun m => hU (.inl m) (by simp [subgroupAux_10]) rfl) (ρ c)
    have hE : WVD.AnalyticAtH (dep10 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) n (subgroupAux_10 (ι := ι) (φ := Unit) κ i) y) (-1) (n - 1)
        (subfieldSubgroup_2 s p ρ (true, c)) := by
      have e : subfieldSubgroup_2 s p ρ (true, c) = (eval₂ (WittVector.map C) (fun m => aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inl m)) (ρ c) -
            eval₂ (WittVector.map C)
              (fun m => Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) y (.inl m)) (ρ c)) +
          -(aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inr (.inl c)) -
            Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) y (.inr (.inl c))) := by
        show eval₂ (WittVector.map C) (fun m => aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inl m)) (ρ c) -
          aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inr (.inl c)) = _
        rw [h3]; ring
      rw [e]; exact hsub.add (hU _ (by simp [subgroupAux_10]) rfl).exAlgClos
    have hw : (-(dep3 p n (univFilter_24 κ) (⟨((true, c), j), hj⟩ : inrE (depAux_58 κ n)) : ℤ)) = -1 * (p : ℤ) ^ j := by
      simp [dep3, univFilter_24, depAux_58]
    rw [hw]; exact hE j (by have : j < n := hj; omega)
end split
section depAux_154
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]
variable (κ n) in
/-- 给出 subfieldAux_53 的逐点定义。 -/ def subfieldAux_53 : Pt p κ (psIdl (ResGeo.PFC p) (depAux_58 κ n)) := fun c =>
  aevalId p (depAux_58 κ n) (ResGeo.PFC p) (false, c) + aevalId p (depAux_58 κ n) (ResGeo.PFC p) (true, c)
/-- 由双向不等式得到Finsupp.weight的等式。 -/ theorem finsuppEq_37 (B : ProjH (fun _ : κ => n)) (a : ProjH (depAux_58 κ n))
    (ha : a ∈ (ev (ResGeo.PFC p) (fun _ : κ => n) (subfieldAux_53 κ n p) (monomial B 1)).support) :
    Finsupp.weight (dep3 p n (Finset.univ : Finset (Bool × κ))) a = Finsupp.weight (dep3 p n (Finset.univ : Finset κ)) B := by
  have hK : ∀ (u : inrE (depAux_58 κ n) → ℤ) (c : ResGeo.PFC p),
      algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (depAux_58 κ n)) c ∈ (WVD.mvP14 (ResGeo.PFC p) u).F 0 :=
    fun u c => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ c
  apply le_antisymm
  · have hV : ∀ c m, WVD.AnalyticAtH (dep4 p (depAux_58 κ n) (ResGeo.PFC p) n Finset.univ) 1 m (subfieldAux_53 κ n p c) :=
      fun c m => (depSubfield p (τ := Bool × κ) (dep := depAux_58 κ n) (false, c) rfl m).add
        (depSubfield p (τ := Bool × κ) (dep := depAux_58 κ n) (true, c) rfl m)
    have h := depMemFinsupp (dep4 p (depAux_58 κ n) (ResGeo.PFC p) n Finset.univ) (hK _)
      (fun v : inrE (fun _ : κ => n) => (dep3 p n Finset.univ v : ℤ)) (subfieldAux_53 κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : (dep3 p n Finset.univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 := by simp [dep3]
        rw [e]; exact h1) B
    have h2 := WVD.mvPIffSupp.1 h a ha
    rw [WVD.finsupp2, WVD.finsupp2] at h2
    exact_mod_cast h2
  · have hV : ∀ c m, WVD.AnalyticAtH (WVD.mvP14 (ResGeo.PFC p) fun v : inrE (depAux_58 κ n) =>
        -(dep3 p n Finset.univ v : ℤ)) (-1) m (subfieldAux_53 κ n p c) := fun c m => (subfieldGtDep p (τ := Bool × κ) (dep := depAux_58 κ n) (false, c) rfl m).add
        (subfieldGtDep p (τ := Bool × κ) (dep := depAux_58 κ n) (true, c) rfl m)
    have h := depMemFinsupp (WVD.mvP14 (ResGeo.PFC p) fun v : inrE (depAux_58 κ n) => -(dep3 p n Finset.univ v : ℤ))
      (hK _) (fun v : inrE (fun _ : κ => n) => -(dep3 p n Finset.univ v : ℤ)) (subfieldAux_53 κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : -(dep3 p n Finset.univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 := by simp [dep3]
        rw [e]; exact h1) B
    have h2 := WVD.mvPIffSupp.1 h a ha
    rw [finsupp16, finsupp16] at h2
    exact_mod_cast neg_le_neg_iff.1 h2
omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- 分情况证明维特向量的等式。 -/ theorem subfieldEqSupEq (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (B : ProjH (fun _ : κ => n)) :
    ev (ResGeo.PFC p) (depAux_58 κ n) (subfieldSubgroup_2 s p ρ)
        (ev (ResGeo.PFC p) (fun _ : κ => n) (subfieldAux_53 κ n p) (monomial B 1)) =
      supId (κ := κ) (φ := Unit) (s := s) p n (ev (ResGeo.PFC p) (fun _ : κ => n) (evalWittVector p n ρ) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : psIdl (ResGeo.PFC p) (depAux_58 κ n) →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s) :=
    (ev (ResGeo.PFC p) (depAux_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) :
      psIdl (ResGeo.PFC p) (depAux_58 κ n) →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s))
  let ε : psIdl (ResGeo.PFC p) (fun _ : ι => n) →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s) := (supId (ι := ι) (κ := κ) (φ := Unit) (s := s) p n :
      psIdl (ResGeo.PFC p) (fun _ : ι => n) →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s))
  have hb : ∀ b : Bool, WittVector.truncate n (WittVector.map σ (aevalId p (depAux_58 κ n) (ResGeo.PFC p) (b, c))) =
      WittVector.truncate n (subfieldSubgroup_2 s p ρ (b, c)) := fun b =>
    wittVecE2 (p := p) (K := ResGeo.PFC p) (dep := depAux_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) (b, c)
  have hε : ∀ m, WittVector.map ε (aevalId p (fun _ : ι => n) (ResGeo.PFC p) m) = aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff]
    by_cases hjm : j < n
    · rw [aevalEqEqElimInr_4 p (dep := fun _ : ι => n) m hjm,
        aevalEqEqElimInr_4 p (dep := subgroupAux_11 ι κ Unit n s) (.inl m) (show j < subgroupAux_11 ι κ Unit n s (.inl m) from hjm)]
      show rename (elimInrSubgroup (κ := κ) (φ := Unit) (s := s) n)
        (X (⟨(m, j), hjm⟩ : inrE (fun _ : ι => n)) : psIdl (ResGeo.PFC p) (fun _ : ι => n)) = _
      exact rename_X _ _
    · rw [aevalEqEqZero_8 p (dep := fun _ : ι => n) m hjm,
        aevalEqEqZero_8 p (dep := subgroupAux_11 ι κ Unit n s) (.inl m) (show ¬ j < subgroupAux_11 ι κ Unit n s (.inl m) from hjm), map_zero]
  have hC : (WittVector.map (p := p) ε).comp
        (WittVector.map (p := p) (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι => n))) =
      WittVector.map (p := p) (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) := by
    refine RingHom.ext fun w => WittVector.ext fun j => ?_
    simp only [RingHom.comp_apply, WittVector.map_coeff]
    exact MvPolynomial.algHom_C (supId (ι := ι) (κ := κ) (φ := Unit) (s := s) p n) _
  have htrAux : WittVector.truncate n (WittVector.map σ (subfieldAux_53 κ n p c)) = WittVector.truncate n (WittVector.map ε (evalWittVector p n ρ c)) := by
    rw [evalWittVector, hom_eval₂, hC, funext hε, subfieldAux_53, map_add, map_add, hb, hb, ← map_add]
    congr 1
    show aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inr (.inl c)) +
      (eval₂ (WittVector.map C) (fun m => aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inl m)) (ρ c) -
        aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inr (.inl c))) = _
    ring
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) htrAux
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, WittVector.map_coeff] at h
  exact h
end depAux_154
section mono
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]
/-- 逐点验证积的归属条件。 -/ theorem subfieldSubfieldSubgroup (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : ProjH (depAux_58 κ n)) : ev (ResGeo.PFC p) (depAux_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) (monomial a 1) ∈
      smDep p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) 1 (k * idlEqP p (valLtOne2 (Finset.univ : Finset (Bool × κ))) a) := by
  have h := depMemFinsupp (K := ResGeo.PFC p) (dep := depAux_58 κ n)
    (dep4 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) n Finset.univ)
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ c)
    (fun v : inrE (depAux_58 κ n) => (k : ℤ) * (dep3 p n Finset.univ v : ℤ)) (subfieldSubgroup_2 (n := n) s p ρ) (fun v => by
      have h1 := (depSubgroup (s := s) (n := n) p hk ρ hρ v.1.1 v.1.2) v.1.2 le_rfl
      have e : (k : ℤ) * (dep3 p n Finset.univ v : ℤ) = (k : ℤ) * (p : ℤ) ^ v.1.2 := by simp [dep3, depAux_58]
      rw [e]; exact h1) a
  rw [finsuppEq_36] at h
  refine depIffSupp.2 fun b hb => ?_
  have h2 := WVD.mvPIffSupp.1 h b hb
  rw [WVD.finsupp2] at h2
  have h3 : (Finsupp.weight (dep3 p n (Finset.univ : Finset (sgA ι κ Unit s))) b : ℝ) ≤
      k * (Finsupp.weight (dep3 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) := by exact_mod_cast h2
  have e1 : idlEqP p (1 : sgA ι κ Unit s → ℝ) b = idlEqP p (valLtOne2 (Finset.univ : Finset (sgA ι κ Unit s))) b := by
    congr 1; funext l; simp [valLtOne2]
  rw [e1, finsuppEq_12 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (n := n) (addBound_32 hn) Finset.univ b,
    finsuppEq_12 (p := p) (dep := depAux_58 κ n) (n := n) (fun _ => le_rfl) Finset.univ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  calc (Finsupp.weight (dep3 p n (Finset.univ : Finset (sgA ι κ Unit s))) b : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (dep3 p n (Finset.univ : Finset (sgA ι κ Unit s))) b : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
          ring
    _ ≤ k * (Finsupp.weight (dep3 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := mul_le_mul_of_nonneg_right h3 hp
    _ = _ := by ring
/-- 逐步推得ev的归属条件。 -/ theorem subfieldSubfieldSubgroup_2 (hn : 0 < n) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (a : ProjH (depAux_58 κ n)) :
    ev (ResGeo.PFC p) (depAux_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) (monomial a 1) ∈
      smDep3 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (valLtOne2 (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ))
        (idlEqP p (valLtOne2 (univFilter_23 κ)) a) := by
  have h := depMemFinsupp (K := ResGeo.PFC p) (dep := depAux_58 κ n)
    (WVD.mvP14 (ResGeo.PFC p) fun w : inrE (subgroupAux_11 ι κ Unit n s) =>
      -(dep3 p n (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ) w : ℤ))
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ c)
    (fun v : inrE (depAux_58 κ n) => -(dep3 p n (univFilter_23 κ) v : ℤ)) (subfieldSubgroup_2 (n := n) s p ρ) (subfieldSubgroupMemSubfield p ρ) a
  rw [finsupp16] at h
  refine depIffSupp3.2 fun b hb => ?_
  have h2 := WVD.mvPIffSupp.1 h b hb
  rw [finsupp16] at h2
  have h3 : (Finsupp.weight (dep3 p n (univFilter_23 κ)) a : ℝ) ≤ (Finsupp.weight (dep3 p n (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [finsuppEq_12 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (n := n) (addBound_32 hn) _ b,
    finsuppEq_12 (p := p) (dep := depAux_58 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (dep3 p n (univFilter_23 κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (dep3 p n (univFilter_23 κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
variable {p} in
/-- 逐步推得algIndepEqZero的归属条件。 -/
theorem subgroupSubfield_2 (hn : 0 < n) {k : ℕ} (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (pl : ℕ → ι) (i : Fin s) (g : ι → Fin (trEnd ι n s k + 1)) (a : ProjH (depAux_58 κ n)) :
    algIndepEqZero (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))))
             (ev (ResGeo.PFC p) (depAux_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) (monomial a 1)) ∈
      smDep3 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (valLtOne2 (subgroupAux_10 (ι := ι) (φ := Unit) κ i))
        (idlEqP p (valLtOne2 (univFilter_24 κ)) a) := by
  have h := depMemFinsupp (K := ResGeo.PFC p) (dep := depAux_58 κ n)
    (dep10 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) n (subgroupAux_10 (ι := ι) (φ := Unit) κ i)
      (valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))))
    (fun c => pMemDep_5 p _ _ _) (fun v : inrE (depAux_58 κ n) => -(dep3 p n (univFilter_24 κ) v : ℤ))
    (subfieldSubgroup_2 (n := n) s p ρ) (subfieldSubgroupMemDep z ρ pl i g) a
  rw [finsupp16] at h
  have h' := AddSubgroup.mem_comap.1 h
  refine depIffSupp3.2 fun b hb => ?_
  have h2 := WVD.mvPIffSupp.1 h' b hb
  rw [finsupp16] at h2
  have h3 : (Finsupp.weight (dep3 p n (univFilter_24 κ)) a : ℝ) ≤ (Finsupp.weight (dep3 p n (subgroupAux_10 (ι := ι) (φ := Unit) κ i)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [finsuppEq_12 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (n := n) (addBound_32 hn) _ b,
    finsuppEq_12 (p := p) (dep := depAux_58 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (dep3 p n (univFilter_24 κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (dep3 p n (univFilter_24 κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
end mono
section main
/-- 用归纳法证明左端元素属于 submodDep_8 p dep N y (sm6.sm45 x₀ l)。 -/
theorem qMemSubmodDep_7 {τ V : Type} [Fintype τ] [DecidableEq τ] (p : ℕ) [Fact p.Prime] (dep : τ → ℕ) (N : ℝ)
    (y : V → τ → WittVectorSubfieldCarrier p) (x₀ : sm6 (IhCases τ V)) (l : List (sm6 (IhCases τ V)))
    {q : smDep5 p dep (ResGeo.PFC p) N} (h₀ : q ∈ submodDep_8 p dep N y x₀) (h : ∀ x ∈ l, q ∈ submodDep_8 p dep N y x) :
    q ∈ submodDep_8 p dep N y (sm6.sm45 x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    show q ∈ submodDep_8 p dep N y x ⊓ submodDep_8 p dep N y (sm6.sm45 x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')⟩
/-- 求出 σ G * A 的等价表达式。 -/ theorem mulEqSupp2 {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S] (σ : MvPolynomial τ K →ₐ[K] S)
    (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop) [DecidablePred P] : σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial a (G.coeff a) = G.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
end main
end CardPrimeCond_8
open CardPrimeCond_8 in
/-- 分情况证明条件 CardPrimeCond_8。 -/ theorem transLeSubgroup : CardPrimeCond_8 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ _ _ i B A DA hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (sgA ι κ Unit s)) l, 0 ≤ valLtOne2 T l := fun T l => by unfold valLtOne2; split_ifs <;> norm_num
  rw [← subfieldEqSupEq (s := s) p ρ B, mulEqSupp2 _ _ A (fun a => intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_23 κ)) a)]
  set G := ev (ResGeo.PFC p) (fun _ : κ => n) (subfieldAux_53 κ n p) (monomial B 1) with hG
  set σ := ev (ResGeo.PFC p) (depAux_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) with hσ
  set y := valuesAux (s := s) (k := k) n z ρ pl with hy
  have hdegAux : ∀ a ∈ G.support, idlEqP p (valLtOne2 (Finset.univ : Finset (Bool × κ))) a = idlEqP p 1 B := fun a ha => by
    have e1 : idlEqP p (1 : κ → ℝ) B = idlEqP p (valLtOne2 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [valLtOne2]
    rw [e1, finsuppEq_12 (p := p) (dep := depAux_58 κ n) (n := n) (fun _ => le_rfl) _ a,
      finsuppEq_12 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, finsuppEq_37 p B a ha]
  have hOT : ∀ S : Finset (ProjH (depAux_58 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ smDep5 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) N := fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := subfieldSubfieldSubgroup (s := s) p hn hk ρ hρ a
      rw [hdegAux a (hS ha)] at h1
      have h2 := mulDep (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact depIffSupp4.2 fun b hb => (depIffSupp.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_23 κ)) a), G.coeff a • σ (monomial a 1) * A ∈
        smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (y (.inl ()))
          (valLtOne2 (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ)) (intermediateFieldAux_2 k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, depE9]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ha2Aux := (Finset.mem_filter.1 ha).2
    have h1 := subfieldSubfieldSubgroup_2 (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ smDep7 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p)
        (valLtOne2 (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ)) (intermediateFieldAux_2 k s * N) :=
      depIffSupp5.2 fun b hb => ha2Aux.trans_le (depIffSupp3.1 h1 b hb)
    have h3 := mulDep6 h2 (depIffSupp3.2 fun b _ => degNonneg (hω _) b : A ∈ smDep3 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have hspecA : ∀ g : ι → Fin (trEnd ι n s k + 1), ∑ a ∈ G.support.filter (fun a => ¬ intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_23 κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈ smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (y (.inr (.inr (i, g))))
          (valLtOne2 (subgroupAux_10 (ι := ι) (φ := Unit) κ i)) (2 * intermediateFieldAux_2 k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨ha1Aux, ha2Aux⟩ := Finset.mem_filter.1 ha
    have hsplit : idlEqP p (valLtOne2 (Finset.univ : Finset (Bool × κ))) a =
        idlEqP p (valLtOne2 (univFilter_23 κ)) a + idlEqP p (valLtOne2 (univFilter_24 κ)) a := by
      rw [← addEq_111]; congr 1; funext toAffPt
      rcases toAffPt with ⟨b, c⟩; cases b <;> simp [valLtOne2, univFilter_23, univFilter_24]
    have hE : 2 * intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_24 κ)) a := by
      have := hdegAux a ha1Aux; push Not at ha2Aux; linarith
    have h1 := subgroupSubfield_2 (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (y (.inr (.inr (i, g))))
        (valLtOne2 (subgroupAux_10 (ι := ι) (φ := Unit) κ i)) (2 * intermediateFieldAux_2 k s * N) :=
      Submodule.mem_comap.2 (depIffSupp5.2 fun b hb => hE.trans_le (depIffSupp3.1 h1 b hb))
    have h3 := mulDep5 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold DepSubmodDepCond
  refine ⟨add_mem (hOT _ (Finset.filter_subset _ _)) (hOT _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ submodDep_8 p (subgroupAux_11 ι κ Unit n s) N y (singleLe κ n i) ⊔ submodDep_8 p (subgroupAux_11 ι κ Unit n s) N y (natAddZeta κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, hOT _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, hOT _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold singleLe
  refine qMemSubmodDep_7 p _ N y _ _ (hspecA _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hspecA g
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end

section -- P.M37763
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial
namespace PrimeDepCond_4
variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]
/-- 分情况证明 valLtOne2 T l ≤ valLtOne2 T' l。 -/ theorem unfoldExactsLe {T T' : Finset ι} (h : T ⊆ T') (l : ι) : valLtOne2 T l ≤ valLtOne2 T' l := by
  unfold valLtOne2
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]
omit [DecidableEq ι] in
/-- 给出 smDep4 dep K y ω θ 的上界。 -/ theorem submodDepBound_6 {dep : ι → ℕ} {y : Pt p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    smDep4 dep K y ω θ ≤ smDep4 dep K y ω' θ := fun _ hQ => depIffSupp5.2 fun a ha => lt_of_lt_of_le (depIffSupp5.1 hQ a ha) (suppLeSumLe h a)
/-- 求出 smDep4 dep K y (valLtOne2 T) θ 的等价表达式。 -/ theorem submodDepEq [Fintype ι] {dep : ι → ℕ} {y y' : Pt p ι K} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) : smDep4 dep K y (valLtOne2 T) θ = smDep4 dep K y' (valLtOne2 T) θ := by
  refine depE11 fun l hl => DepVec.wittIffCoeff.2 fun i hi => h l ?_ i hi
  by_contra h'
  exact hl (by simp [valLtOne2, h'])
end PrimeDepCond_4
open PrimeDepCond_4 in
/-- 改写后证明条件 PrimeDepCond_4。 -/ theorem depAux_46 : PrimeDepCond_4 := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [submodDepEq h]
  exact submodDepBound_6 (unfoldExactsLe hT)
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end

section -- P.M42872
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 relativeFinrank)
/-- 规定维特向量所需满足的全称条件。 -/ def PrimeDepCond_8 (B : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVectorSubfieldCarrier p)) (e₀ : ℕ)
      (T : Finset ι) (N θ θ' : ℝ) (Q : psIdl (ResGeo.PFC p) dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ smDep p dep (ResGeo.PFC p) 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) → Q ∈ smDep4 dep (ResGeo.PFC p)
          (Pt.valBd3 (fun l => n - dep l) fun l => eval (fun i => ((ω i : ℤ) : WittVectorSubfieldCarrier p)) (Ξ l)) (valLtOne2 T) (θ' + θ)) →
      ∀ z : Fin d → WittVectorSubfieldCarrier p, Q ∈ smDep4 dep (ResGeo.PFC p) (Pt.valBd3 (fun l => n - dep l) fun l => eval z (Ξ l)) (valLtOne2 T) θ'
/-- 引入条件 PrimeDepCond_8 arTuple2。 -/ abbrev ArFm : Prop := PrimeDepCond_8 arTuple2
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end

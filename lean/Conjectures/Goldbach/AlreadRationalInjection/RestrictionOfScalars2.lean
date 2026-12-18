import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants2
import Conjectures.Goldbach.AlreadRationalInjection.RestrictionOfScalars
import Conjectures.Goldbach.AlreadRationalInjection.FormHeights4
import Conjectures.Goldbach.AlreadRationalInjection.AbcStatementSettings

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
限制标量，将数域中的数据转回有理数。研究维特坐标多项式的求值及平移。
-/

/- P.M62819 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF NumberField Polynomial
namespace CoeffPOneProdBijectiveTheory
/-- 用归纳法证明求值恒等式。 -/
theorem aevalEq_89 {A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B)
    (a : A) (f : ℤ[X]) : aeval (φ a) f = φ (aeval a f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [eq_intCast]
/-- 由map_intCast推出系数恒等式。 -/
theorem wittVectorEqSubfield_2 (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (n : WittVector p (ResGeo.PFC p)).coeff 0 = (n : ResGeo.PFC p) :=
  map_intCast (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) n
/-- 改写后证明IsUnit。 -/
theorem isUnitWittVector_2 (p : ℕ) [Fact p.Prime] (n : ℤ) (h : ¬ (p : ℤ) ∣ n) :
    IsUnit (n : WittVector p (ResGeo.PFC p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [wittVectorEqSubfield_2]
  exact fun h0 => h ((CharP.intCast_eq_zero_iff (ResGeo.PFC p) p n).1 h0)
/-- 用反证法证明CharZero。 -/
theorem charZeroWittVector_3 (p : ℕ) [Fact p.Prime] : CharZero (WittVector p (ResGeo.PFC p)) := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra h0
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p (Nat.Prime.ne_one Fact.out)
  have hp0 : (p : WittVector p (ResGeo.PFC p)) ≠ 0 := fun h => by
    have h1 := WittVector.coeff_p_one p (ResGeo.PFC p)
    rw [h] at h1
    simp at h1
  have hmuImpl : IsUnit (m : WittVector p (ResGeo.PFC p)) := by
    have := isUnitWittVector_2 p (m : ℤ) (by exact_mod_cast hm)
    exact_mod_cast this
  push_cast at hn
  rw [hmuImpl.mul_left_eq_zero] at hn
  exact hp0 (pow_eq_zero_iff'.1 hn).1
end CoeffPOneProdBijectiveTheory
namespace CoeffPOneProdBijectiveTheory
/-- 用外延性验证所需的a存在。 -/
theorem subfieldEqAeval_7 {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : NumFieldPolyRankNullData F d θ f Δ co) (p : ℕ) [Fact p.Prime] (hΔ : ¬ (p : ℤ) ∣ Δ) :
    ∃ a : Fin d → ResGeo.PFC p, Function.Injective a ∧
      ∀ i, aeval (a i) f = 0 ∧ aeval (a i) (derivative f) ≠ 0 := by
  classical
  have hCastRingHomEq : (Δ : ResGeo.PFC p) ≠ 0 := fun h0 =>
    hΔ ((CharP.intCast_eq_zero_iff (ResGeo.PFC p) p Δ).1 h0)
  obtain ⟨A, B, hAB⟩ := hT.norm2
  have hderAux : ∀ a : ResGeo.PFC p, aeval a f = 0 → aeval a (derivative f) ≠ 0 := by
    intro a ha hd
    have h1 := congrArg (aeval a) hAB
    have h2 : (Δ : ResGeo.PFC p) = 0 := by simpa [ha, hd] using h1.symm
    exact hCastRingHomEq h2
  set fb := f.map (algebraMap ℤ (ResGeo.PFC p)) with hfb
  have hmonAux : fb.Monic := hT.monic.map _
  have hdegAux : fb.natDegree = d := by rw [hfb, hT.monic.natDegree_map]; exact hT.hNatDegreeEqD
  have hcard : fb.roots.card = d := by
    rw [← hdegAux]; exact splits_iff_card_roots.1 (IsAlgClosed.splits fb)
  have hsep : fb.Separable := by
    rw [Polynomial.separable_def]
    have h1 := congrArg (Polynomial.map (algebraMap ℤ (ResGeo.PFC p))) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map,
      ← hfb] at h1
    have hu : C (Δ : ResGeo.PFC p)⁻¹ * C (algebraMap ℤ (ResGeo.PFC p) Δ) = 1 := by
      rw [← C_mul, eq_intCast, inv_mul_cancel₀ hCastRingHomEq, C_1]
    refine ⟨C (Δ : ResGeo.PFC p)⁻¹ * A.map (algebraMap ℤ (ResGeo.PFC p)),
      C (Δ : ResGeo.PFC p)⁻¹ * B.map (algebraMap ℤ (ResGeo.PFC p)), ?_⟩
    linear_combination (C (Δ : ResGeo.PFC p)⁻¹) * h1 + hu
  have hnd : fb.roots.Nodup := Polynomial.nodup_roots hsep
  have hs : fb.roots.toFinset.card = d := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  have key : ∀ b ∈ fb.roots.toFinset, aeval b f = 0 := fun b hb => by
    rw [Multiset.mem_toFinset, mem_roots hmonAux.ne_zero, IsRoot, hfb, eval_map_algebraMap] at hb
    exact hb
  let e := fb.roots.toFinset.equivFinOfCardEq hs
  refine ⟨fun i => ((e.symm i : fb.roots.toFinset) : ResGeo.PFC p),
    fun i j h => e.symm.injective (Subtype.ext h), fun i => ?_⟩
  have hm := key _ (e.symm i).2
  exact ⟨hm, hderAux _ hm⟩
/-- 分情形证明求值为零。 -/
theorem aevalEqZero_95 {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : NumFieldPolyRankNullData F d θ f Δ co) {R : Type*} [CommRing R] (β : R)
    (hβ : aeval β f = 0) (h : ℤ[X]) (hh : aeval θ h = 0) : aeval β h = 0 := by
  have hf1 : f ≠ 1 := by
    intro h1
    have hd : 0 < d := hT.rank ▸ Module.finrank_pos
    have := hT.hNatDegreeEqD
    rw [h1, natDegree_one] at this
    omega
  have hlt : ((Polynomial.modByMonic h f)).natDegree < d := hT.hNatDegreeEqD ▸ natDegree_modByMonic_lt h hT.monic hf1
  have hsum := aeval_eq_sum_range' hlt θ
  rw [aeval_modByMonic_eq_self_of_root hT.root, hh, Finset.sum_range] at hsum
  have hc := Fintype.linearIndependent_iff.1 hT.indep (fun i => ((Polynomial.modByMonic h f)).coeff i) hsum.symm
  have hr0 : (Polynomial.modByMonic h f) = 0 := by
    ext n
    by_cases hn : n < d
    · simpa using hc ⟨n, hn⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  rw [← aeval_modByMonic_eq_self_of_root hβ, hr0, map_zero]
/-- 以求和定义toAffinePoint_8。 -/
def toAffinePoint_8 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) (x : 𝓞 F) : ℤ[X] :=
  ∑ a : Fin d, C (co x a) * X ^ (a : ℕ)
/-- 化简后证明toAffinePoint_8为零。 -/
theorem valueEqZero_1345 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) :
    toAffinePoint_8 co 0 = 0 := by simp [toAffinePoint_8]
/-- 化简后证明和式恒等式。 -/
theorem addEq_520 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) (x y : 𝓞 F) :
    toAffinePoint_8 co (x + y) = toAffinePoint_8 co x + toAffinePoint_8 co y := by
  simp [toAffinePoint_8, Finset.sum_add_distrib, add_mul]
/-- 化简后证明求值恒等式。 -/
theorem aevalEqSum_5 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) {R : Type*}
    [CommRing R] (β : R) (x : 𝓞 F) : aeval β (toAffinePoint_8 co x) = ∑ a : Fin d, (co x a : R) * β ^ (a : ℕ) := by
  simp [toAffinePoint_8]
/-- 改写后证明求值恒等式。 -/
theorem aevalEqMul_8 {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : NumFieldPolyRankNullData F d θ f Δ co) (x : 𝓞 F) :
    aeval θ (toAffinePoint_8 co x) = (Δ : 𝓞 F) * x := by
  rw [aevalEqSum_5, hT.coord]
  simp [zsmul_eq_mul]
/-- 由aeval构造toFunAeval_2。 -/
def toFunAeval_2 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) {W : Type} [CommRing W]
    (u β : W) (h1 : u * aeval β (toAffinePoint_8 co 1) = 1)
    (hm : ∀ x y, u * aeval β (toAffinePoint_8 co (x * y)) = u * aeval β (toAffinePoint_8 co x) * (u * aeval β (toAffinePoint_8 co y))) :
    𝓞 F →+* W where
  toFun x := u * aeval β (toAffinePoint_8 co x)
  map_one' := h1
  map_mul' := hm
  map_zero' := by simp [valueEqZero_1345]
  map_add' x y := by simp [addEq_520, mul_add]
/-- 由定义得toFunAeval_2恒等式。 -/
theorem aevalEq_909 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) {W : Type}
    [CommRing W] (u β : W) (h1 hm) (x : 𝓞 F) : toFunAeval_2 co u β h1 hm x = u * aeval β (toAffinePoint_8 co x) := rfl
end CoeffPOneProdBijectiveTheory
namespace CoeffPOneProdBijectiveTheory
/-- 用外延性验证τ'恒等式。 -/
theorem injectiveAlgebraMapEq {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : NumFieldPolyRankNullData F d θ f Δ co) {L : Type} [Field L] [Algebra ℚ L]
    (τ τ' : F →ₐ[ℚ] L) (h : τ (θ : F) = τ' (θ : F)) : τ = τ' := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  have h1 : LinearIndependent ℤ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
    have := hT.indep.map' ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
      (LinearMap.ker_eq_bot.2 hinj)
    simpa [Function.comp_def] using this
  have hli : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 h1
  have hd : 0 < d := hT.rank ▸ Module.finrank_pos
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hT.rank])
  have hB : τ.toLinearMap = τ'.toLinearMap := B.ext fun a => by
    simp [B, h]
  exact AlgHom.ext fun y => LinearMap.congr_fun hB y
end CoeffPOneProdBijectiveTheory
open CoeffPOneProdBijectiveTheory in
/-- 用反证法证明ArithCond_316。 -/
theorem monicInjective : ArithCond_316 := by
  intro hH F _ _ d θ f Δ co hT p _ hΔ
  obtain ⟨a, hWittVector_35, ha⟩ := subfieldEqAeval_7 hT p hΔ
  choose α hα using fun i => hH p f (a i) hT.monic (ha i).1 (ha i).2
  have hInjectiveEq_56 : Function.Injective α := fun i j h => hWittVector_35 (by rw [← (hα i).2, ← (hα j).2, h])
  have hu : IsUnit (Δ : WittVector p (ResGeo.PFC p)) := isUnitWittVector_2 p Δ hΔ
  set u : WittVector p (ResGeo.PFC p) := ↑hu.unit⁻¹
  have hMulEqValInvMul : u * Δ = 1 := hu.val_inv_mul
  have hrel : ∀ i x y, (Δ : WittVector p (ResGeo.PFC p)) * aeval (α i) (toAffinePoint_8 co (x * y)) =
      aeval (α i) (toAffinePoint_8 co x) * aeval (α i) (toAffinePoint_8 co y) := by
    intro i x y
    have := aevalEqZero_95 hT (α i) (hα i).1 (C Δ * toAffinePoint_8 co (x * y) - toAffinePoint_8 co x * toAffinePoint_8 co y) (by
      simp only [map_sub, map_mul, aeval_C, aevalEqMul_8 hT, eq_intCast, map_intCast]
      ring)
    simp only [map_sub, map_mul, aeval_C, eq_intCast, map_intCast, sub_eq_zero] at this
    exact this
  have honeA : ∀ i, aeval (α i) (toAffinePoint_8 co 1) = (Δ : WittVector p (ResGeo.PFC p)) := by
    intro i
    have := aevalEqZero_95 hT (α i) (hα i).1 (toAffinePoint_8 co 1 - C Δ) (by
      simp only [map_sub, aeval_C, aevalEqMul_8 hT, eq_intCast, map_intCast]
      ring)
    simp only [map_sub, aeval_C, eq_intCast, map_intCast, sub_eq_zero] at this
    exact this
  let σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p)) := fun i =>
    toFunAeval_2 co u (α i) (by rw [honeA]; exact hMulEqValInvMul) (fun x y => by
      linear_combination (u * u) * hrel i x y - (u * aeval (α i) (toAffinePoint_8 co (x * y))) * hMulEqValInvMul)
  refine ⟨σ, fun x => ?_⟩
  haveI := charZeroWittVector_3 p
  let ι : WittVector p (ResGeo.PFC p) →+*
      AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p))) :=
    (algebraMap (FractionRing (WittVector p (ResGeo.PFC p)))
      (AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p))))).comp
      (algebraMap (WittVector p (ResGeo.PFC p)) (FractionRing (WittVector p (ResGeo.PFC p))))
  have hι : Function.Injective ι :=
    (algebraMap (FractionRing (WittVector p (ResGeo.PFC p)))
      (AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p))))).injective.comp
      (IsFractionRing.injective _ _)
  haveI : CharZero (AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p)))) :=
    charZero_of_inj_zero fun n hn => by
      have h' : (n : WittVector p (ResGeo.PFC p)) = 0 := hι (by rw [map_natCast, map_zero]; exact hn)
      exact_mod_cast h'
  have hBaseChangeEqAlgebraMap : (Δ : AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p)))) ≠ 0 := by
    exact_mod_cast hT.ne
  have hex : ∀ τ : F →ₐ[ℚ] AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p))),
      ∃ i, τ (θ : F) = ι (α i) := by
    classical
    intro τ
    by_contra hno
    push_neg at hno
    set fL := f.map (algebraMap ℤ (AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p)))))
      with hFLNePoly
    have hFLNeMonic : fL ≠ 0 := (hT.monic.map _).ne_zero
    have oneLeExpExp : ∀ β, aeval β f = 0 → β ∈ fL.roots.toFinset := fun β hβ => by
      rw [Multiset.mem_toFinset, mem_roots hFLNeMonic, IsRoot, hFLNePoly, eval_map_algebraMap]
      exact hβ
    have hτ : aeval (τ (θ : F)) f = 0 := by
      have := aevalEq_89 (τ.toRingHom.comp (algebraMap (𝓞 F) F)) θ f
      rw [hT.root, map_zero] at this
      exact this
    have hα' : ∀ i, aeval (ι (α i)) f = 0 := fun i => by rw [aevalEq_89, (hα i).1, map_zero]
    have hsub : insert (τ (θ : F)) (Finset.univ.image fun i => ι (α i)) ⊆ fL.roots.toFinset := by
      intro β hβ
      rw [Finset.mem_insert, Finset.mem_image] at hβ
      rcases hβ with rfl | ⟨i, -, rfl⟩
      · exact oneLeExpExp _ hτ
      · exact oneLeExpExp _ (hα' i)
    have hnot : τ (θ : F) ∉ Finset.univ.image fun i => ι (α i) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i h => hno i h.symm
    have hc := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' fL))
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (show Function.Injective (fun i => ι (α i)) from hι.comp hInjectiveEq_56),
      Finset.card_univ, Fintype.card_fin, hFLNePoly, hT.monic.natDegree_map, hT.hNatDegreeEqD] at hc
    omega
  choose Φ hΦ using hex
  have hInjectiveEq_50 : Function.Injective Φ := fun τ τ' h =>
    injectiveAlgebraMapEq hT τ τ' (by rw [hΦ τ, hΦ τ', h])
  have hbij : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card Φ).2 ⟨hInjectiveEq_50, ?_⟩
    rw [AlgHom.card, hT.rank, Fintype.card_fin]
  have hptAux : ∀ τ : F →ₐ[ℚ] AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p))),
      τ (x : F) = ι (σ (Φ τ) x) := by
    intro τ
    have e1 := aevalEq_89 (τ.toRingHom.comp (algebraMap (𝓞 F) F)) θ (toAffinePoint_8 co x)
    have e2 := aevalEq_89 ι (α (Φ τ)) (toAffinePoint_8 co x)
    have e3A : (τ.toRingHom.comp (algebraMap (𝓞 F) F)) θ = ι (α (Φ τ)) := hΦ τ
    rw [e3A, e2, aevalEqMul_8 hT] at e1
    have e4 : aeval (α (Φ τ)) (toAffinePoint_8 co x) = (Δ : WittVector p (ResGeo.PFC p)) * σ (Φ τ) x := by
      simp only [σ, aevalEq_909]
      rw [← mul_assoc, mul_comm (Δ : WittVector p (ResGeo.PFC p)) u, hMulEqValInvMul, one_mul]
    rw [e4, map_mul, map_mul, map_intCast, map_intCast] at e1
    exact (mul_left_cancel₀ hBaseChangeEqAlgebraMap e1).symm
  apply hι
  rw [map_prod]
  have hN := Algebra.norm_eq_prod_embeddings ℚ
    (AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p)))) (x : F)
  rw [← Algebra.coe_norm_int x] at hN
  calc ∏ i, ι (σ i x) = ∏ τ : F →ₐ[ℚ] AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p))),
        τ (x : F) :=
        (Fintype.prod_bijective Φ hbij (fun τ => τ (x : F)) (fun i => ι (σ i x)) hptAux).symm
    _ = _ := hN.symm
    _ = ι ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p)) := by
        rw [map_intCast, map_intCast]
end Arithmetic
end
end

/- P.M05100 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace GenInverseMulCancelTheory
open APF APF.PPM.WCP MvPolynomial NumberField
section Gen
variable {K : Type} [Field K]
/-- 改写后证明M.map的上界。 -/
theorem toLinearMapLeN {σ₀ : Type} (ψ : MvPolynomial σ₀ K →ₐ[K] MvPolynomial σ₀ K)
    (M N : Submodule K (MvPolynomial σ₀ K))
    (h : ∀ P ∈ M, ∀ a ∈ P.support, ψ (monomial a 1) ∈ N) : M.map ψ.toLinearMap ≤ N := by
  rintro _ ⟨P, hP, rfl⟩
  rw [AlgHom.toLinearMap_apply, P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have e : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact N.smul_mem _ (h P hP a ha)
/-- 由depIffSupp.2推出属于smDep。 -/
theorem qMemDep_12 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : psIdl K dep}
    (h : Q ∈ smDep2 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun b hb => (depIffSupp2.1 h b hb).le.trans hγ
/-- 由depIffSupp.2推出属于smDep。 -/
theorem qMemDep_5 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : psIdl K dep}
    (h : Q ∈ smDep p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun b hb => (depIffSupp.1 h b hb).trans hγ
/-- 由sm15推出sm15的上界。 -/
theorem unfoldSubmodLe (p : ℕ) [Fact p.Prime] {ν κ : Type} (n : ℕ) {k k' : ℕ} (hk : k ≤ k')
    (r : Pt p κ (psIdl K fun _ : ν => n)) : sm15 p K n k r ≤ sm15 p K n k' r := by
  unfold sm15
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => qMemDep_5 hQ ?_)
  exact_mod_cast hk
end Gen
/-- 由Nat.le_self_pow推出blockSize的上界。 -/
theorem kLeBlockSize (k : ℕ) : k ≤ blockSize k := (Nat.le_self_pow two_ne_zero k).trans (powLeBlockSize k)
section inverseAux_5
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p]
/-- 改写后证明和式恒等式。 -/
theorem coeffEq_386 {d : ℕ} {ι : Type} (l : ι) (m : ℕ) (δ : WittVector p K)
    (w : Fin d → Fin d → WittVector p K) (Nf : MvPolynomial (Fin d) ℤ)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a = map (Int.castRingHom _) Nf) :
    (∏ i : Fin d, ∑ a : Fin d, C (((δ * w i a).coeff 0) ^ p ^ m) * X (l, a) : MvPolynomial (ι × Fin d) K) =
      C ((δ.coeff 0 ^ p ^ m) ^ d) * rename (fun a => (l, a)) (map (Int.castRingHom K) Nf) := by
  have hφ : ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K))).comp
      (Int.castRingHom (WittVector p K)) = Int.castRingHom K := RingHom.ext_int _ _
  have h2 : map (Int.castRingHom K) Nf =
      map ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K)))
        (∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a) := by
    rw [hN, map_map, hφ]
  have hcc : ∀ x : WittVector p K, WittVector.constantCoeff (p := p) (R := K) x = x.coeff 0 := fun _ => rfl
  rw [h2]
  simp only [map_prod, map_sum, map_mul, map_C, map_X, rename_C, rename_X, RingHom.coe_comp,
    Function.comp_apply, iterateFrobenius_def, hcc, WittVector.mul_coeff_zero, mul_pow]
  simp only [mul_assoc, ← Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, map_pow]
end inverseAux_5
/-- 改写后证明属于Submodule.span。 -/
theorem inverseMemSubmod (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (n : ℕ) (θ : 𝓞 F) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (z : ι → 𝓞 F) (u : ℕ → ι) (σ : Fin d → (𝓞 F →+* (WittVector p (ResGeo.PFC p)))) (inverseAux_4 : PrimeCharPCond_112)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf) (j e : ℕ) :
    (wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ)))) ((∏ i, grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (X (u j, i))) ^ e) ∈
      Submodule.span (ResGeo.PFC p) {grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (MvPolynomial.map (Int.castRingHom _) (mvPolyAux_367 co Nf z u j)) ^ e} := by
  have hB' : ∀ i : Fin d, (wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ)))) (grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (X (u j, i))) =
      grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (∑ a : Fin d, C (((Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ i (θ ^ (a : ℕ))).coeff 0) ^ p ^ (n - 1)) *
        X (u j, a)) := fun i => inverseAux_4 p (ResGeo.PFC p) ι d n _ (u j, i)
  have hA : (wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ)))) (∏ i, grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (X (u j, i))) =
      (((Ring.inverse (Δ : (WittVector p (ResGeo.PFC p)))).coeff 0 ^ p ^ (n - 1)) ^ d) •
        grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (rename (fun a => (u j, a)) (map (Int.castRingHom (ResGeo.PFC p)) Nf)) := by
    rw [map_prod, Finset.prod_congr rfl fun i _ => hB' i, ← map_prod (grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p)),
      coeffEq_386 p (u j) (n - 1) _ (fun i a => σ i (θ ^ (a : ℕ))) Nf hN, ← smul_eq_C_mul, map_smul]
  obtain ⟨E, hE, hE2Aux⟩ : ∃ E : ℤ, mvPolyAux_367 co Nf z u j = C E * rename (fun a => (u j, a)) Nf ∧ E * E = 1 :=
    ⟨_, rfl, by split_ifs <;> norm_num⟩
  have hU : grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (MvPolynomial.map (Int.castRingHom _) (mvPolyAux_367 co Nf z u j)) =
      (E : (ResGeo.PFC p)) • grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (rename (fun a => (u j, a)) (map (Int.castRingHom (ResGeo.PFC p)) Nf)) := by
    rw [hE, map_mul, map_C, map_rename, Int.coe_castRingHom, ← smul_eq_C_mul, map_smul]
  have hMap_3 : (E : (ResGeo.PFC p)) * (E : (ResGeo.PFC p)) = 1 := by rw [← Int.cast_mul, hE2Aux, Int.cast_one]
  rw [map_pow, hA, hU, smul_pow, smul_pow]
  refine Submodule.mem_span_singleton.2 ⟨(((Ring.inverse (Δ : (WittVector p (ResGeo.PFC p)))).coeff 0 ^ p ^ (n - 1)) ^ d) ^ e * (E : (ResGeo.PFC p)) ^ e, ?_⟩
  rw [smul_smul, mul_assoc, ← mul_pow, hMap_3, one_pow, mul_one]
/-- 用外延性验证和式恒等式。 -/
theorem wittVectorEq (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} (θ : 𝓞 F) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (σ : 𝓞 F →+* (WittVector p (ResGeo.PFC p))) (integerAux_22 : ¬ (p : ℤ) ∣ Δ)
    (hcoAux : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)) (x : 𝓞 F) :
    ∑ a : Fin d, WittVector.map (algebraMap (ResGeo.PFC p) (ResGeo.PFC p)) (Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ (θ ^ (a : ℕ))) *
      ((co x a : ℤ) : (WittVector p (ResGeo.PFC p))) = σ x := by
  have hmapAux : ∀ w : (WittVector p (ResGeo.PFC p)), WittVector.map (algebraMap (ResGeo.PFC p) (ResGeo.PFC p)) w = w := fun w =>
    WittVector.ext fun i => by rw [WittVector.map_coeff]; rfl
  have hu : IsUnit (Δ : (WittVector p (ResGeo.PFC p))) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    have h0 : (Δ : (WittVector p (ResGeo.PFC p))).coeff 0 = (Δ : (ResGeo.PFC p)) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := (ResGeo.PFC p))) Δ
    rw [h0]
    intro h
    exact integerAux_22 ((CharP.intCast_eq_zero_iff (ResGeo.PFC p) p Δ).1 h)
  simp only [hmapAux]
  calc ∑ a : Fin d, Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ (θ ^ (a : ℕ)) * ((co x a : ℤ) : (WittVector p (ResGeo.PFC p))) =
        Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ ((Δ : 𝓞 F) * x) := by
        rw [hcoAux x, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_zsmul, zsmul_eq_mul]
        ring
    _ = σ x := by rw [map_mul, map_intCast, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
end GenInverseMulCancelTheory
open APF APF.PPM.WCP MvPolynomial NumberField
/-- 逐点验证PrimeCondCond_17。 -/
theorem inlInr_74 : PrimeCondCond_17 := by
  intro lKCond hVolumeBound inverseAux_4 reflAux_12 inlInr_149 inlInr inlInr_151 inlInr_153 F _ _ d ι κ _ _ _ n s k θ f Δ co Nf ρ' z ρ u g τ γ p _ σ hθ inlInr_152 _hn hEvalEqNorm hρ hrel integerAux_22 hσ hvan G hG
  have hN := inlInr_153 F d θ f Δ co Nf p σ hθ hEvalEqNorm hσ
  have hvAux : ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (wittVec2 p (ResGeo.PFC p) (fun q : ι × Fin d => co (z q.1) q.2)) ((wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ)))) G) = 0 := by
    refine hvan _ (reflAux_12 p (ResGeo.PFC p) (ι × Fin d) (κ × Fin d) (κ × Fin d) Unit n k (blockSize k) s (wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ)))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p)) (ρ' i))
      (fun q => τ q.1) (fun q => τ q.1 + arithmeticAux_66 k) γ (fun j => γ j + arithmeticAux_66 k * k)
      (fun j _ => (∏ i, grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (X (u j, i))) ^ g j)
      (fun j _ => grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (MvPolynomial.map (Int.castRingHom _) (mvPolyAux_367 co Nf z u j)) ^ g j)
      ?_ ?_ ?_ ?_ (Submodule.mem_map_of_mem hG))
    · refine GenInverseMulCancelTheory.toLinearMapLeN _ _ _ fun P hP a ha => ?_
      have hd := lKCond p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a
      refine GenInverseMulCancelTheory.qMemDep_12 hd ?_
      have h1 : idlEqP p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k := depIffSupp.1 hP a ha
      exact h1.trans (by exact_mod_cast GenInverseMulCancelTheory.kLeBlockSize k)
    · intro j _
      refine GenInverseMulCancelTheory.toLinearMapLeN _ _ _ fun P hP a ha => ?_
      have hP1 : idlEqP p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k :=
        depIffSupp.1 (Submodule.mem_inf.1 hP).1 a ha
      have hP2 : idlEqP p (fun q : ι × Fin d => τ q.1) a ≤ γ j := depIffSupp.1 (Submodule.mem_inf.1 hP).2 a ha
      have hd1Aux := GenInverseMulCancelTheory.qMemDep_12 (lKCond p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a) hP1
      have hd2Impl := GenInverseMulCancelTheory.qMemDep_12 (lKCond p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ))) τ a) hP2
      have hδ : (0 : ℝ) ≤ arithmeticAux_66 k := by unfold arithmeticAux_66; positivity
      have h3 := inlInr_149 p (ResGeo.PFC p) (ι × Fin d) n k (fun q => τ q.1) (arithmeticAux_66 k) (γ j) hδ (Submodule.mem_inf.2 ⟨hd1Aux, hd2Impl⟩)
      exact Submodule.mem_inf.2 ⟨GenInverseMulCancelTheory.qMemDep_5 hd1Aux (by exact_mod_cast GenInverseMulCancelTheory.kLeBlockSize k), h3⟩
    · exact (inlInr p (ResGeo.PFC p) (ι × Fin d) κ d n k (wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ)))) (fun q b => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) ^ (k + 1) * σ q (θ ^ (b : ℕ))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p)) (ρ' i))
        (inlInr_151 F d ι κ n k θ f Δ co ρ' ρ p σ hθ integerAux_22 hρ hrel)).trans
        (GenInverseMulCancelTheory.unfoldSubmodLe p n (GenInverseMulCancelTheory.kLeBlockSize k) _)
    · intro j _ _
      exact GenInverseMulCancelTheory.inverseMemSubmod p n θ Δ co Nf z u σ inverseAux_4 hN j (g j)
  have hE := hVolumeBound p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ))) (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) (fun q : ι × Fin d => co (z q.1) q.2))
  have hptAux : (fun q : ι × Fin d => ∑ a : Fin d, WittVector.map (algebraMap (ResGeo.PFC p) (ResGeo.PFC p)) ((fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ))) q.2 a) *
      wittVec2 p (ResGeo.PFC p) (fun q : ι × Fin d => co (z q.1) q.2) (q.1, a)) = fun q => σ q.2 (z q.1) :=
    funext fun q => GenInverseMulCancelTheory.wittVectorEq p θ Δ co (σ q.2) integerAux_22 hθ.coord (z q.1)
  have key : ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (fun q : ι × Fin d => σ q.2 (z q.1)) =
      (ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (wittVec2 p (ResGeo.PFC p) (fun q : ι × Fin d => co (z q.1) q.2))).comp (wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ)))) :=
    (congrArg (ev (ResGeo.PFC p) (fun _ : ι × Fin d => n)) hptAux.symm).trans hE.symm
  exact (DFunLike.congr_fun key G).trans (by rw [AlgHom.comp_apply]; exact hvAux)
end Arithmetic
end
end

/- P.M54797 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace EmbeddingsMatrixDiscrIsIntegralTheory
open NumberField
/-- 借助单调性证明范数的上界。 -/
theorem detLeCard_28 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A.det‖ ≤ (Fintype.card n : ℝ) ^ Fintype.card n * c ^ Fintype.card n := by
  rw [Matrix.det_apply']
  have perm11 : (Fintype.card (Equiv.Perm n) : ℝ) ≤ (Fintype.card n : ℝ) ^ Fintype.card n := by
    have h : Fintype.card (Equiv.Perm n) ≤ Fintype.card (n → n) :=
      Fintype.card_le_of_injective (fun σ : Equiv.Perm n => (σ : n → n)) DFunLike.coe_injective
    rw [Fintype.card_fun] at h
    exact_mod_cast h
  calc ‖∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i‖
      ≤ ∑ σ : Equiv.Perm n, ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm n, c ^ Fintype.card n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [norm_mul, norm_prod]
        have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hs, one_mul]
        calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : n, c := by
              gcongr with i
              exact hc _ _
          _ = c ^ Fintype.card n := by simp
    _ = (Fintype.card (Equiv.Perm n) : ℝ) * c ^ Fintype.card n := by simp
    _ ≤ (Fintype.card n : ℝ) ^ Fintype.card n * c ^ Fintype.card n :=
        mul_le_mul_of_nonneg_right perm11 (pow_nonneg hc0 _)
/-- 化简后证明范数的上界。 -/
theorem normLeMulHeight {F : Type} [Field F] [NumberField F] (φ : F →ₐ[ℚ] ℂ) (y : F) : ‖φ y‖ ≤ house y := by
  unfold house
  have := norm_le_pi_norm (canonicalEmbedding F y) (φ : F →+* ℂ)
  simpa using this
/-- 由定义得algebraMap恒等式。 -/
theorem aevalEqMvPowerSeries {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : (x : F) = algebraMap (𝓞 F) F x := rfl
end EmbeddingsMatrixDiscrIsIntegralTheory
open NumberField
/-- 分情形证明NumFieldPolyCond_12。 -/
theorem logDiscrMax : NumFieldPolyCond_12 := by
  intro F _ _ d θ f Δ hd hmonAux hfd oneLeExpExp hind hθ hΔ hArithLeAdd x v hx a
  have hX1 : 1 ≤ logDiscr_7 F := oneLeLogDiscr F
  have : Nonempty (Fin d) := ⟨a⟩
  set H : ℝ := max 1 (house (θ : F)) with hH
  set X : ℝ := max 1 (house (x : F)) with hAlgEqEval
  have exp149 : 1 ≤ H := le_max_left _ _
  have hLeMaxLeftEq_20 : 1 ≤ X := le_max_left _ _
  have hZImpl : LinearIndependent ℤ (fun a : Fin d => ((θ : F) ^ (a : ℕ))) := by
    have h := hind.map' ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
      (LinearMap.ker_eq_bot.2 (FaithfulSMul.algebraMap_injective (𝓞 F) F))
    convert h using 1
    funext j
    simp
  have hQ : LinearIndependent ℚ (fun a : Fin d => ((θ : F) ^ (a : ℕ))) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 hZImpl
  let b : Module.Basis (Fin d) ℚ F := basisOfLinearIndependentOfCardEqFinrank hQ (by simp [hd])
  have hb : ∀ j, b j = (θ : F) ^ (j : ℕ) := fun j => by simp [b]
  have hcard : Fintype.card (Fin d) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, hd, Fintype.card_fin]
  let e : Fin d ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  let M : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => e i ((θ : F) ^ (j : ℕ))
  have hM : Algebra.embeddingsMatrixReindex ℚ ℂ b e = M.transpose := by
    ext i j
    simp [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, M, hb]
  have hdisc := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  rw [hM, Matrix.det_transpose] at hdisc
  have hint : IsIntegral ℤ (Algebra.discr ℚ b) := by
    refine Algebra.discr_isIntegral ℚ (fun j => ?_)
    rw [hb]
    exact (RingOfIntegers.isIntegral_coe θ).pow _
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hn0Aux : n ≠ 0 := by
    rintro rfl
    apply Algebra.discr_not_zero_of_basis ℚ b
    rw [← hn]
    simp
  have hdetAux : 1 ≤ ‖M.det‖ := by
    have h2 : ‖M.det‖ ^ 2 = |(n : ℝ)| := by
      rw [← norm_pow, ← hdisc, ← hn]
      simp
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0Aux
    nlinarith [norm_nonneg M.det]
  have hEval6 : ∀ i, (Δ : ℂ) * e i (x : F) = ∑ j, M i j * (v j : ℂ) := by
    intro i
    have h := congrArg (fun y : 𝓞 F => e i (algebraMap (𝓞 F) F y)) hx
    simp only [map_mul, map_intCast, map_sum, zsmul_eq_mul, map_pow] at h
    rw [EmbeddingsMatrixDiscrIsIntegralTheory.aevalEqMvPowerSeries x, h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [M, mul_comm]
  have periodPair : M.mulVec (fun j => (v j : ℂ)) = fun i => (Δ : ℂ) * e i (x : F) := by
    funext i
    rw [hEval6 i]
    rfl
  have hcrAux : M.det • (fun j => (v j : ℂ)) = M.adjugate.mulVec (fun i => (Δ : ℂ) * e i (x : F)) := by
    rw [← periodPair, Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    simp [Matrix.smul_mulVec]
  have hca : M.det * (v a : ℂ) = ∑ i, M.adjugate a i * ((Δ : ℂ) * e i (x : F)) := by
    have h := congrFun hcrAux a
    simpa [Matrix.mulVec, dotProduct] using h
  have realAux_46 : 0 < H := lt_of_lt_of_le one_pos exp149
  have hXPos : 0 < X := lt_of_lt_of_le one_pos hLeMaxLeftEq_20
  have hNormLeX : ∀ i j, ‖M i j‖ ≤ H ^ d := by
    intro i j
    simp only [M, Matrix.of_apply, map_pow, norm_pow]
    calc ‖e i (θ : F)‖ ^ (j : ℕ) ≤ H ^ (j : ℕ) :=
          pow_le_pow_left₀ (norm_nonneg _) ((EmbeddingsMatrixDiscrIsIntegralTheory.normLeMulHeight (e i) _).trans (le_max_right _ _)) _
      _ ≤ H ^ d := pow_le_pow_right₀ exp149 (le_of_lt j.isLt)
  have hadj : ∀ i, ‖M.adjugate a i‖ ≤ (d : ℝ) ^ d * (H ^ d) ^ d := by
    intro i
    rw [Matrix.adjugate_apply]
    have hc : ∀ k l, ‖M.updateRow i (Pi.single a 1) k l‖ ≤ H ^ d := by
      intro k l
      by_cases hk : k = i
      · subst hk
        rw [Matrix.updateRow_self]
        have h1 : ‖(Pi.single a (1 : ℂ) : Fin d → ℂ) l‖ ≤ 1 := by
          by_cases hl : l = a
          · subst hl
            simp
          · simp [hl]
        exact h1.trans (one_le_pow₀ exp149)
      · rw [Matrix.updateRow_ne hk]
        exact hNormLeX k l
    have h := EmbeddingsMatrixDiscrIsIntegralTheory.detLeCard_28 _ (H ^ d) (le_of_lt (pow_pos realAux_46 _)) hc
    simpa [Fintype.card_fin] using h
  have hw : ∀ i, ‖(Δ : ℂ) * e i (x : F)‖ ≤ max 1 |(Δ : ℝ)| * X := by
    intro i
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul (le_max_right _ _) ((EmbeddingsMatrixDiscrIsIntegralTheory.normLeMulHeight (e i) _).trans (le_max_right _ _))
      (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _))
  have hbound : |(v a : ℝ)| ≤ (d : ℝ) * ((d : ℝ) ^ d * (H ^ d) ^ d) * (max 1 |(Δ : ℝ)| * X) := by
    have h1 : ‖M.det * (v a : ℂ)‖ ≤ (d : ℝ) * ((d : ℝ) ^ d * (H ^ d) ^ d) * (max 1 |(Δ : ℝ)| * X) := by
      rw [hca]
      calc ‖∑ i, M.adjugate a i * ((Δ : ℂ) * e i (x : F))‖
          ≤ ∑ i, ‖M.adjugate a i * ((Δ : ℂ) * e i (x : F))‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin d, ((d : ℝ) ^ d * (H ^ d) ^ d) * (max 1 |(Δ : ℝ)| * X) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul]
            exact mul_le_mul (hadj i) (hw i) (norm_nonneg _) (le_trans (norm_nonneg _) (hadj i))
        _ = (d : ℝ) * ((d : ℝ) ^ d * (H ^ d) ^ d) * (max 1 |(Δ : ℝ)| * X) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    rw [norm_mul, Complex.norm_intCast] at h1
    have h2 : |(v a : ℝ)| ≤ ‖M.det‖ * |(v a : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hdetAux
    linarith
  have hd1Aux : (1 : ℝ) ≤ d := by
    have : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact a.elim0)
    exact_mod_cast this
  have hDPos : (0 : ℝ) < d := lt_of_lt_of_le one_pos hd1Aux
  have hCPos : (0 : ℝ) < max 1 |(Δ : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hBLtP : (0 : ℝ) < (d : ℝ) ^ d := pow_pos hDPos _
  have hHp : (0 : ℝ) < (H ^ d) ^ d := pow_pos (pow_pos realAux_46 _) _
  have hR1 : (1 : ℝ) ≤ (d : ℝ) ^ d * (H ^ d) ^ d :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1Aux) (one_le_pow₀ (one_le_pow₀ exp149))
  have hmax : max 1 |(v a : ℝ)| ≤ (d : ℝ) * ((d : ℝ) ^ d * (H ^ d) ^ d) * (max 1 |(Δ : ℝ)| * X) :=
    max_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1Aux hR1)
      (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hLeMaxLeftEq_20)) hbound
  have hL : Real.log (max 1 |(v a : ℝ)|) ≤ Real.log (d : ℝ) + ((d : ℝ) * Real.log d + (d : ℝ) * ((d : ℝ) * Real.log H))
      + (Real.log (max 1 |(Δ : ℝ)|) + Real.log X) := by
    have h := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    rw [Real.log_mul (mul_ne_zero hDPos.ne' (mul_ne_zero hBLtP.ne' hHp.ne')) (mul_ne_zero hCPos.ne' hXPos.ne'),
      Real.log_mul hDPos.ne' (mul_ne_zero hBLtP.ne' hHp.ne'), Real.log_mul hBLtP.ne' hHp.ne',
      Real.log_mul hCPos.ne' hXPos.ne'] at h
    simp only [Real.log_pow] at h
    exact h
  have hLogEqBy : Real.log (d : ℝ) ≤ d := by
    have := Real.log_le_sub_one_of_pos hDPos
    linarith
  have hLogEqLogNonneg_19 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1Aux
  have logDiscr_22 : Real.log H ≤ 2 * ((d : ℝ) + 1) * logDiscr_7 F := hθ
  have hLogEq_185 : Real.log (max 1 |(Δ : ℝ)|) ≤ 4 * ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := hArithLeAdd
  have hc : (primitiveElementConstant d : ℝ) = 16 * ((d : ℝ) + 1) ^ 3 := by
    unfold primitiveElementConstant
    push_cast
    ring
  have hd0Aux : (0 : ℝ) ≤ d := le_of_lt hDPos
  have t1 : (d : ℝ) * Real.log d ≤ (d : ℝ) * d := mul_le_mul_of_nonneg_left hLogEqBy hd0Aux
  have t2 : (d : ℝ) * ((d : ℝ) * Real.log H) ≤ (d : ℝ) * ((d : ℝ) * (2 * ((d : ℝ) + 1) * logDiscr_7 F)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left logDiscr_22 hd0Aux) hd0Aux
  have t3A : (d : ℝ) + (d : ℝ) * d ≤ ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := by
    have h1 : (d : ℝ) + (d : ℝ) * d ≤ ((d : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg (d : ℝ)]
    have h2 : ((d : ℝ) + 1) ^ 3 ≤ ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := le_mul_of_one_le_right (by positivity) hX1
    linarith
  have univPiFinset : (d : ℝ) * ((d : ℝ) * (2 * ((d : ℝ) + 1) * logDiscr_7 F)) ≤ 2 * ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := by
    have h1 : (d : ℝ) * d ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : (0 : ℝ) ≤ 2 * ((d : ℝ) + 1) * logDiscr_7 F := mul_nonneg (by positivity) (by linarith)
    calc (d : ℝ) * ((d : ℝ) * (2 * ((d : ℝ) + 1) * logDiscr_7 F)) = ((d : ℝ) * d) * (2 * ((d : ℝ) + 1) * logDiscr_7 F) := by ring
      _ ≤ ((d : ℝ) + 1) ^ 2 * (2 * ((d : ℝ) + 1) * logDiscr_7 F) := mul_le_mul_of_nonneg_right h1 h2
      _ = 2 * ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := by ring
  show Real.log (max 1 |(v a : ℝ)|) ≤ Real.log X + (primitiveElementConstant d : ℝ) * logDiscr_7 F
  rw [hc]
  have ltOfLeOfNeSubAddCancel : 0 ≤ ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := mul_nonneg (by positivity) (by linarith)
  linarith
end Arithmetic
end
end

/- P.M81298 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
noncomputable section
namespace Arithmetic
namespace VerschiebungFrobeniusExistsEqPowTheory
open APF Polynomial
section Witt
variable (p : ℕ) [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p]
/-- 用归纳法证明WittVector等条件同时成立。 -/
theorem wittVectorEqCoeff_30 (y : WittVector p k) : ∀ n : ℕ,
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
/-- 分情形证明WittVector的等价刻画。 -/
theorem wittVectorIffCoeff_2 (n : ℕ) (x : WittVector p k) :
    (p : WittVector p k) ^ n ∣ x ↔ ∀ i < n, x.coeff i = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i hi
    rw [mul_comm]
    exact (wittVectorEqCoeff_30 p y n).1 i hi
  · intro h
    by_cases hx : x = 0
    · rw [hx]; exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
    by_cases hmn : n ≤ m
    · exact (pow_dvd_pow _ hmn).mul_right _
    · exfalso
      have h1 := h m (by omega)
      have h2 := (wittVectorEqCoeff_30 p b m).2 0
      rw [zero_add, mul_comm] at h2
      rw [h2] at h1
      exact hb (pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.mp h1)
omit [PerfectRing k p] in
/-- 用外延性验证WittVector.truncate恒等式。 -/
theorem wittVectorIffCoeff_4 (n : ℕ) (x y : WittVector p k) :
    WittVector.truncate n x = WittVector.truncate n y ↔ ∀ i < n, x.coeff i = y.coeff i := by
  constructor
  · intro h i hi
    have := congrArg (fun t => TruncatedWittVector.coeff ⟨i, hi⟩ t) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    ext i
    simp [WittVector.coeff_truncate, h i i.2]
omit [PerfectRing k p] in
/-- 改写后证明coeff的等价刻画。 -/
theorem coeffIff_21 (n : ℕ) (x y : WittVector p k) :
    (∀ i < n, (x - y).coeff i = 0) ↔ ∀ i < n, x.coeff i = y.coeff i := by
  have h0 : ∀ i < n, (x - y).coeff i = 0 ↔ (x - y).coeff i = (0 : WittVector p k).coeff i := by
    intro i _; simp
  rw [← wittVectorIffCoeff_4 p n x y, ← sub_eq_zero, ← map_sub, ← (WittVector.truncate n).map_zero,
    wittVectorIffCoeff_4 p n (x - y) 0]
  simp
/-- 改写后证明属于Ideal.span。 -/
theorem idealIffCoeff_4 (n : ℕ) (x : WittVector p k) :
    x ∈ ((Ideal.span {(p : WittVector p k)}) ^ n • ⊤ : Submodule (WittVector p k) (WittVector p k)) ↔
      ∀ i < n, x.coeff i = 0 := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact wittVectorIffCoeff_2 p n x
/-- 改写后证明SMOD的等价刻画。 -/
theorem sMODIffCoeff_2 (n : ℕ) (x y : WittVector p k) :
    x ≡ y [SMOD ((Ideal.span {(p : WittVector p k)}) ^ n • ⊤ : Submodule (WittVector p k) (WittVector p k))] ↔
      ∀ i < n, x.coeff i = y.coeff i := by
  rw [SModEq.sub_mem, idealIffCoeff_4, coeffIff_21]
/-- 用外延性验证IsAdicComplete。 -/
theorem isAdicIdeal3 : IsAdicComplete (Ideal.span {(p : WittVector p k)}) (WittVector p k) where
  haus' x hx := by
    ext i
    have := (sMODIffCoeff_2 p (i + 1) x 0).1 (hx (i + 1)) i (Nat.lt_succ_self i)
    simpa using this
  prec' f hf := by
    refine ⟨WittVector.mk p (fun i => (f (i + 1)).coeff i), fun n => ?_⟩
    rw [sMODIffCoeff_2]
    intro i hi
    exact ((sMODIffCoeff_2 p (i + 1) _ _).1 (hf (Nat.succ_le_of_lt hi)) i (Nat.lt_succ_self i)).symm
end Witt
end VerschiebungFrobeniusExistsEqPowTheory
open APF VerschiebungFrobeniusExistsEqPowTheory in
/-- 改写后证明PrimePolyCond_4。 -/
theorem haveICharP_8 : PrimePolyCond_4 := by
  intro p _ f a hmonAux oneLeExpExp hderAux
  haveI : CharP (ResGeo.PFC p) p := inferInstance
  haveI : PerfectRing (ResGeo.PFC p) p := inferInstance
  haveI := isAdicIdeal3 p (k := ResGeo.PFC p)
  haveI := IsAdicComplete.henselianRing (WittVector p (ResGeo.PFC p)) (Ideal.span {(p : WittVector p (ResGeo.PFC p))})
  have c0 : ∀ x : WittVector p (ResGeo.PFC p), ∀ g : Polynomial ℤ,
      (Polynomial.aeval x g).coeff 0 = Polynomial.aeval (x.coeff 0) g := by
    intro x g
    have := Polynomial.hom_eval₂ g (algebraMap ℤ (WittVector p (ResGeo.PFC p)))
      (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) x
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    convert this using 2
    all_goals first | rfl | exact RingHom.ext_int _ _
  have h1 : ∀ z : WittVector p (ResGeo.PFC p), z ∈ Ideal.span {(p : WittVector p (ResGeo.PFC p))} ↔ z.coeff 0 = 0 := by
    intro z
    rw [Ideal.mem_span_singleton, ← pow_one (p : WittVector p (ResGeo.PFC p)), wittVectorIffCoeff_2]
    exact ⟨fun h => h 0 Nat.one_pos, fun h i hi => by rw [Nat.lt_one_iff.mp hi]; exact h⟩
  set F := f.map (algebraMap ℤ (WittVector p (ResGeo.PFC p))) with hF
  obtain ⟨α, hRootsEqMultiset, hα⟩ := HenselianRing.is_henselian F (hmonAux.map _) (WittVector.teichmuller p a) (by
      rw [h1, hF, Polynomial.eval_map_algebraMap, c0, WittVector.teichmuller_coeff_zero]
      exact oneLeExpExp) (by
      rw [hF, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero _ ?_)
      rw [c0, WittVector.teichmuller_coeff_zero]
      exact hderAux)
  refine ⟨α, ?_, ?_⟩
  · have := hRootsEqMultiset
    rwa [Polynomial.IsRoot, hF, Polynomial.eval_map_algebraMap] at this
  · have := (coeffIff_21 p 1 α (WittVector.teichmuller p a)).1 (fun i hi => by
      rw [Nat.lt_one_iff.mp hi]; exact (h1 _).1 hα) 0 Nat.one_pos
    rw [this, WittVector.teichmuller_coeff_zero]
end Arithmetic
end
end

/- P.M50428 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace MemToAddSubgroupToAddSubgroupTheory
open APF APF.PPM.WCP MvPolynomial
section gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {σ : Type} {dep : σ → ℕ}
/-- 化简后证明属于smDep2。 -/
theorem depMemSubmodDep_21 (ω : σ → ℝ) : (1 : psIdl K dep) ∈ smDep2 p dep K ω 0 := by
  have h := powDep2 (zero_mem (smDep2 p dep K ω 0)) 0
  simpa using h
/-- 用归纳法证明属于smDep2。 -/
theorem prodMemSubmodDep_5 {ω : σ → ℝ} {α : Type} (s : Finset α) (g : α → psIdl K dep) (e : α → ℝ)
    (h : ∀ i ∈ s, g i ∈ smDep2 p dep K ω (e i)) : ∏ i ∈ s, g i ∈ smDep2 p dep K ω (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMemSubmodDep_21 (p := p) (K := K) (dep := dep) ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulDep3 (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 改写后证明属于smDep2。 -/
theorem depMembership_12 (ω : σ → ℝ) (v : inrE dep) : (X v : psIdl K dep) ∈ smDep2 p dep K ω (ω v.1.1 * natBd p v) := by
  rw [depIffSupp2]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), idlEqP, Finsupp.weight_single, one_smul]
/-- 改写后证明属于smDep2。 -/
theorem depMemSubmodDep_12 (ω : σ → ℝ) (x : K) : (C x : psIdl K dep) ∈ smDep2 p dep K ω 0 := by
  rw [depIffSupp2]
  intro a ha
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), idlEqP, map_zero]
variable (p K dep) in
/-- 由smDep2构造depAux_62。 -/
def depAux_62 (ω : σ → ℝ) (c : ℝ) : WVD.MulSubgroups (psIdl K dep) where
  F γ := (smDep2 p dep K ω (c * γ)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup]
    simpa using depMemSubmodDep_21 (p := p) (K := K) (dep := dep) ω
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup] at ha hb ⊢
    have h := mulDep3 ha hb
    rw [Int.cast_add, mul_add]
    exact h
/-- 由定义得属于depAux_62。 -/
theorem depIffSubmodDep_2 {ω : σ → ℝ} {c : ℝ} {γ : ℤ} {x : psIdl K dep} :
    x ∈ (depAux_62 p K dep ω c).F γ ↔ x ∈ smDep2 p dep K ω (c * γ) := Iff.rfl
end gen
section lin
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {d n : ℕ}
/-- 逐点定义depAux_123。 -/
abbrev depAux_123 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ) (ω : ι → ℝ) (l : ι) :
    WVD.MulSubgroups (psIdl K (fun _ : ι × Fin d => n)) :=
  depAux_62 p K (fun _ : ι × Fin d => n) (fun q => ω q.1) (ω l * ((p : ℝ) / (p : ℝ) ^ n))
omit [Fact p.Prime] in
/-- 整理多项式得幂恒等式。 -/
theorem finsupp4 (ω : ι → ℝ) (l : ι) (j : ℕ) :
    ω l * ((p : ℝ) / (p : ℝ) ^ n) * (((1 * (p : ℤ) ^ j : ℤ)) : ℝ) = ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  push_cast
  rw [pow_succ]
  ring
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem univGt (ω : ι → ℝ) (l : ι) (a : Fin d) (m : ℕ) :
    WVD.AnalyticAtH (depAux_123 p K ι d n ω l) 1 m (aevalId p (fun _ : ι × Fin d => n) K (l, a)) := by
  intro j _
  rw [depIffSubmodDep_2]
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with h
  · have hx := depMembership_12 (p := p) (K := K) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d => ω q.1) (⟨((l, a), j), h⟩ : inrE (fun _ : ι × Fin d => n))
    rw [finsupp4]
    exact hx
  · exact zero_mem _
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem depGt_10 (ω : ι → ℝ) (l : ι) (m : ℕ) (c : WittVector p K) :
    WVD.AnalyticAtH (depAux_123 p K ι d n ω l) 0 m (WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) c) := by
  intro j _
  rw [depIffSubmodDep_2, WittVector.map_coeff]
  simpa using depMemSubmodDep_12 (p := p) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d => ω q.1) (c.coeff j)
/-- 由mprA推出WVD.AnalyticAtH。 -/
theorem depGt_11 (ω : ι → ℝ) (l : ι) (m : ℕ) (c : Fin d → WittVector p K) :
    WVD.AnalyticAtH (depAux_123 p K ι d n ω l) 1 m
      (∑ a : Fin d, WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c a) *
        aevalId p (fun _ : ι × Fin d => n) K (l, a)) :=
  WVD.AnalyticAtH.mprA fun a _ => ((depGt_10 ω l m (c a)).mul (univGt ω l a m)).ofeqA (zero_add 1)
/-- 改写后证明属于smDep2。 -/
theorem wittVectorMemSubmodDep_2 (ω : ι → ℝ) (c : Fin d → Fin d → WittVector p K) (v : inrE (fun _ : ι × Fin d => n)) :
    (∑ a : Fin d, WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c v.1.1.2 a) *
        aevalId p (fun _ : ι × Fin d => n) K (v.1.1.1, a)).coeff v.1.2 ∈
      smDep2 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) ((fun q : ι × Fin d => ω q.1) v.1.1 * natBd p v) := by
  have h := depGt_11 (n := n) ω v.1.1.1 v.1.2 (c v.1.1.2) v.1.2 le_rfl
  rw [depIffSubmodDep_2, finsupp4] at h
  exact h
end lin
end MemToAddSubgroupToAddSubgroupTheory
open APF APF.PPM.WCP MvPolynomial MemToAddSubgroupToAddSubgroupTheory in
/-- 改写后证明该结论。 -/
theorem aevalMonomMapOne : PrimeWittVectorCond_23 := by
  intro p _ K _ ι d n c ω a
  simp only [wittVectorAevalEq_2, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  have e : idlEqP p (fun q : ι × Fin d => ω q.1) a =
      ∑ v ∈ a.support, (a v : ℝ) * ((fun q : ι × Fin d => ω q.1) v.1.1 * natBd p v) := by
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  rw [e]
  exact prodMemSubmodDep_5 _ _ _ fun v _ => powDep2 (wittVectorMemSubmodDep_2 ω c v) (a v)
end Arithmetic
end
end

/- P.M54439 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
noncomputable section
namespace Arithmetic
open NumberField Module
/-- 由house推出共轭绝对值的上界。 -/
lemma houseLeX_2 {F : Type} [Field F] [NumberField F] (x : F) (X : ℝ) (hX : 0 ≤ X)
    (h : ∀ w : InfinitePlace F, w x ≤ X) : house x ≤ X := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hX).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this
/-- 借助单调性证明minkowskiBound的上界。 -/
lemma mixedEmbeddingLeNNReal_2 (F : Type) [Field F] [NumberField F] :
    mixedEmbedding.minkowskiBound F 1 ≤
      ((NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F : NNReal) : ENNReal) := by
  rw [mixedEmbedding.minkowskiBound, mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
    Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
    mixedEmbedding.finrank, mixedEmbedding.volume_fundamentalDomain_latticeBasis,
    ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
  gcongr
  calc _ ≤ (1 : ENNReal) * _ := by
        gcongr
        exact pow_le_one₀ (by positivity) (ENNReal.inv_le_one.2 one_le_two)
    _ = _ := one_mul _
/-- 由多项式不等式推出所需的θ存在。 -/
lemma intermediateFieldEqHouse_2 (F : Type) [Field F] [NumberField F] :
    ∃ θ : 𝓞 F, IntermediateField.adjoin ℚ {(θ : F)} = ⊤ ∧
      house (θ : F) ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2 := by
  set B : NNReal := NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F + 1 with hB
  have integerAux_17 : (B : ℝ) = Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 1 := by
    simp only [hB, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_one, NNReal.coe_ofNat,
      Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  have hB0 : (0 : ℝ) ≤ B := B.2
  have hlt : mixedEmbedding.minkowskiBound F 1 < (B : ENNReal) :=
    lt_of_le_of_lt (mixedEmbeddingLeNNReal_2 F) (ENNReal.coe_lt_coe.2 (lt_add_one _))
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  suffices h : ∃ θ : 𝓞 F, IntermediateField.adjoin ℚ {(θ : F)} = ⊤ ∧
      ∀ w : InfinitePlace F, w (θ : F) ≤ (B : ℝ) + 1 by
    obtain ⟨θ, h1, h2⟩ := h
    refine ⟨θ, h1, ?_⟩
    have := houseLeX_2 (θ : F) ((B : ℝ) + 1) (by linarith) h2
    rw [integerAux_17] at this; linarith
  rcases InfinitePlace.isReal_or_isComplex w₀ with h | h
  · obtain ⟨θ, h1, h2⟩ := mixedEmbedding.exists_primitive_element_lt_of_isReal F h (B := B)
      (lt_of_lt_of_le hlt (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2
        (mixedEmbedding.one_le_convexBodyLTFactor F))))
    refine ⟨θ, h1, fun w => ?_⟩
    have hm : max B 1 = B := max_eq_left (le_add_of_nonneg_left (by positivity))
    have := h2 w
    rw [hm] at this
    linarith
  · obtain ⟨θ, h1, h2⟩ := mixedEmbedding.exists_primitive_element_lt_of_isComplex F h (B := B)
      (lt_of_lt_of_le hlt (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2
        (mixedEmbedding.one_le_convexBodyLT'Factor F))))
    refine ⟨θ, h1, fun w => (h2 w).le.trans ?_⟩
    calc Real.sqrt (1 + (B : ℝ) ^ 2) ≤ Real.sqrt (((B : ℝ) + 1) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = (B : ℝ) + 1 := Real.sqrt_sq (by linarith)
/-- 由多项式不等式推出对数的上界。 -/
lemma logBound_408 (d : ℕ) (A h : ℝ) (hA : 1 ≤ A) (hh : h ≤ Real.sqrt A * 2 ^ d + 2) :
    Real.log (max 1 h) ≤ 2 * (d + 1) * (1 + Real.log A) := by
  have h2Aux_3 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hS : Real.sqrt A ≤ A := by
    calc Real.sqrt A ≤ Real.sqrt (A ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = A := Real.sqrt_sq (by linarith)
  have hM : max 1 h ≤ 2 ^ (d + 2) * A := by
    have e : (2 : ℝ) ^ (d + 2) = 4 * 2 ^ d := by rw [pow_add]; norm_num; ring
    rw [e]
    refine max_le (by nlinarith) ?_
    nlinarith
  have diffExp : Real.log (max 1 h) ≤ Real.log (2 ^ (d + 2) * A) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hM
  rw [Real.log_mul (by positivity) (by linarith), Real.log_pow] at diffExp
  have hl2Aux : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hLogEqLogNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL : 0 ≤ Real.log A := Real.log_nonneg hA
  have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  push_cast at diffExp
  nlinarith [mul_nonneg hd0Aux hL, mul_le_mul_of_nonneg_left hl2Aux (by linarith : (0 : ℝ) ≤ (d : ℝ) + 2)]
/-- 改写后证明该结论。 -/
theorem finrankEqSum : NumFieldFinrankCond_201 := by
  intro F _ _ d hd
  obtain ⟨θ, h1, h2⟩ := intermediateFieldEqHouse_2 F
  rw [hd] at h2
  refine ⟨θ, ?_, ?_⟩
  · rw [← hd]
    exact (Field.primitive_element_iff_minpoly_natDegree_eq _ _).1 h1
  · have hA : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    unfold logDiscr_7
    exact logBound_408 d _ _ hA h2
end Arithmetic
end
end

/- P.M96583 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial
namespace SupportSumMonomCoeffMemRestrictTheory
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 化简后证明ev恒等式。 -/
theorem evalId5L {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : Pt p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, aeval_X]
  exact h v.1.1 v.1.2 v.2
/-- 化简后证明ψ.comp恒等式。 -/
theorem wittVectorEq_46 {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (n : ℕ)
    (ψ : S →ₐ[K] S') (z : Pt p ι S) :
    ψ.comp (ev K (fun _ : ι => n) z) = ev K (fun _ : ι => n) (fun l => WittVector.map ψ.toRingHom (z l)) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, AlgHom.comp_apply, aeval_X, WittVector.map_coeff]
  rfl
/-- 改写后证明属于smDep3。 -/
theorem submodDepMembership_17 (lKCond : PrimeWittVectorCond_23) (κ : Type) (d n k : ℕ) (e : Fin d → Fin d → WittVector p K)
    {P : psIdl K (fun _ : κ × Fin d => n)}
    (hP : P ∈ smDep3 p (fun _ : κ × Fin d => n) K 1 1 ⊓ smDep p (fun _ : κ × Fin d => n) K 1 k) :
    wittVectorAevalEq_2 p K κ d n e P ∈ smDep3 p (fun _ : κ × Fin d => n) K 1 1 ⊓ smDep p (fun _ : κ × Fin d => n) K 1 k := by
  rw [Submodule.mem_inf] at hP
  obtain ⟨h1, h2⟩ := hP
  rw [smDep3, mem_restrictSupport_iff] at h1
  rw [smDep, mem_restrictSupport_iff] at h2
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ (fun a ha => ?_)
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hd : wittVectorAevalEq_2 p K κ d n e (monomial a 1) ∈
      smDep2 p (fun _ : κ × Fin d => n) K 1 (idlEqP p (1 : κ × Fin d → ℝ) a) :=
    lKCond p K κ d n e (fun _ => 1) a
  rw [smDep2, mem_restrictSupport_iff] at hd
  have ha1Aux : 1 ≤ idlEqP p (1 : κ × Fin d → ℝ) a := h1 ha
  have ha2Aux : idlEqP p (1 : κ × Fin d → ℝ) a ≤ k := h2 ha
  rw [Submodule.mem_inf, smDep3, smDep, mem_restrictSupport_iff, mem_restrictSupport_iff]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have hb' : idlEqP p (1 : κ × Fin d → ℝ) b = idlEqP p (1 : κ × Fin d → ℝ) a := hd hb
    show 1 ≤ idlEqP p (1 : κ × Fin d → ℝ) b
    rw [hb']
    exact ha1Aux
  · have hb' : idlEqP p (1 : κ × Fin d → ℝ) b = idlEqP p (1 : κ × Fin d → ℝ) a := hd hb
    show idlEqP p (1 : κ × Fin d → ℝ) b ≤ k
    rw [hb']
    exact ha2Aux
end SupportSumMonomCoeffMemRestrictTheory
open SupportSumMonomCoeffMemRestrictTheory in
/-- 逐步推得该结论。 -/
theorem algHomToLinearMapApply (lKCond : PrimeWittVectorCond_23) (hVolumeBound : PrimeWittVectorCond_25) : PrimeWittVectorCond_33 := by
  intro p _ K _ ν κ d n k ψ e r r' h
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  refine ⟨wittVectorAevalEq_2 p K κ d n e P, SupportSumMonomCoeffMemRestrictTheory.submodDepMembership_17 lKCond κ d n k e hP, ?_⟩
  have h1 := hVolumeBound p K κ d n e (psIdl K (fun _ : ν => n)) r'
  have h2 := SupportSumMonomCoeffMemRestrictTheory.wittVectorEq_46 (K := K) n ψ r
  simp only [AlgHom.toLinearMap_apply]
  calc ev K (fun _ : κ × Fin d => n) r' (wittVectorAevalEq_2 p K κ d n e P)
      = ((ev K (fun _ : κ × Fin d => n) r').comp (wittVectorAevalEq_2 p K κ d n e)) P := rfl
    _ = ev K (fun _ : κ × Fin d => n) (fun l => WittVector.map ψ.toRingHom (r l)) P := by
        rw [h1]
        congr 1
        apply SupportSumMonomCoeffMemRestrictTheory.evalId5L
        intro l j hj
        rw [MvPolynomial.algebraMap_eq]
        exact (h l.1 l.2 j hj).symm
    _ = (ψ.comp (ev K (fun _ : κ × Fin d => n) r)) P := by rw [h2]
    _ = ψ (ev K (fun _ : κ × Fin d => n) r P) := rfl
end Arithmetic
end
end

/- P.M26455 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
noncomputable section
namespace Arithmetic
open NumberField
/-- 由多项式不等式推出对数的上界。 -/
theorem logLePrimitiveElementConstant (d : ℕ) (X L : ℝ) (hX : 1 ≤ X) (hL : L ≤ 2 * (d + 1) * X) :
    (d : ℝ) * (Real.log 2 + L) ≤ ((primitiveElementConstant d : ℕ) : ℝ) * X := by
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hc : ((primitiveElementConstant d : ℕ) : ℝ) = 16 * ((d : ℝ) + 1) ^ 3 := by unfold primitiveElementConstant; push_cast; ring
  rw [hc]
  have e1 : (d : ℝ) * (Real.log 2 + L) ≤ (d : ℝ) * (X + 2 * (d + 1) * X) := by
    apply mul_le_mul_of_nonneg_left _ hd; linarith
  have e2 : (d : ℝ) * (X + 2 * (d + 1) * X) = ((d : ℝ) * (1 + 2 * (d + 1))) * X := by ring
  have e3A : (d : ℝ) * (1 + 2 * (d + 1)) ≤ 16 * ((d : ℝ) + 1) ^ 3 := by nlinarith
  have e4 : ((d : ℝ) * (1 + 2 * (d + 1))) * X ≤ 16 * ((d : ℝ) + 1) ^ 3 * X :=
    mul_le_mul_of_nonneg_right e3A (by linarith)
  linarith
/-- 由线性关系推出intHt的上界。 -/
theorem logBound_616 (c : ℤ) (d : ℕ) (H : ℝ) (hH : 1 ≤ H) (hc : |(c : ℝ)| ≤ H ^ d * 2 ^ d) :
    intHt c ≤ (d : ℝ) * (Real.log 2 + Real.log H) := by
  unfold intHt
  have hpos : (0 : ℝ) < 2 * H := by linarith
  have hgeAux : (1 : ℝ) ≤ (2 * H) ^ d := one_le_pow₀ (by linarith)
  have hm : max 1 |(c : ℝ)| ≤ (2 * H) ^ d := by
    rw [mul_pow]; apply max_le _ (by linarith)
    linarith [show (1:ℝ) ≤ 2 ^ d * H ^ d from by rw [← mul_pow]; exact hgeAux]
  calc Real.log (max 1 |(c : ℝ)|) ≤ Real.log ((2 * H) ^ d) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hm
    _ = (d : ℝ) * (Real.log 2 + Real.log H) := by
        rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)]
/-- 逐点验证该结论。 -/
theorem isIntegralRingOfIntegers : NumFieldFinrankCond_205 := by
  intro F _ _ d θ hd hdegAux hH
  have hint : IsIntegral ℤ (θ : F) := RingOfIntegers.isIntegral_coe θ
  have hmapAux : minpoly ℚ (θ : F) = (minpoly ℤ (θ : F)).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hMinpolyEq_11 : (minpoly ℤ (θ : F)).natDegree = d := by
    rw [← hdegAux, hmapAux, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)]
  refine ⟨minpoly ℤ (θ : F), minpoly.monic hint, hMinpolyEq_11, ?_, ?_, ?_⟩
  · rw [RingOfIntegers.minpoly_coe]; exact minpoly.aeval ℤ θ
  · have h1 := linearIndependent_pow (K := ℚ) (θ : F)
    rw [hdegAux] at h1
    have h2 : LinearIndependent ℤ (fun a : Fin d => (θ : F) ^ (a : ℕ)) :=
      (LinearIndependent.iff_fractionRing ℤ ℚ).2 h1
    refine LinearIndependent.of_comp ((algebraMap (𝓞 F) F).toAddMonoidHom.toIntLinearMap) ?_
    convert h2 using 1
    funext a
    simp
  · intro i
    have hc := NumberField.Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := (θ : F))
      (fun φ => (NumberField.canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
    rw [hmapAux, Polynomial.coeff_map, hd] at hc
    have hc' : |((minpoly ℤ (θ : F)).coeff i : ℝ)| ≤ (max 1 (house (θ : F))) ^ d * 2 ^ d := by
      have e : ‖(algebraMap ℤ ℚ) ((minpoly ℤ (θ : F)).coeff i)‖ = |((minpoly ℤ (θ : F)).coeff i : ℝ)| := by
        simp [Int.norm_eq_abs]
      rw [e, max_comm] at hc
      refine hc.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast Nat.choose_le_two_pow d (d / 2)
    have exp149 : (1 : ℝ) ≤ max 1 (house (θ : F)) := le_max_left _ _
    exact (logBound_616 _ d _ exp149 hc').trans
      (logLePrimitiveElementConstant d (logDiscr_7 F) _ (oneLeLogDiscr F) hH)
end Arithmetic
end
end

/- P.M42898 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic.E
/-- 要求该结论。 -/
abbrev ConstantFamilyCond : Prop := ConstantFamily.ComputableComparisonConstant
/-- 要求该结论。 -/
abbrev ArithCond_324 : Prop := ComputableAuxConstantCond
end Arithmetic.E.PosMatSubD
end

/- P.M35813 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic Arithmetic.E Arithmetic.modularCard
/-- 由hQ推出该结论。 -/
theorem abc_of_logRadicalBoundAbove (hH : CoprimeAbcStatementCond) (hV : HeightOneSpectrumIdealCond) (hI : InjectiveHeightOneSpectrumCond) (hN : ArithCond_185) (hQ : AbcStatementRelativeInequalityAt_6) : NaturalInequalityAtOfLogRadicalBound :=
  fun n A h => hQ hH (hN hV hI) _ A (by positivity) h
/-- 由hD推出两项条件等条件同时成立。 -/
theorem abcStatementComputableRelativeAbc_3 (hD : DepCardCond_2 ConstantFamily.comparisonConstantDiagonal) (hP : ConstantMCond auxiliaryConstant) (h₁ : ConstantMCondConstantMCond) (h₂ : ConstantCConstantHCond) (h₃ : ConstStmt)
    (hO : BlockSizeCardCond blockSize) (hF : NumFieldLmulCharpolyCond F.arithmeticAux_18) (hA : CardPrimeCond) (hc : MonicCondSubmodCond)
    (subfieldAux_10 : ConstantFamilyCond) (xC : ArithCond_324) (cm : Computable MonicCond.inlAux_6) (mat23 : Computable MonicCond.inlAux_18)
    (hH : CoprimeAbcStatementCond) (hV : HeightOneSpectrumIdealCond) (hI : InjectiveHeightOneSpectrumCond) (hN : ArithCond_185) (hQ : AbcStatementRelativeInequalityAt_6) :
    AbcStatement.ComputableRelativeAbc ∧ AbcStatement.ComputableNaturalAbc ∧ AbcStatement.ComputableRelativeAbcFixedExponent :=
  have h := abcStatementComputableRelativeAbc_5 hD hP h₁ h₂ h₃ hO hF hA hc subfieldAux_10 xC (coeffEqComputable primrecUnpaired coeffEqPrimrec)
    (coeffEqComputable_4 primrecUnpaired coeffEqPrimrec) cm mat23 (abc_of_logRadicalBoundAbove hH hV hI hN hQ)
  ⟨h.1, h.2, abcStatementComputableRelativeAbc h.1⟩
end Arithmetic.E.PosMatSubD
end

/- P.M29895 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic Arithmetic.E Arithmetic.modularCard
/-- 由定义得ArithCond_324。 -/
theorem coeffEqComputable_2 : ArithCond_324 := by
  have hC := coeffEqComputable_3 primrecUnpaired coeffEqPrimrec
  refine ⟨(computableGtPow (computableGtC 2) (computableGtPow (computableGtC 2) (coeffEq (coeffMemW (computableGtC 100000) Computable.id) (computableGtC 100000)))).of_eq fun m => rfl,
    fun D P hD hP => ?_⟩
  have hmqAux : Computable (constantM D P) :=
    (hP.comp (coeffMemW (coeffMemW (computableGtC 2) Computable.id) (hD.comp (coeffMemW (computableGtC 20) (computableGtPow Computable.id (computableGtC 4)))))).of_eq
      fun k => rfl
  have hcqImpl : Computable (constantC (constantM D P)) := (coeffMemW (coeffEq (hmqAux.comp hC) (computableGtC 1)) hC).of_eq fun k => rfl
  exact (computableGtPow (coeffMemW (coeffMemW (computableGtC (10 ^ 4)) (computableGtPow Computable.id (computableGtC 8)))
    (coeffEq (hcqImpl.comp (coeffMemW (computableGtC 1000) (computableGtPow Computable.id (computableGtC 8)))) (computableGtC 1))) (computableGtC 2)).of_eq fun k => rfl
end Arithmetic.E.PosMatSubD
end

/- P.M48886 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF MvPolynomial NumberField
/-- 用归纳法证明CharZero。 -/
theorem charZeroWittVector_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    CharZero (WittVector p K) := by
  have hp : (p : WittVector p K) ≠ 0 := by
    intro h
    have h1 := WittVector.coeff_p_pow (p := p) (R := K) 1
    rw [pow_one, h, WittVector.zero_coeff] at h1
    exact zero_ne_one h1
  refine charZero_of_inj_zero fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_contra h0
    by_cases hd : p ∣ n
    · obtain ⟨n', rfl⟩ := hd
      have hn' : n' ≠ 0 := by rintro rfl; exact h0 (mul_zero p)
      have hlt : n' < p * n' :=
        lt_mul_left (Nat.pos_of_ne_zero hn') (Fact.out : p.Prime).one_lt
      push_cast at hn
      exact mul_ne_zero hp (fun h => hn' (ih n' hlt h)) hn
    · have := congrArg (WittVector.constantCoeff (p := p) (R := K)) hn
      rw [map_natCast, map_zero, CharP.cast_eq_zero_iff K p] at this
      exact hd this
/-- 逐点验证两项恒等式。 -/
theorem pEqQ_33 {R : Type} [CommRing R] [IsDomain R] [CharZero R] {d : ℕ}
    (P Q : MvPolynomial (Fin d) R)
    (h : ∀ m : Fin d → ℤ, eval (fun i => (m i : R)) P = eval (fun i => (m i : R)) Q) : P = Q := by
  classical
  rw [← sub_eq_zero]
  refine eq_zero_of_eval_zero_at_prod_finset (P - Q)
    (fun _ => (Finset.range ((P - Q).totalDegree + 1)).image fun k : ℕ => ((k : ℤ) : R))
    (fun i => ?_) fun x hx => ?_
  · rw [Finset.card_image_of_injective _ ?_, Finset.card_range]
    · exact Nat.lt_succ_of_le (degreeOf_le_totalDegree _ i)
    · intro a b hab
      exact_mod_cast (Int.cast_injective hab : (a : ℤ) = b)
  · choose k _ hkx using fun i => Finset.mem_image.1 (hx i)
    have hx' : x = fun i => (((k i : ℕ) : ℤ) : R) := funext fun i => (hkx i).symm
    rw [hx', map_sub, h, sub_self]
/-- 用归纳法证明NumFieldPolyCond_21。 -/
theorem charZeroWittVector : NumFieldPolyCond_21 := by
  intro F _ _ d θ f Δ co Nf p _ σ _ hN hσ
  have : CharZero (WittVector p (ResGeo.PFC p)) := charZeroWittVector_2 p _
  refine pEqQ_33 _ _ fun m => ?_
  have hx : ∀ i, (∑ a : Fin d, σ i (θ ^ (a : ℕ)) * ((m a : ℤ) : WittVector p (ResGeo.PFC p))) =
      σ i (∑ a : Fin d, m a • θ ^ (a : ℕ)) := by
    intro i
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [zsmul_eq_mul, map_mul, map_intCast, mul_comm]
  calc eval (fun i => ((m i : ℤ) : WittVector p (ResGeo.PFC p)))
        (∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a)
      = ∏ i : Fin d, σ i (∑ a : Fin d, m a • θ ^ (a : ℕ)) := by
        simp only [map_prod, map_sum, map_mul, eval_C, eval_X]
        exact Finset.prod_congr rfl fun i _ => (hx i).trans (map_sum _ _ _)
    _ = ((Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)) : ℤ) : WittVector p (ResGeo.PFC p)) := hσ _
    _ = ((eval m Nf : ℤ) : WittVector p (ResGeo.PFC p)) := by rw [hN]
    _ = eval (fun i => ((m i : ℤ) : WittVector p (ResGeo.PFC p))) (map (Int.castRingHom _) Nf) := by
        clear hN
        induction Nf using MvPolynomial.induction_on with
        | C a => simp
        | add P Q hP hQ => simp [hP, hQ]
        | mul_X P i hP => simp [hP]
end Arithmetic
end
end

/- P.M89042 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF NumberField
/-- 由线性关系推出幂的上界。 -/
theorem powLePrimitiveElementConstant (d : ℕ) : 4 * ((d : ℝ) + 1) ^ 3 ≤ (primitiveElementConstant d : ℝ) := by
  unfold primitiveElementConstant
  push_cast
  have : 0 ≤ ((d : ℝ) + 1) ^ 3 := by positivity
  linarith
/-- 由线性关系推出乘积的上界。 -/
theorem addLePrimitiveElementConstant (d : ℕ) : 2 * ((d : ℝ) + 1) ≤ (primitiveElementConstant d : ℝ) := by
  unfold primitiveElementConstant
  push_cast
  have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h2 : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith
/-- 逐点验证ArithCond_298。 -/
theorem logDiscrZeroLeOne : ArithCond_298 := by
  intro coeToRingHomAux_2 hMin hMulEqBy_2 hAnalyticAtLeMax F _ _ d hd
  have hX : 0 ≤ logDiscr_7 F := zero_le_one.trans (oneLeLogDiscr F)
  obtain ⟨θ, hdegAux, hθ⟩ := coeToRingHomAux_2 F d hd
  obtain ⟨f, hmonAux, hfd, oneLeExpExp, hind, coeffAux_64⟩ := hMin F d θ hd hdegAux hθ
  obtain ⟨Δ, hNeA, hrootsAux_8, hArithLeAdd, hcoord⟩ := hMulEqBy_2 F d θ f hd hmonAux hfd oneLeExpExp hind hθ
  choose c hc using hcoord
  have huniq : ∀ v w : Fin d → ℤ,
      ∑ a : Fin d, v a • θ ^ (a : ℕ) = ∑ a : Fin d, w a • θ ^ (a : ℕ) → v = w := by
    intro v w h
    have h0 : ∑ a : Fin d, (v - w) a • θ ^ (a : ℕ) = 0 := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self]
    funext a
    have := Fintype.linearIndependent_iff.1 hind (v - w) h0 a
    simpa [sub_eq_zero] using this
  have haddAux : ∀ x y : 𝓞 F, c (x + y) = c x + c y := by
    intro x y
    apply huniq
    rw [← hc (x + y)]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [← hc x, ← hc y, mul_add]
  let co : 𝓞 F →+ (Fin d → ℤ) := AddMonoidHom.mk' c haddAux
  have hcoAux : ∀ x, co x = c x := fun _ => rfl
  refine ⟨θ, f, Δ, co, ?_⟩
  exact
    { rank := hd
      monic := hmonAux
      hNatDegreeEqD := hfd
      root := oneLeExpExp
      indep := hind
      norm2 := hrootsAux_8
      ne := hNeA
      hPrimitiveElementConstantBound := le_trans hArithLeAdd (mul_le_mul_of_nonneg_right (powLePrimitiveElementConstant d) hX)
      hCoeffLePrimitiveElementConstant := coeffAux_64
      hθ := le_trans hθ (mul_le_mul_of_nonneg_right (addLePrimitiveElementConstant d) hX)
      coord := fun x => by rw [hcoAux]; exact hc x
      hLogBound_22 := fun x a => by
        rw [hcoAux]
        exact hAnalyticAtLeMax F d θ f Δ hd hmonAux hfd oneLeExpExp hind hθ hNeA hArithLeAdd x (c x) (hc x) a }
end Arithmetic
end
end

/- P.M15300 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
/-- 由powLeBlockSize推出BlockSizeCardCond。 -/
theorem blockSizeAux_13 (h1 : NumFieldFinrankCond_95) (h2 : NumFieldPolyCond_20) (h3 : NumFieldPolyCond_9) (h4 : NumFieldPolyCond_11) (h5 : NumFieldPolyCond_19) (h6Aux : NumFieldPolyCond_15) :
    BlockSizeCardCond blockSize := by
  classical
  refine ⟨powLeBlockSize, ?_⟩
  intro d ι κ _ _ n s k J₀ Q hι hκ hd hn0Aux hn hs hC
  intro F _ _ hF J z ρ u g τ γ M hJ₀ isCoprimeIdeal_4 hz hρ hu hM hNormBound_4
  obtain ⟨θ, f, Δ, co, hT⟩ := h1 F d hF
  obtain ⟨Nf, hNdImpl, hNBound_5, hNe⟩ := h2 F d θ f Δ co hT
  have hQPos : (0 : ℝ) < (((Q + 1) * blockSize k : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.succ_pos Q) (blockSizePos k))
  obtain ⟨ρ', hNatBd2, continuousAux_99, hErrEqMulLeMulOfNonnegRight⟩ := h3 F d k θ f Δ co hT ι κ ρ (J / (((Q + 1) * blockSize k : ℕ) : ℝ))
    (fun i => (hρ i).1) (fun i a => (le_div_iff₀' hQPos).2 ((hρ i).2.1 a))
  obtain ⟨p, hp, integerAux_22, hpk, hvan⟩ := h5 F d ι κ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M hT hι hκ hd hn0Aux hn hs
    hNdImpl hNBound_5 hNe hNatBd2 continuousAux_99 hErrEqMulLeMulOfNonnegRight hC hJ₀ isCoprimeIdeal_4 hz hρ hu hM hNormBound_4
  have hΔ : ¬ (p : ℤ) ∣ Δ := fun h => integerAux_22 (dvd_mul_of_dvd_right h M)
  obtain ⟨σ, hσ⟩ := h4 F d θ f Δ co hT p hΔ
  refine ⟨p, hp, σ, fun h => integerAux_22 (dvd_mul_of_dvd_left h Δ),
    lt_of_le_of_lt (le_trans (Nat.le_self_pow two_ne_zero k) (powLeBlockSize k)) hpk, hσ, ?_⟩
  exact h6Aux F d ι κ n s k θ f Δ co Nf ρ' z ρ u g τ γ p σ hT hd hn0Aux hNe (fun i => (hρ i).1) hErrEqMulLeMulOfNonnegRight hΔ hσ hvan
/-- 由blockSizeAux_13推出BlockSizeCardCond。 -/
theorem blockSizeAux_8 (t0 : ArithCond_298) (t1 : NumFieldFinrankCond_201) (t2 : NumFieldFinrankCond_205) (t3A : NumFieldPolyCond_10) (univPiFinset : NumFieldPolyCond_12)
    (n1 : NumFieldPolyCond_20) (r1 : NumFieldPolyCond_9) (e0 : ArithCond_316) (e1 : PrimePolyCond_4) (a1 : NumFieldPolyCond_19)
    (x0 : PrimeCondCond_17) (x1 : PrimeWittVectorCond_23) (x2Aux : PrimeWittVectorCond_25) (powBdA2 : PrimeCharPCond_112) (powBd8 : PrimeCond_25) (valPos6 : PrimeSubmodDepCond_5) (powBdBdLe : PrimeWittVectorCond_33)
    (mulLePow7 : NumFieldPolyCond_13) (powBd43 : NumFieldPolyCond_21) : BlockSizeCardCond blockSize :=
  blockSizeAux_13 (t0 t1 t2 t3A univPiFinset) n1 r1 (e0 e1) a1 (x0 x1 x2Aux powBdA2 powBd8 valPos6 powBdBdLe mulLePow7 powBd43)
end Arithmetic
end
end

/- P.M07721 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial
/-- 改写后证明系数恒等式。 -/
theorem aevalEqEqCoeff_7 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (l : ι × Fin d) :
    wittVectorAevalEq_2 p K ι d n c ((aevalId p (fun _ : ι × Fin d => n) K l).coeff 0) =
      ∑ a : Fin d, C ((c l.2 a).coeff 0) * (aevalId p (fun _ : ι × Fin d => n) K (l.1, a)).coeff 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : ∀ m : ι × Fin d, (aevalId p (fun _ : ι × Fin d => 0) K m).coeff 0 = 0 := fun m => by
      simp [aevalId]
    simp [h0]
  · have hX : (aevalId p (fun _ : ι × Fin d => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : inrE fun _ : ι × Fin d => n) := by
      simp [aevalId, hn]
      try rfl
    rw [hX, wittVectorAevalEq_2, ev]
    erw [aeval_X]
    change WittVector.constantCoeff (∑ a : Fin d, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
/-- 改写后证明PrimeCharPCond_112。 -/
theorem aevalEqCoeff : PrimeCharPCond_112 := by
  intro p _ K _ _ ι _ _ d n c q
  have hb : ∀ m : ι × Fin d, grpOver p (fun _ : ι × Fin d => n) K (X m) =
      (aevalId p (fun _ : ι × Fin d => n) K m).coeff 0 ^ p ^ (n - 1) := fun m => by
    rw [grpOver, aeval_X]
  rw [hb, map_pow, aevalEqEqCoeff_7, sum_pow_char_pow, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, hb, mul_pow, grpOver, aeval_C, algebraMap_eq, map_pow]
end Arithmetic
end
end

/- P.M62127 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial
/-- 用归纳法证明PrimeCond_25。 -/
theorem keyNull_2 : PrimeCond_25 := by
  intro p _ K _ ν κ κ' φ n k k' s ψ r r' τ τ' γ γ' U U' hD hB h0 hU
  have key : ∀ j, j ≤ s →
      (null p K n k r τ γ U j).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [null]
    | succ j ih =>
      intro hj
      have hjs : j < s := hj
      have ih' := ih (Nat.le_of_succ_le hj)
      rw [null, null, Submodule.map_sup]
      refine sup_le_sup ih' ?_
      refine (Submodule.map_inf_le _).trans (inf_le_inf (hB j hjs) ?_)
      refine le_iInf fun f => (Submodule.map_mono (iInf_le _ f)).trans ?_
      rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup]
      have hspanA : (Submodule.span K {U j f}).map ψ.toLinearMap ≤ Submodule.span K {U' j f} := by
        rw [Submodule.map_span, Set.image_singleton]
        exact Submodule.span_le.2 (by simpa using hU j hjs f)
      exact mul_le_mul' (sup_le_sup (sup_le_sup hspanA h0) ih') hD
  exact key s le_rfl
end Arithmetic
end
end

/- P.M43809 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace MemInfWeightApplyTheory
open APF APF.PPM.WCP MvPolynomial
/-- 整理多项式得和式恒等式。 -/
theorem addEq_1183 (p : ℕ) {ν : Type} {dep : ν → ℕ} (τ : ν → ℝ) (δ : ℝ) (a : ProjH dep) :
    idlEqP p (fun l => τ l + δ) a = idlEqP p τ a + δ * idlEqP p 1 a := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [nsmul_eq_mul, Pi.one_apply]
  ring
end MemInfWeightApplyTheory
open APF.PPM.WCP in
/-- 由多项式不等式推出PrimeSubmodDepCond_5。 -/
theorem submodMemInf_2 : PrimeSubmodDepCond_5 := by
  intro p _ K _ ν n k τ δ γ hδ Q hQ
  rw [Submodule.mem_inf] at hQ
  obtain ⟨h1, h2⟩ := hQ
  rw [depIffSupp] at h1 h2 ⊢
  intro a ha
  have e1 : idlEqP p 1 a ≤ (k : ℝ) := h1 a ha
  have e2 : idlEqP p τ a ≤ γ := h2 a ha
  rw [MemInfWeightApplyTheory.addEq_1183]
  nlinarith [mul_le_mul_of_nonneg_left e1 hδ]
end Arithmetic
end
end

/- P.M92411 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace HomCompCInverseMulCancelTheory
open APF APF.PPM.WCP MvPolynomial NumberField
/-- 改写后证明幂恒等式。 -/
theorem evalEq_471 {A S σ' : Type} [CommRing A] [CommRing S] (g : A →+* S) (Δ : A) (u : S)
    (hu : u * g Δ = 1) (e : ℕ) (P : MvPolynomial σ' A) (hP : P.totalDegree ≤ e) (Y : σ' → S) :
    u ^ e * eval₂ g Y (evalNe2 Δ e P) = eval₂ g (fun l => u * Y l) P := by
  unfold evalNe2
  conv_rhs => rw [P.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval₂_monomial, eval₂_monomial, map_mul, map_pow]
  have hs : (m.sum fun _ t => t) ≤ e := (le_totalDegree hm).trans hP
  have hprodA : (m.prod fun l t => (u * Y l) ^ t) = u ^ (m.sum fun _ t => t) * m.prod fun l t => Y l ^ t := by
    simp only [mul_pow]
    rw [Finsupp.prod_mul]
    congr 1
    unfold Finsupp.prod Finsupp.sum
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hprodA]
  have he : u ^ e = u ^ (m.sum fun _ t => t) * u ^ (e - m.sum fun _ t => t) := by
    rw [← pow_add, Nat.add_sub_cancel' hs]
  have h1 : u ^ (e - m.sum fun _ t => t) * g Δ ^ (e - m.sum fun _ t => t) = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [he]
  linear_combination (g (P.coeff m) * u ^ (m.sum fun _ t => t) * m.prod fun l t => Y l ^ t) * h1
/-- 逐点验证和式恒等式。 -/
theorem evalEqAeval_45 {A S ι : Type} [CommRing A] [CommRing S] {d k : ℕ} (θ : A) (Δ : ℤ)
    (ρ' : Fin d → MvPolynomial (ι × Fin d) ℤ) (P : MvPolynomial ι A)
    (g : A →+* S) (U : ι × Fin d → S) (u : S) (hu : u * (Δ : S) = 1) (hP : P.totalDegree ≤ k)
    (hrel : ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom A) (ρ' b) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalNe2 (Δ : A) (k + 1) P)) :
    eval₂ g (fun l => u * ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) P =
      u ^ (k + 1) * ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by
  have hu' : u * g (Δ : A) = 1 := by rw [map_intCast]; exact hu
  have h := congrArg (eval₂Hom g U) hrel
  have hL : eval₂Hom g U (∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom A) (ρ' b)) =
      ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, eval₂Hom_C, coe_eval₂Hom, eval₂_map, aeval_def]
    congr 2
    exact Subsingleton.elim _ _
  have hR : eval₂Hom g U (aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalNe2 (Δ : A) (k + 1) P)) =
      eval₂ g (fun l => ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) (evalNe2 (Δ : A) (k + 1) P) := by
    rw [aeval_def, hom_eval₂, MvPolynomial.algebraMap_eq, eval₂Hom_comp_C]
    congr 1
    funext l
    simp only [map_sum, map_mul, eval₂Hom_C, eval₂Hom_X']
  rw [hL, hR] at h
  calc eval₂ g (fun l => u * ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) P
      = u ^ (k + 1) * eval₂ g (fun l => ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) (evalNe2 (Δ : A) (k + 1) P) :=
        (evalEq_471 g (Δ : A) u hu' (k + 1) P (hP.trans (Nat.le_succ k)) _).symm
    _ = u ^ (k + 1) * ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by rw [h]
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明IsUnit。 -/
theorem isUnitWittVector_7 (Δ : ℤ) (h : ¬ (p : ℤ) ∣ Δ) : IsUnit (Δ : WittVector p (ResGeo.PFC p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (Δ : WittVector p (ResGeo.PFC p)).coeff 0 = (Δ : ResGeo.PFC p) := by
    have := map_intCast (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) Δ
    rwa [WittVector.constantCoeff_apply] at this
  rw [h0]
  intro hz
  exact h ((CharP.intCast_eq_zero_iff (ResGeo.PFC p) p Δ).1 hz)
/-- 用外延性验证WittVector.map恒等式。 -/
theorem wittVector_104 {K σ' : Type} [CommRing K] (ψ : MvPolynomial σ' K →ₐ[K] MvPolynomial σ' K) :
    (WittVector.map (p := p) ψ.toRingHom).comp (WittVector.map (C : K →+* MvPolynomial σ' K)) =
      WittVector.map C := by
  refine RingHom.ext fun x => WittVector.ext fun m => ?_
  rw [RingHom.comp_apply, WittVector.map_coeff, WittVector.map_coeff]
  have := ψ.commutes (x.coeff m)
  rw [MvPolynomial.algebraMap_eq] at this
  exact this
/-- 逐点验证WittVector.truncate恒等式。 -/
theorem wittVectorEq_165 {A R ι : Type} [CommRing A] [CommRing R] (n : ℕ) (g : A →+* WittVector p R)
    (φ : WittVector p R →+* WittVector p R) (hφ : φ.comp g = g) (x y : ι → WittVector p R)
    (hxy : ∀ l, WittVector.truncate n (φ (x l)) = WittVector.truncate n (y l)) (P : MvPolynomial ι A) :
    WittVector.truncate n (φ (eval₂ g x P)) = WittVector.truncate n (eval₂ g y P) := by
  rw [hom_eval₂ P g φ x, hφ, hom_eval₂, hom_eval₂]
  congr 1
  funext l
  exact hxy l
/-- 验证WittVector.truncate恒等式。 -/
theorem wittVectorEq_144 (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (l : ι) (q : Fin d) :
    WittVector.truncate n (WittVector.map (wittVectorAevalEq_2 p K ι d n c).toRingHom (aevalId p (fun _ : ι × Fin d => n) K (l, q))) =
      WittVector.truncate n (∑ a : Fin d, WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c q a) *
        aevalId p (fun _ : ι × Fin d => n) K (l, a)) :=
by
  have h := wittVecE2 (K := K) (dep := fun _ : ι × Fin d => n)
    (fun q' : ι × Fin d => ∑ a : Fin d, WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c q'.2 a) *
      aevalId p (fun _ : ι × Fin d => n) K (q'.1, a)) (l, q)
  unfold wittVectorAevalEq_2
  exact h
end HomCompCInverseMulCancelTheory
open APF APF.PPM.WCP MvPolynomial NumberField HomCompCInverseMulCancelTheory in
/-- 改写后证明NumFieldPolyCond_13。 -/
theorem hunitWittVector : NumFieldPolyCond_13 := by
  intro F _ _ d ι κ n k θ f Δ co ρ' ρ p _ σ _hT integerAux_22 hdegAux hrel i q j hj
  have hunit := isUnitWittVector_7 (p := p) Δ integerAux_22
  have hu : WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))
      (Ring.inverse (Δ : WittVector p (ResGeo.PFC p))) *
      (Δ : WittVector p (psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))) = 1 := by
    rw [← map_intCast (WittVector.map (p := p) (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))) Δ,
      ← map_mul, Ring.inverse_mul_cancel _ hunit, map_one]
  have hE := evalEqAeval_45 θ Δ (fun b => ρ' (i, b)) (ρ i)
    ((WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))).comp (σ q))
    (aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p)) _ hu (hdegAux i) (hrel i)
  beta_reduce at hE
  refine DepVec.wittIffCoeff.1 ?_ j hj
  have hR : (∑ b : Fin d, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))
        (Ring.inverse (Δ : WittVector p (ResGeo.PFC p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) *
        aeval (aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p)) (ρ' (i, b))) =
      WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))
        (Ring.inverse (Δ : WittVector p (ResGeo.PFC p))) ^ (k + 1) *
        ∑ b : Fin d, ((WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))).comp
          (σ q)) (θ ^ (b : ℕ)) * aeval (aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p)) (ρ' (i, b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, map_pow, RingHom.comp_apply, mul_assoc]
  rw [hR, ← hE]
  refine wittVectorEq_165 n _ _ ?_ _ _ (fun l => ?_) (ρ i)
  · rw [← RingHom.comp_assoc, wittVector_104]
  · rw [wittVectorEq_144]
    refine congrArg (WittVector.truncate (p := p) n) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, RingHom.comp_apply, mul_assoc]
end Arithmetic
end
end

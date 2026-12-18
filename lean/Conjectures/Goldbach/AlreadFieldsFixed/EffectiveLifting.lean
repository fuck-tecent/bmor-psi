import Conjectures.Goldbach.AlreadFieldsFixed.MixedEmbeddingLattices
import Conjectures.Goldbach.AlreadFieldsFixed.EliminationOverFractions
import Conjectures.Goldbach.AlreadFieldsFixed.BoundedDegreeFibres

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 在坐标代换中保留分式表示的大小界，由此控制提升后的覆盖。 -/

/- P.M22373 -/
/- 控制消元所需的次数和系数的增长。 -/
section
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.UniformEffectiveAlgebra
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.WittTaylorExpansion Arithmetic.V.MvPolyPolyRootClsData
  Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst CharZeroPointCond)
open Arithmetic.V.EffectiveLogDerivatives (SubmonoidEtaleCoordinatesIsOpenData)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)
namespace TrailingCoeffNonzeroIffNonzeroTheory
section Point
variable {K F : Type} [Field K] [Field F] (z : PtA K F)
/-- 化简后证明z.val恒等式。 -/
theorem eval13 (y : z.A) : z.val y = z.φ y := by
  simp [PtA.val]
/-- 化简后证明z.val为零。 -/
theorem valEqZero2 : z.val 0 = 0 := by
  simpa using eval13 z 0
/-- 改写后证明乘积恒等式。 -/
theorem algMap2 {y y' : K} (hy : y ∈ z.A) (hy' : y' ∈ z.A) : z.val (y * y') =
    z.val y * z.val y' := by
  have h := eval13 z (⟨y, hy⟩ * ⟨y', hy'⟩)
  rw [map_mul, ← eval13, ← eval13] at h
  exact h
variable [Algebra F K] (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
/-- 逐点定义polynomialMvPoly_19。 -/
def polynomialMvPoly_19 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    MvPolynomial (γ ⊕ σ) ℤ →+* z.A :=
  eval₂Hom (Int.castRingHom z.A) (Sum.elim (fun k => ⟨algebraMap F K (c k), (hF _).1⟩) fun i =>
      ⟨u i, hu i⟩)
/-- 逐点定义mvPolyAux_443。 -/
def mvPolyAux_443 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) : MvPolynomial σ F →+* z.A :=
  eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hF f).1) fun i => ⟨u i, hu i⟩
include hF
/-- 化简后证明z.A.subtype.comp恒等式。 -/
theorem subtypeEqDerivation {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (polynomialMvPoly_19 z hF c u hu) = derivationAux_2 (algebraMap F K ∘ c) u := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [polynomialMvPoly_19, derivationAux_2]
  · rintro (k | i) <;> simp [polynomialMvPoly_19, derivationAux_2]
/-- 改写后证明z.φ.comp恒等式。 -/
theorem derivationEq_33 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (polynomialMvPoly_19 z hF c u hu) = derivationAux_2 c (z.val ∘ u) := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [polynomialMvPoly_19, derivationAux_2]
  · rintro (k | i)
    · simp only [polynomialMvPoly_19, RingHom.comp_apply, derivationAux_2, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [← eval13]
      exact (hF _).2
    · simp only [polynomialMvPoly_19, RingHom.comp_apply, derivationAux_2, coe_eval₂Hom, eval₂_X, Sum.elim_inr,
          Function.comp_apply]
      rw [← eval13]
/-- 化简后证明z.A.subtype.comp恒等式。 -/
theorem subtypeEqAeval_2 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (mvPolyAux_443 z hF u hu) = (aeval u).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f; simp [mvPolyAux_443]
  · intro i; simp [mvPolyAux_443]
/-- 改写后证明z.φ.comp恒等式。 -/
theorem mvPolyEqAeval_16 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (mvPolyAux_443 z hF u hu) = (aeval (z.val ∘ u)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f
    simp only [mvPolyAux_443, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe,
      aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← eval13]
    exact (hF f).2
  · intro i
    simp only [mvPolyAux_443, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe,
      aeval_X, Function.comp_apply]
    rw [← eval13]
/-- 改写后证明属于z.A。 -/
theorem derivationEq_31 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    derivationAux_2 (algebraMap F K ∘ c) u P ∈ z.A ∧ z.val (derivationAux_2 (algebraMap F K ∘ c) u P) =
        derivationAux_2 c (z.val ∘ u) P := by
  have e1 : derivationAux_2 (algebraMap F K ∘ c) u P = (polynomialMvPoly_19 z hF c u hu P : K) :=
    (RingHom.congr_fun (subtypeEqDerivation z hF c u hu) P).symm
  refine ⟨e1 ▸ (polynomialMvPoly_19 z hF c u hu P).2, ?_⟩
  rw [e1, eval13, ← RingHom.comp_apply, derivationEq_33 z hF c u hu]
/-- 改写后证明属于z.A。 -/
theorem algebraMapEq_111 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) {Θ : K}
    (hΘ : Θ ∈ z.A)
    (q : Polynomial (MvPolynomial (γ ⊕ σ) ℤ)) :
    evalDerivation (algebraMap F K ∘ c) u Θ q ∈ z.A ∧
      z.val (evalDerivation (algebraMap F K ∘ c) u Θ q) = evalDerivation c (z.val ∘ u) (z.val Θ) q := by
  let ψ := Polynomial.eval₂RingHom (polynomialMvPoly_19 z hF c u hu) ⟨Θ, hΘ⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (derivationAux_2 (algebraMap F K ∘ c) u) Θ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← subtypeEqDerivation z hF c u hu]
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (derivationAux_2 c (z.val ∘ u)) (z.val Θ) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← derivationEq_33 z hF c u hu]
    · simp [ψ, eval13 z ⟨Θ, hΘ⟩]
  have e1 : evalDerivation (algebraMap F K ∘ c) u Θ q = (ψ q : K) := (RingHom.congr_fun h1 q).symm
  refine ⟨e1 ▸ (ψ q).2, ?_⟩
  rw [e1, eval13, ← RingHom.comp_apply, h2]
  rfl
/-- 改写后证明属于z.A。 -/
theorem evalEq_87 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) {y : K} (hy : y ∈ z.A)
    (R : Polynomial (MvPolynomial σ F)) :
    R.eval₂ (aeval u).toRingHom y ∈ z.A ∧
      z.val (R.eval₂ (aeval u).toRingHom y) = R.eval₂ (aeval (z.val ∘ u)).toRingHom (z.val y) := by
  let ψ := Polynomial.eval₂RingHom (mvPolyAux_443 z hF u hu) ⟨y, hy⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (aeval u).toRingHom y := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (subtypeEqAeval_2 z hF u hu) p
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (aeval (z.val ∘ u)).toRingHom (z.val y) := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (mvPolyEqAeval_16 z hF u hu) p
    · simp [ψ, eval13 z ⟨y, hy⟩]
  have e1 : R.eval₂ (aeval u).toRingHom y = (ψ R : K) := (RingHom.congr_fun h1 R).symm
  refine ⟨e1 ▸ (ψ R).2, ?_⟩
  rw [e1, eval13, ← RingHom.comp_apply, h2]
  rfl
end Point
section cardinalAux_3
variable {γ σ F : Type} [Field F]
/-- 改写后证明derivationAux_2恒等式。 -/
theorem derivationEqAeval {S : Type} [CommRing S] (c : γ → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    derivationAux_2 c x P = aeval (Sum.elim c x) P := by
  rw [derivationAux_2, aeval_def, algebraMap_int_eq]
  rfl
/-- 改写后证明derivationAux_2恒等式。 -/
theorem derivationEq_22 {γ' S : Type} [CommRing S] (j : γ → γ') (c : γ' → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) : derivationAux_2 c x (rename (Sum.map j id) P) = derivationAux_2 (c ∘ j) x P := by
  rw [derivationEqAeval, derivationEqAeval, aeval_rename, Sum.elim_comp_map]
  rfl
/-- 用归纳法证明求值恒等式。 -/
theorem aevalEq_15 {L : Type} [CommRing L] [Algebra F L] (c : γ → F) (u : σ → L)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = derivationAux_2 (algebraMap F L ∘ c) u P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [subst, derivationAux_2]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp [derivationAux_2]
/-- 由aevalEq_15推出求值恒等式。 -/
theorem aevalEqDerivation_4 (c : γ → F) (u : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = derivationAux_2 c u P :=
  aevalEq_15 c u P
/-- 用归纳法证明subst恒等式。 -/
theorem algebraMapEqMvPoly {K : Type} [Field K] [Algebra F K] (c : γ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (algebraMap F K ∘ c) P = MvPolynomial.map (algebraMap F K) (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, eq_intCast, map_intCast]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp
/-- 化简后证明AevalPderivCond。 -/
theorem pderivMapMvPolyGt {ι K : Type} [Fintype ι] [Field K] [Algebra F K] (T : Finset ι)
    (c : γ → F)
    (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K)
    (h : AevalPderivCond T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x) :
        AevalPderivCond T (fun i => subst c (ρ i)) x := by
  simpa only [AevalPderivCond, algebraMapEqMvPoly, pderiv_map, MvPolynomial.aeval_map_algebraMap] using h
end cardinalAux_3
section relationAux_2
variable {γ ι F : Type} [Field F] {s : ℕ} (e : Fin s ↪ ι)
/-- 取index为(Finset.mem_map.1 t.2).choose。 -/
def index (t : Finset.univ.map e) : Fin s := (Finset.mem_map.1 t.2).choose
/-- 由1推出index恒等式。 -/
theorem indexEqT (t : Finset.univ.map e) : e (index e t) = t := (Finset.mem_map.1 t.2).choose_spec.2
/-- 逐点定义zMod8。 -/
def zMod8 : γ ⊕ Option (Finset.univ.map e) → Option (γ ⊕ Fin s) :=
  Sum.elim (fun k => some (.inl k)) fun o => o.elim none fun t => some (.inr (index e t))
/-- 逐点定义该量。 -/
def mvPolyToSumCoordinateRing {σ : Type} (c : γ → F) : MvPolynomial (γ ⊕ σ) ℤ →+* MvPolynomial σ F :=
  (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom
/-- 由optionEquivLeft构造polyMvP13。 -/
def polyMvP13 (c : γ → F) (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) :
    Polynomial (MvPolynomial (Fin s) F) :=
  (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (zMod8 e) P)).map (mvPolyToSumCoordinateRing c)
/-- 用归纳法证明求值恒等式。 -/
theorem aevalEqEval_24 {L : Type} [CommRing L] [Algebra F L] (c : γ → F)
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (y : L) (w : Fin s → L) :
    aeval (fun o => o.elim y fun t => w (index e t)) (subst c P) =
        (polyMvP13 e c P).eval₂ (aeval w).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, polyMvP13, eq_intCast]
    rw [← Polynomial.coe_eval₂RingHom]
    simp only [map_intCast, Polynomial.map_intCast]
  | add p q hp hq =>
    simp only [subst, map_add, Polynomial.map_add, Polynomial.eval₂_add, polyMvP13] at hp hq ⊢;
        rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, polyMvP13] at hp ⊢
    rw [hp]
    congr 1
    rcases n with k | _ | t
    · simp [zMod8, mvPolyToSumCoordinateRing, optionEquivLeft_X_some]
    · simp [zMod8, mvPolyToSumCoordinateRing, optionEquivLeft_X_none]
    · simp [zMod8, mvPolyToSumCoordinateRing, optionEquivLeft_X_some]
end relationAux_2
section Relation
variable {γ ι K F : Type} [Field K] [Field F] [NumberField F] [Algebra F K] [Fintype γ] {s : ℕ}
/-- 由h0推出MvPolyAevalCond_2。 -/
theorem arithmeticOne {σ : Type} {d d' : ℕ} {r r' : ℝ} {t : σ → F} (h : MvPolyAevalCond_2 d r t)
    (hd : d ≤ d')
    (hr : r ≤ r') : MvPolyAevalCond_2 d' r' t :=
  let ⟨H, h0, hdegAux, hc, hvAux⟩ := h
  ⟨H, h0, hdegAux.trans hd, fun α => (hc α).trans hr, hvAux⟩
/-- 逐点验证MvPolyAevalCond_2。 -/
theorem filterUniv (relation : NumFieldMvPolyCond_13) (z : PtA K F)
    (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) (e : Fin s ↪ ι)
    (c : γ → F) {g : ℕ}
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (hP : BddDegA g P) (hP0 : subst c P ≠ 0)
    (x' : ι → K)
    (x : ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) {y : K} (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hyv : z.val y = 0) (hrel : aeval (fun o => o.elim y fun t => x' t) (subst c P) = 0) :
    MvPolyAevalCond_2 g ((g + 1) * (1 + ∑ k, ht (c k))) (x ∘ e) := by
  classical
  set WinWt := polyMvP13 e c P with hPf
  have hw : (fun o : Option (Finset.univ.map e) => o.elim y fun t => (x' ∘ e) (index e t)) =
      fun o => o.elim y fun t => x' t := by
    funext o
    cases o with
    | none => rfl
    | some t => simp [indexEqT]
  have hgen : WinWt.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hPf, ← aevalEqEval_24, hw]
    exact hrel
  have hNeA : WinWt ≠ 0 := by
    intro h0
    apply hP0
    have h1 := aevalEqEval_24 e c P (L := MvPolynomial (Option (Finset.univ.map e)) F)
        (X none)
      (fun i => X (some ⟨e i, Finset.mem_map_of_mem e (Finset.mem_univ i)⟩))
    have hX : (fun o : Option (Finset.univ.map e) => o.elim (X none) fun t =>
        (X (some ⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩) :
          MvPolynomial (Option (Finset.univ.map e)) F)) = X := by
      funext o
      cases o with
      | none => rfl
      | some t =>
        have ht : (⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩ :
            Finset.univ.map e) = t :=
          Subtype.ext (indexEqT e t)
        simp only [Option.elim_some, ht]
    rw [hX, aeval_X_left_apply] at h1
    rw [h1, ← hPf, h0, Polynomial.eval₂_zero]
  set k := WinWt.natTrailingDegree with hk
  obtain ⟨R, hR⟩ : Polynomial.X ^ k ∣ WinWt :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hk0Aux : WinWt.coeff k ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hNeA
  have hR0Aux : R.coeff 0 = WinWt.coeff k := by
    have h := Polynomial.coeff_X_pow_mul R k 0
    rw [zero_add] at h
    rw [hR, h]
  have hEvalEq_29 : R.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hR, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hgen
    exact (mul_eq_zero.mp hgen).resolve_left (pow_ne_zero _ hy0)
  obtain ⟨-, hvalAux⟩ := evalEq_87 z hF (x' ∘ e) (fun i => (hx _).1) hy R
  have hxe : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  rw [hEvalEq_29, valEqZero2, hxe, hyv, Polynomial.eval₂_at_zero, hR0Aux] at hvalAux
  set q := (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (zMod8 e) P)).coeff k
  have hq : WinWt.coeff k = subst c q := Polynomial.coeff_map _ _
  refine relation g s F γ c q (x ∘ e) ((optionEquivLeftAux (boundedDegreeRename hP _)).2
      k) ?_ ?_
  · rw [← hq]
    exact hk0Aux
  · rw [← hq]
    simpa using hvalAux.symm
end Relation
section Bounds
variable {a : ℕ} {G : ℕ → ℕ}
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_279 (hG : MonotoneCond a G) (b : ℕ) : (a + b + 2) ^ 3 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticAux
  exact Nat.pow_le_pow_right (by omega)
    (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))
/-- 由Nat.le_self_pow推出和式的上界。 -/
theorem addBound_9 (hG : MonotoneCond a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by norm_num) _) (powBoundAux_279 hG b)
/-- 用归纳法证明幂的上界。 -/
theorem bLePow (hG : MonotoneCond a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((addBound_9 hG _).trans' (by omega))
/-- 改写后证明幂的上界。 -/
theorem powBoundAux_6 (hG : MonotoneCond a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤
    G^[j] b' := by
  refine (Monotone.iterate hG.1 i hb).trans ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact Monotone.iterate hG.1 i (bLePow hG d b')
/-- 由多项式不等式推出乘积的上界。 -/
theorem addBound_178 (hG : MonotoneCond a G) {A B M : ℕ} (hA : A ≤ M + 1) (hB : B ≤ M) : A * (1 + B * B) ≤
    G M := by
  refine le_trans ?_ (powBoundAux_279 hG M)
  have h1 : A * (1 + B * B) ≤ (M + 1) * (1 + M * M) := Nat.mul_le_mul hA (by nlinarith)
  refine h1.trans (le_trans ?_ (Nat.pow_le_pow_left (by omega : M + 2 ≤ a + M + 2) 3))
  ring_nf
  nlinarith
/-- 由多项式不等式推出乘积的上界。 -/
theorem addBd102 {A B M : ℕ} {S C Y : ℝ} (hS : 0 ≤ S) (hY : 0 ≤ Y) (hC : C ≤ B * (B * (1 + S)))
    (hM : A * (1 + B * B) ≤ M) : A * (1 + C + Y) ≤ M * (1 + S + Y) := by
  have hM' : (A : ℝ) * (1 + B * B) ≤ M := by exact_mod_cast hM
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have h0 : 0 ≤ (A : ℝ) * (S + B * B * Y) := by positivity
  calc (A : ℝ) * (1 + C + Y) ≤ A * (1 + B * (B * (1 + S)) + Y) := by gcongr
    _ ≤ A * (1 + B * B) * (1 + S + Y) := by nlinarith
    _ ≤ M * (1 + S + Y) := mul_le_mul_of_nonneg_right hM' (by positivity)
end Bounds
section Model
variable {F : Type} [Field F]
/-- 由hq.1.trans推出g'。 -/
theorem boundedDegree_7 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : NatDegreeBddDegreeCond g q) : NatDegreeBddDegreeCond g' q :=
  ⟨hq.1.trans h, fun k => boundedDegree h (hq.2 k)⟩
/-- 由hvAux.1推出IsAdmissible。 -/
theorem isAdmissibleAux_4 {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : BinGauss γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : g ≤ g') (hvAux : IsAdmissible g 𝓜 I) : IsAdmissible g' 𝓜 I :=
  ⟨hvAux.1, hvAux.2.1, hvAux.2.2.1.trans h, boundedDegree h hvAux.2.2.2.1, boundedDegree_7 h hvAux.2.2.2.2.1,
    fun f => boundedDegree_7 h (hvAux.2.2.2.2.2.1 f), fun β => boundedDegree h (hvAux.2.2.2.2.2.2 β)⟩
/-- 由div_nonneg推出ht非负。 -/
theorem valueNonneg_54 [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)
/-- 用外延性验证QuotOfSize。 -/
theorem quotOfSizeElim {γ ι : Type} {s N : ℕ} (c : γ → F) (x : ι → F) (e : Fin s ↪ ι)
    (θ : MvPolynomial (γ ⊕ ι) ℤ) (el : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ)
    (hθ : BddDegA N θ) (hOneEq_13 : NatDegreeBddDegreeCond N el) (hdl : BddDegA N dl) {v : F}
    (hD : derivationAux_2 c (x ∘ e) dl ≠ 0)
    (hvAux : derivationAux_2 c (x ∘ e) dl * v = evalDerivation c (x ∘ e) (derivationAux_2 c x θ) el) :
    QuotOfSize ((N + 1) ^ 2) (Sum.elim c x) v := by
  have hEval4 : ∀ P : MvPolynomial (γ ⊕ Fin s) ℤ,
      aeval (Sum.elim c x) (rename (Sum.map id e) P) = derivationAux_2 c (x ∘ e) P := by
    intro P
    rw [aeval_rename, derivationEqAeval, Sum.elim_comp_map]
    rfl
  have hcomp : (aeval (Sum.elim c x)).toRingHom.comp (rename (Sum.map id e)).toRingHom =
      derivationAux_2 c (x ∘ e) :=
    RingHom.ext fun P => by simpa using hEval4 P
  have hdegAux := hOneEq_13.1
  refine ⟨el.eval₂ (rename (Sum.map id e)).toRingHom θ, rename (Sum.map id e) dl, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]
    refine boundedDegree ?_ (boundedDegreeMembership_2 _ _ fun i hi =>
      boundedDegree (?_ : N + i * N ≤ N + N * N)
          (boundedDegree_3 (boundedDegreeRename (hOneEq_13.2 i) _) (boundedDegree_4 hθ i)))
    · rw [Finset.card_range]
      nlinarith
    · have := Finset.mem_range.1 hi
      have : i ≤ N := by omega
      nlinarith
  · exact boundedDegree (by nlinarith) (boundedDegreeRename hdl _)
  · rw [hEval4]
    exact hD
  · rw [hEval4, hvAux]
    unfold evalDerivation
    change _ = (aeval (Sum.elim c x)).toRingHom (el.eval₂ _ θ)
    rw [Polynomial.hom_eval₂, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← derivationEqAeval]
end Model
end TrailingCoeffNonzeroIffNonzeroTheory
end Arithmetic.Variants.PrAxioms.UniformEffectiveAlgebra
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.WittTaylorExpansion Arithmetic.V.MvPolyPolyRootClsData
  Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond Arithmetic.Variants.PrAxioms.UniformEffectiveAlgebra Arithmetic.Variants.PrAxioms.UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst CharZeroPointCond)
open Fintype (card)
/-- 分情形证明ArithCond_21。 -/
theorem hliftHcover (specIdentity : NumFieldMvPolyCond_25) (relation : NumFieldMvPolyCond_13)
    (model : MonotoneCondCond_2) :
    ArithCond_21 := by
  intro hlift transcendentalAlgebraMap_9 hcover a G G' hstepA hquot hetale hgen hinv g s F γ ι Ψ _ _ _ _ _ c e ρ num den x
      hs hι hliftHcover_2 hρ
    het hx0 hnd
  obtain ⟨hcastAux, h9Aux⟩ := hstepA
  obtain ⟨K, _, _, x', z, hloc, hF, hx, hEmptyGtFinrank, hind⟩ := specIdentity hlift F γ ι s c e ρ x het
  have hRelation := pderivMapMvPolyGt _ c ρ x' hEmptyGtFinrank
  obtain ⟨γ', _, c', j, θ, W, B, A, hAddBound_21, hθ, hW, hB, hA, hmonAux, hrestA⟩ :=
    hgen g s F K γ ι c e ρ x' hι (by omega) hρ hRelation hind
  dsimp only at hrestA
  obtain ⟨hEvalDerivationEqZero, hminAux, hHrest, hBA⟩ := hrestA
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hx l).1
  have hvx : z.val ∘ x' = x := funext fun l => (hx l).2
  have hRelation_2 : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  have hspec : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, derivationAux_2 (algebraMap F K ∘ c) x' P ∈ z.A ∧
      z.val (derivationAux_2 (algebraMap F K ∘ c) x' P) = derivationAux_2 c x P := by
    intro P
    have h := derivationEq_31 z hF c x' hxA P
    rwa [hvx] at h
  have hEval4 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ,
      derivationAux_2 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) =
          derivationAux_2 (algebraMap F K ∘ c) x' P := by
    intro P
    rw [derivationEq_22, Function.comp_assoc, hAddBound_21.1]
  have hNeA : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, derivationAux_2 c x P ≠ 0 →
      derivationAux_2 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) ≠ 0 := by
    intro P hP h0
    rw [hEval4] at h0
    apply hP
    rw [← (hspec P).2, h0, valEqZero2]
  have hMulNeZeroDistinct : ∀ l, x' l ≠ 0 := fun l h0 => hx0 l (by rw [← (hx l).2, h0, valEqZero2])
  set g₁ := G g + a + g with hg₁
  have hFAux := addBound_9 hcastAux g
  have hHmonoEq : g₁ ≤ G^[2] g := by
    have h := powBoundAux_279 hcastAux (G g)
    have h2 : 2 ≤ a + G g + 2 := by omega
    have h3 : 2 * (a + G g + 2) ≤ (a + G g + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right _ (le_trans h2 (Nat.le_mul_of_pos_right _ (by omega)))
    rw [show G^[2] g = G (G g) from rfl]
    omega
  have hcard : card γ' + card ι + card Ψ ≤ g₁ := by
    have := hAddBound_21.2.1
    omega
  obtain ⟨Φ, _, 𝓜, matrixVandermondeEq, co, sym, hSymHuniv_2, -, hptAux, hSymHuniv, huniv⟩ :=
      model transcendentalAlgebraMap_9 hcover a G hcastAux hinv g₁ s F K γ' ι Ψ
    c' e x' θ W B A (fun f => rename (Sum.map j id) (num f))
        (fun f => rename (Sum.map j id) (den f)) hs hcard
    (boundedDegree (by omega) hθ) (boundedDegree_7 (by omega) hW) (boundedDegree_7 (by omega) hB)
    (fun l => boundedDegree_7 (by omega) (hA l)) hmonAux hind hMulNeZeroDistinct
    (fun f => ⟨boundedDegree (by omega) (boundedDegreeRename (hnd f).1 _),
      boundedDegree (by omega) (boundedDegreeRename (hnd f).2.1 _), hNeA _ (hnd f).2.2.1,
          hNeA _ (hnd f).2.2.2⟩)
    hEvalDerivationEqZero hminAux hHrest hBA
  set N := G^[4] g₁ with hN
  have hPowEqLeTrans_9 : N ≤ G^[6] g := by
    rw [hN, show G^[6] g = G^[4] (G^[2] g) from (Function.iterate_add_apply G 4 2 g)]
    exact powBoundAux_6 hcastAux le_rfl hHmonoEq
  have hitAux : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi =>
      (powBoundAux_6 hcastAux hi le_rfl).trans (h9Aux g)
  have encodeAux_9 : G g ≤ N := by
    have h := powBoundAux_6 hcastAux (i := 1) (j := 4) (by norm_num) (show g ≤ g₁ by omega)
    rw [Function.iterate_one] at h
    exact h
  have coefficientNormAux_5 : G (G^[6] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G 6 g]
    exact hitAux 7 (by omega)
  have hS : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ => valueNonneg_54 (c k)
  have hC : ∑ k, ht (c' k) ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) := by
    calc ∑ k, ht (c' k) ≤ ∑ _k : γ', (G g : ℝ) * (1 + ∑ k, ht (c k)) :=
          Finset.sum_le_sum fun k _ => hAddBound_21.2.2 k
      _ = card γ' * ((G g : ℝ) * (1 + ∑ k, ht (c k))) := by simp [Finset.card_univ]
      _ ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hAddBound_21.2.1) (by positivity)
  by_cases hDl : derivationAux_2 c' (x ∘ e) 𝓜.dl = 0
  · left
    have hsub : subst c' 𝓜.dl ≠ 0 := by
      intro h0
      apply hptAux.1.ne_zero
      rw [← aevalEq_15, h0, map_zero]
    have hvan : aeval (x ∘ e) (subst c' 𝓜.dl) = 0 := by
      rw [aevalEqDerivation_4]
      exact hDl
    have hrel := relation N s F γ' c' 𝓜.dl (x ∘ e) hSymHuniv_2.2.2.2.1 hsub hvan
    have hM : (N + 1) * (1 + G g * G g) ≤ G' g :=
      (addBound_178 hcastAux (by omega) (encodeAux_9.trans hPowEqLeTrans_9)).trans coefficientNormAux_5
    refine arithmeticOne hrel (hPowEqLeTrans_9.trans (hitAux 6 (by omega))) ?_
    have := addBd102 (Y := 0) hS le_rfl hC hM
    simpa using this
  have hPowEqHmono : G g ≤ G' g := by
    have h := hitAux 1 (by omega)
    rwa [Function.iterate_one] at h
  by_cases hBddDegreeEq_9 : ∃ h : MvPolynomial (γ ⊕ ι) ℤ, BddDegA g h ∧ derivationAux_2 c x h = 0 ∧
      derivationAux_2 (algebraMap F K ∘ c) x' h ≠ 0
  · left
    obtain ⟨h, hh, listHeightLog, hh'⟩ := hBddDegreeEq_9
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨P, hP, hP0, hMvPolyEq_21⟩ := hetale g F K γ ι c (Finset.univ.map e) ρ h x'
        (by omega) hρ hh hRelation
    rw [aevalEq_15 c x' h] at hMvPolyEq_21
    have hrel := filterUniv relation z hF e c P hP hP0 x' x hx (hspec h).1 hh'
      (by rw [(hspec h).2, listHeightLog]) hMvPolyEq_21
    have h2 : G g + 1 ≤ G' g := le_trans
        (show G g + 1 ≤ G (G g) by have := addBound_9 hcastAux (G g); omega)
      (hitAux 2 (by omega))
    refine arithmeticOne hrel hPowEqHmono (mul_le_mul_of_nonneg_right (by exact_mod_cast h2)
        (by positivity))
  · right
    push Not at hBddDegreeEq_9
    obtain ⟨hDmem, hAevalEq_31⟩ := derivationEq_31 z hF c' (x' ∘ e) (fun i => hxA _) 𝓜.dl
    rw [hRelation_2] at hAevalEq_31
    obtain ⟨hRingKrullDim, hDerivationEq_21⟩ := derivationEq_31 z hF c' x' hxA θ
    rw [hvx] at hDerivationEq_21
    have hValEq_4 : ∀ f, matrixVandermondeEq f ∈ z.A ∧
        derivationAux_2 c' (x ∘ e) 𝓜.dl * z.val (matrixVandermondeEq f) = evalDerivation c' (x ∘ e) (derivationAux_2 c' x θ) (𝓜.el f) := by
      intro f
      obtain ⟨hEmem, hEval⟩ := algebraMapEq_111 z hF c' (x' ∘ e) (fun i => hxA _) hRingKrullDim (𝓜.el f)
      rw [hRelation_2, hDerivationEq_21] at hEval
      have hinv : (derivationAux_2 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ ∈ z.A :=
        hloc _ hDmem (by rw [hAevalEq_31]; exact hDl)
      have hmem : matrixVandermondeEq f ∈ z.A := by
        have h := hptAux.2.2 f
        have hq : matrixVandermondeEq f = (derivationAux_2 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ *
            evalDerivation (algebraMap F K ∘ c') (x' ∘ e) (derivationAux_2 (algebraMap F K ∘ c') x' θ)
                (𝓜.el f) := by
          rw [← h, inv_mul_cancel_left₀ hptAux.1.ne_zero]
        rw [hq]
        exact z.A.mul_mem hinv hEmem
      refine ⟨hmem, ?_⟩
      rw [← hAevalEq_31, ← algMap2 z hDmem hmem, hptAux.2.2 f, hEval]
    have hWx : evalDerivation c' (x ∘ e) (derivationAux_2 c' x θ) 𝓜.W = 0 := by
      obtain ⟨-, hOrder⟩ := algebraMapEq_111 z hF c' (x' ∘ e) (fun i => hxA _) hRingKrullDim 𝓜.W
      rw [hRelation_2, hDerivationEq_21, hptAux.2.1, valEqZero2] at hOrder
      exact hOrder.symm
    refine ⟨γ', Φ, inferInstance, inferInstance, 𝓜, c', j, derivationAux_2 c' x θ, fun f => z.val (matrixVandermondeEq f),
        co, sym,
      ⟨hAddBound_21.1, hAddBound_21.2.1.trans hPowEqHmono, fun k => (hAddBound_21.2.2 k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hPowEqHmono) (by positivity))⟩,
      isAdmissibleAux_4 (hPowEqLeTrans_9.trans (hitAux 6 (by omega))) hSymHuniv_2,
          ⟨isUnit_iff_ne_zero.mpr hDl, hWx, fun f => (hValEq_4 f).2⟩,
      ?_, ?_, ?_⟩
    · funext l
      simp only [Function.comp_apply]
      rw [show matrixVandermondeEq (co l) = x' l from congrFun hSymHuniv l, (hx l).2]
    · intro f
      have hq := quotOfSizeElim c' x e θ (𝓜.el f) 𝓜.dl (boundedDegree encodeAux_9 hθ)
          (hSymHuniv_2.2.2.2.2.2.1 f)
        hSymHuniv_2.2.2.2.1 hDl (hValEq_4 f).2
      have hRkE := hquot ((N + 1) ^ 2) F (γ' ⊕ ι) (Sum.elim c' x) _ hq
      rw [Fintype.sum_sum_type] at hRkE
      simp only [Sum.elim_inl, Sum.elim_inr] at hRkE
      have hsq : (N + 1) ^ 2 ≤ G N := by
        refine le_trans ?_ (powBoundAux_279 hcastAux N)
        calc (N + 1) ^ 2 ≤ (a + N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (a + N + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hY : G ((N + 1) ^ 2) ≤ G^[8] g := by
        have h := powBoundAux_6 hcastAux (i := 2) (j := 2) le_rfl hPowEqLeTrans_9
        rw [← Function.iterate_add_apply] at h
        exact le_trans (hcastAux.1 hsq) h
      have hMap_15 : G g ≤ G^[8] g := by
        have h := powBoundAux_6 hcastAux (i := 1) (j := 8) (by norm_num) (le_refl g)
        rwa [Function.iterate_one] at h
      have frameAux_17 : G (G^[8] g) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G 8 g]
        exact h9Aux g
      have hM : G ((N + 1) ^ 2) * (1 + G g * G g) ≤ G' g :=
        (addBound_178 hcastAux (by omega) hMap_15).trans frameAux_17
      have hX : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg fun l _ => valueNonneg_54 _
      rw [← add_assoc] at hRkE
      exact hRkE.trans (addBd102 hS hX hC hM)
    · intro S _ c'' T Θ v' hsatAux hpt'
      obtain ⟨h1, h2, h3⟩ := huniv S c'' T Θ v' hsatAux hpt'
      refine ⟨h1, fun f => ?_, fun h hh listHeightLog => ?_⟩
      · simpa only [derivationEq_22] using h2 f
      · have h4 := h3 (rename (Sum.map j id) h) (by rw [hEval4]; exact hBddDegreeEq_9 h hh listHeightLog)
        rwa [derivationEq_22] at h4
end Arithmetic.V.SubIffFam
end
end
end

/- P.M88548 -/
/- 控制消元所需的次数和系数的增长。 -/
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.UniformEffectiveAlgebra
open MvPolynomial
namespace CharZeroMvPolyCond_10
variable {s : ℕ} {F K ι : Type} [Field F] [Field K] [Algebra F K] [Fintype ι]
/-- 逐点定义reindexA。 -/
def reindexA : ι ⊕ Option (Fin s) ≃ Option (ι ⊕ Fin s) where
  toFun := Sum.elim (fun l => some (.inl l)) fun o => o.elim none fun i => some (.inr i)
  invFun := fun o => o.elim (.inr none) (Sum.elim .inl fun i => .inr (some i))
  left_inv := by rintro (l | _ | i) <;> rfl
  right_inv := by rintro (_ | l | i) <;> rfl
/-- 由renameEquiv构造aevalEq_20。 -/
def aevalEq_20 : MvPolynomial (ι ⊕ Option (Fin s)) F ≃ₐ[F] Polynomial (MvPolynomial (ι ⊕ Fin s) F) :=
  (renameEquiv F reindexA).trans (optionEquivLeft F _)
/-- 逐点定义mvPolySubfield_3。 -/
def mvPolySubfield_3 (t : Fin s → K) : MvPolynomial (ι ⊕ Fin s) F →ₐ[F] MvPolynomial ι K :=
  aeval (Sum.elim X fun i => C (t i))
/-- 取mvPolyAux_103为∑ l, C (x l) * X l。 -/
def mvPolyAux_103 (x : ι → K) : MvPolynomial ι K := ∑ l, C (x l) * X l
/-- 用归纳法证明optionEquivLeft恒等式。 -/
theorem optionEquivLeftEqPoly_3 {S : Type} (p : MvPolynomial (Option S) F) :
    optionEquivLeft F S (pderiv none p) = Polynomial.derivative (optionEquivLeft F S p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h =>
    cases n <;> simp [Derivation.leibniz, pderiv_X, Polynomial.derivative_mul, h, mul_comm]
omit [Fintype ι] in
/-- 化简后证明aevalEq_20恒等式。 -/
theorem aevalEqEqPoly (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    aevalEq_20 (pderiv (.inr none) p) = Polynomial.derivative (aevalEq_20 p) := by
  have h := pderiv_rename (R := F) (reindexA (ι := ι) (s := s)).injective (.inr none) p
  simp only [aevalEq_20, AlgEquiv.trans_apply, renameEquiv_apply, ← h]
  exact optionEquivLeftEqPoly_3 _
/-- 用归纳法证明求值恒等式。 -/
theorem aevalEqAlgebraMap_9 (x : ι → K) (t : Fin s → K) (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    aeval (baseChangeToAffine x t) p = (aevalEq_20 p).eval₂ (mvPolySubfield_3 t).toRingHom (mvPolyAux_103 x) := by
  have hX : ∀ n, aeval (baseChangeToAffine x t) (X n : MvPolynomial (ι ⊕ Option (Fin s)) F) =
      (aevalEq_20 (X n : MvPolynomial (ι ⊕ Option (Fin s)) F)).eval₂ (mvPolySubfield_3 t).toRingHom
          (mvPolyAux_103 x) := by
    rintro (l | _ | i) <;> simp [aevalEq_20, reindexA, mvPolySubfield_3, baseChangeToAffine, mvPolyAux_103]
  induction p using MvPolynomial.induction_on with
  | C a => simp [aevalEq_20, mvPolySubfield_3, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h => rw [map_mul, map_mul, Polynomial.eval₂_mul, h, hX]
omit [Fintype ι] in
/-- 改写后证明Function.Injective。 -/
theorem injectiveAux_84 {t : Fin s → K} (ht : AlgebraicIndependent F t) :
    Function.Injective (mvPolySubfield_3 (F := F) (ι := ι) t) := by
  have h : (mvPolySubfield_3 (F := F) (ι := ι) t : MvPolynomial (ι ⊕ Fin s) F →ₐ[F] MvPolynomial ι K) =
      (mapAlgHom (aeval t)).comp (sumAlgEquiv F ι (Fin s)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    rintro (l | i) <;> simp [mvPolySubfield_3, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  rw [h]
  exact (map_injective _ (algebraicIndependent_iff_injective_aeval.mp ht)).comp
    (sumAlgEquiv F ι (Fin s)).injective
/-- 改写后证明所需的V存在。 -/
theorem irreducibleEqZero {A B : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing B]
    [IsDomain B] (φ : A →+* B) {W : A} (hW : W ≠ 0) (hz : φ W = 0) :
    ∃ V, Irreducible V ∧ V ∣ W ∧ φ V = 0 := by
  revert hW hz
  refine UniqueFactorizationMonoid.induction_on_prime W ?_ ?_ ?_
  · intro h
    exact absurd rfl h
  · intro u hu _ hz
    exact absurd hz (hu.map φ).ne_zero
  · intro a p _ hp ih hW hz
    rw [map_mul] at hz
    rcases mul_eq_zero.mp hz with h | h
    · exact ⟨p, hp.irreducible, dvd_mul_right p a, h⟩
    · obtain ⟨V, hV, hd, hz'⟩ := ih (right_ne_zero_of_mul hW) h
      exact ⟨V, hV, hd.mul_left p, hz'⟩
/-- 逐步推得求值的上界。 -/
theorem polynomialLeNatDegree {σ τ R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (g : σ → MvPolynomial τ A) (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (aeval g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (g i ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
            (by simpa using Nat.mul_le_mul_left (m i) (hg i))
    _ ≤ p.totalDegree := le_totalDegree hm
/-- 改写后证明pderiv的上界。 -/
theorem pderivEqZero {σ R : Type} [CommSemiring R] (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  refine Finset.sup_le fun m hm => ?_
  rw [mem_support_iff, coeff_pderiv] at hm
  have hmem : m + Finsupp.single i 1 ∈ p.support := mem_support_iff.mpr (left_ne_zero_of_mul hm)
  refine le_trans ?_ (le_totalDegree hmem)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  exact Nat.le_add_right _ _
/-- 用反证法证明所需的μ存在。 -/
theorem evalNeZero [CharZero K] {Q : MvPolynomial ι K} (hQ : Q ≠ 0) {d : ℕ}
    (hd : Q.totalDegree ≤ d) :
    ∃ μ : ι → ℕ, (∀ l, μ l ≤ d) ∧ eval (fun l => (μ l : K)) Q ≠ 0 := by
  classical
  by_contra hNeA
  push Not at hNeA
  apply hQ
  refine eq_zero_of_eval_zero_at_prod_finset Q
      (fun _ => (Finset.range (d + 1)).image (Nat.cast : ℕ → K))
    (fun l => ?_) (fun y hy => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree Q l).trans hd)
  · choose μ hμ using fun l => Finset.mem_image.mp (hy l)
    have hy' : y = fun l => (μ l : K) := funext fun l => ((hμ l).2).symm
    rw [hy']
    exact hNeA μ (fun l => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hμ l).1))
/-- 用归纳法证明求值恒等式。 -/
theorem evalEqAeval_11 (μ : ι → ℕ) (x : ι → K) (t : Fin s → K)
    (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    eval (fun l => (μ l : K)) (aeval (baseChangeToAffine x t) p) = aeval (elimAux_17 μ x t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [map_mul, h]
    rcases n with l | _ | i <;> simp [baseChangeToAffine, elimAux_17, mul_comm]
/-- 用归纳法证明求值恒等式。 -/
theorem pderivEqAeval_5 (x : ι → K) (t : Fin s → K) (l : ι)
    (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    pderiv l (aeval (baseChangeToAffine x t) p) = aeval (baseChangeToAffine x t) (pderiv (.inl l) p) +
      C (x l) * aeval (baseChangeToAffine x t) (pderiv (.inr none) p) := by
  classical
  have hX : ∀ n, pderiv l (baseChangeToAffine x t n) =
      aeval (baseChangeToAffine x t) (pderiv (.inl l) (X n : MvPolynomial (ι ⊕ Option (Fin s)) F)) +
        C (x l) * aeval (baseChangeToAffine x t)
            (pderiv (.inr none) (X n : MvPolynomial (ι ⊕ Option (Fin s)) F)) := by
    rintro (j | _ | i)
    · by_cases hj : j = l
      · subst hj
        simp [baseChangeToAffine]
      · simp [baseChangeToAffine, pderiv_X_of_ne hj, pderiv_X_of_ne (Sum.inl_injective.ne hj)]
    · simp [baseChangeToAffine, pderiv_X, Pi.single_apply]
    · simp [baseChangeToAffine]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p n h =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, aeval_X, h, hX]
    ring
/-- 用外延性验证derivative非零。 -/
theorem eval₂_derivative_ne_zero {R B : Type} (k L : Type) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R]
    [CharZero R] [CommRing B] [IsDomain B] [Field k] [Algebra R k] [IsFractionRing R k] [Field L]
        [Algebra B L]
    [IsFractionRing B L] (ψ : R →+* B) (hψ : Function.Injective ψ) {p : Polynomial R}
        (hp : Irreducible p)
    (hdegAux : p.natDegree ≠ 0) {θ : B} (hθ : p.eval₂ ψ θ = 0) :
        (Polynomial.derivative p).eval₂ ψ θ ≠ 0 := by
  have hg : Function.Injective ((algebraMap B L).comp ψ) := (IsFractionRing.injective B L).comp hψ
  have hj : (IsFractionRing.lift (K := k) hg).comp (algebraMap R k) = (algebraMap B L).comp ψ := by
    ext r
    exact IsFractionRing.lift_algebraMap hg r
  have heval : ∀ q : Polynomial R, (q.map (algebraMap R k)).eval₂ (IsFractionRing.lift hg)
      (algebraMap B L θ) =
      algebraMap B L (q.eval₂ ψ θ) := by
    intro q
    rw [Polynomial.eval₂_map, hj, Polynomial.hom_eval₂]
  have hIsPrimitiveEq := ((hp.isPrimitive hdegAux).irreducible_iff_irreducible_map_fraction_map (K := k)).mp hp
  have hsep : (p.map (algebraMap R k)).Separable := by
    rw [Polynomial.separable_iff_derivative_ne_zero hIsPrimitiveEq, Polynomial.derivative_map]
    exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective R k)).mpr
      fun h => hdegAux (Polynomial.derivative_eq_zero.mp h)
  have h1 := hsep.eval₂_derivative_ne_zero (IsFractionRing.lift hg) (x := algebraMap B L θ)
    (by rw [heval, hθ, map_zero])
  rw [Polynomial.derivative_map, heval] at h1
  exact fun h => h1 (by rw [h, map_zero])
/-- 改写后证明baseChangeToAffine至多为一。 -/
theorem totalDegreeLeOne (x : ι → K) (t : Fin s → K) (n : ι ⊕ Option (Fin s)) :
    (baseChangeToAffine x t n).totalDegree ≤ 1 := by
  rcases n with l | _ | i
  · exact (totalDegree_X l).le
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_X l).le
  · simp [baseChangeToAffine]
/-- 改写后证明求值非零。 -/
theorem aevalNeZero_17 [CharZero F] {x : ι → K} {t : Fin s → K}
    (ht : AlgebraicIndependent F t)
    {V : MvPolynomial (ι ⊕ Option (Fin s)) F} (hV : Irreducible V)
    (hz : aeval (baseChangeToAffine x t) V = 0) :
    aeval (baseChangeToAffine x t) (pderiv (.inr none) V) ≠ 0 := by
  have hirr : Irreducible (aevalEq_20 V) :=
    (MulEquiv.irreducible_iff (aevalEq_20 (F := F) (ι := ι) (s := s)).toMulEquiv).mpr hV
  have hpz : (aevalEq_20 V).eval₂ (mvPolySubfield_3 t).toRingHom (mvPolyAux_103 x) = 0 := by
    rw [← aevalEqAlgebraMap_9]
    exact hz
  have hdegAux : (aevalEq_20 V).natDegree ≠ 0 := by
    intro h0
    have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hc, Polynomial.eval₂_C] at hpz
    have h1 : (aevalEq_20 V).coeff 0 = 0 := injectiveAux_84 ht (by simpa using hpz)
    exact hirr.ne_zero (by rw [hc, h1, map_zero])
  rw [aevalEqAlgebraMap_9, aevalEqEqPoly]
  exact eval₂_derivative_ne_zero (FractionRing (MvPolynomial (ι ⊕ Fin s) F))
      (FractionRing (MvPolynomial ι K)) _
    (injectiveAux_84 ht) hirr hdegAux hpz
end CharZeroMvPolyCond_10
open CharZeroMvPolyCond_10 in
/-- 改写后证明该结论。 -/
theorem charZeroCharZeroOfInjectiveAlgebra_4 : CharZeroMvPolyCond_10 := by
  intro s F K ι _ _ _ _ _ W x t hW ht hz
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨V, hirr, hdvd, hV⟩ := irreducibleEqZero (aeval (baseChangeToAffine x t)).toRingHom hW hz
  replace hV : aeval (baseChangeToAffine x t) V = 0 := hV
  have hD := aevalNeZero_17 ht hirr hV
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.mp hirr.ne_zero
  obtain ⟨c, hc⟩ : ∃ c, c = (V.coeff α)⁻¹ := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ inv_ne_zero hα
  have hcKImpl : algebraMap F K c ≠ 0 := (map_ne_zero _).mpr hc0
  have hAevalEqAlgebraMap_3 : ∀ P, aeval (baseChangeToAffine x t) (C c * P) =
      C (algebraMap F K c) * aeval (baseChangeToAffine x t) P := by
    intro P
    rw [map_mul, aeval_C, MvPolynomial.algebraMap_apply]
  have hVW : C c * V ∣ W := (IsUnit.mul_left_dvd ((Ne.isUnit hc0).map C)).mpr hdvd
  have hQ : aeval (baseChangeToAffine x t) (pderiv (.inr none) (C c * V)) ≠ 0 := by
    rw [pderiv_C_mul, hAevalEqAlgebraMap_3]
    exact mul_ne_zero (by simpa using hcKImpl) hD
  have hdegAux : (aeval (baseChangeToAffine x t) (pderiv (.inr none) (C c * V))).totalDegree ≤
      W.totalDegree := by
    obtain ⟨U, hU⟩ := hVW
    have hU0Aux : U ≠ 0 := by
      rintro rfl
      exact hW (by simpa using hU)
    have hV0 : C c * V ≠ 0 := mul_ne_zero (by simpa using hc0) hirr.ne_zero
    have h1 := polynomialLeNatDegree (R := F) (A := K) (baseChangeToAffine x t)
        (totalDegreeLeOne x t)
      (pderiv (.inr none) (C c * V))
    have h2 := pderivEqZero (.inr none) (C c * V)
    have h3 : (C c * V).totalDegree ≤ W.totalDegree := by
      rw [hU, totalDegree_mul_of_isDomain hV0 hU0Aux]
      exact Nat.le_add_right _ _
    exact h1.trans (h2.trans h3)
  obtain ⟨μ, hμ, hMulEqSubEqZero_2⟩ := evalNeZero hQ hdegAux
  refine ⟨C c * V, μ, hVW, ⟨α, by rw [coeff_C_mul, hc, inv_mul_cancel₀ hα]⟩, hμ, ?_, ?_, ?_⟩
  · rw [← evalEqAeval_11, hAevalEqAlgebraMap_3, hV, mul_zero, map_zero]
  · rwa [← evalEqAeval_11]
  · intro l
    have h := pderivEqAeval_5 x t l (C c * V)
    rw [hAevalEqAlgebraMap_3, hV, mul_zero, map_zero] at h
    have h2 := congrArg (eval fun l => (μ l : K)) h
    rw [map_zero, map_add, MvPolynomial.eval_mul, eval_C, evalEqAeval_11,
        evalEqAeval_11] at h2
    linear_combination -h2
end Arithmetic.Variants.PrAxioms.UniformEffectiveAlgebra
end
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.UniformEffectiveAlgebra
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Height
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
namespace MapConstConstApplyTheory
variable {F γ : Type} [Field F] [Fintype γ] {s : ℕ}
/-- 改写后证明subst恒等式。 -/
private lemma monomialEqInl (c : γ → F) (m : γ ⊕ Fin s →₀ ℕ) (a : ℤ) :
    subst c (monomial m a) = C ((a : F) * ∏ k, c k ^ m (Sum.inl k)) * ∏ i, X i ^ m (Sum.inr i) := by
  simp only [subst]
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp [map_mul, map_prod, map_pow, mul_assoc]
/-- 改写后证明subst恒等式。 -/
private lemma supportEq_14 (c : γ → F) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    subst c q = ∑ m ∈ q.support,
      C ((q.coeff m : F) * ∏ k, c k ^ m (Sum.inl k)) * ∏ i, X i ^ m (Sum.inr i) := by
  conv_lhs => rw [← support_sum_monomial_coeff q]
  simp only [subst, map_sum]
  exact Finset.sum_congr rfl fun m _ => monomialEqInl c m _
/-- 改写后证明乘积至多为一。 -/
private lemma mvPolyLeOne_10 (v : AbsoluteValue F ℝ) (e : Fin s → ℕ) (α : Fin s →₀ ℕ) :
    v ((∏ i, X i ^ e i : MvPolynomial (Fin s) F).coeff α) ≤ 1 := by
  simp_rw [X_pow_eq_monomial]
  rw [← monomial_sum_one, coeff_monomial]
  split_ifs <;> simp
/-- 用归纳法证明n.natAbs的上界。 -/
private lemma natAbsIsNonarchimedean_2 (v : AbsoluteValue F ℝ) (n : ℤ) : v (n : F) ≤ n.natAbs := by
  have hnatImpl : ∀ k : ℕ, v (k : F) ≤ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      exact (v.add_le _ _).trans (by simp [ih])
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using hnatImpl k
  · simpa using hnatImpl k
/-- 改写后证明幂的上界。 -/
private lemma powLeMax_6 (v : AbsoluteValue F ℝ) (x : F) {e g : ℕ} (he : e ≤ g) :
    v x ^ e ≤ max (v (x ^ g)) 1 := by
  rw [map_pow]
  rcases le_or_gt (v x) 1 with h | h
  · exact (pow_le_one₀ (v.nonneg x) h).trans (le_max_right _ _)
  · exact (pow_le_pow_right₀ h.le he).trans (le_max_left _ _)
/-- 借助单调性证明乘积的上界。 -/
private lemma coeffBound_3 (v : AbsoluteValue F ℝ) (c : γ → F) {g : ℕ}
    {q : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hq : q.totalDegree ≤ g) {m : γ ⊕ Fin s →₀ ℕ} (hm : m ∈ q.support) (α : Fin s →₀ ℕ) :
    v ((C ((q.coeff m : F) * ∏ k, c k ^ m (Sum.inl k)) * ∏ i, X i ^ m (Sum.inr i) :
      MvPolynomial (Fin s) F).coeff α) ≤ v (q.coeff m : F) * ∏ k, max (v (c k ^ g)) 1 := by
  have hdegAux : ∀ k, m (Sum.inl k) ≤ g := fun k =>
    (Finsupp.le_degree _ m).trans ((le_totalDegree hm).trans hq)
  have h1 := mvPolyLeOne_10 v (fun i => m (Sum.inr i)) α
  have h2 : v (∏ k, c k ^ m (Sum.inl k)) ≤ ∏ k, max (v (c k ^ g)) 1 := by
    rw [map_prod]
    gcongr with k
    rw [map_pow]
    exact powLeMax_6 v (c k) (hdegAux k)
  rw [coeff_C_mul, map_mul, map_mul]
  calc v (q.coeff m : F) * v (∏ k, c k ^ m (Sum.inl k)) * v ((∏ i, X i ^ m (Sum.inr i) :
        MvPolynomial (Fin s) F).coeff α)
      ≤ v (q.coeff m : F) * v (∏ k, c k ^ m (Sum.inl k)) * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h2 (v.nonneg _)
/-- 改写后证明系数的上界。 -/
private lemma maxLeSupport (v : AbsoluteValue F ℝ) (c : γ → F) {g : ℕ}
    {q : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hq : BddDegA g q) (hq0Aux : q ≠ 0) (α : Fin s →₀ ℕ) :
    max (v ((subst c q).coeff α)) 1 ≤
      ((∑ m ∈ q.support, (q.coeff m).natAbs : ℕ) : ℝ) * ∏ k, max (v (c k ^ g)) 1 := by
  have hP : 1 ≤ ∏ k, max (v (c k ^ g)) 1 := Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  obtain ⟨m₀, hm₀⟩ : q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hq0Aux)
  have hS : (1 : ℝ) ≤ ((∑ m ∈ q.support, (q.coeff m).natAbs : ℕ) : ℝ) := by
    have : 1 ≤ (q.coeff m₀).natAbs := Int.natAbs_pos.mpr (mem_support_iff.mp hm₀)
    exact_mod_cast this.trans (Finset.single_le_sum (f := fun m => (q.coeff m).natAbs)
        (fun _ _ => Nat.zero_le _) hm₀)
  refine max_le ?_ (one_le_mul_of_one_le_of_one_le hS hP)
  rw [supportEq_14, coeff_sum]
  refine (v.sum_le _ _).trans ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun m hm => (coeffBound_3 v c hq.1 hm α).trans
    (mul_le_mul_of_nonneg_right (natAbsIsNonarchimedean_2 v _) (by positivity))
/-- 由线性关系推出系数的上界。 -/
private lemma maxBound_24 (v : AbsoluteValue F ℝ) (hvAux : IsNonarchimedean v)
    (c : γ → F) {g : ℕ}
    {q : MvPolynomial (γ ⊕ Fin s) ℤ} (hq : q.totalDegree ≤ g) (α : Fin s →₀ ℕ) :
    max (v ((subst c q).coeff α)) 1 ≤ ∏ k, max (v (c k ^ g)) 1 := by
  have hP : 1 ≤ ∏ k, max (v (c k ^ g)) 1 := Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  refine max_le ?_ hP
  rw [supportEq_14, coeff_sum]
  rcases q.support.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty, map_zero]
    linarith
  refine (hvAux.apply_sum_le_sup h).trans (Finset.sup'_le _ _ fun m hm => ?_)
  refine (coeffBound_3 v c hq hm α).trans ?_
  have h1 : v (q.coeff m : F) ≤ 1 := hvAux.apply_intCast_le_one (by simp) (map_one v)
      (map_neg_eq_map v)
  calc _ ≤ 1 * ∏ k, max (v (c k ^ g)) 1 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := one_mul _
/-- 逐步推得subst的上界。 -/
private lemma totalDegreeBound_2 (c : γ → F) {g : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hq : q.totalDegree ≤ g) :
    (subst c q).totalDegree ≤ g := by
  rw [supportEq_14]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  simp only [totalDegree_X_pow]
  calc ∑ i, m (Sum.inr i) ≤ ∑ k, m (Sum.inl k) + ∑ i, m (Sum.inr i) := Nat.le_add_left _ _
    _ = m.degree := by rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
    _ ≤ g := (le_totalDegree hm).trans hq
variable [NumberField F]
/-- 化简后证明nonarchAbsVal。 -/
private lemma admissibleAbsValuesNonarchAbsVal_2 (x : F) :
    (fun v : AdmissibleAbsValues.nonarchAbsVal (K := F) ↦ v.val x ⊔ 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  refine Set.Finite.subset (AdmissibleAbsValues.hasFiniteMulSupport hx) fun v hvAux => ?_
  intro h
  simp [h] at hvAux
/-- 借助单调性证明mulHeight₁的上界。 -/
private lemma mulHeightLeTotalWeight (x : F) (y : γ → F) (A : ℕ)
    (hExpBound_8 : ∀ v : AbsoluteValue F ℝ, max (v x) 1 ≤ A * ∏ k, max (v (y k)) 1)
    (hnon : ∀ v : AbsoluteValue F ℝ, IsNonarchimedean v → max (v x) 1 ≤ ∏ k, max (v (y k)) 1) :
    mulHeight₁ x ≤ A ^ totalWeight F * ∏ k, mulHeight₁ (y k) := by
  have hf := admissibleAbsValuesNonarchAbsVal_2 (F := F)
  simp only [Height.mulHeight₁_eq, Height.totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ (fun k _ => hf (y k)), ← Multiset.prod_map_prod, ← mul_assoc,
        ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ _ ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v _ ↦ hExpBound_8 v
  · exact finprod_le_finprod₀ (hf x) (fun _ ↦ by positivity)
      (Function.HasFiniteMulSupport.prod (fun k => hf (y k)) _) <|
      fun v ↦ hnon v.1 (AdmissibleAbsValues.isNonarchimedean _ v.prop)
/-- 清分母后证明系数的上界。 -/
private lemma coeffLeNatDegree (c : γ → F) {g : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (hq : BddDegA g q)
    (hq0Aux : q ≠ 0)
    (α : Fin s →₀ ℕ) : ht ((subst c q).coeff α) ≤ (g + 1) * (1 + ∑ k, ht (c k)) := by
  set S : ℕ := ∑ m ∈ q.support, (q.coeff m).natAbs with hSdef
  obtain ⟨m₀, hm₀⟩ : q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hq0Aux)
  have hS1 : (1 : ℝ) ≤ S := by
    have : 1 ≤ (q.coeff m₀).natAbs := Int.natAbs_pos.mpr (mem_support_iff.mp hm₀)
    exact_mod_cast this.trans (Finset.single_le_sum (f := fun m => (q.coeff m).natAbs)
        (fun _ _ => Nat.zero_le _) hm₀)
  have hS2 : (S : ℝ) ≤ 2 ^ g := by exact_mod_cast hq.2
  have hmul := mulHeightLeTotalWeight ((subst c q).coeff α) (fun k => c k ^ g) S
    (fun v => maxLeSupport v c hq hq0Aux α) (fun v hvAux => maxBound_24 v hvAux c hq.1 α)
  have diffExp : logHeight₁ ((subst c q).coeff α) ≤
      totalWeight F * Real.log S + g * ∑ k, logHeight₁ (c k) := by
    rw [logHeight₁_eq_log_mulHeight₁]
    refine (Real.log_le_log (mulHeight₁_pos _) hmul).trans_eq ?_
    have hpos : ∀ k ∈ (Finset.univ : Finset γ), mulHeight₁ (c k ^ g) ≠ 0 :=
        fun k _ => mulHeight₁_ne_zero _
    rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hpos), Real.log_pow,
        Real.log_prod hpos,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← logHeight₁_eq_log_mulHeight₁, logHeight₁_pow]
  have hLogBound_40 : Real.log S ≤ g := by
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      norm_num at this
      linarith
    calc Real.log S ≤ Real.log (2 ^ g) := Real.log_le_log (by linarith) hS2
      _ = g * Real.log 2 := Real.log_pow _ _
      _ ≤ g * 1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = g := mul_one _
  rw [totalWeight_eq_finrank] at diffExp
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ ∑ k, logHeight₁ (c k) := Finset.sum_nonneg fun k _ => zero_le_logHeight₁ _
  have hsum : ∑ k, ht (c k) = (∑ k, logHeight₁ (c k)) / Module.finrank ℚ F := by
    simp only [ht, Finset.sum_div]
  rw [hsum, ht, div_le_iff₀ hd]
  have e : ((g : ℝ) + 1) * (1 + (∑ k, logHeight₁ (c k)) / Module.finrank ℚ F) * Module.finrank ℚ F =
      (g + 1) * (Module.finrank ℚ F + ∑ k, logHeight₁ (c k)) := by
    field_simp
  rw [e]
  have h3 : (Module.finrank ℚ F : ℝ) * Real.log S ≤ Module.finrank ℚ F * g :=
    mul_le_mul_of_nonneg_left hLogBound_40 hd.le
  nlinarith
end MapConstConstApplyTheory
/-- 化简后证明该结论。 -/
theorem coeAevalEqEval : NumFieldMvPolyCond_13 := by
  intro g s F γ _ _ _ c q t hq hH hvAux
  have hq0Aux : q ≠ 0 := by
    rintro rfl
    exact hH (by simp [subst])
  refine ⟨subst c q, hH, MapConstConstApplyTheory.totalDegreeBound_2 c hq.1,
    fun α => MapConstConstApplyTheory.coeffLeNatDegree c hq hq0Aux α, ?_⟩
  rwa [← coe_aeval_eq_eval]
end Arithmetic.Variants.PrAxioms.UniformEffectiveAlgebra
end
end
section
namespace Arithmetic.Variants.PrAxioms.UniformEffectiveAlgebra
/-- 由hliftHcover推出ArithCond_21。 -/
theorem arithmeticAux_32 : Arithmetic.V.SubIffFam.ArithCond_21 :=
  Arithmetic.V.SubIffFam.hliftHcover hliftHcomp coeAevalEqEval coverInverse
end Arithmetic.Variants.PrAxioms.UniformEffectiveAlgebra
end
end

/- P.M65076 -/
/- 控制消元所需的次数和系数的增长。 -/
section
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.UniformEffectiveAlgebra.IsHomogGenCond_2
open Arithmetic.V.SubIffFam
/-- 由div_nonneg推出AbcStatement.ht非负。 -/
theorem valNonneg2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 由多项式不等式推出幂的上界。 -/
theorem powBoundAux_295 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : (b + 2) ^ (2 * a + 4) ≤
    G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticAux
  calc (b + 2) ^ (2 * a + 4) ≤ (a + b + 2) ^ (2 * a + 4) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)
/-- 由整数约束推出和式的上界。 -/
theorem addBound_9 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) _) (powBoundAux_295 hG b)
/-- 由整数约束推出乘积的上界。 -/
theorem matEqPlace {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) {x y u : ℕ} (hx : x ≤ u) (hy : y ≤ u) :
    x * y + x + y + 1 ≤ G u := by
  refine le_trans ?_ (powBoundAux_295 hG u)
  calc x * y + x + y + 1 = (x + 1) * (y + 1) := by ring
    _ ≤ (u + 2) * (u + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (u + 2) ^ 2 := by ring
    _ ≤ (u + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
/-- 用归纳法证明幂的上界。 -/
theorem monotoneGtPow {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans
                   ((Nat.le_add_right _ 2).trans (addBound_9 hG _))
/-- 由整数约束推出大小关系。 -/
theorem powBoundAux_50 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : a ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticAux
  exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)
/-- 由多项式不等式推出乘积的上界。 -/
theorem addBound_138 {u v : ℕ} {A X : ℝ} (hX : 1 ≤ X) (hA : A ≤ v * X) :
    (u : ℝ) * (1 + A) ≤ ((u * v + u + v + 1 : ℕ) : ℝ) * X := by
  push_cast
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have hvAux : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  nlinarith [mul_le_mul_of_nonneg_left hA hu]
end Arithmetic.Variants.PrAxioms.UniformEffectiveAlgebra.IsHomogGenCond_2
namespace Arithmetic.V.SubIffFam
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.MvPolyPolyRootClsData Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond
  Arithmetic.Variants.PrAxioms.UniformEffectiveAlgebra Arithmetic.Variants.PrAxioms.UniformEffectiveAlgebra.IsHomogGenCond_2
  Arithmetic.Variants.PrAxioms.UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory AbcStatement
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
/-- 逐点验证ArithCond_10。 -/
theorem hstepHquot (relation : MonotoneCondCond_3) (derivative : CharZeroMvPolyCond_10)
    (factor : NumFieldPolyCond_3) :
    ArithCond_10 := by
  intro a G G' hstepA hquot hetale hRangeFilter g s F K γ ι _ _ _ _ _ _ c e ρ x hι hγ hρ hx hind
  classical
  have hG := hstepA.1
  have hB : ∀ i, G^[i + 1] g = G (G^[i] g) := fun i => Function.iterate_succ_apply' G i g
  have hValueNonneg_35 : ∀ i {u v : ℕ}, u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[i + 1] g :=
    fun i _ _ hu hvAux => (hB i).symm ▸ matEqPlace hG hu hvAux
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => monotoneGtPow hG g h
  set S := ∑ k, ht (c k) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => valNonneg2 (c k)
  obtain ⟨P, hPb, hP0, hPx⟩ := relation a G hG hetale g s F K γ ι c e ρ x hι hρ hx
  obtain ⟨V, μ, hVW, hV1, hμ, hVx, hCombEqSubMem, hxl⟩ :=
      derivative s F K ι (subst c P) x (x ∘ e) hP0 hind hPx
  have hNatDegreeEq : (subst c P).totalDegree ≤ G^[2] g := by
    refine le_trans ?_ hPb.1
    exact polynomialLeNatDegree _ (fun j => by
      rcases j with k | j
      · exact (totalDegree_C _).le.trans zero_le_one
      · exact (totalDegree_X j).le) P
  have hNatDegreeEq_7 : V.totalDegree ≤ G^[2] g := (totalDegreeBound_5 hP0 hVW).trans hNatDegreeEq
  have hs : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  have hcard : card (ι ⊕ Option (Fin s)) ≤ 2 * a + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  have hLogEq_70 : ∀ α, ht ((subst c P).coeff α) ≤ G (G^[2] g) * (1 + S) := by
    intro α
    rw [mvPolyEq_64, mvPolyEqAeval_9]
    exact hquot _ F γ c _ ⟨_, 1, boundedDegreeSumAlgEquiv (boundedDegreeRename hPb Sum.swap) α,
        boundedDegreeMvPoly_2 _, by simp,
      by simp⟩
  have hHPdegEq := hRangeFilter (G^[2] g) F (ι ⊕ Option (Fin s)) (subst c P) V _ hcard hP0 hNatDegreeEq hLogEq_70 hVW hV1
  set germAux_16 : K := ∑ l, (μ l : K) * x l with hLeTransEq_21
  have hAevalEq_77 : ∀ R : MvPolynomial (ι ⊕ Option (Fin s)) F,
      aeval (fun o : Option (Fin s) => o.elim germAux_16 (x ∘ e)) (mvPolyAux_228 μ R) =
      aeval (elimAux_17 μ x (x ∘ e)) R := by
    intro R
    rw [mvPolyAux_228, ← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun f => aeval f R) (funext fun i => ?_)
    rcases i with l | (_ | i) <;> simp [elimAux_17, hLeTransEq_21]
  set V₁ := mvPolyAux_228 μ V with hV₁
  have hAevalEq_73 : aeval (fun o : Option (Fin s) => o.elim germAux_16 (x ∘ e)) V₁ = 0 := by
    rw [hV₁, hAevalEq_77]; exact hVx
  have hHmono : V₁ ≠ 0 := by
    intro h0
    apply hCombEqSubMem
    rw [← hAevalEq_77, ← pderivEqMvPoly_2, ← hV₁, h0, map_zero, map_zero]
  obtain ⟨V₂, hFactor_3, hFactor_2, hFactor_4, hd0Aux, hminAux⟩ := factor s F K V₁ germAux_16 (x ∘ e) hHmono hind hAevalEq_73
  have hTotalDegreeEq_4 : V₁.totalDegree ≤ G^[2] g := (mvPolyLeTotalDegree_3 μ V).trans hNatDegreeEq_7
  have hTotalDegreeEq_3 : V₂.totalDegree ≤ G^[2] g := (totalDegreeBound_5 hHmono hFactor_3).trans hTotalDegreeEq_4
  have h2 : 2 ≤ G^[2] g := by rw [hB 1]; exact (Nat.le_add_left 2 _).trans (addBound_9 hG _)
  have eqnsAux_3 : ∀ {τ : Type} (i : τ ⊕ (ι ⊕ Option (Fin s))), BddDegA (G^[2] g)
      ((Sum.elim (fun k => X (Sum.inl k))
          (Sum.elim (fun l => C (μ l : ℤ)) (fun o => X (Sum.inr o)))) i :
        MvPolynomial (τ ⊕ Option (Fin s)) ℤ) := by
    intro τ i
    rcases i with k | l | o
    · exact boundedDegree (by omega) (boundedDegreeMvPoly _)
    · refine boundedDegreeMvPoly_4 ?_
      simpa using (hμ l).trans (hNatDegreeEq.trans Nat.lt_two_pow_self.le)
    · exact boundedDegree (by omega) (boundedDegreeMvPoly _)
  have hMvPolyBddDegree : ∀ {τ : Type} {m : ℕ} {R : MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ}, BddDegA m R →
      BddDegA (m + m * G^[2] g) (mvPolyAux_198 μ R) := fun hR => aevalLeSupportCoeff hR _ eqnsAux_3
  have hCoeffLeTotalDegree : ∀ β, ht (V₁.coeff β) ≤ G ((V.totalDegree + 1 + V.support.card) +
      (V.totalDegree + 1 + V.support.card) * G^[2] g) * (1 + ∑ α : V.support, ht (V.coeff α)) := by
    intro β
    have hSupportEq_7 : V₁ = mvPolyAux_211 (fun α : V.support => V.coeff α) (mvPolyAux_198 μ (specIdentity V id)) := by
      rw [mvPolyEq_60, mvPolyEqQ V id _ (fun _ => rfl)]
    rw [hSupportEq_7, mvPolyEqAeval_9]
    exact hquot _ F V.support _ _ ⟨_, 1, boundedDegreeSumAlgEquiv
      (boundedDegreeRename (hMvPolyBddDegree (specEqBound V id)) Sum.swap) β, boundedDegreeMvPoly_2 _, by simp, by simp⟩
  have hcardA : card (Option (Fin s)) ≤ 2 * a + 1 := by simp; omega
  obtain ⟨d, hd⟩ : ∃ d, V₂.degreeOf none = d := ⟨_, rfl⟩
  rw [hd] at hd0Aux hminAux
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero hd0Aux.ne'
  have hQ₂ : (optionEquivLeft F (Fin s) V₂).natDegree = d + 1 :=
      (natDegree_optionEquivLeft F V₂).trans hd
  set c' : γ ⊕ (V.support ⊕ V₂.support) → F :=
      Sum.elim c (Sum.elim (fun α => V.coeff α) (fun β => V₂.coeff β))
    with hc'
  obtain ⟨hMvPolySupport_2, hVh, hMvPolySupport⟩ : ∃ hMvPolySupport_2 : MvPolynomial
      ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ (ι ⊕ Option (Fin s))) ℤ,
      mvPolyAux_211 c' hMvPolySupport_2 = V ∧ BddDegA (V.totalDegree + 1 + V.support.card) hMvPolySupport_2 :=
    ⟨specIdentity V fun α => Sum.inr (Sum.inl α), mvPolyEqQ _ _ _ fun _ => rfl,
        specEqBound _ _⟩
  obtain ⟨W₂, hPolyMvPoly_10, hPolyMvPoly_11⟩ : ∃ W₂ : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      W₂.map (mvPolyAux_211 c').toRingHom = optionEquivLeft F (Fin s) V₂ ∧
        NatDegreeBddDegreeCond (V₂.totalDegree + 1 + V₂.support.card) W₂ :=
    ⟨aevalEq_20 (specIdentity V₂ fun β => Sum.inr (Sum.inr β)), by
        rw [aevalEqEqOptionEquivLeft, mvPolyEqQ V₂ (fun β => Sum.inr (Sum.inr β)) c' fun _ => rfl],
      aevalEq_99 (specEqBound _ _)⟩
  have hℓ : mvPolyAux_211 c' (W₂.coeff (d + 1)) = (optionEquivLeft F (Fin s) V₂).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hQ₂, ← hPolyMvPoly_10, Polynomial.coeff_map]; rfl
  have hValueNonneg_25 : mvPolyAux_211 c' (W₂.coeff (d + 1)) ≠ 0 := by
    rw [hℓ, Ne, Polynomial.leadingCoeff_eq_zero, EmbeddingLike.map_eq_zero_iff]
    rintro rfl
    simp at hd
  obtain ⟨mvPolyAux_1023, hBmap, hBBound_6⟩ : ∃ mvPolyAux_1023 : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      mvPolyAux_1023.map (mvPolyAux_211 c').toRingHom =
          optionEquivLeft F (Fin s) (mvPolyAux_228 μ (pderiv (Sum.inr none) V)) ∧
        NatDegreeBddDegreeCond (2 * (V.totalDegree + 1 + V.support.card) +
          2 * (V.totalDegree + 1 + V.support.card) * G^[2] g) mvPolyAux_1023 :=
    ⟨aevalEq_20 (mvPolyAux_198 μ (pderiv (Sum.inr (Sum.inr none)) hMvPolySupport_2)),
      by rw [aevalEqEqOptionEquivLeft, mvPolyEq_60, ← pderivEqMvPoly, hVh],
      aevalEq_99 (hMvPolyBddDegree (boundedDegreeMvPoly_5 hMvPolySupport _))⟩
  have hA : ∀ l, ∃ localizationAwayAux_14 : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      localizationAwayAux_14.map (mvPolyAux_211 c').toRingHom =
          optionEquivLeft F (Fin s) (mvPolyAux_228 μ (-pderiv (Sum.inl l) V)) ∧
        NatDegreeBddDegreeCond (2 * (V.totalDegree + 1 + V.support.card) +
          2 * (V.totalDegree + 1 + V.support.card) * G^[2] g) localizationAwayAux_14 := fun l =>
    ⟨aevalEq_20 (mvPolyAux_198 μ (-pderiv (Sum.inr (Sum.inl l)) hMvPolySupport_2)),
      by rw [aevalEqEqOptionEquivLeft, mvPolyEq_60, map_neg, ← pderivEqMvPoly, hVh],
      aevalEq_99 (hMvPolyBddDegree (boundedDegree_5 (boundedDegreeMvPoly_5 hMvPolySupport _)))⟩
  choose localizationAwayAux_14 hMapRingHom hAb using hA
  have he := algebraMapEqAeval_4 c' (x ∘ e)
  have oneLeExpExp : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K),
      evalDerivation (algebraMap F K ∘ c') (x ∘ e) y q =
        (q.map (mvPolyAux_211 c').toRingHom).eval₂ (aeval (x ∘ e)).toRingHom y := by
    intro q y
    rw [evalDerivation, Polynomial.eval₂_map, ← he]
  have hsum : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K)
      (D : ℕ),
      (q.map (mvPolyAux_211 c').toRingHom).natDegree ≤ D →
        ∑ k ∈ Finset.range (D + 1), derivationAux_2 (algebraMap F K ∘ c') (x ∘ e) (q.coeff k) * y ^ k =
          evalDerivation (algebraMap F K ∘ c') (x ∘ e) y q := by
    intro q y D hD
    rw [oneLeExpExp, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hD)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he, Polynomial.coeff_map]
    rfl
  have hIdealInclusionEqDifPos : derivationAux_2 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ≠ 0 := by
    rw [he]
    exact fun h => hValueNonneg_25 (hind (h.trans (map_zero _).symm))
  have evalEqNatDegree : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ))
      (D : ℕ),
      (q.map (mvPolyAux_211 c').toRingHom).natDegree ≤ D →
        evalDerivation (algebraMap F K ∘ c') (x ∘ e)
            (derivationAux_2 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * germAux_16)
          (evalIff (W₂.coeff (d + 1)) D q) =
        derivationAux_2 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ^ D * evalDerivation (algebraMap F K ∘ c')
            (x ∘ e) germAux_16 q := by
    intro q D hD
    rw [evalDerivation, evalIffEqRange, hsum q germAux_16 D hD]
  have hOneBound_30 : evalDerivation (algebraMap F K ∘ c') (x ∘ e) germAux_16 mvPolyAux_1023 =
      aeval (elimAux_17 μ x (x ∘ e)) (pderiv (Sum.inr none) V) := by
    rw [oneLeExpExp, hBmap, optionEquivLeftEqAeval_4, hAevalEq_77]
  have hAv : ∀ l, evalDerivation (algebraMap F K ∘ c') (x ∘ e) germAux_16 (localizationAwayAux_14 l) =
      -aeval (elimAux_17 μ x (x ∘ e)) (pderiv (Sum.inl l) V) := by
    intro l
    rw [oneLeExpExp, hMapRingHom, optionEquivLeftEqAeval_4, hAevalEq_77, map_neg]
  have hAlgebraMapEq_96 : evalDerivation (algebraMap F K ∘ c') (x ∘ e) germAux_16 W₂ = 0 := by
    rw [oneLeExpExp, hPolyMvPoly_10, optionEquivLeftEqAeval_4]
    exact hFactor_4
  have finiteIndexAux_27 : (evalIff (W₂.coeff (d + 1)) d W₂).degree < ↑(d + 1) :=
    Polynomial.degree_le_natDegree.trans_lt
        (by exact_mod_cast Nat.lt_succ_of_le (evalIffLeD _ d W₂))
  have hDegreeEqMinpoly : (Polynomial.X ^ (d + 1) + evalIff (W₂.coeff (d + 1)) d W₂).degree = ↑(d + 1) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
        Polynomial.degree_X_pow]
  have hAlgebraMapCoeff : evalDerivation (algebraMap F K ∘ c') (x ∘ e)
      (derivationAux_2 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * germAux_16)
      (Polynomial.X ^ (d + 1) + evalIff (W₂.coeff (d + 1)) d W₂) = 0 := by
    have h1 := hsum W₂ germAux_16 (d + 1) (by rw [hPolyMvPoly_10, hQ₂])
    rw [hAlgebraMapEq_96, Finset.sum_range_succ] at h1
    rw [evalDerivation, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, evalIffEqRange]
    linear_combination (derivationAux_2 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1))) ^ d * h1
  have hθ : derivationAux_2 (algebraMap F K ∘ c') x (rename (Sum.map id e) (W₂.coeff (d + 1)) *
      ∑ l, C (μ l : ℤ) * X (Sum.inr l)) =
          derivationAux_2 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * germAux_16 := by
    rw [map_mul, map_sum, hLeTransEq_21]
    congr 1
    · simp [derivationAux_2, eval₂_rename, Sum.elim_comp_map]
    · simp [derivationAux_2]
  have hBD : (mvPolyAux_1023.map (mvPolyAux_211 c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    Polynomial.natDegree_map_le.trans (hBBound_6.1.trans (Nat.le_add_right _ _))
  have hAD : ∀ l, ((localizationAwayAux_14 l).map (mvPolyAux_211 c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    fun l => Polynomial.natDegree_map_le.trans ((hAb l).1.trans (Nat.le_add_right _ _))
  have hg : ∀ {i j u v : ℕ}, i + 1 = j → u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[j] g :=
    fun hij hu hvAux => hij ▸ (hB _).symm ▸ matEqPlace hG hu hvAux
  have hfin : ∀ {i u : ℕ}, u ≤ G^[i] g → i ≤ 9 → u ≤ G' g :=
      fun hu hi => (hu.trans (hmono hi)).trans (hstepA.2 g)
  have hValEqOne_4 : V.support.card ≤ G^[3] g := by
    refine (supportLeTotalDegree_2 V).trans ?_
    rw [hB 2]
    refine le_trans ?_ (powBoundAux_295 hG _)
    calc (V.totalDegree + 1) ^ card (ι ⊕ Option (Fin s)) ≤
          (G^[2] g + 2) ^ card (ι ⊕ Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have hSupportEqBy_12 : V₂.support.card ≤ G^[3] g := by
    refine (supportLeTotalDegree_2 V₂).trans ?_
    rw [hB 2]
    refine le_trans ?_ (powBoundAux_295 hG _)
    calc (V₂.totalDegree + 1) ^ card (Option (Fin s)) ≤ (G^[2] g + 2) ^ card (Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have h23 : G^[2] g ≤ G^[3] g := hmono (by norm_num)
  have zModCastHom_3 : G^[2] g ≤ G^[4] g := hmono (by norm_num)
  have hn₁ : V.totalDegree + 1 + V.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (hNatDegreeEq_7.trans h23) hValEqOne_4
    omega
  have hn₂ : V₂.totalDegree + 1 + V₂.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (hTotalDegreeEq_3.trans h23) hSupportEqBy_12
    omega
  set n₁ := V.totalDegree + 1 + V.support.card with totalDegreeSupport
  set n₂ := V₂.totalDegree + 1 + V₂.support.card with totalDegreeSupport_2
  have hm₁ : 2 * n₁ + 2 * n₁ * G^[2] g ≤ G^[6] g := by
    have h5 := hg (by norm_num : 4 + 1 = 5) hn₁ hn₁
    have h6Aux := hg (by norm_num : 5 + 1 = 6) (u := 2 * n₁) (v := G^[2] g) (by omega)
        (hmono (by norm_num))
    omega
  have hD : 2 * n₁ + 2 * n₁ * G^[2] g + n₂ ≤ G^[7] g := by
    have := hg (by norm_num : 6 + 1 = 7) hm₁ (hn₂.trans (hmono (by norm_num)))
    omega
  set D := 2 * n₁ + 2 * n₁ * G^[2] g + n₂ with den12
  have hAddEq_90 : D + D + D * D ≤ G' g := hfin (i := 8)
      (by have := hg (by norm_num : 7 + 1 = 8) hD hD; omega)
    (by norm_num)
  have hBddDegreeEq_5 : BddDegA D (W₂.coeff (d + 1)) := boundedDegree (by omega) (hPolyMvPoly_11.2 (d + 1))
  refine ⟨γ ⊕ (V.support ⊕ V₂.support), inferInstance, c', Sum.inl,
    rename (Sum.map id e) (W₂.coeff (d + 1)) * ∑ l, C (μ l : ℤ) * X (Sum.inr l),
    Polynomial.X ^ (d + 1) + evalIff (W₂.coeff (d + 1)) d W₂,
    evalIff (W₂.coeff (d + 1)) (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
          (V₂.totalDegree + 1 + V₂.support.card)) mvPolyAux_1023,
    fun l => evalIff (W₂.coeff (d + 1)) (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
          (V₂.totalDegree + 1 + V₂.support.card)) (localizationAwayAux_14 l),
    ⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, Polynomial.monic_X_pow_add finiteIndexAux_27, ?_⟩
  rotate_left 6
  · dsimp only
    rw [hθ]
    refine ⟨hAlgebraMapCoeff, algebraMapDerivation c' (x ∘ e) germAux_16 _ (d + 1) _ hDegreeEqMinpoly hValueNonneg_25 hminAux, ?_, fun l => ?_⟩
    · rw [evalEqNatDegree mvPolyAux_1023 _ hBD, hOneBound_30]
      exact mul_ne_zero (pow_ne_zero _ hIdealInclusionEqDifPos) hCombEqSubMem
    · rw [evalEqNatDegree mvPolyAux_1023 _ hBD, evalEqNatDegree (localizationAwayAux_14 l) _ (hAD l), hOneBound_30, hAv l, ← hxl l]
      ring
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h4 := hg (by norm_num : 3 + 1 = 4) hValEqOne_4 hSupportEqBy_12
    have hPowBound_78 : g ≤ G^[4] g := hmono (i := 0) (by norm_num)
    have h5 := hg (by norm_num : 4 + 1 = 5) (hγ.trans hPowBound_78) (v := V.support.card + V₂.support.card)
        (le_trans (by omega) h4)
    exact hfin (i := 5) (le_trans (by omega) h5) (by norm_num)
  · have hX : (1 : ℝ) ≤ 1 + S := by linarith
    have hcast : ∀ {i j : ℕ}, i ≤ j → ((G^[i] g : ℕ) : ℝ) * (1 + S) ≤
        ((G^[j] g : ℕ) : ℝ) * (1 + S) :=
      fun h => mul_le_mul_of_nonneg_right (by exact_mod_cast hmono h) (by linarith)
    have hV4 : ∀ α, ht (V.coeff α) ≤ (G^[4] g : ℝ) * (1 + S) := fun α =>
      (hHPdegEq α).trans ((addBound_138 (u := G (G^[2] g)) (v := G (G^[2] g)) hX le_rfl).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hg (by norm_num : 3 + 1 = 4) (hB 2).ge
                                          (hB 2).ge)
          (by linarith)))
    have hSupportEqBy_5 : ∑ α : V.support, ht (V.coeff α) ≤
        ((V.support.card * G^[4] g : ℕ) : ℝ) * (1 + S) := by
      refine (Finset.sum_le_card_nsmul (Finset.univ : Finset V.support) (fun α => ht (V.coeff α)) _
        fun α _ => hV4 α).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      push_cast
      ring
    have hCoeffEqBy_8 : ∀ β, ht (V₁.coeff β) ≤ (G^[7] g : ℝ) * (1 + S) := by
      intro β
      refine (hCoeffLeTotalDegree β).trans ((addBound_138 hX hSupportEqBy_5).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      have hu : G (n₁ + n₁ * G^[2] g) ≤ G^[6] g := by
        rw [hB 5]
        refine hG.1 ?_
        have := hg (by norm_num : 4 + 1 = 5) hn₁ zModCastHom_3
        omega
      have hvAux : V.support.card * G^[4] g ≤ G^[6] g := by
        have := hg (by norm_num : 4 + 1 = 5) (hValEqOne_4.trans (hmono (by norm_num))) (le_refl (G^[4] g))
        exact le_trans (by omega) (this.trans (hmono (by norm_num)))
      exact_mod_cast hg (by norm_num : 6 + 1 = 7) hu hvAux
    have hCoeffEqBy_6 : ∀ β, ht (V₂.coeff β) ≤ (G^[8] g : ℝ) * (1 + S) := by
      intro β
      refine (hRangeFilter (G^[2] g) F (Option (Fin s)) V₁ V₂ _ hcardA hHmono hTotalDegreeEq_4 hCoeffEqBy_8 hFactor_3 hFactor_2
          β).trans
        ((addBound_138 (u := G (G^[2] g)) (v := G^[7] g) hX le_rfl).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      exact_mod_cast hg (by norm_num : 7 + 1 = 8) ((hB 2).ge.trans (hmono (by norm_num))) le_rfl
    have hPowEq_25 : ((G^[8] g : ℕ) : ℝ) * (1 + S) ≤ G' g * (1 + S) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (hmono (by norm_num : 8 ≤ 9)).trans (hstepA.2 g))
          (by linarith)
    intro k
    rcases k with k | α | β
    · have h1 : ht (c k) ≤ S := Finset.single_le_sum (fun k _ => valNonneg2 (c k))
          (Finset.mem_univ k)
      have h2 : 1 ≤ G^[8] g := by
        rw [hB 7]
        exact le_trans (by omega) (addBound_9 hG (G^[7] g))
      have h2' : (1 : ℝ) ≤ G^[8] g := by exact_mod_cast h2
      refine le_trans ?_ hPowEq_25
      show ht (c k) ≤ _
      have := mul_le_mul_of_nonneg_right h2' (by linarith : (0 : ℝ) ≤ 1 + S)
      linarith
    · exact (hV4 α).trans ((hcast (by norm_num : 4 ≤ 8)).trans hPowEq_25)
    · exact (hCoeffEqBy_6 β).trans hPowEq_25
  · have htermA : ∀ l ∈ (Finset.univ : Finset ι), BddDegA (G^[2] g + 1)
        (C (μ l : ℤ) * X (Sum.inr l) : MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ ι) ℤ) :=
            fun l _ =>
      boundedDegree_3 (boundedDegreeMvPoly_4 (by simpa using (hμ l).trans (hNatDegreeEq.trans Nat.lt_two_pow_self.le)))
          (boundedDegreeMvPoly _)
    refine boundedDegree ?_ (boundedDegree_3 (boundedDegreeRename (hPolyMvPoly_11.2 (d + 1)) (Sum.map id e))
      (boundedDegreeMembership_2 Finset.univ _ htermA))
    rw [Finset.card_univ]
    have ha4 : card ι ≤ G^[4] g := hι.trans ((powBoundAux_50 hG g).trans (hmono (i := 1) (by norm_num)))
    have h5 := hg (by norm_num : 4 + 1 = 5) zModCastHom_3 ha4
    have h6Aux := hg (by norm_num : 5 + 1 = 6) (v := G^[2] g + 1 + card ι)
        (hn₂.trans (hmono (by norm_num))) (le_trans (by omega) h5)
    exact hfin (i := 6) (le_trans (by omega) h6Aux) (by norm_num)
  · have hdd : d + 1 ≤ G^[2] g := hd ▸ (degreeOf_le_totalDegree V₂ none).trans hTotalDegreeEq_3
    refine boundedDegree_7 (polynomialAux_20
        (evalIff_15 (D := d) hPolyMvPoly_11 (hPolyMvPoly_11.2 (d + 1)))
      (by omega)) ?_
    have h5 := hg (by norm_num : 4 + 1 = 5) (u := d) (by omega) hn₂
    exact hfin (i := 5) (by omega) (by norm_num)
  · exact boundedDegree_7 (evalIff_15 (boundedDegree_7 hBBound_6 (by omega)) hBddDegreeEq_5) hAddEq_90
  · exact fun l => boundedDegree_7 (evalIff_15
        (boundedDegree_7 (hAb l) (by omega)) hBddDegreeEq_5) hAddEq_90
end Arithmetic.V.SubIffFam
end
end
end

/- P.M55257 -/
/- 控制消元所需的次数和系数的增长。 -/
section
namespace Arithmetic.Variants.PrAxioms.UniformEffectiveAlgebra
open Arithmetic.V.SubIffFam
/-- 由bGt推出bGt。 -/
theorem bGtHeight (bGt : MonotoneCondCond) : BGtHeightRootFramesData where
  bGt := bGt
  height := addBoundIdLeIterateOfIdLe
  root := langCond_3
  kernel := aevalHspan
  inverse := hstepNatDegree
  parameters := hcardBddDegree
  factor := langCond_2
  generator := hstepHquot fractionRingMvPoly_2 charZeroCharZeroOfInjectiveAlgebra_4 aevalElim_4
  model := Arithmetic.Variants.PrAxioms.UniformEffectiveAlgebra.arithmeticAux_32
end Arithmetic.Variants.PrAxioms.UniformEffectiveAlgebra
end

/- P.M00129 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix
namespace NumFieldMatrixCond_16
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明至多为一。 -/
theorem zero_le_one' (w : FinitePlace F) : w (0 : F) ≤ 1 := by
  rw [map_zero]; exact zero_le_one
/-- 由add_le推出和式至多为一。 -/
theorem addLeOne_3 {w : FinitePlace F} {x y : F} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w (x + y) ≤ 1 :=
  (FinitePlace.add_le w x y).trans (max_le hx hy)
/-- 由rwa推出至多为一。 -/
theorem oneBound_218 {w : FinitePlace F} {x : F} (hx : w x ≤ 1) : w (-x) ≤ 1 := by
  rwa [map_neg_eq_map]
end NumFieldMatrixCond_16
open NumFieldMatrixCond_16 in
/-- 改写后证明该结论。 -/
theorem carrierAddMem : NumFieldMatrixCond_16 := by
  intro F ι _ _ _ _ n M Φ T
  refine ⟨⟨{ carrier := addSubgroupAux_7 M Φ, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ },
      rfl⟩,
    ⟨{ carrier := defsAux M Φ T, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }, rfl⟩⟩
  · intro a b ha hb w l
    rw [mulVec_add, Pi.add_apply]
    exact addLeOne_3 (ha w l) (hb w l)
  · intro w l
    rw [mulVec_zero, Pi.zero_apply]
    exact zero_le_one' w
  · intro a ha w l
    rw [mulVec_neg, Pi.neg_apply]
    exact oneBound_218 (ha w l)
  · rintro a b ⟨haTImpl, hao⟩ ⟨hbT, hbo⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_add, Pi.add_apply]
      exact addLeOne_3 (haTImpl w hw l) (hbT w hw l)
    · rw [Pi.add_apply]
      exact addLeOne_3 (hao w hw k) (hbo w hw k)
  · refine ⟨fun w _ l => ?_, fun w _ k => ?_⟩
    · rw [mulVec_zero, Pi.zero_apply]
      exact zero_le_one' w
    · exact zero_le_one' w
  · rintro a ⟨haTImpl, hao⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_neg, Pi.neg_apply]
      exact oneBound_218 (haTImpl w hw l)
    · rw [Pi.neg_apply]
      exact oneBound_218 (hao w hw k)
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix
open scoped Classical
namespace NumFieldMatrixCond_25
variable {F ι : Type} [Field F] {s : ℕ}
/-- 按条件分段定义isLe。 -/
def isLe (j : Fin (s + 1)) (a : Fin j → F) : Fin s → F :=
  fun i => if h : i.val < j.val then a ⟨i.val, h⟩ else 0
/-- 化简后证明isLe恒等式。 -/
theorem castLEEq_3 (j : Fin (s + 1)) (a : Fin j → F) (k : Fin j) :
    isLe j a (Fin.castLE j.is_le k) = a k := by
  simp [isLe]
/-- 逐点验证Function.Injective。 -/
theorem injectiveAux_104 (j : Fin (s + 1)) :
    Function.Injective (isLe (F := F) j) := by
  intro a b h
  funext k
  rw [← castLEEq_3 j a k, ← castLEEq_3 j b k, h]
/-- 分情形证明isLe恒等式。 -/
theorem singleCastLE (j : Fin (s + 1)) (k : Fin j) :
    isLe (F := F) j (Pi.single k 1) = Pi.single (Fin.castLE j.is_le k) 1 := by
  funext i
  by_cases h : i.val < j.val
  · simp [isLe, h, Pi.single_apply, Fin.ext_iff]
  · have hNeA : i ≠ Fin.castLE j.is_le k := fun e => h (e ▸ k.is_lt)
    simp [isLe, h, hNeA]
/-- 逐点验证M.submatrix恒等式。 -/
theorem submatrixEq_21 (M : Matrix ι (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    M.submatrix id (Fin.castLE j.is_le) *ᵥ a = M *ᵥ isLe j a := by
  funext l
  simp only [mulVec, dotProduct, submatrix_apply, id]
  refine Fintype.sum_of_injective (Fin.castLE j.is_le) (Fin.castLE_injective _) _ _ ?_ ?_
  · intro i hi
    have h : ¬ i.val < j.val := fun h => hi ⟨⟨i.val, h⟩, rfl⟩
    simp [isLe, h]
  · intro k
    rw [castLEEq_3]
/-- 改写后证明matrixAux_306恒等式。 -/
theorem matrixEq_688 [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F)
    (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    matrixAux_306 V C j *ᵥ a = V *ᵥ (C *ᵥ isLe j a) := by
  rw [matrixAux_306, submatrixEq_21, mulVec_mulVec]
/-- 改写后证明乘积恒等式。 -/
theorem matrixEqMul_50 [NumberField F] [Fintype ι] [DecidableEq ι]
    (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (P : Matrix ι ι F) (j : Fin (s + 1)) (a : Fin j → F) :
    (P * matrixAux_306 V C j) *ᵥ a = (P * V) *ᵥ (C *ᵥ isLe j a) := by
  rw [← mulVec_mulVec, matrixEq_688, mulVec_mulVec]
section primeAlgNumbers
variable [NumberField F] [Fintype ι] [DecidableEq ι]
/-- 化简后证明属于addSubgroupAux_7。 -/
theorem matrixIff_30 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    a ∈ addSubgroupAux_7 (matrixAux_306 V C j) Φ ↔
      C *ᵥ isLe j a ∈ addSubgroupAux_7 V Φ := by
  simp only [addSubgroupAux_7, Set.mem_ofPred_eq, matrixEqMul_50]
/-- 化简后证明infinitePlaceAux_2恒等式。 -/
theorem matrixEq_704 (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    infinitePlaceAux_2 (matrixAux_306 V C j) a = infinitePlaceAux_2 V (C *ᵥ isLe j a) := by
  simp only [infinitePlaceAux_2, matrixEq_688]
end primeAlgNumbers
/-- 由isLe构造toFunMapAdd_10。 -/
def toFunMapAdd_10 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    (Fin j → F) →ₗ[F] (Fin s → F) where
  toFun a := C *ᵥ isLe j a
  map_add' a b := by
    rw [← mulVec_add]
    congr 1
    funext i
    simp only [isLe, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    rw [RingHom.id_apply, ← mulVec_smul]
    congr 1
    funext i
    simp only [isLe, Pi.smul_apply]
    split_ifs <;> simp
/-- 由定义得toFunMapAdd_10恒等式。 -/
theorem isLeEq (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    ⇑(toFunMapAdd_10 C j) = fun a => C *ᵥ isLe j a :=
  rfl
/-- 改写后证明isLe恒等式。 -/
theorem singleEqCastLE (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    C *ᵥ isLe j (Pi.single k 1) = fun i => C i (Fin.castLE j.is_le k) := by
  rw [singleCastLE, mulVec_single_one]
  rfl
/-- 改写后证明k'的包含关系。 -/
theorem castLEIsLe (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    (fun k' i => C i k') '' {k' | k' < Fin.castLE j.is_le k} ⊆
      (fun a => C *ᵥ isLe j a) ''
        ((fun k' => (Pi.single k' 1 : Fin j → F)) '' {k' | k' < k}) := by
  rintro _ ⟨k', hk', rfl⟩
  have hlt : k'.val < k.val := hk'
  refine ⟨Pi.single ⟨k'.val, hlt.trans k.is_lt⟩ 1, ⟨⟨k'.val, hlt.trans k.is_lt⟩, hlt, rfl⟩, ?_⟩
  change C *ᵥ isLe j _ = _
  rw [singleEqCastLE]
  rfl
end NumFieldMatrixCond_25
open NumFieldMatrixCond_25 in
/-- 改写后证明该结论。 -/
theorem injectiveMulVecInjectiveOfDetNe : NumFieldMatrixCond_25 := by
  intro F ι _ _ _ _ s V Φ S hV C hC j
  have hinj : Function.Injective fun a => C *ᵥ isLe j a :=
    (mulVec_injective_of_det_ne_zero hC.1).comp (injectiveAux_104 j)
  refine ⟨⟨fun a b h => ?_, hV.2⟩, fun k => ⟨?_, fun a ha hspanA => ?_⟩, fun k => ?_⟩
  · rw [matrixEq_688, matrixEq_688] at h
    exact hinj (hV.1 h)
  · rw [matrixIff_30, singleEqCastLE]
    exact (hC.2 _).1
  · rw [matrixIff_30] at ha
    rw [matrixEq_704, matrixEq_704, singleEqCastLE]
    refine (hC.2 _).2 _ ha fun hmem => hspanA ?_
    have h' := Submodule.span_mono (R := F) (castLEIsLe C j k) hmem
    rw [← isLeEq (C := C), Submodule.span_image] at h'
    obtain ⟨b, hb, hba⟩ := h'
    rwa [← hinj hba]
  · rw [matrixEq_704, singleEqCastLE]
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open Matrix
namespace AbsValMatrixCond_5
variable {L ι : Type} {n : ℕ}
/-- 分情形证明M.submatrix恒等式。 -/
theorem submatrixEq_33 (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (r : Fin n) (l : ι) :
    (M.submatrix τ id).updateRow r (M l) = M.submatrix (Function.update τ r l) id := by
  ext i k
  by_cases h : i = r
  · subst h; simp
  · simp [updateRow_apply, h]
/-- 改写后证明cramer恒等式。 -/
theorem cramerEqSubmatrix [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (l : ι)
    (r : Fin n) :
    cramer (M.submatrix τ id)ᵀ (M l) r = (M.submatrix (Function.update τ r l) id).det := by
  rw [cramer_apply, updateCol_transpose, det_transpose, submatrixEq_33]
/-- 改写后证明和式恒等式。 -/
theorem submatrixEq_23 [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι)
    (h : (M.submatrix τ id).det ≠ 0)
    (l : ι) (k : Fin n) :
    M l k = ∑ r, (M.submatrix (Function.update τ r l) id).det / (M.submatrix τ id).det *
      M (τ r) k := by
  have key := congrFun (mulVec_cramer (M.submatrix τ id)ᵀ (M l)) k
  rw [det_transpose] at key
  simp only [mulVec, dotProduct, transpose_apply, submatrix_apply, id, Pi.smul_apply,
    smul_eq_mul, cramerEqSubmatrix] at key
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff h]
  rw [mul_comm, ← key]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _
end AbsValMatrixCond_5
/-- 改写后证明AbsValMatrixCond_5。 -/
theorem existsMaxSubmatrix : AbsValMatrixCond_5 := by
  intro L ι _ _ _ w n M ⟨τ₀, isSymm32⟩
  have : Nonempty (Fin n → ι) := ⟨τ₀⟩
  obtain ⟨τ, hτ⟩ := Finite.exists_max fun τ : Fin n → ι => w (M.submatrix τ id).det
  have hdetAux : (M.submatrix τ id).det ≠ 0 := by
    intro h
    have h₀ := hτ τ₀
    rw [h, map_zero] at h₀
    exact isSymm32 (w.eq_zero.mp (le_antisymm h₀ (w.nonneg _)))
  refine ⟨τ, hdetAux, hτ, fun l => ⟨fun r => (M.submatrix (Function.update τ r l) id).det /
    (M.submatrix τ id).det, fun r => ?_, AbsValMatrixCond_5.submatrixEq_23 M τ hdetAux l⟩⟩
  rw [map_div₀]
  exact (div_le_one (w.pos hdetAux)).mpr (hτ _)
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open Arithmetic.Roth.Subspace (mvPolyIdeal mixedEmbeddingEq)
open scoped Classical
namespace NumFieldInfinitePlaceCond_19
variable (F : Type) [Field F] [NumberField F] (n : ℕ)
/-- 由比值定义该量。 -/
abbrev InfinitePlaceIsRealCarrier : Type :=
  ({w : InfinitePlace F // IsReal w} → Fin n → ℝ) ×
  ({w : InfinitePlace F // IsComplex w} → Fin n → ℂ)
/-- 定义indexAux_5的取值规则。 -/
def indexAux_5 (x : InfinitePlaceIsRealCarrier F n) : index F × Fin n → ℝ
  | (Sum.inl w, k) => x.1 w k
  | (Sum.inr (w, i), k) => if i = 0 then (x.2 w k).re else (x.2 w k).im
/-- 逐点定义indexAux_8。 -/
def indexAux_8 : (index F × Fin n → ℝ) ≃ₗ[ℝ] InfinitePlaceIsRealCarrier F n where
  toFun y := (fun w k => y (Sum.inl w, k), fun w k =>
      ⟨y (Sum.inr (w, 0), k), y (Sum.inr (w, 1), k)⟩)
  map_add' y y' := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp
  map_smul' c y := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp
  invFun := indexAux_5 F n
  left_inv y := by
    funext p
    rcases p with ⟨w | ⟨w, i⟩, k⟩
    · rfl
    · fin_cases i <;> simp [indexAux_5]
  right_inv x := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp [indexAux_5]
variable {F n}
/-- 逐点定义linearMapProdMap。 -/
def linearMapProdMap (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    InfinitePlaceIsRealCarrier F n →ₗ[ℝ] InfinitePlaceIsRealCarrier F n :=
  LinearMap.prodMap
    (LinearMap.pi fun w =>
      (Matrix.toLin' ((G w.1).map (embedding_of_isReal w.2))).comp (LinearMap.proj w))
    (LinearMap.pi fun w =>
      ((Matrix.toLin' ((G w.1).map w.1.embedding)).restrictScalars ℝ).comp (LinearMap.proj w))
/-- 改写后证明LinearMap.det恒等式。 -/
theorem linearMapEqInfinitePlace (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    LinearMap.det (linearMapProdMap G) =
      (∏ w : {w : InfinitePlace F // IsReal w}, embedding_of_isReal w.2 (G w.1).det) *
        ∏ w : {w : InfinitePlace F // IsComplex w}, Complex.normSq (w.1.embedding (G w.1).det) := by
  rw [linearMapProdMap, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [LinearMap.det_toLin', RingHom.map_det, RingHom.mapMatrix_apply]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply,
      RingHom.map_det, RingHom.mapMatrix_apply]
/-- 由LinearMap.toMatrix'构造matrixIndex_3。 -/
def matrixIndex_3 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    Matrix (index F × Fin n) (index F × Fin n) ℝ :=
  LinearMap.toMatrix' ((indexAux_8 F n).symm.toLinearMap ∘ₗ linearMapProdMap G ∘ₗ
    (indexAux_8 F n).toLinearMap)
/-- 改写后证明matrixIndex_3恒等式。 -/
theorem matrixIndexDet_2 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    |(matrixIndex_3 G).det| = ∏ w : InfinitePlace F, w (G w).det ^ w.mult := by
  have h := LinearMap.det_conj (linearMapProdMap G) (indexAux_8 F n).symm
  rw [LinearEquiv.symm_symm] at h
  rw [matrixIndex_3, LinearMap.det_toMatrix', h, linearMapEqInfinitePlace, prod_eq_prod_mul_prod, abs_mul,
    Finset.abs_prod, Finset.abs_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isReal, pow_one, ← norm_embedding_of_isReal w.2, Real.norm_eq_abs]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isComplex, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq,
      norm_embedding_eq]
/-- 逐点验证indexAux_8恒等式。 -/
theorem indexEqEmbeddingOfIsReal (z : Fin n → F) :
    indexAux_8 F n (mvPolyIdeal F n z) =
      (fun w k => embedding_of_isReal w.2 (z k), fun w k => w.1.embedding (z k)) := by
  refine Prod.ext ?_ ?_ <;> funext w k
  · simp [indexAux_8, mixedEmbeddingEq, stdBasis_apply_isReal, mixedEmbedding_apply_isReal]
  · apply Complex.ext <;>
      simp [indexAux_8, mixedEmbeddingEq, mixedEmbedding_apply_isComplex]
/-- 逐点验证matrixIndex_3恒等式。 -/
theorem matrixIndexEqIndex (G : InfinitePlace F → Matrix (Fin n) (Fin n) F)
    (z : Fin n → F) :
    matrixIndex_3 G *ᵥ mvPolyIdeal F n z = indexAux_5 F n
      (fun w r => embedding_of_isReal w.2 ((G w.1 *ᵥ z) r),
        fun w r => w.1.embedding ((G w.1 *ᵥ z) r)) := by
  rw [matrixIndex_3, LinearMap.toMatrix'_mulVec]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, indexEqEmbeddingOfIsReal]
  change indexAux_5 F n _ = _
  congr 1
  refine Prod.ext ?_ ?_ <;> funext w r
  · simp [linearMapProdMap, Matrix.toLin'_apply, RingHom.map_mulVec]
    rfl
  · simp [linearMapProdMap, Matrix.toLin'_apply, RingHom.map_mulVec]
    rfl
end NumFieldInfinitePlaceCond_19
open NumFieldInfinitePlaceCond_19 in
/-- 分情形证明该结论。 -/
theorem matrixIndexEmbedding : NumFieldInfinitePlaceCond_19 := by
  intro F _ _ n G
  refine ⟨matrixIndex_3 G, (matrixIndexDet_2 G).le, fun z w r ρ hρ => ?_⟩
  set s := w.embedding ((G w *ᵥ z) r) with hs
  rw [← norm_embedding_eq w, ← hs]
  by_cases hw : w.IsReal
  · have h := hρ (Sum.inl ⟨w, hw⟩, r).1 rfl
    rw [matrixIndexEqIndex] at h
    simp only [indexAux_5] at h
    have hn : ‖s‖ = |embedding_of_isReal hw ((G w *ᵥ z) r)| := by
      rw [hs, ← embedding_of_isReal_apply hw, Complex.norm_real, Real.norm_eq_abs]
    have h0 := abs_nonneg (embedding_of_isReal hw ((G w *ᵥ z) r))
    linarith
  · have hcx := not_isReal_iff_isComplex.1 hw
    have h0 := hρ (Sum.inr (⟨w, hcx⟩, 0)) rfl
    have h1 := hρ (Sum.inr (⟨w, hcx⟩, 1)) rfl
    rw [matrixIndexEqIndex] at h0 h1
    simp only [indexAux_5, ite_true, one_ne_zero, ite_false] at h0 h1
    have hn := Complex.norm_le_abs_re_add_abs_im s
    linarith
end Arithmetic.FixedDegree
end
end

/- P.M50509 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix
open scoped Classical
namespace NumFieldFinitePlaceCond_15
/-- 用外延性验证H.prod恒等式。 -/
theorem prodEqRelIndex {G G' : Type*} [AddGroup G] [AddGroup G'] (H K : AddSubgroup G)
    (H' K' : AddSubgroup G') :
    (H.prod H').relIndex (K.prod K') = H.relIndex K * H'.relIndex K' := by
  let f : (K.prod K') →+ K × K' :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun p => ⟨⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩, rfl⟩
  have hc : (H.prod H').addSubgroupOf (K.prod K') =
      ((H.addSubgroupOf K).prod (H'.addSubgroupOf K')).comap f := by
    ext x
    simp [f, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_prod]
  rw [AddSubgroup.relIndex, AddSubgroup.relIndex, AddSubgroup.relIndex, hc,
    AddSubgroup.index_comap_of_surjective _ hf, AddSubgroup.index_prod]
/-- 逐点定义toFunTail。 -/
def toFunTail (F : Type) [Field F] (n : ℕ) : (Fin (n + 1) → F) ≃+ (Fin 1 → F) × (Fin n → F) where
  toFun a := (fun _ => a 0, Fin.tail a)
  invFun p := Fin.cons (p.1 0) p.2
  left_inv a := Fin.cons_self_tail a
  right_inv p := by
    ext i
    · simp [Subsingleton.elim i 0]
    · simp
  map_add' _ _ := rfl
variable {F : Type} [Field F] {n : ℕ}
/-- 化简后证明matrixAux_251恒等式。 -/
theorem mulEq_594 (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F) :
    (matrixAux_251 d B *ᵥ a) 0 = d * a 0 := by
  simp [matrixAux_251, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
/-- 化简后证明matrixAux_251恒等式。 -/
theorem succEqTail (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F)
    (i : Fin n) : (matrixAux_251 d B *ᵥ a) i.succ = (B *ᵥ Fin.tail a) i := by
  simp [matrixAux_251, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]
variable [NumberField F]
/-- 用外延性验证和式恒等式。 -/
theorem addEqProd (w : FinitePlace F) :
    addSubgroupAux_17 (n + 1) w = ((addSubgroupAux_17 1 w).prod (addSubgroupAux_17 n w)).comap (toFunTail F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w (a k) ≤ 1) ↔ (∀ _ : Fin 1, w (a 0) ≤ 1) ∧ ∀ k, w (Fin.tail a k) ≤ 1
  simp [Fin.forall_fin_succ, Fin.tail]
/-- 用外延性验证addSubgroupAux_19恒等式。 -/
theorem prodEq_85 (w : FinitePlace F) (d : F)
    (B : Matrix (Fin n) (Fin n) F) :
    addSubgroupAux_19 w (matrixAux_251 d B) =
      ((addSubgroupAux_19 w !![d]).prod (addSubgroupAux_19 w B)).comap (toFunTail F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w ((matrixAux_251 d B *ᵥ a) k) ≤ 1) ↔
    (∀ k, w ((!![d] *ᵥ fun _ : Fin 1 => a 0) k) ≤ 1) ∧ ∀ k, w ((B *ᵥ Fin.tail a) k) ≤ 1
  simp only [Fin.forall_fin_succ, mulEq_594, succEqTail]
  simp [Matrix.mulVec, dotProduct]
end NumFieldFinitePlaceCond_15
/-- 改写后证明该结论。 -/
theorem unfoldRelIndex : NumFieldFinitePlaceCond_15 := by
  intro F _ _ n w d B
  unfold equivFinInfinitePlace
  change (addSubgroupAux_17 (n + 1) w).relIndex (addSubgroupAux_19 w (matrixAux_251 d B)) =
    (addSubgroupAux_17 1 w).relIndex (addSubgroupAux_19 w !![d]) * (addSubgroupAux_17 n w).relIndex (addSubgroupAux_19 w B)
  rw [NumFieldFinitePlaceCond_15.addEqProd, NumFieldFinitePlaceCond_15.prodEq_85,
    AddSubgroup.comap_equiv_eq_map_symm, AddSubgroup.comap_equiv_eq_map_symm,
    AddSubgroup.relIndex_map_map_of_injective _ _ (NumFieldFinitePlaceCond_15.toFunTail F n).symm.injective,
    NumFieldFinitePlaceCond_15.prodEqRelIndex]
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix
open scoped Classical
namespace CharZeroMvPolyCond_14
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {n : ℕ}
/-- 改写后证明乘积至多为一。 -/
theorem mulLeOne_7 {A B : Matrix (Fin n) (Fin n) F} (hA : ∀ i k, w (A i k) ≤ 1)
    (hB : ∀ i k, w (B i k) ≤ 1) (i k : Fin n) : w ((A * B) i k) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (fun x => w x ≤ 1)
    (fun a b ha hb => (FinitePlace.add_le w a b).trans (max_le ha hb)) (by simp) fun j _ => ?_
  rw [map_mul]
  exact (mul_le_mul (hA i j) (hB j k) (apply_nonneg w _) zero_le_one).trans_eq (one_mul 1)
/-- 改写后证明DetCond_4。 -/
theorem detCond_7 {U V : Matrix (Fin n) (Fin n) F} (hU : DetCond_4 w U)
    (hV : DetCond_4 w V) : DetCond_4 w (U * V) :=
  ⟨mulLeOne_7 w hU.1 hV.1, by rw [det_mul, map_mul, hU.2, hV.2, one_mul]⟩
/-- 改写后证明DetCond_4。 -/
theorem detCondToPEquiv (σ : Equiv.Perm (Fin n)) :
    DetCond_4 w (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, ?_⟩
  · rw [PEquiv.toMatrix_apply]
    split_ifs <;> simp
  · have h := det_permutation (R := F) σ
    simp only [Equiv.Perm.permMatrix] at h
    rw [h]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
/-- 按条件分段定义matrixAux_585。 -/
def matrixAux_585 (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then c i else 0
/-- 按条件分段定义matrixAux_292。 -/
def matrixAux_292 (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if i = 0 then c j else 0
/-- 改写后证明DetCond_4。 -/
theorem detCondMatrix_3 (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    DetCond_4 w (matrixAux_585 c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [matrixAux_585, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isLowerTriangular]
    · simp [matrixAux_585]
    · intro i j hij
      have hij' : i < j := hij
      have hj : j ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [matrixAux_585, hij'.ne, hj]
/-- 改写后证明DetCond_4。 -/
theorem detCondMatrix (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    DetCond_4 w (matrixAux_292 c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [matrixAux_292, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isUpperTriangular]
    · simp [matrixAux_292]
    · intro i j hij
      have hij' : j < i := hij
      have hi : i ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [matrixAux_292, hij'.ne', hi]
/-- 改写后证明DetCond_4。 -/
theorem detCondMatrix_2 : DetCond_4 w (1 : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, by simp⟩
  rw [Matrix.one_apply]
  split_ifs <;> simp
/-- 改写后证明乘积至多为一。 -/
theorem mulLeOne_12 {a b p : F} (ha : w a ≤ 1) (hb : w b ≤ w p) :
    w (a * b / p) ≤ 1 := by
  rw [mul_div_assoc, map_mul, map_div₀]
  exact (mul_le_mul ha (div_le_one_of_le₀ hb (apply_nonneg w _)) (by positivity)
    zero_le_one).trans_eq (one_mul 1)
omit [NumberField F] in
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEq_752 (C : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hp : C 0 0 ≠ 0) :
    matrixAux_585 (fun i => -(C i 0 / C 0 0)) * C * matrixAux_292 (fun k => -(C 0 k / C 0 0)) =
      matrixAux_251 (C 0 0)
        (Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0) := by
  have h0 : ∀ j : Fin n, ((0 : Fin (n + 1)) = j.succ) ↔ False :=
    fun j => ⟨fun h => Fin.succ_ne_zero j h.symm, False.elim⟩
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, matrixAux_585, matrixAux_292, matrixAux_251,
      Fin.succ_ne_zero, h0] <;>
    field_simp <;> ring
end CharZeroMvPolyCond_14
open CharZeroMvPolyCond_14 in
/-- 用反证法证明该结论。 -/
theorem existsMaxTransEq : CharZeroMvPolyCond_14 := by
  intro F _ _ n w B hB
  obtain ⟨⟨i₀, k₀⟩, hmax⟩ :=
    Finite.exists_max fun x : Fin (n + 1) × Fin (n + 1) => w (B x.1 x.2)
  by_cases hz : B i₀ k₀ = 0
  · have hB0 : ∀ i k, B i k = 0 := fun i k => by
      by_contra h
      have := (hmax (i, k)).trans_eq (by simp [hz] : w (B i₀ k₀) = 0)
      exact absurd (FinitePlace.pos_iff.2 h) (not_lt.2 this)
    refine ⟨1, 1, 0, 0, detCondMatrix_2 w, detCondMatrix_2 w, ?_, fun _ _ => by simp⟩
    ext i k
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
      simp [matrixAux_251, hB0]
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
  set τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k₀
  set C := σ.toPEquiv.toMatrix * B * τ.toPEquiv.toMatrix with hCdef
  have hC : ∀ i k, C i k = B (σ i) (τ k) := fun i k => by
    simp [hCdef, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, τ]
  have hC0Aux : C 0 0 = B i₀ k₀ := by simp [hC, σ, τ]
  have hCmax : ∀ i k, w (C i k) ≤ w (C 0 0) := fun i k => by
    rw [hC, hC0Aux]; exact hmax (σ i, τ k)
  have hIsIntegralEqIsIntegralAlgebraMap : ∀ i k, w (C i k) ≤ 1 := fun i k => by rw [hC]; exact hB _ _
  have hp : C 0 0 ≠ 0 := hC0Aux ▸ hz
  have hquot : ∀ i k, w (-(C i k / C 0 0)) ≤ 1 := fun i k => by
    rw [map_neg_eq_map, map_div₀]
    exact div_le_one_of_le₀ (hCmax i k) (apply_nonneg w _)
  refine ⟨matrixAux_585 (fun i => -(C i 0 / C 0 0)) * σ.toPEquiv.toMatrix,
    τ.toPEquiv.toMatrix * matrixAux_292 (fun k => -(C 0 k / C 0 0)), C 0 0,
    Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0,
    detCond_7 w (detCondMatrix_3 w _ fun i => hquot i 0) (detCondToPEquiv w σ),
    detCond_7 w (detCondToPEquiv w τ) (detCondMatrix w _ fun k => hquot 0 k), ?_,
    fun i k => ?_⟩
  · rw [← matrixEq_752 C hp, hCdef]
    simp only [Matrix.mul_assoc]
  · rw [of_apply, sub_eq_add_neg]
    refine (FinitePlace.add_le w _ _).trans (max_le (hIsIntegralEqIsIntegralAlgebraMap _ _) ?_)
    rw [map_neg_eq_map]
    exact mulLeOne_12 w (hIsIntegralEqIsIntegralAlgebraMap _ _) (hCmax _ _)
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix
open scoped Classical
namespace ArithFixedDegreeCond_20
variable {F ι : Type} [Field F] {n : ℕ}
/-- 改写后证明和式至多为一。 -/
theorem sumLeOne_8 [NumberField F] (w : FinitePlace F) (c b : Fin n → F) (hc : ∀ r, w (c r) ≤ 1)
    (hb : ∀ r, w (b r) ≤ 1) : w (∑ r, c r * b r) ≤ 1 := by
  refine Finset.sum_induction _ (fun x => w x ≤ 1) (fun x y hx hy => ?_) (by simp) ?_
  · exact (FinitePlace.add_le w x y).trans (max_le hx hy)
  · intro r _
    rw [map_mul]
    simpa using mul_le_mul (hc r) (hb r) (by positivity) zero_le_one
/-- 整理多项式得和式恒等式。 -/
theorem submatrixEq_15 (N : Matrix ι (Fin n) F) (τ : Fin n → ι) (l : ι) (c : Fin n → F)
    (hc : ∀ k, N l k = ∑ r, c r * N (τ r) k) (a : Fin n → F) :
    (N *ᵥ a) l = ∑ r, c r * (N.submatrix τ id *ᵥ a) r := by
  simp only [mulVec, dotProduct, submatrix_apply, id, hc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
end ArithFixedDegreeCond_20
open ArithFixedDegreeCond_20 in
/-- 用外延性验证该结论。 -/
theorem injectiveMulVec_7 : ArithFixedDegreeCond_20 := by
  intro hInj localizationAux F ι _ _ _ _ n M Φ w hM hdetAux hint
  have hN : Function.Injective (Φ w * M).mulVec := by
    intro a b hab
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hab
    exact hM ((mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdetAux))) hab)
  obtain ⟨τ, hτ, hmax, hrows⟩ := localizationAux F ι w.1 n (Φ w * M) (hInj F ι n _ hN)
  refine ⟨τ, hτ, hmax, ?_⟩
  ext a
  simp only [defsAux, Finset.mem_singleton, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun r => h1 w rfl (τ r), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    intro v hvAux l
    rw [hvAux]
    obtain ⟨c, hc, hclAux⟩ := hrows l
    rw [submatrixEq_15 _ τ l c hclAux a]
    exact sumLeOne_8 w c _ hc h1
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix
/-- 逐步推得该结论。 -/
theorem hboundSubmatrix : ArithFixedDegreeCond_19 := by
  intro argumentAux_33 cardFinset_2 F ι _ _ _ _ n M Φ G w o hG hinj hdetAux hint hbound
  obtain ⟨τ, hτ, -, hsetAux⟩ := argumentAux_33 F ι n M Φ w hinj hdetAux hint
  have injectiveIndex_3 := cardFinset_2 F n ((Φ w * M).submatrix τ id) w G (hG.trans hsetAux) hτ
    (fun i k => hint (τ i) k)
  have hpos : 0 < w ((Φ w * M).submatrix τ id).det := FinitePlace.pos_iff.mpr hτ
  calc Real.exp (-o) = (Real.exp o)⁻¹ := Real.exp_neg o
    _ ≤ (w ((Φ w * M).submatrix τ id).det)⁻¹ := inv_anti₀ hpos (hbound τ)
    _ ≤ _ := injectiveIndex_3
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix NumFieldMatrixCond_7
namespace NumFieldMatrixCond_18
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}
omit [Fintype ι] in
/-- 改写后证明至多为一。 -/
theorem oneBound_76 (w : FinitePlace F) (A : Matrix ι (Fin n) F) (a : Fin n → F)
    (hA : ∀ l k, w (A l k) ≤ 1) (ha : ∀ k, w (a k) ≤ 1) (l : ι) : w ((A *ᵥ a) l) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine sumLeOne w _ _ fun k _ => ?_
  rw [map_mul]
  simpa using mul_le_mul (hA l k) (ha k) (apply_nonneg w _) zero_le_one
/-- 化简后证明乘积至多为一。 -/
theorem eval77 {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (h : ∀ k, Pi.single k 1 ∈ addSubgroupAux_7 M Φ) (w : FinitePlace F) (l : ι) (k : Fin n) :
    w ((Φ w * M) l k) ≤ 1 := by
  have hk : ∀ (w : FinitePlace F) l, w (((Φ w * M) *ᵥ Pi.single k 1) l) ≤ 1 := h k
  simpa [Matrix.mulVec_single_one] using hk w l
/-- 组合各分量定义monicCond_3。 -/
def monicCond_3 (x : F) (hx : IsIntegral ℤ x) : 𝓞 F := ⟨x, (mem_integralClosure_iff ℤ F).2 hx⟩
omit [NumberField F] in
/-- 由定义得monicCond_3恒等式。 -/
@[simp] theorem monicCondEqX (x : F) (hx : IsIntegral ℤ x) : (monicCond_3 x hx : F) = x := rfl
/-- 逐点验证addSubgroupAux_13非零。 -/
theorem addSubgroupNeZero (G : AddSubgroup (Fin n → F)) (N : ℕ) (hN : 0 < N)
    (hG : ∀ a ∈ G, ∀ k, IsIntegral ℤ ((N : F) * a k)) :
    ((addSubgroupAux_13 F n).addSubgroupOf G).index ≠ 0 := by
  let I : Ideal (𝓞 F) := Ideal.span {(N : 𝓞 F)}
  have hI : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN.ne'
  have : Finite (𝓞 F ⧸ I) := I.finiteQuotientOfFreeOfNeBot hI
  let f : G →+ (Fin n → 𝓞 F ⧸ I) :=
    { toFun := fun a k => Ideal.Quotient.mk I (monicCond_3 ((N : F) * a.1 k) (hG a.1 a.2 k))
      map_zero' := by
        funext k
        simp only [AddSubgroup.coe_zero, Pi.zero_apply, mul_zero]
        exact (Ideal.Quotient.mk I).map_zero
      map_add' := fun a b => by
        funext k
        refine (congrArg (Ideal.Quotient.mk I) ?_).trans (map_add _ _ _)
        exact RingOfIntegers.ext (by simp [mul_add]) }
  have hkerAux : f.ker ≤ (addSubgroupAux_13 F n).addSubgroupOf G := by
    intro a ha
    rw [AddSubgroup.mem_addSubgroupOf]
    intro k
    have hk := congr_fun ((AddMonoidHom.mem_ker).1 ha) k
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hk)
    have hc' : ((monicCond_3 _ (hG a.1 a.2 k) : 𝓞 F) : F) = (((N : 𝓞 F) * c : 𝓞 F) : F) :=
      congrArg _ hc
    rw [monicCondEqX] at hc'
    push_cast at hc'
    have hN' : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
    rw [mul_left_cancel₀ hN' hc']
    exact RingOfIntegers.isIntegral_coe c
  have hf : f.ker.index ≠ 0 := by
    rw [AddSubgroup.index_ker]
    exact Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩
  exact ne_zero_of_dvd_ne_zero hf (AddSubgroup.index_dvd_of_le hkerAux)
end NumFieldMatrixCond_18
open NumFieldMatrixCond_18 in
/-- 分情形证明该结论。 -/
theorem hunitHG : NumFieldMatrixCond_18 := by
  intro F ι _ _ _ _ n M Φ S T G G' hst hunit hG hG'
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_⟩
  · have ha' : ∀ k, IsIntegral ℤ (a k) := ha
    rw [← SetLike.mem_coe, hG']
    refine ⟨fun w _ l => oneBound_76 w _ a (eval77 hunit w) ?_ l,
      fun w _ k => oneBound_12 w (ha' k)⟩
    exact fun k => oneBound_12 w (ha' k)
  · rw [← SetLike.mem_coe, hG'] at ha
    rw [← SetLike.mem_coe, hG]
    intro w l
    by_cases hw : w ∈ T
    · exact ha.1 w hw l
    · exact oneBound_76 w _ a (eval77 hunit w) (ha.2 w hw) l
  · obtain ⟨N, hN, hden⟩ := aEqInlInr F ι n M Φ S hst
    refine addSubgroupNeZero G N hN fun a ha k => hden a ?_ k
    rw [← hG]
    exact ha
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix
open scoped Classical
namespace NumFieldMatrixCond_14
open NumFieldMatrixCond_7
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
/-- 由定义得属于addSubgroupAux_19。 -/
theorem iffIff_6 (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) (a : Fin n → F) :
    a ∈ addSubgroupAux_19 w B ↔ ∀ k, w ((B *ᵥ a) k) ≤ 1 := Iff.rfl
/-- 逐步推得至多为一。 -/
theorem oneBound_76 (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F)
    (hB : ∀ i k, w (B i k) ≤ 1) (a : Fin n → F) (ha : ∀ k, w (a k) ≤ 1) (r : Fin n) :
    w ((B *ᵥ a) r) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine sumLeOne w _ _ fun k _ => ?_
  rw [map_mul]
  calc w (B r k) * w (a k) ≤ 1 * 1 :=
        mul_le_mul (hB r k) (ha k) (AbsoluteValue.nonneg w.1 _) zero_le_one
    _ = 1 := one_mul 1
/-- 分情形证明该结论。 -/
theorem memCoeAddSubgroup : ArithFixedDegreeCond_24 := by
  intro hA loc62 F _ _ n B w G hG hdetAux hB
  have hRelIndex : ∀ a, a ∈ G ↔ (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1 := by
    intro a; rw [← SetLike.mem_coe, hG]; rfl
  have hI : G ⊓ addSubgroupAux_17 n w = addSubgroupAux_13 F n := by
    ext a
    simp only [AddSubgroup.mem_inf, hRelIndex]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩ k
      refine isIntegralAux_20 fun v => ?_
      by_cases hvAux : v = w
      · subst hvAux; exact h2 k
      · exact h1 v hvAux k
    · intro ha
      have ha' : ∀ v : FinitePlace F, ∀ k, v (a k) ≤ 1 := fun v k => oneBound_12 v (ha k)
      exact ⟨⟨oneBound_76 w B hB a (ha' w), fun v _ k => ha' v k⟩, ha' w⟩
  have hS : G ⊔ addSubgroupAux_17 n w = addSubgroupAux_19 w B := by
    apply le_antisymm
    · refine sup_le (fun a ha => ?_) (fun a ha => ?_)
      · exact ((hRelIndex a).mp ha).1
      · exact oneBound_76 w B hB a ha
    · intro x hx
      choose a ha1Aux ha2Aux using fun k => hA F w (x k)
      have hxa : x - a ∈ addSubgroupAux_17 n w := fun k => ha1Aux k
      have haG : a ∈ G := by
        refine (hRelIndex a).mpr ⟨fun r => ?_, fun v hvAux k => ha2Aux k v hvAux⟩
        have e : B *ᵥ a = B *ᵥ x - B *ᵥ (x - a) := by
          rw [Matrix.mulVec_sub]; abel
        rw [e, Pi.sub_apply, sub_eq_add_neg]
        exact (FinitePlace.add_le w _ _).trans (max_le ((iffIff_6 w B x).mp hx r)
          (by rw [map_neg_eq_map]; exact oneBound_76 w B hB _ hxa r))
      have : x = a + (x - a) := by abel
      rw [this]
      exact AddSubgroup.add_mem_sup haG hxa
  have hcard := loc62 F n w B hdetAux hB
  rw [← hcard, equivFinInfinitePlace]
  apply le_of_eq
  change ((addSubgroupAux_17 n w).relIndex (addSubgroupAux_19 w B) : ℝ) = ((addSubgroupAux_13 F n).relIndex G : ℝ)
  rw [← hS, AddSubgroup.relIndex_sup_right, ← hI, AddSubgroup.inf_relIndex_left]
end NumFieldMatrixCond_14
/-- 由hclosureHo推出该结论。 -/
theorem hclosureHoValuePos : NumFieldMatrixCond_14 :=
  hclosureHo injectiveMulVecInjectiveOfDetNe
    (eqZeroOrPosInjective valuePos_47 hspanExistsLinearIndependent_2 existsMaxSubmatrix (lamHmono matrixIndexEmbedding)
      (hsingleHunit aEqInlInr carrierAddMem hunitHG
        (arithmeticFixedDegree_13 isFractionRingDivSurjective_2 maximalIdealVal hunitIsUnit unfoldRelIndex
          existsMaxTransEq oneEqMatrix NumFieldMatrixCond_14.memCoeAddSubgroup hspanExistsLinearIndependent_2
          existsMaxSubmatrix injectiveMulVec_7 hboundSubmatrix)
        defsMemCoe submodSpanAux_12) finrankLogDiscr)
end Arithmetic.FixedDegree
end
end

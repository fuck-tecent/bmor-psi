import Conjectures.Goldbach.AlreadSumProduct.WittTaylorExpansion2
import Conjectures.Goldbach.AlreadSumProduct.TaylorHenselLifting2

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

/-! 通过泰勒展开逐次提升方程的解。 -/

/- P.M12710 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam.WittVectorCond_3
open APF APF.PPM.WCP MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.WittTaylorExpansion
open Arithmetic.submoduleMatrix.Core (BinGauss)
open APF.ResGeo (PFC)
section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
/-- 证明 Q ∈ smDep p dep K 1 y。 -/ theorem qMemDep_3 {x y : ℝ} (h : x ≤ y) {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K 1 x) :
    Q ∈ smDep p dep K 1 y :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 证明 (C r : psIdl K dep) ∈ smDep p dep K 1 0。 -/ theorem depMembership_5 (r : K) : (C r : psIdl K dep) ∈ smDep p dep K 1 0 :=
  depIffSupp.2 fun a ha => by
    rw [C_apply] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [idlEqP]
/-- 证明 (1 : psIdl K dep) ∈ smDep p dep K 1 0。 -/ theorem depMembership_2 : (1 : psIdl K dep) ∈ smDep p dep K 1 0 := by
  simpa using depMembership_5 (p := p) (dep := dep) (1 : K)
/-- 证明左端属于 smDep p dep K 1 (natBd p v)。 -/ theorem depMembership_6 (v : inrE dep) : (X v : psIdl K dep) ∈ smDep p dep K 1 (natBd p v) :=
  depIffSupp.2 fun a ha => by
    have e : (X v : psIdl K dep) = monomial (Finsupp.single v 1) 1 := rfl
    rw [e] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [idlEqP, Finsupp.weight_apply]
/-- 归纳得 ∏ i ∈ s, x i ^ e i 属于右端集合。 -/ theorem prodMemDep_3 {κ : Type} (s : Finset κ) (x : κ → psIdl K dep) (e : κ → ℕ) (w : κ → ℝ)
    (h : ∀ i ∈ s, x i ∈ smDep p dep K 1 (w i)) :
    ∏ i ∈ s, x i ^ e i ∈ smDep p dep K 1 (∑ i ∈ s, (e i : ℝ) * w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_2 (p := p) (dep := dep) (K := K)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulDep (powDep (h i (Finset.mem_insert_self i s)) (e i))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 证明 aeval x Q ∈ smDep p natural37 K 1 β。 -/ theorem aevalMemDep {ι' : Type} {natural37 : ι' → ℕ} (x : inrE dep → psIdl K natural37)
    (hx : ∀ v, x v ∈ smDep p natural37 K 1 (natBd p v)) {β : ℝ} {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K 1 β) :
    aeval x Q ∈ smDep p natural37 K 1 β := by
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h1 := mulDep (depMembership_5 (p := p) (dep := natural37) (Q.coeff a))
    (prodMemDep_3 a.support x (fun v => a v) (fun v => natBd p v) fun v _ => hx v)
  refine qMemDep_3 ?_ h1
  have h2 := depIffSupp.1 hQ a ha
  simpa [idlEqP, Finsupp.weight_apply, Finsupp.sum] using h2
/-- 证明左端属于 smDep p dep K 1 (P.totalDegree * w)。 -/ theorem evalMemDep {σ : Type} (P : MvPolynomial σ ℤ) (x : σ → psIdl K dep) {w : ℝ} (hw : 0 ≤ w)
    (hx : ∀ i, x i ∈ smDep p dep K 1 w) : eval₂ (Int.castRingHom _) x P ∈ smDep p dep K 1
        (P.totalDegree * w) := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : (Int.castRingHom (psIdl K dep) (P.coeff a)) = C ((P.coeff a : ℤ) : K) := by simp
  rw [hc]
  have h1 := mulDep (depMembership_5 (p := p) (dep := dep) ((P.coeff a : ℤ) : K))
    (prodMemDep_3 a.support x (fun i => a i) (fun _ => w) fun i _ => hx i)
  refine qMemDep_3 ?_ h1
  rw [zero_add, ← Finset.sum_mul]
  have h2 := le_totalDegree ha
  have h3 : (∑ i ∈ a.support, (a i : ℝ)) ≤ P.totalDegree := by
    exact_mod_cast (show (∑ i ∈ a.support, a i) ≤ P.totalDegree from h2)
  exact mul_le_mul_of_nonneg_right h3 hw
/-- 证明左端属于 smDep p dep K 1 (c + c')。 -/ theorem coeffMemDep_6 {c c' : ℝ} {f g : Polynomial (psIdl K dep)}
    (hf : ∀ k, f.coeff k ∈ smDep p dep K 1 c) (hg : ∀ k, g.coeff k ∈ smDep p dep K 1 c') :
    ∀ k, (f * g).coeff k ∈ smDep p dep K 1 (c + c') := fun k => by
  rw [Polynomial.coeff_mul]
  exact Submodule.sum_mem _ fun x _ => mulDep (hf _) (hg _)
/-- 归纳得左端属于 smDep p dep K 1 (s.card * c)。 -/ theorem coeffMemDep_4 {κ : Type} (s : Finset κ) (f : κ → Polynomial (psIdl K dep)) {c : ℝ}
    (hf : ∀ i ∈ s, ∀ k, (f i).coeff k ∈ smDep p dep K 1 c) :
    ∀ k, (∏ i ∈ s, f i).coeff k ∈ smDep p dep K 1 (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, Polynomial.coeff_one, Finset.card_empty, Nat.cast_zero, zero_mul]
    split_ifs
    · exact depMembership_2
    · exact Submodule.zero_mem _
  | insert i s hi ih =>
    intro k
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine qMemDep_3 (le_of_eq (by push_cast; ring)) (coeffMemDep_6 (hf i
        (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) k)
/-- 证明 A.det.coeff k ∈ smDep p dep K 1 (m * c)。 -/ theorem detMemDep {m : ℕ} (A : Matrix (Fin m) (Fin m) (Polynomial (psIdl K dep))) {c : ℝ}
    (hA : ∀ i j k, (A i j).coeff k ∈ smDep p dep K 1 c) : ∀ k, A.det.coeff k ∈ smDep p dep K 1 (m * c)
        := fun k => by
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have h := coeffMemDep_4 Finset.univ (fun i => A (σ i) i) (fun i _ => hA _ _) k
  rw [Finset.card_univ, Fintype.card_fin] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rwa [hs, one_smul]
  · rw [hs, Units.neg_smul, one_smul, Polynomial.coeff_neg]
    exact Submodule.neg_mem _ h
/-- 证明左端属于 smDep p dep K 1 (m * c)。 -/ theorem charpolyMemDep {m : ℕ} (M : Matrix (Fin m) (Fin m) (psIdl K dep)) {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ i j, M i j ∈ smDep p dep K 1 c) : ∀ k, M.charpoly.coeff k ∈ smDep p dep K 1 (m * c) :=
  detMemDep M.charmatrix fun i j k => by
    rw [Matrix.charmatrix_apply, Polynomial.coeff_sub, Matrix.diagonal_apply, Polynomial.coeff_C]
    refine Submodule.sub_mem _ ?_ ?_
    · split_ifs
      · rw [Polynomial.coeff_X]
        split_ifs
        · exact qMemDep_3 hc depMembership_2
        · exact Submodule.zero_mem _
      · rw [Polynomial.coeff_zero]
        exact Submodule.zero_mem _
    · split_ifs
      · exact hM i j
      · exact Submodule.zero_mem _
end Degrees
/-- 取值为 ⟨(i, 0), hn⟩。 -/ def elimInr_2 {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) : inrE fun _ : ι => n := ⟨(i, 0), hn⟩
/-- 取值为 ⟨(f u.1.1, u.1.2), u.2⟩。 -/ def elimInr_26 {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : inrE fun _ : ι => n) : inrE fun _ : ι' => n :=
  ⟨(f u.1.1, u.1.2), u.2⟩
/-- 给出 natBd p (elimInr_2 hn i) 的等价表达式。 -/ theorem elimInrEqPow {p : ℕ} {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) :
    natBd p (elimInr_2 hn i) = (p : ℝ) / (p : ℝ) ^ n := by
  simp [natBd, elimInr_2]
/-- 证明 natBd p (elimInr_26 f u) = natBd p u。 -/ theorem elimInrEq_2 {p : ℕ} {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : inrE fun _ : ι => n) :
    natBd p (elimInr_26 f u) = natBd p u := by
  simp [natBd, elimInr_26]
/-- 给出 (Polynomial.aeval m f).mulVec w 的等价表达式。 -/ theorem polynomialEqEval_6 {S : Type} [CommRing S] {d : ℕ} (m : Matrix (Fin d) (Fin d) S) (w : Fin d → S)
    (x : S)
    (h : m.mulVec w = x • w) (f : Polynomial S) : (Polynomial.aeval m f).mulVec w = f.eval x • w :=
        by
  induction f using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      Polynomial.eval_C]
  | add f g hf hg => rw [map_add, Matrix.add_mulVec, hf, hg, Polynomial.eval_add, add_smul]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← Matrix.mulVec_mulVec, h,
        Matrix.mulVec_smul, ih,
      smul_smul]
    congr 1
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring
section Points
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B)
/-- 给出 (derivationAux_2 c x P).coeff 0 的等价表达式。 -/ theorem derivationEqEval {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S] (c : γ → WittVector p S)
    (x : ι → WittVector p S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (derivationAux_2 c x P).coeff 0 =
      eval₂ (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) P := by
  have h : (WittVector.constantCoeff (p := p) (R := S)).comp (derivationAux_2 c x) =
      eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) := by
    rw [derivationAux_2, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y <;> rfl
  exact DFunLike.congr_fun h P
/-- 化简左端为 f (derivationAux_2 c x P)。 -/ theorem derivationEq_38 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x : ι
    → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : derivationAux_2 (fun g => f (c g)) (fun i => f (x i)) P = f (derivationAux_2 c x
        P) := by
  rw [derivationAux_2, derivationAux_2, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext y
    cases y <;> rfl
/-- 化简左端为 f (evalDerivation c x Θ a)。 -/ theorem polynomialHomEvalGt_2 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x :
    ι → S)
    (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalDerivation (fun g => f (c g)) (fun i => f (x i)) (f Θ) a = f (evalDerivation c x Θ a) := by
  rw [evalDerivation, evalDerivation, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (derivationEq_38 f c x)
/-- 证明条件 AevalCond_2。 -/ theorem mapZeroAevalDefGt {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → R} (h : AevalCond_2 I c) : AevalCond_2 I fun g => f (c g)
        := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _
/-- 证明条件 IsPointAux。 -/ theorem isPointGt_2 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : IsPointAux 𝓜 c T Θ v) :
    IsPointAux 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [derivationEq_38]; exact h1.map f, by rw [polynomialHomEvalGt_2, h2, map_zero],
    fun g => by rw [derivationEq_38, polynomialHomEvalGt_2, ← map_mul, h3]⟩
variable (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (PFC p))
/-- 用系数定义 depthAux_2。 -/ def depthAux_2 : MvPolynomial (γ ⊕ Fin s) ℤ →+* psIdl (PFC p) fun _ : Fin s => n :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0)) fun i => X (elimInr_2 hn
      i))
variable {p n hn c}
/-- 将左端的代入值写成右端的系数。 -/ theorem subfieldEqDerivation {S : Type} [CommRing S] [Algebra (PFC p) S] (T : Pt p (Fin s) S)
    (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    ev (PFC p) (fun _ : Fin s => n) T (depthAux_2 p n hn c P) =
      (derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T P).coeff 0 := by
  rw [derivationEqEval]
  have h : (ev (PFC p) (fun _ : Fin s => n) T).toRingHom.comp (depthAux_2 p n hn c) =
      eval₂Hom (Int.castRingHom S) (Sum.elim
        (fun g => (WittVector.map (algebraMap (PFC p) S) (c g)).coeff 0) fun i => (T i).coeff 0) :=
            by
    rw [depthAux_2, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y with
      | inl g =>
        simp only [Sum.elim_inl, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      | inr i =>
        simp only [Sum.elim_inr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact depEqCoeff T _
  exact DFunLike.congr_fun h P
/-- 证明含系数的等式。 -/ theorem depthEqWittVector {S : Type} [CommRing S] [Algebra (PFC p) S] (T : Pt p (Fin s) S)
    (Θ : WittVector p S) :
    ((𝓜.W.map (depthAux_2 p n hn c)).map (ev (PFC p) (fun _ : Fin s => n) T).toRingHom).eval
        (Θ.coeff 0) =
      (evalDerivation (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T Θ 𝓜.W).coeff 0 := by
  have h : (ev (PFC p) (fun _ : Fin s => n) T).toRingHom.comp (depthAux_2 p n hn c) =
      (WittVector.constantCoeff (p := p)).comp
        (derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T) :=
    RingHom.ext fun P => by
      rw [RingHom.comp_apply, RingHom.comp_apply, WittVector.constantCoeff_apply]
      exact subfieldEqDerivation T P
  rw [Polynomial.map_map, h, Polynomial.eval_map, evalDerivation, ← WittVector.constantCoeff_apply,
    ← Polynomial.hom_eval₂, WittVector.constantCoeff_apply]
end Points
section Universal
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n)
  (c : γ → WittVector p (PFC p))
/-- 用结构映射定义 polynomialLocalization。 -/ def polynomialLocalization : Polynomial (Localization.Away (depthAux_2 p n hn c 𝓜.dl)) :=
  (𝓜.W.map (depthAux_2 p n hn c)).map (algebraMap _ _)
/-- 证明首项系数为一。 -/ theorem monicAux_4 : (polynomialLocalization 𝓜 hn c).Monic :=
  (𝓜.monic.1.map _).map _
/-- 选取 ComapEqSubmodCond_2 等，使所列约束同时成立。 -/ theorem isPointEqAdjoinRoot {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I) (hc : AevalCond_2
    I c) :
    ∃ (ComapEqSubmodCond_2 : Pt p (Fin s) (AdjoinRoot (polynomialLocalization 𝓜 hn c)))
      (wittVectorAdjoinRoot : WittVector p (AdjoinRoot (polynomialLocalization 𝓜 hn c))) (valuationIff_5 : Pt p Φ (AdjoinRoot
               (polynomialLocalization 𝓜 hn c))),
      IsPointAux 𝓜 (fun g => WittVector.map (algebraMap (PFC p) _) (c g)) ComapEqSubmodCond_2 wittVectorAdjoinRoot valuationIff_5 ∧
      (∀ P, ev (PFC p) (fun _ : Fin s => n) ComapEqSubmodCond_2 P =
        algebraMap _ _ (algebraMap _ (Localization.Away (depthAux_2 p n hn c 𝓜.dl)) P)) ∧
      wittVectorAdjoinRoot.coeff 0 = AdjoinRoot.root _ := by
  classical
  rcases subsingleton_or_nontrivial (AdjoinRoot (polynomialLocalization 𝓜 hn c)) with hA | hA
  · have : Subsingleton (WittVector p (AdjoinRoot (polynomialLocalization 𝓜 hn c))) :=
      ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
    exact ⟨0, 0, 0, ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _
        _⟩,
      fun _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  set A := AdjoinRoot (polynomialLocalization 𝓜 hn c)
  set δ := depthAux_2 p n hn c 𝓜.dl
  have : CharP A p := charP_of_injective_algebraMap (algebraMap (PFC p) A).injective p
  let ι : (psIdl (PFC p) fun _ : Fin s => n) →+* A := (algebraMap (Localization.Away δ) A).comp
      (algebraMap _ _)
  let ComapEqSubmodCond_2 : Pt p (Fin s) A := fun i => WittVector.mk p fun j => if h : j < n then ι (X ⟨(i, j), h⟩)
      else 0
  have hTuImpl : ∀ P, ev (PFC p) (fun _ : Fin s => n) ComapEqSubmodCond_2 P =
      algebraMap _ A (algebraMap (psIdl (PFC p) fun _ : Fin s => n) (Localization.Away δ) P) := by
    have h : ev (PFC p) (fun _ : Fin s => n) ComapEqSubmodCond_2 = (IsScalarTower.toAlgHom (PFC p) (Localization.Away
        δ) A).comp
        (IsScalarTower.toAlgHom (PFC p) (psIdl (PFC p) fun _ : Fin s => n) (Localization.Away δ)) := by
      refine MvPolynomial.algHom_ext fun x => ?_
      rw [depEqCoeff]
      simp [ComapEqSubmodCond_2, ι, x.2]
      rfl
    exact fun P => DFunLike.congr_fun h P
  let cc : WittVector p A →+* A := WittVector.constantCoeff
  let c' : γ → WittVector p A := fun g => WittVector.map (algebraMap (PFC p) A) (c g)
  have hc' : AevalCond_2 I c' := mapZeroAevalDefGt (WittVector.map (algebraMap (PFC p) A)) hc
  have hc0 : AevalCond_2 I fun g => cc (c' g) := mapZeroAevalDefGt cc hc'
  set D := derivationAux_2 c' ComapEqSubmodCond_2 𝓜.dl with hD
  have hValEqOne : IsUnit (cc D) := by
    have h := subfieldEqDerivation (hn := hn) (c := c) ComapEqSubmodCond_2 𝓜.dl
    rw [hTuImpl] at h
    rw [show cc D = D.coeff 0 from rfl, ← h]
    exact (IsLocalization.Away.algebraMap_isUnit δ).map _
  let θ : WittVector p A := WittVector.teichmuller p (AdjoinRoot.root _)
  have hValuePos_26 : θ.coeff 0 = AdjoinRoot.root _ := WittVector.teichmuller_coeff_zero p _
  have hAlgebraMapMvPoly : cc (evalDerivation c' ComapEqSubmodCond_2 θ 𝓜.W) = 0 := by
    have h := depthEqWittVector 𝓜 (hn := hn) (c := c) ComapEqSubmodCond_2 θ
    have htRank : (ev (PFC p) (fun _ : Fin s => n) ComapEqSubmodCond_2).toRingHom =
        (algebraMap (Localization.Away δ) A).comp (algebraMap _ _) := RingHom.ext hTuImpl
    rw [htRank, ← Polynomial.map_map, hValuePos_26] at h
    rw [show cc (evalDerivation c' ComapEqSubmodCond_2 θ 𝓜.W) = (evalDerivation c' ComapEqSubmodCond_2 θ 𝓜.W).coeff 0 from rfl, ← h,
        Polynomial.eval_map,
      AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.eval₂_root (polynomialLocalization 𝓜 hn c)
  have hW' : IsUnit (cc (evalDerivation c' ComapEqSubmodCond_2 θ (Polynomial.derivative 𝓜.W))) := by
    obtain ⟨u, hu⟩ := hValEqOne
    have hptAux := hM A (fun g => cc (c' g)) (fun i => cc (ComapEqSubmodCond_2 i)) (cc θ)
      (fun f => evalDerivation (fun g => cc (c' g)) (fun i => cc (ComapEqSubmodCond_2 i)) (cc θ) (𝓜.el f) * ↑u⁻¹) hc0
      (by rw [derivationEq_38, ← hu]; exact u.isUnit) (by rw [polynomialHomEvalGt_2, hAlgebraMapMvPoly])
      (fun f => by rw [derivationEq_38, ← hu, mul_comm, mul_assoc, Units.inv_mul, mul_one])
    rw [← polynomialHomEvalGt_2]
    exact hptAux.1
  let g : Polynomial (WittVector p A) := 𝓜.W.map (derivationAux_2 c' ComapEqSubmodCond_2)
  obtain ⟨wittVectorAdjoinRoot, hMulLeU, hNatDegreeOnePos⟩ := PolyMonicCond_2.natDegreeAux p A 1 g θ one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      exact hAlgebraMapMvPoly)
    (by rw [Polynomial.derivative_map, Polynomial.eval_map]; exact hW')
  have hIsUnitEq : IsUnit (D.coeff 0) := hValEqOne
  obtain ⟨u, hu⟩ := hValEqOne
  have key : cc (D * WittVector.teichmuller p (↑u⁻¹ : A) - 1) = 0 := by
    rw [map_sub, map_mul, map_one]
    change cc D * (WittVector.teichmuller p (↑u⁻¹ : A)).coeff 0 - 1 = 0
    rw [WittVector.teichmuller_coeff_zero, ← hu, Units.mul_inv, sub_self]
  obtain ⟨y, hy, -⟩ := PolyMonicCond_2.natDegreeAux p A 1 (Polynomial.C D * Polynomial.X - 1)
    (WittVector.teichmuller p (↑u⁻¹ : A)) one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, WittVector.zero_coeff]
      exact key)
    (by simpa [Polynomial.derivative_mul] using hIsUnitEq)
  have hDy : D * y = 1 := by
    simpa [sub_eq_zero] using hy
  refine ⟨ComapEqSubmodCond_2, wittVectorAdjoinRoot, fun f => y * evalDerivation c' ComapEqSubmodCond_2 wittVectorAdjoinRoot (𝓜.el f),
    ⟨⟨⟨D, y, hDy, by rw [mul_comm]; exact hDy⟩, rfl⟩,
      (by rw [evalDerivation, ← Polynomial.eval_map]; exact hMulLeU),
      fun f => by rw [← mul_assoc, hDy, one_mul]⟩, hTuImpl, ?_⟩
  rw [hNatDegreeOnePos 0 one_pos, hValuePos_26]
/-- 证明左端非零。 -/ theorem normNeZero (hδ : depthAux_2 p n hn c 𝓜.dl ≠ 0)
    (ComapEqSubmodCond_2 : Pt p (Fin s) (AdjoinRoot (polynomialLocalization 𝓜 hn c)))
    (hTuImpl : ∀ P, ev (PFC p) (fun _ : Fin s => n) ComapEqSubmodCond_2 P =
      algebraMap _ _ (algebraMap _ (Localization.Away (depthAux_2 p n hn c 𝓜.dl)) P))
    (y : AdjoinRoot (polynomialLocalization 𝓜 hn c))
    (hy : ∀ (Ω : Type) [Field Ω] [Algebra (PFC p) Ω] (ψ : AdjoinRoot (polynomialLocalization 𝓜 hn c) →ₐ[PFC p]
        Ω),
      Function.Injective (ev (PFC p) (fun _ : Fin s => n) fun i => WittVector.map (ψ : _ →+* Ω) (ComapEqSubmodCond_2
          i)) →
        ψ y ≠ 0) :
    Algebra.norm (Localization.Away (depthAux_2 p n hn c 𝓜.dl)) y ≠ 0 := by
  classical
  have : IsDomain (Localization.Away (depthAux_2 p n hn c 𝓜.dl)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
  have pb := AdjoinRoot.powerBasis' (monicAux_4 𝓜 hn c)
  have : Module.Free (Localization.Away (depthAux_2 p n hn c 𝓜.dl)) (AdjoinRoot (polynomialLocalization 𝓜 hn
      c)) := Module.Free.of_basis pb.basis
  have : Module.Finite (Localization.Away (depthAux_2 p n hn c 𝓜.dl)) (AdjoinRoot (polynomialLocalization 𝓜
      hn c)) := Module.Finite.of_basis pb.basis
  let L := Localization (nonZeroDivisors (Localization.Away (depthAux_2 p n hn c 𝓜.dl)))
  let sr5 := Localization (Algebra.algebraMapSubmonoid (AdjoinRoot (polynomialLocalization 𝓜 hn c))
      (nonZeroDivisors (Localization.Away (depthAux_2 p n hn c 𝓜.dl))))
  intro hN
  have hL := Algebra.norm_localization (Localization.Away (depthAux_2 p n hn c 𝓜.dl))
      (nonZeroDivisors (Localization.Away (depthAux_2 p n hn c 𝓜.dl)))
    (Rₘ := L) (Sₘ := sr5) y
  rw [hN, map_zero] at hL
  have hnuImpl : ¬ IsUnit (algebraMap (AdjoinRoot (polynomialLocalization 𝓜 hn c)) sr5 y) := fun hu => by
    have := hu.map (Algebra.norm L)
    rw [hL] at this
    exact not_isUnit_zero this
  let yLocal := algebraMap (AdjoinRoot (polynomialLocalization 𝓜 hn c)) sr5 y
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span ({yLocal} : Set sr5))
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  let := Ideal.Quotient.field m
  let Ω := AlgebraicClosure (sr5 ⧸ m)
  let ψ : AdjoinRoot (polynomialLocalization 𝓜 hn c) →+* Ω := (algebraMap (sr5 ⧸ m) Ω).comp
      ((Ideal.Quotient.mk m).comp (algebraMap (AdjoinRoot (polynomialLocalization 𝓜 hn c)) sr5))
  have hIdeal3 : ψ y = 0 := by
    change algebraMap (sr5 ⧸ m) Ω (Ideal.Quotient.mk m (algebraMap (AdjoinRoot (polynomialLocalization 𝓜 hn
        c)) sr5 y)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.mem_span_singleton_self _)), map_zero]
  let : Algebra (PFC p) Ω := (ψ.comp (algebraMap (PFC p) (AdjoinRoot (polynomialLocalization 𝓜 hn
      c)))).toAlgebra
  let commutesRingHom : AdjoinRoot (polynomialLocalization 𝓜 hn c) →ₐ[PFC p] Ω := { ψ with commutes' := fun r => rfl }
  have htRank : ∀ P, ev (PFC p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (ComapEqSubmodCond_2 i)) P =
      ψ (algebraMap _ (AdjoinRoot (polynomialLocalization 𝓜 hn c)) (algebraMap _ (Localization.Away
          (depthAux_2 p n hn c 𝓜.dl)) P)) := fun P => by
    rw [← hTuImpl]
    exact (sfE commutesRingHom ComapEqSubmodCond_2 P).symm
  have hinj : Function.Injective (ev (PFC p) (fun _ : Fin s => n) fun i => WittVector.map ψ (ComapEqSubmodCond_2 i))
      := by
    have h1 : Function.Injective (algebraMap (psIdl (PFC p) fun _ : Fin s => n) (Localization.Away
        (depthAux_2 p n hn c 𝓜.dl))) :=
      IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
    have h2 : Function.Injective (algebraMap (Localization.Away (depthAux_2 p n hn c 𝓜.dl)) L) :=
      IsLocalization.injective _ le_rfl
    have h3 : Function.Injective ((algebraMap (sr5 ⧸ m) Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L sr5))) := RingHom.injective _
    have h4 : ∀ r, ψ (algebraMap _ (AdjoinRoot (polynomialLocalization 𝓜 hn c)) r) = ((algebraMap (sr5 ⧸ m)
        Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L sr5))) (algebraMap _ L r) := fun r => by
      simp only [ψ, RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply (Localization.Away (depthAux_2 p n hn c 𝓜.dl))
          (AdjoinRoot (polynomialLocalization 𝓜 hn c)) sr5,
        ← IsScalarTower.algebraMap_apply (Localization.Away (depthAux_2 p n hn c 𝓜.dl)) L sr5]
    intro P P' logHt11
    rw [htRank, htRank, h4, h4] at logHt11
    exact h1 (h2 (h3 logHt11))
  exact hy Ω commutesRingHom hinj hIdeal3
end Universal
end Arithmetic.V.SubIffFam.WittVectorCond_3
end
end

/- P.M76762 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.WittTaylorExpansion
open Arithmetic.V.SubIffFam.WittVectorCond_3
open Arithmetic.submoduleMatrix.Core (BinGauss)
open APF.ResGeo (PFC)
section Main
/-- 证明条件 IsAdmissible g' 𝓜 I。 -/ private theorem isAdmissibleAux_4 {g g' : ℕ} (hg : g ≤ g') {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ}
    {𝓜 : BinGauss γ s Φ Unit} {I : Ideal (MvPolynomial γ ℤ)} (h : IsAdmissible g 𝓜 I) : IsAdmissible g' 𝓜 I := by
  unfold IsAdmissible CardBddDegreeCond NatDegreeBddDegreeCond BddDegA at *
  obtain ⟨h1, h2, hb1, hb2, ⟨coeffAux_53, realAux_35⟩, hBernoulliEqBernoulli'EqZeroOfOdd, hVAddEqB⟩ := h
  have hp : 2 ^ g ≤ 2 ^ g' := Nat.pow_le_pow_right two_pos hg
  exact ⟨h1, h2, hb1.trans hg, ⟨hb2.1.trans hg, hb2.2.trans hp⟩,
    ⟨coeffAux_53.trans hg, fun k => ⟨(realAux_35 k).1.trans hg, (realAux_35 k).2.trans hp⟩⟩,
    fun f => ⟨(hBernoulliEqBernoulli'EqZeroOfOdd f).1.trans hg, fun k => ⟨((hBernoulliEqBernoulli'EqZeroOfOdd f).2 k).1.trans hg, ((hBernoulliEqBernoulli'EqZeroOfOdd f).2 k).2.trans hp⟩⟩,
    fun β => ⟨(hVAddEqB β).1.trans hg, (hVAddEqB β).2.trans hp⟩⟩
/-- 证明 (x + 2) ^ 4 ≤ G x。 -/ private theorem powBoundAux_231 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (x : ℕ) :
    (x + 2) ^ 4 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  unfold arithmeticAux
  have h4 : 4 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 10) 2)
  calc (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h4
/-- 证明 d * G (2 * g) ≤ G' g 等条件。 -/ private theorem mulLeAdd_27 {a : ℕ} {G G' : ℕ → ℕ} (hstepA : MatIsSymmCases a G G') {g d E : ℕ}
    (torsionPoints : d ≤ g) (hE : E ≤ G (2 * g)) :
    d * G (2 * g) ≤ G' g ∧ E * g + d * G (2 * g) + d * (E * g + g) ≤ G' g := by
  have hG := hstepA.1
  have hPowLeX_3 : ∀ x, x ≤ (x + 2) ^ 4 := fun x =>
    le_trans (Nat.le_add_right x 2) (Nat.le_self_pow (by norm_num) _)
  have hle : ∀ x, x ≤ G x := fun x => (hPowLeX_3 x).trans (powBoundAux_231 hG x)
  have h2g : 2 * g ≤ G g := by
    refine le_trans ?_ (powBoundAux_231 hG g)
    calc 2 * g ≤ (g + 2) * (g + 2) := by nlinarith
      _ = (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hby : G (2 * g) ≤ G (G g) := hG.1 h2g
  have hgy : g ≤ G (G g) := (hle g).trans (hle _)
  have hF : G (G (G g)) ≤ G' g := by
    have hmono : Monotone fun k => G^[k] g := monotone_nat_of_le_succ fun k => by
      simp only [Function.iterate_succ_apply']
      exact hle _
    have h3 : G^[3] g = G (G (G g)) := rfl
    rw [← h3]
    exact (hmono (by norm_num : 3 ≤ 9)).trans (hstepA.2 g)
  generalize G (G g) = y at hby hgy hF
  generalize G (2 * g) = b at hby hE ⊢
  have hy4Aux : y * y + y * y + y * (y * y + y) ≤ (y + 2) ^ 4 := by
    have : (y + 2) ^ 4 = y * y * y * y + 8 * (y * y * y) + 24 * (y * y) + 32 * y + 16 := by ring
    rw [this]
    nlinarith [Nat.zero_le (y * y * y * y)]
  have polynomialEval_19 := powBoundAux_231 hG y
  have h1 : E * g ≤ y * y := Nat.mul_le_mul (hE.trans hby) hgy
  have h2 : d * b ≤ y * y := Nat.mul_le_mul (torsionPoints.trans hgy) hby
  have h3 : d * (E * g + g) ≤ y * (y * y + y) :=
    Nat.mul_le_mul (torsionPoints.trans hgy) (Nat.add_le_add h1 hgy)
  constructor <;> omega
/-- 证明条件 WittVectorCond_3。 -/ theorem hstepIsAdmissible : WittVectorCond_3 := by
  intro a G G' hstepA hJC γ Φ _ _ s 𝓜 I n g hV hn hna p _ c hc P hP hgen
  classical
  have hV2 : IsAdmissible (2 * g) 𝓜 I := isAdmissibleAux_4 (by omega) hV
  obtain ⟨hM, hAdjoinRoot_9, hB⟩ := hV
  unfold CardBddDegreeCond NatDegreeBddDegreeCond BddDegA at hB
  obtain ⟨E, hE, hJA⟩ := hJC γ Φ s 𝓜 I n (2 * g) hV2 hn hna
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 0 < m + 1 := Nat.succ_pos m
  set d := 𝓜.W.natDegree with hd
  have torsionPoints : d ≤ g := hB.2.2.1.1
  have hdl : 𝓜.dl.totalDegree ≤ g := hB.2.1.1
  obtain ⟨hMulEqEqSqrt, hPb⟩ := mulLeAdd_27 hstepA torsionPoints hE
  set b := G (2 * g) with hb
  set w : ℝ := (p : ℝ) / (p : ℝ) ^ (m + 1) with hw
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := by
    rw [hw, div_le_one (by positivity)]
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ (m + 1) := pow_le_pow_right₀ hp1 (by omega)
  have hX : ∀ {ι : Type} (i : ι),
      (X (WittVectorCond_3.elimInr_2 hm1 i) : psIdl (PFC p) fun _ : ι => m + 1) ∈ smDep p _ _ 1 w :=
    fun i => by
      rw [hw, ← elimInrEqPow (p := p) hm1 i]
      exact depMembership_6 _
  obtain ⟨a₁, a₂, b₁, e₁, hK⟩ := hAdjoinRoot_9
  set subfieldAux_132 : psIdl (PFC p) (fun _ : Φ => m + 1) :=
    X (WittVectorCond_3.elimInr_2 hm1 a₁) - X (WittVectorCond_3.elimInr_2 hm1 a₂) with hLeMulOfOneLeLeftEq
  have hDifferentiableAtEqDifferentiable : subfieldAux_132 ∈ smDep p _ _ 1 w := Submodule.sub_mem _ (hX a₁) (hX a₂)
  have hQ : ∀ i : Fin d,
      P * subfieldAux_132 ^ (i : ℕ) ∈ smDep p (fun _ : Φ => m + 1) (PFC p) 1 ((2 * g : ℕ) : ℝ) := fun i => by
    refine qMemDep_3 ?_ (mulDep hP (powDep hDifferentiableAtEqDifferentiable i))
    have hi : ((i : ℕ) : ℝ) ≤ g := by exact_mod_cast (i.2.le.trans torsionPoints)
    have : ((i : ℕ) : ℝ) * w ≤ g := (mul_le_of_le_one_right (by positivity) hw1).trans hi
    push_cast
    linarith
  choose M hMdImpl hMatrixDistinct using fun i : Fin d => hJA p c hc (P * subfieldAux_132 ^ (i : ℕ)) (hQ i)
  simp only [Nat.add_sub_cancel] at hMatrixDistinct
  obtain ⟨subalgebraAux_6, hMulEqOne_2⟩ : ∃ subalgebraAux_6 : Matrix (Fin d) (Fin d) (psIdl (PFC p) fun _ : Fin s => m + 1),
      ∀ i j, M i j = subalgebraAux_6 i j :=
    ⟨Matrix.of M, fun _ _ => rfl⟩
  simp only [hMulEqOne_2] at hMdImpl hMatrixDistinct
  let pull : (psIdl (PFC p) fun _ : Fin s => m + 1) →ₐ[PFC p] psIdl (PFC p) fun _ : Φ => m + 1 :=
    aeval fun u => X (elimInr_26 (𝓜.fr 𝓜.root) u)
  have hnAux : ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] (T : Pt p (Fin s) S)
      (Θ : WittVector p S) (v : Pt p Φ S), IsPointWittVectorCond 𝓜 p c T Θ v →
      (∀ Q, ev (PFC p) _ v (pull Q) = ev (PFC p) _ T Q) ∧ ev (PFC p) _ v subfieldAux_132 = Θ.coeff 0 := by
    intro S _ _ T Θ v hptAux
    have hsatAux : AevalCond_2 I fun g => WittVector.map (algebraMap (PFC p) S) (c g) :=
      mapZeroAevalDefGt (WittVector.map (algebraMap (PFC p) S)) hc
    have hH := hM (WittVector p S) _ T Θ v hsatAux hptAux.1 hptAux.2.1 hptAux.2.2
    have hK' := hK (WittVector p S) _ T Θ v hsatAux hptAux.1 hptAux.2.1 hptAux.2.2
    refine ⟨fun Q => ?_, ?_⟩
    · have h : (ev (PFC p) (fun _ : Φ => m + 1) v).comp pull = ev (PFC p) _ T :=
        MvPolynomial.algHom_ext fun u => by
          simp only [AlgHom.comp_apply, pull, aeval_X]
          rw [depEqCoeff, depEqCoeff]
          exact congrArg (fun z => WittVector.coeff z u.1.2) (hH.2.2.1 u.1.1)
      exact DFunLike.congr_fun h Q
    · rw [hLeMulOfOneLeLeftEq, map_sub, depEqCoeff, depEqCoeff, ← hK'.1, ← WittVector.constantCoeff_apply, map_sub]
      rfl
  set δ := depthAux_2 p (m + 1) hm1 c 𝓜.dl with hδ
  have hSubfieldWittVector : ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] (T : Pt p (Fin s) S) (Θ : WittVector p S)
      (v : Pt p Φ S), IsPointWittVectorCond 𝓜 p c T Θ v → IsUnit (ev (PFC p) _ T δ) := fun S _ _ T Θ v hptAux => by
    rw [hδ, subfieldEqDerivation]
    exact hptAux.1.map (WittVector.constantCoeff (p := p) (R := S))
  by_cases hValueNonneg : δ = 0
  · refine ⟨1, qMemDep_3 (by positivity) depMembership_2, 0, Submodule.zero_mem _, one_ne_zero, ?_⟩
    intro S _ _ T Θ v hptAux
    have hu := hSubfieldWittVector S T Θ v hptAux
    rw [hValueNonneg, map_zero] at hu
    have : Subsingleton S := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 hu)
    exact Subsingleton.elim _ _
  set χ := subalgebraAux_6.charpoly with hχ
  have hHasFDerivAtEqDifferentiableAt : ∀ k, χ.coeff k ∈ smDep p _ _ 1 ((d : ℝ) * b) :=
    charpolyMemDep subalgebraAux_6 (Nat.cast_nonneg _) fun i j => hMdImpl i j
  have hMulEqLeMulOfOneLeRight : δ ∈ smDep p _ _ 1 ((g : ℝ) * w) := by
    have hEvalEq_3 : δ = eval₂ (Int.castRingHom _)
        (Sum.elim (fun g => C ((c g).coeff 0)) fun i => X (WittVectorCond_3.elimInr_2 hm1 i)) 𝓜.dl := rfl
    have h := evalMemDep (p := p) 𝓜.dl
      (Sum.elim (fun g => C ((c g).coeff 0)) fun i => X (WittVectorCond_3.elimInr_2 hm1 i)) hw0 fun i => by
        cases i with
        | inl g => exact qMemDep_3 hw0 (depMembership_5 _)
        | inr i => exact hX i
    rw [hEvalEq_3]
    exact qMemDep_3 (mul_le_mul_of_nonneg_right (by exact_mod_cast hdl) hw0) h
  have hpd : ∀ {x : ℝ} {Q : psIdl (PFC p) fun _ : Fin s => m + 1}, Q ∈ smDep p _ _ 1 x →
      pull Q ∈ smDep p (fun _ : Φ => m + 1) (PFC p) 1 x := fun hQ =>
    aevalMemDep _ (fun u => by rw [← elimInrEq_2 (𝓜.fr 𝓜.root) u]; exact depMembership_6 _) hQ
  set Dt := pull δ ^ (E * p ^ m) with hDt
  have hSubmodDepEqBy_6 : Dt ∈ smDep p _ _ 1 ((E : ℝ) * g) := by
    refine qMemDep_3 (le_of_eq ?_) (powDep (hpd hMulEqLeMulOfOneLeRight) (E * p ^ m))
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    rw [hw]
    field_simp
    push_cast
    ring
  set P' := -(Dt * ∑ k ∈ Finset.range d, pull (χ.coeff (k + 1)) * (Dt * P) ^ k) with hP'
  have hCoeffEqInvMulCancel : P' ∈ smDep p _ _ 1 ((E : ℝ) * g + ((d : ℝ) * b + d * (E * g + g))) := by
    refine Submodule.neg_mem _ (mulDep hSubmodDepEqBy_6 (Submodule.sum_mem _ fun k hk => ?_))
    have hk : (k : ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.1 hk).le
    refine qMemDep_3 ?_ (mulDep (hpd (hHasFDerivAtEqDifferentiableAt (k + 1))) (powDep (mulDep hSubmodDepEqBy_6 hP) k))
    have : (0 : ℝ) ≤ E * g + g := by positivity
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hk this)
  refine ⟨χ.coeff 0, qMemDep_3 (by exact_mod_cast hMulEqEqSqrt) (hHasFDerivAtEqDifferentiableAt 0), P',
    qMemDep_3 (by exact_mod_cast (le_of_eq_of_le (by ring) hPb)) hCoeffEqInvMulCancel, ?_, ?_⟩
  · have hdetAux : subalgebraAux_6.det ≠ 0 := by
      obtain ⟨ComapEqSubmodCond_2, wittVectorAdjoinRoot, valuationIff_5, hValIff_10, hTuImpl, hMulLeU⟩ := isPointEqAdjoinRoot 𝓜 hm1 c hM hc
      have : IsDomain (Localization.Away δ) :=
        IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hValueNonneg)
      have hpu := hnAux _ ComapEqSubmodCond_2 wittVectorAdjoinRoot valuationIff_5 hValIff_10
      have mulLeAdd : ∀ i : Fin d, ((derivationAux_2 (fun g => WittVector.map
          (algebraMap (PFC p) (AdjoinRoot (polynomialLocalization 𝓜 hm1 c))) (c g)) ComapEqSubmodCond_2 𝓜.dl).coeff 0 ^
            (E * p ^ m) *
            ev (PFC p) _ valuationIff_5 P) * AdjoinRoot.root _ ^ (i : ℕ) =
          ∑ j : Fin d, algebraMap (Localization.Away δ) _ (algebraMap _ _ (subalgebraAux_6 i j)) *
            AdjoinRoot.root _ ^ (j : ℕ) := fun i => by
        have h := hMatrixDistinct i _ ComapEqSubmodCond_2 wittVectorAdjoinRoot valuationIff_5 hValIff_10
        rw [map_mul, map_pow, hpu.2, hMulLeU] at h
        simp only [hTuImpl] at h
        rw [mul_assoc]
        exact h
      generalize hyuAux : ((derivationAux_2 (fun g => WittVector.map
          (algebraMap (PFC p) (AdjoinRoot (polynomialLocalization 𝓜 hm1 c))) (c g)) ComapEqSubmodCond_2 𝓜.dl).coeff 0 ^
            (E * p ^ m) *
            ev (PFC p) _ valuationIff_5 P) = hLogBound_4 at mulLeAdd
      have hmonAux := monicAux_4 𝓜 hm1 c
      have hdim : (AdjoinRoot.powerBasis' hmonAux).dim = d := by
        rw [AdjoinRoot.powerBasis'_dim, polynomialLocalization, (𝓜.monic.1.map _).natDegree_map,
          𝓜.monic.1.natDegree_map]
      let bs := (AdjoinRoot.powerBasis' hmonAux).basis.reindex (finCongr hdim)
      have hbs : ∀ k : Fin d, bs k = AdjoinRoot.root _ ^ (k : ℕ) := fun k => by
        simp [bs, Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
      have hmat : Algebra.leftMulMatrix bs hLogBound_4 =
          (subalgebraAux_6.map (algebraMap _ (Localization.Away δ))).transpose := by
        ext k j
        rw [Algebra.leftMulMatrix_eq_repr_mul, hbs j, mulLeAdd j]
        have : ∑ l : Fin d, algebraMap (Localization.Away δ) (AdjoinRoot (polynomialLocalization 𝓜 hm1 c))
              (algebraMap _ _ (subalgebraAux_6 j l)) * AdjoinRoot.root _ ^ (l : ℕ) =
            ∑ l, (algebraMap _ (Localization.Away δ) (subalgebraAux_6 j l)) • bs l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hbs l, Algebra.smul_def]
        rw [this, Module.Basis.repr_sum_self]
        rfl
      have hnorm :
          Algebra.norm (Localization.Away δ) hLogBound_4 = algebraMap _ (Localization.Away δ) subalgebraAux_6.det := by
        rw [Algebra.norm_eq_matrix_det bs, hmat, Matrix.det_transpose, RingHom.map_det]
        rfl
      have hNeA := normNeZero 𝓜 hm1 c hValueNonneg ComapEqSubmodCond_2 hTuImpl hLogBound_4 fun Ω _ _ ψ hinj => by
        have hmapAux := isPointGt_2 𝓜 (WittVector.map (ψ : _ →+* Ω)) hValIff_10
        have hc' : (fun g => WittVector.map (ψ : _ →+* Ω)
            (WittVector.map (algebraMap (PFC p) (AdjoinRoot (polynomialLocalization 𝓜 hm1 c))) (c g))) =
            fun g => WittVector.map (algebraMap (PFC p) Ω) (c g) := by
          funext g
          ext j
          simp only [WittVector.map_coeff, RingHom.coe_coe, AlgHom.commutes]
        rw [hc'] at hmapAux
        have hP0 := hgen Ω _ _ _ hmapAux hinj
        have h1 : ψ (ev (PFC p) _ ComapEqSubmodCond_2 δ) =
            ev (PFC p) _ (fun i => WittVector.map (ψ : _ →+* Ω) (ComapEqSubmodCond_2 i)) δ :=
          sfE ψ ComapEqSubmodCond_2 δ
        rw [hδ, subfieldEqDerivation, subfieldEqDerivation] at h1
        rw [← hyuAux, map_mul, map_pow, h1, sfE]
        have hu := hmapAux.1.map (WittVector.constantCoeff (p := p) (R := Ω))
        exact mul_ne_zero (pow_ne_zero _ hu.ne_zero) hP0
      intro h0
      apply hNeA
      rw [hnorm, h0, map_zero]
    intro h0
    apply hdetAux
    rw [Matrix.det_eq_sign_charpoly_coeff, ← hχ, h0, mul_zero]
  · intro S _ _ T Θ v hptAux
    obtain ⟨hpullImpl, algebraMapAux_168⟩ := hnAux S T Θ v hptAux
    have hPeriodPairEq_4 : ev (PFC p) _ v Dt =
        (derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) := by
      rw [hDt, map_pow, hpullImpl, hδ, subfieldEqDerivation]
    have mulLeAdd : ∀ i : Fin d, ∑ j, ev (PFC p) _ T (subalgebraAux_6 i j) * Θ.coeff 0 ^ (j : ℕ) =
        ((derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) *
          ev (PFC p) _ v P) * Θ.coeff 0 ^ (i : ℕ) := fun i => by
      rw [← hMatrixDistinct i S T Θ v hptAux, map_mul, map_pow, algebraMapAux_168]
      ring
    generalize (derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T 𝓜.dl).coeff 0 ^
        (E * p ^ m) = D
      at mulLeAdd hPeriodPairEq_4
    rcases Nat.eq_zero_or_pos d with hd0Aux | hDPos
    · have hW1Impl : 𝓜.W = 1 := (Polynomial.Monic.natDegree_eq_zero 𝓜.monic.1).1 hd0Aux
      have h1 := congrArg (fun z : WittVector p S => z.coeff 0) hptAux.2.1
      simp only [hW1Impl, evalDerivation, Polynomial.eval₂_one, WittVector.one_coeff_zero,
        WittVector.zero_coeff] at h1
      have : Subsingleton S := subsingleton_of_zero_eq_one h1.symm
      exact Subsingleton.elim _ _
    set w' : Fin d → S := fun j => Θ.coeff 0 ^ (j : ℕ) with hw'
    have periodPair : (subalgebraAux_6.map (ev (PFC p) (fun _ : Fin s => m + 1) T).toRingHom).mulVec w' =
        (D * ev (PFC p) _ v P) • w' := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hw']
      exact mulLeAdd i
    have hCLeH_2 := polynomialEqEval_6 _ w' _ periodPair
      (subalgebraAux_6.map (ev (PFC p) (fun _ : Fin s => m + 1) T).toRingHom).charpoly
    rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec, Matrix.charpoly_map] at hCLeH_2
    have h0 := congrFun hCLeH_2 ⟨0, hDPos⟩
    have hlt : (χ.map (ev (PFC p) (fun _ : Fin s => m + 1) T).toRingHom).natDegree < d + 1 :=
      lt_of_le_of_lt Polynomial.natDegree_map_le
        (by rw [hχ, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)
    rw [← hχ] at h0
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, hw', pow_zero, mul_one] at h0
    rw [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ'] at h0
    simp only [Polynomial.coeff_map, pow_zero, mul_one, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at h0
    have hs : ∑ k ∈ Finset.range d,
        ev (PFC p) _ T (χ.coeff (k + 1)) * (D * ev (PFC p) _ v P) ^ (k + 1) =
        (D * ev (PFC p) _ v P) *
          ∑ k ∈ Finset.range d, ev (PFC p) _ T (χ.coeff (k + 1)) * (D * ev (PFC p) _ v P) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hP']
    simp only [map_neg, map_mul, map_sum, map_pow, hpullImpl, hPeriodPairEq_4]
    linear_combination (-1 : S) * h0 - hs
end Main
end Arithmetic.V.SubIffFam
end
end

/- P.M86314 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.WittTaylorExpansion
open Arithmetic.V.WittTaylorExpansion.ModelIdealCond_3 Arithmetic.V.WittTaylorExpansion.FiltrationWeightTheory
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open APF.ResGeo (PFC)
section Classes
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ)
/-- 化简左端为 φ (wittVector_13 v u μ)。 -/ private theorem unitsEq_4 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (v : Φ → R) (u : η → Rˣ)
    (μ : Φ × (η → ℤ)) :
    wittVector_13 (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) μ = φ (wittVector_13 v u μ) := by
  simp only [wittVector_13, map_mul]
  congr 1
  have h := Units.coe_map (φ : R →* R') (∏ j, u j ^ μ.2 j)
  rw [MonoidHom.coe_coe] at h
  rw [← h, map_prod]
  simp only [map_zpow]
/-- 给出 wittVector_13 (v * w) u μ 的等价表达式。 -/ private theorem mulEq_486 {R : Type} [CommRing R] (v w : Φ → R) (u : η → Rˣ) (μ : Φ × (η → ℤ)) :
    wittVector_13 (v * w) u μ = wittVector_13 v u μ * wittVector_13 w 1 μ := by
  simp only [wittVector_13, Pi.mul_apply, Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one, mul_one]
  ring
/-- 化简左端为 φ (𝒞.mvPolyAux_81 b D v u f)。 -/ private theorem mvPolyEq_138 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ) (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) :
    𝒞.mvPolyAux_81 b D (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f = φ (𝒞.mvPolyAux_81 b D v u f) := by
  simp only [WittVectorData.mvPolyAux_81, WittVectorData.mvP4, unitsEq_4, map_mul, map_pow]
/-- 给出 𝒞.mvPolyAux_81 b D (v * w) u f 的等价表达式。 -/ private theorem mvPolyEq_180 {R : Type} [CommRing R] (b D : ℕ) (v w : Φ → R) (u : η → Rˣ) (f : ψ × Φ) :
    𝒞.mvPolyAux_81 b D (v * w) u f = 𝒞.mvPolyAux_81 b D v u f * 𝒞.mvPolyAux_81 b D w 1 f := by
  simp only [WittVectorData.mvPolyAux_81, WittVectorData.mvP4, mulEq_486, Pi.mul_apply]
  ring
/-- 给出 𝒞.mvPolyAux_81 b (D + D') v u f 的等价表达式。 -/ private theorem mvPolyEq_86 {R : Type} [CommRing R] (b D D' : ℕ) (v : Φ → R) (u : η → Rˣ) (f : ψ × Φ) :
    𝒞.mvPolyAux_81 b (D + D') v u f = 𝒞.mvPolyAux_81 b D v u f * v f.2 ^ D' := by
  simp only [WittVectorData.mvPolyAux_81, pow_add]
  ring
/-- 化简左端为 φ (𝒞.elimEvalEq inv v u f i)。 -/ private theorem unitsEq_6 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ) (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    𝒞.elimEvalEq inv (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f i =
      φ (𝒞.elimEvalEq inv v u f i) := by
  rcases i with i | (_ | g)
  · simp only [WittVectorData.elimEvalEq, Sum.elim_inl, WittVectorData.evalE2]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, unitsEq_4]
  · simp [WittVectorData.elimEvalEq]
  · simp [WittVectorData.elimEvalEq]
/-- 给出 𝒞.elimEvalEq inv (v * w) u f i 的等价表达式。 -/ private theorem mulEq_479 {R : Type} [CommRing R] (inv : Φ → Φ) (v w : Φ → R) (u : η → Rˣ) (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    𝒞.elimEvalEq inv (v * w) u f i = 𝒞.elimEvalEq inv v u f i * 𝒞.elimEvalEq inv w 1 f i := by
  rcases i with i | (_ | g)
  · simp only [WittVectorData.elimEvalEq, Sum.elim_inl, WittVectorData.evalE2]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, mulEq_486]
  · simp only [WittVectorData.elimEvalEq, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring
  · simp only [WittVectorData.elimEvalEq, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring
/-- 证明维特分量所需的滤过条件。 -/ private theorem elimInlEvalEq {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : WVD.MulSubgroups S} {m : ℕ}
    (inv : Φ → Φ) {w : Φ → WittVector p S} (hw : ∀ g, WVD.AnalyticAtH Ψ 0 m (w g)) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    WVD.AnalyticAtH Ψ 0 m (𝒞.elimEvalEq inv w 1 f i) := by
  rcases i with i | (_ | g)
  · simp only [WittVectorData.elimEvalEq, Sum.elim_inl, WittVectorData.evalE2]
    cases 𝒞.z f.1 i with
    | none => exact fun j _ => by simp only [Option.elim, WittVector.zero_coeff]; exact zero_mem _
    | some μ =>
      simpa [wittVector_13] using hw μ.1
  · simpa [WittVectorData.elimEvalEq] using hw (inv f.2)
  · simpa [WittVectorData.elimEvalEq] using (hw g).mul (hw (inv f.2))
/-- 证明维特分量所需的滤过条件。 -/ private theorem mvPolyAux_411 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : WVD.MulSubgroups S} {m : ℕ}
    {w : Φ → WittVector p S} (hw : ∀ g, WVD.AnalyticAtH Ψ 0 m (w g)) (b D : ℕ) (f : ψ × Φ) :
    WVD.AnalyticAtH Ψ 0 m (𝒞.mvPolyAux_81 b D w 1 f) := by
  simp only [WittVectorData.mvPolyAux_81, WittVectorData.mvP4, wittVector_13, Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one,
    mul_one]
  exact (((hw _).pow b).mul ((hw _).pow D)).ofeqA (by ring)
end Classes
/-- 由 psIdl 构造 SubfieldCarrier_4。 -/ private abbrev SubfieldCarrier_4 (p : ℕ) [Fact p.Prime] (Φ : Type) (s n : ℕ) : Type :=
  psIdl (psIdl (PFC p) fun _ : Φ => n) fun _ : Fin s => n
/-- 由 psIdl 构造 SubfieldCarrier_3。 -/ private abbrev SubfieldCarrier_3 (p : ℕ) [Fact p.Prime] (Φ ι : Type) (s n : ℕ) : Type :=
  psIdl (psIdl (psIdl (PFC p) fun _ : Φ => n) fun _ : ι => n) fun _ : Fin s => n
section Universal
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n : ℕ}
/-- 用维特向量定义 subfieldCarrier_8。 -/ private def subfieldCarrier_8 (ι : Type) (ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)) :
    Pt p Φ (SubfieldCarrier_3 p Φ ι s n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)
variable (p Φ s n) in
/-- 用多项式取值定义 subfieldCarrier_7。 -/ private def subfieldCarrier_7 (ι : Type) : Pt p ι (SubfieldCarrier_3 p Φ ι s n) :=
  Pt.map C (aevalId p (fun _ : ι => n) (psIdl (PFC p) fun _ : Φ => n))
/-- 证明维特分量所需的滤过条件。 -/ private theorem subfieldSubfieldCarrier (hn : 0 < n) {N : ℝ} {ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ smDep p _ (PFC p) 1 (N * idlEqP p 1 J)) (f : Φ) :
    WVD.AnalyticAtH (addSubgroupLeRfl (K := PFC p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 0 (n - 1) (subfieldCarrier_8 ι ρ f) :=
  WVD.AnalyticAtH.ackMem.add fun j hj => by
    rw [WittVector.map_coeff, zero_mul]
    exact mvPolyMemAddSubgroup (hρ f j (by omega))
/-- 证明维特分量所需的滤过条件。 -/ private theorem subfieldSubfieldCarrier_2 (hn : 0 < n) (N : ℝ) (i : ι) :
    WVD.AnalyticAtH (addSubgroupLeRfl (K := PFC p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n - 1) (subfieldCarrier_7 p Φ s n ι i) :=
  fun j hj => by
    rw [subfieldCarrier_7, Pt.map, WittVector.map_coeff, DepVec.aevalIdL (by omega : j < n), one_mul]
    exact addSubgroupMembership_5 _
/-- 证明 ev (PFC p) _ z R 属于右端集合。 -/ private theorem subfieldSubmodDep (hn : 0 < n) (N : ℝ)
    {z : Pt p ι (SubfieldCarrier_3 p Φ ι s n)}
    (hz : ∀ i, WVD.AnalyticAtH (addSubgroupLeRfl (K := PFC p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n - 1) (z i))
    {k : ℕ} {R : psIdl (PFC p) fun _ : ι => n} (hR : R ∈ smDep p _ (PFC p) 1 k) :
    ev (PFC p) _ z R ∈
      (addSubgroupLeRfl (K := PFC p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N).F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  refine WVD.MulSubgroups.mvPLeSupp _ monotoneAux_15 algebraMapMembership_8 (fun v => (p : ℤ) ^ v.1.2) _ _ R (fun v _ => ?_)
    fun a ha => ?_
  · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
    rw [one_mul] at this
    exact this
  · have := (finsuppIff p hn a k).1 (depIffSupp.1 hR a ha)
    change FiltrationWeightTheory.depAux_2 p a ≤ _
    exact_mod_cast this
variable (p Φ n) in
/-- 取值为 aevalTower (AlgHom.id (PFC p) _) X。 -/ private def subfieldAux_52 : (psIdl (psIdl (PFC p) fun _ : Φ => n) fun _ : Φ => n) →ₐ[PFC p] psIdl (PFC p) fun _ : Φ => n :=
  aevalTower (AlgHom.id (PFC p) _) X
/-- 给出 subfieldAux_52 p Φ n (monomial a r) 的等价表达式。 -/ private theorem subfieldEqMonom (a : ProjH fun _ : Φ => n) (r : psIdl (PFC p) fun _ : Φ => n) :
    subfieldAux_52 p Φ n (monomial a r) = r * monomial a 1 := by
  change eval₂ (AlgHom.id (PFC p) (psIdl (PFC p) fun _ : Φ => n)).toRingHom X (monomial a r) = _
  rw [eval₂_monomial, monomial_eq, C_1, one_mul]
  rfl
/-- 证明左端属于 smDep p _ (PFC p) 1 (c + k)。 -/ private theorem subfieldMemSubmodDep_9 (hn : 0 < n) {c : ℝ} {k : ℕ} (H : psIdl (psIdl (PFC p) fun _ : Φ => n) fun _ : Φ => n)
    (hH : ∀ a, H.coeff a ∈ smDep p _ (PFC p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < FiltrationWeightTheory.depAux_2 p a → H.coeff a = 0)) :
    subfieldAux_52 p Φ n H ∈ smDep p _ (PFC p) 1 (c + k) := by
  classical
  rw [H.as_sum, map_sum]
  refine sum_mem fun a ha => ?_
  have hk : idlEqP p 1 a ≤ k := by
    rw [finsuppIff p hn]
    by_contra h'
    exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
  have h1 : (monomial a 1 : psIdl (PFC p) fun _ : Φ => n) ∈ smDep p _ (PFC p) 1 k := by
    rw [depIffSupp]
    intro b hb
    simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
    rw [hb]
    exact hk
  rw [subfieldEqMonom]
  exact mulDep (hH a).1 h1
variable (p s n) in
/-- 用系数定义 coeffImpl。 -/ private def coeffImpl (ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)) (J : ProjH fun _ : Fin s => n)
    (P : psIdl (PFC p) fun _ : Φ => n) : psIdl (PFC p) fun _ : Φ => n :=
  subfieldAux_52 p Φ n ((ev (PFC p) _ (subfieldCarrier_7 p Φ s n Φ * subfieldCarrier_8 Φ ρ) P).coeff J)
/-- 证明 coeffImpl p s n ρ J P 属于右端集合。 -/ private theorem coeffMemMvPoly (hn : 0 < n) {N : ℕ} {ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ smDep p _ (PFC p) 1 (N * idlEqP p 1 J)) {t : ℕ}
    (J : ProjH fun _ : Fin s => n) (hJA : idlEqP p 1 J ≤ t) {k : ℕ} {P : psIdl (PFC p) fun _ : Φ => n}
    (hP : P ∈ smDep p _ (PFC p) 1 k) : coeffImpl p s n ρ J P ∈ smDep p _ (PFC p) 1 (((N * t : ℕ) : ℝ) + k) := by
  have hW := subfieldSubmodDep hn (N : ℝ)
    (fun f => ((subfieldSubfieldCarrier_2 (s := s) hn (N : ℝ) f).mul (subfieldSubfieldCarrier (ι := Φ) hn hρ f)).ofeqA (by ring)) hP
  refine subfieldMemSubmodDep_9 hn _ fun a => ⟨?_, (hW J a).2⟩
  exact depIffSupp.2 fun b hb => ((depIffSupp.1 (hW J a).1) b hb).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left hJA (Nat.cast_nonneg N))
variable (p s n) in
/-- 用系数定义 subfieldCarrier_6。 -/ private def subfieldCarrier_6 {η ψ ζ : Type} [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ)
    (ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)) (f : ψ × Φ)
    (R : psIdl (PFC p) fun _ : ζ ⊕ Option Φ => n) :
    SubfieldCarrier_3 p Φ (ζ ⊕ Option Φ) s n :=
  (𝒞.mvPolyAux_81 b E (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) *
    ev (PFC p) _ (subfieldCarrier_7 p Φ s n (ζ ⊕ Option Φ) * 𝒞.elimEvalEq inv (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f) R
/-- 证明给定的归属条件。 -/ private theorem subfieldCarrierMembership (hn : 0 < n) {N : ℝ} {ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ smDep p _ (PFC p) 1 (N * idlEqP p 1 J)) {η ψ ζ : Type}
    [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ) (f : ψ × Φ) {k : ℕ}
    {R : psIdl (PFC p) fun _ : ζ ⊕ Option Φ => n} (hR : R ∈ smDep p _ (PFC p) 1 k) :
    subfieldCarrier_6 p s n 𝒞 inv b E ρ f R ∈
      (addSubgroupLeRfl (K := PFC p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n N).F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := addSubgroupLeRfl (K := PFC p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n N
  have hw : ∀ g, WVD.AnalyticAtH Ψ 0 (n - 1) (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ g) := subfieldSubfieldCarrier hn hρ
  have hEq34 : (𝒞.mvPolyAux_81 b E (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    powMembership_3 Ψ (by simpa using mvPolyAux_411 𝒞 hw b E f 0 (Nat.zero_le _)) _
  have htRank := subfieldSubmodDep hn N (z := subfieldCarrier_7 p Φ s n (ζ ⊕ Option Φ) *
    𝒞.elimEvalEq inv (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f)
    (fun i => ((subfieldSubfieldCarrier_2 hn N i).mul (elimInlEvalEq 𝒞 inv hw f i)).ofeqA (by ring)) hR
  unfold subfieldCarrier_6
  simpa only [zero_add] using Ψ.mul hEq34 htRank
end Universal
section Trunc
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n t : ℕ} {S : Type} [CommRing S] [Algebra (PFC p) S]
variable (n) in
/-- 用系数定义 subfieldAux_64。 -/ private def subfieldAux_64 (v : Pt p Φ S) (y : Pt p ι S) :
    (psIdl (psIdl (PFC p) fun _ : Φ => n) fun _ : ι => n) →ₐ[PFC p] S :=
  aevalTower (ev (PFC p) _ v) fun x => (y x.1.1).coeff x.1.2
variable (s t) in
/-- 用理想定义 subfieldCarrierSubfield。 -/ private def subfieldCarrierSubfield (v : Pt p Φ S) (y : Pt p ι S) :
    (SubfieldCarrier_3 p Φ ι s n) →ₐ[PFC p] IdealCarrier p S s n t :=
  (Ideal.Quotient.mkₐ (PFC p) _).comp (mapAlgHom (subfieldAux_64 n v y))
/-- 给出 subfieldCarrierSubfield s t v y P 的等价表达式。 -/ private theorem idealEq_27 (v : Pt p Φ S) (y : Pt p ι S)
    (P : SubfieldCarrier_3 p Φ ι s n) :
    subfieldCarrierSubfield s t v y P = Ideal.Quotient.mk (idealAux_13 p S s n t)
      (MvPolynomial.map (subfieldAux_64 n v y : (psIdl (psIdl (PFC p) fun _ : Φ => n) fun _ : ι => n) →+* S) P) := rfl
/-- 给出 subfieldCarrierSubfield 的计算公式。 -/ private theorem mvPolyEqEval_12 (v : Pt p Φ S) (y : Pt p ι S) (P : SubfieldCarrier_4 p Φ s n) :
    subfieldCarrierSubfield s t v y (MvPolynomial.map C P) =
      eval₂Hom (ev (PFC p) _ fun f => WittVector.map (algebraMap S (IdealCarrier p S s n t)) (v f)).toRingHom
        (fun x : inrE (fun _ : Fin s => n) => (idealCarrier p S s n t x.1.1).coeff x.1.2) P := by
  have h : (subfieldCarrierSubfield (ι := ι) s t v y).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev (PFC p) _ fun f => WittVector.map (algebraMap S (IdealCarrier p S s n t)) (v f)).toRingHom
        (fun x : inrE (fun _ : Fin s => n) => (idealCarrier p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [subfieldCarrierSubfield, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, subfieldAux_64, aevalTower_C,
        Ideal.Quotient.mkₐ_eq_mk, idealEqAlgebraMap]
      exact (sfE (IsScalarTower.toAlgHom (PFC p) S (IdealCarrier p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [subfieldCarrierSubfield, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk, idealCarrier, Pt.map,
        WittVector.map_coeff, DepVec.aevalIdEqZero]
  exact DFunLike.congr_fun h P
/-- 给出维特向量映射的等价表达式。 -/ private theorem wittVectorEqIdealCarrier (v : Pt p Φ S) (y : Pt p ι S)
    (ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)) (f : Φ) :
    WittVector.map (subfieldCarrierSubfield s t v y).toRingHom (subfieldCarrier_8 ι ρ f) =
      wittVectorEval_2 ρ (fun g => wittVectorIdealCarrier p S s n t (v g)) (idealCarrier p S s n t) f := by
  rw [subfieldCarrier_8, map_add, map_one, wittVectorEval_2]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact mvPolyEqEval_12 v y _
/-- 证明两侧 truncate 的值相同。 -/ private theorem wittVectorEq_72 (v : Pt p Φ S) (y : Pt p ι S) (i : ι) :
    WittVector.truncate n (WittVector.map (subfieldCarrierSubfield s t v y).toRingHom (subfieldCarrier_7 p Φ s n ι i)) =
      WittVector.truncate n (wittVectorIdealCarrier p S s n t (y i)) := by
  refine DepVec.wittIffCoeff.2 fun j hj => ?_
  rw [WittVector.map_coeff, wittVectorIdealCarrier, WittVector.map_coeff, subfieldCarrier_7, Pt.map, WittVector.map_coeff,
    DepVec.aevalIdL (dep := fun _ : ι => n) hj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    subfieldCarrierSubfield, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, subfieldAux_64, aevalTower_X,
    Ideal.Quotient.mkₐ_eq_mk, idealEqAlgebraMap]
  rfl
/-- 给出 ev (PFC p) _ v' P 的等价表达式。 -/ private theorem subfieldEq_5 {ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)} (v : Pt p Φ S)
    {v' : Pt p Φ (IdealCarrier p S s n t)}
    (hv' : ∀ g, rowAux n (v' g) (wittVectorIdealCarrier p S s n t (v g) *
      wittVectorEval_2 ρ (fun g => wittVectorIdealCarrier p S s n t (v g)) (idealCarrier p S s n t) g))
    (P : psIdl (PFC p) fun _ : Φ => n) :
    ev (PFC p) _ v' P = subfieldCarrierSubfield s t v v (ev (PFC p) _ (subfieldCarrier_7 p Φ s n Φ * subfieldCarrier_8 Φ ρ) P) := by
  rw [sfE]
  refine DFunLike.congr_fun (evalId5L fun g => ?_) P
  rw [DepVec.wittIffCoeff.2 (hv' g)]
  simp only [Pt.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
  rw [wittVectorEq_72, wittVectorEqIdealCarrier]
/-- 给出 subfieldAux_64 n v v H 的等价表达式。 -/ private theorem subfieldEq_6 (v : Pt p Φ S) (H : psIdl (psIdl (PFC p) fun _ : Φ => n) fun _ : Φ => n) :
    subfieldAux_64 n v v H = ev (PFC p) _ v (subfieldAux_52 p Φ n H) := by
  have h : subfieldAux_64 n v v = (ev (PFC p) _ v).comp (subfieldAux_52 p Φ n) := by
    refine AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_)
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, subfieldAux_64, subfieldAux_52, aevalTower_C, AlgHom.id_apply]
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, subfieldAux_64, subfieldAux_52, aevalTower_X, depEqCoeff]
  exact DFunLike.congr_fun h H
/-- 给出 mvPolyIteratedPreimage 的计算公式。 -/ private theorem mvPolyEqAlgebraMap_9 (hn : 0 < n) {η ψ ζ : Type} [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ) (inv : Φ → Φ)
    (b E : ℕ) {ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)} (v : Pt p Φ S)
    (u : η → (WittVector p S)ˣ) {v' : Pt p Φ (IdealCarrier p S s n t)}
    (hv' : ∀ g, rowAux n (v' g) (wittVectorIdealCarrier p S s n t (v g) *
      wittVectorEval_2 ρ (fun g => wittVectorIdealCarrier p S s n t (v g)) (idealCarrier p S s n t) g))
    (f : ψ × Φ) (R : psIdl (PFC p) fun _ : ζ ⊕ Option Φ => n) :
    mvPolyIteratedPreimage (𝒞.mvPolyAux_81 b E v'
        (fun j => Units.map (wittVectorIdealCarrier p S s n t : WittVector p S →* WittVector p (IdealCarrier p S s n t)) (u j)) f) R
        (𝒞.elimEvalEq inv v'
          (fun j => Units.map (wittVectorIdealCarrier p S s n t : WittVector p S →* WittVector p (IdealCarrier p S s n t)) (u j)) f) =
      algebraMap S (IdealCarrier p S s n t) ((𝒞.mvPolyAux_81 b E v u f).coeff 0 ^ p ^ (n - 1)) *
        subfieldCarrierSubfield s t v (𝒞.elimEvalEq inv v u f) (subfieldCarrier_6 p s n 𝒞 inv b E ρ f R) := by
  set Ψ := subfieldCarrierSubfield s t v (𝒞.elimEvalEq inv v u f) with hΨ
  set w := wittVectorEval_2 ρ (fun g => wittVectorIdealCarrier p S s n t (v g)) (idealCarrier p S s n t) with starAux_8
  set u' := fun j =>
    Units.map (wittVectorIdealCarrier p S s n t : WittVector p S →* WittVector p (IdealCarrier p S s n t)) (u j) with hu'
  have hw : (fun g => WittVector.map Ψ.toRingHom (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ g)) = w :=
    funext fun g => wittVectorEqIdealCarrier v _ ρ g
  have h1 : (fun j => Units.map (WittVector.map (p := p) Ψ.toRingHom :
      WittVector p (SubfieldCarrier_3 p Φ (ζ ⊕ Option Φ) s n) →*
        WittVector p (IdealCarrier p S s n t)) ((1 : η → _) j)) = 1 :=
    funext fun j => by simp
  have hg : (𝒞.mvPolyAux_81 b E v' u' f).coeff 0 =
      algebraMap S _ ((𝒞.mvPolyAux_81 b E v u f).coeff 0) *
        Ψ ((𝒞.mvPolyAux_81 b E (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0) := by
    have e : (𝒞.mvPolyAux_81 b E v' u' f).coeff 0 =
        (𝒞.mvPolyAux_81 b E ((fun g => wittVectorIdealCarrier p S s n t (v g)) * w) u' f).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply]
      rw [← mvPolyEq_138, ← mvPolyEq_138]
      refine congrArg (fun x => 𝒞.mvPolyAux_81 b E x _ f) (funext fun g => ?_)
      simp only [WittVector.constantCoeff_apply]
      exact hv' g 0 hn
    rw [e, mvPolyEq_180, WittVector.mul_coeff_zero, hu', mvPolyEq_138, wittVectorIdealCarrier, WittVector.map_coeff, ← hw, ← h1,
      mvPolyEq_138, WittVector.map_coeff]
    rfl
  have he : ev (PFC p) _ (𝒞.elimEvalEq inv v' u' f) R =
      Ψ (ev (PFC p) _ (subfieldCarrier_7 p Φ s n (ζ ⊕ Option Φ) * 𝒞.elimEvalEq inv (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f) R) := by
    rw [sfE]
    refine DFunLike.congr_fun (evalId5L fun i => ?_) R
    have e1 : WittVector.truncate n (𝒞.elimEvalEq inv v' u' f i) =
        WittVector.truncate n (𝒞.elimEvalEq inv ((fun g => wittVectorIdealCarrier p S s n t (v g)) * w) u' f i) := by
      rw [← unitsEq_6, ← unitsEq_6]
      refine congrArg (fun x => 𝒞.elimEvalEq inv x _ f i) (funext fun g => ?_)
      exact DepVec.wittIffCoeff.2 (hv' g)
    rw [e1, mulEq_479, map_mul, hu', unitsEq_6]
    simp only [Pt.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [wittVectorEq_72]
    congr 1
    all_goals first | rfl | rw [unitsEq_6] | rw [← hw, ← h1, unitsEq_6]
  rw [mvPolyIteratedPreimage, hg, he, subfieldCarrier_6, map_mul, map_pow, mul_pow, map_pow]
  ring
end Trunc
section Clear
variable {p : ℕ} [Fact p.Prime] {Φ : Type} {n : ℕ}
variable (p n) in
/-- 用代入值定义 subfieldAux_81。 -/ private def subfieldAux_81 (ζ : Type) : psIdl (PFC p) (fun _ : Option Φ => n) →ₐ[PFC p] psIdl (PFC p) fun _ : ζ ⊕ Option Φ => n :=
  ev (PFC p) _ fun o => aevalId p (fun _ : ζ ⊕ Option Φ => n) (PFC p) (Sum.inr o)
/-- 证明两侧 ev 的值相同。 -/ private theorem subfieldEq_12 {ζ S : Type} [CommRing S] [Algebra (PFC p) S] (z : Pt p (ζ ⊕ Option Φ) S)
    (X : psIdl (PFC p) fun _ : Option Φ => n) :
    ev (PFC p) _ z (subfieldAux_81 p n ζ X) = ev (PFC p) _ (fun o => z (Sum.inr o)) X := by
  have h : (ev (PFC p) _ z).comp (subfieldAux_81 p n ζ) = ev (PFC p) _ (fun o => z (Sum.inr o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, subfieldAux_81, depEqCoeff]
    rw [DepVec.aevalIdL (dep := fun _ : ζ ⊕ Option Φ => n) (l := Sum.inr v.1.1) v.2, depEqCoeff]
    rfl
  exact DFunLike.congr_fun h X
/-- 证明左端属于 smDep p _ (PFC p) 1 c。 -/ private theorem subfieldMemSubmodDep_8 {ζ : Type} (hn : 0 < n) {X : psIdl (PFC p) fun _ : Option Φ => n} {c : ℝ}
    (hX : X ∈ smDep p _ (PFC p) 1 c) : subfieldAux_81 p n ζ X ∈ smDep p _ (PFC p) 1 c := by
  have h : aeval (fun v : inrE (fun _ : Option Φ => n) =>
      (aevalId p (fun _ : ζ ⊕ Option Φ => n) (PFC p) (Sum.inr v.1.1)).coeff v.1.2) X ∈
      (WVD.mvP14 (PFC p) fun v : inrE (fun _ : ζ ⊕ Option Φ => n) => (p : ℤ) ^ v.1.2).F ⌊c * (p : ℝ) ^ (n - 1)⌋ := by
    refine WVD.MulSubgroups.mvPLeSupp _ (WVD.monotoneMvP _)
      (fun a => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ a)
      (fun v : inrE (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_) fun a ha => ?_
    · rw [DepVec.aevalIdL v.2]
      exact WVD.mvPMem2 _ _
    · exact Int.le_floor.2 (by exact_mod_cast (finsuppIff p hn a c).1 (depIffSupp.1 hX a ha))
  have e : subfieldAux_81 p n ζ X = aeval (fun v : inrE (fun _ : Option Φ => n) =>
      (aevalId p (fun _ : ζ ⊕ Option Φ => n) (PFC p) (Sum.inr v.1.1)).coeff v.1.2) X := rfl
  rw [e, depIffSupp]
  intro b hb
  rw [finsuppIff p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)
/-- 选取满足所列约束的 R'。 -/ private theorem wittVectorEqCoeff_16 [Finite Φ] (clear : PrimeCharPCond_8) (hn : 0 < n) {η ψ ζ : Type} [Fintype η]
    (𝒞 : WittVectorData Φ η ψ ζ) (inv : Φ → Φ) (f : ψ × Φ) (c k : ℕ)
    (H : psIdl (psIdl (PFC p) fun _ : Φ => n) fun _ : ζ ⊕ Option Φ => n)
    (hH : ∀ a, H.coeff a ∈ smDep p _ (PFC p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < FiltrationWeightTheory.depAux_2 p a → H.coeff a = 0)) :
    ∃ R' : psIdl (PFC p) (fun _ : ζ ⊕ Option Φ => n), R' ∈ smDep p _ (PFC p) 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] (v : Pt p Φ S) (u : η → (WittVector p S)ˣ),
        ev (PFC p) _ (𝒞.elimEvalEq inv v u f) R' = ((v (inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          subfieldAux_64 n v (𝒞.elimEvalEq inv v u f) H := by
  classical
  have := Fintype.ofFinite Φ
  have hc := fun (h : psIdl (PFC p) fun _ : Φ => n) (hh : h ∈ smDep p _ (PFC p) 1 c) => clear p (PFC p) Φ n c h hn hh
  choose unpairPair hDegLeMul hSubalgebraEnd using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * subfieldAux_81 p n ζ (unpairPair (H.coeff a) (hH a).1), sum_mem fun a ha => ?_, ?_⟩
  · have hk : idlEqP p 1 a ≤ k := by
      rw [finsuppIff p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : psIdl (PFC p) fun _ : ζ ⊕ Option Φ => n) ∈ smDep p _ (PFC p) 1 k := by
      rw [depIffSupp]
      intro b hb
      simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
      rw [hb]
      exact hk
    have h2 := subfieldMemSubmodDep_8 (ζ := ζ) hn (c := ((n * c : ℕ) : ℝ))
      (depIffSupp.2 fun b hb => le_of_eq (depIffSupp2.1 (hDegLeMul (H.coeff a) (hH a).1) b hb))
    simpa using mulDep h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : ProjH fun _ : ζ ⊕ Option Φ => n) (r : psIdl (PFC p) fun _ : Φ => n),
        subfieldAux_64 n v (𝒞.elimEvalEq inv v u f) (monomial a r) =
          ev (PFC p) _ v r * ev (PFC p) _ (𝒞.elimEvalEq inv v u f) (monomial a 1) := fun a r => by
      change eval₂ (ev (PFC p) (fun _ : Φ => n) v).toRingHom (fun x : inrE (fun _ : ζ ⊕ Option Φ => n) =>
        (𝒞.elimEvalEq inv v u f x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => 𝒞.elimEvalEq inv v u f (Sum.inr o)) = fun o => o.elim 1 v * v (inv f.2) := rfl
    rw [map_mul, subfieldEq_12, e, hSubalgebraEnd _ _ S (v (inv f.2)) v, hm]
    ring
end Clear
/-- 证明 n * N * t ≤ G' (g + n + t)。 -/ private theorem unifLeCard {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  obtain ⟨⟨hmono, hcastAux⟩, hitAux⟩ := h
  have hsq : ∀ y, y * y ≤ G y := fun y => by
    have h1 : y * y ≤ (a + y + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (a + y + 2) ^ 2 ≤ (a + y + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
    exact h1.trans (h2.trans (hcastAux y))
  have hidAux : id ≤ G := fun y => (Nat.le_mul_self y).trans (hsq y)
  have h1 : n * t ≤ G (g + n + t) :=
    (Nat.mul_le_mul (by omega : n ≤ g + n + t) (by omega : t ≤ g + n + t)).trans (hsq _)
  have h2 : N ≤ G (g + n + t) := hN.trans (hmono (by omega))
  have h4 : G (G (g + n + t)) ≤ G^[9] (g + n + t) := by
    rw [show G^[9] (g + n + t) = G^[7] (G^[2] (g + n + t)) by rw [← Function.iterate_add_apply]]
    exact Function.id_le_iterate_of_id_le hidAux 7 (G^[2] (g + n + t))
  calc n * N * t = (n * t) * N := by ring
    _ ≤ G (g + n + t) * G (g + n + t) := Nat.mul_le_mul h1 h2
    _ ≤ G (G (g + n + t)) := hsq _
    _ ≤ G^[9] (g + n + t) := h4
    _ ≤ G' (g + n + t) := hitAux _
section Shift
variable {p : ℕ} [Fact p.Prime] {s n t : ℕ} {S : Type} [CommRing S] [Algebra (PFC p) S]
/-- 给出代入值的等价表达式。 -/ private theorem wittVectorEqAeval (T : Pt p (Fin s) S) (N : psIdl (PFC p) fun _ : Fin s => n) :
    ev (PFC p) _ ((fun i => wittVectorIdealCarrier p S s n t (T i)) + idealCarrier p S s n t) N =
      Ideal.Quotient.mk _ (ev (PFC p) _ (Pt.map C T + aevalId p _ S) N) := by
  have e : (fun i => wittVectorIdealCarrier p S s n t (T i)) + idealCarrier p S s n t =
      Pt.map (Ideal.Quotient.mkₐ (PFC p) (idealAux_13 p S s n t) :
        (psIdl S fun _ : Fin s => n) →+* IdealCarrier p S s n t) (Pt.map C T + aevalId p _ S) := by
    rw [Pt.add41]
    congr 1
  rw [e, ← sfE, Ideal.Quotient.mkₐ_eq_mk]
/-- 化简左端为 ev (PFC p) _ T (D p _ J N)。 -/ private theorem subfieldEq_17 (T : Pt p (Fin s) S) (N : psIdl (PFC p) fun _ : Fin s => n) (J : ProjH fun _ : Fin s => n) :
    (ev (PFC p) _ (Pt.map C T + aevalId p _ S) N).coeff J = ev (PFC p) _ T (D p _ J N) := by
  classical
  rw [eval10 (Pt.map C T) (aevalId p _ S) N (s := insert J (isRelBind p _ (PFC p) N).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
  · rw [depEqMvPoly, map_monomial, map_one, depEq_5, coeff_C_mul, coeff_monomial]
    simp
  · intro I _ hI
    rw [depEqMvPoly, map_monomial, map_one, depEq_5, coeff_C_mul, coeff_monomial]
    simp [hI]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h
end Shift
/-- 证明条件 WittVectorCond_4。 -/ theorem clearHstep : WittVectorCond_4 := by
  intro clear a G G' hstepA wittVector_9 γ Φ _ _ s 𝓜 I n t g hvalid hn
  obtain ⟨elimPos, hcomp, hbdAux⟩ := hvalid
  obtain ⟨N, hMulBound_25, hN⟩ := wittVector_9 γ Φ Unit s 𝓜 I g elimPos hcomp hbdAux
  refine ⟨n * N * t, unifLeCard hstepA hMulBound_25, fun p _ c hc => ?_⟩
  obtain ⟨ρ, hρ, hdefAux⟩ := hN p (PFC p) n (t + 1) c hn hc
  have hLamBd4 : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ smDep p _ (PFC p) 1 ((N : ℝ) * idlEqP p 1 J) :=
    fun f j hj J => (hρ f j hj).2 J
  have hSubfieldWittVector_2 : ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] (T : Pt p (Fin s) S) (Θ : WittVector p S)
      (v : Pt p Φ S), IsPointWittVectorCond 𝓜 p c T Θ v → ∃ (carrierA : WittVector p (IdealCarrier p S s n t))
        (v' : Pt p Φ (IdealCarrier p S s n t)),
        IsPointWittVectorCond 𝓜 p c ((fun i => wittVectorIdealCarrier p S s n t (T i)) + idealCarrier p S s n t) carrierA v' ∧
        ∀ g, rowAux n (v' g) (wittVectorIdealCarrier p S s n t (v g) *
          wittVectorEval_2 ρ (fun g => wittVectorIdealCarrier p S s n t (v g)) (idealCarrier p S s n t) g) := by
    intro S _ _ T Θ v hptAux
    have hc' : ∀ g, wittVectorIdealCarrier p S s n t (WittVector.map (algebraMap (PFC p) S) (c g)) =
        WittVector.map (algebraMap (PFC p) (IdealCarrier p S s n t)) (c g) := fun g => by
      ext j
      simp only [wittVectorIdealCarrier, WittVector.map_coeff]
      exact (IsScalarTower.algebraMap_apply (PFC p) S (IdealCarrier p S s n t) _).symm
    have hWiEq := isPointGt 𝓜 (wittVectorIdealCarrier p S s n t) hptAux
    simp only [hc'] at hWiEq
    have hValEqValUnit : ∀ J' : ProjH fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ idlEqP p 1 J' →
        ev (PFC p) _ (idealCarrier p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
      rw [idealCarrierEqIdeal, map_monomial, map_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
    exact hdefAux (IdealCarrier p S s n t) (fun i => wittVectorIdealCarrier p S s n t (T i))
      (idealCarrier p S s n t) (wittVectorIdealCarrier p S s n t Θ) (fun f => wittVectorIdealCarrier p S s n t (v f)) hWiEq hValEqValUnit
  refine ⟨fun J P => coeffImpl p s n ρ J P, fun J hJA => ⟨fun k P hP => ?_, ?_, ?_⟩⟩
  · have h := coeffMemMvPoly hn hLamBd4 J hJA hP
    refine depIffSupp.2 fun b hb => ((depIffSupp.1 h) b hb).trans ?_
    have hle : N * t ≤ n * N * t := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hn
    push_cast
    have hle' : ((N * t : ℕ) : ℝ) ≤ ((n * N * t : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hle'
    linarith
  · intro η ψ ζ _ _ 𝒞 b E k P hP f
    obtain ⟨R, hR, hSubalgebraEndMembership⟩ := hP f
    have hY := subfieldCarrierMembership (s := s) hn hLamBd4 𝒞 𝓜.inv b E f hR
    have hH : ∀ a, ((subfieldCarrier_6 p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a ∈
        smDep p _ (PFC p) 1 ((N * t : ℕ) : ℝ) ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) < FiltrationWeightTheory.depAux_2 p a →
          ((subfieldCarrier_6 p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a = 0) :=
      fun a => ⟨depIffSupp.2 fun b hb => ((depIffSupp.1 (hY J a).1) b hb).trans (by
        push_cast
        exact mul_le_mul_of_nonneg_left hJA (Nat.cast_nonneg N)), (hY J a).2⟩
    obtain ⟨R', hUnivEq_3, hClear_2⟩ := wittVectorEqCoeff_16 clear hn 𝒞 𝓜.inv f (N * t) k _ hH
    refine ⟨R', by rwa [← Nat.mul_assoc] at hUnivEq_3, ?_⟩
    intro S _ _ T Θ v u hptAux
    obtain ⟨carrierA, v', hpt', hv'⟩ := hSubfieldWittVector_2 S T Θ v hptAux
    have hform := hSubalgebraEndMembership (IdealCarrier p S s n t) _ carrierA v'
      (fun j => Units.map (wittVectorIdealCarrier p S s n t : WittVector p S →* WittVector p (IdealCarrier p S s n t)) (u j)) hpt'
    rw [subfieldEq_5 v hv', mvPolyEqAlgebraMap_9 hn 𝒞 𝓜.inv b E v u hv' f R, idealEq_27,
      idealEq_27, ← idealEqAlgebraMap, ← map_mul] at hform
    have hcoeff := coeffEq_18 hform hJA
    rw [coeff_map, coeff_C_mul, coeff_map, RingHom.coe_coe, RingHom.coe_coe, subfieldEq_6] at hcoeff
    have hh := (elimPos (WittVector p S) _ T Θ v (wittVectorGt _ hc) hptAux.1 hptAux.2.1 hptAux.2.2).2.1 f.2
    have hinv : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
    have hpowA : (v f.2 ^ (n * N * t)).coeff 0 = (v f.2).coeff 0 ^ (n * N * t) := by
      simp only [← WittVector.constantCoeff_apply, map_pow]
    have hab : ((v f.2).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
        ((v (𝓜.inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
      rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow, hinv, one_pow]
    change ev (PFC p) _ v (subfieldAux_52 p Φ n _) = _
    rw [hcoeff, mvPolyIteratedPreimage, hClear_2 S v u, mvPolyEq_86, WittVector.mul_coeff_zero, hpowA]
    linear_combination (-((𝒞.mvPolyAux_81 b E v u f).coeff 0 ^ p ^ (n - 1) *
      subfieldAux_64 n v (𝒞.elimEvalEq 𝓜.inv v u f) ((subfieldCarrier_6 p s n 𝒞 𝓜.inv b E ρ f R).coeff J))) * hab
  · intro submodAux_35 P P' hprodA S _ _ T Θ v hptAux
    obtain ⟨carrierA, v', hpt', hv'⟩ := hSubfieldWittVector_2 S T Θ v hptAux
    have h := hprodA _ _ carrierA v' hpt'
    rw [subfieldEq_5 v hv', subfieldEq_5 v hv', ← map_mul, wittVectorEqAeval, idealEq_27] at h
    have hcoeff := coeffEq_18 h hJA
    rw [subfieldEq_17, coeff_map, coeff_mul, map_sum] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, RingHom.coe_coe, subfieldEq_6, subfieldEq_6]
    rfl
end Arithmetic.V.SubIffFam
end
end

/- P.M88505 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open APF.ResGeo (PFC)
section General
variable {γ ι S S' : Type} [CommRing S] [CommRing S']
/-- 给出 φ.comp (derivationAux_2 c x) 的等价表达式。 -/ private theorem derivationEq_2 (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (derivationAux_2 c x) = derivationAux_2 (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [derivationAux_2]
  · intro i; cases i <;> simp [derivationAux_2]
/-- 给出 φ (derivationAux_2 c x f) 的等价表达式。 -/ private theorem wittVectorEqDerivation (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (derivationAux_2 c x f) = derivationAux_2 (φ ∘ c) (φ ∘ x) f := by
  rw [← derivationEq_2]; rfl
/-- 给出 φ (evalDerivation c x Θ a) 的等价表达式。 -/ private theorem elimEq (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (evalDerivation c x Θ a) = evalDerivation (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [evalDerivation, Polynomial.hom_eval₂, derivationEq_2]
/-- 证明条件 AevalCond_2 I (φ ∘ c)。 -/ private theorem mvPolyAeval_2 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : AevalCond_2 I c) : AevalCond_2 I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]
/-- 证明条件 IsPointAux。 -/ private theorem isPoint {Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (φ : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : WittTaylorExpansion.IsPointAux 𝓜 c T Θ v) :
    WittTaylorExpansion.IsPointAux 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← wittVectorEqDerivation]; exact h1.map φ, by rw [← elimEq, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← wittVectorEqDerivation, ← elimEq, ← map_mul, h3 f]
end General
section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
/-- 给出 WittVector.verschiebung^[j] z * u 的等价表达式。 -/ private theorem wittVectorEq_11 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm
/-- 给出 (WittVector.frobenius^[j] u).coeff 0 的等价表达式。 -/ private theorem wittVectorEqCoeff_6 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]
/-- 证明 e = 0。 -/ private theorem eEqZero [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, wittVectorEq_11]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, wittVectorEqCoeff_6, WittVector.shift_coeff,
            (add_zero), ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)
/-- 证明 b = a。 -/ private theorem bEqA [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (eEqZero hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu
/-- 证明 x 可逆。 -/ private theorem isUnitAux_8 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩
/-- 证明条件 CharP A p。 -/ private theorem charPAux {A : Type} [CommRing A] [Nontrivial A] (f : PFC p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p
end Witt
section UniformEffectiveAlgebra
variable {C : Type} [CommRing C] (g : Polynomial C)
/-- 用添根扩张定义 adjoinRootAlgebraMap_2。 -/ private def adjoinRootAlgebraMap_2 : AdjoinRoot g →+* AdjoinRoot (g.map (algebraMap C (FractionRing C))) :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (algebraMap C (FractionRing C))) (AdjoinRoot.root _) (by
    rw [← Polynomial.eval₂_map, AdjoinRoot.eval₂_root])
/-- 给出 adjoinRootAlgebraMap_2 的计算公式。 -/ private theorem adjoinRootEq_2 (a : C) :
    adjoinRootAlgebraMap_2 g (AdjoinRoot.of g a) = AdjoinRoot.of _ (algebraMap C (FractionRing C) a) :=
  AdjoinRoot.lift_of _
/-- 证明 (adjoinRootAlgebraMap_2 g) 单射。 -/ private theorem injectiveAux_89 (hg : g.Monic) : Function.Injective (adjoinRootAlgebraMap_2 g) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective z
  have e : adjoinRootAlgebraMap_2 g (AdjoinRoot.mk g a) =
      AdjoinRoot.mk _ (a.map (algebraMap C (FractionRing C))) := by
    rw [adjoinRootAlgebraMap_2, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.aeval_eq,
      Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]
  rw [e, AdjoinRoot.mk_eq_zero] at hz
  have hm : (Polynomial.modByMonic a g).map (algebraMap C (FractionRing C)) = 0 := by
    rw [Polynomial.map_modByMonic (algebraMap C (FractionRing C)) hg]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hg.map _)).mpr hz
  have hm' : Polynomial.modByMonic a g = 0 :=
    Polynomial.map_injective _ (IsFractionRing.injective C (FractionRing C))
      (by rw [hm, Polynomial.map_zero])
  exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.modByMonic_eq_zero_iff_dvd hg).mp hm')
/-- 证明条件 IsReduced (AdjoinRoot h)。 -/ private theorem isReducedAdjoinRoot {K : Type} [Field K] {h : Polynomial K} (hs : h.Separable) :
    IsReduced (AdjoinRoot h) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hx
  obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← map_pow, AdjoinRoot.mk_eq_zero] at hm
  rw [AdjoinRoot.mk_eq_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [pow_zero] at hm
    exact hm.trans (one_dvd b)
  · exact (hs.squarefree.dvd_pow_iff_dvd hm0.ne').mp hm
end UniformEffectiveAlgebra
section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : BinGauss γ s Φ B) (c : γ → WittVector p (PFC p))
/-- 用多元多项式定义 MvPolySubfieldCarrier。 -/ private abbrev MvPolySubfieldCarrier (p s : ℕ) [Fact p.Prime] (η : Type) : Type :=
  MvPolynomial ((Fin s ⊕ η) × ℕ) (PFC p)
/-- 用系数定义 coeffAux_3。 -/ private def coeffAux_3 : γ → MvPolySubfieldCarrier p s η := fun g => C ((c g).coeff 0)
/-- 由 X 构造 arithmeticAux_56。 -/ private def arithmeticAux_56 (p s : ℕ) [Fact p.Prime] : Fin s → MvPolySubfieldCarrier p s η :=
  fun i => X (Sum.inl i, 0)
/-- 用系数定义 mvPolySubfield_2。 -/ private def mvPolySubfield_2 : MvPolySubfieldCarrier p s η :=
  derivationAux_2 (coeffAux_3 η (s := s) c) (arithmeticAux_56 η p s) 𝓜.dl * ∏ j : η, X (Sum.inr j, 0)
/-- 由 Away 构造 LocalizationAwayCarrier_2。 -/ private abbrev LocalizationAwayCarrier_2 : Type := Localization.Away (mvPolySubfield_2 η 𝓜 c)
/-- 用结构映射定义 polynomialLocalization。 -/ private def polynomialLocalization : Polynomial (LocalizationAwayCarrier_2 η 𝓜 c) :=
  𝓜.W.map ((algebraMap (MvPolySubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c)).comp
    (derivationAux_2 (coeffAux_3 η c) (arithmeticAux_56 η p s)))
/-- 用添根扩张定义 AdjoinRootCarrier。 -/ private abbrev AdjoinRootCarrier : Type := AdjoinRoot (polynomialLocalization η 𝓜 c)
/-- 用添根扩张定义 adjoinRootAlgebraMap。 -/ private def adjoinRootAlgebraMap : MvPolySubfieldCarrier p s η →+* AdjoinRootCarrier η 𝓜 c :=
  (AdjoinRoot.of (polynomialLocalization η 𝓜 c)).comp (algebraMap (MvPolySubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c))
/-- 用维特向量定义 wittVector_31。 -/ private def wittVector_31 : γ → WittVector p (AdjoinRootCarrier η 𝓜 c) :=
  fun g => WittVector.map ((adjoinRootAlgebraMap η 𝓜 c).comp C) (c g)
/-- 用维特向量定义 wittVector_32。 -/ private def wittVector_32 : Fin s → WittVector p (AdjoinRootCarrier η 𝓜 c) :=
  fun i => WittVector.mk p fun j => adjoinRootAlgebraMap η 𝓜 c (X (Sum.inl i, j))
/-- 证明含结构映射的等式。 -/ private theorem evalEqEvalDerivation {S : Type} [CommRing S] (μ : LocalizationAwayCarrier_2 η 𝓜 c →+* S) (x : S) :
    (polynomialLocalization η 𝓜 c).eval₂ μ x =
      evalDerivation ((μ.comp (algebraMap (MvPolySubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c))) ∘ coeffAux_3 η c)
        ((μ.comp (algebraMap (MvPolySubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c))) ∘ arithmeticAux_56 η p s) x 𝓜.W := by
  unfold polynomialLocalization evalDerivation
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, derivationEq_2]
/-- 化简左端为 0。 -/ private theorem evalDerivationEqZero :
    evalDerivation (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticAux_56 η p s)
      (AdjoinRoot.root (polynomialLocalization η 𝓜 c)) 𝓜.W = 0 := by
  have := evalEqEvalDerivation η 𝓜 c (AdjoinRoot.of (polynomialLocalization η 𝓜 c))
    (AdjoinRoot.root (polynomialLocalization η 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm
/-- 证明可逆性。 -/ private theorem isUnitAux_12 : IsUnit (adjoinRootAlgebraMap η 𝓜 c (mvPolySubfield_2 η 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (mvPolySubfield_2 η 𝓜 c)).map (AdjoinRoot.of _)
/-- 证明可逆性。 -/ private theorem isUnitDerivation :
    IsUnit (adjoinRootAlgebraMap η 𝓜 c (derivationAux_2 (coeffAux_3 η (s := s) c) (arithmeticAux_56 η p s) 𝓜.dl)) := by
  have h : IsUnit (adjoinRootAlgebraMap η 𝓜 c (derivationAux_2 (coeffAux_3 η (s := s) c) (arithmeticAux_56 η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := isUnitAux_12 η 𝓜 c
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h
/-- 证明可逆性。 -/ private theorem isUnitInr (j : η) : IsUnit (adjoinRootAlgebraMap η 𝓜 c (X (Sum.inr j, 0))) := by
  have h : IsUnit (adjoinRootAlgebraMap η 𝓜 c (derivationAux_2 (coeffAux_3 η (s := s) c) (arithmeticAux_56 η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := isUnitAux_12 η 𝓜 c
  rw [map_mul, map_prod] at h
  exact IsUnit.prod_univ_iff.mp (isUnit_of_mul_isUnit_right h) j
/-- 证明条件 AevalCond_2。 -/ private theorem aevalCondCoeff {I : Ideal (MvPolynomial γ ℤ)} (hc : AevalCond_2 I c) :
    AevalCond_2 I (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η (s := s) c) :=
  mvPolyAeval_2 ((adjoinRootAlgebraMap η 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc
/-- 证明可逆性。 -/ private theorem isUnitEvalDerivation {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I)
    (hc : AevalCond_2 I c) :
    IsUnit (evalDerivation (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticAux_56 η p s)
      (AdjoinRoot.root (polynomialLocalization η 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd :
      IsUnit (derivationAux_2 (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticAux_56 η p s) 𝓜.dl) := by
    rw [← wittVectorEqDerivation]; exact isUnitDerivation η 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * evalDerivation (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c)
    (adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticAux_56 η p s) (AdjoinRoot.root _) (𝓜.el f)) (aevalCondCoeff η 𝓜 c hc) hd
    (evalDerivationEqZero η 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1
/-- 证明关于 separableAux_5 的条件。 -/ private theorem separableAux_5 {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I)
    (hc : AevalCond_2 I c) : (polynomialLocalization η 𝓜 c).Separable := by
  have h := isUnitEvalDerivation η 𝓜 c hM hc
  have e : evalDerivation (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticAux_56 η p s)
      (AdjoinRoot.root (polynomialLocalization η 𝓜 c)) (Polynomial.derivative 𝓜.W) =
        AdjoinRoot.mk _ (Polynomial.derivative (polynomialLocalization η 𝓜 c)) := by
    have hd : Polynomial.derivative (polynomialLocalization η 𝓜 c) = (Polynomial.derivative 𝓜.W).map
        ((algebraMap (MvPolySubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c)).comp
          (derivationAux_2 (coeffAux_3 η c) (arithmeticAux_56 η p s))) :=
      Polynomial.derivative_map _ _
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq, hd,
      Polynomial.eval₂_map, ← RingHom.comp_assoc, derivationEq_2]
    rfl
  rw [e] at h
  obtain ⟨u, hu⟩ := h
  obtain ⟨b, hb⟩ := AdjoinRoot.mk_surjective (↑u⁻¹ : AdjoinRoot (polynomialLocalization η 𝓜 c))
  have h1 : AdjoinRoot.mk (polynomialLocalization η 𝓜 c) (Polynomial.derivative (polynomialLocalization η 𝓜 c) * b) =
      AdjoinRoot.mk _ 1 := by
    rw [map_mul, hb, ← hu, Units.mul_inv, map_one]
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_mk.mp h1
  exact ⟨-q, b, by linear_combination hq⟩
/-- 给出 constantCoeff 的计算公式。 -/ private theorem wittVectorEqCoeff_10 :
    WittVector.constantCoeff ∘ wittVector_31 η 𝓜 c = adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c := by
  funext g; simp [wittVector_31, coeffAux_3, WittVector.map_coeff]
/-- 给出 constantCoeff 的计算公式。 -/ private theorem wittVectorEq_21 :
    WittVector.constantCoeff ∘ wittVector_32 η 𝓜 c = adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticAux_56 η p s := by
  funext i; simp [wittVector_32, arithmeticAux_56]
/-- 选取 Θ 等，使所列约束同时成立。 -/ private theorem wittVectorEqAdjoinRoot {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I)
    (hc : AevalCond_2 I c) [Nontrivial (AdjoinRootCarrier η 𝓜 c)] :
    ∃ (Θ : WittVector p (AdjoinRootCarrier η 𝓜 c)) (v : Φ → WittVector p (AdjoinRootCarrier η 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (polynomialLocalization η 𝓜 c) ∧
      WittTaylorExpansion.IsPointAux 𝓜 (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) Θ v := by
  have : CharP (AdjoinRootCarrier η 𝓜 c) p := charPAux ((adjoinRootAlgebraMap η 𝓜 c).comp C)
  have oneLeExpExp : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (AdjoinRootCarrier η 𝓜 c)),
      (evalDerivation (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) θ a).coeff 0 =
        evalDerivation (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticAux_56 η p s) (θ.coeff 0) a := by
    intro a θ
    have := elimEq WittVector.constantCoeff (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) θ a
    rw [wittVectorEqCoeff_10, wittVectorEq_21] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (derivationAux_2 (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) f).coeff 0 =
        derivationAux_2 (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticAux_56 η p s) f := by
    intro f
    have := wittVectorEqDerivation WittVector.constantCoeff (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) f
    rw [wittVectorEqCoeff_10, wittVectorEq_21] at this
    exact this
  obtain ⟨Θ, hΘ, hFrame4⟩ := WittTaylorExpansion.PolyMonicCond_2.natDegreeAux p (AdjoinRootCarrier η 𝓜 c) 1
    (𝓜.W.map (derivationAux_2 (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (polynomialLocalization η 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := oneLeExpExp 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (polynomialLocalization η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, evalDerivationEqZero] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := oneLeExpExp (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (polynomialLocalization η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (isUnitEvalDerivation η 𝓜 c hM hc))
  have hdl : IsUnit (derivationAux_2 (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) 𝓜.dl) := by
    apply isUnitAux_8
    rw [hat, ← wittVectorEqDerivation]
    exact isUnitDerivation η 𝓜 c
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * evalDerivation (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) Θ (𝓜.el f),
    (hFrame4 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
/-- 选取满足所列约束的 u。 -/ private theorem wittVectorEqInr [Nontrivial (AdjoinRootCarrier η 𝓜 c)] :
    ∃ u : η → (WittVector p (AdjoinRootCarrier η 𝓜 c))ˣ,
      ∀ j k, (u j : WittVector p (AdjoinRootCarrier η 𝓜 c)).coeff k = adjoinRootAlgebraMap η 𝓜 c (X (Sum.inr j, k)) := by
  have : CharP (AdjoinRootCarrier η 𝓜 c) p := charPAux ((adjoinRootAlgebraMap η 𝓜 c).comp C)
  refine ⟨fun j => (isUnitAux_8
    (x := WittVector.mk p fun k => adjoinRootAlgebraMap η 𝓜 c (X (Sum.inr j, k)))
    (by rw [WittVector.coeff_mk]; exact isUnitInr η 𝓜 c j)).unit, fun j k => ?_⟩
  rw [IsUnit.unit_spec, WittVector.coeff_mk]
end Universal
section Point
variable {p : ℕ} [Fact p.Prime] {Φ η : Type}
/-- 给出代入值的等价表达式。 -/ private theorem depEqEval {ι S S' : Type} [CommRing S] [CommRing S'] [Algebra (PFC p) S'] {dep : ι → ℕ}
    (f : PFC p →+* S) (φ : S →+* S') (hf : algebraMap (PFC p) S' = φ.comp f) (z : Pt p ι S)
    (Q : psIdl (PFC p) dep) :
    ev (PFC p) dep (fun l => WittVector.map φ (z l)) Q =
      φ (eval₂ f (fun w => (z w.1.1).coeff w.1.2) Q) := by
  rw [MvPolynomial.eval₂_comp_left, ← hf]
  simp [ev, MvPolynomial.aeval_def, WittVector.map_coeff, Function.comp_def]
/-- 逐点证明含维特向量的等式。 -/ private theorem wittVectorEqElim {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A')
    (v : Pt p Φ A) (u : η → (WittVector p A)ˣ) :
    (fun l => WittVector.map φ (Sum.elim v (Sum.elim (fun j => (u j : WittVector p A))
      fun j => ((u j)⁻¹ : (WittVector p A)ˣ)) l)) =
    Sum.elim (fun f => WittVector.map φ (v f))
      (Sum.elim (fun j => (Units.map (WittVector.map φ).toMonoidHom (u j) : WittVector p A'))
        fun j => ((Units.map (WittVector.map φ).toMonoidHom (u j))⁻¹ : (WittVector p A')ˣ)) := by
  funext l
  rcases l with f | j | j <;> simp
end Point
section FilterH
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : BinGauss γ s Φ Unit) (c : γ → WittVector p (PFC p))
/-- 选取 F 等，使所列约束同时成立。 -/ private theorem injectiveNeZero_4 {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I)
    (hc : AevalCond_2 I c) {z : AdjoinRootCarrier η 𝓜 c} (hz : z ≠ 0) :
    ∃ (F : Type) (_ : Field F) (ψ : AdjoinRootCarrier η 𝓜 c →+* F),
      Function.Injective (ψ.comp (adjoinRootAlgebraMap η 𝓜 c)) ∧ ψ z ≠ 0 := by
  have hd : mvPolySubfield_2 η 𝓜 c ≠ 0 := by
    intro h
    have hsub : Subsingleton (LocalizationAwayCarrier_2 η 𝓜 c) :=
      IsLocalization.subsingleton (M := Submonoid.powers (mvPolySubfield_2 η 𝓜 c)) ⟨1, by simp [h]⟩
    apply hz
    have h10Aux : (1 : AdjoinRootCarrier η 𝓜 c) = 0 := by
      rw [← map_one (AdjoinRoot.of (polynomialLocalization η 𝓜 c)),
        ← map_zero (AdjoinRoot.of (polynomialLocalization η 𝓜 c)), Subsingleton.elim (1 : LocalizationAwayCarrier_2 η 𝓜 c) 0]
    rw [← mul_one z, h10Aux, mul_zero]
  have : IsDomain (LocalizationAwayCarrier_2 η 𝓜 c) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have hρ := injectiveAux_89 (polynomialLocalization η 𝓜 c) (𝓜.monic.1.map _)
  have hred := isReducedAdjoinRoot
    (h := (polynomialLocalization η 𝓜 c).map (algebraMap _ (FractionRing (LocalizationAwayCarrier_2 η 𝓜 c))))
    (separableAux_5 η 𝓜 c hM hc).map
  have hz' : adjoinRootAlgebraMap_2 (polynomialLocalization η 𝓜 c) z ≠ 0 := fun h =>
    hz (hρ (h.trans (map_zero _).symm))
  obtain ⟨Q, hQ, hzQ⟩ : ∃ Q : Ideal (AdjoinRoot ((polynomialLocalization η 𝓜 c).map
      (algebraMap _ (FractionRing (LocalizationAwayCarrier_2 η 𝓜 c))))), Q.IsPrime ∧
        adjoinRootAlgebraMap_2 (polynomialLocalization η 𝓜 c) z ∉ Q := by
    by_contra h
    push Not at h
    have hn : adjoinRootAlgebraMap_2 (polynomialLocalization η 𝓜 c) z ∈ nilradical _ := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      exact fun Q hQ => h Q hQ
    exact hz' (hred.eq_zero _ (mem_nilradical.mp hn))
  let L := AdjoinRoot ((polynomialLocalization η 𝓜 c).map (algebraMap _ (FractionRing (LocalizationAwayCarrier_2 η 𝓜 c))))
  let κ : L →+* FractionRing (L ⧸ Q) :=
    (algebraMap (L ⧸ Q) (FractionRing (L ⧸ Q))).comp (Ideal.Quotient.mk Q)
  refine ⟨FractionRing (L ⧸ Q), inferInstance, κ.comp (adjoinRootAlgebraMap_2 (polynomialLocalization η 𝓜 c)), ?_, ?_⟩
  · have e : ∀ a, (κ.comp (adjoinRootAlgebraMap_2 (polynomialLocalization η 𝓜 c))).comp (adjoinRootAlgebraMap η 𝓜 c) a =
        (κ.comp (AdjoinRoot.of _)) (algebraMap (LocalizationAwayCarrier_2 η 𝓜 c) (FractionRing (LocalizationAwayCarrier_2 η 𝓜 c))
          (algebraMap (MvPolySubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c) a)) := fun a => by
      simp only [adjoinRootAlgebraMap, RingHom.comp_apply]
      exact congrArg κ (adjoinRootEq_2 _ _)
    intro a b h
    rw [e, e] at h
    exact IsLocalization.injective (M := Submonoid.powers (mvPolySubfield_2 η 𝓜 c)) (LocalizationAwayCarrier_2 η 𝓜 c)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
      (IsFractionRing.injective (LocalizationAwayCarrier_2 η 𝓜 c) (FractionRing (LocalizationAwayCarrier_2 η 𝓜 c))
        ((κ.comp (AdjoinRoot.of _)).injective h))
  · intro h
    apply hzQ
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact IsFractionRing.injective (L ⧸ Q) (FractionRing (L ⧸ Q)) (h.trans (map_zero _).symm)
/-- 化简左端为 0。 -/ private theorem evalEqZero_68 {n : ℕ} (P : MatCoeffCarrier (PFC p) n (Φ ⊕ η ⊕ η))
    (hgen : ∀ (Ω : Type) [Field Ω] [Algebra (PFC p) Ω] T Θ (v : Pt p Φ Ω)
      (u : η → (WittVector p Ω)ˣ), IsPointWittVectorCond 𝓜 p c T Θ v →
      Function.Injective (ev (PFC p) (fun _ : Fin s => n) T) →
      ev (PFC p) _ (Sum.elim v (Sum.elim (fun j => u j)
        fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0)
    {wittVector_122 : WittVector p (AdjoinRootCarrier η 𝓜 c)} {elimInr_9 : Φ → WittVector p (AdjoinRootCarrier η 𝓜 c)}
    (hU : WittTaylorExpansion.IsPointAux 𝓜 (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) wittVector_122 elimInr_9)
    (spanUniv_9 : η → (WittVector p (AdjoinRootCarrier η 𝓜 c))ˣ) {F : Type} [Field F] (ψ : AdjoinRootCarrier η 𝓜 c →+* F)
    (hψ : Function.Injective (ψ.comp (adjoinRootAlgebraMap η 𝓜 c))) :
    ψ (eval₂ ((adjoinRootAlgebraMap η 𝓜 c).comp C) (fun w => (Sum.elim elimInr_9 (Sum.elim
      (fun j => (spanUniv_9 j : WittVector p _)) fun j => ((spanUniv_9 j)⁻¹ : (WittVector p (AdjoinRootCarrier η 𝓜 c))ˣ))
        w.1.1).coeff w.1.2) P) = 0 := by
  let _ : Algebra (PFC p) F := (ψ.comp ((adjoinRootAlgebraMap η 𝓜 c).comp C)).toAlgebra
  let emb : inrE (fun _ : Fin s => n) → (Fin s ⊕ η) × ℕ := fun w => (Sum.inl w.1.1, w.1.2)
  have hembAux : Function.Injective emb := by
    intro a b h
    simp only [emb, Prod.mk.injEq, Sum.inl.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  have htRank : ∀ Q' : MatCoeffCarrier (PFC p) n (Fin s),
      ev (PFC p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (wittVector_32 η 𝓜 c i)) Q' =
        ψ (adjoinRootAlgebraMap η 𝓜 c (rename emb Q')) := by
    intro Q'
    rw [depEqEval ((adjoinRootAlgebraMap η 𝓜 c).comp C) ψ rfl]
    congr 1
    calc eval₂ ((adjoinRootAlgebraMap η 𝓜 c).comp C) (fun w => (wittVector_32 η 𝓜 c w.1.1).coeff w.1.2) Q'
        = eval₂ ((adjoinRootAlgebraMap η 𝓜 c).comp C) ((adjoinRootAlgebraMap η 𝓜 c ∘ X) ∘ emb) Q' := rfl
      _ = eval₂ ((adjoinRootAlgebraMap η 𝓜 c).comp C) (adjoinRootAlgebraMap η 𝓜 c ∘ X) (rename emb Q') :=
        (eval₂_rename _ _ _ _).symm
      _ = adjoinRootAlgebraMap η 𝓜 c (eval₂ C X (rename emb Q')) := (eval₂_comp_left _ _ _ _).symm
      _ = adjoinRootAlgebraMap η 𝓜 c (rename emb Q') := by rw [eval₂_eta]
  have hinj : Function.Injective
      (ev (PFC p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (wittVector_32 η 𝓜 c i))) := by
    intro a b h
    rw [htRank, htRank] at h
    exact rename_injective emb hembAux (hψ h)
  have hptAux := isPoint 𝓜 (WittVector.map ψ) hU
  have e1 : WittVector.map ψ ∘ wittVector_31 η 𝓜 c =
      fun g => WittVector.map (algebraMap (PFC p) F) (c g) := by
    funext g; ext j; simp [wittVector_31, WittVector.map_coeff, RingHom.algebraMap_toAlgebra]
  rw [e1] at hptAux
  have h0 := hgen F (fun i => WittVector.map ψ (wittVector_32 η 𝓜 c i)) (WittVector.map ψ wittVector_122)
    (fun f => WittVector.map ψ (elimInr_9 f))
    (fun j => Units.map (WittVector.map ψ).toMonoidHom (spanUniv_9 j)) hptAux hinj
  rw [← wittVectorEqElim, depEqEval ((adjoinRootAlgebraMap η 𝓜 c).comp C) ψ rfl] at h0
  exact h0
end FilterH
/-- 证明条件 ModelPrimeCond_2。 -/ theorem subsingletonOrNontrivial : ModelPrimeCond_2 := by
  intro γ Φ η _ s 𝓜 I hM p _ n c P hc _ hgen S _ _ T Θ v u hptAux
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have : CharP S p := charPAux (algebraMap (PFC p) S)
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (PFC p) S) (c g)
  have hpt' : WittTaylorExpansion.IsPointAux 𝓜 cS T Θ v := hptAux
  let β₀ : MvPolySubfieldCarrier p s η →+* S := eval₂Hom (algebraMap (PFC p) S) fun ijA =>
    (Sum.elim T (fun j => (u j : WittVector p S)) ijA.1).coeff ijA.2
  have integerAux_18 : β₀ ∘ coeffAux_3 η (s := s) c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, coeffAux_3, cS, WittVector.map_coeff]
  have hCStrictBound : β₀ ∘ arithmeticAux_56 η p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, arithmeticAux_56]
  have hSqrtBound_3 : IsUnit (β₀ (mvPolySubfield_2 η 𝓜 c)) := by
    change IsUnit (β₀ (derivationAux_2 (coeffAux_3 η (s := s) c) (arithmeticAux_56 η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0)))
    rw [map_mul, wittVectorEqDerivation, integerAux_18, hCStrictBound, ← wittVectorEqDerivation, map_prod]
    refine (hpt'.1.map _).mul (IsUnit.prod_univ_iff.mpr fun j => ?_)
    have := (u j).isUnit.map (WittVector.constantCoeff (p := p) (R := S))
    simpa [β₀] using this
  let μ : LocalizationAwayCarrier_2 η 𝓜 c →+* S := IsLocalization.Away.lift (mvPolySubfield_2 η 𝓜 c) hSqrtBound_3
  have hμ : μ.comp (algebraMap (MvPolySubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ hSqrtBound_3
  have oneLeExpExp : (polynomialLocalization η 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [evalEqEvalDerivation, hμ, integerAux_18, hCStrictBound]
    have := elimEq WittVector.constantCoeff cS T Θ 𝓜.W
    rw [hpt'.2.1, map_zero] at this
    exact this.symm
  let φ : AdjoinRootCarrier η 𝓜 c →+* S := AdjoinRoot.lift μ (Θ.coeff 0) oneLeExpExp
  have hφ : ∀ a, φ (adjoinRootAlgebraMap η 𝓜 c a) = β₀ a := fun a => by
    simp only [φ, adjoinRootAlgebraMap, RingHom.comp_apply, AdjoinRoot.lift_of]
    exact RingHom.congr_fun hμ a
  have : Nontrivial (AdjoinRootCarrier η 𝓜 c) := φ.domain_nontrivial
  obtain ⟨wittVector_122, elimInr_9, hFrame4, hU⟩ := wittVectorEqAdjoinRoot η 𝓜 c hM hc
  obtain ⟨spanUniv_9, hUBound_3⟩ := wittVectorEqInr η 𝓜 c
  have hP : WittVector.map φ ∘ wittVector_31 η 𝓜 c = cS := by
    funext g; ext j; simp [wittVector_31, cS, WittVector.map_coeff, hφ, β₀]
  have hC : WittVector.map φ ∘ wittVector_32 η 𝓜 c = T := by
    funext i; ext j; simp [wittVector_32, WittVector.map_coeff, hφ, β₀]
  have hS' := isPoint 𝓜 (WittVector.map φ) hU
  rw [hP, hC] at hS'
  have hΘ : WittVector.map φ wittVector_122 = Θ := by
    refine bEqA (𝓜.W.map (derivationAux_2 cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact hpt'.2.1
    · rw [Polynomial.eval_map]; exact hS'.2.1
    · simp only [WittVector.map_coeff, hFrame4, φ, AdjoinRoot.lift_root]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have hcSImpl : AevalCond_2 I cS := mvPolyAeval_2 (WittVector.map (algebraMap (PFC p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v hcSImpl hpt'.1 hpt'.2.1 hpt'.2.2).1).map
        WittVector.constantCoeff
  have hvAux : (fun f => WittVector.map φ (elimInr_9 f)) = v := by
    funext f
    apply hpt'.1.mul_left_cancel
    rw [hpt'.2.2 f]
    have := hS'.2.2 f
    rw [hΘ] at this
    exact this
  have hu : ∀ j, Units.map (WittVector.map φ).toMonoidHom (spanUniv_9 j) = u j := fun j => by
    ext k
    simp [WittVector.map_coeff, hUBound_3, hφ, β₀]
  have hf : algebraMap (PFC p) S = φ.comp ((adjoinRootAlgebraMap η 𝓜 c).comp C) := by
    ext k; simp [hφ, β₀]
  have e : (Sum.elim v (Sum.elim (fun j => (u j : WittVector p S))
      fun j => ((u j)⁻¹ : (WittVector p S)ˣ)) : Pt p (Φ ⊕ η ⊕ η) S) =
      fun l => WittVector.map φ (Sum.elim elimInr_9 (Sum.elim (fun j => (spanUniv_9 j : WittVector p _))
        fun j => ((spanUniv_9 j)⁻¹ : (WittVector p (AdjoinRootCarrier η 𝓜 c))ˣ)) l) := by
    rw [wittVectorEqElim, hvAux]
    simp only [hu]
  rw [e, depEqEval ((adjoinRootAlgebraMap η 𝓜 c).comp C) φ hf _ P]
  refine (congrArg φ ?_).trans (map_zero φ)
  by_contra hz
  obtain ⟨F, _, ψ, hψ, hDivNeZeroDistinct_2⟩ := injectiveNeZero_4 η 𝓜 c hM hc hz
  exact hDivNeZeroDistinct_2 (evalEqZero_68 η 𝓜 c P hgen hU spanUniv_9 ψ hψ)
end Arithmetic.V.SubIffFam
end
end

end

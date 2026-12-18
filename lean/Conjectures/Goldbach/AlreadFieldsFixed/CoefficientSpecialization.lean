import Conjectures.Goldbach.AlreadFieldsFixed.DegreeAndPlaceMultiplicities
import Conjectures.Goldbach.AlreadFieldsFixed.WeightedVanishingIndex
import Conjectures.Goldbach.AlreadFieldsFixed.ProductsInPositiveCharacteristic
import Conjectures.Goldbach.AlreadFieldsFixed.PrimeSpecialization

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 将系数映射特化，比较矩阵的线性相关性和张成空间维数。 -/

/- P.M24978 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree.MapCoeffCoeffXTheory
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]
/-- 逐点定义该量。 -/
abbrev ArithFixedDegreeCarrier_3 (m : ℕ) (S ν κ : Type) [CommRing S] (A : Finset κ) : Type :=
  psIdl (psIdl S fun _ : ν × A => m + 1) fun _ : κ => m + 1
/-- 按条件分段定义wittVector_49。 -/
def wittVector_49 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (q : ν × A) :
    WittVector p (psIdl S fun _ : ν × A => m + 1) :=
  WittVector.mk p fun j => if h : j < m + 1 then X ⟨(q, j), h⟩ else C
      ((pderivAux p ρ x v A q).coeff j)
/-- 逐点定义specialise。 -/
def specialise (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    (psIdl S fun _ : ν × A => m + 1) →ₐ[S] S :=
  aeval fun q => (pderivAux p ρ x v A q.1.1).coeff q.1.2
/-- 以求和定义wittVector_51。 -/
def wittVector_51 (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector p (ArithFixedDegreeCarrier_3 m S ν κ A) :=
  ∑ a, WittVector.map (algebraMap S _) (v l a) * aevalId p (fun _ : κ => m + 1) _ a
/-- 以求和定义elimWittVector_2。 -/
def elimWittVector_2 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    Pt p (σ ⊕ ν) (ArithFixedDegreeCarrier_3 m S ν κ A) :=
  Sum.elim (fun s => wittVector_51 v A (.inl s)) fun i =>
    (eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l) +
        wittVector_51 v A l) (ρ i) -
      eval₂ (WittVector.map (algebraMap K _))
          (fun l => WittVector.map (algebraMap S _) (x l)) (ρ i) -
      ∑ l, eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l))
        (pderiv l (ρ i)) * wittVector_51 v A l) +
    ∑ a ∈ Aᶜ, (∑ l, eval₂ (WittVector.map (algebraMap K _))
        (fun l => WittVector.map (algebraMap S _) (x l)) (pderiv l (ρ i)) *
          WittVector.map (algebraMap S _) (v l a)) * aevalId p (fun _ : κ => m + 1) _ a +
    ∑ a : A, WittVector.map C (wittVector_49 (m := m) ρ x v A (i, a)) *
      aevalId p (fun _ : κ => m + 1) _ a
/-- 改写后证明WittVector.map恒等式。 -/
private theorem map_eval₂ {R T U ι : Type} [CommRing R] [CommRing T] [CommRing U] (f : R →+* T)
    (g : T →+* U) (z : ι → WittVector p T) (P : MvPolynomial ι (WittVector p R)) :
    WittVector.map g (eval₂ (WittVector.map f) z P) =
      eval₂ (WittVector.map (g.comp f)) (fun l => WittVector.map g (z l)) P := by
  rw [eval₂_comp_left]
  congr 1
/-- 用外延性验证和式恒等式。 -/
private theorem algebraMapEq_257 :
    (C : S →+* psIdl S fun _ : κ => m + 1).comp (algebraMap K S) =
      algebraMap K (psIdl S fun _ : κ => m + 1) := by
  refine RingHom.ext fun k => ?_
  simp [MvPolynomial.algebraMap_apply]
/-- 改写后证明specialise恒等式。 -/
private theorem specialiseAux (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (s : S) :
    (specialise (m := m) ρ x v A).toRingHom (C s) = s := by
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, specialise, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
/-- 用外延性验证MvPolynomial.map恒等式。 -/
private theorem mvPolySpecialise (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    (MvPolynomial.map (specialise (m := m) ρ x v A).toRingHom).comp
        (algebraMap K (ArithFixedDegreeCarrier_3 m S ν κ A)) = algebraMap K (psIdl S fun _ : κ => m + 1) := by
  refine RingHom.ext fun k => ?_
  rw [RingHom.comp_apply, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, map_C,
    specialiseAux, MvPolynomial.algebraMap_apply]
/-- 用外延性验证WittVector.map恒等式。 -/
private theorem wittVectorEq_17 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (s : WittVector p S) :
    WittVector.map (MvPolynomial.map (specialise (m := m) ρ x v A).toRingHom)
      (WittVector.map (algebraMap S (ArithFixedDegreeCarrier_3 m S ν κ A)) s) = WittVector.map C s := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, MvPolynomial.algebraMap_apply,
    MvPolynomial.algebraMap_eq, map_C, specialiseAux, WittVector.map_coeff]
/-- 用外延性验证和式恒等式。 -/
private theorem wittEqEval2 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (a : κ) :
    WittVector.map (MvPolynomial.map (specialise (m := m) ρ x v A).toRingHom)
      (aevalId p (fun _ : κ => m + 1) (psIdl S fun _ : ν × A => m + 1) a) =
        aevalId p (fun _ : κ => m + 1) S a := by
  refine WittVector.ext fun n => ?_
  simp only [WittVector.map_coeff, aevalId, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _
/-- 用外延性验证和式恒等式。 -/
private theorem wittVectorMvPoly_5 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (q : ν × A) :
    WittVector.map (MvPolynomial.map (specialise (m := m) ρ x v A).toRingHom)
      (WittVector.map (C : (psIdl S fun _ : ν × A => m + 1) →+* ArithFixedDegreeCarrier_3 m S ν κ A)
        (wittVector_49 (m := m) ρ x v A q)) =
        WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1) (pderivAux p ρ x v A q) := by
  refine WittVector.ext fun n => ?_
  simp only [WittVector.map_coeff, wittVector_49, WittVector.coeff_mk, map_C]
  congr 1
  split_ifs with h
  · rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, specialise]
    exact aeval_X _ _
  · rw [specialiseAux]
/-- 化简后证明WittVector.map恒等式。 -/
private theorem wittVectorMvPoly_8 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector.map (MvPolynomial.map (specialise (m := m) ρ x v A).toRingHom)
      (wittVector_51 (m := m) v A l) = wittVectorAevalEq_5 p m v l := by
  simp only [wittVector_51, wittVectorAevalEq_5, map_sum, map_mul, wittVectorEq_17, wittEqEval2]
/-- 改写后证明和式恒等式。 -/
private theorem wittVectorEqEval_3 (x : Pt p (σ ⊕ ν) S) (P : MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1) (mvPolyWittVector p K x P) =
      eval₂ (WittVector.map (algebraMap K (psIdl S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l)) P := by
  rw [Arithmetic.submoduleMatrix.RationalPointAux.mvPolyWittVector, coe_eval₂Hom, map_eval₂, algebraMapEq_257]
/-- 化简后证明evalWittVector_3恒等式。 -/
private theorem inlEq_70 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (s : σ) :
    evalWittVector_3 p m ρ x v (.inl s) = wittVectorAevalEq_5 p m v (.inl s) := by
  simp [evalWittVector_3, mvPolyWittVector_8]
/-- 用外延性验证evalWittVector_3恒等式。 -/
private theorem inrEqEval (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (i : ν) :
    evalWittVector_3 p m ρ x v (.inr i) =
      eval₂ (WittVector.map (algebraMap K (psIdl S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l) + wittVectorAevalEq_5 p m v l) (ρ i) -
      WittVector.map C (mvPolyWittVector p K x (ρ i)) := by
  have key := congrArg (fun f => f (ρ i)) (MvPolynomial.ringHom_ext
      (f := (eval₂Hom (WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1)) (wittVectorAevalEq_5 p m v)).comp
        ((aeval (fun l => C (x l) + X l)).toRingHom.comp
          (MvPolynomial.map (WittVector.map (algebraMap K S)))))
      (g := eval₂Hom (WittVector.map (algebraMap K (psIdl S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l) + wittVectorAevalEq_5 p m v l)) ?_ ?_)
  · simp only [evalWittVector_3, mvPolyWittVector_8, Sum.elim_inr, eval₂_sub, eval₂_C]
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coe_eval₂Hom] at key
    rw [key]
  · intro a
    simp only [RingHom.coe_comp, Function.comp_apply, map_C, AlgHom.coe_toRingHom, aeval_C,
      coe_eval₂Hom, eval₂_C, algebraMap_eq]
    refine WittVector.ext fun n => ?_
    simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
  · intro l
    simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, aeval_X,
      coe_eval₂Hom, eval₂_X, eval₂_add, eval₂_C]
/-- 改写后证明idlEqP恒等式。 -/
private theorem finsuppEq_89 {ι : Type} (d : ProjH fun _ : ι => m + 1) :
    idlEqP p (1 : ι → ℝ) d =
      ((Finsupp.weight (fun q : inrE fun _ : ι => m + 1 => p ^ q.1.2) d : ℕ) : ℝ) / p ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, natBd, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div,
    nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]
/-- 改写后证明WittVector.map恒等式。 -/
theorem wittVectorMvPoly_7 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector.map (MvPolynomial.map (specialise (m := m) ρ x v A).toRingHom)
      (elimWittVector_2 ρ x v A l) = evalWittVector_3 p m ρ x v l := by
  cases l with
  | inl s =>
    simp only [elimWittVector_2, Sum.elim_inl]
    rw [wittVectorMvPoly_8, inlEq_70]
  | inr i =>
    rw [inrEqEval]
    simp only [elimWittVector_2, Sum.elim_inr, map_add, map_sub, map_sum, map_mul, map_eval₂,
      mvPolySpecialise, wittVectorEq_17, wittVectorMvPoly_8, wittEqEval2, wittVectorMvPoly_5,
      ← wittVectorEqEval_3, pderivAux]
    have hsum : ∑ l, WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1)
          (mvPolyWittVector p K x (pderiv l (ρ i))) * wittVectorAevalEq_5 p m v l =
        ∑ a ∈ Aᶜ, (∑ l, WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1)
          (mvPolyWittVector p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            aevalId p (fun _ : κ => m + 1) S a +
        ∑ a : A, (∑ l, WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1)
          (mvPolyWittVector p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            aevalId p (fun _ : κ => m + 1) S a := by
      rw [Finset.sum_coe_sort A (fun a => (∑ l, WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1)
          (mvPolyWittVector p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            aevalId p (fun _ : κ => m + 1) S a), Finset.sum_compl_add_sum]
      simp only [wittVectorAevalEq_5, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [hsum]
    abel
/-- 逐点验证系数恒等式。 -/
theorem monomialEqSpecialise (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (I' : ProjH fun _ : σ ⊕ ν => m + 1) (I : ProjH fun _ : κ => m + 1) :
    (ev S (fun _ : σ ⊕ ν => m + 1) (evalWittVector_3 p m ρ x v) (monomial I' 1)).coeff I =
      specialise ρ x v A ((ev (psIdl S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1)
        (elimWittVector_2 ρ x v A) (monomial I' 1)).coeff I) := by
  have hN := funext (wittVectorMvPoly_7 (m := m) ρ x v A)
  rw [← hN]
  have htRank : ev S (fun _ : σ ⊕ ν => m + 1) (fun l =>
      WittVector.map (MvPolynomial.map (specialise (m := m) ρ x v A).toRingHom)
        (elimWittVector_2 (m := m) ρ x v A l)) (monomial I' 1) =
      MvPolynomial.map (specialise (m := m) ρ x v A).toRingHom
        (ev (psIdl S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (elimWittVector_2 ρ x v A)
          (monomial I' 1)) := by
    simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod, map_prod, map_pow,
      WittVector.map_coeff]
  rw [htRank, coeff_map]
  rfl
/-- 整理多项式得属于submodAux_201。 -/
theorem specialiseMemSubmod (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (P : ℕ → Prop) (J : Submodule K S) (f : psIdl S fun _ : ν × A => m + 1)
    (hf : ∀ d, f.coeff d ≠ 0 →
      P (Finsupp.weight (fun q : inrE fun _ : ν × A => m + 1 => p ^ q.1.2) d) ∧ f.coeff d ∈ J) :
    specialise ρ x v A f ∈ ⨆ (U : ℕ) (_ : P U), submodAux_201 p m ρ x v A U * J := by
  classical
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨hP, hJA⟩ := hf d (mem_support_iff.1 hd)
  refine Submodule.mem_iSup_of_mem
    (Finsupp.weight (fun q : inrE fun _ : ν × A => m + 1 => p ^ q.1.2) d)
    (Submodule.mem_iSup_of_mem hP ?_)
  have hmonAux : specialise ρ x v A (monomial d (f.coeff d)) =
      ev K (fun _ : ν × A => m + 1) (pderivAux p ρ x v A) (monomial d 1) * f.coeff d := by
    simp only [specialise, ev, aeval_monomial, map_one, one_mul, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  rw [hmonAux]
  refine Submodule.mul_mem_mul (Submodule.mem_map_of_mem ?_) hJA
  have hdegAux := finsuppEq_89 (p := p) d
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [smDep3, mem_restrictSupport_iff]
    intro a ha
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha))
    rw [Set.mem_setOf_eq, hdegAux]
  · rw [smDep, mem_restrictSupport_iff]
    intro a ha
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha))
    rw [Set.mem_setOf_eq, hdegAux]
end Frame
end Arithmetic.FixedDegree.MapCoeffCoeffXTheory
end
noncomputable section
namespace Arithmetic.FixedDegree.MapCoeffCoeffXTheory
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
/-- 按条件分段定义submodAux_277。 -/
private def submodAux_277 (K S : Type) [Field K] [CommRing S] [Algebra K S] (n : ℤ) (U : ℕ) :
    Submodule K S :=
  if 0 ≤ n + (U : ℤ) then ⊤ else ⊥
section wittVector_128
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
/-- 分情形证明mvPolyAux_29。 -/
private theorem submodUnfold (p m : ℕ) (μ : Type) :
    SubmodMonoMonotoneErwData (mvPolyAux_29 (μ := μ) p m (submodAux_277 K S)) := by
  apply mvPolyAux_188
  · intro U a b hab
    unfold submodAux_277
    by_cases h : 0 ≤ a + (U : ℤ)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact bot_le
  · simp [submodAux_277]
  · intro a b U U'
    unfold submodAux_277
    by_cases h : 0 ≤ a + b + ((U + U' : ℕ) : ℤ)
    · rw [if_pos h]
      exact le_top
    · rw [if_neg h]
      by_cases ha : 0 ≤ a + (U : ℤ)
      · have hb : ¬ 0 ≤ b + (U' : ℤ) := by push_cast at h; omega
        rw [if_neg hb, Submodule.mul_bot]
      · rw [if_neg ha, Submodule.bot_mul]
/-- 改写后证明属于mvPolyAux_29。 -/
private theorem fMemSubmod_9 {p m : ℕ} {μ : Type} {n : ℤ} (hn : 0 ≤ n)
    (f : psIdl S fun _ : μ => m + 1) : f ∈ mvPolyAux_29 p m (submodAux_277 K S) n := by
  refine fun d => ?_
  unfold submodAux_277
  rw [if_pos (by positivity)]
  exact Submodule.mem_top
/-- 由hf推出幂非负。 -/
private theorem finsuppNonneg_2 {p m : ℕ} {μ : Type} {n : ℤ} {f : psIdl S fun _ : μ => m + 1}
    (hf : f ∈ mvPolyAux_29 p m (submodAux_277 K S) n) {d : ProjH fun _ : μ => m + 1} (hd : f.coeff d ≠ 0) :
    0 ≤ n + (Finsupp.weight (fun v : inrE fun _ : μ => m + 1 => p ^ v.1.2) d : ℤ) := by
  have h := hf d
  unfold submodAux_277 at h
  split_ifs at h with h'
  · exact h'
  · exact absurd ((Submodule.mem_bot K).1 h) hd
/-- 分情形证明属于mvPolyAux_29。 -/
private theorem addMemSubmod_5 {p m : ℕ} {μ : Type} (w : inrE fun _ : μ => m + 1) {n : ℤ}
    (hn : 0 ≤ n + (p : ℤ) ^ w.1.2) :
    (X w : psIdl S fun _ : μ => m + 1) ∈ mvPolyAux_29 p m (submodAux_277 K S) n := by
  classical
  refine fun e => ?_
  by_cases he : Finsupp.single w 1 = e
  · subst he
    unfold submodAux_277
    rw [if_pos]
    · exact Submodule.mem_top
    · simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using hn
  · rw [MvPolynomial.coeff_X, if_neg he]
    exact zero_mem _
end wittVector_128
/-- 分情形证明幂恒等式。 -/
private theorem finsuppEqIndex_3 {p m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (A : Finset κ) (I : ProjH fun _ : κ => m + 1) :
    Finsupp.weight (fun w : inrE fun _ : κ => m + 1 =>
        (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2) I =
      (index p m Γ I : ℤ) + ((∑ a ∈ Aᶜ, domDeg p I a : ℕ) : ℤ) := by
  simp only [index, domDeg, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Aᶜ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq]
  by_cases ha : w.1.1 ∈ A
  · rw [if_pos ha, if_neg (by simpa using ha)]
    push_cast
    ring
  · rw [if_neg ha, if_pos (by simpa using ha)]
    push_cast
    ring
/-- 由整数约束推出幂恒等式。 -/
private theorem mulEqIndex {p m : ℕ} {σ ν : Type} [Fintype ν] [DecidableEq σ]
    [DecidableEq ν] {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ) (I' : ProjH fun _ : σ ⊕ ν => m + 1) :
    Finsupp.weight (fun w : inrE fun _ : σ ⊕ ν => m + 1 => (p : ℤ) ^ w.1.2 *
        ((Sum.elim (fun _ => (Γ : ℤ)) (fun _ => (Γ : ℤ) + 1) : σ ⊕ ν → ℤ) w.1.1 - 2 * w.1.2)) I' =
      (index p m Γ I' : ℤ) + ((∑ i, domDeg p I' (Sum.inr i) : ℕ) : ℤ) := by
  simp only [index, domDeg, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  obtain ⟨⟨l, j⟩, hj⟩ := w
  cases l with
  | inl s => simp
  | inr i =>
    simp only [Sum.elim_inr, Sum.inr.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast
    ring
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]
/-- 分情形证明和式的上界。 -/
theorem idxBd [DecidableEq σ] [DecidableEq ν] (hSub : PhaseSurjectiveSurjectivePhaseData) {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : ProjH fun _ : σ ⊕ ν => m + 1)
    (I : ProjH fun _ : κ => m + 1) (d : ProjH fun _ : ν × A => m + 1)
    (h : ((ev (psIdl S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (elimWittVector_2 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    index p m Γ I' + ∑ i, domDeg p I' (Sum.inr i) ≤ index p m Γ I + ∑ a ∈ Aᶜ, domDeg p I a +
      Finsupp.weight (fun q : inrE fun _ : ν × A => m + 1 => p ^ q.1.2) d := by
  let Φ : ℤ → Submodule K (psIdl S fun _ : ν × A => m + 1) := mvPolyAux_29 p m (submodAux_277 K S)
  have hΦ : SubmodMonoMonotoneErwData Φ := submodUnfold p m (ν × A)
  let ω : (inrE fun _ : κ => m + 1) → ℤ := fun w =>
    (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2
  let γ : σ ⊕ ν → ℤ := Sum.elim (fun _ => (Γ : ℤ)) fun _ => (Γ : ℤ) + 1
  have hC : ∀ s : WittVector p (psIdl S fun _ : ν × A => m + 1),
      smCompletion p m Φ ω 0 (WittVector.map (C : _ →+* ArithFixedDegreeCarrier_3 m S ν κ A) s) := fun s =>
    smCompletion.algebraMapEq_31 s fun j _ => fMemSubmod_9 (by
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      linarith) _
  have hS : ∀ s : WittVector p S, smCompletion p m Φ ω 0
      (WittVector.map (algebraMap S (ArithFixedDegreeCarrier_3 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap S (ArithFixedDegreeCarrier_3 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap S (psIdl S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have hK : ∀ s : WittVector p K, smCompletion p m Φ ω 0
      (WittVector.map (algebraMap K (ArithFixedDegreeCarrier_3 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap K (ArithFixedDegreeCarrier_3 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap K (psIdl S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have hSubmodCompletionEqBy : ∀ a ∈ A, smCompletion p m Φ ω Γ (aevalId p (fun _ : κ => m + 1)
      (psIdl S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine smCompletion.aevalId hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_pos ha, add_zero]
  have hSubmodCompletionEqBy_2 : ∀ a ∉ A, smCompletion p m Φ ω (Γ + 1)
      (aevalId p (fun _ : κ => m + 1) (psIdl S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine smCompletion.aevalId hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_neg ha]
    exact le_of_eq (by ring)
  have eReal_12 : ∀ a, smCompletion p m Φ ω Γ (aevalId p (fun _ : κ => m + 1) (psIdl S fun _ : ν × A => m + 1) a) := by
    intro a
    by_cases ha : a ∈ A
    · exact hSubmodCompletionEqBy a ha
    · exact smCompletion.mono hΦ (by omega) (hSubmodCompletionEqBy_2 a ha)
  have hClosedBallCons : ∀ l, smCompletion p m Φ ω Γ (wittVector_51 v A l) := by
    intro l
    refine smCompletion.mprA hSub hΦ _ _ fun a _ => ?_
    exact smCompletion.mono hΦ (by omega) (smCompletion.mul hSub hΦ (hS (v l a)) (eReal_12 a))
  have hx : ∀ l, smCompletion p m Φ ω 0 (WittVector.map (algebraMap S (ArithFixedDegreeCarrier_3 m S ν κ A)) (x l)) :=
      fun l => hS _
  have hSubmodCompletionWitt : ∀ q, smCompletion p m Φ ω 1 (WittVector.map (C : _ →+* ArithFixedDegreeCarrier_3 m S ν κ A)
      (wittVector_49 (m := m) ρ x v A q)) := by
    intro q
    refine smCompletion.algebraMapEq_31 _ fun j hj => ?_
    have hj' : j < m + 1 := by omega
    simp only [wittVector_49, WittVector.coeff_mk, dif_pos hj']
    refine addMemSubmod_5 _ ?_
    show (0 : ℤ) ≤ _ + (p : ℤ) ^ j
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    nlinarith
  have hEvalGtElim : ∀ l, smCompletion p m Φ ω (γ l) (elimWittVector_2 ρ x v A l) := by
    rintro (s | i)
    · exact hClosedBallCons (.inl s)
    · have hT := (smCompletion.eval10 hSub hΦ (WittVector.map (algebraMap K (ArithFixedDegreeCarrier_3 m S ν κ A)))
        (fun l => WittVector.map (algebraMap S (ArithFixedDegreeCarrier_3 m S ν κ A)) (x l)) (wittVector_51 v A) hK hx
        (Int.natCast_nonneg Γ) hClosedBallCons (ρ i)).2
      show smCompletion p m Φ ω ((Γ : ℤ) + 1) (_ + _ + _)
      refine (smCompletion.add hSub hΦ (smCompletion.add hSub hΦ (smCompletion.mono hΦ (by omega) hT) ?_).1 ?_).1
      · refine smCompletion.mprA hSub hΦ _ _ fun a ha => ?_
        have h0 : smCompletion p m Φ ω 0 (∑ l, eval₂ (WittVector.map (algebraMap K (ArithFixedDegreeCarrier_3 m S ν κ A)))
            (fun l => WittVector.map (algebraMap S (ArithFixedDegreeCarrier_3 m S ν κ A)) (x l)) (pderiv l (ρ i)) *
              WittVector.map (algebraMap S (ArithFixedDegreeCarrier_3 m S ν κ A)) (v l a)) :=
          smCompletion.mprA hSub hΦ _ _ fun l _ =>
            smCompletion.mono hΦ (by omega) (smCompletion.mul hSub hΦ (smCompletion.eval hSub hΦ _ _ hK hx _) (hS _))
        exact smCompletion.mono hΦ (by omega) (smCompletion.mul hSub hΦ h0 (hSubmodCompletionEqBy_2 a (Finset.mem_compl.1 ha)))
      · refine smCompletion.mprA hSub hΦ _ _ fun a _ => ?_
        exact smCompletion.mono hΦ (by omega) (smCompletion.mul hSub hΦ (hSubmodCompletionWitt (i, a)) (hSubmodCompletionEqBy a a.2))
  have hM := smCompletion.monomialMemFinsupp hSub hΦ γ (elimWittVector_2 ρ x v A) hEvalGtElim I' I
  have h0 := finsuppNonneg_2 hM h
  rw [finsuppEqIndex_3 hΓ A I, mulEqIndex hΓ I'] at h0
  omega
end Arithmetic.FixedDegree.MapCoeffCoeffXTheory
end
end

/- P.M53921 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree.MapCoeffCoeffXTheory
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
section CoeffH
variable {K S μ : Type} [Field K] [CommRing S] [Algebra K S]
/-- 按条件分段定义submodAux_487。 -/
def submodAux_487 (L : ℤ) (n : ℤ) (U : ℕ) : Submodule K S :=
  if L * U ≤ n then ⊤ else ⊥
/-- 由定义得属于mvPolyAux_29。 -/
private theorem mvPolyIffCoeff {p m : ℕ} {Ψ : ℤ → ℕ → Submodule K S} {n : ℤ}
    {f : psIdl S fun _ : μ => m + 1} :
    f ∈ mvPolyAux_29 p m Ψ n ↔
      ∀ d, f.coeff d ∈ Ψ n (Finsupp.weight (fun v : inrE fun _ : μ => m + 1 => p ^ v.1.2) d) :=
  Iff.rfl
/-- 由线性关系推出mvPolyAux_29。 -/
theorem mvPolyAux_637 (p m : ℕ) (L : ℤ) :
    SubmodMonoMonotoneErwData (mvPolyAux_29 (μ := μ) p m (submodAux_487 (K := K) (S := S) L)) := by
  refine mvPolyAux_188 (fun U a b hab => ?_) ?_ (fun a b U U' => ?_)
  · unfold submodAux_487
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hab) h2
    · exact bot_le
    · exact le_rfl
  · simp [submodAux_487]
  · unfold submodAux_487
    split_ifs with h1 h2 h3 <;> simp_all
    push_cast
    linarith
/-- 改写后证明属于mvPolyAux_29。 -/
theorem mvPolyMembership_4 {p m : ℕ} {L n : ℤ} (hn : 0 ≤ n) (s : S) :
    (C s : psIdl S fun _ : μ => m + 1) ∈ mvPolyAux_29 p m (submodAux_487 (K := K) L) n := by
  classical
  rw [mvPolyIffCoeff]
  intro d
  rw [coeff_C]
  split_ifs with h
  · subst h
    simp [submodAux_487, hn]
  · exact zero_mem _
/-- 改写后证明属于mvPolyAux_29。 -/
theorem mvPolyMembership_3 {p m : ℕ} {L n : ℤ} (v : inrE fun _ : μ => m + 1)
    (hn : L * p ^ v.1.2 ≤ n) :
    (X v : psIdl S fun _ : μ => m + 1) ∈ mvPolyAux_29 p m (submodAux_487 (K := K) L) n := by
  classical
  rw [mvPolyIffCoeff]
  intro d
  rw [coeff_X']
  split_ifs with h
  · subst h
    simp [submodAux_487, Finsupp.weight_single, hn]
  · exact zero_mem _
end CoeffH
section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]
/-- 按条件分段定义该量。 -/
def arithmeticFixedDegree_21 (A : Finset κ) (L : ℤ) (v : inrE fun _ : κ => m + 1) : ℤ :=
  if v.1.1 ∈ A then L * p ^ v.1.2 else 0
/-- 整理多项式得Finsupp.weight恒等式。 -/
theorem finsuppWeight_20 (A : Finset κ) (L : ℤ) (I : ProjH fun _ : κ => m + 1) :
    Finsupp.weight (arithmeticFixedDegree_21 (p := p) A L) I = L * ∑ a ∈ A, (domDeg p I a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, domDeg, Nat.cast_sum, Finset.mul_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [arithmeticFixedDegree_21, Nat.cast_mul, Nat.cast_ite, Nat.cast_pow, Nat.cast_zero, mul_ite,
    mul_zero]
  rw [Finset.sum_ite_eq, nsmul_eq_mul]
  split_ifs <;> ring
/-- 由线性关系推出smCompletion。 -/
theorem submodCompletionMvPoly_3 {R : Type} [CommRing R] {L : ℤ} {A : Finset κ}
    (f : R →+* ArithFixedDegreeCarrier_3 m S ν κ A) (hf : ∀ r, ∃ s : S, f r = C (C s)) (y : WittVector p R) :
    smCompletion p m (mvPolyAux_29 (μ := ν × A) p m (submodAux_487 (K := K) L)) (arithmeticFixedDegree_21 (p := p) A L) 0
      (WittVector.map f y) := by
  classical
  intro j _ I
  rw [WittVector.map_coeff]
  obtain ⟨s, hs⟩ := hf (y.coeff j)
  rw [hs, coeff_C]
  split_ifs with h
  · subst h
    refine mvPolyMembership_4 ?_ s
    simp only [map_zero, zero_sub]
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    linarith
  · exact zero_mem _
/-- 由多项式不等式推出smCompletion。 -/
theorem submodCompletionMvPoly (hSub : PhaseSurjectiveSurjectivePhaseData) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) {L : ℤ}
    (hL : 0 ≤ L) (l : σ ⊕ ν) :
    smCompletion p m (mvPolyAux_29 (μ := ν × A) p m (submodAux_487 (K := K) L)) (arithmeticFixedDegree_21 (p := p) A L) 0
      (elimWittVector_2 ρ x v A l) := by
  have hΦ := mvPolyAux_637 (K := K) (S := S) (μ := ν × A) p m L
  have hWittVector_8 : ∀ {a b : WittVector p (ArithFixedDegreeCarrier_3 m S ν κ A)},
      smCompletion p m (mvPolyAux_29 (μ := ν × A) p m (submodAux_487 (K := K) L)) (arithmeticFixedDegree_21 (p := p) A L) 0 a →
      smCompletion p m (mvPolyAux_29 (μ := ν × A) p m (submodAux_487 (K := K) L)) (arithmeticFixedDegree_21 (p := p) A L) 0 b →
      smCompletion p m (mvPolyAux_29 (μ := ν × A) p m (submodAux_487 (K := K) L)) (arithmeticFixedDegree_21 (p := p) A L) 0
        (a * b) := fun ha hb => by
    have := smCompletion.mul hSub hΦ ha hb
    rwa [zero_add] at this
  have hK : ∀ b : WittVector p K, smCompletion p m (mvPolyAux_29 (μ := ν × A) p m (submodAux_487 (K := K) L))
      (arithmeticFixedDegree_21 (p := p) A L) 0 (WittVector.map (algebraMap K (ArithFixedDegreeCarrier_3 m S ν κ A)) b) :=
    submodCompletionMvPoly_3 _ fun r => ⟨algebraMap K S r, by simp [MvPolynomial.algebraMap_apply]⟩
  have hS : ∀ s : WittVector p S, smCompletion p m (mvPolyAux_29 (μ := ν × A) p m (submodAux_487 (K := K) L))
      (arithmeticFixedDegree_21 (p := p) A L) 0 (WittVector.map (algebraMap S (ArithFixedDegreeCarrier_3 m S ν κ A)) s) :=
    submodCompletionMvPoly_3 _ fun r => ⟨r, by simp [MvPolynomial.algebraMap_apply]⟩
  have hu : ∀ a : κ, smCompletion p m (mvPolyAux_29 (μ := ν × A) p m (submodAux_487 (K := K) L))
      (arithmeticFixedDegree_21 (p := p) A L) 0 (aevalId p (fun _ : κ => m + 1) (psIdl S fun _ : ν × A => m + 1) a) :=
    fun a => smCompletion.aevalId hΦ a fun j hj => by
      have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      have h2 : (0 : ℤ) ≤ (p : ℤ) ^ j * L := by positivity
      simp only [arithmeticFixedDegree_21]
      split_ifs <;> nlinarith
  have hfr : ∀ l, smCompletion p m (mvPolyAux_29 (μ := ν × A) p m (submodAux_487 (K := K) L))
      (arithmeticFixedDegree_21 (p := p) A L) 0 (wittVector_51 (m := m) v A l) := fun l =>
    smCompletion.mprA hSub hΦ _ _ fun a _ => hWittVector_8 (hS _) (hu a)
  have htRank : ∀ z : σ ⊕ ν → WittVector p (ArithFixedDegreeCarrier_3 m S ν κ A),
      (∀ l, smCompletion p m (mvPolyAux_29 (μ := ν × A) p m (submodAux_487 (K := K) L)) (arithmeticFixedDegree_21 (p := p) A L) 0
        (z l)) → ∀ F : MvPolynomial (σ ⊕ ν) (WittVector p K),
      smCompletion p m (mvPolyAux_29 (μ := ν × A) p m (submodAux_487 (K := K) L)) (arithmeticFixedDegree_21 (p := p) A L) 0
        (eval₂ (WittVector.map (algebraMap K (ArithFixedDegreeCarrier_3 m S ν κ A))) z F) :=
    fun z hz F => smCompletion.eval hSub hΦ _ z hK hz F
  have hx : ∀ l, smCompletion p m (mvPolyAux_29 (μ := ν × A) p m (submodAux_487 (K := K) L))
      (arithmeticFixedDegree_21 (p := p) A L) 0 (WittVector.map (algebraMap S (ArithFixedDegreeCarrier_3 m S ν κ A)) (x l)) :=
    fun l => hS _
  cases l with
  | inl s => exact hfr _
  | inr i =>
    have hT : ∀ a : A, smCompletion p m (mvPolyAux_29 (μ := ν × A) p m (submodAux_487 (K := K) L))
        (arithmeticFixedDegree_21 (p := p) A L) (-L)
        (WittVector.map C (wittVector_49 (m := m) ρ x v A (i, a))) := fun a =>
      smCompletion.algebraMapEq_31 _ fun j hj => by
        simp only [wittVector_49, WittVector.coeff_mk, dif_pos (show j < m + 1 by omega)]
        refine mvPolyMembership_3 _ ?_
        have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
        nlinarith
    have hMem_23 : ∀ a : A, smCompletion p m (mvPolyAux_29 (μ := ν × A) p m (submodAux_487 (K := K) L))
        (arithmeticFixedDegree_21 (p := p) A L) L
        (aevalId p (fun _ : κ => m + 1) (psIdl S fun _ : ν × A => m + 1) a) := fun a =>
      smCompletion.aevalId hΦ (a : κ) fun j hj => by
        have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
        simp only [arithmeticFixedDegree_21, if_pos a.2]
        nlinarith
    show smCompletion _ _ _ _ _ (_ + _ + _)
    refine (smCompletion.add hSub hΦ (smCompletion.add hSub hΦ ?_ ?_).1 ?_).1
    · exact smCompletion.midFldGt hSub hΦ (smCompletion.midFldGt hSub hΦ (htRank _ (fun l => (smCompletion.add hSub hΦ (hx l) (hfr l)).1) _)
        (htRank _ hx _)) (smCompletion.mprA hSub hΦ _ _ fun l _ => hWittVector_8 (htRank _ hx _) (hfr l))
    · exact smCompletion.mprA hSub hΦ _ _ fun a _ =>
        hWittVector_8 (smCompletion.mprA hSub hΦ _ _ fun l _ => hWittVector_8 (htRank _ hx _) (hS _)) (hu a)
    · refine smCompletion.mprA hSub hΦ _ _ fun a _ => ?_
      have := smCompletion.mul hSub hΦ (hT a) (hMem_23 a)
      rwa [neg_add_cancel] at this
/-- 用反证法证明幂的上界。 -/
theorem finsuppLeSum (hSub : PhaseSurjectiveSurjectivePhaseData)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : ProjH fun _ : σ ⊕ ν => m + 1)
    (I : ProjH fun _ : κ => m + 1) (d : ProjH fun _ : ν × A => m + 1)
    (h : ((ev (psIdl S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (elimWittVector_2 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    Finsupp.weight (fun q : inrE fun _ : ν × A => m + 1 => p ^ q.1.2) d ≤ ∑ a ∈ A, domDeg p I a := by
  set E : ℤ := Finsupp.weight (fun w : inrE fun _ : σ ⊕ ν => m + 1 =>
      (p : ℤ) ^ w.1.2 * (2 * w.1.2)) I'
    with hE
  have hE0 : 0 ≤ E := by
    simp only [hE, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hEImpl : Finsupp.weight (fun w : inrE fun _ : σ ⊕ ν => m + 1 =>
      (p : ℤ) ^ w.1.2 * ((fun _ => (0 : ℤ)) w.1.1 - 2 * w.1.2)) I' = -E := by
    simp only [hE, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hΦ := mvPolyAux_637 (K := K) (S := S) (μ := ν × A) p m (E + 1)
  have hmem := smCompletion.monomialMemFinsupp hSub hΦ (fun _ => (0 : ℤ)) (elimWittVector_2 ρ x v A)
    (submodCompletionMvPoly hSub ρ x v A (by linarith)) I' I
  rw [mvPolyIffCoeff] at hmem
  have hd := hmem d
  rw [hEImpl, finsuppWeight_20] at hd
  unfold submodAux_487 at hd
  split_ifs at hd with hc
  · have hT : (0 : ℤ) ≤ ∑ a ∈ A, (domDeg p I a : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
    have key : ((Finsupp.weight (fun q : inrE fun _ : ν × A => m + 1 => p ^ q.1.2) d  : ℕ) : ℤ) ≤
        ∑ a ∈ A, (domDeg p I a : ℤ) := by
      by_contra hlt
      push_neg at hlt
      have h1 : ∑ a ∈ A, (domDeg p I a : ℤ) + 1 ≤
          ((Finsupp.weight (fun q : inrE fun _ : ν × A => m + 1 => p ^ q.1.2) d : ℕ) : ℤ) := by
        omega
      nlinarith
    exact_mod_cast key
  · exact absurd (by simpa using hd) h
end Frame
end Arithmetic.FixedDegree.MapCoeffCoeffXTheory
end
noncomputable section
namespace Arithmetic.FixedDegree.MapCoeffCoeffXTheory
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
/-- 改写后证明pderiv的上界。 -/
private theorem pderivEqZero {ι R : Type} [CommRing R] (i : ι) (f : MvPolynomial ι R) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  classical
  refine Finset.sup_le fun a ha => ?_
  rw [mem_support_iff, coeff_pderiv] at ha
  have h1 : a + Finsupp.single i 1 ∈ f.support := mem_support_iff.2 (left_ne_zero_of_mul ha)
  refine le_trans ?_ (le_totalDegree h1)
  show a.degree ≤ (a + Finsupp.single i 1).degree
  rw [map_add]; exact Nat.le_add_right _ _
section Span
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K] {S η μ : Type} [CommRing S] [Algebra K S]
/-- 逐点定义submodAux_268。 -/
def submodAux_268 (w : η → WittVector p S) (c : ℕ) : ℤ → Submodule K (psIdl S fun _ : μ => m + 1) :=
  mvPolyAux_29 p m fun n _ => submodAux_17 p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m)
variable {p m K}
/-- 由定义得属于submodAux_268。 -/
theorem submodIffCoeff {w : η → WittVector p S} {c : ℕ} {n : ℤ} {f : psIdl S fun _ : μ => m + 1} :
    f ∈ submodAux_268 p m K w c n ↔ ∀ d, f.coeff d ∈ submodAux_17 p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m) :=
  Iff.rfl
/-- 借助单调性证明submodAux_268。 -/
theorem submodAux_443 [CharP K p] (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) (w : η → WittVector p S) (c : ℕ) :
    SubmodMonoMonotoneErwData (submodAux_268 p m K (μ := μ) w c) := by
  obtain ⟨hmono, h1, hmul, -⟩ := hSLImpl p K (m + 1) η S w
  refine mvPolyAux_188 (fun U a b hab => hmono ?_) ?_ (fun a b U U' => ?_)
  · have : (a : ℝ) ≤ b := by exact_mod_cast hab
    gcongr
  · simpa using h1
  · rw [Submodule.mul_le]
    intro y hy z hz
    have := hmul _ _ y z hy hz
    convert this using 2
    push_cast
    ring
/-- 改写后证明属于submodAux_268。 -/
theorem addMemSubmod_2 {w : η → WittVector p S} {c : ℕ} {n : ℤ} {s : S}
    (hs : s ∈ submodAux_17 p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m)) :
    (C s : psIdl S fun _ : μ => m + 1) ∈ submodAux_268 p m K w c n := by
  classical
  rw [submodIffCoeff]
  intro d
  rw [coeff_C]
  split_ifs
  · exact hs
  · exact zero_mem _
/-- 改写后证明属于submodAux_268。 -/
theorem addMemSubmod_6 [CharP K p] (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) {w : η → WittVector p S} {c : ℕ} {n : ℤ}
    (hn : 0 ≤ n) (v : inrE fun _ : μ => m + 1) :
        (X v : psIdl S fun _ : μ => m + 1) ∈ submodAux_268 p m K w c n := by
  classical
  obtain ⟨hmono, h1, -⟩ := hSLImpl p K (m + 1) η S w
  rw [submodIffCoeff]
  intro d
  rw [coeff_X']
  split_ifs
  · refine hmono ?_ h1
    have : (0 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  · exact zero_mem _
end Span
section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ] {η : Type}
/-- 整理多项式得smCompletion。 -/
theorem submodCompletionSubmod (w : η → WittVector p S) (c : ℕ) (A : Finset κ) {R : Type} [CommRing R]
    (f : R →+* ArithFixedDegreeCarrier_3 m S ν κ A) (g : R → S) (hf : ∀ r, f r = C (C (g r))) {γ : ℤ}
    (y : WittVector p R) (hy : ∀ j ≤ m, g (y.coeff j) ∈
      submodAux_17 p K (m + 1) w ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - γ)) / (p : ℝ) ^ m)) :
    smCompletion p m (submodAux_268 p m K (μ := ν × A) w c) 0 γ (WittVector.map f y) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, hf, coeff_C]
  split_ifs with h
  · subst h
    refine addMemSubmod_2 ?_
    convert hy j hj using 3
    simp only [map_zero, zero_sub]
    push_cast
    ring
  · exact zero_mem _
/-- 由线性关系推出属于submodAux_17。 -/
theorem coeffMemPow_5 (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S} (ha : OfEquivEquivCond p K (m + 1) w c a) {j : ℕ} (hj : j ≤ m) :
    a.coeff j ∈ submodAux_17 p K (m + 1) w
      ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - ((-1 : ℤ) : ℝ))) / (p : ℝ) ^ m) := by
  obtain ⟨hmono, -⟩ := hSLImpl p K (m + 1) η S w
  refine hmono ?_ (ha j (Nat.lt_succ_of_le hj))
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _)]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  calc (c : ℝ) * (p : ℝ) ^ (j + 1) * (p : ℝ) ^ m = c * p ^ j * p ^ m * p * 1 := by ring
    _ ≤ c * p ^ j * p ^ m * p * (2 * j + 1) := by gcongr; linarith
    _ = c * (p ^ j * (2 * j - ((-1 : ℤ) : ℝ))) * p ^ (m + 1) := by push_cast; ring
/-- 由多项式不等式推出属于submodAux_17。 -/
theorem monomialMemPow (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) (hSub : PhaseSurjectiveSurjectivePhaseData) {η : Type}
    (w : η → WittVector p S) {c k : ℕ}
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : ProjH fun _ : σ ⊕ ν => m + 1)
    (I : ProjH fun _ : κ => m + 1) (d : ProjH fun _ : ν × A => m + 1)
    (hk : m + 2 ≤ k) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hx : ∀ l, OfEquivEquivCond p K (m + 1) w c (x l) ∧ ∀ a, OfEquivEquivCond p K (m + 1) w c (v l a))
    (hI : Finsupp.weight (fun q : inrE fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' ≤ k * p ^ m) :
    ((ev (psIdl S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (elimWittVector_2 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ∈ submodAux_17 p K (m + 1) w ((c + k + 2) ^ 4 : ℕ) := by
  classical
  have hΦ : SubmodMonoMonotoneErwData (submodAux_268 p m K (μ := ν × A) w c) := submodAux_443 hSLImpl w c
  obtain ⟨hmono, h1, -⟩ := hSLImpl p K (m + 1) η S w
  have hAddBound_44 : ∀ {γ γ' δ : ℤ} {a b : WittVector p (ArithFixedDegreeCarrier_3 m S ν κ A)}, δ ≤ γ + γ' →
      smCompletion p m (submodAux_268 p m K (μ := ν × A) w c) 0 γ a →
      smCompletion p m (submodAux_268 p m K (μ := ν × A) w c) 0 γ' b →
      smCompletion p m (submodAux_268 p m K (μ := ν × A) w c) 0 δ (a * b) :=
    fun h ha hb => smCompletion.mono hΦ h (smCompletion.mul hSub hΦ ha hb)
  have hK : ∀ b : WittVector p K, smCompletion p m (submodAux_268 p m K (μ := ν × A) w c) 0 0
      (WittVector.map (algebraMap K (ArithFixedDegreeCarrier_3 m S ν κ A)) b) := fun b =>
    submodCompletionSubmod w c A _ (algebraMap K S) (fun r => by simp [MvPolynomial.algebraMap_apply]) b
      fun j _ => by
        refine hmono ?_ (by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ h1)
        simp only [Int.cast_zero, sub_zero]
        positivity
  have hS : ∀ s : WittVector p S, (∀ j ≤ m, s.coeff j ∈ submodAux_17 p K (m + 1) w
      ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - ((-1 : ℤ) : ℝ))) / (p : ℝ) ^ m)) →
      smCompletion p m (submodAux_268 p m K (μ := ν × A) w c) 0 (-1)
        (WittVector.map (algebraMap S (ArithFixedDegreeCarrier_3 m S ν κ A)) s) := fun s hs =>
    submodCompletionSubmod w c A _ id (fun r => by simp [MvPolynomial.algebraMap_apply]) s hs
  have hX : ∀ l, smCompletion p m (submodAux_268 p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (ArithFixedDegreeCarrier_3 m S ν κ A)) (x l)) := fun l =>
    hS _ fun j hj => coeffMemPow_5 hSLImpl (hx l).1 hj
  have hV : ∀ l a, smCompletion p m (submodAux_268 p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (ArithFixedDegreeCarrier_3 m S ν κ A)) (v l a)) := fun l a =>
    hS _ fun j hj => coeffMemPow_5 hSLImpl ((hx l).2 a) hj
  have hu : ∀ a : κ, smCompletion p m (submodAux_268 p m K (μ := ν × A) w c) 0 0
      (aevalId p (fun _ : κ => m + 1) (psIdl S fun _ : ν × A => m + 1) a) := fun a =>
    smCompletion.aevalId hΦ a fun j _ => by
      change (p : ℤ) ^ j * ((0 : ℤ) - 2 * j) ≤ 0
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * j := by positivity
      nlinarith
  have hT : ∀ q, smCompletion p m (submodAux_268 p m K (μ := ν × A) w c) 0 0
      (WittVector.map C (wittVector_49 (m := m) ρ x v A q)) := fun q =>
    smCompletion.algebraMapEq_31 (κ := κ) (ω := 0) _ fun j hj => by
      rw [wittVector_49, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj)]
      refine addMemSubmod_6 hSLImpl ?_ _
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * j := by positivity
      nlinarith
  have hfr : ∀ l, smCompletion p m (submodAux_268 p m K (μ := ν × A) w c) 0 (-1) (wittVector_51 (m := m) v A l) :=
    fun l => smCompletion.mprA hSub hΦ _ _ fun a _ => hAddBound_44 (by norm_num) (hV l a) (hu a)
  have hE : ∀ z : σ ⊕ ν → WittVector p (ArithFixedDegreeCarrier_3 m S ν κ A),
      (∀ l, smCompletion p m (submodAux_268 p m K (μ := ν × A) w c) 0 (-1) (z l)) →
      ∀ F : MvPolynomial (σ ⊕ ν) (WittVector p K), F.totalDegree ≤ k →
      smCompletion p m (submodAux_268 p m K (μ := ν × A) w c) 0 (-(k : ℤ))
        (eval₂ (WittVector.map (algebraMap K (ArithFixedDegreeCarrier_3 m S ν κ A))) z F) :=
    fun z hz F hF => smCompletion.submodCompletionEval_2 hSub hΦ _ z hK hz F hF
  have hsum : ∀ l, smCompletion p m (submodAux_268 p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (ArithFixedDegreeCarrier_3 m S ν κ A)) (x l) + wittVector_51 (m := m) v A l) :=
    fun l => (smCompletion.add hSub hΦ (hX l) (hfr l)).1
  have hptAux : ∀ l, smCompletion p m (submodAux_268 p m K (μ := ν × A) w c) 0 (-((k : ℤ) + 1))
      (elimWittVector_2 ρ x v A l) := by
    intro l
    cases l with
    | inl s =>
      simp only [elimWittVector_2, Sum.elim_inl]
      exact smCompletion.mono hΦ (by linarith) (hfr (.inl s))
    | inr i =>
      simp only [elimWittVector_2, Sum.elim_inr]
      refine (smCompletion.add hSub hΦ (smCompletion.add hSub hΦ (smCompletion.midFldGt hSub hΦ (smCompletion.midFldGt hSub hΦ ?_ ?_) ?_) ?_).1 ?_).1
      · exact smCompletion.mono hΦ (by linarith) (hE _ hsum _ (hρ i))
      · exact smCompletion.mono hΦ (by linarith) (hE _ hX _ (hρ i))
      · exact smCompletion.mprA hSub hΦ _ _ fun l _ =>
          hAddBound_44 (by linarith) (hE _ hX _ ((pderivEqZero _ _).trans (hρ i))) (hfr l)
      · exact smCompletion.mprA hSub hΦ _ _ fun a _ => hAddBound_44 (δ := -((k : ℤ) + 1)) (by linarith)
          (smCompletion.mprA hSub hΦ _ _ fun l _ => hAddBound_44 (δ := -((k : ℤ) + 1)) (by linarith)
            (hE _ hX _ ((pderivEqZero _ _).trans (hρ i))) (hV l a)) (hu a)
      · exact smCompletion.mprA hSub hΦ _ _ fun a _ => hAddBound_44 (by linarith) (hT _) (hu a)
  have hmonAux := smCompletion.monomialMemFinsupp hSub hΦ (fun _ => -((k : ℤ) + 1)) (elimWittVector_2 ρ x v A) hptAux I' I
  rw [submodIffCoeff] at hmonAux
  refine hmono ?_ (hmonAux d)
  beta_reduce
  have h0 : Finsupp.weight (0 : (inrE fun _ : κ => m + 1) → ℤ) I = 0 := by
    simp [Finsupp.weight_apply]
  have hN : -Finsupp.weight (fun v : inrE fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I' ≤
      ((k : ℤ) + 1 + 2 * m) *
        ((Finsupp.weight (fun q : inrE fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' : ℕ) : ℤ) := by
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, smul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have hq : (q.1.2 : ℤ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ q.2
    have hIP : (0 : ℤ) ≤ (I' q : ℤ) * (p : ℤ) ^ q.1.2 := by positivity
    nlinarith [mul_nonneg hIP (sub_nonneg.mpr hq)]
  have hW : ((Finsupp.weight (fun q : inrE fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' : ℕ) : ℤ) ≤
      k * p ^ m := by exact_mod_cast hI
  have aevalEqEvalEval : c * (k + 1 + 2 * m) * k ≤ (c + k + 2) ^ 4 := by
    have e1 : c * (k + 1 + 2 * m) * k ≤ (c + k + 2) * (3 * (c + k + 2)) * (c + k + 2) := by
      gcongr <;> omega
    have h3 : 3 ≤ c + k + 2 := by omega
    calc c * (k + 1 + 2 * m) * k ≤ (c + k + 2) * (3 * (c + k + 2)) * (c + k + 2) := e1
      _ = 3 * ((c + k + 2) * (c + k + 2) * (c + k + 2)) := by ring
      _ ≤ (c + k + 2) * ((c + k + 2) * (c + k + 2) * (c + k + 2)) := Nat.mul_le_mul_right _ h3
      _ = (c + k + 2) ^ 4 := by ring
  have hZImpl : (c : ℤ) * (Finsupp.weight (0 : (inrE fun _ : κ => m + 1) → ℤ) I -
      Finsupp.weight (fun v : inrE fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I') ≤
      (((c + k + 2) ^ 4 : ℕ) : ℤ) * (p : ℤ) ^ m := by
    rw [h0, zero_sub]
    have hc : (0 : ℤ) ≤ c := by positivity
    have hk0Aux : (0 : ℤ) ≤ (k : ℤ) + 1 + 2 * m := by positivity
    have hPowEqBy_120 : (c : ℤ) * (k + 1 + 2 * m) * k ≤ (((c + k + 2) ^ 4 : ℕ) : ℤ) := by
      exact_mod_cast aevalEqEvalEval
    have hpmAux : (0 : ℤ) ≤ (p : ℤ) ^ m := by positivity
    calc (c : ℤ) * -Finsupp.weight (fun v : inrE fun _ : σ ⊕ ν => m + 1 =>
          (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I'
        ≤ c * (((k : ℤ) + 1 + 2 * m) * (k * p ^ m)) :=
          mul_le_mul_of_nonneg_left (hN.trans (mul_le_mul_of_nonneg_left hW hk0Aux)) hc
      _ = (c * (k + 1 + 2 * m) * k) * p ^ m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hPowEqBy_120 hpmAux
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  rw [div_le_iff₀ hp]
  have := (Int.cast_le (R := ℝ)).mpr hZImpl
  push_cast at this ⊢
  linarith
end Frame
end Arithmetic.FixedDegree.MapCoeffCoeffXTheory
end
end

/- P.M05947 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
namespace ArithFixedDegreeCond_41
section Eval
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {n : ℕ}
/-- 改写后证明ev恒等式。 -/
theorem aevalEq_11 {R R' : Type} [CommRing R] [CommRing R'] [Algebra K R] [Algebra K R']
    (φ : R →ₐ[K] R') (z : Pt p ι R) (Q : psIdl K fun _ : ι => n) :
    φ (ev K (fun _ : ι => n) z Q) =
      ev K (fun _ : ι => n) (fun l => WittVector.map φ.toRingHom (z l)) Q := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1
omit [Fact p.Prime] in
/-- 逐点验证ev恒等式。 -/
theorem evalId5L {R : Type} [CommRing R] [Algebra K R] {z z' : Pt p ι R}
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) (Q : psIdl K fun _ : ι => n) :
    ev K (fun _ : ι => n) z Q = ev K (fun _ : ι => n) z' Q := by
  have e : (fun v : inrE fun _ : ι => n => (z v.1.1).coeff v.1.2) =
      fun v => (z' v.1.1).coeff v.1.2 := funext fun v => h _ _ v.2
  simp only [ev, e]
end Eval
section wittVector_129
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
/-- 用外延性验证WittVector.truncate恒等式。 -/
theorem wittIffCoeff {R : Type} [CommRing R] {a b : WittVector p R} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    ext i
    simp [WittVector.coeff_truncate, h i i.2]
/-- 逐点验证WittVector.truncate恒等式。 -/
theorem wittVectorEq_51 {R R' α : Type} [CommRing R] [CommRing R']
    (f : WittVector p R →+* WittVector p R') {z z' : α → WittVector p R'}
    (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p R)) :
    WittVector.truncate n (eval₂ f z P) = WittVector.truncate n (eval₂ f z' P) := by
  rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext l
  exact h l
end wittVector_129
section Grading
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ}
omit [Fact p.Prime] in
/-- 化简后证明和式恒等式。 -/
theorem indexEq {κ : Type} (I J : ProjH fun _ : κ => m + 1) :
    index p m Γ (I + J) = index p m Γ I + index p m Γ J := by
  simp only [index, map_add]
variable (p m Γ) in
/-- 逐点定义idealAux_12。 -/
def idealAux_12 (L : ℕ) (S κ : Type) [CommRing S] : Ideal (psIdl S fun _ : κ => m + 1) :=
  { carrier := {f | ∀ I, index p m Γ I < L → f.coeff I = 0}
  , add_mem' := by
      intro f g hf hg I hI
      simp [hf I hI, hg I hI]
    zero_mem' := by
      intro I _
      simp
    smul_mem' := by
      classical
      intro c f hf I hI
      rw [smul_eq_mul, coeff_mul]
      refine Finset.sum_eq_zero fun ijA hij => ?_
      have hle : index p m Γ ijA.2 ≤ index p m Γ I := by
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        rw [← hij, indexEq]
        omega
      rw [hf _ (lt_of_le_of_lt hle hI), mul_zero] }
omit [Fact p.Prime] in
/-- 由定义得属于idealAux_12。 -/
theorem coeffEqZero_42 {L : ℕ} {S κ : Type} [CommRing S] {f : psIdl S fun _ : κ => m + 1} :
    f ∈ idealAux_12 p m Γ L S κ ↔ ∀ I, index p m Γ I < L → f.coeff I = 0 :=
  Iff.rfl
/-- 取submodAux_137为if 0 ≤ n then ⊤ else ⊥。 -/
def submodAux_137 (K R : Type) [Field K] [AddCommGroup R] [Module K R] (n : ℤ) : Submodule K R :=
  if 0 ≤ n then ⊤ else ⊥
variable {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
/-- 分情形证明属于submodAux_137。 -/
theorem submodIff_22 {x : S} {n : ℤ} : x ∈ submodAux_137 K S n ↔ (n < 0 → x = 0) := by
  by_cases h : 0 ≤ n
  · simp [submodAux_137, h, not_lt.2 h]
  · simp [submodAux_137, h, lt_of_not_ge h]
omit [Fact p.Prime] in
/-- 由整数约束推出Monotone等条件同时成立。 -/
theorem monotoneLeSubmod : Monotone (submodAux_137 K S) ∧ (1 : S) ∈ submodAux_137 K S 0 ∧
    ∀ a b, submodAux_137 K S a * submodAux_137 K S b ≤ submodAux_137 K S (a + b) := by
  refine ⟨fun a b hab => ?_, by simp [submodAux_137], fun a b => ?_⟩
  · unfold submodAux_137
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  · unfold submodAux_137
    split_ifs <;> simp_all [Submodule.bot_mul, Submodule.mul_bot]; omega
/-- 用幂运算定义wittVector_38。 -/
def wittVector_38 (p m Γ : ℕ) {κ : Type} (v : inrE fun _ : κ => m + 1) : ℤ :=
  ((p ^ v.1.2 * (Γ - 2 * v.1.2) : ℕ) : ℤ)
omit [Fact p.Prime] in
/-- 化简后证明Finsupp.weight恒等式。 -/
theorem finsuppEqIndex_2 (I : ProjH fun _ : κ => m + 1) :
    Finsupp.weight (wittVector_38 p m Γ) I = (index p m Γ I : ℤ) := by
  simp only [index, wittVector_38, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rfl
variable (p m Γ K) in
/-- 要求属于submodAux_137。 -/
def CoeffSubmodCond_5 (γ : ℤ) (a : WittVector p (psIdl S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    submodAux_137 K S (Finsupp.weight (wittVector_38 p m Γ) I - p ^ j * (γ - 2 * j))
/-- 化简后证明CoeffSubmodCond_5。 -/
theorem wittVectorGtAdd_4 (γ : ℤ) : CoeffSubmodCond_5 p m Γ K γ
    (0 : WittVector p (psIdl S fun _ : κ => m + 1)) := by
  intro j _ I
  simp
omit [Fact p.Prime] in
/-- 由多项式不等式推出CoeffSubmodCond_5。 -/
theorem CoeffSubmodCond_5.mono {γ γ' : ℤ} (h : γ' ≤ γ) {a : WittVector p (psIdl S fun _ : κ => m + 1)}
    (ha : CoeffSubmodCond_5 p m Γ K γ a) : CoeffSubmodCond_5 p m Γ K γ' a := by
  intro j hj I
  have := ha j hj I
  rw [submodIff_22] at this ⊢
  intro hn
  refine this ?_
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith
omit [Fact p.Prime] in
/-- 改写后证明Finsupp.weight非负。 -/
theorem finsuppNonneg_3 (I : ProjH fun _ : κ => m + 1) :
    0 ≤ Finsupp.weight (wittVector_38 p m Γ) I := by
  rw [finsuppEqIndex_2]
  exact Int.natCast_nonneg _
/-- 由多项式不等式推出CoeffSubmodCond_5。 -/
theorem wittVectorGtAdd_6 (s : WittVector p S) :
    CoeffSubmodCond_5 p m Γ K 0 (WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1) s) := by
  classical
  intro j _ I
  rw [WittVector.map_coeff, coeff_C, submodIff_22]
  intro hn
  split_ifs with hI
  · subst hI
    exfalso
    have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
    simp only [map_zero] at hn
    nlinarith
  · rfl
/-- 化简后证明CoeffSubmodCond_5。 -/
theorem wittVectorGtAdd_5 : CoeffSubmodCond_5 p m Γ K 0 (1 : WittVector p (psIdl S fun _ : κ => m + 1)) := by
  simpa using wittVectorGtAdd_6 (p := p) (m := m) (Γ := Γ) (K := K) (κ := κ) (1 : WittVector p S)
omit [Fact p.Prime] in
/-- 由多项式不等式推出CoeffSubmodCond_5。 -/
theorem aevalEqGtAdd_2 (a : κ) : CoeffSubmodCond_5 p m Γ K Γ (aevalId p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [aevalId, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  rw [submodIff_22]
  intro hn
  split_ifs with hI
  · exfalso
    subst hI
    have hw : Finsupp.weight (wittVector_38 p m Γ)
        (Finsupp.single (⟨(a, j), Nat.lt_succ_of_le hj⟩ : inrE fun _ : κ => m + 1) 1) =
        wittVector_38 p m Γ (⟨(a, j), Nat.lt_succ_of_le hj⟩ : inrE fun _ : κ => m + 1) := by
      rw [Finsupp.weight_apply]
      exact (Finsupp.sum_single_index (by simp)).trans (one_smul ℕ _)
    rw [hw] at hn
    simp only [wittVector_38] at hn
    have h0 : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
    have h1 : (Γ : ℤ) - 2 * j ≤ ((Γ - 2 * j : ℕ) : ℤ) := by omega
    push_cast at hn
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  · rfl
end Grading
section wittVector_132
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]
/-- 由hmono推出WittVector等条件同时成立。 -/
theorem wittVector_87 (hSub : PhaseSurjectiveSurjectivePhaseData) :
    (∀ γ (a b : WittVector p (psIdl S fun _ : κ => m + 1)), CoeffSubmodCond_5 p m Γ K γ a →
      CoeffSubmodCond_5 p m Γ K γ b → CoeffSubmodCond_5 p m Γ K γ (a + b)) ∧
    ∀ γ γ' (a b : WittVector p (psIdl S fun _ : κ => m + 1)), CoeffSubmodCond_5 p m Γ K γ a →
      CoeffSubmodCond_5 p m Γ K γ' b → CoeffSubmodCond_5 p m Γ K (γ + γ') (a * b) := by
  obtain ⟨hmono, h1, hmul⟩ := monotoneLeSubmod (K := K) (S := S)
  obtain ⟨haddAux, hprodA, -⟩ := hSub p m K S κ (submodAux_137 K S) (wittVector_38 p m Γ) hmono h1 hmul
  exact ⟨fun γ a b ha hb => (haddAux γ a b ha hb).1, hprodA⟩
/-- 用归纳法证明CoeffSubmodCond_5。 -/
theorem sumMembership_42 (hSub : PhaseSurjectiveSurjectivePhaseData) {α : Type} (s : Finset α)
    (f : α → WittVector p (psIdl S fun _ : κ => m + 1)) (γ : ℤ)
    (h : ∀ i ∈ s, CoeffSubmodCond_5 p m Γ K γ (f i)) : CoeffSubmodCond_5 p m Γ K γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittVectorGtAdd_4 γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (wittVector_87 hSub).1 _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 用归纳法证明CoeffSubmodCond_5。 -/
theorem sumMemProd_8 (hSub : PhaseSurjectiveSurjectivePhaseData) {α : Type} (s : Finset α)
    (f : α → WittVector p (psIdl S fun _ : κ => m + 1)) (γ : α → ℤ)
    (h : ∀ i ∈ s, CoeffSubmodCond_5 p m Γ K (γ i) (f i)) :
    CoeffSubmodCond_5 p m Γ K (∑ i ∈ s, γ i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittVectorGtAdd_5 (p := p) (m := m) (Γ := Γ) (K := K) (S := S) (κ := κ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (wittVector_87 hSub).2 _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 用归纳法证明CoeffSubmodCond_5。 -/
theorem succPowSucc_16 (hSub : PhaseSurjectiveSurjectivePhaseData) {γ : ℤ} {a : WittVector p (psIdl S fun _ : κ => m + 1)}
    (ha : CoeffSubmodCond_5 p m Γ K γ a) (n : ℕ) : CoeffSubmodCond_5 p m Γ K (n * γ) (a ^ n) := by
  induction n with
  | zero => simpa using wittVectorGtAdd_5 (p := p) (m := m) (Γ := Γ) (K := K) (S := S) (κ := κ)
  | succ n ih =>
    rw [pow_succ]
    have := (wittVector_87 hSub).2 _ _ _ _ ih ha
    convert this using 1
    push_cast
    ring
/-- 改写后证明CoeffSubmodCond_5。 -/
theorem evalWittVector_8 (hSub : PhaseSurjectiveSurjectivePhaseData) {α : Type}
    (z : α → WittVector p (psIdl S fun _ : κ => m + 1)) (hz : ∀ l, CoeffSubmodCond_5 p m Γ K Γ (z l))
    (P : MvPolynomial α (WittVector p S)) (D : ℕ) (hP : ∀ e ∈ P.support, D ≤ e.degree) :
    CoeffSubmodCond_5 p m Γ K (D * Γ) (eval₂ (WittVector.map C) z P) := by
  classical
  rw [eval₂_eq]
  refine sumMembership_42 hSub _ _ _ fun e he => ?_
  have htermA := (wittVector_87 hSub).2 _ _ _ _ (wittVectorGtAdd_6 (P.coeff e))
    (sumMemProd_8 hSub e.support (fun i => z i ^ e i) _ fun i _ =>
        succPowSucc_16 hSub (hz i) (e i))
  refine htermA.mono ?_
  have hdegAux : (D : ℤ) ≤ ∑ i ∈ e.support, (e i : ℤ) := by
    have := hP e he
    rw [Finsupp.degree_apply] at this
    exact_mod_cast this
  rw [zero_add, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hdegAux (Int.natCast_nonneg Γ)
/-- 化简后证明CoeffSubmodCond_5。 -/
theorem sumMembershipWittVector (hSub : PhaseSurjectiveSurjectivePhaseData) {σ ν : Type} [Fintype κ]
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (l : σ ⊕ ν) :
    CoeffSubmodCond_5 p m Γ K Γ (wittVectorAevalEq_5 p m v l) := by
  refine sumMembership_42 hSub _ _ _ fun a _ => ?_
  simpa using (wittVector_87 hSub).2 _ _ _ _ (wittVectorGtAdd_6 (v l a)) (aevalEqGtAdd_2 a)
end wittVector_132
end ArithFixedDegreeCond_41
open ArithFixedDegreeCond_41 in
/-- 用外延性验证该结论。 -/
theorem wittVectorEval_4 : ArithFixedDegreeCond_41 := by
  intro _ hSub p _ m Γ θ k d K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x g v w I hΓ hk _ _ hg hI
  classical
  obtain ⟨r, hr⟩ : ∃ r : σ ⊕ ν → WittVector p (psIdl S fun _ : κ => m + 1), ∀ l, r l =
      eval₂ (WittVector.map C) (wittVectorAevalEq_5 p m v) (aeval (mvPolyWittVector_8 p ρ x) (g l) - X l) :=
    ⟨_, fun _ => rfl⟩
  have hgy : ∀ l, eval₂ (WittVector.map C) (evalWittVector_3 p m ρ x v) (g l) =
      wittVectorAevalEq_5 p m v l + r l := by
    intro l
    have e := eval₂Hom_bind₁ (WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1))
      (wittVectorAevalEq_5 p m v) (mvPolyWittVector_8 p ρ x) (g l)
    simp only [coe_eval₂Hom, ← aeval_eq_bind₁] at e
    rw [hr, eval₂_sub, eval₂_X, e]
    show _ = _ + (eval₂ _ (evalWittVector_3 p m ρ x v) (g l) - _)
    abel
  have hRLeJ_2 : ∀ l, ∀ j < m + 1, (r l).coeff j ∈ ArithFixedDegreeCond_41.idealAux_12 p m Γ ((θ + 1) * p ^ m) S κ := by
    intro l j hj
    rw [coeffEqZero_42]
    intro I' hI'
    have hH := evalWittVector_8 (m := m) (Γ := Γ) (K := K) hSub (wittVectorAevalEq_5 p m v)
      (fun l => sumMembershipWittVector hSub v l) (aeval (mvPolyWittVector_8 p ρ x) (g l) - X l)
      ((θ + k + 1) * p ^ m + 1) (fun e he => (hg l).2.2.2 e he)
    have hm := hH j (Nat.lt_succ_iff.1 hj) I'
    rw [submodIff_22, finsuppEqIndex_2] at hm
    rw [hr]
    refine hm ?_
    have hP : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have coreA : k ≤ k * p ^ m := Nat.le_mul_of_pos_right _ hP
    have h2 : ((θ + k + 1) * p ^ m + 1) * 2 ≤ ((θ + k + 1) * p ^ m + 1) * Γ :=
      Nat.mul_le_mul_left _ (by omega)
    have h0 := Nat.zero_le (θ * p ^ m)
    have hbig : (θ + 1) * p ^ m + 2 * m ≤ ((θ + k + 1) * p ^ m + 1) * Γ := by nlinarith
    have hjm : (j : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 hj
    have hpj : (1 : ℤ) ≤ (p : ℤ) ^ j :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    have hCardEqBy_7 : (((θ + 1) * p ^ m : ℕ) : ℤ) + 2 * m ≤
        (((θ + k + 1) * p ^ m + 1 : ℕ) : ℤ) * Γ := by exact_mod_cast hbig
    have cAux_3 : (index p m Γ I' : ℤ) < (((θ + 1) * p ^ m : ℕ) : ℤ) := by exact_mod_cast hI'
    have hD : (0 : ℤ) ≤ (((θ + k + 1) * p ^ m + 1 : ℕ) : ℤ) * Γ - 2 * j := by
      have := Int.natCast_nonneg ((θ + 1) * p ^ m)
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hpj hD]
  have hB : ev S (fun _ : σ ⊕ ν => m + 1) (evalWittVector_3 p m ρ x v) (wittVectorEval_3 p m x g Q) =
      ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) + (wittVectorAevalEq_5 p m v l + r l))
        Q := by
    set ψ := (ev S (fun _ : σ ⊕ ν => m + 1) (evalWittVector_3 p m ρ x v)).restrictScalars K
      with hψ
    have hMvPolyEqAlgebraMap : ∀ s : S, ψ (C s) = C s := fun s => by
      simp [hψ, ev, algebraMap_eq]
    have hWittVectorEqToRingHom : (WittVector.map (p := p) ψ.toRingHom).comp
        (WittVector.map (C : S →+* psIdl S fun _ : σ ⊕ ν => m + 1)) =
          WittVector.map (p := p) (C : S →+* psIdl S fun _ : κ => m + 1) := by
      ext s n
      simp [WittVector.map_coeff, hMvPolyEqAlgebraMap]
    rw [wittVectorEval_3, show (ev S (fun _ : σ ⊕ ν => m + 1) (evalWittVector_3 p m ρ x v))
      (ev K _ _ Q) = ψ (ev K _ _ Q) from rfl, aevalEq_11]
    refine evalId5L (fun l j hj => ?_) Q
    have e1 : WittVector.map ψ.toRingHom (WittVector.map C (x l)) =
        WittVector.map (p := p) (C : S →+* psIdl S fun _ : κ => m + 1) (x l) := by
      rw [← RingHom.comp_apply, hWittVectorEqToRingHom]
    have e2 : WittVector.truncate (m + 1) (eval₂ (WittVector.map C)
        (fun i => WittVector.map ψ.toRingHom (aevalId p (fun _ : σ ⊕ ν => m + 1) S i)) (g l)) =
        WittVector.truncate (m + 1)
          (eval₂ (WittVector.map C) (evalWittVector_3 p m ρ x v) (g l)) := by
      refine wittVectorEq_51 _ (fun l' => ?_) _
      rw [wittIffCoeff]
      intro i hi
      simp only [WittVector.map_coeff, aevalId, WittVector.coeff_mk, hi, dite_true, hψ, ev,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_restrictScalars']
      exact aeval_X _ (⟨(l', i), hi⟩ : inrE fun _ : σ ⊕ ν => m + 1)
    rw [← hgy l]
    refine (wittIffCoeff (n := m + 1)).1 ?_ j hj
    rw [map_add, map_add, map_add, coe_eval₂Hom, MvPolynomial.hom_eval₂, hWittVectorEqToRingHom, e1, e2]
  have hD : ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) +
      (wittVectorAevalEq_5 p m v l + r l)) Q - filter3 p m x v Q ∈ ArithFixedDegreeCond_41.idealAux_12 p m Γ
          ((θ + 1) * p ^ m) S κ := by
    rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk K, show filter3 p m x v Q =
      ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) + wittVectorAevalEq_5 p m v l) Q from rfl,
      aevalEq_11, aevalEq_11]
    refine evalId5L (fun l j hj => ?_) Q
    refine (wittIffCoeff (n := m + 1)).1 ?_ j hj
    rw [← add_assoc, map_add, map_add (WittVector.truncate (m + 1))]
    have h0 : WittVector.truncate (m + 1)
        (WittVector.map (Ideal.Quotient.mkₐ K
            (ArithFixedDegreeCond_41.idealAux_12 p m Γ ((θ + 1) * p ^ m) S κ)).toRingHom
          (r l)) = WittVector.truncate (m + 1) 0 := by
      rw [wittIffCoeff]
      intro i hi
      simp [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem.2 (hRLeJ_2 l i hi)]
    rw [h0, map_zero, add_zero]
  have hc := (coeffEqZero_42.1 hD) I hI
  rw [coeff_sub, sub_eq_zero] at hc
  rw [hB, hc]
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
open MapCoeffCoeffXTheory
/-- 改写后证明和式恒等式。 -/
private theorem sumEqFinsupp {p : ℕ} {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : ProjH fun _ : ι => m + 1) :
    ∑ l, domDeg p I l = Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => p ^ v.1.2) I := by
  simp only [domDeg, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
/-- 由整数约束推出和式的上界。 -/
private theorem sumLeIndex {p : ℕ} {m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (hΓ : 2 * m + 2 ≤ Γ) (I : ProjH fun _ : κ => m + 1) : 2 * ∑ k, domDeg p I k ≤ index p m Γ I := by
  rw [sumEqFinsupp, index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
/-- 由整数约束推出该结论。 -/
theorem indexBound_2 : ArithFixedDegreeCond_32 := by
  intro hSLImpl hSub p _ m Γ θ c k K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ x v A w I' I hΓ hk hρ hx hI
  rw [monomialEqSpecialise ρ x v A I' I]
  refine specialiseMemSubmod ρ x v A _ _ _ fun d hd => ⟨⟨idxBd hSub hΓ ρ x v A I' I d hd,
    finsuppLeSum hSub ρ x v A I' I d hd⟩, monomialMemPow hSLImpl hSub w ρ x v A I' I d
      (by omega) hρ hx ?_⟩
  have h1 := idxBd hSub hΓ ρ x v A I' I d hd
  have h2 := finsuppLeSum hSub ρ x v A I' I d hd
  have h3 := sumLeIndex (p := p) hΓ I
  have h4 := sumLeIndex (p := p) hΓ I'
  rw [sumEqFinsupp] at h4
  have h5 := Finset.sum_compl_add_sum A (fun a => domDeg p I a)
  have h6Aux : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  generalize (θ + 1) * p ^ m = B at hI h6Aux
  generalize k * p ^ m = C at h6Aux ⊢
  omega
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector maxIdealId)
/-- 由线性关系推出maxIdealId恒等式。 -/
private lemma botEq_33 (p : ℕ) {K : Type} [Field K] (n : ℕ) {ι κ : Type}
    {t : ℝ} {k : ℕ} (r : Pt p κ (MatCoeffCarrier K n ι)) (zeroLeCardDistinct : (k : ℝ) < t) :
    maxIdealId p K n t k r = ⊥ := by
  have h : (smDep3 p (fun _ : κ => n) K 1 t ⊓ smDep p (fun _ : κ => n) K 1 k) = ⊥ := by
    rw [eq_bot_iff]
    intro P hP
    rw [Submodule.mem_inf] at hP
    obtain ⟨h₁, h₂⟩ := hP
    rw [smDep3, mem_restrictSupport_iff] at h₁
    rw [smDep, mem_restrictSupport_iff] at h₂
    rw [Submodule.mem_bot, ← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have e₁ : t ≤ idlEqP p 1 a := h₁ ha
    have e₂ : idlEqP p 1 a ≤ k := h₂ ha
    linarith
  rw [maxIdealId, h, Submodule.map_bot]
/-- 化简后证明系数恒等式。 -/
private lemma aevalEqEqCoeff_5 (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι : Type}
    [Field K] [CommRing S] [Algebra K S] (x : Pt p ι S) (P : MvPolynomial ι (WittVector p K)) :
    ev K _ x ((mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) P).coeff 0) =
      (mvPolyWittVector p K x P).coeff 0 := by
  let f : MatCoeffCarrier K (m + 1) ι →+* S := (ev K (fun _ : ι => m + 1) x).toRingHom
  let φ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp
      ((WittVector.map f).comp (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K)))
  let ψ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp (mvPolyWittVector p K x)
  have key : φ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [φ, ψ, f, RingHom.comp_apply, mvPolyWittVector, coe_eval₂Hom, eval₂_C,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp
    · intro i
      simp only [φ, ψ, f, RingHom.comp_apply, mvPolyWittVector, coe_eval₂Hom, eval₂_X,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp only [ev, AlgHom.toRingHom_eq_coe, aevalId, Order.lt_add_one_iff, WittVector.coeff_mk,
        zero_le, ↓reduceDIte, RingHom.coe_coe]
      exact MvPolynomial.aeval_X _ _
  have h := congrArg (fun g => g P) key
  simpa [φ, ψ, f, WittVector.constantCoeff_apply, WittVector.map_coeff] using h
/-- 改写后证明PrimeCharPCond_73。 -/
theorem hunitBotEq : PrimeCharPCond_73 := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ ρ Q x zeroLeCardDistinct hQ hunit
  obtain ⟨E, -, hE⟩ := hQ
  rw [botEq_33 p (m + 1) _ (by exact_mod_cast zeroLeCardDistinct), Submodule.bot_mul,
    Submodule.mem_bot] at hE
  have hJA : (mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (matrixDependent ρ)).coeff 0 ≠ 0 := by
    intro h0
    have h1 := aevalEqEqCoeff_5 p m x (matrixDependent ρ)
    rw [h0, map_zero] at h1
    have hu := hunit.map (WittVector.constantCoeff (p := p) (R := S))
    rw [WittVector.constantCoeff_apply, ← h1] at hu
    exact not_isUnit_zero hu
  exact (mul_eq_zero.mp hE).resolve_left (pow_ne_zero _ hJA)
end Arithmetic.FixedDegree
end
end

/- P.M03458 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector maxIdealId)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
namespace ArithFixedDegreeCond_39
section Graded
variable {A ι : Type} [CommRing A] {Φ : ℕ → AddSubgroup A}
/-- 要求属于给定集合。 -/
private def CoeffCond_24 (Φ : ℕ → AddSubgroup A) (e : ℕ) (q : MvPolynomial ι A) : Prop :=
  ∀ a, q.coeff a ∈ Φ e
/-- 由hmono推出CoeffCond_24。 -/
private theorem coeffCond_24 (hmono : Monotone Φ) {e e' : ℕ} (h : e ≤ e')
    {q : MvPolynomial ι A} (hq : CoeffCond_24 Φ e q) : CoeffCond_24 Φ e' q :=
  fun a => hmono h (hq a)
/-- 改写后证明CoeffCond_24。 -/
private theorem coeffCondMvPoly_4 {e : ℕ} {r : A} (hr : r ∈ Φ e) :
    CoeffCond_24 Φ e (C r : MvPolynomial ι A) := by
  intro a
  classical
  rw [coeff_C]
  split_ifs
  · exact hr
  · exact zero_mem _
/-- 改写后证明CoeffCond_24。 -/
private theorem coeffCondMvPoly_3 (hmono : Monotone Φ) (honeA : (1 : A) ∈ Φ 0) (e : ℕ)
    (l : ι) : CoeffCond_24 Φ e (X l : MvPolynomial ι A) := by
  classical
  intro a
  rw [coeff_X]
  split_ifs
  · exact hmono (Nat.zero_le e) honeA
  · exact zero_mem _
/-- 化简后证明CoeffCond_24。 -/
private theorem coeffCond_40 {e : ℕ} {q r : MvPolynomial ι A} (hq : CoeffCond_24 Φ e q)
    (hr : CoeffCond_24 Φ e r) : CoeffCond_24 Φ e (q + r) :=
  fun a => by simpa using add_mem (hq a) (hr a)
/-- 改写后证明CoeffCond_24。 -/
private theorem coeffCond_50 {e : ℕ} {q r : MvPolynomial ι A} (hq : CoeffCond_24 Φ e q)
    (hr : CoeffCond_24 Φ e r) : CoeffCond_24 Φ e (q - r) :=
  fun a => by rw [coeff_sub]; exact sub_mem (hq a) (hr a)
/-- 改写后证明CoeffCond_24。 -/
private theorem coeffCondMembership {e : ℕ} {β : Type} (s : Finset β) (f : β → MvPolynomial ι A)
    (h : ∀ b ∈ s, CoeffCond_24 Φ e (f b)) : CoeffCond_24 Φ e (∑ b ∈ s, f b) :=
  fun a => by rw [coeff_sum]; exact sum_mem fun b hb => h b hb a
/-- 改写后证明CoeffCond_24。 -/
private theorem coeffCond_30 (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {e e' : ℕ} {q r : MvPolynomial ι A} (hq : CoeffCond_24 Φ e q) (hr : CoeffCond_24 Φ e' r) :
    CoeffCond_24 Φ (e + e') (q * r) := by
  classical
  intro a
  rw [coeff_mul]
  exact sum_mem fun u _ => hmul _ _ _ _ (hq _) (hr _)
/-- 改写后证明CoeffCond_24。 -/
private theorem coeffCondMvPoly_7 (honeA : (1 : A) ∈ Φ 0) : CoeffCond_24 Φ 0 (1 : MvPolynomial ι A) := by
  rw [← C_1]
  exact coeffCondMvPoly_4 honeA
/-- 用归纳法证明CoeffCond_24。 -/
private theorem coeffCond_48 (honeA : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) {e : ℕ}
    {q : MvPolynomial ι A} (hq : CoeffCond_24 Φ e q) (n : ℕ) : CoeffCond_24 Φ (n * e) (q ^ n) := by
  induction n with
  | zero => simpa using coeffCondMvPoly_7 honeA
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact coeffCond_30 hmul ih hq
/-- 用归纳法证明CoeffCond_24。 -/
private theorem coeffCondMemProd (honeA : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {β : Type}
    (s : Finset β) (f : β → MvPolynomial ι A) (d : β → ℕ)
    (h : ∀ b ∈ s, CoeffCond_24 Φ (d b) (f b)) :
    CoeffCond_24 Φ (∑ b ∈ s, d b) (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffCondMvPoly_7 honeA
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact coeffCond_30 hmul (h b (Finset.mem_insert_self b s))
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))
/-- 用归纳法证明属于给定集合。 -/
private theorem prodMemSum_15 (honeA : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {β : Type}
    (s : Finset β) (f : β → A) (d : β → ℕ) (h : ∀ b ∈ s, f b ∈ Φ (d b)) :
    ∏ b ∈ s, f b ∈ Φ (∑ b ∈ s, d b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using honeA
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact hmul _ _ _ _ (h b (Finset.mem_insert_self b s))
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))
/-- 改写后证明属于card。 -/
private theorem univMembership (honeA : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι A) {e : ℕ} (h : ∀ i j, N i j ∈ Φ e) : N.det ∈ Φ (card ι * e) := by
  rw [Matrix.det_apply]
  refine sum_mem fun τ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  have := prodMemSum_15 honeA hmul Finset.univ (fun i => N (τ i) i) (fun _ => e) fun i _ => h _ _
  simpa [Finset.sum_const, Finset.card_univ] using this
/-- 改写后证明属于card。 -/
private theorem kernelMemDim (hmono : Monotone Φ) (honeA : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι A) {e : ℕ} (h : ∀ i j, N i j ∈ Φ e) (i j : ι) :
    N.adjugate i j ∈ Φ (card ι * e) := by
  rw [Matrix.adjugate_apply]
  refine univMembership honeA hmul _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact hmono (Nat.zero_le e) honeA
    · exact zero_mem _
  · exact h a b
end Graded
section Expansion
variable {A ι : Type} [CommRing A] (x : ι → A)
/-- 改写后证明系数恒等式。 -/
private theorem coeffEq_138 (P : MvPolynomial ι A) (a : A) (n : ι) (m : ι →₀ ℕ) :
    (P * (C a + X n)).coeff m = P.coeff m * a + (P * X n).coeff m := by
  have h1 : (P * C a).coeff m = P.coeff m * a := by rw [mul_comm, coeff_C_mul, mul_comm]
  rw [mul_add]
  simp [h1]
/-- 用归纳法证明系数恒等式。 -/
private theorem aevalEqEval_32 (F : MvPolynomial ι A) :
    (aeval (fun l => C (x l) + X l) F).coeff 0 = eval x F := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, ← hf, ← hg]; simp
  | mul_X f n hf =>
    rw [map_mul, aeval_X, coeffEq_138, hf, coeff_mul_X']
    simp [mul_comm]
/-- 用归纳法证明系数恒等式。 -/
private theorem aevalEqEval_31 (j : ι) (F : MvPolynomial ι A) :
    (aeval (fun l => C (x l) + X l) F).coeff (Finsupp.single j 1) = eval x (pderiv j F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a =>
    have hNeA : (0 : ι →₀ ℕ) ≠ Finsupp.single j 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [coeff_C, hNeA]
  | add f g hf hg => rw [map_add, map_add, map_add, ← hf, ← hg]; simp
  | mul_X f n hf =>
    have hsum : ((aeval fun l => C (x l) + X l) f * (C (x n) + X n)).coeff (Finsupp.single j 1) =
        ((aeval fun l => C (x l) + X l) f).coeff (Finsupp.single j 1) * x n +
          ((aeval fun l => C (x l) + X l) f * X n).coeff (Finsupp.single j 1) := by
      exact coeffEq_138 _ _ _ _
    rw [map_mul, aeval_X, hsum, hf, coeff_mul_X', pderiv_mul, map_add, map_mul, map_mul, eval_X]
    by_cases hn : n = j
    · subst hn
      simp only [Finsupp.mem_support_iff, Finsupp.single_eq_same, ne_eq, one_ne_zero,
        not_false_eq_true, ↓reduceIte, tsub_self]
      rw [aevalEqEval_32, pderiv_X_self, map_one, mul_one]
    · have hn' : n ∉ (Finsupp.single j 1).support := by simp [hn]
      simp only [hn', ↓reduceIte]
      rw [pderiv_X_of_ne hn, map_zero, mul_zero, add_zero]
/-- 由整数约束推出CoeffCond_24。 -/
private theorem coeffCondGtAdd_2 {Φ : ℕ → AddSubgroup A}
    (hmono : Monotone Φ) (honeA : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) {c k : ℕ}
    (hx : ∀ l, x l ∈ Φ c) (F : MvPolynomial ι A) (hF : ∀ a, F.coeff a ∈ Φ 0)
    (hdegAux : ∀ b ∈ F.support, (b.sum fun _ e => e) ≤ k) :
    CoeffCond_24 Φ (c * k) (aeval (fun l => C (x l) + X l) F) := by
  classical
  have hl : ∀ l, CoeffCond_24 Φ c (C (x l) + X l : MvPolynomial ι A) :=
    fun l => coeffCond_40 (coeffCondMvPoly_4 (hx l)) (coeffCondMvPoly_3 hmono honeA c l)
  rw [F.as_sum, map_sum]
  refine coeffCondMembership _ _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  have hprodA := coeffCondMemProd honeA hmul b.support (fun i => (C (x i) + X i) ^ b i)
    (fun i => b i * c) fun i _ => coeffCond_48 honeA hmul (hl i) _
  have hsum : ∑ i ∈ b.support, b i * c ≤ c * k := by
    rw [← Finset.sum_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (hdegAux b hb)
  exact coeffCond_24 hmono (by omega) (coeffCond_30 hmul (coeffCondMvPoly_4 (hF b)) hprodA)
end Expansion
/-- 借助单调性证明OfEquivEquivCond。 -/
private theorem gcongrAux {p : ℕ} {K S η : Type} [Field K] [CommRing S]
    [Algebra K S] {n : ℕ} {w : η → WittVector p S} (hmono : Monotone (submodAux_17 p K n w))
    {c c' : ℝ} (h : c ≤ c') {a : WittVector p S} (ha : OfEquivEquivCond p K n w c a) :
    OfEquivEquivCond p K n w c' a :=
  fun j hj => hmono (by gcongr) (ha j hj)
/-- 由carrier构造该量。 -/
private def addSubgroupWittVector_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (n : ℕ) (w : η → WittVector p S) (hmono : Monotone (submodAux_17 p K n w))
    (hzeroA : OfEquivEquivCond p K n w 0 0)
    (haddAux : ∀ (c : ℕ) a b, OfEquivEquivCond p K n w c a → OfEquivEquivCond p K n w c b →
      OfEquivEquivCond p K n w c (a + b) ∧ OfEquivEquivCond p K n w c (-a)) (e : ℕ) :
    AddSubgroup (WittVector p S) :=
  { carrier := {a | OfEquivEquivCond p K n w e a}
  , add_mem' ha hb := (haddAux e _ _ ha hb).1
    zero_mem' := gcongrAux hmono (Nat.cast_nonneg e) hzeroA
    neg_mem' ha := (haddAux e _ _ ha ha).2 }
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addLePow_10 (c k : ℕ) : 3 * (c + c * k + k * (c * k)) ≤ (c + k + 2) ^ 4 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · have h3 : 3 ≤ c + k + 2 := by omega
    have hc1 : c ≤ c + k + 2 := by omega
    have hk : (k + 1) ^ 2 ≤ (c + k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc 3 * (c + c * k + k * (c * k)) ≤ 3 * c * (k + 1) ^ 2 := by nlinarith [Nat.zero_le (c * k)]
      _ ≤ (c + k + 2) * (c + k + 2) * (c + k + 2) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul h3 hc1) hk
      _ = (c + k + 2) ^ 4 := by ring
end ArithFixedDegreeCond_39
open ArithFixedDegreeCond_39 in
/-- 用外延性验证该结论。 -/
theorem hspanHcard : ArithFixedDegreeCond_39 := by
  intro hspanA hinv p _ m c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x w hcard hρ hx hJA
  obtain ⟨hHspan_5, hHspan_2, -, -, hint, hWittVector_18, hHspan_4, -⟩ := hspanA p K (m + 1) η S w
  have hzeroA : OfEquivEquivCond p K (m + 1) w 0 0 := by simpa using hint 0
  let Φ := addSubgroupWittVector_3 p K (m + 1) w hHspan_5 hzeroA hWittVector_18
  have hmono : Monotone Φ := fun a b hab y hy =>
    gcongrAux hHspan_5 (by exact_mod_cast hab) hy
  have honeA : (1 : WittVector p S) ∈ Φ 0 := by
    change OfEquivEquivCond p K (m + 1) w ((0 : ℕ) : ℝ) 1
    simpa using hint 1
  have hmul : ∀ a b (y z : WittVector p S), y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b) :=
    fun a b y z hy hz => hHspan_4 a b y z hy hz
  have hx' : ∀ l, x l ∈ Φ c := hx
  have hconst : ∀ r : WittVector p K, WittVector.map (algebraMap K S) r ∈ Φ 0 := by
    intro r
    change OfEquivEquivCond p K (m + 1) w ((0 : ℕ) : ℝ) _
    intro j _
    rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one]
    have := Submodule.smul_mem _ (r.coeff j) hHspan_2
    simpa using this
  let F : ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
    fun i => MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)
  have hexpAux : ∀ i, CoeffCond_24 Φ (c * k) (aeval (fun l => C (x l) + X l) (F i)) := by
    intro i
    refine coeffCondGtAdd_2 x hmono honeA hmul hx' (F i) (fun a => ?_) fun b hb => ?_
    · rw [coeff_map]
      exact hconst _
    · exact (le_totalDegree (support_map_subset _ _ hb)).trans (hρ i)
  have hvalAux : ∀ i, mvPolyWittVector p K x (ρ i) = (aeval (fun l => C (x l) + X l) (F i)).coeff 0 := by
    intro i
    rw [aevalEqEval_32, eval_map]
    rfl
  have h0 : ∀ l, (mvPolyWittVector_8 p ρ x l).coeff 0 = 0 ∧
      CoeffCond_24 Φ (c * k) (mvPolyWittVector_8 p ρ x l) := by
    rintro (s | i)
    · exact ⟨coeff_zero_X _, coeffCondMvPoly_3 hmono honeA _ _⟩
    · refine ⟨?_, ?_⟩
      · simp only [mvPolyWittVector_8, Sum.elim_inr, coeff_sub, coeff_C, ↓reduceIte]
        rw [hvalAux i, sub_self]
      · simp only [mvPolyWittVector_8, Sum.elim_inr]
        refine coeffCond_50 (hexpAux i) (coeffCondMvPoly_4 ?_)
        rw [hvalAux i]
        exact hexpAux i 0
  let M : Matrix (σ ⊕ ν) (σ ⊕ ν) (WittVector p S) :=
    Matrix.of fun i j => (mvPolyWittVector_8 p ρ x i).coeff (Finsupp.single j 1)
  have hM : ∀ i j, M i j ∈ Φ (c * k) := fun i j => (h0 i).2 _
  have hdetAux : M.det = mvPolyWittVector p K x (matrixDependent ρ) := by
    have h11Aux : M.toBlocks₁₁ = 1 := by
      ext s s'
      simp [M, mvPolyWittVector_8, Matrix.toBlocks₁₁, Matrix.one_apply, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
    have h12 : M.toBlocks₁₂ = 0 := by
      ext s i
      simp [M, mvPolyWittVector_8, Matrix.toBlocks₁₂, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
    have memComplSingletonIff_2 : M.toBlocks₂₂ =
        (mvPolyWittVector p K x).mapMatrix (Matrix.of fun i j => pderiv (Sum.inr j) (ρ i)) := by
      ext i j
      simp only [M, mvPolyWittVector_8, Matrix.toBlocks₂₂, Matrix.of_apply, Sum.elim_inr,
        coeff_sub, coeff_C, RingHom.mapMatrix_apply, Matrix.map_apply]
      have hNeA : (0 : σ ⊕ ν →₀ ℕ) ≠ Finsupp.single (Sum.inr j) 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      simp only [hNeA, ↓reduceIte, sub_zero]
      rw [aevalEqEval_31, pderiv_map, eval_map]
      rfl
    rw [← Matrix.fromBlocks_toBlocks M, h11Aux, h12, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul, memComplSingletonIff_2, ← RingHom.map_det]
    rfl
  obtain ⟨a', ha', hHa⟩ := hJA.2
  let B : Matrix (σ ⊕ ν) (σ ⊕ ν) (WittVector p S) := a' • M.adjugate
  have hB : ∀ i j, B i j ∈ Φ (c + c * k + k * (c * k)) := by
    intro i j
    have := hmul _ _ _ _ hHa (kernelMemDim hmono honeA hmul M hM i j)
    exact hmono (Nat.add_le_add (Nat.le_add_right c (c * k)) (Nat.mul_le_mul_right _ hcard)) this
  have hMBound_8 : B * M = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hdetAux, mul_comm a', ha', one_smul]
  obtain ⟨g, hg⟩ := hinv (WittVector p S) (σ ⊕ ν) Φ (c + c * k + k * (c * k)) T
    (mvPolyWittVector_8 p ρ x) B hmono honeA hmul
    (fun l => ⟨(h0 l).1, fun a => hmono ((Nat.le_add_left _ c).trans (Nat.le_add_right _ _))
      ((h0 l).2 a)⟩) hB hMBound_8
  refine ⟨g, fun l => ⟨(hg l).1, fun a => ?_, (hg l).2.2.1, (hg l).2.2.2⟩⟩
  exact hmono (Nat.mul_le_mul_right _ (addLePow_10 c k)) ((hg l).2.1 a)
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector maxIdealId)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
namespace ArithFixedDegreeCond_34
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 用反证法证明系数为零。 -/
private theorem coeffEqZero_8 {Γ T : ℕ} {κ S : Type} [CommRing S]
    {P : psIdl S fun _ : κ => m + 1} (hP : P ∈ idealAux_12 p m Γ T κ S) {I : ProjH fun _ : κ => m + 1}
    (hI : index p m Γ I ≤ T) : P.coeff I = 0 := by
  by_contra h
  exact absurd (hP I (mem_support_iff.2 h)) (not_lt.2 hI)
omit [Fact p.Prime] in
/-- 改写后证明index的上界。 -/
private theorem indexBound_3 {Γ : ℕ} {κ : Type} {I J : ProjH fun _ : κ => m + 1} (h : I ≤ J) :
    index p m Γ I ≤ index p m Γ J := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold index; rw [map_add]; exact Nat.le_add_right _ _
omit [Fact p.Prime] in
/-- 改写后证明domDeg的上界。 -/
private theorem succPowLePowRightLe {κ : Type} [DecidableEq κ] {I J : ProjH fun _ : κ => m + 1} (h : I ≤ J)
    (l : κ) : domDeg p I l ≤ domDeg p J l := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold domDeg; rw [map_add]; exact Nat.le_add_right _ _
omit [Fact p.Prime] in
/-- 改写后证明属于给定集合。 -/
private theorem coeffMemDep {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (P P' : psIdl S fun _ : κ => m + 1) (J : ProjH fun _ : κ => m + 1) (𝔄 𝔅 : Submodule K S)
    (hP : ∀ I ≤ J, P.coeff I ∈ 𝔄) (hP' : ∀ I ≤ J, P'.coeff I ∈ 𝔅) : (P * P').coeff J ∈ 𝔄 * 𝔅 := by
  classical
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  exact Submodule.mul_mem_mul (hP _ (hq ▸ le_self_add)) (hP' _ (hq ▸ le_add_self))
/-- 逐点验证系数恒等式。 -/
private theorem evalEq_79 {A S ι : Type} [CommRing A] [CommRing S]
    (c : A →+* WittVector p S)
    (x y : Pt p ι S) (f : MvPolynomial ι A) (j : ℕ)
    (h : ∀ l, ∀ r ≤ j, (x l).coeff r = (y l).coeff r) :
    (eval₂ c x f).coeff j = (eval₂ c y f).coeff j := by
  have hxy : (⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ x) =
      ⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ y := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, WittVector.coeff_truncate]
    exact h l i (Nat.lt_succ_iff.mp i.2)
  have key : WittVector.truncate (j + 1) (eval₂ c x f) =
      WittVector.truncate (j + 1) (eval₂ c y f) := by
    rw [eval₂_comp_left, eval₂_comp_left, hxy]
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this
/-- 用外延性验证系数恒等式。 -/
private theorem aevalEqEqCoeff {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : Pt p ι S) (f : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j ≤ m) :
    ev K (fun _ : ι => m + 1) x ((mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) f).coeff j) =
      (mvPolyWittVector p K x f).coeff j := by
  set φ := APF.PPM.WCP.ev (p := p) K (fun _ : ι => m + 1) x with hφ
  have hmapAux : (WittVector.map (p := p) φ.toRingHom).comp
      (WittVector.map (algebraMap K (psIdl K fun _ : ι => m + 1))) =
        WittVector.map (p := p) (algebraMap K S) := by
    refine RingHom.ext fun a => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have h1 :
      φ ((mvPolyWittVector p K (APF.PPM.WCP.aevalId p (fun _ : ι => m + 1) K) f).coeff j) =
      (WittVector.map (p := p) φ.toRingHom
        (mvPolyWittVector p K (APF.PPM.WCP.aevalId p (fun _ : ι => m + 1) K) f)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  simp only [Arithmetic.submoduleMatrix.RationalPointAux.mvPolyWittVector, coe_eval₂Hom]
  rw [eval₂_comp_left, hmapAux]
  refine evalEq_79 _ _ _ f j fun l r hr => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, APF.PPM.WCP.aevalId,
    WittVector.coeff_mk]
  split
  · rw [hφ, APF.PPM.WCP.ev]
    exact MvPolynomial.aeval_X _ _
  · omega
/-- 改写后证明和式恒等式。 -/
private theorem aevalEqEqAdd_3 {K ι ν S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : Pt p ι S) (ρ : ν → MvPolynomial ι (WittVector p K)) (M : MatCoeffCarrier K (m + 1) ν) :
    ev K (fun _ : ι => m + 1) x
        (ev K (fun _ : ν => m + 1) (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) (ρ i)) M) =
      ev K (fun _ : ν => m + 1) (fun i => mvPolyWittVector p K x (ρ i)) M := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  exact aevalEqEqCoeff x (ρ v.1.1) (Nat.lt_succ_iff.mp v.2)
end ArithFixedDegreeCond_34
open ArithFixedDegreeCond_34 in
/-- 整理多项式得该结论。 -/
theorem matrixDependentCoeffMap : ArithFixedDegreeCond_13 → PrimeCharPCond_67 →
    ArithFixedDegreeCond_17 → ArithFixedDegreeCond_14 → ArithFixedDegreeCond_34 := by
  intro hVal hIso hdAux hJI hSLImpl hSub p _ m Γ t c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w I hΓ hk hT hρ
      hQ hvan hx hu hg
    hI htwAux
  obtain ⟨E, hE, hmem⟩ := hvan
  set z := wittVectorEval p m x g with hz
  set U := (mvPolyWittVector p K z (matrixDependent ρ)).coeff 0 ^ (E * p ^ m) with hU
  obtain ⟨V, hV, hVU⟩ := hJI hSLImpl hSub p m Γ c k T E K S σ ν η ρ x g w hΓ hk hT hE hρ hx hu hg
  have hN : wittVectorEval_3 p m x g Q = ev K _ z Q := rfl
  set 𝔐 := submodAux_57 p K (m + 1) k (fun i : ν => mvPolyWittVector p K x (ρ i)) *
    submodAux_17 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) with hAddEq_49
  let W' : Submodule K (psIdl S fun _ : σ ⊕ ν => m + 1) :=
    { carrier := {P | ∀ J, index p m Γ J ≤ T → ∑ i, domDeg p J (Sum.inr i) + p ^ m ≤ t * p ^ m →
        P.coeff J ∈ 𝔐}
    , add_mem' := fun ha hb J h1 h2 => by
        rw [AddMonoidAlgebra.coeff_add]; exact 𝔐.add_mem (ha J h1 h2) (hb J h1 h2)
      zero_mem' := fun J _ _ => by rw [AddMonoidAlgebra.coeff_zero]; exact 𝔐.zero_mem
      smul_mem' := fun a P hP J h1 h2 => by
        rw [MvPolynomial.coeff_smul]; exact 𝔐.smul_mem a (hP J h1 h2) }
  have hAddBd17 : ∀ P ∈ idealAux_12 p m Γ T (σ ⊕ ν) S, P ∈ W' := fun P hP J h1 _ => by
    rw [coeffEqZero_8 hP h1]; exact 𝔐.zero_mem
  obtain ⟨-, -, hIAux, -⟩ := hSLImpl p K (m + 1) η S w
  have hjj : submodAux_17 p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ) *
      submodAux_17 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ) ≤
          submodAux_17 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) := by
    have : (((c + k + 2) ^ 6 : ℕ) : ℝ) =
        (((c + k + 1) * (c + k + 2) ^ 5 : ℕ) : ℝ) + (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
      push_cast; ring
    rw [this]
    exact Submodule.mul_le.2 fun a ha b hb => hIAux _ _ a b ha hb
  have honeA : submodAux_57 p K (m + 1) k (fun i : ν => mvPolyWittVector p K x (ρ i)) ≤
      submodAux_57 p K (m + 1) k (fun i : ν => mvPolyWittVector p K x (ρ i)) * ⊤ := by
    intro a ha; simpa using Submodule.mul_mem_mul ha (Submodule.mem_top (x := (1 : S)))
  have htermA : ∀ M ∈ smDep3 p (fun _ : ν => m + 1) K 1 (t : ℝ) ⊓ smDep p (fun _ : ν => m + 1) K 1 k,
      ∀ B ∈ smDep p (fun _ : σ ⊕ ν => m + 1) K 1 k,
      V * ev K _ z (ev K (fun _ : ν => m + 1)
        (fun i => mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) M * B) ∈ W' := by
    intro M hM B hB
    rw [map_mul, aevalEqEqAdd_3]
    set A := ev K _ (fun i => WittVector.map C (mvPolyWittVector p K x (ρ i)) +
      aevalId p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M
    have hH := hVal hSub p m Γ c k T K S σ ν η ρ x g w M hΓ hg
    have hsplit : V * (ev K _ (fun i => mvPolyWittVector p K z (ρ i)) M * ev K _ z B) =
        A * (V * ev K _ z B) +
          (ev K _ (fun i => mvPolyWittVector p K z (ρ i)) M - A) * (V * ev K _ z B) := by ring
    rw [hsplit]
    refine W'.add_mem ?_ (hAddBd17 _ (Ideal.mul_mem_right _ _ hH))
    intro J hJA hJt
    have h1 := coeffMemDep (m := m) A (V * ev K _ z B) J
      (submodAux_57 p K (m + 1) k (fun i : ν => mvPolyWittVector p K x (ρ i)))
      (submodAux_17 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ))
      (fun I' hI' => hIso p m t k K S σ ν _ M I' hM
        (le_trans (Nat.add_le_add_right (Finset.sum_le_sum fun i _ => succPowLePowRightLe hI' _) _) hJt))
      (fun I' hI' => hjj (coeffMemDep (m := m) V (ev K _ z B) I' _ _
        (fun I'' hLhs => hV I'' ((indexBound_3 hLhs).trans ((indexBound_3 hI').trans hJA)))
        (fun I'' hLhs => hdAux hSLImpl hSub p m Γ c k T K S σ ν η ρ x g w B I'' hΓ hk hT hx hg hB
          ((indexBound_3 hLhs).trans ((indexBound_3 hI').trans hJA)))))
    exact h1
  have hallAux : ∀ P ∈ maxIdealId p K (m + 1) (t : ℝ) k
      (fun i => mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) * smDep p _ K 1 k,
      V * ev K _ z P ∈ W' := by
    intro P hP
    refine Submodule.mul_induction_on hP (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨M, hM, rfl⟩ := ha
      exact htermA M hM b hb
    · rw [map_add, mul_add]; exact W'.add_mem ha hb
  have hJ0Aux : ev K _ z ((mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (matrixDependent ρ)).coeff 0) =
      (mvPolyWittVector p K z (matrixDependent ρ)).coeff 0 := aevalEqEqCoeff z _ (Nat.zero_le _)
  have hfin : V * U * wittVectorEval_3 p m x g Q ∈ W' := by
    have := hallAux _ hmem
    rwa [map_mul, map_pow, hJ0Aux, ← hU, ← hN, ← mul_assoc] at this
  have hrestA : (V * U - 1) * wittVectorEval_3 p m x g Q ∈ W' :=
    hAddBd17 _ (Ideal.mul_mem_right _ _ hVU)
  have := W'.sub_mem hfin hrestA
  rw [show V * U * wittVectorEval_3 p m x g Q - (V * U - 1) * wittVectorEval_3 p m x g Q =
    wittVectorEval_3 p m x g Q by ring] at this
  exact this I hI htwAux
end Arithmetic.FixedDegree
end
end

/- P.M83655 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm modularCard
open Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open Arithmetic.One (lead AbsValMatrixCond)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open AbcStatement (ht)
open Fintype (card)
section Hyp
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} {φ : Type}
/-- 要求和式为正。 -/
def FactorialRelativeInequalityAt (d : NumFieldMatrixInfinitePlaceData F s r) (k θ g : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) (c : 𝓛.γ → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (Fin s ⊕ Fin r) F)
    (S : Finset (FinitePlace F)) : Prop :=
  0 < k ∧ 0 < s ∧ 0 < r ∧ s + r ≤ d.K ∧ d.D + 1 ≤ d.T ∧ d.T ≤ d.W ∧ (d.K + 1) ^ d.K ≤ d.W ∧
  r * d.T + 3 ≤ θ + d.y ∧
  20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) ≤ d.T ∧
  d.W ≤ g ∧ 𝓛.CardAbs g ∧ RelativeTangentData 𝓛 c d.x V A ∧ (exLogCard 0 2 g : ℝ) * (height c + cfAux_2 F) ≤ d.J ∧
  ∑ l, ht (d.x l) ≤ d.K * d.J ∧ ¬ MatrixVecMulCond_2 d.x V (d.J / k) ∧
  (∀ a l, QuotOfSize ((g + 1) ^ 3) (Sum.elim c d.x) (V a l)) ∧
  InfinitePlaceShiftCondCond d.K d.D d.W d.x d.J d.u d.infPlace d.κ₁ S ∧
  MatrixDetCond_13 d.x V (fun w => matrixAux_138 (d.κ₁ w) (d.u false)) d.ν d.L ∧ (∀ a, d.J / k < d.L a) ∧
  d.t = exLogCard 0 2 g
/-- 要求ch.shape等条件同时成立。 -/
def ShapeClsCond (d : NumFieldMatrixInfinitePlaceData F s r) (g : ℕ) (ch : ShapeOrderClsShapeData s r φ) : Prop :=
  (∀ f, (ch.shape f).ShiftCond d.W) ∧
  (∀ κ, κ.ShiftCond d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ ∧ ch.order (ch.cls κ τ) = τ) ∧
  (∀ j : Fin (s + 1), ((d.fldE (ch.π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0) ∧
  d.J ≤ exLogCard 0 2 g * ht (d.x ch.l₁)
/-- 以求和定义该量。 -/
def isLocalRingMaximalIdeal (d : NumFieldMatrixInfinitePlaceData F s r) (S : Finset (FinitePlace F)) : ℝ :=
  -(∑ w ∈ S with (d.κ₁ w).kind = 1, Real.log (w (d.u false)))
/-- 以求和定义mvP4。 -/
def NumFieldMatrixInfinitePlaceData.mvP4 (d : NumFieldMatrixInfinitePlaceData F s r) [Fintype φ] (ch : ShapeOrderClsShapeData s r φ) (j : Fin (s + 1)) :
    ℝ :=
  -(∑ w : InfinitePlace F, w.mult * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixAux_155 ch (d.clsInfinitePlace ch w) j).2 i i)) +
    ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixAux_155 ch (d.clsMatrix ch w) j).2 i i)))
end Hyp
/-- 要求ch。 -/
def NumFieldFinitePlaceCond_43 (P : ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ],
    NumFieldMatrixInfinitePlaceData F s r → ℕ → ℕ → ℕ → ShapeOrderClsShapeData s r φ → Finset (FinitePlace F) → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ] (d : NumFieldMatrixInfinitePlaceData F s r)
    (k θ g : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) (c : 𝓛.γ → F) V A (S : Finset (FinitePlace F))
    (ch : ShapeOrderClsShapeData s r φ), FactorialRelativeInequalityAt d k θ g 𝓛 c V A S → ShapeClsCond d g ch → P F s r φ d k θ g ch S
/-- 要求所需的π存在。 -/
def NumFieldMatrixCond_19 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (d : NumFieldMatrixInfinitePlaceData F s r)
  (V : Matrix (Fin s) (Fin s ⊕ Fin r) F), (∀ l, d.x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ d.ν = matrixAux_153 d.x V * C) →
  ∃ π : ℕ → Fin (s + r) → Fin s ⊕ Fin r,
    ∀ j : Fin (s + 1), ((d.fldE (π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0
/-- 要求ch。 -/
def CardBoundCond : Prop := MonotoneCondCond → NumFieldQuotOfSizeCond (exLogCard 0 1) → NumFieldFinitePlaceCond_43
  fun _ _ _ _ _ _ _ d _ θ g ch _ => (d.cardBd3 ch).NumHt d.W d.T θ (exLogCard 0 2 g)
/-- 要求ch。 -/
def CardBoundCond_4 : Prop := MatrixLeadCond → NumFieldFinitePlaceCond_43
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.cardBd3 ch).SignVec (d.finrankEqLogHeight ch e) d.D d.W d.T e d.t
/-- 要求ch。 -/
def CardBoundCond_3 : Prop := MatrixLeadCond → NumFieldFinitePlaceCond_43
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.cardBd3 ch).FieldEqSubmatrixCond (d.finrankEqLogHeight ch e) (· ≠ 0)
/-- 要求ch。 -/
def CardBoundCond_2 : Prop := MonotoneCondCond → NumFieldQuotOfSizeCond (exLogCard 0 1) → MatrixLeadCond → NumFieldFinitePlaceCond_43
  fun _ _ _ _ _ _ _ d _ _ g ch _ => ∀ e,
    (d.cardBd3 ch).EvalEqShapeCond (d.finrankEqLogHeight ch e) (ht · ≤ exLogCard 0 2 g * d.J)
/-- 要求维数为零。 -/
def NumFieldFinitePlaceCond_12 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ]
  (d : NumFieldMatrixInfinitePlaceData F s r) (k θ g : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) (c : 𝓛.γ → F) V A
  (S : Finset (FinitePlace F)) (ch : ShapeOrderClsShapeData s r φ), FactorialRelativeInequalityAt d k θ g 𝓛 c V A S →
  ShapeClsCond d g ch → ∀ e i, evalEqZero_4 (fun i => subst c (𝓛.ρ i)) (d.finrankEqLogHeight ch e) i = 0
/-- 要求基数至多为一。 -/
def InfinitePlaceCardBoundCond : Prop := AbsValMatrixCond → MatrixLeadCond → NumFieldFinitePlaceCond_43
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : InfinitePlace F) i,
    w ((d.cardBd3 ch).evalE2 (d.finrankEqLogHeight ch e) j (d.clsInfinitePlace ch w) i) ≤ 1
/-- 要求基数至多为一。 -/
def FinitePlaceCardBoundCond : Prop := AbsValMatrixCond → MatrixLeadCond → NumFieldFinitePlaceCond_43
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : FinitePlace F) i,
    w ((d.cardBd3 ch).evalE2 (d.finrankEqLogHeight ch e) j (d.clsMatrix ch w) i) ≤ 1
/-- 要求对数的上界。 -/
def FinrankSizeCond : Prop := AbsValMatrixCond → MatrixLeadCond → NumFieldFinitePlaceCond_43
  fun F _ _ s r _ _ d _ _ _ ch S => ∀ j : Fin (s + 1), isLocalRingMaximalIdeal d S +
    finrank ℚ F * (∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.logEvalIff -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * cfAux_2 F)) ≤ d.mvP4 ch j
/-- 要求d.J的上界。 -/
def SizeLogCond : Prop := NumFieldFinitePlaceCond_43 fun F _ _ s r _ _ d _ _ _ _ _ => ∀ j : Fin (s + 1),
  d.first ≤ j.val → ∀ R Γ : ℝ, 0 ≤ R → R ≤ 2 * d.K * d.J →
  R + ∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.logEvalIff -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * cfAux_2 F) ≤ Γ →
  d.J ≤ (d.T - 2 * d.polyMvP2 j - 1 : ℕ) * Γ - (d.D + 1) * R - 10 * (d.K + 1) ^ 2 * d.J -
    d.exSubalgAlgIndep j * d.logEvalIff
/-- 要求维数的上界。 -/
def FinrankCond_3 : Prop := AbsValMatrixCond → MatrixLeadCond → FinrankSizeCond → SizeLogCond → NumFieldInfinitePlaceCond_9 →
  NumFieldFinitePlaceCond_43 fun F _ _ s _ _ _ d _ _ _ ch _ => ∀ e (j : Fin (s + 1)), d.first ≤ j.val →
    finrank ℚ F * d.J ≤ infinitePlaceMult_2 ((d.finrankEqLogHeight ch e).β (some j)) (d.clsInfinitePlace ch) (d.clsMatrix ch)
/-- 要求维数的上界。 -/
def FinrankCond_4 : Prop := NumFieldInfinitePlaceCond_7 → NumFieldFinitePlaceCond_43 fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e,
  finrank ℚ F * d.J ≤ infinitePlaceMult_2 ((d.finrankEqLogHeight ch e).β none) (d.clsInfinitePlace ch) (d.clsMatrix ch)
/-- 要求和式的上界。 -/
def NumFieldFactorialCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k s r W T y g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), 0 < k → 0 < s → s + r ≤ K → T ≤ W → (K + 1) ^ K ≤ W →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  (exLogCard 0 2 g : ℝ) * (height c + cfAux_2 F) ≤ J → k ≤ g ∧ s + r ≤ g ∧ 0 ≤ J
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Arithmetic.V.SubIffFam Arithmetic.RelativeForm
open Arithmetic.One (AbsValMatrixCond)
/-- 改写后证明该结论。 -/
theorem infinitePlaceHbalanced (hz : NumFieldMatrixCond_11) (hh : NumFieldRelativeInequalityAt_2)
    (hb : NumFieldFactorialCond) (hfc : NumFieldMatrixCond_19) (hn : CardBoundCond) (hfi : CardBoundCond_4)
    (hu : CardBoundCond_3) (he : CardBoundCond_2) (hrel : NumFieldFinitePlaceCond_12) (hinf : InfinitePlaceCardBoundCond)
    (hfin : FinitePlaceCardBoundCond) (heightOneSpectrum_6 : FinrankCond_3) (hg : FinrankSizeCond) (hm : SizeLogCond)
    (hx : NumFieldInfinitePlaceCond_9) (hend : FinrankCond_4) (hMulEqZero_10 : NumFieldInfinitePlaceCond_7) : ArithFixedDegreeCond_6 := by
  intro hF hB hBD hQ hP hD hC F _ _ K k s r D W T θ y g 𝓛 c x V A J u infPlace κ₁ S ν L hk hs hK hbalanced
    hTSubsetIcc hKW hθ hT hTotalDegreeLeG hL isInt181 hJA hxJ hsvImpl hAevalEq_26 hUnivEqCardLeUniv hminAux hPowBound_81
  obtain ⟨hKLeG, hsg, hJ0Aux⟩ := hb F K k s r W T y g 𝓛.γ c J hk hs hK hTSubsetIcc hKW hT hTotalDegreeLeG hJA
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (hz F s x V (J / k) hs (div_nonneg hJ0Aux (Nat.cast_nonneg _)) isInt181.ne_zero isInt181.dual)
      hsvImpl
  obtain ⟨l₁, hl₁⟩ := hh hF hBD hQ F k s r g 𝓛 c x V A J hk hs hKLeG hsg isInt181 hAevalEq_26 hJA hsvImpl
  let d : NumFieldMatrixInfinitePlaceData F s r := ⟨K, D, W, T, y, exLogCard 0 2 g, J, x, ν, L, u, infPlace, κ₁⟩
  obtain ⟨π, hπ⟩ := hfc F s r d V isInt181.ne_zero isInt181.dual hminAux.1
  obtain ⟨φ, hφ, κ, τ, hcard, hValueNeZero_21, hsurj⟩ := hC s r K W hs hK hKW
  classical
  have hInlEq_17 : (⟨0, false, 0, .inl ⟨0, hs⟩⟩ : DepTauDep (Fin s ⊕ Fin r)).ShiftCond W :=
    ⟨fun _ => by simp, fun _ => rfl, fun h => absurd h (by simp)⟩
  have hNeA : Nonempty φ := ⟨(hsurj _ hInlEq_17 fun _ => finSumFinEquiv.symm).choose⟩
  let cls : DepTauDep (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ :=
    fun κ' τ' => if h : κ'.ShiftCond W then (hsurj κ' h τ').choose else Classical.choice hNeA
  let ch : ShapeOrderClsShapeData s r φ := ⟨π, l₁, κ, τ, cls⟩
  have hp : FactorialRelativeInequalityAt d k θ g 𝓛 c V A S :=
    ⟨hk, hs, hr, hK, hbalanced, hTSubsetIcc, hKW, hθ, hT, hTotalDegreeLeG, hL, isInt181, hJA, hxJ, hsvImpl, hAevalEq_26, hUnivEqCardLeUniv, hminAux, hPowBound_81,
      rfl⟩
  have hc : ShapeClsCond d g ch := by
    refine ⟨hValueNeZero_21, fun κ' h τ' => ?_, hπ, hl₁⟩
    have hEvalE7 : cls κ' τ' = (hsurj κ' h τ').choose := by
      have h' : κ'.ShiftCond W := h
      simp only [cls]
      split_ifs
      rfl
    show κ (cls κ' τ') = κ' ∧ τ (cls κ' τ') = τ'
    rw [hEvalE7]
    exact (hsurj κ' h τ').choose_spec
  refine ⟨φ, hφ, d.cardBd3 ch, hcard, hn hF hQ F s r φ d k θ g 𝓛 c V A S ch hp hc, fun e =>
    ⟨d.finrankEqLogHeight ch e, d.clsInfinitePlace ch, d.clsMatrix ch, rfl,
      hfi hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, hu hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      he hF hQ hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hrel F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hinf hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hfin hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, fun j hj => ?_⟩⟩
  cases j with
  | none => exact hend hMulEqZero_10 F s r φ d k θ g 𝓛 c V A S ch hp hc e
  | some j' => exact heightOneSpectrum_6 hP hD hg hm hx F s r φ d k θ g 𝓛 c V A S ch hp hc e j' (hj j' rfl)
end Arithmetic.FixedDegree
end
namespace Arithmetic.FixedDegree
open Arithmetic.V.SubIffFam
/-- 要求SizeLogCond。 -/
def ArithFixedDegreeCond_26 : Prop := MonotoneCondCond → SizeLogCond
end Arithmetic.FixedDegree
namespace Arithmetic.FixedDegree
open Arithmetic.V.SubIffFam
/-- 要求该结论。 -/
def ArithFixedDegreeCond_22 : Prop := MonotoneCondCond → InfinitePlaceCardBoundCond
/-- 要求FinrankSizeCond。 -/
def ArithFixedDegreeCond_50 : Prop := MonotoneCondCond → FinrankSizeCond
/-- 要求FinrankCond_3。 -/
def FinrankCondCond : Prop := MonotoneCondCond → FinrankCond_3
end Arithmetic.FixedDegree
namespace Arithmetic.FixedDegree
/-- 由hF推出该结论。 -/
theorem arithmeticFixedDegree_15 (hz : NumFieldMatrixCond_11) (hh : NumFieldRelativeInequalityAt_2)
    (hb : NumFieldFactorialCond) (hfc : NumFieldMatrixCond_19) (hn : CardBoundCond) (hfi : CardBoundCond_4)
    (hu : CardBoundCond_3) (he : CardBoundCond_2) (hrel : NumFieldFinitePlaceCond_12) (hinf : ArithFixedDegreeCond_22)
    (hfin : FinitePlaceCardBoundCond)
    (heightOneSpectrum_6 : FinrankCondCond) (hg : ArithFixedDegreeCond_50) (hm : ArithFixedDegreeCond_26) (hx : NumFieldInfinitePlaceCond_9)
    (hend : FinrankCond_4) (hMulEqZero_10 : NumFieldInfinitePlaceCond_7) : ArithFixedDegreeCond_6 := fun hF =>
  infinitePlaceHbalanced hz hh hb hfc hn hfi hu he hrel
    (hinf hF) hfin (heightOneSpectrum_6 hF) (hg hF) (hm hF) hx hend hMulEqZero_10 hF
end Arithmetic.FixedDegree
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps Arithmetic.RelativeForm
open AbcStatement (ht logarithmicRadical)
/-- 要求ht的上界。 -/
def NumFieldFinrankCond_214 (r n C B : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F]
  [NumberField F]
  [Algebra k F], finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x + Real.log |(discr F : ℝ)| / finrank ℚ F) + C *
      logFinrank B k
/-- 要求factorial。 -/
def FactorialCond_16 : Prop := ∀ r n : ℕ,
  NumFieldFinrankCond_214 r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))
    (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))
/-- 要求FactorialCond_16。 -/
def FactorialCondCond_14 : Prop := NumFieldLogFinrankCond → MonotoneCondCond → NumFieldCardCond_2 → (∀ d, NumFieldHeightCond_2 d (exLogCard d
  3)) →
  NumFieldFinrankCond_26 → NumFieldFinrankCond_24 → FactorialCond_16
/-- 改写后证明该结论。 -/
theorem sharpInequalityFixedDegree_3 (h : FactorialCond_16) : SharpInequalityFixedDegree := fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [logFinrank, logRootDiscr, discr_rat] using this
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
  Arithmetic.RelativeForm
open AbcStatement (ht logarithmicRadical)
/-- 取该量为8 * (d + 3) + 1460 * (d + 11)。 -/
def arithmeticFixedDegree_3 (d : ℕ) : ℕ := 8 * (d + 3) + 1460 * (d + 11)
/-- 用幂运算定义该量。 -/
def arithmeticFixedDegree_5 (d L : ℕ) : ℕ := exLogCard d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))
/-- 用幂运算定义finrankBound_11。 -/
def finrankBound_11 (d n L : ℕ) : ℕ := factorialAux_16 (Arithmetic.One.factorialAux_3 d ^ 3) (2 * (n + 2)) (L + 8
  * (d + 3)) d
/-- 定义finrankBound_23的取值规则。 -/
def finrankBound_23 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => exLogCard d 3 (2 ^ 2 ^ L)
  | s + 1, L => 2 ^ 2 ^ finrankBound_11 d n L * (arithmeticFixedDegree_5 d L + 1) ^ (d + 1) *
      finrankBound_23 d n s (L + arithmeticFixedDegree_3 d)
/-- 定义maxFinrankBound的取值规则。 -/
def maxFinrankBound (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, L => max (2 ^ finrankBound_11 d n L) (maxFinrankBound d n s (L + arithmeticFixedDegree_3 d))
/-- 要求CardAbs。 -/
def ArithFixedDegreeCond_44 : Prop := ∀ (σ : Type) (r : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (g g' : ℕ), g ≤ g' → 𝓛.CardAbs g →
  𝓛.CardAbs g'
/-- 要求存在性。 -/
def NumFieldHeightCond_6 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d : ℕ), ∃ (𝓛 : IsAlgClosedCharZeroCond_2 (Fin d) 0)
  (c : 𝓛.γ → k),
  𝓛.s = d ∧ 𝓛.CardAbs 0 ∧ height c = 1 ∧ ∀ a, LamAevalCond 𝓛 c a
/-- 要求exLogCard的上界。 -/
def ArithFixedDegreeCond_8 : Prop := ∀ d b : ℕ, b ≤ exLogCard d 3 b
/-- 要求exLogCard的上界。 -/
def ArithFixedDegreeCond_28 : Prop := ∀ d b b' : ℕ, b ≤ b' → exLogCard d 3 b ≤ exLogCard d 3 b'
/-- 要求幂的上界。 -/
def ArithFixedDegreeCond_36 : Prop := ∀ d L : ℕ, (arithmeticFixedDegree_5 d L + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (L + arithmeticFixedDegree_3 d)
/-- 要求所需的renameAux_8存在。 -/
def NumFieldFinrankCond_27 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra
  k F]
  (d n L s : ℕ) (x₀ : F) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s + 1 → 𝓛.CardAbs (2 ^ 2 ^ L) → LamAevalCond 𝓛 c (lmulCharpoly k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ intCoeff x₀ →
  (2 ^ 2 ^ finrankBound_11 d n L : ℕ) * (height c + logFinrank (2 ^ finrankBound_11 d n L) k) ≤
    ht x₀ →
  ∃ (renameAux_8 : IsAlgClosedCharZeroCond_2 (Fin d) 0) (c' : renameAux_8.γ → k), renameAux_8.s = s ∧ renameAux_8.CardAbs (2 ^ 2 ^ (L + arithmeticFixedDegree_3 d)) ∧
    LamAevalCond renameAux_8 c' (lmulCharpoly k d x₀) ∧ height c' ≤ ((arithmeticFixedDegree_5 d L + 1) ^ (d + 1) : ℕ) *
      height c
/-- 要求该结论。 -/
def NumFieldFinrankCond_162 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
  [Algebra k F]
  (d n s L : ℕ) (x₀ : F) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s → 𝓛.CardAbs (2 ^ 2 ^ L) → LamAevalCond 𝓛 c (lmulCharpoly k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ intCoeff x₀ →
  (finrankBound_23 d n s L : ℝ) * (height c + logFinrank (maxFinrankBound d n s L) k) ≤ ht x₀ → False
/-- 要求和式的上界。 -/
def NumFieldLogarithmicRadical_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x₀ : F) (Y : ℝ), 0 ≤
  Y →
  (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) + Y < ht x₀ →
  ht x₀ / (n + 2) ≤ intCoeff x₀ ∧ Y < ht x₀
/-- 要求finrankBound_23。 -/
def FinrankBoundCond_4 : Prop := ∀ r n : ℕ,
  NumFieldFinrankCond_214 r n (2 * finrankBound_23 r n r (r + n + 2)) (maxFinrankBound r n r (r + n + 2))
/-- 要求维数的上界。 -/
def FinrankBoundCond_2 : Prop := ∀ d n s L : ℕ,
  finrankBound_23 d n s L ≤ 2 ^ 2 ^ (finrankBound_11 d n (L + (s + 1) * arithmeticFixedDegree_3 d) + s + 2)
/-- 要求maxFinrankBound的上界。 -/
def FinrankBoundCond_3 : Prop := ∀ d n s L : ℕ, maxFinrankBound d n s L ≤ 2 ^ finrankBound_11 d n (L + s *
  arithmeticFixedDegree_3 d)
/-- 要求维数的上界。 -/
def FinrankBoundFactorialCond : Prop := ∀ d n : ℕ, 1 ≤ d →
  finrankBound_11 d n (d + n + 2 + (d + 1) * arithmeticFixedDegree_3 d) + d + 3 ≤ (d + 3).factorial ^ 160 * (n
    + 2) ^ 2
/-- 要求该结论。 -/
def ArithFixedDegreeCond_38 : Prop := MonotoneCondCond → ArithFixedDegreeCond_8
/-- 要求该结论。 -/
def ArithFixedDegreeCond_31 : Prop := MonotoneCondCond → ArithFixedDegreeCond_28
/-- 要求该结论。 -/
def ArithFixedDegreeCond_33 : Prop := MonotoneCondCond → ArithFixedDegreeCond_36
/-- 要求该结论。 -/
def ArithFixedDegreeCond_4 : Prop := NumFieldLogFinrankCond → NumFieldCardCond_2 → NumFieldFinrankCond_24 → ArithFixedDegreeCond_8 → ArithFixedDegreeCond_36 →
  ArithFixedDegreeCond_44 → NumFieldFinrankCond_27
/-- 要求该结论。 -/
def FactorialCondCond_15 : Prop := NumFieldLogFinrankCond → ArithFixedDegreeCond_8 → NumFieldFinrankCond_27 → (∀ d, NumFieldHeightCond_2 d (exLogCard d 3)) →
  NumFieldFinrankCond_26 → NumFieldFinrankCond_162
/-- 要求FinrankBoundCond_4。 -/
def FactorialCondCond_12 : Prop := NumFieldLogFinrankCond → NumFieldHeightCond_6 → ArithFixedDegreeCond_44 → NumFieldLogarithmicRadical_2 →
  NumFieldFinrankCond_162 →
  FinrankBoundCond_4
/-- 要求FinrankBoundCond_2。 -/
def FactorialCondCond_3 : Prop := ArithFixedDegreeCond_28 → ArithFixedDegreeCond_36 → FinrankBoundCond_2
/-- 要求FactorialCond_16。 -/
def FactorialCondCond_16 : Prop := NumFieldLogFinrankCond → FinrankBoundCond_4 → FinrankBoundCond_2 → FinrankBoundCond_3 →
  FinrankBoundFactorialCond →
  FactorialCond_16
end Arithmetic.FixedDegree
end
end

/- P.M71211 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
namespace Arithmetic.FixedDegree
open Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.Variants Arithmetic.Variants.PrAxioms Arithmetic.AllDegreesForm
  Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.RelativeForm
/-- 记录相对递推所需的代数消元、线性张成、分解及基数界。 -/
structure BirationalData : Prop where
  specIdentity : RelativeFormEffectiveFormCond_2
  algebra : RelativeFormEffectiveFormCond
  wide : RelativeFormEffectiveFormCond_3
  univA : EffectiveFormRelativeFormCond
  input : TaylorExpansionEffectiveForm
  chain : EffectiveFormExplicitInequalities_2
  primeCharP_3 : NcardCondCardCondCond
  mvPolyAux_50 : PhaseSurjectiveSurjectivePhaseData
  linear : ArithFixedDegreeCond_9
  inverse : AddSubgroupMvPolyCond
  normLePow : MvPolyTotalDegreeCond_15
  existsMvPolyAeval_3 : ArithFixedDegreeCond_2
  normal : ArithFixedDegreeCond_10
  chartA : ArithFixedDegreeCond_16
  polyAux_3 : PrimeCharPCond_34
  midCells : ArithFixedDegreeCond
  lLeSr : LenCondCardCondCond
  plain : CardCondLenCondCond_2
  kinds : CardCondLenCondCond_5
  leafAux : CardCondLenCondCond_4
  decomposition : MatrixLeadCond
  cardBd3 : CardCondLenCondCond
  small : CardCondLenCondCond_3
  step : AbcRelativeFixedDegreeCond_2
  algebraicIndependentGtIdeal : AbcRelativeFixedDegreeCond
/-- 先用单调性逐层传递增长界，再把分母估计和线性估计代入有限集合的基数界。 -/
theorem leafClear (s : BirationalData) : NumFieldRelativeInequalityAt_4 := by
  have leaf : ∀ {P}, IntermediateFieldSubmodMatrixData P → P (exLogCard 0 1) := fun h => h 0 _ _ (bGtPowLePowRight (i := 0) arithmeticAux_17)
  have clear := WittTaylorExpansion.aevalEq_54 arithmeticSubmodMatrix
  have span := UniformlyEncardCond.monotoneWittVector
  have den := MemSingletonMulMulHeightFunProdEqTheory.hnElim hnormValuePos
  have lin := s.linear s.mvPolyAux_50
  exact s.small valueNonnegUnfold arithmeticAux_17 span (s.primeCharP_3 heightOneSpectrumVal_7 arithmeticAux_101)
    (s.lLeSr span lin (s.existsMvPolyAeval_3 span lin s.normLePow) (s.normal span s.mvPolyAux_50 lin s.inverse)
      (s.chartA span s.mvPolyAux_50 lin) s.polyAux_3 _ (s.midCells span arithmeticAux_17 fun a =>
        clearElim clear WittVan.elim a _ _ (bGtPowLePowRight (i := 0) arithmeticAux_17)))
    (s.plain boundedDegree_2)
    (s.cardBd3 arithmeticAux_17 boundedDegree_2 den (leaf HeightResidueShortCoversData.hstepAeval) One.aEqEmpty
      (s.kinds (elimLogPos hnormUnits) (finrankInfinitePlace hnormValuePos))
          (s.leafAux den) s.decomposition)
    (s.chain valueNonnegUnfold arithmeticAux_17 den boundedDegree_2 (leaf shortFilter.2.2)
        (leaf HeightResidueShortCoversData.hstepHsize)
      (leaf HeightResidueShortCoversData.hstepAeval) (s.input span clear)
      (s.univA valueNonnegUnfold arithmeticAux_17 (hgFinrankExp hnormUnits)
          (leaf HeightResidueShortCoversData.hGGAsSum)
        (s.wide valueNonnegUnfold arithmeticAux_17 (leaf (maxStep boundedDegreeCardEq)))
        (s.algebra arithmeticSubmodMatrix span (s.specIdentity span))))
/-- 分别取纤维的根与高度估计，消去局部假设，最后以基数界完成相对次数的递推。 -/
theorem abcRelativeFixedDegree (s : BirationalData) : AbcRelativeFixedDegree :=
  have fibre := UniformEffectiveAlgebra.bGtHeight arithmeticAux_17
  s.algebraicIndependentGtIdeal valueNonnegUnfold arithmeticAux_17 (cutUniv PrimeCharPCond.evRange)
    (fun d => hstepHsize_2 d _ _ (bGtPowLePowRight (i := 2) arithmeticAux_17) (bGtSuccPos fibre d fibre.root 1)
      (parametersBGt fibre d 0))
    lmulCharpoly_2 (s.step valueNonnegUnfold arithmeticAux_17 basisCard
      (fun d => inlInr_28 hstepPowerSeries d _ _ (bGtPowLePowRight (i := 2) arithmeticAux_17)
          (bGtSuccPos fibre d fibre.height 1)
        (parametersBGt fibre d 0))
      totalDegreeCard lmulCharpoly_2
      (rootsAux_3 ⟨hcongStepHunitOrder, lmulCharpolyPowerSeries, fEqArith, algebraicClosureArith, toAlgebraOfAlgebraMapEq,
          keyMaximalIdeal, subNeZeroFinitePlace,
        ClsPrimesCondition.finitePlaceRangeFilter, ClsPrimesCondition.linearPlace, mvPolyFactorial⟩) (leafClear s))
end Arithmetic.FixedDegree
end

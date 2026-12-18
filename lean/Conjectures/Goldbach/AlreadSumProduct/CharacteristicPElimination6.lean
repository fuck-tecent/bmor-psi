import Conjectures.Goldbach.AlreadSumProduct.CharacteristicPElimination3
import Conjectures.Goldbach.AlreadSumProduct.BlowupSubstitution2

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

/-! 在正特征下利用权与次数逐步消元。 -/

/- P.M49725 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Fintype (card)
/-- 取值为 ⟨(i, 0), Nat.succ_pos m⟩。 -/ def elimInr_2 {ι : Type} (m : ℕ) (i : ι) : inrE fun _ : ι => m + 1 := ⟨(i, 0), Nat.succ_pos m⟩
/-- 用和定义 elimInr_6。 -/ def elimInr_6 {ι : Type} (m : ℕ) (v : ι × Fin m) : inrE fun _ : ι => m + 1 :=
  ⟨(v.1, (v.2 : ℕ) + 1), by simp⟩
/-- 用有限和定义 supportRename。 -/ def supportRename (p : ℕ) (K : Type) [Field K] {ι : Type} {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) : MatCoeffCarrier K (m + 1) ι :=
  ∑ b ∈ q.support, rename (fun i => elimInr_2 m (e.symm i)) (q.coeff b) *
    (∏ i, X (elimInr_2 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b)) *
    ∏ v ∈ b.support, X (elimInr_6 m (e.symm v.1, v.2)) ^ b v
/-- 用支撑定义 submodMvPoly_2。 -/ def submodMvPoly_2 (p : ℕ) (K : Type) [Field K] (n m : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  restrictSupport K {a | ∀ i, a i ≤ p ^ m}
/-- 用维特向量定义 mvPolyWittVector_7。 -/ def mvPolyWittVector_7 {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (i : Fin n) : MvPolynomial (Fin n) (WittVector p K) :=
  Sum.elim (fun _ => X i) (fun k => rename e (ρ k)) (e.symm i)
/-- 用维特向量定义 mvPolyAux_85。 -/ def mvPolyAux_85 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (WittVector p K)) : MvPolynomial (Fin n) K :=
  ((Matrix.of fun i j => pderiv j (f i)).det).map (WittVector.constantCoeff (p := p) (R := K))
/-- 用有限和定义 mvPolyAux_86。 -/ def mvPolyAux_86 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) :
    mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ q.support, C (q.coeff b * (∏ i, X i ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (analyticAtMatrix p) b)) * ∏ v ∈ b.support, η v ^ b v
/-- 以 2 ^ 2 ^ y 作为左端的上界。 -/ def ArithCond_80 : Prop := ∀ g δ l y n : ℕ, n ≤ g → (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y
/-- 规定所列各项维特向量条件。 -/ def PrimeCharPCond_63 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p] [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (g δ l y : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν))), SubmodCoeffCond p K → ComputableAddSubgroupCond →
  ∀ η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
    mvPolyWittVector_2 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ v, PolyH (analyticAtMatrix p) (analyticAtMatrix p v) (η v) ∧ ∀ b, ((η v).coeff b).totalDegree ≤
    4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1) * analyticAtMatrix p v) →
  0 < card ν → card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
  (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  let n := card (σ ⊕ ν); let m := 2 ^ l; let D := l + 10 * g + 10; let W := g * 2 ^ l * D
  ∃ q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m, q ≠ 0 ∧ (∀ b, q.coeff b ∈ submodMvPoly_2 p K n m) ∧
    (∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 10 * n + 10) * p ^ m) ∧
    PolyH (analyticAtMatrix p) (W * p ^ m) q ∧
    (∀ (e' : Fin n → ℤ) i₀, PolyH (mvPolynomialWittVector_3 p i₀) ((l + 10 * n + 10 + ∑ i, (e' i).natAbs) * p ^ m)
      (aevalInlEq p _ m e' i₀ q)) ∧
    ∀ b, (∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ m < l * p ^ m) →
      (mvPolyAux_86 p K D (W * p ^ m) (mvPolyAux_85 (p := p) (mvPolyWittVector_7 e ρ)) η q).coeff b = 0
/-- 规定 domDeg p a l ≤ (D + 1) * p ^ m。 -/ def PrimeMvPolyCond_15 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [DecidableEq ι]
  (n : ℕ) (e : ι ≃ Fin n) (m D : ℕ) (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m),
  (∀ b, q.coeff b ∈ submodMvPoly_2 p K n m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ D * p ^ m) →
    ∀ a ∈ (supportRename p K e m D q).support, ∀ l, domDeg p a l ≤ (D + 1) * p ^ m
/-- 规定 supportRename p K e m D q 非零。 -/ def PrimeMvPolyCond_12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ)
  (e : ι ≃ Fin n) (m D : ℕ) (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ D * p ^ m) → q ≠ 0 → supportRename p K e m D q ≠ 0
/-- 规定 AevalEqMatrixDependent 的适用条件。 -/ def PrimeCharPCond_66 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p] [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (l y D w : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν)))
  (η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) → mvPolyWittVector_2 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l)),
  (∀ (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin (card (σ ⊕ ν))) A)
      (v : Fin (card (σ ⊕ ν)) × Fin (2 ^ l)),
    (mvPolyWittVector p K x (Matrix.of fun i j => pderiv j (mvPolyWittVector_7 e ρ i)).det).coeff 0 ^ (2 * analyticAtMatrix p v) *
      (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (mvPolyWittVector p K x (mvPolyWittVector_7 e ρ v'.1)).coeff (v'.2 + 1)) (η v)) →
  ∀ q : mvPolyWittVector_2 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ D * p ^ (2 ^ l)) → PolyH (analyticAtMatrix p) w q →
  (∀ b, (∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
    (mvPolyAux_86 p K D w (mvPolyAux_85 (p := p) (mvPolyWittVector_7 e ρ)) η q).coeff b = 0) →
  AevalEqMatrixDependent p (2 ^ l) K ρ (card ν * (l - y - 4)) (supportRename p K e (2 ^ l) D q)
/-- 规定 SubmodCoeffCond_3 p K 等条件。 -/ def PrimeCharPCond_70 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  SubmodCoeffCond_3 p K ∧ SubmodCoeffCond_2 p K ∧ SubmodCoeffCond_4 p K →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin (card ι)) (l g m D W : ℕ)
    (q : mvPolyWittVector_2 (MvPolynomial (Fin (card ι)) K) (card ι) m),
  card ι ≤ g → l + 10 * card ι + 10 ≤ D → card ι ≤ W → (∀ b, q.coeff b ∈ submodMvPoly_2 p K (card ι) m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ D * p ^ m) → PolyH (analyticAtMatrix p) (W * p ^ m) q →
  (∀ (e' : Fin (card ι) → ℤ) i₀, PolyH (mvPolynomialWittVector_3 p i₀) ((l + 10 * card ι + 10 + ∑ i, (e' i).natAbs) * p ^ m)
      (aevalInlEq p _ m e' i₀ q)) →
  ∀ e' ε N, IntMetricSpaceMulActionDepClass p D W e' ε N →
    SubmodDepWittVectorCond p m K (supportRename p K e m D q) D (5 * W + D + 3 * ∑ l, (e' l).natAbs) e' ε N
/-- 规定条件 PrimeCharPCond_40。 -/ def ArithCond_102 : Prop := PrimeCharPCond_63 → PrimeMvPolyCond_15 → PrimeMvPolyCond_12 →
  PrimeCharPCond_66 → PrimeCharPCond_70 → PrimeCharPCond_40
end Arithmetic.V.SubIffFam
end
end

/- P.M89218 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.MvPowerSeriesCond
open Fintype (card)
section Degrees
variable {σ τ K : Type} [Field K]
/-- 证明 ((P * Q).coeff c).totalDegree ≤ a + b。 -/ private lemma coeffLeAdd {P Q : MvPolynomial τ (MvPolynomial σ K)} {a b : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (hQ : ∀ c, (Q.coeff c).totalDegree ≤ b) (c : τ →₀ ℕ) :
    ((P * Q).coeff c).totalDegree ≤ a + b := by
  classical
  rw [coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hP _) (hQ _))
/-- 归纳得 ((P ^ k).coeff c).totalDegree ≤ k * a。 -/ private lemma coeffLeMul {P : MvPolynomial τ (MvPolynomial σ K)} {a : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (k : ℕ) (c : τ →₀ ℕ) :
    ((P ^ k).coeff c).totalDegree ≤ k * a := by
  classical
  induction k generalizing c with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact coeffLeAdd ih hP c
/-- 以 ∑ i ∈ t, a i 作为系数的上界。 -/ private lemma coeffLeSum {ι : Type} (t : Finset ι)
    (P : ι → MvPolynomial τ (MvPolynomial σ K)) (a : ι → ℕ)
    (hP : ∀ i ∈ t, ∀ c, ((P i).coeff c).totalDegree ≤ a i) (c : τ →₀ ℕ) :
    ((∏ i ∈ t, P i).coeff c).totalDegree ≤ ∑ i ∈ t, a i := by
  classical
  induction t using Finset.induction_on generalizing c with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact coeffLeAdd (hP j (Finset.mem_insert_self j t))
      (ih fun i hi => hP i (Finset.mem_insert_of_mem hi)) c
end Degrees
/-- 证明 (pderiv i P).totalDegree ≤ P.totalDegree。 -/ private lemma pderivEqZero {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Fin n) R) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  have h1 : ((s - Finsupp.single i 1).sum fun _ => id) ≤ s.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_le_sum fun k _ => by simp
  exact (totalDegree_monomial_le _ _).trans (h1.trans (le_totalDegree hs))
/-- 证明 (map f P).totalDegree ≤ P.totalDegree。 -/ private lemma totalDegreeBound_6 {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial ι R) : (map f P).totalDegree ≤ P.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f P)
/-- 证明 M.det.totalDegree ≤ n * d。 -/ private lemma detLeCard_2 {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (d : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have hprodA : (∏ i, M (π i) i).totalDegree ≤ n * d :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => hM (π i) i).trans (by simp))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, totalDegree_neg]
/-- 归纳得条件 PolyH w (k * N) (P ^ k)。 -/ private lemma succPowSucc_3 {ι R : Type} [CommRing R] {w : ι → ℕ} {N : ℕ} {P : MvPolynomial ι R}
    (h : PolyH w N P) (k : ℕ) : PolyH w (k * N) (P ^ k) := by
  induction k with
  | zero => simpa using PolyH.C (w := w) 0 (1 : R)
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h
section Spaces
variable (K : Type) [Field K]
/-- 用子模定义 submodMvPoly_7。 -/ private def submodMvPoly_7 (n d : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K (Set.range fun k : Fin n → Fin (d + 1) =>
    monomial (Finsupp.equivFunOnFinite.symm fun i => (k i : ℕ)) (1 : K))
/-- 以 (d + 1) ^ n 作为维数的上界。 -/ private lemma finrankLeCard_2 (n d : ℕ) : Module.finrank K (submodMvPoly_7 K n d) ≤ (d + 1) ^ n :=
  (finrank_range_le_card (R := K) _).trans (by simp)
/-- 证明 K (submodMvPoly_7 K n d) 有限。 -/ private lemma finiteDimensionalSpanOfFinite (n d : ℕ) : Module.Finite K (submodMvPoly_7 K n d) :=
  FiniteDimensional.span_of_finite K (Set.finite_range _)
/-- 证明 P ∈ submodMvPoly_7 K n d。 -/ private lemma pMembership_2 {n d : ℕ} {P : MvPolynomial (Fin n) K}
    (h : ∀ c ∈ P.support, ∀ i, c i ≤ d) :
    P ∈ submodMvPoly_7 K n d := by
  classical
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun c hc => ?_
  have hmonAux : monomial c (P.coeff c) = P.coeff c • monomial c (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hmonAux]
  refine Submodule.smul_mem _ _
    (Submodule.subset_span ⟨fun i => ⟨c i, Nat.lt_succ_of_le (h c hc i)⟩, ?_⟩)
  ext i
  simp
/-- 证明 c i ≤ d。 -/ private lemma dBound_2 {n d : ℕ} {P : MvPolynomial (Fin n) K} (h : P.totalDegree ≤ d) :
    ∀ c ∈ P.support, ∀ i, c i ≤ d := by
  intro c hc i
  refine le_trans ?_ ((le_totalDegree hc).trans h)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.single_le_sum (f := fun j => c j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
/-- 用维特向量定义 mvPolyAux_296。 -/ private def mvPolyAux_296 {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ) :
    (T × (Fin n → Fin (d + 1)) → K) →ₗ[K] mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m :=
  Fintype.linearCombination K fun x =>
    monomial x.1.1 (monomial (Finsupp.equivFunOnFinite.symm fun i => (x.2 i : ℕ)) (1 : K))
variable {K}
/-- 证明关于系数的条件。 -/ private lemma addEqMonom {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) (b : Fin n × Fin m →₀ ℕ) :
    (mvPolyAux_296 K T d u).coeff b = ∑ x : T × (Fin n → Fin (d + 1)), if x.1.1 = b then
      u x • monomial (Finsupp.equivFunOnFinite.symm fun i => (x.2 i : ℕ)) (1 : K) else 0 := by
  classical
  simp only [mvPolyAux_296, Fintype.linearCombination_apply, coeff_sum, coeff_smul, coeff_monomial]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp
/-- 证明 (mvPolyAux_296 K T d u).coeff b 属于右端集合。 -/ private lemma mvPolyMemRestrictSupport {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) (b : Fin n × Fin m →₀ ℕ) :
    (mvPolyAux_296 K T d u).coeff b ∈ restrictSupport K {a | ∀ i, a i ≤ d} := by
  classical
  rw [addEqMonom]
  refine Submodule.sum_mem _ fun x _ => ?_
  split_ifs
  · refine Submodule.smul_mem _ _ ((mem_restrictSupport_iff K).2 fun c hc => ?_)
    have hc' := Finset.mem_singleton.1 (support_monomial_subset hc)
    subst hc'
    intro i
    simpa using Nat.lt_succ_iff.1 (x.2 i).isLt
  · exact zero_mem _
/-- 反证得 b ∈ T。 -/ private lemma bMemT {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) {b : Fin n × Fin m →₀ ℕ}
    (hb : b ∈ (mvPolyAux_296 K T d u).support) : b ∈ T := by
  classical
  by_contra hT
  refine (mem_support_iff.1 hb) ?_
  rw [addEqMonom]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs with h
  · exact absurd (h ▸ x.1.2) hT
  · rfl
/-- 证明 mvPolyAux_296 K T d u 非零。 -/ private lemma mvPolyNeZero_11 {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    {u : T × (Fin n → Fin (d + 1)) → K} (hu : u ≠ 0) : mvPolyAux_296 K T d u ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hu
  intro h
  have h1 := congrArg (fun q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m =>
    (q.coeff x₀.1.1).coeff (Finsupp.equivFunOnFinite.symm fun i => (x₀.2 i : ℕ))) h
  simp only [addEqMonom, hahnEqPS, coeff_sum] at h1
  rw [Finset.sum_eq_single x₀] at h1
  · simp only [↓reduceIte, coeff_smul, coeff_monomial, smul_eq_mul, mul_one] at h1
    exact hx₀ h1
  · intro x _ hx
    split_ifs with hb
    · rw [coeff_smul, coeff_monomial]
      split_ifs with hk
      · exfalso
        apply hx
        have h2 : ∀ i, (x.2 i : ℕ) = x₀.2 i := fun i => by
          simpa using congrArg (fun f : Fin n →₀ ℕ => f i) hk
        exact Prod.ext (Subtype.ext hb) (funext fun i => Fin.ext (h2 i))
      · simp
    · simp
  · simp
end Spaces
/-- 估计 Finsupp.weight (analyticAtMatrix p) b 的上界。 -/ private lemma finsuppBound_5 {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (analyticAtMatrix p) b ≤ m * ∑ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
  simp only [finsuppEqInl, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  have hsum : ∑ i : Fin n, m * (b v * mvPolynomialWittVector_3 p i v) = m * (b v * p ^ ((v.2 : ℕ) + 1)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    simp [mvPolynomialWittVector_3]
  rw [hsum, analyticAtMatrix]
  have hvAux : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  calc b v * (((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1))
        = ((v.2 : ℕ) + 1) * (b v * p ^ ((v.2 : ℕ) + 1)) := by ring
    _ ≤ m * (b v * p ^ ((v.2 : ℕ) + 1)) := Nat.mul_le_mul_right _ hvAux
/-- 给出 Finsupp.weight (analyticAtMatrix p) b 的等价表达式。 -/ private lemma finsuppEqSupport {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (analyticAtMatrix p) b = ∑ v ∈ b.support, b v * analyticAtMatrix p v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]
/-- 用维特向量定义 mvPolyAux_179。 -/ private def mvPolyAux_179 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (b : Fin n × Fin m →₀ ℕ) :
    mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m :=
  C ((∏ i, X i ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (analyticAtMatrix p) b)) * ∏ v ∈ b.support, η v ^ b v
/-- 给出 mvPolyAux_86 p K D w Δ η q 的等价表达式。 -/ private lemma coeffEq_25 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ)
    (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (T : Finset (Fin n × Fin m →₀ ℕ))
    (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (hq : ∀ b ∈ q.support, b ∈ T) :
    mvPolyAux_86 p K D w Δ η q = ∑ b ∈ T, q.coeff b • mvPolyAux_179 p K D w Δ η b := by
  unfold mvPolyAux_86
  rw [Finset.sum_subset (fun b hb => hq b hb) (fun b _ hb => by rw [notMem_support_iff.1 hb]; simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [mvPolyAux_179, smul_eq_C_mul, map_mul, mul_assoc]
/-- 证明给定的积界。 -/ private lemma addStrictBound_4 {n g m D A P : ℕ} (hn : 0 < n) (hg : n ≤ g) (hm : 0 < m) (hD : 0 < D) :
    n * P + (n * (D * P) + 2 * (g * m * D * P) * (n * A) +
      4 * (n + 1) * (A + 1) * (g * m * D * P)) <
      7 * (g + 1) * (A + 1) * (g * m * D) * (P + 1) := by
  have hW1Impl : n ≤ g * m * D := by
    calc n = n * 1 * 1 := by ring
      _ ≤ g * m * D := Nat.mul_le_mul (Nat.mul_le_mul hg hm) hD
  have hW2Impl : n * D ≤ g * m * D := Nat.mul_le_mul_right _ (by nlinarith)
  have hB : n * A ≤ (g + 1) * (A + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hB2 : 2 ≤ (g + 1) * (A + 1) := by nlinarith
  have e1 : n * P ≤ g * m * D * P := Nat.mul_le_mul_right _ hW1Impl
  have e2 : n * (D * P) ≤ g * m * D * P := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hW2Impl
  have e3A : 2 * (g * m * D * P) * (n * A) ≤ 2 * (g * m * D * P) * ((g + 1) * (A + 1)) :=
    Nat.mul_le_mul_left _ hB
  have e4 : 4 * (n + 1) * (A + 1) * (g * m * D * P) ≤ 4 * (g + 1) * (A + 1) * (g * m * D * P) := by
    gcongr
  have e5 : 2 * (g * m * D * P) ≤ (g + 1) * (A + 1) * (g * m * D * P) := Nat.mul_le_mul_right _ hB2
  have e6 : 0 < (g + 1) * (A + 1) * (g * m * D) :=
    Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.mul_pos (by omega) hm) hD)
  nlinarith
/-- 证明条件 ArithCond_80。 -/ private lemma ltTwoPowSelfMulLeMulRight : ArithCond_80 := by
  intro g δ l y n hn hy
  have h2 : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k => Nat.lt_two_pow_self
  have a3 : l + 10 * g + 10 ≤ 2 ^ l * 2 ^ (4 * g + 4) := by
    have b2A : 10 * g + 10 ≤ 2 ^ (4 * g + 4) := by
      calc 10 * g + 10 ≤ (4 * g + 1) * 2 ^ 4 := by omega
        _ ≤ 2 ^ (4 * g) * 2 ^ 4 := Nat.mul_le_mul_right _ (h2 _)
        _ = 2 ^ (4 * g + 4) := (pow_add _ _ _).symm
    calc l + 10 * g + 10 ≤ (l + 1) * (10 * g + 10) := by nlinarith
      _ ≤ 2 ^ l * 2 ^ (4 * g + 4) := Nat.mul_le_mul (h2 l) b2A
  have hF : 7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) ≤
      2 ^ (2 * l + δ + 6 * g + 8) := by
    have a1 : g + 1 ≤ 2 ^ g := h2 g
    have a2 : 2 ^ δ + 1 ≤ 2 ^ (δ + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := δ)
      omega
    calc 7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) ≤
        2 ^ 3 * 2 ^ g * 2 ^ (δ + 1) * (2 ^ g * 2 ^ l * (2 ^ l * 2 ^ (4 * g + 4))) := by
          gcongr
          · norm_num
          · omega
      _ = 2 ^ (2 * l + δ + 6 * g + 8) := by ring
  have hn2 : n ≤ 2 ^ n := (Nat.le_succ n).trans (h2 n)
  have hexpAux : 6 + n + (2 * l + δ + 6 * g + 8) * n ≤ 2 ^ y := by
    have := Nat.mul_le_mul_left (2 * l + δ + 6 * g + 8) hn
    nlinarith
  calc 64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤
      2 ^ 6 * 2 ^ n * (2 ^ (2 * l + δ + 6 * g + 8)) ^ n := by
        gcongr
        norm_num
    _ = 2 ^ (6 + n + (2 * l + δ + 6 * g + 8) * n) := by rw [← pow_mul]; ring
    _ ≤ 2 ^ 2 ^ y := Nat.pow_le_pow_right (by norm_num) hexpAux
/-- 估计系数的上界。 -/ private lemma coeffLePow (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w d A B : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m)
    (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (hq : ∀ b, (q.coeff b).totalDegree ≤ d)
    (hΔ : Δ.totalDegree ≤ A) (hη : ∀ v c, ((η v).coeff c).totalDegree ≤ B * analyticAtMatrix p v)
    (hwt : ∀ b ∈ q.support, Finsupp.weight (analyticAtMatrix p) b ≤ w) (c : Fin n × Fin m →₀ ℕ) :
    ((mvPolyAux_86 p K D w Δ η q).coeff c).totalDegree ≤
      d + (n * (D * p ^ m) + 2 * w * A + B * w) := by
  classical
  rw [coeffEq_25 p K D w Δ η q.support q (fun b hb => hb), coeff_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [coeff_smul, smul_eq_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (hq b) ?_)
  rw [mvPolyAux_179, coeff_C_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (totalDegree_finsetProd _ _).trans ?_
      exact (Finset.sum_le_sum (g := fun _ => D * p ^ m) fun i _ =>
        (totalDegree_X_pow _ _).le.trans (Nat.sub_le _ _)).trans (by simp)
    · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) hΔ)
  · refine (coeffLeSum _ _ (fun v => b v * (B * analyticAtMatrix p v))
      (fun v _ c' => coeffLeMul (hη v) _ c') c).trans ?_
    calc ∑ v ∈ b.support, b v * (B * analyticAtMatrix p v) = B * Finsupp.weight (analyticAtMatrix p) b := by
          rw [finsuppEqSupport, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ B * w := Nat.mul_le_mul_left _ (hwt b hb)
/-- 证明条件 PolyH。 -/ private lemma unfoldMono (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w N : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m)
    (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (hη : ∀ v, PolyH (analyticAtMatrix p) (analyticAtMatrix p v) (η v))
    (hwt : ∀ b ∈ q.support, Finsupp.weight (analyticAtMatrix p) b ≤ N) :
    PolyH (analyticAtMatrix p) N (mvPolyAux_86 p K D w Δ η q) := by
  unfold mvPolyAux_86
  refine PolyH.mprA fun b hb => ?_
  refine ((PolyH.C 0 _).mul (PolyH.inlMemInr fun v _ => succPowSucc_3 (hη v) (b v))).mono ?_
  rw [zero_add, ← finsuppEqSupport]
  exact hwt b hb
/-- 选取 q 使 q ≠ 0。 -/ private lemma polynomialCondLtMvPoly (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (hCS : SubmodCoeffCond p K)
    (hTsubC : ComputableAddSubgroupCond) (n l y g A : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin (2 ^ l) → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n (2 ^ l))
    (hη : ∀ v, PolyH (analyticAtMatrix p) (analyticAtMatrix p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (n + 1) * (A + 1) * analyticAtMatrix p v)
    (hΔ : Δ.totalDegree ≤ n * A) (hn : 0 < n) (hg : n ≤ g) (hp : 2 * 2 ^ l ≤ p)
    (hAddLeFoldl : 64 * n * (7 * (g + 1) * (A + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y) :
    ∃ q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n (2 ^ l), q ≠ 0 ∧
      (∀ b, q.coeff b ∈ submodMvPoly_2 p K n (2 ^ l)) ∧
      (∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 10 * n + 10) * p ^ 2 ^ l) ∧
      PolyH (analyticAtMatrix p) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) q ∧
      (∀ (e' : Fin n → ℤ) i₀, PolyH (mvPolynomialWittVector_3 p i₀) ((l + 10 * n + 10 + ∑ i, (e' i).natAbs) * p ^ 2 ^ l)
        (aevalInlEq p _ (2 ^ l) e' i₀ q)) ∧
      ∀ b, (∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
        (mvPolyAux_86 p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) Δ η
          q).coeff b = 0 := by
  classical
  obtain ⟨w₀, hw⟩ := hTsubC p n l y _ hn hp hAddLeFoldl
  set P := p ^ 2 ^ l with hP
  set D := l + 10 * g + 10 with hD
  set W := g * 2 ^ l * D with hW
  set c := l + 10 * n + 10 with hc
  set T := 7 * (g + 1) * (A + 1) * W * (P + 1) with hT
  have hP0 : 0 < P := pow_pos (Fact.out : p.Prime).pos _
  have hm0 : 0 < 2 ^ l := by positivity
  have hPolyGtMap : 0 < W := Nat.mul_pos (Nat.mul_pos (by omega) hm0) (by omega)
  have hT0Aux : 0 < T := Nat.mul_pos (Nat.mul_pos (by positivity) hPolyGtMap) (by omega)
  let G : Finset (Fin n × Fin (2 ^ l) →₀ ℕ) := (finsuppBd2 (p := p) n (2 ^ l) w₀).toFinset
  have hG : ∀ b, b ∈ G ↔ Finsupp.weight (analyticAtMatrix p) b ≤ w₀ := fun b => Set.Finite.mem_toFinset _
  have hNcardEqBy : ∀ (Q : (Fin n × Fin (2 ^ l) →₀ ℕ) → Prop) [DecidablePred Q],
      (∀ b, Q b → Finsupp.weight (analyticAtMatrix p) b ≤ w₀) → {b | Q b}.ncard = (G.filter Q).card := by
    intro Q _ hQ
    rw [← Set.ncard_coe_finset]
    congr 1
    ext b
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, hG]
    exact ⟨fun h => ⟨hQ b h, h⟩, fun h => h.2⟩
  let Typ := G.filter fun b => Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧ ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ c * P
  let box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(w₀ : ℤ)) w₀
  let S2Impl : (Fin n → ℤ) × Fin n → Finset (Fin n × Fin (2 ^ l) →₀ ℕ) := fun condInr => G.filter fun b =>
    Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧ (c + ∑ i, (condInr.1 i).natAbs) * P < Finsupp.weight (mvPolynomialWittVector_3 p condInr.2) b
  let countAux := (box ×ˢ (Finset.univ : Finset (Fin n))).sigma S2Impl
  let matrixFromBlocks := G.filter fun b => Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
    ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * P < l * P
  have prodMulDistribHprod : ∀ (e : Fin n → ℤ) (i₀ : Fin n) (b : Fin n × Fin (2 ^ l) →₀ ℕ),
      Finsupp.weight (analyticAtMatrix p) b ≤ w₀ →
      (c + ∑ i, (e i).natAbs) * P < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b → e ∈ box := by
    intro e i₀ b hb hlt
    have h1 : Finsupp.weight (mvPolynomialWittVector_3 p i₀) b ≤ w₀ := (finsuppBound_3 (unfoldLeMulOfPosLeftLe i₀) b).trans hb
    have h2 : ∑ i, (e i).natAbs ≤ (c + ∑ i, (e i).natAbs) * P :=
      (Nat.le_mul_of_pos_right _ hP0).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h3 : (e i).natAbs ≤ w₀ :=
      (Finset.single_le_sum (fun j _ => Nat.zero_le ((e j).natAbs)) (Finset.mem_univ i)).trans
        (by omega)
    rcases Int.natAbs_eq (e i) with h4 | h4 <;> constructor <;> omega
  have hfin2 : (∑ᶠ (e : Fin n → ℤ) (i₀ : Fin n),
      {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
        (c + ∑ i, (e i).natAbs) * P < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b}.ncard) = countAux.card := by
    rw [Finset.card_sigma]
    simp_rw [finsum_eq_sum_of_fintype]
    rw [finsum_eq_sum_of_support_subset _ (s := box) ?_, Finset.sum_product]
    · exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i₀ _ => hNcardEqBy _ fun b h => h.1
    · intro e he
      obtain ⟨i₀, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Function.mem_support.1 he)
      obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero hi
      exact Finset.mem_coe.2 (prodMulDistribHprod e i₀ b hb.1 hb.2)
  have hFinsuppBound : {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ c * P}.ncard = Typ.card := hNcardEqBy _ fun b h => h.1
  have powEq_9 : {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * P < l * P}.ncard = matrixFromBlocks.card :=
    hNcardEqBy _ fun b h => h.1
  rw [hfin2, hFinsuppBound, powEq_9] at hw
  let matrixAux_958 := mvPolyAux_296 K Typ P
  have hQs : ∀ u b, b ∈ (matrixAux_958 u).support → b ∈ Typ :=
    fun u b hb => bMemT Typ P u hb
  have hQc : ∀ u b, (matrixAux_958 u).coeff b ∈ submodMvPoly_2 p K n (2 ^ l) :=
    fun u b => mvPolyMemRestrictSupport Typ P u b
  have hDegreeEqWithBot : ∀ u b, ((matrixAux_958 u).coeff b).totalDegree ≤ n * P := by
    intro u b
    have hmem := (mem_restrictSupport_iff K).1 (hQc u b)
    unfold totalDegree
    refine Finset.sup_le fun a ha => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (Finset.sum_le_sum (g := fun _ => P) fun i _ => hmem ha i).trans (by simp)
  have hFinsuppEqBy : ∀ b ∈ Typ, Finsupp.weight (analyticAtMatrix p) b ≤ W * P := by
    intro b hb
    have h := (Finset.mem_filter.1 hb).2.2
    calc Finsupp.weight (analyticAtMatrix p) b ≤ 2 ^ l * ∑ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b := finsuppBound_5 b
      _ ≤ 2 ^ l * ∑ _i : Fin n, c * P := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => h i)
      _ = n * 2 ^ l * c * P := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
      _ ≤ g * 2 ^ l * D * P := Nat.mul_le_mul_right _
          (Nat.mul_le_mul (Nat.mul_le_mul_right _ hg) (by simp only [hc, hD]; omega))
  have hSupportEq_4 : ∀ u, ∀ b ∈ (matrixAux_958 u).support, Finsupp.weight (analyticAtMatrix p) b ≤ w₀ :=
    fun u b hb => (hG b).1 (Finset.mem_filter.1 (hQs u b hb)).1
  let Z := mvPolyAux_179 p K D (W * P) Δ η
  let ProjVarsCond3 : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n (2 ^ l) →ₗ[K] mvPolyWittVector_2 (MvPolynomial (Fin n) K) n (2 ^ l) :=
    ∑ a ∈ Typ, ((lcoeff (MvPolynomial (Fin n) K) a).smulRight (Z a)).restrictScalars K
  have hgateAux : ∀ q, ProjVarsCond3 q = ∑ a ∈ Typ, q.coeff a • Z a := fun q => by
    simp [ProjVarsCond3]
  let ι := {x // x ∈ countAux} ⊕ {x // x ∈ matrixFromBlocks}
  let f : ι → (Typ × (Fin n → Fin (P + 1)) → K) →ₗ[K] MvPolynomial (Fin n) K := Sum.elim
    (fun x => ((lcoeff (MvPolynomial (Fin n) K) x.1.2).comp
      (aevalInlEq p (MvPolynomial (Fin n) K) (2 ^ l) x.1.1.1 x.1.1.2).toLinearMap).restrictScalars K ∘ₗ
        matrixAux_958)
    (fun x => (lcoeff (MvPolynomial (Fin n) K) x.1).restrictScalars K ∘ₗ ProjVarsCond3 ∘ₗ matrixAux_958)
  let submodMvPoly_20 : ι → Submodule K (MvPolynomial (Fin n) K) :=
    Sum.elim (fun _ => submodMvPoly_7 K n P) (fun _ => submodMvPoly_7 K n (T - 1))
  have hf1 : ∀ x u, f (Sum.inl x) u = (aevalInlEq p _ (2 ^ l) x.1.1.1 x.1.1.2 (matrixAux_958 u)).coeff x.1.2 :=
    fun _ _ => rfl
  have hf2 : ∀ x u, f (Sum.inr x) u = (mvPolyAux_86 p K D (W * P) Δ η (matrixAux_958 u)).coeff x.1 := by
    intro x u
    change (ProjVarsCond3 (matrixAux_958 u)).coeff x.1 = _
    rw [hgateAux, coeffEq_25 p K D (W * P) Δ η Typ (matrixAux_958 u) (hQs u)]
  have hXMemBound : ∀ k u, f k u ∈ submodMvPoly_20 k := by
    rintro (x | x) u
    · rw [hf1]
      refine pMembership_2 K fun c' hc' i => ?_
      have h := (hCS n (2 ^ l) (MvPolynomial (Fin n) K) x.1.1.1 x.1.1.2 (matrixAux_958 u)).2.1
        (submodMvPoly_2 p K n (2 ^ l)) (hQc u) x.1.2
      exact (mem_restrictSupport_iff K).1 h hc' i
    · rw [hf2]
      refine pMembership_2 K (dBound_2 K ?_)
      have h := coeffLePow p K D (W * P) (n * P) (n * A)
        (4 * (n + 1) * (A + 1)) Δ η
        (matrixAux_958 u) (hDegreeEqWithBot u) hΔ (fun v c' => (hη v).2 c') (fun b hb => hFinsuppEqBy b (hQs u b hb)) x.1
      have h2 := addStrictBound_4 (A := A) (P := P) hn hg hm0 (show 0 < D by omega)
      exact Nat.le_sub_one_of_lt (lt_of_le_of_lt h h2)
  have hFiniteDimensionalEq : ∀ k, Module.Finite K (submodMvPoly_20 k) := by
    rintro (x | x) <;> exact finiteDimensionalSpanOfFinite K n _
  have hcard : Module.finrank K (Typ × (Fin n → Fin (P + 1)) → K) = Typ.card * (P + 1) ^ n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have cofNorm : T - 1 + 1 = T := Nat.sub_add_cancel hT0Aux
  have hcountA : ∑ k, Module.finrank K (submodMvPoly_20 k) <
      Module.finrank K (Typ × (Fin n → Fin (P + 1)) → K) := by
    rw [hcard, Fintype.sum_sum_type]
    calc _ ≤ countAux.card * (P + 1) ^ n + matrixFromBlocks.card * (T - 1 + 1) ^ n := by
          refine Nat.add_le_add ?_ ?_
          · refine (Finset.sum_le_sum (g := fun _ => (P + 1) ^ n) fun x _ =>
              finrankLeCard_2 K n P).trans ?_
            simp
          · refine (Finset.sum_le_sum (g := fun _ => (T - 1 + 1) ^ n) fun x _ =>
              finrankLeCard_2 K n (T - 1)).trans ?_
            simp
      _ = (countAux.card + (7 * (g + 1) * (A + 1) * W) ^ n * matrixFromBlocks.card) * (P + 1) ^ n := by
          rw [cofNorm, hT, mul_pow]
          ring
      _ < Typ.card * (P + 1) ^ n := Nat.mul_lt_mul_of_pos_right hw (by positivity)
  obtain ⟨u, hu0, hu⟩ := finrankBoundUniv K _ _ ι (fun _ => 0) f submodMvPoly_20 hFiniteDimensionalEq (fun k u _ => hXMemBound k u)
    hcountA
  refine ⟨matrixAux_958 u, mvPolyNeZero_11 Typ P hu0, hQc u,
    fun b hb i => (Finset.mem_filter.1 (hQs u b hb)).2.2 i, fun b hb => hFinsuppEqBy b (hQs u b hb),
    fun e i₀ b hb => ?_, fun b finsuppSingle_53 => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have hwb : Finsupp.weight (analyticAtMatrix p) b ≤ w₀ := (hCS n (2 ^ l) _ e i₀ (matrixAux_958 u)).1 w₀ (hSupportEq_4 u) b hb
    have hmem : (⟨(e, i₀), b⟩ : (_ : (Fin n → ℤ) × Fin n) × (Fin n × Fin (2 ^ l) →₀ ℕ)) ∈ countAux :=
      Finset.mem_sigma.2 ⟨Finset.mem_product.2 ⟨prodMulDistribHprod e i₀ b hwb hlt, Finset.mem_univ _⟩,
        Finset.mem_filter.2 ⟨(hG b).2 hwb, hwb, hlt⟩⟩
    have h0 := hu (Sum.inl ⟨_, hmem⟩)
    rw [hf1] at h0
    exact (mem_support_iff.1 hb) h0
  · by_cases hwb : Finsupp.weight (analyticAtMatrix p) b ≤ w₀
    · have hmem : b ∈ matrixFromBlocks := Finset.mem_filter.2 ⟨(hG b).2 hwb, hwb, finsuppSingle_53⟩
      have h0 := hu (Sum.inr ⟨b, hmem⟩)
      rwa [hf2] at h0
    · by_contra h0
      exact hwb (unfoldMono p K D (W * P) w₀ Δ η (matrixAux_958 u) (fun v => (hη v).1) (hSupportEq_4 u) b
        (mem_support_iff.2 h0))
/-- 证明条件 PrimeCharPCond_63。 -/ theorem hTsubCTotalDegree : PrimeCharPCond_63 := by
  intro p _ K σ ν _ _ _ _ _ _ ρ g δ l y e hCS hTsubC η hη hν hg hρ hp hy
  have hf : ∀ i, (mvPolyWittVector_7 e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold mvPolyWittVector_7
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  have hΔ : (mvPolyAux_85 (p := p) (mvPolyWittVector_7 e ρ)).totalDegree ≤ card (σ ⊕ ν) * 2 ^ δ := by
    unfold mvPolyAux_85
    refine (totalDegreeBound_6 _ _).trans (detLeCard_2 _ _ fun i j => ?_)
    exact (pderivEqZero _ _).trans (hf i)
  have hn : 0 < card (σ ⊕ ν) := by
    rw [Fintype.card_sum]
    omega
  exact polynomialCondLtMvPoly p K hCS hTsubC (card (σ ⊕ ν)) l y g (2 ^ δ) _ η hη hΔ hn hg hp
    (ltTwoPowSelfMulLeMulRight g δ l y _ hg hy)
end Arithmetic.V.SubIffFam
end
end

/- P.M74055 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open Fintype (card)
/-- 证明条件 PolyH w b P。 -/ private theorem polynomialCond_5 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P : MvPolynomial σ R}
    (h : PolyH w a P) (hab : a ≤ b) : PolyH w b P := fun d hd => (h d hd).trans hab
/-- 证明条件 PolyH w (a + b) (P * Q)。 -/ private theorem polynomialCond_4 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P Q : MvPolynomial σ R}
    (hP : PolyH w a P) (hQ : PolyH w b Q) : PolyH w (a + b) (P * Q) := by
  classical
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul P Q hd)
  rw [map_add]
  exact Nat.add_le_add (hP x hx) (hQ y hy)
/-- 证明条件 PolyH w (w v) (X v : MvPolynomial σ R)。 -/ private theorem polynomialCondMvPoly {σ R : Type} [CommSemiring R] (w : σ → ℕ) (v : σ) :
    PolyH w (w v) (X v : MvPolynomial σ R) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single v 1) (1 : R)).support := hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd')]
  simp [Finsupp.weight_apply]
/-- 证明条件 PolyH w 0 (C r : MvPolynomial σ R)。 -/ private theorem polynomialCondMvPoly_2 {σ R : Type} [CommSemiring R] (w : σ → ℕ) (r : R) :
    PolyH w 0 (C r : MvPolynomial σ R) := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd)]
  simp
/-- 归纳得条件 PolyH w (k * a) (P ^ k)。 -/ private theorem polynomialCond_2 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a : ℕ} {P : MvPolynomial σ R}
    (h : PolyH w a P) (k : ℕ) : PolyH w (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using polynomialCondMvPoly_2 (R := R) w 1
  | succ k ih => exact polynomialCond_5 (by rw [pow_succ]; exact polynomialCond_4 ih h) (by rw [Nat.succ_mul])
/-- 归纳得条件 PolyH。 -/ private theorem polynomialCondMemProd {σ R α : Type} [CommSemiring R] {w : σ → ℕ} {s : Finset α} {f : α → ℕ}
    {g : α → MvPolynomial σ R} (h : ∀ i ∈ s, PolyH w (f i) (g i)) :
    PolyH w (∑ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomialCondMvPoly_2 (R := R) w 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact polynomialCond_4 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 用和定义 arithmeticAux_147。 -/ private abbrev arithmeticAux_147 (ι : Type) (m : ℕ) : Option ι ⊕ ι → ℕ := fun _ => m + 1
/-- 取值为 ⟨(Sum.inl o, 0), Nat.succ_pos m⟩。 -/ private def elimInr_39 {ι : Type} (m : ℕ) (o : Option ι) : inrE (arithmeticAux_147 ι m) :=
  ⟨(Sum.inl o, 0), Nat.succ_pos m⟩
/-- 按构造子分别给出 elimInr_37 的值。 -/ private def elimInr_37 {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) : jacAux n m → inrE (arithmeticAux_147 ι m)
  | Sum.inl v => ⟨(Sum.inl (v.1.map e.symm), (v.2 : ℕ)), v.2.isLt⟩
  | Sum.inr i => ⟨(Sum.inr (e.symm i), 0), Nat.succ_pos m⟩
/-- 取值为 p ^ v.1.2。 -/ private def elimInrDep_3 (p : ℕ) {κ : Type} {dep : κ → ℕ} (v : inrE dep) : ℕ := p ^ v.1.2
/-- 给出 elimInrDep_3 p (elimInr_37 e v) 的等价表达式。 -/ private theorem elimInrEq_5 (p : ℕ) {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) (v : jacAux n m) :
    elimInrDep_3 p (elimInr_37 e v) = smoothTransitionLog p v := by
  rcases v with v | i
  · rfl
  · simp [elimInrDep_3, elimInr_37, smoothTransitionLog]
/-- 给出 idlEqP 的计算公式。 -/ private theorem finsuppEq_43 {p : ℕ} [Fact p.Prime] {ι : Type} {m : ℕ} (a : ProjH (arithmeticAux_147 ι m)) :
    idlEqP p (1 : Option ι ⊕ ι → ℝ) a = (Finsupp.weight (elimInrDep_3 p) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, natBd, elimInrDep_3, arithmeticAux_147, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul,
    smul_eq_mul, Pi.one_apply, one_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring
/-- 证明 ev K dep z (X v) = (z v.1.1).coeff v.1.2。 -/ private theorem depEqCoeff {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : Pt p κ A) (v : inrE dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := by
  rw [APF.PPM.WCP.ev, aeval_X]
/-- 证明 ev K dep z (C r) = algebraMap K A r。 -/ private theorem powerSeriesEqAeval {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : Pt p κ A) (r : K) : ev K dep z (C r) = algebraMap K A r := by
  rw [APF.PPM.WCP.ev, aeval_C]
/-- 给出 ev K dep z (rename g r) 的等价表达式。 -/ private theorem mvPolyEq_32 {p : ℕ} {K : Type} [Field K] {κ A τ : Type} [CommRing A]
    [Algebra K A] {dep : κ → ℕ} (z : Pt p κ A) (g : τ → inrE dep) (r : MvPolynomial τ K) :
    ev K dep z (rename g r) = aeval (fun i => (z (g i).1.1).coeff (g i).1.2) r := by
  rw [APF.PPM.WCP.ev, aeval_rename]
  rfl
/-- 证明含维特向量的等式。 -/ private theorem elimEqElimCoeff {p : ℕ} [Fact p.Prime] {A ι : Type} [CommRing A] {n m : ℕ}
    (e : ι ≃ Fin n) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (v : jacAux n m) :
    ((Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (elimInr_37 e v).1.1).coeff (elimInr_37 e v).1.2 =
      elimCoeff p u (fun i => u' (e.symm i)) (fun i => t (e.symm i)) v := by
  rcases v with ⟨o, j⟩ | i
  · cases o <;> rfl
  · simp [elimInr_37, elimCoeff, WittVector.teichmuller_coeff_zero]
/-- 归纳得 (x ^ k).coeff 0 = x.coeff 0 ^ k。 -/ private theorem coeffEq_4 {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (x : WittVector p A)
    (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]
/-- 取值为 c.toNat * (P + k) + (-c).toNat * (P - k)。 -/ private def toNatAux_5 (P : ℕ) (c : ℤ) (k : ℕ) : ℕ := c.toNat * (P + k) + (-c).toNat * (P - k)
/-- 证明 toNatAux_5 P c k ≤ 2 * P * c.natAbs。 -/ private theorem toNatLeNatAbs {P k : ℕ} (c : ℤ) (hk : k ≤ P) : toNatAux_5 P c k ≤ 2 * P * c.natAbs := by
  rw [toNatAux_5, ← Int.toNat_add_toNat_neg_eq_natAbs]
  calc c.toNat * (P + k) + (-c).toNat * (P - k) ≤ c.toNat * (2 * P) + (-c).toNat * (2 * P) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    _ = 2 * P * (c.toNat + (-c).toNat) := by ring
/-- 给出 a ^ (P * c.natAbs) * x ^ k 的等价表达式。 -/ private theorem natAbsEqToNat {A : Type} [CommRing A] (a x b : A) (c : ℤ) {P k : ℕ} (hk : k ≤ P)
    (h : x * a ^ (-c).toNat = a ^ c.toNat * b) :
    a ^ (P * c.natAbs) * x ^ k = a ^ toNatAux_5 P c k * b ^ k := by
  rw [← Int.toNat_add_toNat_neg_eq_natAbs, toNatAux_5]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  rcases le_total 0 c with hc | hc
  · have h0 : (-c).toNat = 0 := by omega
    rw [h0, pow_zero, mul_one] at h
    rw [h0, h]
    ring
  · have h0 : c.toNat = 0 := by omega
    rw [h0, pow_zero, one_mul] at h
    rw [h0, ← h]
    ring
/-- 用有限和定义 depthAux_10。 -/ private def depthAux_10 (K : Type) [Field K] {ι : Type} {n : ℕ} (m P : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K) : psIdl K (arithmeticAux_147 ι m) :=
  ∑ a ∈ r.support, C (r.coeff a) * ∏ i, X (elimInr_39 m none) ^ toNatAux_5 P (c i) (a i) *
    X (elimInr_39 m (some (e.symm i))) ^ a i
/-- 给出代入值的等价表达式。 -/ private theorem elimEqCoeff {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n : ℕ} (m : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (r : MvPolynomial (Fin n) K)
    (hr : r ∈ submodMvPoly_2 p K n m) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A)
    (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (arithmeticAux_147 ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (depthAux_10 K m (p ^ m) e c r) = u.coeff 0 ^ (p ^ m * ∑ i, (c i).natAbs) * aeval x r := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  conv_rhs => rw [r.as_sum]
  rw [map_sum, Finset.mul_sum, depthAux_10, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [map_mul, map_prod, map_pow, depEqCoeff, powerSeriesEqAeval, aeval_monomial]
  simp only [elimInr_39, Sum.elim_inl, Option.elim_none, Option.elim_some]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finset.mul_sum,
    ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (natAbsEqToNat _ _ _ _ (hsupp a ha i) (h i)).symm
/-- 证明条件 PolyH。 -/ private theorem polynomialCondNatAbs {p : ℕ} {K : Type} [Field K] {ι : Type} {n : ℕ} (m : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K)
    (hr : r ∈ submodMvPoly_2 p K n m) :
    PolyH (elimInrDep_3 p) (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m)
      (depthAux_10 K m (p ^ m) e c r) := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  have hsum : ∑ i : Fin n, (2 * p ^ m * (c i).natAbs + p ^ m) =
      2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  refine PolyH.mprA fun a ha => ?_
  refine polynomialCond_5 (polynomialCond_4 (polynomialCondMvPoly_2 _ _) (polynomialCondMemProd (f := fun i => 2 * p ^ m * (c i).natAbs + p ^ m)
    fun i _ => ?_)) (by rw [zero_add, hsum])
  refine polynomialCond_5 (polynomialCond_4 (polynomialCond_2 (polynomialCondMvPoly _ _) _) (polynomialCond_2 (polynomialCondMvPoly _ _) _)) ?_
  simp only [elimInrDep_3, elimInr_39, pow_zero, mul_one]
  exact Nat.add_le_add (toNatLeNatAbs _ (hsupp a ha i)) (hsupp a ha i)
/-- 用系数定义 elimInrSubalgebraEnd。 -/ private def elimInrSubalgebraEnd (K : Type) [Field K] {ι : Type} {n : ℕ} (m P N₀ : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (subalgebraEnd_3 : MvPolynomial (jacAux n m) (MvPolynomial (Fin n) K)) :
    psIdl K (arithmeticAux_147 ι m) :=
  X (elimInr_39 m none) ^ N₀ * ∑ b ∈ subalgebraEnd_3.support, depthAux_10 K m P e c (subalgebraEnd_3.coeff b) *
    ∏ v ∈ b.support, X (elimInr_37 e v) ^ b v
/-- 给出代入值的等价表达式。 -/ private theorem elimEqCoeff_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n m : ℕ} (N₀ : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (subalgebraEnd_3 : MvPolynomial (jacAux n m) (MvPolynomial (Fin n) K))
    (hSubalgebraEndMembership : ∀ b, subalgebraEnd_3.coeff b ∈ submodMvPoly_2 p K n m)
    (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (arithmeticAux_147 ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (elimInrSubalgebraEnd K m (p ^ m) N₀ e c subalgebraEnd_3) = u.coeff 0 ^ (N₀ + p ^ m * ∑ i, (c i).natAbs) *
        eval₂ (aeval x).toRingHom
          (elimCoeff p u (fun i => u' (e.symm i)) fun i => t (e.symm i)) subalgebraEnd_3 := by
  rw [elimInrSubalgebraEnd, map_mul, map_pow, depEqCoeff, map_sum, eval₂_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, elimEqCoeff m e c _ (hSubalgebraEndMembership b) u u' t x h, map_prod]
  simp only [map_pow, depEqCoeff, elimEqElimCoeff, elimInr_39, Sum.elim_inl, Option.elim_none,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  ring
/-- 证明条件 PolyH。 -/ private theorem polynomialCondNatAbs_2 {p : ℕ} {K : Type} [Field K] {ι : Type} {n m : ℕ} (N₀ κ : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (subalgebraEnd_3 : MvPolynomial (jacAux n m) (MvPolynomial (Fin n) K))
    (hSubalgebraEndMembership : ∀ b, subalgebraEnd_3.coeff b ∈ submodMvPoly_2 p K n m) (hW : PolyH (smoothTransitionLog p) κ subalgebraEnd_3) :
    PolyH (elimInrDep_3 p) (N₀ + (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m + κ))
      (elimInrSubalgebraEnd K m (p ^ m) N₀ e c subalgebraEnd_3) := by
  refine polynomialCond_4 (polynomialCond_5 (polynomialCond_2 (polynomialCondMvPoly _ _) N₀) (by simp [elimInrDep_3, elimInr_39])) ?_
  refine PolyH.mprA fun b hb => polynomialCond_4 (polynomialCondNatAbs m e c _ (hSubalgebraEndMembership b)) ?_
  refine polynomialCond_5 (polynomialCondMemProd fun v _ => polynomialCond_2 (polynomialCondMvPoly _ _) (b v)) ?_
  refine le_of_eq_of_le ?_ (hW b hb)
  simp only [elimInrEq_5, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
/-- 给出有限积的等价表达式。 -/ private theorem supportEqFinsupp_3 {p : ℕ} {A : Type} [CommRing A] {n m : ℕ} (y : Fin n → A)
    (b : Fin n × Fin m →₀ ℕ) :
    ∏ v ∈ b.support, (y v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v = ∏ i, y i ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1 (fun i _ hi => by simp [mvPolynomialWittVector_3, Ne.symm hi]) (by simp)]
  simp only [mvPolynomialWittVector_3, ↓reduceIte]
  rw [← pow_mul, mul_comm]
/-- 给出代入值的等价表达式。 -/ private theorem supportRenameEqCoeff {p : ℕ} {K : Type} [Field K] {ι A : Type} [Fintype ι]
    [CommRing A] [Algebra K A] {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ D * p ^ m) (x : Pt p ι A)
    (x' : Fin n → A) (hx : ∀ i, (x (e.symm i)).coeff 0 * x' i = 1) :
    ev K (fun _ : ι => m + 1) x (supportRename p K e m D q) = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      eval₂ (aeval fun i => (x (e.symm i)).coeff 0).toRingHom
        (fun v => (x (e.symm v.1)).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q := by
  rw [supportRename, map_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have key : (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ∏ v ∈ b.support, (x' v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v =
      ∏ i, (x (e.symm i)).coeff 0 ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b) := by
    rw [supportEqFinsupp_3, ← e.symm.prod_comp (fun l => (x l).coeff 0), ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hD b hb i)
    rw [hd, Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow, hx, one_pow, one_mul]
  simp only [map_mul, map_prod, map_pow, depEqCoeff, mvPolyEq_32]
  simp only [elimInr_2, elimInr_6, mul_pow, Finset.prod_mul_distrib, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [← key]
  ring
/-- 证明条件 SubmodDepWittVectorCond。 -/ private theorem supportRename_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}
    [Fintype ι] (e : ι ≃ Fin (card ι)) (m D k : ℕ)
    (q : mvPolyWittVector_2 (MvPolynomial (Fin (card ι)) K) (card ι) m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ D * p ^ m) (c : ι → ℤ) (ε N κ N' N₀ : ℕ)
    (hC : SubalgebraEndMvPolyCond p K (submodMvPoly_2 p K (card ι) m) κ q (fun i => c (e.symm i)) ε N')
    (hN : N * p ^ m = N₀ + p ^ m * ∑ l, (c l).natAbs + N')
    (hk : κ + N₀ + 2 * (p ^ m * ∑ l, (c l).natAbs) + card ι * p ^ m ≤ k * p ^ m) :
    SubmodDepWittVectorCond p m K (supportRename p K e m D q) D k c ε N := by
  obtain ⟨subalgebraEnd_3, hSubalgebraEnd_3, hSubalgebraEnd_2, hSubalgebraEndMembership⟩ := hC
  have hsum : ∑ i, (c (e.symm i)).natAbs = ∑ l, (c l).natAbs :=
    e.symm.sum_comp fun l => (c l).natAbs
  refine ⟨elimInrSubalgebraEnd K m (p ^ m) N₀ e (fun i => c (e.symm i)) subalgebraEnd_3, ?_, ?_⟩
  · have hW := polynomialCondNatAbs_2 N₀ κ e (fun i => c (e.symm i)) subalgebraEnd_3 hSubalgebraEnd_3 hSubalgebraEnd_2
    rw [hsum] at hW
    intro a ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := by
      have := (Fact.out : p.Prime).pos
      positivity
    change idlEqP p 1 a ≤ _
    rw [finsuppEq_43, div_le_iff₀ hp]
    exact_mod_cast (hW a (Finset.mem_coe.mp ha)).trans (by omega)
  · intro A _ _ x u' u t hx hu ht hxu
    have hx' : ∀ i, (x (e.symm i)).coeff 0 * ↑(hx (e.symm i)).unit⁻¹ = 1 :=
      fun i => (hx (e.symm i)).mul_val_inv
    have hlev : ∀ l, (x l).coeff 0 * u.coeff 0 ^ (-c l).toNat =
        u.coeff 0 ^ (c l).toNat * (u' l).coeff 0 := by
      intro l
      have h0 := hxu l 0 (Nat.succ_pos m)
      rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeffEq_4,
        coeffEq_4] at h0
    have hform := hSubalgebraEndMembership A (aeval fun i => (x (e.symm i)).coeff 0) (fun i => x (e.symm i))
      (fun i => u' (e.symm i)) u (fun i => ↑(hx (e.symm i)).unit⁻¹) (fun i => t (e.symm i)) hx' hu
      (fun i => ht (e.symm i)) (fun i j hj => hxu (e.symm i) j (Nat.lt_succ_of_le hj))
    rw [supportRenameEqCoeff e m D q hD x _ hx',
      elimEqCoeff_2 N₀ e (fun i => c (e.symm i)) subalgebraEnd_3 hSubalgebraEnd_3 u u' t _ (fun i => hlev (e.symm i)),
      ← hform, hsum, hN]
    ring
/-- 证明条件 PrimeCharPCond_70。 -/ theorem hchartNatAbs : PrimeCharPCond_70 := by
  intro p _ K _ _ hC ι _ _ e l _g m D W q _ hOneLeLogDiscr hnW hV coeffCond_101 hqW hchart e' ε N hK
  obtain ⟨hZImpl, hF, hCr⟩ := hC
  have hsum : ∑ i, (e' (e.symm i)).natAbs = ∑ l, (e' l).natAbs :=
    e.symm.sum_comp fun l => (e' l).natAbs
  have hnPAux : card ι * p ^ m ≤ W * p ^ m := Nat.mul_le_mul_right _ hnW
  rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨⟨l₀, hl₀⟩, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine supportRename_2 e m D _ q coeffCond_101 0 0 0 (2 * (W * p ^ m)) 0 0
      (hZImpl _ _ _ _ _ q hV hqW) (by simp) ?_
    simp only [Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero, mul_zero, add_zero]
    have e1 : (5 * W + D) * p ^ m = 5 * (W * p ^ m) + D * p ^ m := by ring
    omega
  · have hcF : ¬ (p : ℤ) ∣ e' (e.symm (e l₀)) := by simpa using hl₀
    have hSubEq_3 := hF _ _ _ _ _ q hV hqW (fun i => e' (e.symm i)) (e l₀) _ hcF (hchart _ _)
    rw [hsum] at hSubEq_3
    generalize hM : min ((l + 10 * card ι + 10 + ∑ l, (e' l).natAbs) * p ^ m) (W * p ^ m) = M at hSubEq_3
    have h1 : M ≤ (D + ∑ l, (e' l).natAbs) * p ^ m := by
      rw [← hM]
      exact (min_le_left _ _).trans (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨N₀, hN₀⟩ := Nat.exists_eq_add_of_le (show M + p ^ m * ∑ l, (e' l).natAbs ≤
        (D + 2 * ∑ l, (e' l).natAbs) * p ^ m by
      generalize ∑ l, (e' l).natAbs = S at h1 ⊢
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega)
    refine supportRename_2 e m D _ q coeffCond_101 e' 0            _ _ _ N₀ hSubEq_3 ?_ ?_
    · rw [hN₀]
      ring
    · generalize ∑ l, (e' l).natAbs = S at h1 hN₀ ⊢
      have e1 : (5 * W + D + 3 * S) * p ^ m =
          5 * (W * p ^ m) + (D + S) * p ^ m + 2 * (p ^ m * S) := by
        ring
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega
  · refine supportRename_2 e m D _ q coeffCond_101 e' 1 _ _ _ 0 (hCr _ _ _ _ _ q hV hqW _) (by ring) ?_
    generalize ∑ l, (e' l).natAbs = S
    have e1 : (5 * W + D + 3 * S) * p ^ m = 5 * (W * p ^ m) + D * p ^ m + 3 * (p ^ m * S) := by ring
    omega
end Arithmetic.V.SubIffFam
end
end

/- P.M38059 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Fintype (card)
/-- 给出 mvPolyWittVector p K x (rename f P) 的等价表达式。 -/ private lemma renameEq_2 {p : ℕ} [Fact p.Prime] {K S α β : Type} [Field K] [CommRing S]
    [Algebra K S] (f : α → β) (x : β → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    mvPolyWittVector p K x (rename f P) = mvPolyWittVector p K (x ∘ f) P := by
  simp only [mvPolyWittVector, coe_eval₂Hom, eval₂_rename]
/-- 化简左端为 (mvPolyWittVector p K x P).coeff 0。 -/ private lemma aevalEqCoeff_3 {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (mvPolyWittVector p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolyWittVector, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, mvPolyWittVector, coe_eval₂Hom, eval₂_X]
/-- 化简左端为 rename e (matrixDependent ρ)。 -/ private lemma matrixEqRename {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] [Fintype ν]
    [DecidableEq ν] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (mvPolyWittVector_7 e ρ i)).det = rename e (matrixDependent ρ) := by
  classical
  have : Fintype σ := Fintype.ofInjective (fun s => e (.inl s)) fun _ _ h =>
    Sum.inl_injective (e.injective h)
  rw [← Matrix.det_submatrix_equiv_self e]
  have h : (Matrix.of fun i j => pderiv j (mvPolyWittVector_7 e ρ i)).submatrix e e =
      Matrix.fromBlocks 1 0 (Matrix.of fun (k : ν) (s : σ) => rename e (pderiv (.inl s) (ρ k)))
        ((Matrix.of fun i j => pderiv (.inr j) (ρ i)).map (rename e)) := by
    ext a b
    rcases a with s | k <;> rcases b with t | k' <;>
      simp [mvPolyWittVector_7, Matrix.one_apply, pderiv_X, Pi.single_apply, pderiv_rename e.injective]
  rw [h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, matrixDependent, AlgHom.map_det]
  rfl
/-- 化简左端为 X (elimInr_2 m a)。 -/ private lemma aevalEqEqElimInr_3 {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) :
    (aevalId p (fun _ : ι => m + 1) K a).coeff 0 = X (elimInr_2 m a) := by
  simp only [aevalId, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl
/-- 化简左端为 X (elimInr_6 m (a, j))。 -/ private lemma aevalEqEq_29 {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) (j : Fin m) :
    (aevalId p (fun _ : ι => m + 1) K a).coeff ((j : ℕ) + 1) = X (elimInr_6 m (a, j)) := by
  have h : (j : ℕ) + 1 < m + 1 := by omega
  simp only [aevalId, WittVector.coeff_mk, h, ↓reduceDIte]
  rfl
/-- 给出代入值的等价表达式。 -/ private lemma evalEqAeval_6 {p : ℕ} {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {n M : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin M → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n M) (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n M)
    (x₀ : Fin n → A) (g y : Fin n × Fin M → A)
    (hη : ∀ v, aeval x₀ Δ ^ (2 * analyticAtMatrix p v) * y v = eval₂ (aeval x₀).toRingHom g (η v))
    (hw : WVD.PolyH (analyticAtMatrix p) w q) :
    eval₂ (aeval x₀).toRingHom g (mvPolyAux_86 p K D w Δ η q) = aeval x₀ Δ ^ (2 * w) *
      ∑ b ∈ q.support, aeval x₀ (q.coeff b) *
        (∏ i, x₀ i ^ (D * p ^ M - Finsupp.weight (mvPolynomialWittVector_3 p i) b)) * ∏ v ∈ b.support, y v ^ b v := by
  unfold mvPolyAux_86
  rw [eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have existsCongr : ∀ v, eval₂ ((aeval x₀ : MvPolynomial (Fin n) K →ₐ[K] A) : _ →+* A) g (η v) =
      aeval x₀ Δ ^ (2 * analyticAtMatrix p v) * y v := fun v => (hη v).symm
  simp only [eval₂_mul, eval₂_C, eval₂_prod, eval₂_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, map_prod, map_pow, aeval_X, existsCongr]
  have hprodA : ∏ v ∈ b.support, (aeval x₀ Δ ^ (2 * analyticAtMatrix p v) * y v) ^ b v =
      aeval x₀ Δ ^ (2 * Finsupp.weight (analyticAtMatrix p) b) * ∏ v ∈ b.support, y v ^ b v := by
    rw [Finset.prod_congr rfl fun v _ => by rw [mul_pow, ← pow_mul], Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_eq_mul]
    ring
  have hpowA : aeval x₀ Δ ^ (2 * w - 2 * Finsupp.weight (analyticAtMatrix p) b) *
      aeval x₀ Δ ^ (2 * Finsupp.weight (analyticAtMatrix p) b) = aeval x₀ Δ ^ (2 * w) := by
    rw [← pow_add, Nat.sub_add_cancel (by have := hw b hb; omega)]
  rw [hprodA, ← hpowA]
  ring
section Degree
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}
/-- 证明 Q ∈ smDep3 p dep K ω γ'。 -/ private lemma submodDepBound_3 {γ γ' : ℝ} (h : γ' ≤ γ) {Q : psIdl K dep} (hQ : Q ∈ smDep3 p dep K ω γ) :
    Q ∈ smDep3 p dep K ω γ' :=
  depIffSupp3.2 fun a ha => h.trans (depIffSupp3.1 hQ a ha)
/-- 证明 (1 : psIdl K dep) ∈ smDep3 p dep K ω 0。 -/ private lemma depMemSubmodDep_6 : (1 : psIdl K dep) ∈ smDep3 p dep K ω 0 := by
  classical
  refine depIffSupp3.2 fun a ha => ?_
  have ha0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [← C_1, coeff_C]; simp [Ne.symm h])
  subst ha0
  simp [idlEqP]
/-- 归纳得左端属于 smDep3 p dep K ω (∑ i ∈ s, γ i)。 -/ private lemma prodMemSubmodDep_8 {α : Type} (s : Finset α) (f : α → psIdl K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ smDep3 p dep K ω (γ i)) : ∏ i ∈ s, f i ∈ smDep3 p dep K ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (depMemSubmodDep_6 : (1 : psIdl K dep) ∈ smDep3 p dep K ω 0)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulDep4 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
/-- 证明 (X v ^ c : psIdl K dep) 属于右端集合。 -/ private lemma depMemSubmodDep_11 (v : inrE dep) (c : ℕ) :
    (X v ^ c : psIdl K dep) ∈ smDep3 p dep K ω (c * (ω v.1.1 * natBd p v)) := by
  classical
  refine depIffSupp3.2 fun a ha => ?_
  rw [X_pow_eq_monomial, support_monomial] at ha
  simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
  subst ha
  simp [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index]
end Degree
/-- 将左端的单项式权重写成右端的有限和。 -/ private lemma finsuppEqSum_6 {p : ℕ} {n M : ℕ} (b : Fin n × Fin M →₀ ℕ) (i : Fin n) :
    Finsupp.weight (mvPolynomialWittVector_3 p i) b = ∑ j : Fin M, b (i, j) * p ^ ((j : ℕ) + 1) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    Fintype.sum_eq_single i fun i' hi' => by simp [mvPolynomialWittVector_3, hi']]
  simp [mvPolynomialWittVector_3]
/-- 证明 eval₂ f g (monomial b 1) 属于右端集合。 -/ private lemma evalMemIdeal_3 {p : ℕ} [Fact p.Prime] {K σ ν A : Type} [Field K] [CommRing A]
    [Algebra K A] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : Pt p ν A)
    (f : MvPolynomial (Fin n) K →+* A) (g : Fin n × Fin M → A)
    (hg : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1)) (L : ℕ)
    (b : Fin n × Fin M →₀ ℕ) (hb : ∀ i, L * p ^ M ≤ Finsupp.weight (mvPolynomialWittVector_3 p i) b) :
    eval₂ f g (monomial b 1) ∈ Ideal.span (ev K (fun _ : ν => M + 1) R ''
      {P | P ∈ smDep3 p (fun _ : ν => M + 1) K 1 (card ν * L : ℕ)}) := by
  classical
  have : Fintype σ := Fintype.ofInjective (fun s => e (.inl s)) fun _ _ h =>
    Sum.inl_injective (e.injective h)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hRangeNotMem : ∀ (k : ν) (j : Fin M),
      natBd p (elimInr_6 M (k, j)) = (p : ℝ) ^ ((j : ℕ) + 1) / p ^ M := by
    intro k j
    change (p : ℝ) ^ ((j : ℕ) + 1 + 1) / p ^ (M + 1) = _
    rw [pow_succ _ ((j : ℕ) + 1), pow_succ _ M, mul_div_mul_right _ _ hp.ne']
  have key : ∀ i, (L : ℝ) ≤
      ∑ j : Fin M, (b (i, j) : ℝ) * ((p : ℝ) ^ ((j : ℕ) + 1) / p ^ M) := by
    intro i
    have h := hb i
    rw [finsuppEqSum_6] at h
    simp_rw [mul_div_assoc']
    rw [← Finset.sum_div, le_div_iff₀ (pow_pos hp M)]
    exact_mod_cast h
  rw [eval₂_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_prod_type, ← e.prod_comp (fun i => ∏ j : Fin M, g (i, j) ^ b (i, j)),
    Fintype.prod_sum_type]
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span
    ⟨∏ k, ∏ j : Fin M, X (elimInr_6 M (k, j)) ^ b (e (.inr k), j), ?_, ?_⟩)
  · refine submodDepBound_3 ?_ (prodMemSubmodDep_8 _ _ _ fun k _ => prodMemSubmodDep_8 _ _ _ fun j _ =>
      depMemSubmodDep_11 (elimInr_6 M (k, j)) (b (e (.inr k), j)))
    calc ((card ν * L : ℕ) : ℝ) = ∑ _k : ν, (L : ℝ) := by simp [Finset.card_univ]
      _ ≤ _ := Finset.sum_le_sum fun k _ => (key (e (.inr k))).trans (le_of_eq
          (Finset.sum_congr rfl fun j _ => by rw [hRangeNotMem]; simp))
  · simp only [map_prod, map_pow, depEqCoeff, hg]
    rfl
/-- 证明 eval₂ f g T 属于右端集合。 -/ private lemma evalMemIdeal_4 {p : ℕ} [Fact p.Prime] {K σ ν A : Type} [Field K] [CommRing A]
    [Algebra K A] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : Pt p ν A)
    (f : MvPolynomial (Fin n) K →+* A) (g : Fin n × Fin M → A)
    (hg : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1)) (L : ℕ)
    (T : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n M)
    (hT : ∀ b ∈ T.support, ∀ i, L * p ^ M ≤ Finsupp.weight (mvPolynomialWittVector_3 p i) b) :
    eval₂ f g T ∈ Ideal.span (ev K (fun _ : ν => M + 1) R ''
      {P | P ∈ smDep3 p (fun _ : ν => M + 1) K 1 (card ν * L : ℕ)}) := by
  rw [T.as_sum, eval₂_sum]
  refine Ideal.sum_mem _ fun b hb => ?_
  rw [show monomial b (T.coeff b) = C (T.coeff b) * monomial b 1 by rw [C_mul_monomial, mul_one],
    eval₂_mul, eval₂_C]
  exact Ideal.mul_mem_left _ _ (evalMemIdeal_3 e R f g hg L b (hT b hb))
/-- 证明条件 PrimeCharPCond_66。 -/ theorem aevalEqCard : PrimeCharPCond_66 := by
  intro p _ K σ ν _ _ _ _ _ _ ρ l y D w e η hη q _ hw hvan
  set U := aevalId p (fun _ : σ ⊕ ν => 2 ^ l + 1) K with hU
  set x : Pt p (Fin (card (σ ⊕ ν))) (MatCoeffCarrier K (2 ^ l + 1) (σ ⊕ ν)) := fun i => U (e.symm i) with hx
  have hxe : x ∘ e = U := funext fun a => by simp [hx]
  have hΔ : (mvPolyWittVector p K x (Matrix.of fun i j => pderiv j (mvPolyWittVector_7 e ρ i)).det).coeff 0 =
      (mvPolyWittVector p K U (matrixDependent ρ)).coeff 0 := by
    rw [matrixEqRename, renameEq_2, hxe]
  have weierstrassCurve_32 : aeval (fun l => (x l).coeff 0) (mvPolyAux_85 (p := p) (mvPolyWittVector_7 e ρ)) =
      (mvPolyWittVector p K x (Matrix.of fun i j => pderiv j (mvPolyWittVector_7 e ρ i)).det).coeff 0 :=
    aevalEqCoeff_3 x _
  have hlift : (mvPolyWittVector p K U (matrixDependent ρ)).coeff 0 ^ (2 * w) * supportRename p K e (2 ^ l) D q =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (mvPolyWittVector p K x (mvPolyWittVector_7 e ρ v'.1)).coeff (v'.2 + 1))
        (mvPolyAux_86 p K D w (mvPolyAux_85 (p := p) (mvPolyWittVector_7 e ρ)) η q) := by
    rw [evalEqAeval_6 D w _ η q _ _ (fun v => (x v.1).coeff (v.2 + 1))
      (fun v => by rw [weierstrassCurve_32]; exact hη _ x v) hw, weierstrassCurve_32, hΔ]
    refine congrArg (fun z => (mvPolyWittVector p K U (matrixDependent ρ)).coeff 0 ^ (2 * w) * z) ?_
    unfold supportRename
    refine Finset.sum_congr rfl fun b _ => ?_
    have hEval4 : (aeval fun i => (X (elimInr_2 (2 ^ l) (e.symm i)) : MatCoeffCarrier K (2 ^ l + 1) (σ ⊕ ν))) =
        rename fun i => elimInr_2 (2 ^ l) (e.symm i) := algHom_ext fun i => by simp
    simp only [hx, hU, aevalEqEqElimInr_3, aevalEqEq_29, hEval4]
  unfold AevalEqMatrixDependent
  refine ⟨2 * w, ?_⟩
  rw [hlift]
  refine evalMemIdeal_4 e (fun i => mvPolyWittVector p K U (ρ i)) _ _ (fun k j => ?_) (l - y - 4) _
    fun b hb i => ?_
  · simp only [hx]
    rw [show mvPolyWittVector_7 e ρ (e (.inr k)) = rename e (ρ k) by simp [mvPolyWittVector_7],
      renameEq_2, hxe]
  · have hallAux : ¬ ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l :=
      fun h => (mem_support_iff.1 hb) (hvan b h)
    simp only [not_exists, not_lt] at hallAux
    rw [Nat.sub_sub, Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.2 (hallAux i)
end Arithmetic.V.SubIffFam
end
end

/- P.M77366 -/
section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
open scoped Pointwise
/-- 证明条件 PrimeMvPolyCond_15。 -/ theorem elimInrFinsupp : PrimeMvPolyCond_15 := by
  classical
  intro p _ K _ ι _ n e m D q hc ht a ha l
  let w : (inrE fun _ : ι => m + 1) → ℕ := fun v => if v.1.1 = l then p ^ v.1.2 else 0
  change Finsupp.weight w a ≤ (D + 1) * p ^ m
  unfold supportRename at ha
  obtain ⟨b, hb, ha⟩ := Finset.mem_biUnion.mp (support_sum ha)
  obtain ⟨hPowEq_21, h12, a3, h3, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha)
  obtain ⟨a1, h1, a2, h2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h12)
  have hM1 := IsWeightedHomogeneous.prod (R := K) (w := w) Finset.univ
    (fun i => X (elimInr_2 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b))
    (fun i => (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b) • w (elimInr_2 m (e.symm i)))
    (fun i _ => (isWeightedHomogeneous_X K w _).pow _)
  have hM2 := IsWeightedHomogeneous.prod (R := K) (w := w) b.support
    (fun v => X (elimInr_6 m (e.symm v.1, v.2)) ^ b v)
    (fun v => b v • w (elimInr_6 m (e.symm v.1, v.2)))
    (fun v _ => (isWeightedHomogeneous_X K w _).pow _)
  have hw2Aux := hM1 (mem_support_iff.mp h2)
  have hPowEq_11 := hM2 (mem_support_iff.mp h3)
  have hs2Aux : (∑ i, (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b) • w (elimInr_2 m (e.symm i))) =
      D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p (e l)) b := by
    have : ∀ i, (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b) • w (elimInr_2 m (e.symm i)) =
        if i = e l then D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b else 0 := by
      intro i
      simp only [w, elimInr_2, pow_zero, smul_eq_mul, Equiv.symm_apply_eq]
      split_ifs <;> simp
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hEquivEq : (∑ v ∈ b.support, b v • w (elimInr_6 m (e.symm v.1, v.2))) =
      Finsupp.weight (mvPolynomialWittVector_3 p (e l)) b := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [w, elimInr_6, mvPolynomialWittVector_3, Equiv.symm_apply_eq]
  obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp
    ((support_rename_of_injective (p := q.coeff b) (f := fun i => elimInr_2 m (e.symm i)) (by
      intro i j hij
      simpa [elimInr_2] using congrArg (fun v : inrE fun _ : ι => m + 1 => v.1.1) hij)) ▸ h1)
  have hw1 :
      Finsupp.weight w (Finsupp.mapDomain (fun i => elimInr_2 m (e.symm i)) a0) ≤ p ^ m := by
    rw [Finsupp.weight_apply,
      Finsupp.sum_mapDomain_index (by simp) (by intros; exact add_mul _ _ _)]
    have hle : a0 ∈ {a : Fin n →₀ ℕ | ∀ i, a i ≤ p ^ m} := by
      have h := hc b
      unfold submodMvPoly_2 restrictSupport at h
      exact (show ((q.coeff b).support : Set (Fin n →₀ ℕ)) ⊆ _ from h) ha0
    replace hle := hle (e l)
    calc a0.sum (fun i c => c • w (elimInr_2 m (e.symm i)))
        = a0.sum (fun i c => if i = e l then c else 0) := by
          refine Finsupp.sum_congr fun i _ => ?_
          simp only [w, elimInr_2, pow_zero, smul_eq_mul, Equiv.symm_apply_eq]
          split_ifs <;> simp
      _ ≤ a0 (e l) := by
          rw [Finsupp.sum, Finset.sum_ite_eq']
          split_ifs <;> simp
      _ ≤ p ^ m := hle
  have hbl := ht b hb (e l)
  rw [map_add, map_add, hw2Aux, hPowEq_11, hs2Aux, hEquivEq]
  rw [add_mul, one_mul]
  omega
end Arithmetic.V.SubIffFam
end

/- P.M89201 -/
section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
/-- 化简左端为 C c。 -/ private lemma aevalEq_182 {K σ τ : Type} [Field K] (c : MvPolynomial σ K) :
    aeval (fun i => (C (X i) : MvPolynomial τ (MvPolynomial σ K))) c = C c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]
/-- 证明条件 PrimeMvPolyCond_12。 -/ theorem neZeroIffMvPoly : PrimeMvPolyCond_12 := by
  classical
  intro p _ K _ ι n e m D q _ hq
  obtain ⟨b, hb⟩ := ne_zero_iff.mp hq
  let Φ : MatCoeffCarrier K (m + 1) ι →ₐ[K] mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m :=
    aeval fun v => if h : (v.1.2 : ℕ) = 0 then C (X (e v.1.1)) else
      X (e v.1.1, ⟨v.1.2 - 1, by have h' : v.1.2 < m + 1 := v.2; omega⟩)
  have hsum : ∀ b' : Fin n × Fin m →₀ ℕ,
      Φ (rename (fun i => elimInr_2 m (e.symm i)) (q.coeff b') *
        (∏ i, X (elimInr_2 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b')) *
        ∏ v ∈ b'.support, X (elimInr_6 m (e.symm v.1, v.2)) ^ b' v) =
      C (q.coeff b' * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b')) * monomial b' 1 := by
    intro b'
    have h1 : Φ (rename (fun i => elimInr_2 m (e.symm i)) (q.coeff b')) = C (q.coeff b') := by
      simp only [Φ, aeval_rename]
      convert aevalEq_182 (τ := Fin n × Fin m) (q.coeff b') using 2
      congr 1
      funext i
      change C (X (e (e.symm i))) = C (X i)
      rw [e.apply_symm_apply]
    have h2 : Φ (∏ i, X (elimInr_2 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b')) =
        C (∏ i, X i ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b')) := by
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow]
      congr 1
      simp only [Φ]
      rw [aeval_X]
      simp [elimInr_2]
    have h3 :
        Φ (∏ v ∈ b'.support, X (elimInr_6 m (e.symm v.1, v.2)) ^ b' v) = monomial b' 1 := by
      rw [← prod_X_pow_eq_monomial]
      simp only [Φ, map_prod, map_pow, aeval_X]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [elimInr_6]
    rw [map_mul, map_mul, h1, h2, h3, map_mul]
  intro h0
  have key : (Φ (supportRename p K e m D q)).coeff b =
      q.coeff b * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b) := by
    unfold supportRename
    rw [map_sum, coeff_sum, Finset.sum_eq_single b]
    · rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
    · intro b' _ hNeA
      rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h hNeA, mul_zero]
    · intro hb'
      exact absurd (mem_support_iff.mpr hb) hb'
  rw [h0, map_zero, hahnEqPS] at key
  exact mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_ne_zero i)) key.symm
end Arithmetic.V.SubIffFam
end

/- P.M05698 -/
section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open Fintype (card)
/-- 证明条件 ArithCond_102。 -/ theorem hcountEquivFin : ArithCond_102 := by
  intro hU htwAux hNeA hvan idealSpan_48 hch hcountA hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y hν hg hρ hp hy
  set e := Fintype.equivFin (σ ⊕ ν)
  have hf : ∀ i, (mvPolyWittVector_7 e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold mvPolyWittVector_7
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  obtain ⟨η, fderivAux_23, hNatEmbedding⟩ := hinv p K (card (σ ⊕ ν)) (2 ^ l) (2 ^ δ) (mvPolyWittVector_7 e ρ) hf
  obtain ⟨q, hq0Aux, hc, ht, hw, hbasisAux_3, hk⟩ :=
    hU p K σ ν ρ g δ l y e (hch p K).1 hcountA η fderivAux_23 hν hg hρ hp hy
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 10 * g + 10) * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨supportRename p K e (2 ^ l) (l + 10 * g + 10) q, hNeA p K _ _ e _ _ q ht' hq0Aux,
    htwAux p K _ _ e _ _ q hc ht', hvan p K σ ν ρ l y _ _ e η hNatEmbedding q ht' hw hk, ?_⟩
  exact idealSpan_48 p K ⟨(hch p K).2.1, (hch p K).2.2.1, (hch p K).2.2.2⟩ _ e l g _ _ _ q hg (by omega)
    (le_trans hg (by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
    hc ht' hw hbasisAux_3
end Arithmetic.V.SubIffFam
end

/- P.M51606 -/
section
namespace Arithmetic.V.SubIffFam
/-- 由 hcountEquivFin 推出 PrimeCharPCond_40。 -/ theorem arithmeticAux_81 : PrimeCharPCond_40 :=
  hcountEquivFin hTsubCTotalDegree elimInrFinsupp neZeroIffMvPoly
    aevalEqCard hchartNatAbs
end Arithmetic.V.SubIffFam
end

/- P.M11182 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam.AdjugateFilterNeTheory
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.ArithSubmodMatrixCond_3
open Arithmetic.submoduleMatrix.RationalPointAux (mvPolyWittVector)
section zifyAux
variable {σ F : Type} [CommRing F]
/-- 用系数定义 addSubgroupMvPoly_4。 -/ def addSubgroupMvPoly_4 (G : ℤ → AddSubgroup F) (w : σ → ℕ) (lam : ℕ) (x : ℤ) :
    AddSubgroup (MvPolynomial σ F) :=
  { carrier := {Q | ∀ b, Q.coeff b ∈ G (x - lam * (Finsupp.weight w b : ℤ))}
    zero_mem' := by intro b; simp
  , add_mem' := by intro Q₁ Q₂ h₁ h₂ b; simpa using add_mem (h₁ b) (h₂ b)
    neg_mem' := by intro Q h b; simpa using neg_mem (h b) }
/-- 用系数定义 mvPolyAux_29。 -/ def mvPolyAux_29 (G : MulSubgroups F) (w : σ → ℕ) (lam : ℕ) : MulSubgroups (MvPolynomial σ F) where
  F := addSubgroupMvPoly_4 G.F w lam
  one := by
    classical
    intro b
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using G.one
    · exact zero_mem _
  mul := by
    classical
    intro x y a c ha hc b
    rw [coeff_mul]
    refine sum_mem fun q hq => ?_
    have hq' := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    have e : x + y - (lam : ℤ) * (Finsupp.weight w b : ℤ) =
        (x - lam * (Finsupp.weight w q.1 : ℤ)) + (y - lam * (Finsupp.weight w q.2 : ℤ)) := by
      rw [← hq', map_add]; push_cast; ring
    rw [e]
    exact G.mul (ha q.1) (hc q.2)
/-- 证明 (mvPolyAux_29 G w lam).F 单调。 -/ theorem monotoneMvPoly_2 {G : MulSubgroups F} (hG : Monotone G.F) (w : σ → ℕ) (lam : ℕ) :
    Monotone (mvPolyAux_29 G w lam).F := by
  intro x y hxy Q hQ b
  exact hG (by linarith) (hQ b)
/-- 证明 C r ∈ (mvPolyAux_29 G w lam).F x。 -/ theorem mvPolyMembership_4 {G : MulSubgroups F} (w : σ → ℕ) (lam : ℕ) {x : ℤ} {r : F} (hr : r ∈ G.F x) :
    C r ∈ (mvPolyAux_29 G w lam).F x := by
  classical
  intro b
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hr
  · exact zero_mem _
/-- 证明左端属于 (mvPolyAux_29 G w lam).F (lam * w v)。 -/ theorem mvPolyMembership_3 (G : MulSubgroups F) (w : σ → ℕ) (lam : ℕ) (v : σ) :
    X v ∈ (mvPolyAux_29 G w lam).F (lam * w v) := by
  classical
  intro b
  rw [coeff_X]
  split_ifs with h
  · subst h
    have hw : Finsupp.weight w (Finsupp.single v 1) = w v := by
      simp [Finsupp.weight_apply, Finsupp.sum_single_index]
    rw [hw, sub_self]
    exact G.one
  · exact zero_mem _
/-- 由 F 构造 submodAux_137。 -/ def submodAux_137 (F : Type) [CommRing F] : MulSubgroups F where
  F x :=
    { carrier := {r | x < 0 → r = 0}
      zero_mem' := fun _ => rfl
    , add_mem' := by intro a b h₁ h₂ hx; rw [h₁ hx, h₂ hx, add_zero]
      neg_mem' := by intro a h hx; rw [h hx, neg_zero] }
  one := by intro h; exact absurd h (lt_irrefl 0)
  mul := by
    intro x y a b ha hb hxy
    by_cases hx : x < 0
    · rw [ha hx, zero_mul]
    · rw [hb (by omega), mul_zero]
/-- 证明 (submodAux_137 F).F 单调。 -/ theorem monotoneSubmod (F : Type) [CommRing F] : Monotone (submodAux_137 F).F := by
  intro x y hxy r hr hy
  exact hr (by omega)
variable {R : Type} [CommRing R] {L : Type} [Field L] [Algebra R L]
/-- 用结构映射定义 carrierAlgebraMap。 -/ def carrierAlgebraMap (d : R) : MulSubgroups L where
  F x :=
    { carrier := {r | (x < 0 → r = 0) ∧ ∃ a : R, r * algebraMap R L d ^ x.toNat = algebraMap R L a}
      zero_mem' := ⟨fun _ => rfl, 0, by simp⟩
    , add_mem' := by
        rintro r₁ r₂ ⟨h₁, a₁, e₁⟩ ⟨h₂, a₂, e₂⟩
        exact ⟨fun hx => by rw [h₁ hx, h₂ hx, add_zero], a₁ + a₂, by rw [add_mul, e₁, e₂, map_add]⟩
      neg_mem' := by
        rintro r ⟨h, a, e⟩
        exact ⟨fun hx => by rw [h hx, neg_zero], -a, by rw [neg_mul, e, map_neg]⟩ }
  one := ⟨fun h => absurd h (lt_irrefl 0), 1, by simp⟩
  mul := by
    rintro x y r₁ r₂ ⟨h₁, a₁, e₁⟩ ⟨h₂, a₂, e₂⟩
    by_cases hx : x < 0
    · have h0 : r₁ * r₂ = 0 := by rw [h₁ hx, zero_mul]
      exact ⟨fun _ => h0, 0, by rw [h0, zero_mul, map_zero]⟩
    by_cases hy : y < 0
    · have h0 : r₁ * r₂ = 0 := by rw [h₂ hy, mul_zero]
      exact ⟨fun _ => h0, 0, by rw [h0, zero_mul, map_zero]⟩
    refine ⟨fun h => absurd h (by omega), a₁ * a₂, ?_⟩
    rw [show (x + y).toNat = x.toNat + y.toNat by omega, pow_add, map_mul, ← e₁, ← e₂]
    ring
/-- 证明单调性。 -/ theorem monotoneAux_17 (d : R) : Monotone (carrierAlgebraMap (L := L) d).F := by
  rintro x y hxy r ⟨h, a, e⟩
  refine ⟨fun hy => h (by omega), ?_⟩
  by_cases hx : x < 0
  · exact ⟨0, by rw [h hx]; simp⟩
  · refine ⟨a * d ^ (y.toNat - x.toNat), ?_⟩
    rw [map_mul, ← e, map_pow, mul_assoc, ← pow_add]
    congr 2
    omega
end zifyAux
section Degree
variable {ι K : Type} [Field K] {L : Type} [Field L] [Algebra (MvPolynomial ι K) L]
  [IsFractionRing (MvPolynomial ι K) L]
/-- 归纳得 (d ^ k).totalDegree = k * d.totalDegree。 -/ theorem totalDegreeEq_2 {d : MvPolynomial ι K} (hd : d ≠ 0) (k : ℕ) :
    (d ^ k).totalDegree = k * d.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero k hd) hd, ih]
    ring
/-- 证明 algebraMap _ L d 非零。 -/ theorem algebraMapNeZero_5 {d : MvPolynomial ι K} (hd : d ≠ 0) :
    algebraMap _ L d ≠ 0 := fun h =>
  hd (IsFractionRing.injective (MvPolynomial ι K) L (by rw [h, map_zero]))
/-- 用结构映射定义 dep4。 -/ def dep4 (d : MvPolynomial ι K) (hd : d ≠ 0) : MulSubgroups L where
  F x :=
    { carrier := {r | ∃ (e : ℕ) (a : MvPolynomial ι K),
        r * algebraMap _ L d ^ e = algebraMap _ L a ∧
        ((a.totalDegree : ℤ) ≤ x + e * d.totalDegree ∨ a = 0)}
      zero_mem' := ⟨0, 0, by simp, Or.inr rfl⟩
    , add_mem' := by
        rintro r₁ r₂ ⟨e₁, a₁, h₁, k₁⟩ ⟨e₂, a₂, h₂, k₂⟩
        by_cases hr₁ : r₁ = 0
        · rw [hr₁, zero_add]; exact ⟨e₂, a₂, h₂, k₂⟩
        by_cases hr₂ : r₂ = 0
        · rw [hr₂, add_zero]; exact ⟨e₁, a₁, h₁, k₁⟩
        have hD := algebraMapNeZero_5 (L := L) hd
        have ha₁ : a₁ ≠ 0 := by
          rintro rfl
          rw [map_zero] at h₁
          exact hr₁ ((mul_eq_zero.1 h₁).resolve_right (pow_ne_zero _ hD))
        have ha₂ : a₂ ≠ 0 := by
          rintro rfl
          rw [map_zero] at h₂
          exact hr₂ ((mul_eq_zero.1 h₂).resolve_right (pow_ne_zero _ hD))
        have k₁' := k₁.resolve_right ha₁
        have k₂' := k₂.resolve_right ha₂
        refine ⟨e₁ + e₂, a₁ * d ^ e₂ + a₂ * d ^ e₁, ?_, Or.inl ?_⟩
        · rw [map_add, map_mul, map_mul, ← h₁, ← h₂, map_pow, map_pow, pow_add]
          ring
        · have m₁ : ((a₁ * d ^ e₂).totalDegree : ℤ) ≤ x + (e₁ + e₂ : ℕ) * d.totalDegree := by
            have := (totalDegree_mul a₁ (d ^ e₂)).trans
              (Nat.add_le_add_left (totalDegree_pow d e₂) _)
            zify at this
            push_cast
            linarith
          have m₂ : ((a₂ * d ^ e₁).totalDegree : ℤ) ≤ x + (e₁ + e₂ : ℕ) * d.totalDegree := by
            have := (totalDegree_mul a₂ (d ^ e₁)).trans
              (Nat.add_le_add_left (totalDegree_pow d e₁) _)
            zify at this
            push_cast
            linarith
          have haddAux := totalDegree_add (a₁ * d ^ e₂) (a₂ * d ^ e₁)
          zify at haddAux
          exact haddAux.trans (max_le m₁ m₂)
      neg_mem' := by
        rintro r ⟨e, a, h, k⟩
        refine ⟨e, -a, by rw [neg_mul, h, map_neg], ?_⟩
        rcases k with k | k
        · left; rwa [totalDegree_neg]
        · right; rw [k, neg_zero] }
  one := ⟨0, 1, by simp, Or.inl (by simp)⟩
  mul := by
    rintro x y r₁ r₂ ⟨e₁, a₁, h₁, k₁⟩ ⟨e₂, a₂, h₂, k₂⟩
    refine ⟨e₁ + e₂, a₁ * a₂, by rw [map_mul, ← h₁, ← h₂, pow_add]; ring, ?_⟩
    rcases k₁ with k₁ | k₁
    · rcases k₂ with k₂ | k₂
      · left
        have := totalDegree_mul a₁ a₂
        zify at this
        push_cast
        linarith
      · right; rw [k₂, mul_zero]
    · right; rw [k₁, zero_mul]
/-- 证明单调性。 -/ theorem monotoneDep (d : MvPolynomial ι K) (hd : d ≠ 0) : Monotone (dep4 (L := L) d hd).F := by
  rintro x y hxy r ⟨e, a, h, k⟩
  exact ⟨e, a, h, k.imp_left fun k => by linarith⟩
/-- 证明所列情形至少成立一种。 -/ theorem totalDegreeEqZero_3 (d : MvPolynomial ι K) (hd : d ≠ 0) {n : ℤ} {r : L}
    (hr : r ∈ (dep4 d hd).F n) {E : ℕ} {a : MvPolynomial ι K}
    (ha : r * algebraMap _ L d ^ E = algebraMap _ L a) :
    (a.totalDegree : ℤ) ≤ n + E * d.totalDegree ∨ a = 0 := by
  obtain ⟨e, a', h', k'⟩ := hr
  have inj := IsFractionRing.injective (MvPolynomial ι K) L
  rcases le_or_gt e E with heE | hOneLeMul_5
  · have hq : a = a' * d ^ (E - e) := by
      apply inj
      rw [map_mul, ← h', ← ha, map_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' heE]
    rcases k' with k' | k'
    · left
      have := (totalDegree_mul a' (d ^ (E - e))).trans (Nat.add_le_add_left (totalDegree_pow d _) _)
      rw [← hq] at this
      zify [heE] at this
      nlinarith
    · right; rw [hq, k', zero_mul]
  · have hq : a' = a * d ^ (e - E) := by
      apply inj
      rw [map_mul, ← h', ← ha, map_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hOneLeMul_5.le]
    by_cases ha0 : a = 0
    · exact Or.inr ha0
    have ha' : a' ≠ 0 := by rw [hq]; exact mul_ne_zero ha0 (pow_ne_zero _ hd)
    have k := k'.resolve_right ha'
    have hdegAux : a'.totalDegree = a.totalDegree + (e - E) * d.totalDegree := by
      rw [hq, totalDegree_mul_of_isDomain ha0 (pow_ne_zero _ hd), totalDegreeEq_2 hd]
    rw [hdegAux] at k
    zify [hOneLeMul_5.le] at k
    left
    nlinarith
/-- 证明 M.det.totalDegree ≤ ∑ r, c r。 -/ theorem detLeCard_2 {n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial ι K)) (c : Fin n → ℕ)
    (hM : ∀ r l, (M r l).totalDegree ≤ c r) : M.det.totalDegree ≤ ∑ r, c r := by
  classical
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun τ _ => ?_)
  have hprodA : (∏ i, M (τ i) i).totalDegree ≤ ∑ r, c r := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (τ i) i).totalDegree ≤ ∑ i, c (τ i) := Finset.sum_le_sum fun i _ => hM _ _
      _ = ∑ r, c r := Equiv.sum_comp τ c
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
  · rw [h, one_smul]; exact hprodA
  · rw [h, Units.neg_smul, one_smul, totalDegree_neg]; exact hprodA
/-- 估计 (M.adjugate i l).totalDegree 的上界。 -/ theorem adjugateLeMul {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial ι K))
    (hM : ∀ r l, (M r l).totalDegree ≤ g) (i l : Fin n) :
    (M.adjugate i l).totalDegree ≤ (n - 1) * g := by
  classical
  rw [Matrix.adjugate_apply]
  have mulLeAdd : ∀ r l', ((M.updateRow l (Pi.single i 1)) r l').totalDegree ≤
      if r = l then 0 else g := by
    intro r l'
    by_cases hr : r = l
    · subst hr
      simp only [Matrix.updateRow_self, ↓reduceIte, Pi.single_apply]
      split_ifs
      · rw [totalDegree_one]
      · rw [totalDegree_zero]
    · simp only [Matrix.updateRow_ne hr, hr, ↓reduceIte]
      exact hM r l'
  refine (detLeCard_2 _ _ mulLeAdd).trans (le_of_eq ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [Finset.filter_ne' Finset.univ l, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
end Degree
end Arithmetic.V.SubIffFam.AdjugateFilterNeTheory
end
end

end

import Conjectures.Goldbach.AlreadFieldsFixed.WeightedVanishingIndex

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 借助整数绝对值和维特坐标条件筛选系数。 -/

/- P.M55473 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
/-- 按条件分段定义mvPolyWittVector_11。 -/
def mvPolyWittVector_11 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ)
    (i : Fin n) : MvPolynomial (Fin n) (WittVector p K) :=
  if i = ⟨0, hn⟩ then X i
  else C (a ⟨0, hn⟩ : WittVector p K) * X i - C (a i : WittVector p K) * X ⟨0, hn⟩
/-- 改写后证明Matrix.of恒等式。 -/
private lemma matrixGtPderiv_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℕ) :
    (Matrix.of fun i j => pderiv j (mvPolyWittVector_11 (p := p) (K := K) hn a i)).det =
      C (a ⟨0, hn⟩ : WittVector p K) ^ (n - 1) := by
  classical
  set z : Fin n := ⟨0, hn⟩ with hz
  have hM : ∀ i j, (Matrix.of fun i j => pderiv j (mvPolyWittVector_11 (p := p) (K := K) hn a i)) i j =
      if i = z then (if j = z then 1 else 0) else
        C (a z : WittVector p K) * (if j = i then 1 else 0) -
          C (a i : WittVector p K) * (if j = z then 1 else 0) := by
    intro i j
    simp only [Matrix.of_apply, mvPolyWittVector_11, ← hz]
    split_ifs <;> simp_all [pderiv_X, eq_comm]
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Finset.prod_congr rfl fun i _ => hM i i]
    have : ∀ i : Fin n, (if i = z then
        (if i = z then (1 : MvPolynomial (Fin n) (WittVector p K)) else 0)
        else C (a z : WittVector p K) * (if i = i then 1 else 0) -
          C (a i : WittVector p K) * (if i = z then 1 else 0)) =
        if i = z then 1 else C (a z : WittVector p K) := by
      intro i; split_ifs <;> simp_all
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_ite, Finset.prod_const_one, one_mul,
      Finset.prod_const]
    congr 1
    rw [Finset.filter_ne' Finset.univ z, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  · intro i j hij
    rw [hM]
    have hj : j ≠ z := by
      intro h; subst h; exact absurd hij (Nat.not_lt_zero _)
    have hji : j ≠ i := fun h => by subst h; exact lt_irrefl _ hij
    simp [hj, hji]
/-- 改写后证明mvPolyAux_85恒等式。 -/
theorem mvPolyAux_664 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (hn : 0 < n) (a : Fin n → ℕ) :
    mvPolyAux_85 (p := p) (mvPolyWittVector_11 (K := K) hn a) = C ((a ⟨0, hn⟩ : K) ^ (n - 1)) := by
  unfold mvPolyAux_85
  rw [matrixGtPderiv_2, map_pow, map_C]
  simp
section zifyAux
variable {σ R : Type} [CommRing R] (w : σ → ℕ)
/-- 逐点定义addSubgroupMvPoly_6。 -/
private def addSubgroupMvPoly_6 (x : ℤ) : AddSubgroup (MvPolynomial σ R) :=
  { carrier := {P | ∀ b ∈ P.support, -x ≤ (Finsupp.weight w b : ℤ)}
  , add_mem' := by
      classical
      intro P Q hP hQ b hb
      rcases Finset.mem_union.mp (support_add hb) with h | h
      exacts [hP b h, hQ b h]
    zero_mem' := fun b hb => by simp at hb
    neg_mem' := fun {P} hP b hb => hP b (by rwa [support_neg] at hb) }
/-- 组合各分量定义mvPolyAux_573。 -/
private def mvPolyAux_573 : MulSubgroups (MvPolynomial σ R) where
  F := addSubgroupMvPoly_6 w
  one := by
    intro b hb
    rw [← C_1, C_apply] at hb
    rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
    simp
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    have h1 := hP c hc
    have h2 := hQ d hd
    rw [map_add, Nat.cast_add]
    linarith
/-- 由线性关系推出Monotone。 -/
private lemma monotoneMvPoly_10 : Monotone (mvPolyAux_573 (R := R) w).F := fun x y hxy P hP b hb =>
  le_trans (by linarith) (hP b hb)
/-- 用反证法证明两项为零。 -/
private lemma pEqZero_12 {N : ℤ} {P : MvPolynomial σ R} (h1 : P ∈ WeightSubsingletonOrNontrivialTheory.addSubgroupMvPolynomial w N)
    (h2 : P ∈ addSubgroupMvPoly_6 w (-(N + 1))) : P = 0 := by
  by_contra hP
  obtain ⟨b, hb⟩ := Finset.nonempty_of_ne_empty (mt support_eq_empty.1 hP)
  have a1 := h1 b hb
  have a2 := h2 b hb
  linarith
end zifyAux
/-- 用归纳法证明属于Ψ.F。 -/
private lemma prodMemSum_9 {A α : Type} [CommRing A] (Ψ : MulSubgroups A) (f : α → A) (ω : α → ℤ)
    (hf : ∀ i, f i ∈ Ψ.F (ω i)) (c : α →₀ ℕ) :
    (c.prod fun i e => f i ^ e) ∈ Ψ.F (c.sum fun i e => (e : ℤ) * ω i) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  induction c.support using Finset.induction_on with
  | empty => simpa using Ψ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Ψ.mul (WeightSubsingletonOrNontrivialTheory.powMemMul_2 Ψ (hf i) (c i)) ih
/-- 改写后证明属于Ψ.F。 -/
private lemma evalMemSum {n m : ℕ} {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (Ψ : MulSubgroups A) (hK : ∀ k : K, algebraMap K A k ∈ Ψ.F 0)
    (u : Fin n → A) (g : Fin n × Fin m → A) (s : ℤ) (ω : Fin n × Fin m → ℤ)
    (hu : ∀ i, u i ∈ Ψ.F s) (hg : ∀ v, g v ∈ Ψ.F (ω v))
    (b : Fin n × Fin m →₀ ℕ) (c : Fin n →₀ ℕ) (k : K) :
    eval₂ (aeval u).toRingHom g (monomial b (monomial c k)) ∈
      Ψ.F ((c.sum fun _ e => (e : ℤ) * s) + b.sum fun v e => (e : ℤ) * ω v) := by
  rw [eval₂_monomial]
  refine Ψ.mul ?_ (prodMemSum_9 Ψ g ω hg b)
  change aeval u (monomial c k) ∈ _
  rw [aeval_monomial]
  simpa using Ψ.mul (hK k) (prodMemSum_9 Ψ u (fun _ => s) hu c)
/-- 以求和定义mvPolyAux_622。 -/
private def mvPolyAux_622 {n m : ℕ} {K : Type} [Field K]
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ R.support, monomial b (∑ c ∈ (R.coeff b).support with keep b c,
    monomial c ((R.coeff b).coeff c))
/-- 改写后证明和式恒等式。 -/
private lemma rEqMvPoly {n m : ℕ} {K : Type} [Field K]
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) :
    R = mvPolyAux_622 keep R + mvPolyAux_622 (fun b c => ¬ keep b c) R := by
  unfold mvPolyAux_622
  rw [← Finset.sum_add_distrib]
  conv_lhs => rw [R.as_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← map_add, Finset.sum_filter_add_sum_filter_not, ← (R.coeff b).as_sum]
/-- 改写后证明属于Ψ.F。 -/
private lemma evalMembership_6 {n m : ℕ} {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (Ψ : MulSubgroups A) (hΨ : Monotone Ψ.F) (hK : ∀ k : K, algebraMap K A k ∈ Ψ.F 0)
    (u : Fin n → A) (g : Fin n × Fin m → A) (s : ℤ) (ω : Fin n × Fin m → ℤ)
    (hu : ∀ i, u i ∈ Ψ.F s) (hg : ∀ v, g v ∈ Ψ.F (ω v))
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (X : ℤ)
    (hX : ∀ b ∈ R.support, ∀ c ∈ (R.coeff b).support, keep b c →
      ((c.sum fun _ e => (e : ℤ) * s) + b.sum fun v e => (e : ℤ) * ω v) ≤ X) :
    eval₂ (aeval u).toRingHom g (mvPolyAux_622 keep R) ∈ Ψ.F X := by
  unfold mvPolyAux_622
  rw [eval₂_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [map_sum, eval₂_sum]
  refine AddSubgroup.sum_mem _ fun c hc => ?_
  obtain ⟨hc, hk⟩ := Finset.mem_filter.1 hc
  exact hΨ (hX b hb c hc hk) (evalMemSum Ψ hK u g s ω hu hg b c _)
/-- 用归纳法证明CoeffCond_6。 -/
private lemma coeffCondWittVector {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (Ψ : MulSubgroups A)
    (hΨ : Monotone Ψ.F) (m k : ℕ) : CoeffCond_6 p Ψ 0 0 m (k : WittVector p A) := by
  induction k with
  | zero => simpa using (CoeffCond_6.aevalIff : CoeffCond_6 p Ψ 0 0 m (0 : WittVector p A))
  | succ k ih =>
    rw [Nat.cast_succ]
    refine ih.add hΨ fun j _ => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa using Ψ.one
    · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj]
      exact zero_mem _
/-- 改写后证明CoeffCond_6。 -/
private lemma coeffCond_28 {p : ℕ} [Fact p.Prime] {K A : Type} [Field K] [CommRing A]
    [CharP A p] [Algebra K A] (Ψ : MulSubgroups A) (hΨ : Monotone Ψ.F) {n m : ℕ} (hn : 0 < n)
    (a : Fin n → ℕ) (γ : ℤ) (y : Fin n → WittVector p A) (hy : ∀ i, CoeffCond_6 p Ψ 0 γ m (y i))
    (i : Fin n) : CoeffCond_6 p Ψ 0 γ m (mvPolyWittVector p K y (mvPolyWittVector_11 hn a i)) := by
  unfold mvPolyWittVector_11
  split_ifs
  · simpa [mvPolyWittVector] using hy i
  · have h1 := (coeffCondWittVector Ψ hΨ m (a ⟨0, hn⟩)).mul hΨ (hy i)
    have h2 := (coeffCondWittVector Ψ hΨ m (a i)).mul hΨ (hy ⟨0, hn⟩)
    rw [zero_add] at h1 h2
    simpa [mvPolyWittVector, sub_eq_add_neg] using h1.add hΨ (h2.exAlgClos hΨ)
/-- 化简后证明系数恒等式。 -/
private lemma aevalEqEqElimInr_2 {p : ℕ} {K ι : Type} [CommRing K] (m : ℕ) (l : ι) {j : ℕ}
    (hj : j < m + 1) :
    (aevalId p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj⟩ : inrE fun _ : ι => m + 1) := by
  simp only [APF.PPM.WCP.aevalId, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl
/-- 逐点验证和式恒等式。 -/
private lemma depEqQ {p : ℕ} {K ι : Type} [Field K] (m : ℕ)
    (Q : MatCoeffCarrier K (m + 1) ι) :
    APF.PPM.WCP.ev (p := p) K (fun _ : ι => m + 1)
      (aevalId p (fun _ : ι => m + 1) K) Q = Q := by
  have h : (fun v : inrE (fun _ : ι => m + 1) => (aevalId p (fun _ : ι => m + 1) K v.1.1).coeff v.1.2) =
      X := funext fun v => aevalEqEqElimInr_2 m v.1.1 v.2
  simp only [APF.PPM.WCP.ev, h, aeval_X_left, AlgHom.coe_id, id_eq]
/-- 用外延性验证WittVector.map恒等式。 -/
private lemma wittVectorEq_124 {p : ℕ} [Fact p.Prime] {K A B σ : Type} [Field K] [CommRing A]
    [Algebra K A] [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (y : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ.toRingHom (mvPolyWittVector p K y P) =
      mvPolyWittVector p K (fun i => WittVector.map φ.toRingHom (y i)) P := by
  have h : (WittVector.map (p := p) φ.toRingHom).comp (WittVector.map (algebraMap K A)) =
      WittVector.map (p := p) (algebraMap K B) := by
    ext x j
    simp [WittVector.map_coeff]
  change ((WittVector.map (p := p) φ.toRingHom).comp (eval₂Hom _ y)) P = _
  rw [comp_eval₂Hom, h]
  rfl
/-- 逐点验证系数恒等式。 -/
private lemma coeffEq_44 {p : ℕ} [Fact p.Prime] {K A σ : Type} [Field K] [CommRing A]
    [Algebra K A] (m : ℕ) (y y' : σ → WittVector p A)
    (h : ∀ i, ∀ j ≤ m, (y i).coeff j = (y' i).coeff j) (P : MvPolynomial σ (WittVector p K))
    (j : ℕ) (hj : j ≤ m) : (mvPolyWittVector p K y P).coeff j = (mvPolyWittVector p K y' P).coeff j := by
  have ht : ∀ z : σ → WittVector p A, WittVector.truncate (m + 1) (mvPolyWittVector p K z P) =
      eval₂Hom ((WittVector.truncate (m + 1)).comp (WittVector.map (algebraMap K A)))
        (fun i => WittVector.truncate (m + 1) (z i)) P := by
    intro z
    change ((WittVector.truncate (m + 1)).comp (eval₂Hom _ z)) P = _
    rw [comp_eval₂Hom]
  have hyyAux : (fun i => WittVector.truncate (m + 1) (y i)) =
      fun i => WittVector.truncate (m + 1) (y' i) := by
    funext i
    ext k
    simp only [WittVector.coeff_truncate]
    exact h i k (by omega)
  have := congrArg (TruncatedWittVector.coeff ⟨j, by omega⟩) ((ht y).trans (hyyAux ▸ (ht y').symm))
  simpa [WittVector.coeff_truncate] using this
/-- 用归纳法证明系数恒等式。 -/
private lemma aevalGtCoeff {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (mvPolyWittVector p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolyWittVector, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, mvPolyWittVector, coe_eval₂Hom, eval₂_X]
/-- 由整数约束推出求值恒等式。 -/
private lemma evalEqAeval_12 {p : ℕ} {K A : Type} [Field K] [CommRing A]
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
/-- 改写后证明幂恒等式。 -/
private lemma finsuppEqSum5 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)
    (a : ProjH fun _ : ι => m + 1) :
    Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => p ^ v.1.2) a = ∑ l, domDeg p a l := by
  simp only [domDeg, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_eq]
  simp
/-- 改写后证明属于addSubgroupMvPoly_6。 -/
private lemma mvPolyMembership_45 {σ R : Type} [CommRing R] (w : σ → ℕ) (v : σ) :
    (X v : MvPolynomial σ R) ∈ addSubgroupMvPoly_6 w (-(w v : ℤ)) := by
  intro b hb
  change b ∈ (monomial (Finsupp.single v 1) (1 : R)).support at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 化简后证明属于addSubgroupMvPoly_6。 -/
private lemma mvPolyMembership_46 {σ R : Type} [CommRing R] (w : σ → ℕ) (k : R) :
    (C k : MvPolynomial σ R) ∈ addSubgroupMvPoly_6 w 0 := by
  intro b hb
  simp
/-- 改写后证明和式恒等式。 -/
private lemma finsuppEqSum_16 {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    (∑ i, (Finsupp.weight (mvPolynomialWittVector_3 p i) b : ℤ)) =
      b.sum fun v e => (e : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp [mvPolynomialWittVector_3]
/-- 化简后证明Finsupp.weight恒等式。 -/
private lemma finsuppEqSum_7 {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) (z : Fin n) :
    (Finsupp.weight (mvPolynomialWittVector_3 p z) b : ℤ) =
      b.sum fun v e => (e : ℤ) * (if v.1 = z then (p : ℤ) ^ ((v.2 : ℕ) + 1) else 0) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mvPolynomialWittVector_3]
  split_ifs <;> simp
/-- 用反证法证明幂的上界。 -/
theorem coeffFilter (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] [CharP K p]
    {n : ℕ} (hn : 0 < n) (e : ι ≃ Fin n) (m D w L : ℕ) (a : ι → ℕ)
    (ha : (a (e.symm ⟨0, hn⟩) : K) ≠ 0) (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m)
    (hη : ∀ (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin n) A) (v : Fin n × Fin m),
      (mvPolyWittVector p K x (Matrix.of fun i j =>
          pderiv j (mvPolyWittVector_11 hn (a ∘ e.symm) i)).det).coeff 0 ^ (2 * analyticAtMatrix p v) *
          (x v.1).coeff (v.2 + 1) =
        eval₂ (aeval fun l => (x l).coeff 0).toRingHom
          (fun v' => (mvPolyWittVector p K x (mvPolyWittVector_11 hn (a ∘ e.symm) v'.1)).coeff (v'.2 + 1))
          (η v))
    (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (hq : ∀ b, q.coeff b ∈ submodMvPoly_2 p K n m)
    (htwAux : ∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ D * p ^ m) (hw : PolyH (analyticAtMatrix p) w q)
    (hvan : ∀ b, (∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b < L * p ^ m) →
      (mvPolyAux_86 p K D w (mvPolyAux_85 (p := p) (mvPolyWittVector_11 hn (a ∘ e.symm))) η
        q).coeff b = 0) :
    ∀ I ∈ (filter3 p m (aevalId p (fun _ : ι => m + 1) K)
      (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) (supportRename p K e m D q)).support,
      domDeg p I () + (n - 1) * (L * p ^ m) ≤ n * ((D + 1) * p ^ m) := by
  classical
  have : Fintype ι := Fintype.ofEquiv _ e.symm
  set z : Fin n := ⟨0, hn⟩ with hz
  set f := mvPolyWittVector_11 (p := p) (K := K) hn (a ∘ e.symm) with hf
  set R := mvPolyAux_86 p K D w (mvPolyAux_85 (p := p) f) η q with hR
  set c : K := (a (e.symm z) : K) ^ (n - 1) with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ ha
  set Q := supportRename p K e m D q with hQ
  have key : ∀ (A : Type) [CommRing A] [Algebra K A] (y : Pt p ι A),
      algebraMap K A c ^ (2 * w) * APF.PPM.WCP.ev (p := p) K _ y Q =
        eval₂ (aeval fun i => (y (e.symm i)).coeff 0).toRingHom
          (fun v => (mvPolyWittVector p K (fun i => y (e.symm i)) (f v.1)).coeff (v.2 + 1)) R := by
    intro A _ _ y
    have hΔ : aeval (fun i => (y (e.symm i)).coeff 0) (mvPolyAux_85 (p := p) f) =
        algebraMap K A c := by
      rw [hf, mvPolyAux_664, aeval_C]
      rfl
    have hdetAux : (mvPolyWittVector p K (fun i => y (e.symm i))
        (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 = algebraMap K A c := by
      rw [← aevalGtCoeff]
      exact hΔ
    rw [hR, evalEqAeval_12 D w _ η q _ _ (fun v => (y (e.symm v.1)).coeff (v.2 + 1))
      (fun v => by rw [hΔ, ← hdetAux]; exact hη A _ v) hw, hΔ]
    congr 1
    rw [hQ]
    unfold supportRename
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hEval4 : ∀ P : MvPolynomial (Fin n) K,
        APF.PPM.WCP.ev (p := p) K (fun _ : ι => m + 1) y
          (rename (fun i => elimInr_2 m (e.symm i)) P) =
          aeval (fun i => (y (e.symm i)).coeff 0) P := by
      intro P
      rw [APF.PPM.WCP.ev, aeval_rename]
      rfl
    have h0 : ∀ i, APF.PPM.WCP.ev (p := p) K (fun _ : ι => m + 1) y
        (X (elimInr_2 m i)) = (y i).coeff 0 := fun i => by
      rw [APF.PPM.WCP.ev, aeval_X]
      rfl
    have h1 : ∀ v : ι × Fin m, APF.PPM.WCP.ev (p := p) K (fun _ : ι => m + 1) y
        (X (elimInr_6 m v)) = (y v.1).coeff (v.2 + 1) := fun v => by
      rw [APF.PPM.WCP.ev, aeval_X]
      rfl
    rw [map_mul, map_mul, map_prod, map_prod, hEval4]
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, h0]
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [map_pow, h1]
  set N : ℤ := ((n * ((D + 1) * p ^ m) : ℕ) : ℤ) with hN
  set μ : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → ℤ := fun b c' =>
    (c'.sum fun _ e => (e : ℤ) * 1) + b.sum fun v e => (e : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)
    with hμ
  set hLamEqBy_19 := mvPolyAux_622 (fun b c' => μ b c' ≤ N) R with fac189
  set mvPolyAux_1064 := mvPolyAux_622 (fun b c' => ¬ μ b c' ≤ N) R with mvPolyAux_1061
  have hsplit : R = hLamEqBy_19 + mvPolyAux_1064 := rEqMvPoly _ R
  set U := aevalId p (fun _ : ι => m + 1) K with hU
  set ω : inrE (fun _ : ι => m + 1) → ℕ := fun v => p ^ v.1.2 with hω
  set u : Fin n → MatCoeffCarrier K (m + 1) ι := fun i => (U (e.symm i)).coeff 0 with hu
  set g : Fin n × Fin m → MatCoeffCarrier K (m + 1) ι :=
    fun v => (mvPolyWittVector p K (fun i => U (e.symm i)) (f v.1)).coeff (v.2 + 1) with hg
  have hUbImpl : ∀ i, CoeffCond_6 p (WeightSubsingletonOrNontrivialTheory.mvPolyAux_97 ω) 0 1 m (U (e.symm i)) ∧
      CoeffCond_6 p (mvPolyAux_573 ω) 0 (-1) m (U (e.symm i)) := by
    intro i
    constructor <;> intro j hj <;> rw [hU, aevalEqEqElimInr_2 m _ (by omega)]
    · exact WeightSubsingletonOrNontrivialTheory.monotoneMvPoly_3 ω (le_of_eq (by simp [hω]))
        (WeightSubsingletonOrNontrivialTheory.mvPolyMembership_12 (R := K) ω ⟨(e.symm i, j), (show j < m + 1 by omega)⟩)
    · exact monotoneMvPoly_10 ω (le_of_eq (by simp [hω]))
        (mvPolyMembership_45 (R := K) ω ⟨(e.symm i, j), (show j < m + 1 by omega)⟩)
  have hFinitePlace_4 : ∀ i, CoeffCond_6 p (WeightSubsingletonOrNontrivialTheory.mvPolyAux_97 ω) 0 1 m
      (mvPolyWittVector p K (fun i => U (e.symm i)) (f i)) := fun i =>
    coeffCond_28 _ (WeightSubsingletonOrNontrivialTheory.monotoneMvPoly_3 ω) hn _ 1 _ (fun i => (hUbImpl i).1) i
  have hCoeffCondMvPoly : ∀ i, CoeffCond_6 p (mvPolyAux_573 ω) 0 (-1) m
      (mvPolyWittVector p K (fun i => U (e.symm i)) (f i)) := fun i =>
    coeffCond_28 _ (monotoneMvPoly_10 ω) hn _ (-1) _ (fun i => (hUbImpl i).2) i
  have hg1 : ∀ v, g v ∈ (WeightSubsingletonOrNontrivialTheory.mvPolyAux_97 (R := K) ω).F ((p : ℤ) ^ ((v.2 : ℕ) + 1)) := fun v => by
    simpa using hFinitePlace_4 v.1 ((v.2 : ℕ) + 1) (by omega)
  have hg2 : ∀ v, g v ∈ (mvPolyAux_573 (R := K) ω).F (-(p : ℤ) ^ ((v.2 : ℕ) + 1)) := fun v => by
    simpa using hCoeffCondMvPoly v.1 ((v.2 : ℕ) + 1) (by omega)
  have hu1 : ∀ i, u i ∈ (WeightSubsingletonOrNontrivialTheory.mvPolyAux_97 (R := K) ω).F 1 := fun i => by
    simpa using (hUbImpl i).1 0 (Nat.zero_le _)
  have hu2 : ∀ i, u i ∈ (mvPolyAux_573 (R := K) ω).F (-1) := fun i => by
    simpa using (hUbImpl i).2 0 (Nat.zero_le _)
  have hK1 : ∀ k : K, algebraMap K (MatCoeffCarrier K (m + 1) ι) k ∈ (WeightSubsingletonOrNontrivialTheory.mvPolyAux_97 (R := K) ω).F 0 :=
    fun k => WeightSubsingletonOrNontrivialTheory.supportIffCApplyMem ω k
  have hK2 : ∀ k : K, algebraMap K (MatCoeffCarrier K (m + 1) ι) k ∈ (mvPolyAux_573 (R := K) ω).F 0 :=
    fun k => mvPolyMembership_46 ω k
  have polyH12 : Q ∈ WeightSubsingletonOrNontrivialTheory.addSubgroupMvPolynomial (R := K) ω N := by
    intro b hb
    have h1 := elimInrFinsupp p K ι n e m D q hq htwAux b hb
    have h2 : Finsupp.weight ω b ≤ n * ((D + 1) * p ^ m) := by
      rw [hω, finsuppEqSum5]
      calc ∑ l, domDeg p b l ≤ ∑ _l : ι, (D + 1) * p ^ m := Finset.sum_le_sum fun l _ => h1 l
        _ = n * ((D + 1) * p ^ m) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr e, Fintype.card_fin,
            smul_eq_mul]
    rw [hN]
    exact_mod_cast h2
  have hR0Aux : eval₂ (aeval u).toRingHom g R = algebraMap K _ c ^ (2 * w) * Q := by
    rw [← key _ U, hU, depEqQ]
  have hle : eval₂ (aeval u).toRingHom g hLamEqBy_19 ∈ (WeightSubsingletonOrNontrivialTheory.mvPolyAux_97 (R := K) ω).F N :=
    evalMembership_6 _ (WeightSubsingletonOrNontrivialTheory.monotoneMvPoly_3 ω) hK1 u g 1 _ hu1 hg1 _ R N
      fun b _ c' _ hk => hk
  have hEvalEqBy_2 : eval₂ (aeval u).toRingHom g mvPolyAux_1064 ∈ (WeightSubsingletonOrNontrivialTheory.mvPolyAux_97 (R := K) ω).F N := by
    have h : eval₂ (aeval u).toRingHom g mvPolyAux_1064 =
        algebraMap K _ c ^ (2 * w) * Q - eval₂ (aeval u).toRingHom g hLamEqBy_19 := by
      rw [← hR0Aux, hsplit, eval₂_add]
      ring
    rw [h]
    refine sub_mem ?_ hle
    have := (WeightSubsingletonOrNontrivialTheory.mvPolyAux_97 (R := K) ω).mul (hK1 (c ^ (2 * w))) polyH12
    rw [zero_add, map_pow] at this
    exact this
  have hEvalEqBy_5 : eval₂ (aeval u).toRingHom g mvPolyAux_1064 ∈ (mvPolyAux_573 (R := K) ω).F (-(N + 1)) := by
    refine evalMembership_6 _ (monotoneMvPoly_10 ω) hK2 u g (-1) _ hu2 hg2 _ R _
      fun b _ c' _ hk => ?_
    have h : ((c'.sum fun _ e => (e : ℤ) * -1) +
        b.sum fun v e => (e : ℤ) * -(p : ℤ) ^ ((v.2 : ℕ) + 1)) = -μ b c' := by
      simp only [hμ, Finsupp.sum, mul_neg, mul_one, Finset.sum_neg_distrib]
      ring
    rw [h]
    rw [not_le] at hk
    linarith
  have hEvalEq_34 : eval₂ (aeval u).toRingHom g mvPolyAux_1064 = 0 := pEqZero_12 ω hEvalEqBy_2 hEvalEqBy_5
  set P : Pt p ι (psIdl (MatCoeffCarrier K (m + 1) ι) fun _ : Unit => m + 1) := fun l =>
    WittVector.map C (U l) + ∑ k : Unit, WittVector.map C ((Matrix.of fun l (_ : Unit) =>
      (a l : WittVector p (MatCoeffCarrier K (m + 1) ι))) l k) *
        aevalId p (fun _ : Unit => m + 1) (MatCoeffCarrier K (m + 1) ι) k with hP
  set τ := APF.PPM.WCP.ev (p := p) K (fun _ : ι => m + 1) P with hτ
  have hFilterEq_4 : filter3 p m U (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q = τ Q := rfl
  set isUnitAux_125 : Fin n → psIdl (MatCoeffCarrier K (m + 1) ι) (fun _ : Unit => m + 1) :=
    fun i => (P (e.symm i)).coeff 0 with hMulDivCancelEq_2
  set hSubtypeEq : Fin n × Fin m → psIdl (MatCoeffCarrier K (m + 1) ι) (fun _ : Unit => m + 1) :=
    fun v => (mvPolyWittVector p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) with hLeCeilEq
  have hXMembership_2 : ∀ v : inrE (fun _ : ι => m + 1), τ (X v) = (P v.1.1).coeff v.1.2 := fun v => by
    rw [hτ, APF.PPM.WCP.ev, aeval_X]
  have hcomp : ∀ X', τ (eval₂ (aeval (R := K) u).toRingHom g X') =
      eval₂ (aeval (R := K) isUnitAux_125).toRingHom hSubtypeEq X' := by
    intro X'
    have h := MvPolynomial.eval₂_comp_left τ.toRingHom (aeval (R := K) u).toRingHom g X'
    rw [show τ (eval₂ (aeval (R := K) u).toRingHom g X') =
      τ.toRingHom (eval₂ (aeval (R := K) u).toRingHom g X') from rfl, h]
    congr 1
    · refine RingHom.ext fun P' => ?_
      change τ (aeval u P') = aeval isUnitAux_125 P'
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 2
      funext i
      change τ ((aevalId p (fun _ : ι => m + 1) K (e.symm i)).coeff 0) = (P (e.symm i)).coeff 0
      rw [aevalEqEqElimInr_2 m _ (Nat.succ_pos m)]
      exact hXMembership_2 ⟨(e.symm i, 0), Nat.succ_pos m⟩
    · funext v
      change τ.toRingHom ((mvPolyWittVector p K (fun i => U (e.symm i)) (f v.1)).coeff (v.2 + 1)) = _
      rw [← WittVector.map_coeff, wittVectorEq_124 τ]
      refine coeffEq_44 m _ _ (fun i j hj => ?_) _ _ (by omega)
      rw [WittVector.map_coeff, hU, aevalEqEqElimInr_2 m _ (by omega)]
      exact hXMembership_2 _
  have hEvalEqHcomp : eval₂ (aeval (R := K) isUnitAux_125).toRingHom hSubtypeEq mvPolyAux_1064 = 0 := by rw [← hcomp, hEvalEq_34, map_zero]
  have hε : algebraMap K _ c ^ (2 * w) * τ Q = eval₂ (aeval (R := K) isUnitAux_125).toRingHom hSubtypeEq hLamEqBy_19 := by
    rw [key _ P, hsplit, eval₂_add, hEvalEqHcomp, add_zero]
  set elimInr_91 : inrE (fun _ : Unit => m + 1) → ℕ := fun v => p ^ v.1.2 with elimInr_92
  set Ψ := WeightSubsingletonOrNontrivialTheory.mvPolyAux_97 (R := MatCoeffCarrier K (m + 1) ι) elimInr_91 with hΨ
  have monotoneAux_93 : Monotone Ψ.F := WeightSubsingletonOrNontrivialTheory.monotoneMvPoly_3 elimInr_91
  have hPb : ∀ l, CoeffCond_6 p Ψ 0 1 m (P l) := by
    intro l
    refine CoeffCond_6.add monotoneAux_93 (fun j _ => ?_) (CoeffCond_6.mprA monotoneAux_93 fun k _ => ?_)
    · rw [WittVector.map_coeff]
      exact monotoneAux_93 (by positivity) (WeightSubsingletonOrNontrivialTheory.supportIffCApplyMem elimInr_91 _)
    · have h1 : CoeffCond_6 p Ψ 0 1 m (aevalId p (fun _ : Unit => m + 1) (MatCoeffCarrier K (m + 1) ι) k) := by
        intro j hj
        rw [aevalEqEqElimInr_2 m _ (show j < m + 1 by omega)]
        exact monotoneAux_93 (le_of_eq (by simp [elimInr_92]))
          (WeightSubsingletonOrNontrivialTheory.mvPolyMembership_12 elimInr_91 ⟨(k, j), (show j < m + 1 by omega)⟩)
      have h0 := (coeffCondWittVector Ψ monotoneAux_93 m (a l)).mul monotoneAux_93 h1
      rw [zero_add] at h0
      simpa [Matrix.of_apply, map_natCast] using h0
  have hZeroLeEq_6 : ∀ i, isUnitAux_125 i ∈ Ψ.F 1 := fun i => by simpa using hPb (e.symm i) 0 (Nat.zero_le _)
  have hValueNonneg_77 : ∀ k : K, algebraMap K (psIdl (MatCoeffCarrier K (m + 1) ι) fun _ : Unit => m + 1) k ∈ Ψ.F 0 :=
    fun k => by rw [MvPolynomial.algebraMap_apply]; exact WeightSubsingletonOrNontrivialTheory.supportIffCApplyMem elimInr_91 _
  have hPowEqBy_200 : ∀ v, hSubtypeEq v ∈ Ψ.F (if v.1 = z then (p : ℤ) ^ ((v.2 : ℕ) + 1) else 0) := by
    intro v
    split_ifs with hvAux
    · have h : mvPolyWittVector p K (fun i => P (e.symm i)) (f v.1) = P (e.symm z) := by
        rw [hvAux, hf]
        simp [mvPolyWittVector_11, mvPolyWittVector, hz]
      change (mvPolyWittVector p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) ∈ _
      rw [h]
      simpa using hPb (e.symm z) ((v.2 : ℕ) + 1) (by omega)
    · have h : mvPolyWittVector p K (fun i => P (e.symm i)) (f v.1) = WittVector.map C
          ((a (e.symm z) : WittVector p (MatCoeffCarrier K (m + 1) ι)) * U (e.symm v.1) -
            (a (e.symm v.1) : WittVector p (MatCoeffCarrier K (m + 1) ι)) * U (e.symm z)) := by
        rw [hf]
        simp only [mvPolyWittVector_11, ← hz, hvAux, ite_false, mvPolyWittVector, coe_eval₂Hom, eval₂_X,
          map_natCast, hP, map_sub, map_mul, Function.comp_apply, Finset.univ_unique,
          Finset.sum_singleton, Matrix.of_apply]
        ring
      change (mvPolyWittVector p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) ∈ _
      rw [h, WittVector.map_coeff]
      exact WeightSubsingletonOrNontrivialTheory.supportIffCApplyMem elimInr_91 _
  have hbound : eval₂ (aeval (R := K) isUnitAux_125).toRingHom hSubtypeEq hLamEqBy_19 ∈
      Ψ.F (N - ((n - 1) * (L * p ^ m) : ℕ)) := by
    refine evalMembership_6 Ψ monotoneAux_93 hValueNonneg_77 isUnitAux_125 hSubtypeEq 1 _ hZeroLeEq_6 hPowEqBy_200 _ R _ fun b hb c' _ hk => ?_
    have hallAux : ∀ i, L * p ^ m ≤ Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
      intro i
      by_contra hlt
      exact (mem_support_iff.1 hb) (hvan b ⟨i, not_le.1 hlt⟩)
    have hsum : Finsupp.weight (mvPolynomialWittVector_3 p z) b + (n - 1) * (L * p ^ m) ≤
        ∑ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      refine Nat.add_le_add_left ?_ _
      calc (n - 1) * (L * p ^ m) = ∑ _i ∈ Finset.univ.erase z, L * p ^ m := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => hallAux i
    have hsum' : (Finsupp.weight (mvPolynomialWittVector_3 p z) b : ℤ) + ((n - 1) * (L * p ^ m) : ℕ) ≤
        ∑ i, (Finsupp.weight (mvPolynomialWittVector_3 p i) b : ℤ) := by exact_mod_cast hsum
    rw [← finsuppEqSum_7]
    rw [hμ] at hk
    simp only at hk
    rw [← finsuppEqSum_16] at hk
    linarith
  intro I hI
  rw [hFilterEq_4] at hI
  have hNeA : (eval₂ (aeval (R := K) isUnitAux_125).toRingHom hSubtypeEq hLamEqBy_19).coeff I ≠ 0 := by
    rw [← hε, MvPolynomial.algebraMap_apply, ← map_pow, coeff_C_mul]
    refine mul_ne_zero (pow_ne_zero _ ?_) (mem_support_iff.1 hI)
    exact (map_ne_zero_iff _ (algebraMap K (MatCoeffCarrier K (m + 1) ι)).injective).2 hc0
  have hmem := hbound I (mem_support_iff.2 hNeA)
  have hFinsuppEq_4 : Finsupp.weight elimInr_91 I = domDeg p I () := by
    rw [elimInr_92, finsuppEqSum5]
    simp
  rw [hFinsuppEq_4, hN] at hmem
  push_cast at hmem ⊢
  linarith
end Arithmetic.FixedDegree
end
end

/- P.M42678 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
/-- 改写后证明和式恒等式。 -/
private lemma sumEqFinsupp_2 {p : ℕ} {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (I : ProjH fun _ : κ => n) :
    ∑ k, domDeg p I k = Finsupp.weight (fun v : inrE fun _ : κ => n => p ^ v.1.2) I := by
  simp only [domDeg, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [smul_eq_mul, Finset.sum_ite_eq]
/-- 清分母后证明幂恒等式。 -/
private lemma powEqFinsupp_3 {p m : ℕ} [Fact p.Prime] {ζ : Type} (b : ProjH fun _ : ζ => m + 1) :
    idlEqP p 1 b * (p : ℝ) ^ m = (Finsupp.weight (fun v : inrE fun _ : ζ => m + 1 => p ^ v.1.2) b :
            ℕ) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [natBd, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring
/-- 由整数约束推出幂的上界。 -/
private lemma finsuppLeIndex {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : ProjH fun _ : κ => m + 1) :
    2 * Finsupp.weight (fun v : inrE fun _ : κ => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hvAux : v.1.2 < m + 1 := v.2
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  simp only [smul_eq_mul]
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
/-- 改写后证明属于submodAux_17。 -/
private lemma finsuppMembership_3 (hS : UniformlyEncardCond.PrimeCharPCond_2) {p : ℕ} [Fact p.Prime] {m : ℕ}
    {K S ι κ η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {w : η → WittVector p S} {C : ℕ} (v : Matrix ι κ (WittVector p S))
    (hvAux : ∀ l a, OfEquivEquivCond p K (m + 1) w (C : ℕ) (v l a)) (I : ProjH fun _ : κ => m + 1)
    (M : MatCoeffCarrier K (m + 1) (ι × κ)) (hM : ∀ b ∈ M.support, ∀ k, ∑ i, domDeg p b (i, k) = domDeg p I k) :
    ev K _ (fun q => v q.1 q.2) M ∈ submodAux_17 p K (m + 1) w
      (C * ((Finsupp.weight (fun z : inrE fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) /
          (p : ℝ) ^ m)) := by
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  have hdegAux : M ∈ smDep p (fun _ : ι × κ => m + 1) K 1
      ((Finsupp.weight (fun z : inrE fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) := by
    rw [smDep, mem_restrictSupport_iff]
    intro b hb
    have h1 := powEqFinsupp_3 (p := p) (m := m) b
    have h2 : Finsupp.weight (fun z : inrE fun _ : ι × κ => m + 1 => p ^ z.1.2) b =
        Finsupp.weight (fun z : inrE fun _ : κ => m + 1 => p ^ z.1.2) I := by
      rw [← sumEqFinsupp_2, ← sumEqFinsupp_2, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => hM b hb k
    change idlEqP p 1 b ≤ _
    rw [le_div_iff₀ hpmAux, h1, h2]
  have hmem : ev K _ (fun q => v q.1 q.2) M ∈ submodAux_17 p K (m + 1) (fun q : ι × κ => v q.1 q.2)
      ((Finsupp.weight (fun z : inrE fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) :=
    Submodule.mem_map_of_mem hdegAux
  exact (hS p K (m + 1) η S w).2.2.2.2.2.2.2 (ι × κ) _ C _ (fun q => hvAux q.1 q.2) hmem
/-- 用归纳法证明属于submodAux_17。 -/
private lemma powMemMul (hS : UniformlyEncardCond.PrimeCharPCond_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {a : ℝ}
    {z : S} (hz : z ∈ submodAux_17 p K n w a) (r : ℕ) : z ^ r ∈ submodAux_17 p K n w (r * a) := by
  induction r with
  | zero => simpa using (hS p K n η S w).2.1
  | succ r ih =>
    rw [pow_succ]
    have := (hS p K n η S w).2.2.1 _ _ _ _ ih hz
    convert this using 2
    push_cast
    ring
/-- 清分母后证明属于submodAux_17。 -/
private lemma coeffMemAdd_5 (hS : UniformlyEncardCond.PrimeCharPCond_2) {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type}
    [Field K]
    [CharP K p] {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S} (h : OfEquivEquivCond p K (m + 1) w (c : ℕ) a) (r : ℕ) :
    a.coeff 0 ^ (r * p ^ m) ∈ submodAux_17 p K (m + 1) w ((r * c : ℕ) : ℝ) := by
  have h0 := powMemMul hS (h 0 (Nat.succ_pos m)) (r * p ^ m)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  convert h0 using 2
  push_cast
  field_simp
  ring
/-- 分情形证明该结论。 -/
theorem powPosOut_3 : ArithFixedDegreeCond_43 := by
  intro hS hL hId argumentAux_10 p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w hsetAux hu₁
  classical
  obtain ⟨hΓ, hk, -, -, hδ, -, -, hvAux, hu, -, hy⟩ := hsetAux
  have hδ1 : δ ≤ 1 := by rcases hδ with h | h <;> omega
  have hpmAux : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hPow61 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast hpmAux
  have hn2 : 2 ≤ (θ + 1) * p ^ m + 1 := by
    have : 1 * p ^ m ≤ (θ + 1) * p ^ m := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Option ι) κ (WittVector p S), ∀ o a, Y o a = y (o, a) :=
    ⟨fun o a => y (o, a), fun _ _ => rfl⟩
  have hSmulMemEq : v = matrixWittVector_4 p x u₁ e δ * Y := by
    ext l a
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [matrixWittVector_4, Option.elim_none, Option.elim_some, hY, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have key : v l a = x l * y (some l, a) * (u * u₁) + u₁ * (e l : WittVector p S) * x l * y
        (none, a) := by
      have h1 : v l a = u₁ * (u * v l a) := by rw [← mul_assoc, mul_comm u₁ u, hu₁, one_mul]
      rw [h1, hvAux l a]
      ring
    rw [key, hu₁, mul_one]
    rcases hδ with ⟨rfl, -⟩ | ⟨rfl, h0⟩
    · push_cast
      ring
    · rw [h0]
      push_cast
      ring
  obtain ⟨ExpSpanBoundCond, hIndex_5, hIndex_4⟩ := hL p m Γ K (Option ι) κ (by omega)
  have hIndexEqBy : ∀ J' I, ev K _ (fun q => Y q.1 q.2) (ExpSpanBoundCond J' I) ≠ 0 → index p m Γ J' ≤
      index p m Γ I := by
    intro J' I h
    have hNeA : ExpSpanBoundCond J' I ≠ 0 := fun h0 => h (by rw [h0, map_zero])
    obtain ⟨b, hb⟩ : (ExpSpanBoundCond J' I).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
    have := (hIndex_5 J' I b hb).2.2
    omega
  have hMonomDistinct : ∀ J J', (ev K _ (aevalEqWittVector p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff
      J' ≠ 0 →
      index p m Γ J ≤ index p m Γ J' := by
    intro J J' h
    obtain ⟨h1, -⟩ := argumentAux_10 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    exact h1 h
  have hWr : ∀ I : ProjH fun _ : κ => m + 1, index p m Γ I < (θ + 1) * p ^ m →
      ((Finsupp.weight (fun z : inrE fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) : ℝ) / (p : ℝ) ^ m ≤
          θ + 1 := by
    intro I hI
    have := finsuppLeIndex (p := p) hΓ I
    rw [div_le_iff₀ hPow61]
    have hle : Finsupp.weight (fun z : inrE fun _ : κ => m + 1 => p ^ z.1.2) I ≤
        (θ + 1) * p ^ m := by omega
    exact_mod_cast hle
  refine ⟨fun J I => if index p m Γ I < (θ + 1) * p ^ m then
    ∑ J' ∈ (filter3 p m x (matrixWittVector_4 p x u₁ e δ) Q).support,
      (ev K _ (aevalEqWittVector p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' *
        ev K _ (fun q => Y q.1 q.2) (ExpSpanBoundCond J' I) else 0, ?_, ?_, ?_, ?_⟩
  · intro I hI
    rw [hSmulMemEq, (hIndex_4 S Y I).1 ι x _ Q]
    simp only [if_pos hI, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (ExpSpanBoundCond J' I) = 0
    · simp [h2]
    · have hle := hIndexEqBy J' I h2
      rw [hId p m Γ δ ((θ + 1) * p ^ m + 1) K S ι Q e x u₁ J' hΓ (by omega), Finset.sum_mul]
      exact Finset.sum_congr rfl fun J _ => by ring
  · intro J I h
    simp only at h
    split_ifs at h with hI
    · obtain ⟨J', -, hNeA⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hNeA
      exact (hMonomDistinct _ _ h1).trans (hIndexEqBy _ _ h2)
    · exact absurd rfl h
  · intro J I a ha
    simp only
    split_ifs with hI
    swap
    · rw [mul_zero]; exact Submodule.zero_mem _
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (ExpSpanBoundCond J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := hIndexEqBy J' I h2
    obtain ⟨-, hP⟩ := argumentAux_10 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP ((θ + 1) * p ^ m) (by omega)
    have hdivAux : ((((θ + 1) * p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = θ + 1 := by
      push_cast
      field_simp
    rw [hdivAux, show δ * ((θ + 1) * p ^ m) = δ * (θ + 1) * p ^ m by ring] at hP1
    have hMvPolyEqZero_2 := (hS p K (m + 1) η S w).2.2.2.2.2.2.2 Unit (fun _ => u) c _ (fun _ => hu.1) hP1
    obtain ⟨u₁', hRingHomNotMem, hIndex_7⟩ := hu.2
    have hIndex : u₁ = u₁' := by
      calc u₁ = u₁ * (u * u₁') := by rw [hRingHomNotMem, mul_one]
        _ = (u * u₁) * u₁' := by ring
        _ = u₁' := by rw [hu₁, one_mul]
    have hAddEq_150 : OfEquivEquivCond p K (m + 1) w (c : ℕ) u₁ := by rw [hIndex]; exact hIndex_7
    have hb := coeffMemAdd_5 hS hAddEq_150 (δ * (θ + 1))
    have hb0Aux : u.coeff 0 * u₁.coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hu₁, WittVector.one_coeff_zero]
    have hM₁ : (ev K _ (aevalEqWittVector p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' =
        u₁.coeff 0 ^ (δ * (θ + 1) * p ^ m) * (u.coeff 0 ^ (δ * (θ + 1) * p ^ m) *
          (ev K _ (aevalEqWittVector p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J') := by
      rw [← mul_assoc, ← mul_pow, mul_comm (u₁.coeff 0), hb0Aux, one_pow, one_mul]
    have hAddEq_99 := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hb hMvPolyEqZero_2
    rw [← hM₁] at hAddEq_99
    have hFinsuppMembershipEq_2 := finsuppMembership_3 (m := m) (w := w) (C := c) hS Y
      (fun o a => by rw [hY]; exact hy _) I (ExpSpanBoundCond J' I) fun b hb k => (hIndex_5 J' I b hb).2.1 k
    have hua := coeffMemAdd_5 hS hu.1 a
    have hallAux := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hua
      ((hS p K (m + 1) η S w).2.2.1 _ _ _ _ hAddEq_99 hFinsuppMembershipEq_2)
    refine (hS p K (m + 1) η S w).1 ?_ hallAux
    have hW := hWr I hI
    have hX : 2 ≤ c + k + 2 := by omega
    have hnatImpl : a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1) ≤ (c + k + 2) ^ 5 := by
      have hAddEqBy_34 : δ * (θ + 1) ≤ θ + 1 := by
        calc δ * (θ + 1) ≤ 1 * (θ + 1) := Nat.mul_le_mul_right _ hδ1
          _ = θ + 1 := one_mul _
      have h1 : a * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : δ * (θ + 1) * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h3 : c * (θ + 1) ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h4 : 4 ≤ (c + k + 2) ^ 3 :=
        calc 4 ≤ 2 ^ 3 := by norm_num
          _ ≤ (c + k + 2) ^ 3 := Nat.pow_le_pow_left hX 3
      calc a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1)
          ≤ 4 * ((c + k + 2) * (c + k + 2)) := by omega
        _ ≤ (c + k + 2) ^ 3 * ((c + k + 2) * (c + k + 2)) := Nat.mul_le_mul_right _ h4
        _ = (c + k + 2) ^ 5 := by ring
    have hcWImpl : (c : ℝ) * (((Finsupp.weight (fun z : inrE fun _ : κ => m + 1 => p ^ z.1.2) I :
        ℕ) : ℝ) /
        (p : ℝ) ^ m) ≤ (c : ℝ) * (θ + 1) := mul_le_mul_of_nonneg_left hW (by positivity)
    have hPowEq_27 : ((a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1) : ℕ) : ℝ) ≤
        (((c + k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast hnatImpl
    push_cast at hPowEq_27 hcWImpl ⊢
    linarith
  · intro J I hJI
    simp only
    split_ifs with hI
    swap
    · rw [mul_zero]; exact Submodule.zero_mem _
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (ExpSpanBoundCond J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := hIndexEqBy J' I h2
    obtain ⟨-, hP⟩ := argumentAux_10 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP (p ^ m) (by omega)
    have hdivAux : (((p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = 1 := by
      push_cast
      exact div_self (ne_of_gt hPow61)
    rw [hdivAux] at hP1
    set F := Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y with hF
    have hgen := (hS p K (m + 1) _ S F).2.2.2.1
    have huF : OfEquivEquivCond p K (m + 1) F ((1 : ℕ) : ℝ) u := by
      simpa [hF] using hgen (Sum.inl (Sum.inl none))
    have overAux_24 := (hS p K (m + 1) _ S F).2.2.2.2.2.2.2 Unit (fun _ => u) 1 _ (fun _ => huF) hP1
    have hFinsuppMembershipEq := finsuppMembership_3 (m := m) (w := F) (C := 1) hS Y
      (fun o a => by rw [hY]; simpa [hF] using hgen (Sum.inr (o, a))) I (ExpSpanBoundCond J' I)
      fun b hb k => (hIndex_5 J' I b hb).2.1 k
    have hallAux := (hS p K (m + 1) _ S F).2.2.1 _ _ _ _ overAux_24 hFinsuppMembershipEq
    rw [← mul_assoc]
    refine (hS p K (m + 1) _ S F).1 ?_ hallAux
    have hW := hWr I hI
    have hnatImpl : θ + 2 ≤ (k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (k + 2))
    have hPowEq_27 : ((θ + 2 : ℕ) : ℝ) ≤ (((k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast hnatImpl
    push_cast at hPowEq_27 ⊢
    linarith
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
namespace PrimeCharPCond_71
variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
  {w : η → WittVector p S}
/-- 由map_mono推出submodAux_17的上界。 -/
theorem monotoneAux_3 {r r' : ℝ} (h : r ≤ r') : submodAux_17 p K n w r ≤ submodAux_17 p K n w r' :=
  Submodule.map_mono fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 改写后证明属于submodAux_17。 -/
theorem submodZeroMemMem : (1 : S) ∈ submodAux_17 p K n w 0 := by
  have h := powDep (Submodule.zero_mem (smDep p (fun _ : η => n) K 1 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  exact ⟨1, h, map_one (ev K _ w)⟩
/-- 由定义得属于submodAux_17。 -/
theorem mulMemAdd {r r' : ℝ} {y z : S} (hy : y ∈ submodAux_17 p K n w r)
    (hz : z ∈ submodAux_17 p K n w r') :
    y * z ∈ submodAux_17 p K n w (r + r') := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, mulDep hQ hR, map_mul (ev K _ w) Q R⟩
variable (p K n w)
/-- 逐点定义submodMvPoly_13。 -/
def submodMvPoly_13 (σ : Type) (r : ℝ) : Submodule K (MvPolynomial σ S) :=
  { carrier := {g | ∀ I, g.coeff I ∈ submodAux_17 p K n w r}
  , add_mem' := fun hg hh I => by
      simpa [AddMonoidAlgebra.coeff_add] using Submodule.add_mem _ (hg I) (hh I)
    zero_mem' := fun I => by simp [AddMonoidAlgebra.coeff_zero]
    smul_mem' := fun a g hg I => by rw [coeff_smul]; exact Submodule.smul_mem _ a (hg I) }
variable {p K n w} {σ : Type}
/-- 由hg推出submodMvPoly_13的上界。 -/
theorem monotoneLe_3 {r r' : ℝ} (h : r ≤ r') : submodMvPoly_13 p K n w σ r ≤ submodMvPoly_13 p K n w σ r' :=
  fun _ hg I => monotoneAux_3 h (hg I)
/-- 改写后证明属于submodMvPoly_13。 -/
theorem mvPolyMembership_50 : (1 : MvPolynomial σ S) ∈ submodMvPoly_13 p K n w σ 0 := fun I => by
  classical
  rw [coeff_one]
  split_ifs
  · exact submodZeroMemMem
  · exact Submodule.zero_mem _
omit [Fact p.Prime] in
/-- 改写后证明属于submodMvPoly_13。 -/
theorem mvPolyMembership_37 {r : ℝ} {s : S} (hs : s ∈ submodAux_17 p K n w r) :
    (C s : MvPolynomial σ S) ∈ submodMvPoly_13 p K n w σ r :=
  fun I => by
    classical
    rw [coeff_C]
    split_ifs
    · exact hs
    · exact Submodule.zero_mem _
/-- 改写后证明属于submodMvPoly_13。 -/
theorem mvPolyMembership_38 (v : σ) : (X v : MvPolynomial σ S) ∈ submodMvPoly_13 p K n w σ 0 := fun I => by
  classical
  rw [coeff_X]
  split_ifs
  · exact submodZeroMemMem
  · exact Submodule.zero_mem _
/-- 改写后证明属于submodMvPoly_13。 -/
theorem mulMemAdd_21 {r r' : ℝ} {g h : MvPolynomial σ S} (hg : g ∈ submodMvPoly_13 p K n w σ r)
    (hh : h ∈ submodMvPoly_13 p K n w σ r') : g * h ∈ submodMvPoly_13 p K n w σ (r + r') := fun I => by
  classical
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => mulMemAdd (hg x.1) (hh x.2)
/-- 用归纳法证明属于submodMvPoly_13。 -/
theorem powMemMul_10 {r : ℝ} {g : MvPolynomial σ S} (hg : g ∈ submodMvPoly_13 p K n w σ r) (k : ℕ) :
    g ^ k ∈ submodMvPoly_13 p K n w σ (k * r) := by
  induction k with
  | zero => simpa using mvPolyMembership_50
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mulMemAdd_21 ih hg
/-- 用归纳法证明属于submodMvPoly_13。 -/
theorem prodMemSum_6 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ S) (r : ι → ℝ)
    (hg : ∀ i ∈ s, g i ∈ submodMvPoly_13 p K n w σ (r i)) : ∏ i ∈ s,
        g i ∈ submodMvPoly_13 p K n w σ (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolyMembership_50
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulMemAdd_21 (hg i (Finset.mem_insert_self i s))
      (ih fun i' hi' => hg i' (Finset.mem_insert_of_mem hi'))
/-- 整理多项式得属于submodMvPoly_13。 -/
theorem aevalMemMul {τ : Type} (F : MvPolynomial τ ℤ) (f : τ → MvPolynomial σ S)
    (wt : τ → ℕ) {D : ℕ}
    (t : ℝ) (hF : IsWeightedHomogeneous wt F D)
    (hf : ∀ v ∈ F.vars, f v ∈ submodMvPoly_13 p K n w σ (wt v * t)) :
    aeval f F ∈ submodMvPoly_13 p K n w σ (D * t) := by
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem ?_ _
  have hprodA := prodMemSum_6 a.support (fun i => f i ^ a i) (fun i => a i * (wt i * t))
    fun i hi => powMemMul_10 (hf i ((mem_vars_iff_mem_support i).2 ⟨a, ha, hi⟩)) (a i)
  refine monotoneLe_3 (le_of_eq ?_) hprodA
  rw [← hF (mem_support_iff.mp ha), Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_eq_mul, Nat.cast_mul]
  ring
variable (p K n w σ)
/-- 要求属于submodMvPoly_13。 -/
def CoeffH (N c : ℕ) (t : ℝ) (A : WittVector p (MvPolynomial σ S)) : Prop :=
  ∀ j < N, A.coeff j ∈ submodMvPoly_13 p K n w σ ((c * p ^ j : ℕ) * t)
variable {p K n w σ}
/-- 改写后证明CoeffH。 -/
theorem CoeffH.add {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)}
    (hA : CoeffH p K n w σ N c t A)
    (hB : CoeffH p K n w σ N c t B) : CoeffH p K n w σ N c t (A + B) := fun j hj => by
  rw [WittVector.add_coeff]
  refine aevalMemMul _ _ _ t (Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.isWeightedHomogWittVector_2 p c j) ?_
  rintro ⟨b, i⟩ hvAux
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1
      (Finset.mem_product.1 (WittVector.wittAdd_vars p j hvAux)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.arithmeticAllDegreesForm_10] using hA i hi
  · simpa [Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.arithmeticAllDegreesForm_10] using hB i hi
/-- 改写后证明CoeffH。 -/
theorem CoeffH.mul {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)}
    (hA : CoeffH p K n w σ N c t A)
    (hB : CoeffH p K n w σ N 0 t B) : CoeffH p K n w σ N c t (A * B) := fun j hj => by
  rw [WittVector.mul_coeff]
  have h := Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.isWeightedHomogWittVector p c 0 j
  rw [add_zero] at h
  refine aevalMemMul _ _ _ t h ?_
  rintro ⟨b, i⟩ hvAux
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1
      (Finset.mem_product.1 (WittVector.wittMul_vars p j hvAux)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.arithmeticAllDegreesForm_10] using hA i hi
  · simpa [Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.arithmeticAllDegreesForm_10] using hB i hi
/-- 用归纳法证明CoeffH。 -/
theorem CoeffH.mprA {N c : ℕ} {t : ℝ} {ι : Type} (s : Finset ι)
    (A : ι → WittVector p (MvPolynomial σ S))
    (hA : ∀ i ∈ s, CoeffH p K n w σ N c t (A i)) : CoeffH p K n w σ N c t (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j _
    rw [Finset.sum_empty, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hA i (Finset.mem_insert_self i s)).add
        (ih fun i' hi' => hA i' (Finset.mem_insert_of_mem hi'))
end PrimeCharPCond_71
open PrimeCharPCond_71 in
/-- 整理多项式得PrimeCharPCond_71。 -/
theorem wittVectorCoeffCond : PrimeCharPCond_71 := by
  intro p _ m c d K S ι κ η _ _ _ _ _ x ν w Q I hQ hx hν
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = p / p ^ (m + 1) := ⟨_, rfl⟩
  have hmapAux : ∀ (a : WittVector p S) (c' : ℕ), OfEquivEquivCond p K (m + 1) w c' a →
      CoeffH p K (m + 1) w (inrE fun _ : κ => m + 1) (m + 1) c' t (WittVector.map C a) := by
    intro a c' ha j hj
    have e : ((c' * p ^ j : ℕ) : ℝ) * t = c' * p ^ (j + 1) / p ^ (m + 1) := by
      rw [ht]; push_cast; ring
    rw [WittVector.map_coeff, e]
    exact mvPolyMembership_37 (ha j hj)
  have huni : ∀ k, CoeffH p K (m + 1) w (inrE fun _ : κ => m + 1) (m + 1) 0 t
      (aevalId p (fun _ : κ => m + 1) S k) := by
    intro k j hj
    simp only [aevalId, WittVector.coeff_mk, hj, ↓reduceDIte]
    simpa using mvPolyMembership_38 (p := p) (K := K) (n := m + 1) (w := w) _
  have hX : ∀ l, CoeffH p K (m + 1) w (inrE fun _ : κ => m + 1) (m + 1) c t
      (WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * aevalId p (fun _ : κ => m + 1) S k) :=
          fun l =>
    (hmapAux _ _ (hx l)).add (CoeffH.mprA _ _ fun k _ => (hmapAux _ _ (hν l k)).mul (huni k))
  suffices h : filter3 p m x ν Q ∈ submodMvPoly_13 p K (m + 1) w (inrE fun _ : κ => m + 1)
      ((c * d : ℕ) : ℝ) from h I
  unfold filter3 ev
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have hprodA := prodMemSum_6 a.support _ (fun v => a v * ((c * p ^ v.1.2 : ℕ) * t))
    fun v _ => powMemMul_10 (hX v.1.1 v.1.2 v.2) (a v)
  refine monotoneLe_3 ?_ hprodA
  have hdegAux := depIffSupp.1 hQ a ha
  calc ∑ v ∈ a.support, (a v : ℝ) * ((c * p ^ v.1.2 : ℕ) * t) = c * idlEqP p 1 a := by
        rw [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ht]
        simp only [natBd, Pi.one_apply, Nat.cast_mul, Nat.cast_pow]
        ring
    _ ≤ c * d := mul_le_mul_of_nonneg_left hdegAux (Nat.cast_nonneg c)
    _ = ((c * d : ℕ) : ℝ) := by push_cast; ring
end Arithmetic.FixedDegree
end
end

/- P.M28009 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
namespace PrimeCharPCond_43
section initAux_5
variable {p : ℕ} [hp : Fact p.Prime] {B : Type} [CommRing B]
omit hp in
/-- 化简后证明系数恒等式。 -/
theorem wittVectorEqCoeff_7 (x : WittVector p B) (n i : ℕ) :
    (WittVector.init n x).coeff i = if i < n then x.coeff i else 0 := by
  simp [WittVector.init, WittVector.select, WittVector.coeff_mk]
/-- 逐点定义wittVector_37。 -/
def wittVector_37 (n : ℕ) (x : WittVector p B) : WittVector p B :=
  WittVector.mk p fun i => x.coeff (i + n)
/-- 用外延性验证幂恒等式。 -/
theorem xEqWittVector (x : WittVector p B) (n : ℕ) :
    x = WittVector.init n x + WittVector.verschiebung^[n] (wittVector_37 n x) := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · rw [wittVectorEqCoeff_7]
    split_ifs with h
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ h, add_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + n := ⟨i - n, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, zero_add, wittVector_37, WittVector.coeff_mk]
  · intro k
    rw [wittVectorEqCoeff_7]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl
/-- 用归纳法证明系数恒等式。 -/
theorem wittVectorEqCoeff_11 [CharP B p] (t : B) (g : WittVector p B) (n : ℕ) :
    (WittVector.teichmuller p t * g).coeff n = t ^ p ^ n * g.coeff n := by
  induction n generalizing t g with
  | zero => simp [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  | succ n ih =>
    have hg := xEqWittVector g 1
    have h1 : WittVector.init 1 g = WittVector.teichmuller p (g.coeff 0) := by
      ext i
      rw [wittVectorEqCoeff_7]
      rcases i with _ | i
      · simp [WittVector.teichmuller_coeff_zero]
      · simp only [show ¬ (i + 1 < 1) by omega, ↓reduceIte]
        rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega)]
    have hF : WittVector.frobenius (WittVector.teichmuller p t) =
        WittVector.teichmuller p (t ^ p) := by
      ext i
      rw [WittVector.coeff_frobenius_charP]
      rcases i with _ | i
      · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
      · rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega),
          WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega), zero_pow hp.out.ne_zero]
    have key : WittVector.teichmuller p t * g = WittVector.teichmuller p (t * g.coeff 0) +
        WittVector.verschiebung (WittVector.teichmuller p (t ^ p) * wittVector_37 1 g) := by
      conv_lhs => rw [hg, h1]
      rw [mul_add, ← map_mul, Function.iterate_one, mul_comm (WittVector.teichmuller p t),
        ← WittVector.verschiebung_mul_frobenius, hF, mul_comm (wittVector_37 1 g)]
    rw [key, WittVector.coeff_add_of_disjoint, WittVector.teichmuller_coeff_pos p _ (n + 1)
      (by omega), zero_add, WittVector.verschiebung_coeff_succ, ih, wittVector_37,
      WittVector.coeff_mk, ← pow_mul, ← pow_succ']
    intro k
    rcases k with _ | k
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos p _ (k + 1) (by omega))
/-- 改写后证明系数恒等式。 -/
theorem wittVectorEqCoeff_15 {x y : WittVector p B} {n j : ℕ} (hj : j < n) :
    (WittVector.init n x + y).coeff j = (x + y).coeff j := by
  have h := congrArg (fun z => WittVector.coeff z j) (WittVector.init_add (WittVector.init n x) y n)
  have h' := congrArg (fun z => WittVector.coeff z j) (WittVector.init_add x y n)
  simp only [wittVectorEqCoeff_7, hj, ↓reduceIte, WittVector.init_init] at h h'
  rw [h, h']
/-- 用外延性验证属于WittVector.map。 -/
theorem powerSeriesIff_2 {G : Subring B} {x : WittVector p B} :
    x ∈ (WittVector.map (p := p) G.subtype).range ↔ ∀ j, x.coeff j ∈ G := by
  constructor
  · rintro ⟨y, rfl⟩ j
    rw [WittVector.map_coeff]
    exact (y.coeff j).2
  · intro h
    exact ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, by ext j; simp [WittVector.map_coeff]⟩
end initAux_5
section ModelRedGradeData
variable {σ B : Type} [CommRing B]
/-- 逐点定义toAffinePoint_24。 -/
def toAffinePoint_24 (u : σ → B) : MvPolynomial σ B →+* MvPolynomial σ B :=
  eval₂Hom C fun v => C (u v) * X v
/-- 改写后证明toAffinePoint_24恒等式。 -/
theorem mvPolyEq_174 (u : σ → B) (I : σ →₀ ℕ) (b : B) :
    toAffinePoint_24 u (monomial I b) = monomial I ((I.prod fun v e => u v ^ e) * b) := by
  rw [toAffinePoint_24, coe_eval₂Hom, eval₂_monomial]
  simp only [mul_pow, Finsupp.prod_mul, ← map_pow, ← map_finsuppProd]
  rw [monomial_eq, ← mul_assoc, ← map_mul, mul_comm b]
/-- 用归纳法证明系数恒等式。 -/
theorem coeffEqProd (u : σ → B) (g : MvPolynomial σ B) (I : σ →₀ ℕ) :
    (toAffinePoint_24 u g).coeff I = (I.prod fun v e => u v ^ e) * g.coeff I := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial J b =>
    rw [mvPolyEq_174, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add g h hg hh => simp [hg, hh, mul_add]
/-- 化简后证明幂恒等式。 -/
theorem prodEqFinsupp {α M : Type} [CommMonoid M] (I : α →₀ ℕ) (w : α → ℕ) (a : M) :
    (I.prod fun v e => (a ^ w v) ^ e) = a ^ Finsupp.weight w I := by
  simp only [← pow_mul, Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply,
    Finsupp.sum, smul_eq_mul, mul_comm]
end ModelRedGradeData
section Filtration
variable {R : Type} [CommRing R]
/-- 由carrier构造addSubgroupLaurentPoly。 -/
def addSubgroupLaurentPoly (R : Type) [CommRing R] (D : ℤ) : AddSubgroup (LaurentPolynomial R) :=
  { carrier := {x | ∀ n, D < n → x.coeff n = 0}
  , add_mem' {x y} hx hy n hn := by
      have h1 : x.coeff n = 0 := hx n hn
      have h2 : y.coeff n = 0 := hy n hn
      simp [AddMonoidAlgebra.coeff_add, h1, h2]
    zero_mem' n _ := by simp
    neg_mem' {x} hx n hn := by
      have h1 : x.coeff n = 0 := hx n hn
      simp [AddMonoidAlgebra.coeff_neg, h1] }
/-- 用反证法证明属于给定集合。 -/
theorem mulMemAdd_9 {D E : ℤ} {x y : LaurentPolynomial R} (hx : x ∈ addSubgroupLaurentPoly R D)
    (hy : y ∈ addSubgroupLaurentPoly R E) : x * y ∈ addSubgroupLaurentPoly R (D + E) := by
  classical
  intro n hn
  by_contra h
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1
    (AddMonoidAlgebra.support_coeff_mul_subset x y (Finsupp.mem_support_iff.2 h))
  have ha' : a ≤ D := not_lt.1 fun h' => Finsupp.mem_support_iff.1 ha (hx a h')
  have hb' : b ≤ E := not_lt.1 fun h' => Finsupp.mem_support_iff.1 hb (hy b h')
  omega
/-- 由hx推出大小关系。 -/
theorem ltOfLeOfLtLe {D E : ℤ} (h : D ≤ E) : addSubgroupLaurentPoly R D ≤ addSubgroupLaurentPoly R E :=
  fun _ hx n hn => hx n (lt_of_le_of_lt h hn)
/-- 由整数约束推出属于给定集合。 -/
theorem laurentPolyMembership_2 (r : R) : LaurentPolynomial.C r ∈ addSubgroupLaurentPoly R 0 := by
  intro n hn
  rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_of_ne (by omega)]
/-- 由整数约束推出属于给定集合。 -/
theorem laurentPolyMembership (n : ℤ) : (LaurentPolynomial.T n : LaurentPolynomial R) ∈
    addSubgroupLaurentPoly R n := by
  intro j hj
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (by omega)]
/-- 由carrier构造addSubgroupMvPoly_3。 -/
def addSubgroupMvPoly_3 {σ B : Type} [CommRing B] (F : AddSubgroup B) :
    AddSubgroup (MvPolynomial σ B) :=
  { carrier := {g | ∀ I, g.coeff I ∈ F}
  , add_mem' hg hh I := by simpa using F.add_mem (hg I) (hh I)
    zero_mem' I := by simp
    neg_mem' hg I := by simpa using F.neg_mem (hg I) }
variable {σ B : Type} [CommRing B]
/-- 改写后证明属于addSubgroupMvPoly_3。 -/
theorem mulMembership_11 {F₁ F₂ F₃ : AddSubgroup B}
    (hF : ∀ x ∈ F₁, ∀ y ∈ F₂, x * y ∈ F₃) {g h : MvPolynomial σ B} (hg : g ∈ addSubgroupMvPoly_3 F₁)
    (hh : h ∈ addSubgroupMvPoly_3 F₂) : g * h ∈ addSubgroupMvPoly_3 F₃ := fun I => by
  classical
  rw [coeff_mul]
  exact sum_mem fun q _ => hF _ (hg _) _ (hh _)
/-- 由hg推出addSubgroupMvPoly_3的上界。 -/
theorem addSubgroupBound_2 {F₁ F₂ : AddSubgroup B} (h : F₁ ≤ F₂) :
    (addSubgroupMvPoly_3 F₁ : AddSubgroup (MvPolynomial σ B)) ≤ addSubgroupMvPoly_3 F₂ :=
  fun _ hg I => h (hg I)
/-- 改写后证明属于addSubgroupMvPoly_3。 -/
theorem mvPolyMembership_14 {F : AddSubgroup B} {b : B} (hb : b ∈ F) :
    (C b : MvPolynomial σ B) ∈ addSubgroupMvPoly_3 F := fun I => by
  classical
  rw [coeff_C]
  split_ifs
  · exact hb
  · exact F.zero_mem
/-- 改写后证明属于addSubgroupMvPoly_3。 -/
theorem mvPolyMembership_17 {F : AddSubgroup B} (h1 : (1 : B) ∈ F) (v : σ) :
    (X v : MvPolynomial σ B) ∈ addSubgroupMvPoly_3 F := fun I => by
  classical
  rw [coeff_X]
  split_ifs
  · exact h1
  · exact F.zero_mem
end Filtration
section Evaluation
variable {p : ℕ} [Fact p.Prime]
/-- 用外延性验证ev恒等式。 -/
theorem sfE {K A B ι : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] {dep : ι → ℕ} (φ : A →+* B) (hφ : ∀ r, φ (algebraMap K A r) = algebraMap K B r)
    (z : Pt p ι A) (Q : psIdl K dep) : φ (ev K dep z Q) = ev K dep (Pt.map φ z) Q := by
  simp only [ev, aeval_def, eval₂_comp_left]
  have h : φ.comp (algebraMap K A) = algebraMap K B := RingHom.ext hφ
  rw [h]
  congr 1
omit [Fact p.Prime] in
/-- 逐点验证ev恒等式。 -/
theorem evalId5L {K S ι : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
    {z z' : Pt p ι S} (h : ∀ l j, j < n + 1 → (z l).coeff j = (z' l).coeff j)
    (Q : psIdl K fun _ : ι => n + 1) : ev K _ z Q = ev K _ z' Q := by
  simp only [ev]
  congr 2
  funext v
  exact h _ _ v.2
/-- 取elimInr_51为⟨(l, j), h⟩。 -/
def elimInr_51 {ι : Type} (n : ℕ) (l : ι) (j : ℕ) (h : j < n + 1) :
    inrE fun _ : ι => n + 1 :=
  ⟨(l, j), h⟩
/-- 由定义得elimInr_51恒等式。 -/
@[simp] theorem elimInrEqL {ι : Type} (n : ℕ) (l : ι) (j : ℕ) (h : j < n + 1) :
    (elimInr_51 n l j h).1.1 = l := rfl
/-- 由定义得elimInr_51恒等式。 -/
@[simp] theorem elimInrEqJ {ι : Type} (n : ℕ) (l : ι) (j : ℕ) (h : j < n + 1) :
    (elimInr_51 n l j h).1.2 = j := rfl
omit [Fact p.Prime] in
/-- 改写后证明系数恒等式。 -/
theorem aevalIdEqZero {K ι : Type} [CommRing K] (n : ℕ) (l : ι) (j : ℕ) :
    (aevalId p (fun _ : ι => n + 1) K l).coeff j =
      if h : j < n + 1 then X (elimInr_51 n l j h) else 0 := by
  unfold aevalId
  rw [WittVector.coeff_mk]
  rfl
/-- 用外延性验证WittVector.map恒等式。 -/
theorem wittVectorEq_41 {A B D : Type} [CommRing A] [CommRing B] [CommRing D] (f : B →+* D)
    (g : A →+* B) (w : WittVector p A) :
    WittVector.map f (WittVector.map g w) = WittVector.map (f.comp g) w := by
  ext j
  simp [WittVector.map_coeff]
end Evaluation
end PrimeCharPCond_43
end Arithmetic.FixedDegree
end
end

/- P.M04107 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open Matrix Arithmetic.One
open Arithmetic.V.EffectiveForm (BddDegA QuotOfSize boundedDegree_2)
section
variable {L ι : Type} [Field L] {n : ℕ}
/-- 用归纳法证明和式的上界。 -/
private theorem sumLeCard_4 {α : Type} {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    (s : Finset α) (f : α → L)
    {X : ℝ} (hX : 0 ≤ X) (h : ∀ a ∈ s, w (f a) ≤ X) : w (∑ a ∈ s, f a) ≤ X := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hX
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hw _ _).trans (max_le (h a (Finset.mem_insert_self a s))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))
/-- 改写后证明A.det的上界。 -/
private theorem detBound_4 (w : AbsoluteValue L ℝ) {m : ℕ} (A : Matrix (Fin m) (Fin m) L)
    (hA : ∀ a b, w (A a b) ≤ 1) : w A.det ≤ m.factorial ∧ (IsNonarchimedean w → w A.det ≤ 1) := by
  have term : ∀ σ : Equiv.Perm (Fin m), w (((Equiv.Perm.sign σ : ℤ) : L) * ∏ i, A (σ i) i) ≤ 1 :=
      fun σ => by
    have hs : w ((Equiv.Perm.sign σ : ℤ) : L) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [map_mul, hs, one_mul, map_prod]
    exact Finset.prod_le_one₀ (fun i _ => w.nonneg _) fun i _ => hA _ _
  rw [det_apply']
  refine ⟨(w.sum_le _ _).trans ?_, fun hw => sumLeCard_4 hw _ _ zero_le_one fun σ _ => term σ⟩
  refine (Finset.sum_le_card_nsmul _ _ 1 fun σ _ => term σ).trans ?_
  simp [Fintype.card_perm]
/-- 用外延性验证所需的P存在。 -/
private theorem boundedDegreeEqSubmatrix (M : Matrix ι (Fin n) L) {m : ℕ} (hm : m ≤ n) (r : Fin m → ι)
    (f : Fin m → Fin n) :
    ∃ P : MvPolynomial (ι × Fin n) ℤ, BddDegA ((n + 1) ^ 2) P ∧
      MvPolynomial.aeval (fun q : ι × Fin n => M q.1 q.2) P = (M.submatrix r f).det := by
  classical
  let A : Matrix (Fin m) (Fin m) (MvPolynomial (ι × Fin n) ℤ) :=
      Matrix.of fun a b => MvPolynomial.X (r a, f b)
  obtain ⟨-, -, hX, -, -, -, -, -, -, -, -, -, -, hdetAux, -, -, -⟩ :=
    boundedDegree_2 (ι × Fin n) (Fin m) 1 0 0 0
  obtain ⟨mono, -⟩ := boundedDegree_2 (ι × Fin n) (Fin m) (m * (1 + m)) ((n + 1) ^ 2) A.det 0
  refine ⟨A.det, mono ?_ (by simpa using hdetAux A fun a b => hX _), ?_⟩
  · have := Nat.mul_le_mul hm (Nat.add_le_add_left hm 1)
    nlinarith
  · rw [AlgHom.map_det]
    congr 1
    ext a b
    simp [A]
/-- 由j.is_le推出所需的P存在。 -/
private theorem boundedDegreeEqLead (M : Matrix ι (Fin n) L) (r : Fin n → ι) (j : Fin (n + 1)) :
    ∃ P : MvPolynomial (ι × Fin n) ℤ, BddDegA ((n + 1) ^ 2) P ∧
      MvPolynomial.aeval (fun q : ι × Fin n => M q.1 q.2) P = lead M r j :=
  boundedDegreeEqSubmatrix M j.is_le _ _
/-- 逐点验证所需的Y存在。 -/
private theorem evalEqEval (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (h : ∀ i, lead M τ i ≠ 0) :
    ∃ (Y : Matrix ι (Fin n) L) (B : Matrix (Fin n) (Fin n) L), M = Y * B ∧
        (∀ i k, k < i → B i k = 0) ∧
      (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
      (∀ l i, Y l i * lead M τ i.succ = adjugateEqPerm M τ i l) ∧ ∀ a i, a < i → Y (τ a) i = 0 := by
  classical
  choose c h₁ h₂ h₃ using fun i : Fin n => sumEq_31 M τ i (h i.castSucc)
  let C : Matrix (Fin n) (Fin n) L := fun j i => c i j
  let d : Fin n → L := fun i => lead M τ i.succ / lead M τ i.castSucc
  have hd : ∀ i, d i ≠ 0 := fun i => div_ne_zero (h _) (h _)
  have hC : C.IsUpperTriangular := fun i j hji => h₂ j i hji
  have hDetDistinct_2 : IsUnit C.det := by
    rw [det_of_isUpperTriangular hC, Finset.prod_eq_one fun i _ => h₁ i]
    exact isUnit_one
  have _inst : Invertible C := C.invertibleOfIsUnitDet hDetDistinct_2
  have indepAux_40 : C⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hC
  have diag : ∀ i, C⁻¹ i i = 1 := fun i => by
    have e := congrFun (congrFun (C.nonsing_inv_mul hDetDistinct_2) i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), Matrix.one_apply_eq] at e
    · simpa [C, h₁] using e
    · rcases lt_or_gt_of_ne hj with hj | hj
      · rw [indepAux_40 hj, zero_mul]
      · rw [show C j i = 0 from hC hj, mul_zero]
  refine ⟨M * C * diagonal fun i => (d i)⁻¹, diagonal d * C⁻¹, ?_, fun i k hki => ?_, fun i => ?_,
    fun l i => ?_, fun a i hai => ?_⟩
  · rw [Matrix.mul_assoc (M * C), ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal,
      show (fun i => (d i)⁻¹ * d i) = fun _ => (1 : L) from funext fun i => inv_mul_cancel₀ (hd i),
          diagonal_one,
      Matrix.one_mul, mul_nonsing_inv_cancel_right _ _ hDetDistinct_2]
  · rw [diagonal_mul, indepAux_40 hki, mul_zero]
  · rw [diagonal_mul, diag, mul_one]
    exact div_mul_cancel₀ _ (h _)
  · rw [mul_diagonal, Matrix.mul_apply, evalEq_15 M τ i (h₁ i) (h₂ i) (h₃ i) l]
    simp only [C, d]
    field_simp
    rw [mul_right_comm, mul_div_cancel_right₀ _ (h _)]
  · rw [mul_diagonal, Matrix.mul_apply]
    simp only [C]
    rw [h₃ i a hai, zero_mul]
/-- 用外延性验证M.submatrix恒等式。 -/
private theorem submatrixEq_20 {M Y : Matrix ι (Fin n) L} {B : Matrix (Fin n) (Fin n) L}
    (hM : M = Y * B) {m : ℕ}
    (hm : m ≤ n) (r : Fin m → ι) (f : Fin m → Fin n)
    (h : ∀ a b (p : Fin n), m ≤ p → Y (r a) p * B p (f b) = 0) :
    M.submatrix r f = Y.submatrix r (Fin.castLE hm) * B.submatrix (Fin.castLE hm) f := by
  ext a b
  rw [hM, submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  exact (castLEEqSum hm _ fun p hp => h a b p hp).symm
/-- 改写后证明Y.submatrix为一。 -/
private theorem submatrixEqOne {Y : Matrix ι (Fin n) L} {τ : Fin n → ι} (hHahnSeriesEq : ∀ i, Y (τ i) i = 1)
    (hY0Aux : ∀ a i, a < i → Y (τ a) i = 0) {m : ℕ} (hm : m ≤ n) :
    (Y.submatrix (τ ∘ Fin.castLE hm) (Fin.castLE hm)).det = 1 := by
  rw [det_of_isLowerTriangular _ fun a b hab => ?_]
  · exact Finset.prod_eq_one fun a _ => hHahnSeriesEq _
  · exact hY0Aux _ _ (Fin.lt_def.2 (by simpa using hab))
/-- 由整数约束推出lead恒等式。 -/
private theorem leadEqSubmatrix {M Y : Matrix ι (Fin n) L} {B : Matrix (Fin n) (Fin n) L} (hM : M = Y * B)
    (hB : ∀ i k, k < i → B i k = 0) (r : Fin n → ι) (j : Fin (n + 1)) :
    lead M r j = (Y.submatrix (r ∘ Fin.castLE j.is_le) (Fin.castLE j.is_le)).det *
      ∏ b : Fin j, B (Fin.castLE j.is_le b) (Fin.castLE j.is_le b) := by
  rw [lead, submatrixEq_20 hM j.is_le _ _ fun a b p hp =>
      mul_eq_zero_of_right _ (hB p _ (Fin.lt_def.2 (by simp only [Fin.val_castLE]; omega))),
    det_mul, det_of_isUpperTriangular (M := B.submatrix _ _) fun a b hab =>
      hB _ _ (Fin.lt_def.2 (by simpa using hab))]
  rfl
/-- 由整数约束推出乘积恒等式。 -/
private theorem leadEqSubmatrix_3 {M Y : Matrix ι (Fin n) L} {B : Matrix (Fin n) (Fin n) L}
    {τ : Fin n → ι}
    (hM : M = Y * B) (hB : ∀ i k, k < i → B i k = 0) (hHahnSeriesEq : ∀ i, Y (τ i) i = 1)
    (hY0Aux : ∀ a i, a < i → Y (τ a) i = 0) (i k : Fin n) :
    lead M τ i.castSucc * B i k =
      (M.submatrix (τ ∘ Fin.castLE i.2) (Function.update (Fin.castLE i.2) (Fin.last i) k)).det := by
  classical
  rw [submatrixEq_20 hM i.2 (τ ∘ Fin.castLE i.2)
      (Function.update (Fin.castLE i.2) (Fin.last i) k) fun a b p hp =>
      mul_eq_zero_of_left (hY0Aux _ _ (Fin.lt_def.2 (by simp only [Fin.val_castLE]; omega))) _,
    det_mul, submatrixEqOne hHahnSeriesEq hY0Aux, one_mul, det_of_isUpperTriangular fun a b hab => ?_,
        Fin.prod_univ_castSucc,
    leadEqSubmatrix hM hB, submatrixEqOne hHahnSeriesEq hY0Aux, one_mul]
  · simp only [submatrix_apply, Function.update_of_ne (Fin.castSucc_lt_last _).ne,
        Function.update_self]
    rfl
  · have hb : b ≠ Fin.last i := (lt_of_lt_of_le hab (Fin.le_last a)).ne
    simp only [submatrix_apply, Function.update_of_ne hb]
    exact hB _ _ (Fin.lt_def.2 (by simpa using hab))
/-- 用外延性验证属于Finset.univ.filter。 -/
private theorem univEqPow (a : Fin n) :
    ∑ j ∈ Finset.univ.filter (· < a), (2 : ℝ) ^ (j : ℕ) = 2 ^ (a : ℕ) - 1 := by
  have ha := a.2
  rw [Finset.sum_filter]
  simp only [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < (a : ℕ) then (2 : ℝ) ^ j else 0),
      ← Finset.sum_filter,
    show (Finset.range n).filter (· < (a : ℕ)) = Finset.range a by ext j; simp; omega,
    geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  norm_num
/-- 用归纳法证明幂的上界。 -/
private theorem isNonarchimedeanAux_2 {M Y : Matrix ι (Fin n) L} {B : Matrix (Fin n) (Fin n) L} {τ : Fin n → ι}
    (hM : M = Y * B)
    (hHahnSeriesEq : ∀ i, Y (τ i) i = 1) (hY0Aux : ∀ a i, a < i → Y (τ a) i = 0) {w : AbsoluteValue L ℝ}
    (hY : ∀ l i, w (Y l i) ≤ 1) (k : Fin n) {X : ℝ} (hX : ∀ l, w (M l k) ≤ X) (a : Fin n) :
    w (B a k) ≤ 2 ^ (a : ℕ) * X ∧ (IsNonarchimedean w → w (B a k) ≤ X) := by
  classical
  induction a using WellFoundedLT.induction with
  | _ a ih =>
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ X := (w.nonneg _).trans (hX (τ a))
  have single : ∑ j ∈ Finset.univ.filter (fun j => ¬ j < a), Y (τ a) j * B j k = B a k := by
    rw [Finset.sum_eq_single_of_mem a (by simp) fun j hj hjaImpl => ?_, hHahnSeriesEq, one_mul]
    rw [hY0Aux _ _ (lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) (Ne.symm hjaImpl)), zero_mul]
  have key : B a k = M (τ a) k + -∑ j ∈ Finset.univ.filter (· < a), Y (τ a) j * B j k := by
    rw [hM, Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < a), single]
    ring
  have htermA : ∀ j ∈ Finset.univ.filter (· < a), w (Y (τ a) j * B j k) ≤ 2 ^ (j : ℕ) * X ∧
      (IsNonarchimedean w → w (Y (τ a) j * B j k) ≤ X) := fun j hj => by
    have hj := ih j (Finset.mem_filter.1 hj).2
    rw [map_mul]
    exact ⟨(mul_le_of_le_one_left (w.nonneg _) (hY _ _)).trans hj.1,
      fun hw => (mul_le_of_le_one_left (w.nonneg _) (hY _ _)).trans (hj.2 hw)⟩
  rw [key]
  refine ⟨(w.add_le _ _).trans ?_, fun hw => (hw _ _).trans (max_le (hX _) ?_)⟩
  · rw [w.map_neg]
    have hs := (w.sum_le _ _).trans (Finset.sum_le_sum fun j hj => (htermA j hj).1)
    rw [← Finset.sum_mul, univEqPow] at hs
    linarith [hX (τ a)]
  · rw [w.map_neg]
    exact sumLeCard_4 hw _ _ xNeZeroIsHomogeneousXNotMem fun j hj => (htermA j hj).2 hw
end
/-- 改写后证明MatrixLeadCond。 -/
theorem instDirectSumDecomposition : MatrixLeadCond := by
  intro L ι _ n M τ h
  obtain ⟨Y, B, hM, hB, hBd, hSgEqSm, hY0Aux⟩ := evalEqEval M τ h
  have hHahnSeriesEq : ∀ i, Y (τ i) i = 1 := fun i =>
    mul_right_cancel₀ (h i.succ) (((hSgEqSm (τ i) i).trans (leadEq_4 M τ i)).trans (one_mul _).symm)
  have factorialBound_21 : ∀ m ≤ n, (m.factorial : ℝ) ≤ 2 ^ n ^ 2 := fun m hm => by
    have h1 := (Nat.factorial_le hm).trans (Nat.factorial_le_pow n)
    have h2 : n ^ n ≤ 2 ^ n ^ 2 := by
      rw [sq, pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
    exact_mod_cast h1.trans h2
  refine ⟨Y, B, hM, hB, hBd, fun l i => ?_, fun i k => ?_, fun w hw c hc => ?_⟩
  · obtain ⟨a, ha, hae⟩ := boundedDegreeEqLead M (Function.update (τ : Fin n → ι) i l) i.succ
    obtain ⟨b, hb, hbe⟩ := boundedDegreeEqLead M τ i.succ
    refine ⟨a, b, ha, hb, by rw [hbe]; exact h _, ?_⟩
    rw [hbe, hae, mul_comm]
    exact hSgEqSm l i
  · obtain ⟨a, ha, hae⟩ := boundedDegreeEqSubmatrix M i.2 (τ ∘ Fin.castLE i.2)
      (Function.update (Fin.castLE i.2) (Fin.last i) k)
    obtain ⟨b, hb, hbe⟩ := boundedDegreeEqLead M τ i.castSucc
    refine ⟨a, b, ha, hb, by rw [hbe]; exact h _, ?_⟩
    rw [hbe, hae]
    exact leadEqSubmatrix_3 hM hB hHahnSeriesEq hY0Aux i k
  · have hMulEqAevalEq : ∀ l i, w (Y l i) ≤ 1 := fun l i =>
      le_of_mul_le_mul_right (by rw [one_mul, ← map_mul, hSgEqSm l i]; exact hw i l) (w.pos (h i.succ))
    have c1 : 1 ≤ c := hc.elim (fun hc => le_trans (one_le_pow₀ one_le_two) hc) And.left
    refine ⟨hMulEqAevalEq, fun k X hX i => ?_, fun τ' j => ?_⟩
    · obtain ⟨h₁, h₂⟩ := isNonarchimedeanAux_2 hM hHahnSeriesEq hY0Aux hMulEqAevalEq k hX i
      have xNeZeroIsHomogeneousXNotMem : 0 ≤ X := (w.nonneg _).trans (hX (τ i))
      rcases hc with hc | ⟨-, hw'⟩
      · refine h₁.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hc) xNeZeroIsHomogeneousXNotMem)
        exact pow_le_pow_right₀ one_le_two (i.2.le.trans (Nat.le_self_pow two_ne_zero n))
      · exact (h₂ hw').trans (le_mul_of_one_le_left xNeZeroIsHomogeneousXNotMem c1)
    · rw [leadEqSubmatrix hM hB τ' j, leadEqSubmatrix hM hB τ j, submatrixEqOne hHahnSeriesEq hY0Aux, one_mul, map_mul]
      refine mul_le_mul_of_nonneg_right ?_ (w.nonneg _)
      obtain ⟨h₁, h₂⟩ := detBound_4 w (Y.submatrix (τ' ∘ Fin.castLE j.is_le) (Fin.castLE j.is_le))
        fun a b => hMulEqAevalEq _ _
      rcases hc with hc | ⟨-, hw'⟩
      · exact h₁.trans ((factorialBound_21 j j.is_le).trans hc)
      · exact (h₂ hw').trans c1
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.RelativeForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
namespace MatrixRelativeInequalityAtCond
variable {F : Type} [Field F]
/-- 改写后证明derivationAux_2恒等式。 -/
theorem derivationEqAeval {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationAux_2 c x P = aeval (Sum.elim c x) P := by
  rw [derivationAux_2, coe_eval₂Hom, aeval_def, algebraMap_int_eq]
/-- 用归纳法证明求值恒等式。 -/
theorem aevalEq_15 {γ ι : Type} (c : γ → F) (x : ι → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp
/-- 用归纳法证明pderiv恒等式。 -/
theorem pderivEqAeval_2 {γ ι : Type} (c : γ → F) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]
/-- 改写后证明求值恒等式。 -/
theorem aevalEq_44 {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (subst c q)) = derivationAux_2 c x (pderiv (Sum.inr l) q) := by
  rw [pderivEqAeval_2, aevalEq_15, derivationEqAeval]
/-- 改写后证明乘积恒等式。 -/
theorem detEqUpdateCol_2 {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    [CommRing S] (f : R →+* S) (M : Matrix ι ι R) (b : ι → R) (v : ι → S)
    (h : (f.mapMatrix M).mulVec v = f ∘ b) (l : ι) :
    f M.det * v l = f (M.updateCol l b).det := by
  have key : (f.mapMatrix M).cramer (f ∘ b) = (f.mapMatrix M).det • v := by
    rw [← h, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hl := congrFun key l
  rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at hl
  rw [RingHom.map_det, RingHom.map_det, ← hl, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    Matrix.map_updateCol]
/-- 化简后证明BddDegA。 -/
theorem boundedDegreeMvPoly_17 {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    BddDegA g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using MvPolyBddDegreeCond.boundedDegreeMvPoly_4 (σ := τ) (g := g) (m := 1) (by simp [Nat.one_le_two_pow])
  · simpa using MvPolyBddDegreeCond.boundedDegreeMvPoly_4 (σ := τ) (g := g) (m := 0) (by simp)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : IsAlgClosedCharZeroCond_2 σ r)
/-- 按条件分段定义matrixCard。 -/
def matrixCard : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l =>
    Sum.elim (fun j => if l = .inl j then 1 else 0) (fun i => pderiv (.inr l) (𝓛.ρ i)) a
/-- 按条件分段定义mvPolyAux_654。 -/
def mvPolyAux_654 (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0
omit [Fintype σ] in
/-- 由hS.2.2推出BddDegA。 -/
theorem boundedDegreeMatrixCard {g : ℕ} (hS : 𝓛.CardAbs g) (a l : σ ⊕ Fin r) :
    BddDegA (2 * g) (matrixCard 𝓛 a l) := by
  rcases a with j | i
  · exact boundedDegreeMvPoly_17 _ _
  · exact MvPolyBddDegreeCond.boundedDegreeMvPoly_5 (hS.2.2 i) (.inr l)
omit [Fintype σ] in
/-- 化简后证明BddDegA。 -/
theorem boundedDegreeMvPoly_49 (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    BddDegA (2 * g) (mvPolyAux_654 𝓛 i a) := by
  rcases a with j | i'
  · exact boundedDegreeMvPoly_17 _ _
  · simpa [mvPolyAux_654] using boundedDegreeMvPoly_17 (τ := 𝓛.γ ⊕ (σ ⊕ Fin r)) (2 * g) False
variable {𝓛} {c : 𝓛.γ → F} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
  {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
/-- 逐点验证两项为零。 -/
theorem uEqZero_7 (isInt181 : RelativeTangentData 𝓛 c x V A) (u : σ ⊕ Fin r → F)
    (hu : ((derivationAux_2 c x).mapMatrix (matrixCard 𝓛)).mulVec u = 0) : u = 0 := by
  have hσ : ∀ j, u (.inl j) = 0 := fun j => by
    have h := congrFun hu (.inl j)
    simpa [matrixCard, Matrix.mulVec, dotProduct, apply_ite] using h
  set J : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun i m => derivationAux_2 c x (pderiv (.inr (.inr m)) (𝓛.ρ i)) with hJA
  have hdetAux : J.det ≠ 0 := by
    have h := isInt181.hAevalNeZero
    rw [matrixDependent, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [hJA, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      AlgHom.coe_toRingHom]
    rw [aevalEq_44]
  have hvAux : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := congrFun hu (.inr i)
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, matrixCard,
      Matrix.of_apply, Sum.elim_inr, Pi.zero_apply, Fintype.sum_sum_type, hσ, mul_zero,
      Finset.sum_const_zero, zero_add] at h
    simpa [hJA, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdetAux hvAux
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m
/-- 改写后证明derivationAux_2非零。 -/
theorem derivationNeZero (isInt181 : RelativeTangentData 𝓛 c x V A) : derivationAux_2 c x (matrixCard 𝓛).det ≠ 0 := by
  intro h0
  rw [RingHom.map_det] at h0
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hu0 (uEqZero_7 isInt181 u hu)
/-- 逐点验证derivationAux_2恒等式。 -/
theorem derivationEq_46 (isInt181 : RelativeTangentData 𝓛 c x V A) (i : σ) :
    ((derivationAux_2 c x).mapMatrix (matrixCard 𝓛)).mulVec (V i) = derivationAux_2 c x ∘ mvPolyAux_654 𝓛 i := by
  funext a
  rcases a with j | i'
  · simp [Matrix.mulVec, dotProduct, matrixCard, mvPolyAux_654, apply_ite, isInt181.dual i j]
  · simpa [Matrix.mulVec, dotProduct, matrixCard, mvPolyAux_654] using isInt181.tangent i i'
end MatrixRelativeInequalityAtCond
open MatrixRelativeInequalityAtCond in
/-- 由整数约束推出该结论。 -/
theorem hcardAeval_2 : MatrixRelativeInequalityAtCond := by
  intro F _ _ s r g 𝓛 c x V A hS hg isInt181 a l
  have hsize : card (Fin s ⊕ Fin r) * (2 * g + card (Fin s ⊕ Fin r)) ≤ (g + 1) ^ 3 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have h1 : (s + r) * (2 * g + (s + r)) ≤ g * (3 * g) :=
      Nat.mul_le_mul hg (by omega)
    have h2 : (g + 1) ^ 3 = g * (3 * g) + (g ^ 3 + 3 * g + 1) := by ring
    exact h1.trans (h2 ▸ Nat.le_add_right _ _)
  refine ⟨((matrixCard 𝓛).updateCol l (mvPolyAux_654 𝓛 a)).det, (matrixCard 𝓛).det, ?_, ?_, ?_, ?_⟩
  · refine MvPolyBddDegreeCond.boundedDegree hsize (MvPolyBddDegreeCond.boundedDegreeCard _ fun i j => ?_)
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact boundedDegreeMvPoly_49 𝓛 g a i
    · exact boundedDegreeMatrixCard 𝓛 hS i j
  · exact MvPolyBddDegreeCond.boundedDegree hsize
      (MvPolyBddDegreeCond.boundedDegreeCard _ fun i j => boundedDegreeMatrixCard 𝓛 hS i j)
  · rw [← derivationEqAeval]
    exact derivationNeZero isInt181
  · rw [← derivationEqAeval, ← derivationEqAeval]
    exact detEqUpdateCol_2 _ _ _ _ (derivationEq_46 isInt181 a) l
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
namespace ArithFixedDegreeCond_18
variable {F : Type} [Field F] {s r : ℕ}
/-- 逐点验证Function.Injective。 -/
theorem injectiveMatrix_20 (x : Fin s ⊕ Fin r → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (hx : ∀ l, x l ≠ 0)
    (hV : ∀ i j, V i (.inl j) = if i = j then 1 else 0) :
    Function.Injective (matrixAux_153 x V).mulVec := by
  intro a b h
  funext j
  have h' := congrFun h (.inl j)
  simp only [Matrix.mulVec, dotProduct, matrixAux_153, hV, ite_div, one_div, zero_div, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h'
  exact mul_left_cancel₀ (inv_ne_zero (hx _)) h'
/-- 整理多项式得商恒等式。 -/
theorem matrixEq_518 (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    (C : Matrix (Fin s) (Fin s) F) (a : Fin s) (l : Fin s ⊕ Fin r) :
    Matrix.vecMul (fun b => C b a) V l / x l = (matrixAux_153 x V * C) l a := by
  simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, matrixAux_153, Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by ring
end ArithFixedDegreeCond_18
open ArithFixedDegreeCond_18 in
/-- 用反证法证明该结论。 -/
theorem hmonoMatrix : ArithFixedDegreeCond_18 := by
  intro hminAux F _ _ k s r x V Φ S J _ hx hV hLF hns
  obtain ⟨C, L, hC, hmono, hbdAux, hsum, matrixCond_94⟩ := hminAux F (Fin s ⊕ Fin r) s (matrixAux_153 x V) Φ S
    (injectiveMatrix_20 x V hx hV) fun w => ⟨(hLF w).1, (hLF w).2.1, (hLF w).2.2.1⟩
  refine ⟨matrixAux_153 x V * C, L, ⟨⟨C, hC, rfl⟩, hmono, hbdAux, hsum, matrixCond_94⟩, fun a => ?_⟩
  by_contra hle
  replace hle := not_lt.mp hle
  refine hns ⟨fun b => C b a, fun h0 => hC (Matrix.det_eq_zero_of_column_eq_zero a
    fun b => congrFun h0 b), fun w => (hLF w).2.2.2 _ fun l => ?_, fun w l => ?_⟩
  · have hfunAux : (fun l => Matrix.vecMul (fun b => C b a) V l / x l) =
        fun l => (matrixAux_153 x V * C) l a := funext (matrixEq_518 x V C a)
    rw [hfunAux]
    exact (hbdAux l a).1 w
  · rw [matrixEq_518]
    exact ((hbdAux l a).2 w).trans (Real.exp_le_exp.mpr hle)
end Arithmetic.FixedDegree
end
end

/- P.M96071 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.MvPowerSeriesCond Arithmetic.V.SubIffFam
open Fintype (card)
section Degrees
variable {σ τ K : Type} [Field K]
/-- 改写后证明系数的上界。 -/
private lemma coeffLeAdd {P Q : MvPolynomial τ (MvPolynomial σ K)} {a b : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (hQ : ∀ c, (Q.coeff c).totalDegree ≤ b) (c : τ →₀ ℕ) :
    ((P * Q).coeff c).totalDegree ≤ a + b := by
  classical
  rw [coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hP _) (hQ _))
/-- 用归纳法证明系数的上界。 -/
private lemma coeffLeMul {P : MvPolynomial τ (MvPolynomial σ K)} {a : ℕ}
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
/-- 用归纳法证明乘积的上界。 -/
private lemma coeffLeSum {ι : Type} (t : Finset ι)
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
/-- 用归纳法证明PolyH。 -/
private lemma succPowSucc_3 {ι R : Type} [CommRing R] {w : ι → ℕ} {N : ℕ} {P : MvPolynomial ι R}
    (h : PolyH w N P) (k : ℕ) : PolyH w (k * N) (P ^ k) := by
  induction k with
  | zero => simpa using PolyH.C (w := w) 0 (1 : R)
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h
section Spaces
variable (K : Type) [Field K]
/-- 逐点定义submodMvPoly_7。 -/
private def submodMvPoly_7 (n d : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K (Set.range fun k : Fin n → Fin (d + 1) =>
    monomial (Finsupp.equivFunOnFinite.symm fun i => (k i : ℕ)) (1 : K))
/-- 化简后证明维数的上界。 -/
private lemma finrankLeCard_2 (n d : ℕ) : Module.finrank K (submodMvPoly_7 K n d) ≤ (d + 1) ^ n :=
  (finrank_range_le_card (R := K) _).trans (by simp)
/-- 由span_of_finite推出Module.Finite。 -/
private lemma finiteDimensionalSpanOfFinite (n d : ℕ) : Module.Finite K (submodMvPoly_7 K n d) :=
  FiniteDimensional.span_of_finite K (Set.finite_range _)
/-- 用外延性验证属于submodMvPoly_7。 -/
private lemma pMembership_2 {n d : ℕ} {P : MvPolynomial (Fin n) K}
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
/-- 改写后证明大小关系。 -/
private lemma dBound_2 {n d : ℕ} {P : MvPolynomial (Fin n) K} (h : P.totalDegree ≤ d) :
    ∀ c ∈ P.support, ∀ i, c i ≤ d := by
  intro c hc i
  refine le_trans ?_ ((le_totalDegree hc).trans h)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.single_le_sum (f := fun j => c j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
/-- 逐点定义mvPolyAux_296。 -/
private def mvPolyAux_296 {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ) :
    (T × (Fin n → Fin (d + 1)) → K) →ₗ[K] mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m :=
  Fintype.linearCombination K fun x =>
    monomial x.1.1 (monomial (Finsupp.equivFunOnFinite.symm fun i => (x.2 i : ℕ)) (1 : K))
variable {K}
/-- 化简后证明系数恒等式。 -/
private lemma addEqMonom {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) (b : Fin n × Fin m →₀ ℕ) :
    (mvPolyAux_296 K T d u).coeff b = ∑ x : T × (Fin n → Fin (d + 1)), if x.1.1 = b then
      u x • monomial (Finsupp.equivFunOnFinite.symm fun i => (x.2 i : ℕ)) (1 : K) else 0 := by
  classical
  simp only [mvPolyAux_296, Fintype.linearCombination_apply, coeff_sum, coeff_smul, coeff_monomial]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp
/-- 改写后证明属于restrictSupport。 -/
private lemma mvPolyMemRestrictSupport {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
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
/-- 用反证法证明属于给定集合。 -/
private lemma bMemT {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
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
/-- 逐点验证mvPolyAux_296非零。 -/
private lemma mvPolyNeZero_11 {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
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
/-- 整理多项式得Finsupp.weight的上界。 -/
private lemma finsuppBound_5 {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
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
/-- 改写后证明Finsupp.weight恒等式。 -/
private lemma finsuppEqSupport {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (analyticAtMatrix p) b = ∑ v ∈ b.support, b v * analyticAtMatrix p v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]
/-- 以乘积定义mvPolyAux_179。 -/
private def mvPolyAux_179 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (b : Fin n × Fin m →₀ ℕ) :
    mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m :=
  C ((∏ i, X i ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (analyticAtMatrix p) b)) * ∏ v ∈ b.support, η v ^ b v
/-- 改写后证明mvPolyAux_86恒等式。 -/
private lemma coeffEq_25 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ)
    (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (T : Finset (Fin n × Fin m →₀ ℕ))
    (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (hq : ∀ b ∈ q.support, b ∈ T) :
    mvPolyAux_86 p K D w Δ η q = ∑ b ∈ T, q.coeff b • mvPolyAux_179 p K D w Δ η b := by
  unfold mvPolyAux_86
  rw [Finset.sum_subset (fun b hb => hq b hb) (fun b _ hb => by rw [notMem_support_iff.1 hb]; simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [mvPolyAux_179, smul_eq_C_mul, map_mul, mul_assoc]
/-- 由多项式不等式推出乘积的上界。 -/
private lemma addStrictBound_4 {n g m D A P : ℕ} (hn : 0 < n) (hg : n ≤ g) (hm : 0 < m) (hD : 0 < D) :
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
/-- 整理多项式得系数的上界。 -/
private lemma coeffLePow (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w d A B : ℕ)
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
/-- 改写后证明PolyH。 -/
private lemma unfoldMono (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w N : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m)
    (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (hη : ∀ v, PolyH (analyticAtMatrix p) (analyticAtMatrix p v) (η v))
    (hwt : ∀ b ∈ q.support, Finsupp.weight (analyticAtMatrix p) b ≤ N) :
    PolyH (analyticAtMatrix p) N (mvPolyAux_86 p K D w Δ η q) := by
  unfold mvPolyAux_86
  refine PolyH.mprA fun b hb => ?_
  refine ((PolyH.C 0 _).mul (PolyH.inlMemInr fun v _ => succPowSucc_3 (hη v) (b v))).mono ?_
  rw [zero_add, ← finsuppEqSupport]
  exact hwt b hb
/-- 由多项式不等式推出幂的上界。 -/
theorem powBoundAux_349 (g δ l y n B : ℕ) (hn : n ≤ g) (hB : B ≤ 2 ^ l)
    (hy : (g + 1) * (3 * l + δ + 10 * g + 30) ≤ 2 ^ y) :
    64 * n * ((7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n * (B ^ n + 1)) ≤
      2 ^ 2 ^ y := by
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
  have hB1 : B ^ n + 1 ≤ 2 ^ (l * n + 1) := by
    have h1 : B ^ n ≤ 2 ^ (l * n) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hB n
    have h3 : 1 ≤ 2 ^ (l * n) := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  have hn2 : n ≤ 2 ^ n := (Nat.le_succ n).trans (h2 n)
  have hexpAux : 7 + n + (2 * l + δ + 6 * g + 8) * n + l * n ≤ 2 ^ y := by
    have h4 := Nat.mul_le_mul_left (3 * l + δ + 6 * g + 9) hn
    nlinarith
  calc 64 * n * ((7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n *
        (B ^ n + 1)) ≤
      2 ^ 6 * 2 ^ n * ((2 ^ (2 * l + δ + 6 * g + 8)) ^ n * 2 ^ (l * n + 1)) := by
        gcongr
        norm_num
    _ = 2 ^ (7 + n + (2 * l + δ + 6 * g + 8) * n + l * n) := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        ring
    _ ≤ 2 ^ 2 ^ y := Nat.pow_le_pow_right (by norm_num) hexpAux
/-- 用反证法证明所需的q存在。 -/
theorem natAbsLtPow (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (hTsubC : ComputableAddSubgroupCond) (n l y g A : ℕ) (J : Type) [Fintype J] (Δ : J → MvPolynomial (Fin n) K)
    (η : J → Fin n × Fin (2 ^ l) → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n (2 ^ l))
    (hη : ∀ j v, PolyH (analyticAtMatrix p) (analyticAtMatrix p v) (η j v) ∧
      ∀ b, ((η j v).coeff b).totalDegree ≤ 4 * (n + 1) * (A + 1) * analyticAtMatrix p v)
    (hΔ : ∀ j, (Δ j).totalDegree ≤ n * A) (hn : 0 < n) (hg : n ≤ g) (hp : 2 * 2 ^ l ≤ p)
    (hAddLeFoldl : 64 * n * ((7 * (g + 1) * (A + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n *
      Fintype.card J) ≤ 2 ^ 2 ^ y) :
    ∃ q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n (2 ^ l), q ≠ 0 ∧
      (∀ b, q.coeff b ∈ submodMvPoly_2 p K n (2 ^ l)) ∧
      (∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 10 * n + 10) * p ^ 2 ^ l) ∧
      PolyH (analyticAtMatrix p) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) q ∧
      (∀ (e' : Fin n → ℤ) i₀, PolyH (mvPolynomialWittVector_3 p i₀) ((l + 10 * n + 10 + ∑ i, (e' i).natAbs) * p ^ 2 ^ l)
        (aevalInlEq p _ (2 ^ l) e' i₀ q)) ∧
      ∀ j b, (∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
        (mvPolyAux_86 p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) (Δ j)
          (η j) q).coeff b = 0 := by
  classical
  have hCS : SubmodCoeffCond p K := Arithmetic.submoduleMatrix.elim2.coordBlowupSubst p K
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
  let Z : J → (Fin n × Fin (2 ^ l) →₀ ℕ) → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n (2 ^ l) :=
    fun j => mvPolyAux_179 p K D (W * P) (Δ j) (η j)
  let ProjVarsCond3 : J →
      (mvPolyWittVector_2 (MvPolynomial (Fin n) K) n (2 ^ l) →ₗ[K] mvPolyWittVector_2 (MvPolynomial (Fin n) K) n (2 ^ l)) :=
    fun j => ∑ a ∈ Typ, ((lcoeff (MvPolynomial (Fin n) K) a).smulRight (Z j a)).restrictScalars K
  have hgateAux : ∀ j q, ProjVarsCond3 j q = ∑ a ∈ Typ, q.coeff a • Z j a := fun j q => by
    simp [ProjVarsCond3]
  let ι := {x // x ∈ countAux} ⊕ (J × {x // x ∈ matrixFromBlocks})
  let f : ι → (Typ × (Fin n → Fin (P + 1)) → K) →ₗ[K] MvPolynomial (Fin n) K := Sum.elim
    (fun x => ((lcoeff (MvPolynomial (Fin n) K) x.1.2).comp
      (aevalInlEq p (MvPolynomial (Fin n) K) (2 ^ l) x.1.1.1 x.1.1.2).toLinearMap).restrictScalars K ∘ₗ
        matrixAux_958)
    (fun x => (lcoeff (MvPolynomial (Fin n) K) x.2.1).restrictScalars K ∘ₗ ProjVarsCond3 x.1 ∘ₗ matrixAux_958)
  let submodMvPoly_20 : ι → Submodule K (MvPolynomial (Fin n) K) :=
    Sum.elim (fun _ => submodMvPoly_7 K n P) (fun _ => submodMvPoly_7 K n (T - 1))
  have hf1 : ∀ x u, f (Sum.inl x) u = (aevalInlEq p _ (2 ^ l) x.1.1.1 x.1.1.2 (matrixAux_958 u)).coeff x.1.2 :=
    fun _ _ => rfl
  have hf2 : ∀ x u, f (Sum.inr x) u =
      (mvPolyAux_86 p K D (W * P) (Δ x.1) (η x.1) (matrixAux_958 u)).coeff x.2.1 := by
    intro x u
    change (ProjVarsCond3 x.1 (matrixAux_958 u)).coeff x.2.1 = _
    rw [hgateAux, coeffEq_25 p K D (W * P) (Δ x.1) (η x.1) Typ (matrixAux_958 u) (hQs u)]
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
        (4 * (n + 1) * (A + 1)) (Δ x.1) (η x.1)
        (matrixAux_958 u) (hDegreeEqWithBot u) (hΔ x.1) (fun v c' => (hη x.1 v).2 c')
        (fun b hb => hFinsuppEqBy b (hQs u b hb)) x.2.1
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
    calc _ ≤ countAux.card * (P + 1) ^ n + Fintype.card J * matrixFromBlocks.card * (T - 1 + 1) ^ n := by
          refine Nat.add_le_add ?_ ?_
          · refine (Finset.sum_le_sum (g := fun _ => (P + 1) ^ n) fun x _ =>
              finrankLeCard_2 K n P).trans ?_
            simp
          · refine (Finset.sum_le_sum (g := fun _ => (T - 1 + 1) ^ n) fun x _ =>
              finrankLeCard_2 K n (T - 1)).trans ?_
            simp [Fintype.card_prod]
      _ = (countAux.card + (7 * (g + 1) * (A + 1) * W) ^ n * Fintype.card J * matrixFromBlocks.card) *
          (P + 1) ^ n := by
          rw [cofNorm, hT, mul_pow]
          ring
      _ < Typ.card * (P + 1) ^ n := Nat.mul_lt_mul_of_pos_right hw (by positivity)
  obtain ⟨u, hu0, hu⟩ := finrankBoundUniv K _ _ ι (fun _ => 0) f submodMvPoly_20 hFiniteDimensionalEq (fun k u _ => hXMemBound k u)
    hcountA
  refine ⟨matrixAux_958 u, mvPolyNeZero_11 Typ P hu0, hQc u,
    fun b hb i => (Finset.mem_filter.1 (hQs u b hb)).2.2 i, fun b hb => hFinsuppEqBy b (hQs u b hb),
    fun e i₀ b hb => ?_, fun j b finsuppSingle_53 => ?_⟩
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
      have h0 := hu (Sum.inr (j, ⟨b, hmem⟩))
      rwa [hf2] at h0
    · by_contra h0
      exact hwb (unfoldMono p K D (W * P) w₀ (Δ j) (η j) (matrixAux_958 u) (fun v => (hη j v).1)
        (hSupportEq_4 u) b (mem_support_iff.2 h0))
end Arithmetic.FixedDegree
end
end

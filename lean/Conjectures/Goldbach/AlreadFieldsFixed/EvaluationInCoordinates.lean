import Conjectures.Goldbach.AlreadFieldsFixed.WittEliminationDegree

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 逐坐标计算多项式求值，分别处理系数和不定元。 -/

/- P.M51214 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open Fintype (card)
/-- 由hd推出PolyH。 -/
private theorem polynomialCond_5 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P : MvPolynomial σ R}
    (h : PolyH w a P) (hab : a ≤ b) : PolyH w b P := fun d hd => (h d hd).trans hab
/-- 改写后证明PolyH。 -/
private theorem polynomialCond_4 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P Q : MvPolynomial σ R}
    (hP : PolyH w a P) (hQ : PolyH w b Q) : PolyH w (a + b) (P * Q) := by
  classical
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul P Q hd)
  rw [map_add]
  exact Nat.add_le_add (hP x hx) (hQ y hy)
/-- 改写后证明PolyH。 -/
private theorem polynomialCondMvPoly {σ R : Type} [CommSemiring R] (w : σ → ℕ) (v : σ) :
    PolyH w (w v) (X v : MvPolynomial σ R) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single v 1) (1 : R)).support := hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd')]
  simp [Finsupp.weight_apply]
/-- 改写后证明PolyH。 -/
private theorem polynomialCondMvPoly_2 {σ R : Type} [CommSemiring R] (w : σ → ℕ) (r : R) :
    PolyH w 0 (C r : MvPolynomial σ R) := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd)]
  simp
/-- 用归纳法证明PolyH。 -/
private theorem polynomialCond_2 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a : ℕ} {P : MvPolynomial σ R}
    (h : PolyH w a P) (k : ℕ) : PolyH w (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using polynomialCondMvPoly_2 (R := R) w 1
  | succ k ih => exact polynomialCond_5 (by rw [pow_succ]; exact polynomialCond_4 ih h) (by rw [Nat.succ_mul])
/-- 用归纳法证明PolyH。 -/
private theorem polynomialCondMemProd {σ R α : Type} [CommSemiring R] {w : σ → ℕ} {s : Finset α} {f : α → ℕ}
    {g : α → MvPolynomial σ R} (h : ∀ i ∈ s, PolyH w (f i) (g i)) :
    PolyH w (∑ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomialCondMvPoly_2 (R := R) w 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact polynomialCond_4 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 逐点定义arithmeticAux_147。 -/
private abbrev arithmeticAux_147 (ι : Type) (m : ℕ) : Option ι ⊕ ι → ℕ := fun _ => m + 1
/-- 组合各分量定义elimInr_39。 -/
private def elimInr_39 {ι : Type} (m : ℕ) (o : Option ι) : inrE (arithmeticAux_147 ι m) :=
  ⟨(Sum.inl o, 0), Nat.succ_pos m⟩
/-- 定义elimInr_37的取值规则。 -/
private def elimInr_37 {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) : jacAux n m → inrE (arithmeticAux_147 ι m)
  | Sum.inl v => ⟨(Sum.inl (v.1.map e.symm), (v.2 : ℕ)), v.2.isLt⟩
  | Sum.inr i => ⟨(Sum.inr (e.symm i), 0), Nat.succ_pos m⟩
/-- 取elimInrDep_3为p ^ v.1.2。 -/
private def elimInrDep_3 (p : ℕ) {κ : Type} {dep : κ → ℕ} (v : inrE dep) : ℕ := p ^ v.1.2
/-- 化简后证明elimInrDep_3恒等式。 -/
private theorem elimInrEq_5 (p : ℕ) {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) (v : jacAux n m) :
    elimInrDep_3 p (elimInr_37 e v) = smoothTransitionLog p v := by
  rcases v with v | i
  · rfl
  · simp [elimInrDep_3, elimInr_37, smoothTransitionLog]
/-- 清分母后证明idlEqP恒等式。 -/
private theorem finsuppEq_43 {p : ℕ} [Fact p.Prime] {ι : Type} {m : ℕ} (a : ProjH (arithmeticAux_147 ι m)) :
    idlEqP p (1 : Option ι ⊕ ι → ℝ) a = (Finsupp.weight (elimInrDep_3 p) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, natBd, elimInrDep_3, arithmeticAux_147, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul,
    smul_eq_mul, Pi.one_apply, one_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring
/-- 改写后证明ev恒等式。 -/
private theorem depEqCoeff {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : Pt p κ A) (v : inrE dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := by
  rw [APF.PPM.WCP.ev, aeval_X]
/-- 改写后证明ev恒等式。 -/
private theorem powerSeriesEqAeval {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : Pt p κ A) (r : K) : ev K dep z (C r) = algebraMap K A r := by
  rw [APF.PPM.WCP.ev, aeval_C]
/-- 改写后证明ev恒等式。 -/
private theorem mvPolyEq_32 {p : ℕ} {K : Type} [Field K] {κ A τ : Type} [CommRing A]
    [Algebra K A] {dep : κ → ℕ} (z : Pt p κ A) (g : τ → inrE dep) (r : MvPolynomial τ K) :
    ev K dep z (rename g r) = aeval (fun i => (z (g i).1.1).coeff (g i).1.2) r := by
  rw [APF.PPM.WCP.ev, aeval_rename]
  rfl
/-- 化简后证明系数恒等式。 -/
private theorem elimEqElimCoeff {p : ℕ} [Fact p.Prime] {A ι : Type} [CommRing A] {n m : ℕ}
    (e : ι ≃ Fin n) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (v : jacAux n m) :
    ((Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (elimInr_37 e v).1.1).coeff (elimInr_37 e v).1.2 =
      elimCoeff p u (fun i => u' (e.symm i)) (fun i => t (e.symm i)) v := by
  rcases v with ⟨o, j⟩ | i
  · cases o <;> rfl
  · simp [elimInr_37, elimCoeff, WittVector.teichmuller_coeff_zero]
/-- 用归纳法证明系数恒等式。 -/
private theorem coeffEq_4 {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (x : WittVector p A)
    (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]
/-- 由c.toNat构造toNatAux_5。 -/
private def toNatAux_5 (P : ℕ) (c : ℤ) (k : ℕ) : ℕ := c.toNat * (P + k) + (-c).toNat * (P - k)
/-- 由整数约束推出toNatAux_5的上界。 -/
private theorem toNatLeNatAbs {P k : ℕ} (c : ℤ) (hk : k ≤ P) : toNatAux_5 P c k ≤ 2 * P * c.natAbs := by
  rw [toNatAux_5, ← Int.toNat_add_toNat_neg_eq_natAbs]
  calc c.toNat * (P + k) + (-c).toNat * (P - k) ≤ c.toNat * (2 * P) + (-c).toNat * (2 * P) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    _ = 2 * P * (c.toNat + (-c).toNat) := by ring
/-- 由整数约束推出幂恒等式。 -/
private theorem natAbsEqToNat {A : Type} [CommRing A] (a x b : A) (c : ℤ) {P k : ℕ} (hk : k ≤ P)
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
/-- 以求和定义depthAux_10。 -/
private def depthAux_10 (K : Type) [Field K] {ι : Type} {n : ℕ} (m P : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K) : psIdl K (arithmeticAux_147 ι m) :=
  ∑ a ∈ r.support, C (r.coeff a) * ∏ i, X (elimInr_39 m none) ^ toNatAux_5 P (c i) (a i) *
    X (elimInr_39 m (some (e.symm i))) ^ a i
/-- 改写后证明幂恒等式。 -/
private theorem elimEqCoeff {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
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
/-- 整理多项式得PolyH。 -/
private theorem polynomialCondNatAbs {p : ℕ} {K : Type} [Field K] {ι : Type} {n : ℕ} (m : ℕ)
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
/-- 以求和定义elimInrSubalgebraEnd。 -/
private def elimInrSubalgebraEnd (K : Type) [Field K] {ι : Type} {n : ℕ} (m P N₀ : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (subalgebraEnd_3 : MvPolynomial (jacAux n m) (MvPolynomial (Fin n) K)) :
    psIdl K (arithmeticAux_147 ι m) :=
  X (elimInr_39 m none) ^ N₀ * ∑ b ∈ subalgebraEnd_3.support, depthAux_10 K m P e c (subalgebraEnd_3.coeff b) *
    ∏ v ∈ b.support, X (elimInr_37 e v) ^ b v
/-- 整理多项式得幂恒等式。 -/
private theorem elimEqCoeff_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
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
/-- 化简后证明PolyH。 -/
private theorem polynomialCondNatAbs_2 {p : ℕ} {K : Type} [Field K] {ι : Type} {n m : ℕ} (N₀ κ : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (subalgebraEnd_3 : MvPolynomial (jacAux n m) (MvPolynomial (Fin n) K))
    (hSubalgebraEndMembership : ∀ b, subalgebraEnd_3.coeff b ∈ submodMvPoly_2 p K n m) (hW : PolyH (smoothTransitionLog p) κ subalgebraEnd_3) :
    PolyH (elimInrDep_3 p) (N₀ + (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m + κ))
      (elimInrSubalgebraEnd K m (p ^ m) N₀ e c subalgebraEnd_3) := by
  refine polynomialCond_4 (polynomialCond_5 (polynomialCond_2 (polynomialCondMvPoly _ _) N₀) (by simp [elimInrDep_3, elimInr_39])) ?_
  refine PolyH.mprA fun b hb => polynomialCond_4 (polynomialCondNatAbs m e c _ (hSubalgebraEndMembership b)) ?_
  refine polynomialCond_5 (polynomialCondMemProd fun v _ => polynomialCond_2 (polynomialCondMvPoly _ _) (b v)) ?_
  refine le_of_eq_of_le ?_ (hW b hb)
  simp only [elimInrEq_5, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
/-- 改写后证明属于b.support。 -/
private theorem supportEqFinsupp_3 {p : ℕ} {A : Type} [CommRing A] {n m : ℕ} (y : Fin n → A)
    (b : Fin n × Fin m →₀ ℕ) :
    ∏ v ∈ b.support, (y v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v = ∏ i, y i ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1 (fun i _ hi => by simp [mvPolynomialWittVector_3, Ne.symm hi]) (by simp)]
  simp only [mvPolynomialWittVector_3, ↓reduceIte]
  rw [← pow_mul, mul_comm]
/-- 整理多项式得和式恒等式。 -/
private theorem supportRenameEqCoeff {p : ℕ} {K : Type} [Field K] {ι A : Type} [Fintype ι]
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
/-- 由整数约束推出supportRename。 -/
private theorem supportRename_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}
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
/-- 由整数约束推出PrimeCharPCond_70。 -/
theorem hchartNatAbs : PrimeCharPCond_70 := by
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
end

/- P.M55976 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
/-- 用归纳法证明求值恒等式。 -/
private lemma aevalEq_182 {K σ τ : Type} [Field K] (c : MvPolynomial σ K) :
    aeval (fun i => (C (X i) : MvPolynomial τ (MvPolynomial σ K))) c = C c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]
/-- 逐点验证PrimeMvPolyCond_12。 -/
theorem neZeroIffMvPoly : PrimeMvPolyCond_12 := by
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
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Fintype (card)
/-- 化简后证明mvPolyWittVector恒等式。 -/
private lemma renameEq_2 {p : ℕ} [Fact p.Prime] {K S α β : Type} [Field K] [CommRing S]
    [Algebra K S] (f : α → β) (x : β → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    mvPolyWittVector p K x (rename f P) = mvPolyWittVector p K (x ∘ f) P := by
  simp only [mvPolyWittVector, coe_eval₂Hom, eval₂_rename]
/-- 用归纳法证明系数恒等式。 -/
private lemma aevalEqCoeff_3 {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (mvPolyWittVector p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolyWittVector, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, mvPolyWittVector, coe_eval₂Hom, eval₂_X]
/-- 用外延性验证Matrix.of恒等式。 -/
private lemma matrixEqRename {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] [Fintype ν]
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
/-- 化简后证明系数恒等式。 -/
private lemma aevalEqEqElimInr_3 {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) :
    (aevalId p (fun _ : ι => m + 1) K a).coeff 0 = X (elimInr_2 m a) := by
  simp only [aevalId, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl
/-- 由整数约束推出系数恒等式。 -/
private lemma aevalEqEq_29 {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) (j : Fin m) :
    (aevalId p (fun _ : ι => m + 1) K a).coeff ((j : ℕ) + 1) = X (elimInr_6 m (a, j)) := by
  have h : (j : ℕ) + 1 < m + 1 := by omega
  simp only [aevalId, WittVector.coeff_mk, h, ↓reduceDIte]
  rfl
/-- 由整数约束推出求值恒等式。 -/
private lemma evalEqAeval_6 {p : ℕ} {K A : Type} [Field K] [CommRing A]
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
/-- 由depIffSupp3.2推出属于smDep3。 -/
private lemma submodDepBound_3 {γ γ' : ℝ} (h : γ' ≤ γ) {Q : psIdl K dep} (hQ : Q ∈ smDep3 p dep K ω γ) :
    Q ∈ smDep3 p dep K ω γ' :=
  depIffSupp3.2 fun a ha => h.trans (depIffSupp3.1 hQ a ha)
/-- 用反证法证明属于smDep3。 -/
private lemma depMemSubmodDep_6 : (1 : psIdl K dep) ∈ smDep3 p dep K ω 0 := by
  classical
  refine depIffSupp3.2 fun a ha => ?_
  have ha0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [← C_1, coeff_C]; simp [Ne.symm h])
  subst ha0
  simp [idlEqP]
/-- 用归纳法证明属于smDep3。 -/
private lemma prodMemSubmodDep_8 {α : Type} (s : Finset α) (f : α → psIdl K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ smDep3 p dep K ω (γ i)) : ∏ i ∈ s, f i ∈ smDep3 p dep K ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (depMemSubmodDep_6 : (1 : psIdl K dep) ∈ smDep3 p dep K ω 0)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulDep4 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
/-- 改写后证明属于smDep3。 -/
private lemma depMemSubmodDep_11 (v : inrE dep) (c : ℕ) :
    (X v ^ c : psIdl K dep) ∈ smDep3 p dep K ω (c * (ω v.1.1 * natBd p v)) := by
  classical
  refine depIffSupp3.2 fun a ha => ?_
  rw [X_pow_eq_monomial, support_monomial] at ha
  simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
  subst ha
  simp [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index]
end Degree
/-- 改写后证明Finsupp.weight恒等式。 -/
private lemma finsuppEqSum_6 {p : ℕ} {n M : ℕ} (b : Fin n × Fin M →₀ ℕ) (i : Fin n) :
    Finsupp.weight (mvPolynomialWittVector_3 p i) b = ∑ j : Fin M, b (i, j) * p ^ ((j : ℕ) + 1) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    Fintype.sum_eq_single i fun i' hi' => by simp [mvPolynomialWittVector_3, hi']]
  simp [mvPolynomialWittVector_3]
/-- 逐步推得属于Ideal.span。 -/
private lemma evalMemIdeal_3 {p : ℕ} [Fact p.Prime] {K σ ν A : Type} [Field K] [CommRing A]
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
/-- 改写后证明属于Ideal.span。 -/
private lemma evalMemIdeal_4 {p : ℕ} [Fact p.Prime] {K σ ν A : Type} [Field K] [CommRing A]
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
/-- 逐点验证PrimeCharPCond_66。 -/
theorem aevalEqCard : PrimeCharPCond_66 := by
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
    refine congrArg (_ * ·) ?_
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
section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open Fintype (card)
/-- 由整数约束推出ArithCond_102。 -/
theorem hcountEquivFin : ArithCond_102 := by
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
section
namespace Arithmetic.V.SubIffFam
/-- 由hcountEquivFin推出PrimeCharPCond_40。 -/
theorem arithmeticAux_81 : PrimeCharPCond_40 :=
  hcountEquivFin hTsubCTotalDegree elimInrFinsupp neZeroIffMvPoly
    aevalEqCard hchartNatAbs
end Arithmetic.V.SubIffFam
end
end

/- P.M15677 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
open Arithmetic.submoduleMatrix.Core (rowAux)
variable {p : ℕ} {m : ℕ}
section HermiteH
/-- 化简后证明HermiteH。 -/
private lemma hermiteCondGtAdd {ι S : Type} [CommRing S] (w : ℕ) :
    HermiteH p m w (0 : psIdl S fun _ : ι => m + 1) := by
  intro a ha; simp at ha
/-- 由ha推出HermiteH。 -/
private lemma hermiteCond {ι S : Type} [CommRing S] {w w' : ℕ} (h : w' ≤ w)
    {P : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m w P) : HermiteH p m w' P :=
  fun a ha => h.trans (hP a ha)
/-- 由ha推出HermiteH。 -/
private lemma memUnionSupportAdd {ι S : Type} [CommRing S] {w : ℕ} {P Q : psIdl S fun _ : ι => m + 1}
    (hP : HermiteH p m w P) (hQ : HermiteH p m w Q) : HermiteH p m w (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h | h
  exacts [hP a h, hQ a h]
/-- 改写后证明HermiteH。 -/
private lemma supportNeg {ι S : Type} [CommRing S] {w : ℕ} {P : psIdl S fun _ : ι => m + 1}
    (hP : HermiteH p m w P) : HermiteH p m w (-P) := by
  intro a ha; rw [support_neg] at ha; exact hP a ha
/-- 改写后证明HermiteH。 -/
private lemma subEqAddNegSupportNeg {ι S : Type} [CommRing S] {w : ℕ} {P Q : psIdl S fun _ : ι => m + 1}
    (hP : HermiteH p m w P) (hQ : HermiteH p m w Q) : HermiteH p m w (P - Q) := by
  rw [sub_eq_add_neg]; exact memUnionSupportAdd hP (supportNeg hQ)
/-- 改写后证明HermiteH。 -/
private lemma memAddSupportMul {ι S : Type} [CommRing S] {w w' : ℕ} {P Q : psIdl S fun _ : ι => m + 1}
    (hP : HermiteH p m w P) (hQ : HermiteH p m w' Q) : HermiteH p m (w + w') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact Nat.add_le_add (hP b hb) (hQ c hc)
/-- 化简后证明HermiteH。 -/
private lemma zeroLe_2 {ι S : Type} [CommRing S] {w : ℕ} (P : psIdl S fun _ : ι => m + 1)
    {Q : psIdl S fun _ : ι => m + 1} (hQ : HermiteH p m w Q) : HermiteH p m w (P * Q) := by
  simpa using memAddSupportMul (w := 0) (fun a _ => Nat.zero_le _) hQ
/-- 由sum_induction推出HermiteH。 -/
private lemma sumMembership_6 {ι S γ : Type} [CommRing S] {w : ℕ} (s : Finset γ)
    (f : γ → psIdl S fun _ : ι => m + 1) (h : ∀ k ∈ s, HermiteH p m w (f k)) :
    HermiteH p m w (∑ k ∈ s, f k) :=
  Finset.sum_induction f (HermiteH p m w) (fun _ _ => memUnionSupportAdd) (hermiteCondGtAdd w) h
/-- 用归纳法证明HermiteH。 -/
private lemma succPowSucc_9 {ι S : Type} [CommRing S] {w : ℕ} {P : psIdl S fun _ : ι => m + 1}
    (hP : HermiteH p m w P) (k : ℕ) : HermiteH p m (k * w) (P ^ k) := by
  induction k with
  | zero => intro a _; simp
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact memAddSupportMul ih hP
/-- 用归纳法证明HermiteH。 -/
private lemma sumMemProd_3 {ι S γ : Type} [CommRing S] (s : Finset γ) (w : γ → ℕ)
    (f : γ → psIdl S fun _ : ι => m + 1) (h : ∀ k ∈ s, HermiteH p m (w k) (f k)) :
    HermiteH p m (∑ k ∈ s, w k) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro a _; simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.prod_insert hk]
    exact memAddSupportMul (h k (Finset.mem_insert_self k s))
      (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))
/-- 改写后证明和式恒等式。 -/
private lemma finsuppEqInl {ι : Type} (a : inrE (fun _ : ι => m + 1) →₀ ℕ) :
    Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => depAux_2 p m v.1.2) a =
      ∑ v ∈ a.support, a v * depAux_2 p m v.1.2 := by
  rw [Finsupp.weight_apply, Finsupp.sum]; rfl
/-- 由整数约束推出depAux_2为正。 -/
private lemma valuePos_35 [Fact p.Prime] {j : ℕ} (hj : j < m + 1) : 0 < depAux_2 p m j :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by omega)
/-- 改写后证明HermiteH。 -/
private lemma addGt_23 {ι S : Type} [CommRing S] (v : inrE fun _ : ι => m + 1) :
    HermiteH p m (depAux_2 p m v.1.2) (X v : psIdl S fun _ : ι => m + 1) := by
  classical
  intro a ha
  have ha' := support_monomial_subset (s := Finsupp.single v 1) (a := (1 : S)) ha
  rw [Finset.mem_singleton] at ha'
  subst ha'
  simp [finsuppEqInl]
/-- 改写后证明HermiteH。 -/
private lemma memSupportIffConstantCoeffEq [Fact p.Prime] {ι S : Type} [CommRing S] {P : psIdl S fun _ : ι => m + 1}
    (h : constantCoeff P = 0) : HermiteH p m 1 P := by
  classical
  intro a ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [mem_support_iff] at ha
    exact ha (by rw [← h, constantCoeff_eq])
  obtain ⟨v, hvAux⟩ := Finsupp.ne_iff.mp ha0
  have hv' : v ∈ a.support := Finsupp.mem_support_iff.mpr hvAux
  rw [finsuppEqInl]
  refine le_trans ?_ (Finset.single_le_sum (f := fun v => a v * depAux_2 p m v.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hvAux (valuePos_35 v.2).ne')
/-- 改写后证明HermiteH。 -/
private lemma aevalXSumMembership {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : inrE fun _ : ι => m + 1) : HermiteH p m (depAux_2 p m v.1.2) (degNeEval p m J (X v)) := by
  rw [degNeEval, aeval_X]
  exact sumMembership_6 _ _ fun k _ => zeroLe_2 _ (addGt_23 (S := S) ⟨(k, v.1.2), v.2⟩)
/-- 由整数约束推出HermiteH。 -/
private lemma evalAux_15 {κ₁ ι S A : Type} [CommRing S] [CommRing A]
    (φ : A →+* psIdl S fun _ : ι => m + 1) (g : inrE (fun _ : κ₁ => m + 1) → psIdl S fun _ : ι => m + 1)
    (s : ℕ) (hg : ∀ v, HermiteH p m (depAux_2 p m v.1.2 + s) (g v)) {w : ℕ} (hw : 0 < w)
    {P : psIdl A fun _ : κ₁ => m + 1} (hP : HermiteH p m w P) : HermiteH p m (w + s) (eval₂ φ g P) := by
  classical
  rw [P.as_sum, eval₂_sum]
  refine sumMembership_6 _ _ fun d hd => ?_
  rw [eval₂_monomial]
  refine zeroLe_2 _ ?_
  have hDistBound_9 := hP d hd
  have hd0Aux : d ≠ 0 := by rintro rfl; simp at hDistBound_9; omega
  obtain ⟨v0, hv0Aux⟩ := Finsupp.support_nonempty_iff.mpr hd0Aux
  rw [Finsupp.prod]
  refine hermiteCond ?_ (sumMemProd_3 d.support (fun v => d v * (depAux_2 p m v.1.2 + s))
    (fun v => g v ^ d v) fun v _ => succPowSucc_9 (hg v) (d v))
  have h1 : s ≤ ∑ v ∈ d.support, d v * s :=
    le_trans (Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv0Aux)))
      (Finset.single_le_sum (f := fun v => d v * s) (fun _ _ => Nat.zero_le _) hv0Aux)
  rw [finsuppEqInl] at hDistBound_9
  simp only [mul_add, Finset.sum_add_distrib]
  omega
end HermiteH
section Witt
variable [Fact p.Prime]
/-- 用外延性验证和式恒等式。 -/
private lemma wittVectorEq_70 {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : ∀ i ≤ j, a.coeff i = a'.coeff i) :
    WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a' := by
  ext i; simp only [WittVector.coeff_truncate]; exact h i (by omega)
/-- 化简后证明系数恒等式。 -/
private lemma coeffEq_105 {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a') :
    a.coeff j = a'.coeff j := by
  have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, Nat.lt_succ_self j⟩ z) h
  simpa [WittVector.coeff_truncate] using this
/-- 改写后证明系数恒等式。 -/
private lemma coeffEq_109 {R : Type} [CommRing R] (a b : WittVector p R) {j : ℕ}
    (h : ∀ i ≤ j, b.coeff i = 0) : (a - b).coeff j = a.coeff j := by
  apply coeffEq_105
  have hb : WittVector.truncate (j + 1) b = WittVector.truncate (j + 1) 0 :=
    wittVectorEq_70 fun i hi => by rw [h i hi, WittVector.zero_coeff]
  rw [map_sub, hb, map_zero, sub_zero]
omit [Fact p.Prime] in
/-- 由整数约束推出系数恒等式。 -/
private lemma aevalIdEqZero {ι S : Type} [CommRing S] (k : ι) {j : ℕ} (hj : j < m + 1) :
    (aevalId p (fun _ : ι => m + 1) S k).coeff j = X ⟨(k, j), hj⟩ := by
  simp [aevalId, WittVector.coeff_mk, show j ≤ m by omega]
/-- 改写后证明系数恒等式。 -/
private lemma powerSeriesEq {ι S : Type} [CommRing S] (x : ι → WittVector p S)
    (f : MvPolynomial ι (WittVector p S)) :
    (eval x f).coeff 0 = eval₂ WittVector.constantCoeff (fun l => (x l).coeff 0) f := by
  change WittVector.constantCoeff (eval₂ (RingHom.id _) x f) = _
  rw [eval₂_comp_left]; rfl
end Witt
section Newton
variable [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p]
omit [Fact p.Prime] in
/-- 用反证法证明constantCoeff为零。 -/
private lemma constantCoeffEqZero {ι S : Type} [CommRing S] {w : ℕ} (hw : 0 < w)
    {P : psIdl S fun _ : ι => m + 1} (h : HermiteH p m w P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra h'
  have := h 0 (mem_support_iff.mpr h')
  simp at this
  omega
/-- 逐点验证HermiteH。 -/
private lemma coeffAux_18 (pAux : PrimeCharPCond_4) {κ : Type} (s : ℕ)
    (a b : WittVector p (psIdl Ω fun _ : κ => m + 1))
    (ha : ∀ j ≤ m, HermiteH p m (depAux_2 p m j + s) (a.coeff j))
    (hb : ∀ j ≤ m, HermiteH p m (depAux_2 p m j + s) (b.coeff j)) (j : ℕ) (hj : j ≤ m) :
    HermiteH p m (depAux_2 p m j + 1 + s) ((a + b).coeff j - a.coeff j - b.coeff j) := by
  classical
  have hj1 : j < m + 1 := by omega
  obtain ⟨h1, h2⟩ := pAux p m Ω (Fin 2) (Fin 2) 0 fun l k => if l = k then 1 else 0
  have hz : (fun l => WittVector.map (C : Ω →+* psIdl Ω fun _ : Fin 2 => m + 1)
      ((0 : Pt p (Fin 2) Ω) l) + ∑ k, WittVector.teichmuller p
        (C (if l = k then (1 : Ω) else 0)) * aevalId p (fun _ : Fin 2 => m + 1) Ω k) =
      aevalId p (fun _ : Fin 2 => m + 1) Ω := by
    funext l
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  rw [hz] at h1
  have h3 : HermiteH p m (depAux_2 p m j + 1)
      ((eval₂ (WittVector.map C) (aevalId p (fun _ : Fin 2 => m + 1) Ω) (X 0 + X 1) -
        WittVector.map C (eval (0 : Pt p (Fin 2) Ω) (X 0 + X 1))).coeff j -
        degNeEval p m (fun (_ : Unit) k => ∑ l,
          (eval (0 : Pt p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
            (if l = k then (1 : Ω) else 0)) (X ⟨((), j), hj1⟩)) :=
    h2 _ h1 Unit (fun _ => X 0 + X 1) ⟨((), j), hj1⟩
  have h4 : HermiteH p m (depAux_2 p m j + 1)
      ((aevalId p (fun _ : Fin 2 => m + 1) Ω 0 + aevalId p (fun _ : Fin 2 => m + 1) Ω 1).coeff j -
        (X ⟨(0, j), hj1⟩ + X ⟨(1, j), hj1⟩)) := by
    have hcol : ∀ k : Fin 2, (∑ l, (eval (0 : Pt p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
        (if l = k then (1 : Ω) else 0)) = 1 := by
      intro k; fin_cases k <;> simp [pderiv_X]
    convert h3 using 2
    · simp
    · rw [degNeEval]
      refine Eq.symm ((aeval_X _ _).trans ?_)
      simp only [hcol, one_pow, map_one, one_mul, Fin.sum_univ_two]
  set g : inrE (fun _ : Fin 2 => m + 1) → psIdl Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 = 0 then a.coeff v.1.2 else b.coeff v.1.2 with hg
  have hgA : ∀ v, HermiteH p m (depAux_2 p m v.1.2 + s) (g v) := fun v => by
    have : v.1.2 < m + 1 := v.2
    simp only [hg]
    split_ifs
    · exact ha _ (by omega)
    · exact hb _ (by omega)
  have h5 := evalAux_15 C g s hgA (by omega) h4
  have hu : ∀ (k : Fin 2) (c : WittVector p (psIdl Ω fun _ : κ => m + 1)),
      (∀ i (hi : i < m + 1), g ⟨(k, i), hi⟩ = c.coeff i) →
      WittVector.truncate (j + 1) (WittVector.map (eval₂Hom C g)
        (aevalId p (fun _ : Fin 2 => m + 1) Ω k)) = WittVector.truncate (j + 1) c := by
    intro k c hc
    apply wittVectorEq_70
    intro i hi
    rw [WittVector.map_coeff, aevalIdEqZero k (by omega), coe_eval₂Hom]
    exact (eval₂_X _ _ _).trans (hc i (by omega))
  have hsum : eval₂ C g ((aevalId p (fun _ : Fin 2 => m + 1) Ω 0 +
      aevalId p (fun _ : Fin 2 => m + 1) Ω 1).coeff j) = (a + b).coeff j := by
    rw [← coe_eval₂Hom, ← WittVector.map_coeff]
    apply coeffEq_105
    rw [map_add, map_add, map_add, hu 0 a (fun i hi => by simp [hg]),
      hu 1 b (fun i hi => by simp [hg])]
  have e0 : eval₂ C g (X ⟨(0, j), hj1⟩) = a.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  have e1 : eval₂ C g (X ⟨(1, j), hj1⟩) = b.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  convert h5 using 1
  simp only [eval₂_sub, eval₂_add, e0, e1, hsum]
  ring
omit [CharP Ω p] in
/-- 逐点验证系数恒等式。 -/
private lemma powerSeriesEq_8 {ι κ : Type} (x : Pt p ι Ω)
    (x' : Pt p ι (psIdl Ω fun _ : κ => m + 1))
    (hx : ∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0)
    (f : MvPolynomial ι (WittVector p Ω)) :
    constantCoeff ((eval x' (f.map (WittVector.map C))).coeff 0) = (eval x f).coeff 0 := by
  rw [powerSeriesEq, powerSeriesEq, eval₂_map, eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun a => by simp [WittVector.map_coeff]
  · funext l; simp [hx]
omit [CharP Ω p] in
/-- 由整数约束推出系数恒等式。 -/
private lemma constantCoeffEqCoeff_3 {ι κ : Type} [Fintype κ] {x : Pt p ι Ω} {J : ι → κ → Ω}
    {x' : Pt p ι (psIdl Ω fun _ : κ => m + 1)} (h : EffectiveCurveHeights p m x J x') (l : ι) :
    constantCoeff ((x' l).coeff 0) = (x l).coeff 0 := by
  have h0 : HermiteH p m (depAux_2 p m 0 + 1)
      ((x' l - WittVector.map C (x l)).coeff 0 - degNeEval p m J (X ⟨(l, 0), Nat.succ_pos m⟩)) :=
    h ⟨(l, 0), Nat.succ_pos m⟩
  have e0 := constantCoeffEqZero (by omega) h0
  have e1 := constantCoeffEqZero (valuePos_35 (p := p) (m := m) (j := 0) (Nat.succ_pos m))
    (aevalXSumMembership (S := Ω) J ⟨(l, 0), Nat.succ_pos m⟩)
  have e2 : (x' l - WittVector.map C (x l)).coeff 0 = (x' l).coeff 0 - C ((x l).coeff 0) := by
    simpa [WittVector.map_coeff] using
      map_sub WittVector.constantCoeff (x' l) (WittVector.map C (x l))
  rw [map_sub, e1, sub_zero, e2, map_sub, constantCoeff_C] at e0
  exact sub_eq_zero.mp e0
/-- 改写后证明所需的M存在。 -/
private lemma idealOfVarsEq {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (D : ι → ι → F)
    (h : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * D i l = 0) → v = 0) :
    ∃ M : ι → ι → F, (∀ l k, k ∈ T → M l k = 0) ∧
      ∀ i ∉ T, ∀ k ∉ T, ∑ l, D i l * M l k = if i = k then 1 else 0 := by
  classical
  let A : Matrix ι ι F := Matrix.of fun i l => if i ∈ T then (if i = l then 1 else 0) else D i l
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hvAux
    have hv' : ∀ i, (A.mulVec v) i = 0 := fun i => congrFun hvAux i
    apply h v
    · intro l hl; have := hv' l; simpa [A, Matrix.mulVec, dotProduct, hl] using this
    · intro i hi; have := hv' i; simpa [A, Matrix.mulVec, dotProduct, hi, mul_comm] using this
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  choose w hw using fun k : ι => hsurj (fun i => if i = k then (1 : F) else 0)
  refine ⟨fun l k => if k ∈ T then 0 else w k l, fun l k hk => by simp [hk],
    fun i hi k hk => ?_⟩
  have := congrFun (hw k) i
  simpa [A, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hi, hk] using this
end Newton
section Step
variable [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p]
/-- 由整数约束推出所需的x'存在。 -/
private lemma evalBoundAux_10 (pAux : PrimeCharPCond_4) {ι κ : Type} [Fintype ι] [Fintype κ] (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : Pt p ι Ω) (J : ι → κ → Ω)
    (hz : ∀ i ∉ T, rowAux (m + 1) (eval x (ρ i)) 0)
    (hJA : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) :
    ∃ x' : Pt p ι (psIdl Ω fun _ : κ => m + 1), EffectiveCurveHeights p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
      HermiteH p m (depAux_2 p m j + 1) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
  obtain ⟨h1, h2⟩ := pAux p m Ω ι κ x J
  refine ⟨_, h1, fun i hi j hj => ?_⟩
  have hj1 : j < m + 1 := by omega
  have h : HermiteH p m (depAux_2 p m j + 1)
      ((eval₂ (WittVector.map C) _ (ρ i) - WittVector.map C (eval x (ρ i))).coeff j -
        degNeEval p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
          (X ⟨(i, j), hj1⟩)) := h2 _ h1 ι ρ ⟨(i, j), hj1⟩
  have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hlinAux : degNeEval p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
      (X ⟨(i, j), hj1⟩) = 0 := by
    rw [degNeEval]
    refine (aeval_X _ _).trans ?_
    simp [hJA i hi, zero_pow hp0]
  rw [hlinAux, sub_zero, coeffEq_109] at h
  · exact h
  · intro i' hi'
    rw [WittVector.map_coeff, hz i hi i' (by omega), WittVector.zero_coeff, map_zero]
/-- 分情形证明所需的x''存在。 -/
private lemma xLeEval (pAux : PrimeCharPCond_4) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : Pt p ι Ω) (J : ι → κ → Ω)
    (M : ι → ι → Ω) (hLogLePow_14 : ∀ l k, k ∈ T → M l k = 0)
    (hM : ∀ i ∉ T, ∀ k ∉ T,
      ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * M l k = if i = k then 1 else 0)
    (s : ℕ) (hs : 1 ≤ s) (x' : Pt p ι (psIdl Ω fun _ : κ => m + 1)) (hx' : EffectiveCurveHeights p m x J x')
    (hE : ∀ i ∉ T, ∀ j ≤ m,
      HermiteH p m (depAux_2 p m j + s) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)) :
    ∃ x'' : Pt p ι (psIdl Ω fun _ : κ => m + 1), EffectiveCurveHeights p m x J x'' ∧ ∀ i ∉ T, ∀ j ≤ m,
      HermiteH p m (depAux_2 p m j + (s + 1))
        ((eval₂ (WittVector.map C) x'' (ρ i)).coeff j) := by
  set E : ι → WittVector p (psIdl Ω fun _ : κ => m + 1) :=
    fun i => eval₂ (WittVector.map C) x' (ρ i) with hBall2
  have hEImpl : ∀ i ∉ T, ∀ j ≤ m, HermiteH p m (depAux_2 p m j + s) ((E i).coeff j) := hE
  set c : inrE (fun _ : ι => m + 1) → psIdl Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 ∈ T then 0 else -(E v.1.1).coeff v.1.2 with hc
  have hCNotMemAdjoin : ∀ v, HermiteH p m (depAux_2 p m v.1.2 + s) (c v) := by
    intro v
    have hvAux : v.1.2 < m + 1 := v.2
    simp only [hc]
    split_ifs with h
    · exact hermiteCondGtAdd _
    · exact supportNeg (hEImpl _ h _ (by omega))
  have hMatrixNeHA : ∀ k j (hj1 : j < m + 1), HermiteH p m (depAux_2 p m j + s) (c ⟨(k, j), hj1⟩) :=
    fun k j hj1 => hCNotMemAdjoin _
  set σ : (psIdl (psIdl Ω fun _ : κ => m + 1) fun _ : ι => m + 1) →+* psIdl Ω fun _ : κ => m + 1 :=
    eval₂Hom (RingHom.id _) c with hσ
  have hMulEqSubMem : ∀ {w : ℕ} (_ : 0 < w) {P : psIdl (psIdl Ω fun _ : κ => m + 1) fun _ : ι => m + 1},
      HermiteH p m w P → HermiteH p m (w + s) (σ P) :=
    fun hw _ hP => evalAux_15 (RingHom.id _) c s hCNotMemAdjoin hw hP
  have bijOnAux_6 : ∀ y : WittVector p (psIdl Ω fun _ : κ => m + 1),
      WittVector.map σ (WittVector.map C y) = y := fun y =>
    WittVector.ext fun n => by simp [WittVector.map_coeff, hσ]
  have hAddGt_3 : ∀ (K : ι → ι → psIdl Ω fun _ : κ => m + 1) (l : ι) (j : ℕ) (hj : j < m + 1),
      σ (degNeEval p m K (X ⟨(l, j), hj⟩)) = ∑ k, K l k ^ p ^ j * c ⟨(k, j), hj⟩ := by
    intro K l j hj
    rw [degNeEval]
    refine (congrArg σ (aeval_X _ _)).trans ?_
    simp only [hσ, map_sum, map_mul, coe_eval₂Hom, eval₂_C, RingHom.id_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (eval₂_X _ _ _)
  set J' : ι → ι → psIdl Ω fun _ : κ => m + 1 := fun l k => C (M l k) with hJ'
  set algebraicNumbers_3 : ι → MvPolynomial ι (WittVector p (psIdl Ω fun _ : κ => m + 1)) :=
    fun i => (ρ i).map (WittVector.map C) with hRStrictBound
  obtain ⟨h3, hY⟩ := pAux p m (psIdl Ω fun _ : κ => m + 1) ι ι x' J'
  set powBdA2 : Pt p ι (psIdl (psIdl Ω fun _ : κ => m + 1) fun _ : ι => m + 1) :=
    fun l => WittVector.map C (x' l) + ∑ k, WittVector.teichmuller p (C (J' l k)) *
      aevalId p (fun _ : ι => m + 1) (psIdl Ω fun _ : κ => m + 1) k with hx3
  set G : ι → ι → psIdl Ω fun _ : κ => m + 1 :=
    fun i k => ∑ l, (eval x' (pderiv l (algebraicNumbers_3 i))).coeff 0 * J' l k with hG
  have hY' : EffectiveCurveHeights p m (fun i => eval x' (algebraicNumbers_3 i)) G
      (fun i => eval₂ (WittVector.map C) powBdA2 (algebraicNumbers_3 i)) := hY powBdA2 h3 ι algebraicNumbers_3
  have hx0 := constantCoeffEqCoeff_3 hx'
  refine ⟨fun l => WittVector.map σ (powBdA2 l), ?_, ?_⟩
  ·
    have hδ : ∀ l, ∀ j ≤ m,
        HermiteH p m (depAux_2 p m j + s) ((WittVector.map σ (powBdA2 l) - x' l).coeff j) := by
      intro l j hj
      have hj1 : j < m + 1 := by omega
      have h : HermiteH p m (depAux_2 p m j + 1)
          ((powBdA2 l - WittVector.map C (x' l)).coeff j - degNeEval p m J' (X ⟨(l, j), hj1⟩)) :=
        h3 ⟨(l, j), hj1⟩
      have e1 : (WittVector.map σ (powBdA2 l) - x' l).coeff j =
          σ ((powBdA2 l - WittVector.map C (x' l)).coeff j - degNeEval p m J' (X ⟨(l, j), hj1⟩)) +
            σ (degNeEval p m J' (X ⟨(l, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, bijOnAux_6]
      rw [e1, hAddGt_3]
      refine memUnionSupportAdd (hermiteCond (by omega) (hMulEqSubMem (by omega) h)) ?_
      exact sumMembership_6 _ _ fun k _ => zeroLe_2 _ (hMatrixNeHA _ _ _)
    intro v
    obtain ⟨⟨l, j⟩, hj1⟩ := v
    have hCardEqMulLeMul_2 : j < m + 1 := hj1
    have hj : j ≤ m := by omega
    change HermiteH p m (depAux_2 p m j + 1)
      ((WittVector.map σ (powBdA2 l) - WittVector.map C (x l)).coeff j -
        degNeEval p m J (X ⟨(l, j), hj1⟩))
    have ha : ∀ j ≤ m, HermiteH p m (depAux_2 p m j + 0)
        ((x' l - WittVector.map C (x l)).coeff j) := fun j hj => by
      have hj2 : j < m + 1 := by omega
      have h : HermiteH p m (depAux_2 p m j + 1)
          ((x' l - WittVector.map C (x l)).coeff j - degNeEval p m J (X ⟨(l, j), hj2⟩)) :=
        hx' ⟨(l, j), hj2⟩
      have h' : HermiteH p m (depAux_2 p m j) (degNeEval p m J (X ⟨(l, j), hj2⟩)) := aevalXSumMembership J _
      simpa using memUnionSupportAdd (hermiteCond (by omega) h) h'
    have hsum := coeffAux_18 pAux 0 (x' l - WittVector.map C (x l))
      (WittVector.map σ (powBdA2 l) - x' l) ha (fun j hj => hermiteCond (by omega) (hδ l j hj)) j hj
    have e2 : WittVector.map σ (powBdA2 l) - WittVector.map C (x l) =
        (x' l - WittVector.map C (x l)) + (WittVector.map σ (powBdA2 l) - x' l) := by ring
    have h : HermiteH p m (depAux_2 p m j + 1)
        ((x' l - WittVector.map C (x l)).coeff j - degNeEval p m J (X ⟨(l, j), hj1⟩)) :=
      hx' ⟨(l, j), hj1⟩
    rw [e2]
    have e3A : ((x' l - WittVector.map C (x l)) + (WittVector.map σ (powBdA2 l) - x' l)).coeff j -
        degNeEval p m J (X ⟨(l, j), hj1⟩) =
        ((((x' l - WittVector.map C (x l)) + (WittVector.map σ (powBdA2 l) - x' l)).coeff j -
          (x' l - WittVector.map C (x l)).coeff j - (WittVector.map σ (powBdA2 l) - x' l).coeff j) +
          ((x' l - WittVector.map C (x l)).coeff j - degNeEval p m J (X ⟨(l, j), hj1⟩))) +
          (WittVector.map σ (powBdA2 l) - x' l).coeff j := by ring
    rw [e3A]
    exact memUnionSupportAdd (memUnionSupportAdd (by simpa using hsum) h) (hermiteCond (by omega) (hδ l j hj))
  ·
    intro i hi
    have hring : ((WittVector.map σ).comp (WittVector.map C)).comp
        (WittVector.map (C : Ω →+* psIdl Ω fun _ : κ => m + 1)) = WittVector.map C :=
      RingHom.ext fun (a : WittVector p Ω) => WittVector.ext fun n => by
        simp [WittVector.map_coeff, hσ]
    have hvalAux : eval₂ (WittVector.map C) (fun l => WittVector.map σ (powBdA2 l)) (ρ i) =
        WittVector.map σ (eval₂ (WittVector.map C) powBdA2 (algebraicNumbers_3 i)) := by
      rw [eval₂_comp_left, hRStrictBound]
      simp only
      rw [eval₂_map, hring]
      rfl
    set Y := eval₂ (WittVector.map C) powBdA2 (algebraicNumbers_3 i) with hAlgebraMapEqAeval
    have hEi : eval x' (algebraicNumbers_3 i) = E i := by simp only [hRStrictBound, hBall2]; rw [eval_map]
    have hcc : ∀ k, constantCoeff (G i k) = if k ∈ T then 0 else if i = k then 1 else 0 := by
      intro k
      have hD : ∀ l, constantCoeff ((eval x' (pderiv l (algebraicNumbers_3 i))).coeff 0) =
          (eval x (pderiv l (ρ i))).coeff 0 := by
        intro l
        simp only [hRStrictBound]
        rw [pderiv_map]
        exact powerSeriesEq_8 x x' hx0 _
      simp only [hG, hJ', map_sum, map_mul, constantCoeff_C, hD]
      by_cases hk : k ∈ T
      · simp [hk, hLogLePow_14 _ _ hk]
      · simpa [hk] using hM i hi k hk
    have hd : ∀ j (hj1 : j < m + 1), HermiteH p m (depAux_2 p m j + (s + 1))
        ((E i).coeff j + (WittVector.map σ Y - E i).coeff j) := by
      intro j hj1
      have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      have h : HermiteH p m (depAux_2 p m j + 1)
          ((Y - WittVector.map C (eval x' (algebraicNumbers_3 i))).coeff j - degNeEval p m G (X ⟨(i, j), hj1⟩)) :=
        hY' ⟨(i, j), hj1⟩
      rw [hEi] at h
      have e1 : (WittVector.map σ Y - E i).coeff j =
          σ ((Y - WittVector.map C (E i)).coeff j - degNeEval p m G (X ⟨(i, j), hj1⟩)) +
            σ (degNeEval p m G (X ⟨(i, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, bijOnAux_6]
      have hMvPolyEqZero : ∀ k, G i k ^ p ^ j = C (constantCoeff (G i k)) ^ p ^ j +
          (G i k - C (constantCoeff (G i k))) ^ p ^ j := by
        intro k; rw [← add_pow_char_pow]; congr 1; ring
      have hOneBd24 : ∑ k, C (constantCoeff (G i k)) ^ p ^ j * c ⟨(k, j), hj1⟩ =
          -(E i).coeff j := by
        rw [Finset.sum_eq_single i]
        · rw [hcc]; simp [hi, hc]
        · intro k _ hk
          rw [hcc]
          by_cases hkT : k ∈ T
          · simp [hkT, hc]
          · simp [hkT, Ne.symm hk, zero_pow hp0]
        · intro h'; exact absurd (Finset.mem_univ i) h'
      have hOneBound_31 : HermiteH p m (depAux_2 p m j + (s + 1))
          (∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩) := by
        refine sumMembership_6 _ _ fun k _ => ?_
        have hn : HermiteH p m 1 (G i k - C (constantCoeff (G i k))) := memSupportIffConstantCoeffEq (by simp)
        obtain ⟨e, he⟩ : ∃ e, p ^ j = e + 1 :=
          ⟨p ^ j - 1, by have := Nat.pos_of_ne_zero hp0; omega⟩
        have hpowA : HermiteH p m 1 ((G i k - C (constantCoeff (G i k))) ^ p ^ j) := by
          rw [he, pow_succ]; exact zeroLe_2 _ hn
        exact hermiteCond (by omega) (memAddSupportMul hpowA (hMatrixNeHA k j hj1))
      have e3A : ∑ k, G i k ^ p ^ j * c ⟨(k, j), hj1⟩ = -(E i).coeff j +
          ∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩ := by
        rw [← hOneBd24, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [hMvPolyEqZero, add_mul]
      rw [e1, hAddGt_3, e3A]
      have hQ := hermiteCond
        (show depAux_2 p m j + (s + 1) ≤ depAux_2 p m j + 1 + s by omega) (hMulEqSubMem (by omega) h)
      convert memUnionSupportAdd hQ hOneBound_31 using 1
      ring
    intro j hj
    have hj1 : j < m + 1 := by omega
    have hdA : ∀ j ≤ m, HermiteH p m (depAux_2 p m j + s)
        ((WittVector.map σ Y - E i).coeff j) := fun j hj => by
      have := subEqAddNegSupportNeg (hermiteCond (by omega) (hd j (by omega))) (hEImpl i hi j hj)
      simpa using this
    have hcar := coeffAux_18 pAux s (E i) (WittVector.map σ Y - E i) (hEImpl i hi) hdA j hj
    rw [hvalAux]
    have e5 : WittVector.map σ Y = E i + (WittVector.map σ Y - E i) := by ring
    rw [e5]
    convert memUnionSupportAdd (hermiteCond (by omega) hcar) (hd j hj1) using 1
    ring
end Step
/-- 用归纳法证明ArithCond_51。 -/
theorem aevalCoeff_2 : ArithCond_51 := by
  intro pAux p _ m t Ω ι κ _ _ _ _ T ρ x J hz hEt hJA
  classical
  have hD : ∀ i l, aeval (fun l => (x l).coeff 0)
      (pderiv l ((ρ i).map WittVector.constantCoeff)) = (eval x (pderiv l (ρ i))).coeff 0 := by
    intro i l
    rw [pderiv_map, powerSeriesEq, aeval_def, eval₂_map, Algebra.algebraMap_self,
      RingHom.id_comp]
  obtain ⟨M, hLogLePow_14, hM⟩ := idealOfVarsEq T (fun i l => (eval x (pderiv l (ρ i))).coeff 0)
    fun v hvT hvAux => hEt.2 v hvT fun i hi => by simpa only [hD] using hvAux i hi
  have key : ∀ s, 1 ≤ s → ∃ x' : Pt p ι (psIdl Ω fun _ : κ => m + 1), EffectiveCurveHeights p m x J x' ∧
      ∀ i ∉ T, ∀ j ≤ m, HermiteH p m (depAux_2 p m j + s)
        ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact evalBoundAux_10 pAux T ρ x J hz hJA
    | succ s hs ih =>
      obtain ⟨x', h1, h2⟩ := ih
      exact xLeEval pAux T ρ x J M hLogLePow_14 hM s hs x' h1 h2
  obtain ⟨x', h1, h2⟩ := key (t + 1) (by omega)
  exact ⟨x', h1, fun i hi j hj => hermiteCond (by omega) (h2 i hi j hj)⟩
end Arithmetic.V.SubIffFam
end
end
end

/- P.M44801 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
section initAux_5
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R]
omit hp in
/-- 化简后证明系数恒等式。 -/
private theorem wittVectorEqCoeff_7 (x : WittVector p R) (n i : ℕ) :
    (WittVector.init n x).coeff i = if i < n then x.coeff i else 0 := by
  simp [WittVector.init, WittVector.select, WittVector.coeff_mk]
/-- 用归纳法证明幂恒等式。 -/
private theorem wittVectorEq_16 (a b : WittVector p R) (n : ℕ) :
    WittVector.verschiebung^[n] (a + b) =
      WittVector.verschiebung^[n] a + WittVector.verschiebung^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]
/-- 逐点定义wittVector_37。 -/
private def wittVector_37 (n : ℕ) (x : WittVector p R) : WittVector p R :=
  WittVector.mk p fun i => x.coeff (i + n)
/-- 用外延性验证幂恒等式。 -/
private theorem xEqWittVector (x : WittVector p R) (n : ℕ) :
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
/-- 改写后证明系数恒等式。 -/
private theorem wittVectorEqCoeff_19 (x γ : WittVector p R) (n : ℕ) :
    (x + WittVector.verschiebung^[n] γ).coeff n = x.coeff n + γ.coeff 0 := by
  conv_lhs => rw [xEqWittVector x n]
  rw [add_assoc, ← wittVectorEq_16, WittVector.coeff_add_of_disjoint]
  · simp only [wittVectorEqCoeff_7, lt_irrefl, ↓reduceIte, zero_add]
    have := WittVector.iterate_verschiebung_coeff (wittVector_37 n x + γ) n 0
    rw [zero_add] at this
    rw [this, WittVector.add_coeff_zero, wittVector_37, WittVector.coeff_mk, zero_add]
  · intro k
    rw [wittVectorEqCoeff_7]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl
/-- 整理多项式得系数恒等式。 -/
private theorem coeffEq_112 (a b : WittVector p R) (n : ℕ) :
    (a + b).coeff n = a.coeff n + b.coeff n +
      (WittVector.init n a + WittVector.init n b).coeff n := by
  have hV := wittVectorEq_16 (wittVector_37 n a) (wittVector_37 n b) n
  have e : a + b = (WittVector.init n a + WittVector.init n b) +
      WittVector.verschiebung^[n] (wittVector_37 n a + wittVector_37 n b) := by
    conv_lhs => rw [xEqWittVector a n, xEqWittVector b n]
    rw [hV]; ring
  rw [e, wittVectorEqCoeff_19, WittVector.add_coeff_zero]
  simp only [wittVector_37, WittVector.coeff_mk, zero_add]
  ring
/-- 化简后证明系数恒等式。 -/
private theorem coeffEqWittVector (a b : WittVector p R) (n : ℕ) :
    (a + b).coeff n = (WittVector.init (n + 1) a + WittVector.init (n + 1) b).coeff n := by
  have h := congrArg (fun z => WittVector.coeff z n) (WittVector.init_add a b (n + 1))
  simp only [wittVectorEqCoeff_7, Nat.lt_succ_self, ↓reduceIte] at h
  exact h
/-- 化简后证明系数恒等式。 -/
private theorem coeffEqWittVector_2 (a b : WittVector p R) (n : ℕ) :
    (a * b).coeff n = (WittVector.init (n + 1) a * WittVector.init (n + 1) b).coeff n := by
  have h := congrArg (fun z => WittVector.coeff z n) (WittVector.init_mul a b (n + 1))
  simp only [wittVectorEqCoeff_7, Nat.lt_succ_self, ↓reduceIte] at h
  exact h
variable [CharP R p]
/-- 用归纳法证明系数恒等式。 -/
private theorem wittVectorEqCoeff_12 (t : R) (g : WittVector p R) (n : ℕ) :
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
end initAux_5
section Weights
variable {p : ℕ} {m : ℕ} {ι S : Type} [CommRing S]
/-- 由Nat.zero_le推出HermiteH。 -/
private theorem zeroLe_4 (P : psIdl S fun _ : ι => m + 1) : HermiteH p m 0 P :=
  fun _ _ => Nat.zero_le _
/-- 由ha推出HermiteH。 -/
private theorem HermiteH.mono {e e' : ℕ} {P : psIdl S fun _ : ι => m + 1} (h : e' ≤ e)
    (hP : HermiteH p m e P) : HermiteH p m e' P :=
  fun a ha => h.trans (hP a ha)
/-- 化简后证明HermiteH。 -/
private theorem hermiteCondGtAddShift (e : ℕ) : HermiteH p m e (0 : psIdl S fun _ : ι => m + 1) := by
  simp [HermiteH]
/-- 由ha推出HermiteH。 -/
private theorem HermiteH.add {e : ℕ} {P Q : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m e P)
    (hQ : HermiteH p m e Q) : HermiteH p m e (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  · exact hP a h
  · exact hQ a h
/-- 改写后证明HermiteH。 -/
private theorem HermiteH.mul {e e' : ℕ} {P Q : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m e P)
    (hQ : HermiteH p m e' Q) : HermiteH p m (e + e') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)
/-- 用归纳法证明HermiteH。 -/
private theorem HermiteH.pow {e : ℕ} {P : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m e P) (n : ℕ) :
    HermiteH p m (n * e) (P ^ n) := by
  induction n with
  | zero => simpa using zeroLe_4 (p := p) (1 : psIdl S fun _ : ι => m + 1)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hP
/-- 化简后证明HermiteH。 -/
private theorem HermiteH.pivotA {e : ℕ} (Q : psIdl S fun _ : ι => m + 1) {P : psIdl S fun _ : ι => m + 1}
    (hP : HermiteH p m e P) : HermiteH p m e (Q * P) := by
  simpa using (zeroLe_4 (p := p) Q).mul hP
/-- 化简后证明HermiteH。 -/
private theorem HermiteH.zXH {e : ℕ} {P : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m e P)
    (Q : psIdl S fun _ : ι => m + 1) : HermiteH p m e (P * Q) := by
  simpa using hP.mul (zeroLe_4 (p := p) Q)
/-- 用归纳法证明HermiteH。 -/
private theorem sumMembership_6Shift {α : Type} {e : ℕ} (s : Finset α) (f : α → psIdl S fun _ : ι => m + 1)
    (h : ∀ i ∈ s, HermiteH p m e (f i)) : HermiteH p m e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hermiteCondGtAddShift (p := p) (m := m) (ι := ι) (S := S) e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 改写后证明HermiteH。 -/
private theorem addGt_23Shift (v : inrE fun _ : ι => m + 1) :
    HermiteH p m (depAux_2 p m v.1.2) (X v : psIdl S fun _ : ι => m + 1) := by
  intro a ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [Finsupp.weight_apply]
variable (p m) in
/-- 逐点定义evalIff。 -/
private def evalIff : (psIdl S fun _ : ι => m + 1) →ₐ[S] Polynomial (psIdl S fun _ : ι => m + 1) :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ depAux_2 p m v.1.2
/-- 改写后证明evalIff恒等式。 -/
private theorem evalIffEqPoly (u : inrE (fun _ : ι => m + 1) →₀ ℕ) (a : S) :
    evalIff p m (monomial u a) = Polynomial.C (monomial u a) *
      Polynomial.X ^ Finsupp.weight (fun v => depAux_2 p m v.1.2) u := by
  rw [evalIff, aeval_monomial, monomial_eq]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.weight_apply, Finsupp.sum, map_mul, map_prod, map_pow, smul_eq_mul]
  rw [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, mul_assoc]
  congr 3
  exact Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _
/-- 用归纳法证明系数恒等式。 -/
private theorem aevalEqHomogComponent (P : psIdl S fun _ : ι => m + 1) (d : ℕ) :
    (evalIff p m P).coeff d = weightedHomogeneousComponent (fun v => depAux_2 p m v.1.2) d P := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [evalIffEqPoly, Polynomial.coeff_C_mul_X_pow, weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial _ _ _ rfl))]
  | add P Q hP hQ => rw [map_add, Polynomial.coeff_add, hP, hQ, map_add]
/-- 用反证法证明HermiteH的等价刻画。 -/
private theorem polynomialIff_3 (e : ℕ) (P : psIdl S fun _ : ι => m + 1) :
    HermiteH p m e P ↔ (Polynomial.X : Polynomial (psIdl S fun _ : ι => m + 1)) ^ e ∣ evalIff p m P := by
  classical
  rw [Polynomial.X_pow_dvd_iff]
  simp_rw [aevalEqHomogComponent]
  constructor
  · intro h d hd
    ext a
    rw [coeff_weightedHomogeneousComponent]
    split_ifs with ha
    · by_contra hNeA
      exact absurd (h a (mem_support_iff.2 (by simpa using hNeA))) (by omega)
    · simp
  · intro h a ha
    by_contra hlt
    have h0 := congrArg (fun P : psIdl S (fun _ : ι => m + 1) => P.coeff a) (h _ (Nat.lt_of_not_le hlt))
    simp only [coeff_weightedHomogeneousComponent, ite_true] at h0
    exact (mem_support_iff.1 ha) (by simpa using h0)
end Weights
section Taylor
/-- 用归纳法证明属于给定集合。 -/
private theorem evalMemMul_2 {A B ι : Type} [CommRing A] [CommRing B] [Fintype ι] (f : A →+* B)
    (x δ : ι → B) (I : Ideal B) (hδ : ∀ l, δ l ∈ I) (F : MvPolynomial ι A) :
    eval₂ f (x + δ) F - eval₂ f x F - ∑ l, eval₂ f x (pderiv l F) * δ l ∈ I * I := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    have e : eval₂ f (x + δ) (P + Q) - eval₂ f x (P + Q) - ∑ l, eval₂ f x (pderiv l (P + Q)) * δ l
        = (eval₂ f (x + δ) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * δ l) +
          (eval₂ f (x + δ) Q - eval₂ f x Q - ∑ l, eval₂ f x (pderiv l Q) * δ l) := by
      simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [e]; exact Ideal.add_mem _ hP hQ
  | mul_X P n hP =>
    set T := eval₂ f (x + δ) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * δ l with hT
    have hsum : ∑ l, eval₂ f x (pderiv l (P * X n)) * δ l =
        (∑ l, eval₂ f x (pderiv l P) * δ l) * x n + eval₂ f x P * δ n := by
      have h1 : ∀ l, eval₂ f x (pderiv l (P * X n)) * δ l =
          eval₂ f x (pderiv l P) * δ l * x n +
            eval₂ f x P * (eval₂ f x (pderiv l (X n)) * δ l) := by
        intro l; rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X]; ring
      simp only [h1, Finset.sum_add_distrib, Finset.sum_mul, ← Finset.mul_sum]
      congr 2
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; rw [pderiv_X_of_ne (Ne.symm hb)]; simp
      · simp
    have e : eval₂ f (x + δ) (P * X n) - eval₂ f x (P * X n) -
        ∑ l, eval₂ f x (pderiv l (P * X n)) * δ l =
          T * x n + (eval₂ f (x + δ) P - eval₂ f x P) * δ n := by
      rw [hsum, hT]; simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hP) (Ideal.mul_mem_mul ?_ (hδ n))
    have hs : ∑ l, eval₂ f x (pderiv l P) * δ l ∈ I :=
      Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hδ l)
    have : eval₂ f (x + δ) P - eval₂ f x P = T + ∑ l, eval₂ f x (pderiv l P) * δ l := by
      rw [hT]; ring
    rw [this]; exact Ideal.add_mem _ (Ideal.mul_le_right hP) hs
end Taylor
section Main
variable {p : ℕ} [hp : Fact p.Prime] {m : ℕ} {S κ : Type} [CommRing S] [CharP S p]
/-- 要求HermiteH。 -/
private def SubgroupEquivBoxPminData (c : ℕ) (h : WittVector p (psIdl S fun _ : κ => m + 1)) : Prop :=
  ∀ i, HermiteH p m (c * p ^ i) (h.coeff i)
/-- 用外延性验证幂的等价刻画。 -/
private theorem wittVectorIff_2 (c : ℕ) (h : WittVector p (psIdl S fun _ : κ => m + 1)) :
    SubgroupEquivBoxPminData c h ↔ ∃ g, WittVector.map (evalIff p m).toRingHom h =
      WittVector.teichmuller p (Polynomial.X ^ c) * g := by
  constructor
  · intro hh
    choose g hg using fun i => (polynomialIff_3 _ _).1 (hh i)
    refine ⟨WittVector.mk p g, ?_⟩
    ext n
    rw [WittVector.map_coeff, wittVectorEqCoeff_12, WittVector.coeff_mk]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hg n, pow_mul]
  · rintro ⟨g, hg⟩ i
    rw [polynomialIff_3]
    have hc := congrArg (fun y => y.coeff i) hg
    simp only [WittVector.map_coeff, wittVectorEqCoeff_12, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hc
    rw [hc, ← pow_mul]
    exact dvd_mul_right _ _
/-- 改写后证明该结论。 -/
private theorem SubgroupEquivBoxPminData.add {c : ℕ} {a b : WittVector p (psIdl S fun _ : κ => m + 1)} (ha : SubgroupEquivBoxPminData c a)
    (hb : SubgroupEquivBoxPminData c b) : SubgroupEquivBoxPminData c (a + b) := by
  obtain ⟨g, hg⟩ := (wittVectorIff_2 c a).1 ha
  obtain ⟨g', hg'⟩ := (wittVectorIff_2 c b).1 hb
  exact (wittVectorIff_2 c _).2 ⟨g + g', by rw [map_add, hg, hg', mul_add]⟩
/-- 整理多项式得该结论。 -/
private theorem SubgroupEquivBoxPminData.pivotA {c : ℕ} {a : WittVector p (psIdl S fun _ : κ => m + 1)} (ha : SubgroupEquivBoxPminData c a)
    (y : WittVector p (psIdl S fun _ : κ => m + 1)) : SubgroupEquivBoxPminData c (y * a) := by
  obtain ⟨g, hg⟩ := (wittVectorIff_2 c a).1 ha
  exact (wittVectorIff_2 c _).2 ⟨WittVector.map (evalIff p m).toRingHom y * g, by rw [map_mul, hg]; ring⟩
/-- 整理多项式得该结论。 -/
private theorem SubgroupEquivBoxPminData.mul {c d : ℕ} {a b : WittVector p (psIdl S fun _ : κ => m + 1)} (ha : SubgroupEquivBoxPminData c a)
    (hb : SubgroupEquivBoxPminData d b) : SubgroupEquivBoxPminData (c + d) (a * b) := by
  obtain ⟨g, hg⟩ := (wittVectorIff_2 c a).1 ha
  obtain ⟨g', hg'⟩ := (wittVectorIff_2 d b).1 hb
  refine (wittVectorIff_2 _ _).2 ⟨g * g', ?_⟩
  rw [map_mul, hg, hg', pow_add, map_mul]
  ring
omit [CharP S p] hp in
/-- 改写后证明WittVector.init。 -/
private theorem wittVectorInit {c n : ℕ} {x : WittVector p (psIdl S fun _ : κ => m + 1)}
    (h : ∀ i < n, HermiteH p m (c * p ^ i) (x.coeff i)) : SubgroupEquivBoxPminData c (WittVector.init n x) := by
  intro i
  rw [wittVectorEqCoeff_7]
  split_ifs with hi
  · exact h i hi
  · exact hermiteCondGtAddShift _
omit [CharP S p] hp in
/-- 由整数约束推出幂的上界。 -/
private theorem powLeDep_3 {i n : ℕ} (h : i ≤ n) : (m + 1 - n) * p ^ i ≤ depAux_2 p m i := by
  rw [depAux_2, mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)
omit [CharP S p] hp in
/-- 改写后证明depAux_2恒等式。 -/
private theorem depEqPow_3 (n : ℕ) : depAux_2 p m n = (m + 1 - n) * p ^ n := by
  rw [depAux_2, mul_comm]
omit [CharP S p] hp in
/-- 由整数约束推出幂的上界。 -/
private theorem powLeDep_4 {i j : ℕ} (h : i < j) : (m + 2 - j) * p ^ i ≤ depAux_2 p m i :=
  le_trans (Nat.mul_le_mul_right _ (by omega : m + 2 - j ≤ m + 1 - (j - 1)))
    (powLeDep_3 (n := j - 1) (by omega))
omit [CharP S p] in
/-- 由整数约束推出和式的上界。 -/
private theorem depLePow_8 {j : ℕ} (hj : j ≤ m) :
    depAux_2 p m j + 1 ≤ (m + 2 - j) * p ^ j := by
  have h1 : m + 2 - j = (m + 1 - j) + 1 := by omega
  have h2 := Nat.one_le_pow j p hp.out.pos
  rw [h1, add_mul, one_mul, depAux_2, mul_comm]
  omega
omit [CharP S p] in
/-- 由整数约束推出和式的上界。 -/
private theorem depLePow_7 {j : ℕ} (hj : j ≤ m) :
    depAux_2 p m j + 1 ≤ ((m + 1 - j) + (m + 1 - j)) * p ^ j :=
  (depLePow_8 hj).trans (Nat.mul_le_mul_right _ (by omega))
variable (p m S κ) in
/-- 逐点定义powerSeriesDualNumber。 -/
private def powerSeriesDualNumber : Ideal (WittVector p (psIdl S fun _ : κ => m + 1)) :=
  { carrier := {h | ∀ i, HermiteH p m (depAux_2 p m i) (h.coeff i)}
  , add_mem' {a b} ha hb n := by
      rw [coeffEqWittVector]
      have hs := (wittVectorInit (c := m + 1 - n) (n := n + 1) (x := a)
        fun i hi => (ha i).mono (powLeDep_3 (n := n) (by omega))).add
        (wittVectorInit (c := m + 1 - n) (n := n + 1) (x := b)
          fun i hi => (hb i).mono (powLeDep_3 (n := n) (by omega)))
      exact (hs n).mono (depEqPow_3 n).le
    zero_mem' n := by rw [WittVector.zero_coeff]; exact hermiteCondGtAddShift _
    smul_mem' y a ha n := by
      rw [smul_eq_mul, coeffEqWittVector_2]
      have hs := (wittVectorInit (c := m + 1 - n) (n := n + 1) (x := a)
        fun i hi => (ha i).mono (powLeDep_3 (n := n) (by omega))).pivotA
          (WittVector.init (n + 1) y)
      exact (hs n).mono (depEqPow_3 n).le }
/-- 分情形证明属于给定集合。 -/
private theorem aMembership_25 {a : WittVector p (psIdl S fun _ : κ => m + 1)}
    (ha : ∀ j ≤ m, HermiteH p m (depAux_2 p m j + 1) (a.coeff j)) : a ∈ powerSeriesDualNumber p m S κ := by
  intro i
  by_cases hi : i ≤ m
  · exact (ha i hi).mono (Nat.le_succ _)
  · rw [depEqPow_3, show m + 1 - i = 0 by omega, zero_mul]; exact zeroLe_4 _
/-- 由hl推出HermiteH。 -/
private theorem depWittVector_2 {a b : WittVector p (psIdl S fun _ : κ => m + 1)}
    (ha : a ∈ powerSeriesDualNumber p m S κ) (hb : b ∈ powerSeriesDualNumber p m S κ) {j : ℕ} (hj : j ≤ m) :
    HermiteH p m (depAux_2 p m j + 1) ((WittVector.init j a + WittVector.init j b).coeff j) := by
  have hl := fun i (hi : i < j) => powLeDep_4 (p := p) (m := m) hi
  have hs := (wittVectorInit (c := m + 2 - j) (n := j) (x := a) fun i hi => (ha i).mono (hl i hi)).add
    (wittVectorInit fun i hi => (hb i).mono (hl i hi))
  exact (hs j).mono (depLePow_8 hj)
/-- 改写后证明HermiteH。 -/
private theorem depCoeff {a b : WittVector p (psIdl S fun _ : κ => m + 1)}
    (ha : a ∈ powerSeriesDualNumber p m S κ) (hb : b ∈ powerSeriesDualNumber p m S κ) {j : ℕ} (hj : j ≤ m) :
    HermiteH p m (depAux_2 p m j + 1) ((a + b).coeff j - (a.coeff j + b.coeff j)) := by
  rw [coeffEq_112, add_sub_cancel_left]
  exact depWittVector_2 ha hb hj
variable (p m S κ) in
/-- 逐点定义idealWittVector。 -/
private def idealWittVector : Ideal (WittVector p (psIdl S fun _ : κ => m + 1)) :=
  { carrier := {h | ∀ j ≤ m, HermiteH p m (depAux_2 p m j + 1) (h.coeff j)}
  , add_mem' {a b} ha hb j hj := by
      rw [coeffEq_112]
      exact ((ha j hj).add (hb j hj)).add (depWittVector_2 (aMembership_25 ha) (aMembership_25 hb) hj)
    zero_mem' j _ := by rw [WittVector.zero_coeff]; exact hermiteCondGtAddShift _
    smul_mem' y a ha j hj := by
      have ha' := aMembership_25 ha
      rw [smul_eq_mul, xEqWittVector a j, mul_add, mul_comm y (WittVector.verschiebung^[j] _),
        WittVector.iterate_verschiebung_mul_left, wittVectorEqCoeff_19, WittVector.mul_coeff_zero]
      have hl := fun i (hi : i < j) => powLeDep_4 (p := p) (m := m) hi
      have hs := (wittVectorInit (c := m + 2 - j) (n := j) (x := a)
        fun i hi => (ha' i).mono (hl i hi)).pivotA y
      refine ((hs j).mono (depLePow_8 hj)).add (HermiteH.zXH ?_ _)
      simpa [wittVector_37] using ha j hj }
/-- 用外延性验证HermiteH。 -/
private theorem depCoeff_2 (A : WittVector p (psIdl S fun _ : κ => m + 1))
    {δ : WittVector p (psIdl S fun _ : κ => m + 1)} (hδ : δ ∈ powerSeriesDualNumber p m S κ) {j : ℕ} (hj : j ≤ m) :
    HermiteH p m (depAux_2 p m j + 1) ((A * δ).coeff j - A.coeff 0 ^ p ^ j * δ.coeff j) := by
  have hA : A * δ = WittVector.init 1 A * δ + WittVector.verschiebung^[1] (wittVector_37 1 A) * δ := by
    rw [← add_mul, ← xEqWittVector]
  have hT : WittVector.init 1 A = WittVector.teichmuller p (A.coeff 0) := by
    ext i
    rw [wittVectorEqCoeff_7]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [WittVector.teichmuller_coeff_zero]
    · rw [ite_eq_right_iff.2 (by omega), WittVector.teichmuller_coeff_pos _ _ _ hi]
  have h1 := depCoeff ((powerSeriesDualNumber p m S κ).mul_mem_left (WittVector.init 1 A) hδ)
    ((powerSeriesDualNumber p m S κ).mul_mem_left (WittVector.verschiebung^[1] (wittVector_37 1 A)) hδ) hj
  rw [← hA, hT, wittVectorEqCoeff_12] at h1
  have h2 : HermiteH p m (depAux_2 p m j + 1)
      ((WittVector.verschiebung^[1] (wittVector_37 1 A) * δ).coeff j) := by
    rw [WittVector.iterate_verschiebung_mul_left]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ (by omega)]
      exact hermiteCondGtAddShift _
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, coeffEqWittVector_2]
      have hF : SubgroupEquivBoxPminData (p * (m + 1 - j'))
          (WittVector.init (j' + 1) (WittVector.frobenius^[1] δ)) := by
        refine wittVectorInit fun i hi => ?_
        rw [WittVector.iterate_frobenius_coeff]
        refine ((hδ i).pow (p ^ 1)).mono ?_
        simp only [depEqPow_3, pow_one]
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      have hs := hF.pivotA (WittVector.init (j' + 1) (wittVector_37 1 A))
      refine (hs j').mono ?_
      have h2 := Nat.one_le_pow (j' + 1) p hp.out.pos
      have h3 : m + 1 - j' = (m + 1 - (j' + 1)) + 1 := by omega
      rw [depEqPow_3, show p * (m + 1 - j') * p ^ j' = (m + 1 - j') * p ^ (j' + 1) by ring, h3,
        (add_mul), one_mul]
      omega
  convert h1.add h2 using 1
  ring
/-- 由整数约束推出属于idealWittVector。 -/
private theorem mulMembership_21 {a b : WittVector p (psIdl S fun _ : κ => m + 1)}
    (ha : a ∈ powerSeriesDualNumber p m S κ) (hb : b ∈ powerSeriesDualNumber p m S κ) : a * b ∈ idealWittVector p m S κ := by
  intro j hj
  rw [coeffEqWittVector_2]
  have hs := (wittVectorInit (c := m + 1 - j) (n := j + 1) (x := a)
      fun i hi => (ha i).mono (powLeDep_3 (n := j) (by omega))).mul
    (wittVectorInit (c := m + 1 - j) (n := j + 1) (x := b)
      fun i hi => (hb i).mono (powLeDep_3 (n := j) (by omega)))
  exact (hs j).mono (depLePow_7 hj)
/-- 用归纳法证明HermiteH。 -/
private theorem depMemCoeff {α : Type} (s : Finset α)
    (u : α → WittVector p (psIdl S fun _ : κ => m + 1))
    (hu : ∀ a, u a ∈ powerSeriesDualNumber p m S κ) {j : ℕ} (hj : j ≤ m) :
    HermiteH p m (depAux_2 p m j + 1) ((∑ a ∈ s, u a).coeff j - ∑ a ∈ s, (u a).coeff j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hermiteCondGtAddShift (p := p) (m := m) (S := S) (ι := κ) _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h := depCoeff (b := ∑ b ∈ s, u b) (hu a) (Ideal.sum_mem _ fun b _ => hu b) hj
    convert h.add ih using 1
    ring
end Main
/-- 分情形证明PrimeCharPCond_4。 -/
theorem aevalX : PrimeCharPCond_4 := by
  intro p _ m S ι κ _ _ _ _ x J
  have hAddStrictBound_4 : ∀ {ι' : Type} (J' : ι' → κ → S) (l : ι') (j : ℕ) (hj : j < m + 1),
      degNeEval p m J' (X ⟨(l, j), hj⟩) = ∑ k, C (J' l k ^ p ^ j) * X ⟨(k, j), hj⟩ :=
    fun _ _ _ _ => aeval_X _ _
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨l, j⟩, hj⟩
    have hjm : j ≤ m := by simp only at hj; omega
    dsimp only
    rw [add_sub_cancel_left]
    have hu : ∀ k, WittVector.teichmuller p (C (J l k)) * aevalId p (fun _ : κ => m + 1) S k ∈
        powerSeriesDualNumber p m S κ := by
      intro k i
      rw [wittVectorEqCoeff_12]
      simp only [aevalId, WittVector.coeff_mk]
      split_ifs with hi
      · exact HermiteH.pivotA _ (addGt_23Shift (p := p) ⟨(k, i), hi⟩)
      · rw [mul_zero]; exact hermiteCondGtAddShift _
    have hc : ∀ k, (WittVector.teichmuller p (C (J l k)) * aevalId p (fun _ : κ => m + 1) S k).coeff j =
        C (J l k ^ p ^ j) * X ⟨(k, j), hj⟩ := fun k => by
      rw [wittVectorEqCoeff_12]; simp [aevalId, WittVector.coeff_mk, hjm, map_pow]
    rw [hAddStrictBound_4, ← Finset.sum_congr rfl fun k _ => hc k]
    exact depMemCoeff _ _ hu hjm
  · intro x' hx' μ f
    rintro ⟨⟨i, j⟩, hj⟩
    have hjm : j ≤ m := by simp only at hj; omega
    dsimp only
    set δ : ι → WittVector p (psIdl S fun _ : κ => m + 1) := fun l => x' l - WittVector.map C (x l)
    have hδ : ∀ l, δ l ∈ powerSeriesDualNumber p m S κ := by
      intro l i'
      by_cases hi : i' < m + 1
      · have h := hx' ⟨(l, i'), hi⟩
        have hL : HermiteH p m (depAux_2 p m i') (degNeEval p m J (X ⟨(l, i'), hi⟩)) := by
          rw [hAddStrictBound_4]
          exact sumMembership_6Shift _ _ fun k _ => HermiteH.pivotA _ (addGt_23Shift (p := p) ⟨(k, i'), hi⟩)
        have h2 := (h.mono (Nat.le_succ _)).add hL
        simpa [δ] using h2
      · rw [depEqPow_3, show m + 1 - i' = 0 by omega, zero_mul]; exact zeroLe_4 _
    have hWittVectorEq_4 : x' = (fun l => WittVector.map C (x l)) + δ := funext fun l => by simp [δ]
    have htRank : ∀ G : MvPolynomial ι (WittVector p S),
        eval₂ (WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1))
          (fun l => WittVector.map C (x l)) G =
          WittVector.map C (eval x G) := fun G => by
      rw [show eval x G = eval₂ (RingHom.id _) x G from rfl, eval₂_comp_left]
      simp [Function.comp_def]
    have hT := evalMemMul_2 (WittVector.map C) (fun l => WittVector.map C (x l)) δ
      (powerSeriesDualNumber p m S κ) hδ (f i)
    rw [← hWittVectorEq_4] at hT
    simp only [htRank] at hT
    have hT2Impl := Ideal.mul_le.2 (fun a ha b hb => mulMembership_21 ha hb) hT
    set A : ι → WittVector p (psIdl S fun _ : κ => m + 1) :=
      fun l => WittVector.map C (eval x (pderiv l (f i))) with hAEqAdd
    set E := eval₂ (WittVector.map C) x' (f i) - WittVector.map C (eval x (f i)) - ∑ l, A l * δ l
      with hBall2
    have hclosedAux : ∑ l, A l * δ l ∈ powerSeriesDualNumber p m S κ :=
      Ideal.sum_mem _ fun l _ => (powerSeriesDualNumber p m S κ).mul_mem_left _ (hδ l)
    have n1 := depCoeff hclosedAux (aMembership_25 hT2Impl) hjm
    have n2A := hT2Impl j hjm
    have toNNRealSubm := depMemCoeff Finset.univ (fun l => A l * δ l)
      (fun l => (powerSeriesDualNumber p m S κ).mul_mem_left _ (hδ l)) hjm
    have powBdA3 := fun l => depCoeff_2 (A l) (hδ l) hjm
    have addLePow := fun l => HermiteH.pivotA ((A l).coeff 0 ^ p ^ j) (hx' ⟨(l, j), hj⟩)
    have hfin :
        degNeEval p m (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k) (X ⟨(i, j), hj⟩) =
        ∑ l, (A l).coeff 0 ^ p ^ j * degNeEval p m J (X ⟨(l, j), hj⟩) := by
      rw [hAddStrictBound_4]
      simp only [hAddStrictBound_4, hAEqAdd, WittVector.map_coeff]
      simp_rw [sum_pow_char_pow, mul_pow, map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [map_mul, map_pow]; ring
    have hD : eval₂ (WittVector.map C) x' (f i) - WittVector.map C (eval x (f i)) =
        ∑ l, A l * δ l + E := by rw [hBall2]; ring
    rw [hD, hfin]
    convert (((n1.add n2A).add toNNRealSubm).add (sumMembership_6Shift Finset.univ _ fun l _ => powBdA3 l)).add
      (sumMembership_6Shift Finset.univ _ fun l _ => addLePow l) using 1
    simp only [mul_sub, Finset.sum_sub_distrib, δ]; ring
end Arithmetic.V.SubIffFam
end
end
end

/- P.M34942 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
variable {p : ℕ} {m : ℕ}
/-- 由整数约束推出depAux_2为正。 -/
private lemma valuePos_35Curve [Fact p.Prime] {σ : Type} (v : inrE fun _ : σ => m + 1) :
    0 < depAux_2 p m v.1.2 :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by have h := v.2; dsimp only at h; omega)
/-- 由hd推出HermiteH。 -/
private lemma hermiteCondCurve {σ S : Type} [CommRing S] {a b : ℕ} {P : psIdl S fun _ : σ => m + 1}
    (h : HermiteH p m a P) (hb : b ≤ a) : HermiteH p m b P :=
  fun d hd => hb.trans (h d hd)
/-- 由hd推出HermiteH。 -/
private lemma memUnionSupportAddCurve {σ S : Type} [CommRing S] {a : ℕ} {P R : psIdl S fun _ : σ => m + 1}
    (hP : HermiteH p m a P) (hR : HermiteH p m a R) : HermiteH p m a (P + R) := by
  classical
  intro d hd
  rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h | h
  exacts [hP d h, hR d h]
/-- 用归纳法证明HermiteH。 -/
private lemma sumMembership_6Curve {σ S α : Type} [CommRing S] {a : ℕ} (s : Finset α)
    (P : α → psIdl S fun _ : σ => m + 1) (h : ∀ i ∈ s, HermiteH p m a (P i)) :
    HermiteH p m a (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d hd; simp at hd
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact memUnionSupportAddCurve (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 改写后证明HermiteH。 -/
private lemma memAddSupportMulCurve {σ S : Type} [CommRing S] {a b : ℕ} {P R : psIdl S fun _ : σ => m + 1}
    (hP : HermiteH p m a P) (hR : HermiteH p m b R) : HermiteH p m (a + b) (P * R) := by
  classical
  intro d hd
  obtain ⟨e, he, f, hf, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P R hd)
  rw [map_add]
  exact Nat.add_le_add (hP e he) (hR f hf)
/-- 改写后证明HermiteH。 -/
private lemma finsuppGtDep_2 {σ S : Type} [CommRing S] (d : ProjH fun _ : σ => m + 1) (r : S) :
    HermiteH p m (Finsupp.weight (fun v => depAux_2 p m v.1.2) d) (monomial d r) := by
  intro e he
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset he)]
/-- 用反证法证明zRange为零。 -/
private lemma valueEqZero_350 {σ S : Type} [CommRing S] {w : ℕ} {P : psIdl S fun _ : σ => m + 1}
    (h : HermiteH p m (w + 1) P) : zRange p m w P = 0 := by
  ext d
  simp only [zRange, coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · by_contra hc
    have := h d (MvPolynomial.mem_support_iff.2 (fun h' => hc (by simpa using h')))
    omega
  · simp
/-- 改写后证明HermiteH。 -/
private lemma mvPolyMemSupportIff [Fact p.Prime] {σ S : Type} [CommRing S]
    {P : psIdl S fun _ : σ => m + 1} (h : constantCoeff P = 0) : HermiteH p m 1 P := by
  classical
  intro d hd
  have hd0Aux : d ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.1 hd) (by rw [← constantCoeff_eq]; exact h)
  obtain ⟨v, hvAux⟩ := Finsupp.ne_iff.1 hd0Aux
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hv' : v ∈ d.support := Finsupp.mem_support_iff.2 hvAux
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => d i • depAux_2 p m i.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  simp only [smul_eq_mul]
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hvAux (valuePos_35Curve v).ne')
/-- 用反证法证明constantCoeff为零。 -/
private lemma constantCoeffEqZeroCurve {σ S : Type} [CommRing S] {P : psIdl S fun _ : σ => m + 1}
    (h : HermiteH p m 1 P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra hc
  have := h 0 (MvPolynomial.mem_support_iff.2 hc)
  simp at this
/-- 改写后证明HermiteH。 -/
private lemma renameElimInr_2 {σ τ S : Type} [CommRing S] {a : ℕ}
    (R : (inrE fun _ : σ => m + 1) → inrE fun _ : τ => m + 1) (hR : ∀ v, (R v).1.2 = v.1.2)
    {P : psIdl S fun _ : σ => m + 1} (h : HermiteH p m a P) : HermiteH p m a (rename R P) := by
  classical
  rw [P.as_sum, map_sum]
  refine sumMembership_6Curve _ _ fun d hd => ?_
  rw [rename_monomial]
  refine hermiteCondCurve (finsuppGtDep_2 _ _) ((h d hd).trans (le_of_eq ?_))
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp)
    (by intros; simp [add_mul])]
  simp [hR]
/-- 由aeval_X推出degNeEval恒等式。 -/
private lemma sumEq_35 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : inrE fun _ : ι => m + 1) :
    degNeEval p m J (X v) =
      ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : inrE fun _ : κ => m + 1) :=
  aeval_X _ _
/-- 改写后证明和式恒等式。 -/
private lemma coeffEqZero_3 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S) :
    degNeEval p m J (C a : psIdl S fun _ : ι => m + 1) = C a := by
  unfold degNeEval
  rw [aeval_C, algebraMap_eq]
/-- 改写后证明乘积恒等式。 -/
private lemma mulEqElimInr {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S)
    (v : inrE fun _ : ι => m + 1) :
    degNeEval p m J (C a * X v) =
      ∑ k, C a * (C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : inrE fun _ : κ => m + 1)) := by
  rw [map_mul, coeffEqZero_3, sumEq_35, Finset.mul_sum]
  rfl
/-- 用归纳法证明degNeEval恒等式。 -/
private lemma mvPolyEq_63 {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (A : ι → κ → S) (P : psIdl S fun _ : ι => m + 1) :
    (degNeEval p m A P).map f = degNeEval p m (fun l k => f (A l k)) (P.map f) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [coeffEqZero_3, MvPolynomial.map_C, MvPolynomial.map_C, coeffEqZero_3]
  | add P R hP hR => simp only [map_add, hP, hR]
  | mul_X P v hP =>
    simp only [map_mul, hP]
    refine congrArg _ ?_
    refine ((congrArg (map f) (sumEq_35 A v)).trans ?_).trans
      (congrArg (degNeEval p m fun l k => f (A l k)) (MvPolynomial.map_X f v)).symm
    rw [sumEq_35, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ (MvPolynomial.map_X _ _))
    exact (MvPolynomial.map_C _ _).trans (congrArg C (map_pow _ _ _))
/-- 改写后证明degNeEval恒等式。 -/
private lemma sumEq_25 [Fact p.Prime] {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S]
    [CharP S p] (A : ι → κ → S) (B : κ → μ → S) (P : psIdl S fun _ : ι => m + 1) :
    degNeEval p m B (degNeEval p m A P) = degNeEval p m (fun l a => ∑ k, A l k * B k a) P := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, sumEq_35, sumEq_35, map_sum]
  refine (Finset.sum_congr rfl fun k _ =>
    mulEqElimInr B _ (⟨(k, v.1.2), v.2⟩ : inrE fun _ : κ => m + 1)).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => ?_)
  simp only [sum_pow_char_pow, mul_pow, map_sum, map_mul]
  refine Eq.trans ?_ (Finset.sum_mul _ _ _).symm
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
/-- 组合各分量定义elimInr_48。 -/
private def elimInr_48 {σ τ : Type} (v : inrE fun _ : τ => m + 1) : inrE fun _ : σ ⊕ τ => m + 1 :=
  ⟨(Sum.inr v.1.1, v.1.2), v.2⟩
/-- 按条件分段定义detNeZero2。 -/
private def detNeZero2 {ι κ S : Type} [DecidableEq ι] [CommRing S] (J : ι → κ → S) : ι → ι ⊕ κ → S :=
  fun l c => Sum.elim (fun l' => if l' = l then 1 else 0) (J l) c
/-- 逐点验证y'。 -/
private lemma ofFiniteElim [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (pAux : PrimeCharPCond_4) {x : Pt p ι S} {A B : ι → κ → S}
    {y y' : Pt p ι (psIdl S fun _ : κ => m + 1)} (hy : EffectiveCurveHeights p m x A y) (hy' : EffectiveCurveHeights p m 0 B y') :
    EffectiveCurveHeights p m x (fun l k => A l k + B l k) (y + y') := by
  classical
  have := Fintype.ofFinite ι
  have hs : EffectiveCurveHeights p m (Sum.elim x 0) (Sum.elim A B) (Sum.elim y y') := by
    rintro ⟨⟨l | l, j⟩, h⟩
    · have e : degNeEval p m (Sum.elim A B) (X (⟨(Sum.inl l, j), h⟩ : inrE fun _ : ι ⊕ ι => m + 1)) =
          degNeEval p m A (X (⟨(l, j), h⟩ : inrE fun _ : ι => m + 1)) :=
        (sumEq_35 _ _).trans (sumEq_35 A ⟨(l, j), h⟩).symm
      change HermiteH _ _ _ (_ - _)
      rw [e]
      exact hy ⟨(l, j), h⟩
    · have e : degNeEval p m (Sum.elim A B) (X (⟨(Sum.inr l, j), h⟩ : inrE fun _ : ι ⊕ ι => m + 1)) =
          degNeEval p m B (X (⟨(l, j), h⟩ : inrE fun _ : ι => m + 1)) :=
        (sumEq_35 _ _).trans (sumEq_35 B ⟨(l, j), h⟩).symm
      change HermiteH _ _ _ (_ - _)
      rw [e]
      exact hy' ⟨(l, j), h⟩
  have h := (pAux p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim A B)).2 (Sum.elim y y') hs ι
    (fun l => X (Sum.inl l) + X (Sum.inr l))
  convert h using 1
  · funext l
    simp
  · funext l k
    simp [Pi.single_apply, Fintype.sum_sum_type, apply_ite (fun z : WittVector p S => z.coeff 0),
      ite_mul]
  · funext l
    simp
/-- 逐点验证Pt.map。 -/
private lemma addGt_52 [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (pAux : PrimeCharPCond_4) (x : Pt p ι S) :
    EffectiveCurveHeights p m x (fun _ _ => (0 : S)) (Pt.map C x : Pt p ι (psIdl S fun _ : κ => m + 1)) := by
  have := Fintype.ofFinite ι
  have h := (pAux p m S ι κ x fun _ _ => 0).1
  convert h using 1
  funext l
  simp [Pt.map]
/-- 逐点验证Pt。 -/
private lemma elimGt_27 [Fact p.Prime] {ι κ S : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [CommRing S] [CharP S p] (pAux : PrimeCharPCond_4) :
    EffectiveCurveHeights p m (0 : Pt p ι S)
      (fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c)
      (fun l => aevalId p (fun _ : ι ⊕ κ => m + 1) S (Sum.inl l)) := by
  have h := (pAux p m S ι (ι ⊕ κ) 0
    fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c).1
  convert h using 1
  funext l
  simp [Fintype.sum_sum_type, apply_ite, ite_mul]
/-- 由rename构造renameElimInr_4。 -/
private def renameElimInr_4 (K : Type) (ι : Type) {κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] :
    (psIdl Ω fun _ : κ => m + 1) →ₐ[K] psIdl Ω fun _ : ι ⊕ κ => m + 1 :=
  (rename (elimInr_48 (σ := ι) (m := m))).restrictScalars K
/-- 用外延性验证Sum.elim。 -/
private lemma wittVectorGt_2 [Fact p.Prime] (K : Type) {ι κ Ω : Type} [Fintype ι] [Fintype κ]
    [Field K] [Field Ω] [Algebra K Ω] {x : Pt p ι Ω} {J : ι → κ → Ω}
    {x' : Pt p ι (psIdl Ω fun _ : κ => m + 1)}
    (h : EffectiveCurveHeights p m x J x') :
    EffectiveCurveHeights p m x (fun l c => Sum.elim (fun _ => 0) (J l) c)
      (Pt.map ((renameElimInr_4 (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _) :
        (psIdl Ω fun _ : κ => m + 1) →+* psIdl Ω fun _ : ι ⊕ κ => m + 1) x') := by
  set φ := (renameElimInr_4 (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  have hφ : ∀ a : Ω, φ (C a) = C a := fun a => rename_C _ _
  have hMvPolyEqMkQ : ∀ w : inrE fun _ : κ => m + 1, φ (X w) = X (elimInr_48 w) := fun w => rename_X _ _
  intro v
  have e1 : WittVector.map (φ : (psIdl Ω fun _ : κ => m + 1) →+* psIdl Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1) - WittVector.map C (x v.1.1) =
      WittVector.map (φ : (psIdl Ω fun _ : κ => m + 1) →+* psIdl Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1 - WittVector.map C (x v.1.1)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (hφ _).symm
  have hq : p ^ v.1.2 ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have e2 : degNeEval p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v) =
      φ (degNeEval p m J (X v)) := by
    refine (sumEq_35 _ _).trans (Eq.trans ?_ (congrArg φ (sumEq_35 J v)).symm)
    simp only [Fintype.sum_sum_type, map_sum, Sum.elim_inl, Sum.elim_inr, zero_pow hq, map_zero]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun _ _ => zero_mul _) rfl).trans
      ((zero_add _).trans ?_)
    exact Finset.sum_congr rfl fun k _ =>
      ((map_mul φ (C _) (X (⟨(k, v.1.2), v.2⟩ : inrE fun _ : κ => m + 1))).trans
        (congrArg₂ (· * ·) (hφ _) (hMvPolyEqMkQ _))).symm
  change HermiteH p m _ ((WittVector.map (φ : (psIdl Ω fun _ : κ => m + 1) →+* psIdl Ω fun _ : ι ⊕ κ => m + 1)
    (x' v.1.1) - WittVector.map C (x v.1.1)).coeff v.1.2 -
    degNeEval p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v))
  rw [e1, e2, WittVector.map_coeff, RingHom.coe_coe, ← map_sub]
  exact renameElimInr_2 (elimInr_48 (σ := ι)) (fun _ => rfl) (h v)
/-- 用外延性验证constantCoeff恒等式。 -/
private lemma constantCoeffEq_9 [Fact p.Prime] {K ι κ Ω : Type} [Fintype κ] [Field K] [Field Ω]
    [Algebra K Ω] {x : Pt p ι Ω} {J : ι → κ → Ω} {x' : Pt p ι (psIdl Ω fun _ : κ => m + 1)}
    (h : EffectiveCurveHeights p m x J x') (g : MatCoeffCarrier K (m + 1) ι) :
    constantCoeff (ev K _ x' g) = ev K _ x g := by
  let φ : (psIdl Ω fun _ : κ => m + 1) →ₐ[K] Ω :=
    { (constantCoeff : (psIdl Ω fun _ : κ => m + 1) →+* Ω) with
      commutes' := fun r => by simp [MvPolynomial.algebraMap_apply] }
  have hPolyEqEval : ∀ a : Ω, φ (C a) = a := fun a => constantCoeff_C _ _
  refine (sfE φ x' g).trans
    (congrArg (fun e : MatCoeffCarrier K (m + 1) ι →ₐ[K] Ω => e g) (evalId5L fun l => ?_))
  have hz : ∀ v : inrE fun _ : ι => m + 1,
      φ ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2) = 0 := by
    intro v
    have hE := constantCoeffEqZeroCurve (hermiteCondCurve (h v) (by omega))
    rw [map_sub, sub_eq_zero] at hE
    refine hE.trans ?_
    rw [sumEq_35, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    exact (map_mul _ _ _).trans (mul_eq_zero_of_right _ (constantCoeff_X Ω _))
  have e : WittVector.map (φ : _ →+* Ω) (x' l) - x l =
      WittVector.map (φ : _ →+* Ω) (x' l - WittVector.map C (x l)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (hPolyEqEval _).symm
  rw [← sub_eq_zero, ← map_sub]
  ext ⟨j, hj⟩
  rw [WittVector.coeff_truncate]
  simp only [Pt.map]
  rw [e, WittVector.map_coeff]
  simpa using hz ⟨(l, j), hj⟩
/-- 用归纳法证明和式恒等式。 -/
private lemma evalEqRename {K Ω ι τ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (e : ι → τ) (P : MatCoeffCarrier K (m + 1) ι) :
    ev K _ (fun l => aevalId p (fun _ : τ => m + 1) Ω (e l)) P =
      rename (fun v : inrE fun _ : ι => m + 1 => (⟨(e v.1.1, v.1.2), v.2⟩ : inrE fun _ : τ => m + 1))
        (P.map (algebraMap K Ω)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine (AlgHom.commutes _ a).trans ?_
    rw [MvPolynomial.map_C, rename_C, MvPolynomial.algebraMap_apply]
    rfl
  | add P R hP hR =>
    simp only [map_add, hP, hR]
    rfl
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP, depEqCoeff]
    refine congrArg _ ((congrFun (WittVector.coeff_mk _ _) _).trans
      ((dite_eq_left_of_eq_true (eq_true v.2)).trans ?_))
    exact ((congrArg (rename fun v : inrE fun _ : ι => m + 1 =>
      (⟨(e v.1.1, v.1.2), v.2⟩ : inrE fun _ : τ => m + 1))
      (MvPolynomial.map_X (algebraMap K Ω) v)).trans
      (rename_X _ v)).symm
/-- 由sfE推出和式恒等式。 -/
private lemma depEq_5 [Fact p.Prime] {K Ω ι σ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : Pt p ι Ω) (g : MatCoeffCarrier K (m + 1) ι) :
    ev K _ (Pt.map (C : Ω →+* psIdl Ω fun _ : σ => m + 1) x) g = C (ev K _ x g) :=
  (sfE (IsScalarTower.toAlgHom K Ω (psIdl Ω fun _ : σ => m + 1)) x g).symm
/-- 改写后证明系数恒等式。 -/
private lemma mvPolyEqCoeff_2 [Fact p.Prime] {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : Pt p ι Ω) (Q : MatCoeffCarrier K (m + 1) ι) (I : ProjH fun _ : ι => m + 1) :
    (shift p m x Q).coeff I = ev K _ x (D p K I Q) := by
  classical
  have hu : ∀ I' : ProjH fun _ : ι => m + 1,
      ev K _ (aevalId p (fun _ : ι => m + 1) Ω) (monomial I' (1 : K)) = monomial I' 1 := by
    intro I'
    refine (evalEqRename (Ω := Ω) id (monomial I' (1 : K))).trans ?_
    rw [MvPolynomial.map_monomial, map_one]
    exact AlgHom.congr_fun rename_id _
  unfold shift
  rw [eval10 _ _ Q (Finset.Subset.refl _), coeff_sum]
  simp only [depEq_5, hu, C_mul_monomial, mul_one, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [pderiv2, MvPolynomial.notMem_support_iff.1 h, map_zero]
/-- 改写后证明HermiteH。 -/
private lemma finsuppGtDep {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (I : ProjH fun _ : ι => m + 1) :
    HermiteH p m (Finsupp.weight (fun v => depAux_2 p m v.1.2) I)
      (ev K _ (fun l => aevalId p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)) (monomial I (1 : K))) := by
  rw [evalEqRename, MvPolynomial.map_monomial, map_one]
  exact renameElimInr_2 (p := p) (S := Ω)
    (fun v : inrE fun _ : ι => m + 1 => (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : inrE fun _ : ι ⊕ κ => m + 1))
    (fun _ => rfl) (finsuppGtDep_2 (p := p) I (1 : Ω))
/-- 用反证法证明degNeEval恒等式。 -/
private lemma shiftAux_2 [Fact p.Prime] (pAux : PrimeCharPCond_4) (subalgebraAux_50 : PrimeShiftCond) {K Ω ι κ : Type}
    [Field K] [CharP K p] [Field Ω] [Algebra K Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Q : MatCoeffCarrier K (m + 1) ι) (x : Pt p ι Ω) (J : ι → κ → Ω) (w : ℕ)
    (hA : HermiteH p m w (shift p m x Q)) (hS : HermiteCondCond p m K x J) :
    degNeEval p m (detNeZero2 J) (zRange p m w (shift p m x Q)) =
      degNeEval p m (detNeZero2 (0 : ι → κ → Ω)) (zRange p m w (shift p m x Q)) := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨x', hlinAux, hslAux⟩ := hS (w + 1)
  let η : Pt p ι (psIdl Ω fun _ : ι ⊕ κ => m + 1) :=
    fun l => aevalId p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)
  let φ := (renameElimInr_4 (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  let xs : Pt p ι (psIdl Ω fun _ : ι ⊕ κ => m + 1) :=
    Pt.map (φ : (psIdl Ω fun _ : κ => m + 1) →+* psIdl Ω fun _ : ι ⊕ κ => m + 1) x'
  have hη := elimGt_27 (p := p) (m := m) (κ := κ) (S := Ω) (ι := ι) pAux
  have h1 : EffectiveCurveHeights p m x (detNeZero2 J) (xs + η) := by
    have hJA : detNeZero2 J = fun l k =>
        Sum.elim (fun _ => 0) (J l) k +
          Sum.elim (fun l' => if l' = l then 1 else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [detNeZero2]
    rw [hJA]
    exact ofFiniteElim pAux (wittVectorGt_2 K hlinAux) hη
  have h0 : EffectiveCurveHeights p m x (detNeZero2 0) (Pt.map C x + η) := by
    have hJA : detNeZero2 (0 : ι → κ → Ω) = fun l k =>
        0 + Sum.elim (fun l' => if l' = l then (1 : Ω) else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [detNeZero2]
    rw [hJA]
    exact ofFiniteElim pAux (addGt_52 (κ := ι ⊕ κ) pAux x) hη
  rw [← (subalgebraAux_50 p m K Ω ι (ι ⊕ κ) Q x (detNeZero2 J) (xs + η) w hA h1).2,
    ← (subalgebraAux_50 p m K Ω ι (ι ⊕ κ) Q x (detNeZero2 0) (Pt.map C x + η) w hA h0).2, ← sub_eq_zero]
  have hsub : ∀ a b : psIdl Ω fun _ : ι ⊕ κ => m + 1,
      zRange p m w a - zRange p m w b = zRange p m w (a - b) :=
    fun a b => (map_sub (weightedHomogeneousComponent _ w) a b).symm
  rw [hsub]
  refine valueEqZero_350 ?_
  rw [eval10 xs η Q (Finset.Subset.refl _), eval10 (Pt.map C x) η Q (Finset.Subset.refl _),
    ← Finset.sum_sub_distrib]
  refine sumMembership_6Curve _ _ fun I _ => ?_
  rw [← sub_mul]
  have hM := finsuppGtDep (p := p) (m := m) (K := K) (Ω := Ω) (κ := κ) I
  have hxs : ∀ g : MatCoeffCarrier K (m + 1) ι, ev K _ xs g = φ (ev K _ x' g) := fun g => (sfE φ x' g).symm
  rw [hxs, depEq_5]
  by_cases hI : Finsupp.weight (fun v => depAux_2 p m v.1.2) I < w
  · have hc : ev K _ x (D p K I Q) = 0 := by
      rw [← mvPolyEqCoeff_2]
      by_contra hNeA
      have := hA I (MvPolynomial.mem_support_iff.2 hNeA)
      omega
    rw [hc, map_zero, sub_zero]
    exact hermiteCondCurve (memAddSupportMulCurve (renameElimInr_2 (elimInr_48 (σ := ι)) (fun _ => rfl) (hslAux _ hc)) hM)
      (by omega)
  · have h1Impl : HermiteH p m 1 (φ (ev K _ x' (D p K I Q)) - C (ev K _ x (D p K I Q))) := by
      refine mvPolyMemSupportIff ?_
      rw [map_sub, constantCoeff_C]
      change constantCoeff (rename _ _) - _ = 0
      rw [constantCoeff_rename, constantCoeffEq_9 hlinAux, sub_self]
    exact hermiteCondCurve (memAddSupportMulCurve h1Impl hM) (by omega)
/-- 逐点验证ValCondFilterCond。 -/
theorem subalgebraCharP : ValCondFilterCond := by
  intro pAux subalgebraAux_50 p _ m K Ω ι κ μ _ _ _ _ _ _ _ Q x J w hA hS Ω' _ _ ν b
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap Ω Ω').injective p
  have hM := shiftAux_2 pAux subalgebraAux_50 Q x J w hA hS
  set P := zRange p m w (shift p m x Q)
  have key : ∀ A : ι → ι ⊕ κ → Ω,
      degNeEval p m (fun l a => ∑ c, algebraMap Ω Ω' (A l c) * Sum.elim ν b c a)
              (P.map (algebraMap Ω Ω')) =
        degNeEval p m (Sum.elim ν b) ((degNeEval p m A P).map (algebraMap Ω Ω')) := by
    intro A
    rw [mvPolyEq_63, sumEq_25]
  have e1 : (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) =
      fun l a => ∑ c, algebraMap Ω Ω' (detNeZero2 J l c) * Sum.elim ν b c a := by
    funext l a
    simp [detNeZero2, Fintype.sum_sum_type, apply_ite, ite_mul]
  have e0 : ν = fun l a => ∑ c, algebraMap Ω Ω' (detNeZero2 (0 : ι → κ → Ω) l c) * Sum.elim ν b c a := by
    funext l a
    simp [detNeZero2, Fintype.sum_sum_type, apply_ite, ite_mul]
  calc degNeEval p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) (P.map (algebraMap Ω Ω'))
      = degNeEval p m (Sum.elim ν b) ((degNeEval p m (detNeZero2 J) P).map (algebraMap Ω Ω')) := by rw [e1, key]
    _ = degNeEval p m (Sum.elim ν b) ((degNeEval p m (detNeZero2 0) P).map (algebraMap Ω Ω')) := by rw [hM]
    _ = degNeEval p m ν (P.map (algebraMap Ω Ω')) := by rw [← key, ← e0]
end Arithmetic.V.SubIffFam
end
end
end

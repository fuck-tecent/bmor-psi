import Conjectures.Goldbach.AlreadFieldsFixed.LinearEvaluationAndUnits
import Conjectures.Goldbach.AlreadFieldsFixed.CoordinateProducts
import Conjectures.Goldbach.AlreadFieldsFixed.RankAndWittMatrices
import Conjectures.Goldbach.AlreadFieldsFixed.BalancedSubspaces
import Conjectures.Goldbach.AlreadFieldsFixed.BalanceAndInfinitePlaces
import Conjectures.Goldbach.AlreadFieldsFixed.WittMatrixInduction

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 汇合线性估计、有限处估计和消元结论。先证明相对形式，再取有理基域。 -/

/- P.M49165 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
/-- 用幂运算定义dep4。 -/
private def dep4 (p : ℕ) (m c : ℕ) (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (w : η → WittVector p S) (n : ℤ) : Submodule K S :=
  submodAux_17 p K (m + 1) w (c * n / p ^ m)
/-- 用幂运算定义wittVector_38。 -/
private def wittVector_38 (p m Γ : ℕ) {κ : Type} (v : inrE fun _ : κ => m + 1) : ℤ :=
  (p : ℤ) ^ v.1.2 * (Γ - 2 * v.1.2)
/-- 整理多项式得Monotone等条件同时成立。 -/
private theorem monotoneLeDep (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) {p : ℕ} [Fact p.Prime] {m c : ℕ} {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S) :
    Monotone (dep4 p m c K w) ∧ (1 : S) ∈ dep4 p m c K w 0 ∧
      ∀ a b, dep4 p m c K w a * dep4 p m c K w b ≤ dep4 p m c K w (a + b) := by
  obtain ⟨hmono, h1, hmul, -⟩ := hSLImpl p K (m + 1) η S w
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine ⟨fun a b hab => hmono ?_, by simpa [dep4] using h1, fun a b => ?_⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (Nat.cast_nonneg c)) hp.le
  · refine Submodule.mul_le.2 fun y hy z hz => ?_
    have := hmul _ _ y z hy hz
    simp only [dep4, Int.cast_add] at this ⊢
    convert this using 2
    ring
/-- 要求属于dep4。 -/
private def IsWittCoefficientBounded (p : ℕ) (m Γ c : ℕ) (K : Type) [Field K] {S η κ : Type}
    [CommRing S] [Algebra K S] (w : η → WittVector p S) (γ : ℤ)
    (a : WittVector p (psIdl S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    dep4 p m c K w (Finsupp.weight (wittVector_38 p m Γ) I - p ^ j * (γ - 2 * j))
section Graded
variable {p : ℕ} [Fact p.Prime] {m Γ c : ℕ} {K S η κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] {w : η → WittVector p S}
/-- 由多项式不等式推出维特系数界。 -/
private theorem IsWittCoefficientBounded.mono (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) {γ γ' : ℤ} (h : γ' ≤ γ)
    {a : WittVector p (psIdl S fun _ : κ => m + 1)} (ha : IsWittCoefficientBounded p m Γ c K w γ a) :
    IsWittCoefficientBounded p m Γ c K w γ' a := by
  intro j hj I
  refine (monotoneLeDep hSLImpl w).1 ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith
omit [CharP K p] in
/-- 化简后证明维特系数界。 -/
private theorem zeroWittCoefficientBounded (γ : ℤ) :
    IsWittCoefficientBounded p m Γ c K w γ (0 : WittVector p (psIdl S fun _ : κ => m + 1)) := by
  intro j _ I
  simp
/-- 清分母后证明维特系数界。 -/
private theorem constantWittCoefficientBounded (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) {n : ℕ} {D : ℝ} (hD : D ≤ c * n)
    {s : WittVector p S} (hs : OfEquivEquivCond p K (m + 1) w D s) :
    IsWittCoefficientBounded p m Γ c K w (-(n : ℤ)) (WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with hI
  · subst hI
    refine (SetLike.le_def.1 ((hSLImpl p K (m + 1) η S w).1 ?_)) (hs j (Nat.lt_succ_of_le hj))
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    simp only [map_zero, zero_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, Int.cast_sub, Int.cast_ofNat]
    have e : D * p ^ (j + 1) / p ^ (m + 1) = D * p ^ j / p ^ m := by
      rw [pow_succ, pow_succ]
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ hpmAux.le
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := pow_nonneg hp.le j
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    nlinarith [mul_le_mul_of_nonneg_right hD hpj, mul_nonneg (mul_nonneg hc hpj) hj0]
  · exact Submodule.zero_mem _
/-- 化简后证明维特系数界。 -/
private theorem dep34 (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) :
    IsWittCoefficientBounded p m Γ c K w 0 (1 : WittVector p (psIdl S fun _ : κ => m + 1)) := by
  have h := constantWittCoefficientBounded (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) (κ := κ) (n := 0)
    (D := 0) hSLImpl (by simp) (s := ((1 : ℤ) : WittVector p S)) ((hSLImpl p K (m + 1) η S w).2.2.2.2.1 1)
  simpa using h
/-- 用归纳法证明维特系数界。 -/
private theorem sumMembership_11 (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) (hSub : PhaseSurjectiveSurjectivePhaseData) {ι : Type} (s : Finset ι)
    (γ : ℤ) (f : ι → WittVector p (psIdl S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, IsWittCoefficientBounded p m Γ c K w γ (f i)) : IsWittCoefficientBounded p m Γ c K w γ (∑ i ∈ s, f i) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := monotoneLeDep (p := p) (m := m) (c := c) (K := K) hSLImpl w
  obtain ⟨haddAux, -, -⟩ := hSub p m K S κ (dep4 p m c K w) (wittVector_38 p m Γ) hmono h1 hmul
  induction s using Finset.induction_on with
  | empty => simpa using zeroWittCoefficientBounded (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (haddAux _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).1
/-- 用归纳法证明维特系数界。 -/
private theorem prodRange (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) (hSub : PhaseSurjectiveSurjectivePhaseData) {ι : Type} (s : Finset ι)
    (γ : ι → ℤ) (f : ι → WittVector p (psIdl S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, IsWittCoefficientBounded p m Γ c K w (γ i) (f i)) :
    IsWittCoefficientBounded p m Γ c K w (∑ i ∈ s, γ i) (∏ i ∈ s, f i) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := monotoneLeDep (p := p) (m := m) (c := c) (K := K) hSLImpl w
  obtain ⟨-, hprodA, -⟩ := hSub p m K S κ (dep4 p m c K w) (wittVector_38 p m Γ) hmono h1 hmul
  induction s using Finset.induction_on with
  | empty => simpa using dep34 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) hSLImpl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact hprodA _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 化简后证明维特系数界。 -/
private theorem rangeAux_76 (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) (hSub : PhaseSurjectiveSurjectivePhaseData) {γ : ℤ}
    {a : WittVector p (psIdl S fun _ : κ => m + 1)} (ha : IsWittCoefficientBounded p m Γ c K w γ a) (e : ℕ) :
    IsWittCoefficientBounded p m Γ c K w (e * γ) (a ^ e) := by
  have h := prodRange (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) hSLImpl hSub
    (Finset.range e) (fun _ => γ) (fun _ => a) (fun _ _ => ha)
  simpa using h
/-- 化简后证明维特系数界。 -/
private theorem variableWittCoefficientBounded (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) (a : κ) :
    IsWittCoefficientBounded p m Γ c K w (Γ : ℤ) (aevalId p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [aevalId, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : inrE fun _ : κ => m + 1,
        Finsupp.weight (wittVector_38 p m Γ) (Finsupp.single v 1) = wittVector_38 p m Γ v := fun v => by
      simp [Finsupp.weight_apply]
    erw [hw]
    simp only [wittVector_38, sub_self]
    simpa [dep4] using (hSLImpl p K (m + 1) η S w).2.1
  · exact Submodule.zero_mem _
/-- 整理多项式得维特系数界。 -/
private theorem degreeMemSupport (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) (hSub : PhaseSurjectiveSurjectivePhaseData) (d : κ →₀ ℕ) :
    IsWittCoefficientBounded p m Γ c K w (Γ * d.degree : ℤ)
      (∏ i ∈ d.support, aevalId p (fun _ : κ => m + 1) S i ^ d i) := by
  have h := prodRange (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) hSLImpl hSub d.support
    (fun i => (d i : ℤ) * Γ) _ fun i _ => rangeAux_76 hSLImpl hSub (variableWittCoefficientBounded hSLImpl i) (d i)
  convert h using 1
  rw [Finsupp.degree_apply, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
end Graded
/-- 由多项式不等式推出维特系数界。 -/
private theorem wittVectorGtAdd_3 (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) (hSub : PhaseSurjectiveSurjectivePhaseData) {p : ℕ}
    [Fact p.Prime] {m Γ c c' : ℕ} {K S ι η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    {w : η → WittVector p S} (hΓ : 1 ≤ Γ) (hc : c' ≤ c) (x : Pt p ι S)
    (g : ι → MvPolynomial ι (WittVector p S)) (hx : ∀ l, OfEquivEquivCond p K (m + 1) w c' (x l))
    (hg : ∀ l, (g l).coeff 0 = 0 ∧ ∀ a, OfEquivEquivCond p K (m + 1) w (c * a.degree : ℕ) ((g l).coeff a))
    (l : ι) :
    IsWittCoefficientBounded p m Γ c K w (-1) (WittVector.map C (x l) +
      eval₂Hom (WittVector.map C) (aevalId p (fun _ : ι => m + 1) S) (g l)) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := monotoneLeDep (p := p) (m := m) (c := c) (K := K) hSLImpl w
  obtain ⟨haddAux, hprodA, -⟩ := hSub p m K S ι (dep4 p m c K w) (wittVector_38 p m Γ) hmono h1 hmul
  have hxl : IsWittCoefficientBounded p m Γ c K w (-1) (WittVector.map (C : S →+* psIdl S fun _ : ι => m + 1) (x l)) := by
    simpa using constantWittCoefficientBounded (p := p) (m := m) (Γ := Γ) (K := K) (w := w) (κ := ι) (n := 1)
      (D := c') hSLImpl (by simpa using (Nat.cast_le.2 hc : (c' : ℝ) ≤ c)) (hx l)
  refine (haddAux _ _ _ hxl ?_).1
  rw [coe_eval₂Hom, eval₂_eq]
  refine sumMembership_11 hSLImpl hSub _ _ _ fun a ha => ?_
  have ha0 : a ≠ 0 := fun h => (mem_support_iff.1 ha) (h ▸ (hg l).1)
  have hdegAux : 1 ≤ a.degree :=
    Nat.one_le_iff_ne_zero.2 fun h => ha0 ((Finsupp.degree_eq_zero_iff a).1 h)
  have hcoefA := constantWittCoefficientBounded (p := p) (m := m) (Γ := Γ) (K := K) (w := w) (κ := ι) (n := a.degree)
    (D := ((c * a.degree : ℕ) : ℝ)) hSLImpl (by push_cast; rfl) ((hg l).2 a)
  refine IsWittCoefficientBounded.mono hSLImpl ?_ (hprodA _ _ _ _ hcoefA (degreeMemSupport hSLImpl hSub a))
  have h1Impl : (1 : ℤ) ≤ a.degree := by exact_mod_cast hdegAux
  have hLe_67 : (1 : ℤ) ≤ Γ := by exact_mod_cast hΓ
  nlinarith
/-- 清分母后证明幂的上界。 -/
private theorem finsuppLeMul {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} {k : ℝ}
    (I : ProjH fun _ : ι => m + 1) (h : idlEqP p 1 I ≤ k) :
    (Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) ≤ k * p ^ m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have e : (Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) =
      idlEqP p 1 I * p ^ m := by
    simp only [idlEqP, natBd, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      nsmul_eq_mul, Pi.one_apply, one_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_succ, pow_succ]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h hpmAux.le
/-- 由多项式不等式推出幂的上界。 -/
private theorem finsuppBound_7 {p m : ℕ} {ι : Type} (I : ProjH fun _ : ι => m + 1) :
    -((2 * m + 1 : ℕ) : ℤ) * Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤
      Finsupp.weight (fun v : inrE fun _ : ι => m + 1 =>
        (p : ℤ) ^ v.1.2 * ((fun _ : ι => (-1 : ℤ)) v.1.1 - 2 * v.1.2)) I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : ((v.1.2 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hj
  push_cast
  nlinarith [mul_nonneg h0 h1, mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 h1)]
/-- 由多项式不等式推出属于dep4。 -/
private theorem coeffMemDep_7 (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) (hSub : PhaseSurjectiveSurjectivePhaseData) {p : ℕ}
    [Fact p.Prime] {m Γ c k : ℕ} {K S ι κ η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    {w : η → WittVector p S} (y : Pt p ι (psIdl S fun _ : κ => m + 1))
    (hy : ∀ l, IsWittCoefficientBounded p m Γ c K w (-1) (y l)) (Q : MatCoeffCarrier K (m + 1) ι) (hQ : Q ∈ smDep p _ K 1 k)
    (I : ProjH fun _ : κ => m + 1) :
    (ev K _ y Q).coeff I ∈ dep4 p m c K w
      (Finsupp.weight (wittVector_38 p m Γ) I + (2 * m + 1 : ℕ) * k * p ^ m) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := monotoneLeDep (p := p) (m := m) (c := c) (K := K) hSLImpl w
  obtain ⟨-, -, hmonAux⟩ := hSub p m K S κ (dep4 p m c K w) (wittVector_38 p m Γ) hmono h1 hmul
  have hm := hmonAux ι (fun _ => -1) _ hy
  rw [Q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun I' hI' => ?_
  rw [show monomial I' (Q.coeff I') = Q.coeff I' • monomial I' (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul]
  refine Submodule.smul_mem _ _ (hmono ?_ (hm I' I))
  have hdegAux : idlEqP p 1 I' ≤ k := hQ hI'
  have hw := finsuppLeMul I' hdegAux
  have hw' : Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I' ≤ k * p ^ m := by
    exact_mod_cast hw
  have hn := finsuppBound_7 (p := p) I'
  have : (0 : ℤ) ≤ ((2 * m + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
  nlinarith
/-- 由整数约束推出index恒等式。 -/
private theorem indexEqFinsupp {p : ℕ} {m Γ : ℕ} {κ : Type} (hΓ : 2 * m ≤ Γ)
    (I : ProjH fun _ : κ => m + 1) :
    (index p m Γ I : ℤ) = Finsupp.weight (wittVector_38 p m Γ) I := by
  simp only [index, wittVector_38, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul,
    Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring
/-- 由多项式不等式推出该结论。 -/
theorem leTransLeSelfPow_2 : ArithFixedDegreeCond_29 := by
  intro hSLImpl hSub p _ m Γ θ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w I' hΓ hk hQ hx hg hI
  classical
  have hcCImpl : c ≤ (c + k + 2) ^ 4 :=
    le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
  have hptAux := wittVectorGtAdd_3 (Γ := Γ) (c := (c + k + 2) ^ 4) hSLImpl hSub (by omega) hcCImpl x g hx
    (fun l => ⟨(hg l).1, (hg l).2.1⟩)
  have hmem := coeffMemDep_7 hSLImpl hSub _ hptAux Q hQ I'
  unfold dep4 at hmem
  refine (hSLImpl p K (m + 1) η S w).1 ?_ hmem
  have hw : (Finsupp.weight (wittVector_38 p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m ≤
      ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℤ) * p ^ m := by
    rw [← indexEqFinsupp (by omega)]
    have h : (index p m Γ I' : ℤ) ≤ ((θ + k + 1) * p ^ m : ℕ) := by exact_mod_cast hI
    push_cast at h ⊢
    nlinarith
  have hnum : θ + k + 1 + (2 * m + 1) * k ≤ (c + k + 2) ^ 2 := by nlinarith
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hLogLeR : (((Finsupp.weight (wittVector_38 p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m : ℤ) : ℝ) ≤
      ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℝ) * p ^ m := by exact_mod_cast hw
  have hNumEqDen : ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℝ) ≤ ((c + k + 2) ^ 2 : ℕ) := by
    exact_mod_cast hnum
  rw [div_le_iff₀ hp]
  have hC : (0 : ℝ) ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (((c + k + 2) ^ 4 : ℕ) : ℝ) *
        (((Finsupp.weight (wittVector_38 p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m : ℤ) : ℝ)
      ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) * (((c + k + 2) ^ 2 : ℕ) * p ^ m) :=
        mul_le_mul_of_nonneg_left (hLogLeR.trans (mul_le_mul_of_nonneg_right hNumEqDen hp.le)) hC
    _ = (((c + k + 2) ^ 6 : ℕ) : ℝ) * p ^ m := by push_cast; ring
end Arithmetic.FixedDegree
end
namespace Arithmetic.FixedDegree
/-- 由span推出该结论。 -/
theorem spanInverse : ArithFixedDegreeCond_10 := fun span sub _ inverse =>
  mulEqHaMap (hspanHcard span inverse) (hchartCoeff span sub)
    (matrixDependentCoeffMap subMembershipInr mapAlgHomElimInr
        hmonoSubmod
      hmonoHa span sub)
    (mulEqPowPos span (leTransLeSelfPow_2 span sub)
        (wittVectorEval_4 span sub)
      (indexBound_2 span sub))
    hunitBotEq
end Arithmetic.FixedDegree
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}
/-- 由mpr推出乘积的上界。 -/
private lemma mulLeAdd_11 (hS : UniformlyEncardCond.PrimeCharPCond_2) (a b : ℝ) :
    submodAux_17 p K n x a * submodAux_17 p K n x b ≤ submodAux_17 p K n x (a + b) :=
  Submodule.mul_le.mpr fun _ hy _ hz => (hS p K n η S x).2.2.1 a b _ _ hy hz
/-- 改写后证明属于submodAux_17。 -/
private lemma mulMemSubmod_4 (hS : UniformlyEncardCond.PrimeCharPCond_2) {T : Submodule K S} {y z : S} {a b d : ℝ}
    (hy : y ∈ T * submodAux_17 p K n x a) (hz : z ∈ submodAux_17 p K n x b) (hd : a + b ≤ d) :
    y * z ∈ T * submodAux_17 p K n x d := by
  have h := Submodule.mul_mem_mul hy hz
  rw [mul_assoc] at h
  exact mul_le_mul_right ((mulLeAdd_11 hS a b).trans ((hS p K n η S x).1 hd)) T h
end Lemmas
/-- 由整数约束推出幂的上界。 -/
private lemma powBoundAux_659 {X a b : ℕ} (hX : 2 ≤ X) (ha : a ≤ 9) (hb : b ≤ 9) :
    X ^ a + X ^ b ≤ X ^ 10 := by
  have h0 : 0 < X := by omega
  have h1 := Nat.pow_le_pow_right h0 ha
  have h2 := Nat.pow_le_pow_right h0 hb
  have h3 : 2 * X ^ 9 ≤ X ^ 10 := by
    rw [pow_succ X 9, mul_comm (X ^ 9) X]
    exact Nat.mul_le_mul_right _ hX
  omega
/-- 分情形证明PrimeCharPCond_53。 -/
theorem arithmeticFixedDegreeMap : UniformlyEncardCond.PrimeCharPCond_2 → PrimeCharPCond_86 → PrimeCharPCond_96 →
    PrimeCharPCond_102 → PrimeCharPCond_53 := by
  intro hS hTr hBe isOpenAux_32 p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u y v w 𝔅 I hΓ hk
      hQ eReal_10 hδ
    ht hx hvAux hu hxs hysAux finrankLog_3 hI
  obtain ⟨u₁, hu₁, -⟩ := hu.2
  have hsetAux : CardNatAbsCond_3 p m Γ θ D k c ε N δ Q e x u' t u y v w :=
    ⟨hΓ, hk, hQ, eReal_10, hδ, ht, hx, hvAux, hu, hxs, hysAux⟩
  obtain ⟨M, hsum, hidx, hw, hbig⟩ := hTr p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w
      hsetAux hu₁
  have hlowAux := hBe p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 hsetAux hu₁ finrankLog_3
  have hdescAux := isOpenAux_32 p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 hsetAux hu₁ hlowAux
  have hδ1 : δ ≤ 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have integerAux_15 : N + δ ≤ k + 1 := by omega
  have hIcoInclusion : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have hInrMvPoly : ((c + k + 2) ^ 5 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    powBoundAux_659 (by omega) (by norm_num) (by norm_num)
  have hPowEq_182 : ((c + k + 2) ^ 6 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    powBoundAux_659 (by omega) (by norm_num) (by norm_num)
  have eqnsAux_3 : ((k + 2) ^ 5 : ℕ) + ((k + 2) ^ 5 : ℕ) ≤ ((k + 2) ^ 10 : ℕ) :=
    powBoundAux_659 (by omega) (by norm_num) (by norm_num)
  rw [hsum I hI, Finset.mul_sum]
  refine Submodule.sum_mem _ fun J _ => ?_
  by_cases hM : M J I = 0
  · simp [hM]
  have hJI := hidx J I hM
  by_cases hJA : index p m Γ J < θ * p ^ m
  · apply Submodule.mem_sup_right
    have h1 := hlowAux J hJA
    have h2 := hw J I (N + δ) integerAux_15
    rw [mul_left_comm]
    exact mulMemSubmod_4 hS h1 h2 (by exact_mod_cast hInrMvPoly)
  · push_neg at hJA
    have h1 := hdescAux J (lt_of_le_of_lt hJI hI)
    have h2 := hbig J I (by omega)
    have h3 := hw J I δ (by omega)
    have hsplit : u.coeff 0 ^ ((N + δ) * p ^ m) *
        ((arithmeticFixedDegree_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) =
        (u.coeff 0 ^ (N * p ^ m) * (arithmeticFixedDegree_2 p m Q x u₁ e δ
            ((θ + 1) * p ^ m + 1)).coeff J) *
          (u.coeff 0 ^ (δ * p ^ m) * M J I) := by
      rw [add_mul, pow_add]; ring
    rw [hsplit]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    rw [← hab, add_mul]
    exact Submodule.add_mem_sup (mulMemSubmod_4 hS ha h2 (by exact_mod_cast eqnsAux_3))
      (mulMemSubmod_4 hS hb h3 (by exact_mod_cast hPowEq_182))
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
namespace PrimeCondCond_8
/-- 由整数约束推出该结论。 -/
lemma aDivisibility {p : ℕ} {a : ℤ} (ha : a ≠ 0) (hlt : a.natAbs < p) : ¬ (p : ℤ) ∣ a := by
  intro h
  have h' : p ∣ a.natAbs := Int.natCast_dvd.mp h
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h'
  omega
/-- 由整数约束推出所需的N存在。 -/
lemma addEqKind (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (κ : DepTauDep ι) (D W : ℕ)
    (P₀ : Prop)
    (hL : κ.ShiftCond W) (hp : W < p) (h₀ : κ.kind ≠ 1 → P₀) :
    ∃ N δ : ℕ, N + δ = κ.valuationEqOne_2 D W ∧ IntMetricSpaceMulActionDepClass p D W κ.e (if κ.kind = 2 then 1 else 0) N ∧
      (δ = 1 ∧ (if κ.kind = 2 then 1 else 0) = 0 ∨ δ = 0 ∧ P₀) ∧
      N ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
  obtain ⟨hW, he, hi⟩ := hL
  have hk : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases hk κ.kind with h | h | h
  · refine ⟨0, 0, ?_, Or.inl ⟨he h, by simp [h], rfl⟩,
        Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [DepTauDep.valuationEqOne_2, h]
  · refine ⟨D + 2 * ∑ l, (κ.e l).natAbs, 1, ?_, Or.inr (Or.inl ⟨⟨κ.i₀, ?_⟩, by simp [h], rfl⟩),
      Or.inl ⟨rfl, by simp [h]⟩, by omega⟩
    · simp [DepTauDep.valuationEqOne_2, h]
    · exact aDivisibility (hi h) (lt_of_le_of_lt (hW κ.i₀) hp)
  · refine ⟨W + ∑ l, (κ.e l).natAbs, 0, ?_, Or.inr (Or.inr ⟨by simp [h], rfl⟩),
      Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [DepTauDep.valuationEqOne_2, h]
end PrimeCondCond_8
open PrimeCondCond_8 in
/-- 由多项式不等式推出PrimeCondCond_8。 -/
theorem castGtHsize : PrimeCondCond_8 := by
  intro hL hW hM hD p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f I hC hΓ
      hk finrankLog_3 hI
  obtain ⟨hxu, -, castGt_2⟩ := hC.completionGt.2 f
  obtain ⟨hy0, -, -, -⟩ := castGt_2 j
  have hsize := hC.size
  have hbalanced := hC.degree_lt
  have hShape := hC.addLtCard.2.2.2.1 f
  obtain ⟨N, δ, hNatDegreeBound_2, hSubalgebraMemArith, hδ, hN⟩ := addEqKind p (P.shape f) D W _ hShape
      (by have := hC.hGLtP; omega) hy0
  have hsum : ∑ l, ((P.shape f).e l).natAbs ≤ (s + r) * W := by
    calc ∑ l, ((P.shape f).e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W :=
          Finset.sum_le_sum fun l _ => hShape.1 l
      _ = (s + r) * W := by simp
  have hnW : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hnDImpl : (s + r) * (D + 1) ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have toIntegerAux : (g + 1) ^ 3 = g * (g * g) + 3 * (g * g) + 3 * g + 1 := by ring
  have hgg : 2 * g ≤ g * (g * g) + 3 := by
    rcases Nat.lt_or_ge g 2 with h | h
    · interval_cases g <;> simp
    · nlinarith [Nat.mul_le_mul h h]
  rw [toIntegerAux] at hk
  have hQ : Q ∈ smDep p _ K 1 k := by
    refine hD p m K _ Q k fun b hb => ?_
    calc ∑ l, domDeg p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.primeCharP_3.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  have eReal_10 := hM p m K _ Q D _ k (P.shape f).e _ N (by omega) (hC.primeCharP_3.2.2.2 _ _ N hSubalgebraMemArith)
  have hu := (hC.units.2.1 (P.shape f).real).1
  have hinv : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 := by
    obtain ⟨a', ha', -⟩ := hu.2
    exact Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ ha')
  have hchart : ∀ l a, z.u (P.shape f).real * P.chartA z j f l a = z.x l *
      (z.u (P.shape f).real * z.y j f (some l, a) + ((P.shape f).e l : WittVector p S) * z.y j f
          (none, a)) := by
    intro l a
    simp only [ShapeKind.chartA]
    linear_combination (z.x l * ((P.shape f).e l : WittVector p S) * z.y j f (none, a)) * hinv
  have hIcoInclusion := hW p m Γ θ' D k g _ N δ K S (Fin s ⊕ Fin r) (Fin (s + r)) η Q (P.shape f).e z.x
      (z.u' f) (z.t f)
    (z.u (P.shape f).real) (z.y j f) (P.chartA z j f) w 𝔅 I hΓ
        (by simp only [Fintype.card_sum, Fintype.card_fin]; split_ifs <;> omega) hQ eReal_10 hδ
    (fun l => (hxu l).2) (fun l => (hxu l).1) hchart hu (fun l => hC.units.1 l)
    (fun i => hC.elements.2.2 (some j) f (Sum.inl (Sum.inr i))) finrankLog_3 hI
  rw [hNatDegreeBound_2] at hIcoInclusion
  refine SetLike.le_def.mp (sup_le_sup_right (mul_le_mul_right ?_ _) _) hIcoInclusion
  have hsub := (hL p K (m + 1) _ S (P.evalE2 z (some j) f)).2.2.2.2.2.2.2 _
    (Sum.elim (Sum.elim (fun o : Option (Fin s ⊕ Fin r) => o.elim (z.u (P.shape f).real) (z.u' f))
        (z.t f))
      (z.y j f)) 1 ((k + 2) ^ 10 : ℕ) fun l => by
        rw [Nat.cast_one]; exact (hL p K (m + 1) _ S (P.evalE2 z (some j) f)).2.2.2.1 (Sum.inl l)
  simpa using hsub
end Arithmetic.FixedDegree
end
end

/- P.M71315 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
section Graded
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
/-- 要求属于Finsupp.weight。 -/
private def IsLocalIdeal (Φ : ℤ → Submodule K S) (ω : (inrE fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (psIdl S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))
/-- 要求WittVector等条件同时成立。 -/
private def ClA (Φ : ℤ → Submodule K S) (ω : (inrE fun _ : κ => m + 1) → ℤ) : Prop :=
  (∀ γ (a b : WittVector p (psIdl S fun _ : κ => m + 1)), IsLocalIdeal Φ ω γ a → IsLocalIdeal Φ ω γ b →
    IsLocalIdeal Φ ω γ (a + b) ∧ IsLocalIdeal Φ ω γ (-a)) ∧
  ∀ γ γ' (a b : WittVector p (psIdl S fun _ : κ => m + 1)), IsLocalIdeal Φ ω γ a → IsLocalIdeal Φ ω γ' b →
    IsLocalIdeal Φ ω (γ + γ') (a * b)
variable {Φ : ℤ → Submodule K S} {ω : (inrE fun _ : κ => m + 1) → ℤ} {γ γ' : ℤ}
  {a b : WittVector p (psIdl S fun _ : κ => m + 1)}
/-- 化简后证明IsLocalIdeal。 -/
private lemma wittVectorGtAdd_2 (γ : ℤ) : IsLocalIdeal (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]
omit [Fact p.Prime] in
/-- 由线性关系推出IsLocalIdeal。 -/
private lemma IsLocalIdeal.mono (hΦ : Monotone Φ) (ha : IsLocalIdeal Φ ω γ a) (h : γ' ≤ γ) :
    IsLocalIdeal Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)
/-- 由hC.1推出IsLocalIdeal。 -/
private lemma IsLocalIdeal.add (hC : ClA (p := p) Φ ω) (ha : IsLocalIdeal Φ ω γ a) (hb : IsLocalIdeal Φ ω γ b) :
    IsLocalIdeal Φ ω γ (a + b) := (hC.1 γ a b ha hb).1
/-- 由hC.1推出IsLocalIdeal。 -/
private lemma IsLocalIdeal.exAlgClos (hC : ClA (p := p) Φ ω) (ha : IsLocalIdeal Φ ω γ a) : IsLocalIdeal Φ ω γ (-a) :=
  (hC.1 γ a a ha ha).2
/-- 由线性关系推出IsLocalIdeal。 -/
private lemma IsLocalIdeal.coeffEq_54 (hC : ClA (p := p) Φ ω) (hΦ : Monotone Φ)
    (ha : IsLocalIdeal Φ ω γ a) (hb : IsLocalIdeal Φ ω γ' b) (h : 0 ≤ γ') : IsLocalIdeal Φ ω γ (a * b) :=
  (hC.2 γ γ' a b ha hb).mono hΦ (by linarith)
/-- 整理多项式得IsLocalIdeal。 -/
private lemma IsLocalIdeal.monotonePowZero (hC : ClA (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) (hb : IsLocalIdeal Φ ω γ b) : ∀ a : ℕ, IsLocalIdeal Φ ω γ ((1 + b) ^ a - 1)
  | 0 => by
    rw [pow_zero, sub_self]
    exact wittVectorGtAdd_2 γ
  | a + 1 => by
    have ih := IsLocalIdeal.monotonePowZero hC hΦ hγ hb a
    have e : (1 + b) ^ (a + 1) - 1 = ((1 + b) ^ a - 1) + (((1 + b) ^ a - 1) * b + b) := by ring
    rw [e]
    exact ih.add hC ((ih.coeffEq_54 hC hΦ hb hγ).add hC hb)
/-- 整理多项式得IsLocalIdeal。 -/
private lemma IsLocalIdeal.monotoneRange (hC : ClA (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) (hb : IsLocalIdeal Φ ω γ b) :
    ∀ n : ℕ, IsLocalIdeal Φ ω γ (∑ i ∈ Finset.range (n + 1), (-b) ^ i - 1)
  | 0 => by
    rw [zero_add, Finset.sum_range_one, pow_zero, sub_self]
    exact wittVectorGtAdd_2 γ
  | n + 1 => by
    have ih := IsLocalIdeal.monotoneRange hC hΦ hγ hb n
    have e : ∑ i ∈ Finset.range (n + 1 + 1), (-b) ^ i - 1 =
        (∑ i ∈ Finset.range (n + 1), (-b) ^ i - 1) * (-b) + (-b) := by
      rw [Finset.sum_range_succ']
      simp only [pow_succ, ← Finset.sum_mul, pow_zero]
      ring
    rw [e]
    exact (ih.coeffEq_54 hC hΦ (hb.exAlgClos hC) hγ).add hC (hb.exAlgClos hC)
/-- 整理多项式得IsLocalIdeal。 -/
private lemma IsLocalIdeal.monotoneWittVector_4 (hC : ClA (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) {h : WittVector p (psIdl S fun _ : κ => m + 1)} (hh : IsLocalIdeal Φ ω γ h) (e : ℤ)
    (n : ℕ) : IsLocalIdeal Φ ω γ (wittVector_24 p h e (n + 1) - 1) := by
  have hA := hh.monotonePowZero hC hΦ hγ e.toNat
  have hB := (hh.monotoneRange hC hΦ hγ n).monotonePowZero hC hΦ hγ (-e).toNat
  have eq : wittVector_24 p h e (n + 1) - 1 = ((1 + h) ^ e.toNat - 1) +
      (((1 + h) ^ e.toNat - 1) *
        ((1 + (∑ i ∈ Finset.range (n + 1), (-h) ^ i - 1)) ^ (-e).toNat - 1) +
        ((1 + (∑ i ∈ Finset.range (n + 1), (-h) ^ i - 1)) ^ (-e).toNat - 1)) := by
    rw [wittVector_24]
    ring
  rw [eq]
  exact hA.add hC ((hA.coeffEq_54 hC hΦ hB hγ).add hC hB)
omit [Fact p.Prime] in
/-- 化简后证明系数恒等式。 -/
private lemma aevalIdEqZero {o : κ} {j : ℕ} (hj : j < m + 1) :
    (aevalId p (fun _ : κ => m + 1) S o).coeff j = X (⟨(o, j), hj⟩ : inrE fun _ : κ => m + 1) := by
  simp only [aevalId, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl
omit [Fact p.Prime] in
/-- 改写后证明IsLocalIdeal。 -/
private lemma aevalEqGtAdd (honeA : (1 : S) ∈ Φ 0) (hω : ∀ v, ω v = p ^ v.1.2 * (γ - 2 * v.1.2))
    (o : κ) : IsLocalIdeal Φ ω γ (aevalId p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [aevalIdEqZero hj']
  erw [MvPolynomial.coeff_X]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : inrE fun _ : κ => m + 1, Finsupp.weight ω (Finsupp.single v 1) = ω v := by
      intro v
      simp [Finsupp.weight_apply]
    erw [hw, hω]
    simpa using honeA
  · exact zero_mem _
/-- 改写后证明IsLocalIdeal。 -/
private lemma wittVectorGtAdd {s : WittVector p S}
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    IsLocalIdeal Φ ω γ (WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with hI
  · subst hI
    simpa using hs j hj
  · exact zero_mem _
end Graded
section EtaleCoord
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]
  {Φ : ℤ → Submodule K S} {ω : (inrE fun _ : Option ι => m + 1) → ℤ}
omit [Fact p.Prime] in
/-- 整理多项式得乘积恒等式。 -/
private lemma addEq_283 {A : Type} [CommRing A] (a W η : A) :
    a * W * (1 + η) - a = a * ((W - 1) + ((W - 1) * η + η)) := by ring
/-- 由线性关系推出IsLocalIdeal。 -/
private lemma monotoneWittVector_5 (hC : ClA (p := p) Φ ω) (hΦ : Monotone Φ) (honeA : (1 : S) ∈ Φ 0)
    {Γ integerAux_31 wittVector_126 : ℤ} (hω : ∀ v, ω v = p ^ v.1.2 * (Γ - 2 * v.1.2)) (hΓ : 0 ≤ Γ) (hValueNonpos_2 : wittVector_126 ≤ 0)
    (hAddNonneg_5 : 0 ≤ Γ + wittVector_126) {x : Pt p ι S} {u₁ : WittVector p S}
    (hx : ∀ l, IsLocalIdeal Φ ω integerAux_31 (WittVector.map C (x l))) (hu : IsLocalIdeal Φ ω wittVector_126 (WittVector.map C u₁))
    (e : ι → ℤ) {δ : ℕ} (hδ : δ ≤ 1) (n : ℕ) (l : ι) :
    IsLocalIdeal Φ ω (integerAux_31 + (Γ + wittVector_126))
      (wittVectorWittVector p m x u₁ e δ (n + 1) l - WittVector.map C (x l)) := by
  have hη : IsLocalIdeal Φ ω Γ (aevalId p (fun _ : Option ι => m + 1) S (some l)) := aevalEqGtAdd honeA hω _
  have hh : IsLocalIdeal Φ ω (Γ + wittVector_126) ((δ : WittVector p (psIdl S fun _ : Option ι => m + 1)) *
      WittVector.map C u₁ * aevalId p (fun _ : Option ι => m + 1) S none) := by
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [Nat.cast_zero, zero_mul, zero_mul]
      exact wittVectorGtAdd_2 _
    · rw [Nat.cast_one, one_mul, add_comm]
      exact hC.2 _ _ _ _ hu (aevalEqGtAdd honeA hω _)
  have hW := hh.monotoneWittVector_4 hC hΦ hAddNonneg_5 (e l) n
  rw [wittVectorWittVector, addEq_283]
  exact hC.2 _ _ _ _ (hx l) (hW.add hC ((hW.coeffEq_54 hC hΦ hη hΓ).add hC
    (hη.mono hΦ (by linarith))))
end EtaleCoord
section Expansion
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]
/-- 用外延性验证系数恒等式。 -/
private lemma wittVectorEqShift (x : Pt p ι S) (ζ : Pt p ι (psIdl S fun _ : Option ι => m + 1))
    (Q : MatCoeffCarrier K (m + 1) ι) (J : ProjH fun _ : Option ι => m + 1) :
    (ev K _ (fun l => WittVector.map C (x l) + ζ l) Q).coeff J =
      ∑ I ∈ (shift p m x Q).support,
        (shift p m x Q).coeff I * (ev K _ ζ (monomial I 1)).coeff J := by
  classical
  let φ : (psIdl S fun _ : ι => m + 1) →ₐ[S] psIdl S fun _ : Option ι => m + 1 :=
    aeval fun v => (ζ v.1.1).coeff v.1.2
  let z : Pt p ι (psIdl S fun _ : ι => m + 1) :=
    Pt.map (C : S →+* psIdl S fun _ : ι => m + 1) x + aevalId p (fun _ : ι => m + 1) S
  have hz : shift p m x Q = ev K _ z Q := rfl
  have hC : ∀ l, WittVector.map φ.toRingHom (WittVector.map C (x l)) =
      WittVector.map C (x l) := by
    intro l
    ext n
    simp [WittVector.map_coeff, φ]
  have hcoord : ∀ v : inrE fun _ : ι => m + 1,
      (WittVector.map C (x v.1.1) + ζ v.1.1).coeff v.1.2 = φ ((z v.1.1).coeff v.1.2) := by
    intro v
    have hj : v.1.2 < m + 1 := v.2
    have htrAux : WittVector.truncate (m + 1) (WittVector.map φ.toRingHom (z v.1.1)) =
        WittVector.truncate (m + 1) (WittVector.map C (x v.1.1) + ζ v.1.1) := by
      simp only [z, Pi.add_apply, map_add]
      congr 1
      · exact congrArg _ (hC v.1.1)
      · refine TruncatedWittVector.ext fun i => ?_
        rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
          aevalIdEqZero i.2]
        simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        erw [aeval_X]
    have := congrArg (fun y => y.coeff ⟨v.1.2, hj⟩) htrAux
    simp only [WittVector.coeff_truncate, WittVector.map_coeff] at this
    exact this.symm
  have hom : (aeval fun v : inrE (fun _ : ι => m + 1) =>
      (WittVector.map C (x v.1.1) + ζ v.1.1).coeff v.1.2 : MatCoeffCarrier K (m + 1) ι →ₐ[K] _) =
      (φ.restrictScalars K).comp (aeval fun v => (z v.1.1).coeff v.1.2) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [aeval_X, AlgHom.comp_apply, aeval_X, AlgHom.restrictScalars_apply]
    exact hcoord v
  have key : ev K _ (fun l => WittVector.map C (x l) + ζ l) Q = φ (shift p m x Q) := by
    rw [hz]
    exact congrArg (fun f => f Q) hom
  rw [key]
  conv_lhs => rw [(shift p m x Q).as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [φ, ev, aeval_monomial, map_one, one_mul, MvPolynomial.algebraMap_eq, coeff_C_mul]
end Expansion
section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
omit [Fact p.Prime] in
/-- 由整数约束推出index恒等式。 -/
private lemma finsuppEqIndex {κ : Type} {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (I : ProjH fun _ : κ => m + 1) :
    ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight
      (fun v : inrE (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hvAux : v.1.2 < m + 1 := v.2
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  ring
omit [Fact p.Prime] in
/-- 由整数约束推出幂非负。 -/
private lemma logNonneg5 {κ : Type} {γ : ℤ} (hγ : 2 * m ≤ γ) (I : ProjH fun _ : κ => m + 1) :
    0 ≤ Finsupp.weight
      (fun v : inrE (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * (γ - 2 * v.1.2)) I := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_nonneg fun v _ => ?_
  have hvAux : v.1.2 < m + 1 := v.2
  have h : (0 : ℤ) ≤ γ - 2 * v.1.2 := by omega
  rw [nsmul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) h)
/-- 由整数约束推出该量非负。 -/
private lemma valueNonneg_129 {K S : Type} [Field K] [CommRing S] [Algebra K S] {a : ℤ}
    {X : Submodule K S} {y : S} (h : y ∈ (if a < 0 then ⊥ else X)) (hy : y ≠ 0) :
    0 ≤ a ∧ y ∈ X := by
  split_ifs at h with ha
  · exact absurd ((Submodule.mem_bot K).1 h) hy
  · exact ⟨by omega, h⟩
omit [Fact p.Prime] in
/-- 由线性关系推出幂的上界。 -/
private lemma powBoundAux_733 {c j : ℕ} (hp : 0 < p) :
    (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) ≤
      (c : ℝ) * ((-((p : ℤ) ^ j * (-1 - 2 * (j : ℤ))) : ℤ) : ℝ) / (p : ℝ) ^ m := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have key : (c : ℝ) * (-((p : ℝ) ^ j * (-1 - 2 * (j : ℝ)))) * (p : ℝ) ^ (m + 1) -
      (c : ℝ) * (p : ℝ) ^ (j + 1) * (p : ℝ) ^ m = (c : ℝ) * p ^ j * p ^ m * p * (2 * j) := by ring
  have : 0 ≤ (c : ℝ) * p ^ j * p ^ m * p * (2 * j) := by positivity
  linarith
end Weights
/-- 分情形证明该结论。 -/
theorem haMulOne : ArithFixedDegreeCond_46 := by
  intro hSLImpl hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 hsetAux hu₁ finrankLog_3
    J hJA
  classical
  obtain ⟨hΓ, hk, -, -, hδ, -, -, -, ⟨-, a', hAnalyticAtEqAnalyticAtWeierstrass, ha'⟩, hx, -⟩ := hsetAux
  have hWittVector_10 : u₁ = a' := by
    calc u₁ = u₁ * (u * a') := by rw [hAnalyticAtEqAnalyticAtWeierstrass, mul_one]
      _ = (u * u₁) * a' := by ring
      _ = a' := by rw [hu₁, one_mul]
  rw [← hWittVector_10] at ha'
  have hδ1 : δ ≤ 1 := by rcases hδ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨hmono, honeA, hHmono_16, -, -, -, -, -⟩ := hSLImpl p K (m + 1) η S w
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set n := (θ + 1) * p ^ m with hn
  let ζ : Pt p ι (psIdl S fun _ : Option ι => m + 1) := fun l =>
    wittVectorWittVector p m x u₁ e δ (n + 1) l - WittVector.map C (x l)
  have hP : arithmeticFixedDegree_2 p m Q x u₁ e δ (n + 1) =
      ev K _ (fun l => WittVector.map C (x l) + ζ l) Q := by
    have hptAux : wittVectorWittVector p m x u₁ e δ (n + 1) =
        fun l => WittVector.map C (x l) + ζ l := by
      funext l
      exact (add_sub_cancel _ _).symm
    rw [arithmeticFixedDegree_2, hptAux]
  rw [hP, wittVectorEqShift]
  refine Submodule.sum_mem _ fun I _ => ?_
  by_cases h0 : (ev K _ ζ (monomial I 1)).coeff J = 0
  · rw [h0, mul_zero]
    exact zero_mem _
  let ω : (inrE fun _ : Option ι => m + 1) → ℤ := fun v =>
    (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)
  have hFinsuppEqIndex_2 : Finsupp.weight ω J = (index p m Γ J : ℤ) := (finsuppEqIndex (by omega) J).symm
  have hJ' : (index p m Γ J : ℤ) < θ * (p : ℤ) ^ m := by exact_mod_cast hJA
  let Φ₁ : ℤ → Submodule K S := fun a => if a < 0 then ⊥ else ⊤
  have hΦ₁ : Monotone Φ₁ := by
    intro a b hab
    simp only [Φ₁]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; omega)
  have hCardEqBy_28 : (1 : S) ∈ Φ₁ 0 := by simp [Φ₁]
  have hAddEqBy_23 : ∀ a b, Φ₁ a * Φ₁ b ≤ Φ₁ (a + b) := by
    intro a b
    simp only [Φ₁]
    split_ifs <;> first | (exfalso; omega) | simp
  obtain ⟨hWittVector_21, hWittVector_25, hsub₁⟩ := hSub p m K S (Option ι) Φ₁ ω hΦ₁ hCardEqBy_28 hAddEqBy_23
  have hC₁ : ClA (p := p) Φ₁ ω := ⟨hWittVector_21, hWittVector_25⟩
  have hWittVectorEq_17 : ∀ s : WittVector p S, IsLocalIdeal Φ₁ ω 0 (WittVector.map C s) := fun s =>
    wittVectorGtAdd fun j _ => by
      have h1 := pow_nonneg (Int.natCast_nonneg p) j
      have h2 := Int.natCast_nonneg j
      have hnn : ¬ (-((p : ℤ) ^ j * (0 - 2 * j)) < 0) := by nlinarith
      simp only [Φ₁, hnn, ↓reduceIte]
      exact Submodule.mem_top
  have hζ₁ : ∀ l, IsLocalIdeal Φ₁ ω Γ (ζ l) := fun l =>
    (monotoneWittVector_5 hC₁ hΦ₁ hCardEqBy_28 (fun _ => rfl) (by positivity) le_rfl (by positivity)
      (fun l => hWittVectorEq_17 _) (hWittVectorEq_17 _) e hδ1 n l).mono hΦ₁ (by simp)
  have hv₁ := hsub₁ ι (fun _ => (Γ : ℤ)) ζ hζ₁ I J
  beta_reduce at hv₁
  obtain ⟨hValueNonneg_177, -⟩ := valueNonneg_129 hv₁ h0
  have hI := finsuppEqIndex (p := p) (κ := ι) (by omega : 2 * m ≤ Γ) I
  rw [← hI] at hValueNonneg_177
  have hle : (index p m Γ I : ℤ) < θ * (p : ℤ) ^ m := by linarith
  have hlowAux : (shift p m x Q).coeff I ∈ 𝔅 := finrankLog_3 I (by exact_mod_cast hle)
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  let Φ₂ : ℤ → Submodule K S := fun a =>
    if a < 0 then ⊥ else submodAux_17 p K (m + 1) w ((c : ℝ) * a / (p : ℝ) ^ m)
  have hΦ₂ : Monotone Φ₂ := by
    intro a b hab
    simp only [Φ₂]
    split_ifs
    · exact le_rfl
    · exact bot_le
    · exfalso; omega
    · exact hmono (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (Nat.cast_nonneg c)) hp0.le)
  have hWittVector_14 : (1 : S) ∈ Φ₂ 0 := by simpa [Φ₂] using honeA
  have hAddEqBy_29 : ∀ a b, Φ₂ a * Φ₂ b ≤ Φ₂ (a + b) := by
    intro a b
    by_cases ha : a < 0
    · simp [Φ₂, ha]
    by_cases hb : b < 0
    · simp [Φ₂, hb]
    have hab : ¬ a + b < 0 := by omega
    simp only [Φ₂, ha, hb, hab, ↓reduceIte]
    refine Submodule.mul_le.2 fun y hy z hz => ?_
    have e : (c : ℝ) * ((a + b : ℤ) : ℝ) / (p : ℝ) ^ m = c * a / p ^ m + c * b / p ^ m := by
      push_cast
      ring
    rw [e]
    exact hHmono_16 _ _ y z hy hz
  obtain ⟨hWittVector_34, hWittVector_32, hTotalDegreeEqBy_3⟩ := hSub p m K S (Option ι) Φ₂ ω hΦ₂ hWittVector_14 hAddEqBy_29
  have hC₂ : ClA (p := p) Φ₂ ω := ⟨hWittVector_34, hWittVector_32⟩
  have hWittVector_13 : ∀ s : WittVector p S, OfEquivEquivCond p K (m + 1) w c s →
      IsLocalIdeal Φ₂ ω (-1) (WittVector.map C s) := fun s hs => wittVectorGtAdd fun j hj => by
    have h1 := pow_nonneg (Int.natCast_nonneg p) j
    have h2 := Int.natCast_nonneg j
    have hnn : ¬ (-((p : ℤ) ^ j * (-1 - 2 * j)) < 0) := by nlinarith
    simp only [Φ₂, hnn, ↓reduceIte]
    exact hmono (powBoundAux_733 hp) (hs j (by omega))
  have hζ₂ : ∀ l, IsLocalIdeal Φ₂ ω (-1 + ((Γ : ℤ) + -1)) (ζ l) := fun l =>
    monotoneWittVector_5 hC₂ hΦ₂ hWittVector_14 (fun _ => rfl) (by positivity) (by norm_num) (by omega)
      (fun l => hWittVector_13 _ (hx l).1) (hWittVector_13 _ ha') e hδ1 n l
  have hv₂ := hTotalDegreeEqBy_3 ι (fun _ => -1 + ((Γ : ℤ) + -1)) ζ hζ₂ I J
  beta_reduce at hv₂
  obtain ⟨-, hCoordMemMaxContactIdeal_2⟩ := valueNonneg_129 hv₂ h0
  have hw₀ := logNonneg5 (p := p) (κ := ι) (γ := -1 + ((Γ : ℤ) + -1)) (by omega) I
  have hA : ((Finsupp.weight ω J - Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I : ℤ) : ℝ) ≤ θ * (p : ℝ) ^ m := by
    have : Finsupp.weight ω J - Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) =>
        (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I ≤ θ * (p : ℤ) ^ m := by linarith
    exact_mod_cast this
  have hθ : c * θ ≤ (c + k + 2) ^ 5 := by
    calc c * θ ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (c + k + 2) ^ 2 := (sq _).symm
      _ ≤ (c + k + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hdegAux : (c : ℝ) * ((Finsupp.weight ω J - Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I : ℤ) : ℝ) / (p : ℝ) ^ m ≤
      (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp0]
    calc (c : ℝ) * _ ≤ c * (θ * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg c)
      _ = ((c * θ : ℕ) : ℝ) * (p : ℝ) ^ m := by push_cast; ring
      _ ≤ (((c + k + 2) ^ 5 : ℕ) : ℝ) * (p : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hθ) hp0.le
  exact Submodule.mul_mem_mul hlowAux (hmono hdegAux hCoordMemMaxContactIdeal_2)
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
/-- 由多项式不等式推出属于submodAux_17。 -/
lemma ConstantCoeffApplyTeichmullerTheory.coeffMemAdd_9 (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) {p : ℕ} [Fact p.Prime] {m c N θ δ : ℕ}
    {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S)
    (u u₁ : WittVector p S) (hu : OfEquivEquivCond p K (m + 1) w c u) (hu₁ : OfEquivEquivCond p K (m + 1) w c u₁)
    (hδ : δ = 0 ∨ δ = 1) :
    ∀ j ≤ θ, u.coeff 0 ^ (N * p ^ m) * ((δ : S) * u₁.coeff 0 ^ p ^ m) ^ j ∈
      submodAux_17 p K (m + 1) w (((N + θ) * c : ℕ) : ℝ) := by
  intro j hj
  obtain ⟨hmono, -, hmul, -⟩ := hSLImpl p K (m + 1) η S w
  have hCoeffEqBy_5 := ConstantCoeffApplyTeichmullerTheory.powMemMul_6 hSLImpl (m + 1) w (ConstantCoeffApplyTeichmullerTheory.coeffMemAdd_5 hSLImpl m c w hu) N
  have hInlEq_5 : (δ : S) ∈ submodAux_17 p K (m + 1) w 0 := by
    have := ConstantCoeffApplyTeichmullerTheory.addMembership_4 hSLImpl (K := K) m w δ
    simpa using this
  have hr := hmul _ _ _ _ hInlEq_5 (ConstantCoeffApplyTeichmullerTheory.coeffMemAdd_5 hSLImpl m c w hu₁)
  have hrj := ConstantCoeffApplyTeichmullerTheory.powMemMul_6 hSLImpl (m + 1) w hr j
  rw [← pow_mul, mul_comm (p ^ m) N] at hCoeffEqBy_5
  refine hmono ?_ (hmul _ _ _ _ hCoeffEqBy_5 hrj)
  have : (j : ℝ) ≤ θ := by exact_mod_cast hj
  push_cast
  nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
/-- 由多项式不等式推出该结论。 -/
theorem arithmeticFixedDegree_18 : ArithFixedDegreeCond_40 := by
  intro hSLImpl hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 hsetAux hu1 hlowAux
    J hJA
  classical
  obtain ⟨hΓ, hk, -, hT, hδ, ht, hxu, -, hUuImpl, hUx, -⟩ := hsetAux
  obtain ⟨R, aevalCoeff_5, hR⟩ := hT
  have hWittVector_9 : δ = 0 ∨ δ = 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hεδ : ε = 0 ∨ δ = 0 := by
    rcases hδ with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hu0 : IsUnit (u.coeff 0) := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu1
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hx : ∀ l, IsUnit ((x l).coeff 0) := fun l => by
    obtain ⟨-, a', ha', -⟩ := hUx l
    have := congrArg (fun z => WittVector.constantCoeff z) ha'
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hu₁ : OfEquivEquivCond p K (m + 1) w c u₁ := by
    obtain ⟨-, a', ha', hHa_2⟩ := hUuImpl
    have : a' = u₁ := by
      calc a' = (u₁ * u) * a' := by rw [mul_comm u₁ u, hu1, one_mul]
        _ = u₁ := by rw [mul_assoc, ha', mul_one]
    rwa [← this]
  have hmono := (hSLImpl p K (m + 1) η S w).1
  set B := (θ + 1) * p ^ m with hB
  set SubmodCardCond_3 := arithmeticFixedDegree_2 p m Q x u₁ e δ (B + 1) with hKC
  set F : Polynomial ℤ := (1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
    (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat) with hArgEq
  have hF : F.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hArgEq]
    simp [Polynomial.eval_finsetSum, ConstantCoeffApplyTeichmullerTheory.rangeEqOne_2 (Nat.succ_pos B)]
  have key := ConstantCoeffApplyTeichmullerTheory.idealQuotient_2 (θ := θ) (N := N) (D := D) hSub hΓ Q e R hR x u' t u u₁
    hu1 hx hu0 ht hxu hεδ hWittVector_9
  have hcoefA := ConstantCoeffApplyTeichmullerTheory.coeffEqZero_8 (Ideal.Quotient.eq.mp key) hJA
  rw [coeff_sub, sub_eq_zero, coeff_C_mul] at hcoefA
  have hL := ConstantCoeffApplyTeichmullerTheory.polynomialEval_3 hSLImpl (by omega) w 𝔅 (((c + k + 2) ^ 5 : ℕ) : ℝ)
    (((N + θ) * c : ℕ) : ℝ) _ _ F hF SubmodCardCond_3 J hJA hlowAux
    (ConstantCoeffApplyTeichmullerTheory.coeffMemAdd_9 hSLImpl w u u₁ hUuImpl.1 hu₁ hWittVector_9)
  have hW := ConstantCoeffApplyTeichmullerTheory.elimInrMemSubmod (b := B) (D := D) (θ := θ) hWittVector_9 R aevalCoeff_5 u u' t y J
    (lt_of_le_of_lt (ConstantCoeffApplyTeichmullerTheory.finsuppWeightLeIndex hΓ J) hJA)
  rw [hcoefA] at hL
  have hsplit : u.coeff 0 ^ (N * p ^ m) * SubmodCardCond_3.coeff J =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
          (ConstantCoeffApplyTeichmullerTheory.elimInr_24 p m B δ D R u u' fun l => (t l).coeff 0).coeff J -
        ((∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          (ConstantCoeffApplyTeichmullerTheory.elimInr_24 p m B δ D R u u' fun l => (t l).coeff 0).coeff J - u.coeff
              0 ^ (N * p ^ m) * SubmodCardCond_3.coeff J) := by
    rw [Finset.prod_pow]; ring
  rw [hsplit]
  refine Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mul_mem_mul
    (Submodule.mem_span_singleton_self _) ((hSLImpl p K (m + 1) _ S _).1 ?_ hW)))
        (Submodule.mem_sup_right
      (mul_le_mul' le_rfl (hmono ?_) hL))
  · have h4 : 2 ^ 4 ≤ (k + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 2 * (k + 2) ≤ (k + 2) ^ 5 := by rw [pow_succ]; nlinarith
    exact_mod_cast (show k + θ + 1 ≤ (k + 2) ^ 5 by omega)
  · have h1 : k ≤ (c + k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
    have h2 : (N + θ) * c ≤ (c + k + 2) ^ 5 * (c + k + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (c + k + 2) ^ 5 + (N + θ) * c ≤ (c + k + 2) ^ 6 := by
      rw [show (c + k + 2) ^ 6 = (c + k + 2) ^ 5 * (c + k + 1) + (c + k + 2) ^ 5 by ring]; omega
    exact_mod_cast h3
end Arithmetic.FixedDegree
end
namespace Arithmetic.FixedDegree
/-- 由span推出该结论。 -/
theorem spanLin : ArithFixedDegreeCond_16 := fun span sub lin =>
  arithmeticFixedDegreeMap span
    (powPosOut_3 span lin (aevalEqWittVector_2 sub)
        (hmonoOut span sub (subsingletonOrNontrivialCoeff span sub)))
    (haMulOne span sub) (arithmeticFixedDegree_18 span sub)
end Arithmetic.FixedDegree
end

/- P.M32109 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
namespace PrimeCondCond_4
/-- 整理多项式得index的上界。 -/
theorem indexLeSum (p : ℕ) [Fact p.Prime] (m Γ : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : ProjH fun _ : ι => m + 1) : index p m Γ I ≤ Γ * ∑ l, domDeg p I l := by
  simp only [index, domDeg, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) ≤ I v * (p ^ v.1.2 * Γ) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = Γ * (I v * p ^ v.1.2) := by ring
/-- 整理多项式得属于submodAux_17。 -/
theorem comapLinMap (bGt : UniformlyEncardCond.PrimeCharPCond_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (a : ℝ) (y : S)
    (hy : y ∈ submodAux_17 p K n x a) : ∀ N : ℕ, y ^ N ∈ submodAux_17 p K n x (N * a)
  | 0 => by simpa using (bGt p K n η S x).2.1
  | N + 1 => by
    rw [pow_succ]
    have := (bGt p K n η S x).2.2.1 _ _ _ _ (comapLinMap bGt p K n x a y hy N) hy
    convert this using 2
    push_cast; ring
/-- 验证系数恒等式。 -/
theorem coeffEq_4 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (a : WittVector p S) :
    ∀ n : ℕ, (a ^ n).coeff 0 = a.coeff 0 ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, WittVector.mul_coeff_zero, coeffEq_4 a n, pow_succ]
end PrimeCondCond_4
open PrimeCondCond_4
/-- 分情形证明PrimeCondCond_4。 -/
theorem bGtDom : PrimeCondCond_4 := by
  intro bGt dom G midCells m D
  obtain ⟨e, he, hend⟩ := midCells m (D + 1)
  refine ⟨e, he, ?_⟩
  intro p _ W T θ B t g k K S η _ _ _ _ _ s r φ P ρ Q z w 𝔅 hc hG hk hlowAux
  have hs := hc.size
  have hp : G m (D + 1) < p := hG.trans_lt hc.hGLtP
  have hgk : ((g + 1) * (g * (g + 1)) : ℕ) ≤ k := by
    refine le_trans ?_ hk
    calc (g + 1) * (g * (g + 1)) ≤ (g + 2) * ((g + 2) * (g + 2)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (g + 2) * ((g + 2) * (g + 2)) * (g + 2) := Nat.le_mul_of_pos_right _ (by omega)
      _ = (g + 2) ^ 4 := by ring
  have key := hend p hp K S (Fin s ⊕ Fin r) Q z.x 𝔅 P.l₁ t hc.primeCharP_3.1 hc.primeCharP_3.2.1 fun I
      hI => by
    refine hlowAux I ?_
    rw [dom p m _ I, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      div_le_iff₀ (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m)] at hI
    have hsum : ∑ l, domDeg p I l ≤ ((s + r - 1) * (D + 1) + 1) * p ^ m := by exact_mod_cast hI
    have hpmAux : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    calc index p m (wittVector_39 m D (s + r)) I
        ≤ wittVector_39 m D (s + r) * (((s + r - 1) * (D + 1) + 1) * p ^ m) :=
          (indexLeSum p m _ I).trans (Nat.mul_le_mul_left _ hsum)
      _ < (wittVector_36 m D (s + r) + 1) * p ^ m := by
          rw [wittVector_36, ← mul_assoc, add_mul, one_mul]; omega
  have lw := bGt p K (m + 1) η S w
  constructor
  · intro f
    obtain ⟨hxs, hβ, -⟩ := hc.completionGt.2 f
    have le := bGt p K (m + 1) _ S (P.evalE2 z none f)
    by_cases hpos : 0 ≤ (P.shape f).e P.l₁
    · rw [hβ]
      simp only [hpos, ↓reduceIte]
      rw [coeffEq_4, ← pow_mul]
      have hxe : z.x P.l₁ = z.u (P.shape f).real ^ ((P.shape f).e P.l₁).toNat * z.u' f P.l₁ := by
        have h := (hxs P.l₁).1
        rwa [Int.toNat_eq_zero.2 (by omega), pow_zero, mul_one] at h
      have hW : (((P.shape f).e P.l₁).toNat : ℝ) ≤ W := by
        have := ((hc.addLtCard.2.2.2.1 f).1 P.l₁)
        exact_mod_cast (by omega : ((P.shape f).e P.l₁).toNat ≤ W)
      have hWittVectorEq_3 : OfEquivEquivCond p K (m + 1) (P.evalE2 z none f) ((W + 1 : ℕ) : ℝ)
          (WittVector.teichmuller p ((z.x P.l₁).coeff 0)) := by
        intro j hj
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [WittVector.teichmuller_coeff_zero, hxe, WittVector.mul_coeff_zero, coeffEq_4]
          have hu : (z.u (P.shape f).real).coeff 0 ∈ submodAux_17 p K (m + 1) (P.evalE2 z none f)
              ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
            le.2.2.2.1 (Sum.inl (Sum.inl (Sum.inl none))) 0 (Nat.succ_pos m)
          have hu' : (z.u' f P.l₁).coeff 0 ∈ submodAux_17 p K (m + 1) (P.evalE2 z none f)
              ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
            le.2.2.2.1 (Sum.inl (Sum.inl (Sum.inl (some P.l₁)))) 0 (Nat.succ_pos m)
          refine le.1 ?_ (le.2.2.1 _ _ _ _ (comapLinMap bGt p K (m + 1) _ _ _ hu _) hu')
          have hc0 : (0 : ℝ) ≤ (p : ℝ) ^ (0 + 1) / p ^ (m + 1) := by positivity
          calc (((P.shape f).e P.l₁).toNat : ℝ) * ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) +
                (1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)
              = ((((P.shape f).e P.l₁).toNat : ℝ) + 1) * ((p : ℝ) ^ (0 + 1) / p ^ (m + 1)) := by
                push_cast; ring
            _ ≤ ((W : ℝ) + 1) * ((p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith) hc0
            _ = ((W + 1 : ℕ) : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1) := by push_cast; ring
        · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]
          exact zero_mem _
      have hA : submodAux_17 p K (m + 1) (fun _ : Unit => WittVector.teichmuller p ((z.x P.l₁).coeff 0))
          ((G m (D + 1) * (t + 1) : ℕ) : ℝ) ≤ submodAux_17 p K (m + 1) (P.evalE2 z none f) (k : ℝ) :=
        (le.2.2.2.2.2.2.2 Unit _ (W + 1) _ fun _ => hWittVectorEq_3).trans (le.1 (by
          exact_mod_cast (Nat.mul_le_mul (by omega : W + 1 ≤ g + 1)
            (Nat.mul_le_mul hG (by omega : t + 1 ≤ g + 1))).trans hgk))
      have hB : submodAux_17 p K (m + 1) z.x ((G m (D + 1) * (t + 1) : ℕ) : ℝ) ≤
          submodAux_17 p K (m + 1) w (k : ℝ) :=
        (lw.2.2.2.2.2.2.2 _ z.x g _ fun l => (hc.elements.1 l).1).trans (lw.1 (by
          exact_mod_cast (Nat.mul_le_mul (by omega : g ≤ g + 1)
            (Nat.mul_le_mul hG (by omega : t + 1 ≤ g + 1))).trans hgk))
      exact sup_le_sup (mul_le_mul' le_rfl hA) (mul_le_mul' le_rfl hB) key
    · rw [hβ]
      simp only [hpos, ↓reduceIte]
      rw [coeffEq_4, ← pow_mul]
      have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
          ((z.x P.l₁).coeff 0 ^ (e * p ^ m)))
        (le.1 (Nat.cast_nonneg k) le.2.1)
      rw [mul_one] at h
      exact Submodule.mem_sup_left h
  · obtain ⟨a', ha', hinAux⟩ := (hc.units.1 P.l₁).2
    refine ⟨a'.coeff 0 ^ (e * p ^ m), ?_, ?_⟩
    · have h0 := comapLinMap bGt p K (m + 1) w _ _ (hinAux 0 (Nat.succ_pos m)) (e * p ^ m)
      refine lw.1 ?_ h0
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      have : ((e * p ^ m : ℕ) : ℝ) * ((g : ℝ) * (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) =
          (e * g : ℕ) := by
        push_cast; field_simp; ring
      rw [this]
      exact_mod_cast (Nat.mul_le_mul (he.trans hG) le_rfl).trans
          (le_trans (Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_right _ (by omega))) hgk)
    · rw [← mul_pow, ← WittVector.mul_coeff_zero, ha']
      simp
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond PrimeCharPCond_2)
open Arithmetic.FixedDegree.TeichmullerCoeffPosOneCoeffZeroTheory
namespace PrimeCondCond_5
/-- 由整数约束推出大小关系。 -/
theorem xLeK {x g c k : ℕ} (h : x ≤ (g + 2) ^ c) (hc : c ≤ 100) (hk : (g + 2) ^ 100 ≤ k) :
    x ≤ k :=
  h.trans ((Nat.pow_le_pow_right (by omega) hc).trans hk)
/-- 由多项式不等式推出幂的上界。 -/
theorem powBoundAux_801 {m D n g : ℕ} (hm : m ≤ g) (hn : n ≤ g) (hD : D + 1 ≤ g) :
    m + wittVector_39 m D n + wittVector_36 m D n + (g + 1) ^ 3 ≤ (g + 2) ^ 6 := by
  unfold wittVector_36 wittVector_39
  have ha : (n - 1) * (D + 1) + 1 ≤ g * g + 1 := by
    have := Nat.mul_le_mul ((Nat.sub_le n 1).trans hn) hD
    omega
  have hΓ : 2 * m * ((n - 1) * (D + 1) + 3) + 2 ≤ 2 * g * (g * g + 3) + 2 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm)
        (show (n - 1) * (D + 1) + 3 ≤ g * g + 3 by omega)
    omega
  have hΘ := Nat.mul_le_mul hΓ ha
  have key : g + (2 * g * (g * g + 3) + 2) + (2 * g * (g * g + 3) + 2) * (g * g + 1) + (g + 1) ^ 3 ≤
      (g + 2) ^ 6 := by
    ring_nf
    nlinarith [Nat.zero_le (g ^ 6), Nat.zero_le (g ^ 5), Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3),
      Nat.zero_le (g ^ 2)]
  omega
/-- 由多项式不等式推出乘积的上界。 -/
theorem lastBd {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : 2 * g + w + 2 ≤ (g + 2) ^ 7 := by
  have h1 : g + 2 ≤ (g + 2) ^ 6 := Nat.le_self_pow (by norm_num) _
  have h2 : (g + 2) ^ 7 = (g + 2) ^ 6 * (g + 2) := pow_succ _ _
  nlinarith
/-- 由多项式不等式推出乘积的上界。 -/
theorem finBd {m s r D L : ℕ} (hs : 1 ≤ s) (hL : L ≤ s + 1) :
    (wittVector_36 m D (s + r) + 1) * L + 1 ≤ 10 * (m + 1) * ((s + r + 1) * (D + 2)) ^ 3 := by
  unfold wittVector_36 wittVector_39
  set X := (s + r + 1) * (D + 2) with hX
  set a := (s + r - 1) * (D + 1) + 1 with ha
  have hX1 : s + 1 ≤ X := by nlinarith
  have hva : a + 2 ≤ X := by
    have h1 : (s + r - 1) * (D + 1) + (s + r - 1) + 2 * (D + 2) = (s + r + 1) * (D + 2) := by
      obtain ⟨q, hq⟩ : ∃ q, s + r = q + 1 := ⟨s + r - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel]
      ring
    omega
  have hΓ : 2 * m * (a + 2) + 2 ≤ 2 * (m + 1) * X := by nlinarith
  have hΘ : (2 * m * (a + 2) + 2) * a + 1 ≤ 2 * (m + 1) * X * X := by
    have := Nat.mul_le_mul hΓ (show a ≤ X - 1 by omega)
    have hX2 : 2 * (m + 1) * X * (X - 1) + 1 ≤ 2 * (m + 1) * X * X := by
      obtain ⟨q, hq⟩ : ∃ q, X = q + 1 := ⟨X - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel]
      nlinarith
    omega
  have e : 2 * m * ((s + r - 1) * (D + 1) + 3) + 2 = 2 * m * (a + 2) + 2 := by rw [ha]
  rw [e]
  have hL' : L ≤ X := by omega
  calc ((2 * m * (a + 2) + 2) * a + 1) * L + 1 ≤ 2 * (m + 1) * X * X * X + X := by
        have := Nat.mul_le_mul hΘ hL'
        omega
    _ ≤ 10 * (m + 1) * X ^ 3 := by
        have : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) X
        nlinarith
/-- 由整数约束推出乘积的上界。 -/
theorem addBound_358 (m D n : ℕ) : 2 * m + 2 ≤ wittVector_39 m D n := by
  unfold wittVector_39
  have := Nat.mul_le_mul_left (2 * m) (show 1 ≤ (n - 1) * (D + 1) + 3 by omega)
  omega
/-- 由线性关系推出乘积的上界。 -/
theorem mulLePow_48 {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) : 2 * g * (n * d) ≤ (g + 2) ^ 4 := by
  have h1 : 2 * g * (n * d) ≤ 2 * g * (g * g) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hd)
  have h2 : g * g * g ≤ (g + 2) ^ 3 :=
    calc g * g * g = g ^ 3 := by ring
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : (g + 2) ^ 4 = (g + 2) ^ 3 * (g + 2) := pow_succ _ _
  have h4 := Nat.mul_le_mul_left ((g + 2) ^ 3) (show 2 ≤ g + 2 by omega)
  have e : 2 * g * (g * g) = 2 * (g * g * g) := by ring
  linarith
/-- 由多项式不等式推出乘积的上界。 -/
theorem mulLePow_60 {e g : ℕ} (he : e ≤ g) : e * g ≤ (g + 2) ^ 2 := by nlinarith
/-- 由线性关系推出幂的上界。 -/
theorem powBoundAux_586 {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : (g + w + 2) ^ 5 + (g + 2) ^ 4 ≤
    (g + 2) ^ 36 := by
  have h5 : (g + w + 2) ^ 5 ≤ ((g + 2) ^ 7) ^ 5 :=
      Nat.pow_le_pow_left (by have := lastBd hw; omega) 5
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 35 := Nat.pow_le_pow_right (by omega) (by norm_num)
  rw [← pow_mul] at h5
  have pointsAux_13 : (g + 2) ^ 36 = (g + 2) ^ 35 * (g + 2) := pow_succ _ _
  have h2 := Nat.mul_le_mul_left ((g + 2) ^ 35) (show 2 ≤ g + 2 by omega)
  norm_num at h5
  linarith
/-- 由pow_le_pow_left推出幂的上界。 -/
theorem powBoundAux_653 {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : (2 * g + w + 2) ^ 11 ≤ (g + 2) ^ 77 := by
  have h := Nat.pow_le_pow_left (lastBd hw) 11
  rwa [← pow_mul] at h
/-- 按条件分段定义finsuppMembership。 -/
def finsuppMembership (s L Θ a : ℕ) : Option (Fin (s + 1)) :=
  if a < (Θ + 1) * L then some ⟨s - a % L, by omega⟩ else none
/-- 按条件分段定义该量。 -/
def existsIsIntegralFunctionField {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m Γ T Θ L e : ℕ) {K S : Type} [Field K]
    [CommRing S]
    [Algebra K S] (P : ShapeKind s r φ) (z : IterateClass s r φ (WittVector p S))
        (Q : MatCoeffCarrier K (m + 1) (Fin s ⊕ Fin r)) (a : ℕ) :
    Set S :=
  if a < (Θ + 1) * L then sm89 p m Γ T (a / L) (s - a % L) P z Q else
      {(z.x P.l₁).coeff 0 ^ (e * p ^ m)}
/-- 由多项式不等式推出sm89的包含关系。 -/
theorem submodInclusion_4 {s r : ℕ} {φ : Type} {p : ℕ} [Fact p.Prime] {m Γ T Θ L e : ℕ} {K S : Type}
    [Field K]
    [CommRing S] [Algebra K S] {P : ShapeKind s r φ} {z : IterateClass s r φ (WittVector p S)}
    {Q : MatCoeffCarrier K (m + 1) (Fin s ⊕ Fin r)}
    {a θ' j : ℕ} (hθ : θ' ≤ Θ) (hjs : j ≤ s) (hjL : s < j + L) (ha : θ' * L + (s - j) < a) :
    sm89 p m Γ T θ' j P z Q ⊆
      (Submodule.span K (⋃ b < a, existsIsIntegralFunctionField p m Γ T Θ L e P z Q b) : Set S) := by
  have hL : 0 < L := by omega
  have hlt : s - j < L := by omega
  have hc : s - j + θ' * L < (Θ + 1) * L := by nlinarith
  have hdivAux : (s - j + θ' * L) / L = θ' := by
    rw [Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hlt, zero_add]
  have hmodAux : (s - j + θ' * L) % L = s - j := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  intro y hy
  refine Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨s - j + θ' * L, by omega, ?_⟩)
  unfold existsIsIntegralFunctionField
  simp only [hc, ↓reduceIte, hdivAux, hmodAux, Nat.sub_sub_self hjs]
  exact hy
section Spaces
variable {p : ℕ} [Fact p.Prime] {K S : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
omit [CharP K p] in
/-- 由submodAux_161推出submodAux_161的上界。 -/
theorem unfoldWittVectorLe (primeCond_23 : PrimeCond_8) {s r m k k' : ℕ} {φ : Type}
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : IterateClass s r φ (WittVector p S))
    (h : k ≤ k') :
    submodAux_161 p m k ρ z ≤ submodAux_161 p m k' ρ z := by
  unfold submodAux_161
  exact primeCond_23 p K S (Fin r × Option (Fin s)) (Fin r × Option (Fin s)) (m + 1) k k'
    (evalEqZero_4 (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z) id h
/-- 由sup_le_sup推出并的上界。 -/
theorem coeffLeCard (hL : PrimeCharPCond_2) (primeCond_23 : PrimeCond_8) {s r m c k k' : ℕ} {φ η ξ : Type}
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : IterateClass s r φ (WittVector p S))
    (w : η → WittVector p S) (y : ξ → WittVector p S) (b : S) (𝔄 : Submodule K S) (hc : c ≤ k)
    (hk : k' ≤ k) :
    Submodule.span K {b} * submodAux_17 p K (m + 1) y c ⊔ (𝔄 ⊔ submodAux_161 p m k' ρ z) * submodAux_17 p K
        (m + 1) w c ≤
      Submodule.span K {b} * submodAux_17 p K (m + 1) y k ⊔ (𝔄 ⊔ submodAux_161 p m k ρ z) * submodAux_17 p K
          (m + 1) w k :=
  sup_le_sup (mul_le_mul' le_rfl (monotoneAux_3 hL _ (by exact_mod_cast hc)))
    (mul_le_mul' (sup_le_sup_left (unfoldWittVectorLe primeCond_23 ρ z hk) _)
        (monotoneAux_3 hL w (by exact_mod_cast hc)))
/-- 由整数约束推出并的上界。 -/
theorem submodBound_8 (hL : PrimeCharPCond_2) {n diagonalAux_6 c₄ k : ℕ} {η ξ : Type} (w : η → WittVector p S)
    (y : ξ → WittVector p S)
    (b : S) (𝔄 𝓡 : Submodule K S) (hc : diagonalAux_6 + c₄ ≤ k) :
    Submodule.span K {b} * submodAux_17 p K n y c₄ ⊔ 𝔄 * submodAux_17 p K n w diagonalAux_6 * submodAux_17 p K n w c₄ ≤
      Submodule.span K {b} * submodAux_17 p K n y k ⊔ (𝔄 ⊔ 𝓡) * submodAux_17 p K n w k := by
  refine sup_le_sup (mul_le_mul' le_rfl (monotoneAux_3 hL _
      (by exact_mod_cast (show c₄ ≤ k by omega)))) ?_
  rw [mul_assoc]
  refine mul_le_mul' le_sup_left (Submodule.mul_le.mpr fun y hy y' hy' => ?_)
  exact monotoneAux_3 hL w (show (diagonalAux_6 : ℝ) + c₄ ≤ k by exact_mod_cast hc)
      (mulMemAdd hL w hy hy')
end Spaces
end PrimeCondCond_5
/-- 分情形证明PrimeCondCond_5。 -/
theorem hbalanced_2 : PrimeCondCond_5 := by
  intro orderAux_33 hL hWD hASImpl primeCond_23 _ stepsA dualAux_77 G schemeAux_22 m D
  obtain ⟨e, he, hE⟩ := schemeAux_22 m D
  refine ⟨e, he, fun s r W T θ B t g φ P hN hbalanced hB hg => ?_⟩
  have hj₁ : 1 ≤ P.j₁ := hN.1
  have hjs : P.j₁ ≤ s := hN.2.1
  set Γ := wittVector_39 m D (s + r)
  set Θ := wittVector_36 m D (s + r)
  set L := s + 1 - P.j₁
  have hL0Aux : 0 < L := by omega
  refine ⟨(Θ + 1) * L + 1, PrimeCondCond_5.finBd (by omega) (by omega),
      PrimeCondCond_5.finsuppMembership s L Θ, ?_, ?_⟩
  · intro a j h
    unfold PrimeCondCond_5.finsuppMembership at h
    split_ifs at h with ha
    cases h
    have := Nat.mod_lt a hL0Aux
    simp only
    omega
  intro p _ hp K S η _ _ _ _ _ ρ Q z w hρ naturalAux_51 hEvalCondDen spacesAux hScEqBy finrankAux_26 reflAux_10 spacesAux_2 k hk
  have hC : P.PrimeCharPMvPolyWittVectorData p m D W T θ B e t g K S η ρ Q z w :=
    ⟨hN, hbalanced, hB, by omega, hp, hρ, naturalAux_51, hEvalCondDen, spacesAux, hScEqBy, finrankAux_26, reflAux_10, spacesAux_2⟩
  have hEx : ∀ l, OfEquivEquivCond p K (m + 1) w g (z.x l) ∧ ∀ kkA,
      OfEquivEquivCond p K (m + 1) w g (z.ν l kkA) := spacesAux_2.1
  obtain ⟨-, hdegAux, -⟩ := naturalAux_51
  set kw := m + Γ + Θ + (g + 1) ^ 3 with complexAux_8
  have hPowEqPowBound_25 : kw ≤ (g + 2) ^ 6 := PrimeCondCond_5.powBoundAux_801 (by omega) (by omega) (by omega)
  have hAddEqAddBound_2 : 2 * m + 2 ≤ Γ := PrimeCondCond_5.addBound_358 m D (s + r)
  set gen := PrimeCondCond_5.existsIsIntegralFunctionField p m Γ T Θ L e P z Q with hgen
  set Gcd2 := submodAux_17 p K (m + 1) w ((g + kw + 2) ^ 5 : ℕ)
  have finrankLog_3 : ∀ a realA3, realA3 ≤ Θ → realA3 * L + (s - P.j₁) < a →
      SmH p m Γ (realA3 + 1) z.x Q (Submodule.span K (⋃ b < a, gen b) * Gcd2) := fun a realA3 hθ hlt =>
    dualAux_77 p m D W T θ B e t g Γ realA3 kw K S η s r φ P ρ Q z w _ hC rfl hθ (by omega)
      (PrimeCondCond_5.submodInclusion_4 hθ hjs (by omega) hlt)
  have honeA : (1 : S) ∈ submodAux_17 p K (m + 1) w k :=
    monotoneAux_3 hL w (Nat.cast_nonneg k) (hL p K (m + 1) η S w).2.1
  have hQ := hWD p m K _ Q ((s + r) * (D + 1)) fun b hb =>
    calc ∑ l, domDeg p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hdegAux b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hcols : ∀ j l kkA, OfEquivEquivCond p K (m + 1) w (2 * g : ℕ) (P.matrixAux_75 z j l kkA) := by
    intro j l kkA
    have hf : OfEquivEquivCond p K (m + 1) w g (P.fldE z j l kkA) := by
      unfold ShapeKind.fldE
      split_ifs
      · exact (hEx l).2 _
      · exact wittVector_62 hL w g
      · exact wittVector_12 hL w g
    rw [two_mul]
    exact lenAux hL w (hEx l).1 hf
  have hSubmodEqBy_29 : ∀ θ' j, sm89 p m Γ T θ' j P z Q ⊆ (submodAux_17 p K (m + 1) w k : Set S) := by
    rintro θ' j _ ⟨I, -, -, rfl⟩
    have hx : ∀ l, OfEquivEquivCond p K (m + 1) w (2 * g : ℕ) (z.x l) := fun l =>
      gcongrAux hL w (by exact_mod_cast (show g ≤ 2 * g by omega)) (hEx l).1
    refine monotoneAux_3 hL w ?_ (hASImpl p m (2 * g) ((s + r) * (D + 1)) K S _ _ η z.x
        (P.matrixAux_75 z j) w Q I hQ hx
      fun l kkA => hcols j l kkA)
    exact_mod_cast PrimeCondCond_5.xLeK
        (PrimeCondCond_5.mulLePow_48 (by omega) (by omega)) (by norm_num) hk
  have hpowA : (z.x P.l₁).coeff 0 ^ (e * p ^ m) ∈ submodAux_17 p K (m + 1) w k := by
    have h0 := powMemMul hL w ((hEx P.l₁).1 0 (by omega)) (e * p ^ m)
    refine monotoneAux_3 hL w ?_ h0
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have e1 : ((e * p ^ m : ℕ) : ℝ) * ((g : ℝ) * (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) =
        ((e * g : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [e1]
    exact_mod_cast PrimeCondCond_5.xLeK (PrimeCondCond_5.mulLePow_60 (by omega))
        (by norm_num) hk
  have extAux_18 : (g + kw + 2) ^ 5 + (g + 2) ^ 4 ≤ k :=
    PrimeCondCond_5.xLeK (PrimeCondCond_5.powBoundAux_586 hPowEqPowBound_25) (by norm_num) hk
  refine orderAux_33 K S φ (submodAux_17 p K (m + 1) w k) (submodAux_161 p m k ρ z) _ _ gen honeA ?_ ?_
  · intro a ha y hy
    by_cases hALeL : a < (Θ + 1) * L
    · have hy' : y ∈ sm89 p m Γ T (a / L) (s - a % L) P z Q := by
        simpa only [hgen, PrimeCondCond_5.existsIsIntegralFunctionField, hALeL, ↓reduceIte] using hy
      refine ⟨hSubmodEqBy_29 _ _ hy', fun f => ?_⟩
      have hmodAux := Nat.mod_lt a hL0Aux
      have hθ : a / L ≤ Θ := Nat.lt_succ_iff.mp
          (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hALeL))
      have hdm : a / L * L + a % L = a := Nat.div_add_mod' a L
      have hfam : PrimeCondCond_5.finsuppMembership s L Θ a = some ⟨s - a % L, by omega⟩ := by
        simp [PrimeCondCond_5.finsuppMembership, hALeL]
      have hSubmodEqBy_5 : SmH p m Γ (a / L) z.x Q (Submodule.span K (⋃ b < a, gen b) * Gcd2) := by
        obtain ⟨q, hq⟩ : ∃ q, a / L = q := ⟨_, rfl⟩
        rw [hq] at hdm hθ ⊢
        rcases q with _ | q
        · intro I hI
          rw [zero_mul] at hI
          exact absurd hI (Nat.not_lt_zero _)
        · rw [Nat.succ_mul] at hdm
          exact finrankLog_3 a q (by omega) (by omega)
      have hst := stepsA p m D W T θ B e t g Γ (a / L) kw K S η s r φ P ρ Q z w
        (Submodule.span K (⋃ b < a, gen b)) ⟨s - a % L, by omega⟩ f hC hAddEqAddBound_2
        (by rw [complexAux_8]; exact Nat.add_le_add_right (Nat.add_le_add_left hθ _) _) hSubmodEqBy_5
        (by simp only; omega)
        (fun j' hj' hjAux_3 => by
          simp only at hj'
          exact PrimeCondCond_5.submodInclusion_4 hθ hjAux_3 (by omega) (by omega)) hy'
      have hPowEq_189 : (2 * g + kw + 2) ^ 11 ≤ k :=
        PrimeCondCond_5.xLeK (PrimeCondCond_5.powBoundAux_653 hPowEqPowBound_25) (by norm_num) hk
      show y ∈ Submodule.span K {(z.β (PrimeCondCond_5.finsuppMembership s L Θ a) f).coeff 0 ^ p ^ m} *
          submodAux_17 p K (m + 1) (P.evalE2 z (PrimeCondCond_5.finsuppMembership s L Θ a) f) k ⊔ _
      rw [hfam]
      exact PrimeCondCond_5.coeffLeCard hL primeCond_23 ρ z w _ _ _ hPowEq_189
        (PrimeCondCond_5.xLeK hPowEqPowBound_25 (by norm_num) hk) hst
    · have hAEqAeval : a = (Θ + 1) * L := by omega
      have hy' : y = (z.x P.l₁).coeff 0 ^   (e * p ^ m) := by
        simpa only [hgen, PrimeCondCond_5.existsIsIntegralFunctionField,  hALeL, ↓reduceIte, Set.mem_singleton_iff]
            using hy
      subst hy'
      refine ⟨hpowA, fun f => ?_⟩
      have hfam : PrimeCondCond_5.finsuppMembership s      L Θ a = none := by simp [PrimeCondCond_5.finsuppMembership, hALeL]
      obtain ⟨h1, -⟩ := hE p W T θ B t g    ((g + 2) ^ 4) K S η s r φ P ρ Q z w
        (Submodule.span K (⋃ b < a, gen b)  * Gcd2) hC (by omega) le_rfl
        (finrankLog_3 a Θ le_rfl (by rw [hAEqAeval, Nat.succ_mul]; omega))
      show _ ∈ Submodule.span K {(z.β (PrimeCondCond_5.finsuppMembership s L Θ a) f).coeff 0 ^ p ^ m} *
          submodAux_17 p K (m + 1) (P.evalE2 z  (PrimeCondCond_5.finsuppMembership s L Θ a) f) k ⊔ _
      rw [hfam]
      exact PrimeCondCond_5.submodBound_8 hL w _          _ _ _ extAux_18 (h1 f)
  · obtain ⟨-, y, hy, hxy⟩ := hE p W T θ B t g ((g + 2) ^ 4) K S η s r φ P ρ Q z w
      (Submodule.span K (⋃ b < (Θ + 1) * L + 1, gen b) * Gcd2) hC (by omega) le_rfl
      (finrankLog_3 _ Θ le_rfl (by rw [Nat.succ_mul]; omega))
    rw [← hxy]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.subset_span ?_))
        (monotoneAux_3 hL w ?_ hy)
    · refine Set.mem_iUnion₂.mpr ⟨(Θ + 1) * L, by omega, ?_⟩
      simp only [hgen, PrimeCondCond_5.existsIsIntegralFunctionField, lt_irrefl, ↓reduceIte, Set.mem_singleton_iff]
    · exact_mod_cast PrimeCondCond_5.xLeK le_rfl (by norm_num) hk
end Arithmetic.FixedDegree
end
namespace Arithmetic.FixedDegree
/-- 由spanLinear推出LenCondCardCondCond。 -/
theorem lenHlastPrimeCond : LenCondCardCondCond :=
  spanLinear lenHlast mulLeMulDepBound wittVectorMatrix matrixAux_252 memRestrictSupportIffPowPos
      primeCond_6 primeCond_3 wittVectorCoeffCond primeCond_4 bGtNormal castGtHsize linUnits
          linAevalEq unitsElements hclosureHkill hkill_2 hcomapEqSubmod bGtDom
              hbalanced_2
end Arithmetic.FixedDegree
end

/- P.M44300 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.FixedDegree.CardCondLenCondCond.primeAlgNumbers
open AbcStatement (ht)
/-- 改写后证明infPlace等条件同时成立。 -/
private theorem oneBound_167 {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {infPlace : InfinitePlace F → DepTauDep ι}
    {κ₁ : FinitePlace F → DepTauDep ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : InfinitePlaceShiftCondCond K D W x J u infPlace κ₁ S) (v : InfinitePlace F) (l : ι) :
    (0 ≤ (infPlace v).e l → v (x l) ≤ 1) ∧ ((infPlace v).e l < 0 → 1 ≤ v (x l)) := by
  obtain ⟨-, -, -, hu, hb⟩ := hK.2.1 v
  have h₂ := (hb l).2
  exact oneBound_98 v.1 (hx l) (hK.1 true).1 hu (δ := 1) le_rfl (hb l).1
    (by rw [Nat.cast_one]; exact h₂)
/-- 分情形证明κ₁等条件同时成立。 -/
private theorem oneBound_161 {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {infPlace : InfinitePlace F → DepTauDep ι}
    {κ₁ : FinitePlace F → DepTauDep ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : InfinitePlaceShiftCondCond K D W x J u infPlace κ₁ S) (w : FinitePlace F) (l : ι) :
    (0 ≤ (κ₁ w).e l → w (x l) ≤ 1) ∧ ((κ₁ w).e l < 0 → 1 ≤ w (x l)) := by
  obtain ⟨-, -, -, hu, hb, -⟩ := hK.2.2.1 w
  have h₂ := (hb l).2
  by_cases h2 : (κ₁ w).kind = 2
  · simp only [h2, ↓reduceIte] at h₂
    exact oneBound_98 w.1 (hx l) (hK.1 false).1 hu (δ := 1) le_rfl (hb l).1
      (by rw [Nat.cast_one]; exact h₂)
  · simp only [h2, ↓reduceIte, add_zero] at h₂
    exact oneBound_98 w.1 (hx l) (hK.1 false).1 hu (δ := 0) zero_le_one (hb l).1
      (by rw [Nat.cast_zero, add_zero]; exact h₂)
/-- 清分母后证明对数高度恒等式。 -/
private theorem heightEqFinrank_7 {F : Type} [Field F] [NumberField F] (y : F) :
    Height.logHeight₁ y = finrank ℚ F * ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp
/-- 整理多项式得该结论。 -/
theorem infinitePlaceKey : NumFieldInfinitePlaceCond_7 := by
  intro F ι φ _ _ _ _ K D W x J u infPlace κ₁ S sh a b l₁ e t hx hK ha hb
  have key := powEqHeight (hx l₁) (fun f => 0 ≤ (sh f).e l₁) e t a b
    (fun v => by simpa [ha v, not_le] using oneBound_167 hx hK v l₁)
    (fun w => by simpa [hb w, not_le] using oneBound_161 hx hK w l₁)
  rw [key, heightEqFinrank_7]
  exact le_of_eq (by ring)
end Arithmetic.FixedDegree
end
namespace Arithmetic.FixedDegree
/-- 由hbalancedNeZero推出CardCondLenCondCond。 -/
theorem hcardAevalElimEval : CardCondLenCondCond :=
  hbalancedNeZero hcardAeval_2 infinitePlaceKind hmonoMatrix filterEq_11 powBoundValueNonneg
    (arithmeticFixedDegree_15 keyMatrix_2 notExistsNotLe mulNonnegCastNonneg keyFieldEq
        hbalancedHmono_2 neZeroUnfold
      neZeroAux_8 hbalancedSubmod elimEval bGtHbalanced hshapeHorder
      (fun _ => neZeroFinrank) (fun _ => infinit) hbalancedHmono infinitePlaceFilter finrankCond_2
          infinitePlaceKey)
end Arithmetic.FixedDegree
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm modularCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps Arithmetic.RelativeForm Arithmetic.One
open AbcStatement (ht)
namespace AbcRelativeFixedDegreeCond_2
/-- 由div_nonneg推出ht非负。 -/
theorem valNonneg2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 由线性关系推出height至少为一。 -/
theorem oneLeHeight {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) : 1 ≤
    height c := by
  unfold height
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => valNonneg2 (c i)]
/-- 由hP.1.trans推出BddDegA。 -/
theorem boundedDegree {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : BddDegA g P) :
    BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩
/-- 由hL.1.trans推出CardAbs。 -/
theorem sizeBound_2 {σ : Type} {r : ℕ} {𝓛 : IsAlgClosedCharZeroCond_2 σ r} {g g' : ℕ} (h : g ≤ g') (hL : 𝓛.CardAbs g) :
    𝓛.CardAbs g' :=
  ⟨hL.1.trans h, fun i => boundedDegree h (hL.2.1 i), fun i => boundedDegree h (hL.2.2 i)⟩
/-- 改写后证明MvPolyAevalCond_2。 -/
theorem xNeZeroTotalDegreeX_2 {F : Type} [Field F] [NumberField F] {s : ℕ} (t : Fin s → F) (i : Fin s)
    (ht0Aux : t i = 0)
    {g : ℕ} (hg : 1 ≤ g) {h : ℝ} (hh : 0 ≤ h) : MvPolyAevalCond_2 g h t := by
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact hg, fun α => ?_, by simpa using ht0Aux⟩
  classical
  rw [coeff_X]
  split_ifs
  · simpa [ht, Height.logHeight₁_one] using hh
  · simpa [ht, Height.logHeight₁_zero] using hh
/-- 由多项式不等式推出和式的上界。 -/
theorem subBound_2 {F ι : Type} [Field F] [NumberField F] (x : ι → F) (V : Matrix (Fin 1) ι F)
    {G X : ℝ} (hX : 0 ≤ X)
    (hG : FinitePlaceInfinitePlaceCond x V G) (hfin : ∀ w, IdealAbsNormCond w x (V 0))
    (hinf : ∀ (w : InfinitePlace F) l, w (V 0 l / x l) ≤ Real.exp X) : G ≤ X + 1 := by
  obtain ⟨S, o, o', -, hsum, hC⟩ := hG
  set N : ℕ := ⌈Real.exp X⌉₊ with hXEq_2
  have hWithZeroEq : 1 ≤ Real.exp X := Real.one_le_exp hX
  have hExpEqLeCeil_3 : Real.exp X ≤ N := Nat.le_ceil _
  have hN1 : (1 : ℝ) ≤ N := hWithZeroEq.trans hExpEqLeCeil_3
  have hIdealEqBy_4 : (N : ℝ) < Real.exp X + 1 := Nat.ceil_lt_add_one (by positivity)
  have hfin' : ∀ w ∈ S, o w ≤ 0 := by
    intro w _
    have := (hC 1 (by simp)).1 w (fun a => by rw [Fin.eq_zero a, Matrix.one_mul]; exact hfin w)
    simpa using this
  have hNF : (N : F) ≠ 0 := by exact_mod_cast
                                 (show N ≠ 0 by exact_mod_cast (show (0 : ℝ) < N by linarith).ne')
  have hLogEqBy_8 : ∀ w : InfinitePlace F, o' w ≤ Real.log N := by
    intro w
    have hdetAux : (Matrix.of fun _ _ => (N : F)⁻¹ : Matrix (Fin 1) (Fin 1) F).det = (N : F)⁻¹ := by
      rw [Matrix.det_unique]; rfl
    have key := (hC (Matrix.of fun _ _ => (N : F)⁻¹) (by rw [hdetAux]; exact inv_ne_zero hNF)).2 w
        (fun a l => by
      rw [Fin.eq_zero a, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, mul_div_assoc,
          map_mul, map_inv₀,
        InfinitePlace.map_natCast]
      calc (N : ℝ)⁻¹ * w (V 0 l / x l) ≤ (N : ℝ)⁻¹ * Real.exp X := by gcongr; exact hinf w l
        _ ≤ (N : ℝ)⁻¹ * N := by gcongr
        _ = 1 := inv_mul_cancel₀ (by linarith))
    rwa [hdetAux, map_inv₀, InfinitePlace.map_natCast, Real.log_inv, neg_neg] at key
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum' : (finrank ℚ F : ℝ) * G ≤ finrank ℚ F * Real.log N := by
    calc (finrank ℚ F : ℝ) * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w := hsum
      _ ≤ 0 + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log N := by
          gcongr with w
          · exact Finset.sum_nonpos hfin'
          · exact hLogEqBy_8 w
      _ = finrank ℚ F * Real.log N := by
          rw [zero_add, ← Finset.sum_mul]; congr 1; exact_mod_cast InfinitePlace.sum_mult_eq
  have encodeAux_9 : G ≤ Real.log N := le_of_mul_le_mul_left hsum' hpos
  have diffExp : Real.log N ≤ X + 1 := by
    rw [Real.log_le_iff_le_exp (by linarith), Real.exp_add]
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  linarith
/-- 由整数约束推出幂的上界。 -/
theorem powLeAdd_19 (d : ℕ) : 4 * (d ^ 2 + 1) ≤ factorialAux_3 d ∧ d + 1 ≤ factorialAux_3 d := by
  have h1 : (d + 3) ^ 6 ≤ factorialAux_3 d := Nat.pow_le_pow_left (Nat.self_le_factorial _) 6
  constructor
  · calc 4 * (d ^ 2 + 1) ≤ (d + 3) ^ 2 * (d + 3) ^ 4 := by
          have : 4 ≤ (d + 3) ^ 4 := le_trans (by norm_num)
              (Nat.pow_le_pow_left (show 3 ≤ d + 3 by omega) 4)
          have hd : d ^ 2 + 1 ≤ (d + 3) ^ 2 := by ring_nf; omega
          calc 4 * (d ^ 2 + 1) ≤ (d + 3) ^ 4 * (d + 3) ^ 2 := Nat.mul_le_mul this hd
            _ = _ := by ring
      _ = (d + 3) ^ 6 := by ring
      _ ≤ _ := h1
  · calc d + 1 ≤ (d + 3) ^ 1 := by rw [pow_one]; omega
      _ ≤ (d + 3) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ _ := h1
/-- 由整数约束推出factorialAux_3的上界。 -/
theorem powBoundAux_591 (d L : ℕ) : factorialAux_3 d ≤ 2 ^ 2 ^ (L + 4 * (d + 3)) := by
  have hx : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have h1 : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) := by
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left hx.le _
      _ = _ := by rw [← pow_mul]
  have h2 : 6 * ((d + 3) * (d + 3)) ≤ 2 ^ (L + 4 * (d + 3)) := by
    have h8Aux : 8 ≤ 2 ^ (2 * (d + 3)) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
      rw [two_mul, pow_add]; exact Nat.mul_le_mul hx.le hx.le
    calc 6 * ((d + 3) * (d + 3)) ≤ 2 ^ (2 * (d + 3)) * 2 ^ (2 * (d + 3)) :=
          Nat.mul_le_mul (by omega) hsq
      _ = 2 ^ (4 * (d + 3)) := by rw [← pow_add]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc factorialAux_3 d = (d + 3).factorial ^ 6 := rfl
    _ ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h1 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul]; ring_nf
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h2
/-- 由整数约束推出幂的上界。 -/
theorem addBound_125 (d L : ℕ) : 2 * 2 ^ 2 ^ (L + 4 * (d + 3)) + 1 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) := by
  set A := 2 ^ (L + 4 * (d + 3)) with hA
  have hA2 : 2 ≤ A := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ A := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : A + 2 ≤ 2 ^ (L + 8 * (d + 3)) := by
    calc A + 2 ≤ 2 * A := by omega
      _ = 2 ^ (L + 4 * (d + 3) + 1) := by rw [hA, pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  calc 2 * 2 ^ A + 1 ≤ 2 ^ (A + 2) := by rw [pow_add]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hle
/-- 借助单调性证明factorialAux_16的上界。 -/
theorem factorialBound_34 (K k L : ℕ) {s s' : ℕ} (h : s ≤ s') : factorialAux_16 K k L s ≤
    factorialAux_16 K k L s' := by
  unfold factorialAux_16
  gcongr
/-- 由整数约束推出乘积的上界。 -/
theorem addLeFactorial_5 (K k L s : ℕ) : k * (K + 1) ≤ factorialAux_16 (K ^ 3) k L s := by
  unfold factorialAux_16
  have h1 : K + 1 ≤ (K ^ 3 + 1) ^ 7 := by
    calc K + 1 ≤ K ^ 3 + 1 := by
          rcases Nat.eq_zero_or_pos K with rfl | hK
          · simp
          · exact Nat.add_le_add_right (Nat.le_self_pow (by norm_num) K) 1
      _ ≤ _ := Nat.le_self_pow (by norm_num) _
  have h2 : 1 ≤ 2 ^ s * (s + 2).factorial := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc k * (K + 1) ≤ 1 * k * (K ^ 3 + 1) ^ 7 * 1 * 1 := by rw [one_mul, mul_one, mul_one]; gcongr
    _ ≤ _ := by gcongr <;> omega
/-- 由多项式不等式推出乘积的上界。 -/
theorem mulLePow35 {S : ℕ} (hS : 4 ≤ S) : 2 * S ≤ S ^ 3 := by
  have : 2 ≤ S * S := by nlinarith
  calc 2 * S ≤ S * S * S := Nat.mul_le_mul_right S this
    _ = S ^ 3 := by ring
/-- 由线性关系推出和式的上界。 -/
theorem sumLePow_12 {ι : Type} [Fintype ι] (h : ι → ℝ) {S d : ℕ} {H : ℝ} (hH : 1 ≤ H)
    (mvPolyAux_11 : 4 * (d ^ 2 + 1) ≤ S)
    (hcard : Fintype.card ι ≤ 2 * S) (hl : ∀ l, h l ≤ S * d ^ 2 * (H + 1) + S) : ∑ l, h l ≤
        ((S ^ 3 : ℕ) : ℝ) * H := by
  have hS : (4 : ℝ) * ((d : ℝ) ^ 2 + 1) ≤ S := by exact_mod_cast mvPolyAux_11
  have hc : (Fintype.card ι : ℝ) ≤ 2 * S := by exact_mod_cast hcard
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hd0Aux : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
  have hH0 : 0 ≤ H := by linarith
  have h1 : (S : ℝ) * d ^ 2 ≤ S * d ^ 2 * H := le_mul_of_one_le_right (by positivity) hH
  have h2 : (S : ℝ) ≤ S * H := le_mul_of_one_le_right hS0 hH
  have hT : (S : ℝ) * d ^ 2 * (H + 1) + S ≤ 2 * S * ((d : ℝ) ^ 2 + 1) * H := by linarith
  have hT0Aux : (0 : ℝ) ≤ 2 * S * ((d : ℝ) ^ 2 + 1) * H := by positivity
  calc ∑ l, h l ≤ ∑ _l : ι, ((S : ℝ) * d ^ 2 * (H + 1) + S) := Finset.sum_le_sum fun l _ => hl l
    _ = (Fintype.card ι : ℝ) * ((S : ℝ) * d ^ 2 * (H + 1) + S) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (2 * S) * (2 * S * ((d : ℝ) ^ 2 + 1) * H) :=
        mul_le_mul hc hT (by positivity) (by positivity)
    _ = (S : ℝ) * S * (4 * ((d : ℝ) ^ 2 + 1)) * H := by ring
    _ ≤ (S : ℝ) * S * S * H := by gcongr
    _ = _ := by push_cast; ring
/-- 清分母后证明该结论。 -/
theorem hMFieldSimp {H E : ℝ} {n S M : ℕ} (hE : H / (n + 2) ≤ E)
    (hg : ((1 : ℕ) : ℝ) * E - S ≤ H / ((2 * (n + 2) : ℕ) : ℝ) + 1) (hM : 2 * (n + 2) * (S + 1) ≤ M)
    (hH : (M : ℝ) + 1 ≤ H) : False := by
  have hM' : (2 * ((n : ℝ) + 2)) * ((S : ℝ) + 1) ≤ M := by exact_mod_cast hM
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  push_cast at hg
  have hExpBd9 : H / (n + 2) = 2 * (H / (2 * (n + 2))) := by field_simp
  have hle : H / (2 * (n + 2)) ≤ S + 1 := by linarith
  rw [div_le_iff₀ (by positivity)] at hle
  nlinarith
end AbcRelativeFixedDegreeCond_2
open AbcRelativeFixedDegreeCond_2 in
/-- 用反证法证明该结论。 -/
theorem hsizePowBound : AbcRelativeFixedDegreeCond_2 := by
  intro hSLImpl optionEquivLeftAux_8 hTB supportCoeff_37 ext4 hCLeH_2 withTopAux_4 hSV k F _ _ _ _ _ d n L x₀ 𝓛 c hd hx0 hx1 hsize ofPowerSeriesAux hs hL
      hexc M g hbig
  have hM : M = factorialAux_16 (factorialAux_3 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) d := rfl
  have hg : g = exLogCard d 3 (2 ^ 2 ^ (L + 8 * (d + 3))) := rfl
  clear_value M g
  obtain ⟨mvPolyAux_11, hSd⟩ := powLeAdd_19 d
  have hg1 : 1 ≤ g := hg ▸
    Nat.one_le_two_pow.trans (((optionEquivLeftAux_8 d).2.2 (arithmeticAux d) (optionEquivLeftAux_8 d).1).1 0 (9 ^ 3) _ _
        (Nat.zero_le _) le_rfl)
  have hh1Impl : 1 ≤ height c := oneLeHeight c
  by_cases hz : ∃ i, lmulCharpoly k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact xNeZeroTotalDegreeX_2 (lmulCharpoly k d x₀ ∘ 𝓛.e) i hi hg1
        (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  push Not at hz
  have frameAux_5 : 2 ^ 2 ^ L ≤ 2 ^ 2 ^ (L + 4 * (d + 3)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have zMod_269 : 2 ^ 2 ^ (L + 4 * (d + 3)) ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨v, hvAux⟩ := hTB k d 𝓛 c (lmulCharpoly k d x₀) ofPowerSeriesAux
  obtain ⟨N, ξ, hN, hξ, hSphereMem⟩ := withTopAux_4 d
  have hSLeMul := powBoundAux_591 d L
  generalize factorialAux_3 d = S at *
  rcases supportCoeff_37 d k d (2 ^ 2 ^ (L + 8 * (d + 3))) N 𝓛 c (lmulCharpoly k d x₀) v ξ le_rfl
    (sizeBound_2 (frameAux_5.trans zMod_269) hsize) ofPowerSeriesAux hvAux
    (fun i => boundedDegree (hSLeMul.trans zMod_269) (hξ i)) with hrel | hHeightOneSpectrumAsIdeal
  · rw [hg]; exact hrel
  exfalso
  obtain ⟨r, renameAux_8, c', x, V, A, f, hr, hsr, -, hsize', hc', isInt181, -, hf, hP⟩ :=
    ext4 k d (2 ^ 2 ^ (L + 4 * (d + 3))) S N 𝓛 c (lmulCharpoly k d x₀) v ξ (by omega) hSLeMul
      (sizeBound_2 frameAux_5 hsize) ofPowerSeriesAux hvAux hξ hz
  have hsdImpl : 𝓛.s ≤ d := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hMulEqOne_2 : factorialAux_16 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s ≤ M :=
      hM ▸ factorialBound_34 _ _ _ hsdImpl
  have hCardEqBy_7 : ((2 ^ 2 ^ factorialAux_16 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s : ℕ) : ℝ) *
      (height c' + logFinrank (2 ^ factorialAux_16 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s) k) ≤
          ht x₀ := by
    rw [hc']
    refine le_trans ?_ hbig
    have h1 := ((hSLImpl k).2 (2 ^ factorialAux_16 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s)).1
    have hpowA : 2 ^ 2 ^ factorialAux_16 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s ≤ 2 ^ 2 ^ M :=
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hMulEqOne_2)
    have hscAux := ((hSLImpl k).2 _).2.2 _ (Nat.pow_le_pow_right (show 0 < 2 by norm_num) hMulEqOne_2)
    exact mul_le_mul (by exact_mod_cast hpowA) (by linarith) (by linarith) (Nat.cast_nonneg _)
  have hJA : (M : ℝ) + 1 ≤ ht x₀ := by
    have hPowEq_320 := ((hSLImpl k).2 (2 ^ M)).1
    have hMLtN : M + 1 ≤ 2 ^ 2 ^ M :=
      (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)
    have hc1 : ((M + 1 : ℕ) : ℝ) ≤ ((2 ^ 2 ^ M : ℕ) : ℝ) := by exact_mod_cast hMLtN
    push_cast at hc1
    have : ((2 ^ 2 ^ M : ℕ) : ℝ) * 1 ≤ ((2 ^ 2 ^ M : ℕ) : ℝ) *
        (height c + logFinrank (2 ^ M) k) := by
      gcongr; linarith
    push_cast at this hbig
    linarith
  have hSqrtEqSqSqrt : 𝓛.s + r ≤ 2 * S := by omega
  have hPowEq_359 : 𝓛.s + r ≤ S ^ 3 := hSqrtEqSqSqrt.trans (mulLePow35 (by omega))
  have hsum : ∑ l, ht (x l) ≤ ((S ^ 3 : ℕ) : ℝ) * ht x₀ := by
    refine sumLePow_12 _ (by have := (M.cast_nonneg : (0 : ℝ) ≤ M); linarith) mvPolyAux_11
        (by simpa using hSqrtEqSqSqrt) fun l => ?_
    obtain ⟨P, hPb, hPx⟩ := hP l
    rw [hPx]
    exact (hCLeH_2 k F d x₀ hd).2 _ P hPb
  have hk2Aux : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) := by
    have h1 : L < 2 ^ L := Nat.lt_two_pow_self
    have h2 : 2 ^ (L + 1) ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at h2
    omega
  obtain ⟨u, hu0, hHsize_10, hHsize_8⟩ := hSV k (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s r renameAux_8 c' x V A
    (ht x₀) (by omega) hk2Aux hs hr hPowEq_359 (sizeBound_2 (addBound_125 d L) hsize') isInt181 hCardEqBy_7 hsum
  set v₁ : Matrix (Fin 1) (Fin d) k := Matrix.of fun _ l => ∑ j, u j * v j l with hv₁
  have hli : LinearIndependent k v₁.row := by
    rw [linearIndependent_unique_iff]
    obtain ⟨j₀, hMulLeAdd⟩ : ∃ j, u j ≠ 0 := by
      by_contra h
      push Not at h
      exact hu0 (funext h)
    intro h0
    have h1 := congrFun h0 (𝓛.e j₀)
    simp [v₁, Matrix.row, hvAux.1] at h1
    exact hMulLeAdd h1
  have hLmulCharpolyEqBy : PowerSeriesCoeffCond_3 ξ (lmulCharpoly k d x₀) v₁ := by
    intro c₀
    obtain ⟨γ, hγ, linkA2⟩ := hHeightOneSpectrumAsIdeal (fun j => c₀ 0 * u j)
    refine ⟨γ, fun l => ⟨(hγ l).1, ?_⟩, linkA2⟩
    rw [(hγ l).2, Fin.sum_univ_one]
    simp only [v₁, Matrix.of_apply, Finset.mul_sum, mul_assoc]
  have mulLeAdd : ∀ i, Matrix.vecMul u V (f i) = ∑ l,
      aeval (lmulCharpoly k d x₀) (pderiv l (ξ i)) * v₁ 0 l := by
    intro i
    simp only [Matrix.vecMul, dotProduct, (hf i).2, v₁, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have hX : 0 ≤ ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) := by
    have := (M.cast_nonneg : (0 : ℝ) ≤ M)
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hFromRowsEqBy := subBound_2 _ _ hX (hSphereMem k F x₀ 1 v₁ hd hx0 hx1 hli hLmulCharpolyEqBy) (fun w => by
    obtain ⟨c₀, hc₀, hl⟩ := hHsize_10 w
    refine ⟨c₀, hc₀, fun i => ?_⟩
    have h := hl (f i)
    rw [(hf i).1, mulLeAdd i] at h
    exact h) (fun w i => by
    have h := hHsize_8 w (f i)
    rw [(hf i).1, mulLeAdd i] at h
    exact h)
  have hKLtM : 2 * (n + 2) * (S + 1) ≤ M := hM ▸ addLeFactorial_5 S (2 * (n + 2)) _ d
  exact hMFieldSimp hexc hFromRowsEqBy hKLtM hJA
end Arithmetic.FixedDegree
end
namespace Arithmetic.FixedDegree
open Arithmetic.V.SubIffFam
/-- 由bGt推出该结论。 -/
theorem bGtZeroLe : ArithFixedDegreeCond_38 := by
  intro bGt d b
  have h := ((bGt d).2.2 (arithmeticAux d) (bGt d).1).1 0 (9 ^ 3) b b (Nat.zero_le _) le_rfl
  exact h
end Arithmetic.FixedDegree
namespace Arithmetic.FixedDegree
open Arithmetic.V.SubIffFam
/-- 由bGt推出该结论。 -/
theorem bGtIterate : ArithFixedDegreeCond_31 := by
  intro bGt d b b' h
  exact ((bGt d).1.1.iterate (9 ^ 3)) h
end Arithmetic.FixedDegree
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open AbcStatement (ht logarithmicRadical)
/-- 由Real.log_nonneg推出对数非负。 -/
private theorem logNonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
/-- 清分母后证明该结论。 -/
theorem logarithmicRadicalLog : NumFieldLogarithmicRadical_2 := by
  intro F _ _ n x₀ Y hY0Aux hvAux
  have hS : 0 ≤ logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F :=
    (add_nonneg) (abcStatementNonneg x₀) (div_nonneg (logNonneg F) (Nat.cast_nonneg _))
  have hP : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    positivity
  refine ⟨?_, by linarith⟩
  have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
  have h1 : (n + 2) / (n + 1) * (logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) ≤ ht x₀ := by
    rw [← e]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
  unfold intCoeff logRootDiscr
  rw [div_le_iff₀ (by positivity)]
  nlinarith [ht x₀]
end Arithmetic.FixedDegree
end
end

/- P.M12149 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps Arithmetic.RelativeForm
open AbcStatement (ht logarithmicRadical)
namespace AbcRelativeFixedDegreeCond
/-- 由线性关系推出height非负。 -/
theorem heightNonneg {k γ : Type} [Field k] [NumberField k] [Fintype γ] (c : γ → k) : 0 ≤
    height c := by
  have h : ∀ i, 0 ≤ ht (c i) := fun i =>
      div_nonneg (Height.zero_le_logHeight₁ (c i)) (Nat.cast_nonneg _)
  unfold height
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h i
  linarith
/-- 逐步推得维数至少为一。 -/
theorem oneLeFinrankBound (hG : ArithFixedDegreeCond_8) (d n : ℕ) : ∀ s L, 1 ≤ finrankBound_23 d n s L
  | 0, L => Nat.one_le_two_pow.trans (hG d _)
  | s + 1, L => by
    rw [finrankBound_23]
    have h₁ : 1 ≤ 2 ^ 2 ^ finrankBound_11 d n L := Nat.one_le_two_pow
    have h₂ : 1 ≤ (arithmeticFixedDegree_5 d L + 1) ^ (d + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc 1 = 1 * 1 * 1 := rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂)
          (oneLeFinrankBound hG d n s (L + arithmeticFixedDegree_3 d))
/-- 用归纳法证明该结论。 -/
theorem lmulCharpolyLeRfl (hS : NumFieldLogFinrankCond) (hG : ArithFixedDegreeCond_8) (hO : NumFieldFinrankCond_27)
    (hZImpl : ∀ d, NumFieldHeightCond_2 d (exLogCard d 3))
    (hC : NumFieldFinrankCond_26) : NumFieldFinrankCond_162 := by
  intro k F _ _ _ _ _ d n s
  induction s with
  | zero =>
    intro L x₀ 𝓛 c hd _ _ hs htLeRk hst _ _ hJA
    have z := hZImpl d k d (2 ^ 2 ^ L) 𝓛 c (lmulCharpoly k d x₀) le_rfl htLeRk hst hs
    have ch := (hC k F d x₀ hd).1
    have sl := ((hS k).2 (maxFinrankBound d n 0 L)).1
    have hc0 := heightNonneg c
    have : (exLogCard d 3 (2 ^ 2 ^ L) : ℝ) * height c ≤
        (finrankBound_23 d n 0 L : ℝ) * (height c + logFinrank (maxFinrankBound d n 0 L) k) := by
      rw [finrankBound_23]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  | succ s ih =>
    intro L x₀ 𝓛 c hd h0 h1 hs htLeRk hst hL hX hJA
    have hAddEq_140 := ((hS k).2 (maxFinrankBound d n (s + 1) L)).1
    have m₁ : logFinrank (2 ^ finrankBound_11 d n L) k ≤ logFinrank (maxFinrankBound d n (s + 1) L) k :=
      ((hS k).2 _).2.2 _ (by rw [maxFinrankBound]; exact le_max_left _ _)
    have m₂ : logFinrank (maxFinrankBound d n s (L + arithmeticFixedDegree_3 d)) k ≤
        logFinrank (maxFinrankBound d n (s + 1) L) k :=
      ((hS k).2 _).2.2 _ (by rw [maxFinrankBound]; exact le_max_right _ _)
    have hc0 := heightNonneg c
    have A1 : (1 : ℝ) ≤ ((2 ^ 2 ^ finrankBound_11 d n L : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_two_pow
    have B1A : (1 : ℝ) ≤ (((arithmeticFixedDegree_5 d L + 1) ^ (d + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hcoordEach : (1 : ℝ) ≤ (finrankBound_23 d n s (L + arithmeticFixedDegree_3 d) : ℝ) := by
      exact_mod_cast oneLeFinrankBound hG d n s (L + arithmeticFixedDegree_3 d)
    rw [finrankBound_23, Nat.cast_mul, Nat.cast_mul] at hJA
    set A : ℝ := ((2 ^ 2 ^ finrankBound_11 d n L : ℕ) : ℝ)
    set B : ℝ := (((arithmeticFixedDegree_5 d L + 1) ^ (d + 1) : ℕ) : ℝ)
    set Fs : ℝ := (finrankBound_23 d n s (L + arithmeticFixedDegree_3 d) : ℝ)
    set X : ℝ := height c + logFinrank (maxFinrankBound d n (s + 1) L) k
    have xNeZeroIsHomogeneousXNotMem : 0 ≤ X := by linarith
    have SubringEqvCond : 1 ≤ B * Fs := by nlinarith
    have step : A * (height c + logFinrank (2 ^ finrankBound_11 d n L) k) ≤ ht x₀ :=
      calc A * (height c + logFinrank (2 ^ finrankBound_11 d n L) k) ≤ A * X :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ A * X * (B * Fs) := le_mul_of_one_le_right (mul_nonneg (by linarith) xNeZeroIsHomogeneousXNotMem) SubringEqvCond
        _ = A * B * Fs * X := by ring
        _ ≤ ht x₀ := hJA
    obtain ⟨renameAux_8, c', hs', hsz', hst', hh'⟩ := hO k F d n L s x₀ 𝓛 c hd h0 h1 hs htLeRk hst hL hX step
    refine ih (L + arithmeticFixedDegree_3 d) x₀ renameAux_8 c' hd h0 h1 hs' hsz' hst' (by omega) hX ?_
    have hb : height c' + logFinrank (maxFinrankBound d n s (L + arithmeticFixedDegree_3 d)) k ≤ B * X := by
      have e : B * X = B * height c + B * logFinrank (maxFinrankBound d n (s + 1) L) k := by ring
      have : logFinrank (maxFinrankBound d n (s + 1) L) k ≤ B * logFinrank (maxFinrankBound d n (s + 1) L) k :=
        le_mul_of_one_le_left (by linarith) B1A
      linarith
    calc Fs * (height c' + logFinrank (maxFinrankBound d n s (L + arithmeticFixedDegree_3 d)) k) ≤ Fs * (B * X) :=
          mul_le_mul_of_nonneg_left hb (by linarith)
      _ = 1 * (B * Fs * X) := by ring
      _ ≤ A * (B * Fs * X) := mul_le_mul_of_nonneg_right A1
          (mul_nonneg (mul_nonneg (by linarith) (by linarith)) xNeZeroIsHomogeneousXNotMem)
      _ = A * B * Fs * X := by ring
      _ ≤ ht x₀ := hJA
/-- 用反证法证明FinrankBoundCond_4。 -/
theorem notLeFinrankBound (hS : NumFieldLogFinrankCond) (binLam : NumFieldFinrankCond_162) : FinrankBoundCond_4 := by
  intro r n k F _ _ _ _ _ hd x h0 h1
  by_contra hlt
  rw [not_le] at hlt
  set D := finrankBound_23 r n r (r + n + 2)
  set E := maxFinrankBound r n r (r + n + 2)
  have hslAux : 1 ≤ logFinrank E k := ((hS k).2 E).1
  have hY : (0 : ℝ) ≤ ((2 * D : ℕ) : ℝ) * logFinrank E k := by positivity
  obtain ⟨hexc, hDetEq_4⟩ := logarithmicRadicalLog F n x _ hY hlt
  obtain ⟨𝓛, c, hs, hSizeEqCastNonneg, hc, ofPowerSeriesAux⟩ := emptyElimEmpty k r
  have hsize : 𝓛.CardAbs (2 ^ 2 ^ (r + n + 2)) := boundedDegree_36 _ 0 𝓛 0 _ (Nat.zero_le _) hSizeEqCastNonneg
  refine binLam k F r n r (r + n + 2) x 𝓛 c hd h0 h1 hs hsize (ofPowerSeriesAux _) le_rfl hexc ?_
  rw [hc]
  push_cast at hDetEq_4 ⊢
  have D0Aux : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  nlinarith
/-- 借助单调性证明维数的上界。 -/
theorem unfoldGcongrLe {d n L L' : ℕ} (h : L ≤ L') : finrankBound_11 d n L ≤
    finrankBound_11 d n L' := by
  unfold finrankBound_11 factorialAux_16
  gcongr
/-- 由多项式不等式推出维数的上界。 -/
theorem addLeFactorial (hF : FinrankBoundCond_2) {r n : ℕ} (hr : 0 < r) :
    2 * finrankBound_23 r n r (r + n + 2) ≤ 2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) ∧
      maxFinrankBound r n r (r + n + 2) ≤ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) := by
  have hA := unfoldFinrankBound r n hr
  set A := finrankBound_11 r n (r + n + 2 + (r + 1) * arithmeticFixedDegree_3 r)
  constructor
  · calc 2 * finrankBound_23 r n r (r + n + 2) ≤ 2 * 2 ^ 2 ^ (A + r + 2) := by
          gcongr; exact hF r n r (r + n + 2)
      _ = 2 ^ (2 ^ (A + r + 2) + 1) := by ring
      _ ≤ 2 ^ 2 ^ (A + r + 3) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) (by omega))
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hA)
  · calc maxFinrankBound r n r (r + n + 2) ≤ 2 ^ finrankBound_11 r n (r + n + 2 + r * arithmeticFixedDegree_3 r) :=
          succMaxLe _ _ _ _
      _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (unfoldGcongrLe (by nlinarith))
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
end AbcRelativeFixedDegreeCond
open AbcRelativeFixedDegreeCond in
/-- 借助单调性证明该结论。 -/
theorem dualContractionCoordinateCompare : AbcRelativeFixedDegreeCond := by
  intro hS hF hN hZImpl hC hD r n k F _ _ _ _ _ hd x h0 h1
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
    exact absurd hd (Module.finrank_pos).ne'
  have hHsz := bGtZeroLe hF
  have sizes := leTransOneLePow_2 hF
  have binLam := lmulCharpolyLeRfl hS hHsz (hnextHdown hS hN hD hHsz sizes boundedDegree_36) hZImpl hC
  obtain ⟨hC', hB'⟩ := addLeFactorial (powBoundSucc (bGtIterate hF) sizes) (n := n) hr
  have h := notLeFinrankBound hS binLam r n k F hd x h0 h1
  have l1 := ((hS k).2 (maxFinrankBound r n r (r + n + 2))).1
  have l2A := ((hS k).2 (maxFinrankBound r n r (r + n + 2))).2.2 _ hB'
  have c2 : ((2 * finrankBound_23 r n r (r + n + 2) : ℕ) : ℝ) ≤
      ((2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ) : ℝ) := by exact_mod_cast hC'
  have c0 : (0 : ℝ) ≤ ((2 * finrankBound_23 r n r (r + n + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : logFinrank (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) k =
      Real.log |(discr k : ℝ)| / finrank ℚ k +
          (1 + Real.log (finrank ℚ k)) ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) := by
    simp only [logFinrank, logRootDiscr]; ring
  refine h.trans ?_
  rw [← e]
  gcongr
end Arithmetic.FixedDegree
end
end

/- P.M23062 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
namespace Arithmetic.FixedDegree
/-- 将辅助多项式、消元、线性估计与相对次数递推所需的各条界装配为一组假设。 -/
theorem fixedDegreeEstimates : BirationalData where
  specIdentity := truncateAux_2
  algebra := specEqLen
  wide := hcalcRelativeForm
  univA := bGtCancel_2
  input := lenDen
  chain := logDenominator
  primeCharP_3 := hTsubCUniformPoints
  mvPolyAux_50 := mvPolyAux_50
  linear := centerInvariantZeroApply
  inverse := hmonoCoeff
  normLePow := equivFinKey
  existsMvPolyAeval_3 := hxFilter_2
  normal := spanInverse
  chartA := spanLin
  polyAux_3 := diagonalMonomHsuppKey
  midCells := spanBGt
  lLeSr := lenHlastPrimeCond
  plain := cardCondHcardKey
  kinds := finrankFinrankPos_12
  leafAux := submodValuePos
  decomposition := instDirectSumDecomposition
  cardBd3 := hcardAevalElimEval
  small := factorialAux_99
  step := hsizePowBound
  algebraicIndependentGtIdeal := dualContractionCoordinateCompare
/-- 将以上消元和维特坐标估计代入有限点集的高度上界。 -/
theorem leafClearFilter : NumFieldRelativeInequalityAt_4 := leafClear fixedDegreeEstimates
/-- 给定相对次数与斜率参数，由相对递推得到含基域误差的高度估计。 -/
theorem relativeForm : AbcRelativeFixedDegree := abcRelativeFixedDegree fixedDegreeEstimates
/-- 把相对形式用于有理基域，得到所需的二层幂塔常数。 -/
theorem sharpInequalityFixedDegree : SharpInequalityFixedDegree := fixedDegreeOfRelative relativeForm
end Arithmetic.FixedDegree
end

namespace w439130.w078010

/-- 原项目 P.M23062 中的相对次数定理。保留基域的判别式与绝对次数误差。 -/
theorem w343941 : Arithmetic.FixedDegree.AbcRelativeFixedDegree :=
  Arithmetic.FixedDegree.relativeForm

/-- 取基域为有理数，得到固定次数的数域不等式。 -/
theorem w681638 : Arithmetic.FixedDegree.SharpInequalityFixedDegree :=
  Arithmetic.FixedDegree.fixedDegreeOfRelative w343941

end w439130.w078010

import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc3
import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc3Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives
import Conjectures.Goldbach.AlreadFieldsGeneral.UltralimitSequences3

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M84070 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF APF.PPM.WCP MvPolynomial
section bGt
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)
/-- 由hab推出Monotone。 -/
theorem monotoneAux_3 : Monotone (submAux_17 p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => depIffSupp.2 fun d hd => (depIffSupp.1 hQ d hd).trans hab
/-- 改写后证明属于submAux_17。 -/
theorem algebraMapMemSubm_2 (c : K) : algebraMap K S c ∈ submAux_17 p K n x 0 := by
  classical
  refine ⟨C c, depIffSupp.2 fun d hd => ?_, ?_⟩
  · rw [mem_support_iff, coeff_C] at hd
    split_ifs at hd with h
    · subst h
      simp [idlEqP]
    · exact absurd rfl hd
  · simp
/-- 化简后证明属于submAux_17。 -/
theorem submZeroMemMem : (1 : S) ∈ submAux_17 p K n x 0 := by
  simpa using algebraMapMemSubm_2 p K n x 1
/-- 化简后证明属于submAux_17。 -/
theorem mulMemAdd {a b : ℝ} {y z : S} (hy : y ∈ submAux_17 p K n x a)
    (hz : z ∈ submAux_17 p K n x b) :
    y * z ∈ submAux_17 p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, mulDep hQ hR, by simp⟩
/-- 用归纳法证明属于submAux_17。 -/
theorem powMemMul {a : ℝ} {y : S} (hy : y ∈ submAux_17 p K n x a) (e : ℕ) :
    y ^ e ∈ submAux_17 p K n x (e * a) := by
  induction e with
  | zero => simpa using submZeroMemMem p K n x
  | succ e ih =>
    have h := mulMemAdd p K n x ih hy
    rw [pow_succ]
    convert h using 2
    push_cast
    ring
/-- 用归纳法证明属于submAux_17。 -/
theorem mvPolyMemSubm {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ submAux_17 p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    aeval g P ∈ submAux_17 p K n x k := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (monotoneAux_3 p K n x (hP d hd) ?_)
  have ht : ∀ t : Finset σ, ∏ i ∈ t, g i ^ d i ∈ submAux_17 p K n x (∑ i ∈ t, (d i : ℝ) * u i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using submZeroMemMem p K n x
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact mulMemAdd p K n x (powMemMul p K n x (hg i) _) ih
  simpa [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using ht d.support
omit [Algebra K S] in
/-- 改写后证明属于smDep。 -/
theorem depMembership_6 (v : inrE fun _ : η => n) :
    (X v : psIdl K fun _ : η => n) ∈ smDep p (fun _ : η => n) K 1 (natBd p v) :=
  depIffSupp.2 fun d hd => by
    rw [support_X, Finset.mem_singleton] at hd
    subst hd
    simp [idlEqP, Finsupp.weight_single]
/-- 改写后证明OfEquivEquivCond。 -/
theorem oneMulDepMembership (l : η) : OfEquivEquivCond p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact ⟨X ⟨(l, j), hj⟩, depMembership_6 p K n ⟨(l, j), hj⟩, aeval_X _ _⟩
/-- 改写后证明OfEquivEquivCond。 -/
theorem wittVector_40 (m : ℤ) : OfEquivEquivCond p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul,
      zero_div]
  exact algebraMapMemSubm_2 p K n x _
/-- 逐点定义submAux_268。 -/
def submAux_268 : WVD.MulSubgroups S where
  F z := (submAux_17 p K n x ((z : ℝ) / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using submZeroMemMem p K n x
  mul := fun ha hb => by
    have h := mulMemAdd p K n x ha hb
    rwa [← add_div, ← Int.cast_add] at h
/-- 由整数约束推出OfEquivEquivCond的等价刻画。 -/
theorem submIff_48 {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    OfEquivEquivCond p K n x c a ↔ WVD.AnalyticAtH (submAux_268 p K n x) (c : ℤ) (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ∀ j : ℕ, (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n =
      (((c : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) / (p : ℝ) ^ (n - 1) := by
    intro j
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp)]
    ring
  constructor
  · intro h j hj
    have h' := h j (by omega)
    rw [key] at h'
    exact h'
  · intro h j hj
    rw [key]
    exact h j (by omega)
end bGt
/-- 整理多项式得PrimeCharPCond_2。 -/
theorem monotoneWittVector : PrimeCharPCond_2 := by
  intro p _ K _ _ n η S _ _ x
  refine ⟨monotoneAux_3 p K n x, submZeroMemMem p K n x, fun a b y z => mulMemAdd p K n x,
    oneMulDepMembership p K n x, wittVector_40 p K n x, fun c a b ha hb => ?_,
        fun c c' a b ha hb => ?_,
    fun η' y c k hy => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · have ha' := (submIff_48 p K n x hn).1 ha
      have hb' := (submIff_48 p K n x hn).1 hb
      exact ⟨(submIff_48 p K n x hn).2 (ha'.add hb'), (submIff_48 p K n x hn).2 ha'.exAlgClos⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fun j hj => absurd hj (Nat.not_lt_zero _)
    · have ha' := (submIff_48 p K n x hn).1 ha
      have hb' := (submIff_48 p K n x hn).1 hb
      exact (submIff_48 p K n x hn).2 ((ha'.mul hb').ofeqA (Nat.cast_add c c').symm)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [AlgHom.toLinearMap_apply]
    refine mvPolyMemSubm p K n x (fun v : inrE fun _ : η' => n => (y v.1.1).coeff v.1.2)
      (fun v => c * natBd p v) (fun v => ?_) Q fun d hd => ?_
    · have h := hy v.1.1 v.1.2 v.2
      rw [mul_div_assoc] at h
      exact h
    · have hw : Finsupp.weight (fun v : inrE fun _ : η' => n => (c : ℝ) * natBd p v) d =
          c * idlEqP p 1 d := by
        rw [idlEqP, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
            Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [nsmul_eq_mul, Pi.one_apply, one_mul]
        ring
      rw [hw]
      exact mul_le_mul_of_nonneg_left (depIffSupp.1 hQ d hd) (Nat.cast_nonneg c)
end Arithmetic.V.UniformlyEncardCond
end
end
section
namespace Arithmetic.V.UniformlyEncardCond
open APF APF.PPM.WCP Polynomial
section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
/-- 用归纳法证明系数为零。 -/
theorem wittVectorEqZero_2 (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)
/-- 化简后证明系数恒等式。 -/
theorem wittVectorEqCoeff_21 (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0
/-- 用归纳法证明幂恒等式。 -/
theorem wittVectorEq_78 (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply (⇑WittVector.verschiebung) j d, ih,
      Function.iterate_succ_apply' (⇑WittVector.frobenius),
          Function.iterate_succ_apply (⇑WittVector.verschiebung)]
    congr 1
    rw [mul_comm _ d, WittVector.verschiebung_mul_frobenius, mul_comm]
/-- 用归纳法证明系数恒等式。 -/
theorem wittVectorEqCoeff_14 [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   pow_succ]
/-- 按条件分段定义mvPowerSeries_5。 -/
def mvPowerSeries_5 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0
/-- 按条件分段定义wittVector_29。 -/
def wittVector_29 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i
/-- 用外延性验证和式恒等式。 -/
theorem wittVectorEqA (a : WittVector p S) (j : ℕ) : mvPowerSeries_5 a j + wittVector_29 a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [mvPowerSeries_5, wittVector_29, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [mvPowerSeries_5, wittVector_29, WittVector.coeff_mk]; split_ifs <;> simp
/-- 化简后证明wittVector_29恒等式。 -/
theorem wittVectorEq_52 (a : WittVector p S) (j : ℕ) :
    wittVector_29 a j = (⇑WittVector.verschiebung)^[j] ((wittVector_29 a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [wittVector_29, WittVector.coeff_mk, hi]
/-- 分情形证明系数恒等式。 -/
theorem wittVectorEqCoeff_4 (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      mvPowerSeries_5 y j + (⇑WittVector.verschiebung)^[j] ((wittVector_29 y j).shift j + e) := by
    rw [iterate_map_add, ← wittVectorEq_52, ← add_assoc, wittVectorEqA]
  rw [hsum, WittVector.coeff_add_of_disjoint, wittVectorEqCoeff_21,
      WittVector.add_coeff_zero,
    WittVector.shift_coeff]
  · simp [mvPowerSeries_5, wittVector_29, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (wittVectorEqZero_2 _ hi)
    · exact Or.inl (by simp [mvPowerSeries_5, WittVector.coeff_mk, hi])
/-- 用归纳法证明系数恒等式。 -/
theorem evalEq_78 (f : (WittVector p S)[X]) {a b : WittVector p S}
    (h : a.coeff 0 = b.coeff 0) :
    (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  have hp : ∀ m : ℕ, (a ^ m).coeff 0 = (b ^ m).coeff 0 := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero]
    | succ m ih => rw [pow_succ, pow_succ, WittVector.mul_coeff_zero,
                     WittVector.mul_coeff_zero, ih, h]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [eval_add, eval_add, WittVector.add_coeff_zero,
                       WittVector.add_coeff_zero, hf, hg]
  | monomial m r => rw [eval_monomial, eval_monomial, WittVector.mul_coeff_zero,
                      WittVector.mul_coeff_zero, hp]
/-- 整理多项式得系数恒等式。 -/
theorem evalEq_46 [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ}
    (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (mvPowerSeries_5 θ j)).coeff j + ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  have hValueNonneg : (wittVector_29 θ j).coeff 0 = 0 := by simp [wittVector_29, WittVector.coeff_mk, hj]
  have hd : ((wittVector_29 θ j).shift j).coeff 0 = θ.coeff j := by
    simp [WittVector.shift_coeff, wittVector_29, WittVector.coeff_mk]
  obtain ⟨k, hk⟩ := binomExpansion g (mvPowerSeries_5 θ j) (wittVector_29 θ j)
  have key : g.eval θ = g.eval (mvPowerSeries_5 θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (mvPowerSeries_5 θ j) + k * wittVector_29 θ j) *
        (wittVector_29 θ j).shift j) := by
    rw [← wittVectorEq_78, ← wittVectorEq_52]
    conv_lhs => rw [← wittVectorEqA θ j]
    rw [hk]; ring
  have hw : ((derivative g).eval (mvPowerSeries_5 θ j) + k * wittVector_29 θ j).coeff 0 =
      ((derivative g).eval θ).coeff 0 := by
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hValueNonneg, mul_zero, add_zero]
    exact evalEq_78 _ (by simp [mvPowerSeries_5, WittVector.coeff_mk, hj])
  rw [key, wittVectorEqCoeff_4, WittVector.mul_coeff_zero,
      wittVectorEqCoeff_14, hd, hw]
end Witt
/-- 定义natDegreeMvPoly的取值规则。 -/
def natDegreeMvPoly (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * natDegreeMvPoly G c j
/-- 由多项式不等式推出Monotone。 -/
theorem monotoneAux_14 (G c : ℕ) : Monotone (natDegreeMvPoly G c) :=
  monotone_nat_of_le_succ fun j => by
    show natDegreeMvPoly G c j ≤ 2 * c + (G + 1) * natDegreeMvPoly G c j
    nlinarith [Nat.zero_le (natDegreeMvPoly G c j), Nat.zero_le G]
end Arithmetic.V.UniformlyEncardCond
end
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open Polynomial
variable {S : Type} [CommRing S]
/-- 整理多项式得乘积恒等式。 -/
theorem univEqEval {N : ℕ} (Θ : Fin N → S) (ϑ u : S) (i : Fin N) :
    (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u * (ϑ - Θ i) = (∏ j, (X - C (Θ j))).eval ϑ * u := by
  rw [eval_prod, ← Finset.mul_prod_erase Finset.univ (fun j => eval ϑ (X - C (Θ j)))
      (Finset.mem_univ i)]
  simp only [eval_sub, eval_X, eval_C]
  ring
/-- 用归纳法证明乘积恒等式。 -/
theorem prodEq_35 {ι : Type} (s : Finset ι) (Θ : ι → S) (ϑ : S) :
    (∏ i ∈ s, (X - C (Θ i))).comp (X + C ϑ) = ∏ i ∈ s, (C (ϑ - Θ i) + X) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, mul_comp, ih, sub_comp, X_comp, C_comp, C_sub]
    ring
/-- 由整数约束推出求值恒等式。 -/
theorem evalEqHasseDeriv (a : S[X]) (M : ℕ) (ha : a.natDegree ≤ M) (ϑ θ e η : S)
    (he : e * (ϑ - θ) = η) :
    e ^ M * a.eval θ = ∑ j : Fin (M + 1),
        (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * e ^ (M - j) := by
  have h1 : a.eval θ = (taylor ϑ a).eval (θ - ϑ) := by rw [taylor_eval, sub_add_cancel]
  rw [h1, eval_eq_sum_range' (show (taylor ϑ a).natDegree < M + 1 by rw [natDegree_taylor]; omega),
    Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ M := Nat.lt_succ_iff.1 j.2
  rw [taylor_coeff, ← he, show -(e * (ϑ - θ)) = e * (θ - ϑ) by ring, mul_pow,
    show e ^ M = e ^ (M - j) * e ^ (j : ℕ) by rw [← pow_add, Nat.sub_add_cancel hj]]
  ring
/-- 由整数约束推出乘积恒等式。 -/
theorem coeffEqHasseDeriv {N : ℕ} [IsDomain S] (Θ : Fin N → S) (ϑ u η : S)
    (ε : Fin N → S)
    (hη : (∏ i, (X - C (Θ i))).eval ϑ * u = η) (hε : ∀ i, ε i * (ϑ - Θ i) = η) (h0 : η ≠ 0) (j : ℕ)
    (hj : j < N) :
    (∏ i, (X - C (ε i))).coeff j =
      (-1) ^ (N - j) * (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ * η ^ (N - j - 1) * u := by
  have hWt : (∏ i, (X - C (Θ i))).eval ϑ = ∏ i, (ϑ - Θ i) := by simp [eval_prod]
  rw [hWt] at hη
  have hPolyGtAlgebraMap : (∏ i, (ϑ - Θ i)) ≠ 0 := by
    rintro h
    exact h0 (by rw [← hη, h, zero_mul])
  have hprodA : C (∏ i, (ϑ - Θ i)) * ∏ i, (X - C (ε i)) = ∏ i, (C (ϑ - Θ i) * X + C (-η)) := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hε i, C_neg, C_mul]
    ring
  have key1Core : (∏ i, (ϑ - Θ i)) * (∏ i, (X - C (ε i))).coeff j =
      (∑ A ∈ (Finset.univ : Finset (Fin N)).powerset, if j = A.card then ∏ i ∈ A,
          (ϑ - Θ i) else 0) *
        (-η) ^ (N - j) := by
    rw [← coeff_C_mul, hprodA, Finset.prod_add, finsetSum_coeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      ← map_prod C (fun i => ϑ - Θ i) A, ← C_pow, mul_right_comm, ← C_mul, coeff_C_mul_X_pow,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    split_ifs with h <;> simp [h]
  have key2Core : (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ =
      ∑ A ∈ (Finset.univ : Finset (Fin N)).powerset, if j = A.card then ∏ i ∈ A,
          (ϑ - Θ i) else 0 := by
    rw [← taylor_coeff, taylor_apply, prodEq_35, Finset.prod_add, finsetSum_coeff]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hA : A.card ≤ N := by simpa using A.card_le_univ
    rw [Finset.prod_const, ← map_prod C (fun i => ϑ - Θ i) A, coeff_C_mul_X_pow,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    exact if_congr (by constructor <;> intro h <;> omega) rfl rfl
  obtain ⟨s, h1, h2⟩ : ∃ s : S, (∏ i, (ϑ - Θ i)) * (∏ i, (X - C (ε i))).coeff j =
      s * (-η) ^ (N - j) ∧
      (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ = s := ⟨_, key1Core, key2Core⟩
  apply mul_left_cancel₀ hPolyGtAlgebraMap
  obtain ⟨m, hm⟩ : ∃ m, N - j = m + 1 := ⟨N - j - 1, by omega⟩
  rw [h1, h2, show N - j - 1 = m by omega, hm, neg_pow η]
  linear_combination (-(-1 : S) ^ (m + 1) * s * η ^ m) * hη
/-- 由定义得IsDomainEvalCond。 -/
theorem minpolyNe : IsDomainEvalCond := by
  intro S _ _ N Θ ϑ u W η ε _ h0
  have h1 : ∀ i, ε i * (ϑ - Θ i) = η := fun i => univEqEval Θ ϑ u i
  exact ⟨h1, fun j hj => coeffEqHasseDeriv Θ ϑ u η ε rfl h1 h0 j hj,
    fun M a i ha => evalEqHasseDeriv a M ha ϑ (Θ i) (ε i) η (h1 i)⟩
end Arithmetic.V.UniformlyEncardCond
end
end
end

/- P.M14523 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.Loc.SizedCore
open Polynomial APF APF.PPM.WCP Arithmetic.V.UniformlyEncardCond
/-- 要求OfEquivEquivCond。 -/
def PrimeCharPCond_157 (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
      (u : S),
    g.natDegree ≤ G → (∀ k, OfEquivEquivCond p K n x c (g.coeff k)) → g.eval θ = 0 →
        u * ((derivative g).eval θ).coeff 0 = 1 →
    OfEquivEquivCond p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
        OfEquivEquivCond p K n x c (WittVector.teichmuller p u) →
    OfEquivEquivCond p K n x c' θ
/-- 用归纳法证明PrimeCharPCond_157。 -/
theorem huSubsingletonOrNontrivial (hs : PrimeCharPCond_2) (G c n : ℕ) : PrimeCharPCond_157 G c n (natDegreeMvPoly G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg oneLeExpExp hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, hMulEqSubmatrix, -, int, hMonoInt, mulI, -⟩ := hs p K n η S x
  have hByEq_45 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → OfEquivEquivCond p K n x a z →
      OfEquivEquivCond p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have hWittVectorEq_9 : ∀ a : ℕ, OfEquivEquivCond p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have hWittVector_4 : ∀ {a : ℕ} {z : WittVector p S}, OfEquivEquivCond p K n x a z → ∀ m : ℕ,
      OfEquivEquivCond p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have powerInvariant_J : ∀ {a : ℝ} {y : S}, y ∈ submAux_17 p K n x a → ∀ m : ℕ,
      y ^ m ∈ submAux_17 p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact hMulEqSubmatrix _ _ _ _ ih hy
  have hWittVectorMembership : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S),
      (∀ k ∈ s, OfEquivEquivCond p K n x C (f k)) →
      OfEquivEquivCond p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (OfEquivEquivCond p K n x C) (fun a b ha hb => (hMonoInt C a b ha hb).1)
        (hWittVectorEq_9 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ submAux_17 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := powerInvariant_J h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ submAux_17 p K n x
      (natDegreeMvPoly G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show natDegreeMvPoly G c 0 = c from rfl]
      exact h1
    | succ i =>
      have hIcoMem : OfEquivEquivCond p K n x (natDegreeMvPoly G c i) (mvPowerSeries_5 θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [mvPowerSeries_5, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast monotoneAux_14 G c (show l ≤ i by omega))
              (ih l hli hl)
        · simp only [mvPowerSeries_5, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have htRank : OfEquivEquivCond p K n x (c + G * natDegreeMvPoly G c i : ℕ) (g.eval (mvPowerSeries_5 θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine hWittVectorMembership _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact hByEq_45 (by gcongr) (mulI _ _ _ _ (hg k) (hWittVector_4 hIcoMem k))
      have hidAux := evalEq_46 (j := i + 1) g θ (by omega)
      rw [oneLeExpExp] at hidAux
      simp only [WittVector.zero_coeff] at hidAux
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have naturalAux_59 : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (mvPowerSeries_5 θ (i + 1))).coeff
          (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * hidAux.symm - θ.coeff (i + 1) * hD
      rw [naturalAux_59]
      refine Submodule.neg_mem _ ?_
      have hm := hMulEqSubmatrix _ _ _ _ (hu0 (i + 1) hj) (htRank (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * natDegreeMvPoly G c i) ≤ natDegreeMvPoly G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * natDegreeMvPoly G c i
        nlinarith [Nat.zero_le (natDegreeMvPoly G c i)]
      calc _ = ((c + (c + G * natDegreeMvPoly G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by
            push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast monotoneAux_14 G c hj.le) (main j hj)
end Arithmetic.submoduleMatrix.Loc.SizedCore
end
end
end

/- P.M66254 -/
/- 结合小生成元与剩余几何提升，传递高度估计。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
/-- 汇集S、J等数据。 -/
structure LiftData (A : SmMask) (n : ℕ) where
  S : SubRead A n
  J : ℝ
  U : ℕ
  π : ℝ
  x : ℝ
  H : ℝ
  μ₁ : ℝ
  N : ℕ
namespace LiftData
variable {A : SmMask} {n : ℕ} (L : LiftData A n)
/-- 用幂运算定义ε。 -/
def ε : ℝ := L.S.lam / (L.U : ℝ) ^ 5
/-- 用幂运算定义ρ。 -/
def ρ : ℕ := ⌈(L.U : ℝ) ^ 9 * L.S.lam⌉₊
/-- 用幂运算定义h。 -/
def h : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / (L.U : ℝ) ^ 3
/-- 用幂运算定义κ₁。 -/
def κ₁ : ℝ := L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U
/-- 用幂运算定义top。 -/
def top : ℝ := L.U * (L.S.lam : ℝ) ^ 2 * L.J
variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
/-- 要求所需的y存在。 -/
def Lift (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop :=
  ∀ Z, LocMes Z z 0 → ∃ y, A.FamInter L.ρ (D + c * L.h) y ∧
      L.S.SmBd Z w a y (c * L.ε) (100 * L.π) (c * L.μ₁)
/-- 汇集card、sum等数据。 -/
structure SrLam (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 ≤ L.N
  exists_ne_zero_ne_one : ∀ α, L.x ≤ z α
  sum : ∑ q, (a q : ℝ) ≤ L.U
  ht : 2 * D ≤ L.top
  logLeRk : c ≤ L.U
/-- 要求所需的y存在。 -/
def Base (z : ℝ) : Prop := ∀ (j : Fin n) (Z : Unit → sm16), LocMes Z (fun _ => z) 0 →
    ∃ (y : A.M.F) (R : ℕ),
  A.FamInter R (L.h / 2) y ∧ L.S.SmBd Z (fun _ _ : Unit => 1) (Pi.single ((), j) 1) y (L.ε / 2)
      (100 * L.π) (L.μ₁ / 2)
/-- 用指数函数定义finInf。 -/
def finInf (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
/-- 定义cardMembership的取值规则。 -/
def cardMembership (x : ℝ) : ℕ → ℝ → Finset ℝ
  | 0, z => {z}
  | p + 1, z => open Classical in cardMembership x p (z / 2 + 3 * x) ∪ cardMembership x p (z - Real.log (finInf z))
end LiftData
/-- 定义inlInr_4的取值规则。 -/
def inlInr_4 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) : σ ⊕ σ' → 𝒜 ⊕ 𝒜' → R
  | .inl α, .inl l => w α l
  | .inr α, .inr l => w' α l
  | _, _ => 0
/-- 定义inlInr_5的取值规则。 -/
def inlInr_5 {σ σ' : Type} {n : ℕ} (a : σ × Fin n → ℝ≥0) (a' : σ' × Fin n → ℝ≥0) :
    (σ ⊕ σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (α, j)
  | (.inr α, j) => a' (α, j)
/-- 由I.card构造cardAux_18。 -/
def cardAux_18 {r : ℕ} (x : ℝ) (I : Finset (Fin r)) : ℝ := 2 * x * ((r : ℝ) - I.card)
/-- 要求S.MatrixCondZModCond。 -/
def SubmCond_15 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.prodMes) {𝒜 σ 𝒜' σ' : Type}
    [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ']
      (Z : 𝒜 → sm16) (Z' : 𝒜' → sm16)
  (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜' → A.psIdl) a a' (y y' : A.M.F) (e e' p t : ℝ), P ∈ S.W →
      (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) →
  S.MatrixCondZModCond P Z w a y e p → S.MatrixCondZModCond P Z' w' a' y' e' p →
      dist (A.reduceFil P ((APF.RMA.box (y) (y')))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P y'))) ≤ t →
  S.MatrixCondZModCond P (Sum.elim Z Z') (inlInr_4 w w') (inlInr_5 a a') ((APF.RMA.box (y) (y'))) (e + e' + t) p
/-- 要求距离的上界。 -/
def MetricSpaceDistCond : Prop := ∀ {X : Type} [MetricSpace X] [RMA X] [CAT0 X] (y z : X) (r e : ℝ),
    radius z = r → dist y z ≤ e →
  0 < r → 2 * e ≤ r → dist ((2 : ℝ≥0)⁻¹ • y) z ≤ r - radius y / 2 + e ^ 2 / r
/-- 要求基数的上界。 -/
def CardMembershipCardCond : Prop := ∀ (x : ℝ) (p : ℕ) (z : ℝ), 1 ≤ x → 0 ≤ z →
    (LiftData.cardMembership x p z).card ≤ 2 ^ p ∧
  ∀ z' ∈ LiftData.cardMembership x p z, z / 2 ^ p ≤ z' ∧ z' ≤ z / 2 ^ p + 6 * x
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end

/- P.M79294 -/
/- 结合小生成元与剩余几何提升，传递高度估计。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
open Arithmetic.E.UFRep (dep3 DepCond_2)
open Arithmetic.G (InrD mat2)
/-- 汇集S、r等数据。 -/
structure RealDep (A : SmMask) (n : ℕ) where
  S : SubRead A n
  r : ℕ
  mon : Finset (Fin r) → A.psIdl
  hMonEqOne : mon ∅ = 1
  x : ℝ
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  realAux_2 : ℝ
  realAux_5 : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  ρ₁ : ℕ
  k : ℕ
  j₀ : ℕ
/-- 汇集int等数据。 -/
class IntMetricSpaceMulActionDepClass (σ : Type) where
  int : σ → Bool
/-- 要求所需的g存在。 -/
def SgSm {X : Type} [MetricSpace X] [MulAction APF.Ultralimits.sgEquiv X] {σ : Type} [Fintype σ] (Z : σ → sm16) (pt : X)
    (φ : (σ → ℤ) → σ → ℤ)
    (p δ : ℝ) : Prop := ∃ g : APF.Ultralimits.sgEquiv, saMvP (submAux_21 g Z) (eNNRealId φ Z) p ∧ dist (g • pt) pt ≤ δ
/-- 逐点定义powNeZero。 -/
def powNeZero {σ τ C : Type} (φ : (σ → ℤ) → τ → ℤ) (v : σ × C → ℤ) : τ × C → ℤ :=
  fun l => φ (fun α => v (α, l.2)) l.1
/-- 由Function.update构造updateTop。 -/
def updateTop {σ : Type} [DecidableEq σ] (α γ : σ) (u : ℤ) (v : σ → ℤ) : σ → ℤ :=
  Function.update v α (v α + u * v γ)
/-- 按条件分段定义topBot_2。 -/
def topBot_2 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (c : B → Finset (Fin r) → ℤ)
    (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ :=
  fun l => v l + ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0
namespace RealDep
variable {A : SmMask} {n : ℕ} (K : RealDep A n)
/-- 取C为Finset (Fin K.r)。 -/
abbrev C : Type := Finset (Fin K.r)
/-- 取lam为K.S.lam。 -/
def lam : ℝ := K.S.lam
/-- 用幂运算定义tiA。 -/
def tiA (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
/-- 用幂运算定义L。 -/
def L : ℝ := K.J / (K.Q : ℝ) ^ 13
/-- 取sig为√K.S.κ。 -/
def sig : ℝ := √K.S.κ
/-- 按条件分段定义row。 -/
def row (b : Bool) (I : K.C) : A.psIdl := if b then (if I = ∅ then 1 else 0) else K.mon I
/-- 以求和定义val。 -/
def val (c : K.C → ℤ) : A.psIdl := ∑ I, (c I : A.psIdl) * K.mon I
/-- 按条件分段定义mvPIffEval。 -/
def mvPIffEval (σ : Type) [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (α : σ) (l : σ × K.C) : A.psIdl :=
  if l.1 = α then K.row (IntMetricSpaceMulActionDepClass.int α) l.2 else 0
/-- 取filterAux_4为z l.1 + cardAux_18 K.x l.2。 -/
def filterAux_4 {σ : Type} (z : σ → ℝ) (l : σ × K.C) : ℝ := z l.1 + cardAux_18 K.x l.2
/-- 要求幂恒等式。 -/
def CardAbs (b : Bool) (z : ℝ) : Prop := if b then z = K.realAux_2 else ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ z =
    K.realAux_5 + i * K.L
/-- 要求A.FamInter。 -/
def SubmCond_8 (c : ℕ) (y : A.M.F) : Prop := A.FamInter (c * K.ρ) (c * K.D₀) y
/-- 要求A.FamInter。 -/
def SmSmH2 (y : A.M.F) : Prop := A.FamInter K.ρ₀ K.D₁ y
/-- 要求A.FamInter。 -/
def SubmSubmCondCond (y : A.M.F) : Prop := A.FamInter (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) y
/-- 要求K.SubmCond_8等条件同时成立。 -/
def ssrMvP {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl)
    (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop := K.SubmCond_8 c y ∧ K.S.SmBd Z w a y e (i * K.π) (c * K.μ)
/-- 以求和定义affHt。 -/
def affHt {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, Ultralimits.eNNRealLeMetric n K.S.κ (fun j => a (α, j)) * z α
/-- 汇集hLe_4、nStrictBound等数据。 -/
structure LamLowDepData : Prop where
  hLe_4 : 100 ≤ K.Q
  nStrictBound : 0 < n
  addBd6 : n ≤ K.Q
  powBd9 : (K.Q : ℝ) ^ 60 ≤ K.J
  powBd15 : (K.Q : ℝ) ^ 60 ≤ K.lam
  zilberHeights : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ 2 / 5 * K.lam ^ 2
  tr : K.S.algIndepEqZero ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  lamBinEnt : K.S.lamBinEnt ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 200 * K.ρ ≤ K.S.ratFuncSubmodule ∧ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ ≤ K.S.TrdegOverCondition ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  lamBinEntropy_2 : 0 ≤ K.S.lamBinEntropy_2 ∧ (K.Q : ℝ) ^ 20 * K.S.lamBinEntropy_2 ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * (K.ρ * K.D₀) ≤
      K.S.η * K.μ
  logBd : (K.Q : ℝ) ^ 60 * K.μ < K.S.card
  arithmeticOrder : 0 < K.π ∧ (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.memOfValuationLeOne - K.realAux_2) ≤ K.π
  logDetEqMax : 1 ≤ K.realAux_2 ∧ 0 ≤ K.S.memOfValuationLeOne ∧ K.realAux_2 + K.S.memOfValuationLeOne ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 3 * K.realAux_2 + 2 * K.x * K.r ≤ K.realAux_5 ∧ K.realAux_5 ≤
        2 * (K.J / (K.Q : ℝ) ^ 12) ∧ 0 ≤ K.x
  subA : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P.1 : ℕ) ∧ ((P.1 : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : K.Q ^ 122 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀ ∧ 2 * K.k < K.S.pmin ∧ (K.k : ℝ) ≤
      Real.exp K.realAux_2 ∧
    logAux_6 K.S.c₀ K.k K.ρ₀ K.k ≤ K.J ∧ 20 * (K.ρ : ℝ) ^ 2 * K.J ≤ K.D₀ ∧ (K.ρ : ℝ) ≤ K.J
  cardGt2 : K.Q ^ 45 * K.ρ₁ ≤ K.ρ₀ ∧ 1 ≤ K.ρ₁ ∧ (K.Q : ℝ) ^ 30 * K.lam ^ 2 * K.J ≤ K.D₁ ∧
      6 * √(K.ρ₀ : ℝ) ≤ K.tiA 60
  field : logFinrank_2 A.F ≤ K.J ∧ (K.r : ℝ) ≤ K.J / K.Q ∧ ∀ I, localHeight (K.mon I) ≤ K.J / K.Q
  depth : K.Q ^ 42 ≤ 2 ^ K.j₀ ∧ 2 ^ K.j₀ ≤ 2 * K.Q ^ 42 ∧ K.j₀ ≤ K.Q ^ 2
/-- 要求所需的y存在。 -/
def SubmLamCond_3 : Prop := ∀ (b : Bool) (z : ℝ) (j : Fin n) (V : K.C → sm16), K.CardAbs b z →
    LocMes V (fun I => z + cardAux_18 K.x I) 0 →
  ∃ y, A.FamInter K.ρ₁ (((j : ℕ) + 1) * K.S.κ * z + K.tiA 90 * K.lam * K.J) y ∧
    K.S.SmBd V (fun _ : Unit => K.row b) (Pi.single ((), j) 1) y (K.tiA 90) (100 * K.π)
        (K.μ / (K.Q : ℝ) ^ 20)
/-- 要求所需的m存在。 -/
def CardExpCond : Prop := ∀ (Λ : Type) [Fintype Λ] (z : Λ → A.psIdl), Fintype.card Λ ≤ K.Q ^ 2 →
    ∃ (m : A.psIdl) (c : Λ → K.C → ℤ),
  m ≠ 0 ∧ localHeight m ≤ K.J ∧ ∀ l, m * z l = K.val (c l) ∧ (z l = 0 → c l = 0) ∧
    ∀ I, |(c l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + localHeight (z l))
/-- 汇集num、one等数据。 -/
structure Std : Prop where
  num : K.LamLowDepData
  one : K.SubmLamCond_3
  hCEq : K.CardExpCond
end RealDep
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
/-- 给出mat2的实例。 -/
instance {dep : ι → ℕ} : IntMetricSpaceMulActionDepClass (mat2 dep) := ⟨Prod.snd⟩
/-- 汇集hDepPos、tau等数据。 -/
structure DepTauDep (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  hDepPos : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (InrD dep) ≤ K.Q
section depAux_150
variable (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
/-- 取DepMatrixCarrier为InrD dep × Fin (K.Q ^ 13 + 1)。 -/
abbrev DepMatrixCarrier : Type := InrD dep × Fin (K.Q ^ 13 + 1)
/-- 由DepMatrixCarrier构造toLexA。 -/
abbrev toLexA : Type := DepMatrixCarrier K dep ⊕ mat2 dep
/-- 用幂运算定义rangeInc。 -/
def rangeInc (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
/-- 定义zModGtSub的取值规则。 -/
def zModGtSub (β : InrD dep) : ℕ → toLexA K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)
/-- 定义logLeRk2的取值规则。 -/
def logLeRk2 : toLexA K dep → ℝ
  | .inl x => K.realAux_5 + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.realAux_5
  | .inr (_, true) => K.realAux_2
/-- 按条件分段定义rangeInclusionDep。 -/
def rangeInclusionDep (x : DepMatrixCarrier K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ rangeInc K τ (G.InrD.submatId x.1.1) then dep3 (G.InrD.matDep x.1.1) ((x.1.2 : ℕ) + 1) x.2 else 0
/-- 定义aevalEqCoeff的取值规则。 -/
def aevalEqCoeff : toLexA K dep × Fin n → ℝ≥0
  | (.inl x, j) => rangeInclusionDep K dep τ (x, j)
  | (.inr _, _) => 0
/-- 定义depAux_5的取值规则。 -/
def depAux_5 : toLexA K dep × Fin n → ℝ≥0
  | (.inl x, j) => rangeInclusionDep K dep τ (x, j)
  | (.inr (β, false), j) => dep3 (G.InrD.matDep β) 0 j
  | (.inr (_, true), _) => 0
/-- 定义algMap的取值规则。 -/
def algMap : mat2 dep → toLexA K dep
  | (β, false) => zModGtSub K dep β (rangeInc K τ (G.InrD.submatId β))
  | (β, true) => .inr (β, true)
/-- 定义polyMvP的取值规则。 -/
def polyMvP (ω : ι → ℝ≥0) : mat2 dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.InrD.submatId β) =
                        τ (G.InrD.submatId β) then dep3 (G.InrD.matDep β) (rangeInc K τ (G.InrD.submatId β)) j else 0
  | ((_, false), _) => 0
/-- 定义depAux_19的取值规则。 -/
def depAux_19 (ω : ι → ℝ≥0) : toLexA K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => polyMvP K dep τ ω (x, j)
/-- 定义depAux_8的取值规则。 -/
def depAux_8 (u : ℤ) (v : toLexA K dep → ℤ) : toLexA K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ rangeInc K τ (G.InrD.submatId x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2),
          u ^ ((x.2 : ℕ) + 1 - k) * v (zModGtSub K dep x.1 k) else v (.inl x)
  | .inr x => v (.inr x)
/-- 给出DepMatrixCarrier的实例。 -/
instance : IntMetricSpaceMulActionDepClass (DepMatrixCarrier K dep) := ⟨fun _ => false⟩
/-- 给出toLexA的实例。 -/
instance : IntMetricSpaceMulActionDepClass (toLexA K dep) := ⟨Sum.elim (fun _ => false) Prod.snd⟩
/-- 逐点定义dep11。 -/
def dep11 (z : ι → K.C → ℤ) : (toLexA K dep × K.C → ℤ) → toLexA K dep × K.C → ℤ :=
  topBot_2 (fun β : InrD dep => algMap K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.InrD.submatId β)
/-- 逐点定义depAux_21。 -/
def depAux_21 (y : ι → K.C → ℤ) : (toLexA K dep × K.C → ℤ) → toLexA K dep × K.C → ℤ :=
  topBot_2 (fun β : InrD dep => (Sum.inr (β, false) : toLexA K dep)) (fun β => .inr (β, true)) fun β =>
          y (G.InrD.submatId β)
/-- 逐点定义matrixDep_3。 -/
def matrixDep_3 (z : ι → K.C → ℤ) : (mat2 dep × K.C → ℤ) → mat2 dep × K.C → ℤ :=
  topBot_2 (fun β : InrD dep => ((β, false) : mat2 dep)) (fun β => (β, true)) fun β => z (G.InrD.submatId β)
/-- 逐点定义matrixDep_4。 -/
def matrixDep_4 (z : ι → K.C → ℤ) : mat2 dep → mat2 dep × K.C → A.psIdl :=
  G.rkE dep (fun l => K.val (z l)) (K.mvPIffEval (mat2 dep))
/-- 汇集I、I'等数据。 -/
structure DepSmDep where
  I : Finset MAI
  I' : Finset MAI
  Z : toLexA K dep × K.C → sm16
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  U : ℕ → A.M.F
  h : ℕ → APF.Ultralimits.sgEquiv
  disjointSpan : Disjoint I I'
  dependsOnInl : ∀ x c, DependsOn (Z (.inl x, c)) (I : Set MAI)
  dependsOnInr : ∀ x c, DependsOn (Z (.inr x, c)) (I' : Set MAI)
  hElimGt : LocMes Z (K.filterAux_4 (logLeRk2 K dep)) 0
  depFilter : LocMes (Z ∘ Prod.map (algMap K dep τ) id) (K.filterAux_4 (logLeRk2 K dep ∘ algMap K dep τ)) 0
  inlDep : K.ssrMvP (Z ∘ Prod.map Sum.inl id) (K.mvPIffEval (DepMatrixCarrier K dep)) (rangeInclusionDep K dep τ) y₀ (K.tiA 60) 100 1
  depAux_9 : K.ssrMvP Z (K.mvPIffEval _) (aevalEqCoeff K dep τ) y₀ (K.tiA 60) 100 1
  toPDet : K.SmSmH2 yp ∧ K.ssrMvP Z (K.mvPIffEval _) (depAux_5 K dep τ) yp (K.tiA 60) 100 1
  depMatrix : ∀ ω, K.ssrMvP (Z ∘ Prod.map (algMap K dep τ) id) (K.mvPIffEval (mat2 dep)) (polyMvP K dep τ ω) (Θ ω)
      (K.tiA 60) 100 1
  depAux_16 : ∀ ω, K.ssrMvP Z (K.mvPIffEval _) (depAux_19 K dep τ ω) (Θ ω) (K.tiA 60) 100 1
  exMatDiagonal : U 0 = y₀ ∧ (∀ l, U (l + 1) = (APF.RMA.box (U l) (h l • U l))) ∧ ∀ l ≤ K.j₀, K.SubmCond_8 (K.Q ^ 43) (U l) ∧
    radius (U l).negShift ≤ √2 ^ l * valLtOne K.S (aevalEqCoeff K dep τ) 0 + 2 ^ l * (2 * K.tiA 60)
variable {K dep τ}
/-- 由R.Z构造F。 -/
def DepSmDep.F (R : DepSmDep K dep τ) : mat2 dep × K.C → sm16 := R.Z ∘ Prod.map (algMap K dep τ) id
/-- 由A.natNeEval2构造homCoords。 -/
def DepSmDep.mvPEqEval (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • R.y₀)
/-- 由A.natNeEval2构造sub19。 -/
def DepSmDep.sub19 (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q :=
  (A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • ((APF.RMA.box (R.y₀) (R.Θ ω))))
/-- 汇集le、pos等数据。 -/
structure ValH (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.realAux_2
  step : ∀ (β : InrD dep) (i : ℕ), i + 1 ≤ rangeInc K τ (G.InrD.submatId β) →
      SgSm (X := A.X q) R.Z ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • R.yp))
    (powNeZero (updateTop (zModGtSub K dep β (i + 1)) (zModGtSub K dep β i) (((q : ℕ) : ℤ) ^ m)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.tiA 59)
  merge : ∀ l < K.j₀, A.B.scalarIm q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
    A.B.scalarIm q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η
/-- 要求幂的上界。 -/
def DepSmDep.ScalarColumnImageDepCond (R : DepSmDep K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.B.scalarIm q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
/-- 要求SgSm。 -/
def DepSmDep.DepLamCond (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  SgSm R.Z (R.mvPEqEval q m) (powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m))) (K.π / 4)
      (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end depAux_150
section Laws
variable (K : RealDep A n) {dep : ι → ℕ} (q : Nat.Primes) (PrimrecConstCond : ι → ℕ) (Λ : A.X q)
  (F : mat2 dep × K.C → sm16)
/-- 要求指数的上界。 -/
def ExpLogCond (c : ℕ) (z : ι → K.C → ℤ) : Prop :=
  ∀ l I, |(z l I : ℝ)| ≤ c * (((q : ℕ) : ℝ) ^ PrimrecConstCond l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
/-- 要求所需的y存在。 -/
def ExpLogCond_2 (z : ι → K.C → ℤ) : Prop := ∃ y : ι → K.C → ℤ,
    (∀ l I, |(y l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
  z = fun l I => y l I * ((q : ℕ) : ℤ) ^ PrimrecConstCond l
/-- 要求对数的上界。 -/
def LogDistCond : Prop := Real.log (q : ℕ) * dist Λ L2Pt.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
/-- 要求A.logAux_2的上界。 -/
def LamMatrixCond_2 : Prop := ∀ (y : A.M.F) (e : ℝ), K.SubmSubmCondCond y → 0 ≤ e →
    K.S.NatDegreeBoundedDegreeCond_2 F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -A.logAux_2 q Λ y ≤ K.tiA 10 * K.J * radius y.negShift + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.tiA 40 * K.J
/-- 要求乘积的上界。 -/
def DepMatrixCond_5 (wittVec4 : mat2 dep → ℝ) : Prop := ∀ (N : ℕ) (s t : InrD dep → ℝ≥0) (y : A.M.F), 0 < N →
    (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.ssrMvP F (K.mvPIffEval (mat2 dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.tiA 50) 10 (K.Q ^ 10) →
  N * (K.affHt wittVec4 (G.wt dep s t) - K.tiA 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.natNeEval2 q).b y Λ
/-- 要求所需的h存在。 -/
def SubgroupEquivLogCond : Prop := ∀ z, ExpLogCond_2 K q PrimrecConstCond z →
  ∃ h : APF.Ultralimits.sgEquiv, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.tiA 10 * K.J ∧
      saMvP (submAux_21 h F) (eNNRealId (matrixDep_3 K dep z) F) K.π
/-- 要求对数的上界。 -/
def MatrixDepCond (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.ssrMvP F (K.mvPIffEval (mat2 dep)) (G.wt dep 0 fun β => ω (G.InrD.submatId β)) x (K.tiA 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (radius x.negShift + K.tiA 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.natNeEval2 q).b v Λ + K.J * cPair v.negShift x.negShift - K.tiA 10 * K.J * radius v.negShift ≤
        Real.log (q : ℕ) * (A.natNeEval2 q).b v p
end Laws
/-- 汇集q、Λ等数据。 -/
structure DepPrimesMatrixDepData (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : mat2 dep × K.C → sm16
  wittVec4 : mat2 dep → ℝ
  PrimrecConstCond : ι → ℕ
  mv : (ι → K.C → ℤ) → APF.Ultralimits.sgEquiv
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  intE : (A.natNeEval2 q).intE Λ = 0
  hElimGt : LocMes F (K.filterAux_4 wittVec4) 0
  size : ∀ α, K.CardAbs α.2 (wittVec4 α) ∧ K.realAux_2 ≤ wittVec4 α
  valuationBound : ∀ l, τ l * K.J ≤ PrimrecConstCond l * Real.log (q : ℕ) ∧ PrimrecConstCond l * Real.log (q : ℕ) ≤ 2 * K.J
  exFilter : mv 0 = 1
  submMatrixDep : ∀ z, ExpLogCond K q PrimrecConstCond 2 z → saMvP (submAux_21 (mv z) F) (eNNRealId (matrixDep_3 K dep z) F) K.π
  evalBd : LogDistCond K q Λ
  top : LamMatrixCond_2 K q Λ F
  mvP4 : DepMatrixCond_5 K q Λ F wittVec4
  small : SubgroupEquivLogCond K q PrimrecConstCond Λ F
/-- 由A.prodMes构造matrixDep_5。 -/
abbrev matrixDep_5 (K : RealDep A n) (dep : ι → ℕ) :=
  ∀ P : A.prodMes, FilterPrimesPrimes A n P (mat2 dep × K.C) → (A.rkBd P).M.Sub Unit
/-- 逐点定义specialisesElim。 -/
def specialisesElim (K : RealDep A n) {dep : ι → ℕ} (z : ι → K.C → ℤ) (s t : InrD dep → ℝ≥0) (b : ℝ) : matrixDep_5 K dep :=
  fun P E => (K.S.mvPEqEval (matrixDep_4 K dep z) (G.wt dep s t) P E).step b
/-- 要求A.rkBd恒等式。 -/
def SubgroupEquivLocCond {K : RealDep A n} {dep : ι → ℕ} (U : matrixDep_5 K dep) : Prop :=
  ∀ P ∈ K.S.W, ∀ E, LocU (fun ω α => E α ω) →
  ∀ h : APF.Ultralimits.sgEquiv, (∀ α, moveVar h (E α) = E α) → ((A.rkBd P).act.hom h).app Unit (U P E) = U P E
namespace DepPrimesMatrixDepData
variable {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ)
/-- 要求ExpLogCond。 -/
abbrev UnifDiff (z : ι → K.C → ℤ) : Prop := ExpLogCond K a.q a.PrimrecConstCond 1 z
/-- 要求所需的p存在。 -/
def IntegralEqLogCond_2 (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.natNeEval2 a.q).intE p = 0 ∧ MatrixDepCond K a.q a.Λ a.F ω p ∧
  ∀ z, a.UnifDiff z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤
      K.tiA 10 * K.J
/-- 要求a.UnifDiff等条件同时成立。 -/
def SrLam (x : G.DepTight dep (ι → K.C → ℤ)) : Prop := a.UnifDiff x.y ∧ DepCond_2 x.s x.t
/-- 由A.poly2构造matDep2。 -/
def matDep2 (z : ι → K.C → ℤ) (T : A.M.Sub Unit) : ℝ := A.poly2 a.q (a.mv z • a.Λ) T
/-- 要求A.StepGen等条件同时成立。 -/
def submAux_47 (T : A.M.Sub Unit) (U : matrixDep_5 K dep) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.StepGen T ∧ -A.idlEqP T + 4 ≤ c * K.D₀ ∧ K.S.EvalGtNcard (c * K.μ) fun P =>
    ∀ E, ZModCond ((P.1 : ℕ) ^ n) a.F E (90 * K.π) → RLat.rkDist (A.polyE P T) (U P E) ≤ ϱ
/-- 汇集x、subMemL等数据。 -/
structure DepSubMembershipFinDepData where
  x : (InrD dep → ℝ≥0) → (InrD dep → ℝ≥0) → A.M.F
  subMemL : (InrD dep → ℝ≥0) → (InrD dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.IsFinGenerated (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.SmSmH2 (x s t) ∧
      K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep s t) (x s t) (K.tiA 60) 100 1 ∧
    A.D (x s t) ≤ K.affHt a.wittVec4 (G.wt dep s t) + K.tiA 60 * K.lam * K.J ∧ radius (x s t).negShift ≤
        K.Q * K.lam ∧
    A.logAux_2 a.q a.Λ (x s t) ≤ 2 * K.tiA 9 * K.lam * K.J
  subA : ∀ s t b, b * K.sig ≤ subMemL s t b ∧ subMemL s t b ≤ b * K.sig + 2 * K.tiA 4
  valuationPrimesMulVecLin : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.tiA 4 * K.J) ≤
      A.poly2 a.q a.Λ ((x s t).step (subMemL s t b))
variable {a}
/-- 由A.cardPos2构造val。 -/
def DepSubMembershipFinDepData.val (V : a.DepSubMembershipFinDepData) (x : G.DepTight dep (ι → K.C → ℤ)) : A.M.Sub Unit :=
  A.cardPos2 (a.mv x.y) ((V.x x.s x.t).step (V.subMemL x.s x.t x.β))
/-- 由specialisesElim构造coordPart。 -/
def DepSubMembershipFinDepData.coordPart (V : a.DepSubMembershipFinDepData) (x : G.DepTight dep (ι → K.C → ℤ)) : matrixDep_5 K dep :=
  specialisesElim K x.y x.s x.t (V.subMemL x.s x.t x.β)
end DepPrimesMatrixDepData
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M35317 -/
/- 结合小生成元与剩余几何提升，传递高度估计。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
open Arithmetic.G (InrD mat2)
/-- 汇集low、mid等数据。 -/
structure LowMidMonoBotData {A : SmMask} {n : ℕ} (K : RealDep A n) : Prop where
  low : ∀ c y, K.SubmCond_8 c y → c ≤ K.Q ^ 200 → K.S.SmH y
  mid : ∀ c y, K.SubmCond_8 c y → c ≤ K.Q ^ 10 → K.SubmSubmCondCond y
  submCond_6 : ∀ y, K.SubmSubmCondCond y → K.S.SmH y
  mono : ∀ c c' y, K.SubmCond_8 c y → c ≤ c' → K.SubmCond_8 c' y
  mv : ∀ (g : APF.Ultralimits.sgEquiv) y, A.IsFinGenerated y → A.D (g • y) = A.D y ∧ radius (g • y).negShift = radius y.negShift ∧
      (∀ c, K.SubmCond_8 c y → K.SubmCond_8 c (g • y)) ∧
    (K.SmSmH2 y → K.SmSmH2 (g • y)) ∧ (K.SubmSubmCondCond y → K.SubmSubmCondCond (g • y))
  box : ∀ c c' y y', K.SubmCond_8 c y → K.SubmCond_8 c' y' → c + c' ≤ K.Q ^ 60 → K.SubmCond_8 (c + c' + 1) ((APF.RMA.box (y) (y')))
  smul : ∀ (N : ℕ) c y, K.SubmCond_8 c y → K.SubmCond_8 (N * c) ((N : ℝ≥0) • y)
  cardGt2 : ∀ y, K.SmSmH2 y → K.SubmCond_8 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.SubmCond_8 c y → A.StepGen (y.step l) ∧ -A.idlEqP (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.StepGen T → -A.idlEqP T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.SubmCond_8 1 x →
    K.SubmSubmCondCond ((N : ℝ≥0) • L2F.ofLatEl T) ∧ K.SubmSubmCondCond ((APF.RMA.box (x) ((N : ℝ≥0) • L2F.ofLatEl T)))
  zero : K.SubmCond_8 0 0
/-- 要求LowMidMonoBotData。 -/
def ArithCond_8 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → LowMidMonoBotData K
/-- 汇集mono、carry等数据。 -/
structure MonoSubgroupEquivLocBotData {A : SmMask} {n : ℕ} (K : RealDep A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) : Prop where
  mono : ∀ a y e e' i i' c c', K.ssrMvP Z w a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.ssrMvP Z w a y e' i' c'
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → sm16) φ (w' : σ → 𝒜' → A.psIdl)
      (g : APF.Ultralimits.sgEquiv) a y e (i i' : ℕ) c,
    (∀ α, Loc (Z α)) → saMvP (submAux_21 g Z) (eNNRealId φ Z') (i' * K.π) → TopBotCond φ w w' →
        K.ssrMvP Z w a y e (i + i') c →
    K.ssrMvP Z' w' a (g • y) e i c
  back : ∀ φ ψ (w' : σ → 𝒜 → A.psIdl) (g : APF.Ultralimits.sgEquiv) a y e i c, (∀ α, Loc (Z α)) →
      saMvP (submAux_21 g Z) (eNNRealId φ Z) K.π →
    (∀ v, ψ (φ v) = v) → TopBotCond ψ w w' → K.ssrMvP Z w a y e (i + 1) c → K.ssrMvP Z w' a (g⁻¹ • y) e i c
  box : ∀ a b y y' e e' i c c', K.ssrMvP Z w a y e i c → K.ssrMvP Z w b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.ssrMvP Z w (a + b) ((APF.RMA.box (y) (y'))) (e + e' + 1) i (c + c' + 1)
  smul : ∀ a y e i c (N : ℕ), K.ssrMvP Z w a y e i c →
      K.ssrMvP Z w ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  cardGt2 : ∀ a y e i, K.SmSmH2 y → K.ssrMvP Z w a y e i 1 →
      K.ssrMvP Z w ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ i, (∀ P, MatrixCond_2 P w) → K.ssrMvP Z w 0 0 0 i 0
  mvPDvdEval : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.psIdl) (a : σ × Fin n → ℝ≥0) y e i m,
      SmLiftH top bot →
    (∀ β, c β = 0 ∨ ∀ l, subMemL (fun j => a (top β, j)) l ≤ subMemL (fun j => a (bot β, j)) l) →
    (K.ssrMvP Z (matrixAux_31 top bot c w) a y e i m ↔ K.ssrMvP Z w a y e i m)
  levelAux : ∀ a y e i c, K.ssrMvP Z w a y e i c → K.S.NatDegreeBoundedDegreeCond_2 Z y e (i * K.π) (c * K.μ)
/-- 要求该结论。 -/
def ArithCond_7 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl), MonoSubgroupEquivLocBotData K Z w
/-- 汇集frame、comp等数据。 -/
structure FrameInjectiveIntBotData {A : SmMask} {n : ℕ} (K : RealDep A n) (σ : Type) [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] :
    Prop where
  frame : ∀ P, MatrixCond_2 P (K.mvPIffEval σ)
  comp : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] [IntMetricSpaceMulActionDepClass τ] (f : τ → σ), Function.Injective f →
    (∀ β, IntMetricSpaceMulActionDepClass.int (f β) = IntMetricSpaceMulActionDepClass.int β) →
        TopBotCond (fun v => v ∘ Prod.map f id) (K.mvPIffEval τ) (K.mvPIffEval σ ∘ f)
  add : ∀ (α γ : σ) (u : ℤ), α ≠ γ → IntMetricSpaceMulActionDepClass.int α = IntMetricSpaceMulActionDepClass.int γ →
    TopBotCond (powNeZero (updateTop α γ u)) (K.mvPIffEval σ)
        (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => (u : A.psIdl)) (K.mvPIffEval σ))
  mvPDvdEval : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), SmLiftH top bot →
    (∀ v, topBot_2 top bot (-c) (topBot_2 top bot c v) = v) ∧ ValFinty (topBot_2 top bot c) ∧
    ((∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true) → ∀ e : B → A.psIdl,
      TopBotCond (topBot_2 top bot c) (matrixAux_31 top bot e (K.mvPIffEval σ))
          (matrixAux_31 top bot (fun β => e β + K.val (c β)) (K.mvPIffEval σ)))
/-- 要求Fintype等条件同时成立。 -/
def DepMatrixDepCond : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n),
    (∀ (σ : Type) [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ], FrameInjectiveIntBotData K σ) ∧
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z z' : ι → K.C → ℤ), matrixDep_4 K dep 0 =
      K.mvPIffEval (mat2 dep) ∧
    matrixDep_3 K dep 0 = id ∧ (∀ v, matrixDep_3 K dep (-z) (matrixDep_3 K dep z v) = v) ∧
            TopBotCond (matrixDep_3 K dep z) (matrixDep_4 K dep z') (matrixDep_4 K dep (z' + z)) ∧
    (∀ P, MatrixCond_2 P (matrixDep_4 K dep z)) ∧ matrixDep_4 K dep z =
      matrixAux_31 (fun β : InrD dep => ((β, false) : mat2 dep)) (fun β => (β, true))
          (fun β => K.val (z (G.InrD.submatId β))) (K.mvPIffEval (mat2 dep))
/-- 要求K.ssrMvP。 -/
def SubmLocCond : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {σ : Type} [Fintype σ]
    [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] {τ : Type} [Fintype τ] [DecidableEq τ] [IntMetricSpaceMulActionDepClass τ] (f : τ → σ)
  (Z : σ × K.C → sm16) (a : σ × Fin n → ℝ≥0) (b : τ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ),
      (∀ α, Loc (Z α)) →
  Function.Injective f → (∀ β, IntMetricSpaceMulActionDepClass.int (f β) = IntMetricSpaceMulActionDepClass.int β) → (∀ β j, a (f β, j) = b (β, j)) →
  (∀ x, x.1 ∉ Set.range f → a x = 0) → K.ssrMvP (Z ∘ Prod.map f id) (K.mvPIffEval τ) b y e i c →
      K.ssrMvP Z (K.mvPIffEval σ) a y e i c
/-- 要求K.ssrMvP。 -/
def DepCond_10 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : mat2 dep × K.C → sm16)
  (z z' : ι → K.C → ℤ) (s t : InrD dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ),
  (∀ β, s β ≤ t β ∨ z (G.InrD.submatId β) = z' (G.InrD.submatId β)) →
  K.ssrMvP F (matrixDep_4 K dep z) (ξ • G.wt dep s t) y e i m → K.ssrMvP F (matrixDep_4 K dep z') (ξ • G.wt dep s t) y e i m
/-- 要求Fintype等条件同时成立。 -/
def SubmCardCond_5 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData →
    (∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → sm16) (z : 𝒜 → ℝ) (i : ℕ), LocMes Z z 0 →
    (∀ α, K.realAux_2 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i → K.S.GradedFam Z (i * K.π) ∧
        K.S.GradedFam Z (K.π / 4)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ × K.C → sm16) (z : σ → ℝ), LocMes Z (K.filterAux_4 z) 0 →
      Fintype.card σ ≤ K.Q ^ 15 →
    ((∀ α, K.realAux_2 ≤ z α) → ∀ i : ℕ, 1 ≤ i → K.S.GradedFam Z (i * K.π)) ∧
    (∀ (α γ : σ) (u : ℤ), α ≠ γ → |(u : ℝ)| * Real.exp (z γ + K.realAux_2) ≤ Real.exp (z α) →
      ∃ g : APF.Ultralimits.sgEquiv, saMvP (submAux_21 g Z) (eNNRealId (powNeZero (updateTop α γ u)) Z) (K.π / (K.Q : ℝ) ^ 20)) ∧
    ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), SmLiftH top bot →
      (∀ β I, |(c β I : ℝ)| * Real.exp (z (bot β) + 2 * K.x * K.r + K.realAux_2) ≤ Real.exp (z (top β))) →
      ∃ g : APF.Ultralimits.sgEquiv, saMvP (submAux_21 g Z) (eNNRealId (topBot_2 top bot c) Z) (K.π / 4)
/-- 要求距离的上界。 -/
def FamDistCond : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → sm16)
  (w : σ → 𝒜 → A.psIdl) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ) (i i' c c' : ℕ),
      K.S.GradedFam Z ((10 : ℕ) * K.π) →
  K.ssrMvP Z w a y e i c → K.ssrMvP Z w b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤
      K.Q ^ 59 → |dist y y' - valLtOne K.S a b| ≤ e + e' + 1 ∧
  |cPair y.negShift y'.negShift - sections K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
           e * valLtOne K.S b 0 + e' * (valLtOne K.S a 0 + 2 * e) + 1 ∧
  |radius y.negShift - valLtOne K.S a 0| ≤ e ∧ |y.mom1| ≤ e ∧ valLtOne K.S a a = 0
/-- 要求SgSm等条件同时成立。 -/
def PrimesLocCond : Prop := ∀ {X : Type} [MetricSpace X] [MulAction APF.Ultralimits.sgEquiv X] [IsIsometricSMul APF.Ultralimits.sgEquiv X] {σ : Type}
    [Fintype σ] (Z : σ → sm16)
  (pt : X), (∀ α, Loc (Z α)) → SgSm Z pt id 0 0 ∧
      (∀ φ p δ p' δ', SgSm Z pt φ p δ → p ≤ p' → δ ≤ δ' → SgSm Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', SgSm Z pt φ p δ → SgSm Z pt φ' p' δ' → SgSm Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (pt' : X), SgSm Z pt φ p δ → SgSm Z pt' φ p (δ + 2 * dist pt pt')
/-- 要求所需的y存在。 -/
def StdSubmCond : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.Std → ∀ {σ : Type} [Fintype σ]
    [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (Z : σ × K.C → sm16) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  LocMes Z (K.filterAux_4 z) 0 → (∀ α, K.CardAbs (IntMetricSpaceMulActionDepClass.int α) (z α)) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x,
      (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.SmSmH2 y ∧ K.ssrMvP Z (K.mvPIffEval σ) a y (K.tiA 60) 100 1 ∧ A.D y ≤ K.affHt z a + K.tiA 60 * K.lam * K.J
/-- 要求所需的C存在。 -/
def SubmSubgroupEquivCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → sm16)
  (w w' : σ → 𝒜 → A.psIdl) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (N : Fin K.k → ℤ)
  (g : Fin K.k → APF.Ultralimits.sgEquiv)
  (φ : Fin K.k → (𝒜 → ℤ) → 𝒜 → ℤ), (∀ l, Loc (Z l)) → α ≠ γ →
      SubMem (fun j => a (α, j)) (fun j => a (γ, j)) →
  Function.Injective N → (∀ v, |N v| ≤ K.k) → K.SmSmH2 y → K.ssrMvP Z w a y (K.tiA 60) 100 1 →
      (∀ P, MatrixCond_2 P w') →
  (∀ v, saMvP (submAux_21 (g v) Z) (eNNRealId (φ v) Z) K.π ∧
    TopBotCond (φ v) w (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.psIdl)) w')) →
  ∃ C : A.SaturatedFil K.k K.ρ₀ K.k N fun v => g v • y, ∑ v, A.D (g v • y) = K.k * A.D y ∧ ∀ s : A.psIdl,
      localHeight s ≤ 3 * K.J →
    (∀ v, s ≠ N v) → K.ssrMvP Z (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => s) w')
        ((K.k : ℝ≥0) • a) (C.fiber s)
      (K.k * (2 * K.tiA 60)) 99 2
/-- 要求SgSm。 -/
def StdLogCond : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (Z : σ × K.C → sm16) (z : σ → ℝ) (α γ : σ)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F), LocMes Z (K.filterAux_4 z) 0 → (∀ δ, K.realAux_2 ≤ z δ) → Fintype.card σ ≤
      K.Q ^ 15 → α ≠ γ →
  IntMetricSpaceMulActionDepClass.int α = IntMetricSpaceMulActionDepClass.int γ → z γ + 2 * K.realAux_2 ≤ z α → K.SmSmH2 y →
      K.ssrMvP Z (K.mvPIffEval σ) a y (K.tiA 60) 100 1 →
  SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → K.S.EvalGtNcard K.μ fun P => ∀ m : ℕ,
    m * Real.log (P.1 : ℕ) + z γ + K.realAux_2 ≤ z α → m * Real.log (P.1 : ℕ) ≤ K.J →
    SgSm (X := A.X P.1) Z ((A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • y)) (powNeZero (updateTop α γ (((P.1 : ℕ) : ℤ) ^ m)))
             (K.π / (K.Q : ℝ) ^ 20)
      (m * K.tiA 59)
/-- 要求所需的h存在。 -/
def SubmSubgroupEquivCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → sm16) (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), LocMes Z z 0 →
      K.ssrMvP Z w a y e i c → 2 * c ≤ K.Q ^ 60 →
  ∃ (h : APF.Ultralimits.sgEquiv) (Z' : 𝒜 → sm16), LocMes (Sum.elim Z Z') (Sum.elim z z) 0 ∧
    K.ssrMvP (Sum.elim Z Z') (inlInr_4 w w) (inlInr_5 a a) ((APF.RMA.box (y) (h • y))) (2 * e + 1) i (2 * c + 1) ∧
    valLtOne K.S (inlInr_5 a a) 0 = √2 * valLtOne K.S a 0
/-- 要求所需的U存在。 -/
def BlockCopies : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → sm16) (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (y : A.M.F), LocMes Z z 0 → (∀ α, K.realAux_2 ≤ z α) →
      Fintype.card 𝒜 ≤ K.Q ^ 15 * 2 ^ K.r →
  K.ssrMvP Z w a y (K.tiA 60) 100 1 → ∃ (U : ℕ → A.M.F) (h : ℕ → sgEquiv), U 0 = y ∧
      (∀ l, U (l + 1) = (APF.RMA.box (U l) (h l • U l))) ∧
    ∀ l ≤ K.j₀, K.SubmCond_8 (K.Q ^ 43) (U l) ∧ radius (U l).negShift ≤
        √2 ^ l * valLtOne K.S a 0 + 2 ^ l * (2 * K.tiA 60)
/-- 要求乘积的上界。 -/
def PrimesSubCond_2 : Prop := ∀ {A : SmMask} (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), PrimesSubgroupEquivPolyData A C → 1 ≤ R → k ≤ R → A.IsFinGenerated x → BinFm.IntStep x R →
      A.StepGen T → (A.natNeEval2 q).intE Λ = 0 →
  (A.natNeEval2 q).intE p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (radius x.negShift + δ) →
  Real.log (q : ℕ) * (A.natNeEval2 q).b x Λ + J * cPair x.negShift x.negShift - δ * J * radius x.negShift ≤
      Real.log (q : ℕ) * (A.natNeEval2 q).b x p →
  -A.logAux_2 q Λ ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))) ≤ X → A.logAux_2 q Λ x ≤ Y →
  k * A.poly2 q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * cPair (L2F.ofLatEl T).negShift x.negShift + (k : ℝ) ^ 2 / 2 + δ * (2 * radius x.negShift + k))
/-- 要求boundCondPrimesLog的上界。 -/
def PrimesSubgroupEquivCond : Prop := ∀ {A : SmMask} (C J c toFunFinsupp eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : APF.Ultralimits.sgEquiv)
  (x x' : A.M.F) (S K : A.M.Sub Unit), PrimesSubgroupEquivPolyData A C → A.StepGen S → A.StepGen K → (A.natNeEval2 q).intE p =
      0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → A.poly2 q p T ≤ J * cPair (L2F.ofLatEl T).negShift x.negShift + toFunFinsupp) →
  (∀ T, A.poly2 q Λ T + J * cPair (L2F.ofLatEl T).negShift x.negShift - eL ≤ A.poly2 q p T) →
      Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  A.B.boundCondPrimesLog q S K ≤ J * c * RLat.rel S K - A.poly2 q
      (g • Λ) S - A.poly2 q Λ K + 4 + 2 * toFunFinsupp + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M83752 -/
/- 结合小生成元与剩余几何提升，传递高度估计。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
open Arithmetic.E.UFRep (dep3 DepCond_2)
open Arithmetic.G (InrD mat2)
section
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ)
  (τ : ι → ℝ≥0)
/-- 汇集inlInjEqEq、hDepNeInr等数据。 -/
structure RangeInclusionDepDepData : Prop where
  ringHomMembership_2 : ∀ l, 1 ≤ rangeInc K τ l ∧ rangeInc K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ rangeInc K τ l ∧
      rangeInc K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2
  inlInjEqEq : ∀ β β' i i', i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 → zModGtSub K dep β i = zModGtSub K dep β' i' →
      β = β' ∧ i = i'
  hDepNeInr : ∀ β β' i, zModGtSub K dep β i ≠ .inr (β', true)
  hDepEqInl : ∀ x : DepMatrixCarrier K dep, zModGtSub K dep x.1 ((x.2 : ℕ) + 1) = .inl x
  hDepEqAdd : ∀ β i, i ≤ K.Q ^ 13 + 1 → logLeRk2 K dep (zModGtSub K dep β i) = K.realAux_5 + i * K.L
  hDepEq_2 : ∀ β i j, i ≤ rangeInc K τ (G.InrD.submatId β) → depAux_5 K dep τ (zModGtSub K dep β i, j) = dep3 (G.InrD.matDep β) i j
  hDepEqTop : ∀ β j, aevalEqCoeff K dep τ (algMap K dep τ (β, false), j) = dep3 (G.InrD.matDep β) (rangeInc K τ (G.InrD.submatId β)) j
  lamBound_6 : ∀ (β : InrD dep) i, SubMem (dep3 (n := n) (G.InrD.matDep β) (i + 1)) (dep3 (G.InrD.matDep β) i)
  kind : (∀ β i, IntMetricSpaceMulActionDepClass.int (zModGtSub K dep β i) = false) ∧ ∀ α, IntMetricSpaceMulActionDepClass.int (algMap K dep τ α) = IntMetricSpaceMulActionDepClass.int α
  injectiveAux_2 : Function.Injective (algMap K dep τ)
  hDepEq : ∀ ω, (∀ α j, depAux_19 K dep τ ω (algMap K dep τ α, j) = polyMvP K dep τ ω (α, j)) ∧
    ∀ x, x.1 ∉ Set.range (algMap K dep τ) → depAux_19 K dep τ ω x = 0
  card : Fintype.card (toLexA K dep) ≤ K.Q ^ 15 ∧ Fintype.card (DepMatrixCarrier K dep) ≤ K.Q ^ 15 ∧
      Fintype.card (mat2 dep) ≤ K.Q ^ 15
  size : ∀ x, K.CardAbs (IntMetricSpaceMulActionDepClass.int x) (logLeRk2 K dep x) ∧ K.realAux_2 ≤ logLeRk2 K dep x
  sum : ∑ x, (rangeInclusionDep K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧ ∑ x, (depAux_5 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
    ∀ ω, ∑ x, (polyMvP K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28
/-- 汇集hDepEqInl_2、hDepEq_4等数据。 -/
structure DepFinrankEqInlDepData : Prop where
  hDepEqFinrankEq : ∀ z v, dep11 K dep τ z v ∘ Prod.map (algMap K dep τ) id =
      matrixDep_3 K dep z (v ∘ Prod.map (algMap K dep τ) id)
  hDepEqInl_2 : ∀ y v x c, depAux_21 K dep y v (.inl x, c) = v (.inl x, c)
  hDepEq_4 : ∀ u y v, powNeZero (depAux_8 K dep τ u) (depAux_21 K dep y v) ∘ Prod.map (algMap K dep τ) id =
    matrixDep_3 K dep (fun l I => y l I * u ^ rangeInc K τ l)
            (powNeZero (depAux_8 K dep τ u) v ∘ Prod.map (algMap K dep τ) id)
  hDepEq_3 : ∀ u β, ∃ f : (DepMatrixCarrier K dep → ℤ) → ℤ, ∀ v, depAux_8 K dep τ u v (algMap K dep τ (β, false)) =
    f (v ∘ Sum.inl) + u ^ rangeInc K τ (G.InrD.submatId β) * v (.inr (β, false))
/-- 汇集topE、all等数据。 -/
structure DepLamAllDepData : Prop where
  topE : valLtOne K.S (aevalEqCoeff K dep τ) (depAux_5 K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  all : K.L * valLtOne K.S (aevalEqCoeff K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2
  hDepLeLam : ∀ ω, valLtOne K.S (polyMvP K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam
  realAux_19 : ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) →
    valLtOne K.S (polyMvP K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.InrD.submatId β)) ≤
        7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  depAux_13 : ∀ (N : ℕ) (s t : InrD dep → ℝ≥0), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    valLtOne K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧ ∑ x,
        (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q
end
/-- 要求dep。 -/
def DepCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → RangeInclusionDepDepData K dep τ
/-- 要求dep。 -/
def DepCond_4 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → DepFinrankEqInlDepData K dep τ
/-- 要求DepLamAllDepData。 -/
def DepCond_5 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → DepLamAllDepData K dep τ
/-- 要求所需的a存在。 -/
def DepCond_8 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (N : ℕ) (s t : InrD dep → ℝ≥0) (ℓ : ℝ), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ → ∃ a : toLexA K dep × Fin n → ℝ≥0,
    (∀ α j, a (algMap K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧
        (∀ x, x.1 ∉ Set.range (algMap K dep τ) → a x = 0) ∧
    valLtOne K.S a 0 ≤ N * (K.Q * K.lam) ∧ N *
        (K.affHt (logLeRk2 K dep ∘ algMap K dep τ) (G.wt dep s t) - 2 * K.tiA 10 * K.lam * K.J) ≤
      ℓ * sections K.S (fun x => (a x : ℝ)) fun x => (aevalEqCoeff K dep τ x : ℝ)
/-- 要求Nonempty。 -/
def DepStdCond_4 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → DepTauDep K dep τ → Nonempty (DepSmDep K dep τ)
/-- 要求秩恒等式。 -/
def NormFinrankDepCond {A : SmMask} {n : ℕ} (K : RealDep A n) (q : Nat.Primes) (M : A.psIdl) : Prop :=
  ∀ (u : A.psIdl) (G : ℕ), u ∣ M → normFinrank (u ^ G) = G * normFinrank u ∧ G * (normFinrank u - K.S.memOfValuationLeOne) ≤
      normFinrankPadicValInt q (u ^ G)
/-- 要求所需的q存在。 -/
def DepStdCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (rkBd7 : List (ι → ℝ≥0)) (M : A.psIdl), rkBd7.length ≤
      K.Q → M ≠ 0 →
  normFinrank M ≤ K.Q * K.J → ∃ (q : Nat.Primes) (m : ℕ), ValH R q m ∧ NormFinrankDepCond K q M ∧ ∀ ω ∈ rkBd7,
      R.ScalarColumnImageDepCond q ω
/-- 要求SgSm。 -/
def DepPrimesCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (q : Nat.Primes) (Z : toLexA K dep × K.C → sm16) (pt : A.X q) (u : ℤ)
      (p δ : ℝ),
  (∀ α, Loc (Z α)) → 0 ≤ p → 0 ≤ δ → (∀ (β : InrD dep) (i : ℕ), i + 1 ≤ rangeInc K τ (G.InrD.submatId β) →
    SgSm Z pt (powNeZero (updateTop (zModGtSub K dep β (i + 1)) (zModGtSub K dep β i) u)) p δ) →
  SgSm Z pt (powNeZero (depAux_8 K dep τ u)) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ)
/-- 要求R.DepLamCond等条件同时成立。 -/
def DepPrimesCond_4 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → R.DepLamCond q m ∧
  (∀ g : APF.Ultralimits.sgEquiv, saMvP (submAux_21 g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π →
    dist (g • R.mvPEqEval q m) (R.mvPEqEval q m) ≤ m * (3 * K.tiA 60)) ∧
  LogDistCond K q (R.mvPEqEval q m)
/-- 要求K.S.LeadInlCarrier。 -/
def DepPrimesCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) (g : APF.Ultralimits.sgEquiv),
  saMvP (submAux_21 g R.Z) (eNNRealId (powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m))) R.Z) (K.π / 4) →
          K.S.LeadInlCarrier R.I R.F g (10 * K.π) 1
/-- 要求对数的上界。 -/
def ExplicitInequalitiesCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m →
      ∀ (T : A.M.F) (ε : ℝ), 0 ≤ ε →
  (∀ l < K.j₀, dist T (R.h l • T) ≤ ε) →
  Real.log (q : ℕ) * (A.natNeEval2 q).b T (R.mvPEqEval q m) ≤
      K.tiA 11 * K.J * radius T.negShift + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε
/-- 要求R.I。 -/
def DepPrimesCond_5 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m →
  K.S.SubgroupEquivBoxPminData R.I (fun y => -A.logAux_2 q (R.mvPEqEval q m) y) (fun l : Fin K.j₀ => R.h l) (K.tiA 11 * K.J)
    ((K.Q : ℝ) ^ 10 * K.lam * K.J) (K.tiA 60 * K.J) (K.J / (K.Q : ℝ) ^ 60)
/-- 要求LamMatrixCond_2。 -/
def DepPrimesCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m →
      LamMatrixCond_2 K q (R.mvPEqEval q m) R.F
/-- 要求DepMatrixCond_5。 -/
def DepPrimesCond_7 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m →
      DepMatrixCond_5 K q (R.mvPEqEval q m) R.F (logLeRk2 K dep ∘ algMap K dep τ)
/-- 要求SubgroupEquivLogCond。 -/
def DepPrimesCond_9 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m →
      SubgroupEquivLogCond K q (fun l => m * rangeInc K τ l) (R.mvPEqEval q m) R.F
/-- 要求MatrixDepCond。 -/
def DepPrimesCond_6 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → ∀ ω : ι → ℝ≥0,
      (∀ l, ω l = τ l ∨ ω l = 0) → R.ScalarColumnImageDepCond q ω →
  MatrixDepCond K q (R.mvPEqEval q m) R.F ω (R.sub19 q m ω)
/-- 要求对数的上界。 -/
def DepPrimesCond_8 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m →
      ∀ (ω : ι → ℝ≥0) (z : ι → K.C → ℤ) (g : APF.Ultralimits.sgEquiv), (∀ l, ω l ≠ τ l → z l = 0) →
  saMvP (submAux_21 g R.Z) (eNNRealId (dep11 K dep τ z) R.Z) K.π →
          Real.log (q : ℕ) * dist (g • R.sub19 q m ω) (R.sub19 q m ω) ≤ K.tiA 10 * K.J
/-- 要求K.J等条件同时成立。 -/
def DepPrimesCond_10 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m →
      (∀ l, τ l * K.J ≤ (m * rangeInc K τ l : ℕ) * Real.log (q : ℕ) ∧
    (m * rangeInc K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧ ∃ mv : (ι → K.C → ℤ) → APF.Ultralimits.sgEquiv, mv 0 = 1 ∧
  ∀ z, ExpLogCond K q (fun l => m * rangeInc K τ l) 2 z →
    saMvP (submAux_21 (mv z) R.Z) (eNNRealId (dep11 K dep τ z) R.Z) K.π ∧
            saMvP (submAux_21 (mv z) R.F) (eNNRealId (matrixDep_3 K dep z) R.F) K.π
/-- 要求所需的a存在。 -/
def DepStdCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → DepTauDep K dep τ → ∀ (rkBd7 : List (ι → ℝ≥0)) (M : A.psIdl), rkBd7.length ≤ K.Q → M ≠ 0 →
  normFinrank M ≤ K.Q * K.J →
  ∃ a : DepPrimesMatrixDepData K dep τ, NormFinrankDepCond K a.q M ∧ ∀ ω ∈ rkBd7, (∀ l, ω l = τ l ∨ ω l = 0) → a.IntegralEqLogCond_2 ω
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M19092 -/
/- 结合小生成元与剩余几何提升，传递高度估计。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
open Arithmetic.E.UFRep (dep3 DepCond_2)
open Arithmetic.G (InrD mat2)
/-- 汇集int等数据。 -/
class IntMetricSpaceMulActionDepClass (σ : Type) where
  int : σ → Bool
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
/-- 给出mat2的实例。 -/
instance {dep : ι → ℕ} : IntMetricSpaceMulActionDepClass (mat2 dep) := ⟨Prod.snd⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end

/- P.M47110 -/
/- 结合小生成元与剩余几何提升，传递高度估计。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
/-- 取对数定义logFinrank_5。 -/
def logFinrank_5 (F : Type) [Field F] [NumberField F] : ℝ :=
  100 * (1 + Real.log (Module.finrank ℚ F)) ^ 2
/-- 由C.E.rHBd构造arFm2。 -/
def arFm2 {A : SmMask} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFil k R H N z)
    (s : A.psIdl) (Q : ℕ) : A.M.F :=
  C.E.rHBd ((s : A.F), (Q : A.F))
/-- 汇集fin、mvP4等数据。 -/
structure FinSupportMonomialMvPolyData (A : SmMask) (c : ℝ) : Prop where
  fin : ∀ {k R H N z} (C : A.SaturatedFil k R H N z) (s : A.psIdl) (Q : ℕ), (∀ v, s ≠ N v * Q) → 0 < Q →
    A.IsFinGenerated (arFm2 C s Q) ∧ BinFm.IntStep (arFm2 C s Q) (k * R)
  mvP4 : ∀ {k R H N z} (C : A.SaturatedFil k R H N z) (q : Nat.Primes) (m R' : ℕ) (s : A.psIdl) (y : A.M.F),
      A.IsFinGenerated y → BinFm.IntStep y R' →
    H < (q : ℕ) → (∀ v, N v ≠ 0) → IsCoprime s (((q : ℕ) : A.psIdl) ^ m) → 2 * house (s : A.F) ≤
        ((q : ℕ) : ℝ) ^ m →
    A.logAux_2 q ((A.natNeEval2 q).isUnitIffEval y) (arFm2 C s (q ^ m)) ≤ ∑ v, A.logAux_2 q ((A.natNeEval2 q).isUnitIffEval y) (z v) +
      m * Real.log (q : ℕ) * (radius (arFm2 C s (q ^ m)).negShift *
          (∑ v, radius (z v).negShift - radius (arFm2 C s (q ^ m)).negShift)) +
      (k + 1) * log7 c k R H + (k * R : ℝ) ^ 2 * logFinrank_5 A.F
  red : ∀ {k R H N z} (C : A.SaturatedFil k R H N z), ∃ (f : A.prodMes → ℝ) (g : Nat.Primes → ℝ), A.BelowA f g ∧
    PrimePadicValNatCond g (2 * (k * R) * (∑ v, A.D (z v) + logAux_6 c k R H)) ∧
        ∀ (P : A.prodMes) (s : A.psIdl) (Q : ℕ) (σ : WittField P.1),
      2 * H < (P.1 : ℕ) → IsUnit (Q : WittField P.1) → Q * σ = P.2 s →
          (∀ v, IsUnit (σ - (N v : WittField P.1))) →
      dist (A.reduceFil P (arFm2 C s Q))
        (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v)) (onePointSubfield_2 σ)) ^ 2 ≤
                 4 * (k * R) * f P
/-- 要求所需的B存在。 -/
def NumberFieldCond_14 : Prop := ∀ (A₀ : AGG) (d₀ : ArakDeg A₀) (F : Type) [Field F] [NumberField F],
    PrimesMatrixCond A₀ →
  ∃ (B : NumberFieldPrimesPlaceDegData A₀ F) (dg : NumberFieldDegSubDegData d₀ B), FinSupportMonomialMvPolyData ⟨F, A₀, d₀, B, dg⟩ 2000
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M55115 -/
/- 结合小生成元与剩余几何提升，传递高度估计。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA NumberField modularCard BddDegA
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId)
/-- 按条件分段定义cardIffValuationEq。 -/
def BddDegA.cardIffValuationEq {σ : Type} {n : ℕ} (o : σ → ℕ) (q : σ × Fin n) : ℝ≥0 :=
  if (q.2 : ℕ) + 1 = o q.1 then 1 else 0
namespace LiftData
variable {A : SmMask} {n : ℕ} (L : LiftData A n)
/-- 汇集lam、low等数据。 -/
structure FieldEqSubmatrixCond : Prop where
  arithAllDegreesFormLe : 100 ≤ L.U ∧ 0 < n ∧ 10 * n ≤ L.U
  lam : (L.U : ℝ) ^ 30 ≤ L.S.lam ∧ (L.S.lam : ℝ) ^ 2 / 3 ≤ L.S.κ ∧ L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2
  low : L.U ^ 15 * L.ρ ≤ L.S.ratFuncSubmodule ∧ (L.U : ℝ) ^ 16 * L.top ≤ L.S.TrdegOverCondition ∧ L.S.algIndepEqZero ≤ 1 ∧
      2 * L.U ^ 13 < L.S.pmin
  powLeAdd : (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) ≤ L.J
  lamBinEntropy_2 : (L.U : ℝ) ^ 15 * L.S.lamBinEntropy_2 ≤ L.μ₁ ∧ 40 * L.S.ratFuncSubmodule * ((L.U : ℝ) ^ 14 * L.top) / L.S.η ≤ L.μ₁ ∧
    (L.U : ℝ) ^ 15 * L.J ^ 2 ≤ L.μ₁ ∧ (L.U : ℝ) ^ 2 * L.μ₁ < L.S.card
  arithmeticOrder : 0 < L.π ∧ L.π ≤ 1 / 1000 ∧ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π ∧ 0 ≤
      L.S.memOfValuationLeOne ∧ 1 ≤ L.N ∧
    ∀ p, 0 ≤ p → p ≤ 300 * L.π → L.U * L.N * L.S.binBd p ≤ L.ε / 10
  size : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J ∧ logFinrank_2 A.F ≤ L.J ∧ 1 ≤ L.H ∧ L.U ≤ L.x
  elimA3 : FinSupportMonomialMvPolyData A L.S.c₀ ∧ logFinrank_5 A.F ≤ L.H ∧ (L.U : ℝ) ^ 50 * L.top ≤ L.S.TrdegOverCondition ∧ L.S.η ≤ 1
  aux : ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x) ∧
      A.dim * L.μ₁ < 𝒬.card
/-- 用幂运算定义logA。 -/
def logA : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / L.U
variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
/-- 要求L.Lift。 -/
def CosDist (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop :=
  L.Lift z w (cardIffValuationEq o) (L.S.κ * D + c * L.logA) c
/-- 汇集card、order等数据。 -/
structure ParTest (z : 𝒜 → ℝ) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 + 1 ≤ L.N
  exists_ne_zero_ne_one : ∀ α, L.x ≤ z α
  order : ∀ α, o α ≤ n
  sum : ∑ α, o α + n ≤ L.U
  ht : 4 * |D| ≤ L.U * L.J
  logLeRk : c + 10 ≤ L.U
/-- 要求所需的φ存在。 -/
def NullH {B : Type} [Fintype B] (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (top bot : B → σ) (Y : ℝ)
    (g : ℤ → sgEquiv) : Prop :=
  ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, saMvP (submAux_21 (g N) Z) (eNNRealId φ Z) L.π ∧
      TopBotCond φ w (matrixAux_31 top bot (fun _ => N) w)
/-- 要求所需的g存在。 -/
def MatAlg {B : Type} [Fintype B] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (top bot : B → σ) (Y : ℝ) : Prop :=
  ∀ Z, LocMes Z z 0 → ∃ g, L.NullH Z w top bot Y g
/-- 要求L.CosDist。 -/
def BoundedDegreeCond_8 (z : ℝ) (c : ℕ) : Prop := ∀ j ≤ n,
    L.CosDist (fun _ : Unit => z) (fun _ _ : Unit => 1) (fun _ => j) (j * z) c
end LiftData
namespace BddDegA
/-- 要求Function.Injective等条件同时成立。 -/
def InjectiveElimCond {σ B : Type} (top bot : B → σ) (o : σ → ℕ) : Prop :=
  Function.Injective (Sum.elim top bot) ∧ ∀ β, o (bot β) = o (top β) - 1
/-- 逐点定义univFilter_9。 -/
def univFilter_9 {σ B : Type} [Fintype B] (top : B → σ) (o : σ → ℕ) : ℕ :=
  (Finset.univ.filter fun β => o (top β) ≠ 0).card
/-- 逐点定义submEqCard。 -/
def submEqCard {R 𝒜 σ : Type} [Mul R] (u : σ → R) (w : σ → 𝒜 → R) : σ → 𝒜 → R :=
  fun α l => u α * w α l
/-- 由I.card构造smE。 -/
def smE {r : ℕ} (z ℓ : ℝ) (I : Finset (Fin r)) : ℝ := z - ℓ * I.card
/-- 汇集r、card等数据。 -/
structure ValuationEqElimCond (F : Type) [Field F] [NumberField F] where
  r : ℕ
  card : 2 ^ r ≤ 4 * Module.finrank ℚ F
  mon : Finset (Fin r) → 𝓞 F
  one : mon ∅ = 1
  le : ∀ I, localHeight (mon I) ≤ logFinrank_2 F
  hCEq : ∀ x : 𝓞 F, ∃ c : Finset (Fin r) → ℤ, x = ∑ I, (c I : 𝓞 F) * mon I ∧ (x = 0 → c = 0) ∧
    ∀ I, |(c I : ℝ)| ≤ Real.exp (logFinrank_2 F + localHeight x)
/-- 要求Nonempty。 -/
def NumberFieldCond_7 : Prop := ∀ (F : Type) [Field F] [NumberField F], Nonempty (ValuationEqElimCond F)
/-- 要求所需的y'存在。 -/
def SubmSubgroupEquivCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] (Z : 𝒜 → sm16) (Z' : 𝒜' → sm16) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w : σ → 𝒜 → A.psIdl)
      (w' : σ → 𝒜' → A.psIdl)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F) (g : APF.Ultralimits.sgEquiv) (k : ℝ≥0) (D e m : ℝ), 0 < k → A.IsFinGenerated y →
      A.D y ≤ k * D →
  L.S.SmBd Z w (k • a) y (k * e) (90 * L.π) m → L.S.GradedFam Z L.π → (∀ α, Loc (Z α)) →
      saMvP (submAux_21 g (eNNRealId φ Z)) Z' L.π →
  TopBotCond φ w' w → Fintype.card 𝒜' ≤ L.N → ∑ q, (a q : ℝ) ≤ L.U →
  ∃ y', A.FamInter L.ρ D y' ∧ L.S.SmBd Z' w' a y' (e + L.ε / 2) (100 * L.π) m
/-- 要求L.x等条件同时成立。 -/
def BaseLiftCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    (∀ z, L.x ≤ z → L.Base z → ∀ j, L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1)
    (Pi.single ((), j) 1) 0 1) ∧ ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
        [DecidableEq σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl),
  ((∀ P, MatrixCond_2 P w) → L.Lift z w 0 0 0) ∧ ∀ (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ),
      L.Lift z w a D c →
    (∀ D' c', D + c * L.h ≤ D' + (c' : ℕ) * L.h → c ≤ c' → L.Lift z w a D' c') ∧
    (∀ {τ : Type} [Fintype τ] (f : τ → σ), Function.Injective f →
        (∀ q, q.1 ∉ Set.range f → a q = 0) →
      L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c) ∧
    ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜') (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.psIdl),
        Function.Injective f →
      z' ∘ f = z → (∀ α v, natDeg w' α v = natDeg w α (v ∘ f)) → L.Lift z' w' a D c
/-- 要求L.Lift。 -/
def BddDeg : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.psIdl)
      (w' : σ' → 𝒜' → A.psIdl) a a'
  (D D' : ℝ) (c c' : ℕ), 0 ≤ D → 0 ≤ D' →
      L.SrLam (Sum.elim z z') (inlInr_5 a a') (D + D') (c + c') → L.Lift z w a D c →
  L.Lift z' w' a' D' c' → L.Lift (Sum.elim z z') (inlInr_4 w w') (inlInr_5 a a') (D + D')
      (c + c' + 1)
/-- 要求L.Lift。 -/
def ElimLogCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z' : 𝒜 → ℝ) (w : 𝒜 → A.psIdl) (j : Fin n)
  (u : ℕ) (D : ℝ) (c : ℕ), L.SrLam (Sum.elim z z') (arithAllDegreesForm_4 j) D c →
      (∀ α, z' α + 2 * L.x ≤ z α) → 0 < u →
  Real.log u ≤ L.J → L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0))
      (arithAllDegreesForm_4 j) D c →
  L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => u * w l))
      (arithAllDegreesForm_4 j)
    (D + L.κ₁ * Real.log u) (c + 1)
/-- 要求L.Lift。 -/
def CardCond_9 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {σ' : Type} [Fintype σ']
  [DecidableEq σ'] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜 → A.psIdl) (a : (σ ⊕ σ') × Fin n → ℝ≥0)
      (k : σ' → 𝒜 → ℤ)
  (D : ℝ) (c : ℕ), L.SrLam z a D c → Fintype.card σ' ≤ L.U → (∀ α β, natDeg w α (k β) = 0) →
  (Matrix.of fun β β' => natDeg w' β (k β')).det ≠ 0 →
      normFinrank (Matrix.of fun β β' => natDeg w' β (k β')).det ≤ L.J ^ 2 →
  (∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) → L.Lift z (Sum.elim w w') a D c →
  L.Lift z w (fun q => a (.inl q.1, q.2)) D (c + 1)
/-- 要求L.Lift。 -/
def ElimLogCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z₁ : 𝒜 → ℝ) (w : 𝒜 → A.psIdl)
  (a : Unit × Fin n → ℝ≥0) (u : ℕ) (D : ℝ) (c : ℕ),
      L.SrLam (Sum.elim z₁ fun α => z α - Real.log u) a D c → 0 < u →
  (∀ α, Real.log u + L.x ≤ z₁ α ∧ z₁ α + L.x ≤ z α) →
  L.Lift (Sum.elim z₁ fun α => z α - Real.log u) (fun _ => Sum.elim w fun l => u * w l) a D c →
  L.Lift z (fun _ => w) a D (c + 1)
/-- 汇集gram、evalEqMap等数据。 -/
structure TopBotFinrankBoundBotData {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.prodMes) {𝒜 σ B : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.psIdl) (E : FilterPrimesPrimes A n P 𝒜) (top bot : B → σ) (o : σ → ℕ)
    (z : A.psIdl → (A.rkBd P).M.F) : Prop where
  gram : ∀ s, IsUnit (P.2 s) → cPair (z s) (z 0) = valLtOne S (cardIffValuationEq o) 0 ^ 2 - univFilter_9 top o * S.κ
  evalEqMap : ∀ (k Q : ℕ) (N : Fin k → ℤ) (u : Fin k → (A.rkBd P).M.F) (s : A.psIdl) (t : WittField P.1),
      IsUnit (Q : WittField P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) →
        (∀ v, IsUnit (t - (N v : WittField P.1))) →
    ∑ v, valLtOne S (cardIffValuationEq o) 0 * (valLtOne S (cardIffValuationEq o) 0 - dist (u v) (z (N v * Q))) - univFilter_9 top
        o * S.κ ≤
      cPair (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 t)) (z s)
  fibre : ∀ (k Q : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : A.psIdl) (t : WittField P.1),
      IsUnit (Q : WittField P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) →
        (∀ v, IsUnit (t - (N v : WittField P.1))) → c 0 = 1 →
    c 1 = 1 → (∀ v, c v ≤ 1) → dist (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1))
        (fun v => c v • z (N v * Q)) (onePointSubfield_2 t))
      ((∑ v, c v) • z s) ≤ √(2 * (univFilter_9 top o * S.κ))
/-- 要求top。 -/
def TopBotCond_4 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.prodMes) {𝒜 σ B : Type} [Fintype 𝒜]
    [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.psIdl) (E : FilterPrimesPrimes A n P 𝒜) (top bot : B → σ)
      (o : σ → ℕ), P ∈ S.W →
  MatrixCond_2 P w → LocU (fun ω α => E α ω) → InjectiveElimCond top bot o → (∀ α, o α ≤ n) →
  TopBotFinrankBoundBotData S P w E top bot o fun t => S.mvPEqEval (matrixAux_31 top bot (fun _ => t) w) (cardIffValuationEq o) P E
/-- 要求幂恒等式。 -/
def RankInjOnCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (o : σ → ℕ),
  (∀ α, o α ≤ n) → valLtOne S (cardIffValuationEq o) 0 ^ 2 = (∑ α, o α : ℕ) * S.κ ∧ ∑ q, (cardIffValuationEq (n := n) o q : ℝ) ≤
      (∑ α, o α : ℕ) ∧
  (∀ α l, subMemL (fun j : Fin n => cardIffValuationEq o (α, j)) l = if l < o α then 1 else 0) ∧
  (∀ o' : σ → ℕ, (∀ α, o' α ≤ n) → sections S (fun q => cardIffValuationEq o q) (fun q => cardIffValuationEq o' q) =
      (∑ α, min (o α) (o' α) : ℕ) * S.κ) ∧
  ∀ {B : Type} [Fintype B] (top bot : B → σ), InjectiveElimCond top bot o →
    (∀ β, SubMem (fun j : Fin n => cardIffValuationEq o (top β, j)) fun j => cardIffValuationEq o (bot β, j)) ∧
    ∑ β, (eNNRealLeMetric n S.κ (fun j => cardIffValuationEq o (top β, j)) - eNNRealLeMetric n S.κ fun j => cardIffValuationEq o (bot β, j)) =
        univFilter_9 top o * S.κ
/-- 要求MatrixCond_2等条件同时成立。 -/
def MatrixMatrixCondCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.prodMes) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (w : σ → 𝒜 → A.psIdl) (E : FilterPrimesPrimes A n P 𝒜) (o : σ → ℕ) (g : Matrix σ σ A.psIdl), P ∈ S.W →
      MatrixCond_2 P w →
  LocU (fun ω α => E α ω) → (∀ α, o α ≤ n) → IsUnit (P.2 g.det) → (∀ α β, g α β ≠ 0 → o α ≤ o β) →
  MatrixCond_2 P (g * Matrix.of w) ∧ S.mvPEqEval (g * Matrix.of w) (cardIffValuationEq o) P E = S.mvPEqEval w (cardIffValuationEq o) P E
/-- 要求A.psIdl等条件同时成立。 -/
def SubmIsUnitCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.prodMes) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (y : A.M.F) (e p : ℝ), P ∈ S.W →
      (∀ α, o α ≤ n) →
  (∀ u : σ → A.psIdl, (∀ α, IsUnit (P.2 (u α))) →
    (S.MatrixCondZModCond P Z (submEqCard u w) (cardIffValuationEq o) y e p ↔ S.MatrixCondZModCond P Z w (cardIffValuationEq o) y e p)) ∧
  ∀ (α γ : σ) (N v M : ℤ), α ≠ γ → o γ ≤ o α → N * v = M → IsUnit (M : WittField P.1) →
    S.MatrixCondZModCond P Z (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => N) w) (cardIffValuationEq o) y e p →
    S.MatrixCondZModCond P Z (matrixAux_31 (fun _ : Unit => γ) (fun _ => α) (fun _ => v)
        (submEqCard (Function.update 1 γ M) w))
      (cardIffValuationEq (o ∘ Equiv.swap α γ)) y e p
/-- 要求L.MatAlg。 -/
def TopBotCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' B : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] [Fintype B] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ)
      (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜' → A.psIdl)
  (top : B → σ) (bot : B → σ') (Y : ℝ), Fintype.card 𝒜 + Fintype.card 𝒜' ≤ L.N →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∀ b, ∃ F : 𝒜 → ℤ,
      (∀ l, |(F l : ℝ)| * Real.exp (z' b + 2 * L.x) ≤ Real.exp (z l)) ∧
    ∀ α, natDeg w α F = ∑ β, if top β = α then N * w' (bot β) b else 0) →
  L.MatAlg (Sum.elim z z') (inlInr_4 w w') (Sum.inl ∘ top) (Sum.inr ∘ bot) Y
/-- 要求所需的C存在。 -/
def SubmTopCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (top bot : B → σ) (y : A.M.F)
  (g : Fin (L.U ^ 13) → APF.Ultralimits.sgEquiv) (c : ℕ)
  (m : ℝ), (∀ α, o α ≤ n) → ∑ α, o α ≤ L.U → InjectiveElimCond top bot o → A.FamInter L.ρ L.top y →
      L.S.EvalGtNcard m (fun P => MatrixCond_2 P w ∧
    ∀ v : Fin (L.U ^ 13), L.S.MatrixCondZModCond P Z (matrixAux_31 top bot (fun _ => (-((v : ℕ) + 1) : ℤ)) w)
        (cardIffValuationEq o) (g v • y) (c * L.ε)
      (95 * L.π)) →
  ∃ C : A.SaturatedFil (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g v • y, ∀ s : A.psIdl,
      localHeight s ≤ 2 * L.J →
    (∀ v : ℕ, v < L.U ^ 13 → s ≠ (-(v + 1) : ℤ)) →
        A.FamInter (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.fiber s) ∧
      L.S.SmBd Z (matrixAux_31 top bot (fun _ => s) w) (((L.U ^ 13 : ℕ) : ℝ≥0) • cardIffValuationEq o) (C.fiber s)
        ((L.U : ℝ) ^ 13 * (c * L.ε + L.ε / 2)) (95 * L.π) (m + L.μ₁ / 2)
/-- 要求所需的q存在。 -/
def SubmTopCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B ι : Type} [Fintype B]
  [Fintype ι] (Z : 𝒜 → sm16) (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (top bot : B → σ)
      (y y' : A.M.F) (g : ℤ → APF.Ultralimits.sgEquiv)
  (t : ι → ℤ) (s : A.psIdl) (Y : ℝ) (c : ℕ), LocMes Z z 0 → L.ParTest z o 0 0 → c ≤ L.U → InjectiveElimCond top bot o →
  A.FamInter L.ρ L.top y →
  L.S.SmBd Z w (cardIffValuationEq o) y (c * L.ε) (100 * L.π) (c * L.μ₁) → L.NullH Z w top bot Y g → Y ≤
      2 * L.J →
  Fintype.card ι ≤ L.U ^ 13 → (∀ i, t i ∣ ((L.U ^ 13).factorial : ℤ) ∧ |(t i : ℝ)| *
      (L.U : ℝ) ^ 13 ≤ Real.exp Y) →
  A.FamInter L.ρ ((L.U : ℝ) ^ 32 * L.top) y' → radius y'.negShift ≤ L.U * L.S.lam → s ≠ 0 → localHeight s ≤ 2 * L.J →
  ∃ q : Nat.Primes, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x ∧ IsCoprime s ((q : ℕ) : A.psIdl) ∧
      ∀ m : ℕ, 0 < m →
    (A.natNeEval2 q).b y' ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤
        m * (cPair y.negShift y'.negShift + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3) ∧
    ∀ i, |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y →
      dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤
          m * (5 * (L.U * L.ε))
/-- 要求A.D的上界。 -/
def PrimesSubgroupEquivCond_2 : Prop := ∀ {A : SmMask} (q : Nat.Primes) {ι : Type} [Fintype ι] (y y' h : A.M.F)
    (u : ι → A.M.F) (g : ι → APF.Ultralimits.sgEquiv)
  (c : ι → ℝ≥0) (m : ℕ) (G r δ a b : ℝ), A.logAux_2 q ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) h ≤
    ∑ i, A.logAux_2 q ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) (u i) + G → radius y.negShift = r →
        (∀ i, dist (u i) (c i • g i • y) ≤ a) →
  (∀ i, dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • g i • y)) ≤ m * δ) →
  dist h ((∑ i, c i) • y') ≤ (∑ i, c i : ℝ≥0) * δ →
      (A.natNeEval2 q).b y' ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * b →
  A.D h ≤ ∑ i, A.D (u i) + G + m * Real.log (q : ℕ) *
      ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r)
/-- 要求L.CosDist。 -/
def TopBotCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (top bot : B → σ) (s : A.psIdl) (Y D : ℝ) (c : ℕ),
      L.ParTest z o D c → InjectiveElimCond top bot o →
  L.MatAlg z w top bot Y → localHeight s + 2 * L.x ≤ Y → Y ≤ 2 * L.J → (∀ v : ℤ, |v| ≤ L.U ^ 13 → s ≠ v) →
      L.CosDist z w o D c →
  L.CosDist z (matrixAux_31 top bot (fun _ => s) w) o D (c + 1)
/-- 要求L.CosDist。 -/
def BoundedDegreeCond_5 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (α γ : σ) (Y D : ℝ) (c : ℕ), L.ParTest z o D (c - 5) →
      o γ + 1 = o α →
  L.MatAlg z w (fun _ : Unit => α) (fun _ => γ) Y → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J →
      L.CosDist z w o D c →
  L.CosDist z w (o ∘ Equiv.swap α γ) (D - Y) (c + 1)
/-- 要求MatrixCond_2等条件同时成立。 -/
def MatrixCondCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (D : ℝ) (c : ℕ), ((∀ P, MatrixCond_2 P w) → L.CosDist z w 0 0 0) ∧
      (L.CosDist z w o D c →
    (∀ D' c', D ≤ D' → c ≤ c' → L.CosDist z w o D' c') ∧
        L.CosDist z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) ∧
    (∀ g : Matrix σ σ A.psIdl, (∀ α, o α ≤ n) → g.det ≠ 0 → normFinrank g.det ≤ L.J →
        (∀ α β, g α β ≠ 0 → o α ≤ o β) →
      (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N → L.CosDist z (g * Matrix.of w) o D (c + 1)) ∧
    (∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ), Function.Injective f →
        (∀ α, α ∉ Set.range f → o α = 0) →
      L.CosDist z (w ∘ f) (o ∘ f) D c) ∧
    (∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜) (w' : σ → 𝒜' → A.psIdl),
        Function.Injective f →
      (∀ α v, natDeg w α v = natDeg w' α (v ∘ f)) → (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N →
          (∀ α, o α ≤ n) →
      ∑ α, o α ≤ L.U → L.CosDist (z ∘ f) w' o D (c + 1)) ∧
    ∀ {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z' : 𝒜' → ℝ)
        (w' : σ' → 𝒜' → A.psIdl) o' D' c',
      L.SrLam (Sum.elim z z') (cardIffValuationEq (Sum.elim o o')) (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.logA)
          (c + c') →
      L.CosDist z' w' o' D' c' → L.CosDist (Sum.elim z z') (inlInr_4 w w') (Sum.elim o o') (D + D')
          (c + c' + 2))
/-- 要求L.CosDist。 -/
def BaseCardCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → L.Base (3 * L.x) →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (α : σ) (δ : A.psIdl) (Y D : ℝ) (c : ℕ), L.ParTest z o D c →
      Fintype.card 𝒜 + 2 ≤ L.N →
  ∑ β, o β + 2 * n ≤ L.U → o α ≠ 0 → δ ≠ 0 → localHeight δ ≤ L.J → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ F : 𝒜 → ℤ,
      (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (z l)) ∧
    ∀ β, natDeg w β F = if α = β then N * δ else 0) →
  L.CosDist z w o D c → L.CosDist z w (Function.update o α (o α - 1)) (D - Y) (c + 7)
/-- 要求L.Lift。 -/
def LiftSingleCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ (z : ℝ) (j : Fin n) (c c' : ℕ), 2 ≤ L.N → 10 * L.x ≤ z → z ≤ 2 * L.J →
  c + c' + 5 ≤ L.U → L.Lift (fun _ : Unit => z / 2 + 3 * L.x) (fun _ _ : Unit => 1)
      (Pi.single ((), j) 1)
    (((j : ℕ) + 1) * L.κ₁ * (z / 2 + 3 * L.x)) c →
  (∀ i : Fin n, (i : ℕ) + 1 = j → L.Lift (fun _ : Unit => z - Real.log (LiftData.finInf z))
      (fun _ _ : Unit => 1)
    (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (LiftData.finInf z))) c') →
  L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) (((j : ℕ) + 1) * L.κ₁ * z)
      (c + c' + 5)
/-- 要求BoundedDegreeCond_8。 -/
def CardMembershipBaseCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ (p : ℕ) (z : ℝ), 2 ≤
    L.N → 6 * n * (p + 1) ^ n ≤ L.U → 2 ^ p * (10 * L.x) ≤ z →
  z ≤ 2 * L.J → (∀ z' ∈ LiftData.cardMembership L.x p z, L.Base z') → L.BoundedDegreeCond_8 z (6 * n * (p + 1) ^ n)
/-- 汇集size、count等数据。 -/
structure SignVec {A : SmMask} {n : ℕ} (L : LiftData A n) {H T : ℝ}
    (G : NumberFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T) (c₀ : ℕ) : Prop where
  size : 4 * H ≤ L.J ∧ 0 ≤ T ∧ 4 * (n ^ 5 * logAux_4 A.F + logFinrank_2 A.F + 2 * T) ≤ L.J ∧ 0 ≤
      logAux_4 A.F
  count : 2 * 2 ^ G.r + 2 ≤ L.N ∧ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U
  base : L.Base (3 * L.x) ∧ ∀ i ≤ G.r, L.BoundedDegreeCond_8 (L.J - (G.ℓ + 4 * L.x) * i) c₀
/-- 要求L.CosDist。 -/
def CardSubmEqCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {H T : ℝ} (G : NumberFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T) (c₀ : ℕ), SignVec L G c₀ →
  ∀ (S : Finset (Fin G.r)) (i j : ℕ), i + S.card ≤ G.r → j ≤ n →
  L.CosDist (fun I : {I // I ⊆ S} => smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
    (fun I I' : {I // I ⊆ S} => phaseAux G.s I.1 I'.1) (fun I => j - I.1.card)
    (∑ I : {I // I ⊆ S}, (j - I.1.card : ℕ) * smE (L.J - (G.ℓ + 4 * L.x) * i)
        (G.ℓ + 4 * L.x) I.1)
    ((c₀ + 3) * (S.card + 1) ^ j - 3)
/-- 要求L.CosDist。 -/
def SubmEqPhaseCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {H T : ℝ} (G : NumberFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T) (c₀ : ℕ), SignVec L G c₀ → ∀ j ≤ n,
  L.CosDist (smE L.J (G.ℓ + 4 * L.x)) (fun _ : Unit => phaseAux G.s ∅) (fun _ => j)
    (j * L.J + (n ^ 5 * logAux_4 A.F + T)) (12 * n * (c₀ + 1) * (G.r + 1) ^ n)
/-- 要求L.CosDist。 -/
def CardCond_17 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {H T : ℝ} (G : NumberFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T) (c₀ : ℕ), SignVec L G c₀ →
  ∀ {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.psIdl) (z : ℝ), (∃ b, ω b = 1) →
      (∀ b, localHeight (ω b) ≤ logFinrank_2 A.F) →
  2 ^ G.r + Fintype.card C + 2 ≤ L.N → L.x ≤ z → 4 * z ≤ L.J → ∀ j ≤ n,
      L.CosDist (fun _ : C => z) (fun _ : Unit => ω)
    (fun _ => j) (j * (z + (n ^ 5 * logAux_4 A.F + logFinrank_2 A.F + 2 * T)))
        (j * (30 * n * (c₀ + 1) * (G.r + 1) ^ n))
end BddDegA
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end

/- P.M40766 -/
/- 沿依赖关系逐层提升数据。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA.RealDep.LamLowDepData
open APF
variable {A : SmMask} {n : ℕ} {K : RealDep A n} (h : K.LamLowDepData)
include h
/-- 由h.hLe_4推出K.Q的上界。 -/
theorem leTransOnePosLe : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.hLe_4
/-- 由norm_num推出K.Q的上界。 -/
theorem leTransOnePosLe_2 : (1 : ℝ) ≤ K.Q := le_trans (by norm_num) h.leTransOnePosLe
/-- 由trans_le推出K.Q的上界。 -/
theorem starPos : (0 : ℝ) < K.Q := one_pos.trans_le h.leTransOnePosLe_2
/-- 由h.addBd6推出K.Q的上界。 -/
theorem addBoundPowPosLe : (n : ℝ) ≤ K.Q := by exact_mod_cast h.addBd6
/-- 由pow_pos推出幂的上界。 -/
theorem powBd2 (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.starPos i
/-- 由one_le_pow₀推出幂的上界。 -/
theorem oneLeLam (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.leTransOnePosLe_2
/-- 由hij推出幂的上界。 -/
theorem relLe {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  pow_le_pow_right₀ h.leTransOnePosLe_2 hij
/-- 逐步推得幂的上界。 -/
theorem powLeF {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right h.leTransOnePosLe (h.powBd2 i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.relLe hij
/-- 由h.powLeF推出幂的上界。 -/
theorem powBoundAux_13 {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by
  exact_mod_cast h.powLeF hij
/-- 由h.oneLeLam推出幂至少为一。 -/
theorem oneLePow (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.oneLeLam i
/-- 由h.oneLeLam推出K.J至少为一。 -/
theorem oneBound_6 : 1 ≤ K.J := (h.oneLeLam 60).trans h.powBd9
/-- 由trans_le推出K.J为正。 -/
theorem valuePos_3 : 0 < K.J := one_pos.trans_le h.oneBound_6
/-- 由h.oneLeLam推出K.lam至少为一。 -/
theorem lamBound_3 : 1 ≤ K.lam := (h.oneLeLam 60).trans h.powBd15
/-- 由trans_le推出K.lam为正。 -/
theorem lamStrictBd : 0 < K.lam := one_pos.trans_le h.lamBound_3
/-- 整理多项式得幂的上界。 -/
theorem powBoundAux_20 {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) : 100 * (x / (K.Q : ℝ) ^ j) ≤
    x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.powBd2 j) (h.powBd2 i)]
  calc 100 * x * (K.Q : ℝ) ^ i = x * (100 * (K.Q : ℝ) ^ i) := by ring
    _ ≤ x * (K.Q : ℝ) ^ j := mul_le_mul_of_nonneg_left (h.powLeF hij) hx
/-- 清分母后证明幂恒等式。 -/
theorem powEq_15 (x : ℝ) {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) =
    x / (K.Q : ℝ) ^ i := by
  have h₁ := (h.powBd2 a).ne'
  have h₂ := (h.powBd2 i).ne'
  rw [e, pow_add]
  field_simp
omit h in
/-- 由定义得K.tiA恒等式。 -/
theorem lamEq_4 (i : ℕ) : K.tiA i = K.lam / (K.Q : ℝ) ^ i := rfl
omit h in
/-- 改写后证明K.tiA恒等式。 -/
theorem lamEq_3 : K.tiA 0 = K.lam := by rw [lamEq_4, pow_zero, div_one]
/-- 由div_pos推出K.tiA为正。 -/
theorem valPos4 (i : ℕ) : 0 < K.tiA i := div_pos h.lamStrictBd (h.powBd2 i)
/-- 由le推出K.tiA的上界。 -/
theorem powLeLeOneInvPosLe {i j : ℕ} (hij : i ≤ j) : K.tiA j ≤ K.tiA i :=
  div_le_div_of_nonneg_left h.lamStrictBd.le (h.powBd2 i) (h.relLe hij)
/-- 由powBoundAux_20推出乘积的上界。 -/
theorem mulBoundAux_6 {i j : ℕ} (hij : i < j) : 100 * K.tiA j ≤ K.tiA i := h.powBoundAux_20 h.lamStrictBd.le hij
/-- 由h.powEq_15推出幂恒等式。 -/
theorem powEq_4 {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * K.tiA j = K.tiA i :=
  h.powEq_15 _ e
/-- 化简后证明乘积恒等式。 -/
theorem addEq_58 (i : ℕ) : K.Q * K.tiA (i + 1) = K.tiA i := by
  simpa using h.powEq_4 (a := 1) (i := i) rfl
omit h in
/-- 整理多项式得乘积恒等式。 -/
theorem mulEqLam (i j : ℕ) : K.tiA i * K.tiA j = K.tiA (i + j) * K.lam := by
  simp only [lamEq_4, pow_add]
  ring
/-- 由one_le_div推出K.tiA至少为一。 -/
theorem oneBound_7 {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.tiA i :=
  le_trans ((one_le_div (h.powBd2 60)).2 h.powBd15) (h.powLeLeOneInvPosLe hi)
/-- 由div_pos推出K.L为正。 -/
theorem valuePos_8 : 0 < K.L := div_pos h.valuePos_3 (h.powBd2 13)
/-- 由h.powBd2推出幂恒等式。 -/
theorem powEq_14 : (K.Q : ℝ) ^ 13 * K.L = K.J := mul_div_cancel₀ _ (h.powBd2 13).ne'
omit h in
/-- 整理多项式得乘积恒等式。 -/
theorem mulEqAdd_2 (i : ℕ) : K.L * K.tiA i = K.tiA (i + 13) * K.J := by
  simp only [lamEq_4, RealDep.L, pow_add]
  ring
/-- 由h.tr.1.trans推出K.S.algIndepEqZero至多为一。 -/
theorem oneBound_26 : K.S.algIndepEqZero ≤ 1 := h.tr.1.trans ((div_le_one (h.powBd2 60)).2 (h.oneLeLam 60))
/-- 由h.tr.2.trans推出K.S.η至多为一。 -/
theorem levelLeOne : K.S.η ≤ 1 := h.tr.2.trans ((div_le_one (h.powBd2 60)).2 (h.oneLeLam 60))
/-- 由trans_le推出K.D₀为正。 -/
theorem valuePos_12 : 0 < K.D₀ := h.valuePos_3.trans_le h.low.2.2.1
/-- 由1推出K.S.lamBinEntropy_2的上界。 -/
theorem leMulOfOneLeLeftMulLeMulOfNonnegLe : K.S.lamBinEntropy_2 ≤ K.μ := (le_mul_of_one_le_left h.lamBinEntropy_2.1 (h.oneLeLam 20)).trans
    h.lamBinEntropy_2.2.1
/-- 由trans推出K.μ非负。 -/
theorem valueNonneg_10 : 0 ≤ K.μ := h.lamBinEntropy_2.1.trans h.leMulOfOneLeLeftMulLeMulOfNonnegLe
/-- 由le推出幂的上界。 -/
theorem powLeMul_9 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ :=
  (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h.valuePos_12.le (h.lamBound_3.trans h.low.2.2.2))
      (h.powBd2 20).le).trans
    h.lamBinEntropy_2.2.2
/-- 由h.low.2.2.1推出幂的上界。 -/
theorem powBoundAux_83 : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.powBd2 20).le).trans h.powLeMul_9).trans
    (mul_le_of_le_one_left h.valueNonneg_10 h.levelLeOne)
/-- 由h.oneLeLam推出K.μ至少为一。 -/
theorem oneBound_22 : 1 ≤ K.μ := (one_le_mul_of_one_le_of_one_le (h.oneLeLam 20) h.oneBound_6).trans
    h.powBoundAux_83
/-- 由hx.trans_lt推出基数的上界。 -/
theorem xLtCard {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.S.card := hx.trans_lt h.logBd
/-- 由trans推出K.ρ至少为一。 -/
theorem matrixZModEqPow : 1 ≤ K.ρ := by exact_mod_cast h.lamBound_3.trans h.low.2.2.2
omit h in
/-- 由Real.sq_sqrt推出幂恒等式。 -/
theorem sigEq_2 : K.sig ^ 2 = K.S.κ := Real.sq_sqrt K.S.hValueNonneg_3
/-- 由多项式不等式推出乘积的上界。 -/
theorem lamLeSig : 57 / 100 * K.lam ≤ K.sig ∧ K.sig ≤ 64 / 100 * K.lam := by
  have h₀ := h.lamStrictBd
  obtain ⟨h₁, h₂⟩ := h.zilberHeights
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
/-- 由线性关系推出K.sig为正。 -/
theorem sigPosAux : 0 < K.sig := lt_of_lt_of_le (by linarith [h.lamStrictBd]) h.lamLeSig.1
/-- 整理多项式得乘积的上界。 -/
theorem mulLeLam : n * K.S.κ ≤ 2 / 5 * K.Q * K.lam ^ 2 :=
  calc n * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) :=
        mul_le_mul h.addBoundPowPosLe h.zilberHeights.2 K.S.hValueNonneg_3 h.starPos.le
    _ = _ := by ring
/-- 由线性关系推出K.tiA的上界。 -/
theorem mulBoundAux_13 : K.tiA 4 ≤ (⌈K.tiA 4⌉₊ : ℝ) ∧ (⌈K.tiA 4⌉₊ : ℝ) ≤ 2 * K.tiA 4 ∧ 0 < ⌈K.tiA 4⌉₊ ∧
    ⌈K.tiA 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.valPos4 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.valPos4 4).le, h.oneBound_7 (i := 4) (by norm_num)]
  · exact ((h.powLeLeOneInvPosLe (Nat.zero_le 4)).trans_eq lamEq_3).trans h.low.2.2.2
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA.RealDep.LamLowDepData
end
end

/- P.M18619 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
/-- 要求A.B等条件同时成立。 -/
def ArFm28 (A : SmMask) : Prop := RelMatrixSubMixedEmbeddingData A.B ∧ MatrixSubCond_2 A.dg
/-- 取对数定义degLog。 -/
def degLog (A : SmMask) (q : Nat.Primes) (n : A.X q) {ι : Type} [Fintype ι]
    (S : A.M.Sub ι) : ℝ :=
  A.dg.deg S + Real.log q * A.B.grpPrimes q S n
/-- 取对数定义logFinrank_10。 -/
def logFinrank_10 (F : Type) [Field F] [NumberField F] (m r : ℕ) : ℝ :=
  r * logFinrank_6 F + 2 * (lamBinEnt m + m * (1 + Real.log (Module.finrank ℚ F)))
/-- 要求所需的x存在。 -/
def ArithAllDegreesFormCond_45 {R : Type} [CommRing R] (ℓ : ℕ) (a b : R) : Prop :=
  ∃ (x y : R) (m : ℕ), ¬ ℓ ∣ m ∧ x * a + y * b = m
/-- 要求所需的m存在。 -/
def ArithAllDegreesFormCond_72 {R : Type} [CommRing R] (ℓ : ℕ) (a u : R) : Prop := ∃ m : ℕ, ¬ ℓ ∣ m ∧ a ∣ m * u
/-- 要求所需的t存在。 -/
def IsCoprimeMatrixCond : Prop := ∀ (R : Type) [CommRing R] (s Q : R), IsCoprime s Q →
  ∃ t t' : ∀ e : ℕ, Matrix (Fin e) (Fin e) R, ∀ e, t' e * t e = 1 ∧ BinFm.monomialRow (s, Q) e =
      BinFm.monomialRow ((0 : R), (1 : R)) e * t e ∧
    t (e + 1) * BinFm.linMat Q (-s) e = BinFm.linMat (1 : R) 0 e * t e
/-- 要求所需的r存在。 -/
def MatrixCond_38 : Prop := ∀ (R : Type) [CommRing R] (s Q : R) (e : ℕ), ∃ r :
    Matrix (Fin e) (Fin (e + 1)) R,
  r * BinFm.linMat Q (-s) e = Q ^ e • (1 : Matrix (Fin e) (Fin e) R) ∧ ∀ i j, r i j = 0 ∨ ∃ a < e,
      r i j = s ^ a * Q ^ (e - 1 - a)
/-- 要求A.logAux_2恒等式。 -/
def PrimesIntegralEqCond_7 : Prop := ∀ (A : SmMask) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R : ℕ),
    (A.natNeEval2 q).intE n = 0 → A.IsFinGenerated y →
  BinFm.IntStep y R → A.logAux_2 q n y = -∑ j ∈ Finset.range (2 * R),
      degLog A q n (y.step ((R : ℝ) - j))
/-- 要求对数的上界。 -/
def PrimesIntegralEqCond_6 : Prop := ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (q : Nat.Primes) (n : A.X q),
    (A.natNeEval2 q).intE n = 0 →
  ∑ v, -A.logAux_2 q n (E.z v) - 720 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) ≤
      degLog A q n (E.sections (2 * E.sumR))
/-- 要求和式的上界。 -/
def PrimesSubCond_22 : Prop := ∀ (A : SmMask) (q : Nat.Primes) (n : A.X q) (s : A.psIdl) (Q e : ℕ)
    (S : A.M.Sub (Fin e)), ArFm28 A →
  A.B.MatrixCond_4 q n → 0 < Q → IsCoprime s Q → house (s : A.F) ≤ Q → A.B.toGsGeo.StepGen S →
  degLog A q n (S.map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e)) : A.M.Sub (Fin (e + 1))) ≤
    degLog A q n S - FMS.rank S * Real.log Q + logFinrank_10 A.F (2 * e + 1) e
/-- 要求属于Real.log。 -/
def PrimesSubCond_21 : Prop := ∀ (A : SmMask) (q : Nat.Primes) (n : A.X q) (s : A.psIdl) (Q j : ℕ)
    (S : A.M.Sub (Fin (j + 1)))
  (𝔓 : Finset Nat.Primes), ArFm28 A → A.B.MatrixCond_4 q n → 0 < Q → IsCoprime s Q →
      house (s : A.F) ≤ Q →
  A.B.toGsGeo.StepGen S → q ∉ 𝔓 → let t := BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)
  degLog A q n S - degLog A q n (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) (⊥ : A.M.Sub Unit)) -
      degLog A q n (S.map (mvPolyFractionRing t) : A.M.Sub Unit) + ∑ ℓ ∈ 𝔓,
          Real.log ℓ * (A.B.relGrpOver_4 ℓ t S).toReal ≤
    j * Real.log Q * FMS.rank (S.map (mvPolyFractionRing t) : A.M.Sub Unit) + logFinrank_10 A.F (j + 2) 1
/-- 逐点定义subAux_103。 -/
def subAux_103 (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    (A.natNeEval2 ℓ).T.toSMS.Sub Unit :=
  ((Finset.range r).sup fun i => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.B.realize ℓ (Z i))) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.natNeEval2 ℓ).T.o
/-- 要求和式的上界。 -/
def PrimesSubCond_17 : Prop := ∀ (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (Z : ℕ → A.M.Sub Unit) (r : ℕ)
    (U : A.M.Sub Unit), a ≠ 0 →
  Monotone Z → ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim *
    ∑ i ∈ Finset.range r, max (FMS.rank U - FMS.rank (Z i)) 0) ≤
        (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ U) (subAux_103 A ℓ a Z r)
/-- 要求和式的上界。 -/
def PrimesSubCond_8 : Prop := ∀ (A : SmMask) (ℓ : Nat.Primes) (k : ℕ) (a : Fin k → A.psIdl)
    (Y : Fin k → (A.natNeEval2 ℓ).T.toSMS.Sub Unit)
  (X : (A.natNeEval2 ℓ).T.toSMS.Sub Unit) (U : A.M.Sub Unit), (Pairwise fun v w => ArithAllDegreesFormCond_45 ℓ (a v) (a w)) →
  (∀ v, A.B.op ℓ (Matrix.of fun _ _ : Unit => a v) (A.natNeEval2 ℓ).T.o ≤ Y v ∧ X ≤ Y v) →
  ∑ v, (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ U) (Y v) ≤ (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ U) X
/-- 要求A.B.op的上界。 -/
def PrimesStepCond_2 : Prop := ∀ (A : SmMask) {k R H N z} (C : A.SaturatedFil k R H N z) (ℓ : Nat.Primes)
    (s a : A.psIdl) (Q e : ℕ) (v : Fin k),
  ArithAllDegreesFormCond_72 ℓ a (s - N v * Q) → A.B.op ℓ (BinFm.monomialRow (s, (Q : A.psIdl)) e) (A.B.realize ℓ (C.E.sections e)) ≤
    subAux_103 A ℓ a (fun i => (z v).step ((R : ℝ) - i)) (2 * R)
/-- 要求所需的Finset存在。 -/
def NumberFieldPairwiseCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (u : Fin k → 𝓞 F) (X : ℝ),
    (∀ v, u v ≠ 0) → 0 ≤ X →
  (Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ X ∧
      (D : 𝓞 F) ∈ Ideal.span {u v, u w}) →
  ∃ (𝔓 : Finset Nat.Primes) (a : Nat.Primes → Fin k → 𝓞 F),
      (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (u v)) ∧
    (∀ ℓ v, a ℓ v ≠ 0 ∧ ArithAllDegreesFormCond_72 ℓ (a ℓ v) (u v)) ∧
        (∀ ℓ : Nat.Primes, Pairwise fun v w => ArithAllDegreesFormCond_45 ℓ (a ℓ v) (a ℓ w)) ∧
    ∀ v, let x := ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ
               (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ F)
      normFinrank (u v) - k * X ≤ x ∧ x ≤ normFinrank (u v)
/-- 要求乘积的上界。 -/
def RangeMaxCond : Prop := ∀ (A : SmMask) (y z : A.M.F) (R' R : ℕ), BinFm.IntStep y R' →
    BinFm.IntStep z R →
  (R' + y.mom1) * (R - z.mom1) - radius y.negShift * radius z.negShift ≤ ∑ j ∈ Finset.range (2 * R'),
      ∑ i ∈ Finset.range (2 * R),
    max (FMS.rank (y.step ((R' : ℝ) - j)) - FMS.rank (z.step ((R : ℝ) - i))) 0
/-- 要求A.IsFinGenerated等条件同时成立。 -/
def SubmSystemSubCond_3 : Prop := ∀ (A : SmMask) {k R H N z} (C : A.SaturatedFil k R H N z) (s : A.psIdl) (Q : ℕ),
    (∀ v, s ≠ N v * Q) → 0 < Q →
  A.IsFinGenerated (arFm2 C s Q) ∧ BinFm.IntStep (arFm2 C s Q) (k * R) ∧ (arFm2 C s Q).mom1 = ∑ v, (z v).mom1 ∧
  (∀ j : ℕ, C.E.sections (j + 1) ⊓ SMS.Sub.comap (mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)))
      (⊥ : A.M.Sub Unit) =
      (C.E.sections j).map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) j)) ∧
    (C.E.sections (j + 1)).map (mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1))) =
        (arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ))) ∧
  ∑ j ∈ Finset.range (2 * (k * R)), (FMS.rank (C.E.sections j) - j * FMS.rank
      ((arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ)))) =
    radius (arFm2 C s Q) ^ 2 - (k * R : ℝ) ^ 2
/-- 要求所需的Finset存在。 -/
def IsCoprimePrimesCond : Prop := ∀ (A : SmMask) {k R H N z} (C : A.SaturatedFil k R H N z) (s : A.psIdl) (Q : ℕ),
    ArFm28 A → (∀ v, s ≠ N v * Q) →
  0 < Q → IsCoprime s Q → ∃ (𝔓 : Finset Nat.Primes) (x : Fin k → ℝ),
    (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (s - N v * Q)) ∧
    (∀ v, normFinrank (s - (N v : A.psIdl) * (Q : A.psIdl)) - k * Real.log (2 * H) ≤ x v ∧ x v ≤
        normFinrank (s - (N v : A.psIdl) * (Q : A.psIdl))) ∧
    ∑ v, x v * ((k * R + (arFm2 C s Q).mom1) * (R - (z v).mom1) - radius (arFm2 C s Q).negShift * radius
        (z v).negShift) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.relGrpOver_4 ℓ (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)) (C.E.sections (j + 1))).toReal
/-- 要求所需的f存在。 -/
def PrimesBelowCond_2 : Prop := ∀ (A : SmMask) {k R H N z} (C : A.SaturatedFil k R H N z),
    ∃ (f : A.prodMes → ℝ) (g : Nat.Primes → ℝ),
  A.BelowA f g ∧ PrimePadicValNatCond g (2 * (k * R) * (∑ v, A.D (z v) + logAux_6 2000 k R H)) ∧
  ∀ (P : A.prodMes) (s : A.psIdl) (Q : ℕ) (σ : WittField P.1), 2 * H < (P.1 : ℕ) → IsUnit (Q : WittField P.1) →
      Q * σ = P.2 s →
    (∀ v, IsUnit (σ - (N v : WittField P.1))) → dist (A.reduceFil P (arFm2 C s Q))
      (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v)) (onePointSubfield_2 σ)) ^ 2 ≤
               4 * (k * R) * f P
/-- 要求PrimesSubCond_22。 -/
def MatrixCondCond_9 : Prop := IsCoprimeMatrixCond → MatrixCond_38 → PrimesSubCond_22
/-- 要求PrimesSubCond_21。 -/
def ArithAllDegreesFormCond_73 : Prop := IsCoprimeMatrixCond → PrimesSubCond_21
/-- 要求IsCoprimePrimesCond。 -/
def ArithAllDegreesFormCond_74 : Prop := PrimesSubCond_17 → PrimesSubCond_8 → PrimesStepCond_2 → NumberFieldPairwiseCond →
    RangeMaxCond → SubmSystemSubCond_3 →
  IsCoprimePrimesCond
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_65 : Prop := PrimesIntegralEqCond_7 → PrimesIntegralEqCond_6 → PrimesSubCond_22 → PrimesSubCond_21 →
    SubmSystemSubCond_3 →
  IsCoprimePrimesCond → PrimesBelowCond_2 → ∀ A : SmMask, ArFm28 A → FinSupportMonomialMvPolyData A 2000
/-- 由A₀推出NumberFieldCond_14。 -/
theorem frobBGt (h : NumberFieldCond_23) (bGt : ∀ A : SmMask, ArFm28 A → FinSupportMonomialMvPolyData A 2000) :
    NumberFieldCond_14 :=
  fun A₀ d₀ F _ _ frob =>
    let ⟨B, dg, h₁, h₂⟩ := h A₀ d₀ F frob
    ⟨B, dg, bGt _ ⟨h₁, h₂⟩⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M46470 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 由整数约束推出所需的c存在。 -/
private theorem aEq_78 (h : finrank ℚ F = 1) (a : 𝓞 F) : ∃ c : ℤ, (c : 𝓞 F) = a := by
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  have : Subsingleton (Fin (finrank ℚ F)) := by rw [h]; infer_instance
  let k : Fin (finrank ℚ F) := ⟨0, by omega⟩
  refine ⟨ω.repr (a * ω k) k, ?_⟩
  have hs := ω.sum_repr (a * ω k)
  rw [Fintype.sum_subsingleton _ k] at hs
  have h0 : ((ω.repr (a * ω k) k : ℤ) : 𝓞 F) * ω k = a * ω k := by rw [← zsmul_eq_mul]; exact hs
  exact mul_right_cancel₀ (ω.ne_zero k) h0
/-- 由多项式不等式推出所需的e存在。 -/
theorem existsBasisFinrank_2 (h : finrank ℚ F = 1) :
    ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), ReprExpCond e := by
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  refine ⟨ω.prod ω, fun a i j => ?_⟩
  obtain ⟨c, rfl⟩ := aEq_78 h a
  have hsmulA : ((c : 𝓞 F)) • (ω.prod ω) j = c • (ω.prod ω) j := Int.cast_smul_eq_zsmul (𝓞 F) c _
  rw [hsmulA, map_zsmul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply]
  have hl : Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) = Real.exp 8 := by
    rw [h, Nat.cast_one, Real.log_one, add_zero, one_pow, mul_one]
  rw [hl]
  have hc : house (((c : 𝓞 F) : F)) = |(c : ℝ)| := by
    have : (((c : 𝓞 F)) : F) = (c : F) := rfl
    rw [this, house_intCast, Int.cast_abs]
  rw [hc]
  have he : (1 : ℝ) ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
  have ha : (0 : ℝ) ≤ |(c : ℝ)| := abs_nonneg _
  split_ifs
  · simp only [smul_eq_mul, mul_one]
    nlinarith
  · simp only [smul_eq_mul, mul_zero, Int.cast_zero, abs_zero]
    positivity
end Arithmetic.AllDegreesForm
end
end

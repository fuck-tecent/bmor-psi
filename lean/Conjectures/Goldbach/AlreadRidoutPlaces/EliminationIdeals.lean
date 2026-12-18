import Mathlib
import Conjectures.Goldbach.AlreadRationalRadical.ProjectiveExtensions
import Conjectures.Goldbach.AlreadRidoutPlaces.PowerSeriesElimination
import Conjectures.Goldbach.AlreadRidoutPlaces.SupportSpecialization

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 控制消去理想在坐标变换和分组操作下的像。 -/

/- P.M28689 → P.AbcPolynomialMethod.DerivativeIdealElimination.IdealDep
   直接导入 P.M62172、P.M53441。-/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
/-- 从导数理想中选取非零齐次式，消去指定末坐标并控制权的增长。 原名 w357961.w560388.w846893.w542307。-/
theorem eliminateLast [CharP K p] [Infinite K] {y : inrE dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : psIdl K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ smDep2 p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ smDep2 p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ idealDep p 1 Q ∧
      Q₁ ∈ supported K {u : inrE dep | u ≠ y} := by
  obtain ⟨x, hx, hxp⟩ := PolynomialDerivations.previousRoot (p := p) (K := K) hy hy0
  set E := D p K (Finsupp.single x 1) with hE
  set f := PolynomialDerivations.θ K y Q with hf
  have rEqZero : f ≠ 0 := fun h => hQ (by rw [← PolynomialDerivations.joinSplit (y := y) Q, ← hf, h, map_zero])
  have hdy : (1 : ι → ℝ) y.1.1 * natBd p y = 1 := by rw [PolynomialDerivations.lastUnitWeight hy, Pi.one_apply, one_mul]
  have hdx : idlEqP p 1 (Finsupp.single x 1) = natBd p x := by
    rw [PolynomialDerivations.singleWeight, Pi.one_apply, Nat.cast_one, one_mul, one_mul]
  have hd : (f.natDegree : ℝ) ≤ γ := by
    have h0 : (f.coeff f.natDegree : psIdl K dep) ≠ 0 := fun h =>
      rEqZero (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext h))
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have h1 := depIffSupp2.1 (PolynomialDerivations.splitCoeffWeight hγ f.natDegree) a ha
    have h2 := degNonneg (p := p) (ω := 1) (fun _ => zero_le_one) a
    rw [h1, hdy] at h2
    linarith
  have hdpImpl : f.natDegree < p := by exact_mod_cast hd.trans_lt hp
  have : CharP (PolynomialDerivations.omitVar K y) p := charP_of_injective_algebraMap (algebraMap K (PolynomialDerivations.omitVar K y)).injective p
  have htriImpl : PolynomialDerivations.PolynomialDerivationRules (PolynomialDerivations.conj K y E) := PolynomialDerivations.conjFirst hy x
  have oneLeExpExp (g : Polynomial (PolynomialDerivations.omitVar K y)) : (PolynomialDerivations.conj K y E)^[p] g = Polynomial.derivative g := by
    rw [← PolynomialDerivations.splitJoin g, PolynomialDerivations.conjIterate, hxp, PolynomialDerivations.splitPartial]
  set M := Matrix.of fun i k : Fin (f.natDegree + 1) => ((PolynomialDerivations.conj K y E)^[i] f).coeff k with hM
  refine ⟨(M.det : PolynomialDerivations.omitVar K y), ∑ i : Fin (f.natDegree + 1), (γ - i * natBd p x - i), ?_, ?_, ?_, ?_, M.det.2⟩
  · exact fun h => htriImpl.iterateDetNeZero oneLeExpExp rEqZero hdpImpl (Subtype.ext h)
  · have hdetImpl : ((M.det : PolynomialDerivations.omitVar K y) : psIdl K dep) = ((PolynomialDerivations.omitVar K y).val.mapMatrix M).det :=
      AlgHom.map_det (PolynomialDerivations.omitVar K y).val M
    rw [hdetImpl]
    refine PolynomialDerivations.determinantWeight (c := fun k => (k : ℝ)) fun i k => ?_
    have := PolynomialDerivations.splitCoeffWeight (y := y) (PolynomialDerivations.iterateWeight hγ (Finsupp.single x 1) i) k
    rwa [hdy, hdx, mul_one, ← PolynomialDerivations.conjIterate] at this
  · have hValueNonneg_24 : 0 ≤ γ := (Nat.cast_nonneg _).trans hd
    calc ∑ i : Fin (f.natDegree + 1), (γ - i * natBd p x - i) ≤ ∑ _i : Fin (f.natDegree + 1), γ :=
          Finset.sum_le_sum fun i _ => by
            have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
            have h2 := mul_nonneg h1 (valPos16 (p := p) x).le
            linarith
      _ = (f.natDegree + 1) * γ := by simp
      _ ≤ (γ + 1) * γ := by gcongr
  · obtain ⟨g, hg⟩ := PolynomialDerivations.determinantInSpan fun i : Fin (f.natDegree + 1) => htriImpl.degreeIterate f i
    rw [← PolynomialDerivations.joinCoeff, hM, hg, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, PolynomialDerivations.conjIterate, PolynomialDerivations.joinSplit]
    refine Ideal.mul_mem_left _ _ (PolynomialDerivations.iterateInSpan _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := Nat.cast_le.2 (Nat.lt_succ_iff.1 i.2 |>.trans hdpImpl.le)
    rw [hdx, ← hx, mul_comm]
    exact mul_le_mul_of_nonneg_left hi (valPos16 x).le
end APF.PPM.WCP
end
end

/- P.M29515 → P.AbcPolynomialMethod.DerivativeIdealElimination.Comp
   直接导入 P.M28689。-/
section
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
omit [Fintype ι] [DecidableEq ι] in
/-- 阶数界非负时，原多项式属于自身的导数理想。 原名 w357961.w560388.w846893.w846084.w772659。-/
theorem selfInIdeal {c : ℝ} (h : 0 ≤ c) (Q : psIdl K dep) : Q ∈ idealDep p c Q := by
  have h0 : D p K (0 : ProjH dep) Q ∈ idealDep p c Q := suppMem3 (by rw [depEqZero3]; exact h) Q
  rwa [depEqOne] at h0
/-- 算子的 k 次迭代落在阶数界为 k 倍算子权的导数理想中。 原名 w357961.w560388.w846893.w846084.w144055。-/
theorem iterateInIdeal (I : ProjH dep) (k : ℕ) (Q : psIdl K dep) : (D p K I ^ k) Q ∈ idealDep p (k * idlEqP p 1 I) Q := by
  induction k with
  | zero => simpa using selfInIdeal le_rfl Q
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul]
    exact idealDepMem ih I
/-- 对常权一，算子每迭代一次就减去相应的加权次数。 原名 w357961.w560388.w846893.w846084.w305326。-/
theorem iterateUnitWeight (I : ProjH dep) (k : ℕ) {Q : psIdl K dep} {γ : ℝ} (h : Q ∈ smDep2 p dep K 1 γ) :
    (D p K I ^ k) Q ∈ smDep2 p dep K 1 (γ - k * idlEqP p 1 I) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact depMem10 I ih
section smE
end smE
end APF.PPM.WCP.FinsuppWt
end
end

/- P.M08473 → P.AbcPolynomialMethod.DerivativeIdealElimination.NumberFieldEqOne
   直接导入 P.M29515、P.M21827。-/
section
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep naturalInProof_37 : ι → ℕ} {K : Type} [Field K]
/-- 将较浅的坐标原样嵌入较深坐标集。 原名 w357961.w560388.w846893.w846084.v926054。-/
def embedIndex (h : ∀ l, naturalInProof_37 l ≤ dep l) (v : inrE naturalInProof_37) : inrE dep := ⟨v.1, lt_of_lt_of_le v.2 (h _)⟩
/-- 保留行列坐标保证嵌入为单射。 原名 w357961.w560388.w846893.w846084.w899460。-/
theorem embedIndexInj (h : ∀ l, naturalInProof_37 l ≤ dep l) : Function.Injective (embedIndex h) :=
  fun _ _ huv => Subtype.ext (congrArg (fun w : inrE dep => w.1) huv)
variable (p) in
/-- 按各列深度差乘以相应的素数幂来提升指数。 原名 w357961.w560388.w846893.w846084.w507814。-/
def raiseIndex (h : ∀ l, naturalInProof_37 l ≤ dep l) : ProjH naturalInProof_37 →+ ProjH dep :=
  up (embedIndex h) fun v => p ^ (dep v.1.1 - naturalInProof_37 v.1.1)
/-- 素数幂非零保证提升后的指数仍能区分原指数。 原名 w357961.w560388.w846893.w846084.w540912。-/
theorem raiseIndexInj (h : ∀ l, naturalInProof_37 l ≤ dep l) : Function.Injective (raiseIndex p h) :=
  upInjective (embedIndexInj h) fun _ => pow_ne_zero _ (Fact.out : p.Prime).ne_zero
/-- 提升指数恰好抵消深度改变对归一化权的影响。 原名 w357961.w560388.w846893.w846084.w863477。-/
theorem raiseIndexWeight (h : ∀ l, naturalInProof_37 l ≤ dep l) (a : ProjH naturalInProof_37) : idlEqP p 1 (raiseIndex p h a) = idlEqP p 1 a := by
  refine finsupp9 (fun v => ?_) a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : (p : ℝ) ^ dep v.1.1 = (p : ℝ) ^ (dep v.1.1 - naturalInProof_37 v.1.1) * (p : ℝ) ^ naturalInProof_37 v.1.1 := by
    rw [← pow_add, Nat.sub_add_cancel (h _)]
  simp only [Pi.one_apply, one_mul, natBd, embedIndex, Nat.cast_pow]
  rw [hd]
  field_simp
omit [Fact p.Prime] in
/-- 将一列的深度减一，保持各列正深度并降低总余量。 原名 w357961.w560388.w846893.w846084.w456006。-/
theorem decreaseDepth [Fintype ι] [DecidableEq ι] (h0 : ∀ l, 1 ≤ dep l) {l : ι} (hl : 2 ≤ dep l) {S : ℕ}
    (hS : ∑ k, (dep k - 1) ≤ S + 1) :
    (∀ k, Function.update dep l (dep l - 1) k ≤ dep k) ∧ (∀ k, 1 ≤ Function.update dep l (dep l - 1) k) ∧
      ∑ k, (Function.update dep l (dep l - 1) k - 1) ≤ S := by
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]; exact h0 k
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hS ⊢
    rw [Function.update_self,
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
    omega
/-- 按列改变坐标的映射保持向量加法。 原名 w357961.w560388.w846893.w846084.w388720。-/
theorem shiftAdd {S : Type} [CommRing S] (i : ι → ℕ) (x y : Pt p ι S) :
    Pt.valBd3 i (x + y) = Pt.valBd3 i x + Pt.valBd3 i y := by
  funext l
  exact iterate_map_add (WittVector.frobenius (p := p) (R := S)) (i l) (x l) (y l)
variable {h : ∀ l, naturalInProof_37 l ≤ dep l} {φ : psIdl K naturalInProof_37 →ₐ[K] psIdl K dep}
/-- 提升多项式后代入，等于先调整向量坐标再代入原式。 原名 w357961.w560388.w846893.w846084.w201548。-/
theorem raiseEval (hφ : ∀ v, φ (X v) = X (embedIndex h v) ^ p ^ (dep v.1.1 - naturalInProof_37 v.1.1))
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] (z : Pt p ι S) (Q : psIdl K naturalInProof_37) :
    ev K dep z (φ Q) = ev K naturalInProof_37 (Pt.valBd3 (fun l => dep l - naturalInProof_37 l) z) Q := by
  have : (ev K dep z).comp φ = ev K naturalInProof_37 (Pt.valBd3 (fun l => dep l - naturalInProof_37 l) z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, hφ, map_pow, depEqCoeff, depEqCoeff, Pt.valBd3, WittVector.iterate_frobenius_coeff]
    rfl
  exact DFunLike.congr_fun this Q
/-- 以常系数方式嵌入通用坐标，代入后得到原式的常多项式。 原名 w357961.w560388.w846893.w846084.w570359。-/
theorem universalEval (R : psIdl K dep) :
    ev K dep (Pt.map (C : psIdl K dep →+* psIdl (psIdl K dep) dep) (aevalId p dep K)) R = C R := by
  have := sfE (IsScalarTower.toAlgHom K (psIdl K dep) (psIdl (psIdl K dep) dep)) (aevalId p dep K) R
  rw [depEqQ] at this
  exact this.symm
/-- 按原支撑上的提升指数展开提升后的平移多项式。 原名 w357961.w560388.w846893.w846084.w595718。-/
theorem raiseExpansion [CharP K p] (hφ : ∀ v, φ (X v) = X (embedIndex h v) ^ p ^ (dep v.1.1 - naturalInProof_37 v.1.1)) (Q : psIdl K naturalInProof_37)
    {s : Finset (ProjH naturalInProof_37)} (hs : (isRelBind p naturalInProof_37 K Q).support ⊆ s) :
    isRelBind p dep K (φ Q) = ∑ I ∈ s, monomial (raiseIndex p h I) (φ (D p K I Q)) := by
  rw [isRelBind, raiseEval hφ, shiftAdd, eval10 _ _ Q hs]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hm : ev K naturalInProof_37 (Pt.valBd3 (fun l => dep l - naturalInProof_37 l) (aevalId p dep (psIdl K dep))) (monomial I 1) =
      monomial (raiseIndex p h I) 1 := by
    refine monomial6 (fun v => ?_) I
    rw [depEqCoeff, Pt.valBd3, WittVector.iterate_frobenius_coeff, ← aevalIdEqZero (p := p) (embedIndex h v)]
    rfl
  rw [hm, ← raiseEval hφ, universalEval, C_mul_monomial, mul_one]
/-- 提升多项式与提升算子指数后求导相容。 原名 w357961.w560388.w846893.w846084.v378757。-/
theorem raiseDerivative [CharP K p] (hφ : ∀ v, φ (X v) = X (embedIndex h v) ^ p ^ (dep v.1.1 - naturalInProof_37 v.1.1)) (I : ProjH naturalInProof_37)
    (Q : psIdl K naturalInProof_37) : φ (D p K I Q) = D p K (raiseIndex p h I) (φ Q) := by
  classical
  rw [pderiv2 (raiseIndex p h I), raiseExpansion hφ Q (Finset.subset_insert I _), coeff_sum,
    Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _), coeff_monomial, ite_eq_left rfl]
  intro J _ hJImpl
  rw [coeff_monomial, ite_eq_right ((raiseIndexInj h).ne hJImpl)]
/-- 提升映射将有界阶导数理想送入相同阶界的导数理想。 原名 w357961.w560388.w846893.w846084.w921002。-/
theorem raiseIdeal [CharP K p] (hφ : ∀ v, φ (X v) = X (embedIndex h v) ^ p ^ (dep v.1.1 - naturalInProof_37 v.1.1)) {c : ℝ}
    {Q R : psIdl K naturalInProof_37} (hR : R ∈ idealDep p c Q) : φ R ∈ idealDep p c (φ Q) := by
  have hle : idealDep p c Q ≤ (idealDep p c (φ Q)).comap φ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, raiseDerivative hφ]
    exact suppMem3 (by rwa [raiseIndexWeight]) _
  exact hle hR
/-- 利用支撑指数的整除条件把齐次式降到较浅坐标集。 原名 w357961.w560388.w846893.w846084.w303945。-/
theorem descendExponents [Finite ι] (hφ : ∀ v, φ (X v) = X (embedIndex h v) ^ p ^ (dep v.1.1 - naturalInProof_37 v.1.1))
    {R : psIdl K dep} {γ : ℝ} (hγ : R ∈ smDep2 p dep K 1 γ)
    (h0 : ∀ b ∈ R.support, ∀ w : inrE dep, naturalInProof_37 w.1.1 ≤ w.1.2 → b w = 0)
    (hd : ∀ b ∈ R.support, ∀ w : inrE dep, p ^ (dep w.1.1 - naturalInProof_37 w.1.1) ∣ b w) :
    ∃ Q ∈ smDep2 p naturalInProof_37 K 1 γ, φ Q = R := by
  obtain ⟨Q, hQ, hs⟩ := supp3 hφ (R := R) fun b hb =>
    neZeroLeLog (embedIndexInj h)
      (fun w hw => h0 b hb w (not_lt.1 fun hlt => hw ⟨⟨w.1, hlt⟩, rfl⟩)) fun v => hd b hb (embedIndex h v)
  refine ⟨Q, depIffSupp2.2 fun a ha => ?_, hQ⟩
  rw [← raiseIndexWeight h]
  exact depIffSupp2.1 hγ _ (hs a ha)
end APF.PPM.WCP.FinsuppWt
end
end

/- P.M82888 → P.AbcPolynomialMethod.DerivativeIdealElimination.PderivEqZero
   直接导入 P.M29515。-/
section
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
section supported
variable {σ : Type} {y : σ} {Q : MvPolynomial σ K}
/-- 不含某变量等价于支撑中每个指数在该处为零。 原名 w357961.w560388.w846893.w846084.w247745。-/
theorem omitIffExponent : Q ∈ supported K {u | u ≠ y} ↔ ∀ a ∈ Q.support, a y = 0 := by
  rw [mem_supported]
  constructor
  · intro h a ha
    by_contra h0
    exact h (Finset.mem_coe.2 ((mem_vars_iff_mem_support y).2 ⟨a, ha, Finsupp.mem_support_iff.2 h0⟩)) rfl
  · intro h u hu
    obtain ⟨a, ha, hu⟩ := (mem_vars_iff_mem_support u).1 (Finset.mem_coe.1 hu)
    rintro rfl
    exact Finsupp.mem_support_iff.1 hu (h a ha)
/-- 偏导不会引入原式中没有的变量。 原名 w357961.w560388.w846893.w846084.w633687。-/
theorem partialPreserves (h : Q ∈ supported K {u | u ≠ y}) (u : σ) :
    pderiv u Q ∈ supported K {u | u ≠ y} := by
  rw [omitIffExponent] at h ⊢
  intro a ha
  rw [mem_support_iff, coeff_pderiv] at ha
  have := h _ (mem_support_iff.2 (left_ne_zero_of_mul ha))
  rw [Finsupp.add_apply] at this
  omega
/-- 对不出现的变量取偏导得零。 原名 w357961.w560388.w846893.w846084.w046989。-/
theorem omittedPartial (h : Q ∈ supported K {u | u ≠ y}) : pderiv y Q = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hy => mem_supported.1 h (Finset.mem_coe.2 hy) rfl
end supported
variable {y : inrE dep} {Q : psIdl K dep}
/-- 一阶坐标算子保持避开末坐标的支撑条件。 原名 w357961.w560388.w846893.w846084.w961539。-/
theorem firstOmit (hy : y.1.2 + 1 = dep y.1.1) (v : inrE dep) (h : Q ∈ supported K {u | u ≠ y}) :
    D p K (Finsupp.single v 1) Q ∈ supported K {u | u ≠ y} := by
  rw [finsuppEqInr]
  refine Subalgebra.sum_mem _ fun u _ => Subalgebra.mul_mem _ ?_ (partialPreserves h u)
  refine supported_mono ?_ (finsupp18 v u).2.2
  rintro t ⟨ht, ht'⟩ rfl
  have := u.2
  rw [← ht] at this
  omega
/-- 末坐标算子作用于不含该坐标的多项式时为零。 原名 w357961.w560388.w846893.w846084.w649738。-/
theorem lastOnOmit (hy : y.1.2 + 1 = dep y.1.1) (h : Q ∈ supported K {u | u ≠ y}) :
    D p K (Finsupp.single y 1) Q = 0 := by
  rw [finsuppEqInr]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : u = y
  · rw [hu, omittedPartial h, mul_zero]
  · rw [(finsupp18 y u).2.1, zero_mul]
    by_contra hc
    rw [not_or, not_not, not_lt] at hc
    have := u.2
    rw [hc.1] at this
    exact hu (Subtype.ext (Prod.ext hc.1 (by omega)))
/-- 迭代最终为零的非零向量有最后一个非零迭代值。 原名 w357961.w560388.w846893.w846084.w248697。-/
theorem lastNonzeroIterate {V : Type} [AddCommGroup V] [Module K V] {T : Module.End K V} {x : V} (hx : x ≠ 0) {n : ℕ}
    (hn : (T ^ n) x = 0) : ∃ i < n, (T ^ i) x ≠ 0 ∧ T ((T ^ i) x) = 0 := by
  induction n with
  | zero => exact absurd hn hx
  | succ n ih =>
    by_cases h : (T ^ n) x = 0
    · obtain ⟨i, hi, h'⟩ := ih h
      exact ⟨i, by omega, h'⟩
    · exact ⟨n, by omega, h, by rwa [pow_succ', Module.End.mul_apply] at hn⟩
/-- 在导数理想内取非零齐次式，使指定列的所有偏导消失。 原名 w357961.w560388.w846893.w846084.w612176。-/
theorem eliminateColumn [CharP K p] [Infinite K] (hy : y.1.2 + 1 = dep y.1.1) {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ smDep2 p dep K 1 γ) (hs : Q ∈ supported K {u | u ≠ y}) :
    ∃ (R : psIdl K dep) (γ' : ℝ), R ≠ 0 ∧ R ∈ smDep2 p dep K 1 γ' ∧ γ' ≤ γ ∧ R ∈ idealDep p 1 Q ∧
      R ∈ supported K {u | u ≠ y} ∧ ∀ v : inrE dep, v.1.1 = y.1.1 → pderiv v R = 0 := by
  have h0 : 0 < dep y.1.1 := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set I : ProjH dep := Finsupp.single (⟨(y.1.1, 0), h0⟩ : inrE dep) 1 with hI
  have htop : (D p K I ^ p ^ y.1.2) Q = 0 := by
    rw [hI, finsupp34 y.1.1 h0 y.1.2 y.2]
    exact lastOnOmit hy hs
  obtain ⟨i, hi, hNeInProof, hz⟩ := lastNonzeroIterate hQ htop
  have hdegImpl : idlEqP p 1 I = 1 / (p : ℝ) ^ y.1.2 := by
    refine (finsuppEqMul _ 1).trans ?_
    change ((1 : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep y.1.1) = _
    rw [← hy, zero_add, pow_one, pow_succ, Nat.cast_one]
    field_simp
  have hi1 : i * idlEqP p 1 I ≤ 1 := by
    rw [hdegImpl, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast hi.le
  refine ⟨(D p K I ^ i) Q, γ - i * idlEqP p 1 I, hNeInProof, iterateUnitWeight I i hγ, ?_, idealBd hi1 Q (iterateInIdeal I i Q), ?_, ?_⟩
  · exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg i) (valNonneg32 I))
  · clear hi hNeInProof hz hi1
    induction i with
    | zero => exact hs
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact firstOmit hy _ ih
  · refine pderivEqZero5 (p := p) fun v hvAux => ?_
    obtain ⟨⟨l, j⟩, hj⟩ := v
    obtain rfl : l = y.1.1 := hvAux
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    rw [← finsupp34 y.1.1 h0 j hj, ← hI, hk, pow_succ, Module.End.mul_apply, hz, map_zero]
end APF.PPM.WCP.FinsuppWt
end
end

/- P.M58801 → P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver
   直接导入 P.M28689、P.M08473、P.M82888。-/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep naturalInProof_37 : ι → ℕ} {K : Type} [Field K]
variable (p K dep naturalInProof_37) in
/-- 利用通用向量坐标定义从浅层到深层的多项式代数同态。 原名 w357961.w560388.w846893.w401531。-/
def raiseDepth : psIdl K naturalInProof_37 →ₐ[K] psIdl K dep := ev K naturalInProof_37 (Pt.valBd3 (fun l => dep l - naturalInProof_37 l) (aevalId p dep K))
/-- 在导数理想中再取导数理想，两次的阶数界相加。 原名 w357961.w560388.w846893.w067411。-/
theorem idealTrans {c c' : ℝ} {Q R : psIdl K dep} (h : R ∈ idealDep p c Q) : idealDep p c' R ≤ idealDep p (c + c') Q := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨I, hI, rfl⟩
  exact FinsuppWt.idealBd (by linarith) Q (idealDepMem2 h I)
omit [Fintype ι] [DecidableEq ι] in
/-- 深度提升把每个变量送到由深度差确定的素数次幂。 原名 w357961.w560388.w846893.w979181。-/
private theorem raiseVariable [CharP K p] (h : ∀ l, naturalInProof_37 l ≤ dep l) (v : inrE naturalInProof_37) :
    raiseDepth p dep naturalInProof_37 K (X v) = X (FinsuppWt.embedIndex h v) ^ p ^ (dep v.1.1 - naturalInProof_37 v.1.1) := by
  rw [raiseDepth, depEqCoeff, Pt.valBd3, WittVector.iterate_frobenius_coeff, ← FinsuppWt.aevalIdEqZero (p := p) (FinsuppWt.embedIndex h v)]
  rfl
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- 变量的像是末层变量的素数幂，通过两次求值公式化简。 原名 w357961.w560388.w846893.w810456。-/
private theorem groupedVariableImage (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    grpOver p dep K (X l) = X (FinsuppWt.numEqOne h0 l) ^ p ^ (dep l - 1) := by
  rw [grpOver, aeval_X, ← FinsuppWt.aevalIdEqZero (p := p) (FinsuppWt.numEqOne h0 l)]
  rfl
/-- 深度提升保持有界阶导数理想的成员关系。 原名 w357961.w560388.w846893.w930522。-/
theorem raiseDepthIdeal [CharP K p] (h : ∀ l, naturalInProof_37 l ≤ dep l) {c : ℝ} {Q R : psIdl K naturalInProof_37} (hR : R ∈ idealDep p c Q) :
    raiseDepth p dep naturalInProof_37 K R ∈ idealDep p c (raiseDepth p dep naturalInProof_37 K Q) :=
  FinsuppWt.raiseIdeal (raiseVariable h) hR
/-- 由底层多项式构造坐标式与深度提升相容。 原名 w357961.w560388.w846893.w856641。-/
theorem raiseBaseForm [CharP K p] (h : ∀ l, naturalInProof_37 l ≤ dep l) (h0 : ∀ l, 1 ≤ naturalInProof_37 l) (f : MvPolynomial ι K) :
    raiseDepth p dep naturalInProof_37 K (grpOver p naturalInProof_37 K f) = grpOver p dep K f := by
  have : (raiseDepth p dep naturalInProof_37 K).comp (grpOver p naturalInProof_37 K) = grpOver p dep K := by
    refine algHom_ext fun l => ?_
    have he : dep l - naturalInProof_37 l + (naturalInProof_37 l - 1) = dep l - 1 := by
      have := h l
      have := h0 l
      omega
    rw [AlgHom.comp_apply, groupedVariableImage h0, map_pow, raiseVariable h, groupedVariableImage fun l => (h0 l).trans (h l), ← pow_mul, ← pow_add]
    exact congrArg (fun k => X _ ^ p ^ k) he
  exact DFunLike.congr_fun this f
/-- 将指定列的深度减一，得到提升后属于原导数理想的非零齐次式。 原名 w357961.w560388.w846893.w631856。-/
theorem lowerOneDepth [CharP K p] [Infinite K] {y : inrE dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : psIdl K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ smDep2 p dep K 1 γ) (hs : Q ∈ supported K {u : inrE dep | u ≠ y}) :
    ∃ (Q' : psIdl K (Function.update dep y.1.1 y.1.2)) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ smDep2 p _ K 1 γ' ∧ γ' ≤ γ ∧
      raiseDepth p dep _ K Q' ∈ idealDep p 1 Q := by
  obtain ⟨R, γ', hR, hSpanGtCone, hγ', extInProof_16, hRs, hR0Impl⟩ := FinsuppWt.eliminateColumn hy hQ hγ hs
  have hle : ∀ l, Function.update dep y.1.1 y.1.2 l ≤ dep l := fun l => by
    by_cases hl : l = y.1.1
    · rw [hl, Function.update_self]; omega
    · rw [Function.update_of_ne hl]
  obtain ⟨Q', hQ', hQR⟩ := FinsuppWt.descendExponents (raiseVariable hle) hSpanGtCone
    (fun b hb w hw => by
      have hw2Impl := w.2
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self] at hw
        rw [hl] at hw2Impl
        obtain rfl : w = y := Subtype.ext (Prod.ext hl (by omega))
        exact FinsuppWt.omitIffExponent.1 hRs b hb
      · rw [Function.update_of_ne hl] at hw
        omega)
    (fun b hb w => by
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self, ← hy, Nat.add_sub_cancel_left, pow_one]
        exact FinsuppWt.pDvd (hR0Impl w hl) hb
      · rw [Function.update_of_ne hl, Nat.sub_self, pow_zero]
        exact one_dvd _)
  refine ⟨Q', γ', ?_, hQ', hγ', hQR ▸ extInProof_16⟩
  rintro rfl
  exact hR (by rw [← hQR, map_zero])
end APF.PPM.WCP
end
end

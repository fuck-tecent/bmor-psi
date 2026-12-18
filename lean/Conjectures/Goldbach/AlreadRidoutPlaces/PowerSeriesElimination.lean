import Mathlib
import Conjectures.Goldbach.AlreadRationalRadical.WittElimination
import Conjectures.Goldbach.AlreadRidoutPlaces.FilteredWitt
import Conjectures.Goldbach.AlreadRidoutPlaces.PolynomialDerivations

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 利用形式幂级数与坐标子代数，把导数条件转到消去理想。 -/

/- P.M62172 → P.AbcPolynomialMethod.ArtinHasseExponentials.Submodule
   直接导入 P.M28137、P.M62496、P.M42112、P.M21505。-/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
section comm
variable {A : Type} [CommRing A] {T : psIdl A dep}
end comm
variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : ProjH dep →₀ E}
/-- 微分算子的幂落在同一多重次数的算子张成的子空间内。 原名 w357961.w560388.w846893.w402816。-/
theorem powInDegreeSpan (I : ProjH dep) (k : ℕ) :
    D p K I ^ k ∈ Submodule.span K {x | ∃ J : ProjH dep, domDeg p J = k • domDeg p I ∧ x = D p K J} := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, by funext l; simp [domDeg], by rw [pow_zero, depEqOne]⟩
  | succ k ih =>
    rw [pow_succ]
    refine EndFunc.monoSm (s' := {D p K I}) ?_ ih (Submodule.subset_span rfl)
    rintro _ ⟨J, hJImpl, rfl⟩ _ rfl
    rw [mulEqDep]
    refine Submodule.sum_mem _ fun L hL => Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, ?_, rfl⟩)
    rw [succ_nsmul, ← hJImpl]
    simpa using hL
end APF.PPM.WCP
end
end

/- P.M64897 → P.AbcPolynomialMethod.ArtinHasseExponentials.SubalgebraMvPolynomial
   直接导入 P.M62172、P.M19226。-/
section
noncomputable section
namespace APF.PPM.WCP.PolynomialDerivations
open MvPolynomial
section theta
variable {σ K : Type} [DecidableEq σ] [CommRing K]
variable (K) in
/-- 不含指定变量的多项式组成系数子代数。 原名 w357961.w560388.w846893.w425627.w932892。-/
abbrev omitVar (y : σ) : Subalgebra K (MvPolynomial σ K) := supported K {u | u ≠ y}
omit [DecidableEq σ] in
/-- 其余变量都属于这一子代数。 原名 w357961.w560388.w846893.w425627.w301686。-/
theorem otherVarMem {y u : σ} (h : u ≠ y) : (X u : MvPolynomial σ K) ∈ omitVar K y :=
  Algebra.subset_adjoin ⟨u, h, rfl⟩
variable (K) in
/-- 把指定变量单独提出，其他变量并入系数。 原名 w357961.w560388.w846893.w425627.θ。-/
def θ (y : σ) : MvPolynomial σ K →ₐ[K] Polynomial (omitVar K y) :=
  aeval fun u => if h : u = y then Polynomial.X else Polynomial.C ⟨X u, otherVarMem h⟩
variable (K) in
/-- 把一元多项式的自变量代回指定变量。 原名 w357961.w560388.w846893.w425627.ε。-/
def ε (y : σ) : Polynomial (omitVar K y) →ₐ[omitVar K y] MvPolynomial σ K := Polynomial.aeval (X y)
variable {y : σ}
/-- 指定变量在一元表示中成为自变量。 原名 w357961.w560388.w846893.w425627.w229663。-/
theorem splitVar : θ K y (X y) = Polynomial.X := by simp [θ]
/-- 其余变量在一元表示中成为常系数。 原名 w357961.w560388.w846893.w425627.w727853。-/
theorem splitOtherVar {u : σ} (h : u ≠ y) : θ K y (X u) = Polynomial.C ⟨X u, otherVarMem h⟩ := by simp [θ, h]
/-- 系数子代数中的元素变成常多项式。 原名 w357961.w560388.w846893.w425627.w432244。-/
theorem splitCoeff (a : omitVar K y) : θ K y a = Polynomial.C a := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, hu, rfl⟩ := ha; exact splitOtherVar hu
  | algebraMap c => rw [AlgHom.commutes]; rfl
  | add a b ha hb iha ihb => rw [map_add, iha, ihb, ← map_add]; rfl
  | mul a b ha hb iha ihb => rw [map_mul, iha, ihb, ← map_mul]; rfl
omit [DecidableEq σ] in
/-- 代回一元自变量得到原变量。 原名 w357961.w560388.w846893.w425627.w283183。-/
theorem joinVar : ε K y Polynomial.X = X y := Polynomial.aeval_X _
omit [DecidableEq σ] in
/-- 代回常多项式得到原系数。 原名 w357961.w560388.w846893.w425627.w540656。-/
theorem joinCoeff (a : omitVar K y) : ε K y (Polynomial.C a) = a := Polynomial.aeval_C _ _
/-- 多元多项式拆开再代回保持不变。 原名 w357961.w560388.w846893.w425627.w027261。-/
theorem joinSplit (Q : MvPolynomial σ K) : ε K y (θ K y Q) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact (congrArg (ε K y) (splitCoeff (algebraMap K (omitVar K y) c))).trans (joinCoeff _)
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, map_mul, hP]
    by_cases h : u = y
    · rw [h, splitVar, joinVar]
    · rw [splitOtherVar h, joinCoeff]
/-- 一元多项式代回再拆开保持不变。 原名 w357961.w560388.w846893.w425627.w619835。-/
theorem splitJoin (f : Polynomial (omitVar K y)) : θ K y (ε K y f) = f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, joinCoeff, joinVar, splitCoeff, splitVar]
/-- 沿指定变量的偏导数对应一元导数。 原名 w357961.w560388.w846893.w425627.w657986。-/
theorem splitPartial (Q : MvPolynomial σ K) : θ K y (pderiv y Q) = Polynomial.derivative (θ K y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have : θ K y (C c) = Polynomial.C (algebraMap K (omitVar K y) c) := splitCoeff (algebraMap K (omitVar K y) c)
    rw [pderiv_C, map_zero, this, Polynomial.derivative_C]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P u hP =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, hP, Polynomial.derivative_mul]
    by_cases h : u = y
    · rw [h, splitVar, pderiv_X_self, map_one, Polynomial.derivative_X]
    · rw [splitOtherVar h, pderiv_X_of_ne h, map_zero, Polynomial.derivative_C]
/-- 删去指定变量的指数后，单项式属于系数子代数。 原名 w357961.w560388.w846893.w425627.w320522。-/
theorem erasedMonomial (a : σ →₀ ℕ) (c : K) : monomial (a.erase y) c ∈ omitVar K y := by
  rw [monomial_eq]
  refine mul_mem (Subalgebra.algebraMap_mem _ c) (prod_mem fun u hu => pow_mem (otherVarMem ?_) _)
  rw [Finsupp.support_erase] at hu
  exact (Finset.mem_erase.1 hu).1
/-- 按指定变量的指数和剩余单项式拆分。 原名 w357961.w560388.w846893.w425627.w281451。-/
theorem splitMonomial (a : σ →₀ ℕ) (c : K) :
    θ K y (monomial a c) = Polynomial.monomial (a y) ⟨monomial (a.erase y) c, erasedMonomial a c⟩ := by
  have : monomial a c = monomial (a.erase y) c * X y ^ a y := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
  rw [this, map_mul, map_pow, splitVar, ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  exact splitCoeff ⟨_, erasedMonomial a c⟩
end theta
section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
omit [Fact p.Prime] [DecidableEq ι] in
/-- 单坐标指数的权等于重数乘以该变量的权。 原名 w357961.w560388.w846893.w425627.w221478。-/
theorem singleWeight (v : inrE dep) (k : ℕ) : idlEqP p ω (Finsupp.single v k) = k * (ω v.1.1 * natBd p v) := by
  rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul]
omit [DecidableEq ι] in
/-- 指数的权决定单项式所属的齐次分量。 原名 w357961.w560388.w846893.w425627.w636129。-/
theorem monomialOfWeight {a : ProjH dep} {γ : ℝ} (h : idlEqP p ω a = γ) (c : K) : monomial a c ∈ smDep2 p dep K ω γ := by
  classical
  refine depIffSupp2.2 fun b hb => ?_
  rwa [Finset.mem_singleton.1 (support_monomial_subset hb)]
omit [DecidableEq ι] in
/-- 齐次多项式相乘时各项的权相加。 原名 w357961.w560388.w846893.w425627.w351428。-/
theorem productOfWeight {κ : Type} (s : Finset κ) {f : κ → psIdl K dep} {g : κ → ℝ}
    (h : ∀ i ∈ s, f i ∈ smDep2 p dep K ω (g i)) : ∏ i ∈ s, f i ∈ smDep2 p dep K ω (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact monomialOfWeight (a := 0) (map_zero _) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulDep3 (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
omit [DecidableEq ι] in
/-- 元素的权为行权减列权时，行列式的权是对角权之和。 原名 w357961.w560388.w846893.w425627.w044107。-/
theorem determinantWeight {n : ℕ} {M : Matrix (Fin n) (Fin n) (psIdl K dep)} {r c : Fin n → ℝ}
    (h : ∀ i k, M i k ∈ smDep2 p dep K ω (r i - c k)) : M.det ∈ smDep2 p dep K ω (∑ i, (r i - c i)) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hs : ∑ i, (r i - c i) = ∑ i, (r (s i) - c i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp s r]
  rw [hs, Units.smul_def]
  exact zsmul_mem (productOfWeight _ fun i _ => h (s i) i) _
/-- 取一元展开的第 k 个系数，权减少 k 倍变量权。 原名 w357961.w560388.w846893.w425627.w041302。-/
theorem splitCoeffWeight {y : inrE dep} {Q : psIdl K dep} {γ : ℝ} (h : Q ∈ smDep2 p dep K ω γ) (k : ℕ) :
    ((θ K y Q).coeff k : psIdl K dep) ∈ smDep2 p dep K ω (γ - k * (ω y.1.1 * natBd p y)) := by
  rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [splitMonomial, Polynomial.coeff_monomial_apply]
  split_ifs with hk
  · refine monomialOfWeight ?_ _
    rw [← depIffSupp2.1 h a ha, ← hk, ← singleWeight, eq_sub_iff_add_eq, ← mLeAdd, Finsupp.erase_add_single]
  · exact zero_mem _
end degree
end APF.PPM.WCP.PolynomialDerivations
end
end

/- P.M53441 → P.AbcPolynomialMethod.ArtinHasseExponentials.Conj
   直接导入 P.M64897。-/
section
noncomputable section
namespace APF.PPM.WCP.PolynomialDerivations
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
section ring
variable {K : Type} [CommRing K] {y : inrE dep}
/-- 一阶坐标算子满足乘积求导法则。 原名 w357961.w560388.w846893.w425627.w240751。-/
theorem firstLeibniz (x : inrE dep) (Q R : psIdl K dep) :
    D p K (Finsupp.single x 1) (Q * R) = Q * D p K (Finsupp.single x 1) R + R * D p K (Finsupp.single x 1) Q := by
  rw [finsuppEqInr x (Q * R), finsuppEqInr x Q, finsuppEqInr x R, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pderiv_mul]
  ring
omit [Fintype ι] in
/-- 对任意变量施加一阶算子后，结果不含指定末坐标。 原名 w357961.w560388.w846893.w425627.w063160。-/
theorem firstVarMem (hy : y.1.2 + 1 = dep y.1.1) (x u : inrE dep) :
    D p K (Finsupp.single x 1) (X u) ∈ omitVar K y := by
  refine supported_mono ?_ (finsupp18 x u).2.2
  rintro t ⟨h1, h2⟩ rfl
  have := u.2
  rw [← h1] at this
  omega
/-- 一阶算子保持不含指定末坐标的子代数。 原名 w357961.w560388.w846893.w425627.w931861。-/
theorem firstPreserves (hy : y.1.2 + 1 = dep y.1.1) (x : inrE dep) {a : psIdl K dep} (ha : a ∈ omitVar K y) :
    D p K (Finsupp.single x 1) a ∈ omitVar K y := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, -, rfl⟩ := ha; exact firstVarMem hy x u
  | algebraMap c =>
    rw [finsuppEqInr]
    exact sum_mem fun u _ => by rw [algebraMap_eq, pderiv_C, mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [firstLeibniz]; exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)
/-- 末坐标对应的一阶算子就是普通偏导。 原名 w357961.w560388.w846893.w425627.w140227。-/
theorem lastPartial (hy : y.1.2 + 1 = dep y.1.1) (Q : psIdl K dep) : D p K (Finsupp.single y 1) Q = pderiv y Q := by
  rw [finsuppEqInr, Finset.sum_eq_single y, (finsupp18 y y).1 rfl, one_mul]
  · intro u _ hu
    rw [(finsupp18 y u).2.1, zero_mul]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have h1 : u.1.1 = y.1.1 := not_not.1 h1
    have := u.2
    rw [h1] at this
    exact hu (Subtype.ext (Prod.ext h1 (by omega)))
  · simp
variable (K y) in
/-- 借助一元表示把线性算子转到一元多项式上。 原名 w357961.w560388.w846893.w425627.conj。-/
def conj (E : Module.End K (psIdl K dep)) : Polynomial (omitVar K y) →+ Polynomial (omitVar K y) :=
  AddMonoidHom.mk' (fun f => θ K y (E (ε K y f))) fun f g => by rw [map_add, map_add, map_add]
omit [Fintype ι] in
/-- 展开共轭算子在多项式上的作用。 原名 w357961.w560388.w846893.w425627.v722547。-/
theorem conjApply (E : Module.End K (psIdl K dep)) (f : Polynomial (omitVar K y)) :
    conj K y E f = θ K y (E (ε K y f)) := rfl
omit [Fintype ι] in
/-- 共轭算子的迭代对应原算子的幂。 原名 w357961.w560388.w846893.w425627.w656520。-/
theorem conjIterate (E : Module.End K (psIdl K dep)) (i : ℕ) (Q : psIdl K dep) :
    (conj K y E)^[i] (θ K y Q) = θ K y ((E ^ i) Q) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, conjApply, joinSplit, pow_succ', Module.End.mul_apply]
/-- 一阶算子共轭后满足乘积法则和系数限制。 原名 w357961.w560388.w846893.w425627.w156745。-/
theorem conjFirst (hy : y.1.2 + 1 = dep y.1.1) (x : inrE dep) : PolynomialDerivationRules (conj K y (D p K (Finsupp.single x 1))) where
  mul f g := by
    rw [conjApply, conjApply, conjApply, map_mul, firstLeibniz, map_add, map_mul, map_mul, splitJoin, splitJoin]
  const a := ⟨⟨_, firstPreserves hy x a.2⟩, by rw [conjApply, joinCoeff]; exact splitCoeff ⟨_, firstPreserves hy x a.2⟩⟩
  var := ⟨⟨_, firstVarMem hy x y⟩, by rw [conjApply, joinVar]; exact splitCoeff ⟨_, firstVarMem hy x y⟩⟩
/-- 迭代作用时齐次权按算子权逐次递减。 原名 w357961.w560388.w846893.w425627.w627884。-/
theorem iterateWeight {ω : ι → ℝ} {γ : ℝ} {Q : psIdl K dep} (h : Q ∈ smDep2 p dep K ω γ) (I : ProjH dep) (i : ℕ) :
    (D p K I ^ i) Q ∈ smDep2 p dep K ω (γ - i * idlEqP p ω I) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact depMem10 I ih
omit [Fintype ι] [DecidableEq ι] in
/-- 每一列最末坐标的归一化权等于一。 原名 w357961.w560388.w846893.w425627.w857396。-/
theorem lastUnitWeight (hy : y.1.2 + 1 = dep y.1.1) : natBd p y = 1 := by
  rw [natBd, hy, div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
/-- 多重次数扩大 k 倍时，加权次数也扩大 k 倍。 原名 w357961.w560388.w846893.w425627.w148246。-/
theorem scaledWeight {ω : ι → ℝ} {I J : ProjH dep} {k : ℕ} (h : domDeg p J = k • domDeg p I) :
    idlEqP p ω J = k * idlEqP p ω I := by
  rw [depE, depE, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  ring
end ring
variable {K : Type} [Field K] [Infinite K]
/-- 迭代的总权不超过给定界时，结果落在相应导数生成的理想内。 原名 w357961.w560388.w846893.w425627.w796004。-/
theorem iterateInSpan (I : ProjH dep) (i : ℕ) {c : ℝ} (h : i * idlEqP p 1 I ≤ c) (Q : psIdl K dep) :
    (D p K I ^ i) Q ∈ Ideal.span {x | ∃ J : ProjH dep, idlEqP p 1 J ≤ c ∧ x = D p K J Q} := by
  have hE := powInDegreeSpan (p := p) (K := K) I i
  generalize D p K I ^ i = E at hE
  induction hE using Submodule.span_induction with
  | mem E hE =>
    obtain ⟨J, hJImpl, rfl⟩ := hE
    exact Ideal.subset_span ⟨J, (scaledWeight hJImpl).trans_le h, rfl⟩
  | zero => exact zero_mem _
  | add E E' _ _ hE hEImpl => exact add_mem hE hEImpl
  | smul a E _ hE =>
    rw [LinearMap.smul_apply, smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ hE
/-- 在正特征下，用前一坐标算子的素数次幂实现末坐标偏导。 原名 w357961.w560388.w846893.w425627.v263823。-/
theorem previousRoot [CharP K p] {y : inrE dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) :
    ∃ x : inrE dep, natBd p x * p = 1 ∧ ∀ Q : psIdl K dep, (D p K (Finsupp.single x 1) ^ p) Q = pderiv y Q := by
  obtain ⟨⟨l, j⟩, hj⟩ := y
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy0
  refine ⟨⟨(l, j), by dsimp only at hj ⊢; omega⟩, ?_, fun Q => ?_⟩
  · have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hy' : j + 1 + 1 = dep l := hy
    change (p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l * p = 1
    rw [← hy', div_mul_eq_mul_div, ← pow_succ, div_self (pow_ne_zero _ hp)]
  · rw [finsupp21 l j 1 hj]
    exact lastPartial hy Q
end APF.PPM.WCP.PolynomialDerivations
end
end

/- P.M81211 → P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep
   直接导入 P.M28137。-/
section
noncomputable section
namespace APF.PPM.WCP.SigDep
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {naturalInProof_37 : κ → ℕ} {K : Type} [CommRing K]
variable {φ : κ → ι} (h : ∀ k, naturalInProof_37 k = dep (φ k))
variable {ω : ι → ℝ} {γ γ' : ℝ} {Q : psIdl K dep}
variable [DecidableEq ι] {n : ℕ} {T : Finset ι}
/-- 点处的滤过随实参数单调增加。 原名 w357961.w560388.w846893.w270500.w543727。-/
theorem filtrationMono (y : Pt p ι K) : Monotone (dep10 dep K n T y).F :=
  fun _ _ hx _ hQ => WVD.monotoneMvP (R := K) (fun v : inrE dep => -(dep3 p n T v : ℤ)) hx hQ
/-- 所有基域常数都属于零级滤过。 原名 w357961.w560388.w846893.w270500.w850413。-/
theorem scalarAtZero (y : Pt p ι K) (c : K) : algebraMap K (psIdl K dep) c ∈ (dep10 dep K n T y).F 0 := by
  show algIndepEqZero dep K y (algebraMap K (psIdl K dep) c) ∈ (WVD.mvP14 K fun v : inrE dep => -(dep3 p n T v : ℤ)).F 0
  rw [AlgHom.commutes]
  exact WVD.mvPMem _ c
/-- 把点处负级滤过的条件换成平移后的权下界。 原名 w357961.w560388.w846893.w270500.w715585。-/
theorem translateAtLevel (hn : ∀ l, dep l ≤ n) {y : Pt p ι K} {s : ℕ} (hQ : Q ∈ (dep10 dep K n T y).F (-s)) :
    algIndepEqZero dep K y Q ∈ smDep3 p dep K (valLtOne2 T) (s * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine depIffSupp3.2 fun a ha => ?_
  have h1 : s ≤ Finsupp.weight (dep3 p n T) a := WVD.negativeLevelIff.1 hQ a ha
  have h2 : (s : ℝ) ≤ (Finsupp.weight (dep3 p n T) a : ℕ) := by exact_mod_cast h1
  rw [div_le_iff₀ (by positivity), ← finsuppEqPow hn]
  gcongr
variable [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}
omit [Fintype ι] in
/-- 代入单项式后平移，所得多项式的权下界由原指数给出。 原名 w357961.w560388.w846893.w270500.w368468。-/
theorem monomialAtLevel (hn : ∀ l, dep l ≤ m + 1) {y : Pt p ι K} {η : Pt p κ (psIdl K dep)}
    (hη : ∀ l, WVD.AnalyticAtH (dep10 dep K (m + 1) T y) (-1) m (η l)) (I : ProjH fun _ : κ => m + 1) :
    algIndepEqZero dep K y (ev K _ η (monomial I 1)) ∈ smDep3 p dep K (valLtOne2 T) (idlEqP p 1 I) := by
  classical
  rw [sum14]
  refine translateAtLevel hn (depMem7 _ (filtrationMono y) (scalarAtZero y) (g := fun _ => -1)
    (fun l j hj => hη l j (Nat.lt_succ_iff.1 hj)) fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp
end APF.PPM.WCP.SigDep
end
end

import Mathlib
import Conjectures.Goldbach.AlreadRidoutPlaces.WeightedCoefficients

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 对消去理想检验乘法封闭性与次数条件。 -/

/- P.M29490 → P.AbcPolynomialMethod.DerivativeIdealElimination.Ideal
   直接导入 P.M58536。-/
section
noncomputable section
namespace Arithmetic.Roth.SumPairWittMulTheory
open APF APF.PPM.WCP MvPolynomial
section wittMulInProof
variable (p : ℕ) [Fact p.Prime]
/-- 对一列变量按层数赋素数幂次，另一列赋零。 原名 w439130.v447140.w634088.w049290。-/
def columnDegree (b : Fin 2) : Fin 2 × ℕ → ℕ := fun x => if x.1 = b then p ^ x.2 else 0
/-- 计算鬼分量展开中第 i 项的加权次数。 原名 w439130.v447140.w634088.w463479。-/
theorem ghostSummandWeight {σ : Type} (w : σ → ℕ) (f : MvPolynomial σ ℤ) (e i m : ℕ) (hi : i ≤ m)
    (hf : IsWeightedHomogeneous w f (e * p ^ i)) :
    IsWeightedHomogeneous w (C ((p : ℤ) ^ i) * f ^ p ^ (m - i)) (e * p ^ m) := by
  have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul (hf.pow (p ^ (m - i)))
  convert h using 1
  rw [smul_eq_mul, zero_add, ← mul_assoc, mul_comm (p ^ (m - i)) e, mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
/-- 用各项共同的权证明鬼分量和式齐次。 原名 w439130.v447140.w634088.w609354。-/
theorem ghostSumWeight {σ : Type} (w : σ → ℕ) (f : ℕ → MvPolynomial σ ℤ) (e m : ℕ)
    (hf : ∀ i ≤ m, IsWeightedHomogeneous w (f i) (e * p ^ i)) :
    IsWeightedHomogeneous w (∑ i ∈ Finset.range (m + 1), C ((p : ℤ) ^ i) * f i ^ p ^ (m - i)) (e * p ^ m) := by
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact ghostSummandWeight p w (f i) e i m hi' (hf i hi')
/-- 在列坐标上重命名后，计算向量多项式的单列权。 原名 w439130.v447140.w634088.w974186。-/
theorem renamedWittWeight (b c : Fin 2) (m : ℕ) :
    IsWeightedHomogeneous (columnDegree p b) (rename (Prod.mk c) (wittPolynomial p ℤ m))
      ((if c = b then 1 else 0) * p ^ m) := by
  have h := ghostSumWeight p (columnDegree p b) (fun i => X (c, i)) (if c = b then 1 else 0) m
    (fun i _ => by
      convert isWeightedHomogeneous_X ℤ (columnDegree p b) (c, i) using 1
      simp only [columnDegree]
      split_ifs <;> simp)
  convert h using 1
  simp [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul, map_pow]
/-- 向量乘法第 m 坐标对任一列按 p 的 m 次幂齐次。 原名 w439130.v447140.w634088.w362952。-/
theorem wittProductWeight (b : Fin 2) (m : ℕ) :
    IsWeightedHomogeneous (columnDegree p b) (WittVector.wittMul p m) (p ^ m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have hprop := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) m
  conv at hprop => lhs; rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, Finset.sum_range_succ]
  simp only [map_mul, bind₁_C_right, bind₁_X_right, map_pow, Nat.sub_self, pow_zero, pow_one] at hprop
  have hA := renamedWittWeight p b 0 m
  have hB := renamedWittWeight p b 1 m
  have hAB : IsWeightedHomogeneous (columnDegree p b)
      (rename (Prod.mk 0) (wittPolynomial p ℤ m) * rename (Prod.mk 1) (wittPolynomial p ℤ m)) (p ^ m) := by
    convert hA.mul hB using 1
    fin_cases b <;> simp
  have hS : IsWeightedHomogeneous (columnDegree p b)
      (∑ i ∈ Finset.range m, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (m - i)) (p ^ m) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := ghostSummandWeight p (columnDegree p b) (WittVector.wittMul p i) 1 i m hi'.le
      (by rw [one_mul]; exact ih i hi')
    rwa [one_mul] at this
  have hT : IsWeightedHomogeneous (columnDegree p b) (C ((p : ℤ) ^ m) * WittVector.wittMul p m) (p ^ m) := by
    have heq : C ((p : ℤ) ^ m) * WittVector.wittMul p m =
        rename (Prod.mk 0) (wittPolynomial p ℤ m) * rename (Prod.mk 1) (wittPolynomial p ℤ m) -
          ∑ i ∈ Finset.range m, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (m - i) := by
      rw [← hprop]
      simp [WittVector.wittMul]
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hAB hS
  intro a ha
  apply hT
  rw [coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) ha
/-- 乘法多项式第 j 坐标的任一项在左列的权之和为 p 的 j 次幂。 原名 w439130.v447140.w634088.w316031。-/
theorem leftWeightSum {j : ℕ} {a : Fin 2 × ℕ →₀ ℕ} (ha : a ∈ (WittVector.wittMul p j).support) :
    ∑ x ∈ a.support, a x * columnDegree p 0 x = p ^ j := by
  have h := wittProductWeight p 0 j (mem_support_iff.mp ha)
  rw [Finsupp.weight_apply, Finsupp.sum] at h
  simpa only [smul_eq_mul] using h
/-- 用单项式的左列总权控制某个非零指数的贡献。 原名 w439130.v447140.w634088.w361328。-/
theorem singleExponentBound {j : ℕ} {a : Fin 2 × ℕ →₀ ℕ} (ha : a ∈ (WittVector.wittMul p j).support) {i : ℕ}
    (hi : a (0, i) ≠ 0) : a (0, i) * p ^ i ≤ p ^ j := by
  rw [← leftWeightSum p ha]
  have hmem : ((0 : Fin 2), i) ∈ a.support := Finsupp.mem_support_iff.mpr hi
  have := Finset.single_le_sum (f := fun x => a x * columnDegree p 0 x) (fun _ _ => Nat.zero_le _) hmem
  simpa [columnDegree] using this
/-- 由同底素数幂之间的大小关系反推层号关系。 原名 w439130.v447140.w634088.w463476。-/
theorem levelFromPower {i j : ℕ} (h : p ^ i ≤ p ^ j) : i ≤ j := by
  by_contra hij
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1 : p ^ (j + 1) ≤ p ^ i := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 0 < p ^ j := pow_pos (by omega) j
  have h5 : p ^ j < p ^ (j + 1) := by rw [pow_succ]; nlinarith
  omega
end wittMulInProof
section Product
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
/-- 取乘法多项式中不含左列第 j 坐标的各项。 原名 w439130.v447140.w634088.w486204。-/
def lowerProductTerms (p : ℕ) [Fact p.Prime] (j : ℕ) : Finset (Fin 2 × ℕ →₀ ℕ) :=
  (WittVector.wittMul p j).support.filter fun a => a (0, j) = 0
/-- 将两个向量的坐标同时代入一个整系数单项式。 原名 w439130.v447140.w634088.w665342。-/
def evalPairTerm (l U : WittVector p S) (a : Fin 2 × ℕ →₀ ℕ) (c : ℤ) : S :=
  aeval (Function.uncurry ![l.coeff, U.coeff]) (monomial a c)
/-- 从含左列第 j 坐标的单项式中提出该坐标。 原名 w439130.v447140.w634088.w507795。-/
theorem extractLeftCoordinate {j : ℕ} {a : Fin 2 × ℕ →₀ ℕ} (ha : a ∈ (WittVector.wittMul p j).support)
    (hj : a (0, j) ≠ 0) (c : ℤ) (l l' U : WittVector p S) :
    evalPairTerm l U a c = l.coeff j * evalPairTerm l' U (a - Finsupp.single (0, j) 1) c := by
  have hp := (Fact.out : p.Prime).two_le
  have hpj : 0 < p ^ j := pow_pos (by omega) j
  have hle := singleExponentBound p ha hj
  have h1 : a (0, j) = 1 := by
    have : a (0, j) * p ^ j ≤ 1 * p ^ j := by rw [one_mul]; exact hle
    have := Nat.le_of_mul_le_mul_right this hpj
    omega
  have h0 : ∀ i, i ≠ j → a (0, i) = 0 := by
    intro i hij
    by_contra hi
    have hsub : ({((0 : Fin 2), j), (0, i)} : Finset (Fin 2 × ℕ)) ⊆ a.support := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finsupp.mem_support_iff.mpr hj
      · exact Finsupp.mem_support_iff.mpr hi
    have hNeInProof : ((0 : Fin 2), j) ≠ (0, i) := fun h => hij (congrArg Prod.snd h).symm
    have := Finset.sum_le_sum_of_subset (f := fun x => a x * columnDegree p 0 x) hsub
    rw [Finset.sum_pair hNeInProof, leftWeightSum p ha] at this
    simp only [columnDegree, if_true, h1, one_mul] at this
    have : 1 ≤ a (0, i) * p ^ i := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hi (pow_pos (by omega) i).ne')
    omega
  have hsplit : a = Finsupp.single (0, j) 1 + (a - Finsupp.single (0, j) 1) := by
    ext x
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  have hmonImpl : monomial a c = X ((0 : Fin 2), j) * monomial (a - Finsupp.single (0, j) 1) c := by
    rw [X, monomial_mul, one_mul, ← hsplit]
  rw [evalPairTerm, evalPairTerm, hmonImpl, map_mul, aeval_X, aeval_monomial, aeval_monomial]
  congr 1
  refine congrArg _ (Finsupp.prod_congr fun x hx => ?_)
  obtain ⟨b, i⟩ := x
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases hb with rfl | rfl
  · exfalso
    rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply] at hx
    by_cases hij : i = j
    · subst hij; simp [h1] at hx
    · rw [h0 i hij] at hx; simp at hx
  · rfl
/-- 若左列较低层坐标全为零，则剩余低层项求值为零。 原名 w439130.v447140.w634088.w758724。-/
theorem lowerTermZero {j : ℕ} {a : Fin 2 × ℕ →₀ ℕ} (ha : a ∈ (WittVector.wittMul p j).support)
    (hj : a (0, j) = 0) (c : ℤ) (l U : WittVector p S) (hl : ∀ i < j, l.coeff i = 0) : evalPairTerm l U a c = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ a.support, x.1 = 0 := by
    by_contra h
    push_neg at h
    have hw := leftWeightSum p ha
    rw [Finset.sum_eq_zero (fun x hx => by simp [columnDegree, h x hx])] at hw
    exact (pow_pos (by omega : 0 < p) j).ne' hw.symm
  obtain ⟨b, i⟩ := x
  simp only at hx0
  subst hx0
  have hai : a (0, i) ≠ 0 := Finsupp.mem_support_iff.mp hx
  have hpi : p ^ i ≤ a (0, i) * p ^ i := by
    simpa using Nat.mul_le_mul_right (p ^ i) (Nat.one_le_iff_ne_zero.mpr hai)
  have hij : i ≤ j := levelFromPower p (le_trans hpi (singleExponentBound p ha hai))
  have hij' : i < j := lt_of_le_of_ne hij (fun h => hai (h ▸ hj))
  rw [evalPairTerm, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero hx, mul_zero]
  show l.coeff i ^ a (0, i) = 0
  rw [hl i hij', zero_pow hai]
/-- 迭代移位后的单位向量仅在目标层取值一。 原名 w439130.v447140.w634088.w236752。-/
theorem shiftedOne (j i : ℕ) :
    ((⇑(WittVector.verschiebung : WittVector p S →+ WittVector p S))^[j] 1).coeff i = if i = j then 1 else 0 := by
  induction j generalizing i with
  | zero =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · have h1 := WittVector.one_coeff_eq_of_pos (p := p) (R := S) i hi
      simp [h1, hi.ne']
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases i with _ | i
    · simp [WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ, ih]
      simp
/-- 移位单位与另一向量相乘，其目标层等于另一向量首坐标的幂。 原名 w439130.v447140.w634088.w132066。-/
theorem shiftedProduct [CharP S p] (j : ℕ) (U : WittVector p S) :
    ((⇑(WittVector.verschiebung : WittVector p S →+ WittVector p S))^[j] 1 * U).coeff j = U.coeff 0 ^ p ^ j := by
  induction j generalizing U with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← WittVector.verschiebung_mul_frobenius, WittVector.verschiebung_coeff_succ,
      ih, WittVector.coeff_frobenius_charP, ← pow_mul, ← pow_succ']
/-- 将乘积第 j 坐标写成左列同层坐标乘首项幂，再加低层项之和。 原名 w439130.v447140.w634088.w529834。-/
theorem productCoordinate [CharP S p] (l U : WittVector p S) (j : ℕ) :
    (l * U).coeff j = l.coeff j * U.coeff 0 ^ p ^ j +
      ∑ a ∈ lowerProductTerms p j, evalPairTerm l U a ((WittVector.wittMul p j).coeff a) := by
  classical
  set c : S := ∑ a ∈ (WittVector.wittMul p j).support.filter (fun a => ¬ a (0, j) = 0),
    evalPairTerm 0 U (a - Finsupp.single (0, j) 1) ((WittVector.wittMul p j).coeff a) with hc
  have key : ∀ l' : WittVector p S, (l' * U).coeff j = l'.coeff j * c +
      ∑ a ∈ lowerProductTerms p j, evalPairTerm l' U a ((WittVector.wittMul p j).coeff a) := by
    intro l'
    rw [WittVector.mul_coeff, WittVector.peval]
    conv_lhs => rw [MvPolynomial.as_sum (WittVector.wittMul p j), map_sum,
      ← Finset.sum_filter_add_sum_filter_not _ (fun a => a (0, j) = 0)]
    rw [add_comm, hc, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a ha => ?_) rfl
    rw [Finset.mem_filter] at ha
    exact extractLeftCoordinate ha.1 ha.2 _ l' 0 U
  have h0 : ∑ a ∈ lowerProductTerms p j, evalPairTerm ((⇑(WittVector.verschiebung : WittVector p S →+ WittVector p S))^[j] 1)
      U a ((WittVector.wittMul p j).coeff a) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [lowerProductTerms, Finset.mem_filter] at ha
    exact lowerTermZero ha.1 ha.2 _ _ U
      (fun i hi => by rw [shiftedOne, if_neg hi.ne])
  have hV := key ((⇑(WittVector.verschiebung : WittVector p S →+ WittVector p S))^[j] 1)
  rw [h0, add_zero, shiftedProduct, shiftedOne, if_pos rfl, one_mul] at hV
  rw [key l, ← hV]
end Product
section Ideal
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {n : ℕ}
/-- 以 p 的层数次幂为权计算单列坐标指数的整数权。 原名 w439130.v447140.w634088.w629505。-/
def digitWeight (p n : ℕ) (a : ProjH (fun _ : Unit => n)) : ℕ :=
  Finsupp.weight (fun v : inrE (fun _ : Unit => n) => p ^ v.1.2) a
/-- 将向量各层按指数乘方并取有限乘积。 原名 w439130.v447140.w634088.w059431。-/
def digitMonomial (n : ℕ) (f : WittVector p S) (a : ProjH (fun _ : Unit => n)) : S := a.prod fun v e => f.coeff v.1.2 ^ e
/-- 用整数权至少为给定值的坐标单项式生成理想。 原名 w439130.v447140.w634088.w754994。-/
def weightIdeal (n : ℕ) (f : WittVector p S) (w : ℕ) : Ideal S :=
  Submodule.span S {r | ∃ a, w ≤ digitWeight p n a ∧ r = digitMonomial n f a}
/-- 指数相加时单列整数权相加。 原名 w439130.v447140.w634088.w215898。-/
theorem digitWeightAdd (a b : ProjH (fun _ : Unit => n)) :
    digitWeight p n (a + b) = digitWeight p n a + digitWeight p n b := by
  unfold digitWeight; exact map_add _ a b
/-- 单坐标幂的整数权等于指数乘该坐标的层权。 原名 w439130.v447140.w634088.w999492。-/
theorem digitWeightSingle (v : inrE (fun _ : Unit => n)) (e : ℕ) :
    digitWeight p n (Finsupp.single v e) = e * p ^ v.1.2 := by
  unfold digitWeight
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul]
/-- 指数相加对应两个坐标单项式相乘。 原名 w439130.v447140.w634088.w390624。-/
theorem digitMonomialAdd (f : WittVector p S) (a b : ProjH (fun _ : Unit => n)) :
    digitMonomial n f (a + b) = digitMonomial n f a * digitMonomial n f b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
/-- 零指数的坐标单项式等于一。 原名 w439130.v447140.w634088.w201518。-/
theorem digitMonomialZero (f : WittVector p S) : digitMonomial n f 0 = 1 := Finsupp.prod_zero_index
/-- 单点指数给出相应层坐标的幂。 原名 w439130.v447140.w634088.w101849。-/
theorem digitMonomialSingle (f : WittVector p S) (v : inrE (fun _ : Unit => n)) (e : ℕ) :
    digitMonomial n f (Finsupp.single v e) = f.coeff v.1.2 ^ e :=
  Finsupp.prod_single_index (pow_zero _)
/-- 零权下界对应的理想包含任意环元素。 原名 w439130.v447140.w634088.w931865。-/
theorem weightZeroMem (f : WittVector p S) (x : S) : x ∈ weightIdeal (p := p) n f 0 := by
  have h1 : (1 : S) ∈ weightIdeal (p := p) n f 0 := Submodule.subset_span ⟨0, Nat.zero_le _, (digitMonomialZero f).symm⟩
  simpa using Ideal.mul_mem_left _ x h1
/-- 提高权下界只会缩小相应的理想。 原名 w439130.v447140.w634088.w619074。-/
theorem idealAntitone (f : WittVector p S) {w w' : ℕ} (h : w ≤ w') :
    weightIdeal (p := p) n f w' ≤ weightIdeal n f w :=
  Submodule.span_mono fun _ ⟨a, ha, hr⟩ => ⟨a, le_trans h ha, hr⟩
/-- 向量第 j 坐标的幂属于其整数权对应的理想。 原名 w439130.v447140.w634088.w235800。-/
theorem coordinatePowerMem (f : WittVector p S) {j : ℕ} (hj : j < n) (e : ℕ) :
    f.coeff j ^ e ∈ weightIdeal (p := p) n f (e * p ^ j) :=
  Submodule.subset_span ⟨Finsupp.single ⟨((), j), hj⟩ e, (digitWeightSingle (p := p) ⟨((), j), hj⟩ e).ge,
    (digitMonomialSingle f ⟨((), j), hj⟩ e).symm⟩
/-- 两个元素相乘后满足权下界相加所得的理想条件。 原名 w439130.v447140.w634088.w600329。-/
theorem idealMul (f : WittVector p S) {w w' : ℕ} {x y : S} (hx : x ∈ weightIdeal (p := p) n f w)
    (hy : y ∈ weightIdeal (p := p) n f w') : x * y ∈ weightIdeal (p := p) n f (w + w') := by
  refine Submodule.span_induction (p := fun x _ => x * y ∈ weightIdeal (p := p) n f (w + w')) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩
    refine Submodule.span_induction (p := fun y _ => digitMonomial n f a * y ∈ weightIdeal (p := p) n f (w + w'))
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨a + b, by rw [digitWeightAdd]; omega, (digitMonomialAdd f a b).symm⟩
    · simp
    · intro y z _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
    · intro r y _ h; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r h
  · simp
  · intro x z _ _ h1 h2; rw [add_mul]; exact add_mem h1 h2
  · intro r x _ h; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r h
/-- 取 k 次幂时，理想的权下界可取原下界的 k 倍。 原名 w439130.v447140.w634088.w730450。-/
theorem idealPow (f : WittVector p S) {w : ℕ} {x : S} (hx : x ∈ weightIdeal (p := p) n f w) (k : ℕ) :
    x ^ k ∈ weightIdeal (p := p) n f (k * w) := by
  induction k with
  | zero => rw [zero_mul]; exact weightZeroMem f _
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact idealMul f ih hx
/-- 有限乘积的理想权下界可取各因子权下界的和。 原名 w439130.v447140.w634088.w548180。-/
theorem idealProduct {ι : Type} (f : WittVector p S) (s : Finset ι) (g : ι → S) (w : ι → ℕ)
    (h : ∀ i ∈ s, g i ∈ weightIdeal (p := p) n f (w i)) : ∏ i ∈ s, g i ∈ weightIdeal (p := p) n f (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightZeroMem (p := p) (n := n) f 1
  | insert c s hc ih =>
    rw [Finset.prod_insert hc, Finset.sum_insert hc]
    exact idealMul f (h c (Finset.mem_insert_self c s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 乘以统一的素数幂后把归一化权化为整数权。 原名 w439130.v447140.w634088.w110582。-/
theorem normalizeDigitWeight (hn : 1 ≤ n) (a : ProjH (fun _ : Unit => n)) :
    idlEqP p (1 : Unit → ℝ) a * (p : ℝ) ^ (n - 1) = (digitWeight p n a : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold idlEqP digitWeight
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [natBd, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.add_sub_cancel]
  field_simp
  ring
/-- 对整数阶数，消失理想等于换算后对应的整数权理想。 原名 w439130.v447140.w634088.w556140。-/
theorem orderIdealAsWeight {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} (hn : 1 ≤ n) (f : WittVector p (psIdl K dep))
    (t : ℕ) : orderIdeal p K dep n f t = weightIdeal n f (t * p ^ (n - 1)) := by
  classical
  have hpos : (0 : ℝ) < (p : ℝ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have hdegImpl : ∀ a : ProjH (fun _ : Unit => n), (t : ℝ) ≤ idlEqP p 1 a ↔ t * p ^ (n - 1) ≤ digitWeight p n a := by
    intro a
    have h := normalizeDigitWeight (p := p) hn a
    constructor
    · intro ht
      have := mul_le_mul_of_nonneg_right ht hpos.le
      rw [h] at this
      exact_mod_cast this
    · intro hw
      by_contra hlt
      push_neg at hlt
      have := mul_lt_mul_of_pos_right hlt hpos
      rw [h] at this
      have hw' : ((t * p ^ (n - 1) : ℕ) : ℝ) ≤ digitWeight p n a := by exact_mod_cast hw
      push_cast at hw'
      linarith
  have logHeightLeFinrank : ∀ a : ProjH (fun _ : Unit => n), ev K (fun _ : Unit => n) (fun _ => f) (monomial a 1) = digitMonomial n f a := by
    intro a
    rw [ev, aeval_monomial, map_one, one_mul]
    rfl
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    intro r hr
    obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.mp hr
    rw [AlgHom.toLinearMap_apply]
    have hP' : P ∈ Submodule.span K ((fun a => monomial a (1 : K)) '' {a | (t : ℝ) ≤ idlEqP p 1 a}) := by
      rw [← restrictSupport_eq_span]; exact hP
    refine Submodule.span_induction (p := fun P _ => ev K (fun _ : Unit => n) (fun _ => f) P ∈ weightIdeal n f
      (t * p ^ (n - 1))) ?_ ?_ ?_ ?_ hP'
    · rintro _ ⟨a, ha, rfl⟩
      rw [logHeightLeFinrank]
      exact Submodule.subset_span ⟨a, (hdegImpl a).mp ha, rfl⟩
    · simp
    · intro x y _ _ h1 h2; rw [map_add]; exact add_mem h1 h2
    · intro c x _ h; rw [map_smul]; exact Submodule.smul_of_tower_mem _ c h
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    refine Ideal.subset_span (Submodule.mem_map.mpr ⟨monomial a 1, ?_, ?_⟩)
    · show monomial a 1 ∈ restrictSupport K {a | (t : ℝ) ≤ idlEqP p 1 a}
      rw [restrictSupport_eq_span]
      exact Submodule.subset_span ⟨a, (hdegImpl a).mpr ha, rfl⟩
    · rw [AlgHom.toLinearMap_apply, logHeightLeFinrank]
end Ideal
section Transfer
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [CharP S p] {n : ℕ}
/-- 乘入足够高的首坐标幂，使一个因子的坐标落入乘积向量的权理想。 原名 w439130.v447140.w634088.w252426。-/
theorem factorCoordinate (l U : WittVector p S) {j : ℕ} (hj : j < n) :
    U.coeff 0 ^ ((j + 1) * p ^ j) * l.coeff j ∈ weightIdeal n (l * U) (p ^ j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hF : (l * U).coeff j ∈ weightIdeal n (l * U) (p ^ j) := by
    simpa using coordinatePowerMem (l * U) hj 1
  have hlowImpl : ∀ a ∈ lowerProductTerms p j, U.coeff 0 ^ (j * p ^ j) *
      evalPairTerm l U a ((WittVector.wittMul p j).coeff a) ∈ weightIdeal n (l * U) (p ^ j) := by
    intro a ha
    rw [lowerProductTerms, Finset.mem_filter] at ha
    have hw := leftWeightSum p ha.1
    have hu : U.coeff 0 ^ (j * p ^ j) = ∏ x ∈ a.support, (U.coeff 0 ^ (j * columnDegree p 0 x)) ^ a x := by
      rw [← hw, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [← pow_mul]
      congr 1
      ring
    rw [evalPairTerm, aeval_monomial, Finsupp.prod, hu, mul_left_comm, ← Finset.prod_mul_distrib]
    refine Ideal.mul_mem_left _ _ ?_
    have hmem := idealProduct (n := n) (l * U) a.support
      (fun x => (U.coeff 0 ^ (j * columnDegree p 0 x)) ^ a x * Function.uncurry ![l.coeff, U.coeff] x ^ a x)
      (fun x => a x * columnDegree p 0 x) fun x hx => ?_
    · rwa [hw] at hmem
    rw [← mul_pow]
    refine idealPow _ ?_ (a x)
    obtain ⟨b, i⟩ := x
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases hb with rfl | rfl
    · have hai : a (0, i) ≠ 0 := Finsupp.mem_support_iff.mp hx
      have hpi : p ^ i ≤ a (0, i) * p ^ i := by
        simpa using Nat.mul_le_mul_right (p ^ i) (Nat.one_le_iff_ne_zero.mpr hai)
      have hij : i ≤ j := levelFromPower p (le_trans hpi (singleExponentBound p ha.1 hai))
      have hij' : i < j := lt_of_le_of_ne hij (fun h => hai (h ▸ ha.2))
      have hreImpl : U.coeff 0 ^ (j * columnDegree p 0 (0, i)) * Function.uncurry ![l.coeff, U.coeff] (0, i) =
          U.coeff 0 ^ ((j - (i + 1)) * p ^ i) * (U.coeff 0 ^ ((i + 1) * p ^ i) * l.coeff i) := by
        rw [← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel hij']
        simp [columnDegree]
      rw [hreImpl, show columnDegree p 0 (0, i) = p ^ i by simp [columnDegree]]
      exact Ideal.mul_mem_left _ _ (ih i hij' (lt_trans hij' hj))
    · exact weightZeroMem _ _
  have heq : U.coeff 0 ^ ((j + 1) * p ^ j) * l.coeff j = U.coeff 0 ^ (j * p ^ j) * (l * U).coeff j -
      ∑ a ∈ lowerProductTerms p j, U.coeff 0 ^ (j * p ^ j) * evalPairTerm l U a ((WittVector.wittMul p j).coeff a) := by
    rw [productCoordinate l U j, ← Finset.mul_sum, add_one_mul, pow_add]
    ring
  rw [heq]
  exact sub_mem (Ideal.mul_mem_left _ _ hF) (Ideal.sum_mem _ hlowImpl)
/-- 从大权指数中选出子指数，使权落在给定起点后的单层宽度内。 原名 w439130.v447140.w634088.w154139。-/
theorem selectSubindex (hn : 1 ≤ n) (w : ℕ) :
    ∀ k (a : ProjH (fun _ : Unit => n)), digitWeight p n a = k → w ≤ k →
      ∃ b ≤ a, w ≤ digitWeight p n b ∧ digitWeight p n b < w + p ^ (n - 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a hk hw
  by_cases hlt : k < w + p ^ (n - 1)
  · exact ⟨a, le_rfl, hk ▸ hw, hk ▸ hlt⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hN : 0 < p ^ (n - 1) := pow_pos hp _
  have ha : a ≠ 0 := by
    rintro rfl
    have : digitWeight p n (0 : ProjH (fun _ : Unit => n)) = 0 := by unfold digitWeight; exact map_zero _
    omega
  obtain ⟨v, hvAux⟩ := Finsupp.support_nonempty_iff.mpr ha
  have hle : Finsupp.single v 1 ≤ a := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hvAux))
  have hsplit : digitWeight p n a = digitWeight p n (a - Finsupp.single v 1) + p ^ v.1.2 := by
    conv_lhs => rw [← tsub_add_cancel_of_le hle]
    rw [digitWeightAdd, digitWeightSingle, one_mul]
  have hv1 : p ^ v.1.2 ≤ p ^ (n - 1) := Nat.pow_le_pow_right hp (by have h := v.2; change v.1.2 < n at h; omega)
  have hv0Impl : 0 < p ^ v.1.2 := pow_pos hp _
  obtain ⟨b, hb, hb1, hb2⟩ := ih _ (by omega) (a - Finsupp.single v 1) rfl (by omega)
  exact ⟨b, le_trans hb tsub_le_self, hb1, hb2⟩
/-- 用统一的首坐标幂把单因子理想中的元素送入乘积向量的理想。 原名 w439130.v447140.w634088.w726926。-/
theorem liftFactorIdeal (hn : 1 ≤ n) (l U : WittVector p S) (t : ℕ) {Q : S}
    (hQ : Q ∈ weightIdeal n l (t * p ^ (n - 1))) :
    U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1)) * Q ∈ weightIdeal n (l * U) (t * p ^ (n - 1)) := by
  have hcoord : ∀ i, i < n → U.coeff 0 ^ (n * p ^ i) * l.coeff i ∈ weightIdeal n (l * U) (p ^ i) := by
    intro i hi
    have h := factorCoordinate l U hi
    have : U.coeff 0 ^ (n * p ^ i) * l.coeff i =
        U.coeff 0 ^ ((n - (i + 1)) * p ^ i) * (U.coeff 0 ^ ((i + 1) * p ^ i) * l.coeff i) := by
      rw [← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel (by omega : i + 1 ≤ n)]
    rw [this]
    exact Ideal.mul_mem_left _ _ h
  have hmonImpl : ∀ b : ProjH (fun _ : Unit => n),
      U.coeff 0 ^ (n * digitWeight p n b) * digitMonomial n l b ∈ weightIdeal n (l * U) (digitWeight p n b) := by
    intro b
    have hw : digitWeight p n b = ∑ v ∈ b.support, b v * p ^ v.1.2 := by
      unfold digitWeight
      rw [Finsupp.weight_apply, Finsupp.sum]
      simp only [smul_eq_mul]
    have hm := idealProduct (n := n) (l * U) b.support
      (fun v => (U.coeff 0 ^ (n * p ^ v.1.2) * l.coeff v.1.2) ^ b v) (fun v => b v * p ^ v.1.2)
      fun v _ => idealPow _ (hcoord v.1.2 v.2) (b v)
    rw [← hw] at hm
    convert hm using 1
    rw [digitMonomial, Finsupp.prod, hw, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [mul_pow, ← pow_mul]
    congr 2
    ring
  refine Submodule.span_induction
    (p := fun x _ => U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1)) * x ∈ weightIdeal n (l * U) (t * p ^ (n - 1)))
    ?_ ?_ ?_ ?_ hQ
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hb1, hb2⟩ := selectSubindex (p := p) hn _ _ a rfl ha
    have hab : digitMonomial n l a = digitMonomial n l b * digitMonomial n l (a - b) := by
      rw [← digitMonomialAdd, add_tsub_cancel_of_le hb]
    have coeffInProof_53 : digitWeight p n b ≤ p ^ (n - 1) * (t + 1) := by
      have : p ^ (n - 1) * (t + 1) = t * p ^ (n - 1) + p ^ (n - 1) := by ring
      rw [this]; exact hb2.le
    have hexpImpl : n * digitWeight p n b ≤ n * p ^ (n - 1) * (t + 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left n coeffInProof_53
    have : U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1)) * digitMonomial n l a =
        (U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1) - n * digitWeight p n b) * digitMonomial n l (a - b)) *
          (U.coeff 0 ^ (n * digitWeight p n b) * digitMonomial n l b) := by
      rw [hab]
      calc _ = U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1) - n * digitWeight p n b + n * digitWeight p n b) *
            (digitMonomial n l b * digitMonomial n l (a - b)) := by rw [Nat.sub_add_cancel hexpImpl]
        _ = _ := by rw [pow_add]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (idealAntitone _ hb1 (hmonImpl b))
  · simp
  · intro x y _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
  · intro r x _ h; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r h
end Transfer
end Arithmetic.Roth.SumPairWittMulTheory
end
end

/- P.M39652 → P.AbcPolynomialMethod.DerivativeIdealElimination.MulMemDep
   直接导入 P.M58536、P.M81211。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 向量前 n 个坐标相同，则它们在该深度定义的消失理想相同。 原名 w439130.v447140.w704063。-/
theorem orderFromTruncation {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
    {f g : WittVector p (psIdl K dep)} (h : ∀ j < n, f.coeff j = g.coeff j) (t : ℝ) :
    orderIdeal p K dep n f t = orderIdeal p K dep n g t := by
  have he : ev K (fun _ : Unit => n) (fun _ => f) = ev K (fun _ : Unit => n) (fun _ => g) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    simp only [ev, aeval_X]
    exact h _ v.2
  unfold orderIdeal
  rw [he]
/-- 对正深度坐标，普通变量的提升按其列权齐次。 原名 w439130.v447140.w548597。-/
theorem liftedVariableWeight {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} (ω : ι → ℝ) {l : ι}
    (hl : 1 ≤ dep l) : grpOver p dep K (X l) ∈ smDep2 p dep K ω (ω l) := by
  have hvAux : 0 < dep l := hl
  have hb : grpOver p dep K (X l) = X (⟨(l, 0), hvAux⟩ : inrE dep) ^ p ^ (dep l - 1) := by
    rw [grpOver, aeval_X]
    simp only [aevalId, WittVector.coeff_mk, dif_pos hvAux]
    rfl
  have hX := SigDep.depDep2 (p := p) (K := K) (ω := ω) (⟨(l, 0), hvAux⟩ : inrE dep) (p ^ (dep l - 1))
  have e : ((p ^ (dep l - 1) : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l := by
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    obtain ⟨m, hm⟩ : ∃ m, dep l = m + 1 := ⟨dep l - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  rw [hb, ← e]
  exact hX
/-- 用普通多项式的总次数控制提升式的归一化权。 原名 w439130.v447140.w059951。-/
theorem liftByDegree {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {m : ℕ} (hf : f.totalDegree ≤ m) : grpOver p dep K f ∈ smDep p dep K 1 m := by
  rw [← f.sum_homogeneousComponent, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : (i : ℝ) ≤ m := by
    have := Finset.mem_range.1 hi
    exact_mod_cast (by omega : i ≤ m)
  exact depIffSupp.2 fun a ha =>
    (depIffSupp2.1 (grpDep h0 (homogeneousComponent_isHomogeneous i f)) a ha).le.trans hi'
/-- 增大次数参数后，原有的关系子空间包含于新空间。 原名 w439130.v447140.w304678。-/
theorem relationSpaceMono {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : Pt p κ (psIdl K fun _ : ι => n)) (h : k ≤ k') : sm15 p K n k r ≤ sm15 p K n k' r := by
  unfold sm15
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans ?_)
  exact_mod_cast h
/-- 乘入有界权多项式时，将其权上界并入原来的乘子界。 原名 w439130.v447140.w413573。-/
theorem multiplyByBounded {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {M : Submodule K (psIdl K dep)} {a b : ℝ} {N c : psIdl K dep} (hN : N ∈ M * smDep p dep K 1 a) (hc : c ∈ smDep p dep K 1 b) :
    N * c ∈ M * smDep p dep K 1 (a + b) := by
  refine Submodule.mul_induction_on (C := fun N => N * c ∈ M * smDep p dep K 1 (a + b)) hN
    (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul hx (mulDep hy hc)
  · rw [add_mul]
    exact add_mem hx hy
end Arithmetic.Roth
end
end

/- P.M00775 → P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition
   直接导入 P.M90124、P.M18430。-/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 从齐次证书条件推导带有显式次数的降层判据。 原名 w439130.w846084.w920640。-/
def certificateDescent : Prop := MvPIsHom → DescentCriterion
/-- 将降层判据应用于固定参数，给出首一多项式判据。 原名 w439130.w846084.w917105。-/
def descentToMonic : Prop := DescentCriterion → MvPMonic E.MonicCondition.finalThreshold E.MonicCondition.capacityAtLevel specializedDescent
end Arithmetic.WittVan
end
end

/- P.M15286 → P.AbcPolynomialMethod.DerivativeIdealElimination.CoeffNeZero
   直接导入 P.M28895、P.M00308。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 将良好约化的二元齐次式在向量环上分解为底层互异的线性因子。 原名 w439130.v447140.w491325。-/
theorem splitOverWitt (p : ℕ) [Fact p.Prime] (d : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (hd : 1 ≤ d) (hF : F.IsHomogeneous d) (hp : ¬ (p : ℤ) ∣ evalPair F 1 0)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom (ResGeo.PFC p)) F)) :
    ∃ α β : Fin d → WittVector p (ResGeo.PFC p),
      MvPolynomial.map (Int.castRingHom (WittVector p (ResGeo.PFC p))) F =
        ∏ i, (C (α i) * X 0 + C (β i) * X 1) ∧
      (∀ i, (α i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0 := by
  classical
  have hφ : ∀ x : WittVector p (ResGeo.PFC p), WittVector.constantCoeff x = x.coeff 0 := fun _ => rfl
  have hφc : (WittVector.constantCoeff : WittVector p (ResGeo.PFC p) →+* ResGeo.PFC p).comp
      (Int.castRingHom (WittVector p (ResGeo.PFC p))) = Int.castRingHom (ResGeo.PFC p) :=
    RingHom.ext_int _ _
  have hc : (dehomogenize ℤ F).coeff d = evalPair F 1 0 := by
    rw [homogeneousSliceCoeff hF le_rfl, evalPair, leadingValue hF]
    simp
  have hunit : Int.castRingHom (ResGeo.PFC p) (evalPair F 1 0) ≠ 0 := by
    rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (ResGeo.PFC p) p]
    exact hp
  obtain ⟨fkImpl, hPolynomialSubfield⟩ : ∃ g : Polynomial (ResGeo.PFC p), g = (dehomogenize ℤ F).map (Int.castRingHom (ResGeo.PFC p)) :=
    ⟨_, rfl⟩
  have iteratedDerivInProof_2 : (MvPolynomial.map (Int.castRingHom (ResGeo.PFC p)) F).IsHomogeneous d := hF.map _
  have hfkImpl : dehomogenize (ResGeo.PFC p) (MvPolynomial.map (Int.castRingHom (ResGeo.PFC p)) F) = fkImpl := by
    rw [mapSlice, hPolynomialSubfield]
  have hContinuousOnIdentity_5 : Squarefree fkImpl := by rw [← hfkImpl]; exact squarefreeSlice iteratedDerivInProof_2 hsq
  have hCoeffNePolynomial_2 : fkImpl.coeff d ≠ 0 := by rw [hPolynomialSubfield, Polynomial.coeff_map, hc]; exact hunit
  have hMapRingHomEqNatDegree : fkImpl.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by rw [← hfkImpl]; exact sliceDegree iteratedDerivInProof_2) hCoeffNePolynomial_2
  have hsep : fkImpl.Separable := by
    first
    | exact PerfectField.separable_iff_squarefree.mpr hContinuousOnIdentity_5
    | exact (PerfectField.separable_iff_squarefree (f := fkImpl)).2 hContinuousOnIdentity_5
  have hnd : fkImpl.roots.Nodup := Polynomial.nodup_roots hsep
  have hPolynomialDistinct_16 : fkImpl ≠ 0 := fun h => hCoeffNePolynomial_2 (by rw [h, Polynomial.coeff_zero])
  have hcard : Multiset.card fkImpl.roots = d := by
    rw [← hMapRingHomEqNatDegree]
    first
    | exact IsAlgClosed.card_roots_eq_natDegree
    | exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits fkImpl)
    | exact (Polynomial.polynomialIsAlgClosed (IsAlgClosed.splits fkImpl)).symm
  have hcardS : fkImpl.roots.toFinset.card = d := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  obtain ⟨r, maxInProof_116⟩ : ∃ r : Fin d → ResGeo.PFC p,
      r = fun i => ((fkImpl.roots.toFinset.equivFinOfCardEq hcardS).symm i : ResGeo.PFC p) := ⟨_, rfl⟩
  have hInjectiveEqBy_9 : Function.Injective r := by
    intro i j h
    rw [maxInProof_116] at h
    exact (fkImpl.roots.toFinset.equivFinOfCardEq hcardS).symm.injective (Subtype.ext h)
  have hIsRootEqBy_3 : ∀ i, fkImpl.IsRoot (r i) := by
    intro i
    have hm := ((fkImpl.roots.toFinset.equivFinOfCardEq hcardS).symm i).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPolynomialDistinct_16] at hm
    rw [maxInProof_116]
    exact hm
  have hDerivativeDistinct_2 : ∀ i, fkImpl.derivative.eval (r i) ≠ 0 := fun i =>
    Polynomial.Separable.eval₂_derivative_ne_zero (RingHom.id _) hsep (hIsRootEqBy_3 i)
  obtain ⟨fWImpl, hPolynomialWittVector_2⟩ : ∃ g : Polynomial (WittVector p (ResGeo.PFC p)),
      g = (dehomogenize ℤ F).map (Int.castRingHom (WittVector p (ResGeo.PFC p))) := ⟨_, rfl⟩
  have hWittVectorIdentity_19 : fWImpl.map WittVector.constantCoeff = fkImpl := by
    rw [hPolynomialWittVector_2, Polynomial.map_map, hφc, hPolynomialSubfield]
  have hcWImpl : fWImpl.coeff d = Int.castRingHom (WittVector p (ResGeo.PFC p)) (evalPair F 1 0) := by
    rw [hPolynomialWittVector_2, Polynomial.coeff_map, hc]
  have hCoeffEqCastRingHom : (fWImpl.coeff d).coeff 0 = Int.castRingHom (ResGeo.PFC p) (evalPair F 1 0) := by
    rw [hcWImpl, ← hφ, ← RingHom.comp_apply, hφc]
  have hIsUnitEqBy_11 : IsUnit (fWImpl.coeff d) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := ResGeo.PFC p) _ ?_
    rw [hCoeffEqCastRingHom]
    exact hunit
  have hNatDegreeIdentity_12 : fWImpl.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (by rw [hPolynomialWittVector_2]; exact Polynomial.natDegree_map_le.trans (sliceDegree hF)) hIsUnitEqBy_11.ne_zero
  have hLeadingCoeffEqCoeff : fWImpl.leadingCoeff = fWImpl.coeff d := by rw [Polynomial.leadingCoeff, hNatDegreeIdentity_12]
  have hlift : ∀ i, ∃ ρ : WittVector p (ResGeo.PFC p), fWImpl.eval ρ = 0 ∧ ρ.coeff 0 = r i := by
    intro i
    refine PrimeCharPCondition_82.liftSimpleRoot p fWImpl (by rw [hLeadingCoeffEqCoeff]; exact hIsUnitEqBy_11) (r i) ?_ ?_
    · rw [hWittVectorIdentity_19]; exact hIsRootEqBy_3 i
    · rw [hWittVectorIdentity_19]; exact hDerivativeDistinct_2 i
  choose ρ hρ hρr using hlift
  have hInjectiveEqRenameInjective : Function.Injective ρ := fun i j h => hInjectiveEqBy_9 (by rw [← hρr i, ← hρr j, h])
  have hNeZeroDistinct_6 : fWImpl ≠ 0 := fun h => hIsUnitEqBy_11.ne_zero (by rw [h, Polynomial.coeff_zero])
  have hle : Finset.univ.val.map ρ ≤ fWImpl.roots := by
    rw [Multiset.le_iff_subset (Finset.univ.nodup.map hInjectiveEqRenameInjective)]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    exact (Polynomial.mem_roots hNeZeroDistinct_6).mpr (hρ i)
  have hMultisetIdentity_2 : Multiset.card (Finset.univ.val.map ρ) = d := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hroots : fWImpl.roots = Finset.univ.val.map ρ := by
    refine (Multiset.eq_of_le_of_card_le hle ?_).symm
    rw [hMultisetIdentity_2, ← hNatDegreeIdentity_12]
    exact Polynomial.card_roots' fWImpl
  have hfactImpl : fWImpl = Polynomial.C (fWImpl.coeff d) * ∏ i, (Polynomial.X - Polynomial.C (ρ i)) := by
    have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := fWImpl) (by rw [hroots, hMultisetIdentity_2, hNatDegreeIdentity_12])
    rw [hroots, Multiset.map_map, hLeadingCoeffEqCoeff] at h
    rw [Finset.prod_eq_multiset_prod]
    exact h.symm
  obtain ⟨α, hα⟩ : ∃ α : Fin d → WittVector p (ResGeo.PFC p),
      α = fun i => if i = ⟨0, hd⟩ then fWImpl.coeff d else 1 := ⟨_, rfl⟩
  have hα0 : ∀ i, (α i).coeff 0 ≠ 0 := by
    intro i
    by_cases hi : i = ⟨0, hd⟩
    · have e : α i = fWImpl.coeff d := by rw [hα]; exact if_pos hi
      rw [e, hCoeffEqCastRingHom]
      exact hunit
    · have e : α i = 1 := by rw [hα]; exact if_neg hi
      rw [e, ← hφ, map_one]
      exact one_ne_zero
  have hProdEqCoeff : ∏ i, α i = fWImpl.coeff d := by
    rw [hα]
    simp [Finset.prod_ite_eq']
  have hlinImpl : ∀ i, dehomogenize (WittVector p (ResGeo.PFC p)) (C (α i) * X 0 + C (-(α i * ρ i)) * X 1) =
      Polynomial.C (α i) * (Polynomial.X - Polynomial.C (ρ i)) := by
    intro i
    simp [dehomogenize, Polynomial.algebraMap_apply] <;> ring
  refine ⟨α, fun i => -(α i * ρ i), ?_, hα0, ?_⟩
  · refine equalBySlice (hF.map _) ?_ ?_
    · have h := IsHomogeneous.prod Finset.univ
        (fun i => (C (α i) * X 0 + C (-(α i * ρ i)) * X 1 : MvPolynomial (Fin 2) (WittVector p (ResGeo.PFC p))))
        (fun _ => 1)
        (fun i _ => (isHomogeneous_C_mul_X _ (0 : Fin 2)).add (isHomogeneous_C_mul_X _ (1 : Fin 2)))
      simpa using h
    · rw [mapSlice, ← hPolynomialWittVector_2, map_prod]
      simp only [hlinImpl]
      rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, hProdEqCoeff]
      exact hfactImpl
  · intro i j hij
    show (α i * -(α j * ρ j) - α j * -(α i * ρ i)).coeff 0 ≠ 0
    have e : α i * -(α j * ρ j) - α j * -(α i * ρ i) = α i * α j * (ρ i - ρ j) := by ring
    rw [e, ← hφ, map_mul, map_mul, map_sub]
    simp only [hφ, hρr]
    exact mul_ne_zero (mul_ne_zero (hα0 i) (hα0 j)) (sub_ne_zero.mpr (hInjectiveEqBy_9.ne hij))
end Arithmetic.Roth
end
end

/- P.M01952 → P.AbcPolynomialMethod.DerivativeIdealElimination.MonicConditionInl
   直接导入 P.M00775、P.M40608、P.M60974。-/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
/-- 代入指定层容量和次数估计，得到首一多项式条件。 原名 w439130.w846084.w701910。-/
theorem monicFromDescent : descentToMonic := by
  intro hc l
  have hpc : E.MonicCondition.NonzeroFilteredForm (E.MonicCondition.firstThreshold + 2) (E.MonicCondition.capacityAtLevel l) l :=
    E.MonicCondition.filterInProof.nonzeroByMatrices _ _ _ (E.MonicCondition.filterInProof.matrixWitnessFromTails 2 3 _ _ _ (E.MonicCondition.filterInProof.proveLiftCount 2 4 E.MonicCondition.initialOffset E.MonicCondition.auxiliaryWidth
      (by norm_num [E.MonicCondition.initialOffset]) (by norm_num [E.MonicCondition.initialOffset, E.MonicCondition.auxiliaryWidth]) l))
  refine hc (E.MonicCondition.firstThreshold + 2) (E.MonicCondition.capacityAtLevel l) l (Nat.succ_pos _) fun p _ K _ _ _ r hr => ?_
  exact hpc p K r _ hr (by nlinarith)
end Arithmetic.WittVan
end
end

/- P.M82817 → P.AbcPolynomialMethod.DerivativeIdealElimination.SubmoduleDistinctSupportNonempty
   直接导入 P.M00775。-/
section
open MvPolynomial Finsupp APF.PPM.WCP
noncomputable section
namespace Arithmetic.WittVan
/-- 从非零多项式的支撑中选取证书，建立降层所需的判据。 原名 w439130.w846084.w160074。-/
theorem certificateToDescent : certificateDescent := by
  intro hE s m l hs hC p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hC p K r hr
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := nonzeroComponent hP hP0
  have hExpLeN : γ ≤ ((2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := depIffSupp.1 (degreeAtStep h1) a ha
    rw [depIffSupp2.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  have hN : 1 ≤ 2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) := by
    have : 0 < 8 * (m + 1) ^ 2 := by positivity
    have : 1 ≤ l + s := by omega
    nlinarith
  obtain ⟨h, δ, listHeightLog, hh, hδ, hI⟩ := hE p K 2 m _ P₁ γ hN hp h0 hγ hExpLeN
  refine ⟨h, δ, listHeightLog, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (rMemSm hγ (grpDep (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := derivativeStep h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this
end Arithmetic.WittVan
end
end

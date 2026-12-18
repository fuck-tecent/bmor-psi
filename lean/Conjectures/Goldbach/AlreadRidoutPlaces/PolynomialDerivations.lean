import Mathlib

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 由饱和子模控制迭代导数的秩，得到系数行列式非零。 -/

/- P.M19226 → P.AbcPolynomialMethod.ArtinHasseExponentials.SaturationNatDegreeSmulLe
   直接导入 Mathlib。-/
section
namespace APF.PPM.WCP.PolynomialDerivations
open Polynomial
section saturation
variable {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]
/-- 存在非零标量将元素送入给定子模，以此定义饱和子模。 原名 w357961.w560388.w846893.w425627.v609327。-/
def scalarSaturation (W : Submodule A M) : Submodule A M :=
  { carrier := {x | ∃ a : A, a ≠ 0 ∧ a • x ∈ W}
    zero_mem' := ⟨1, one_ne_zero, by simp⟩, add_mem' := by
      rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
      refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
      have : (a * b) • (x + y) = b • a • x + a • b • y := by
        rw [smul_add, smul_smul, smul_smul, mul_comm b a]
      rw [this]
      exact W.add_mem (W.smul_mem _ hx) (W.smul_mem _ hy)
    smul_mem' := by
      rintro c x ⟨a, ha, hx⟩
      exact ⟨a, ha, by rw [smul_comm]; exact W.smul_mem _ hx⟩ }
/-- 标量取一，得到原子模包含在饱和子模中。 原名 w357961.w560388.w846893.w425627.w654590。-/
theorem leScalarSaturation (W : Submodule A M) : W ≤ scalarSaturation W := fun x hx => ⟨1, one_ne_zero, by simpa using hx⟩
/-- 合并两个非零因子，消去元素前的标量。 原名 w357961.w560388.w846893.w425627.w020735。-/
theorem cancelSaturationScalar {W : Submodule A M} {a : A} {x : M} (ha : a ≠ 0) (h : a • x ∈ scalarSaturation W) : x ∈ scalarSaturation W := by
  obtain ⟨b, hb, hx⟩ := h
  exact ⟨b * a, mul_ne_zero hb ha, by rwa [mul_smul]⟩
/-- 从依赖关系中选末个系数非零的项，得到前面各项生成空间的饱和关系。 原名 w357961.w560388.w846893.w425627.w149235。-/
theorem dependentTermInSaturation {n : ℕ} (v : ℕ → M) (h : ¬ LinearIndependent A fun i : Fin n => v i) :
    ∃ m < n, v m ∈ scalarSaturation (Submodule.span A (Set.range fun i : Fin m => v i)) := by
  induction n with
  | zero => exact absurd linearIndependent_empty_type h
  | succ n ih =>
    by_cases hn : LinearIndependent A fun i : Fin n => v i
    · refine ⟨n, n.lt_succ_self, ?_⟩
      by_contra hvAux
      refine h ?_
      have hs : (fun i : Fin (n + 1) => v i) = Fin.snoc (fun i : Fin n => v i) (v n) := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      rw [hs]
      refine hn.finSnoc' _ _ fun c x hx hc => ?_
      by_contra hc0
      refine hvAux ⟨c, hc0, ?_⟩
      rw [eq_neg_of_add_eq_zero_left hc]
      exact Submodule.neg_mem _ hx
    · obtain ⟨m, hm, hvAux⟩ := ih hn
      exact ⟨m, hm.trans n.lt_succ_self, hvAux⟩
/-- 由带标量修正项的加法算子关系传递饱和包含。 原名 w357961.w560388.w846893.w425627.w040407。-/
theorem iterateInSaturation (T : M →+ M) (hT : ∀ a : A, ∃ b : A, ∀ x, T (a • x) = a • T x + b • x) {x : M} {m : ℕ}
    (hm : T^[m] x ∈ scalarSaturation (Submodule.span A (Set.range fun i : Fin m => T^[i] x))) (k : ℕ) :
    T^[k] x ∈ scalarSaturation (Submodule.span A (Set.range fun i : Fin m => T^[i] x)) := by
  set W := Submodule.span A (Set.range fun i : Fin m => T^[i] x) with hW
  have hle : ∀ i ≤ m, T^[i] x ∈ scalarSaturation W := fun i hi => by
    rcases hi.lt_or_eq with hi | rfl
    · exact leScalarSaturation W (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · exact hm
  have hspanImpl : ∀ z ∈ W, T z ∈ scalarSaturation W := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      have := hle (i + 1) i.2
      rwa [Function.iterate_succ_apply'] at this
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact (scalarSaturation W).add_mem hy hz
    | smul a z hz' hz =>
      obtain ⟨b, hb⟩ := hT a
      rw [hb]
      exact (scalarSaturation W).add_mem ((scalarSaturation W).smul_mem _ hz) ((scalarSaturation W).smul_mem _ (leScalarSaturation W hz'))
  have hsatImpl : ∀ z ∈ scalarSaturation W, T z ∈ scalarSaturation W := fun z hz => by
    obtain ⟨a, ha, hHouseEqBy⟩ := id hz
    obtain ⟨b, hb⟩ := hT a
    have h1 := hspanImpl _ hHouseEqBy
    rw [hb] at h1
    exact cancelSaturationScalar ha ((Submodule.add_mem_iff_left _ ((scalarSaturation W).smul_mem b hz)).1 h1)
  induction k with
  | zero => exact hle 0 m.zero_le
  | succ k ih => rw [Function.iterate_succ_apply']; exact hsatImpl _ ih
/-- 逐项清除非零标量，以独立向量的个数给出秩限制。 原名 w357961.w560388.w846893.w425627.w569194。-/
theorem boundIndependentSize {m n : ℕ} {v : Fin m → M} {w : Fin n → M} (hw : LinearIndependent A w)
    (h : ∀ i, w i ∈ scalarSaturation (Submodule.span A (Set.range v))) : n ≤ m := by
  classical
  choose a ha haw using h
  have hli : LinearIndependent A fun i => a i • w i := by
    rw [Fintype.linearIndependent_iff] at hw ⊢
    intro g hg i
    have := hw (fun i => g i * a i) (by simpa [mul_smul] using hg) i
    exact (mul_eq_zero.1 this).resolve_right (ha i)
  have h1 := linearIndependent_le_span_aux' _ hli (Set.range v) (by rintro _ ⟨i, rfl⟩; exact haw i)
  have h2 := Fintype.card_range_le v
  simp only [Fintype.card_fin] at h1 h2
  exact h1.trans (by convert h2)
end saturation
section polynomial
variable {A : Type*} [CommRing A]
/-- 加法算子满足乘法法则，将常数和变量分别送入常数。 原名 w357961.w560388.w846893.w425627.w279396。-/
structure PolynomialDerivationRules (T : A[X] →+ A[X]) : Prop where
  mul : ∀ f g, T (f * g) = f * T g + g * T f
  const : ∀ a, ∃ b, T (C a) = C b
  var : ∃ c, T X = C c
variable {T : A[X] →+ A[X]}
/-- 将标量转为常数多项式，对乘积应用导子法则。 原名 w357961.w560388.w846893.w425627.w279396.smul。-/
theorem PolynomialDerivationRules.smul (h : PolynomialDerivationRules T) (a : A) : ∃ b : A, ∀ f, T (a • f) = a • T f + b • f := by
  obtain ⟨b, hb⟩ := h.const a
  exact ⟨b, fun f => by rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, h.mul, hb, mul_comm f]⟩
/-- 沿幂次归纳，控制变量幂的像的次数。 原名 w357961.w560388.w846893.w425627.w279396.v747483。-/
theorem PolynomialDerivationRules.degreeMonomial (h : PolynomialDerivationRules T) (k : ℕ) : (T (X ^ k)).natDegree ≤ k := by
  induction k with
  | zero =>
    obtain ⟨b, hb⟩ := h.const 1
    rw [pow_zero, ← C_1, hb, natDegree_C]
  | succ k ih =>
    obtain ⟨c, hc⟩ := h.var
    rw [pow_succ, h.mul, hc]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact (natDegree_mul_C_le _ _).trans ((natDegree_X_pow_le k).trans k.le_succ)
    · refine natDegree_mul_le.trans ?_
      have := natDegree_X_le (R := A)
      omega
/-- 按项展开多项式，推出算子不增加自然次数。 原名 w357961.w560388.w846893.w425627.w279396.v951357。-/
theorem PolynomialDerivationRules.degreeApply (h : PolynomialDerivationRules T) (f : A[X]) : (T f).natDegree ≤ f.natDegree := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' : k ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  obtain ⟨b, hb⟩ := h.smul (f.coeff k)
  rw [← smul_eq_C_mul, hb]
  refine natDegree_add_le_of_degree_le ?_ ?_
  · exact (natDegree_smul_le _ _).trans ((h.degreeMonomial k).trans hk')
  · exact (natDegree_smul_le _ _).trans ((natDegree_X_pow_le k).trans hk')
/-- 对迭代次数归纳，重复使用单步次数估计。 原名 w357961.w560388.w846893.w425627.w279396.w872175。-/
theorem PolynomialDerivationRules.degreeIterate (h : PolynomialDerivationRules T) (f : A[X]) (i : ℕ) : (T^[i] f).natDegree ≤ f.natDegree := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact (h.degreeApply _).trans ih
/-- 在统一次数上界下，交换线性组合与各次单项式求和。 原名 w357961.w560388.w846893.w425627.w958239。-/
theorem sumAsMonomials {d : ℕ} {v : Fin (d + 1) → A[X]} (hvAux : ∀ i, (v i).natDegree ≤ d) (g : Fin (d + 1) → A) :
    ∑ i, g i • v i =
      ∑ k : Fin (d + 1), monomial k (Matrix.vecMul g (Matrix.of fun i k : Fin (d + 1) => (v i).coeff k) k) := by
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [(v i).as_sum_range' (d + 1) (Nat.lt_succ_of_le (hvAux i)), Finset.sum_range, Finset.smul_sum]
  simp [smul_monomial]
/-- 用系数矩阵的伴随矩阵把常数行列式表示成给定多项式的线性组合。 原名 w357961.w560388.w846893.w425627.w261480。-/
theorem determinantInSpan {d : ℕ} {v : Fin (d + 1) → A[X]} (hvAux : ∀ i, (v i).natDegree ≤ d) :
    ∃ g : Fin (d + 1) → A, C (Matrix.of fun i k : Fin (d + 1) => (v i).coeff k).det = ∑ i, g i • v i := by
  set M : Matrix (Fin (d + 1)) (Fin (d + 1)) A := Matrix.of fun i k : Fin (d + 1) => (v i).coeff k with hM
  refine ⟨M.adjugate 0, ?_⟩
  rw [sumAsMonomials hvAux, ← hM]
  have h (k : Fin (d + 1)) : Matrix.vecMul (M.adjugate 0) M k = if 0 = k then M.det else 0 := by
    have := congrFun (congrFun (Matrix.adjugate_mul M) 0) k
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    exact this
  simp only [h]
  rw [Fin.sum_univ_succ]
  simp [(Fin.succ_ne_zero _).symm]
variable [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP A p]
/-- 特征大于次数时，连续求导得到自然次数互异的非零多项式。 原名 w357961.w560388.w846893.w425627.w516070。-/
theorem independentDerivatives {f : A[X]} (hf : f ≠ 0) (hp : f.natDegree < p) :
    LinearIndependent A fun i : Fin (f.natDegree + 1) => derivative^[i] f := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  induction i using Fin.strong_induction_on with
  | _ i ih =>
  have hi : (i : ℕ) ≤ f.natDegree := Nat.lt_succ_iff.1 i.2
  have h := congrArg (fun q : A[X] => q.coeff (f.natDegree - i)) hg
  simp only [finsetSum_coeff, Polynomial.coeff_smul, coeff_zero, coeff_iterate_derivative] at h
  rw [Finset.sum_eq_single i] at h
  · rw [Nat.sub_add_cancel hi, smul_eq_mul, nsmul_eq_mul, mul_eq_zero, mul_eq_zero] at h
    rcases h with h | h | h
    · exact h
    · rw [CharP.cast_eq_zero_iff A p] at h
      have hd := h.trans (Dvd.intro_left _ (Nat.factorial_mul_descFactorial hi))
      exact absurd (((Fact.out : p.Prime).dvd_factorial).1 hd) (not_le.2 hp)
    · exact absurd h (mt leadingCoeff_eq_zero.1 hf)
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [ih j hj, zero_smul]
    · have hj' : (i : ℕ) < j := hj
      rw [coeff_eq_zero_of_natDegree_lt (by omega), smul_zero, smul_zero]
  · simp
/-- 将导数表示为算子的整次迭代，借饱和子模的秩界传递线性无关性。 原名 w357961.w560388.w846893.w425627.w279396.v548843。-/
theorem PolynomialDerivationRules.independentRootIterates (h : PolynomialDerivationRules T) (hT : ∀ f, T^[p] f = derivative f) {f : A[X]} (hf : f ≠ 0)
    (hp : f.natDegree < p) : LinearIndependent A fun i : Fin (f.natDegree + 1) => T^[i] f := by
  by_contra hDepPos_3
  obtain ⟨m, hm, hvAux⟩ := dependentTermInSaturation (fun i => T^[i] f) hDepPos_3
  have hd : (T^[p] : A[X] → A[X]) = derivative := funext hT
  refine absurd (boundIndependentSize (v := fun i : Fin m => T^[i] f) (independentDerivatives hf hp) fun i => ?_)
    (not_le.2 hm)
  rw [← hd, ← Function.iterate_mul]
  exact iterateInSaturation T h.smul hvAux _
/-- 迭代向量的线性无关性使其方阵行列式不为零。 原名 w357961.w560388.w846893.w425627.w279396.v121621。-/
theorem PolynomialDerivationRules.iterateDetNeZero (h : PolynomialDerivationRules T) (hT : ∀ f, T^[p] f = derivative f) {f : A[X]} (hf : f ≠ 0)
    (hp : f.natDegree < p) :
    (Matrix.of fun i k : Fin (f.natDegree + 1) => (T^[i] f).coeff k).det ≠ 0 := by
  intro h0
  obtain ⟨g, hg, hGLeM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hg (funext (Fintype.linearIndependent_iff.1 (h.independentRootIterates hT hf hp) g ?_))
  rw [sumAsMonomials fun i => h.degreeIterate f i, hGLeM]
  simp
end polynomial
end APF.PPM.WCP.PolynomialDerivations
end

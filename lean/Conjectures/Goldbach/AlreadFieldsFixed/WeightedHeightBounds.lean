import Conjectures.Goldbach.AlreadFieldsFixed.WittCoefficientsAndRelativeBounds

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 用加权次数控制多项式的对数高度，并追踪首项系数。 -/

/- P.M19430 -/
/- 控制消元所需的次数和系数的增长。 -/
section
section
namespace Arithmetic.V.BddDegA
open Height MvPolynomial NumberField Module
section Integer
variable {σ : Type*}
/-- 用归纳法证明大小关系。 -/
theorem succAddLeLe {F : Type*} [Field F] (v : AbsoluteValue F ℝ) (n : ℤ) :
    v (n : F) ≤ |(n : ℝ)| := by
  have hnatImpl : ∀ m : ℕ, v (m : F) ≤ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      calc v ((m : F) + 1) ≤ v (m : F) + v 1 := v.add_le _ _
        _ ≤ m + 1 := by rw [map_one]; linarith
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hnatImpl m
  · simpa using hnatImpl m
end Integer
section Homogenize
variable {ι : Type*}
/-- 以求和定义mvPolyAux_150。 -/
noncomputable def mvPolyAux_150 (D : ℕ) (b : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ s ∈ b.support, monomial (Finsupp.single none (D - s.degree)) (b.coeff s) * rename some
      (monomial s 1)
/-- 由定义得mvPolyAux_150。 -/
theorem mvPolyIsHomog_4 {D : ℕ} {b : MvPolynomial ι ℤ}
    (hb : ∀ s ∈ b.support, s.degree ≤ D) : (mvPolyAux_150 D b).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  have hs' : s.degree ≤ D := hb s hs
  have h := (isHomogeneous_monomial (b.coeff s) (Finsupp.degree_single none (D - s.degree))).mul
    ((isHomogeneous_monomial (1 : ℤ) (rfl : s.degree = s.degree)).rename_isHomogeneous (f := some))
  rwa [Nat.sub_add_cancel hs'] at h
/-- 改写后证明eval₂恒等式。 -/
theorem evalEq_43 {F : Type*} [CommRing F] (f : ℤ →+* F) (D : ℕ) (b : MvPolynomial ι ℤ)
    (r : ι → F) : eval₂ f (fun o : Option ι => o.elim 1 r) (mvPolyAux_150 D b) =
        eval₂ f r b := by
  conv_rhs => rw [b.as_sum]
  simp only [mvPolyAux_150, eval₂_sum, eval₂_mul, eval₂_rename, eval₂_monomial]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.prod_single_index (by simp)]
  simp
end Homogenize
section primeAlgNumbers
variable {F : Type*} [Field F]
/-- 逐步推得系数的上界。 -/
theorem castRingHomLeSupport {σ : Type*} (v : AbsoluteValue F ℝ) (q : MvPolynomial σ ℤ) :
    ((map (Int.castRingHom F) q).coeff.sum fun _ c => v c) ≤
        ∑ s ∈ q.support, |(q.coeff s : ℝ)| := by
  calc ((map (Int.castRingHom F) q).coeff.sum fun _ c => v c)
      = ∑ s ∈ (map (Int.castRingHom F) q).support, v ((map (Int.castRingHom F) q).coeff s) := rfl
    _ ≤ ∑ s ∈ q.support, v ((map (Int.castRingHom F) q).coeff s) :=
      Finset.sum_le_sum_of_subset_of_nonneg (support_map_subset _ _) fun _ _ _ => v.nonneg _
    _ ≤ ∑ s ∈ q.support, |(q.coeff s : ℝ)| := Finset.sum_le_sum fun s _ => by
      simpa [coeff_map] using succAddLeLe v (q.coeff s)
/-- 分情形证明乘积至多为一。 -/
theorem prodLeOne {α : Type*} {f : α → ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    ∏ᶠ x, f x ≤ 1 := by
  by_cases hf : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod f hf]
    exact Finset.prod_le_one₀ (fun x _ => h0 x) fun x _ => h1 x
  · rw [finprod_of_infinite_mulSupport hf]
variable [NumberField F]
/-- 由线性关系推出max的上界。 -/
theorem maxLeFinrank {κ σ : Type*} (h : κ → MvPolynomial σ ℤ) {A : ℝ} (hA : 1 ≤ A)
    (hsum : ∀ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)| ≤ A) :
    max (mulHeightBound fun j => map (Int.castRingHom F) (h j)) 1 ≤ A ^ finrank ℚ F := by
  refine max_le ?_ (one_le_pow₀ hA)
  rw [mulHeightBound_eq, prod_archAbsVal_eq]
  have houseNonneg : ∀ (v : AbsoluteValue F ℝ) j,
      0 ≤ (map (Int.castRingHom F) (h j)).coeff.sum fun _ c => v c :=
    fun v j => Finsupp.sum_nonneg fun _ _ => v.nonneg _
  refine (mul_le_mul ?_ ?_ (finprod_nonneg fun v => Real.iSup_nonneg fun j => le_max_of_le_right
    zero_le_one) (pow_nonneg (by linarith) _)).trans_eq (mul_one _)
  · rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (Real.iSup_nonneg fun j => houseNonneg _ j) _)
      fun v _ => pow_le_pow_left₀ (Real.iSup_nonneg fun j => houseNonneg _ j) ?_ _
    exact Real.iSup_le (fun j => (castRingHomLeSupport _ _).trans (hsum j)) (by linarith)
  · refine prodLeOne (fun v => Real.iSup_nonneg fun j =>
        le_max_of_le_right zero_le_one)
      fun v => Real.iSup_le (fun j => max_le (Real.iSup_le (fun s => ?_) zero_le_one) le_rfl)
          zero_le_one
    rw [coeff_map, eq_intCast]
    exact IsNonarchimedean.apply_intCast_le_one (by simp) (by simp) (fun a => by simp)
      (AdmissibleAbsValues.isNonarchimedean _ v.2)
end primeAlgNumbers
end Arithmetic.V.BddDegA
end
section
namespace Arithmetic.V.BddDegA
open Height
variable {K : Type*} [Field K]
/-- 改写后证明乘积恒等式。 -/
theorem prodEqSingleEq {n : ℕ} (y : Fin n → K) (i : Fin n) :
    ∏ a, (![y a, 1] : Fin 2 → K) (if a = i then 0 else 1) = y i := by
  rw [Finset.prod_eq_single i (fun a _ ha => by simp [ha]) (by simp)]
  simp
/-- 逐点验证对数高度的上界。 -/
theorem heightBound_2 [AdmissibleAbsValues K] {n : ℕ} (y : Fin n → K) :
    logHeight y ≤ ∑ i, logHeight₁ (y i) := by
  have hx : ∀ a : Fin n, (![y a, 1] : Fin 2 → K) ≠ 0 := fun a h => by
    simpa using congrFun h 1
  have hy : y = (fun I : Fin n → Fin 2 => ∏ a, (![y a, 1] : Fin 2 → K) (I a)) ∘
      fun i a => if a = i then 0 else 1 := by
    funext i
    exact (prodEqSingleEq y i).symm
  calc logHeight y
      = logHeight ((fun I : Fin n → Fin 2 => ∏ a, (![y a, 1] : Fin 2 → K) (I a)) ∘
          fun i a => if a = i then 0 else 1) := by rw [← hy]
    _ ≤ logHeight (fun I : Fin n → Fin 2 => ∏ a, (![y a, 1] : Fin 2 → K) (I a)) :=
        logHeight_comp_le _ _
    _ = ∑ a, logHeight (![y a, 1] : Fin 2 → K) := logHeight_fun_prod_eq hx
    _ = ∑ i, logHeight₁ (y i) := by simp [logHeight₁_eq_logHeight]
/-- 由heightBound_2推出该结论。 -/
theorem heightBound_6 : NumFieldLogHeightCond_8 := fun _ _ _ _ y _ => heightBound_2 y
end Arithmetic.V.BddDegA
end
section
namespace Arithmetic.V.BddDegA
open Height Finset Module
section PlaceA
variable {K : Type*} [Field K]
/-- 化简后证明上确界至少为一。 -/
theorem oneLeAdd_2 (v : AbsoluteValue K ℝ) {N : ℕ} {c : ℕ → K} (hc : c N = 1) :
    1 ≤ ⨆ i : Fin (N + 1), v (c i) := by
  have h := le_ciSup (Finite.bddAbove_range fun i : Fin (N + 1) => v (c i)) (Fin.last N)
  simpa [hc] using h
/-- 由整数约束推出上确界的上界。 -/
theorem addBound_232 (v : AbsoluteValue K ℝ) {N : ℕ} (c : ℕ → K) {i : ℕ} (hi : i ≤ N) :
    v (c i) ≤ ⨆ j : Fin (N + 1), v (c j) :=
  le_ciSup (f := fun j : Fin (N + 1) => v (c j)) (Finite.bddAbove_range _) ⟨i, by omega⟩
/-- 改写后证明幂恒等式。 -/
theorem powEqRange_3 {N : ℕ} {c : ℕ → K} (hc : c N = 1) {α : K}
    (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) : α ^ N = -∑ i ∈ range N, c i * α ^ i := by
  rw [sum_range_succ, hc, one_mul] at h
  linear_combination h
/-- 用反证法证明max的上界。 -/
theorem maxLeAdd_3 (v : AbsoluteValue K ℝ) {N : ℕ} {c : ℕ → K} (hc : c N = 1) {α : K}
    (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) :
    max (v α) 1 ≤ 2 * ⨆ i : Fin (N + 1), v (c i) := by
  have hM := oneLeAdd_2 v hc
  set M := ⨆ i : Fin (N + 1), v (c i)
  rcases le_or_gt (v α) 1 with hr | hr
  · rw [max_eq_right hr]
    linarith
  rw [max_eq_left hr.le]
  set r := v α
  have hbound : r ^ N ≤ M * ∑ i ∈ range N, r ^ i :=
    calc r ^ N = v (α ^ N) := (v.map_pow α N).symm
      _ = v (∑ i ∈ range N, c i * α ^ i) := by rw [powEqRange_3 hc h, v.map_neg]
      _ ≤ ∑ i ∈ range N, v (c i * α ^ i) := v.sum_le _ _
      _ = ∑ i ∈ range N, v (c i) * r ^ i := sum_congr rfl fun i _ => by rw [v.map_mul, v.map_pow]
      _ ≤ ∑ i ∈ range N, M * r ^ i := sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_right (addBound_232 v c (by simp at hi; omega)) (by positivity)
      _ = M * ∑ i ∈ range N, r ^ i := (mul_sum _ _ _).symm
  have hrN : 0 < r ^ N := pow_pos (by linarith) N
  have hgeom : r ^ N * (r - 1) ≤ M * (r ^ N - 1) :=
    calc r ^ N * (r - 1) ≤ (M * ∑ i ∈ range N, r ^ i) * (r - 1) :=
          mul_le_mul_of_nonneg_right hbound (by linarith)
      _ = M * (r ^ N - 1) := by rw [mul_assoc, geom_sum_mul]
  have hlt : r - 1 < M := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hrN.le
    linarith
  linarith
/-- 由多项式不等式推出max的上界。 -/
theorem maxLeAdd_2 (v : AbsoluteValue K ℝ) (hvAux : IsNonarchimedean v)
    {N : ℕ} {c : ℕ → K} (hc : c N = 1) {α : K} (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) :
    max (v α) 1 ≤ ⨆ i : Fin (N + 1), v (c i) := by
  have hM := oneLeAdd_2 v hc
  set M := ⨆ i : Fin (N + 1), v (c i)
  rcases le_or_gt (v α) 1 with hr | hr
  · rw [max_eq_right hr]
    exact hM
  rw [max_eq_left hr.le]
  have oneLeExpExp := powEqRange_3 hc h
  set r := v α
  rcases N with _ | N
  · simp at oneLeExpExp
  obtain ⟨i, hi, hle⟩ :=
    hvAux.finset_image_add_of_nonempty (fun i => c i * α ^ i) (s := range (N + 1)) ⟨0, by simp⟩
  have hi' : i ≤ N := by simp at hi; omega
  have hbound : r ^ (N + 1) ≤ M * r ^ N :=
    calc r ^ (N + 1) = v (α ^ (N + 1)) := (v.map_pow α _).symm
      _ = v (∑ i ∈ range (N + 1), c i * α ^ i) := by rw [oneLeExpExp, v.map_neg]
      _ ≤ v (c i * α ^ i) := hle
      _ = v (c i) * r ^ i := by rw [v.map_mul, v.map_pow]
      _ ≤ M * r ^ N := mul_le_mul (addBound_232 v c (by omega))
          (pow_le_pow_right₀ hr.le hi') (by positivity) (by linarith)
  have hrN : 0 < r ^ N := pow_pos (by linarith) N
  rw [pow_succ] at hbound
  nlinarith
end PlaceA
section primeAlgNumbers
variable {K : Type*} [Field K] [AdmissibleAbsValues K]
/-- 化简后证明HasFiniteMulSupport。 -/
theorem hasFiniteMulSupportAdmissibleAbs_2 (x : K) :
    Function.HasFiniteMulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
      max ((v : AbsoluteValue K ℝ) x) 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  · exact (AdmissibleAbsValues.hasFiniteMulSupport hx).comp (g := fun t : ℝ => max t 1) (by simp)
/-- 逐点验证HasFiniteMulSupport。 -/
theorem hasFiniteMulSupportAdmissibleAbs {N : ℕ} {c : ℕ → K} (hc : c N = 1) :
    Function.HasFiniteMulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
      ⨆ i : Fin (N + 1), (v : AbsoluteValue K ℝ) (c i) := by
  have heq : (fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
      ⨆ i : Fin (N + 1), (v : AbsoluteValue K ℝ) (c i)) =
      fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
        ⨆ i : Fin (N + 1), max ((v : AbsoluteValue K ℝ) (c i)) 1 := by
    funext v
    have h1 := oneLeAdd_2 (v : AbsoluteValue K ℝ) hc
    exact le_antisymm (ciSup_mono (Finite.bddAbove_range _) fun i => le_max_left _ _)
      (ciSup_le fun i => max_le (addBound_232 (v : AbsoluteValue K ℝ) c i.is_le) h1)
  rw [heq]
  exact Function.HasFiniteMulSupport.iSup fun i => hasFiniteMulSupportAdmissibleAbs_2 (c i)
/-- 逐步推得mulHeight₁的上界。 -/
theorem mulHeightLeTotalWeight_2 {N : ℕ} {c : ℕ → K} (hc : c N = 1) {α : K}
    (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) :
    mulHeight₁ α ≤ 2 ^ totalWeight K * mulHeight (fun e : Fin (N + 1) => c e) := by
  have hb : (fun e : Fin (N + 1) => c e) ≠ 0 := fun h0 => by
    have := congrFun h0 (Fin.last N)
    simp [hc] at this
  rw [mulHeight₁_eq, mulHeight_eq hb]
  have hnn : ∀ v : AbsoluteValue K ℝ, 0 ≤ ⨆ i : Fin (N + 1), v (c i) := fun v =>
    zero_le_one.trans (oneLeAdd_2 v hc)
  have hExpBound_8 : (Multiset.map (fun v : AbsoluteValue K ℝ => max (v α) 1)
      AdmissibleAbsValues.archAbsVal).prod ≤ 2 ^ totalWeight K *
      (Multiset.map (fun v : AbsoluteValue K ℝ => ⨆ i : Fin (N + 1), v (c i))
        AdmissibleAbsValues.archAbsVal).prod :=
    calc _ ≤ (Multiset.map (fun v : AbsoluteValue K ℝ => 2 * ⨆ i : Fin (N + 1), v (c i))
          AdmissibleAbsValues.archAbsVal).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => zero_le_one.trans (le_max_right _ _))
            (fun v _ => maxLeAdd_3 v hc h)
      _ = _ := by
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
          rfl
  have hnon : ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), max ((v : AbsoluteValue K ℝ) α) 1 ≤
      ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i : Fin (N + 1),
          (v : AbsoluteValue K ℝ) (c i) :=
    finprod_le_finprod₀ (hasFiniteMulSupportAdmissibleAbs_2 α)
      (fun v => zero_le_one.trans (le_max_right _ _)) (hasFiniteMulSupportAdmissibleAbs hc)
      (fun v => maxLeAdd_2 _
        (AdmissibleAbsValues.isNonarchimedean _ v.2) hc h)
  have hprodA : 0 ≤ (Multiset.map (fun v : AbsoluteValue K ℝ => ⨆ i : Fin (N + 1), v (c i))
      AdmissibleAbsValues.archAbsVal).prod :=
    Multiset.prod_nonneg fun x hx => by
      obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hx
      exact hnn v
  calc _ ≤ (2 ^ totalWeight K * (Multiset.map
        (fun v : AbsoluteValue K ℝ => ⨆ i : Fin (N + 1), v (c i))
          AdmissibleAbsValues.archAbsVal).prod) *
        ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i : Fin (N + 1),
            (v : AbsoluteValue K ℝ) (c i) :=
        mul_le_mul hExpBound_8 hnon (finprod_nonneg fun v => zero_le_one.trans (le_max_right _ _))
          (mul_nonneg (by positivity) hprodA)
    _ = _ := mul_assoc _ _ _
end primeAlgNumbers
/-- 由线性关系推出对数高度的上界。 -/
theorem logHeightLeTotalWeight {F : Type*} [Field F] [NumberField F] {N : ℕ} {c : ℕ → F}
    (hc : c N = 1) {α : F} (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) :
    logHeight₁ α ≤ logHeight (fun e : Fin (N + 1) => c e) + finrank ℚ F * Real.log 2 := by
  have key := mulHeightLeTotalWeight_2 hc h
  rw [NumberField.totalWeight_eq_finrank] at key
  have h1 := one_le_mulHeight₁ α
  have h2 : (0 : ℝ) < 2 ^ finrank ℚ F := by positivity
  have hpos : 0 < mulHeight (fun e : Fin (N + 1) => c e) :=
    pos_of_mul_pos_right (by linarith) h2.le
  rw [logHeight₁_eq_log_mulHeight₁, logHeight_eq_log_mulHeight]
  calc Real.log (mulHeight₁ α) ≤ Real.log
        (2 ^ finrank ℚ F * mulHeight (fun e : Fin (N + 1) => c e)) :=
        Real.log_le_log (by linarith) key
    _ = _ := by
        rw [Real.log_mul h2.ne' hpos.ne', Real.log_pow]
        ring
/-- 逐点验证NumFieldPolyCond_5。 -/
theorem leadingCoeffPoly : NumFieldPolyCond_5 := by
  intro F _ _ p α hp htRank
  have ha : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  set c : ℕ → F := fun i => p.leadingCoeff⁻¹ * p.coeff i
  have hc : c p.natDegree = 1 := by
    simp only [c, Polynomial.coeff_natDegree]
    exact inv_mul_cancel₀ ha
  have hsum : ∑ i ∈ range (p.natDegree + 1), c i * α ^ i = 0 := by
    have : ∑ i ∈ range (p.natDegree + 1), c i * α ^ i =
        p.leadingCoeff⁻¹ * ∑ i ∈ range (p.natDegree + 1), p.coeff i * α ^ i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by simp only [c, mul_assoc]
    rw [this, ← Polynomial.eval_eq_sum_range, htRank, mul_zero]
  have hsmulA : (p.leadingCoeff⁻¹ • fun e : Fin (p.natDegree + 1) => p.coeff e) =
      fun e : Fin (p.natDegree + 1) => c e := by
    funext e
    simp [c, smul_eq_mul]
  rw [← logHeight_smul_eq_logHeight _ (inv_ne_zero ha), hsmulA]
  exact logHeightLeTotalWeight hc hsum
end Arithmetic.V.BddDegA
end
end

/- P.M25230 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.HqSubsingletonOrNontrivialTheory
open MvPolynomial WVD Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.WeightSubsingletonOrNontrivialTheory
variable (p : ℕ) [Fact p.Prime]
/-- 取该量为Option (Fin s) × Fin m。 -/
abbrev arithmeticSubmodMatrix_58 (s m : ℕ) := Option (Fin s) × Fin m
/-- 用幂运算定义该量。 -/
def arithmeticSubmodMatrix_60 {s m : ℕ} (v : arithmeticSubmodMatrix_58 s m) : ℕ := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1)
/-- 取该量为p ^ ((v.2 : ℕ) + 1)。 -/
def arithmeticSubmodMatrix_52 {s m : ℕ} (v : arithmeticSubmodMatrix_58 s m) : ℕ := p ^ ((v.2 : ℕ) + 1)
/-- 逐点定义wittVector_95。 -/
def wittVector_95 {A : Type} [CommRing A] {s m : ℕ} (y : arithmeticSubmodMatrix_58 s m → A) (n : ℕ) (i : Fin s) :
    WittVector p A :=
  inlE p 1 (fun j => y (none, j)) ^ n * inlE p 1 (fun j => y (some i, j))
/-- 用幂运算定义mvPolyAux_628。 -/
def mvPolyAux_628 (R : Type) [CommRing R] {s m : ℕ} (e : Fin s → ℤ) (v : Fin s × Fin m) :
    MvPolynomial (arithmeticSubmodMatrix_58 s m) R :=
  (wittVector_95 p (X : arithmeticSubmodMatrix_58 s m → MvPolynomial (arithmeticSubmodMatrix_58 s m) R)
      (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff
    ((v.2 : ℕ) + 1)
/-- 定义mvPolyAux_601的取值规则。 -/
def mvPolyAux_601 (R : Type) [CommRing R] {s m : ℕ} : arithmeticSubmodMatrix_58 s m → MvPolynomial (jacAux s m) R
  | (none, j) => X (Sum.inl (none, j.succ))
  | (some i, j) => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))
/-- 定义coeffAux_25的取值规则。 -/
def coeffAux_25 {A : Type} [CommRing A] {s m : ℕ} (u : WittVector p A)
    (u' : Fin s → WittVector p A) (a : A)
    (c : Fin s → A) : arithmeticSubmodMatrix_58 s m → A
  | (none, j) => a ^ p ^ ((j : ℕ) + 1) * u.coeff ((j : ℕ) + 1)
  | (some i, j) => c i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1)
/-- 以求和定义mvPolyAux_430。 -/
def mvPolyAux_430 (R : Type) [CommRing R] {s m : ℕ} (W : ℕ) (e : Fin s → ℤ) (q : mvPolyWittVector_2 R s m) :
    MvPolynomial (jacAux s m) R :=
  ∑ b ∈ (aeval (mvPolyAux_628 p R e) q).support, C ((aeval (mvPolyAux_628 p R e) q).coeff b) *
    X (Sum.inl (none, 0)) ^ (W - Finsupp.weight (arithmeticSubmodMatrix_52 p) b) * ∏ v ∈ b.support,
        mvPolyAux_601 p R v ^ b v
/-- 化简后证明系数恒等式。 -/
theorem inlEqEq_6 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) :
    (inlE p x₀ y).coeff 0 = x₀ := by
  simp [inlE]
/-- 化简后证明系数恒等式。 -/
theorem inlEqEq_4 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) {j : ℕ}
    (h : j < m) :
    (inlE p x₀ y).coeff (j + 1) = y ⟨j, h⟩ := by
  simp [inlE, h]
/-- 用归纳法证明系数恒等式。 -/
theorem coeffEq_4 {A : Type} [CommRing A] (x : WittVector p A) (n : ℕ) : (x ^ n).coeff 0 =
    x.coeff 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]
/-- 化简后证明WittVector.map恒等式。 -/
theorem wittVectorEq_110 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : arithmeticSubmodMatrix_58 s m → A)
    (n : ℕ) (i : Fin s) : WittVector.map g (wittVector_95 p y n i) =
        wittVector_95 p (fun v => g (y v)) n i := by
  simp [wittVector_95, wittVectorEq_13]
/-- 整理多项式得Coeff3。 -/
theorem mvPolyAux_650 {R : Type} [CommRing R] {s m : ℕ} (c : Option (Fin s)) :
    Coeff3 (mvPolyAux_97 (R := R) (arithmeticSubmodMatrix_60 p (s := s) (m := m))) 0 m
      (inlE p (A := MvPolynomial (arithmeticSubmodMatrix_58 s m) R) 1 fun j => X (c, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [inlE] using (mvPolyAux_97 (R := R) (arithmeticSubmodMatrix_60 p (s := s) (m := m))).one
  · simp only [inlE, WittVector.coeff_mk]
    split_ifs with h
    · refine monotoneMvPoly_3 _ (le_of_eq ?_)
          (mvPolyMembership_12 (R := R) (arithmeticSubmodMatrix_60 p (s := s) (m := m)) (c, ⟨j, h⟩))
      simp only [arithmeticSubmodMatrix_60]
      push_cast
      ring
    · exact zero_mem _
/-- 由整数约束推出属于analyticAtMatrix。 -/
theorem mvPolyMembership_47 {R : Type} [CommRing R] {s m : ℕ} [CharP (MvPolynomial (arithmeticSubmodMatrix_58 s m) R) p]
    (e : Fin s → ℤ) (v : Fin s × Fin m) : mvPolyAux_628 p R e v ∈ addSubgroupMvPolynomial (arithmeticSubmodMatrix_60 p) (analyticAtMatrix p v : ℤ) := by
  have hm := monotoneMvPoly_3 (R := R) (arithmeticSubmodMatrix_60 p (s := s) (m := m))
  have h : Coeff3 (mvPolyAux_97 (R := R) (arithmeticSubmodMatrix_60 p (s := s) (m := m))) 0 m
      (wittVector_95 p (X : arithmeticSubmodMatrix_58 s m → MvPolynomial (arithmeticSubmodMatrix_58 s m) R)
          (e v.1 % (p : ℤ) ^ m).toNat v.1) := by
    unfold wittVector_95
    simpa only [add_zero] using
      Coeff3.mul hm (Coeff3.pow hm (mvPolyAux_650 p none) _) (mvPolyAux_650 p (some v.1))
  have hvAux := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [analyticAtMatrix]
  push_cast
  ring
/-- 改写后证明PolyH。 -/
theorem aevalMvPoly_13 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : mvPolyWittVector_2 R s m) (hq : PolyH (analyticAtMatrix p) W q) :
        PolyH (arithmeticSubmodMatrix_60 p) W (aeval (mvPolyAux_628 p R e) q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (MvPolynomial (arithmeticSubmodMatrix_58 s m) R) p :=
      charP_of_injective_algebraMap (algebraMap K (MvPolynomial (arithmeticSubmodMatrix_58 s m) R)).injective p
    rw [← iffSupportIffCastLe] at hq ⊢
    exact aevalMembership_5 _ _ _ (fun v => mvPolyMembership_47 p e v) hq
/-- 化简后证明Finsupp.weight的上界。 -/
theorem finsuppBound_20 {s m : ℕ} (b : arithmeticSubmodMatrix_58 s m →₀ ℕ) :
    Finsupp.weight (arithmeticSubmodMatrix_52 p) b ≤ Finsupp.weight (arithmeticSubmodMatrix_60 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, arithmeticSubmodMatrix_52, arithmeticSubmodMatrix_60]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
/-- 改写后证明属于给定集合。 -/
theorem algebraMapRange {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (V : Submodule K R) {r : R}
    (hr : r ∈ V) {P : MvPolynomial σ R} (hP :
        P ∈ (MvPolynomial.map (σ := σ) (algebraMap K R)).range)
    (a : σ →₀ ℕ) : (C r * P).coeff a ∈ V := by
  obtain ⟨P', rfl⟩ := RingHom.mem_range.1 hP
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ hr
/-- 改写后证明属于给定集合。 -/
theorem aevalMemV {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ} (e : Fin s → ℤ)
    (q : mvPolyWittVector_2 R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (b : arithmeticSubmodMatrix_58 s m →₀ ℕ) :
    (aeval (mvPolyAux_628 p R e) q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      mvPolyAux_628 p R e v ∈ (MvPolynomial.map (σ := arithmeticSubmodMatrix_58 s m) (algebraMap K R)).range := fun v =>
    RingHom.mem_range.2 ⟨mvPolyAux_628 p K e v, by
      unfold mvPolyAux_628
      rw [← WittVector.map_coeff, wittVectorEq_110]
      simp [map_X]⟩
  rw [q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  have hprodA : (c.prod fun v k => mvPolyAux_628 p R e v ^ k) ∈
      (MvPolynomial.map (σ := arithmeticSubmodMatrix_58 s m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, mvPolyAux_628 p R e v ^ c v) ∈ _)
  exact algebraMapRange V (hq c) hprodA b
/-- 整理多项式得属于smoothTransitionLog。 -/
theorem mvPolyMemMul {R : Type} [CommRing R] {s m : ℕ} (v : arithmeticSubmodMatrix_58 s m) :
    mvPolyAux_601 p R v ∈ addSubgroupMvPolynomial (smoothTransitionLog p) ((2 * arithmeticSubmodMatrix_52 p v : ℕ) : ℤ) := by
  obtain ⟨_ | i, j⟩ := v
  · refine monotoneMvPoly_3 _ (Nat.cast_le.2 ?_)
        (mvPolyMembership_12 (R := R) (smoothTransitionLog p) (Sum.inl (none, j.succ)))
    simp only [smoothTransitionLog, arithmeticSubmodMatrix_52, Sum.elim_inl, Fin.val_succ]
    exact Nat.le_mul_of_pos_left _ two_pos
  · have h := (mvPolyAux_97 (R := R) (smoothTransitionLog p (s := s) (m := m))).mul
      (powMemMul_2 (mvPolyAux_97 (R := R) (smoothTransitionLog p (s := s) (m := m)))
        (mvPolyMembership_12 (R := R) (smoothTransitionLog p) (Sum.inr i)) (p ^ ((j : ℕ) + 1)))
      (mvPolyMembership_12 (R := R) (smoothTransitionLog p) (Sum.inl (some i, j.succ)))
    refine monotoneMvPoly_3 _ (le_of_eq ?_) h
    simp only [smoothTransitionLog, arithmeticSubmodMatrix_52, Sum.elim_inl, Sum.elim_inr, Fin.val_succ]
    push_cast
    ring
/-- 由线性关系推出PolyH。 -/
theorem mvPolyAux_408 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R]
    {s m W : ℕ}
    (e : Fin s → ℤ) (q : mvPolyWittVector_2 R s m) (hq : PolyH (analyticAtMatrix p) W q) :
        PolyH (smoothTransitionLog p) (2 * W) (mvPolyAux_430 p R W e q) := by
  classical
  have hq'' := aevalMvPoly_13 p K e q hq
  rw [← iffSupportIffCastLe]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  have hdb : Finsupp.weight (arithmeticSubmodMatrix_52 p) b ≤ W := (finsuppBound_20 p b).trans (hq'' b hb)
  have hG := prodMemFinsupp (fun v => 2 * arithmeticSubmodMatrix_52 p v) (smoothTransitionLog p) (mvPolyAux_601 p R)
      (mvPolyMemMul p) b
  rw [Finsupp.prod] at hG
  have h := (mvPolyAux_97 (smoothTransitionLog p)).mul ((mvPolyAux_97 (smoothTransitionLog p)).mul
    (supportIffCApplyMem (smoothTransitionLog p) ((aeval (mvPolyAux_628 p R e) q).coeff b))
    (powMemMul_2 (mvPolyAux_97 (smoothTransitionLog p))
        (mvPolyMembership_12 (R := R) (smoothTransitionLog p) (Sum.inl (none, 0) : jacAux s m))
      (W - Finsupp.weight (arithmeticSubmodMatrix_52 p) b))) hG
  refine monotoneMvPoly_3 (smoothTransitionLog p) ?_ h
  have h2 : Finsupp.weight (fun v => 2 * arithmeticSubmodMatrix_52 p v) b = 2 * Finsupp.weight (arithmeticSubmodMatrix_52 p) b := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h1 : smoothTransitionLog p (Sum.inl (none, 0) : jacAux s m) = 1 := by simp [smoothTransitionLog]
  have hFinsuppEqCastLe : (Finsupp.weight (arithmeticSubmodMatrix_52 p) b : ℤ) ≤ W := Nat.cast_le.2 hdb
  rw [h2, h1]
  push_cast [Nat.cast_sub hdb]
  linarith
/-- 改写后证明属于给定集合。 -/
theorem mvPolyMemV_2 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ)
    (q : mvPolyWittVector_2 R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (a : jacAux s m →₀ ℕ) :
    (mvPolyAux_430 p R W e q).coeff a ∈ V := by
  classical
  have hX : ∀ v : jacAux s m,
      (X v : MvPolynomial (jacAux s m) R) ∈
          (MvPolynomial.map (σ := jacAux s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨X v, map_X _ _⟩
  have hG : ∀ v : arithmeticSubmodMatrix_58 s m,
      mvPolyAux_601 p R v ∈ (MvPolynomial.map (σ := jacAux s m) (algebraMap K R)).range := by
    rintro ⟨_ | i, j⟩
    · simp only [mvPolyAux_601]
      exact hX _
    · simp only [mvPolyAux_601]
      exact mul_mem (pow_mem (hX _) _) (hX _)
  rw [mvPolyAux_430, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [mul_assoc]
  exact algebraMapRange V (aevalMemV p e q V hq b)
    (mul_mem (pow_mem (hX _) _) (prod_mem fun v _ => pow_mem (hG v) _)) a
/-- 逐点验证求值恒等式。 -/
theorem evalEq_261 {R A : Type} [CommRing R] [CommRing A] {s m : ℕ} (e : Fin s → ℤ) (q : mvPolyWittVector_2 R s m)
    (f : R →+* A) (y : arithmeticSubmodMatrix_58 s m → A) :
    eval₂ f y (aeval (mvPolyAux_628 p R e) q) =
      eval₂ f (fun v => (wittVector_95 p y (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff
          ((v.2 : ℕ) + 1)) q := by
  have hk : (eval₂Hom f y).comp (algebraMap R (MvPolynomial (arithmeticSubmodMatrix_58 s m) R)) = f :=
    RingHom.ext fun r => by simp
  show eval₂Hom f y (aeval (mvPolyAux_628 p R e) q) = _
  rw [aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, mvPolyAux_628]
  rw [← WittVector.map_coeff, wittVectorEq_110]
  simp
/-- 改写后证明幂恒等式。 -/
theorem powEqMul_39 {A : Type} [CommRing A] {x₀ x' u₀ wittVector_125 a t : A} {k₁ k₂ : ℕ} (hx : x₀ * x' = 1)
    (ha : u₀ * a = 1) (ht : t * wittVector_125 = u₀ ^ 1) (h0 : x₀ * u₀ ^ k₁ = u₀ ^ k₂ * wittVector_125) :
    x' * u₀ ^ k₂ * a ^ k₁ = t * a := by
  have haux : a ^ k₁ * u₀ ^ k₁ = 1 := by rw [← mul_pow, mul_comm, ha, one_pow]
  linear_combination (-(x' * u₀ ^ k₂ * a ^ k₁)) * ha - x' * u₀ ^ k₂ * a ^ k₁ * a * ht -
    t * a * x' * a ^ k₁ * h0 + t * a * a ^ k₁ * u₀ ^ k₁ * hx + t * a * haux
/-- 由整数约束推出系数恒等式。 -/
theorem wittVectorCoeff_4 {A : Type} [CommRing A] [CharP A p] (wittVector_115 : CharPWittVectorCond_2 p) {s m : ℕ}
    (e : Fin s → ℤ)
    (x u' : Fin s → WittVector p A) (u : WittVector p A) (x' t : Fin s → A) (a : A)
    (hx : ∀ i, (x i).coeff 0 * x' i = 1) (ha : u.coeff 0 * a = 1)
    (ht : ∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ 1)
    (hrel : ∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j)
    (i : Fin s) {n : ℕ} (hn : n ≤ m) :
    (wittVector_95 p (coeffAux_25 p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i).coeff n =
      x' i ^ p ^ n * (x i).coeff n := by
  have hα : WittVector.truncate (m + 1) (inlE p 1 fun j =>
      coeffAux_25 p (m := m) u u' a (fun i => t i * a) (none, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p a * u) := by
    rw [WVD.wittIffCoeff]
    intro j hj
    rw [WVD.wittEqCoeff]
    rcases j with _ | j
    · rw [inlEqEq_6, pow_zero, pow_one]
      linear_combination -ha
    · rw [inlEqEq_4 p _ _ (by omega : j < m)]
      rfl
  have hβ : WittVector.truncate (m + 1)
      (inlE p 1 fun j => coeffAux_25 p (m := m) u u' a (fun i => t i * a) (some i, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (t i * a) * u' i) := by
    rw [WVD.wittIffCoeff]
    intro j hj
    rw [WVD.wittEqCoeff]
    rcases j with _ | j
    · rw [inlEqEq_6, pow_zero, pow_one]
      linear_combination -ha - a * ht i
    · rw [inlEqEq_4 p _ _ (by omega : j < m)]
      rfl
  have htrAux : WittVector.truncate (m + 1)
      (wittVector_95 p (coeffAux_25 p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i) =
      WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ (e i % (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (t i * a) * u' i)) := by
    rw [wittVector_95, map_mul, map_pow, hα, hβ, ← map_pow, ← map_mul]
  have h0 : (x i).coeff 0 * u.coeff 0 ^ (-e i).toNat =
      u.coeff 0 ^ (e i).toNat * (u' i).coeff 0 := by
    have h := hrel i 0 (Nat.zero_le _)
    rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeffEq_4, coeffEq_4] at h
  have hc : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i * a :=
      powEqMul_39 (hx i) ha (ht i) h0
  rw [WVD.wittIffCoeff.1 htrAux n hn, ← hc,
      ← wittVector_115 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hrel i) n hn,
    WVD.wittEqCoeff]
/-- 改写后证明系数恒等式。 -/
theorem inlCoeff_4 {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {s m : ℕ}
    (u : WittVector p A)
    (u' : Fin s → WittVector p A) (t : Fin s → A) (a : A) (ha : u.coeff 0 * a = 1)
    (v : arithmeticSubmodMatrix_58 s m) :
    elimCoeff p (m := m) u u' t (Sum.inl (none, 0)) ^ arithmeticSubmodMatrix_52 p v * coeffAux_25 p u u' a
        (fun i => t i * a) v =
      eval₂ f (elimCoeff p u u' t) (mvPolyAux_601 p R v) := by
  obtain ⟨_ | i, j⟩ := v
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [mvPolyAux_601, coeffAux_25, arithmeticSubmodMatrix_52, eval₂_X, elimCoeff, Sum.elim_inl, Option.elim_none,
        Fin.val_zero,
      Fin.val_succ]
    linear_combination u.coeff ((j : ℕ) + 1) * h
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [mvPolyAux_601, coeffAux_25, arithmeticSubmodMatrix_52, eval₂_mul, eval₂_pow, eval₂_X, elimCoeff, Sum.elim_inl,
        Sum.elim_inr,
      Option.elim_none, Option.elim_some, Fin.val_zero, Fin.val_succ]
    linear_combination t i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1) * h
end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.HqSubsingletonOrNontrivialTheory
open MvPolynomial Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.HqSubsingletonOrNontrivialTheory in
/-- 逐点验证该结论。 -/
theorem Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.primeCharP_4 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.ArithSubmodMatrixCond_7 p K := by
  intro p _ K _ _ wittVector_115 familyAux_3 R _ _ s m W V q hV hW e
  unfold Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.SubalgebraEndMvPolyCond
  refine ⟨mvPolyAux_430 p R W e q, mvPolyMemV_2 p e q V hV, mvPolyAux_408 p K e q hW, ?_⟩
  intro A _ _ f x u' u x' t hx hu ht hrel
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  have hz : Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.elimCoeff p u u' t (Sum.inl (none, 0) : Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.jacAux s m) =
      u.coeff 0 := by
    simp [Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.elimCoeff]
  have key := familyAux_3 R A (arithmeticSubmodMatrix_58 s m) (Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.jacAux s m) f.toRingHom (arithmeticSubmodMatrix_52 p) W
    (aeval (mvPolyAux_628 p R e) q) (coeffAux_25 p u u' a fun i => t i * a) (mvPolyAux_601 p R)
        (Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.elimCoeff p u u' t)
    (Sum.inl (none, 0)) (fun b hb => (finsuppBound_20 p b).trans (aevalMvPoly_13 p K e q hW b hb))
    (inlCoeff_4 p f.toRingHom u u' t a ha)
  rw [hz] at key
  rw [mvPolyAux_430]
  refine Eq.trans ?_ key
  rw [evalEq_261]
  congr 2
  funext v
  rw [wittVectorCoeff_4 p wittVector_115 e x u' u x' t a hx ha ht hrel v.1 (Nat.succ_le_of_lt v.2.isLt),
      mul_comm]
end
end
end

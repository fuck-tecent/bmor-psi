import Conjectures.Goldbach.AlreadSumProduct.SharpInequalityAssembly
import Conjectures.Goldbach.AlreadSumProduct.SumProductEstimates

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

/-! 控制代入数域元素后的多项式高度。比较交比与坐标的高度。用增长函数约束多项式的次数和系数。 -/

/- P.M46334 -/
section
namespace Arithmetic.V.BddDegA
open Height Finset Module
section PlaceA
variable {K : Type*} [Field K]
/-- 证明 1 ≤ ⨆ i : Fin (N + 1), v (c i)。 -/ theorem oneLeAdd_2 (v : AbsoluteValue K ℝ) {N : ℕ} {c : ℕ → K} (hc : c N = 1) :
    1 ≤ ⨆ i : Fin (N + 1), v (c i) := by
  have h := le_ciSup (Finite.bddAbove_range fun i : Fin (N + 1) => v (c i)) (Fin.last N)
  simpa [hc] using h
/-- 证明 v (c i) ≤ ⨆ j : Fin (N + 1), v (c j)。 -/ theorem addBound_232 (v : AbsoluteValue K ℝ) {N : ℕ} (c : ℕ → K) {i : ℕ} (hi : i ≤ N) :
    v (c i) ≤ ⨆ j : Fin (N + 1), v (c j) :=
  le_ciSup (f := fun j : Fin (N + 1) => v (c j)) (Finite.bddAbove_range _) ⟨i, by omega⟩
/-- 证明 α ^ N = -∑ i ∈ range N, c i * α ^ i。 -/ theorem powEqRange_3 {N : ℕ} {c : ℕ → K} (hc : c N = 1) {α : K}
    (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) : α ^ N = -∑ i ∈ range N, c i * α ^ i := by
  rw [sum_range_succ, hc, one_mul] at h
  linear_combination h
/-- 估计 max (v α) 1 的上界。 -/ theorem maxLeAdd_3 (v : AbsoluteValue K ℝ) {N : ℕ} {c : ℕ → K} (hc : c N = 1) {α : K}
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
/-- 估计 max (v α) 1 的上界。 -/ theorem maxLeAdd_2 (v : AbsoluteValue K ℝ) (hvAux : IsNonarchimedean v)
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
/-- 证明条件 HasFiniteMulSupport。 -/ theorem hasFiniteMulSupportAdmissibleAbs_2 (x : K) :
    Function.HasFiniteMulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
      max ((v : AbsoluteValue K ℝ) x) 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  · exact (AdmissibleAbsValues.hasFiniteMulSupport hx).comp (g := fun t : ℝ => max t 1) (by simp)
/-- 证明条件 HasFiniteMulSupport。 -/ theorem hasFiniteMulSupportAdmissibleAbs {N : ℕ} {c : ℕ → K} (hc : c N = 1) :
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
/-- 估计 mulHeight₁ α 的上界。 -/ theorem mulHeightLeTotalWeight_2 {N : ℕ} {c : ℕ → K} (hc : c N = 1) {α : K}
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
      ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i : Fin (N + 1), (v : AbsoluteValue K ℝ) (c i) :=
    finprod_le_finprod₀ (hasFiniteMulSupportAdmissibleAbs_2 α)
      (fun v => zero_le_one.trans (le_max_right _ _)) (hasFiniteMulSupportAdmissibleAbs hc)
      (fun v => maxLeAdd_2 _
        (AdmissibleAbsValues.isNonarchimedean _ v.2) hc h)
  have hprodA : 0 ≤ (Multiset.map (fun v : AbsoluteValue K ℝ => ⨆ i : Fin (N + 1), v (c i))
      AdmissibleAbsValues.archAbsVal).prod :=
    Multiset.prod_nonneg fun x hx => by
      obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hx
      exact hnn v
  calc _ ≤ (2 ^ totalWeight K * (Multiset.map (fun v : AbsoluteValue K ℝ => ⨆ i : Fin (N + 1), v (c i))
          AdmissibleAbsValues.archAbsVal).prod) *
        ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i : Fin (N + 1), (v : AbsoluteValue K ℝ) (c i) :=
        mul_le_mul hExpBound_8 hnon (finprod_nonneg fun v => zero_le_one.trans (le_max_right _ _))
          (mul_nonneg (by positivity) hprodA)
    _ = _ := mul_assoc _ _ _
end primeAlgNumbers
/-- 估计 logHeight₁ α 的上界。 -/ theorem logHeightLeTotalWeight {F : Type*} [Field F] [NumberField F] {N : ℕ} {c : ℕ → F}
    (hc : c N = 1) {α : F} (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) :
    logHeight₁ α ≤ logHeight (fun e : Fin (N + 1) => c e) + finrank ℚ F * Real.log 2 := by
  have key := mulHeightLeTotalWeight_2 hc h
  rw [NumberField.totalWeight_eq_finrank] at key
  have h1 := one_le_mulHeight₁ α
  have h2 : (0 : ℝ) < 2 ^ finrank ℚ F := by positivity
  have hpos : 0 < mulHeight (fun e : Fin (N + 1) => c e) :=
    pos_of_mul_pos_right (by linarith) h2.le
  rw [logHeight₁_eq_log_mulHeight₁, logHeight_eq_log_mulHeight]
  calc Real.log (mulHeight₁ α) ≤ Real.log (2 ^ finrank ℚ F * mulHeight (fun e : Fin (N + 1) => c e)) :=
        Real.log_le_log (by linarith) key
    _ = _ := by
        rw [Real.log_mul h2.ne' hpos.ne', Real.log_pow]
        ring
/-- 证明条件 NumFieldPolyCond_5。 -/ theorem leadingCoeffPoly : NumFieldPolyCond_5 := by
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

/- P.M49236 -/
section
namespace Arithmetic.V.BddDegA
open Height
variable {K : Type*} [Field K]
/-- 化简左端为 y i。 -/ theorem prodEqSingleEq {n : ℕ} (y : Fin n → K) (i : Fin n) :
    ∏ a, (![y a, 1] : Fin 2 → K) (if a = i then 0 else 1) = y i := by
  rw [Finset.prod_eq_single i (fun a _ ha => by simp [ha]) (by simp)]
  simp
/-- 证明 logHeight y ≤ ∑ i, logHeight₁ (y i)。 -/ theorem heightBound_2 [AdmissibleAbsValues K] {n : ℕ} (y : Fin n → K) :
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
/-- 证明条件 NumFieldLogHeightCond_8。 -/ theorem heightBound_6 : NumFieldLogHeightCond_8 := fun _ _ _ _ y _ => heightBound_2 y
end Arithmetic.V.BddDegA
end

/- P.M04040 -/
section
namespace Arithmetic.V.BddDegA
open Height MvPolynomial NumberField Module
section Integer
variable {σ : Type*}
/-- 证明 v (n : F) ≤ |(n : ℝ)|。 -/ theorem succAddLeLe {F : Type*} [Field F] (v : AbsoluteValue F ℝ) (n : ℤ) :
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
/-- 选取 N 使 N ≠ 0。 -/ theorem nNeMvPoly_4 (p : MvPolynomial σ ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ q : MvPolynomial σ ℤ, map (Int.castRingHom ℚ) q = (N : MvPolynomial σ ℚ) * p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    refine ⟨c.den, c.den_nz, monomial s c.num, ?_⟩
    rw [map_monomial, ← map_natCast (C : ℚ →+* MvPolynomial σ ℚ), C_mul_monomial]
    congr 1
    simp [mul_comm, Rat.mul_den_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, hN₁, q₁, h₁⟩ := hp
    obtain ⟨N₂, hN₂, q₂, h₂⟩ := hq
    refine ⟨N₁ * N₂, mul_ne_zero hN₁ hN₂, (N₂ : MvPolynomial σ ℤ) * q₁ + (N₁ : MvPolynomial σ ℤ) * q₂, ?_⟩
    simp only [map_add, map_mul, map_natCast, h₁, h₂]
    push_cast
    ring
end Integer
section Homogenize
variable {ι : Type*}
/-- 用有限和定义 mvPolyAux_150。 -/ noncomputable def mvPolyAux_150 (D : ℕ) (b : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ s ∈ b.support, monomial (Finsupp.single none (D - s.degree)) (b.coeff s) * rename some (monomial s 1)
/-- 证明条件 (mvPolyAux_150 D b).IsHomogeneous D。 -/ theorem mvPolyIsHomog_4 {D : ℕ} {b : MvPolynomial ι ℤ}
    (hb : ∀ s ∈ b.support, s.degree ≤ D) : (mvPolyAux_150 D b).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  have hs' : s.degree ≤ D := hb s hs
  have h := (isHomogeneous_monomial (b.coeff s) (Finsupp.degree_single none (D - s.degree))).mul
    ((isHomogeneous_monomial (1 : ℤ) (rfl : s.degree = s.degree)).rename_isHomogeneous (f := some))
  rwa [Nat.sub_add_cancel hs'] at h
/-- 化简左端为 eval₂ f r b。 -/ theorem evalEq_43 {F : Type*} [CommRing F] (f : ℤ →+* F) (D : ℕ) (b : MvPolynomial ι ℤ)
    (r : ι → F) : eval₂ f (fun o : Option ι => o.elim 1 r) (mvPolyAux_150 D b) = eval₂ f r b := by
  conv_rhs => rw [b.as_sum]
  simp only [mvPolyAux_150, eval₂_sum, eval₂_mul, eval₂_rename, eval₂_monomial]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.prod_single_index (by simp)]
  simp
end Homogenize
section primeAlgNumbers
variable {F : Type*} [Field F]
/-- 证明给定的系数界。 -/ theorem castRingHomLeSupport {σ : Type*} (v : AbsoluteValue F ℝ) (q : MvPolynomial σ ℤ) :
    ((map (Int.castRingHom F) q).coeff.sum fun _ c => v c) ≤ ∑ s ∈ q.support, |(q.coeff s : ℝ)| := by
  calc ((map (Int.castRingHom F) q).coeff.sum fun _ c => v c)
      = ∑ s ∈ (map (Int.castRingHom F) q).support, v ((map (Int.castRingHom F) q).coeff s) := rfl
    _ ≤ ∑ s ∈ q.support, v ((map (Int.castRingHom F) q).coeff s) :=
      Finset.sum_le_sum_of_subset_of_nonneg (support_map_subset _ _) fun _ _ _ => v.nonneg _
    _ ≤ ∑ s ∈ q.support, |(q.coeff s : ℝ)| := Finset.sum_le_sum fun s _ => by
      simpa [coeff_map] using succAddLeLe v (q.coeff s)
/-- 分类得 ∏ᶠ x, f x ≤ 1。 -/ theorem prodLeOne {α : Type*} {f : α → ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    ∏ᶠ x, f x ≤ 1 := by
  by_cases hf : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod f hf]
    exact Finset.prod_le_one₀ (fun x _ => h0 x) fun x _ => h1 x
  · rw [finprod_of_infinite_mulSupport hf]
variable [NumberField F]
/-- 以 A ^ finrank ℚ F 作为左端的上界。 -/ theorem maxLeFinrank {κ σ : Type*} (h : κ → MvPolynomial σ ℤ) {A : ℝ} (hA : 1 ≤ A)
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
  · refine prodLeOne (fun v => Real.iSup_nonneg fun j => le_max_of_le_right zero_le_one)
      fun v => Real.iSup_le (fun j => max_le (Real.iSup_le (fun s => ?_) zero_le_one) le_rfl) zero_le_one
    rw [coeff_map, eq_intCast]
    exact IsNonarchimedean.apply_intCast_le_one (by simp) (by simp) (fun a => by simp)
      (AdmissibleAbsValues.isNonarchimedean _ v.2)
end primeAlgNumbers
/-- 证明条件 MvPolyTotalDegreeCond_45。 -/ theorem prodNeZeroIffMvPoly : MvPolyTotalDegreeCond_45 := by
  classical
  intro ι κ _ _ a D ha
  choose N hN b hb using fun j => nNeMvPoly_4 (a j)
  set M : ℕ := ∏ j, N j
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hN j
  set b' : κ → MvPolynomial ι ℤ :=
    fun j => ((∏ i ∈ Finset.univ.erase j, N i : ℕ) : MvPolynomial ι ℤ) * b j
  have hb' : ∀ j, map (Int.castRingHom ℚ) (b' j) = C (M : ℚ) * a j := by
    intro j
    simp only [b', map_mul, map_natCast, hb j]
    rw [← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hdegAux : ∀ j, ∀ s ∈ (b' j).support, s.degree ≤ D := by
    intro j s hs
    have hs' : s ∈ (a j).support := by
      rw [MvPolynomial.mem_support_iff] at hs ⊢
      intro h0
      apply hs
      have := congrArg (·.coeff s) (hb' j)
      rw [coeff_map, coeff_C_mul, h0, mul_zero, eq_intCast] at this
      exact_mod_cast this
    exact (le_totalDegree hs').trans (ha j)
  set h : κ → MvPolynomial (Option ι) ℤ := fun j => mvPolyAux_150 D (b' j)
  set A : ℝ := max 1 (∑ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)|)
  have hA : 1 ≤ A := le_max_left _ _
  have hsum : ∀ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)| ≤ A := fun j =>
    le_max_of_le_right (Finset.single_le_sum (f := fun j => ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)|)
      (fun j _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  refine ⟨Real.log A, fun F _ _ r => ?_⟩
  have hp : ∀ j, (map (Int.castRingHom F) (h j)).IsHomogeneous D :=
    fun j => (mvPolyIsHomog_4 (hdegAux j)).map _
  have key := logHeight_eval_le hp (fun o : Option ι => o.elim 1 r)
  have conjAux_2 : (M : F) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hvalAux : (fun j => eval (fun o : Option ι => o.elim 1 r) (map (Int.castRingHom F) (h j))) =
      (M : F) • fun j => aeval r (a j) := by
    funext j
    have h1 : aeval r (map (Int.castRingHom ℚ) (b' j)) = eval₂ (Int.castRingHom F) r (b' j) := by
      rw [aeval_def, eval₂_map]
      congr 1
      exact RingHom.ext_int _ _
    rw [eval_map, evalEq_43, ← h1, hb' j, map_mul, aeval_C]
    simp
  rw [hvalAux, logHeight_smul_eq_logHeight _ conjAux_2] at key
  have hB := maxLeFinrank (F := F) h hA hsum
  have diffExp : Real.log (max (mulHeightBound fun j => map (Int.castRingHom F) (h j)) 1) ≤
      Real.log A * finrank ℚ F := by
    calc _ ≤ Real.log (A ^ finrank ℚ F) := Real.log_le_log (by positivity) hB
      _ = Real.log A * finrank ℚ F := by rw [Real.log_pow, mul_comm]
  linarith
end Arithmetic.V.BddDegA
end

/- P.M99136 -/
section
noncomputable section
namespace Arithmetic.SuperellipticCurves.Frame.Ultralimits
open Polynomial NumberField Height Module Arithmetic.SuperellipticCurves.Frame
/-- 给出 logHeightNatDegree g 的等价表达式。 -/ def NumFieldNatDegreeCond_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F[X]), natDegreeAux_3 g ≠ 0 →
  logHeightNatDegree g = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (natDegreeCoeff_2 v.1 g) +
    ∑ᶠ w : FinitePlace F, Real.log (natDegreeCoeff_2 w.1 g)
/-- 规定 w (r - r') ≤ 4 * natDegreeCoeff_2 w g 等条件。 -/ def CharZeroAbsValCond_14 : Prop := ∀ (K : Type) [Field K] [CharZero K] (w : AbsoluteValue K ℝ) (g : K[X]) (r r' : K),
  g.Monic → 2 ≤ g.natDegree → g.eval r = 0 → g.eval r' = 0 →
    w (r - r') ≤ 4 * natDegreeCoeff_2 w g ∧ (IsNonarchimedean w → w (r - r') ≤ natDegreeCoeff_2 w g)
/-- 估计对数高度的上界。 -/ def NumFieldMonicCond_2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (g : L[X]) (r₁ r₂ r₃ : L), g.Monic →
  2 ≤ g.natDegree → g.eval r₁ = 0 → g.eval r₂ = 0 → g.eval r₃ = 0 → r₃ ≠ r₂ →
    logHeight₁ ((r₁ - r₂) / (r₃ - r₂)) ≤ logHeightNatDegree g + finrank ℚ L * Real.log 4
/-- 规定条件 NumFieldMonicCond_2。 -/ def ArithFrameCond_8 : Prop := NumFieldNatDegreeCond_9 → CharZeroAbsValCond_14 → NumFieldMonicCond_2
/-- 将左端的有限和写成右端的维数。 -/ def NumFieldInfinitePlaceCond_35 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (φ : InfinitePlace F → ℝ), ∑ w : InfinitePlace L, (w.mult : ℝ) * φ (w.comap (algebraMap F L)) =
    finrank F L * ∑ v : InfinitePlace F, (v.mult : ℝ) * φ v
/-- 将左端的有限支撑和写成右端的维数。 -/ def NumFieldFinitePlaceCond_50 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {ι : Type} [Finite ι] (x : ι → F), x ≠ 0 →
    ∑ᶠ w : FinitePlace L, Real.log (⨆ i, w (algebraMap F L (x i))) =
      finrank F L * ∑ᶠ v : FinitePlace F, Real.log (⨆ i, v (x i))
/-- 规定左端为 finrank F L * logHeight x。 -/ def NumFieldHeightCond_3 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {ι : Type} [Finite ι] (x : ι → F), logHeight (fun i => algebraMap F L (x i)) = finrank F L * logHeight x
/-- 规定条件 NumFieldHeightCond_3。 -/ def ArithFrameCond_4 : Prop := NumFieldInfinitePlaceCond_35 → NumFieldFinitePlaceCond_50 → NumFieldHeightCond_3
/-- 规定所列各项对数高度条件。 -/ def NumFieldAlgebraMapCond_7 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
  (∀ g : F[X], logHeightNatDegree (g.map (algebraMap F L)) = finrank F L * logHeightNatDegree g) ∧
    ∀ (f : F[X]) (t : F), evalTaylor (f.map (algebraMap F L)) (algebraMap F L t) = finrank F L * evalTaylor f t
/-- 规定条件 NumFieldAlgebraMapCond_7。 -/ def ArithFrameCond_5 : Prop := NumFieldHeightCond_3 → NumFieldAlgebraMapCond_7
end Arithmetic.SuperellipticCurves.Frame.Ultralimits
end
end

/- P.M80055 -/
section
noncomputable section
namespace Arithmetic.SuperellipticCurves.Frame.Ultralimits
open Polynomial NumberField Height Module Arithmetic.SuperellipticCurves.Frame
/-- 给出 evalTaylor_2 (∏ j, (X - C (e j))) t 的等价表达式。 -/ def EvalTaylorCond : Prop := ∀ (K : Type) [Field K] {M : ℕ} (e : Fin M → K) (t : K), (∀ j, e j ≠ t) →
  evalTaylor_2 (∏ j, (X - C (e j))) t = ∏ j, (X - C (1 / (e j - t)))
/-- 要求存在满足条件的实数 A。 -/ def NumFieldInjectiveCond_19 : Prop := ∀ M : ℕ, 3 ≤ M → ∃ A : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin M → L),
  Function.Injective e → (∀ j, e j ≠ 0) → (∀ j, e j ≠ 1) → ∀ η : ℝ,
    logHeightNatDegree (∏ j, (X - C (e j))) ≤ η → evalTaylor (∏ j, (X - C (e j))) 0 ≤ η →
      evalTaylor (∏ j, (X - C (e j))) 1 ≤ η →
        (∀ j, logHeight₁ (e j) ≤ A * (finrank ℚ L + η)) ∧
          ∀ t : L, (∀ j, e j ≠ t) → logHeight₁ t ≤ A * (finrank ℚ L + η + evalTaylor (∏ j, (X - C (e j))) t)
/-- 规定条件 NumFieldInjectiveCond_19。 -/ def ArithFrameCond_7 : Prop := NumFieldMonicCond_2 → EvalTaylorCond → NumFieldInjectiveCond_19
/-- 比较系数与有限和。 -/ def NumFieldLogHeightCond_6 : Prop := ∀ (L : Type) [Field L] [NumberField L] {M : ℕ} (e : Fin M → L) (i : ℕ),
  logHeight₁ ((∏ j, (X - C (e j))).coeff i) ≤ ∑ j, logHeight₁ (e j) + M * finrank ℚ L * Real.log 2
/-- 要求存在 L 等，使所列约束同时成立。 -/ def NumFieldMonicCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : F[X]), f.Monic → f.Separable →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (e : Fin f.natDegree → L),
    Function.Injective e ∧ f.map (algebraMap F L) = ∏ j, (X - C (e j))
/-- 规定条件 NumFieldMonicCond_3。 -/ def ArithFrameCond : Prop :=
  NumFieldInjectiveCond_19 → NumFieldLogHeightCond_6 → NumFieldHeightCond_3 → NumFieldAlgebraMapCond_7 → NumFieldMonicCond_4 → NumFieldMonicCond_3
end Arithmetic.SuperellipticCurves.Frame.Ultralimits
end
end

/- P.M91365 -/
section
noncomputable section
namespace Arithmetic.SuperellipticCurves.Frame.Ultralimits
open Polynomial NumberField Height Module Arithmetic.SuperellipticCurves.Frame
namespace ArithFrameCond
/-- 给出 logHeight₁ (algebraMap F L x) 的等价表达式。 -/ theorem heightEqFinrank_3 (hB : NumFieldHeightCond_3) (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (x : F) :
    logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← hB F L ![x, 1]]
  congr 1
  funext i
  fin_cases i <;> simp
/-- 证明 logHeightNatDegree g 非负。 -/ theorem valueNonneg_428 {F : Type} [Field F] [NumberField F] (g : F[X]) : 0 ≤ logHeightNatDegree g :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
/-- 证明 (∏ j, (X - C (e j))).eval (e i) = 0。 -/ theorem evalEqZero_170 {L : Type} [Field L] {M : ℕ} (e : Fin M → L) (i : Fin M) :
    (∏ j, (X - C (e j))).eval (e i) = 0 := by
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
end ArithFrameCond
open ArithFrameCond in
/-- 证明条件 ArithFrameCond。 -/ theorem hAMax : ArithFrameCond := by
  intro hS hC hB hM hE M hM3
  obtain ⟨A', hA'⟩ := hS M hM3
  set B := max A' 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hAB : A' ≤ B := le_max_left _ _
  refine ⟨M * B + M * Real.log 2 + B + 1, ?_⟩
  intro F _ _ f hmonAux hdegAux hsep h0 h1 η hη hValueNonneg_21 hOneBd22
  subst hdegAux
  obtain ⟨L, _, _, _, e, he, hfe⟩ := hE F f hmonAux hsep
  set k : ℕ := finrank F L with hk
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have hkAux : (0 : ℝ) < k := by exact_mod_cast Module.finrank_pos
  have algebraMapAux_150 : (finrank ℚ L : ℝ) = finrank ℚ F * k := by
    rw [hk, ← Module.finrank_mul_finrank ℚ F L]; push_cast; ring
  have hValueNonnegEq_21 : 0 ≤ η := (valueNonneg_428 f).trans hη
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hLog3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hNatDegreeEqCastNonneg : (0 : ℝ) ≤ f.natDegree := Nat.cast_nonneg _
  have hvalAux : ∀ x : F, (∏ j, (X - C (e j))).eval (algebraMap F L x) = algebraMap F L (f.eval x) := by
    intro x; rw [← hfe, eval_map_apply]
  have oneLeExpExp : ∀ x : F, f.eval x ≠ 0 → ∀ j, e j ≠ algebraMap F L x := by
    intro x hx j hj
    have := evalEqZero_170 e j
    rw [hj, hvalAux] at this
    exact hx ((map_eq_zero_iff _ (algebraMap F L).injective).1 this)
  have hsh : logHeightNatDegree (∏ j, (X - C (e j))) ≤ k * η := by
    rw [← hfe, (hM F L).1]; exact mul_le_mul_of_nonneg_left hη hkAux.le
  have hptAux : ∀ t : F, evalTaylor (∏ j, (X - C (e j))) (algebraMap F L t) = k * evalTaylor f t := by
    intro t; rw [← hfe, (hM F L).2]
  have hAddZeroEq : evalTaylor (∏ j, (X - C (e j))) 0 ≤ k * η := by
    rw [← map_zero (algebraMap F L), hptAux]; exact mul_le_mul_of_nonneg_left hValueNonneg_21 hkAux.le
  have hWiEq : evalTaylor (∏ j, (X - C (e j))) 1 ≤ k * η := by
    rw [← map_one (algebraMap F L), hptAux]; exact mul_le_mul_of_nonneg_left hOneBd22 hkAux.le
  have he0 : ∀ j, e j ≠ 0 := fun j => by simpa using oneLeExpExp 0 h0 j
  have he1 : ∀ j, e j ≠ 1 := fun j => by simpa using oneLeExpExp 1 h1 j
  obtain ⟨hroots, hsmoothAux_2⟩ := hA' L e he he0 he1 (k * η) hsh hAddZeroEq hWiEq
  constructor
  · intro i
    have hci := hC L e i
    rw [← hfe, coeff_map, heightEqFinrank_3 hB] at hci
    have hsum : ∑ j, logHeight₁ (e j) ≤ f.natDegree * (A' * (finrank ℚ L + k * η)) := by
      calc ∑ j, logHeight₁ (e j) ≤ ∑ _j : Fin f.natDegree, A' * (finrank ℚ L + k * η) :=
            Finset.sum_le_sum fun j _ => hroots j
        _ = _ := by simp
    have hmainA : k * logHeight₁ (f.coeff i) ≤
        k * (f.natDegree * A' * (finrank ℚ F + η) + f.natDegree * finrank ℚ F * Real.log 2) := by
      rw [algebraMapAux_150] at hci hsum
      linarith
    have hc := le_of_mul_le_mul_left hmainA hkAux
    have hx : 0 ≤ (finrank ℚ F : ℝ) + η := by linarith
    have h1Impl : f.natDegree * A' * (finrank ℚ F + η) ≤ f.natDegree * B * (finrank ℚ F + η) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB hNatDegreeEqCastNonneg) hx
    have h2' : f.natDegree * finrank ℚ F * Real.log 2 ≤ f.natDegree * Real.log 2 * (finrank ℚ F + η) := by
      nlinarith [mul_nonneg hNatDegreeEqCastNonneg hLog3]
    nlinarith [mul_nonneg (add_nonneg hB0 zero_le_one) hx]
  · intro t ht
    have h := hsmoothAux_2 (algebraMap F L t) (oneLeExpExp t ht)
    rw [heightEqFinrank_3 hB, hptAux, algebraMapAux_150] at h
    have hmainA : k * logHeight₁ t ≤ k * (A' * (finrank ℚ F + η + evalTaylor f t)) := by linarith
    have hc := le_of_mul_le_mul_left hmainA hkAux
    have hx : 0 ≤ (finrank ℚ F : ℝ) + η + evalTaylor f t := by
      linarith [valueNonneg_428 (evalTaylor_2 f t), show evalTaylor f t = logHeightNatDegree (evalTaylor_2 f t) from rfl]
    have hBA : A' ≤ f.natDegree * B + f.natDegree * Real.log 2 + B + 1 := by
      nlinarith [mul_nonneg hNatDegreeEqCastNonneg hB0, mul_nonneg hNatDegreeEqCastNonneg hLog3]
    exact hc.trans (mul_le_mul_of_nonneg_right hBA hx)
end Arithmetic.SuperellipticCurves.Frame.Ultralimits
end
end

/- P.M96140 -/
section
noncomputable section
namespace Arithmetic.SuperellipticCurves.Frame.Ultralimits
open Polynomial NumberField Height Module
namespace NumFieldLogHeightCond_6
variable {K : Type} [Field K]
/-- 估计 v ((∏ j, (X - C (e j))).coeff i) 的上界。 -/ theorem coeffLeMax_4 (v : AbsoluteValue K ℝ) {c : ℝ} (hc : 1 ≤ c)
    (hvAux : ∀ a b, v (a - b) ≤ c * max (v a) (v b)) {M : ℕ} (e : Fin M → K) (i : ℕ) :
    v ((∏ j, (X - C (e j))).coeff i) ≤ c ^ M * ∏ j, max (v (e j)) 1 := by
  induction M generalizing i with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, coeff_one, pow_zero, mul_one]
    split_ifs <;> simp
  | succ M ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_sub, pow_succ]
    set p := ∏ j : Fin M, (X - C (e j.castSucc))
    set a := e (Fin.last M)
    set B := c ^ M * ∏ j : Fin M, max (v (e j.castSucc)) 1
    have hB : ∀ k, v (p.coeff k) ≤ B := ih (fun j => e j.castSucc)
    have hB0 : 0 ≤ B := by
      have : 0 ≤ c := by linarith
      positivity
    have ha : 1 ≤ max (v a) 1 := le_max_right _ _
    have hshift : v ((p * X).coeff i) ≤ B := by
      rcases i with _ | i
      · simp [hB0]
      · simpa [coeff_mul_X] using hB i
    have hlowAux : v ((p * C a).coeff i) ≤ B * max (v a) 1 := by
      rw [coeff_mul_C, map_mul]
      exact mul_le_mul (hB i) (le_max_left _ _) (v.nonneg _) hB0
    rw [coeff_sub]
    calc v ((p * X).coeff i - (p * C a).coeff i)
        ≤ c * max (v ((p * X).coeff i)) (v ((p * C a).coeff i)) := hvAux _ _
      _ ≤ c * (B * max (v a) 1) := by
          gcongr
          exact max_le (hshift.trans (le_mul_of_one_le_right hB0 ha)) hlowAux
      _ = c ^ M * c * ((∏ j : Fin M, max (v (e j.castSucc)) 1) * max (v a) 1) := by ring
/-- 以 2 ^ M * ∏ j, max (v (e j)) 1 作为左端的上界。 -/ theorem maxBound_141 (v : AbsoluteValue K ℝ) {M : ℕ} (e : Fin M → K) (i : ℕ) :
    max (v ((∏ j, (X - C (e j))).coeff i)) 1 ≤ 2 ^ M * ∏ j, max (v (e j)) 1 := by
  have hvAux : ∀ a b, v (a - b) ≤ 2 * max (v a) (v b) := fun a b => by
    have h := v.add_le a (-b)
    rw [← sub_eq_add_neg, map_neg_eq_map] at h
    linarith [le_max_left (v a) (v b), le_max_right (v a) (v b)]
  have h1 : 1 ≤ (2 : ℝ) ^ M * ∏ j, max (v (e j)) 1 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
      (Finset.one_le_prod₀ fun _ _ => le_max_right _ _)
  exact max_le (coeffLeMax_4 v one_le_two hvAux e i) h1
/-- 以 ∏ j, max (v (e j)) 1 作为左端的上界。 -/ theorem maxBound_57 {v : AbsoluteValue K ℝ} (hna : IsNonarchimedean v)
    {M : ℕ} (e : Fin M → K) (i : ℕ) :
    max (v ((∏ j, (X - C (e j))).coeff i)) 1 ≤ ∏ j, max (v (e j)) 1 := by
  have hvAux : ∀ a b, v (a - b) ≤ 1 * max (v a) (v b) := fun a b => by
    simpa [sub_eq_add_neg] using hna a (-b)
  have h := coeffLeMax_4 v le_rfl hvAux e i
  rw [one_pow, one_mul] at h
  exact max_le h (Finset.one_le_prod₀ fun _ _ => le_max_right _ _)
/-- 证明关于支撑的条件。 -/ theorem nonarchAbsValMax [AdmissibleAbsValues K] (x : K) :
    (fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) ↦ max (v.val x) 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  · refine Set.Finite.subset (AdmissibleAbsValues.hasFiniteMulSupport hx) fun v hvAux => ?_
    simp only [Function.mem_mulSupport] at hvAux ⊢
    contrapose! hvAux
    simp [hvAux]
/-- 估计系数的上界。 -/ theorem mulHeightLeTotalWeight_11 [AdmissibleAbsValues K] {M : ℕ} (e : Fin M → K) (i : ℕ) :
    mulHeight₁ ((∏ j, (X - C (e j))).coeff i) ≤ ((2 : ℝ) ^ M) ^ totalWeight K * ∏ j, mulHeight₁ (e j) := by
  simp only [Height.mulHeight₁_eq, totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ fun j _ => nonarchAbsValMax (e j), ← Multiset.prod_map_prod, ← mul_assoc, ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ _ ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity)
      fun v _ ↦ maxBound_141 v e i
  · exact finprod_le_finprod₀ (nonarchAbsValMax _) (fun _ ↦ by positivity)
      (Function.HasFiniteMulSupport.prod (fun j => nonarchAbsValMax (e j)) _) fun v ↦
      maxBound_57 (AdmissibleAbsValues.isNonarchimedean _ v.prop) e i
end NumFieldLogHeightCond_6
/-- 证明条件 NumFieldLogHeightCond_6。 -/ theorem coeffHeight : NumFieldLogHeightCond_6 := by
  intro L _ _ M e i
  have h := NumFieldLogHeightCond_6.mulHeightLeTotalWeight_11 e i
  rw [totalWeight_eq_finrank L] at h
  have hpos : ∀ j ∈ Finset.univ, mulHeight₁ (e j) ≠ 0 := fun j _ => mulHeight₁_ne_zero (e j)
  have h2 : (0 : ℝ) < ((2 : ℝ) ^ M) ^ finrank ℚ L := by positivity
  have h3 := Real.log_le_log (mulHeight₁_pos ((∏ j, (X - C (e j))).coeff i)) h
  rw [Real.log_mul h2.ne' (Finset.prod_ne_zero_iff.mpr hpos), Real.log_prod hpos,
    Real.log_pow, Real.log_pow] at h3
  simp only [logHeight₁_eq_log_mulHeight₁]
  linarith
end Arithmetic.SuperellipticCurves.Frame.Ultralimits
end
end

/- P.M78099 -/
section
noncomputable section
namespace Arithmetic.SuperellipticCurves.Frame.Ultralimits
open NumberField Module Finset
namespace NumFieldInfinitePlaceCond_35
/-- 给出有限和的等价表达式。 -/ theorem infinitePlaceEq_2 (K : Type) [Field K] [NumberField K] (g : InfinitePlace K → ℝ) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * g w = ∑ ψ : K →+* ℂ, g (InfinitePlace.mk ψ) := by
  classical
  rw [← Finset.univ.sum_fiberwise (fun ψ : K →+* ℂ => InfinitePlace.mk ψ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2], Finset.sum_const,
    nsmul_eq_mul, InfinitePlace.card_filter_mk_eq]
/-- 化简左端为 finrank F L。 -/ theorem univEqFinrank (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (σ : F →+* ℂ) [DecidablePred fun ψ : L →+* ℂ => ψ.comp (algebraMap F L) = σ] : #{ψ : L →+* ℂ | ψ.comp (algebraMap F L) = σ} = finrank F L := by
  let : Algebra F ℂ := σ.toAlgebra
  rw [← AlgHom.card F L ℂ, ← Finset.card_univ]
  symm
  refine Finset.card_nbij (fun f => (f : L →+* ℂ)) (fun f _ => ?_) AlgHom.coe_ringHom_injective.injOn
    (fun ψ hψ => ?_)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    ext x
    simp [RingHom.algebraMap_toAlgebra]
  · have hψ' : ψ.comp (algebraMap F L) = σ := by simpa using hψ
    exact ⟨⟨ψ, fun x => by simp [RingHom.algebraMap_toAlgebra, ← hψ']⟩, by simp, rfl⟩
end NumFieldInfinitePlaceCond_35
open NumFieldInfinitePlaceCond_35 in
/-- 证明条件 NumFieldInfinitePlaceCond_35。 -/ theorem mulSumSimpRw_2 : NumFieldInfinitePlaceCond_35 := by
  intro F L _ _ _ _ _ φ
  classical
  rw [infinitePlaceEq_2 L, infinitePlaceEq_2 F, Finset.mul_sum]
  simp_rw [InfinitePlace.comap_mk]
  rw [← Finset.univ.sum_fiberwise (fun ψ : L →+* ℂ => ψ.comp (algebraMap F L))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_congr rfl fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2], Finset.sum_const,
    nsmul_eq_mul, univEqFinrank F L σ]
end Arithmetic.SuperellipticCurves.Frame.Ultralimits
end
end

/- P.M28352 -/
section
noncomputable section
namespace Arithmetic.SuperellipticCurves.Frame.Ultralimits
open Polynomial
namespace NumFieldMonicCond_4
/-- 选取 e 使 Function.Injective e。 -/ theorem injectiveEqProd {L : Type} [Field L] (g : L[X]) (hm : g.Monic) (hs : g.Splits)
    (hn : g.roots.Nodup) :
    ∃ e : Fin g.natDegree → L, Function.Injective e ∧ g = ∏ j, (X - C (e j)) := by
  classical
  have hcard : g.roots.toFinset.card = g.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hn, hs.natDegree_eq_card_roots]
  let σ : Fin g.natDegree ≃ g.roots.toFinset := (finCongr hcard.symm).trans g.roots.toFinset.equivFin.symm
  refine ⟨fun j => (σ j : L), Subtype.val_injective.comp σ.injective, ?_⟩
  have hprodA : ∏ j, (X - C ((σ j : L))) = ∏ a ∈ g.roots.toFinset, (X - C a) := by
    rw [← Finset.prod_coe_sort g.roots.toFinset]
    exact Fintype.prod_equiv σ _ _ (fun _ => rfl)
  rw [hprodA, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hn.dedup]
  exact hs.eq_prod_roots_of_monic hm
end NumFieldMonicCond_4
/-- 证明条件 NumFieldMonicCond_4。 -/ theorem splittingFieldCharZero : NumFieldMonicCond_4 := by
  intro F _ _ f hm hs
  let L := SplittingField f
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : FiniteDimensional ℚ L := Module.Finite.trans F L
  have : NumberField L := ⟨⟩
  have hmapAux : (f.map (algebraMap F L)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap F L).injective f
  obtain ⟨e, he, hprodA⟩ := NumFieldMonicCond_4.injectiveEqProd (f.map (algebraMap F L)) (hm.map _)
    (SplittingField.splits f) (nodup_roots (hs.map))
  exact ⟨L, inferInstance, inferInstance, inferInstance, e ∘ Fin.cast hmapAux.symm,
    he.comp (Fin.cast_injective _), by
      refine hprodA.trans ?_
      exact (Fintype.prod_equiv (finCongr hmapAux.symm) _ _ (fun _ => rfl)).symm⟩
end Arithmetic.SuperellipticCurves.Frame.Ultralimits
end
end

/- P.M44756 -/
section
noncomputable section
namespace Arithmetic.SuperellipticCurves.Frame.Ultralimits
open NumberField Height Module
namespace ArithFrameCond_4
/-- 证明 ⨆ i, v (x i) 为正。 -/ theorem valuePos_170 {K : Type} [Field K] {ι : Type} [Finite ι] (v : AbsoluteValue K ℝ) {x : ι → K}
    (hx : x ≠ 0) : 0 < ⨆ i, v (x i) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (v.pos hj) (Finite.le_ciSup_of_le j le_rfl)
/-- 给出 logHeight x 的等价表达式。 -/ theorem heightEqInfinitePlace {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι] {x : ι → K}
    (hx : x ≠ 0) : logHeight x = ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (⨆ i, v (x i)) +
      ∑ᶠ w : FinitePlace K, Real.log (⨆ i, w (x i)) := by
  have hExpBound_8 : ∀ v : InfinitePlace K, 0 < ⨆ i, v (x i) := fun v => valuePos_170 v.1 hx
  have hfin : ∀ w : FinitePlace K, 0 < ⨆ i, w (x i) := fun w => valuePos_170 w.1 hx
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx,
    Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hExpBound_8 v) _).ne'
      (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) hfin).ne',
    Real.log_prod fun v _ => (pow_pos (hExpBound_8 v) _).ne', Real.log_finprod hfin]
  simp [Real.log_pow]
end ArithFrameCond_4
open ArithFrameCond_4 in
/-- 证明条件 ArithFrameCond_4。 -/ theorem algebraMapInjective : ArithFrameCond_4 := by
  intro hA hF F L _ _ _ _ _ ι _ x
  by_cases hx : x = 0
  · subst hx
    simp
  have hy : (fun i => algebraMap F L (x i)) ≠ 0 := by
    intro h
    apply hx
    funext i
    exact (algebraMap F L).injective (by simpa using congrFun h i)
  rw [heightEqInfinitePlace hy, heightEqInfinitePlace hx, hF F L x hx, mul_add,
    ← hA F L fun v => Real.log (⨆ i, v (x i))]
  simp [InfinitePlace.comap_apply]
end Arithmetic.SuperellipticCurves.Frame.Ultralimits
end
end

/- P.M22002 -/
section
namespace Arithmetic.V.SubIffFam
/-- 证明 a + b + 2 ≤ arithmeticAux a b。 -/ private lemma addBound_68 (a b : ℕ) : a + b + 2 ≤ arithmeticAux a b := by
  unfold arithmeticAux
  calc a + b + 2 = (a + b + 2) ^ 1 := (pow_one _).symm
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega))
/-- 证明 (arithmeticAux a) 单调。 -/ private lemma monotoneAux_19 (a : ℕ) : Monotone (arithmeticAux a) := fun _ _ h =>
  Nat.pow_le_pow_left (by omega) _
/-- 估计 a + 2 + (arithmeticAux a)^[i] b 的上界。 -/ private lemma powBoundAux_373 (a b : ℕ) :
    ∀ i, a + 2 + (arithmeticAux a)^[i] b ≤ (a + b + 2) ^ (a + 11) ^ (2 * i)
  | 0 => by simp; omega
  | i + 1 => by
    have ih := powBoundAux_373 a b i
    have hN : 2 ≤ a + b + 2 := by omega
    have hE : 1 ≤ (a + 11) ^ (2 * i) := Nat.one_le_pow _ _ (by omega)
    have hM : (arithmeticAux a)^[i + 1] b ≤ (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) := by
      rw [Function.iterate_succ_apply', pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    have hk : 1 ≤ (a + 11) ^ (2 * i) * (a + 10) ^ 2 :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hM2 : 2 ≤ (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) :=
      hN.trans ((pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) hk))
    have hexpAux : (a + 11) ^ (2 * i) * (a + 10) ^ 2 + 1 ≤ (a + 11) ^ (2 * (i + 1)) := by
      rw [show 2 * (i + 1) = 2 * i + 2 by ring, pow_add]
      nlinarith
    calc a + 2 + (arithmeticAux a)^[i + 1] b
        ≤ (a + b + 2) + (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) := by omega
      _ ≤ (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) * (a + b + 2) := by nlinarith
      _ = (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2 + 1) := (pow_succ _ _).symm
      _ ≤ (a + b + 2) ^ (a + 11) ^ (2 * (i + 1)) := Nat.pow_le_pow_right (by omega) hexpAux
namespace MonotoneCond
variable {a : ℕ} {G : ℕ → ℕ}
/-- 证明 id ≤ G。 -/ private lemma idLeG (hG : MonotoneCond a G) : id ≤ G := fun b =>
  (by omega : b ≤ a + b + 2).trans ((addBound_68 a b).trans (hG.2 b))
/-- 证明 G^[i] b ≤ G^[j] b'。 -/ private lemma powBoundAux_6 (hG : MonotoneCond a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (hG.1.iterate i hb).trans (Function.monotone_iterate_of_id_le hG.idLeG hij b')
/-- 证明 x ^ e ≤ G^[i + 1] b。 -/ private lemma derivle (hG : MonotoneCond a G) {i b x e : ℕ} (hx : x ≤ G^[i] b + a + 2)
    (he : e ≤ (a + 10) ^ 2) : x ^ e ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  calc x ^ e ≤ (a + G^[i] b + 2) ^ e := Nat.pow_le_pow_left (by omega) e
    _ ≤ (a + G^[i] b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
    _ ≤ G (G^[i] b) := hG.2 _
/-- 证明 1000 * (x + y + x * y + 1) ≤ G^[i + 1] b。 -/ private lemma mulLeMax (hG : MonotoneCond a G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    1000 * (x + y + x * y + 1) ≤ G^[i + 1] b := by
  have h1 : x + y + x * y + 1 ≤ (G^[i] b + 2) ^ 2 := by nlinarith
  have h2 : 1000 ≤ (G^[i] b + 2) ^ 10 :=
    (by norm_num : 1000 ≤ 2 ^ 10).trans (Nat.pow_le_pow_left (by omega) 10)
  calc 1000 * (x + y + x * y + 1) ≤ (G^[i] b + 2) ^ 10 * (G^[i] b + 2) ^ 2 :=
        Nat.mul_le_mul h2 h1
    _ = (G^[i] b + 2) ^ 12 := by ring
    _ ≤ G^[i + 1] b := hG.derivle (by omega)
        ((by norm_num : 12 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
/-- 证明条件 MatIsSymmCases a G^[9 ^ i] G'。 -/ private lemma iterateMonotoneIterateOfIdLe (hG : MonotoneCond a G) {i : ℕ} {G' : ℕ → ℕ}
    (h : ∀ b, G^[9 ^ (i + 1)] b ≤ G' b) : MatIsSymmCases a G^[9 ^ i] G' := by
  refine ⟨⟨hG.1.iterate _, fun b => (hG.2 b).trans ?_⟩, fun b => ?_⟩
  · simpa using Function.monotone_iterate_of_id_le hG.idLeG (Nat.one_le_pow i 9 (by omega)) b
  · rw [← Function.iterate_mul, ← pow_succ]
    exact h b
end MonotoneCond
/-- 证明条件 MonotoneCondCond。 -/ theorem monotoneLeRfl : MonotoneCondCond := fun a =>
  ⟨⟨monotoneAux_19 a, fun _ => le_rfl⟩,
    fun i b => (by omega : (arithmeticAux a)^[i] b ≤ a + 2 + (arithmeticAux a)^[i] b).trans
      (powBoundAux_373 a b i),
    fun _ hG => ⟨fun _ _ _ _ hij hb => hG.powBoundAux_6 hij hb,
      fun _ _ _ _ hx he => hG.derivle hx he,
      fun _ _ _ _ hx hy => ⟨hG.mulLeMax hx hy, by
        rw [Function.iterate_succ_apply']
        exact hG.1 hx⟩,
      fun _ _ h => hG.iterateMonotoneIterateOfIdLe h⟩⟩
end Arithmetic.V.SubIffFam
end

/- P.M03476 -/
section
namespace Arithmetic.V.DerivationCharZeroTheory
/-- 证明 matrixDet_2 d u = matrixDet d u。 -/ theorem matrixEq_251 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K)
    (u : ι → K) : matrixDet_2 d u = matrixDet d u :=
  (Matrix.det_transpose _).symm
/-- 证明 z.val x = z.φ x。 -/ theorem eval13 {K F : Type} [Field K] [Field F] (z : PtA K F) (x : z.A) : z.val x = z.φ x :=
  dite_eq_left x.2
/-- 证明条件 DualCond_2。 -/ theorem dualCond_3 (h : CharZeroIntermediateFieldCond_5) : DualCond_2 := fun K _ _ κ s T hT => h K κ (Fin s) T hT
/-- 证明条件 CharZeroIntermediateFieldCond_11。 -/ theorem arithmeticAux_201 (h : CharZeroIntermediateFieldCond_47) : Arithmetic.V.CharZeroIntermediateFieldCond_11 := by
  classical
  intro X K₀ _ _ hLow8 ι n evalEqPoly T₀ hT B _ u _ hJA
  obtain ⟨ψ, S, G, N, hψ, hS, hSLeSubmodCompletion, H⟩ := h X.K X.κ K₀ hLow8 X.contractionAux X.fg ι n X.s evalEqPoly T₀ X.D (hT ▸ X.basis)
    (hT ▸ ⟨X.vertical, X.dual⟩) B u
  refine ⟨ψ, S, insert ψ (insert ψ⁻¹ (G ∪ Finset.univ.image fun a => ι (matrixDet_2 evalEqPoly (u a)))), N, hS,
    fun c hc => by simp [hSLeSubmodCompletion hc], by simp, fun F _ z hG => ?_⟩
  have m₁ : ψ ∈ z.A := hG _ (by simp)
  have m₂ : ψ⁻¹ ∈ z.A := hG _ (by simp)
  have m₃ : ∀ a, ι (matrixDet_2 evalEqPoly (u a)) ∈ z.A := fun a => hG _ (by simp)
  refine ⟨?_, fun w μ hμ hw a => ?_⟩
  · have one : (⟨ψ, m₁⟩ : z.A) * ⟨ψ⁻¹, m₂⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hψ)
    rw [eval13 z ⟨ψ, m₁⟩]
    exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, one, map_one])
  · obtain ⟨e, x, y, hx, hy, ne, le₁, le₂⟩ := H z.A (fun g hg => hG g (by simp [hg])) F z.φ w μ hμ
      (fun c hc => eval13 z c ▸ hw c hc) a (matrixEq_251 evalEqPoly (u a) ▸ hJA a)
    have ex : z.val ψ * z.val (ι (matrixDet_2 evalEqPoly (u a))) = z.φ x := by
      rw [eval13 z ⟨ψ, m₁⟩, eval13 z ⟨_, m₃ a⟩, ← map_mul]
      exact congrArg z.φ (Subtype.ext (by rw [hx, ← matrixEq_251]; rfl))
    have eyA : z.val (matrixDet_2 X.D (ι ∘ u a ∘ e)) = z.φ y := by rw [matrixEq_251, ← hy, eval13]
    exact ⟨e, eyA ▸ ne, by rw [ex, eyA]; exact le₁, by rw [ex, eyA]; exact le₂⟩
end Arithmetic.V.DerivationCharZeroTheory
end

/- P.M09392 -/
section
namespace Arithmetic.V.DerivationCharZeroTheory
/-- 由 framesPlace 推出 CharZeroIntermediateFieldCond_47。 -/ theorem framesPlaceInjectiveAeval : CharZeroIntermediateFieldCond_47 :=
  framesPlace mvPolyAeval intermediateFieldAdjoin hunitNotLt finIffFg injectiveAeval matrixElim_2 natDegreeMvPoly
    dualLoc placeMatrix dualExistsIsTranscendenceBasis minorContraction
/-- 由 dualCond_3 推出 DualCond_2。 -/ theorem dualCond : DualCond_2 := dualCond_3 mvPolyAeval
/-- 证明条件 CharZeroIntermediateFieldCond_11。 -/ theorem arithmeticAux_78 : Arithmetic.V.CharZeroIntermediateFieldCond_11 := arithmeticAux_201 framesPlaceInjectiveAeval
end Arithmetic.V.DerivationCharZeroTheory
end

/- P.M10139 -/
section
namespace Arithmetic.IsComplete.LiftCond_24
/-- 用导子定义 derivationAux_2。 -/ private def derivationAux_2 {K : Type} [Field K] [CharZero K] (y : K) : Derivation ℚ K K →ₗ[K] K where
  toFun d := d y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- 证明向量族的线性无关性。 -/ private theorem linearIndependentAux_2 {K : Type} [Field K] [CharZero K] {ι : Type} [DecidableEq ι]
    {D : ι → Derivation ℚ K K} {x : ι → K} (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) :
    LinearIndependent K D := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (derivationAux_2 (x i)) hg
  rw [map_sum, map_zero, Finset.sum_eq_single i] at h
  · simpa [derivationAux_2, hD] using h
  · intro j _ hji
    simp [derivationAux_2, hD, hji]
  · intro h'
    exact absurd hi h'
/-- 证明 IsTranscendenceBasis ℚ τ 等条件。 -/ theorem isTranscendenceBasisEq {K : Type} [Field K] [CharZero K] {n : ℕ} (b : Module.Basis (Fin n) K (Derivation ℚ K K))
    (hD : Arithmetic.V.DerivationCharZeroTheory.CharZeroIntermediateFieldCond_5) (τ : Fin n → K) (hτ : AlgebraicIndependent ℚ τ) :
    IsTranscendenceBasis ℚ τ ∧
      ∃ evalEqPoly : Module.Basis (Fin n) K (Derivation ℚ K K), ∀ a c, evalEqPoly c (τ a) = if a = c then 1 else 0 := by
  classical
  have : Module.Finite K (Derivation ℚ K K) := Module.Finite.of_basis b
  have hrank : Module.finrank K (Derivation ℚ K K) = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨T, hsub, hT⟩ := exists_isTranscendenceBasis_superset hτ.to_subtype_range
  obtain ⟨D, -, hbalanced⟩ := hD K ⊥ T (↑) ((isTranscendenceBasisIff _).mpr hT)
  have hlinAux : LinearIndependent K D := linearIndependentAux_2 (x := (↑)) hbalanced
  have hrange : Set.range τ = T := by
    refine hsub.antisymm fun t ht => ?_
    by_contra hnot
    let f : Option (Fin n) → T := fun o => o.elim ⟨t, ht⟩ fun i => ⟨τ i, hsub ⟨i, rfl⟩⟩
    have hf : Function.Injective f := by
      rintro (_ | i) (_ | j) hij <;> simp only [f, Option.elim, Subtype.mk.injEq] at hij
      · rfl
      · exact absurd ⟨j, hij.symm⟩ hnot
      · exact absurd ⟨i, hij⟩ hnot
      · rw [hτ.injective hij]
    have hle := (hlinAux.comp f hf).fintype_card_le_finrank
    rw [hrank, Fintype.card_option, Fintype.card_fin] at hle
    omega
  have hMulBd29 : IsTranscendenceBasis ℚ τ := by
    refine ⟨hτ, fun s hs tendstoAtTop_25 => ?_⟩
    rw [hrange] at tendstoAtTop_25 ⊢
    simpa using hT.2 s hs (by simpa using tendstoAtTop_25)
  obtain ⟨E, -, hE⟩ := hD K ⊥ (Fin n) τ ((isTranscendenceBasisIff _).mpr hMulBd29)
  refine ⟨hMulBd29, basisOfLinearIndependentOfCardEqFinrank' E (linearIndependentAux_2 hE)
    (by rw [Fintype.card_fin, hrank]), fun a c => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank', hE]
  exact if_congr eq_comm rfl rfl
end Arithmetic.IsComplete.LiftCond_24
end

/- P.M41192 -/
section
noncomputable section
namespace Arithmetic.MvPolyIsHomogCond_7
open AbcStatement Arithmetic.PreperiodicPoints IsDedekindDomain NumberField Real Module Height
/-- 要求存在 G 等，使所列约束同时成立。 -/ def MvPolyIsHomogCond_55 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ) (C : ℝ), G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ t : Fin 4 → F, Function.Injective t → MvPolynomial.aeval t G ≠ 0 →
        logHeight (arithmeticAux_92 t) ≤ heightOneSpectrumVal_5 (arithmeticAux_84 t) + ε * logHeightAux_3 (arithmeticAux_84 t) +
          log |(discr F : ℝ)| + C
/-- 规定条件 MvPolyIsHomogCond_55。 -/ def ArithCond_457 : Prop := MvPolyNumFieldCond_2 → MvPolyIsHomogCond_55
/-- 要求存在 G' 使 G' ≠ 0。 -/ def MvPolyIsHomogCond_34 : Prop :=
  ∀ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ), G.IsHomogeneous e → ¬ (∑ i, MvPolynomial.X i) ∣ G →
    ∃ G' : MvPolynomial (Fin 3) ℤ, G' ≠ 0 ∧ G'.IsWeightedHomogeneous ![2, 3, 4] (24 * e) ∧
      ∀ (K : Type) [Field K] (a x y : K) (t : Fin 4 → K), ArithCond_36 a x y t →
        MvPolynomial.aeval ![x, y, a] G' ≠ 0 → MvPolynomial.aeval t G ≠ 0
/-- 要求存在满足条件的实数 C。 -/ def NumFieldInjectiveCond_6 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → ArithCond_36 (a : F) x y t →
      Function.Injective t ∧
      heightOneSpectrumVal_5 (arithmeticAux_84 t) ≤ (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
        (_ : v.valuation F (((2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs : ℕ) : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ∧
      logHeightAux_3 (arithmeticAux_84 t) ≤
        C * finrank ℚ F * log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|))
/-- 规定条件 NumFieldInjectiveCond_6。 -/ def ArithCond_138 : Prop := ArithCondCond_6 → NumFieldInjectiveCond_6
end Arithmetic.MvPolyIsHomogCond_7
end
end

/- P.M31787 -/
section
noncomputable section
namespace Arithmetic.MvPolyIsHomogCond_7
open AbcStatement Arithmetic.PreperiodicPoints IsDedekindDomain NumberField Real Module Height
/-- 要求存在满足条件的实数 C。 -/ def NumFieldFinrankCond_181 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ m : ℕ, m ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
      log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
        log (Ideal.absNorm v.asIdeal)) ≤ d * log (naturalRadical m) + C
/-- 要求存在 F 等，使所列约束同时成立。 -/ def NumFieldFinrankCond_96 : Prop :=
  ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (t : Fin 4 → F), finrank ℚ F ≤ 24 ∧
      ArithCond_36 (a : F) x y t ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → (p : ℤ) ∣ 2 * (4 * a ^ 3 + 27 * b ^ 2)
/-- 规定条件 NumFieldFinrankCond_96。 -/ def ArithCond_595 : Prop := ArithCondCond_6 → NumFieldFinrankCond_96
end Arithmetic.MvPolyIsHomogCond_7
end
end

/- P.M18555 -/
section
noncomputable section
namespace Arithmetic.MvPolyIsHomogCond_7
open AbcStatement Arithmetic.PreperiodicPoints IsDedekindDomain NumberField Real Module Height
/-- 规定条件 MvPolyIsWeightedHomog_5。 -/ def ArithCond_509 : Prop :=
  MvPolyIsHomogCond_55 → MvPolyIsHomogCond_34 → NumFieldFinrankCond_96 → NumFieldFinrankCond_181 → NumFieldInjectiveCond_6 → NumFieldLogCond_21 →
    MvPolyIsWeightedHomog_5
/-- 规定条件 MvPolyIsWeightedHomog_7。 -/ def ArithCond_447 : Prop := MvPolyIsWeightedHomog_5 → MvPolyIsWeightedHomog_7
end Arithmetic.MvPolyIsHomogCond_7
end
end

/- P.M50497 -/
section
noncomputable section
namespace Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities
open AbcStatement Arithmetic.PreperiodicPoints IsDedekindDomain NumberField Real Module Height
/-- 要求存在 G 等，使所列约束同时成立。 -/ def MvPolyIsWeightedHomog_9 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ^ (1 / 2 : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ) ≤
          (C m : ℝ) * |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ^ (1 + 1 / ((m : ℝ) + 1))
/-- 要求存在 G 等，使所列约束同时成立。 -/ def MvPolyIsWeightedHomog_10 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ≤ (C m : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (5 / 3 + 1 / ((m : ℝ) + 1))
/-- 取值为 151200 * m + 302399。 -/ def arithmeticExplicitInequalities_36 (m : ℕ) : ℕ := 151200 * m + 302399
/-- 用有限和定义 rangeAux_81。 -/ def rangeAux_81 (E : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ d ∈ Finset.range 25, 24 * E d (arithmeticExplicitInequalities_36 m)
/-- 用有限和定义 rangeAux_26。 -/ def rangeAux_26 (C : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  3 ^ (2 * (10 + ∑ d ∈ Finset.range 25, (C d (arithmeticExplicitInequalities_36 m) + d ^ 3 + d ^ 2)))
/-- 用积定义 rangeAux_73。 -/ def rangeAux_73 (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := rangeAux_81 (fun d n => 4 * E 5 d n) m
/-- 取值为 rangeAux_26 (C 5) m。 -/ def rangeAux_62 (C : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := rangeAux_26 (C 5) m
/-- 取值为 rangeAux_73 E (2 * m + 1)。 -/ def rangeAux_74 (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := rangeAux_73 E (2 * m + 1)
/-- 取值为 923521 * rangeAux_62 C (2 * m + 1) ^ 2。 -/ def rangeAux_67 (C : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := 923521 * rangeAux_62 C (2 * m + 1) ^ 2
end Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities
end
end

/- P.M27219 -/
section
noncomputable section
namespace Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities
open AbcStatement Arithmetic.PreperiodicPoints IsDedekindDomain NumberField Real Module Height
/-- 要求存在满足所列不等式的 σ。 -/ def MaxCond_39 : Prop :=
  ∀ (a b x y : ℂ) (t : Fin 4 → ℂ), y ^ 2 = x ^ 3 + a * x + b → ArithCond_36 a x y t →
    ∃ σ, 1 / 2 * max ‖x‖ (max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ) *
      max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ) ≤ ‖arithmeticAux_92 t σ‖
/-- 规定条件 MaxCond_39。 -/ def MaxCondCond_14 : Prop := ArithCondCond_6 → MaxCond_39
/-- 规定给定的最大值界。 -/ def NumFieldLogCond_28 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → ArithCond_36 (a : F) x y t →
      (1 / 2) * log (max |(x : ℝ)| (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ))) +
        (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) +
        log (naturalRadical (4 * a ^ 3 + 27 * b ^ 2).natAbs) ≤
      logHeight (arithmeticAux_92 t) / finrank ℚ F + log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + C
/-- 规定条件 NumFieldLogCond_28 9。 -/ def MaxCondCond_13 : Prop := MaxCond_39 → NumFieldHeightOneSpectrum_47 → ArithCondCond_6 → NumFieldLogCond_28 9
/-- 规定 Function.Injective t 等条件。 -/ def NumFieldInjectiveCond_12 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → ArithCond_36 (a : F) x y t →
      Function.Injective t ∧
      heightOneSpectrumVal_5 (arithmeticAux_84 t) ≤ (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
        (_ : v.valuation F (((2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs : ℕ) : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ∧
      logHeightAux_3 (arithmeticAux_84 t) ≤
        C * finrank ℚ F * log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|))
/-- 规定条件 NumFieldInjectiveCond_12 50400。 -/ def ArithExplicitInequalities_23 : Prop := ArithCondCond_6 → NumFieldInjectiveCond_12 50400
/-- 规定给定的绝对范数界。 -/ def NumFieldFinrankCond_273 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ m : ℕ, m ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
      log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
        log (Ideal.absNorm v.asIdeal)) ≤ d * log (naturalRadical m) + ((d ^ 3 + d ^ 2 : ℕ) : ℝ)
end Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities
end
end

/- P.M05453 -/
section
noncomputable section
namespace Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities
open AbcStatement Arithmetic.PreperiodicPoints IsDedekindDomain NumberField Real Module Height
/-- 要求存在 G 等，使所列约束同时成立。 -/ def MvPolyIsHomogCond_76 (E C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ), e ≤ E d n ∧ G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ t : Fin 4 → F, Function.Injective t → MvPolynomial.aeval t G ≠ 0 →
        logHeight (arithmeticAux_92 t) ≤ heightOneSpectrumVal_5 (arithmeticAux_84 t) +
          1 / ((n : ℝ) + 1) * logHeightAux_3 (arithmeticAux_84 t) + log |(discr F : ℝ)| + (C d n : ℝ)
/-- 规定 MvPolyIsHomogCond_76 的适用条件。 -/ def ExplicitInequalitiesCond_5 : Prop :=
  ∀ E C : ℕ → ℕ → ℕ → ℕ, ExplicitInequalities.MvPolyNumFieldCond_6 E C → MvPolyIsHomogCond_76 (fun d n => 4 * E 5 d n) (C 5)
end Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities
end
end

/- P.M07399 -/
section
noncomputable section
namespace Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities
open AbcStatement Arithmetic.PreperiodicPoints IsDedekindDomain NumberField Real Module Height
/-- 规定 MvPolyIsWeightedHomog_9 的适用条件。 -/ def RangeCond_21 : Prop :=
  ∀ E C : ℕ → ℕ → ℕ, MvPolyIsHomogCond_76 E C → MvPolyIsHomogCond_34 → NumFieldFinrankCond_96 → NumFieldFinrankCond_273 →
    NumFieldInjectiveCond_12 50400 → NumFieldLogCond_28 9 → MvPolyIsWeightedHomog_9 (rangeAux_81 E) (rangeAux_26 C)
/-- 规定 MvPolyIsWeightedHomog_10 的适用条件。 -/ def ArithExplicitInequalities_25 : Prop :=
  ∀ E C : ℕ → ℕ, MvPolyIsWeightedHomog_9 E C →
    MvPolyIsWeightedHomog_10 (fun m => E (2 * m + 1)) (fun m => 923521 * C (2 * m + 1) ^ 2)
/-- 规定条件 MvPolyIsWeightedHomog_5。 -/ def ArithExplicitInequalities_24 : Prop := ∀ E C : ℕ → ℕ, MvPolyIsWeightedHomog_9 E C → MvPolyIsWeightedHomog_5
/-- 规定条件 MvPolyIsWeightedHomog_7。 -/ def ArithExplicitInequalities_22 : Prop := ∀ E C : ℕ → ℕ, MvPolyIsWeightedHomog_10 E C → MvPolyIsWeightedHomog_7
/-- 规定 Computable (rangeAux_73 E) 等条件。 -/ def ComputableCond_131 : Prop :=
  ∀ E C : ℕ → ℕ → ℕ → ℕ, Computable (fun p : ℕ × ℕ × ℕ => E p.1 p.2.1 p.2.2) →
    Computable (fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) →
      Computable (rangeAux_73 E) ∧ Computable (rangeAux_62 C) ∧
        Computable (rangeAux_74 E) ∧ Computable (rangeAux_67 C)
end Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities
end
end

/- P.M00443 -/
section
noncomputable section
namespace Arithmetic.PreperiodicPoints
open NumberField Height IsDedekindDomain Real Module MvPolynomial
/-- 规定条件 NumFieldFinrankCond_242。 -/ def NumRk : Prop :=
  (∀ δ, 2 ≤ δ → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : ProjectiveLineEndomorphism F δ, f.SubEqCases → f.ProjectivizationLiftCond B) → NumFieldFinrankCond_242
end Arithmetic.PreperiodicPoints
end
end

/- P.M62425 -/
section
noncomputable section
namespace Arithmetic.PreperiodicPoints
open NumberField Height IsDedekindDomain Real Module MvPolynomial
/-- 将左端的有限和写成右端的维数。 -/ def NumFieldIntermediateField_23 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (φ : InfinitePlace E → ℝ),
    ∑ v : InfinitePlace F, (v.mult : ℝ) * φ (v.comap (algebraMap E F)) = finrank E F * ∑ w : InfinitePlace E, (w.mult : ℝ) * φ w
/-- 将左端的有限支撑和写成右端的维数。 -/ def NumFieldIntermediateField_14 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (ι : Type) [Finite ι] (x : ι → E), x ≠ 0 →
    ∑ᶠ v : FinitePlace F, log (⨆ i, v.val (x i : F)) = finrank E F * ∑ᶠ w : FinitePlace E, log (⨆ i, w.val (x i))
/-- 规定左端为 finrank E F * logHeight x。 -/ def NumFieldIntermediateField_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (ι : Type) [Finite ι] (x : ι → E),
    logHeight (fun i => (x i : F)) = finrank E F * logHeight x
/-- 规定条件 NumFieldIntermediateField_9。 -/ def ArithCond_397 : Prop := NumFieldIntermediateField_23 → NumFieldIntermediateField_14 → NumFieldIntermediateField_9
/-- 要求存在满足所列约束的 h。 -/ def CharZeroIntermediateFieldCond_42 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : ProjectiveLineEndomorphism F δ) (c : F), c ≠ 0 →
    (∀ e m, c * (f.form e).coeff m ∈ E) → ∃ h : ProjectiveLineEndomorphism E δ, ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e
/-- 给出 h.LiftCond_2 x 的充要条件。 -/ def CharZeroIntermediateFieldCond_39 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : ProjectiveLineEndomorphism F δ) (h : ProjectiveLineEndomorphism E δ) (c : F),
    c ≠ 0 → (∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) →
      ∀ x : Fin 2 → E, h.LiftCond_2 x ↔ f.LiftCond_2 (fun i => (x i : F))
/-- 规定条件 f.ProjectivizationLiftCond B。 -/ def CharZeroIntermediateFieldCond_36 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : ProjectiveLineEndomorphism F δ) (h : ProjectiveLineEndomorphism E δ) (c : F),
    c ≠ 0 → (∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) →
      (∀ t : F, f.LiftCond_2 ![t, 1] → t ∈ E) → ∀ B, h.ProjectivizationLiftCond B → f.ProjectivizationLiftCond B
/-- 规定条件 CharZeroIntermediateFieldCond_36。 -/ def ArithCond_556 : Prop := CharZeroIntermediateFieldCond_39 → LiftCondCond → CharZeroIntermediateFieldCond_36
/-- 规定条件 h.SubEqCases。 -/ def NumFieldIntermediateField_12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (f : ProjectiveLineEndomorphism F δ) (c : F)
    (h : ProjectiveLineEndomorphism (IntermediateField.adjoin ℚ {t : F | f.LiftCond_2 ![t, 1]}) δ),
    SizeCond_4 f → c ≠ 0 → (∀ e, (h.form e).map (algebraMap _ F) = C c * f.form e) → h.SubEqCases
/-- 规定条件 NumFieldIntermediateField_12。 -/ def ArithCondCond_71 : Prop := CharZeroIntermediateFieldCond_39 → ArithCond_242 → NumFieldIntermediateField_9 → NumFieldIntermediateField_12
/-- 规定条件 NumRk。 -/ def DepLiouville : Prop :=
  ArithCond_136 → NumFieldSizeCondCond → SubfieldLiftCondCond → CharZeroIntermediateFieldCond_42 → CharZeroIntermediateFieldCond_36 → NumFieldIntermediateField_12 → NumRk
end Arithmetic.PreperiodicPoints
end
end

/- P.M81613 -/
section
noncomputable section
namespace Arithmetic.PreperiodicPoints
open NumberField IsDedekindDomain Module Real
namespace NumFieldIntermediateField_14
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
/-- 证明 ⨆ i, a i ^ n = (⨆ i, a i) ^ n。 -/ theorem powEq_413 {ι : Type*} [Finite ι] [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (n : ℕ) :
    ⨆ i, a i ^ n = (⨆ i, a i) ^ n := by
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := a)
  rw [← hj]
  refine le_antisymm (ciSup_le fun i => pow_le_pow_left₀ (ha i) ?_ n) ?_
  · exact (le_ciSup (Finite.bddAbove_range a) i).trans hj.ge
  · exact le_ciSup (Finite.bddAbove_range (fun i => a i ^ n)) j
/-- 证明集合的有限性。 -/ theorem heightOneSpectrumEqAsIdeal_5 (P : HeightOneSpectrum (𝓞 K)) :
    {Q : HeightOneSpectrum (𝓞 L) | Q.under (𝓞 K) = P}.Finite := by
  refine (Set.Finite.preimage (fun Q _ Q' _ h => HeightOneSpectrum.ext_iff.mpr h)
    (IsDedekindDomain.primesOver_finite P.asIdeal (𝓞 L))).subset ?_
  rintro Q (rfl : Q.under (𝓞 K) = P)
  exact ⟨Q.isPrime, ⟨rfl⟩⟩
/-- 化简左端为 finrank K L。 -/ theorem heightOneSpectrumEqAsIdeal_4 (P : HeightOneSpectrum (𝓞 K)) :
    ∑ Q ∈ (heightOneSpectrumEqAsIdeal_5 (L := L) P).toFinset,
      Q.asIdeal.ramificationIdx (𝓞 K) * Q.asIdeal.inertiaDeg (𝓞 K) = finrank K L := by
  have : Module.Finite (𝓞 K) (𝓞 L) := IsNoetherian.finite (𝓞 K) (𝓞 L)
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
    ← Ideal.sum_ramification_inertia_eq_finrank P.asIdeal (𝓞 L)]
  refine Finset.sum_bij' (fun Q hQ => ⟨Q.asIdeal, Q.isPrime,
      ⟨(congrArg HeightOneSpectrum.asIdeal ((heightOneSpectrumEqAsIdeal_5 (L := L) P).mem_toFinset.1 hQ)).symm⟩⟩)
    (fun q _ => ⟨q.1, q.2.1, Ideal.ne_bot_of_mem_primesOver P.ne_bot q.2⟩)
    (fun _ _ => Finset.mem_univ _) (fun q _ => ?_) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  exact (heightOneSpectrumEqAsIdeal_5 (L := L) P).mem_toFinset.2 (HeightOneSpectrum.ext_iff.mpr q.2.2.over.symm)
/-- 给出 log 的计算公式。 -/ theorem logEqAsIdeal_2 {ι : Type*} [Finite ι] [Nonempty ι] (x : ι → K) (Q : HeightOneSpectrum (𝓞 L)) :
    log (⨆ i, FinitePlace.equivHeightOneSpectrum.symm Q (algebraMap K L (x i))) =
      ((Q.asIdeal.ramificationIdx (𝓞 K) * Q.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) *
        log (⨆ i, FinitePlace.equivHeightOneSpectrum.symm (Q.under (𝓞 K)) (x i)) := by
  have : Q.asIdeal.LiesOver (Q.under (𝓞 K)).asIdeal := ⟨rfl⟩
  simp_rw [FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (Q.under (𝓞 K)) Q]
  rw [powEq_413 (fun i => apply_nonneg _ _), Real.log_pow]
/-- 证明集合的有限性。 -/ theorem supportGtLog_10 {ι : Type*} [Finite ι] (x : ι → K) (hx : x ≠ 0) :
    (Function.support fun P : HeightOneSpectrum (𝓞 K) =>
      log (⨆ i, FinitePlace.equivHeightOneSpectrum.symm P (x i))).Finite := by
  refine (Set.finite_iUnion fun i => ?_ :
    (⋃ i, {P : HeightOneSpectrum (𝓞 K) | x i ≠ 0 ∧
      FinitePlace.equivHeightOneSpectrum.symm P (x i) ≠ 1}).Finite).subset ?_
  · by_cases h : x i = 0
    · simp [h]
    · exact (Set.Finite.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
        (FinitePlace.hasFiniteMulSupport h)).subset fun P hP => hP.2
  · intro P hP
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have hNeA : (⨆ i, FinitePlace.equivHeightOneSpectrum.symm P (x i)) ≠ 1 := fun h =>
      hP (by simp only [h, Real.log_one])
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    rcases hNeA.lt_or_gt with hlt | hgt
    · exact ⟨j, hj, ((le_ciSup (Finite.bddAbove_range _) j).trans_lt hlt).ne⟩
    · have : Nonempty _ := ⟨j⟩
      obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun i => FinitePlace.equivHeightOneSpectrum.symm P (x i))
      refine ⟨k, fun h0 => ?_, ?_⟩
      · simp only [h0, map_zero] at hk
        linarith
      · rw [hk]
        exact hgt.ne'
/-- 将左端的有限支撑和写成右端的维数。 -/ theorem finitePlaceEqFinrank_3 {ι : Type*} [Finite ι] (x : ι → K) (hx : x ≠ 0) :
    ∑ᶠ v : FinitePlace L, log (⨆ i, v.val (algebraMap K L (x i))) =
      finrank K L * ∑ᶠ w : FinitePlace K, log (⨆ i, w.val (x i)) := by
  classical
  obtain ⟨j, -⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨j⟩
  simp only [← FinitePlace.coe_apply]
  rw [← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := L)).symm,
    ← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  have hfin := supportGtLog_10 x hx
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ (s := hfin.toFinset.biUnion fun P => (heightOneSpectrumEqAsIdeal_5 (L := L) P).toFinset) ?_,
    Finset.sum_biUnion ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_congr rfl fun Q hQ => by
      rw [logEqAsIdeal_2 x Q, (Set.Finite.mem_toFinset _).1 hQ]]
    rw [← Finset.sum_mul, ← Nat.cast_sum, heightOneSpectrumEqAsIdeal_4]
  · intro P _ P' _ hNeA
    exact Finset.disjoint_left.2 fun Q h1 h2 =>
      hNeA (((heightOneSpectrumEqAsIdeal_5 (L := L) P).mem_toFinset.1 h1).symm.trans
        ((heightOneSpectrumEqAsIdeal_5 (L := L) P').mem_toFinset.1 h2))
  · intro Q hQ
    rw [Function.mem_support, logEqAsIdeal_2 x Q] at hQ
    simp only [Finset.coe_biUnion, Set.Finite.coe_toFinset, Set.mem_iUnion, Set.mem_ofPred_eq,
      exists_prop]
    exact ⟨_, right_ne_zero_of_mul hQ, rfl⟩
end NumFieldIntermediateField_14
/-- 证明条件 NumFieldIntermediateField_14。 -/ theorem equivHeightOneSpectrumAux : NumFieldIntermediateField_14 := fun _ _ _ _ _ _ x hx =>
  NumFieldIntermediateField_14.finitePlaceEqFinrank_3 x hx
end Arithmetic.PreperiodicPoints
end
end

/- P.M72112 -/
section
noncomputable section
namespace Arithmetic.SuperellipticCurves.Frame.Ultralimits
open NumberField
/-- 证明条件 NumFieldFinitePlaceCond_50。 -/ theorem finitePlaceCoeApply : NumFieldFinitePlaceCond_50 := fun F L _ _ _ _ _ _ _ x hx => by
  simpa only [FinitePlace.coe_apply] using
    Arithmetic.PreperiodicPoints.NumFieldIntermediateField_14.finitePlaceEqFinrank_3 (K := F) (L := L) x hx
end Arithmetic.SuperellipticCurves.Frame.Ultralimits
end
end

/- P.M03344 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.PolynomialElimination
open MvPolynomial AbcStatement Arithmetic.V.EffectiveForm
open Fintype (card)
/-- 按构造子分别给出 inlInr_66 的值。 -/ def inlInr_66 {γ ι : Type} : γ ⊕ Option ι → (γ ⊕ Unit) ⊕ ι
  | .inl j => .inl (.inl j)
  | .inr none => .inl (.inr ())
  | .inr (some i) => .inr i
/-- 规定所列各项结构映射条件。 -/ def CharZeroMvPolyCond_14 : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [CharZero F]
  (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ Option ι) ℤ) (c : γ → F), card (Option ι) ≤ M → (∀ i, BddDegA g (Y i)) →
  (∃ t : ℕ, t ≤ Arithmetic.PolynomialElimination.arithmeticAux_13 M g ∧ Arithmetic.PolynomialElimination.AevalElimCond (fun i => rename inlInr_66 (Y i))
      (algebraMap F (AlgebraicClosure F) ∘ Sum.elim c fun _ => (t : F))) ∨
    ∃ P : Polynomial (MvPolynomial γ ℤ), P.natDegree ≤ Arithmetic.PolynomialElimination.arithmeticAux_13 M g ∧
      (∀ k, BddDegA (Arithmetic.PolynomialElimination.arithmeticAux_13 M g) (P.coeff k)) ∧ P.map (aeval c).toRingHom ≠ 0 ∧
      ∀ y : Option ι → AlgebraicClosure F, (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) →
        Polynomial.aeval (y none) (P.map (aeval c).toRingHom) = 0
/-- 规定条件 CharZeroMvPolyCond_14。 -/ def ArithCond_480 : Prop := Arithmetic.PolynomialElimination.CharZeroIsAlgClosedCond_29 → CharZeroMvPolyCond_14
/-- 要求存在 y 等，使所列约束同时成立。 -/ def CharZeroMvPolyCond_69 : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [CharZero F] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → F), card ι ≤ M → (∀ i, BddDegA g (Y i)) →
  Arithmetic.PolynomialElimination.AevalElimCond Y (algebraMap F (AlgebraicClosure F) ∘ c) →
  ∃ (y : ι → AlgebraicClosure F) (n : ι → ℕ) (P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
    (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) ∧ ∀ l, n l ≤ Arithmetic.PolynomialElimination.arithmeticAux_13 M g ∧
      (y l = n l ∨ ((P l).natDegree ≤ Arithmetic.PolynomialElimination.arithmeticAux_13 M g ∧
        (∀ k, BddDegA (Arithmetic.PolynomialElimination.arithmeticAux_13 M g) ((P l).coeff k)) ∧
        (P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom ≠ 0 ∧
        Polynomial.aeval (y l) ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom) = 0))
/-- 规定条件 CharZeroMvPolyCond_69。 -/ def ArithVariantsCond_56 : Prop := CharZeroMvPolyCond_14 → CharZeroMvPolyCond_69
/-- 规定 ht α ≤ (B + 1) * (1 + ∑ j, ht (c j))。 -/ def NumFieldPolyCond_24 : Prop := ∀ (γ F : Type) [Fintype γ] [Field F] [NumberField F] (B : ℕ)
  (P : Polynomial (MvPolynomial γ ℤ)) (c : γ → F) (α : F), (∀ k, BddDegA B (P.coeff k)) → P.map (aeval c).toRingHom ≠ 0 →
  (P.map (aeval c).toRingHom).eval α = 0 → ht α ≤ (B + 1) * (1 + ∑ j, ht (c j))
/-- 规定 EtaleCoordinatesDerivationCond_2 的适用条件。 -/ def ArithCond_570 : Prop := CharZeroMvPolyCond_69 → NumFieldPolyCond_24 → Arithmetic.PolynomialElimination.EtaleCoordinatesDerivationCond_2
end Arithmetic.Variants.TowerComparisons.SubEqCases.PolynomialElimination
end
end

/- P.M56864 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.PolynomialElimination
open MvPolynomial AbcStatement Arithmetic.V.EffectiveForm Height
namespace NumFieldPolyCond_24
variable {γ : Type}
/-- 用和定义 finsuppSingle。 -/ def finsuppSingle (D : ℕ) (s : γ →₀ ℕ) : Option γ →₀ ℕ :=
  Finsupp.single none (D - s.degree) + Finsupp.mapDomain some s
/-- 证明单射性。 -/ theorem injectiveFinsuppSingle_4 (D : ℕ) : Function.Injective (finsuppSingle (γ := γ) D) := by
  intro s t hst
  ext i
  have h := congrArg (fun u : Option γ →₀ ℕ => u (some i)) hst
  have hs := Finsupp.mapDomain_apply_of_injective (Option.some_injective γ) s i
  have ht := Finsupp.mapDomain_apply_of_injective (Option.some_injective γ) t i
  simp only [finsuppSingle, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ite_false, zero_add] at h
  rw [hs, ht] at h
  exact h
/-- 给出 Arithmetic.V.BddDegA.mvPolyAux_150 D b 的等价表达式。 -/ theorem arithmeticEqSupport (D : ℕ) (b : MvPolynomial γ ℤ) :
    Arithmetic.V.BddDegA.mvPolyAux_150 D b = ∑ s ∈ b.support, monomial (finsuppSingle D s) (b.coeff s) := by
  unfold Arithmetic.V.BddDegA.mvPolyAux_150
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rename_monomial, monomial_mul_monomial, mul_one]
  rfl
/-- 以 ∑ s ∈ S, |(a s : ℝ)| 作为有限和的上界。 -/ theorem monomialLeSum_2 {σ τ : Type} (S : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → (τ →₀ ℕ))
    (hg : Function.Injective g) (a : (σ →₀ ℕ) → ℤ) :
    ∑ t ∈ (∑ s ∈ S, monomial (g s) (a s)).support, |((∑ s ∈ S, monomial (g s) (a s)).coeff t : ℝ)| ≤
      ∑ s ∈ S, |(a s : ℝ)| := by
  classical
  set q := ∑ s ∈ S, monomial (g s) (a s)
  have hcoeff : ∀ s ∈ S, q.coeff (g s) = a s := by
    intro s hs
    simp only [q, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single s (fun s' _ hs' => ite_eq_right_iff.mpr fun h => absurd (hg h) hs') (fun h => absurd hs h)]
    simp
  have hsub : q.support ⊆ S.image g := by
    intro t ht
    rw [MvPolynomial.mem_support_iff] at ht
    simp only [q, coeff_sum, coeff_monomial] at ht
    obtain ⟨s, hs, hNeA⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    rw [Finset.mem_image]
    exact ⟨s, hs, by by_contra h; exact hNeA (ite_eq_right_iff.mpr fun h' => absurd h' h)⟩
  calc ∑ t ∈ q.support, |(q.coeff t : ℝ)| ≤ ∑ t ∈ S.image g, |(q.coeff t : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    _ = ∑ s ∈ S, |(q.coeff (g s) : ℝ)| := Finset.sum_image fun s _ s' _ h => hg h
    _ = ∑ s ∈ S, |(a s : ℝ)| := Finset.sum_congr rfl fun s hs => by rw [hcoeff s hs]
/-- 以 2 ^ B 作为有限和的上界。 -/ theorem mvPolyLePow_6 {B : ℕ} {b : MvPolynomial γ ℤ} (hb : BddDegA B b) :
    ∑ s ∈ (Arithmetic.V.BddDegA.mvPolyAux_150 B b).support,
      |((Arithmetic.V.BddDegA.mvPolyAux_150 B b).coeff s : ℝ)| ≤ 2 ^ B := by
  rw [arithmeticEqSupport]
  refine (monomialLeSum_2 _ _ (injectiveFinsuppSingle_4 B) _).trans ?_
  calc ∑ s ∈ b.support, |(b.coeff s : ℝ)| = ((∑ s ∈ b.support, (b.coeff s).natAbs : ℕ) : ℝ) := by
        push_cast
        simp [Nat.cast_natAbs, Int.cast_abs]
    _ ≤ 2 ^ B := by exact_mod_cast hb.2
end NumFieldPolyCond_24
open NumFieldPolyCond_24 in
/-- 证明条件 NumFieldPolyCond_24。 -/ theorem aevalToRingHom_6 : NumFieldPolyCond_24 := by
  classical
  intro γ F _ _ _ B P c α hP hp hα
  set p := P.map (aeval c).toRingHom with hSpanEq
  set d : ℕ := Module.finrank ℚ F
  have hd : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  set h : Fin (p.natDegree + 1) → MvPolynomial (Option γ) ℤ :=
    fun e => Arithmetic.V.BddDegA.mvPolyAux_150 B (P.coeff e)
  have hhom : ∀ e, (map (Int.castRingHom F) (h e)).IsHomogeneous B := fun e =>
    (Arithmetic.V.BddDegA.mvPolyIsHomog_4 fun s hs => (le_totalDegree hs).trans (hP e).1).map _
  set x : Option γ → F := fun o => o.elim 1 c
  have key := logHeight_eval_le hhom x
  have hvalAux : (fun e => eval x (map (Int.castRingHom F) (h e))) =
      fun e : Fin (p.natDegree + 1) => p.coeff e := by
    funext e
    rw [eval_map, Arithmetic.V.BddDegA.evalEq_43]
    change _ = (P.map (aeval c).toRingHom).coeff e
    rw [Polynomial.coeff_map]
    simp [aeval_def]
  rw [hvalAux] at key
  have hB := Arithmetic.V.BddDegA.maxLeFinrank (F := F) h (A := 2 ^ B)
    (one_le_pow₀ one_le_two) fun e => mvPolyLePow_6 (hP e)
  have diffExp : Real.log (max (mulHeightBound fun e => map (Int.castRingHom F) (h e)) 1) ≤
      B * d * Real.log 2 := by
    calc _ ≤ Real.log (((2 : ℝ) ^ B) ^ d) := Real.log_le_log (by positivity) (by exact_mod_cast hB)
      _ = B * d * Real.log 2 := by rw [Real.log_pow, Real.log_pow]; ring
  have hx : logHeight x ≤ ∑ j, logHeight₁ (c j) := by
    calc logHeight x = logHeight (x ∘ (Fintype.equivFin (Option γ)).symm) :=
          (logHeight_comp_equiv _ x).symm
      _ ≤ ∑ i, logHeight₁ ((x ∘ (Fintype.equivFin (Option γ)).symm) i) :=
          Arithmetic.V.BddDegA.heightBound_2 _
      _ = ∑ o, logHeight₁ (x o) := Equiv.sum_comp _ fun o => logHeight₁ (x o)
      _ = ∑ j, logHeight₁ (c j) := by simp [Fintype.sum_option, x]
  have oneLeExpExp := Arithmetic.V.BddDegA.leadingCoeffPoly F p α hp hα
  set S := ∑ j, logHeight₁ (c j)
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hl2Aux : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have hLogEqLogNonneg : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hordle : (B : ℝ) * logHeight x ≤ B * S := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg B)
  have hdl : ((B : ℝ) + 1) * d * Real.log 2 ≤ (B + 1) * d :=
    mul_le_of_le_one_right (by positivity) hl2Aux.le
  have hLogHeightEq_7 : logHeight₁ α ≤ ((B : ℝ) + 1) * (d + S) := by nlinarith
  have hsum : ∑ j, ht (c j) = S / d := by simp only [ht, S, Finset.sum_div]; rfl
  rw [hsum, ht]
  have heq : ((B : ℝ) + 1) * (1 + S / d) = (B + 1) * (d + S) / d := by field_simp
  rw [heq]
  exact div_le_div_of_nonneg_right hLogHeightEq_7 hd.le
end Arithmetic.Variants.TowerComparisons.SubEqCases.PolynomialElimination
end
end

/- P.M04835 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.PolynomialElimination
open MvPolynomial AbcStatement Arithmetic.V.EffectiveForm
open Fintype (card)
namespace ArithVariantsCond_56
/-- 证明 (rename f P) 满足规模界 g。 -/ theorem boundedDegreeRename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ} {P : MvPolynomial σ ℤ}
    (h : BddDegA g P) : BddDegA g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2
/-- 化简左端为 P.map (aeval (v ∘ ρ)).toRingHom。 -/ theorem renameEqAeval_7 {σ τ F : Type} [CommRing F] (P : Polynomial (MvPolynomial σ ℤ)) (ρ : σ → τ)
    (v : τ → F) :
    (P.map (rename ρ).toRingHom).map (aeval v).toRingHom = P.map (aeval (v ∘ ρ)).toRingHom := by
  rw [Polynomial.map_map]
  congr 1
  exact RingHom.ext fun q => by
    change aeval v (rename ρ q) = aeval (v ∘ ρ) q
    rw [aeval_rename]
/-- 证明单射性。 -/ theorem injectiveInlInr_5 {γ ι : Type} : Function.Injective (inlInr_66 : γ ⊕ Option ι → (γ ⊕ Unit) ⊕ ι) := by
  rintro (a | _ | a) (b | _ | b) h <;> simp_all [inlInr_66]
/-- 由 elim 构造 elimInl_22。 -/ def elimInl_22 {γ ι : Type} (l : ι) : (γ ⊕ Unit) ⊕ {i // i ≠ l} → γ ⊕ ι :=
  Sum.elim (Sum.elim Sum.inl fun _ => Sum.inr l) fun i => Sum.inr i.1
/-- 证明单射性。 -/ theorem injectiveElimInl_3 {γ ι : Type} (l : ι) : Function.Injective (elimInl_22 (γ := γ) l) := by
  rintro ((a | _) | ⟨a, ha⟩) ((b | _) | ⟨b, hb⟩) h <;> simp only [elimInl_22, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq] at h ⊢
  · exact h
  · exact hb h.symm
  · exact ha h
  · exact Subtype.ext h
/-- 规定所列情形至少成立一种。 -/ def NatDegreeBddDegreeCond_2 {γ ι F : Type} [Field F] (E : ℕ) (c : γ → F) (y : ι → AlgebraicClosure F) (n : ι → ℕ)
    (P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (l : ι) : Prop :=
  y l = n l ∨ ((P l).natDegree ≤ E ∧ (∀ k, BddDegA E ((P l).coeff k)) ∧
    (P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom ≠ 0 ∧
    Polynomial.aeval (y l) ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom) = 0)
/-- 选取 y 等，使所列约束同时成立。 -/ theorem sEval (hstepA : CharZeroMvPolyCond_14) (m : ℕ) : ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F]
    [CharZero F] (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → F) (S : Finset ι), S.card = m →
    card ι ≤ M → (∀ i, BddDegA g (Y i)) → Arithmetic.PolynomialElimination.AevalElimCond Y (algebraMap F (AlgebraicClosure F) ∘ c) →
    ∃ (y : ι → AlgebraicClosure F) (n : ι → ℕ) (P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
      (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) ∧
      ∀ l, n l ≤ Arithmetic.PolynomialElimination.arithmeticAux_13 M g ∧ (l ∈ S → NatDegreeBddDegreeCond_2 (Arithmetic.PolynomialElimination.arithmeticAux_13 M g) c y n P l) := by
  induction m with
  | zero =>
    intro γ ι κ F _ _ _ _ _ M g Y c S hS _ _ aevalElim_16
    obtain ⟨y, hy⟩ := aevalElim_16
    refine ⟨y, 0, 0, hy, fun l => ⟨Nat.zero_le _, fun hl => ?_⟩⟩
    simp [Finset.card_eq_zero.mp hS] at hl
  | succ m ih =>
    intro γ ι κ F _ _ _ _ _ M g Y c S hS hM hY aevalElim_16
    classical
    obtain ⟨l, hl⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    have hS' : (S.erase l).card = m := by rw [Finset.card_erase_of_mem hl, hS]; rfl
    set φ := Equiv.optionSubtypeNe l
    set Y' : κ → MvPolynomial (γ ⊕ Option {i // i ≠ l}) ℤ := fun k => rename (Sum.map id φ.symm) (Y k) with hY'
    have hinj : Function.Injective (Sum.map id φ.symm : γ ⊕ ι → _) :=
      Sum.map_injective.mpr ⟨Function.injective_id, φ.symm.injective⟩
    have hM' : card (Option {i // i ≠ l}) ≤ M := by rw [Fintype.card_congr φ]; exact hM
    have hBddDegreeEq_24 : ∀ k, BddDegA g (Y' k) := fun k => boundedDegreeRename hinj (hY k)
    have hcomp : ∀ w : ι → AlgebraicClosure F,
        Sum.elim (algebraMap F _ ∘ c) (w ∘ φ) ∘ Sum.map id φ.symm = Sum.elim (algebraMap F _ ∘ c) w := by
      intro w; funext x; rcases x with j | i <;> simp
    rcases hstepA γ {i // i ≠ l} κ F M g Y' c hM' hBddDegreeEq_24 with ⟨t, ht, hHstepHM⟩ | ⟨Q, hNatDegreeLeN_2, hQb, hAevalGtElim, hIsRootEqBy⟩
    ·
      set S'' : Finset {i // i ≠ l} := (S.erase l).subtype (· ≠ l)
      have hS'' : S''.card = m := by
        rw [Finset.card_subtype, Finset.filter_true_of_mem fun i hi => Finset.ne_of_mem_erase hi, hS']
      obtain ⟨y', n', P', hy', h'⟩ := ih (γ ⊕ Unit) {i // i ≠ l} κ F M g (fun k => rename inlInr_66 (Y' k))
        (Sum.elim c fun _ => (t : F)) S'' hS'' ((Fintype.card_subtype_le _).trans hM)
        (fun k => boundedDegreeRename injectiveInlInr_5 (hBddDegreeEq_24 k)) hHstepHM
      set ρ : (γ ⊕ Unit) ⊕ {i // i ≠ l} → γ ⊕ ι := elimInl_22 l
      have hρ : Function.Injective ρ := injectiveElimInl_3 l
      let y : ι → AlgebraicClosure F := fun i => if h : i = l then (t : AlgebraicClosure F) else y' ⟨i, h⟩
      let n : ι → ℕ := fun i => if h : i = l then t else n' ⟨i, h⟩
      let P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ) :=
        fun i => if h : i = l then 0 else (P' ⟨i, h⟩).map (rename ρ).toRingHom
      have hfunAux : (Sum.elim (algebraMap F _ ∘ Sum.elim c fun _ => (t : F)) y' ∘ inlInr_66) ∘ Sum.map id φ.symm =
          Sum.elim (algebraMap F _ ∘ c) y := by
        funext x
        rcases x with j | i
        · simp [inlInr_66]
        · by_cases hi : i = l
          · subst hi; simp [φ, inlInr_66, y]
          · simp [φ, inlInr_66, y, hi, Equiv.optionSubtypeNe_symm_of_ne hi]
      have hvAux : (Sum.elim c fun i => (n i : F)) ∘ ρ = Sum.elim (Sum.elim c fun _ => (t : F)) fun i => (n' i : F) := by
        funext x
        rcases x with (j | _) | ⟨j, hj⟩
        · simp [ρ, elimInl_22]
        · simp [ρ, elimInl_22, n]
        · simp [ρ, elimInl_22, n, hj]
      refine ⟨y, n, P, fun k => ?_, fun i => ⟨?_, fun hiS => ?_⟩⟩
      · have := hy' k
        rwa [hY', aeval_rename, aeval_rename, hfunAux] at this
      · by_cases hi : i = l
        · simpa [n, hi] using ht
        · simpa [n, hi] using (h' ⟨i, hi⟩).1
      · by_cases hi : i = l
        · left; simp [y, n, hi]
        · have hmem : (⟨i, hi⟩ : {i // i ≠ l}) ∈ S'' := Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hi, hiS⟩)
          rcases (h' ⟨i, hi⟩).2 hmem with h1 | ⟨hd, hb, h0, hr⟩
          · left; simpa [y, n, hi] using h1
          · right
            simp only [y, P, hi, ↓reduceDIte]
            rw [renameEqAeval_7, hvAux]
            refine ⟨Polynomial.natDegree_map_le.trans hd, fun k => ?_, h0, hr⟩
            rw [Polynomial.coeff_map]
            exact boundedDegreeRename hρ (hb k)
    · obtain ⟨y, n, P, hy, h⟩ := ih γ ι κ F M g Y c (S.erase l) hS' hM hY aevalElim_16
      refine ⟨y, n, fun i => if i = l then Q.map (rename Sum.inl).toRingHom else P i, hy, fun i => ⟨(h i).1, ?_⟩⟩
      intro hi
      by_cases hilAux : i = l
      · subst hilAux
        have hvalAux : (Q.map (rename Sum.inl).toRingHom).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom =
            Q.map (aeval c).toRingHom := by
          rw [renameEqAeval_7]; rfl
        right
        simp only [↓reduceIte, hvalAux]
        refine ⟨Polynomial.natDegree_map_le.trans hNatDegreeLeN_2, fun k => ?_, hAevalGtElim, ?_⟩
        · rw [Polynomial.coeff_map]; exact boundedDegreeRename Sum.inl_injective (hQb k)
        · have := hIsRootEqBy (y ∘ φ) fun k => by
            rw [hY', aeval_rename, hcomp]; exact hy k
          simpa [φ] using this
      · have := (h i).2 (Finset.mem_erase.mpr ⟨hilAux, hi⟩)
        simpa only [NatDegreeBddDegreeCond_2, hilAux, ↓reduceIte] using this
end ArithVariantsCond_56
/-- 证明条件 ArithVariantsCond_56。 -/ theorem hstepUniv : ArithVariantsCond_56 := by
  intro hstepA γ ι κ F _ _ _ _ _ M g Y c hM hY aevalElim_16
  obtain ⟨y, n, P, hy, h⟩ := ArithVariantsCond_56.sEval hstepA _ γ ι κ F M g Y c Finset.univ rfl hM hY aevalElim_16
  exact ⟨y, n, P, hy, fun l => ⟨(h l).1, (h l).2 (Finset.mem_univ l)⟩⟩
end Arithmetic.Variants.TowerComparisons.SubEqCases.PolynomialElimination
end
end

/- P.M64315 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.PolynomialElimination
open MvPolynomial AbcStatement Arithmetic.V.EffectiveForm
open Fintype (card)
namespace ArithCond_480
/-- 用多元多项式定义 polynomialMvPoly_97。 -/ def polynomialMvPoly_97 {γ : Type} (p : MvPolynomial (γ ⊕ Unit) ℤ) : Polynomial (MvPolynomial γ ℤ) :=
  optionEquivLeft ℤ γ (rename (Sum.elim some fun _ => none) p)
/-- 给出代入值的等价表达式。 -/ theorem aevalEq_631 {γ A B : Type} [CommRing A] {_ : Algebra ℤ A} [CommRing B] {_ : Algebra ℤ B} (ψ : A →+* B) (c : γ → A) (t : B)
    (p : MvPolynomial (γ ⊕ Unit) ℤ) :
    aeval (Sum.elim (ψ ∘ c) fun _ => t) p = (((polynomialMvPoly_97 p).map (aeval c).toRingHom).map ψ).eval t := by
  suffices h : (aeval (R := ℤ) (Sum.elim (ψ ∘ c) fun _ => t)).toRingHom =
      ((Polynomial.evalRingHom t).comp (Polynomial.mapRingHom ψ)).comp
        ((Polynomial.mapRingHom (aeval c).toRingHom).comp
          ((optionEquivLeft ℤ γ : MvPolynomial (Option γ) ℤ →+* Polynomial (MvPolynomial γ ℤ)).comp
            (rename (R := ℤ) (Sum.elim some fun _ => none)).toRingHom)) from RingHom.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · rintro (j | u) <;> simp
/-- 证明 q = 0。 -/ theorem qEqZero_22 {F : Type} [Field F] (q : Polynomial F)
    (h : (q.map (algebraMap F (AlgebraicClosure (RatFunc F)))).eval
      (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X) = 0) : q = 0 := by
  rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap,
    map_eq_zero_iff _ (algebraMap (RatFunc F) _).injective,
    map_eq_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))] at h
  exact h
end ArithCond_480
open ArithCond_480 in
/-- 证明条件 ArithCond_480。 -/ theorem arithmeticCond_65 : ArithCond_480 := by
  intro hRankEqDim γ ι κ F _ _ _ _ _ M g Y c hcard hY
  classical
  have hCardEqHbound : card ι ≤ M := by
    rw [Fintype.card_option] at hcard
    omega
  have hbounded : ∀ i, BddDegA g (rename inlInr_66 (Y i)) := fun i => MvPolyBddDegreeCond.boundedDegreeRename (hY i) _
  obtain ⟨μ, R, hμ, hNormBound_3, hR, aevalElim_16⟩ := hRankEqDim (γ ⊕ Unit) ι κ (AlgebraicClosure (RatFunc F)) M g
    (fun i => rename inlInr_66 (Y i))
    (Sum.elim (algebraMap F (AlgebraicClosure (RatFunc F)) ∘ c)
      fun _ => algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X) hCardEqHbound hbounded
  have hAevalDistinct_8 : (polynomialMvPoly_97 μ).map (aeval c).toRingHom ≠ 0 := by
    intro h0
    apply hNormBound_3
    rw [aevalEq_631, h0]
    simp
  have hAevalEq_74 : ∀ r ∈ R, (polynomialMvPoly_97 r).map (aeval c).toRingHom = 0 := by
    intro r hr
    have hr0 := (hR r hr).2
    rw [aevalEq_631] at hr0
    exact qEqZero_22 _ hr0
  have aevalEqEvalEval : NatDegreeBddDegreeCond (Arithmetic.PolynomialElimination.arithmeticAux_13 M g - 1) (polynomialMvPoly_97 μ) :=
    MvPolyBddDegreeCond.optionEquivLeftAux (MvPolyBddDegreeCond.boundedDegreeRename hμ _)
  by_cases hS : Arithmetic.PolynomialElimination.AevalElimCond (fun i => rename inlInr_66 (Y i))
    (Sum.elim (algebraMap F (AlgebraicClosure (RatFunc F)) ∘ c)
      fun _ => algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X)
  · left
    obtain ⟨t, ht⟩ : ∃ t : Fin (Arithmetic.PolynomialElimination.arithmeticAux_13 M g + 1),
        ((polynomialMvPoly_97 μ).map (aeval c).toRingHom).eval ((t : ℕ) : F) ≠ 0 := by
      by_contra hno
      simp only [not_exists, not_not] at hno
      refine hAevalDistinct_8 (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
        (f := fun t : Fin (Arithmetic.PolynomialElimination.arithmeticAux_13 M g + 1) => ((t : ℕ) : F))
        (fun a b hab => Fin.ext (Nat.cast_injective hab)) hno ?_)
      rw [Fintype.card_fin]
      have := (Polynomial.natDegree_map_le (f := (aeval c).toRingHom) (p := polynomialMvPoly_97 μ)).trans aevalEqEvalEval.1
      omega
    refine ⟨t, Nat.lt_succ_iff.mp t.2, ?_⟩
    have hfunAux : (algebraMap F (AlgebraicClosure F) ∘ Sum.elim c fun _ : Unit => ((t : ℕ) : F)) =
        Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ : Unit => ((t : ℕ) : AlgebraicClosure F) := by
      funext x
      rcases x with j | u <;> simp
    rw [hfunAux]
    refine (aevalElim_16 (AlgebraicClosure F) _ ?_ ?_).2 hS
    · rw [aevalEq_631, Polynomial.eval_map_algebraMap,
        ← map_natCast (algebraMap F (AlgebraicClosure F)), Polynomial.aeval_algebraMap_apply,
        Polynomial.coe_aeval_eq_eval]
      exact (map_ne_zero _).2 ht
    · intro r hr
      rw [aevalEq_631, hAevalEq_74 r hr]
      simp
  · right
    refine ⟨polynomialMvPoly_97 μ, aevalEqEvalEval.1.trans (Nat.sub_le _ _),
      fun k => MvPolyBddDegreeCond.boundedDegree (Nat.sub_le _ _) (aevalEqEvalEval.2 k), hAevalDistinct_8, ?_⟩
    intro y hy
    by_contra hNeA
    apply hS
    refine (aevalElim_16 (AlgebraicClosure F) (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ => y none)
      ?_ ?_).1 ⟨y ∘ some, fun i => ?_⟩
    · rw [aevalEq_631, Polynomial.eval_map_algebraMap]
      exact hNeA
    · intro r hr
      rw [aevalEq_631, hAevalEq_74 r hr]
      simp
    · have hcomp : (Sum.elim (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ => y none) (y ∘ some) ∘
          inlInr_66) = Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) y := by
        funext x
        rcases x with j | _ | l <;> rfl
      have hyi := hy i
      rw [aeval_rename, hcomp]
      simp only [aeval_def, algebraMap_int_eq] at hyi ⊢
      exact hyi
end Arithmetic.Variants.TowerComparisons.SubEqCases.PolynomialElimination
end
end

/- P.M05609 -/
section
noncomputable section
namespace Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized
open AbcStatement Arithmetic.PreperiodicPoints IsDedekindDomain NumberField Real Module Height MvPolynomial
/-- 取值为 ∑ a ∈ P.support, (P.coeff a).natAbs。 -/ def supportCoeff_2 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 要求存在 G 等，使所列约束同时成立。 -/ def MvPolyArithCond_4 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ Arithmetic.V.EffectiveForm.BddDegA (E m) G ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ^ (1 / 2 : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ) ≤
          (C m : ℝ) * |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ^ (1 + 1 / ((m : ℝ) + 1))
/-- 要求存在 G 等，使所列约束同时成立。 -/ def MvPolyArithCond_6 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ Arithmetic.V.EffectiveForm.BddDegA (E m) G ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ≤ (C m : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (5 / 3 + 1 / ((m : ℝ) + 1))
/-- 取值为 g * (g + 3)。 -/ def arithmeticExplicitInequalities_51 (g : ℕ) : ℕ := g * (g + 3)
/-- 取值为 108 * g + 3。 -/ def arithmeticExplicitInequalities_48 (g : ℕ) : ℕ := 108 * g + 3
/-- 用有限和定义 rangeAux_100。 -/ def rangeAux_100 (E : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ d ∈ Finset.range 25, arithmeticExplicitInequalities_48 (E d (arithmeticExplicitInequalities_36 m))
/-- 由 rangeAux_100 构造 rangeAux_99。 -/ def rangeAux_99 (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  rangeAux_100 (fun d n => arithmeticExplicitInequalities_51 (E 5 d n)) m
/-- 取值为 rangeAux_99 E (2 * m + 1)。 -/ def rangeAux_95 (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := rangeAux_99 E (2 * m + 1)
end Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized
end
end

/- P.M36452 -/
section
noncomputable section
namespace Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized
open AbcStatement Arithmetic.PreperiodicPoints IsDedekindDomain NumberField Real Module Height MvPolynomial
/-- 限制 supportCoeff_2 (P + Q) 的上界。 -/ def MvPolySupportCoeffCond_2 : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q
/-- 限制 supportCoeff_2 (P * Q) 的上界。 -/ def MvPolySupportCoeffCond : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), supportCoeff_2 (P * Q) ≤ supportCoeff_2 P * supportCoeff_2 Q
/-- 以 supportCoeff_2 P 作为系数大小的上界。 -/ def MvPolySupportCoeffCond_4 : Prop :=
  ∀ {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ), supportCoeff_2 (homogeneousComponent n P) ≤ supportCoeff_2 P
/-- 限制 supportCoeff_2 (bind₁ f G) 的上界。 -/ def MvPolySupportCoeffCond_3 : Prop :=
  ∀ {σ τ : Type} (G : MvPolynomial σ ℤ) (f : σ → MvPolynomial τ ℤ) (L : ℕ), 1 ≤ L →
    (∀ v, supportCoeff_2 (f v) ≤ L) → supportCoeff_2 (bind₁ f G) ≤ supportCoeff_2 G * L ^ G.totalDegree
/-- 规定条件 MvPolySupportCoeffCond_3。 -/ def ArithExplicitInequalities_12 : Prop := MvPolySupportCoeffCond_2 → MvPolySupportCoeffCond → MvPolySupportCoeffCond_3
/-- 规定 (∏ i ∈ s, f i) 满足规模界 (∑ i ∈ s, g i)。 -/ def MvPolyArithCond : Prop :=
  ∀ {ι σ : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (g : ι → ℕ),
    (∀ i ∈ s, Arithmetic.V.EffectiveForm.BddDegA (g i) (f i)) →
      Arithmetic.V.EffectiveForm.BddDegA (∑ i ∈ s, g i) (∏ i ∈ s, f i)
/-- 规定条件 MvPolyArithCond。 -/ def ArithExplicitInequalities_2 : Prop := MvPolySupportCoeffCond → MvPolyArithCond
/-- 限制 ‖aeval t P‖ 的上界。 -/ def MvPolyAevalCond_46 : Prop :=
  ∀ {σ : Type} (P : MvPolynomial σ ℤ) (t : σ → ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖t i‖ ≤ R) →
    ‖aeval t P‖ ≤ supportCoeff_2 P * R ^ P.totalDegree
/-- 规定 (|P.coeff m| : ℝ) ≤ V。 -/ def MvPolyDegreeOfCond_8 : Prop :=
  ∀ (n M : ℕ) (P : MvPolynomial (Fin n) ℤ) (V : ℝ), (∀ i, P.degreeOf i < M) →
    (∀ z : Fin n → ℂ, (∀ i, z i ^ M = 1) → ‖aeval z P‖ ≤ V) → ∀ m, (|P.coeff m| : ℝ) ≤ V
/-- 限制 (supportCoeff_2 P : ℝ) 的上界。 -/ def MvPolyDegreeOfCond_7 : Prop :=
  ∀ (n M : ℕ) (P : MvPolynomial (Fin n) ℤ) (V : ℝ), (∀ i, P.degreeOf i < M) →
    (∀ m, (|P.coeff m| : ℝ) ≤ V) → (supportCoeff_2 P : ℝ) ≤ (M : ℝ) ^ n * V
/-- 要求存在满足所列约束的 z。 -/ def MvPolyTotalDegreeCond_14 : Prop :=
  ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℤ), P ≠ 0 →
    ∃ z : Fin n → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ P.totalDegree) ∧ MvPolynomial.eval z P ≠ 0
end Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized
end
end

end

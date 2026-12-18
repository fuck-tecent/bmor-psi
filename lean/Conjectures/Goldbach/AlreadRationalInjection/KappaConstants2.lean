import Conjectures.Goldbach.AlreadRationalInjection.FormHeights
import Conjectures.Goldbach.AlreadRationalInjection.IdealNormBounds
import Conjectures.Goldbach.AlreadRationalInjection.AbcStatementSettings

/-!
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
从 Arithmetic/project-03/src 移植到 4.36.0，沿用可读版命名及已验证的基础结构。
每节编号给出原路径。重组依赖、更改名称与局部实例、展开记号并补充中文说明。
在维特坐标中验证消失条件与加权次数界。逐层估计辅助常数，累积各步骤的幂塔开销。研究数域上的高度与对数根基之间的关系。比较迭代常数与显式幂塔。
-/

/- P.M54125 -/
/- 在维特坐标中验证消失条件与加权次数界。 -/
section
noncomputable section
namespace Arithmetic.modularCard
/-- 由多项式不等式推出乘积的上界。 -/
theorem orthonormalEqNorm {d T s w y S a N : ℝ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hs : 0 ≤ s) (hw : 1 ≤ w) (hy : 0 ≤ y)
    (hS : S ≤ 46 * w * y) (ha : a ≤ 4 * y) (hN : d * (S + 15 * y) ≤ N) :
    d * T * (S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w))) + 22 * w * y ≤
      T * (40 * (s + 1) * w - (2 * s + 1)) * N := by
  have hMulMemAdjoin : s ≤ s * w := le_mul_of_one_le_right hs hw
  have hLNonneg : 0 ≤ 40 * (s + 1) * w - (2 * s + 1) := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hN (mul_nonneg (by linarith : 0 ≤ T) hLNonneg)
  have h2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ 40 * (s + 1) * w + 2 * s * (22 * w) by positivity)
  have h3 := mul_le_mul_of_nonneg_right hS (show 0 ≤ 3 * s + 1 by positivity)
  have h4 : y ≤ w * y := le_mul_of_one_le_left hy hw
  have h5 := mul_le_mul_of_nonneg_left h4 hs
  have h6Aux : 0 ≤ s * y := mul_nonneg hs hy
  have key : S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w)) + 22 * w * y ≤
      (S + 15 * y) * (40 * (s + 1) * w - (2 * s + 1)) := by nlinarith
  have hdT : 1 ≤ d * T := one_le_mul_of_one_le_of_one_le hd hT
  have h7 : 22 * w * y ≤ d * T * (22 * w * y) := le_mul_of_one_le_left (by positivity) hdT
  have h8Aux := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ d * T)
  nlinarith
/-- 由多项式不等式推出乘积的上界。 -/
theorem addLeMul_29 {d κ G S h o μ c m N : ℝ} (hd : 1 ≤ d) (hκ : 0 ≤ κ) (hG : 8 * d * (κ + 1) ≤ G) (hS : 7 * d * S ≤ G)
    (hS0 : 0 ≤ S) (ho : 0 ≤ o) (hh : 8 * d * o ≤ h) (hμ : μ ≤ h + o) (hc : c ≤ h + o) (hm : m ≤ o)
    (hN : d * (h - o) ≤ N) : d * κ * μ + ((d - 1) * c + m) * (S + G) + h ≤ G * N := by
  have hsMem : o ≤ d * o := le_mul_of_one_le_left ho hd
  have h0 : 0 ≤ h := by nlinarith
  have hAlgebraMapEqBy_4 : 0 ≤ d * κ := by positivity
  have hMap_15 : 8 ≤ G := by nlinarith
  have hE : (d - 1) * c + m ≤ d * h - 7 / 8 * h := by
    have := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ d - 1)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ S + G)
  have h2 := mul_le_mul_of_nonneg_left hS h0
  have h3 : d * h - h / 8 ≤ N := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ G)
  have h5 : μ ≤ 9 / 8 * h := by nlinarith
  have h6Aux := mul_le_mul_of_nonneg_left h5 hAlgebraMapEqBy_4
  have h7 : 8 * (d * κ) ≤ G := by nlinarith
  have h8Aux := mul_le_mul_of_nonneg_left h7 h0
  have h9Aux := mul_le_mul_of_nonneg_left hMap_15 h0
  have h10Aux := mul_nonneg h0 hS0
  nlinarith
/-- 用归纳法证明属于Finset.range。 -/
theorem rangeLeSubgroupEquiv {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 7 * d * ∑ i ∈ Finset.range j, sgEquiv d κ (i + 1) ≤ sgEquiv d κ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : sgEquiv d κ (j + 1 + 1) = 8 * d * sgEquiv d κ (j + 1) := by unfold sgEquiv; ring
    have := Nat.le_mul_of_pos_left (sgEquiv d κ (j + 1)) hd
    rw [Finset.sum_range_succ, e]
    nlinarith
/-- 由整数约束推出sgEquiv的上界。 -/
theorem subgroupEquivBound {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) : sgEquiv d κ i ≤ sgEquiv d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)
/-- 由整数约束推出乘积的上界。 -/
theorem addLeSubgroupEquiv {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 8 * d * (κ + 1) ≤ sgEquiv d κ (j + 1) := by
  have := subgroupEquivBound hd κ (show 1 ≤ j + 1 by omega)
  rwa [sgEquiv, pow_one] at this
/-- 由多项式不等式推出幂的上界。 -/
theorem powLeAdd_13 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    6 * r ^ 4 ≤ powEqMul d r s l m κ ∧ 50 * d ≤ powEqMul d r s l m κ ∧ ∀ j < d + 1, germFilter d s l m κ j ≤ powEqMul d r s l m κ := by
  have h0 : 0 < r ^ 4 := by positivity
  have h1 : 0 < sm26 m * (l + s + 1) + sgEquiv d κ (d + 1) := by unfold sm26; positivity
  have h2 : 100 * d * r ^ 4 ≤ powEqMul d r s l m κ := Nat.le_mul_of_pos_right _ h1
  have h3 : sm26 m * (l + s + 1) + sgEquiv d κ (d + 1) ≤ powEqMul d r s l m κ := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨by nlinarith, by nlinarith, fun j hj => le_trans ?_ h3⟩
  cases j with
  | zero => exact le_add_right (Nat.mul_le_mul_left _ (by omega))
  | succ j => exact le_add_left (subgroupEquivBound hd κ hj.le)
/-- 整理多项式得商恒等式。 -/
theorem gamEq_36 (d r s l m κ : ℕ) (ω : LtA r → ℝ) {J : ℝ} (hJA : 0 < J) (j : ℕ) :
    gam d r s l m κ (fun x => ω x / J) j = gam d r s l m κ ω j / J := by
  cases j with
  | zero => simp only [gam]; ring
  | succ j => simp only [gam, max_div_div_right hJA.le]; ring
/-- 化简后证明gam非负。 -/
theorem gamNonneg_2 {d : ℕ} (hd : 1 ≤ d) (r s l m κ : ℕ) {ω : LtA r → ℝ} (h : ∀ x, 0 ≤ ω x) (j : ℕ) :
    0 ≤ gam d r s l m κ ω j := by
  have h1 := h LtA.aevalEqCoeff
  have h2 := h LtA.b0A
  have h3 := h LtA.coeffGt
  have h4 := h LtA.equivPerm_2
  have h5 := h LtA.c
  have h6Aux := h LtA.m
  have h7 : 0 ≤ max (ω LtA.a) (max (ω LtA.b) (ω LtA.c)) := (h LtA.a).trans (le_max_left _ _)
  have h8Aux : (0 : ℝ) ≤ d - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd)
  cases j with
  | zero => simp only [gam]; positivity
  | succ j => simp only [gam]; positivity
/-- 由多项式不等式推出乘积的上界。 -/
theorem mulBoundAux_88 (d t : ℕ) : 8 * d ≤ lamEqMatrix d t := by
  have h : d < 2 ^ d := Nat.lt_two_pow_self
  have e : 2 ^ (d + 2) = 4 * 2 ^ d := by ring
  unfold lamEqMatrix
  nlinarith [Nat.zero_le (t * 2 ^ d)]
/-- 由整数约束推出乘积的上界。 -/
theorem addLeLamEq (s d t : ℕ) : 2 * s + 1 ≤ lamE s d t := by
  have h : 0 < (t + 2) * 2 ^ (d + 2) := by positivity
  have := Nat.le_mul_of_pos_right (40 * (s + 1)) h
  unfold lamE
  rw [mul_assoc]
  omega
end Arithmetic.modularCard
end
end

/- P.M59609 -/
/- 研究高度估计所需的辅助条件。 -/
section
noncomputable section
namespace Arithmetic.modularCard
open APF APF.PPM.WCP MvPolynomial NumberField
/-- 改写后证明和式恒等式。 -/
theorem coeffEq_8 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : Pt p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (grpOver p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (aevalId p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [aevalId, WittVector.coeff_mk]
  rw [grpOver, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (depEqCoeff (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)
/-- 改写后证明系数非零。 -/
theorem aevalNeZero_5 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {d : ℕ} {a : Fin d → WittVector p K}
    {N : ℤ} (h : ∏ i, a i = (N : WittVector p K)) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) : (a i).coeff 0 ≠ 0 := by
  have h1 := congrArg (WittVector.constantCoeff (p := p) (R := K)) h
  rw [map_prod, map_intCast] at h1
  have h2 : (N : K) ≠ 0 := mt (CharP.intCast_eq_zero_iff K p _).1 hN
  rw [← h1] at h2
  exact Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)
variable {F : Type} [Field F] [NumberField F]
/-- 清分母后证明和式的上界。 -/
theorem RelAevalAllRelData.completionE {s m κ d t : ℕ} {h o : ℝ} {z : LtA (lamEqMatrix d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : RelAevalAllRelData d (lamEqMatrix d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o) (hr : lamEqMatrix d t * o ≤ h) (j : ℕ) :
    gam d (lamEqMatrix d t) s (lamE s d t) m κ (fun x => varLocalHeight (z x)) j + h ≤
      germFilter d s (lamE s d t) m κ j * intHt (Algebra.norm ℤ (z (mvPIffVal (lamEqMatrix d t) j))) := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  cases j with
  | zero =>
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (t + 2) * 2 ^ (d + 2) := ⟨_, rfl⟩
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have hw1 : 1 ≤ w := hw ▸ one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ one_le_two)
    have erA : (lamEqMatrix d t : ℝ) = 22 * w := by rw [hw, lamEqMatrix]; push_cast; ring
    have el : (lamE s d t : ℝ) = 40 * (s + 1) * w := by rw [hw, lamE]; push_cast; ring
    have hPowEqDivDiv : (1 / (t + 2) / 2 ^ (d + 2) : ℝ) = 1 / w := by rw [hw, div_div]
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = h / (22 * w) := ⟨_, rfl⟩
    have submoduleGt_4 : h = 22 * w * y := by rw [hy]; field_simp
    have hPrimrecSuccEqZero_6 : o ≤ y := by
      rw [hy, le_div_iff₀ (by positivity), mul_comm, ← erA]
      exact hr
    have hy0 : 0 ≤ y := ho.trans hPrimrecSuccEqZero_6
    have hwy : y ≤ w * y := le_mul_of_one_le_left hy0 hw1
    have h1 := fd.facBd LtA.aevalEqCoeff (by simp)
    have h2 := fd.facBd LtA.b0A (by simp)
    obtain ⟨h3, h4⟩ := fd.unit
    have h5 := fd.lo
    rw [erA, ← hy] at h3 h4
    have e6 : h * (1 / w - 6 / (22 * w)) = 16 * y := by rw [hy]; field_simp; ring
    rw [erA, hPowEqDivDiv, e6] at h5
    have hT : (1 : ℝ) ≤ sm26 m := Nat.one_le_cast.2 (Nat.succ_le_of_lt (by unfold sm26; positivity))
    have := orthonormalEqNorm (S := varLocalHeight (z LtA.aevalEqCoeff) + varLocalHeight (z LtA.b0A)) (a := varLocalHeight (z LtA.coeffGt) + varLocalHeight (z LtA.equivPerm_2))
      (N := intHt (Algebra.norm ℤ (z LtA.maxLeRange))) hd' hT (Nat.cast_nonneg s) hw1 hy0 (by linarith) (by linarith)
      (le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) h5)
    simp only [gam, germFilter, mvPIffVal]
    rw [Nat.cast_mul, Nat.cast_sub (addLeLamEq s d t), erA, el]
    push_cast
    linarith
  | succ j =>
    have h1 := fd.facBd LtA.a (by simp)
    have h2 := fd.facBd LtA.b (by simp)
    have h3 := fd.facBd LtA.c (by simp)
    have h4 : (8 * d : ℝ) ≤ lamEqMatrix d t := by exact_mod_cast mulBoundAux_88 d t
    have := addLeMul_29 (κ := κ) (G := sgEquiv d κ (j + 1)) (S := ∑ i ∈ Finset.range j, (sgEquiv d κ (i + 1) : ℝ)) hd'
      (Nat.cast_nonneg κ) (by exact_mod_cast addLeSubgroupEquiv hd κ j) (by exact_mod_cast rangeLeSubgroupEquiv hd κ j) (by positivity) ho
      ((mul_le_mul_of_nonneg_right h4 ho).trans hr) (max_le h1 (max_le h2 h3)) h3 fd.small fd.notBallCountable
    simp only [gam, germFilter, mvPIffVal]
    rw [Finset.sum_range_succ]
    exact this
/-- 用反证法证明该结论。 -/
theorem liE : MaxCandidateOrderCond := by
  intro cF hF hA s m κ d t J₀ Q hd hc hO F _ _ finiteDimensionalAux_43 x h0 h1
  by_contra hcon
  have hL := oneBound_5 F
  have hN := abcStatementNonneg x
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hr := unfoldLe d t
  have hr' : (2 : ℝ) ≤ lamEqMatrix d t := by exact_mod_cast hr
  have hlt : (1 + 1 / (t + 1)) * AbcStatement.logarithmicRadical x +
      (lamEqMatrix d t * (cF d (lamEqMatrix d t) * logDiscr F) + J₀ * logDiscr F + Q * logDiscr F + logDiscr F) < AbcStatement.ht x := by
    refine lt_of_eq_of_lt ?_ (not_le.1 hcon)
    simp only [matrixAux_63, logDiscr]
    push_cast
    ring
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = cF d (lamEqMatrix d t) * logDiscr F := ⟨_, rfl⟩
  rw [← ho] at hlt
  have hONonneg_2 : 0 ≤ o := by rw [ho]; positivity
  have hMulEqLeMulOfOneLeRight_2 : (J₀ : ℝ) ≤ J₀ * logDiscr F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have hLogLeJ : (Q : ℝ) ≤ Q * logDiscr F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have hJ0Aux : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hro : 2 * o ≤ lamEqMatrix d t * o := mul_le_mul_of_nonneg_right hr' hONonneg_2
  have hN' : 0 ≤ (1 + 1 / (t + 1)) * AbcStatement.logarithmicRadical x := by positivity
  have hδ : AbcStatement.logarithmicRadical x ≤ (1 - 1 / (t + 2)) * AbcStatement.ht x := by
    have e : (1 - 1 / (t + 2) : ℝ) = (1 + 1 / (t + 1) : ℝ)⁻¹ := by field_simp; ring
    rw [e, le_inv_mul_iff₀ (by positivity)]
    linarith
  obtain ⟨h, z, hh, fd⟩ := hF F d (lamEqMatrix d t) finiteDimensionalAux_43 hr (1 / (t + 2)) x (by positivity)
    ((div_le_one (by positivity)).2 (by linarith)) h0 h1 hδ (by rw [← ho]; linarith)
  rw [← ho] at fd
  have hh1Impl : 1 ≤ h := by linarith
  have hDenLeH : h ≤ d * h := le_mul_of_one_le_left (by linarith) hd'
  obtain ⟨J, hJA⟩ : ∃ J : ℝ, J = 50 * (d * h) := ⟨_, rfl⟩
  have hJpImpl : 0 < J := by linarith
  obtain ⟨k1A, k2A, k3⟩ := powLeAdd_13 s (lamE s d t) m κ hd hr
  have mat41 : (50 * d : ℝ) ≤ powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ := by exact_mod_cast k2A
  have mvPowerSeriesConstantCoeff_5 : ∀ y, 0 ≤ varLocalHeight (z y) / J := fun y => div_nonneg (valueNonneg_7 _) hJpImpl.le
  have normLeHouse : ∀ y, intHt (Algebra.norm ℤ (z y)) ≤ d * varLocalHeight (z y) := fun y => finiteDimensionalAux_43 ▸ normLeFinrank (z y)
  have notBallCountable : intHt (Algebra.norm ℤ (z LtA.c)) ≤ 2 * (d * h) := by
    have := mul_le_mul_of_nonneg_left (show varLocalHeight (z LtA.c) ≤ 2 * h by linarith [fd.facBd LtA.c (by simp)])
      (by linarith : (0 : ℝ) ≤ d)
    linarith [normLeHouse LtA.c]
  have nm : intHt (Algebra.norm ℤ (z LtA.m)) ≤ d * h :=
    (normLeHouse LtA.m).trans (mul_le_mul_of_nonneg_left (by linarith [fd.small]) (by linarith))
  obtain ⟨p, hp, σ, hPDvdM, hkp, hσ, hkill⟩ := hO F finiteDimensionalAux_43 J z
    (fun i => MvPolynomial.map (algebraMap ℤ (𝓞 F)) (rel (lamEqMatrix d t) i)) (mvPIffVal _) (germFilter d s (lamE s d t) m κ)
    (fun y => varLocalHeight (z y) / J) (gam d (lamEqMatrix d t) s (lamE s d t) m κ fun y => varLocalHeight (z y) / J)
    (Algebra.norm ℤ (z LtA.c) * Algebra.norm ℤ (z LtA.m)) (by linarith) (by change Q * logDiscr F ≤ J; linarith)
    (fun y => ⟨(div_mul_cancel₀ _ hJpImpl.ne').ge, by
      rw [div_le_iff₀ hJpImpl]
      linarith [fd.all y]⟩)
    (fun i => ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((relAux_5 hr i).1.trans k1A), fun a => by
      have := mul_le_mul_of_nonneg_left (logHeightEqLog_2 (F := F) ((relAux_5 hr i).2 a)) hAevalGtElim
      rw [coeff_map, eq_intCast]
      change Q * varLocalHeight _ ≤ J
      linarith, by rw [eval_map, ← aeval_def]; exact fd.rel i⟩)
    (fun j hj => ⟨k3 j hj, by
      cases j with
      | zero => have := fd.hi; simp only [mvPIffVal]; linarith
      | succ j => simp only [mvPIffVal]; linarith, gamNonneg_2 hd _ _ _ _ _ mvPowerSeriesConstantCoeff_5 j, by
      have h2 := fd.completionE (s := s) (m := m) (κ := κ) hd hONonneg_2 (by linarith) j
      have h3 : 1 / (powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ : ℝ) ≤ h / J := by
        rw [div_le_div_iff₀ (by linarith) hJpImpl]
        nlinarith
      rw [gamEq_36 _ _ _ _ _ _ _ hJpImpl, ← mul_div_assoc]
      refine (add_le_add le_rfl h3).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right h2 hJpImpl.le⟩)
    (mul_ne_zero (Algebra.norm_ne_zero_iff.2 fd.ne.1) (Algebra.norm_ne_zero_iff.2 fd.ne.2))
    ((arithmeticBound _ _).trans (by nlinarith))
  obtain ⟨e, e', hmem⟩ := hA s (lamE s d t) m κ d (lamEqMatrix d t) _ hc hd hr (addLeLamEq s d t) le_rfl p hkp _ mvPowerSeriesConstantCoeff_5
  have evalEqMatrix_5 : ∀ (q : Fin 7 × Fin d) (f : MvPolynomial (LtA (lamEqMatrix d t)) ℤ),
      eval₂ ((WittVector.map C).comp (σ q.2))
        (fun y => aevalId p (fun _ : LtA (lamEqMatrix d t) × Fin d => m + 1) (ResGeo.PFC p) (y, q.2))
        (MvPolynomial.map (algebraMap ℤ (𝓞 F)) f) =
      aeval (fun y => aevalId p (fun _ : LtA (lamEqMatrix d t) × Fin d => m + 1) (ResGeo.PFC p) (y, q.2)) f := fun q f => by
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  simp only [evalEqMatrix_5] at hkill
  have hz := hkill _ hmem
  have submodAux_54 := aevalNeZero_5 (hσ (z LtA.c)) fun hdvd => hPDvdM (hdvd.mul_right _)
  have mulNotMemNonunits := aevalNeZero_5 (hσ (z LtA.m)) fun hdvd => hPDvdM (hdvd.mul_left _)
  simp only [map_prod, map_mul, map_pow, coeffEq_8] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (submodAux_54 i)))
    (pow_ne_zero _ (pow_ne_zero _ (mulNotMemNonunits i)))) hz
end Arithmetic.modularCard
end
end

/- P.M98778 -/
/- 研究高度估计所需的辅助条件。 -/
section
namespace Arithmetic
open modularCard
/-- 确定矩阵的分块大小。 -/
def lamEqBlockSize (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (d t : ℕ) : ℕ := powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t))
/-- 将素数消失判据中的两个界同时取为同一函数。 -/
def CardCond_5 (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → IntegerPrimeVanishingCriterion ι κ φ n s k (B k) (B k)
/-- 由matrixAux_63构造matrixBlockSize。 -/
def matrixBlockSize (B blockSize : ℕ → ℕ) (cF : ℕ → ℕ → ℕ) (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (d t : ℕ) : ℕ :=
  matrixAux_63 cF d t (B (blockSize (lamEqBlockSize s memSupportIffCoeffSum kf d t))) ((B (blockSize (lamEqBlockSize s memSupportIffCoeffSum kf d t)) + 1) * blockSize (lamEqBlockSize s memSupportIffCoeffSum kf d t))
/-- 由constantSizeC构造constantSizeCAux_7。 -/
def constantSizeCAux_7 (B constantSizeC : ℕ → ℕ) (k : ℕ) : ℕ := (B (constantSizeC k) + B (constantSizeC k) + 1) * constantSizeC k
/-- 取arithmeticAux_246为3 ^ A 1 n。 -/
def arithmeticAux_246 (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ A 1 n
/-- 要求T.ValConj。 -/
def NumFieldRulesCondCond (B : ℕ → ℕ) : Prop := ∀ T : FinRules, T.ArBd → T.ValConj (B T.k) (B T.k)
/-- 由整数约束推出CardCond_5。 -/
theorem cardCondConstantSizeC {B constantSizeC : ℕ → ℕ} (mBImpl : Monotone B) (hM : NumFieldRulesCondCond B) (hC : CardConstantSizeCCond constantSizeC) :
    CardCond_5 (constantSizeCAux_7 B constantSizeC) := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 h6Aux
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 h6Aux
  exact (h _ _ fun T hT' => (hM T (hT T hT').1).mono (mBImpl (hT T hT').2) (mBImpl (hT T hT').2)).mono le_rfl
    (Nat.mul_le_mul_right _ (by omega))
/-- 由多项式不等式推出RelativeAt。 -/
theorem abcStatementRelativeInequalityAt_3 {B blockSize memSupportIffCoeffSum kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} {s : ℕ} (hB : CardCond_5 B) (hO : BlockSizeCardCond blockSize)
    (hF : NumFieldLmulCharpolyCond cF) (hA : CardPrimeCond) (hc : MvPMonic s memSupportIffCoeffSum kf) (d t : ℕ) :
    AbcStatement.RelativeAt d (1 / (t + 1)) (matrixBlockSize B blockSize cF s memSupportIffCoeffSum kf d t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact mvPEqZero2 _ _
  refine liE cF hF hA s _ _ d t _ _ hd (hc (lamE s d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := cardLeAdd_4 s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t)) hd (unfoldLe d t)
  rw [lamEqBlockSize]
  generalize powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t)) = k at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have hkkImpl : k ≤ blockSize k := le_trans (by nlinarith) hs
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
      (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h4.trans hkkImpl) (h3.trans hkkImpl))
/-- 由coeffMemW推出Computable。 -/
theorem computableConstantSizeC {B constantSizeC : ℕ → ℕ} (cBImpl : Computable B) (mvPolyBound : Computable constantSizeC) : Computable (constantSizeCAux_7 B constantSizeC) :=
  coeffMemW (coeffEq (coeffEq (cBImpl.comp mvPolyBound) (cBImpl.comp mvPolyBound)) (computableGtC 1)) mvPolyBound
/-- 由cl推出Computable₂。 -/
theorem computableBlockSize_2 {B blockSize memSupportIffCoeffSum kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (s : ℕ) (cBImpl : Computable B) (isAdicCompleteSpan : Computable blockSize)
    (cc : Computable₂ cF) (cm : Computable memSupportIffCoeffSum) (mat23 : Computable kf) : Computable₂ (matrixBlockSize B blockSize cF s memSupportIffCoeffSum kf) := by
  have cl := computableGtLamEq s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => lamEqBlockSize s memSupportIffCoeffSum kf a.1 a.2 :=
    computableGt_35 s Computable.fst (computableGt_47 Computable.fst Computable.snd) cl (cm.comp cl) (mat23.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => blockSize (lamEqBlockSize s memSupportIffCoeffSum kf a.1 a.2) := isAdicCompleteSpan.comp hk
  have h2 : Computable fun a : ℕ × ℕ => B (blockSize (lamEqBlockSize s memSupportIffCoeffSum kf a.1 a.2)) := cBImpl.comp h1
  exact computableGtMatrix_2 cc Computable.fst Computable.snd h2 (coeffMemW (coeffEq h2 (computableGtC 1)) h1)
/-- 由computableGtPow推出Computable。 -/
theorem computableAux_25 {A : ℕ → ℕ → ℕ} (isAdicIdeal2 : Computable₂ A) : Computable (arithmeticAux_246 A) :=
  computableGtPow (computableGtC 3) (isAdicIdeal2.comp (computableGtC 1) Computable.id)
end Arithmetic
end

/- P.M28530 -/
/- 在维特坐标中验证消失条件与加权次数界。 -/
section
namespace Arithmetic.E.MonicCond
/-- 取inlA2为(N + 1) * N。 -/
def inlA2 (N : ℕ) : ℕ := (N + 1) * N
/-- 取inlAux_14为inlA2^[S] N。 -/
def inlAux_14 (S N : ℕ) : ℕ := inlA2^[S] N
/-- 用幂运算定义inlAux_18。 -/
def inlAux_18 (l : ℕ) : ℕ := inlAux_14 (2 * inlAux_6 l) (2 * (8 * (inlAux_6 l + 1) ^ 2 * (l + (isAdicIdeal2 + 2))))
/-- 由定义得submodAux_50恒等式。 -/
theorem submodEq_49 : submodAux_50 = 54 := rfl
end Arithmetic.E.MonicCond
end

/- P.M98974 -/
/- 在维特坐标中验证消失条件与加权次数界。 -/
section
open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCond
open APF.PPM.WCP
/-- 要求所需的h存在。 -/
def PrimeCharPCond_46 (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : psIdl K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ smDep2 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ grpOver p dep K h ∈ idealDep p (2 * S) Q
/-- 要求PrimeCharPCond_46。 -/
def FacMonic2 : Prop := ∀ S N₁ : ℕ, PrimeCharPCond_46 S N₁ (inlAux_14 S N₁)
/-- 要求IsDomIsUnit。 -/
def MonicCondCond_2 : Prop := ∀ s m l κ : ℕ, PrimeInfiniteCond_3 s m l → PrimeCharPCond_46 (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
  modularCard.IsDomIsUnit (s + 1) l m κ
end Arithmetic.E.MonicCond
end
end

/- P.M64819 -/
/- 研究高度估计所需的辅助条件。 -/
section
noncomputable section
namespace Arithmetic.Roth
/-- 用幂运算定义polynomialAux_56。 -/
def polynomialAux_56 (c : Fin 4 → ℤ) : Polynomial ℂ :=
  Polynomial.C (c 0 : ℂ) * Polynomial.X ^ 3 + Polynomial.C (c 1 : ℂ) * Polynomial.X ^ 2 +
    Polynomial.C (c 2 : ℂ) * Polynomial.X + Polynomial.C (c 3 : ℂ)
/-- 要求幂的上界。 -/
def HscalarPolyCond (β xNeZeroIsHomogeneousXNotMem : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (α : ℝ) (x y : ℤ), c 0 ≠ 0 → (∀ u v : ℤ, v ≠ 0 → hscalarImpl c u v ≠ 0) →
    (c 0 : ℝ) * α ^ 3 + c 1 * α ^ 2 + c 2 * α + c 3 = 0 → |α| ≤ 1 → 0 < y →
    15 * (polynomialAux_56 c).mahlerMeasure * max 1 xNeZeroIsHomogeneousXNotMem ≤ y →
      ((polynomialAux_56 c).mahlerMeasure * y) ^ (-sqrtAux_8 β) / 150 < |α - x / y|
/-- 要求存在性。 -/
def SqrtCond_4 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ xNeZeroIsHomogeneousXNotMem : ℝ, HscalarPolyCond β xNeZeroIsHomogeneousXNotMem
/-- 要求HscalarPolyCond。 -/
def SqrtCond_3 (xNeZeroIsHomogeneousXNotMem : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 → HscalarPolyCond (1 / ((n : ℝ) + 1)) (xNeZeroIsHomogeneousXNotMem n)
end Arithmetic.Roth
end
end

/- P.M05058 -/
/- 研究高度估计所需的辅助条件。 -/
section
namespace Arithmetic.Roth
/-- 取arithmeticRoth_24为(3 * δ + 4) * (n + 1)。 -/
def arithmeticRoth_24 (δ n : ℕ) : ℕ := (3 * δ + 4) * (n + 1)
/-- 用幂运算定义arithmeticRoth_58。 -/
def arithmeticRoth_58 (δ n : ℕ) : ℕ := (δ + arithmeticRoth_24 δ n + 2) ^ 8
/-- 取arithmeticRoth_54为B (arithmeticRoth_58 δ n) + 1。 -/
def arithmeticRoth_54 (B : ℕ → ℕ) (_a _b δ n : ℕ) : ℕ := B (arithmeticRoth_58 δ n) + 1
/-- 取arithmeticRoth_61为B (arithmeticRoth_58 δ n) + 1。 -/
def arithmeticRoth_61 (B : ℕ → ℕ) (_a _b δ n : ℕ) : ℕ := B (arithmeticRoth_58 δ n) + 1
/-- 由C0构造arithmeticRoth_57。 -/
def arithmeticRoth_57 (C0 : ℕ → ℕ → ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := C0 1 1 d n + 4 * d * (n + 1) + 4
/-- 由C1构造arithmeticRoth_56。 -/
def arithmeticRoth_56 (C1 : ℕ → ℕ → ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := C1 1 1 d n + 4 * (d + 1) * (n + 1)
/-- 用幂运算定义arithmeticRoth_90。 -/
def arithmeticRoth_90 (C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ (C0 2 3 6 n + 2 * C1 2 3 6 n)
end Arithmetic.Roth
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 逐点定义mvPolyAux_116。 -/
def mvPolyAux_116 (Φ : MvPolynomial (Fin 2) ℤ) : Unit → MvPolynomial (Fin 3) ℤ :=
  fun _ => X 2 - rename (Fin.castSucc : Fin 2 → Fin 3) Φ
/-- 逐点定义mvP95。 -/
def mvP95 (i : Fin 2) (σ : ℤ) : ℕ → Unit → MvPolynomial (Fin 3) ℤ := fun _ _ => C σ * X (Fin.castSucc i)
/-- 定义matrixAux_65的取值规则。 -/
def matrixAux_65 (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : Fin 3 → ℤ := ![x, y, optionEquivLeftEqAeval_2 Φ x y]
/-- 要求所需的F存在。 -/
def NullSubfieldCond_3 (p : ℕ) [Fact p.Prime] (k K : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (i : Fin 2) (σ x y : ℤ)
    (τ : Fin 3 → ℝ) (γ : ℝ) : Prop :=
  ∃ F ∈ null p (ResGeo.PFC p) 2 k (fun j => aeval (aevalId p (fun _ : Fin 3 => 2) (ResGeo.PFC p)) (mvPolyAux_116 Φ j)) τ
      (fun _ => γ) (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (mvP95 i σ j f)) ^ K) 1,
    ev (ResGeo.PFC p) (fun _ : Fin 3 => 2) (wittVec2 p (ResGeo.PFC p) (matrixAux_65 Φ x y)) F ≠ 0
/-- 要求所需的D存在。 -/
def MvPolyDataCond_8 (a b δ k K : ℕ) (e μ : ℝ) : Prop :=
  ∀ Φ : MvPolynomial (Fin 2) ℤ, Data a b δ Φ → ∃ D : ℤ, D ≠ 0 ∧ intHt D ≤ k * (1 + Real.log (IsOpenIsConnected Φ)) ∧
    ∀ (i : Fin 2) (σ x y : ℤ), (σ = 1 ∨ σ = -1) → x ≠ 0 → y ≠ 0 → optionEquivLeftEqAeval_2 Φ x y ≠ 0 →
    ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * optionEquivLeftEqAeval_2 Φ x y * D →
    ∀ (s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ a * s → 0 ≤ τ 1 → τ 1 ≤ b * s → 0 ≤ τ 2 →
      τ 2 ≤ δ * s → NullSubfieldCond_3 p k K Φ i σ x y τ (s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ)
/-- 要求乘积的上界。 -/
def MaxRowEqCond (a b δ n k K : ℕ) (e μ : ℝ) : Prop :=
  3 ≤ k ∧ δ ≤ k ∧ K ≤ k ∧ 0 < μ ∧ (δ : ℝ) * μ ≤ a * K + e ∧
    e + 4 * ((max δ b : ℕ) : ℝ) / k ≤ μ * (row2 a b δ + 1 / ((n : ℝ) + 1))
/-- 要求所需的K存在。 -/
def RowEqCond : Prop :=
  ∀ a b δ n : ℕ, 0 < a → a ≤ b → a + b < δ → 1 / ((n : ℝ) + 1) ≤ δ - row2 a b δ →
    ∃ (K : ℕ) (e μ : ℝ), MaxRowEqCond a b δ n (arithmeticRoth_58 δ n) K e μ ∧ MvPolyDataCond_8 a b δ (arithmeticRoth_58 δ n) K e μ
/-- 要求NumRk5。 -/
def MvPolyDataCond_3 : Prop :=
  ∀ (a b δ n k K J₀ Q : ℕ) (e μ : ℝ), 0 < a → a ≤ b → a + b < δ → MaxRowEqCond a b δ n k K e μ →
    MvPolyDataCond_8 a b δ k K e μ → IntegerPrimeVanishingCriterion (Fin 3) Unit Unit 2 1 k J₀ Q →
    ∀ Φ : MvPolynomial (Fin 2) ℤ, Data a b δ Φ → NumRk5 a b δ (1 / ((n : ℝ) + 1)) (J₀ + 1) (Q + 1) Φ
/-- 要求SqrtCond_5。 -/
def SqrtCond_13 : Prop := RowEqMvPolyCond → SqrtCond_5
/-- 要求SqrtCond_8。 -/
def SqrtCond_7 : Prop := SqrtCond_5 → SqrtCond_8
/-- 要求SqrtSqrtCondCond_2。 -/
def SqrtCond_14 : Prop := RowEqMvPolyCond → SqrtSqrtCondCond_2
/-- 要求HscalarAddBoundCond等条件同时成立。 -/
def SqrtCond_11 : Prop :=
  ∀ β xNeZeroIsHomogeneousXNotMem : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → HscalarSqrtCond β xNeZeroIsHomogeneousXNotMem → HscalarAddBoundCond β xNeZeroIsHomogeneousXNotMem ∧ HscalarPolyCond β xNeZeroIsHomogeneousXNotMem
/-- 要求SqrtCond_2。 -/
def SqrtCondArithRothCond : Prop := ∀ C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ, RowEqMvPolyCond_2 C0 C1 → SqrtCond_2 (arithmeticRoth_57 C0) (arithmeticRoth_56 C1)
/-- 要求SqrtSqrtCondCond。 -/
def ArithRothCond_50 : Prop := ∀ C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ, RowEqMvPolyCond_2 C0 C1 → SqrtSqrtCondCond (arithmeticRoth_90 C0 C1)
end Arithmetic.Roth
end
end

/- P.M21204 -/
/- 研究高度估计所需的辅助条件。 -/
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 以求和定义rangeAux_8。 -/
def rangeAux_8 (n : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ((2 * n - 1).choose (n + i) : ℝ) * s ^ (n + i) * (1 - s) ^ (n - 1 - i)
/-- 要求乘积的上界。 -/
def RangeCond (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * rangeAux_8 n (1 / κ) ≤ 1
/-- 取maxAux_14为max |(x : ℝ)| |(y : ℝ)|。 -/
def maxAux_14 (x y : ℤ) : ℝ := max |(x : ℝ)| |(y : ℝ)|
/-- 要求F.IsHomogeneous等条件同时成立。 -/
def BinaryForms (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  F.IsHomogeneous d ∧ Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)
/-- 要求对数的上界。 -/
def DerivationLamCond_2 (d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, IsCoprime x y → optionEquivLeftEqAeval_2 F x y ≠ 0 → C * (1 + Real.log (IsOpenIsConnected F)) ≤ Real.log (maxAux_14 x y) →
    ((d : ℝ) - κ - β) * Real.log (maxAux_14 x y) < Real.log |(optionEquivLeftEqAeval_2 F x y : ℝ)|
/-- 要求所需的C存在。 -/
def RangeCondMvPolyCond : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, RangeCond n d κ → β ≤ d - κ → ∀ F : MvPolynomial (Fin 2) ℤ, BinaryForms d F → DerivationLamCond_2 d κ β C F
/-- 要求DerivationLamCond_2。 -/
def RangeCondMvPolyCond_2 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, RangeCond n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, BinaryForms d F → DerivationLamCond_2 d κ (1 / ((t : ℝ) + 1)) (C n d t) F
/-- 要求所需的C存在。 -/
def ComputableCond_27 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ RangeCondMvPolyCond_2 fun n d t => C (n, d, t)
/-- 要求幂的上界。 -/
def IsRothExponentAdmissible (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)
/-- 要求DerivationLamCond_2。 -/
def BinaryFormBounds (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, IsRothExponentAdmissible n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, BinaryForms d F → DerivationLamCond_2 d κ (1 / ((t : ℝ) + 1)) (C n d t) F
/-- 要求幂的上界。 -/
def RothBoundAt (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → C * (1 + Real.log (coefficientNorm f)) ≤ Real.log y →
      (y : ℝ) ^ (-2 - ε) < |α - x / y|
/-- 要求所需的C存在。 -/
def ArithRothCond_16 : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, RothBoundAt d ε C
/-- 要求RothBoundAt。 -/
def RothThresholds (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → RothBoundAt d (1 / ((t : ℝ) + 1)) (C d t)
/-- 要求所需的C存在。 -/
def ComputableCond_21 : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ RothThresholds fun d t => C (d, t)
/-- 化简后证明RangeCond等条件同时成立。 -/
theorem rangeCondLeSub : RangeCond 2 3 (11 / 4) ∧ 1 / ((4 : ℕ) + 1 : ℝ) ≤ (3 : ℕ) - (11 / 4 : ℝ) := by
  refine ⟨⟨by norm_num, ?_⟩, by norm_num⟩
  simp [rangeAux_8, Finset.sum_range_succ, Nat.choose]
  norm_num
/-- 由norm_num推出该结论。 -/
theorem arithmeticRoth_96 : IsRothExponentAdmissible 15 3 (11 / 4) := by
  refine ⟨by norm_num, ?_⟩
  norm_num
/-- 化简后证明MvPolynomial等条件同时成立。 -/
theorem mvPolyEq_251 :
    (X 0 ^ 3 - C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 ∧
      IsCoprime (5 : ℤ) 4 ∧ optionEquivLeftEqAeval_2 (X 0 ^ 3 - C 2 * X 1 ^ 3) 5 4 = -3 := by
  have h2 : (C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 := by
    simpa using (isHomogeneous_C (Fin 2) (2 : ℤ)).mul (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 3)
  refine ⟨(isHomogeneous_X_pow _ _).sub h2, ?_, ?_⟩
  · exact ⟨1, -1, by norm_num⟩
  · norm_num [optionEquivLeftEqAeval_2]
end Arithmetic.Roth
end
end

/- P.M10391 -/
/- 研究高度估计所需的辅助条件。 -/
section
namespace Arithmetic.Roth
/-- 取arithmeticRoth_13为32 * n * d ^ 2 * (t + 1)。 -/
def arithmeticRoth_13 (n d t : ℕ) : ℕ := 32 * n * d ^ 2 * (t + 1)
/-- 取fac5为(N + 1) ^ 2 ^ S。 -/
def fac5 (S N : ℕ) : ℕ := (N + 1) ^ 2 ^ S
/-- 由arithmeticRoth_13构造arithmeticRoth_12。 -/
def arithmeticRoth_12 (n d t : ℕ) : ℕ := (d - 1) * (n + 2) * (arithmeticRoth_13 n d t + 1)
/-- 由fac5构造facAux9。 -/
def facAux9 (n d t : ℕ) : ℕ := fac5 (2 * (n - 1)) (arithmeticRoth_13 n d t) + arithmeticRoth_12 n d t + 4 * n
/-- 由facAux9构造factorialAux_27。 -/
def factorialAux_27 (n d t : ℕ) : ℕ := 6 * facAux9 n d t + arithmeticRoth_13 n d t + 8 * (d + 2)
/-- 取arithmeticRoth_10为(J₀ + Q + 1) * (k + 1) ^ 2。 -/
def arithmeticRoth_10 (J₀ Q k : ℕ) : ℕ := (J₀ + Q + 1) * (k + 1) ^ 2
/-- 取arithmeticRoth_20为(C + 1) * (d + 2) ^ 2。 -/
def arithmeticRoth_20 (C d : ℕ) : ℕ := (C + 1) * (d + 2) ^ 2
/-- 由arithmeticRoth_20构造factorialAux_103。 -/
def factorialAux_103 (B : ℕ → ℕ) (n d t : ℕ) : ℕ := arithmeticRoth_20 (arithmeticRoth_10 (B (factorialAux_27 n d t)) (B (factorialAux_27 n d t)) (factorialAux_27 n d t)) d
/-- 用幂运算定义logAux_29。 -/
def logAux_29 (d t : ℕ) : ℕ := 12 * (Nat.log 2 d + 1) * (t + 1) ^ 2 + 2
/-- 取arithmeticRoth_9为12 * t + 11。 -/
def arithmeticRoth_9 (t : ℕ) : ℕ := 12 * t + 11
/-- 由logAux_29构造logAux_40。 -/
def logAux_40 (C : ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ := (d + 4) * (C (logAux_29 d t) d (arithmeticRoth_9 t) + 8 * (d + 2) * (t + 1))
end Arithmetic.Roth
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 定义mvPolyAux_170的取值规则。 -/
def mvPolyAux_170 : ℕ → Fin 2 → MvPolynomial (Fin 3) ℤ
  | 0 => ![X 1, 1]
  | _ + 1 => ![X 0, X 1]
/-- 定义arithmeticRoth_34的取值规则。 -/
def arithmeticRoth_34 (K g : ℕ) : ℕ → Fin 2 → ℕ
  | 0 => ![K, 0]
  | _ + 1 => ![g, g]
/-- 定义arithmeticRoth_18的取值规则。 -/
def arithmeticRoth_18 (γ₀ γ₁ : ℝ) : ℕ → ℝ
  | 0 => γ₀
  | _ + 1 => γ₁
/-- 要求所需的P存在。 -/
def NullSubfieldCond_4 (p : ℕ) [Fact p.Prime] (n k K h : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (τ : Fin 3 → ℝ)
    (γ₀ γ₁ : ℝ) : Prop :=
  ∃ P ∈ null p (ResGeo.PFC p) n k (fun j => aeval (aevalId p (fun _ : Fin 3 => n) (ResGeo.PFC p)) (mvPolyAux_116 F j)) τ
      (arithmeticRoth_18 γ₀ γ₁)
      (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (mvPolyAux_170 j f)) ^ arithmeticRoth_34 K (3 * h) j f) 2,
    ev (ResGeo.PFC p) (fun _ : Fin 3 => n) (wittVec2 p (ResGeo.PFC p) (matrixAux_65 F x y)) P ≠ 0
/-- 要求所需的D存在。 -/
def MvPolyLogCond (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, BinaryForms d F → optionEquivLeftEqAeval_2 F 1 0 ≠ 0 →
  ∃ D : ℤ, D ≠ 0 ∧ intHt D ≤ k * (1 + Real.log (IsOpenIsConnected F)) ∧
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → optionEquivLeftEqAeval_2 F x y ≠ 0 →
  ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * D →
  ∀ (lam s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ lam → 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 →
    τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤ (d * (1 + s) - κ) * lam →
    NullSubfieldCond_4 p n k K h F x y τ (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s)))
/-- 要求乘积至少为一。 -/
def ArithRothCond_8 (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  1 ≤ t₀ ∧ 1 ≤ h ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧ 0 ≤ κ ∧
    κ * ((t₀ : ℝ) - 1) ≤ K + e + 1 ∧ (e : ℝ) + 1 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 1)
/-- 要求所需的K存在。 -/
def AdmFactorialCond (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ : ℕ, ArithRothCond_8 n d (factorialAux_27 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      MvPolyLogCond n d (factorialAux_27 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1))
/-- 要求AdmFactorialCond。 -/
def RangeCondCond : Prop := AdmFactorialCond RangeCond
/-- 要求DerivationLamCond_2。 -/
def AdmMvPolyCond (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, BinaryForms d F → DerivationLamCond_2 d κ (1 / ((t : ℝ) + 1)) (C n d t) F
/-- 要求对数的上界。 -/
def IsCoprimeLogCond_3 (d : ℕ) (κ C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≤ (d + 2) * y → y ≤ (d + 2) * x → optionEquivLeftEqAeval_2 F x y ≠ 0 →
    C * (1 + Real.log (IsOpenIsConnected F)) ≤ Real.log (min x y : ℝ) →
    ((d : ℝ) - κ) * Real.log (min x y : ℝ) < Real.log |(optionEquivLeftEqAeval_2 F x y : ℝ)|
/-- 要求IsCoprimeLogCond_3。 -/
def MvPolyCond_10 : Prop :=
  ∀ (n d k K h e t₀ J₀ Q : ℕ) (κ : ℝ), 3 ≤ d → ArithRothCond_8 n d k K h e t₀ κ → MvPolyLogCond n d k K h e t₀ κ →
    IntegerPrimeVanishingCriterion (Fin 3) Unit (Fin 2) n 2 k J₀ Q →
    ∀ F : MvPolynomial (Fin 2) ℤ, BinaryForms d F → optionEquivLeftEqAeval_2 F 1 0 ≠ 0 → IsCoprimeLogCond_3 d κ (arithmeticRoth_10 J₀ Q k) F
/-- 要求DerivationLamCond_2。 -/
def MvPolyCond_9 : Prop :=
  ∀ (d C : ℕ) (κ : ℝ), 3 ≤ d →
    (∀ F : MvPolynomial (Fin 2) ℤ, BinaryForms d F → optionEquivLeftEqAeval_2 F 1 0 ≠ 0 → IsCoprimeLogCond_3 d κ C F) →
    ∀ F : MvPolynomial (Fin 2) ℤ, BinaryForms d F → DerivationLamCond_2 d κ 0 (arithmeticRoth_20 C d) F
/-- 要求RothThresholds。 -/
def LogCond_13 : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, BinaryFormBounds C → RothThresholds (logAux_40 C)
end Arithmetic.Roth
end
end

/- P.M73054 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic
/-- 要求所需的p存在。 -/
def NumFieldFinrankCond_129 (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ intHt (Algebra.norm ℤ (z (u j))) ≤ k * J ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (intHt (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → intHt M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResGeo.PFC p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, grpOver p _ _ (X (u j, i))) ^ g j) s,
        ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0
/-- 要求该结论。 -/
def CardCond_16 (B : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → NumFieldFinrankCond_11 d ι κ n s k (B k) (B k)
/-- 要求J₀。 -/
def ArithRothCond_11 : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), 0 < k →
    NumFieldFinrankCond_11 d ι κ n s (5 * k ^ 2) J₀ Q → NumFieldFinrankCond_129 d ι κ n s k J₀ Q
/-- 由blockSize构造kappa31。 -/
def kappa31 (B blockSize : ℕ → ℕ) (k : ℕ) : ℕ := (B (blockSize k) + 1) * (blockSize k + 1)
/-- 要求CardCond_16。 -/
def BlockSizeCardCondCond : Prop :=
  ∀ B blockSize : ℕ → ℕ, CardCond_5 B → BlockSizeCardCond blockSize → CardCond_16 (kappa31 B blockSize)
end Arithmetic.Roth.Subspace
end
end

/- P.M31288 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth
/-- 由整数约束推出和式恒等式。 -/
theorem logEq_98 (m : ℕ) : Nat.log 2 (m + 1) =
    if 2 ^ (Nat.log 2 m + 1) ≤ m + 1 then Nat.log 2 m + 1 else Nat.log 2 m := by
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hle : 2 ^ Nat.log 2 m ≤ m + 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact (Nat.pow_log_le_self 2 hm.ne').trans (Nat.le_succ m)
  split_ifs with h
  · refine Nat.log_eq_of_pow_le_of_lt_pow h ?_
    have e : m + 1 = 2 ^ (Nat.log 2 m + 1) := le_antisymm (by omega) h
    rw [e, pow_succ 2 (Nat.log 2 m + 1)]
    have : 0 < 2 ^ (Nat.log 2 m + 1) := by positivity
    omega
  · exact Nat.log_eq_of_pow_le_of_lt_pow hle (by omega)
/-- 用归纳法证明Primrec。 -/
theorem primrecLog_2 : Primrec (Nat.log 2) := by
  have hpowA : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hs : Primrec₂ fun (m acc : ℕ) => if 2 ^ (acc + 1) ≤ m + 1 then acc + 1 else acc :=
    Primrec.ite (Primrec.nat_le.comp
        (hpowA.comp (Primrec.const 2) (Primrec.succ.comp Primrec.snd))
        (Primrec.succ.comp Primrec.fst))
      (Primrec.succ.comp Primrec.snd) Primrec.snd
  refine Primrec.of_eq (Primrec.nat_rec₁ 0 hs) fun m => ?_
  induction m with
  | zero => simp
  | succ m ih => rw [logEq_98, ← ih]
/-- 由to_comp推出Computable。 -/
theorem computableLog : Computable (Nat.log 2) :=
  primrecLog_2.to_comp
end Arithmetic.Roth
end
end

/- P.M11975 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Arithmetic
/-- 由线性关系推出J₁。 -/
theorem hJHQ {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : NumFieldFinrankCond_11 d ι κ n s k J₀ Q) (hJA : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : NumFieldFinrankCond_11 d ι κ n s k J₁ Q₁ := by
  intro F _ _ hF J z ρ u g τ γ M hJ' hD hz hρ hu hM hMk
  have hQ' : (Q : ℝ) ≤ Q₁ := Nat.cast_le.2 hQ
  have hD0 : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    have h2 : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h1
    linarith [Real.log_nonneg h2]
  exact h F hF J z ρ u g τ γ M ((Nat.cast_le.2 hJA).trans hJ')
    ((mul_le_mul_of_nonneg_right hQ' hD0).trans hD) hz
    (fun i => ⟨(hρ i).1, fun a => (mul_le_mul_of_nonneg_right hQ'
      (Real.log_nonneg (le_max_left _ _))).trans ((hρ i).2.1 a), (hρ i).2.2⟩) hu hM hMk
/-- 由多项式不等式推出该结论。 -/
theorem blockSizePowTwo : BlockSizeCardCondCond := by
  intro B blockSize hB hO d ι κ _ _ n s k h1 h2 h3 h4 h5 h6Aux
  have hsq : k * k ≤ blockSize k := by rw [← pow_two]; exact hO.1 k
  have hkkImpl : k ≤ blockSize k := le_trans (Nat.le_mul_self k) hsq
  have hC := hB (ι × Fin d) (κ × Fin d) Unit n s (blockSize k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h1 h3).trans hsq)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h2 h3).trans hsq)
    (by rw [Fintype.card_unit]; omega) h4 (h5.trans hkkImpl) (h6Aux.trans hkkImpl)
  refine hJHQ (hO.2 d ι κ n s k _ _ h1 h2 h3 h4 h5 h6Aux hC) ?_ ?_
  · unfold kappa31
    nlinarith [Nat.zero_le (B (blockSize k)), Nat.zero_le (blockSize k)]
  · unfold kappa31
    nlinarith [Nat.zero_le (B (blockSize k)), Nat.zero_le (blockSize k)]
end Arithmetic.Roth.Subspace
end
end

/- P.M93886 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 要求finitePlaceMin非负。 -/
def NumFieldCond_24 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K) (x : Fin n → K), 0 ≤ finitePlaceMin L x
/-- 要求两项非零。 -/
def NumFieldCond_21 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n ≤ q → InjectiveLinearIndependentCond L →
    ∀ j, L j ≠ 0
/-- 要求所需的T存在。 -/
def NumFieldFinitePlaceCond_9 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n < q → InjectiveLinearIndependentCond L →
    ∀ x : Fin n → K, x ≠ 0 → (∀ j, L j ⬝ᵥ x ≠ 0) →
    ∃ (T : Finset (FinitePlace K)) (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin q) (submoduleZMod_2 : FinitePlace K → Fin n → Fin q),
      Frames L T infinitePlaceAux_42 submoduleZMod_2 ∧
      (q : ℝ) * affHt x ≤ infinitePlaceMult_4 L T infinitePlaceAux_42 submoduleZMod_2 x + finitePlaceMin L x -
        (n.choose 2 : ℝ) * (Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ)) + C n q * listHeightLog L
/-- 由max构造maxAux_32。 -/
def maxAux_32 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (n q d t : ℕ) : ℕ :=
  max (A n q d (2 * t + 1)) (2 * (t + 1) * C n q + 1)
end Arithmetic.Roth.Subspace
end
end

/- P.M40724 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K]
/-- 改写后证明和式的上界。 -/
theorem sumLeCard_7 (w : InfinitePlace K) {ι : Type} (t : Finset ι) (f : ι → K) (B : ℝ)
    (_hB : 0 ≤ B) (h : ∀ i ∈ t, w.1 (f i) ≤ B) : w.1 (∑ i ∈ t, f i) ≤ (t.card : ℝ) * B :=
  (w.1.sum_le t f).trans ((Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
/-- 改写后证明和式的上界。 -/
theorem sumLeM (v : FinitePlace K) {ι : Type} (t : Finset ι) (f : ι → K) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ i ∈ t, v.1 (f i) ≤ B) : v.1 (∑ i ∈ t, f i) ≤ 1 * B := by
  rw [one_mul]
  exact Finset.sum_induction _ (fun z => v.1 z ≤ B)
    (fun a b ha hb => (FinitePlace.add_le v a b).trans (max_le ha hb)) (by rw [v.1.map_zero]; exact hB) h
/-- 用反证法证明属于Real.log。 -/
theorem infinitePlaceEqZero_5 {z : K} (hz : z ≠ 0) (U : Finset (FinitePlace K))
    (hU : ∀ v, v ∉ U → v z = 1) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w z) + ∑ v ∈ U, Real.log (v z) = 0 := by
  have hsub : Function.mulSupport (fun v : FinitePlace K => v z) ⊆ (U : Set (FinitePlace K)) := by
    intro v hvAux
    by_contra h
    exact hvAux (hU v fun h' => h (Finset.mem_coe.mpr h'))
  have h := prod_abs_eq_one hz
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at h
  have h' := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ =>
      (pow_pos (InfinitePlace.pos_iff.mpr hz) _).ne')
    (Finset.prod_ne_zero_iff.mpr fun v _ => (FinitePlace.pos_iff.mpr hz).ne'),
    Real.log_prod fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr hz) _).ne',
    Real.log_prod fun v _ => (FinitePlace.pos_iff.mpr hz).ne'] at h'
  simpa only [Real.log_pow] using h'
/-- 分情形证明属于Real.posLog。 -/
theorem infinitePlaceEq_18 (z : K) (U : Finset (FinitePlace K)) (hU : z ≠ 0 → ∀ v, v ∉ U → v z = 1) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w z)⁻¹ + ∑ v ∈ U, Real.posLog (v z)⁻¹ =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w z) + ∑ v ∈ U, Real.posLog (v z) := by
  by_cases hz : z = 0
  · have hw0 : ∀ w : InfinitePlace K, w z = 0 := fun w => by rw [hz]; exact w.1.map_zero
    have hv0Aux : ∀ v : FinitePlace K, v z = 0 := fun v => by rw [hz]; exact v.1.map_zero
    simp only [hw0, hv0Aux, inv_zero]
  · have h := infinitePlaceEqZero_5 hz U (hU hz)
    have e1 : ∀ a : ℝ, Real.posLog a⁻¹ = Real.posLog a - Real.log a := fun a => by
      have := Real.posLog_sub_posLog_inv (x := a)
      linarith
    simp only [e1, mul_sub, Finset.sum_sub_distrib]
    linarith
/-- 分情形证明finiteNorm为一。 -/
theorem finiteNormEqOne {n : ℕ} {y : Fin n → K} (hy : y ≠ 0) (v : FinitePlace K)
    (h : ∀ i, y i ≠ 0 → v (y i) = 1) : finiteNorm v y = 1 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  haveI : Nonempty (Fin n) := ⟨i₀⟩
  refine le_antisymm (ciSup_le fun i => ?_) ?_
  · by_cases hi : y i = 0
    · rw [hi]; exact le_of_eq_of_le v.1.map_zero zero_le_one
    · exact le_of_eq (h i hi)
  · rw [← h i₀ hi₀]
    exact le_ciSup (Finite.bddAbove_range (fun i => v (y i))) i₀
/-- 改写后证明对数非负。 -/
theorem infinitePlaceNonneg_2 {n : ℕ} {y : Fin n → K} (hy : y ≠ 0)
    (U : Finset (FinitePlace K)) (hU : ∀ i, y i ≠ 0 → ∀ v, v ∉ U → v (y i) = 1) :
    0 ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w y) +
      ∑ v ∈ U, Real.log (finiteNorm v y) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have h0 := infinitePlaceEqZero_5 hi₀ U (hU i₀ hi₀)
  rw [← h0]
  refine add_le_add (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    (Finset.sum_le_sum fun v _ => ?_)
  · exact Real.log_le_log (InfinitePlace.pos_iff.mpr hi₀)
      (le_ciSup (Finite.bddAbove_range (fun i => w (y i))) i₀)
  · exact Real.log_le_log (FinitePlace.pos_iff.mpr hi₀)
      (le_ciSup (Finite.bddAbove_range (fun i => v (y i))) i₀)
/-- 用反证法证明对数恒等式。 -/
theorem logEqInfinitePlace_2 {n : ℕ} (y : Fin n → K) (U : Finset (FinitePlace K))
    (hI : ∀ w, 0 < infiniteNorm w y) (hF : ∀ v, 0 < finiteNorm v y) (hU : ∀ v, v ∉ U → finiteNorm v y = 1) :
    Real.log (relativeLogHeight y) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w y) +
      ∑ v ∈ U, Real.log (finiteNorm v y) := by
  have hsub : Function.mulSupport (fun v : FinitePlace K => finiteNorm v y) ⊆ (U : Set (FinitePlace K)) := by
    intro v hvAux
    by_contra h
    exact hvAux (hU v fun h' => h (Finset.mem_coe.mpr h'))
  unfold relativeLogHeight
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => (pow_pos (hI w) _).ne')
    (Finset.prod_ne_zero_iff.mpr fun v _ => (hF v).ne'),
    Real.log_prod fun w _ => (pow_pos (hI w) _).ne', Real.log_prod fun v _ => (hF v).ne']
  simp only [Real.log_pow]
/-- 由le_ciSup推出上确界至少为一。 -/
theorem abvCons_2 (abv : AbsoluteValue K ℝ) {n : ℕ} (l : Fin n → K) :
    1 ≤ ⨆ i, abv ((Fin.cons 1 l : Fin (n + 1) → K) i) := by
  have h := le_ciSup (Finite.bddAbove_range fun i => abv ((Fin.cons 1 l : Fin (n + 1) → K) i)) 0
  rwa [Fin.cons_zero, abv.map_one] at h
/-- 由haveI推出上确界的上界。 -/
theorem abvCons (abv : AbsoluteValue K ℝ) {n : ℕ} (hn : 1 ≤ n) (l : Fin n → K) :
    (⨆ i, abv (l i)) ≤ ⨆ i, abv ((Fin.cons 1 l : Fin (n + 1) → K) i) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ciSup_le fun i => ?_
  have h := le_ciSup (Finite.bddAbove_range fun i => abv ((Fin.cons 1 l : Fin (n + 1) → K) i)) i.succ
  rwa [Fin.cons_succ] at h
/-- 由线性关系推出对数的上界。 -/
theorem logBound_390 {q : ℕ} (a b : Fin q → ℝ) (hab : ∀ j, a j ≤ b j) (hb : ∀ j, 1 ≤ b j) :
    Real.log (max 1 (⨆ j, a j)) ≤ ∑ j, Real.log (b j) := by
  have hs : 0 ≤ ∑ j, Real.log (b j) := Finset.sum_nonneg fun j _ => Real.log_nonneg (hb j)
  rcases le_total (⨆ j, a j) 1 with h | h
  · rw [max_eq_left h, Real.log_one]
    exact hs
  · rw [max_eq_right h]
    rcases isEmpty_or_nonempty (Fin q) with hq | hq
    · rw [Real.iSup_of_isEmpty] at h
      norm_num at h
    · obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := a)
      rw [← hj] at h ⊢
      calc Real.log (a j) ≤ Real.log (b j) := Real.log_le_log (by linarith) (hab j)
        _ ≤ ∑ j, Real.log (b j) :=
          Finset.single_le_sum (fun i _ => Real.log_nonneg (hb i)) (Finset.mem_univ j)
/-- 分情形证明属于Real.log。 -/
theorem infinitePlaceLeFinrank_4 {n q : ℕ} (hn : 1 ≤ n) (L : Fin q → Fin n → K)
    (U : Finset (FinitePlace K)) (hU : ∀ j i, L j i ≠ 0 → ∀ v, v ∉ U → v (L j i) = 1) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
      ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm v (L j))) ≤ q * ((Module.finrank ℚ K : ℝ) * listHeight L) := by
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hd
  have hd0Aux : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  set c : Fin q → Fin (n + 1) → K := fun j => Fin.cons 1 (L j) with hc
  have hIc : ∀ w j, 1 ≤ infiniteNorm w (c j) := fun w j => abvCons_2 w.1 (L j)
  have hFc : ∀ v j, 1 ≤ finiteNorm v (c j) := fun v j => abvCons_2 v.1 (L j)
  have hIle : ∀ w j, infiniteNorm w (L j) ≤ infiniteNorm w (c j) := fun w j => abvCons w.1 hn (L j)
  have hMidId3 : ∀ v j, finiteNorm v (L j) ≤ finiteNorm v (c j) := fun v j => abvCons v.1 hn (L j)
  have hRangeEq_10 : ∀ v, v ∉ U → ∀ j, finiteNorm v (c j) = 1 := by
    intro v hvAux j
    refine le_antisymm (ciSup_le fun i => ?_) (hFc v j)
    refine Fin.cases ?_ (fun i => ?_) i
    · show v ((Fin.cons 1 (L j) : Fin (n + 1) → K) 0) ≤ 1
      rw [Fin.cons_zero]
      exact le_of_eq v.1.map_one
    · show v ((Fin.cons 1 (L j) : Fin (n + 1) → K) i.succ) ≤ 1
      rw [Fin.cons_succ]
      by_cases h : L j i = 0
      · rw [h]; exact le_of_eq_of_le v.1.map_zero zero_le_one
      · exact le_of_eq (hU j i h v hvAux)
  have hrel : ∀ j, d * formHeight (L j) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w (c j)) +
      ∑ v ∈ U, Real.log (finiteNorm v (c j)) := by
    intro j
    rw [← logEqInfinitePlace_2 (c j) U (fun w => lt_of_lt_of_le one_pos (hIc w j))
      (fun v => lt_of_lt_of_le one_pos (hFc v j)) (fun v hvAux => hRangeEq_10 v hvAux j)]
    have : formHeight (L j) = Real.log (relativeLogHeight (c j)) / d := rfl
    rw [this]
    field_simp
  have hle : ∀ j, formHeight (L j) ≤ listHeight L := fun j => le_ciSup (Finite.bddAbove_range (fun r => formHeight (L r))) j
  calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, Real.log (infiniteNorm w (c j)) +
        ∑ v ∈ U, ∑ j, Real.log (finiteNorm v (c j)) := by
        refine add_le_add (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          (Finset.sum_le_sum fun v _ => ?_)
        · exact logBound_390 _ _ (hIle w) (hIc w)
        · exact logBound_390 _ _ (hMidId3 v) (hFc v)
    _ = ∑ j, d * formHeight (L j) := by
        simp only [hrel, Finset.mul_sum, Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (InfinitePlace K))), Finset.sum_comm (s := U)]
    _ ≤ ∑ _j : Fin q, d * listHeight L := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle j) hd0Aux.le
    _ = q * (d * listHeight L) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
/-- 由线性关系推出属于Real.posLog。 -/
theorem infinitePlaceLeFinrank_3 {n q : ℕ} (L : Fin q → Fin n → K) (s : Fin n → Fin q)
    (U : Finset (FinitePlace K))
    (hU : (Matrix.of fun i j => L (s i) j).det ≠ 0 → ∀ v, v ∉ U → v (Matrix.of fun i j => L (s i) j).det = 1) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
      ∑ v ∈ U, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ ≤
      (Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
          ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm v (L j)))) := by
  set A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => L (s i) j with hA
  rw [infinitePlaceEq_18 A.det U hU]
  have hNormLeX : ∀ (abv : AbsoluteValue K ℝ) (i j : Fin n), abv (A i j) ≤ max 1 (⨆ r, ⨆ t, abv (L r t)) := by
    intro abv i j
    refine le_max_of_le_right ((le_ciSup (Finite.bddAbove_range (fun t => abv (L (s i) t))) j).trans ?_)
    exact le_ciSup (Finite.bddAbove_range (fun r => ⨆ t, abv (L r t))) (s i)
  have hM1 : ∀ (abv : AbsoluteValue K ℝ), 1 ≤ max 1 (⨆ r, ⨆ t, abv (L r t)) := fun _ => le_max_left _ _
  have hI : ∀ w : InfinitePlace K, Real.posLog (w A.det) ≤
      Real.log n.factorial + n * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) := by
    intro w
    have h := abvLeFactorial w.1 (fun m => (m : ℝ)) (sumLeCard_7 w) A
      (le_trans zero_le_one (hM1 w.1)) (hNormLeX w.1)
    have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hp : 1 ≤ (n.factorial : ℝ) * max 1 (⨆ j, infiniteNorm w (L j)) ^ n := one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ (hM1 w.1))
    calc Real.posLog (w A.det) ≤ Real.posLog ((n.factorial : ℝ) * max 1 (⨆ j, infiniteNorm w (L j)) ^ n) :=
          Real.posLog_le_posLog (by linarith [apply_nonneg w A.det]) h
      _ = Real.log n.factorial + n * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) := by
          rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact hp),
            Real.log_mul (by positivity)
              (pow_pos (lt_of_lt_of_le one_pos (le_max_left 1 (⨆ j, infiniteNorm w (L j)))) n).ne', Real.log_pow]
  have hF : ∀ v : FinitePlace K, Real.posLog (v A.det) ≤ n * Real.log (max 1 (⨆ j, finiteNorm v (L j))) := by
    intro v
    have h := abvLeFactorial v.1 (fun _ => (1 : ℝ)) (sumLeM v) A
      (le_trans zero_le_one (hM1 v.1)) (hNormLeX v.1)
    have hp : 1 ≤ max 1 (⨆ j, finiteNorm v (L j)) ^ n := one_le_pow₀ (hM1 v.1)
    calc Real.posLog (v A.det) ≤ Real.posLog (max 1 (⨆ j, finiteNorm v (L j)) ^ n) :=
          Real.posLog_le_posLog (by linarith [apply_nonneg v A.det]) (by rw [one_mul] at h; exact h)
      _ = n * Real.log (max 1 (⨆ j, finiteNorm v (L j))) := by
          rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact hp), Real.log_pow]
  have hmult : ∑ w : InfinitePlace K, (w.mult : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (Real.log n.factorial + n * Real.log (max 1 (⨆ j, infiniteNorm w (L j)))) +
        ∑ v ∈ U, n * Real.log (max 1 (⨆ j, finiteNorm v (L j))) :=
        (add_le_add) (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hI w) (Nat.cast_nonneg _))
          (Finset.sum_le_sum fun v _ => hF v)
    _ = _ := by
        have e : ∀ w : InfinitePlace K, (w.mult : ℝ) * (Real.log n.factorial + n * Real.log (max 1 (⨆ j, infiniteNorm w (L j)))) =
            (w.mult : ℝ) * Real.log n.factorial + n * ((w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm w (L j)))) :=
          fun w => by ring
        rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_add_distrib, ← Finset.sum_mul, hmult, ← Finset.mul_sum,
          ← Finset.mul_sum]
        ring
end Arithmetic.Roth.Subspace
end
end

/- P.M14150 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 分情形证明ComputableCond_7。 -/
theorem castNonnegMatrixEq {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ} (hS : ComputableCond_12 A)
    (hP : NumFieldFinitePlaceCond_9 C) (hadmAux : NumFieldCond_24) (hNe : NumFieldCond_21) (hunitAux_7 : NumFieldFinitePlaceCond_8) :
    ComputableCond_7 (maxAux_32 A C) := by
  intro n q d t hn K _ _ hd L hgen x hx finsuppSingle_53 hbig
  obtain ⟨hL0Aux, hD0, _, hLr⟩ := hunitAux_7 K n q L ∅
  have hHcast : 1 ≤ listHeightLog L := by simp only [listHeightLog]; linarith
  have ht0Aux : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hC0Aux : (0 : ℝ) ≤ C n q := Nat.cast_nonneg _
  have matrixEq_56 : ((2 * (t + 1) * C n q + 1 : ℕ) : ℝ) ≤ maxAux_32 A C n q d t := by
    exact_mod_cast le_max_right _ _
  have haS : ((A n q d (2 * t + 1) : ℕ) : ℝ) ≤ maxAux_32 A C n q d t := by exact_mod_cast le_max_left _ _
  push_cast at matrixEq_56
  have ha1Aux : (1 : ℝ) ≤ maxAux_32 A C n q d t := by nlinarith
  have hpos : 0 ≤ (maxAux_32 A C n q d t : ℝ) * listHeightLog L := by positivity
  have hx0 : 0 ≤ affHt x := by linarith
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have htrAux := hadmAux K n q L x
  by_cases hq : q ≤ n
  · have hqnAux : (q : ℝ) ≤ n := by exact_mod_cast hq
    have : ((q : ℝ) - n - 1 / ((t     : ℝ) + 1)) * affHt x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg  (by linarith) hx0
    linarith
  push_neg at hq
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have lamAux_78 : listHeight L ≤ (maxAux_32 A C n q d t : ℝ) * listHeightLog L := by
    have : listHeight L ≤ listHeightLog L := by simp only [listHeightLog]; linarith
    nlinarith
  have hOneLeLog : ∀ j, L j ⬝ᵥ x ≠ 0 := fun j =>
    finsuppSingle_53 (L j) (hNe K n q L hn1 hq.le hgen j) ((hLr j).trans lamAux_78)
  obtain ⟨T, infinitePlaceAux_42, submoduleZMod_2, hfr, hineq⟩ := hP K n q L hn1 hq hgen x hx hOneLeLog
  have coeffAux_56 : (A n q d (2 * t + 1) : ℝ) * listHeightLog L ≤ (maxAux_32 A C n q d t : ℝ) * listHeightLog L :=
    mul_le_mul_of_nonneg_right haS (by linarith)
  have hsmImpl_2 : ∀ y : Fin n → K, y ≠ 0 → affHt y ≤ (A n q d (2 * t + 1) : ℝ) * listHeightLog L → y ⬝ᵥ x ≠ 0 :=
    fun y hy h => finsuppSingle_53 y hy (h.trans coeffAux_56)
  have hCardEqBy_7 : (A n q d (2 * t + 1) : ℝ) * listHeightLog L < affHt x := lt_of_le_of_lt coeffAux_56 hbig
  have key := hS n q d (2 * t + 1) hn K hd L x hx hsmImpl_2 hCardEqBy_7 T infinitePlaceAux_42 submoduleZMod_2 hfr
  have hcast : (((2 * t + 1 : ℕ) : ℝ) + 1) = 2 * ((t : ℝ) + 1) := by push_cast; ring
  rw [hcast] at key
  have pderiv11 : (C n q : ℝ) * listHeightLog L * (2 * ((t : ℝ) + 1)) ≤ affHt x := by
    have : (2 * ((t : ℝ) + 1) * C n q + 1) * listHeightLog L ≤ (maxAux_32 A C n q d t : ℝ) * listHeightLog L :=
      mul_le_mul_of_nonneg_right matrixEq_56 (by linarith)
    nlinarith
  have hAlgebraMapEq_52 : (C n q : ℝ) * listHeightLog L ≤ (1 / ((t : ℝ) + 1) - 1 / (2 * ((t : ℝ) + 1))) * affHt x := by
    have hdiff : 1 / ((t : ℝ) + 1) - 1 / (2 * ((t : ℝ) + 1)) = 1 / (2 * ((t : ℝ) + 1)) := by
      field_simp; ring
    rw [hdiff, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact pderiv11
  nlinarith
end Arithmetic.Roth.Subspace
end
end

/- P.M92829 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K]
/-- 由iSup_nonneg推出finiteNorm非负。 -/
private theorem finiteNormNonnegLocal {n : ℕ} (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finiteNorm v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)
/-- 由le_ciSup推出finiteNorm的上界。 -/
private theorem finiteNormBound {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (i : Fin n) :
    v (x i) ≤ finiteNorm v x :=
  le_ciSup (Set.finite_range fun i => v (x i)).bddAbove i
/-- 改写后证明乘积的上界。 -/
private theorem expBound_18 {n : ℕ} (v : FinitePlace K) (y x : Fin n → K) :
    v (y ⬝ᵥ x) ≤ finiteNorm v x * finiteNorm v y := by
  unfold dotProduct
  refine Finset.sum_induction _ (fun z => v z ≤ finiteNorm v x * finiteNorm v y)
    (fun a b ha hb => (v.add_le a b).trans (max_le ha hb))
    (by simpa using mul_nonneg (finiteNormNonnegLocal v x) (finiteNormNonnegLocal v y)) fun i _ => ?_
  rw [map_mul, mul_comm]
  exact mul_le_mul (finiteNormBound v x i) (finiteNormBound v y i) (apply_nonneg v _) (finiteNormNonnegLocal v x)
/-- 改写后证明对数非负。 -/
private theorem logNonneg_40 {n : ℕ} (v : FinitePlace K) (y x : Fin n → K) :
    0 ≤ Real.log (finiteNorm v x * finiteNorm v y / v (y ⬝ᵥ x)) := by
  rcases (apply_nonneg v (y ⬝ᵥ x)).eq_or_lt with h | h
  · rw [← h, div_zero, Real.log_zero]
  · exact Real.log_nonneg ((one_le_div h).2 (expBound_18 v y x))
/-- 由finitePlaceMin推出NumFieldCond_24。 -/
theorem unfoldDivNonneg : NumFieldCond_24 := by
  intro K _ _ n q L x
  unfold finitePlaceMin
  refine div_nonneg (finsum_nonneg fun v => le_min ?_ ?_) (Nat.cast_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · exact Finset.sum_nonneg fun j _ => logNonneg_40 v (L j) x
end Arithmetic.Roth.Subspace
end
end

/- P.M74456 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 化简后证明NumFieldCond_21。 -/
theorem injectiveEquiv : NumFieldCond_21 := by
  intro K _ _ n q L hn hnq hL j
  have hs : Function.Injective fun i : Fin n =>
      Equiv.swap (Fin.castLE hnq ⟨0, hn⟩) j (Fin.castLE hnq i) :=
    (Equiv.injective _).comp (Fin.castLE_injective hnq)
  have h := (hL _ hs).ne_zero ⟨0, hn⟩
  simpa using h
end Arithmetic.Roth.Subspace
end
end

/- P.M50041 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K]
/-- 由Real.iSup_le推出上确界的上界。 -/
theorem succBound_2 {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ⨆ i : Fin n, f i.succ ≤ ⨆ j, f j :=
  Real.iSup_le (fun i => le_ciSup (Finite.bddAbove_range f) i.succ) (Real.iSup_nonneg hf)
/-- 由iSup_nonneg推出infiniteNorm非负。 -/
theorem infiniteNormNonneg (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) : 0 ≤ infiniteNorm w x :=
  Real.iSup_nonneg fun _ => apply_nonneg w _
/-- 由iSup_nonneg推出finiteNorm非负。 -/
theorem finiteNormNonneg (v : FinitePlace K) {n : ℕ} (x : Fin n → K) : 0 ≤ finiteNorm v x :=
  Real.iSup_nonneg fun _ => apply_nonneg v _
/-- 化简后证明infiniteNorm的上界。 -/
theorem infiniteNormCons_4 (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) :
    infiniteNorm w x ≤ infiniteNorm w (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := succBound_2 (fun j => w ((Fin.cons 1 x : Fin (n + 1) → K) j))
    (fun _ => apply_nonneg w _)
  unfold infiniteNorm
  simpa only [Fin.cons_succ] using h
/-- 化简后证明finiteNorm的上界。 -/
theorem finiteNormCons_3 (v : FinitePlace K) {n : ℕ} (x : Fin n → K) :
    finiteNorm v x ≤ finiteNorm v (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := succBound_2 (fun j => v ((Fin.cons 1 x : Fin (n + 1) → K) j))
    (fun _ => apply_nonneg v _)
  unfold finiteNorm
  simpa only [Fin.cons_succ] using h
/-- 化简后证明和式至少为一。 -/
private theorem infiniteNormConsLocal (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) :
    1 ≤ infiniteNorm w (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := le_ciSup (Finite.bddAbove_range (fun j => w ((Fin.cons 1 x : Fin (n + 1) → K) j))) 0
  unfold infiniteNorm
  simpa only [Fin.cons_zero, map_one] using h
/-- 化简后证明和式至少为一。 -/
private theorem finiteNormConsLocal (v : FinitePlace K) {n : ℕ} (x : Fin n → K) :
    1 ≤ finiteNorm v (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := le_ciSup (Finite.bddAbove_range (fun j => v ((Fin.cons 1 x : Fin (n + 1) → K) j))) 0
  unfold finiteNorm
  simpa only [Fin.cons_zero, map_one] using h
/-- 用反证法证明FinitePlace。 -/
theorem finitePlaceFiniteNorm {n : ℕ} (x : Fin n → K) :
    (fun v : FinitePlace K => finiteNorm v (Fin.cons 1 x : Fin (n + 1) → K)).HasFiniteMulSupport := by
  have hfin : (⋃ i : Fin n, {v : FinitePlace K | x i ≠ 0 ∧ v (x i) ≠ 1}).Finite := by
    refine Set.finite_iUnion fun i => ?_
    by_cases hi : x i = 0
    · simp [hi]
    · exact (FinitePlace.hasFiniteMulSupport hi).subset fun v hvAux => hvAux.2
  refine hfin.subset fun v hvAux => ?_
  by_contra hno
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and, not_not] at hno
  apply hvAux
  refine le_antisymm ?_ (finiteNormConsLocal v x)
  unfold finiteNorm
  refine Real.iSup_le (fun j => ?_) zero_le_one
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · simp only [Fin.cons_zero, map_one, le_refl]
  · rw [Fin.cons_succ]
    by_cases hi : x i = 0
    · simp [hi]
    · exact (hno i hi).le
/-- 分情形证明乘积的上界。 -/
theorem finitePlaceFiniteNorm_2 {n : ℕ} (x : Fin n → K) :
    ∏ᶠ v : FinitePlace K, finiteNorm v x ≤ ∏ᶠ v : FinitePlace K, finiteNorm v (Fin.cons 1 x : Fin (n + 1) → K) := by
  by_cases hf : (fun v : FinitePlace K => finiteNorm v x).HasFiniteMulSupport
  · exact finprod_le_finprod₀ hf (fun v => finiteNormNonneg v x) (finitePlaceFiniteNorm x)
      fun v => finiteNormCons_3 v x
  · rw [finprod_of_not_hasFiniteMulSupport hf]
    exact one_le_finprod fun v => finiteNormConsLocal v x
/-- 由mul_nonneg推出relativeLogHeight非负。 -/
theorem relativeLogHeightNonneg {n : ℕ} (x : Fin n → K) : 0 ≤ relativeLogHeight x :=
  mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (infiniteNormNonneg w x) _)
    (finprod_nonneg fun v => finiteNormNonneg v x)
/-- 由one_le_prod₀推出和式至少为一。 -/
private theorem relativeLogHeightConsLocal {n : ℕ} (x : Fin n → K) : 1 ≤ relativeLogHeight (Fin.cons 1 x : Fin (n + 1) → K) :=
  one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (infiniteNormConsLocal w x))
    (one_le_finprod fun v => finiteNormConsLocal v x)
/-- 由mul_le_mul推出relativeLogHeight的上界。 -/
theorem relativeLogHeightCons_3 {n : ℕ} (x : Fin n → K) : relativeLogHeight x ≤ relativeLogHeight (Fin.cons 1 x : Fin (n + 1) → K) :=
  mul_le_mul
    (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infiniteNormNonneg w x) _)
      fun w _ => pow_le_pow_left₀ (infiniteNormNonneg w x) (infiniteNormCons_4 w x) _)
    (finitePlaceFiniteNorm_2 x) (finprod_nonneg fun v => finiteNormNonneg v x)
    (Finset.prod_nonneg fun w _ => pow_nonneg (infiniteNormNonneg w _) _)
/-- 由div_nonneg推出formHeight非负。 -/
private theorem formHeightNonnegLocal {n : ℕ} (l : Fin n → K) : 0 ≤ formHeight l :=
  div_nonneg (Real.log_nonneg (relativeLogHeightConsLocal l)) (Nat.cast_nonneg _)
/-- 改写后证明affHt的上界。 -/
theorem affineHeightLeFormHeight {n : ℕ} (l : Fin n → K) : affHt l ≤ formHeight l := by
  unfold formHeight affHt
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rcases (relativeLogHeightNonneg l).eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg (relativeLogHeightConsLocal l)
  · exact Real.log_le_log h (relativeLogHeightCons_3 l)
/-- 改写后证明该结论。 -/
theorem iSupNonnegUnfold : NumFieldFinitePlaceCond_8 := by
  intro K _ _ n R L T
  refine ⟨Real.iSup_nonneg fun r => formHeightNonnegLocal (L r), ?_, ?_,
    fun r => (affineHeightLeFormHeight (L r)).trans (by
      unfold listHeight
      exact le_ciSup (Finite.bddAbove_range fun r => formHeight (L r)) r)⟩
  · refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  · refine Real.log_nonneg (Finset.one_le_prod₀ fun v _ => ?_)
    exact Nat.one_le_cast.mpr
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot))
end Arithmetic.Roth.Subspace
end
end

/- P.M44363 -/
/- 研究数域上的高度与对数根基之间的关系。 -/
section
namespace Arithmetic.E
open modularCard
/-- 取auxiliaryConstant为2 ^ 2 ^ (100000 * m + 100000)。 -/
def auxiliaryConstant (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)
/-- 由constantSizeC构造constantC。 -/
def constantC (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (ConstTuple.constantSizeC k) + 1) * ConstTuple.constantSizeC k
/-- 由constantH构造derivativeConstant。 -/
def derivativeConstant (D P : ℕ → ℕ) : ℕ → ℕ := constantH (constantC (constantM D P))
end Arithmetic.E
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits MvPolynomial modularCard
open APF.PPM (sm6 UFRep)
/-- 要求所需的q存在。 -/
def PrimeZMODCondCond (T : FinRules) (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ M : ℤ, M ≠ 0 → intHt M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmRules T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      ∀ y', (∀ v, ZMODH q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → T.RulesSumCond_2 p N y' fun v l => intHt (y v l) / J
/-- 要求PrimeZMODCondCond。 -/
def ArithCond_649 (F : ℕ → ℕ) : Prop := ∀ T : FinRules, T.ArBd → (∀ l, T.τ l ≤ 1) → PrimeZMODCondCond T (F T.k) (F T.k)
/-- 要求所需的q存在。 -/
def PrimeNeZeroCond_75 (T : FinRules) (s : UFRep) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → intHt M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmRules T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : ResGeo.ResGG p) (ζ : BotCases W T.n) (σ : ℝ)
      (E : G.mat2 T.dep → ResGeo.MSS → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ PPM.ValMvP ζ (σ ^ 2) ∧
      ResGeo.LocU (fun ω α => E α ω) ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
      ∀ y', (∀ v, ZMODH q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
        RulesSumCond T (fun x x' => RLat.rel (G.sub4 s ζ E σ y' x) (G.sub4 s ζ E σ y' x')) (fun v l => intHt (y v l) / J) (1 / m)
/-- 要求PrimeNeZeroCond_75。 -/
def ConstantMCond (F : ℕ → ℕ) : Prop := ∀ (T : FinRules) (s : UFRep) (m : ℕ), T.ArBd →
  (∀ l, T.τ l ≤ 1) → T.k ≤ m →
  s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N → ∀ J : ℝ, F m ≤ J → PrimeNeZeroCond_75 T s m (F m) J
/-- 要求ArithCond_649。 -/
def ConstantMCondConstantMCond : Prop := ∀ D P : ℕ → ℕ, DepCardCond_2 D → ConstantMCond P → ArithCond_649 (constantM D P)
/-- 要求PairwiseIsCoprime。 -/
def CardComputableCond (F : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → PairwiseIsCoprime ι κ φ n s k (F k) (F k)
/-- 要求所需的F存在。 -/
def ComputableConstantCCond : Prop := ∃ F : ℕ → ℕ, Computable F ∧ CardCond_5 F
/-- 要求CardComputableCond。 -/
def ConstantCConstantHCond : Prop := ∀ F : ℕ → ℕ, ArithCond_649 F → CardComputableCond (constantC F)
/-- 要求CardCond_5。 -/
def ConstStmt : Prop := ∀ F : ℕ → ℕ, CardComputableCond F → CardCond_5 (constantH F)
/-- 要求NaturalInequalityAt。 -/
def NaturalInequalityAtOfLogRadicalBound : Prop := ∀ n A : ℕ, AbcStatement.RelativeAt 1 (1 / (n + 1)) A → AbcStatement.NaturalInequalityAt (1 / (n + 1)) (3 ^ A : ℕ)
/-- 由h₃推出CardCond_5。 -/
theorem derivativeConstantAux {D P : ℕ → ℕ} (hD : DepCardCond_2 D) (hP : ConstantMCond P) (h₁ : ConstantMCondConstantMCond) (h₂ : ConstantCConstantHCond) (h₃ : ConstStmt) :
    CardCond_5 (derivativeConstant D P) := h₃ _ (h₂ _ (h₁ D P hD hP))
/-- 要求该结论。 -/
def BlockSizeComputableCond : Prop := ∀ (blockSize : ℕ → ℕ) (cF : ℕ → ℕ → ℕ), Computable blockSize → Computable₂ cF → BlockSizeCardCond blockSize → NumFieldLmulCharpolyCond cF →
  CardPrimeCond → MaxCandidateOrderCond → ComputableCond_25 → ComputableConstantCCond → AbcStatement.ComputableRelativeAbc
/-- 要求ComputableNaturalAbc。 -/
def AbcStatementComputableRelativeAbc : Prop := AbcStatement.ComputableRelativeAbc → AbcStatement.ComputableNaturalAbc
/-- 要求Computable等条件同时成立。 -/
def ComputableAuxConstantCond : Prop := Computable auxiliaryConstant ∧ ∀ D P : ℕ → ℕ, Computable D → Computable P → Computable (derivativeConstant D P)
/-- 由hA推出该结论。 -/
theorem abcStatementComputableRelativeAbc (h : AbcStatement.ComputableRelativeAbc) : AbcStatement.ComputableRelativeAbcFixedExponent :=
  let ⟨A, hA, h⟩ := h
  ⟨_, fun d => A d 0, hA.comp Computable.id (Computable.const 0), fun d => h d 0⟩
end Arithmetic.E
end
end

/- P.M70548 -/
/- 在维特坐标中验证消失条件与加权次数界。 -/
section
namespace Arithmetic.E
open modularCard
/-- 由derivativeConstant构造constZeroA。 -/
def constZeroA : ℕ → ℕ := derivativeConstant ConstantFamily.comparisonConstantDiagonal auxiliaryConstant
/-- 由matrixBlockSize构造A0A。 -/
def A0A : ℕ → ℕ → ℕ := matrixBlockSize constZeroA blockSize F.arithmeticAux_18 MonicCond.submodAux_50 MonicCond.inlAux_6 MonicCond.inlAux_18
/-- 取smMat5为arithmeticAux_246 A0A。 -/
def smMat5 : ℕ → ℕ := arithmeticAux_246 A0A
/-- 要求MvPMonic。 -/
def MonicCondSubmodCond : Prop := MvPMonic MonicCond.submodAux_50 MonicCond.inlAux_6 MonicCond.inlAux_18
section
variable (hD : DepCardCond_2 ConstantFamily.comparisonConstantDiagonal) (hP : ConstantMCond auxiliaryConstant) (h₁ : ConstantMCondConstantMCond) (h₂ : ConstantCConstantHCond) (h₃ : ConstStmt) (hO : BlockSizeCardCond blockSize)
  (hF : NumFieldLmulCharpolyCond F.arithmeticAux_18) (hA : CardPrimeCond) (hc : MonicCondSubmodCond)
include hD hP h₁ h₂ h₃ hO hF hA hc
/-- 由hD推出RelativeAt。 -/
theorem abcStatementRelativeInequalityAt_7 (d n : ℕ) : AbcStatement.RelativeAt d (1 / (n + 1)) (A0A d n) :=
  abcStatementRelativeInequalityAt_3 (derivativeConstantAux hD hP h₁ h₂ h₃) hO hF hA hc d n
/-- 由hN推出NaturalInequalityAt。 -/
theorem abcStatementNaturalInequalityAt_7 (hN : NaturalInequalityAtOfLogRadicalBound) (n : ℕ) : AbcStatement.NaturalInequalityAt (1 / (n + 1)) (smMat5 n) :=
  hN n _ (abcStatementRelativeInequalityAt_7 hD hP h₁ h₂ h₃ hO hF hA hc 1 n)
/-- 由isAdicIdeal2推出两项条件等条件同时成立。 -/
theorem abcStatementComputableRelativeAbc_5 (continuousGtFderiv : Computable ConstantFamily.comparisonConstantDiagonal) (cBImpl : ComputableAuxConstantCond) (isAdicCompleteSpan : Computable blockSize) (cF : Computable₂ F.arithmeticAux_18)
    (cm : Computable MonicCond.inlAux_6) (mat23 : Computable MonicCond.inlAux_18) (hN : NaturalInequalityAtOfLogRadicalBound) : AbcStatement.ComputableRelativeAbc ∧ AbcStatement.ComputableNaturalAbc :=
  have isAdicIdeal2 : Computable₂ A0A := computableBlockSize_2 _ (cBImpl.2 _ _ continuousGtFderiv cBImpl.1) isAdicCompleteSpan cF cm mat23
  ⟨⟨A0A, isAdicIdeal2, abcStatementRelativeInequalityAt_7 hD hP h₁ h₂ h₃ hO hF hA hc⟩, smMat5, computableAux_25 isAdicIdeal2, abcStatementNaturalInequalityAt_7 hD hP h₁ h₂ h₃ hO hF hA hc hN⟩
end
end Arithmetic.E
end

/- P.M26213 -/
/- 比较迭代常数与显式幂塔。 -/
section
namespace Arithmetic.E
open modularCard AbcStatement
namespace LamStmt
variable {h y c c' a b : ℕ}
/-- 由two_pos推出BelowA。 -/
theorem BelowA.exp (ha : BelowA h y c a) : BelowA (h + 1) y c (2 ^ a) := Nat.pow_le_pow_right two_pos ha
/-- 由ha.exp.lam2推出BelowA。 -/
theorem BelowA.up (ha : BelowA h y c a) : BelowA (h + 1) y c a := ha.exp.lam2 Nat.lt_two_pow_self.le
/-- 由BelowA.mul推出BelowA。 -/
theorem BelowA.belowMax (ha : BelowA (h + 1) y c a) (hb : BelowA h y c' b) : BelowA (h + 1) y (max c c' + 2) (a ^ b) :=
  (BelowA.mul (a := 2 ^ 2 ^ tower h (y + c)) le_rfl hb).exp.lam2
    ((Nat.pow_le_pow_left ha b).trans (pow_mul 2 _ b).ge)
/-- 由rwa推出BelowA。 -/
theorem BelowA.belowAux_5 (ha : BelowA h (y + c) c' a) : BelowA h y (c + c') a := by
  rwa [BelowA, ← add_assoc]
variable (hy : 20 ≤ y) {k : ℕ} (hk : BelowA h y 0 k)
include hy hk
/-- 由belowBelow推出BelowA。 -/
theorem belowBlockSize : BelowA h y 30 (blockSize k) := by
  have n := @belowBelow h y hy
  have k1A := hk.add (n 1)
  have k2A := hk.add (n 2)
  exact (((n 32).mul (k1A.pow 2)).mul (((((n 128).mul (k2A.pow 2)).mul (k2A.pow 5)).add ((n 16).mul (k2A.pow 5))).add
    ((n 16).mul (k1A.pow 3)))).mono (by decide)
/-- 由n₀推出BelowA。 -/
theorem belowConstantFamily_2 : BelowA (h + 1) y 80 (ConstantFamily.comparisonConstantDiagonal k) := by
  have n₀ := @belowBelow h y hy
  have n := @belowBelow (h + 1) y hy
  have b₀ := hk.pow 2
  have b := b₀.up
  have k' := hk.up
  have E := ((((n 100).mul (b.add (n 1))).mul k').mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul
    (((n 2).mul b).belowMax b₀)).mul k').add (n 1)))).mono (c' := 20) (by decide)
  have A := (((n 4).mul k').mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := ((((n 3).belowMax ((n₀ 25).add b₀)).mul (E.belowMax (b₀.add (n₀ 2)))).belowMax ((n₀ 8).mul (hk.pow 2))).mono
    (c' := 30) (by decide)
  have Y := ((((((n 7).mul k').mul H).mul b).mul (E.pow 3)).mul (A.pow 2)).mono (c' := 50) (by decide)
  exact (((((((n 100).mul b).mul k').mul (E.pow 3)).mul A).mul (Y.belowMax ((n₀ 2).mul b₀))).add (n 100)).mono (by decide)
/-- 由belowBelow推出BelowA。 -/
theorem belowConstantM : BelowA (h + 3) y 100 (constantM ConstantFamily.comparisonConstantDiagonal auxiliaryConstant k) := by
  have n := @belowBelow (h + 1) y hy
  have D := (belowConstantFamily_2 (le_add_right hy) ((belowBelow hy 20).mul (hk.pow 4)).isTranscendenceBasisA).belowAux_5
  exact (((n 100000).mul (((n 2).mul hk.up).mul D)).add (n 100000)).exp.exp.mono (by decide)
/-- 由belowBelow推出BelowA。 -/
theorem belowConstantZero : BelowA (h + 6) y 130 (constZeroA k) := by
  have n := @belowBelow (h + 6) y hy
  have S : BelowA (h + 3) y 12 (ConstTuple.constantSizeC (1000 * k ^ 8)) :=
    (((belowBelow hy 1000).mul (hk.pow 8)).add (belowBelow hy 4)).exp.exp.exp.mono (by decide)
  have M := (belowConstantM (le_add_right hy) S.isTranscendenceBasisA).belowAux_5
  exact ((((n (10 ^ 4)).mul (hk.up.up.up.up.up.up.pow 8)).mul
    (((M.add (n 1)).mul S.up.up.up).add (n 1))).pow 2).mono (by decide)
omit hy hk
/-- 用归纳法证明和式的上界。 -/
theorem monicCondLePow (S N : ℕ) : MonicCond.inlAux_14 S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S with
  | zero => simp [MonicCond.inlAux_14]
  | succ S ih =>
    rw [MonicCond.inlAux_14, Function.iterate_succ_apply', pow_succ 2, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    rw [MonicCond.inlA2, MonicCond.inlAux_14]
    nlinarith
/-- 由整数约束推出BelowA。 -/
theorem belowLamEq (d t : ℕ) : BelowA 7 (lamE MonicCond.submodAux_50 d t) 300 (A0A d t) := by
  have e : lamE MonicCond.submodAux_50 d t = 100 * lamEqMatrix d t := by rw [lamE, lamEqMatrix, MonicCond.submodEq_49]; ring
  have h1 := unfoldLe d t
  have h2 := mulBoundAux_88 d t
  rw [A0A, matrixBlockSize, lamEqBlockSize, matrixAux_63]
  generalize lamE MonicCond.submodAux_50 d t = l at e ⊢
  generalize lamEqMatrix d t = r at e h1 h2 ⊢
  have hy : 20 ≤ l := by omega
  have n₀ := @belowBelow 0 l hy
  have n := @belowBelow 1 l hy
  have L : BelowA 0 l 0 l := belowAux Nat.lt_two_pow_self.le
  have R : BelowA 0 l 0 r := L.lam2 (by omega)
  have D : BelowA 0 l 0 d := L.lam2 (by omega)
  have m0 : 2 * MonicCond.inlAux_6 l ≤ 2 ^ (l + 8) := by
    have : 4 ^ ((l + 6 + 1) / 2) ≤ 2 ^ (l + 7) := by
      rw [show 4 = 2 ^ 2 from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [MonicCond.inlAux_6, MonicCond.mBImpl, MonicCond.boundedDegreeMvPoly_6, pow_succ]
    omega
  have M : BelowA 0 l 8 (MonicCond.inlAux_6 l) := belowAux (by omega)
  have T := (n₀ 8).mul ((M.add (n₀ 1)).pow 2)
  have S : BelowA 0 l 8 (2 ^ (2 * MonicCond.inlAux_6 l)) := Nat.pow_le_pow_right two_pos m0
  have κ : BelowA 1 l 30 (MonicCond.inlAux_18 l + 1) :=
    (((((n₀ 2).mul (T.mul (L.add (n₀ (MonicCond.isAdicIdeal2 + 2) (by decide))))).add (n₀ 1)).up.belowMax S).lam2 (monicCondLePow _ _)).mono
      (by decide)
  have K : BelowA 1 l 40 (powEqMul d r MonicCond.submodAux_50 l (MonicCond.inlAux_6 l) (MonicCond.inlAux_18 l)) :=
    ((((n 100).mul D.up).mul (R.up.pow 4)).mul ((T.mul ((L.add (n₀ MonicCond.submodAux_50 (by decide))).add (n₀ 1))).up.add
      ((((n 8).mul D.up).belowMax (D.add (n₀ 1))).mul κ))).mono (by decide)
  have O := (belowBlockSize (le_add_right hy) K.isTranscendenceBasisA).belowAux_5
  have B := (belowConstantZero (le_add_right hy) O.isTranscendenceBasisA).belowAux_5
  have C : BelowA 0 l 20 (r * F.arithmeticAux_18 d r) :=
    (R.mul ((n₀ 100).mul (((n₀ 100).mul ((D.add (n₀ 1)).pow 3)).add ((D.add (n₀ 1)).mul (R.pow 4))))).mono (by decide)
  have one := @belowBelow 7 l hy 1
  exact (((C.up.up.up.up.up.up.up.add B).add ((B.add one).mul O.up.up.up.up.up.up)).add one).mono (by decide)
/-- 由整数约束推出和式的上界。 -/
theorem lamEqLePow_2 (d t : ℕ) : lamE MonicCond.submodAux_50 d t + 302 ≤ 2 ^ (d + 14) * (t + 2) := by
  have h : 0 < 2 ^ d * (t + 2) := by positivity
  have e : lamE MonicCond.submodAux_50 d t = 8800 * (2 ^ d * (t + 2)) := by rw [lamE, MonicCond.submodEq_49]; ring
  have e' : 2 ^ (d + 14) * (t + 2) = 16384 * (2 ^ d * (t + 2)) := by ring
  omega
end LamStmt
open LamStmt
/-- 由belowLamEq推出A0A的上界。 -/
theorem towerBoundAux_4 (d n : ℕ) : A0A d n ≤ tower 9 (2 ^ (d + 14) * (n + 2)) :=
  le_trans (belowLamEq d n) (monotoneTower 9 ((Nat.add_le_add_left (by decide) _).trans (lamEqLePow_2 d n)))
/-- 由整数约束推出smMat5的上界。 -/
theorem towerBoundAux_22 (n : ℕ) : smMat5 n ≤ tower 10 (2 ^ 15 * (n + 2)) := by
  have h3 : BelowA 8 (lamE MonicCond.submodAux_50 1 n) 2 3 := belowAux (by rw [pow_add]; have := Nat.two_pow_pos (lamE MonicCond.submodAux_50 1 n); omega)
  exact le_trans ((h3.belowMax (belowLamEq 1 n)).mono (c' := 302) (by decide)) (monotoneTower 10 (lamEqLePow_2 1 n))
/-- 由hF推出该结论。 -/
theorem relativeAbcWithCoarseTower (h : ∀ d n : ℕ, RelativeAt d (1 / (n + 1)) (A0A d n)) : RelativeAbcWithCoarseTower := fun d n F _ _ hF x h0 h1 =>
  (h d n F hF x h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (towerBoundAux_4 d n)) (zero_le_one.trans (oneBound_5 F))))
/-- 由ha推出该结论。 -/
theorem naturalAbcWithCoarseTower (h : ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (smMat5 n)) : NaturalAbcWithCoarseTower := fun n a b c ha hb hab e =>
  (h n a b c ha hb hab e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (towerBoundAux_22 n)) (by positivity))
end Arithmetic.E
end

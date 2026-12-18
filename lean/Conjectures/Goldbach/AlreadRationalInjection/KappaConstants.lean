import Conjectures.Goldbach.AlreadRationalInjection.FormHeights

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
逐层估计辅助常数，累积各步骤的幂塔开销。
-/

/- P.M51821 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {F : Type} [Field F] [NumberField F]
/-- 用上确界定义maxHouse。 -/
def maxHouse {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  max 1 (⨆ f : Fin q, ⨆ i : Fin N, ⨆ j : Fin N, house ((B f i j : 𝓞 F) : F))
/-- 以求和定义arithmeticRoth_3。 -/
def arithmeticRoth_3 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) (i : Fin N) (x : Fin N → F) : F :=
  ∑ j : Fin N, ((B f i j : 𝓞 F) : F) * x j
/-- 取对数定义logDiscr_6。 -/
def logDiscr_6 {q N : ℕ} (T : Finset (FinitePlace F)) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  1 + Real.log |(discr F : ℝ)| + Real.log (idealAbsNorm T) + Real.log (maxHouse B)
/-- 要求affHt的上界。 -/
def NumFieldFinrankCond_19 (IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (infinitePlaceAux_42 : InfinitePlace F → Fin q) (submoduleZMod_2 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) →
    (∀ w i b, w (arithmeticRoth_3 B (infinitePlaceAux_42 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (arithmeticRoth_3 B (submoduleZMod_2 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J -
        ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (IsUnitSubmonoidCond N q d t u : ℝ) * logDiscr_6 T B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affHt ξ ≤ J / ((u : ℝ) + 1)
/-- 取对数定义logDiscr_18。 -/
def logDiscr_18 {N : ℕ} (B : Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  1 + Real.log |(discr F : ℝ)| + Real.log (maxHouse fun _ : Fin 1 => B)
/-- 要求所需的ξ存在。 -/
def NumFieldFinrankCond_239 (naturalAux_88 : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N D t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = D → ∀ (σ : F →+* ℂ)
    (B : Matrix (Fin N) (Fin N) (𝓞 F)), B.det ≠ 0 →
  ∀ (y : Fin (N - 1) → Fin N → ℤ), LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
  ∀ (c : Fin N → ℝ) (J : ℝ), (∀ i, c i ≤ 1) → ∑ i, c i ≤ -(1 / ((t : ℝ) + 1)) →
    (∀ i b, ‖σ (arithmeticRoth_3 (fun _ : Fin 1 => B) 0 i fun j => (y b j : F))‖ ≤ Real.exp (c i * J)) →
    (naturalAux_88 N D t u : ℝ) * logDiscr_18 B ≤ J →
    ∃ ξ : Fin N → ℤ, ξ ≠ 0 ∧ (∀ b, ξ ⬝ᵥ y b = 0) ∧ Real.log (arithmeticRoth_4 ξ) ≤ J / ((u : ℝ) + 1)
end Arithmetic.Roth.Subspace
end
end

/- P.M50334 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {F : Type} [Field F] [NumberField F]
/-- 取对数定义logDiscr_3。 -/
def logDiscr_3 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  1 + Real.log |(discr F : ℝ)| + Real.log (maxHouse B)
/-- 以求和定义logIdeal_3。 -/
def logIdeal_3 {N : ℕ} (T : Finset (FinitePlace F)) (a : FinitePlace F → Fin N → ℕ) : ℝ :=
  ∑ v ∈ T, (((∑ i, a v i) - 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
/-- 以求和定义logIdeal_7。 -/
def logIdeal_7 {N : ℕ} (T : Finset (FinitePlace F)) (a : FinitePlace F → Fin N → ℕ) : ℝ :=
  ∑ v ∈ T, ((∑ i, a v i : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
/-- 要求affHt的上界。 -/
def NumFieldFinrankCond_25 (IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (infinitePlaceAux_42 : InfinitePlace F → Fin q) (submoduleZMod_2 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) →
    (∀ w i b, w (arithmeticRoth_3 B (infinitePlaceAux_42 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (arithmeticRoth_3 B (submoduleZMod_2 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - logIdeal_3 T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (IsUnitSubmonoidCond N q d t u : ℝ) * logDiscr_3 B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affHt ξ ≤ J / ((u : ℝ) + 1)
/-- 要求affHt的上界。 -/
def NumFieldFinrankCond_148 (IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (infinitePlaceAux_42 : InfinitePlace F → Fin q) (submoduleZMod_2 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ f i, ∃ b, arithmeticRoth_3 B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    logIdeal_7 T a ≤ 6 * (d : ℝ) * N * J →
    (∀ w i b, w (arithmeticRoth_3 B (infinitePlaceAux_42 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (arithmeticRoth_3 B (submoduleZMod_2 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - logIdeal_3 T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (IsUnitSubmonoidCond N q d t u : ℝ) * logDiscr_3 B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affHt ξ ≤ J / ((u : ℝ) + 1)
/-- 用幂运算定义kappa30。 -/
def kappa30 (IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  IsUnitSubmonoidCond N q d t u + (u + 1) + 6 * d ^ 2 * N ^ 2
/-- 要求kappa30。 -/
def ArithRothCond_13 : Prop := ∀ IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, NumFieldFinrankCond_148 IsUnitSubmonoidCond → NumFieldFinrankCond_25 (kappa30 IsUnitSubmonoidCond)
/-- 按条件分段定义univSup_6。 -/
def univSup_6 {N : ℕ} (r : ℕ) (a : Fin N → ℕ) : ℕ :=
  if Finset.univ.sup a ≤ r ^ 2 then 1 else Finset.univ.sup a / r
/-- 由比值定义univSup_8。 -/
def univSup_8 {N : ℕ} (r : ℕ) (a : Fin N → ℕ) (i : Fin N) : ℕ := a i / univSup_6 r a
/-- 要求univSup_8等条件同时成立。 -/
def UnivSupCond_4 : Prop :=
  ∀ (N r : ℕ) (a : Fin N → ℕ), 2 ≤ r →
    (∀ i, univSup_8 r a i ≤ r ^ 2) ∧
    ((∑ i, a i : ℕ) : ℝ) - 1 - ((N : ℝ) + 1) * (∑ i, a i : ℕ) / r ≤
      (univSup_6 r a : ℝ) * (((∑ i, univSup_8 r a i : ℕ) : ℝ) - 1) ∧
    1 ≤ univSup_6 r a ∧ (1 ≤ ∑ i, a i → univSup_6 r a ≤ ∑ i, a i)
/-- 由IsUnitSubmonoidCond构造arithmeticRoth_26。 -/
def arithmeticRoth_26 (IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  IsUnitSubmonoidCond N q d (2 * t + 1) u + 2 * (t + 1)
/-- 要求arithmeticRoth_26。 -/
def ArithRothCond_22 : Prop := ∀ IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, NumFieldFinrankCond_25 IsUnitSubmonoidCond → NumFieldFinrankCond_19 (arithmeticRoth_26 IsUnitSubmonoidCond)
/-- 要求和式的上界。 -/
def ArithRothCond_14 : Prop :=
  ∀ (N d r : ℕ) (l s₃ Δ J : ℝ) (ι : Type) [Fintype ι] (a : ι → Fin N → ℕ) (rank : ι → ℝ), 2 ≤ r →
    0 ≤ l → 0 ≤ s₃ → 0 < Δ → 0 ≤ J → (∀ P, 0 ≤ rank P) → 24 * (N : ℝ) * (N + 1) ≤ Δ * r →
    ∑ P, ((∑ i, a P i : ℕ) : ℝ) * rank P ≤ 6 * (d : ℝ) * N * J →
    l * ∑ P, (((∑ i, a P i : ℕ) : ℝ) - 1) * rank P - l * d * Δ * J / 4 - 6 * (d : ℝ) * N * s₃ * J ≤
      ∑ P, max 0 (l * (((∑ i, univSup_8 r (a P) i : ℕ) : ℝ) - 1) - s₃) * (univSup_6 r (a P) : ℝ) * rank P
end Arithmetic.Roth.Subspace
end
end

/- P.M49942 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
namespace Arithmetic.Roth.Subspace
/-- 由多项式不等式推出univSup_6至少为一。 -/
theorem oneBound_230 {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) : 1 ≤ univSup_6 r a := by
  unfold univSup_6
  split_ifs with h
  · exact le_rfl
  · rw [not_le] at h
    exact Nat.div_pos (by nlinarith) (by omega)
/-- 逐步推得乘积的上界。 -/
theorem mulLeUniv {N : ℕ} (r : ℕ) (a : Fin N → ℕ) :
    (univSup_6 r a - 1) * r ≤ Finset.univ.sup a := by
  unfold univSup_6
  split_ifs with h
  · simp
  · calc (Finset.univ.sup a / r - 1) * r ≤ Finset.univ.sup a / r * r :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ Finset.univ.sup a := Nat.div_mul_le_self _ _
/-- 由Finset.sup_le推出Finset.univ.sup的上界。 -/
theorem univLeSum {N : ℕ} (a : Fin N → ℕ) : Finset.univ.sup a ≤ ∑ i, a i :=
  Finset.sup_le fun i _ => Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
/-- 由多项式不等式推出univSup_8的上界。 -/
theorem powBoundAux_780 {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) (i : Fin N) :
    univSup_8 r a i ≤ r ^ 2 := by
  have hai : a i ≤ Finset.univ.sup a := Finset.le_sup (Finset.mem_univ i)
  unfold univSup_8 univSup_6
  split_ifs with h
  · simpa using hai.trans h
  · rw [not_le] at h
    set M := Finset.univ.sup a
    have hr0 : 0 < r := by omega
    have hk : 1 ≤ M / r := Nat.div_pos (by nlinarith) hr0
    have hlt : M < M / r * r + r := Nat.lt_div_mul_add hr0
    have hM : M ≤ M / r * r ^ 2 := by nlinarith
    calc a i / (M / r) ≤ M / (M / r) := Nat.div_le_div_right hai
      _ ≤ r ^ 2 := Nat.div_le_of_le_mul (by linarith)
/-- 由整数约束推出和式的上界。 -/
theorem addBound_394 {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) (i : Fin N) :
    a i + 1 ≤ univSup_6 r a * univSup_8 r a i + univSup_6 r a := by
  have hk := oneBound_230 hr a
  have h1 := Nat.div_add_mod (a i) (univSup_6 r a)
  have h2 := Nat.mod_lt (a i) (show 0 < univSup_6 r a by omega)
  unfold univSup_8
  omega
/-- 由多项式不等式推出UnivSupCond_4。 -/
theorem oneBoundSumLeSum : UnivSupCond_4 := by
  intro N r a hr
  have hk := oneBound_230 hr a
  have hsum : (∑ i, a i) + N ≤ univSup_6 r a * (∑ i, univSup_8 r a i) + N * univSup_6 r a := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => addBound_394 hr a i
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using this
  have hMulNonneg : (univSup_6 r a - 1) * r ≤ ∑ i, a i :=
    (mulLeUniv r a).trans (univLeSum a)
  refine ⟨powBoundAux_780 hr a, ?_, hk, fun h1 => ?_⟩
  · set A := ∑ i, a i
    set E := ∑ i, univSup_8 r a i
    set k := univSup_6 r a
    have hMulEqBy_25 : ((k : ℝ) - 1) * r ≤ A := by
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [Nat.cast_sub hk]; ring
      rw [← this]; exact_mod_cast hMulNonneg
    have hsum' : (A : ℝ) + N ≤ k * E + N * k := by exact_mod_cast hsum
    have hCompletionEqEqUnfold : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hdivAux : (k : ℝ) - 1 ≤ A / r := by rw [le_div_iff₀ hCompletionEqEqUnfold]; exact hMulEqBy_25
    have hN : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    have := mul_le_mul_of_nonneg_left hdivAux hN
    rw [mul_div_assoc]
    nlinarith
  · unfold univSup_6
    split_ifs with h
    · exact h1
    · exact (Nat.div_le_self _ _).trans (univLeSum a)
end Arithmetic.Roth.Subspace
end

/- P.M66417 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K]
/-- 由整数约束推出属于Real.log。 -/
theorem logLeLogIdeal {N : ℕ} (T : Finset (FinitePlace K))
    (a : FinitePlace K → Fin N → ℕ) :
    ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      logIdeal_3 T a + Real.log (idealAbsNorm T) := by
  have hNeA : ∀ v : FinitePlace K, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≠ 0 := fun v => by
    have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.maximalIdeal.ne_bot
    exact_mod_cast this
  unfold logIdeal_3 idealAbsNorm
  rw [Real.log_prod (s := T) (f := fun v => (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
    (fun v _ => hNeA v), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have hl : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    apply Real.log_nonneg
    have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by exact_mod_cast hNeA v
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have e : ((∑ i, a v i : ℕ) : ℝ) ≤ (((∑ i, a v i) - 1 : ℕ) : ℝ) + 1 := by
    have : ∑ i, a v i ≤ (∑ i, a v i) - 1 + 1 := by omega
    exact_mod_cast this
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  calc ((∑ i, a v i : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
      ≤ ((((∑ i, a v i) - 1 : ℕ) : ℝ) + 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
        mul_le_mul_of_nonneg_right e hl
    _ = _ := by ring
end Arithmetic.Roth.Subspace
end
end

/- P.M36436 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {F : Type} [Field F] [NumberField F]
/-- 逐步推得乘积的上界。 -/
theorem prodBound_11 {α : Type*} {f : α → ℝ} (hf : (Function.mulSupport f).Finite)
    (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) (a : α) : ∏ᶠ b, f b ≤ f a := by
  classical
  have hs : Function.mulSupport f ⊆ ↑(insert a hf.toFinset) := by
    intro b hb
    simp only [Finset.coe_insert, Set.Finite.coe_toFinset]
    exact Set.mem_insert_of_mem _ hb
  rw [finprod_eq_prod_of_mulSupport_subset f hs,
    ← Finset.mul_prod_erase _ f (Finset.mem_insert_self a _)]
  calc f a * ∏ b ∈ (insert a hf.toFinset).erase a, f b ≤ f a * 1 :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun b _ => h0 b) (fun b _ => h1 b)) (h0 a)
    _ = f a := mul_one _
/-- 分情形证明乘积至多为一。 -/
theorem prodLeOne {α : Type*} {f : α → ℝ} (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    ∏ᶠ b, f b ≤ 1 := by
  classical
  by_cases hf : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod_of_mulSupport_subset f (s := hf.toFinset) (by simp)]
    exact Finset.prod_le_one₀ (fun b _ => h0 b) (fun b _ => h1 b)
  · exact (finprod_of_infinite_mulSupport hf).le
/-- 由norm_le_one推出至多为一。 -/
theorem oneBound_43 (v : FinitePlace F) (x : 𝓞 F) : v (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F v.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound_11 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  exact norm_embedding_le_house x w.embedding
/-- 逐步推得乘积至少为一。 -/
theorem oneLeInfinitePlace_3 (x : 𝓞 F) (hx : x ≠ 0) :
    1 ≤ ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  have hx' : (x : F) ≠ 0 := by simpa using hx
  have hp := prod_abs_eq_one hx'
  have hle : ∏ᶠ v : FinitePlace F, v (x : F) ≤ 1 :=
    prodLeOne (fun _ => apply_nonneg _ _) (fun v => oneBound_43 v x)
  have h0 : 0 ≤ ∏ w : InfinitePlace F, w (x : F) ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (AbsoluteValue.nonneg w.1 _) _
  calc (1 : ℝ) = _ := hp.symm
    _ ≤ _ := mul_le_of_le_one_right h0 hle
/-- 逐步推得乘积至少为一。 -/
theorem oneLeInfinitePlace_4 (x : 𝓞 F) (hx : x ≠ 0) (v : FinitePlace F) :
    1 ≤ (∏ w : InfinitePlace F, w (x : F) ^ w.mult) * v (x : F) := by
  have hx' : (x : F) ≠ 0 := by simpa using hx
  have hp := prod_abs_eq_one hx'
  have hle : ∏ᶠ v' : FinitePlace F, v' (x : F) ≤ v (x : F) :=
    prodBound_11 (FinitePlace.hasFiniteMulSupport_int hx) (fun _ => apply_nonneg _ _)
      (fun v' => oneBound_43 v' x) v
  have h0 : 0 ≤ ∏ w : InfinitePlace F, w (x : F) ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (AbsoluteValue.nonneg w.1 _) _
  calc (1 : ℝ) = _ := hp.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hle h0
/-- 逐步推得幂至少为一。 -/
theorem oneLePow_7 (x : 𝓞 F) (hx : x ≠ 0) {d : ℕ} (hd : Module.finrank ℚ F = d) {R : ℝ}
    (hR : 1 ≤ R) (hxR : ∀ w : InfinitePlace F, w (x : F) ≤ R) (w : InfinitePlace F)
    (hw : w (x : F) ≤ 1) : 1 ≤ w (x : F) * R ^ d := by
  classical
  subst hd
  have h1 := oneLeInfinitePlace_3 x hx
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)] at h1
  have hrestA : ∏ u ∈ Finset.univ.erase w, u (x : F) ^ u.mult ≤ R ^ Module.finrank ℚ F := by
    calc ∏ u ∈ Finset.univ.erase w, u (x : F) ^ u.mult ≤ ∏ u ∈ Finset.univ.erase w, R ^ u.mult :=
          Finset.prod_le_prod₀ (fun u _ => pow_nonneg (AbsoluteValue.nonneg u.1 _) _)
            (fun u _ => pow_le_pow_left₀ (AbsoluteValue.nonneg u.1 _) (hxR u) _)
      _ = R ^ ∑ u ∈ Finset.univ.erase w, u.mult := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ R ^ ∑ u : InfinitePlace F, u.mult :=
          pow_le_pow_right₀ hR (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
      _ = R ^ Module.finrank ℚ F := by rw [InfinitePlace.sum_mult_eq]
  have hpowA : w (x : F) ^ w.mult ≤ w (x : F) :=
    pow_le_of_le_one (AbsoluteValue.nonneg w.1 _) hw InfinitePlace.mult_ne_zero
  calc (1 : ℝ) ≤ _ := h1
    _ ≤ w (x : F) * R ^ Module.finrank ℚ F :=
        mul_le_mul hpowA hrestA
          (Finset.prod_nonneg fun u _ => pow_nonneg (AbsoluteValue.nonneg u.1 _) _)
          (AbsoluteValue.nonneg w.1 _)
/-- 逐步推得幂至少为一。 -/
theorem oneLePow_8 (x : 𝓞 F) (hx : x ≠ 0) {d : ℕ} (hd : Module.finrank ℚ F = d)
    {R : ℝ} (hR : 0 ≤ R) (hxR : ∀ w : InfinitePlace F, w (x : F) ≤ R) (v : FinitePlace F) :
    1 ≤ R ^ d * v (x : F) := by
  subst hd
  have h1 := oneLeInfinitePlace_4 x hx v
  have hprodA : ∏ w : InfinitePlace F, w (x : F) ^ w.mult ≤ R ^ Module.finrank ℚ F := by
    calc ∏ w : InfinitePlace F, w (x : F) ^ w.mult ≤ ∏ w : InfinitePlace F, R ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (AbsoluteValue.nonneg w.1 _) _)
            (fun w _ => pow_le_pow_left₀ (AbsoluteValue.nonneg w.1 _) (hxR w) _)
      _ = R ^ Module.finrank ℚ F := by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  exact h1.trans (mul_le_mul_of_nonneg_right hprodA (apply_nonneg _ _))
/-- 由le_max_left推出maxHouse至少为一。 -/
theorem oneLeMaxHouse_2 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : 1 ≤ maxHouse B :=
  le_max_left _ _
/-- 由maxHouse推出共轭绝对值的上界。 -/
theorem houseLeMaxHouse {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i j : Fin N) : house ((B f i j : 𝓞 F) : F) ≤ maxHouse B := by
  unfold maxHouse
  refine le_max_of_le_right ?_
  refine le_ciSup_of_le (Set.finite_range _).bddAbove f ?_
  refine le_ciSup_of_le (Set.finite_range _).bddAbove i ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove j le_rfl
/-- 改写后证明所需的x存在。 -/
theorem existsRingOfIntegersCoeEqAlgebraMap {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (g : Fin q)
    (i : Fin N) (z : Fin N → 𝓞 F) : ∃ x : 𝓞 F, (x : F) = arithmeticRoth_3 B g i (fun j => (z j : F)) :=
  ⟨∑ j, B g i j * z j, by
    rw [arithmeticRoth_3, RingOfIntegers.coe_eq_algebraMap, map_sum]
    simp only [map_mul]⟩
/-- 用幂运算定义factorialAux_88。 -/
def factorialAux_88 (N d : ℕ) (H : ℝ) : ℝ :=
  N * H * (N * ((Nat.factorial N : ℝ) * H ^ N) ^ (d + 1))
/-- 分情形证明幂的上界。 -/
theorem factorialBound_33 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (g : Fin q)
    (hB : (B g).det ≠ 0) {d : ℕ} (hd : Module.finrank ℚ F = d) (w : InfinitePlace F)
    (x : Fin N → F) {R : ℝ} (hR : 0 ≤ R) (hx : ∀ i, w (arithmeticRoth_3 B g i x) ≤ R) (j : Fin N) :
    w (x j) ≤ N * ((Nat.factorial N : ℝ) * maxHouse B ^ N) ^ (d + 1) * R := by
  classical
  have exp149 := oneLeMaxHouse_2 B
  have hP1 : 1 ≤ (Nat.factorial N : ℝ) * maxHouse B ^ N :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos N) (one_le_pow₀ exp149)
  let A : Matrix (Fin N) (Fin N) F := fun a b => ((B g a b : 𝓞 F) : F)
  have hA : ∀ (w' : InfinitePlace F) a b, w' (A a b) ≤ maxHouse B := fun w' a b =>
    (houseBound_11 w' _).trans (houseLeMaxHouse B g a b)
  have hdetAux : A.det = (((B g).det : 𝓞 F) : F) := (RingHom.map_det (algebraMap (𝓞 F) F) (B g)).symm
  have hdetP : ∀ w' : InfinitePlace F, w' A.det ≤ (Nat.factorial N : ℝ) * maxHouse B ^ N := by
    intro w'
    calc w' A.det ≤ (Fintype.card (Fin N)).factorial • maxHouse B ^ Fintype.card (Fin N) :=
          Matrix.det_le (abv := w'.1) (hA w')
      _ = (Nat.factorial N : ℝ) * maxHouse B ^ N := by rw [Fintype.card_fin, nsmul_eq_mul]
  have hadj : ∀ a b, w (A.adjugate a b) ≤ (Nat.factorial N : ℝ) * maxHouse B ^ N := by
    intro a b
    rw [Matrix.adjugate_apply]
    have hNormLeX : ∀ k l, w.1 ((A.updateRow b (Pi.single a 1)) k l) ≤ maxHouse B := by
      intro k l
      rw [Matrix.updateRow_apply]
      split_ifs
      · by_cases hl : l = a <;> simp [Pi.single_apply, hl] <;> linarith
      · exact hA w k l
    calc w (A.updateRow b (Pi.single a 1)).det
        ≤ (Fintype.card (Fin N)).factorial • maxHouse B ^ Fintype.card (Fin N) :=
          Matrix.det_le (abv := w.1) hNormLeX
      _ = (Nat.factorial N : ℝ) * maxHouse B ^ N := by rw [Fintype.card_fin, nsmul_eq_mul]
  have hlowAux : 1 ≤ w A.det * ((Nat.factorial N : ℝ) * maxHouse B ^ N) ^ d := by
    by_cases h1 : w A.det ≤ 1
    · rw [hdetAux] at h1 ⊢
      exact oneLePow_7 ((B g).det) hB hd hP1
        (fun w' => by rw [← hdetAux]; exact hdetP w') w h1
    · push_neg at h1
      exact one_le_mul_of_one_le_of_one_le h1.le (one_le_pow₀ hP1)
  have hkeyAux : A.det * x j = ∑ k, A.adjugate j k * arithmeticRoth_3 B g k x := by
    have h : A.adjugate.mulVec (A.mulVec x) = A.det • x := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h j
    rw [Pi.smul_apply, smul_eq_mul] at h2
    rw [← h2]
    rfl
  have hsum : w (A.det * x j) ≤ N * ((Nat.factorial N : ℝ) * maxHouse B ^ N * R) := by
    rw [hkeyAux]
    calc w (∑ k, A.adjugate j k * arithmeticRoth_3 B g k x) ≤ ∑ k, w (A.adjugate j k * arithmeticRoth_3 B g k x) :=
          IsAbsoluteValue.abv_sum w.1 _ _
      _ = ∑ k, w (A.adjugate j k) * w (arithmeticRoth_3 B g k x) :=
          Finset.sum_congr rfl fun k _ => AbsoluteValue.map_mul w.1 _ _
      _ ≤ ∑ _k : Fin N, (Nat.factorial N : ℝ) * maxHouse B ^ N * R :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul (hadj j k) (hx k) (AbsoluteValue.nonneg w.1 _) (by linarith)
      _ = N * ((Nat.factorial N : ℝ) * maxHouse B ^ N * R) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm : w (A.det * x j) = w A.det * w (x j) := AbsoluteValue.map_mul w.1 _ _
  have hxj := AbsoluteValue.nonneg w.1 (x j)
  have hNatDegreeLeN : 0 ≤ ((Nat.factorial N : ℝ) * maxHouse B ^ N) ^ d := pow_nonneg (by linarith) _
  calc w (x j) ≤ w (x j) * (w A.det * ((Nat.factorial N : ℝ) * maxHouse B ^ N) ^ d) :=
        le_mul_of_one_le_right hxj hlowAux
    _ = ((Nat.factorial N : ℝ) * maxHouse B ^ N) ^ d * w (A.det * x j) := by rw [hm]; ring
    _ ≤ ((Nat.factorial N : ℝ) * maxHouse B ^ N) ^ d *
          (N * ((Nat.factorial N : ℝ) * maxHouse B ^ N * R)) :=
        mul_le_mul_of_nonneg_left hsum hNatDegreeLeN
    _ = N * ((Nat.factorial N : ℝ) * maxHouse B ^ N) ^ (d + 1) * R := by ring
/-- 整理多项式得arithmeticRoth_3的上界。 -/
theorem factorialBound_14 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (g : Fin q)
    (hB : (B g).det ≠ 0) {d : ℕ} (hd : Module.finrank ℚ F = d) (w : InfinitePlace F)
    (x : Fin N → F) {R : ℝ} (hR : 0 ≤ R) (hx : ∀ i, w (arithmeticRoth_3 B g i x) ≤ R) (g' : Fin q)
    (i : Fin N) : w (arithmeticRoth_3 B g' i x) ≤ factorialAux_88 N d (maxHouse B) * R := by
  have hH0 : 0 ≤ maxHouse B := zero_le_one.trans (oneLeMaxHouse_2 B)
  unfold arithmeticRoth_3 factorialAux_88
  calc w (∑ j, ((B g' i j : 𝓞 F) : F) * x j) ≤ ∑ j, w (((B g' i j : 𝓞 F) : F) * x j) :=
        IsAbsoluteValue.abv_sum w.1 _ _
    _ = ∑ j, w ((B g' i j : 𝓞 F) : F) * w (x j) :=
        Finset.sum_congr rfl fun j _ => AbsoluteValue.map_mul w.1 _ _
    _ ≤ ∑ _j : Fin N, maxHouse B * (N * ((Nat.factorial N : ℝ) * maxHouse B ^ N) ^ (d + 1) * R) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul ((houseBound_11 w _).trans (houseLeMaxHouse B g' i j))
            (factorialBound_33 B g hB hd w x hR hx j) (AbsoluteValue.nonneg w.1 _) hH0
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
/-- 由hN1推出factorialAux_88至少为一。 -/
theorem oneLeFactorial {N : ℕ} (hN : 1 ≤ N) (d : ℕ) {H : ℝ} (hH : 1 ≤ H) :
    1 ≤ factorialAux_88 N d H := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hP1 : 1 ≤ (Nat.factorial N : ℝ) * H ^ N :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos N) (one_le_pow₀ hH)
  unfold factorialAux_88
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 hH)
    (one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ hP1))
/-- 由多项式不等式推出幂的上界。 -/
theorem factorialLeExp_4 {N d : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) {H : ℝ} (hH : 1 ≤ H) :
    factorialAux_88 N d H ^ d ≤ Real.exp (6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2 * (1 + Real.log H)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd1Aux : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hℓ : 0 ≤ Real.log H := Real.log_nonneg hH
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = N * H := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ one_le_mul_of_one_le_of_one_le hN1 hH
  have hNX : (N : ℝ) ≤ X := hX ▸ le_mul_of_one_le_right (by linarith) hH
  have hfac : (Nat.factorial N : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
  have hP0 : 0 ≤ (Nat.factorial N : ℝ) * H ^ N :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  have hP : (Nat.factorial N : ℝ) * H ^ N ≤ X ^ N := by
    rw [hX, mul_pow]
    exact mul_le_mul_of_nonneg_right hfac (pow_nonneg (by linarith) _)
  have hC : factorialAux_88 N d H ≤ X ^ (2 + N * (d + 1)) := by
    unfold factorialAux_88
    rw [← hX]
    have h1 : ((Nat.factorial N : ℝ) * H ^ N) ^ (d + 1) ≤ (X ^ N) ^ (d + 1) :=
      pow_le_pow_left₀ hP0 hP _
    have h2 : (N : ℝ) * ((Nat.factorial N : ℝ) * H ^ N) ^ (d + 1) ≤ X * (X ^ N) ^ (d + 1) :=
      mul_le_mul hNX h1 (pow_nonneg hP0 _) (by linarith)
    calc X * ((N : ℝ) * ((Nat.factorial N : ℝ) * H ^ N) ^ (d + 1)) ≤ X * (X * (X ^ N) ^ (d + 1)) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = X ^ (2 + N * (d + 1)) := by rw [← pow_mul, pow_add, pow_two]; ring
  have hExpEqBy_48 : X ≤ Real.exp (N + Real.log H) := by
    rw [Real.exp_add, Real.exp_log (by linarith : (0 : ℝ) < H), hX]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (N : ℝ)]) (by linarith)
  have hC0Aux : 0 ≤ factorialAux_88 N d H := zero_le_one.trans (oneLeFactorial (by omega) d hH)
  have hexpAux : ((d * (2 + N * (d + 1)) : ℕ) : ℝ) * (N + Real.log H) ≤
      6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2 * (1 + Real.log H) := by
    push_cast
    have hnDImpl : (N : ℝ) ≤ N * d := le_mul_of_one_le_right (by linarith) hd1Aux
    have h2 : (2 : ℝ) ≤ N * d := by nlinarith
    have e1 : (2 : ℝ) + N * (d + 1) ≤ 3 * N * d := by nlinarith
    have e2 : (N : ℝ) + Real.log H ≤ N * (1 + Real.log H) := by nlinarith
    calc (d : ℝ) * (2 + N * (d + 1)) * (N + Real.log H) ≤ d * (3 * N * d) * (N * (1 + Real.log H)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left e1 (by positivity)) e2 (by linarith)
            (by positivity)
      _ ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2 * (1 + Real.log H) := by
          nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (d : ℝ)) (sq_nonneg (N : ℝ)))
            (by linarith : (0 : ℝ) ≤ 1 + Real.log H)]
  calc factorialAux_88 N d H ^ d ≤ (X ^ (2 + N * (d + 1))) ^ d := pow_le_pow_left₀ hC0Aux hC d
    _ = X ^ (d * (2 + N * (d + 1))) := by rw [← pow_mul, mul_comm]
    _ ≤ Real.exp (N + Real.log H) ^ (d * (2 + N * (d + 1))) :=
        pow_le_pow_left₀ (by linarith) hExpEqBy_48 _
    _ = Real.exp (((d * (2 + N * (d + 1)) : ℕ) : ℝ) * (N + Real.log H)) :=
        (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 hexpAux
end Arithmetic.Roth.Subspace
end
end

/- P.M19279 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明relativeLogHeight恒等式。 -/
private theorem relativeLogHeightEqHeight {n : ℕ} (x : Fin n → F) (hx : x ≠ 0) :
    relativeLogHeight x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl
/-- 逐点验证affHt的上界。 -/
theorem affineHeightLeLog_2 {q N : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (hB : ∀ f, (B f).det ≠ 0) (y : Fin (N - 1) → Fin N → 𝓞 F)
    (hy : LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F))) (f : Fin q) (i : Fin N)
    (hfi : ∀ b, arithmeticRoth_3 B f i (fun j => ((y b j : 𝓞 F) : F)) = 0) (ξ : Fin N → F) (hξ : ξ ≠ 0)
    (hGt_13 : ∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) : affHt ξ ≤ Real.log (maxHouse B) := by
  classical
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have exp149 := oneLeMaxHouse_2 B
  let r : Fin N → F := fun j => ((B f i j : 𝓞 F) : F)
  have hr0 : r ≠ 0 := by
    intro h
    apply hB f
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    have h' := congrFun h j
    simpa [r] using h'
  let Y : Matrix (Fin (N - 1)) (Fin N) F := Matrix.of fun b j => ((y b j : 𝓞 F) : F)
  have hspanA : Module.finrank F (Submodule.span F (Set.range fun b i => ((y b i : 𝓞 F) : F))) =
      N - 1 := by
    rw [finrank_span_eq_card hy, Fintype.card_fin]
  have hrank : Module.finrank F (LinearMap.range Y.mulVecLin) = N - 1 := by
    show Y.rank = N - 1
    rw [Matrix.rank_eq_finrank_span_row]
    exact hspanA
  have hkerAux : Module.finrank F (LinearMap.ker Y.mulVecLin) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
    rw [hrank, Module.finrank_fin_fun] at h1
    omega
  have hmem : ∀ z : Fin N → F, (∀ b, z ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) →
      z ∈ LinearMap.ker Y.mulVecLin := by
    intro z hz
    rw [LinearMap.mem_ker]
    funext b
    show (fun j => Y b j) ⬝ᵥ z = 0
    rw [dotProduct_comm]
    exact hz b
  have hrmem : r ∈ LinearMap.ker Y.mulVecLin := hmem r fun b => hfi b
  obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero' (⟨r, hrmem⟩ : LinearMap.ker Y.mulVecLin)
    (fun h => hr0 (by simpa using congrArg Subtype.val h))).1 hkerAux ⟨ξ, hmem ξ hGt_13⟩
  have hNNRealEq_5 : ξ = s • r := by simpa using (congrArg Subtype.val hs).symm
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hξ (by simpa using hNNRealEq_5)
  have hd0Aux : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hInfiniteNormEq : ∀ w : InfinitePlace F, infiniteNorm w r ≤ maxHouse B := fun w =>
    ciSup_le fun j => (houseBound_11 w _).trans (houseLeMaxHouse B f i j)
  have hInfiniteNormEq_2 : ∀ w : InfinitePlace F, 0 ≤ infiniteNorm w r := fun w =>
    le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ (AbsoluteValue.nonneg w.1 _)
  have hFiniteNormEq_2 : ∀ v : FinitePlace F, finiteNorm v r ≤ 1 := fun v =>
    ciSup_le fun j => oneBound_43 v (B f i j)
  have hFiniteNormEq_3 : ∀ v : FinitePlace F, 0 ≤ finiteNorm v r := fun v =>
    le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ (apply_nonneg _ _)
  have hinf : ∏ w : InfinitePlace F, infiniteNorm w r ^ w.mult ≤ maxHouse B ^ Module.finrank ℚ F := by
    calc ∏ w : InfinitePlace F, infiniteNorm w r ^ w.mult ≤ ∏ w : InfinitePlace F, maxHouse B ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hInfiniteNormEq_2 w) _)
            (fun w _ => pow_le_pow_left₀ (hInfiniteNormEq_2 w) (hInfiniteNormEq w) _)
      _ = maxHouse B ^ Module.finrank ℚ F := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hrel : relativeLogHeight r ≤ maxHouse B ^ Module.finrank ℚ F := by
    unfold relativeLogHeight
    calc (∏ w : InfinitePlace F, infiniteNorm w r ^ w.mult) * ∏ᶠ v : FinitePlace F, finiteNorm v r
        ≤ maxHouse B ^ Module.finrank ℚ F * 1 :=
          mul_le_mul hinf (prodLeOne hFiniteNormEq_3 hFiniteNormEq_2)
            (finprod_nonneg fun v => hFiniteNormEq_3 v) (pow_nonneg (by linarith) _)
      _ = maxHouse B ^ Module.finrank ℚ F := mul_one _
  have hpos : 0 < relativeLogHeight r := by
    rw [relativeLogHeightEqHeight r hr0]
    exact Height.mulHeight_pos r
  rw [hNNRealEq_5]
  unfold affHt
  rw [relativeLogHeightEqHeight _ (smul_ne_zero hs0 hr0), Height.mulHeight_smul_eq_mulHeight _ hs0,
    ← relativeLogHeightEqHeight r hr0, div_le_iff₀ hd0Aux]
  calc Real.log (relativeLogHeight r) ≤ Real.log (maxHouse B ^ Module.finrank ℚ F) := Real.log_le_log hpos hrel
    _ = Real.log (maxHouse B) * Module.finrank ℚ F := by rw [Real.log_pow]; ring
/-- 改写后证明属于Function.update。 -/
theorem updateEqSum_4 {ι κ M : Type*} [DecidableEq ι] [Fintype κ] [AddCommMonoid M]
    (s : Finset ι) (G : ι → ℕ → M) (a : ι → κ → ℕ) {v : ι} (hvAux : v ∈ s) (r : κ → ℕ) :
    ∑ x ∈ s, G x (∑ j, Function.update a v r x j) + G v (∑ j, a v j) =
      ∑ x ∈ s, G x (∑ j, a x j) + G v (∑ j, r j) := by
  have h1 := Finset.add_sum_erase s (fun x => G x (∑ j, Function.update a v r x j)) hvAux
  have h2 := Finset.add_sum_erase s (fun x => G x (∑ j, a x j)) hvAux
  have h3 : ∑ x ∈ s.erase v, G x (∑ j, Function.update a v r x j) =
      ∑ x ∈ s.erase v, G x (∑ j, a x j) :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  simp only [Function.update_self] at h1
  rw [← h1, h3, ← h2]
  abel
/-- 由整数约束推出和式恒等式。 -/
theorem updateEqSum_3 {κ : Type*} [DecidableEq κ] [Fintype κ] (e : κ → ℕ) {i : κ}
    (hi : e i ≠ 0) : ∑ j, Function.update e i (e i - 1) j + 1 = ∑ j, e j := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update e i (e i - 1)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ i)
  have h3 : ∑ x ∈ Finset.univ.erase i, Function.update e i (e i - 1) x =
      ∑ x ∈ Finset.univ.erase i, e x :=
    Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
  rw [Function.update_self] at h1
  omega
/-- 用反证法证明ArithRothCond_13。 -/
theorem finrankPos_4 : ArithRothCond_13 := by
  classical
  intro IsUnitSubmonoidCond hR N q d t u hN K _ _ hd B hB T infinitePlaceAux_42 submoduleZMod_2 y hy c a J hc1 hw hvAux hvol hJA ξ hξ hGt_13
  have hd1Aux : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have hAAux_4 : (1 : ℝ) ≤ d := by exact_mod_cast hd1Aux
  have hAAux_5 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have exp149 := oneLeMaxHouse_2 B
  have hℓ : 0 ≤ Real.log (maxHouse B) := Real.log_nonneg exp149
  have hdisc : 0 ≤ Real.log |(discr K : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have listHeightLog : 1 + Real.log (maxHouse B) ≤ logDiscr_3 B := by unfold logDiscr_3; linarith
  have hFieldTermLeMul : ((IsUnitSubmonoidCond N q d t u : ℝ) + ((u : ℝ) + 1) + 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) * logDiscr_3 B ≤ J := by
    have h := hJA
    simp only [kappa30] at h
    push_cast at h
    linarith
  have hCastNonnegEq_16 : (0 : ℝ) ≤ IsUnitSubmonoidCond N q d t u := Nat.cast_nonneg _
  have hLtOfLtOfLeEq_3 : 0 ≤ logDiscr_3 B := by linarith
  have formallyUnramifiedAux_5 : ((u : ℝ) + 1) * logDiscr_3 B ≤ J := by
    nlinarith [mul_nonneg hCastNonnegEq_16 hLtOfLtOfLeEq_3, mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) hLtOfLtOfLeEq_3]
  have hAlgSz5 : 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2 * logDiscr_3 B ≤ J := by
    nlinarith [mul_nonneg hCastNonnegEq_16 hLtOfLtOfLeEq_3, mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) hLtOfLtOfLeEq_3]
  have hLogDiscrEqBy_6 : (IsUnitSubmonoidCond N q d t u : ℝ) * logDiscr_3 B ≤ J := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) hLtOfLtOfLeEq_3,
      mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) hLtOfLtOfLeEq_3]
  have hu1 : (1 : ℝ) ≤ (u : ℝ) + 1 := by linarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
  have hIdealEqBy : 0 < J := by
    nlinarith [mul_le_mul hu1 (by linarith : (1 : ℝ) ≤ logDiscr_3 B) zero_le_one (by linarith)]
  by_cases hdegAux : ∃ f i, ∀ b, arithmeticRoth_3 B f i (fun j => ((y b j : 𝓞 K) : K)) = 0
  · obtain ⟨f, i, hfi⟩ := hdegAux
    have key := affineHeightLeLog_2 hN B hB y hy f i hfi ξ hξ hGt_13
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1),
      mul_le_mul_of_nonneg_right (by linarith : Real.log (maxHouse B) ≤ logDiscr_3 B)
        (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1)]
  push_neg at hdegAux
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = factorialAux_88 N d (maxHouse B) := ⟨_, rfl⟩
  have hQ1Aux : 1 ≤ Q := hQ ▸ oneLeFactorial (by omega) d exp149
  have hNatDegreeLeN_2 : Q ^ d ≤ Real.exp J := by
    rw [hQ]
    refine (factorialLeExp_4 hN hd1Aux exp149).trans (Real.exp_le_exp.2 ?_)
    linarith [mul_le_mul_of_nonneg_left listHeightLog (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2)]
  have hconj : ∀ (w : InfinitePlace K) (g : Fin q) (i : Fin N) (b : Fin (N - 1)),
      w (arithmeticRoth_3 B g i (fun j => ((y b j : 𝓞 K) : K))) ≤ Q * Real.exp J := by
    intro w g i b
    rw [hQ]
    exact factorialBound_14 B (infinitePlaceAux_42 w) (hB (infinitePlaceAux_42 w)) hd w _ (Real.exp_pos J).le
      (fun i' => (hw w i' b).trans (Real.exp_le_exp.2 (mul_le_of_le_one_left hIdealEqBy.le (hc1 w i'))))
      g i
  have hR1 : 1 ≤ Q * Real.exp J := one_le_mul_of_one_le_of_one_le hQ1Aux (Real.one_le_exp hIdealEqBy.le)
  have hInsertNotMem : (Q * Real.exp J) ^ d ≤ Real.exp (((d : ℝ) + 1) * J) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    calc Q ^ d * Real.exp (d * J) ≤ Real.exp J * Real.exp (d * J) :=
          mul_le_mul_of_nonneg_right hNatDegreeLeN_2 (Real.exp_pos _).le
      _ = Real.exp (((d : ℝ) + 1) * J) := by rw [← Real.exp_add]; congr 1; ring
  have hc2Aux : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i := by
    intro w i
    by_contra hlt
    push_neg at hlt
    obtain ⟨b, hb⟩ := hdegAux (infinitePlaceAux_42 w) i
    obtain ⟨sigA, hxo⟩ := existsRingOfIntegersCoeEqAlgebraMap B (infinitePlaceAux_42 w) i (y b)
    have hHo : sigA ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have hc0 : c w i ≤ 0 := by
      have : (0 : ℝ) ≤ 2 * d * N := by positivity
      linarith
    have hcJ : c w i * J ≤ 0 := by nlinarith
    have hwx : w (sigA : K) ≤ Real.exp (c w i * J) := by rw [hxo]; exact hw w i b
    have hSigEqExpLeOneIff : w (sigA : K) ≤ 1 := hwx.trans (Real.exp_le_one_iff.2 hcJ)
    have h1 := oneLePow_7 sigA hHo hd hR1 (fun w' => by rw [hxo]; exact hconj w' (infinitePlaceAux_42 w) i b)
      w hSigEqExpLeOneIff
    have h2 : (1 : ℝ) ≤ Real.exp (c w i * J + ((d : ℝ) + 1) * J) := by
      rw [Real.exp_add]
      exact h1.trans (mul_le_mul hwx hInsertNotMem (pow_nonneg (by linarith) _) (Real.exp_pos _).le)
    have h3 : 0 ≤ c w i * J + ((d : ℝ) + 1) * J := Real.one_le_exp_iff.1 h2
    have hDLeN : (d : ℝ) + 1 ≤ 2 * d * N := by
      nlinarith [mul_le_mul_of_nonneg_left hAAux_5 (by linarith : (0 : ℝ) ≤ d)]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < -(2 * (d : ℝ) * N) - c w i) hIdealEqBy,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (d : ℝ) * N - ((d : ℝ) + 1)) hIdealEqBy.le]
  have hex : ∃ n, ∃ a' : FinitePlace K → Fin N → ℕ, (∀ v i, a' v i ≤ a v i) ∧
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - logIdeal_3 T a' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) ∧ ∑ v ∈ T, ∑ i, a' v i = n :=
    ⟨_, a, fun _ _ => le_rfl, hvol, rfl⟩
  obtain ⟨a', hByEq_41, hIntEqVleft, coeff52⟩ := Nat.find_spec hex
  have hminAux : ∀ a'' : FinitePlace K → Fin N → ℕ, (∀ v i, a'' v i ≤ a v i) →
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - logIdeal_3 T a'' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) → ∑ v ∈ T, ∑ i, a' v i ≤ ∑ v ∈ T, ∑ i, a'' v i := by
    intro a'' h1 h2
    rw [coeff52]
    exact Nat.find_min' hex ⟨a'', h1, h2, rfl⟩
  have hkeyAux : ∀ v ∈ T, 2 ≤ ∑ i, a' v i → logIdeal_3 T a' <
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J + (d : ℝ) * J / ((t : ℝ) + 1) +
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro v hvT h2
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at h2
    obtain ⟨r, hr⟩ : ∃ r : Fin N → ℕ, r = Function.update (a' v) i (a' v i - 1) := ⟨_, rfl⟩
    obtain ⟨a'', ha''⟩ : ∃ a'' : FinitePlace K → Fin N → ℕ, a'' = Function.update a' v r :=
      ⟨_, rfl⟩
    have mulLeAdd : ∑ j, r j + 1 = ∑ j, a' v j := by rw [hr]; exact updateEqSum_3 _ hi
    have hAEqBy : ∀ x j, a'' x j ≤ a x j := by
      intro x j
      rw [ha'']
      by_cases hx : x = v
      · subst hx
        rw [Function.update_self, hr]
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact (Nat.sub_le _ _).trans (hByEq_41 _ _)
        · rw [Function.update_of_ne hj]
          exact hByEq_41 _ _
      · rw [Function.update_of_ne hx]
        exact hByEq_41 x j
    have hAEqSum : ∑ x ∈ T, ∑ j, a'' x j + 1 = ∑ x ∈ T, ∑ j, a' x j := by
      have h := updateEqSum_4 T (fun _ n => n) a' hvT r
      rw [← ha''] at h
      omega
    have hexc : logIdeal_3 T a'' + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) = logIdeal_3 T a' := by
      have h := updateEqSum_4 T
        (fun x n => (((n - 1 : ℕ) : ℝ)) * Real.log (Ideal.absNorm x.maximalIdeal.asIdeal)) a' hvT r
      rw [← ha''] at h
      have hc : (∑ j, a' v j) - 1 = ((∑ j, r j) - 1) + 1 := by omega
      rw [hc] at h
      push_cast at h
      unfold logIdeal_3
      linear_combination h
    have hnot : ¬ ((∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - logIdeal_3 T a'' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1))) := by
      intro hV
      have := hminAux a'' hAEqBy hV
      omega
    push_neg at hnot
    linarith
  obtain ⟨T', hT'⟩ : ∃ T' : Finset (FinitePlace K), T' = T.filter (fun v => 2 ≤ ∑ i, a' v i) :=
    ⟨_, rfl⟩
  have hHTIff : ∀ v, v ∈ T' ↔ v ∈ T ∧ 2 ≤ ∑ i, a' v i := fun v => by rw [hT', Finset.mem_filter]
  have hLogIdealEq : logIdeal_3 T' a' = logIdeal_3 T a' := by
    rw [hT']
    unfold logIdeal_3
    refine Finset.sum_filter_of_ne fun v _ hvAux => ?_
    by_contra h
    push_neg at h
    apply hvAux
    have h0 : (∑ i, a' v i) - 1 = 0 := by omega
    simp [h0]
  have aevalAux_81 : ∀ v : FinitePlace K, (1 : ℝ) ≤ Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have hLogBound_38 : ∀ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J := by
    intro v hvm
    obtain ⟨hvT, h2⟩ := (hHTIff v).1 hvm
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at h2
    obtain ⟨b, hb⟩ := hdegAux (submoduleZMod_2 v) i
    obtain ⟨sigA, hxo⟩ := existsRingOfIntegersCoeEqAlgebraMap B (submoduleZMod_2 v) i (y b)
    have hHo : sigA ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have hNpos : (0 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := by linarith [aevalAux_81 v]
    have hai : a v i ≠ 0 := by have := hByEq_41 v i; omega
    have hvx : v (sigA : K) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ := by
      rw [hxo]
      exact (hvAux v hvT i b).trans (inv_anti₀ hNpos (le_self_pow₀ (aevalAux_81 v) hai))
    have h1 := oneLePow_8 sigA hHo hd (by linarith : (0 : ℝ) ≤ Q * Real.exp J)
      (fun w' => by rw [hxo]; exact hconj w' (submoduleZMod_2 v) i b) v
    have h3 : 1 ≤ Real.exp (((d : ℝ) + 1) * J) * (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ :=
      h1.trans (mul_le_mul hInsertNotMem hvx (apply_nonneg _ _) (Real.exp_pos _).le)
    have h4 : (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ Real.exp (((d : ℝ) + 1) * J) := by
      have h5 := mul_le_mul_of_nonneg_right h3 hNpos.le
      rwa [one_mul, mul_assoc, inv_mul_cancel₀ hNpos.ne', mul_one] at h5
    exact (Real.log_le_iff_le_exp hNpos).2 h4
  have hIteratedPreimageMembership : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) ≤ d * N := by
    calc (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i)
        ≤ ∑ w : InfinitePlace K, ∑ _i : Fin N, (w.mult : ℝ) * 1 :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hc1 w i) (Nat.cast_nonneg _)
      _ = ∑ w : InfinitePlace K, (N : ℝ) * (w.mult : ℝ) := Finset.sum_congr rfl fun w _ => by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = d * N := by
          rw [← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd]
          ring
  have horder : logIdeal_7 T' a' ≤ 6 * (d : ℝ) * N * J := by
    have hLogIdealEqBy : logIdeal_7 T' a' ≤ 2 * logIdeal_3 T' a' := by
      unfold logIdeal_7 logIdeal_3
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hvAux => ?_
      have h2 := ((hHTIff v).1 hvAux).2
      have hL := Real.log_natCast_nonneg (Ideal.absNorm v.maximalIdeal.asIdeal)
      obtain ⟨s, hs⟩ : ∃ s, s = ∑ i, a' v i := ⟨_, rfl⟩
      rw [← hs] at h2 ⊢
      have hs2Aux : (2 : ℝ) ≤ s := by exact_mod_cast h2
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      calc (s : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
          2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) -
            ((s : ℝ) - 2) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by ring
        _ ≤ 2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) :=
          sub_le_self _ (mul_nonneg (by linarith) hL)
    by_cases hInrEq_11 : T'.Nonempty
    · obtain ⟨v, hvAux⟩ := hInrEq_11
      obtain ⟨hvT, h2⟩ := (hHTIff v).1 hvAux
      have hk := hkeyAux v hvT h2
      have basisAux_18 := hLogBound_38 v hvAux
      have hdt : (d : ℝ) * J / ((t : ℝ) + 1) ≤ d * J :=
        div_le_self (mul_nonneg (Nat.cast_nonneg _) hIdealEqBy.le)
          (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
      have hcJ := mul_le_mul_of_nonneg_right hIteratedPreimageMembership hIdealEqBy.le
      have e1 : 2 * (d : ℝ) * J ≤ d * N * J := by
        calc 2 * (d : ℝ) * J = (d * J) * 2 := by ring
          _ ≤ (d * J) * N := mul_le_mul_of_nonneg_left hAAux_5 (mul_nonneg (Nat.cast_nonneg _) hIdealEqBy.le)
          _ = d * N * J := by ring
      have e2 : J ≤ (d : ℝ) * J := by
        calc J = 1 * J := by ring
          _ ≤ d * J := mul_le_mul_of_nonneg_right hAAux_4 hIdealEqBy.le
      have e3A : 0 ≤ (d : ℝ) * N * J := mul_nonneg (by positivity) hIdealEqBy.le
      rw [hLogIdealEq] at hLogIdealEqBy
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hInrEq_11
      rw [hInrEq_11]
      simp only [logIdeal_7, Finset.sum_empty]
      exact mul_nonneg (by positivity) hIdealEqBy.le
  have hv' : ∀ v ∈ T', ∀ i b, v (arithmeticRoth_3 B (submoduleZMod_2 v) i fun j => ((y b j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v i)⁻¹ := by
    intro v hvm i b
    have hvT := ((hHTIff v).1 hvm).1
    exact (hvAux v hvT i b).trans
      (inv_anti₀ (pow_pos (by linarith [aevalAux_81 v]) _) (pow_le_pow_right₀ (aevalAux_81 v) (hByEq_41 v i)))
  have hInfinitePlaceBound_3 : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - logIdeal_3 T' a' ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) := by rw [hLogIdealEq]; exact hIntEqVleft
  exact hR N q d t u hN K hd B hB T' infinitePlaceAux_42 submoduleZMod_2 y hy c a' J hc1 hc2Aux hdegAux
    (fun v hvAux => ((hHTIff v).1 hvAux).2) hLogBound_38 horder hw hv' hInfinitePlaceBound_3 hLogDiscrEqBy_6 ξ hξ hGt_13
end Arithmetic.Roth.Subspace
end
end

/- P.M93868 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {F : Type} [Field F] [NumberField F]
/-- 由mpr推出绝对范数非零。 -/
theorem idealNeZero_3 (v : FinitePlace F) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≠ 0 := by
  exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot
/-- 由idealAbsNorm推出对数恒等式。 -/
theorem logEq_64 (T : Finset (FinitePlace F)) :
    Real.log (idealAbsNorm T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
  unfold idealAbsNorm
  exact Real.log_prod fun v _ => idealNeZero_3 v
/-- 改写后证明对数非负。 -/
theorem logNonneg_31 (T : Finset (FinitePlace F)) : 0 ≤ Real.log (idealAbsNorm T) := by
  rw [logEq_64]
  exact Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
/-- 由线性关系推出属于Fin。 -/
theorem logLeLogIdeal_2 {N : ℕ} (T : Finset (FinitePlace F))
    (a : FinitePlace F → Fin N → ℕ) :
    ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) -
        Real.log (idealAbsNorm T) ≤ logIdeal_3 T a := by
  rw [logEq_64, ← Finset.sum_sub_distrib]
  unfold logIdeal_3
  refine Finset.sum_le_sum fun v _ => ?_
  have hl := Real.log_natCast_nonneg (Ideal.absNorm v.maximalIdeal.asIdeal)
  have hs : (∑ i, (a v i : ℝ)) ≤ (((∑ i, a v i) - 1 : ℕ) : ℝ) + 1 := by
    have h : ∑ i, a v i ≤ (∑ i, a v i) - 1 + 1 := by omega
    exact_mod_cast h
  rw [← Finset.sum_mul]
  have := mul_le_mul_of_nonneg_right hs hl
  linarith
/-- 由多项式不等式推出ArithRothCond_22。 -/
theorem logDiscr_11 : ArithRothCond_22 := by
  intro IsUnitSubmonoidCond exp149 N q d t u hN F _ _ hd B hB T infinitePlaceAux_42 submoduleZMod_2 y hy c a J hc hw hvAux hvol hJA ξ hξ hMonoEq_5
  simp only [arithmeticRoth_26] at hJA
  push_cast at hJA
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have hT := logNonneg_31 T
  have hB1 : 0 ≤ Real.log (maxHouse B) := Real.log_nonneg (le_max_left _ _)
  have hLtOfLtOfLeEq_3 : 0 ≤ logDiscr_6 T B := by unfold logDiscr_6; linarith
  have listHeightLog : logDiscr_3 B ≤ logDiscr_6 T B := by unfold logDiscr_3 logDiscr_6; linarith
  have intermediateFieldAux_131 : Real.log (idealAbsNorm T) ≤ logDiscr_6 T B := by unfold logDiscr_6; linarith
  have hd1Aux : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) ≤ (IsUnitSubmonoidCond N q d (2 * t + 1) u : ℝ) := Nat.cast_nonneg _
  have hk : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h1 := mul_nonneg hA hLtOfLtOfLeEq_3
  have h2 := mul_le_mul_of_nonneg_left intermediateFieldAux_131 (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1))
  have h3 := mul_le_mul_of_nonneg_left listHeightLog hA
  have hJ0Aux : 0 ≤ J := by nlinarith
  have hDMemJ : J ≤ (d : ℝ) * J := le_mul_of_one_le_left hJ0Aux hd1Aux
  have hT2Impl : Real.log (idealAbsNorm T) ≤ (d : ℝ) * J / (2 * ((t : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  refine exp149 N q d (2 * t + 1) u hN F hd B hB T infinitePlaceAux_42 submoduleZMod_2 y hy c a J hc hw hvAux ?_ ?_ ξ hξ hMonoEq_5
  · have hden : ((2 * t + 1 : ℕ) : ℝ) + 1 = 2 * ((t : ℝ) + 1) := by push_cast; ring
    rw [hden]
    have hX : (d : ℝ) * J / ((t : ℝ) + 1) = 2 * ((d : ℝ) * J / (2 * ((t : ℝ) + 1))) := by
      rw [show (2 : ℝ) * ((t : ℝ) + 1) = ((t : ℝ) + 1) * 2 by ring, ← div_div]
      ring
    rw [hX] at hvol
    have hex := logLeLogIdeal_2 T a
    linarith
  · have h4 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1)) hLtOfLtOfLeEq_3
    linarith
end Arithmetic.Roth.Subspace
end
end

/- P.M94778 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
namespace Arithmetic.Roth.Subspace
/-- 由线性关系推出和式的上界。 -/
theorem sumLeMax {N r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) {l s₃ rank : ℝ}
    (hl : 0 ≤ l) (hs : 0 ≤ s₃) (hlg : 0 ≤ rank) :
    l * (((∑ i, a i : ℕ) : ℝ) - 1) * rank - (l * ((N : ℝ) + 1) / r + s₃) * (((∑ i, a i : ℕ) : ℝ) * rank) ≤
      max 0 (l * (((∑ i, univSup_8 r a i : ℕ) : ℝ) - 1) - s₃) * (univSup_6 r a : ℝ) * rank := by
  obtain ⟨-, hAddLeLog, -, hkA⟩ := oneBoundSumLeSum N r a hr
  have hCompletionEqEqUnfold : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hk0Aux : (0 : ℝ) ≤ univSup_6 r a := Nat.cast_nonneg _
  have hR : 0 ≤ max 0 (l * (((∑ i, univSup_8 r a i : ℕ) : ℝ) - 1) - s₃) * (univSup_6 r a : ℝ) * rank :=
    mul_nonneg (mul_nonneg (le_max_left _ _) hk0Aux) hlg
  rcases Nat.eq_zero_or_pos (∑ i, a i) with h0 | hpos
  · rw [h0, Nat.cast_zero]
    have e0 : l * (0 - 1) * rank - (l * ((N : ℝ) + 1) / r + s₃) * (0 * rank) = -(l * rank) := by ring
    rw [e0]
    linarith [mul_nonneg hl hlg]
  · have hUnivSupEq : (univSup_6 r a : ℝ) ≤ ((∑ i, a i : ℕ) : ℝ) := by exact_mod_cast hkA hpos
    set A : ℝ := ((∑ i, a i : ℕ) : ℝ)
    set E : ℝ := ((∑ i, univSup_8 r a i : ℕ) : ℝ)
    set k : ℝ := (univSup_6 r a : ℝ)
    have h1 : (l * (E - 1) - s₃) * k * rank ≤ max 0 (l * (E - 1) - s₃) * k * rank :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hk0Aux) hlg
    have h2 : l * (A - 1 - ((N : ℝ) + 1) * A / r) * rank ≤ l * (k * (E - 1)) * rank :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAddLeLog hl) hlg
    have h3 : s₃ * k * rank ≤ s₃ * A * rank :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUnivSupEq hs) hlg
    have e1 : (l * (E - 1) - s₃) * k * rank = l * (k * (E - 1)) * rank - s₃ * k * rank := by ring
    have e2 : l * (A - 1) * rank - (l * ((N : ℝ) + 1) / r + s₃) * (A * rank) =
        l * (A - 1 - ((N : ℝ) + 1) * A / r) * rank - s₃ * A * rank := by ring
    rw [e2]
    linarith
/-- 由多项式不等式推出ArithRothCond_14。 -/
theorem sumLeSumUniv : ArithRothCond_14 := by
  intro N d r l s₃ Δ J ι _ a rank hr hl hs hΔ hJA hlg mulLeMulOfNonnegRight_10 hS
  have hCompletionEqEqUnfold : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hc : 0 ≤ l * ((N : ℝ) + 1) / r + s₃ := by positivity
  have hsum := Finset.sum_le_sum fun P (_ : P ∈ Finset.univ) =>
    sumLeMax hr (a P) hl hs (hlg P)
  have e : ∑ P, (l * (((∑ i, a P i : ℕ) : ℝ) - 1) * rank P -
        (l * ((N : ℝ) + 1) / r + s₃) * (((∑ i, a P i : ℕ) : ℝ) * rank P)) =
      l * ∑ P, (((∑ i, a P i : ℕ) : ℝ) - 1) * rank P -
        (l * ((N : ℝ) + 1) / r + s₃) * ∑ P, ((∑ i, a P i : ℕ) : ℝ) * rank P := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun P _ => by ring
  rw [e] at hsum
  have hcSImpl := mul_le_mul_of_nonneg_left hS hc
  have hkeyAux : ((N : ℝ) + 1) * (6 * N) / r ≤ Δ / 4 := by
    rw [div_le_iff₀ hCompletionEqEqUnfold]
    nlinarith
  have hMulEq_181 : 0 ≤ l * d * J := by positivity
  have h4 : ((N : ℝ) + 1) * (6 * N) / r * (l * d * J) ≤ Δ / 4 * (l * d * J) :=
    mul_le_mul_of_nonneg_right hkeyAux hMulEq_181
  have e3A : (l * ((N : ℝ) + 1) / r + s₃) * (6 * (d : ℝ) * N * J) =
      ((N : ℝ) + 1) * (6 * N) / r * (l * d * J) + 6 * (d : ℝ) * N * s₃ * J := by ring
  have e4 : Δ / 4 * (l * d * J) = l * d * Δ * J / 4 := by ring
  linarith
end Arithmetic.Roth.Subspace
end

/- P.M08333 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 汇集T、inf等数据。 -/
structure FCS (K : Type) [Field K] [NumberField K] (n : ℕ) where
  T : Finset (FinitePlace K)
  inf : InfinitePlace K → Matrix (Fin n) (Fin n) K
  fin : FinitePlace K → Matrix (Fin n) (Fin n) K
/-- 要求A.inf等条件同时成立。 -/
def FCS.Regular (A : FCS K n) : Prop :=
  (∀ w, (A.inf w).det ≠ 0) ∧ ∀ v ∈ A.T, (A.fin v).det ≠ 0
/-- 逐点定义infMatrix。 -/
def FCS.infMatrix {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) : FCS K n where
  T := T
  inf w := Matrix.of fun i j => L (infinitePlaceAux_42 w i) j
  fin v := Matrix.of fun i j => L (submoduleZMod_2 v i) j
/-- 要求IsIntegral等条件同时成立。 -/
def IsIntegralHouseCond {R : ℕ} (L : Fin R → Fin n → K) (h₁ : ℝ) : Prop :=
  ∀ r j, IsIntegral ℤ (L r j) ∧ house (L r j) ≤ Real.exp h₁
/-- 取对数定义logDiscr_5。 -/
def logDiscr_5 (K : Type) [Field K] [NumberField K] (h₁ : ℝ) : ℝ := 1 + h₁ + Real.log |(discr K : ℝ)|
/-- 由Ideal.absNorm构造idealAbsNorm_2。 -/
def idealAbsNorm_2 (v : FinitePlace K) : ℝ := (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
/-- 用幂运算定义weierstrassPE。 -/
def weierstrassPE (A : FCS K n) (a : FinitePlace K → Fin n → ℕ) : Set (Fin n → K) :=
  {z | (∀ j, IsIntegral ℤ (z j)) ∧
    ∀ v ∈ A.T, ∀ i, v ((A.fin v *ᵥ z) i) ≤ idealAbsNorm_2 v ^ (-(a v i : ℤ))}
/-- 用上确界定义infinitePlaceExp。 -/
def infinitePlaceExp (A : FCS K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) : ℝ :=
  ⨆ w : InfinitePlace K, ⨆ i : Fin n, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)
/-- 以求和定义infinitePlaceMult_3。 -/
def infinitePlaceMult_3 (A : FCS K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ) : ℝ :=
  (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ A.T, ∑ i, (a v i : ℝ) * Real.log (idealAbsNorm_2 v)
/-- 由Submodule.span构造maxIdealMem。 -/
def maxIdealMem (x : Fin n → Fin n → K) (k : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K (x '' {j | j.val < k})
/-- 要求LinearIndependent等条件同时成立。 -/
def LinearIndependentLamCond (A : FCS K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
    (x : Fin n → Fin n → K) (lam : Fin n → ℝ) : Prop :=
  LinearIndependent K x ∧ ∀ k, x k ∈ weierstrassPE A a ∧ lam k = infinitePlaceExp A b (x k) ∧
    ∀ z ∈ weierstrassPE A a, z ∉ maxIdealMem x k.val → lam k ≤ infinitePlaceExp A b z
/-- 逐点定义castLEAux。 -/
def castLEAux (x : Fin n → Fin n → K) (k : ℕ) (hk : k ≤ n) : Fin k → Fin n → K :=
  fun a => x (Fin.castLE hk a)
/-- 由比值定义cardAux_27。 -/
abbrev cardAux_27 (n s : ℕ) := {I : Finset (Fin n) // I.card = s}
/-- 由equivFinOfCardEq构造cardAux_11。 -/
def cardAux_11 (n s : ℕ) : cardAux_27 n s ≃ Fin (n.choose s) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len, Fintype.card_fin])
/-- 由cardAux_11构造cardFin。 -/
def cardFin (n s : ℕ) (I : Fin (n.choose s)) : Fin s → Fin n :=
  ((cardAux_11 n s).symm I).1.orderEmbOfFin ((cardAux_11 n s).symm I).2
/-- 逐点定义matrixAux_120。 -/
def matrixAux_120 {R : Type} [CommRing R] (s : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n.choose s)) (Fin (n.choose s)) R :=
  fun I J => (M.submatrix (cardFin n s I) (cardFin n s J)).det
/-- 逐点定义dim4。 -/
def dim4 {R : Type} [CommRing R] {s : ℕ} (u : Fin s → Fin n → R) : Fin (n.choose s) → R :=
  fun I => (Matrix.of fun a b => u b (cardFin n s I a)).det
/-- 逐点定义finrankAux_2。 -/
def finrankAux_2 (U : Submodule K (Fin n → K)) : Fin (Module.finrank K U) → Fin n → K :=
  fun j => ((Module.finBasisOfFinrankEq K U rfl j : U) : Fin n → K)
/-- 取affineHeightDim为affHt (dim4 (finrankAux_2 U))。 -/
def affineHeightDim (U : Submodule K (Fin n → K)) : ℝ := affHt (dim4 (finrankAux_2 U))
/-- 逐点定义dimAux_6。 -/
def dimAux_6 {R k : ℕ} (L : Fin R → Fin n → K) (J : Fin k → Fin R) : Fin (n.choose k) → K :=
  dim4 fun a => L (J a)
/-- 由vMembership_5构造submodAux_107。 -/
def submodAux_107 {R k : ℕ} (L : Fin R → Fin n → K) (om : Fin (n.choose k) → K) :
    Submodule K (Fin (n.choose k) → K) := by
  refine { carrier := {vMembership_5 | ∀ J : Fin k → Fin R, dimAux_6 L J ⬝ᵥ om = 0 → dimAux_6 L J ⬝ᵥ vMembership_5 = 0}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }
  ·
    intro p q hp hq J hJA
    simp [dotProduct_add, hp J hJA, hq J hJA]
  ·
    intro J _
    simp
  ·
    intro t p hp J hJA
    simp [dotProduct_smul, hp J hJA]
/-- 要求维数不等。 -/
def IsRigid {R : ℕ} (L : Fin R → Fin n → K) (T : Submodule K (Fin n → K)) : Prop :=
  T ≠ ⊥ ∧ T ≠ ⊤ ∧ submodAux_107 L (dim4 (finrankAux_2 T)) = Submodule.span K {dim4 (finrankAux_2 T)}
end Arithmetic.Roth.Subspace
end
end

/- P.M85490 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix
/-- 要求所需的x存在。 -/
def NumFieldFinitePlaceCond_7 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R)
    (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceAux_42 submoduleZMod_2 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ),
      ∃ (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentLamCond (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b x lam
/-- 要求所需的π存在。 -/
def MatrixEquivCond : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ), ∃ π : Equiv.Perm (Fin n),
    ∀ (k : ℕ) (t : Fin n → ℂ), (∀ i : Fin n, k ≤ i.val → t i = 0) →
      ∀ j : Fin n, k ≤ j.val → ‖(M *ᵥ ∑ i, t i • x i) (π j)‖ ≤
        2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ ∑ l, t l • x l) (π i)‖ else 0
/-- 要求对数的上界。 -/
def NumFieldFinrankCond_30 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IsIntegralHouseCond L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R)
      (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceAux_42 submoduleZMod_2 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentLamCond (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b x lam →
      |(d : ℝ) * Real.log (∏ j, lam j) + infinitePlaceMult_3 (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b| ≤ C n R d * logDiscr_5 K h₁
/-- 要求所需的a存在。 -/
def NumFieldFinrankCond_210 (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ a : K, IsIntegral ℤ a ∧
        ∀ w, ‖ξ w - w.embedding a‖ ≤ Real.exp (C d * (1 + Real.log |(discr K : ℝ)|))
/-- 要求所需的g存在。 -/
def NumFieldFinrankCond_39 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IsIntegralHouseCond L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R)
      (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceAux_42 submoduleZMod_2 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentLamCond (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b x lam →
      ∃ (g : Fin n → Fin n → K) (π : InfinitePlace K → Equiv.Perm (Fin n)),
        (∀ j, g j ∈ weierstrassPE (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a) ∧
        (∀ j, ∃ t : Fin n → K, (∀ i, IsIntegral ℤ (t i)) ∧ (∀ i, j ≤ i → t i = 0) ∧
          g j = x j + ∑ i, t i • x i) ∧
        ∀ w i j, Real.exp (-b w (π w i)) * w (((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).inf w *ᵥ g j) (π w i)) ≤
          Real.exp (C n R d * logDiscr_5 K h₁) * min (lam i) (lam j)
/-- 要求乘积恒等式。 -/
def MatrixMatrixCond_5 : Prop :=
  ∀ (A : Type) [CommRing A] (n s : ℕ) (M N : Matrix (Fin n) (Fin n) A),
    matrixAux_120 s (M * N) = matrixAux_120 s M * matrixAux_120 s N ∧ matrixAux_120 s (1 : Matrix (Fin n) (Fin n) A) = 1 ∧
    ∀ u : Fin s → Fin n → A, dim4 (fun b => M *ᵥ u b) = matrixAux_120 s M *ᵥ dim4 u
/-- 要求P.det的上界。 -/
def AbsValMatrixCond_3 : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ) (s : ℕ) (P : Matrix (Fin s) (Fin s) A)
    (α a b : Fin s → ℝ) (E : ℝ), 0 ≤ E → (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
    (∀ i j, v (P i j) ≤ E * α i * min (a i) (b j)) →
    v P.det ≤ (Nat.factorial s : ℝ) * E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j)
/-- 要求P.det的上界。 -/
def AbsValMaxCond : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ), (∀ p q : A, v (p + q) ≤ max (v p) (v q)) →
    ∀ (s : ℕ) (P : Matrix (Fin s) (Fin s) A) (β : Fin s → ℝ), (∀ i j, v (P i j) ≤ β i) →
      v P.det ≤ ∏ i, β i
/-- 要求所需的ξ存在。 -/
def NumFieldLinearIndependent_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n k : ℕ) (hk : k < n)
    (u : Fin n → Fin n → K), LinearIndependent K u →
    ∃ (ξ : Fin (n.choose (n - k)) → K) (y : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) → K),
      ξ ≠ 0 ∧ affHt ξ = affHt (dim4 (castLEAux u k hk.le)) ∧ LinearIndependent K y ∧
      (∀ c, ξ ⬝ᵥ y c = 0) ∧
      ∀ c, ∃ J : Finset (Fin n), ∃ hJA : J.card = n - k, (∃ i ∈ J, i.val < k) ∧
        y c = dim4 (fun a : Fin (n - k) => u (J.orderEmbOfFin hJA a))
/-- 要求affHt的上界。 -/
def NumFieldFinrankCond_172 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IsIntegralHouseCond L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R)
      (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceAux_42 submoduleZMod_2 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentLamCond (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -infinitePlaceMult_3 (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (logDiscr_5 K h₁ + Real.log (idealAbsNorm T) + S₀) ≤ h →
      affHt (dim4 (castLEAux x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)
/-- 以求和定义kappa37。 -/
def kappa37 (IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ finitePlace_24 : ℕ → ℕ → ℕ → ℕ) (n R d s u : ℕ) : ℕ :=
  (C₃ n R d + finitePlace_24 n R d + 1) * (n + R + 2) ^ 2 * (d + 1) * (n.factorial + 1) * (s + 1) *
    (1 + ∑ k ∈ Finset.range n, IsUnitSubmonoidCond (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u)
/-- 要求kappa37。 -/
def ArithRothCond_15 : Prop :=
  ∀ (IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ finitePlace_24 : ℕ → ℕ → ℕ → ℕ), NumFieldFinrankCond_19 IsUnitSubmonoidCond → NumFieldFinrankCond_30 C₃ →
    NumFieldFinrankCond_39 finitePlace_24 → MatrixMatrixCond_5 → AbsValMatrixCond_3 → AbsValMaxCond → NumFieldLinearIndependent_2 → NumFieldFinrankCond_172 (kappa37 IsUnitSubmonoidCond C₃ finitePlace_24)
/-- 要求submodAux_107恒等式。 -/
def NumFieldFinrankCond_34 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IsIntegralHouseCond L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R)
      (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceAux_42 submoduleZMod_2 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentLamCond (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b x lam →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      (R : ℝ) ^ n * affHt (dim4 (castLEAux x k hk.le)) + C n R d * logDiscr_5 K h₁ <
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      submodAux_107 L (dim4 (castLEAux x k hk.le)) = Submodule.span K {dim4 (castLEAux x k hk.le)}
/-- 要求affineHeightDim的上界。 -/
def NumFieldSubmodCond_13 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K) (h₁ : ℝ),
    IsIntegralHouseCond L h₁ → 0 ≤ h₁ → ∀ T : Submodule K (Fin n → K), IsRigid L T →
      affineHeightDim T ≤ (4 : ℝ) ^ n * n * (h₁ + n)
/-- 要求所需的y存在。 -/
def NumFieldSubmodCond_3 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)), T ≠ ⊤ →
    ∃ y : Fin n → K, y ≠ 0 ∧ (∀ z ∈ T, y ⬝ᵥ z = 0) ∧ affHt y ≤ affineHeightDim T
/-- 要求所需的m存在。 -/
def NumFieldFinrankCond_52 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin R → Fin n → K, ∃ m : Fin R → ℕ, (∀ r, 0 < m r) ∧
      IsIntegralHouseCond (fun r j => (m r : K) * L r j) (C n R d * (1 + listHeight L)) ∧
      ∀ r, Real.log (m r) ≤ C n R d * (1 + listHeight L)
/-- 要求所需的μ存在。 -/
def NumFieldFinrankCond_42 (C : ℕ → ℕ) : Prop :=
  ∀ (n d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin n → K, x ≠ 0 → ∃ μ : K, μ ≠ 0 ∧ (∀ i, IsIntegral ℤ (μ * x i)) ∧
      (∀ w : InfinitePlace K, infiniteNorm w (μ • x) ≤ Real.exp (affHt x + C d * (1 + Real.log |(discr K : ℝ)|))) ∧
      Real.exp (-(C d * (1 + Real.log |(discr K : ℝ)|))) ≤ ∏ᶠ v : FinitePlace K, finiteNorm v (μ • x)
/-- 用幂运算定义kappa38。 -/
def kappa38 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (naturalAux_49 : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  8 * n ^ 2 * (t + 1) *
      ((C₃ n R d + C₇ n R d + naturalAux_49 d + 1) * (Cₛ n R d + 1) * (n + R + 1) * (d + 1) * (R ^ n + 1)) *
      (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) +
    4 ^ n * n * (2 * Cₛ n R d + n + 1)
/-- 要求ArithRothCond_6。 -/
def ArithRothCond_24 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (naturalAux_49 : ℕ → ℕ), NumFieldFinitePlaceCond_7 →
    NumFieldFinrankCond_30 C₃ → NumFieldFinrankCond_34 C₇ → NumFieldSubmodCond_13 → NumFieldSubmodCond_3 → NumFieldFinrankCond_52 Cₛ → NumFieldFinrankCond_42 naturalAux_49 →
    NumFieldFinrankCond_172 G → ArithRothCond_6 (kappa38 G C₃ C₇ Cₛ naturalAux_49)
/-- 要求所需的M存在。 -/
def NumFieldFinrankCond_128 (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ σ : F →+* ℂ,
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsGalois ℚ M) (ι : F →+* M)
      (τ : M →+* ℂ), τ.comp ι = σ ∧ Module.finrank ℚ M ≤ d.factorial ∧
      Real.log |(discr M : ℝ)| ≤ C d * (1 + Real.log |(discr F : ℝ)|)
/-- 要求affHt恒等式。 -/
def NumFieldAffineHeightCond_4 : Prop :=
  ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (ι : F →+* M) (n : ℕ)
    (x : Fin n → F), affHt (fun i => ι (x i)) = affHt x
/-- 要求affHt恒等式。 -/
def NumFieldAffineHeightCond_6 : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (g : M ≃+* M) (n : ℕ) (x : Fin n → M),
    affHt (fun i => g (x i)) = affHt x
/-- 要求所需的z存在。 -/
def NumFieldLogCond_19 : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (n : ℕ) (x : Fin n → ℤ) (y : Fin n → M), y ≠ 0 →
    y ⬝ᵥ (fun i => (x i : M)) = 0 →
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ z ⬝ᵥ x = 0 ∧
      Real.log (arithmeticRoth_4 z) ≤ (Module.finrank ℚ M : ℝ) * affHt y + Real.log (Module.finrank ℚ M)
/-- 以求和定义adjoinMembership。 -/
def adjoinMembership (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  d.factorial * (C d + 1) * (∑ e ∈ Finset.range (d.factorial + 1), A n (R * e) e t) + d.factorial + 1
/-- 要求ArithRothCond_4。 -/
def AdjoinMembershipCond : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ), ArithRothCond_6 A → NumFieldFinrankCond_128 C → NumFieldAffineHeightCond_4 →
    NumFieldAffineHeightCond_6 → NumFieldLogCond_19 → ArithRothCond_4 (adjoinMembership A C)
end Arithmetic.Roth.Subspace
end
end

/- P.M99845 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open Matrix Finset
variable {R : Type} [CommRing R] {n s : ℕ}
/-- 由cardFin推出StrictMono。 -/
theorem strictMonoAux_3 (I : Fin (n.choose s)) : StrictMono (cardFin n s I) := by
  unfold cardFin
  exact (Finset.orderEmbOfFin _ _).strictMono
/-- 由cardFin推出Set.range恒等式。 -/
theorem rangeEqCard_2 (I : Fin (n.choose s)) :
    Set.range (cardFin n s I) = (((cardAux_11 n s).symm I).1 : Set (Fin n)) := by
  unfold cardFin
  exact Finset.range_orderEmbOfFin _ _
/-- 整理多项式得Fin。 -/
theorem detSubmatrix_2 (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
  rw [← det_transpose, transpose_mul, det_apply']
  simp only [Matrix.mul_apply, transpose_apply, prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← det_transpose, det_apply', mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [transpose_apply, submatrix_apply, id, prod_mul_distrib]
  ring
/-- 逐点验证B.submatrix为零。 -/
theorem submatrixEqZero_2 (B : Matrix (Fin n) (Fin s) R)
    {r : Fin s → Fin n} (h : ¬ Function.Injective r) : (B.submatrix r id).det = 0 := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, hNeA⟩ := h
  exact det_zero_of_row_eq hNeA (by funext k; simp [hij])
/-- 整理多项式得和式恒等式。 -/
theorem equivEqSubmatrix (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R)
    (f : Fin s → Fin n) :
    ∑ σ : Equiv.Perm (Fin s), (∏ i, A i (f (σ i))) * (B.submatrix (f ∘ σ) id).det =
      (A.submatrix id f).det * (B.submatrix f id).det := by
  have hs : ∀ σ : Equiv.Perm (Fin s), (B.submatrix (f ∘ σ) id).det =
      Equiv.Perm.sign σ * (B.submatrix f id).det := by
    intro σ
    rw [← det_permute σ (B.submatrix f id), submatrix_submatrix]
    rfl
  have hA : (A.submatrix id f).det =
      ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, A i (f (σ i)) := by
    rw [← det_transpose, det_apply']
    rfl
  simp only [hs]
  rw [hA, sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring
/-- 用外延性验证Function.Injective。 -/
theorem injectiveGt_20 :
    Function.Injective (fun p : Fin (n.choose s) × Equiv.Perm (Fin s) => cardFin n s p.1 ∘ p.2) := by
  rintro ⟨I, σ⟩ ⟨J, τ⟩ h
  simp only at h
  have hr : Set.range (cardFin n s I) = Set.range (cardFin n s J) := by
    rw [← σ.surjective.range_comp (cardFin n s I), ← τ.surjective.range_comp (cardFin n s J), h]
  have hIJ : I = J := by
    apply (cardAux_11 n s).symm.injective
    rw [rangeEqCard_2, rangeEqCard_2] at hr
    exact Subtype.ext (by exact_mod_cast hr)
  subst hIJ
  have hst : σ = τ := by
    ext i
    have hi := congrFun h i
    simp only [Function.comp] at hi
    exact congrArg Fin.val ((strictMonoAux_3 I).injective hi)
  subst hst
  rfl
/-- 逐点验证所需的p存在。 -/
theorem rEq_6 {r : Fin s → Fin n} (hr : Function.Injective r) :
    ∃ p : Fin (n.choose s) × Equiv.Perm (Fin s), cardFin n s p.1 ∘ p.2 = r := by
  classical
  have hc : (Finset.univ.image r).card = s := by
    rw [card_image_of_injective _ hr, card_univ, Fintype.card_fin]
  obtain ⟨I, hI⟩ : ∃ I, (cardAux_11 n s).symm I = ⟨Finset.univ.image r, hc⟩ :=
    ⟨_, Equiv.symm_apply_apply _ _⟩
  have hmem : ∀ i, ∃ j, cardFin n s I j = r i := by
    intro i
    have hri : r i ∈ Set.range (cardFin n s I) := by
      rw [rangeEqCard_2, hI]
      simp
    exact hri
  choose τ hτ using hmem
  have hτi : Function.Injective τ := by
    intro i j hij
    apply hr
    rw [← hτ i, ← hτ j, hij]
  exact ⟨(I, Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτi)), funext fun i => hτ i⟩
/-- 分情形证明乘积恒等式。 -/
theorem detEqSubmatrix (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ I : Fin (n.choose s),
      (A.submatrix id (cardFin n s I)).det * (B.submatrix (cardFin n s I) id).det := by
  rw [detSubmatrix_2]
  symm
  calc ∑ I : Fin (n.choose s),
        (A.submatrix id (cardFin n s I)).det * (B.submatrix (cardFin n s I) id).det
      = ∑ I : Fin (n.choose s), ∑ σ : Equiv.Perm (Fin s),
          (∏ i, A i ((cardFin n s I ∘ σ) i)) * (B.submatrix (cardFin n s I ∘ σ) id).det := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← equivEqSubmatrix A B (cardFin n s I)]
        rfl
    _ = ∑ p : Fin (n.choose s) × Equiv.Perm (Fin s),
          (∏ i, A i ((cardFin n s p.1 ∘ p.2) i)) * (B.submatrix (cardFin n s p.1 ∘ p.2) id).det := by
        rw [Fintype.sum_prod_type]
    _ = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
        refine Fintype.sum_of_injective _ injectiveGt_20 _ _ (fun r hr => ?_) (fun p => rfl)
        by_cases hi : Function.Injective r
        · obtain ⟨p, hp⟩ := rEq_6 hi
          exact absurd ⟨p, hp⟩ hr
        · rw [submatrixEqZero_2 B hi, mul_zero]
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEq_693 (M N : Matrix (Fin n) (Fin n) R) :
    matrixAux_120 s (M * N) = matrixAux_120 s M * matrixAux_120 s N := by
  ext I J
  simp only [matrixAux_120, Matrix.mul_apply]
  rw [submatrix_mul M N _ id _ Function.bijective_id, detEqSubmatrix]
  simp only [submatrix_submatrix, Function.comp_id, Function.id_comp]
/-- 分情形证明matrixAux_120为一。 -/
theorem matrixEqOne_61 : matrixAux_120 s (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  classical
  ext I J
  simp only [matrixAux_120]
  by_cases h : I = J
  · subst h
    have h1 : (1 : Matrix (Fin n) (Fin n) R).submatrix (cardFin n s I) (cardFin n s I) = 1 := by
      ext a b
      simp [Matrix.one_apply, (strictMonoAux_3 I).injective.eq_iff]
    rw [h1, det_one, one_apply_eq]
  · rw [one_apply_ne h]
    have hsub : ¬ Set.range (cardFin n s I) ⊆ Set.range (cardFin n s J) := by
      intro hs
      rw [rangeEqCard_2, rangeEqCard_2, Finset.coe_subset] at hs
      apply h
      apply (cardAux_11 n s).symm.injective
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hs
        (((cardAux_11 n s).symm J).2.trans ((cardAux_11 n s).symm I).2.symm).le)
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.not_subset.mp hsub
    apply det_eq_zero_of_row_eq_zero a
    intro b
    simp only [submatrix_apply]
    exact one_apply_ne fun hab => ha ⟨b, hab.symm⟩
/-- 逐点验证dim4恒等式。 -/
theorem dimEqDet (M : Matrix (Fin n) (Fin n) R) (u : Fin s → Fin n → R) :
    dim4 (fun b => M *ᵥ u b) = matrixAux_120 s M *ᵥ dim4 u := by
  funext I
  have key : dim4 (fun b => M *ᵥ u b) I =
      (M.submatrix (cardFin n s I) id * Matrix.of fun i b => u b i).det := by
    simp only [dim4]
    congr 1
  rw [key, detEqSubmatrix]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [matrixAux_120, dim4, submatrix_submatrix, Function.comp_id, Function.id_comp]
  rfl
/-- 由matrixEq_693推出MatrixMatrixCond_5。 -/
theorem matrixEq_99 : MatrixMatrixCond_5 := fun _ _ _ _ M N =>
  ⟨matrixEq_693 M N, matrixEqOne_61, fun u => dimEqDet M u⟩
end Arithmetic.Roth.Subspace
end
end

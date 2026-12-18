import Mathlib
import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders4

/-
原证明由 Levent Alpöge、匿名合作者与 Claude 完成。
原版 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
原始项目 Arithmetic/project-03/src，节首 P.M 编号对应 P 目录内的原文件。
本版按证明依赖合并文件，重命名并适配 4.36.0，补充中文说明。
完整许可与声明见 AlreadManyFold.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 整理高度不等式中的参数。组合标架估计与降阶步骤，得到高度不等式。通过超滤子极限构造局部标架。 -/

/- P.M30813 -/
section
noncomputable section
namespace Arithmetic.V.RationalAbc
open Module
/-- 用上确界定义 addLeCard。 -/ def addLeCard {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ] (w : AbsoluteValue F ℝ) (A : ι → κ → F) : ℝ :=
  ⨆ f : κ → ι, w (Matrix.of fun b a => A (f b) a).det
open Classical in
/-- 区分条件成立与否，分段定义 evalNeTop。 -/ def evalNeTop {F : Type} [Field F] (w : AbsoluteValue F ℝ) (N : ℝ) : ℝ := if IsNonarchimedean w then 1 else N
/-- 要求存在满足条件的实数 N。 -/ def AbsValMatrixCond_6 : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ],
  ∃ N : ℝ, ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F), 0 < addLeCard w A →
    ∃ (P : Matrix κ κ F) (Q : Matrix κ μ F) (R : Matrix μ μ F) (c : Matrix μ ι F),
      (∀ α a, w ((Matrix.of A * Matrix.fromBlocks P Q 0 R) α a) ≤ 1) ∧ (∀ b α, w (c b α) ≤ evalNeTop w N) ∧
      c * (Matrix.of A * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 1 ∧
      1 ≤ addLeCard w (fun α => A α ∘ .inl) * w P.det ∧ 1 ≤ addLeCard w A * (w P.det * w R.det)
/-- 要求存在满足条件的实数 N。 -/ def AbsValInlCond : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ], ∃ N : ℝ, ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : μ → τ → F)
    (l : τ → ι), 0 < addLeCard w A → (∀ b t, w (c b t) ≤ 1) → (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
    w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * addLeCard w (fun α => A α ∘ .inl) ≤
      evalNeTop w N * addLeCard w A
/-- 要求存在满足条件的实数 N。 -/ def AbsValInlCond_2 : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ], ∃ N : ℝ, ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : τ → F)
    (l r : τ → ι), 0 < addLeCard w A → (∀ t, w (c t) ≤ 1) →
    (∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧ ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) →
    w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det * addLeCard w (fun α => A α ∘ .inl) ^ 2 ≤
      evalNeTop w N * addLeCard w A ^ 2
/-- 要求存在满足条件的实数 N。 -/ def AbsValCond_2 : Prop := ∀ (ι ι' κ κ' μ : Type) [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  [DecidableEq κ] [DecidableEq κ'] [DecidableEq μ], ∃ N : ℝ, ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ)
    (A : ι → κ ⊕ μ → F) (A' : ι' → κ' ⊕ μ → F) (j : ι → ι') (m : κ → κ' → F), 0 < addLeCard w A → 0 < addLeCard w A' →
    (∀ α a', A' (j α) (.inl a') = ∑ a, A α (.inl a) * m a a') → (∀ α b, A' (j α) (.inr b) = A α (.inr b)) →
    addLeCard w A * addLeCard w (fun α => A' α ∘ .inl) ≤ evalNeTop w N * (addLeCard w A' * addLeCard w fun α => A α ∘ .inl)
/-- 要求存在 e 使 (Matrix.of e).det ≠ 0。 -/ def SeminormMatrixCond : Prop := ∀ (r : ℕ) (N : Seminorm ℝ (Fin r → ℝ)) (ε : ℝ), 0 < ε → (∀ x, N x = 0 → x = 0) →
  (∀ θ : Fin r → ℤ, θ ≠ 0 → ∃ x, N x ≤ 1 ∧ ε ≤ |∑ a, θ a * x a|) →
  ∃ e : Fin r → Fin r → ℤ, (Matrix.of e).det ≠ 0 ∧ ∀ b, N (fun a => e b a) ≤ 3 ^ r / ε
/-- 要求存在 B 使 B.det ≠ 0。 -/ def PrimesMatrixCond_10 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (M : Nat.Primes → Matrix κ κ ℚ),
  (Set.range M).Finite → (∀ q, (M q).det ≠ 0) → ∃ B : Matrix κ κ ℚ, B.det ≠ 0 ∧
    ∀ (q : Nat.Primes) a b, padicNorm q ((M q * B) a b) ≤ 1 ∧ padicNorm q ((M q * B)⁻¹ a b) ≤ 1
/-- 规定所列各项基数条件。 -/ def PrimesMatrixCond_4 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (M : Nat.Primes → Matrix κ κ ℚ)
  (M' : Matrix κ κ ℚ) (ε : ℝ), (Set.range M).Finite → (∀ q, (M q).det ≠ 0) → M'.det ≠ 0 → 0 < ε →
  (∃ θ : κ → ℚ, θ ≠ 0 ∧ (∀ (q : Nat.Primes) a, padicNorm q (Matrix.vecMul θ (M q)⁻¹ a) ≤ 1) ∧
    ∀ a, |((Matrix.vecMul θ M'⁻¹ a : ℚ) : ℝ)| ≤ ε) ∨
  ∃ e : Matrix κ κ ℚ, e.det ≠ 0 ∧ (∀ (q : Nat.Primes) a b, padicNorm q ((M q * e) a b) ≤ 1) ∧
    ∀ a b, |(((M' * e) a b : ℚ) : ℝ)| ≤ 3 ^ Fintype.card κ / ε
section
variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
/-- 取值为 ∑ i, g i * (v (f i) / f i)。 -/ def aevalAux_2 (f g : ι → K) (v : Derivation ℚ K K) : K := ∑ i, g i * (v (f i) / f i)
/-- 用有限和定义 submodDerivation。 -/ def submodDerivation (f g : ι → K) (v h : Derivation ℚ K K) : K :=
  ∑ i, (h (g i) * (v (f i) / f i) - v (g i) * (h (f i) / f i))
/-- 规定 ⁅v, h⁆ ∈ W。 -/ def ArithCond_18 (W : Submodule K (Derivation ℚ K K)) : Prop := ∀ v ∈ W, ∀ h ∈ W, ⁅v, h⁆ ∈ W
end
/-- 给出 aevalAux_2 f g ⁅v, h⁆ 的等价表达式。 -/ def CharZeroDerivationCond_3 : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] (f g : ι → K) (v h : Derivation ℚ K K),
  aevalAux_2 f g v = 0 → aevalAux_2 f g h = 0 → aevalAux_2 f g ⁅v, h⁆ = submodDerivation f g v h
/-- 要求存在 r 等，使所列约束同时成立。 -/ def CharZeroSubmodCond_3 : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] (W : Submodule K (Derivation ℚ K K))
  (f g : ι → K), ArithCond_18 W → (∃ i, g i = 1) → (∀ y : ι → K, ∃ v ∈ W, ∀ i, v (f i) / f i = y i) →
  (∀ v ∈ W, (∀ i, v (f i) / f i = 0 ∧ v (g i) = 0) → v = 0) →
  ∃ (r c : ℕ) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ K K), r < Fintype.card ι ∧ c + 2 ≤ 2 * Fintype.card ι ∧
    LinearIndependent K b ∧ Submodule.span K (Set.range b) = W ∧
    ArithCond_18 (Submodule.span K (Set.range fun a => b (.inl (.inl a)))) ∧ (∀ x, aevalAux_2 f g (b (.inl x)) = 0) ∧
    aevalAux_2 f g (b (.inr ())) ≠ 0 ∧ (∀ a x, aevalAux_2 f g ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) ∧
    (Matrix.of fun a a' => aevalAux_2 f g ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0
/-- 规定 AbsValInlCond 等条件。 -/ def ValEqLiftCond : Prop := AbsValMatrixCond_6 → AbsValInlCond ∧ AbsValInlCond_2 ∧ AbsValCond_2
/-- 规定条件 PrimesMatrixCond_4。 -/ def ArithCond_171 : Prop := SeminormMatrixCond → PrimesMatrixCond_10 → PrimesMatrixCond_4
/-- 规定条件 CharZeroSubmodCond_3。 -/ def ArithCond_165 : Prop := CharZeroDerivationCond_3 → CharZeroSubmodCond_3
end Arithmetic.V.RationalAbc
end
end

/- P.M54328 -/
section
noncomputable section
namespace Arithmetic.V.RationalAbc.ModularFormHeights.EquationSystem
open Module
variable {K ι : Type} [Field K] [Fintype ι]
/-- 用有限和定义 toFunMapAdd_46。 -/ def toFunMapAdd_46 (g : ι → K) : (ι → K) →ₗ[K] K where
  toFun y := ∑ i, g i * y i
  map_add' y z := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c y := by simp [Finset.mul_sum, mul_left_comm]
/-- 化简左端为 a j - c * a k。 -/ theorem mulEq_1176 [DecidableEq ι] (a : ι → K) (c : K) (j k : ι) :
    ∑ i, a i * (Pi.single j 1 - c • Pi.single k 1 : ι → K) i = a j - c * a k := by
  simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_comm]
/-- 估计 finrank K (LinearMap.ker φ) 的上界。 -/ theorem finrankLtCard [DecidableEq ι] {φ : (ι → K) →ₗ[K] K} (i : ι) (hφ : φ (Pi.single i 1) ≠ 0) :
    finrank K (LinearMap.ker φ) < Fintype.card ι := by
  have h : LinearMap.ker φ ≠ ⊤ := fun h => hφ (LinearMap.mem_ker.1 (by rw [h]; exact Submodule.mem_top))
  simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_lt h
/-- 用子模定义 isLocalRingMaximalIdeal。 -/ def isLocalRingMaximalIdeal {M : Type} [AddCommGroup M] [Module K M] (H : Submodule K M) (B : M →ₗ[K] M →ₗ[K] K) :
    Submodule K M :=
  { carrier := {u | u ∈ H ∧ ∀ x ∈ H, B u x = 0}
  , add_mem' {u v} hu hvAux := ⟨H.add_mem hu.1 hvAux.1, fun x hx => by simp [hu.2 x hx, hvAux.2 x hx]⟩
    zero_mem' := ⟨H.zero_mem, fun x _ => by simp⟩
    smul_mem' c u hu := ⟨H.smul_mem c hu.1, fun x hx => by simp [hu.2 x hx]⟩ }
/-- 证明两组条件等价。 -/ theorem xMemIdeal {M : Type} [AddCommGroup M] [Module K M] {H : Submodule K M} {B : M →ₗ[K] M →ₗ[K] K} {u : M} :
    u ∈ isLocalRingMaximalIdeal H B ↔ u ∈ H ∧ ∀ x ∈ H, B u x = 0 := Iff.rfl
/-- 证明 isLocalRingMaximalIdeal H B ≤ H。 -/ theorem hBoundAux_7 {M : Type} [AddCommGroup M] [Module K M] (H : Submodule K M) (B : M →ₗ[K] M →ₗ[K] K) :
    isLocalRingMaximalIdeal H B ≤ H := fun _ hu => hu.1
/-- 化简左端为 P。 -/ theorem submodEqP {M κ : Type} [AddCommGroup M] [Module K M] {P : Submodule K M} (b : Basis κ K P) :
    Submodule.span K (Set.range fun a => (b a : M)) = P := by
  rw [show (fun a => (b a : M)) = P.subtype ∘ b from rfl, Set.range_comp, Submodule.span_image, b.span_eq,
    Submodule.map_subtype_top]
variable [CharZero K]
/-- 给出 g * (⁅v, h⁆ f / f) 的等价表达式。 -/ theorem mulEqAdd_166 (f g : K) (v h : Derivation ℚ K K) :
    g * (⁅v, h⁆ f / f) = v (g * (h f / f)) - h (g * (v f / f)) + (h g * (v f / f) - v g * (h f / f)) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · simp only [Derivation.commutator_apply, Derivation.leibniz, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    ring
/-- 给出 aevalAux_2 f g ⁅v, h⁆ 的等价表达式。 -/ theorem aevalEq_452 (f g : ι → K) (v h : Derivation ℚ K K) :
    aevalAux_2 f g ⁅v, h⁆ = v (aevalAux_2 f g h) - h (aevalAux_2 f g v) + submodDerivation f g v h := by
  simp only [aevalAux_2, submodDerivation]
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => mulEqAdd_166 (f i) (g i) v h
/-- 用商定义 derivationAux_125。 -/ def derivationAux_125 (f : ι → K) : Derivation ℚ K K →ₗ[K] ι → K where
  toFun v i := v (f i) / f i
  map_add' v w := by ext i; simp [add_div]
  map_smul' c v := by ext i; simp [mul_div_assoc]
/-- 用导子定义 derivationAux_18。 -/ def derivationAux_18 (g : ι → K) : Derivation ℚ K K →ₗ[K] ι → K where
  toFun v i := v (g i)
  map_add' v w := by ext i; simp
  map_smul' c v := by ext i; simp
/-- 取值为 toFunMapAdd_46 g ∘ₗ derivationAux_125 f。 -/ def derivationAux_26 (f g : ι → K) : Derivation ℚ K K →ₗ[K] K := toFunMapAdd_46 g ∘ₗ derivationAux_125 f
/-- 由定义得 derivationAux_26 f g v = aevalAux_2 f g v。 -/ theorem derivationEqAeval_4 (f g : ι → K) (v : Derivation ℚ K K) : derivationAux_26 f g v = aevalAux_2 f g v := rfl
/-- 用导子定义 derivationAux_28。 -/ def derivationAux_28 (f g : ι → K) : Derivation ℚ K K →ₗ[K] Derivation ℚ K K →ₗ[K] K :=
  LinearMap.mk₂ K (submodDerivation f g)
    (fun v w h => by
      simp only [submodDerivation, add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [submodDerivation, smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun v h k => by
      simp only [submodDerivation, add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [submodDerivation, smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
/-- 给出 derivationAux_28 f g v h 的等价表达式。 -/ theorem derivationEqSubmodDerivation (f g : ι → K) (v h : Derivation ℚ K K) :
    derivationAux_28 f g v h = submodDerivation f g v h := rfl
/-- 给出 derivationAux_28 f g h v 的等价表达式。 -/ theorem derivationEq_42 (f g : ι → K) (v h : Derivation ℚ K K) : derivationAux_28 f g h v = -derivationAux_28 f g v h := by
  simp only [derivationEqSubmodDerivation, submodDerivation, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
/-- 取值为 W ⊓ LinearMap.ker (derivationAux_26 f g)。 -/ def submodDerivation_4 (W : Submodule K (Derivation ℚ K K)) (f g : ι → K) : Submodule K (Derivation ℚ K K) :=
  W ⊓ LinearMap.ker (derivationAux_26 f g)
section Kernel
variable {W : Submodule K (Derivation ℚ K K)} {f g : ι → K}
/-- 证明两组条件等价。 -/ theorem submodDerivationIffAeval {x : Derivation ℚ K K} : x ∈ submodDerivation_4 W f g ↔ x ∈ W ∧ aevalAux_2 f g x = 0 := by
  simp [submodDerivation_4, Submodule.mem_inf, LinearMap.mem_ker, derivationEqAeval_4]
/-- 给出 aevalAux_2 f g ⁅x, y⁆ 的等价表达式。 -/ theorem aevalEqDerivation_6 (bracket : CharZeroDerivationCond_3) {x y : Derivation ℚ K K} (hx : x ∈ submodDerivation_4 W f g)
    (hy : y ∈ submodDerivation_4 W f g) : aevalAux_2 f g ⁅x, y⁆ = derivationAux_28 f g x y :=
  bracket K ι f g x y (submodDerivationIffAeval.1 hx).2 (submodDerivationIffAeval.1 hy).2
/-- 证明 ⁅x, y⁆ ∈ submodDerivation_4 W f g。 -/ theorem submodDerivationMembership (bracket : CharZeroDerivationCond_3) (hW : ArithCond_18 W) {x y : Derivation ℚ K K}
    (hx : x ∈ submodDerivation_4 W f g) (hy : y ∈ submodDerivation_4 W f g) (hxy : derivationAux_28 f g x y = 0) :
    ⁅x, y⁆ ∈ submodDerivation_4 W f g :=
  submodDerivationIffAeval.2 ⟨hW x (submodDerivationIffAeval.1 hx).1 y (submodDerivationIffAeval.1 hy).1,
    by rw [aevalEqDerivation_6 bracket hx hy, hxy]⟩
/-- 证明条件 ArithCond_18。 -/ theorem submodDerivationDerivation (bracket : CharZeroDerivationCond_3) (hW : ArithCond_18 W) :
    ArithCond_18 (isLocalRingMaximalIdeal (submodDerivation_4 W f g) (derivationAux_28 f g)) := by
  intro u hu x hx
  rw [xMemIdeal] at hu hx ⊢
  have tendstoAtTop_26 := submodDerivationMembership bracket hW hu.1 hx.1 (hu.2 x hx.1)
  refine ⟨tendstoAtTop_26, fun y hy => ?_⟩
  have hxy := submodDerivationMembership bracket hW hx.1 hy (hx.2 y hy)
  have huy := submodDerivationMembership bracket hW hu.1 hy (hu.2 y hy)
  rw [← aevalEqDerivation_6 bracket tendstoAtTop_26 hy, lie_lie, ← derivationEqAeval_4, map_sub, derivationEqAeval_4,
    derivationEqAeval_4, aevalEqDerivation_6 bracket hu.1 hxy, aevalEqDerivation_6 bracket hx.1 huy, hu.2 _ hxy,
    hx.2 _ huy, sub_zero]
/-- 证明 u (g j) = 0。 -/ theorem valueEqZero_1123 {i₀ : ι} (hi₀ : g i₀ = 1)
    (hsurj : ∀ y : ι → K, ∃ v ∈ W, ∀ i, v (f i) / f i = y i) {u : Derivation ℚ K K}
    (hu : u ∈ isLocalRingMaximalIdeal (submodDerivation_4 W f g) (derivationAux_28 f g)) (hdu : ∀ i, u (f i) / f i = 0) (j : ι) :
    u (g j) = 0 := by
  classical
  obtain ⟨v, hvW, hvAux⟩ := hsurj (Pi.single j 1 - g j • Pi.single i₀ 1)
  have hvH : v ∈ submodDerivation_4 W f g := submodDerivationIffAeval.2 ⟨hvW, by
    simp only [aevalAux_2, hvAux, mulEq_1176, hi₀, mul_one, sub_self]⟩
  have h := (xMemIdeal.1 hu).2 v hvH
  rw [derivationEqSubmodDerivation, submodDerivation] at h
  simp only [hdu, hvAux, mul_zero, zero_sub, Finset.sum_neg_distrib, neg_eq_zero, mulEq_1176, hi₀,
    Derivation.map_one_eq_zero, sub_zero] at h
  exact h
/-- 证明所列各项导子条件。 -/ theorem finiteDimensionalLtCard {i₀ : ι} (hi₀ : g i₀ = 1) (hsurj : ∀ y : ι → K, ∃ v ∈ W, ∀ i, v (f i) / f i = y i)
    (hinj : ∀ v ∈ W, (∀ i, v (f i) / f i = 0 ∧ v (g i) = 0) → v = 0) :
    FiniteDimensional K (isLocalRingMaximalIdeal (submodDerivation_4 W f g) (derivationAux_28 f g)) ∧
      finrank K (isLocalRingMaximalIdeal (submodDerivation_4 W f g) (derivationAux_28 f g)) < Fintype.card ι := by
  classical
  let R := isLocalRingMaximalIdeal (submodDerivation_4 W f g) (derivationAux_28 f g)
  let S := LinearMap.ker (toFunMapAdd_46 g)
  let φ : R →ₗ[K] S := LinearMap.codRestrict S (derivationAux_125 f ∘ₗ R.subtype) fun x =>
    LinearMap.mem_ker.2 (submodDerivationIffAeval.1 (xMemIdeal.1 x.2).1).2
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : derivationAux_125 f x = 0 := by simpa [φ] using congrArg (fun p : S => (p : ι → K)) hx
    exact Subtype.ext (hinj x (submodDerivationIffAeval.1 (xMemIdeal.1 x.2).1).1 fun i =>
      ⟨congrFun h1 i, valueEqZero_1123 hi₀ hsurj x.2 (fun k => congrFun h1 k) i⟩)
  have := FiniteDimensional.of_injective φ hφ
  exact ⟨inferInstance, (LinearMap.finrank_le_finrank_of_injective hφ).trans_lt
    (finrankLtCard i₀ (by simp [toFunMapAdd_46, Pi.single_apply, hi₀]))⟩
/-- 证明 FiniteDimensional K P 等条件。 -/ theorem finiteDimensionalLeCard_4 {i₀ : ι} (hi₀ : g i₀ = 1)
    (hinj : ∀ v ∈ W, (∀ i, v (f i) / f i = 0 ∧ v (g i) = 0) → v = 0) {P : Submodule K (Derivation ℚ K K)}
    (hP : P ≤ submodDerivation_4 W f g) : FiniteDimensional K P ∧ finrank K P + 2 ≤ 2 * Fintype.card ι := by
  classical
  let S := LinearMap.ker (toFunMapAdd_46 g)
  let T := LinearMap.ker (LinearMap.proj i₀ : (ι → K) →ₗ[K] K)
  let φ : P →ₗ[K] S × T :=
    (LinearMap.codRestrict S (derivationAux_125 f ∘ₗ P.subtype) fun x =>
      LinearMap.mem_ker.2 (submodDerivationIffAeval.1 (hP x.2)).2).prod
    (LinearMap.codRestrict T (derivationAux_18 g ∘ₗ P.subtype) fun x =>
      LinearMap.mem_ker.2 (by simp [derivationAux_18, hi₀]))
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : derivationAux_125 f x = 0 := by simpa [φ] using congrArg (fun p : S × T => (p.1 : ι → K)) hx
    have h2 : derivationAux_18 g x = 0 := by simpa [φ] using congrArg (fun p : S × T => (p.2 : ι → K)) hx
    exact Subtype.ext (hinj x (submodDerivationIffAeval.1 (hP x.2)).1 fun i => ⟨congrFun h1 i, congrFun h2 i⟩)
  have := FiniteDimensional.of_injective φ hφ
  refine ⟨inferInstance, ?_⟩
  have h := LinearMap.finrank_le_finrank_of_injective hφ
  rw [Module.finrank_prod] at h
  have hS : finrank K S < Fintype.card ι := finrankLtCard (φ := toFunMapAdd_46 g) i₀ (by simp [toFunMapAdd_46, Pi.single_apply, hi₀])
  have hT : finrank K T < Fintype.card ι := finrankLtCard (φ := (LinearMap.proj i₀ : (ι → K) →ₗ[K] K)) i₀ (by simp)
  omega
/-- 证明左端非零。 -/ theorem matNeZero4 (bracket : CharZeroDerivationCond_3) {C : Submodule K (Derivation ℚ K K)} (hC : C ≤ submodDerivation_4 W f g)
    (hdisj : Disjoint (isLocalRingMaximalIdeal (submodDerivation_4 W f g) (derivationAux_28 f g)) C)
    (hsup : submodDerivation_4 W f g ≤ isLocalRingMaximalIdeal (submodDerivation_4 W f g) (derivationAux_28 f g) ⊔ C) {c : ℕ}
    {h : Fin c → Derivation ℚ K K} (hh : LinearIndependent K h) (hspanA : Submodule.span K (Set.range h) = C) :
    (Matrix.of fun a a' => aevalAux_2 f g ⁅h a, h a'⁆).det ≠ 0 := by
  have hmem : ∀ a, h a ∈ C := fun a => hspanA ▸ Submodule.subset_span (Set.mem_range_self a)
  intro hdetAux
  obtain ⟨z, hz, hzMImpl⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdetAux
  have hxC : ∑ a, z a • h a ∈ C := C.sum_mem fun a _ => C.smul_mem _ (hmem a)
  have hxh : ∀ a', derivationAux_28 f g (∑ a, z a • h a) (h a') = 0 := by
    intro a'
    have hcol : ∑ a, z a * aevalAux_2 f g ⁅h a, h a'⁆ = 0 := by
      simpa [Matrix.vecMul, dotProduct] using congrFun hzMImpl a'
    calc derivationAux_28 f g (∑ a, z a • h a) (h a') = ∑ a, z a * derivationAux_28 f g (h a) (h a') := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = ∑ a, z a * aevalAux_2 f g ⁅h a, h a'⁆ := Finset.sum_congr rfl fun a _ => by
          rw [aevalEqDerivation_6 bracket (hC (hmem a)) (hC (hmem a'))]
      _ = 0 := hcol
  have hLinearMapEq_12 : C ≤ LinearMap.ker (derivationAux_28 f g (∑ a, z a • h a)) :=
    hspanA ▸ Submodule.span_le.2 (Set.range_subset_iff.2 hxh)
  have hxR : ∑ a, z a • h a ∈ isLocalRingMaximalIdeal (submodDerivation_4 W f g) (derivationAux_28 f g) := by
    refine xMemIdeal.2 ⟨hC hxC, fun y hy => ?_⟩
    obtain ⟨r, hr, y', hy', rfl⟩ := Submodule.mem_sup.1 (hsup hy)
    rw [map_add, derivationEq_42 f g r, (xMemIdeal.1 hr).2 _ (hC hxC), neg_zero, zero_add]
    exact LinearMap.mem_ker.1 (hLinearMapEq_12 hy')
  exact hz (funext (Fintype.linearIndependent_iff.1 hh z (Submodule.disjoint_def.1 hdisj _ hxR hxC)))
end Kernel
end Arithmetic.V.RationalAbc.ModularFormHeights.EquationSystem
namespace Arithmetic.V.RationalAbc.ModularFormHeights
open Module Arithmetic.V.RationalAbc.ModularFormHeights.EquationSystem
/-- 证明条件 CharZeroDerivationCond_3。 -/ theorem aevalEqMapZero : CharZeroDerivationCond_3 := by
  intro K ι _ _ _ f g v h hvAux hh
  rw [aevalEq_452, hvAux, hh, map_zero, map_zero, sub_zero, zero_add]
/-- 证明条件 ArithCond_165。 -/ theorem bracketHsurj : ArithCond_165 := by
  intro bracket K ι _ _ _ W f g hW ⟨i₀, hi₀⟩ hsurj hinj
  classical
  obtain ⟨hFinitePlaceEq_4, hHsurj⟩ := finiteDimensionalLtCard hi₀ hsurj hinj
  set H := submodDerivation_4 W f g
  set R := isLocalRingMaximalIdeal H (derivationAux_28 f g)
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (R.comap H.subtype)
  set C := q.map H.subtype
  have hCLeH_2 : C ≤ H := Submodule.map_subtype_le H q
  have nhdsAux : R ≤ H := hBoundAux_7 H _
  have hHW : H ≤ W := fun x hx => (submodDerivationIffAeval.1 hx).1
  have hdisj : Disjoint R C := by
    rw [Submodule.disjoint_def]
    rintro _ hxR ⟨y, hyqImpl, rfl⟩
    have : y = 0 := Submodule.disjoint_def.1 hq.disjoint y hxR hyqImpl
    simp [this]
  have hsup : H ≤ R ⊔ C := by
    intro x hx
    have hmem : (⟨x, hx⟩ : H) ∈ R.comap H.subtype ⊔ q := hq.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hmem
    exact Submodule.mem_sup.2 ⟨a, ha, b, ⟨b, hb, rfl⟩, by rw [← Submodule.coe_add, hab]⟩
  obtain ⟨connectedComponentInAux_3, hBracket_2⟩ := finiteDimensionalLeCard_4 hi₀ hinj hCLeH_2
  obtain ⟨e, heW, he⟩ := hsurj (Pi.single i₀ 1)
  have hScEq_10 : aevalAux_2 f g e = 1 := by
    simp only [aevalAux_2, he]
    simp [Pi.single_apply, hi₀]
  have he0 : e ≠ 0 := by
    rintro rfl
    simp [aevalAux_2] at hScEq_10
  let hAckBound := Module.finBasis K R
  let boundedDegreeMvPoly_6 := Module.finBasis K C
  let u : Fin (finrank K R) → Derivation ℚ K K := fun a => hAckBound a
  let w : Fin (finrank K C) → Derivation ℚ K K := fun a => boundedDegreeMvPoly_6 a
  have hu : Submodule.span K (Set.range u) = R := submodEqP hAckBound
  have hw : Submodule.span K (Set.range w) = C := submodEqP boundedDegreeMvPoly_6
  have hFinrankEqMemRange : ∀ a, u a ∈ R := fun a => (hAckBound a).2
  have hmemC : ∀ a, w a ∈ C := fun a => (boundedDegreeMvPoly_6 a).2
  have hmemH : ∀ x, Sum.elim u w x ∈ H := by
    rintro (a | a)
    exacts [nhdsAux (hFinrankEqMemRange a), hCLeH_2 (hmemC a)]
  have hLinearIndependentEq_18 : LinearIndependent K u := hAckBound.linearIndependent.map' R.subtype R.ker_subtype
  have hLinearIndependentEq_10 : LinearIndependent K w := boundedDegreeMvPoly_6.linearIndependent.map' C.subtype C.ker_subtype
  have hSubmodEq_105 : Submodule.span K (Set.range (Sum.elim u w)) = R ⊔ C := by
    rw [Set.Sum.elim_range, Submodule.span_union, hu, hw]
  have hDisjointEqBy_6 : Disjoint (R ⊔ C) (Submodule.span K {e}) := by
    rw [Submodule.disjoint_def]
    intro x hx hxe
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hxe
    have h0 := (submodDerivationIffAeval.1 (sup_le nhdsAux hCLeH_2 hx)).2
    rw [← derivationEqAeval_4, map_smul, derivationEqAeval_4, hScEq_10, smul_eq_mul, mul_one] at h0
    rw [h0, zero_smul]
  refine ⟨finrank K R, finrank K C, Sum.elim (Sum.elim u w) fun _ => e, hHsurj, hBracket_2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (hLinearIndependentEq_18.sum_type hLinearIndependentEq_10 (by rw [hu, hw]; exact hdisj)).sum_type (linearIndependent_unique_iff.2 he0) ?_
    rw [hSubmodEq_105, Set.range_const]
    exact hDisjointEqBy_6
  · rw [Set.Sum.elim_range, Submodule.span_union, hSubmodEq_105, Set.range_const]
    refine le_antisymm (sup_le (sup_le (nhdsAux.trans hHW) (hCLeH_2.trans hHW))
      (Submodule.span_le.2 (Set.singleton_subset_iff.2 heW))) fun x hx => ?_
    have hxH : x - aevalAux_2 f g x • e ∈ H := submodDerivationIffAeval.2 ⟨W.sub_mem hx (W.smul_mem _ heW), by
      rw [← derivationEqAeval_4, map_sub, map_smul, derivationEqAeval_4, derivationEqAeval_4, hScEq_10, smul_eq_mul, mul_one,
        sub_self]⟩
    have hsum := Submodule.add_mem_sup (hsup hxH)
      (Submodule.mem_span_singleton.2 ⟨aevalAux_2 f g x, rfl⟩ : aevalAux_2 f g x • e ∈ Submodule.span K {e})
    simpa using hsum
  · show ArithCond_18 (Submodule.span K (Set.range u))
    rw [hu]
    exact submodDerivationDerivation bracket hW
  · intro x
    exact (submodDerivationIffAeval.1 (hmemH x)).2
  · show aevalAux_2 f g e ≠ 0
    rw [hScEq_10]
    exact one_ne_zero
  · intro a x
    exact (aevalEqDerivation_6 bracket (nhdsAux (hFinrankEqMemRange a)) (hmemH x)).trans ((xMemIdeal.1 (hFinrankEqMemRange a)).2 _ (hmemH x))
  · exact matNeZero4 bracket hCLeH_2 hdisj hsup hLinearIndependentEq_10 hw
end Arithmetic.V.RationalAbc.ModularFormHeights
end
end

/- P.M91750 -/
section
noncomputable section
namespace Arithmetic.V.RationalAbc.ModularFormHeights
open Matrix
/-- 证明 padicNorm p (∑ i ∈ s, F i) ≤ 1。 -/ private lemma padicNormLeOne_9 (p : Nat.Primes) {α : Type*} (s : Finset α) (F : α → ℚ)
    (h : ∀ i ∈ s, padicNorm p (F i) ≤ 1) : padicNorm p (∑ i ∈ s, F i) ≤ 1 := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · exact padicNorm.sum_le hs h
/-- 证明 padicNorm p ((z : ℚ) * x) ≤ 1。 -/ private lemma padicNormLeOne_10 (p : Nat.Primes) (z : ℤ) {x : ℚ} (hx : padicNorm p x ≤ 1) :
    padicNorm p ((z : ℚ) * x) ≤ 1 := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  rw [padicNorm.mul]
  calc padicNorm p (z : ℚ) * padicNorm p x ≤ 1 * 1 := mul_le_mul (padicNorm.of_int z) hx (padicNorm.nonneg _) zero_le_one
    _ = 1 := one_mul 1
/-- 证明条件 ArithCond_171。 -/ theorem transferLattice : ArithCond_171 := by
  intro transfer lattice κ _ _ M M' ε hfin hdetAux hdet' hε
  obtain ⟨B, hB, hQExpansionEq⟩ := lattice κ M hfin hdetAux
  set r := Fintype.card κ
  let σ : κ ≃ Fin r := Fintype.equivFin κ
  let C : Matrix κ κ ℝ := (M' * B).map (Rat.cast : ℚ → ℝ)
  have hCB : IsUnit (M' * B).det := by
    rw [det_mul]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero hdet' hB)
  have hC : IsUnit C.det := by
    have h : C.det = (((M' * B).det : ℚ) : ℝ) := (RingHom.map_det (Rat.castHom ℝ) (M' * B)).symm
    rw [h]; exact isUnit_iff_ne_zero.mpr (Rat.cast_ne_zero.mpr hCB.ne_zero)
  let L : (Fin r → ℝ) →ₗ[ℝ] (κ → ℝ) := C.mulVecLin ∘ₗ LinearMap.funLeft ℝ ℝ σ
  let N : Seminorm ℝ (Fin r → ℝ) := (normSeminorm ℝ (κ → ℝ)).comp L
  have hN : ∀ x, N x = ‖C *ᵥ (x ∘ σ)‖ := fun x => rfl
  have hXEq_2 : ∀ x, N x = 0 → x = 0 := by
    intro x hx
    rw [hN, norm_eq_zero] at hx
    have h1 : x ∘ σ = 0 := by
      have h2 := congrArg (fun v => C⁻¹ *ᵥ v) hx
      simpa [mulVec_mulVec, nonsing_inv_mul _ hC] using h2
    funext i
    simpa using congrFun h1 (σ.symm i)
  by_cases hallAux : ∀ θ : Fin r → ℤ, θ ≠ 0 → ∃ x, N x ≤ 1 ∧ ε ≤ |∑ a, θ a * x a|
  · right
    obtain ⟨e, he, heN⟩ := transfer r N ε hε hXEq_2 hallAux
    let E : Matrix κ κ ℚ := fun a b => (e (σ b) (σ a) : ℚ)
    refine ⟨B * E, ?_, ?_, ?_⟩
    · have hE : E.det ≠ 0 := by
        have h1 : E = ((Matrix.of e).transpose.map (Int.cast : ℤ → ℚ)).submatrix σ σ := by
          ext a b; simp [E]
        have h2 : ((Matrix.of e).transpose.map (Int.cast : ℤ → ℚ)).det = (((Matrix.of e).transpose.det : ℤ) : ℚ) :=
          (RingHom.map_det (Int.castRingHom ℚ) _).symm
        rw [h1, det_submatrix_equiv_self, h2, det_transpose]
        exact_mod_cast he
      rw [det_mul]; exact mul_ne_zero hB hE
    · intro q a b
      rw [← Matrix.mul_assoc, Matrix.mul_apply]
      refine padicNormLeOne_9 q _ _ fun c _ => ?_
      show padicNorm q ((M q * B) a c * (e (σ b) (σ c) : ℚ)) ≤ 1
      rw [mul_comm]; exact padicNormLeOne_10 q _ (hQExpansionEq q a c).1
    · intro a b
      have key : (((M' * (B * E)) a b : ℚ) : ℝ) = (C *ᵥ ((fun i => (e (σ b) i : ℝ)) ∘ σ)) a := by
        rw [← Matrix.mul_assoc, Matrix.mul_apply]
        simp [C, E, mulVec, dotProduct]
      rw [key]
      calc |(C *ᵥ ((fun i => (e (σ b) i : ℝ)) ∘ σ)) a|
          = ‖(C *ᵥ ((fun i => (e (σ b) i : ℝ)) ∘ σ)) a‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖C *ᵥ ((fun i => (e (σ b) i : ℝ)) ∘ σ)‖ := norm_le_pi_norm _ a
        _ = N (fun i => (e (σ b) i : ℝ)) := (hN _).symm
        _ ≤ 3 ^ r / ε := heN (σ b)
  · left
    push Not at hallAux
    obtain ⟨valueNeZero_6, hValuePos_26, finsuppSingle_53⟩ := hallAux
    let t : κ → ℚ := fun c => (valueNeZero_6 (σ c) : ℚ)
    have hBuImpl : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
    refine ⟨vecMul t B⁻¹, ?_, ?_, ?_⟩
    · intro h0
      apply hValuePos_26
      have ht : t = 0 := by
        have h1 := congrArg (fun v => vecMul v B) h0
        simpa [vecMul_vecMul, nonsing_inv_mul _ hBuImpl] using h1
      funext i
      have h2 := congrFun ht (σ.symm i)
      simpa [t] using h2
    · intro q a
      rw [vecMul_vecMul, ← Matrix.mul_inv_rev]
      simp only [vecMul, dotProduct]
      refine padicNormLeOne_9 q _ _ fun c _ => ?_
      exact padicNormLeOne_10 q _ (hQExpansionEq q c a).2
    · intro a
      rw [vecMul_vecMul, ← Matrix.mul_inv_rev]
      set D := (M' * B)⁻¹ with hD
      let x : Fin r → ℝ := fun i => (D (σ.symm i) a : ℝ)
      have hx : N x ≤ 1 := by
        rw [hN]
        have h1 : C *ᵥ (x ∘ σ) = fun c => (((1 : Matrix κ κ ℚ) c a : ℚ) : ℝ) := by
          funext c
          have h2 : (M' * B) * D = 1 := mul_nonsing_inv _ hCB
          rw [← h2, Matrix.mul_apply]
          simp [C, x, mulVec, dotProduct]
        rw [h1]
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c => ?_
        rw [Real.norm_eq_abs, Matrix.one_apply]
        split_ifs <;> simp
      have hsum : ∑ i, (valueNeZero_6 i : ℝ) * x i = ((vecMul t D a : ℚ) : ℝ) := by
        rw [← Equiv.sum_comp σ (fun i => (valueNeZero_6 i : ℝ) * x i)]
        simp [t, x, vecMul, dotProduct]
      rw [← hsum]
      exact (finsuppSingle_53 x hx).le
end Arithmetic.V.RationalAbc.ModularFormHeights
end
end

/- P.M59558 -/
section
noncomputable section
namespace Corollaries.LaplacianWNonnegTheory
open Real Finset
/-- 要求存在 ω₁ 等，使所列约束同时成立。 -/ def LinearIndependentCond_6 (S : Finset (ℤ × ℤ)) : Prop :=
  ∃ (ω₁ ω₂ c : ℂ) (R : ℝ), LinearIndependent ℝ ![ω₁, ω₂] ∧ ∀ ξ ∈ S, ‖ξ.1 * ω₁ + ξ.2 * ω₂ - c‖ = R
/-- 用有限和定义 ballDetEq。 -/ def ballDetEq (l : ℕ) (S : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℝ) : ℝ :=
  ∑ x ∈ Fintype.piFinset fun _ : Fin l => S, ∑ y ∈ Fintype.piFinset fun _ : Fin l => S with ∑ i, x i = ∑ i, y i,
    (∏ i, b (x i)) * ∏ i, b (y i)
/-- 用有限和定义 expAux_99。 -/ def expAux_99 (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ :=
  ∑ ξ ∈ S, a ξ * Complex.exp (2 * π * Complex.I * (ξ.1 * x + ξ.2 * y))
/-- 用积分定义 hermiteAux_4。 -/ def hermiteAux_4 (p : ℝ) (f : ℝ → ℝ → ℂ) : ℝ := ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ‖f x y‖ ^ p
/-- 限制 ballDetEq l S b 的上界。 -/ def CorollariesCond_432 (K : ℕ → ℕ) : Prop := ∀ (l : ℕ) (S : Finset (ℤ × ℤ)), LinearIndependentCond_6 S → ∀ b : ℤ × ℤ → ℝ,
  (∀ ξ, 0 ≤ b ξ) → ballDetEq l S b ≤ K l * (∑ ξ ∈ S, b ξ ^ 2) ^ l
/-- 限制 hermiteAux_4 p (expAux_99 S a) 的上界。 -/ def ExpCond_30 (K : ℕ → ℕ) : Prop := ∀ (l : ℕ) (p : ℝ), 0 ≤ p → p ≤ 2 * l → ∀ S : Finset (ℤ × ℤ), LinearIndependentCond_6 S →
  ∀ a : ℤ × ℤ → ℂ, hermiteAux_4 p (expAux_99 S a) ≤ K l * (∑ ξ ∈ S, ‖a ξ‖ ^ 2) ^ (p / 2)
open Laplacian in
/-- 规定给定的积界。 -/ def LinearIndependentContDiffCond (K : ℕ → ℕ) : Prop := ∀ (l : ℕ) (p : ℝ), 0 ≤ p → p ≤ 2 * l → ∀ ω₁ ω₂ : ℂ,
  LinearIndependent ℝ ![ω₁, ω₂] → ∀ (F : ℂ → ℂ) (e : ℂ), ContDiff ℝ 2 F →
    (∀ z, F (z + ω₁) = F z ∧ F (z + ω₂) = F z) → (∀ z, (Δ F) z = e * F z) →
      hermiteAux_4 p (fun x y => F (x * ω₁ + y * ω₂)) ≤ K l * hermiteAux_4 2 (fun x y => F (x * ω₁ + y * ω₂)) ^ (p / 2)
end Corollaries.LaplacianWNonnegTheory
end
end

/- P.M39135 -/
section
noncomputable section
namespace Corollaries.LaplacianWNonnegTheory
open Finset NumberField IsDedekindDomain
section MvPolyNumFieldCond
variable {K ι : Type} [Fintype ι]
/-- 取值为 ∑ u ∈ Y, b u ^ 2。 -/ def mass (b : K → ℝ) (Y : Finset K) : ℝ := ∑ u ∈ Y, b u ^ 2
/-- 取值为 ∑ i, mass (b i) Y。 -/ def disjointUnionA (b : ι → K → ℝ) (Y : Finset K) : ℝ := ∑ i, mass (b i) Y
/-- 取值为 ∑ z ∈ Z, ∏ i, b i (z i)。 -/ def expBd (b : ι → K → ℝ) (Z : Finset (ι → K)) : ℝ := ∑ z ∈ Z, ∏ i, b i (z i)
/-- 规定所列各项条件。 -/ def Filter2 (A : Finset K) (b : ι → K → ℝ) : Prop := ∀ i, (∀ u, 0 ≤ b i u) ∧ mass (b i) A ≤ 1
/-- 规定 expBd b Z ≤ L * ∏ i, √(mass (b i) A)。 -/ def ContDiffOnContinuousOnCond (A : Finset K) (Z : Finset (ι → K)) (L : ℝ) : Prop :=
  ∀ b : ι → K → ℝ, (∀ i u, 0 ≤ b i u) → expBd b Z ≤ L * ∏ i, √(mass (b i) A)
variable [AddCommGroup K]
/-- 规定所列各项有限和条件。 -/ def WNonnegCond (A : Finset K) (Z : Finset (ι → K)) : Prop := ∀ z ∈ Z, (∀ i, z i ∈ A) ∧ ∑ i, z i = 0
/-- 规定 0 ≤ M 等条件。 -/ def NumRk5 (n : ℕ) (A : Finset K) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ Z : Finset (ι → K), WNonnegCond A Z → ContDiffOnContinuousOnCond A Z M
open Classical in
/-- 用有限和定义 fixCut。 -/ def fixCut (A : Finset K) (b : ι → K → ℝ) (s : K) : ℝ :=
  expBd b {x ∈ Fintype.piFinset fun _ => A | ∑ i, x i = s}
/-- 规定 ∑ i ∈ τ, z i 非零。 -/ def WNonnegCond_2 (l : ℕ) (z : ι → K) : Prop := ∀ τ : Finset ι, #τ = l → ∑ i ∈ τ, z i ≠ 0
end MvPolyNumFieldCond
/-- 取值为 ∑ c with χ c u ≠ χ c u', ω c。 -/ def wNonneg {α C : Type} [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (u u' : α) : ℝ := ∑ c with χ c u ≠ χ c u', ω c
/-- 用积分定义 genFinsuppMembership_2。 -/ def genFinsuppMembership_2 (f : ℝ → ℝ → ℂ) (ξ : ℤ × ℤ) : ℂ := ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
  f x y * Complex.exp (-(2 * Real.pi * Complex.I * (ξ.1 * x + ξ.2 * y)))
variable {K : Type} [Field K]
/-- 取值为 -WithZero.log (v x)。 -/ def valIdL (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) : ℤ := -WithZero.log (v x)
/-- 用整数阶数定义 stepBd2。 -/ def stepBd2 (v : Valuation K (WithZero (Multiplicative ℤ))) (t t' : K) : ℤ :=
  max 0 (max (valIdL v (t - 1)) (valIdL v (t' - 1)))
/-- 汇集 P、val 等数据。 -/ structure CountableCardCond (K : Type) [Field K] : Type 1 where
  P : Type
  [fintype : Fintype P]
  val : P → Valuation K (WithZero (Multiplicative ℤ))
  w : P → ℝ
  w_nonneg : ∀ p, 0 ≤ w p
  grpOver : K →+* K
  Γ : Set K
  hGrpOverEqOne : ∀ u ∈ Γ, u * grpOver u = 1
  div_mem : ∀ u ∈ Γ, ∀ u' ∈ Γ, u / u' ∈ Γ
/-- 取结构投影的类型，供下列实例使用。 -/ private abbrev projectionType39135 {T : Sort*} (_ : T) := T
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection39135Aux1Part0 : projectionType39135 @CountableCardCond.fintype := @CountableCardCond.fintype
namespace CountableCardCond
variable (X : CountableCardCond K)
/-- 取值为 ∑ p, (|valIdL (X.val p) u| : ℤ) * X.w p。 -/ def size (u : K) : ℝ := ∑ p, (|valIdL (X.val p) u| : ℤ) * X.w p
/-- 取值为 ∑ i, X.size (z i)。 -/ def computableGt_3 {ι : Type} [Fintype ι] (z : ι → K) : ℝ := ∑ i, X.size (z i)
/-- 取值为 ∑ i, X.size (z i / o)。 -/ def cardBd {ι : Type} [Fintype ι] (o : K) (z : ι → K) : ℝ := ∑ i, X.size (z i / o)
open Classical in
/-- 用整数阶数定义 mvP4。 -/ def mvP4 (S : Finset X.P) (σ u : K) (p : X.P) : ℤ :=
  stepBd2 (X.val p) (u / σ) (u * X.grpOver σ) -
    if p ∉ S ∧ valIdL (X.val p) σ = 0 ∧ valIdL (X.val p) (X.grpOver σ) = 0 ∧
      (valIdL (X.val p) u ≠ 0 ∨ stepBd2 (X.val p) (u / σ) (u * X.grpOver σ) ≠ 0) then 1 else 0
/-- 取值为 ∑ p, X.mvP4 S σ u p * X.w p。 -/ def inlGt (S : Finset X.P) (σ u : K) : ℝ := ∑ p, X.mvP4 S σ u p * X.w p
open Classical in
/-- 用有限和定义 prodSubms3。 -/ def prodSubms3 {ι : Type} (S : Finset X.P) (I : Finset ι) (z : ι → K) : ℝ :=
  ∑ p with p ∉ S ∧ ∀ i ∈ I, valIdL (X.val p) (z i) ≠ 0, X.w p
/-- 用积定义 wtFilt。 -/ def wtFilt (A : Finset K) (r : ℕ) (V : ℝ) : Finset K := {u ∈ A | V ≤ r * X.size u ∧ X.size u < 2 * V}
/-- 规定所列各项基数条件。 -/ def FewOptimal (q B : ℕ) : Prop := (∀ U : Finset K, (∀ u ∈ U, u ∈ X.Γ ∧ X.size u ≤ q) → #U ≤ B) ∧
  ∀ (V : ℝ) (S : Finset X.P) (ι : Type) (τ : Finset ι) (z : ι → K) (U : Finset K), 1 ≤ V → ∑ p ∈ S, X.w p ≤ q * V →
    #τ ≤ q → (∀ i ∈ τ, z i ∈ X.Γ ∧ X.size (z i) ≤ 2 * V) → ∑ i ∈ τ, z i ≠ 0 →
    (∀ u ∈ U, u ∈ X.Γ ∧ X.size u ≤ 2 * V ∧ (u = ∑ i ∈ τ, z i ∨ V ≤ q * X.inlGt S (∑ i ∈ τ, z i) u)) → #U ≤ B
/-- 汇集 mem、neg 等数据。 -/ structure UFZero (A : Finset K) (l q B : ℕ) (M M₀ : ℝ) : Prop where
  mem : ∀ u ∈ A, u ∈ X.Γ
  neg : ∀ u ∈ A, -u ∈ A
  two_le : 2 ≤ l
  bound : NumRk5 (2 * l) A M
  lower : NumRk5 (2 * l - 2) A M₀
  mvPLeRk : X.FewOptimal q B
end CountableCardCond
/-- 规定 0 < ρ 等条件。 -/ def DepthSizeDepthCond (n ρ r t q : ℕ) : Prop := 0 < ρ ∧ 4 * ρ * n ^ 5 * 2 ^ n ≤ r ∧ 0 < t ∧ 2 * n * t ^ 2 ≤ q ∧ r ≤ q
/-- 用幂定义 arithmeticSupportCard。 -/ def arithmeticSupportCard (n r t B : ℕ) (M M₀ : ℝ) : ℝ := 2 * n ^ 3 * r / t * M + n ^ 3 * 2 ^ n * √(B * M₀ * M)
/-- 取值为 Real.log (Ideal.absNorm p.asIdeal)。 -/ def logNorm [NumberField K] (p : HeightOneSpectrum (𝓞 K)) : ℝ := Real.log (Ideal.absNorm p.asIdeal)
/-- 用赋值定义 valuationNormFinrank。 -/ def valuationNormFinrank [NumberField K] (grpOver : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))) : CountableCardCond K where
  P := Q
  val p := p.1.valuation K
  w p := logNorm p.1
  w_nonneg _ := Real.log_natCast_nonneg _
  grpOver := grpOver
  Γ := {u | u * grpOver u = 1 ∧ (∀ v : InfinitePlace K, v u = 1) ∧ ∀ p ∉ Q, p.valuation K u = 1}
  hGrpOverEqOne _ h := h.1
  div_mem u h u' h' := ⟨by rw [map_div₀, div_mul_div_comm, h.1, h'.1, div_one],
    fun v => by rw [map_div₀, h.2.1, h'.2.1, div_one], fun p hp => by rw [map_div₀, h.2.2 p hp, h'.2.2 p hp, div_one]⟩
open Classical in
/-- 以 E 作为有限和的上界。 -/ def NumFieldInfinitePlaceCond_2 [NumberField K] {k : ℕ} (s a : K) (t : Fin k → K) (E : ℝ) : Prop :=
  ∀ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p ∉ Q, p.valuation K s = 1 ∧ ∀ j, p.valuation K (t j) = 1) →
    ∑ p ∈ Q, ((∑ j, stepBd2 (p.valuation K) (t j) (a * t j)) - if p.valuation K s ≠ 1 ∨ ∃ j,
      p.valuation K (t j) ≠ 1 ∨ stepBd2 (p.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) * logNorm p ≤ E
/-- 用对数高度定义 leTransZeroLeOne_2。 -/ def leTransZeroLeOne_2 [NumberField K] {k : ℕ} (s a : K) (t : Fin k → K) : ℝ := Height.logHeight₁ s + Height.logHeight₁ a +
  ∑ j, (Height.logHeight₁ (t j) + Height.logHeight₁ (t j - 1) + Height.logHeight₁ (a * t j - 1))
end Corollaries.LaplacianWNonnegTheory
end
end

/- P.M49046 -/
section
noncomputable section
namespace Corollaries.LaplacianWNonnegTheory
open Finset Fintype
/-- 逐一检验参数所需的条件。 -/ def SpaceContinuousOnCond : Prop := ∀ (K ι : Type) [Fintype ι] (A : Finset K) (Z : Finset (ι → K)) (L : ℝ),
  ((∀ z ∈ Z, ∀ i, z i ∈ A) → (∀ b, Filter2 A b → expBd b Z ≤ L) → ContDiffOnContinuousOnCond A Z L) ∧
  (ContDiffOnContinuousOnCond A Z L → 0 ≤ L → ∀ b, Filter2 A b → ∀ (I : Finset ι) (Y : Finset K), Y ⊆ A →
    (∀ z ∈ Z, ∀ i ∈ I, z i ∈ Y) → expBd b Z ≤ L * √(disjointUnionA b Y) ^ #I)
/-- 规定 NumRk5 2 A 1 等条件。 -/ def CorollariesCond_471 : Prop := ∀ (K : Type) [AddCommGroup K] (A : Finset K),
  NumRk5 2 A 1 ∧ ∀ n, ∃ M, NumRk5 n A M ∧ ∀ M', NumRk5 n A M' → M ≤ M'
/-- 限制 ∑ s ∈ T, fixCut A b s ^ 2 的上界。 -/ def FrameDerivationCond_2 : Prop := ∀ (K κ : Type) [AddCommGroup K] [Fintype κ] (A : Finset K) (M : ℝ), (∀ u ∈ A, -u ∈ A) →
  NumRk5 (2 * card κ) A M → ∀ b : κ → K → ℝ, (∀ i u, 0 ≤ b i u) → ∀ T : Finset K,
    ∑ s ∈ T, fixCut A b s ^ 2 ≤ M * ∏ i, mass (b i) A
/-- 规定符合约束的对象存在。 -/ def CardCond_69 : Prop := ∀ (K ι : Type) [AddCommGroup K] [Fintype ι] (A : Finset K) (l B : ℕ) (M M₀ : ℝ),
  (∀ u ∈ A, -u ∈ A) → card ι = 2 * l → NumRk5 (2 * l) A M → NumRk5 (2 * l - 2) A M₀ →
  ∀ (τ : Finset ι) (i : ι) (Z : Finset (ι → K)), #τ = l → i ∈ τ → WNonnegCond A Z →
    ((∀ (σ : K) (U : Finset K), (∀ u ∈ U, ∃ z ∈ Z, ∑ j ∈ τ, z j = σ ∧ z i = u) → #U ≤ B) →
      ContDiffOnContinuousOnCond A Z √(B * M₀ * M)) ∧ ((∀ z ∈ Z, ∑ j ∈ τ, z j = 0) → ContDiffOnContinuousOnCond A Z √(M₀ * M))
open Classical in
/-- 以 M * θ * ∑ u ∈ A, μ u 作为有限和的上界。 -/ def CorollariesCond_43 : Prop := ∀ (α ι C : Type) [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (μ : α → ℝ) (i₀ : ι)
  (φ : (ι → α) → ℝ) (M θ : ℝ) (m : (ι → α) → ℕ) (A : Finset α) (Z : Finset (ι → α)),
  (∀ c, 0 ≤ ω c) → ∑ c, ω c = 1 → (∀ u, 0 ≤ μ u) → (∀ z, 0 ≤ φ z) → 0 ≤ M → 0 < θ → (∀ z ∈ Z, ∀ i, z i ∈ A) →
  (∀ Y ⊆ A, ∀ Z' ⊆ Z, (∀ z ∈ Z', ∀ i, z i ∈ Y) → ∑ z ∈ Z', φ z ≤ M * (∑ u ∈ Y, μ u) ^ 2) →
  ∑ z ∈ Z, φ z * max 0 ((1 - ∑ c with ∃ i, χ c (z i) ≠ χ c (z i₀), ω c) ^ m z -
    θ⁻¹ * ∑ u ∈ A, μ u * (1 - wNonneg ω χ u (z i₀)) ^ m z) ≤ M * θ * ∑ u ∈ A, μ u
/-- 规定 ∑ z ∈ Z, φ z ≤ M / 4。 -/ def WNonnegCond_3 : Prop := ∀ (α ι C : Type) [Fintype ι] [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (μ : α → ℝ) (i₀ : ι)
  (φ D : (ι → α) → ℝ) (M : ℝ) (n : ℕ) (A : Finset α) (Z : Finset (ι → α)),
  (∀ c, 0 ≤ ω c) → (∀ u, 0 ≤ μ u) → (∀ z, 0 ≤ φ z) → 0 ≤ M → 0 < n → ∑ u ∈ A, μ u ≤ n →
  (∀ z ∈ Z, (∀ i, z i ∈ A) ∧ 0 < D z ∧ ∑ i, wNonneg ω χ (z i) (z i₀) ≤ D z ∧
    ∑ u ∈ A with wNonneg ω χ u (z i₀) ≤ 512 * n ^ 2 * D z, μ u ≤ 1 / (128 * n)) →
  (∀ Y ⊆ A, ∀ Z' ⊆ Z, (∀ z ∈ Z', ∀ i, z i ∈ Y) → ∑ z ∈ Z', φ z ≤ M * (∑ u ∈ Y, μ u) ^ 2) → ∑ z ∈ Z, φ z ≤ M / 4
/-- 要求存在满足所列约束的 O。 -/ def UniformlyEncardCond : Prop := ∀ (α : Type) (d : α → α → ℝ) (μ : α → ℝ) (θ : ℝ) (A : Finset α),
  (∀ x ∈ A, ∀ y ∈ A, d x y = d y x ∧ ∀ u ∈ A, d x y ≤ d x u + d u y) → (∀ u, 0 ≤ μ u) → 0 < θ →
    ∃ O ⊆ A, θ * #O ≤ ∑ u ∈ A, μ u ∧ ∀ x ∈ A, ∀ r : ℝ, θ ≤ ∑ u ∈ A with d u x ≤ r, μ u → ∃ o ∈ O, d x o ≤ 2 * r
/-- 要求存在 C 等，使所列约束同时成立。 -/ def ArithGeneratorsCond : Prop := ∀ (K : Type) [Field K] (X : CountableCardCond K) (A : Finset K), (∀ u ∈ A, u ≠ 0) →
  ∃ (C : Type) (_ : Fintype C) (ω : C → ℝ) (χ : C → K → Bool), (∀ c, 0 ≤ ω c) ∧
    ∀ u ∈ A, ∀ u' ∈ A, wNonneg ω χ u u' = X.size (u / u')
/-- 规定所列各项整数阶数条件。 -/ def ValEqCond : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : CountableCardCond K) (z : ι → K), (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 →
  ∀ p a, (∃ b ≠ a, valIdL (X.val p) (z b) ≤ valIdL (X.val p) (z a)) ∧ ∃ b ≠ a, valIdL (X.val p) (z a) ≤ valIdL (X.val p) (z b)
/-- 要求存在 I 使 card I = 2。 -/ def HasLargeHeight : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : CountableCardCond K) (z : ι → K), 2 ≤ card ι → (∀ i, z i ∈ X.Γ) →
  ∑ i, z i = 0 → ∃ I : Finset ι, #I = 2 ∧ ∀ i ∈ I, X.computableGt_3 z ≤ (card ι : ℝ) ^ 2 * X.size (z i)
/-- 要求存在 τ 使 card τ = l。 -/ def CardValEqCond : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : CountableCardCond K) (l : ℕ) (z : ι → K), 2 ≤ l →
  card ι = 2 * l → (∀ i, z i ∈ X.Γ) → (∀ τ : Finset ι, #τ = l → ∀ i ∈ τ, z i ≠ ∑ j ∈ τ, z j) → ∀ p a b,
    ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, |valIdL (X.val p) (z a) - valIdL (X.val p) (z b)| ≤
      2 * stepBd2 (X.val p) (z i / ∑ j ∈ τ, z j) (z i * X.grpOver (∑ j ∈ τ, z j))
/-- 比较绝对值与有限和。 -/ def CardValEqCond_2 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : CountableCardCond K) (l : ℕ) (z : ι → K), 2 ≤ l →
  card ι = 2 * l → (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 → (∀ τ : Finset ι, #τ = l → ∀ i ∈ τ, z i ≠ ∑ j ∈ τ, z j) →
  ∀ S p a b, #{i | valIdL (X.val p) (z i) ≠ 0} ≤ 2 → |valIdL (X.val p) (z a) - valIdL (X.val p) (z b)| ≤
    ∑ τ ∈ powersetCard l univ, ∑ i ∈ τ, X.mvP4 S (∑ j ∈ τ, z j) (z i) p
/-- 规定所列各项基数条件。 -/ def SubmodCond_12 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : CountableCardCond K) (l ρ r : ℕ) (z : ι → K) (i₀ : ι) (V : ℝ)
  (S : Finset X.P), 2 ≤ l → card ι = 2 * l → (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 →
  4 * ρ * (2 * l) ^ 5 * 2 ^ (2 * l) ≤ r → 0 < V → V ≤ ρ * X.cardBd (z i₀) z →
    (∃ I : Finset ι, #I = 3 ∧ V ≤ r * X.prodSubms3 S I z) ∨
      ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, z i = ∑ j ∈ τ, z j ∨ V ≤ r * X.inlGt S (∑ j ∈ τ, z j) (z i)
/-- 限制 expBd b Z 的上界。 -/ def CardFilterCondCond : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : CountableCardCond K) (A : Finset K) (r t : ℕ) (M V : ℝ)
  (S : Finset X.P) (b : ι → K → ℝ) (Z : Finset (ι → K)), NumRk5 (card ι) A M → Filter2 A b → WNonnegCond A Z → 0 < V →
  0 < t → (∀ p ∉ S, disjointUnionA b {u ∈ A | X.size u < 2 * V ∧ valIdL (X.val p) u ≠ 0} ≤ 1 / t ^ 2) →
  (∀ z ∈ Z, X.computableGt_3 z < 2 * V ∧ ∃ I : Finset ι, #I = 3 ∧ V ≤ r * X.prodSubms3 S I z) →
    expBd b Z ≤ 2 * (card ι : ℝ) ^ 3 * r / t * M * disjointUnionA b (X.wtFilt A r V)
/-- 限制 expBd b Z 的上界。 -/ def CardFilterCondCond_2 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : CountableCardCond K) (A : Finset K) (l r q B : ℕ) (M M₀ V : ℝ)
  (S : Finset X.P) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.UFZero A l q B M M₀ → card ι = 2 * l → Filter2 A b →
  WNonnegCond A Z → 1 ≤ V → (2 * l) ^ 2 ≤ r → r ≤ q → ∑ p ∈ S, X.w p ≤ q * V →
  (∀ z ∈ Z, WNonnegCond_2 l z ∧ V ≤ X.computableGt_3 z ∧ X.computableGt_3 z < 2 * V ∧
    ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, z i = ∑ j ∈ τ, z j ∨ V ≤ r * X.inlGt S (∑ j ∈ τ, z j) (z i)) →
    expBd b Z ≤ (2 * l : ℕ) ^ 3 * 2 ^ (2 * l) * √(B * M₀ * M) * disjointUnionA b (X.wtFilt A r V)
/-- 限制 expBd b Z 的上界。 -/ def CardFilterCondCond_3 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : CountableCardCond K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ V : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.UFZero A l q B M M₀ → card ι = 2 * l →
  DepthSizeDepthCond (2 * l) ρ r t q → Filter2 A b → WNonnegCond A Z → 1 ≤ V →
  (∀ z ∈ Z, WNonnegCond_2 l z ∧ V ≤ X.computableGt_3 z ∧ X.computableGt_3 z < 2 * V ∧ V ≤ ρ * X.cardBd (z i₀) z) →
    expBd b Z ≤ arithmeticSupportCard (2 * l) r t B M M₀ * disjointUnionA b (X.wtFilt A r V)
/-- 限制 expBd b Z 的上界。 -/ def CardFilterCond : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : CountableCardCond K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.UFZero A l q B M M₀ → card ι = 2 * l →
  DepthSizeDepthCond (2 * l) ρ r t q → Filter2 A b → WNonnegCond A Z →
  (∀ z ∈ Z, WNonnegCond_2 l z ∧ 2 * X.computableGt_3 z ≤ ρ * (1 + X.cardBd (z i₀) z)) →
    expBd b Z ≤ √(B * M₀ * M) + arithmeticSupportCard (2 * l) r t B M M₀ * ((r + 2) * (2 * l : ℕ))
/-- 限制 expBd b Z 的上界。 -/ def InjectiveAevalCond : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : CountableCardCond K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.UFZero A l q B M M₀ → card ι = 2 * l →
  DepthSizeDepthCond (2 * l) ρ r t q → Filter2 A b → WNonnegCond A Z → ∀ o ∈ X.Γ,
  (∀ z ∈ Z, WNonnegCond_2 l z ∧ 2 * X.cardBd o z ≤ ρ * (1 + X.cardBd (z i₀) z)) →
    expBd b Z ≤ √(B * M₀ * M) + arithmeticSupportCard (2 * l) r t B M M₀ * ((r + 2) * (2 * l : ℕ))
/-- 规定所列各项幂条件。 -/ def NumHt : Prop := ∀ n : ℕ, 4 ≤ n → DepthSizeDepthCond n (2050 * n ^ 3) (2 ^ (10 * n)) (2 ^ (26 * n)) (2 ^ (60 * n)) ∧
  1024 * n ^ 6 * 2 ^ (10 * n) * (2 ^ (10 * n) + 2) ≤ 2 ^ (26 * n) ∧
  2 ^ n + 128 * n ^ 2 * (1 + n ^ 4 * 2 ^ n * (2 ^ (10 * n) + 2)) ≤ 2 ^ (26 * n)
/-- 规定 NumRk5 的适用条件。 -/ def SubmodNumFieldCond_5 : Prop := ∀ (K : Type) [Field K] (X : CountableCardCond K) (A : Finset K) (l B : ℕ) (M M₀ : ℝ),
  X.UFZero A l (2 ^ (120 * l)) B M M₀ → 1 ≤ B → NumRk5 (2 * l) A (M / 2 + 2 ^ (52 * l) * √(B * M₀ * M))
/-- 规定 NumRk5 的适用条件。 -/ def PrimeAlgNumbersPadicAlgClMul : Prop := ∀ (K : Type) [Field K] (X : CountableCardCond K) (A : Finset K) (l B : ℕ), (∀ u ∈ A, u ∈ X.Γ) →
  (∀ u ∈ A, -u ∈ A) → 1 ≤ l → 1 ≤ B → X.FewOptimal (2 ^ (120 * l)) B → NumRk5 (2 * l) A ((2 ^ (120 * l) * B) ^ l : ℕ)
/-- 规定条件 CardCond_69。 -/ def CardCondHasLargeHeightCond_3 : Prop := FrameDerivationCond_2 → CardCond_69
/-- 规定条件 WNonnegCond_3。 -/ def HasLargeHeightSubmodCond_2 : Prop := CorollariesCond_43 → WNonnegCond_3
/-- 规定条件 HasLargeHeight。 -/ def HasLargeHeightSubmodCond : Prop := ValEqCond → HasLargeHeight
/-- 规定条件 CardValEqCond_2。 -/ def SubmodCondCardCond_2 : Prop := ValEqCond → CardValEqCond_2
/-- 规定条件 SubmodCond_12。 -/ def LiftBoundCondCond : Prop := CardValEqCond → CardValEqCond_2 → SubmodCond_12
/-- 规定条件 CardFilterCondCond。 -/ def CardCondHasLargeHeightCond : Prop := SpaceContinuousOnCond → CardFilterCondCond
/-- 规定条件 CardFilterCondCond_2。 -/ def CardCondHasLargeHeightCond_2 : Prop := SpaceContinuousOnCond → CardCond_69 → HasLargeHeight → CardFilterCondCond_2
/-- 规定条件 CardFilterCondCond_3。 -/ def SubmodCondCardCond : Prop := SubmodCond_12 → CardFilterCondCond → CardFilterCondCond_2 → CardFilterCondCond_3
/-- 规定条件 CardFilterCond。 -/ def CardCondLiftCondCond : Prop := SpaceContinuousOnCond → CardCond_69 → CardFilterCondCond_3 → CardFilterCond
/-- 规定条件 InjectiveAevalCond。 -/ def LiftCondCardCondCond : Prop := CardFilterCond → InjectiveAevalCond
/-- 规定条件 SubmodNumFieldCond_5。 -/ def LiftCond_71 : Prop := SpaceContinuousOnCond → CardCond_69 → WNonnegCond_3 → UniformlyEncardCond → ArithGeneratorsCond → NumHt → InjectiveAevalCond → SubmodNumFieldCond_5
/-- 规定条件 PrimeAlgNumbersPadicAlgClMul。 -/ def FamCond : Prop := CorollariesCond_471 → SubmodNumFieldCond_5 → PrimeAlgNumbersPadicAlgClMul
end Corollaries.LaplacianWNonnegTheory
end
end

/- P.M67747 -/
section
noncomputable section
namespace Corollaries.LaplacianWNonnegTheory
open Finset
section Order
variable {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x y : K}
/-- 证明 valIdL v (x * y) = valIdL v x + valIdL v y。 -/ theorem orderEq_2 (hx : x ≠ 0) (hy : y ≠ 0) : valIdL v (x * y) = valIdL v x + valIdL v y := by
  rw [valIdL, valIdL, valIdL, map_mul, WithZero.log_mul (v.ne_zero_iff.2 hx) (v.ne_zero_iff.2 hy), neg_add]
/-- 证明 valIdL v x⁻¹ = -valIdL v x。 -/ theorem orderEq (x : K) : valIdL v x⁻¹ = -valIdL v x := by rw [valIdL, valIdL, map_inv₀, WithZero.log_inv]
/-- 证明 valIdL v (x / y) = valIdL v x - valIdL v y。 -/ theorem valuationEqEq_2 (hx : x ≠ 0) (hy : y ≠ 0) : valIdL v (x / y) = valIdL v x - valIdL v y := by
  rw [div_eq_mul_inv, orderEq_2 v hx (inv_ne_zero hy), orderEq, sub_eq_add_neg]
/-- 证明 valIdL v (-x) = valIdL v x。 -/ theorem valuationEqEq_6 (x : K) : valIdL v (-x) = valIdL v x := by rw [valIdL, valIdL, v.map_neg]
/-- 证明两组条件等价。 -/ theorem valuationEqIffWithZero (hx : x ≠ 0) (m : ℤ) : m ≤ valIdL v x ↔ v x ≤ WithZero.exp (-m) := by
  rw [valIdL, le_neg, WithZero.log_le_iff_le_exp (v.ne_zero_iff.2 hx)]
/-- 证明两组条件等价。 -/ theorem valuationEqIff_9 (hx : x ≠ 0) : valIdL v x = 0 ↔ v x = 1 := by
  rw [valIdL, neg_eq_zero]
  refine ⟨fun h => ?_, fun h => by rw [h, WithZero.log_one]⟩
  rw [← WithZero.exp_log (v.ne_zero_iff.2 hx), h, WithZero.exp_zero]
/-- 证明 m ≤ valIdL v (∑ i ∈ s, z i)。 -/ theorem mLeValEq {ι : Type} {s : Finset ι} {z : ι → K} {m : ℤ} (h : ∀ i ∈ s, z i ≠ 0 → m ≤ valIdL v (z i))
    (hs : ∑ i ∈ s, z i ≠ 0) : m ≤ valIdL v (∑ i ∈ s, z i) := by
  refine (valuationEqIffWithZero v hs m).2 (v.map_sum_le fun i hi => ?_)
  by_cases hz : z i = 0
  · simp [hz]
  · exact (valuationEqIffWithZero v hz m).1 (h i hi hz)
/-- 证明 x + y ≠ 0 等条件。 -/ theorem valuationEqEq_9 (hx : x ≠ 0) (hy : y ≠ 0) (h : valIdL v x < valIdL v y) : x + y ≠ 0 ∧ valIdL v (x + y) = valIdL v x := by
  have hvAux : v y < v x := by
    rw [valIdL, valIdL, neg_lt_neg_iff] at h
    exact (WithZero.log_lt_log (v.ne_zero_iff.2 hy) (v.ne_zero_iff.2 hx)).1 h
  have := v.map_add_eq_of_lt_left hvAux
  exact ⟨v.ne_zero_iff.1 (this ▸ v.ne_zero_iff.2 hx), by rw [valIdL, valIdL, this]⟩
/-- 证明 stepBd2 v t t' 非负。 -/ theorem stepBoundNonneg (t t' : K) : 0 ≤ stepBd2 v t t' := le_max_left _ _
end Order
namespace CountableCardCond
variable {K : Type} [Field K] (X : CountableCardCond K) {u u' u'' : K}
/-- 证明 u 非零。 -/ theorem lamNeZero (h : u ∈ X.Γ) : u ≠ 0 := left_ne_zero_of_mul_eq_one (X.hGrpOverEqOne u h)
/-- 证明 X.grpOver u = u⁻¹。 -/ theorem grpOverEq_42 (h : u ∈ X.Γ) : X.grpOver u = u⁻¹ := eq_inv_of_mul_eq_one_right (X.hGrpOverEqOne u h)
/-- 证明 X.size u 非负。 -/ theorem szNonneg (u : K) : 0 ≤ X.size u :=
  sum_nonneg fun p _ => mul_nonneg (Int.cast_nonneg (abs_nonneg _)) (X.w_nonneg p)
/-- 给出 X.size (u / u') 的等价表达式。 -/ theorem sizeEqValEq (h : u ≠ 0) (h' : u' ≠ 0) :
    X.size (u / u') = ∑ p, (|valIdL (X.val p) u - valIdL (X.val p) u'| : ℤ) * X.w p := by
  simp only [size, valuationEqEq_2 _ h h']
/-- 证明 X.size (u / u') = X.size (u' / u)。 -/ theorem sizeEq_20 (h : u ≠ 0) (h' : u' ≠ 0) : X.size (u / u') = X.size (u' / u) := by
  simp only [X.sizeEqValEq h h', X.sizeEqValEq h' h, abs_sub_comm]
/-- 估计 X.size (u / u'') 的上界。 -/ theorem sizeBound_30 (h : u ≠ 0) (h' : u' ≠ 0) (h'' : u'' ≠ 0) :
    X.size (u / u'') ≤ X.size (u / u') + X.size (u' / u'') := by
  rw [X.sizeEqValEq h h'', X.sizeEqValEq h h', X.sizeEqValEq h' h'', ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← add_mul, ← Int.cast_add]
  exact mul_le_mul_of_nonneg_right (Int.cast_le.2 (abs_sub_le _ _ _)) (X.w_nonneg p)
/-- 证明 X.size (z i) ≤ X.computableGt_3 z。 -/ theorem sizeLeComputableGt {ι : Type} [Fintype ι] (z : ι → K) (i : ι) : X.size (z i) ≤ X.computableGt_3 z :=
  single_le_sum (f := fun i => X.size (z i)) (fun _ _ => X.szNonneg _) (mem_univ i)
end CountableCardCond
section Weights
variable {K ι : Type} [Fintype ι] {b : ι → K → ℝ}
/-- 证明 disjointUnionA b Y 非负。 -/ theorem eNonneg2 (b : ι → K → ℝ) (Y : Finset K) : 0 ≤ disjointUnionA b Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
/-- 给出 disjointUnionA b Y 的等价表达式。 -/ theorem disjointUnionEqSum (b : ι → K → ℝ) (Y : Finset K) : disjointUnionA b Y = ∑ u ∈ Y, ∑ i, b i u ^ 2 := sum_comm
/-- 证明 disjointUnionA b A ≤ Fintype.card ι。 -/ theorem Filter2.disjointUnionBound {A : Finset K} (h : Filter2 A b) : disjointUnionA b A ≤ Fintype.card ι := by
  simpa [disjointUnionA] using sum_le_card_nsmul univ (fun i => mass (b i) A) 1 fun i _ => (h i).2
/-- 证明 expBd b Z ≤ ∑ k ∈ s, expBd b (W k)。 -/ theorem expBoundBound_5 {κ : Type} (hb : ∀ i u, 0 ≤ b i u) {Z : Finset (ι → K)} (s : Finset κ)
    (W : κ → Finset (ι → K)) (h : ∀ z ∈ Z, ∃ k ∈ s, z ∈ W k) : expBd b Z ≤ ∑ k ∈ s, expBd b (W k) := by
  classical
  have hp : ∀ z : ι → K, 0 ≤ ∏ i, b i (z i) := fun z => prod_nonneg fun i _ => hb i _
  calc expBd b Z ≤ ∑ z ∈ Z, ∑ k ∈ s, if z ∈ W k then ∏ i, b i (z i) else 0 := by
        refine sum_le_sum fun z hz => ?_
        obtain ⟨k, hk, hz⟩ := h z hz
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun k => if z ∈ W k then ∏ i, b i (z i) else 0)
          (fun k _ => by split_ifs; exacts [hp z, le_rfl]) hk)
        simp only [hz, ite_true]
    _ ≤ ∑ k ∈ s, expBd b (W k) := by
        rw [sum_comm]
        refine sum_le_sum fun k _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.1 hz).2) fun z _ _ => hp z
end Weights
end Corollaries.LaplacianWNonnegTheory
end
end

/- P.M09204 -/
section
namespace Corollaries.SumProduct.IccCardCond
open Finset
/-- 以 r 作为基数的上界。 -/ theorem filterLeMul (R r : ℕ) (a Z : ℤ) :
    #((range R).filter fun j : ℕ => a + (j : ℤ) < Z ∧ Z ≤ a + (j : ℤ) + r) ≤ r := by
  calc #((range R).filter fun j : ℕ => a + (j : ℤ) < Z ∧ Z ≤ a + (j : ℤ) + r) ≤ #(range r) := by
        refine Finset.card_le_card_of_injOn (fun j : ℕ => (Z - a - (j : ℤ) - 1).toNat) ?_ ?_
        · intro j hj
          simp at hj ⊢
          omega
        · intro j hj k hk h
          simp at hj hk h
          omega
    _ = r := Finset.card_range r
end Corollaries.SumProduct.IccCardCond
end

/- P.M90872 -/
section
noncomputable section
namespace Corollaries.SumProduct.CharZeroTrdegCond_2.InstFintypeElemIdealPrimesOverTheory
open Finset NumberField IsDedekindDomain Module
open scoped Classical
section Embeddings
variable {L : Type} [Field L] [NumberField L]
/-- 给出有限和的等价表达式。 -/ private lemma infinitePlaceEq_2 (g : InfinitePlace L → ℝ) :
    ∑ w : InfinitePlace L, (w.mult : ℝ) * g w = ∑ ψ : L →+* ℂ, g (InfinitePlace.mk ψ) := by
  classical
  rw [← Finset.univ.sum_fiberwise (fun ψ : L →+* ℂ => InfinitePlace.mk ψ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g w) (fun ψ hψ => by rw [(Finset.mem_filter.1 hψ).2]),
    Finset.sum_const, nsmul_eq_mul, InfinitePlace.card_filter_mk_eq]
/-- 证明集合的有限性。 -/ private lemma supportGtFinitePlace {y : L} (hy : y ≠ 0) :
    (Function.support fun q : HeightOneSpectrum (𝓞 L) =>
      (FinitePlace.equivHeightOneSpectrum.symm q y).posLog).Finite := by
  refine Set.Finite.subset
    (Set.Finite.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
      (FinitePlace.hasFiniteMulSupport hy)) fun q hq => ?_
  simp only [Set.mem_preimage, Function.mem_mulSupport]
  intro h1
  exact hq (by simp [h1])
end Embeddings
variable (K' K : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K' K]
/-- 化简左端为 finrank K' K。 -/ private lemma cardEqFinrank_10 (σ : K' →+* ℂ) :
    #{ψ : K →+* ℂ | ψ.comp (algebraMap K' K) = σ} = finrank K' K := by
  classical
  let : Algebra K' ℂ := σ.toAlgebra
  rw [← AlgHom.card K' K ℂ, ← Finset.card_univ]
  symm
  refine Finset.card_nbij (fun f : K →ₐ[K'] ℂ => (f : K →+* ℂ)) (fun f _ => ?_)
    AlgHom.coe_ringHom_injective.injOn (fun ψ hψ => ?_)
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, RingHom.ext fun r => ?_⟩
    simp [RingHom.algebraMap_toAlgebra]
  · have hψ' := (Finset.mem_filter.1 (Finset.mem_coe.1 hψ)).2
    refine ⟨⟨ψ, fun r => ?_⟩, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
    rw [RingHom.algebraMap_toAlgebra, ← hψ']
    rfl
/-- 将左端的有限和写成右端的维数。 -/ private lemma algebraMapEqFinrank_10 (G : (K' →+* ℂ) → ℝ) :
    ∑ ψ : K →+* ℂ, G (ψ.comp (algebraMap K' K)) = finrank K' K * ∑ σ : K' →+* ℂ, G σ := by
  classical
  rw [← Finset.univ.sum_fiberwise (fun ψ : K →+* ℂ => ψ.comp (algebraMap K' K)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => G σ) (fun ψ hψ => by rw [(Finset.mem_filter.1 hψ).2]),
    Finset.sum_const, nsmul_eq_mul, cardEqFinrank_10]
/-- 将左端的有限和写成右端的维数。 -/ private lemma infinitePlaceEqFinrank_16 (x : K') :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * (w (algebraMap K' K x)).posLog =
      finrank K' K * ∑ v : InfinitePlace K', (v.mult : ℝ) * (v x).posLog := by
  rw [infinitePlaceEq_2 (fun w => (w (algebraMap K' K x)).posLog),
    infinitePlaceEq_2 (fun v => (v x).posLog)]
  simp only [InfinitePlace.apply]
  exact algebraMapEqFinrank_10 K' K (fun σ => (‖σ x‖).posLog)
omit [NumberField K] [NumberField K'] in
/-- 证明条件 LiesOver。 -/ private lemma asIdealLiesOver (q : HeightOneSpectrum (𝓞 K)) :
    q.asIdeal.LiesOver (HeightOneSpectrum.under (𝓞 K') q).asIdeal :=
  ⟨HeightOneSpectrum.under_asIdeal _ q⟩
/-- 证明关于素位的条件。 -/ private lemma heightOneSpectrumEqAsIdeal_4 (p : HeightOneSpectrum (𝓞 K'))
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ q, HeightOneSpectrum.under (𝓞 K') q = p → q ∈ T) :
    ∑ q ∈ T with HeightOneSpectrum.under (𝓞 K') q = p,
      q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K') = finrank K' K := by
  classical
  have := p.isMaximal
  let : Fintype (p.asIdeal.primesOver (𝓞 K)) :=
    IsDedekindDomain.instFintypeElemIdealPrimesOver p.asIdeal (𝓞 K)
  rw [IsFractionRing.finrank_eq (𝓞 K') K' (𝓞 K) K,
    ← Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (𝓞 K)]
  refine Finset.sum_bij
    (fun q hq => (⟨q.asIdeal, q.isPrime,
      (Finset.mem_filter.1 hq).2 ▸ asIdealLiesOver K' K q⟩ : p.asIdeal.primesOver (𝓞 K)))
    (fun _ _ => Finset.mem_univ _) (fun q₁ _ q₂ _ h => HeightOneSpectrum.ext (congrArg Subtype.val h))
    (fun Q _ => ?_) (fun q _ => rfl)
  have hQ := Q.2
  let q : HeightOneSpectrum (𝓞 K) := ⟨Q.1, hQ.1, Ideal.ne_bot_of_mem_primesOver p.ne_bot hQ⟩
  have hq : HeightOneSpectrum.under (𝓞 K') q = p := by
    ext1
    rw [HeightOneSpectrum.under_asIdeal]
    exact hQ.2.over.symm
  exact ⟨q, Finset.mem_filter.2 ⟨hT q hq, hq⟩, rfl⟩
/-- 证明含素位的等式。 -/ private lemma finitePlaceEqAsIdeal (q : HeightOneSpectrum (𝓞 K)) (x : K') :
    (FinitePlace.equivHeightOneSpectrum.symm q (algebraMap K' K x)).posLog =
      (q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K') : ℕ) *
        (FinitePlace.equivHeightOneSpectrum.symm (HeightOneSpectrum.under (𝓞 K') q) x).posLog := by
  have := asIdealLiesOver K' K q
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (HeightOneSpectrum.under (𝓞 K') q) q x,
    Real.posLog_pow]
/-- 将左端的有限支撑和写成右端的维数。 -/ private lemma finitePlaceEqFinrank_11 (x : K') :
    ∑ᶠ w : FinitePlace K, (w (algebraMap K' K x)).posLog =
      finrank K' K * ∑ᶠ v : FinitePlace K', (v x).posLog := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set G : HeightOneSpectrum (𝓞 K') → ℝ := fun p => (FinitePlace.equivHeightOneSpectrum.symm p x).posLog
    with hG
  set c : HeightOneSpectrum (𝓞 K) → ℕ :=
    fun q => q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K') with hc
  have hc0 : ∀ q, (c q : ℝ) ≠ 0 := fun q => by
    exact_mod_cast (Nat.mul_pos (q.asIdeal.ramificationIdx_pos (𝓞 K'))
      (q.asIdeal.inertiaDeg_pos (𝓞 K'))).ne'
  have hfunAux : (fun q : HeightOneSpectrum (𝓞 K) =>
      (FinitePlace.equivHeightOneSpectrum.symm q (algebraMap K' K x)).posLog) =
      fun q => (c q : ℝ) * G (HeightOneSpectrum.under (𝓞 K') q) :=
    funext fun q => finitePlaceEqAsIdeal K' K q x
  have hFiniteRangeEq : (Function.support G).Finite := supportGtFinitePlace hx
  have hMapNeZeroEq := supportGtFinitePlace (L := K) ((map_ne_zero (algebraMap K' K)).2 hx)
  rw [hfunAux] at hMapNeZeroEq
  rw [← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm
      (f := fun w : FinitePlace K => (w (algebraMap K' K x)).posLog),
    ← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K')).symm
      (f := fun w : FinitePlace K' => (w x).posLog)]
  rw [hfunAux, ← hG, finsum_eq_sum_of_support_subset _ hMapNeZeroEq.coe_toFinset.ge,
    finsum_eq_sum_of_support_subset _ hFiniteRangeEq.coe_toFinset.ge]
  rw [← Finset.sum_fiberwise_of_maps_to (s := hMapNeZeroEq.toFinset) (t := hFiniteRangeEq.toFinset)
    (g := HeightOneSpectrum.under (𝓞 K')) (fun q hq => ?_), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_congr rfl (g := fun q => (c q : ℝ) * G p)
      (fun q hq => by rw [(Finset.mem_filter.1 hq).2]), ← Finset.sum_mul]
    congr 1
    have hp' : G p ≠ 0 := (Set.Finite.mem_toFinset _).1 hp
    exact_mod_cast heightOneSpectrumEqAsIdeal_4 K' K p hMapNeZeroEq.toFinset fun q hq =>
      (Set.Finite.mem_toFinset _).2 (mul_ne_zero (hc0 q) (hq ▸ hp'))
  · exact (Set.Finite.mem_toFinset _).2 (right_ne_zero_of_mul ((Set.Finite.mem_toFinset _).1 hq))
/-- 化简左端为 finrank K' K * Height.logHeight₁ x。 -/ theorem heightEqFinrank_3 (x : K') :
    Height.logHeight₁ (algebraMap K' K x) = finrank K' K * Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq, NumberField.logHeight₁_eq, infinitePlaceEqFinrank_16,
    finitePlaceEqFinrank_11, mul_add]
end Corollaries.SumProduct.CharZeroTrdegCond_2.InstFintypeElemIdealPrimesOverTheory
end
end

/- P.M47247 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 取值为 ⨆ i : Fin n, w (x i)。 -/ def infiniteNorm (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)
/-- 取值为 ⨆ i : Fin n, v (x i)。 -/ def finiteNorm (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)
/-- 用有限积定义 relativeLogHeight。 -/ def relativeLogHeight (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm v x
/-- 用对数定义 affHt。 -/ def affHt (x : Fin n → K) : ℝ := Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)
/-- 用绝对高度定义 formHeight。 -/ def formHeight (l : Fin n → K) : ℝ := affHt (Fin.cons 1 l : Fin (n + 1) → K)
/-- 取值为 ⨆ r : Fin R, formHeight (L r)。 -/ def listHeight {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, formHeight (L r)
/-- 用有限积定义 idealAbsNorm。 -/ def idealAbsNorm (T : Finset (FinitePlace K)) : ℝ :=
  ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
/-- 用绝对范数定义 prodMemF。 -/ def prodMemF {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)) : ℝ :=
  1 + listHeight L + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T)
/-- 用子模定义 lhs。 -/ def lhs {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, ∏ i : Fin n, (w (L (infinitePlaceAux_42 w i) ⬝ᵥ x) / infiniteNorm w x) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin n, v (L (submoduleZMod_2 v i) ⬝ᵥ x) / finiteNorm v x
/-- 规定所列各项子模条件。 -/ def Frames {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (infinitePlaceAux_42 w i)) ∧ ∀ v ∈ T, LinearIndependent K fun i => L (submoduleZMod_2 v i)
/-- 要求存在 y 使 y ≠ 0。 -/ def NumFieldFinrankCond_245 (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceAux_42 submoduleZMod_2 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T infinitePlaceAux_42 submoduleZMod_2 x ≤ relativeLogHeight x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A : ℝ) * prodMemF L T < affHt x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affHt y ≤ A * prodMemF L T
/-- 要求存在满足条件的自然数 A。 -/ def ArithRothCond_18 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumFieldFinrankCond_245 n R d t A
/-- 规定 NumFieldFinrankCond_245 的适用条件。 -/ def ArithRothCond_6 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → NumFieldFinrankCond_245 n R d t (A n R d t)
/-- 要求存在 A 使 Computable A。 -/ def ComputableCond_18 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ ArithRothCond_6 fun n R d t => A (n, R, d, t)
/-- 要求存在 y 使 y ≠ 0。 -/ def NumFieldFinrankCond_248 (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceAux_42 submoduleZMod_2 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T infinitePlaceAux_42 submoduleZMod_2 x ≤ relativeLogHeight x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A : ℝ) * prodMemF L T < affHt x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affHt y ≤ B * (1 + listHeight L)
/-- 要求存在满足所列约束的 B。 -/ def ArithRothCond_27 : Prop := ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumFieldFinrankCond_248 n R d t A (B n)
/-- 规定 NumFieldFinrankCond_248 的适用条件。 -/ def ArithRothCond_10 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → NumFieldFinrankCond_248 n R d t (A n R d t) (B n)
/-- 要求存在 A 等，使所列约束同时成立。 -/ def ComputableCond_19 : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    ArithRothCond_10 (fun n R d t => A (n, R, d, t)) B
/-- 取值为 ⨆ i : Fin n, |(x i : ℝ)|。 -/ def arithmeticRoth_4 (x : Fin n → ℤ) : ℝ := ⨆ i : Fin n, |(x i : ℝ)|
/-- 用判别式定义 listHeightLog_2。 -/ def listHeightLog_2 {F : Type} [Field F] [NumberField F] {R : ℕ} (L : Fin R → Fin n → F) : ℝ :=
  1 + listHeight L + Real.log |(discr F : ℝ)|
/-- 要求存在 y 使 y ≠ 0。 -/ def NumFieldFinrankCond_115 (n R d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ)
    (L : Fin R → Fin n → F) (f : Fin n → Fin R), LinearIndependent F (fun i => L (f i)) →
    ∀ x : Fin n → ℤ, x ≠ 0 →
      ∏ i : Fin n, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ ≤ arithmeticRoth_4 x ^ (-(1 / ((t : ℝ) + 1))) →
      (A : ℝ) * listHeightLog_2 L < Real.log (arithmeticRoth_4 x) →
      ∃ y : Fin n → ℤ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ Real.log (arithmeticRoth_4 y) ≤ A * listHeightLog_2 L
/-- 要求存在满足条件的自然数 A。 -/ def ArithRothCond_31 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumFieldFinrankCond_115 n R d t A
/-- 规定 NumFieldFinrankCond_115 的适用条件。 -/ def ArithRothCond_4 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → NumFieldFinrankCond_115 n R d t (A n R d t)
/-- 要求存在 A 使 Computable A。 -/ def ComputableCond_15 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ ArithRothCond_4 fun n R d t => A (n, R, d, t)
end Arithmetic.Roth.Subspace
end
end

/- P.M08333 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 汇集 T、inf 等数据。 -/ structure FCS (K : Type) [Field K] [NumberField K] (n : ℕ) where
  T : Finset (FinitePlace K)
  inf : InfinitePlace K → Matrix (Fin n) (Fin n) K
  fin : FinitePlace K → Matrix (Fin n) (Fin n) K
/-- 规定所列各项条件。 -/ def FCS.Regular (A : FCS K n) : Prop :=
  (∀ w, (A.inf w).det ≠ 0) ∧ ∀ v ∈ A.T, (A.fin v).det ≠ 0
/-- 用子模定义 infMatrix。 -/ def FCS.infMatrix {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) : FCS K n where
  T := T
  inf w := Matrix.of fun i j => L (infinitePlaceAux_42 w i) j
  fin v := Matrix.of fun i j => L (submoduleZMod_2 v i) j
/-- 规定 IsIntegral ℤ (L r j) 等条件。 -/ def IsIntegralHouseCond {R : ℕ} (L : Fin R → Fin n → K) (h₁ : ℝ) : Prop :=
  ∀ r j, IsIntegral ℤ (L r j) ∧ house (L r j) ≤ Real.exp h₁
/-- 取值为 1 + h₁ + Real.log |(discr K : ℝ)|。 -/ def logDiscr_5 (K : Type) [Field K] [NumberField K] (h₁ : ℝ) : ℝ := 1 + h₁ + Real.log |(discr K : ℝ)|
/-- 用绝对范数定义 idealAbsNorm_2。 -/ def idealAbsNorm_2 (v : FinitePlace K) : ℝ := (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
/-- 用绝对范数定义 weierstrassPE。 -/ def weierstrassPE (A : FCS K n) (a : FinitePlace K → Fin n → ℕ) : Set (Fin n → K) :=
  {z | (∀ j, IsIntegral ℤ (z j)) ∧
    ∀ v ∈ A.T, ∀ i, v ((A.fin v *ᵥ z) i) ≤ idealAbsNorm_2 v ^ (-(a v i : ℤ))}
/-- 用上确界定义 infinitePlaceExp。 -/ def infinitePlaceExp (A : FCS K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) : ℝ :=
  ⨆ w : InfinitePlace K, ⨆ i : Fin n, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)
/-- 用有限和定义 infinitePlaceMult_3。 -/ def infinitePlaceMult_3 (A : FCS K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ) : ℝ :=
  (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ A.T, ∑ i, (a v i : ℝ) * Real.log (idealAbsNorm_2 v)
/-- 取值为 Submodule.span K (x '' {j | j.val < k})。 -/ def maxIdealMem (x : Fin n → Fin n → K) (k : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K (x '' {j | j.val < k})
/-- 规定 LinearIndependent K x 等条件。 -/ def LinearIndependentLamCond (A : FCS K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
    (x : Fin n → Fin n → K) (lam : Fin n → ℝ) : Prop :=
  LinearIndependent K x ∧ ∀ k, x k ∈ weierstrassPE A a ∧ lam k = infinitePlaceExp A b (x k) ∧
    ∀ z ∈ weierstrassPE A a, z ∉ maxIdealMem x k.val → lam k ≤ infinitePlaceExp A b z
/-- 由 x 构造 castLEAux。 -/ def castLEAux (x : Fin n → Fin n → K) (k : ℕ) (hk : k ≤ n) : Fin k → Fin n → K :=
  fun a => x (Fin.castLE hk a)
/-- 取值为 {I : Finset (Fin n) // I.card = s}。 -/ abbrev cardAux_27 (n s : ℕ) := {I : Finset (Fin n) // I.card = s}
/-- 用基数定义 cardAux_11。 -/ def cardAux_11 (n s : ℕ) : cardAux_27 n s ≃ Fin (n.choose s) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len, Fintype.card_fin])
/-- 用基数定义 cardFin。 -/ def cardFin (n s : ℕ) (I : Fin (n.choose s)) : Fin s → Fin n :=
  ((cardAux_11 n s).symm I).1.orderEmbOfFin ((cardAux_11 n s).symm I).2
/-- 用行列式定义 matrixAux_120。 -/ def matrixAux_120 {R : Type} [CommRing R] (s : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n.choose s)) (Fin (n.choose s)) R :=
  fun I J => (M.submatrix (cardFin n s I) (cardFin n s J)).det
/-- 用行列式定义 dim4。 -/ def dim4 {R : Type} [CommRing R] {s : ℕ} (u : Fin s → Fin n → R) : Fin (n.choose s) → R :=
  fun I => (Matrix.of fun a b => u b (cardFin n s I a)).det
/-- 用维数定义 finrankAux_2。 -/ def finrankAux_2 (U : Submodule K (Fin n → K)) : Fin (Module.finrank K U) → Fin n → K :=
  fun j => ((Module.finBasisOfFinrankEq K U rfl j : U) : Fin n → K)
/-- 取值为 affHt (dim4 (finrankAux_2 U))。 -/ def affineHeightDim (U : Submodule K (Fin n → K)) : ℝ := affHt (dim4 (finrankAux_2 U))
/-- 由 dim4 构造 dimAux_6。 -/ def dimAux_6 {R k : ℕ} (L : Fin R → Fin n → K) (J : Fin k → Fin R) : Fin (n.choose k) → K :=
  dim4 fun a => L (J a)
/-- 用子模定义 submodAux_107。 -/ def submodAux_107 {R k : ℕ} (L : Fin R → Fin n → K) (om : Fin (n.choose k) → K) :
    Submodule K (Fin (n.choose k) → K) :=
  { carrier := {vMembership_5 | ∀ J : Fin k → Fin R, dimAux_6 L J ⬝ᵥ om = 0 → dimAux_6 L J ⬝ᵥ vMembership_5 = 0}
  , add_mem' := by
      intro p q hp hq J hJA
      simp [dotProduct_add, hp J hJA, hq J hJA]
    zero_mem' := by
      intro J _
      simp
    smul_mem' := by
      intro t p hp J hJA
      simp [dotProduct_smul, hp J hJA] }
/-- 规定 T ≠ ⊥ 等条件。 -/ def IsRigid {R : ℕ} (L : Fin R → Fin n → K) (T : Submodule K (Fin n → K)) : Prop :=
  T ≠ ⊥ ∧ T ≠ ⊤ ∧ submodAux_107 L (dim4 (finrankAux_2 T)) = Submodule.span K {dim4 (finrankAux_2 T)}
end Arithmetic.Roth.Subspace
end
end

/- P.M51821 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {F : Type} [Field F] [NumberField F]
/-- 用共轭绝对值定义 maxHouse。 -/ def maxHouse {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  max 1 (⨆ f : Fin q, ⨆ i : Fin N, ⨆ j : Fin N, house ((B f i j : 𝓞 F) : F))
/-- 用有限和定义 arithmeticRoth_3。 -/ def arithmeticRoth_3 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) (i : Fin N) (x : Fin N → F) : F :=
  ∑ j : Fin N, ((B f i j : 𝓞 F) : F) * x j
/-- 用绝对范数定义 logDiscr_6。 -/ def logDiscr_6 {q N : ℕ} (T : Finset (FinitePlace F)) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  1 + Real.log |(discr F : ℝ)| + Real.log (idealAbsNorm T) + Real.log (maxHouse B)
/-- 规定 affHt ξ ≤ J / ((u : ℝ) + 1)。 -/ def NumFieldFinrankCond_19 (IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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
/-- 用判别式定义 logDiscr_18。 -/ def logDiscr_18 {N : ℕ} (B : Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  1 + Real.log |(discr F : ℝ)| + Real.log (maxHouse fun _ : Fin 1 => B)
/-- 要求存在 ξ 使 ξ ≠ 0。 -/ def NumFieldFinrankCond_239 (naturalAux_88 : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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

/- P.M85490 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix
/-- 要求存在 x 等，使所列约束同时成立。 -/ def NumFieldFinitePlaceCond_7 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R)
    (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceAux_42 submoduleZMod_2 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ),
      ∃ (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentLamCond (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b x lam
/-- 要求存在满足所列约束的 π。 -/ def MatrixEquivCond : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ), ∃ π : Equiv.Perm (Fin n),
    ∀ (k : ℕ) (t : Fin n → ℂ), (∀ i : Fin n, k ≤ i.val → t i = 0) →
      ∀ j : Fin n, k ≤ j.val → ‖(M *ᵥ ∑ i, t i • x i) (π j)‖ ≤
        2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ ∑ l, t l • x l) (π i)‖ else 0
/-- 以 C n R d * logDiscr_5 K h₁ 作为左端的上界。 -/ def NumFieldFinrankCond_30 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IsIntegralHouseCond L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R)
      (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceAux_42 submoduleZMod_2 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentLamCond (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b x lam →
      |(d : ℝ) * Real.log (∏ j, lam j) + infinitePlaceMult_3 (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b| ≤ C n R d * logDiscr_5 K h₁
/-- 要求存在 a 使 IsIntegral ℤ a。 -/ def NumFieldFinrankCond_210 (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ a : K, IsIntegral ℤ a ∧
        ∀ w, ‖ξ w - w.embedding a‖ ≤ Real.exp (C d * (1 + Real.log |(discr K : ℝ)|))
/-- 要求存在 g 等，使所列约束同时成立。 -/ def NumFieldFinrankCond_39 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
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
/-- 规定所列各项矩阵条件。 -/ def MatrixMatrixCond_5 : Prop :=
  ∀ (A : Type) [CommRing A] (n s : ℕ) (M N : Matrix (Fin n) (Fin n) A),
    matrixAux_120 s (M * N) = matrixAux_120 s M * matrixAux_120 s N ∧ matrixAux_120 s (1 : Matrix (Fin n) (Fin n) A) = 1 ∧
    ∀ u : Fin s → Fin n → A, dim4 (fun b => M *ᵥ u b) = matrixAux_120 s M *ᵥ dim4 u
/-- 限制 v P.det 的上界。 -/ def AbsValMatrixCond_3 : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ) (s : ℕ) (P : Matrix (Fin s) (Fin s) A)
    (α a b : Fin s → ℝ) (E : ℝ), 0 ≤ E → (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
    (∀ i j, v (P i j) ≤ E * α i * min (a i) (b j)) →
    v P.det ≤ (Nat.factorial s : ℝ) * E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j)
/-- 规定 v P.det ≤ ∏ i, β i。 -/ def AbsValMaxCond : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ), (∀ p q : A, v (p + q) ≤ max (v p) (v q)) →
    ∀ (s : ℕ) (P : Matrix (Fin s) (Fin s) A) (β : Fin s → ℝ), (∀ i j, v (P i j) ≤ β i) →
      v P.det ≤ ∏ i, β i
/-- 要求存在 ξ 等，使所列约束同时成立。 -/ def NumFieldLinearIndependent_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n k : ℕ) (hk : k < n)
    (u : Fin n → Fin n → K), LinearIndependent K u →
    ∃ (ξ : Fin (n.choose (n - k)) → K) (y : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) → K),
      ξ ≠ 0 ∧ affHt ξ = affHt (dim4 (castLEAux u k hk.le)) ∧ LinearIndependent K y ∧
      (∀ c, ξ ⬝ᵥ y c = 0) ∧
      ∀ c, ∃ J : Finset (Fin n), ∃ hJA : J.card = n - k, (∃ i ∈ J, i.val < k) ∧
        y c = dim4 (fun a : Fin (n - k) => u (J.orderEmbOfFin hJA a))
/-- 限制 affHt (dim4 (castLEAux x k hk.le)) 的上界。 -/ def NumFieldFinrankCond_172 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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
/-- 用阶乘定义 kappa37。 -/ def kappa37 (IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ finitePlace_24 : ℕ → ℕ → ℕ → ℕ) (n R d s u : ℕ) : ℕ :=
  (C₃ n R d + finitePlace_24 n R d + 1) * (n + R + 2) ^ 2 * (d + 1) * (n.factorial + 1) * (s + 1) *
    (1 + ∑ k ∈ Finset.range n, IsUnitSubmonoidCond (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u)
/-- 规定 NumFieldFinrankCond_172 的适用条件。 -/ def ArithRothCond_15 : Prop :=
  ∀ (IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ finitePlace_24 : ℕ → ℕ → ℕ → ℕ), NumFieldFinrankCond_19 IsUnitSubmonoidCond → NumFieldFinrankCond_30 C₃ →
    NumFieldFinrankCond_39 finitePlace_24 → MatrixMatrixCond_5 → AbsValMatrixCond_3 → AbsValMaxCond → NumFieldLinearIndependent_2 → NumFieldFinrankCond_172 (kappa37 IsUnitSubmonoidCond C₃ finitePlace_24)
/-- 给出 submodAux_107 的计算公式。 -/ def NumFieldFinrankCond_34 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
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
/-- 限制 affineHeightDim T 的上界。 -/ def NumFieldSubmodCond_13 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K) (h₁ : ℝ),
    IsIntegralHouseCond L h₁ → 0 ≤ h₁ → ∀ T : Submodule K (Fin n → K), IsRigid L T →
      affineHeightDim T ≤ (4 : ℝ) ^ n * n * (h₁ + n)
/-- 要求存在 y 使 y ≠ 0。 -/ def NumFieldSubmodCond_3 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)), T ≠ ⊤ →
    ∃ y : Fin n → K, y ≠ 0 ∧ (∀ z ∈ T, y ⬝ᵥ z = 0) ∧ affHt y ≤ affineHeightDim T
/-- 要求存在满足所列约束的 m。 -/ def NumFieldFinrankCond_52 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin R → Fin n → K, ∃ m : Fin R → ℕ, (∀ r, 0 < m r) ∧
      IsIntegralHouseCond (fun r j => (m r : K) * L r j) (C n R d * (1 + listHeight L)) ∧
      ∀ r, Real.log (m r) ≤ C n R d * (1 + listHeight L)
/-- 要求存在 μ 使 μ ≠ 0。 -/ def NumFieldFinrankCond_42 (C : ℕ → ℕ) : Prop :=
  ∀ (n d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin n → K, x ≠ 0 → ∃ μ : K, μ ≠ 0 ∧ (∀ i, IsIntegral ℤ (μ * x i)) ∧
      (∀ w : InfinitePlace K, infiniteNorm w (μ • x) ≤ Real.exp (affHt x + C d * (1 + Real.log |(discr K : ℝ)|))) ∧
      Real.exp (-(C d * (1 + Real.log |(discr K : ℝ)|))) ≤ ∏ᶠ v : FinitePlace K, finiteNorm v (μ • x)
/-- 用幂定义 kappa38。 -/ def kappa38 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (naturalAux_49 : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  8 * n ^ 2 * (t + 1) *
      ((C₃ n R d + C₇ n R d + naturalAux_49 d + 1) * (Cₛ n R d + 1) * (n + R + 1) * (d + 1) * (R ^ n + 1)) *
      (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) +
    4 ^ n * n * (2 * Cₛ n R d + n + 1)
/-- 规定 ArithRothCond_6 的适用条件。 -/ def ArithRothCond_24 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (naturalAux_49 : ℕ → ℕ), NumFieldFinitePlaceCond_7 →
    NumFieldFinrankCond_30 C₃ → NumFieldFinrankCond_34 C₇ → NumFieldSubmodCond_13 → NumFieldSubmodCond_3 → NumFieldFinrankCond_52 Cₛ → NumFieldFinrankCond_42 naturalAux_49 →
    NumFieldFinrankCond_172 G → ArithRothCond_6 (kappa38 G C₃ C₇ Cₛ naturalAux_49)
/-- 要求存在 M 等，使所列约束同时成立。 -/ def NumFieldFinrankCond_128 (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ σ : F →+* ℂ,
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsGalois ℚ M) (ι : F →+* M)
      (τ : M →+* ℂ), τ.comp ι = σ ∧ Module.finrank ℚ M ≤ d.factorial ∧
      Real.log |(discr M : ℝ)| ≤ C d * (1 + Real.log |(discr F : ℝ)|)
/-- 规定左端为 affHt x。 -/ def NumFieldAffineHeightCond_4 : Prop :=
  ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (ι : F →+* M) (n : ℕ)
    (x : Fin n → F), affHt (fun i => ι (x i)) = affHt x
/-- 规定左端为 affHt x。 -/ def NumFieldAffineHeightCond_6 : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (g : M ≃+* M) (n : ℕ) (x : Fin n → M),
    affHt (fun i => g (x i)) = affHt x
/-- 要求存在 z 使 z ≠ 0。 -/ def NumFieldLogCond_19 : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (n : ℕ) (x : Fin n → ℤ) (y : Fin n → M), y ≠ 0 →
    y ⬝ᵥ (fun i => (x i : M)) = 0 →
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ z ⬝ᵥ x = 0 ∧
      Real.log (arithmeticRoth_4 z) ≤ (Module.finrank ℚ M : ℝ) * affHt y + Real.log (Module.finrank ℚ M)
/-- 用阶乘定义 adjoinMembership。 -/ def adjoinMembership (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  d.factorial * (C d + 1) * (∑ e ∈ Finset.range (d.factorial + 1), A n (R * e) e t) + d.factorial + 1
/-- 规定条件 ArithRothCond_4 (adjoinMembership A C)。 -/ def AdjoinMembershipCond : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ), ArithRothCond_6 A → NumFieldFinrankCond_128 C → NumFieldAffineHeightCond_4 →
    NumFieldAffineHeightCond_6 → NumFieldLogCond_19 → ArithRothCond_4 (adjoinMembership A C)
end Arithmetic.Roth.Subspace
end
end

/- P.M73054 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic
/-- 要求存在 p 等，使所列约束同时成立。 -/ def NumFieldFinrankCond_129 (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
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
/-- 规定 NumFieldFinrankCond_11 的适用条件。 -/ def CardCond_16 (B : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → NumFieldFinrankCond_11 d ι κ n s k (B k) (B k)
/-- 规定 NumFieldFinrankCond_129 的适用条件。 -/ def ArithRothCond_11 : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), 0 < k →
    NumFieldFinrankCond_11 d ι κ n s (5 * k ^ 2) J₀ Q → NumFieldFinrankCond_129 d ι κ n s k J₀ Q
/-- 取值为 (B (blockSize k) + 1) * (blockSize k + 1)。 -/ def kappa31 (B blockSize : ℕ → ℕ) (k : ℕ) : ℕ := (B (blockSize k) + 1) * (blockSize k + 1)
/-- 规定条件 CardCond_16 (kappa31 B blockSize)。 -/ def BlockSizeCardCondCond : Prop :=
  ∀ B blockSize : ℕ → ℕ, CardCond_5 B → BlockSizeCardCond blockSize → CardCond_16 (kappa31 B blockSize)
end Arithmetic.Roth.Subspace
end
end

/- P.M11975 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Arithmetic
/-- 证明条件 NumFieldFinrankCond_11。 -/ theorem hJHQ {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k J₀ Q J₁ Q₁ : ℕ}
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
/-- 证明条件 BlockSizeCardCondCond。 -/ theorem blockSizePowTwo : BlockSizeCardCondCond := by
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

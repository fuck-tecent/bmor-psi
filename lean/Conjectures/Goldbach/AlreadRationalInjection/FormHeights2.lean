import Conjectures.Goldbach.AlreadRationalInjection.FormHeights
import Conjectures.Goldbach.AlreadRationalInjection.IdealNormBounds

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
逐层估计辅助常数，累积各步骤的幂塔开销。对齐次线性式的高度求界，并控制例外子空间。
-/

/- P.M22709 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace.AlgHomExtMemSupRightTheory
open APF APF.PPM.WCP MvPolynomial
section copy
variable {K : Type} [Field K] {σ : Type}
/-- 由trans推出和式的上界。 -/
theorem totalDegreeLeB {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)
/-- 由整数约束推出幂的上界。 -/
theorem mvPolyLeG (s t : σ) {G k : ℕ} (hk : k ≤ G) :
    (X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K)).totalDegree ≤ G := by
  have h1 := totalDegree_mul (X s ^ k * X t ^ (G - k) : MvPolynomial σ K) (G.choose k : MvPolynomial σ K)
  have h2 := totalDegree_mul (X s ^ k : MvPolynomial σ K) (X t ^ (G - k))
  have h3 : ((G.choose k : ℕ) : MvPolynomial σ K).totalDegree = 0 := by
    rw [← map_natCast (C : K →+* MvPolynomial σ K)]
    exact totalDegree_C _
  simp only [totalDegree_X_pow] at h2
  omega
/-- 化简后证明乘积的上界。 -/
theorem mvPolyBound_26 (s x t y : σ) : (X s * X x + X t * X y : MvPolynomial σ K).totalDegree ≤ 2 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;> refine (totalDegree_mul _ _).trans ?_ <;> simp
/-- 分情形证明所需的Q₁存在。 -/
theorem totalDegreeEqAeval_8 (h : MvPolynomial (Fin 2) K) {δ : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (x y s t : σ) (M : K) (G : ℕ) :
    ∃ Q₁ Q₂ Q₃ : MvPolynomial σ K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      Q₃.totalDegree ≤ 2 * G + δ ∧
      C (M ^ G) * X y ^ δ = aeval ![X x, X y] h * Q₁ + X y ^ G * Q₂ + (X s * X x + X t * X y - C M) * Q₃ := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 0 ^ k * X 1 ^ (G - k)) = h * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 0 ^ k * X 1 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) k).mul (isHomogeneous_X_pow (R := K) (1 : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := SuppWt.isHomEqPow h0 hh hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  have hEval4 : rename ![x, y] h = aeval ![X x, X y] h := by
    have : (rename ![x, y] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial σ K) = aeval ![X x, X y] :=
      algHom_ext fun j => by fin_cases j <;> simp
    exact DFunLike.congr_fun this h
  set L : MvPolynomial σ K := X s * X x + X t * X y with hL
  have hsum : aeval ![X x, X y] h * (∑ k ∈ Finset.range (G + 1),
      X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) * rename ![x, y] (q₁ k)) +
      X y ^ G * (∑ k ∈ Finset.range (G + 1),
      X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) * rename ![x, y] (q₂ k)) = X y ^ δ * L ^ G := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, hL, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have algMap6 := congrArg (rename ![x, y]) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    simp only [map_mul, map_add, map_pow, rename_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      hEval4] at algMap6
    linear_combination (-(X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K))) * algMap6
  have hg : (∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)) * (L - C M) = L ^ G - C M ^ G :=
    geom_sum₂_mul _ _ _
  have hL2 : L.totalDegree ≤ 2 := mvPolyBound_26 s x t y
  have hD : (∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)).totalDegree ≤ 2 * G := by
    refine totalDegreeLeB _ _ _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have e1 := totalDegree_mul (L ^ i) (C M ^ (G - 1 - i))
    have e2 := totalDegree_pow L i
    have e3A := totalDegree_pow (C M : MvPolynomial σ K) (G - 1 - i)
    rw [totalDegree_C, mul_zero] at e3A
    have e4 := Nat.mul_le_mul_left i hL2
    omega
  refine ⟨∑ k ∈ Finset.range (G + 1), X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) * rename ![x, y] (q₁ k),
    ∑ k ∈ Finset.range (G + 1), X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) * rename ![x, y] (q₂ k),
    -(X y ^ δ * ∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)), ?_, ?_, ?_, ?_⟩
  · refine totalDegreeLeB _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvPolyLeG s t hk')
      ((totalDegree_rename_le _ _).trans (h₁ k).totalDegree_le)).trans (by omega))
  · refine totalDegreeLeB _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvPolyLeG s t hk')
      ((totalDegree_rename_le _ _).trans (h₂ k).totalDegree_le)).trans (by omega))
  · rw [totalDegree_neg]
    have := totalDegree_mul (X y ^ δ : MvPolynomial σ K) (∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i))
    rw [totalDegree_X_pow] at this
    omega
  · rw [map_pow]
    linear_combination (-1 : MvPolynomial σ K) * hsum + X y ^ δ * hg
end copy
/-- 用归纳法证明属于Finset.range。 -/
theorem infinitePlaceBound_8 (d infPlace : ℕ) (G : ℕ → ℕ) (n : ℕ) :
    d * infPlace + ∑ i ∈ Finset.range n, (d - 1) * G (i + 2) ≤ arithmeticRoth_33 d infPlace G (n + 1) := by
  induction n with
  | zero => simp [arithmeticRoth_33]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    show _ ≤ arithmeticRoth_33 d infPlace G (n + 1) + infPlace + (d - 1) * G (n + 2)
    omega
/-- 用归纳法证明和式的上界。 -/
theorem infinitePlaceBound_6 (d infPlace : ℕ) (G : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    arithmeticRoth_33 d infPlace G (a + 1) ≤ arithmeticRoth_33 d infPlace G (b + 1) := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    refine ih.trans ?_
    show _ ≤ arithmeticRoth_33 d infPlace G (b + 1) + infPlace + (d - 1) * G (b + 2)
    omega
/-- 用外延性验证和式的上界。 -/
theorem infinitePlaceBound_4 (d infPlace : ℕ) (G : ℕ → ℕ) {n : ℕ} (hn : n ≤ d) :
    ∑ i : Fin d, (infPlace + if (i : ℕ) < n then (d - 1) * G ((i : ℕ) + 2) else 0) ≤ arithmeticRoth_33 d infPlace G (n + 1) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have e1 := Fin.sum_univ_eq_sum_range (fun i => if i < n then (d - 1) * G (i + 2) else 0) d
  rw [e1]
  have hs : ∑ i ∈ Finset.range d, (if i < n then (d - 1) * G (i + 2) else 0) =
      ∑ i ∈ Finset.range n, (d - 1) * G (i + 2) := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact infinitePlaceBound_8 d infPlace G n
section fmA
variable {K : Type} [Field K] {d : ℕ}
/-- 由aeval构造mvPolyAux_522。 -/
def mvPolyAux_522 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (Fin d × Fin 2) K :=
  aeval (![X (i, 0), X (i, 1)] : Fin 2 → MvPolynomial (Fin d × Fin 2) K) (h i)
/-- 以乘积定义mvPolyAux_662。 -/
def mvPolyAux_662 (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) : MvPolynomial (Fin d × Fin 2) K :=
  X (i, 1) ^ δ i * (∏ i' ∈ Finset.univ.erase i, X (i', 1)) ^ G ((i : ℕ) + 2)
/-- 按条件分段定义mvPolyAux_418。 -/
def mvPolyAux_418 (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) (i : Fin d) :
    MvPolynomial (Fin d × Fin 2) K :=
  if n ≤ (i : ℕ) then mvPolyAux_522 h i else mvPolyAux_662 δ G i
/-- 以乘积定义mvPolyAux_43。 -/
def mvPolyAux_43 (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) :
    MvPolynomial (Fin d × Fin 2) K :=
  ∏ i, mvPolyAux_418 h δ G n i
/-- 改写后证明mvPolyAux_522的上界。 -/
theorem mvPolyBound_18 (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ)
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (i : Fin d) : (mvPolyAux_522 h i).totalDegree ≤ δ i := by
  have H : (mvPolyAux_522 h i).IsHomogeneous (1 * δ i) := by
    unfold mvPolyAux_522
    rw [aeval_def]
    refine (hh i).eval₂ _ _ (fun c => isHomogeneous_C _ c) (fun k => ?_)
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_X _ _
  rw [one_mul] at H
  exact H.totalDegree_le
/-- 改写后证明乘积的上界。 -/
theorem mvPolyLeCard_5 {σ ι : Type} (s : Finset ι) (f : ι → σ) :
    (∏ i ∈ s, (X (f i) : MvPolynomial σ K)).totalDegree ≤ s.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [totalDegree_X]
/-- 改写后证明mvPolyAux_662的上界。 -/
theorem mvPolyAux_651 (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) :
    (mvPolyAux_662 (K := K) δ G i).totalDegree ≤ δ i + (d - 1) * G ((i : ℕ) + 2) := by
  unfold mvPolyAux_662
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · refine (totalDegree_pow _ _).trans ?_
    have h1 := mvPolyLeCard_5 (K := K) (Finset.univ.erase i) (fun i' : Fin d => (i', (1 : Fin 2)))
    have h2 : (Finset.univ.erase i).card = d - 1 := by simp
    rw [h2] at h1
    rw [Nat.mul_comm (d - 1)]
    exact Nat.mul_le_mul_left _ h1
/-- 分情形证明mvPolyAux_418的上界。 -/
theorem mvPolyLeInfinitePlace {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G : ℕ → ℕ) {infPlace : ℕ}
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (hδ : ∀ i, δ i ≤ infPlace) (n : ℕ) (i : Fin d) :
    (mvPolyAux_418 h δ G n i).totalDegree ≤ infPlace + if (i : ℕ) < n then (d - 1) * G ((i : ℕ) + 2) else 0 := by
  unfold mvPolyAux_418
  by_cases hni : n ≤ (i : ℕ)
  · rw [if_pos hni, if_neg (by omega), add_zero]
    exact (mvPolyBound_18 h δ hh i).trans (hδ i)
  · rw [if_neg hni, if_pos (by omega)]
    exact (mvPolyAux_651 δ G i).trans (by have := hδ i; omega)
/-- 由mvPolyAux_43推出mvPolyAux_43的上界。 -/
theorem mvPolyLeInfinitePlace_2 {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G : ℕ → ℕ) {infPlace : ℕ}
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (hδ : ∀ i, δ i ≤ infPlace) {n : ℕ} (hn : n ≤ d) :
    (mvPolyAux_43 h δ G n).totalDegree ≤ arithmeticRoth_33 d infPlace G (n + 1) := by
  unfold mvPolyAux_43
  exact ((totalDegree_finsetProd _ _).trans
    (Finset.sum_le_sum fun i _ => mvPolyLeInfinitePlace G hh hδ n i)).trans (infinitePlaceBound_4 d infPlace G hn)
/-- 分情形证明mvPolyAux_43恒等式。 -/
theorem mvPolyEqUniv_2 (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) {j : ℕ} (hj : j < d) :
    mvPolyAux_43 h δ G j = mvPolyAux_522 h ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, mvPolyAux_418 h δ G j i ∧
    mvPolyAux_43 h δ G (j + 1) = mvPolyAux_662 δ G ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, mvPolyAux_418 h δ G j i := by
  constructor
  · rw [mvPolyAux_43, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    simp [mvPolyAux_418]
  · rw [mvPolyAux_43, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    · simp [mvPolyAux_418]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have hNeA : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [mvPolyAux_418]
      by_cases h1 : j ≤ (i : ℕ)
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]
variable {ι : Type}
/-- 逐点定义arithmeticRoth_79。 -/
def arithmeticRoth_79 (a cc : ι) : Fin d × Fin 2 → ι × Fin d := fun q => (![a, cc] q.2, q.1)
/-- 由rename构造mvPolyAux_681。 -/
def mvPolyAux_681 (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) :
    MvPolynomial (ι × Fin d) K :=
  rename (arithmeticRoth_79 a cc) (mvPolyAux_43 h δ G n)
/-- 化简后证明rename恒等式。 -/
theorem renameEqAeval_5 (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (arithmeticRoth_79 a cc) (mvPolyAux_522 h i) = aeval ![X (a, i), X (cc, i)] (h i) := by
  have : (rename (arithmeticRoth_79 a cc)).comp
      (aeval (![X (i, 0), X (i, 1)] : Fin 2 → MvPolynomial (Fin d × Fin 2) K)) =
      (aeval ![X (a, i), X (cc, i)] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (ι × Fin d) K) :=
    algHom_ext fun b => by fin_cases b <;> simp [arithmeticRoth_79]
  exact DFunLike.congr_fun this (h i)
/-- 化简后证明rename恒等式。 -/
theorem renameMvPoly (a cc : ι) (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) :
    rename (arithmeticRoth_79 a cc) (mvPolyAux_662 (K := K) δ G i) =
      X (cc, i) ^ δ i * (∏ i' ∈ Finset.univ.erase i, X (cc, i')) ^ G ((i : ℕ) + 2) := by
  simp [mvPolyAux_662, arithmeticRoth_79, map_prod]
/-- 改写后证明mvPolyAux_681恒等式。 -/
theorem mvPolyEqAeval_20 (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) :
    mvPolyAux_681 a cc h δ G 0 = ∏ i, aeval ![X (a, i), X (cc, i)] (h i) := by
  unfold mvPolyAux_681 mvPolyAux_43
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [mvPolyAux_418, if_pos (Nat.zero_le _), renameEqAeval_5]
/-- 改写后证明所需的e存在。 -/
theorem mvPolyEqProd_3 (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) :
    ∃ e : Fin d → ℕ, mvPolyAux_681 a cc h δ G d = ∏ i, X (cc, i) ^ e i := by
  let P : MvPolynomial (ι × Fin d) K → Prop := fun f => ∃ e : Fin d → ℕ, f = ∏ i, X (cc, i) ^ e i
  have hmul : ∀ f g, P f → P g → P (f * g) := by
    rintro f g ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
    exact ⟨e₁ + e₂, by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]⟩
  have honeA : P 1 := ⟨0, by simp⟩
  have hpowA : ∀ f (n : ℕ), P f → P (f ^ n) := by
    rintro f n ⟨e, rfl⟩
    exact ⟨fun i => e i * n, by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => (pow_mul _ _ _).symm⟩
  have hX : ∀ i : Fin d, P (X (cc, i)) := by
    intro i
    refine ⟨Pi.single i 1, ?_⟩
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
    simp
  have hprodA : ∀ s : Finset (Fin d), P (∏ i ∈ s, X (cc, i)) :=
    fun s => Finset.prod_induction _ P hmul honeA fun i _ => hX i
  show P (mvPolyAux_681 a cc h δ G d)
  unfold mvPolyAux_681 mvPolyAux_43
  rw [map_prod]
  refine Finset.prod_induction _ P hmul honeA fun i _ => ?_
  rw [mvPolyAux_418, if_neg (not_le.2 i.isLt), renameMvPoly]
  exact hmul _ _ (hpowA _ _ (hX i)) (hpowA _ _ (hprodA _))
/-- 由整数约束推出所需的A存在。 -/
theorem totalDegreeEqMvPoly_2 (a cc s₀ t₀ : ι) {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G : ℕ → ℕ) (M : K)
    {infPlace : ℕ} (hh : ∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ infPlace) {j : ℕ} (hj : j < d) :
    ∃ A B Cc : MvPolynomial (ι × Fin d) K,
      A.totalDegree ≤ (d - 1) * G (j + 2) + 2 * G (j + 2) ∧
      B.totalDegree ≤ arithmeticRoth_33 d infPlace G (j + 1) + (G (j + 2) + infPlace) ∧
      Cc.totalDegree ≤ arithmeticRoth_33 d infPlace G (j + 1) + (d - 1) * G (j + 2) + (2 * G (j + 2) + infPlace) ∧
      C (M ^ G (j + 2)) * mvPolyAux_681 a cc h δ G (j + 1) = mvPolyAux_681 a cc h δ G j * A +
        (∏ i, X (cc, i)) ^ G (j + 2) * B +
        (X (s₀, ⟨j, hj⟩) * X (a, ⟨j, hj⟩) + X (t₀, ⟨j, hj⟩) * X (cc, ⟨j, hj⟩) - C M) * Cc := by
  obtain ⟨hF, hF1Aux⟩ := mvPolyEqUniv_2 h δ G hj
  set i0 : Fin d := ⟨j, hj⟩ with hi0Aux
  obtain ⟨Q₁, Q₂, Q₃, d1, d2, d3, hE⟩ := totalDegreeEqAeval_8 (h i0) (hh i0).1 (hh i0).2.1
    (a, i0) (cc, i0) (s₀, i0) (t₀, i0) M (G (j + 2))
  set R := ∏ i ∈ Finset.univ.erase i0, mvPolyAux_418 h δ G j i with hR
  set C' : MvPolynomial (ι × Fin d) K := (∏ i' ∈ Finset.univ.erase i0, X (cc, i')) ^ G (j + 2) with hC'
  have rangeConst : (X (cc, i0) : MvPolynomial (ι × Fin d) K) ^ G (j + 2) * C' = (∏ i, X (cc, i)) ^ G (j + 2) := by
    rw [hC', ← mul_pow]
    exact congrArg (· ^ G (j + 2)) (Finset.mul_prod_erase Finset.univ
      (fun i => (X (cc, i) : MvPolynomial (ι × Fin d) K)) (Finset.mem_univ i0))
  have hM : rename (arithmeticRoth_79 a cc) (mvPolyAux_662 (K := K) δ G i0) = X (cc, i0) ^ δ i0 * C' :=
    renameMvPoly a cc δ G i0
  have hidAux : C (M ^ G (j + 2)) * mvPolyAux_681 a cc h δ G (j + 1) = mvPolyAux_681 a cc h δ G j * (C' * Q₁) +
      (∏ i, X (cc, i)) ^ G (j + 2) * (rename (arithmeticRoth_79 a cc) R * Q₂) +
      (X (s₀, i0) * X (a, i0) + X (t₀, i0) * X (cc, i0) - C M) * (rename (arithmeticRoth_79 a cc) R * C' * Q₃) := by
    unfold mvPolyAux_681
    rw [hF1Aux, hF, map_mul, map_mul, hM, renameEqAeval_5]
    linear_combination (rename (arithmeticRoth_79 a cc) R * C') * hE + (rename (arithmeticRoth_79 a cc) R * Q₂) * rangeConst
  have hInsertNotMem : R.totalDegree ≤ arithmeticRoth_33 d infPlace G (j + 1) :=
    ((totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      mvPolyLeInfinitePlace G (fun i => (hh i).2.1) (fun i => (hh i).2.2) j i).trans
      (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)))).trans (infinitePlaceBound_4 d infPlace G hj.le)
  have hTotalDegreeRenameLeEq := (totalDegree_rename_le (arithmeticRoth_79 a cc) R).trans hInsertNotMem
  have hTotalDegreeEqBy_10 : C'.totalDegree ≤ (d - 1) * G (j + 2) := by
    refine (totalDegree_pow _ _).trans ?_
    have h1 := mvPolyLeCard_5 (K := K) (Finset.univ.erase i0) (fun i' : Fin d => (cc, i'))
    have h2 : (Finset.univ.erase i0).card = d - 1 := by simp
    rw [h2] at h1
    rw [Nat.mul_comm (d - 1)]
    exact Nat.mul_le_mul_left _ h1
  have hδ := (hh i0).2.2
  refine ⟨C' * Q₁, rename (arithmeticRoth_79 a cc) R * Q₂, rename (arithmeticRoth_79 a cc) R * C' * Q₃, ?_, ?_, ?_, hidAux⟩
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact (totalDegree_mul _ _).trans (by omega)
  · have e1 := totalDegree_mul (rename (arithmeticRoth_79 a cc) R * C') Q₃
    have e2 := totalDegree_mul (rename (arithmeticRoth_79 a cc) R) C'
    omega
end fmA
/-- 分情形证明所需的e存在。 -/
theorem grpOverMemAdd {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {d m k kkA infPlace kY : ℕ} {r : Pt p (κ × Fin d) (psIdl K fun _ : ι × Fin d => m + 1)}
    {mvPIffVal : ℕ → ι} {τ : ι → ℝ} {γ : ℕ → ℝ} {g G : ℕ → ℕ} {a cc s₀ t₀ : ι} {M₀ : K}
    {Y : psIdl K fun _ : ι × Fin d => m + 1} {realAux_134 : ℝ} {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ}
    (hd : 1 ≤ d) (hM : M₀ ≠ 0) (hτ : ∀ x, 0 ≤ τ x)
    (hst : ∀ j, 1 ≤ j → j ≤ d → mvPIffVal j = cc ∧ g j = G (j + 1) ∧
      realAux_134 + max (τ a) (τ cc) * arithmeticRoth_33 d infPlace G (j + 1) ≤ γ j)
    (hkkImpl : kY + 4 * (arithmeticRoth_33 d infPlace G (d + 1) + G (d + 1) + infPlace + 2) ≤ kkA) (hk : 2 * kkA ≤ k)
    (hrel : ∀ i, grpOver p _ K (X (s₀, i) * X (a, i) + X (t₀, i) * X (cc, i) - C M₀) ∈ sm15 p K (m + 1) k r)
    (hh : ∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ infPlace)
    (hHahnSeriesEq : Y ∈ smDep p (fun _ : ι × Fin d => m + 1) K 1 kY)
    (hYMemSubmodDep : Y ∈ smDep p (fun _ : ι × Fin d => m + 1) K (fun x => τ x.1) realAux_134)
    (hF1Aux : Y * grpOver p _ K (∏ i, aeval ![X (a, i), X (cc, i)] (h i)) ∈
      (submodAux_280 p K d m k r mvPIffVal τ γ g 1 ⊔ sm15 p K (m + 1) k r) * smDep p (fun _ : ι × Fin d => m + 1) K 1 kkA) :
    ∃ e : Fin d → ℕ, Y * grpOver p _ K (∏ i, X (cc, i) ^ e i) ∈ submodAux_280 p K d m k r mvPIffVal τ γ g (d + 1) := by
  obtain ⟨e, he⟩ := mvPolyEqProd_3 (K := K) a cc h δ G
  refine ⟨e, ?_⟩
  rw [← he]
  have hmxImpl : 0 ≤ max (τ a) (τ cc) := le_max_of_le_left (hτ a)
  have hMulEqAlgebraMap : ∀ v : Fin d × Fin 2, (fun x : ι × Fin d => τ x.1) (arithmeticRoth_79 a cc v) ≤ max (τ a) (τ cc) := by
    rintro ⟨i, b⟩
    fin_cases b
    · first | exact le_max_left _ _ | simp [arithmeticRoth_79]
    · first | exact le_max_right _ _ | simp [arithmeticRoth_79]
  have hdegAux : ∀ n, 1 ≤ n → n ≤ d →
      Y * grpOver p _ K (mvPolyAux_681 a cc h δ G n) ∈ smDep p (fun _ : ι × Fin d => m + 1) K 1 (k : ℝ) ∧
      Y * grpOver p _ K (mvPolyAux_681 a cc h δ G n) ∈ smDep p (fun _ : ι × Fin d => m + 1) K (fun x => τ x.1) (γ n) := by
    intro n h1 hn
    have hdn := mvPolyLeInfinitePlace_2 G (fun i => (hh i).2.1) (fun i => (hh i).2.2) hn
    have hmono := infinitePlaceBound_6 d infPlace G hn
    obtain ⟨-, -, hγ⟩ := hst n h1 hn
    constructor
    · have hb := totalDegreeMembership (p := p) (m := m) (mvPolyAux_681 a cc h δ G n)
        ((totalDegree_rename_le _ _).trans (hdn.trans hmono))
      refine qMemDep (mulDep hHahnSeriesEq hb) ?_
      exact_mod_cast (show kY + arithmeticRoth_33 d infPlace G (d + 1) ≤ k by omega)
    · have hb := grpOverMemSubmodDep_8 (p := p) (m := m) (ω := fun x : ι × Fin d => τ x.1) hmxImpl (arithmeticRoth_79 a cc) hMulEqAlgebraMap (mvPolyAux_43 h δ G n)
      refine qMemDep (mulDep hYMemSubmodDep hb) (le_trans ?_ hγ)
      have hc : ((mvPolyAux_43 h δ G n).totalDegree : ℝ) ≤ arithmeticRoth_33 d infPlace G (n + 1) := by exact_mod_cast hdn
      linarith [mul_le_mul_of_nonneg_left hc hmxImpl]
  refine arithmeticMembership_2 (rr := r) (τ := fun x : ι × Fin d => τ x.1) (γ := γ)
    (U := fun j (_ : Unit) => (∏ i, grpOver p (fun _ : ι × Fin d => m + 1) K (X (mvPIffVal j, i))) ^ g j)
    (kkA := kkA) (fun n => Y * grpOver p _ K (mvPolyAux_681 a cc h δ G n)) hd hk ?_ ?_ hdegAux
  · show Y * grpOver p _ K (mvPolyAux_681 a cc h δ G 0) ∈ _
    rw [mvPolyEqAeval_20]
    exact hF1Aux
  · intro j hj _
    obtain ⟨hLeadingCoeffEq, hg, -⟩ := hst (j + 1) (by omega) (by omega)
    obtain ⟨A, B, Cc, dA, dBImpl, modularFormDiscr_2, hidAux⟩ := totalDegreeEqMvPoly_2 a cc s₀ t₀ G M₀ hh hj
    have hg' : g (j + 1) = G (j + 2) := hg
    have hA1 : (d - 1) * G (j + 2) ≤ arithmeticRoth_33 d infPlace G (j + 2) := by
      show _ ≤ arithmeticRoth_33 d infPlace G (j + 1) + infPlace + (d - 1) * G (j + 2)
      omega
    have hA : (d - 1) * G (j + 2) ≤ arithmeticRoth_33 d infPlace G (d + 1) :=
      hA1.trans (infinitePlaceBound_6 d infPlace G (show j + 1 ≤ d by omega))
    have hDenEqOne : arithmeticRoth_33 d infPlace G (j + 1) ≤ arithmeticRoth_33 d infPlace G (d + 1) := infinitePlaceBound_6 d infPlace G hj.le
    have hG : G (j + 2) ≤ arithmeticRoth_33 d infPlace G (d + 1) + G (d + 1) := by
      by_cases h1 : d = 1
      · have : j + 2 = d + 1 := by omega
        rw [this]
        omega
      · have : G (j + 2) ≤ (d - 1) * G (j + 2) := Nat.le_mul_of_pos_left _ (by omega)
        omega
    have hb : ∀ f : MvPolynomial (ι × Fin d) K, ∀ N : ℕ, f.totalDegree ≤ N → N ≤ kkA →
        grpOver p (fun _ : ι × Fin d => m + 1) K f ∈ smDep p (fun _ : ι × Fin d => m + 1) K 1 (kkA : ℝ) :=
      fun f N hf hN => totalDegreeMembership f (hf.trans hN)
    have hYbEqLam : ∀ f : MvPolynomial (ι × Fin d) K, ∀ N : ℕ, f.totalDegree ≤ N → kY + N ≤ kkA →
        Y * grpOver p (fun _ : ι × Fin d => m + 1) K f ∈ smDep p (fun _ : ι × Fin d => m + 1) K 1 (kkA : ℝ) :=
      fun f N hf hN => qMemDep (mulDep hHahnSeriesEq (totalDegreeMembership f hf)) (by exact_mod_cast hN)
    have hc : M₀ ^ G (j + 2) ≠ 0 := pow_ne_zero _ hM
    show Y * grpOver p _ K (mvPolyAux_681 a cc h δ G (j + 1)) ∈ (Submodule.span K
        {(∏ i, grpOver p (fun _ : ι × Fin d => m + 1) K (X (mvPIffVal (j + 1), i))) ^ g (j + 1)} ⊔ sm15 p K (m + 1) k r ⊔
        Submodule.span K {Y * grpOver p _ K (mvPolyAux_681 a cc h δ G j)}) * smDep p (fun _ : ι × Fin d => m + 1) K 1 (kkA : ℝ)
    rw [hLeadingCoeffEq, hg']
    refine (Submodule.smul_mem_iff _ hc).1 ?_
    have hEq34 := congrArg (grpOver p (fun _ : ι × Fin d => m + 1) K) hidAux
    simp only [map_add, map_mul, map_pow, map_prod, grpOverEq_5] at hEq34
    have key : (M₀ ^ G (j + 2)) • (Y * grpOver p _ K (mvPolyAux_681 a cc h δ G (j + 1))) =
        Y * grpOver p _ K (mvPolyAux_681 a cc h δ G j) * grpOver p _ K A +
        (∏ i, grpOver p (fun _ : ι × Fin d => m + 1) K (X (cc, i))) ^ G (j + 2) * (Y * grpOver p _ K B) +
        grpOver p _ K (X (s₀, ⟨j, hj⟩) * X (a, ⟨j, hj⟩) + X (t₀, ⟨j, hj⟩) * X (cc, ⟨j, hj⟩) - C M₀) *
          (Y * grpOver p _ K Cc) := by
      rw [Algebra.smul_def, map_pow]
      linear_combination Y * hEq34
    rw [key]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (hb A _ dA (by omega))
    · exact Submodule.mul_mem_mul
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
        (hYbEqLam B _ dBImpl (by omega))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_right (hrel _)))
        (hYbEqLam Cc _ modularFormDiscr_2 (by omega))
end Arithmetic.Roth.Subspace.AlgHomExtMemSupRightTheory
namespace Arithmetic.Roth.Subspace
open APF
/-- 由kkA推出该结论。 -/
theorem infinitePlaceHaveI : PrimeInfinitePlaceCond := by
  intro p _ ι κ _ _ _ d m k kkA infPlace kY r mvPIffVal τ γ g G a cc s₀ t₀ M₀ Y realAux_134 h δ hd _ hM hτ hst hkkImpl hk hrel hh hHahnSeriesEq hYMemSubmodDep hF1Aux
  haveI : CharP (ResGeo.PFC p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResGeo.PFC p)).injective p
  have hM' : ((M₀ : ℤ) : ResGeo.PFC p) ≠ 0 := fun e => hM ((CharP.intCast_eq_zero_iff (ResGeo.PFC p) p M₀).1 e)
  exact AlgHomExtMemSupRightTheory.grpOverMemAdd hd hM' hτ hst hkkImpl hk hrel hh hHahnSeriesEq hYMemSubmodDep hF1Aux
end Arithmetic.Roth.Subspace
end
end

/- P.M35475 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 要求所需的i存在。 -/
def NumFieldFinrankCond_163 (A : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (m : ℕ) (c β : Fin m → K) (k : ℤ), (∀ l, β l ≠ 0) → c ≠ 0 → ∑ l, c l * β l ^ k = 0 →
      ∃ i j, i ≠ j ∧ c i ≠ 0 ∧ c j ≠ 0 ∧
        |(k : ℝ)| * formHeight ![β i / β j] ≤
          2 * ((m : ℝ) ^ 2 + 2) * ∑ l, (formHeight ![c l] + formHeight ![β l]) +
            rangeSup A m d * (1 + Real.log |(discr K : ℝ)|)
/-- 要求乘积至少为一。 -/
def NumFieldFinrankCond_65 (algMapA : ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d → ∀ γ : K, γ ≠ 0 →
    (∀ m : ℕ, 0 < m → γ ^ m ≠ 1) → 1 ≤ (algMapA d : ℝ) * formHeight ![γ]
/-- 要求求值的上界。 -/
def NumFieldPolyCond_18 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (P : Polynomial K), P.natDegree ≤ e → ∀ k : ℤ,
    formHeight ![P.eval (k : K)] ≤ formHeight (fun j : Fin (e + 1) => P.coeff j) +
      e * Real.log (|(k : ℝ)| + 1) + Real.log ((e : ℝ) + 1)
/-- 要求formHeight的上界。 -/
def NumFieldFormHeightCond_5 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (α : Fin n → K) (l : Fin n), formHeight ![α l] ≤ formHeight α
/-- 要求幂的上界。 -/
def LogCond_30 : Prop :=
  ∀ u a b : ℝ, 0 ≤ u → 0 ≤ b → u ≤ a + b * Real.log (u + 1) → u ≤ 2 * a + b ^ 2
/-- 用幂运算定义algebraMapAux_16。 -/
def algebraMapAux_16 (A : ℕ → ℕ → ℕ → ℕ) (algMapA : ℕ → ℕ) (n e d : ℕ) : ℕ :=
  2 * algMapA d * (2 * (n ^ 2 + 2) * (n + 1 + n * e) + rangeSup A n d) + (algMapA d * (2 * (n ^ 2 + 2) * n * e)) ^ 2
end Arithmetic.Roth.Subspace
end
end

/- P.M99562 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K]
/-- 由线性关系推出formHeight为零。 -/
private theorem formHeightEqZero (hH : NumFieldFormHeightCond_3) : formHeight ![(1 : K)] = 0 := by
  have h := (hH K).2.1 (1 : K) 2 one_ne_zero
  have h2 : |((2 : ℤ) : ℝ)| = 2 := by norm_num
  rw [one_zpow, h2] at h
  linarith
/-- 由线性关系推出formHeight为零。 -/
private theorem formHeightEqZero_3 (hH : NumFieldFormHeightCond_3) : formHeight ![(-1 : K)] = 0 := by
  have h := (hH K).2.1 (-1 : K) 2 (neg_ne_zero.mpr one_ne_zero)
  have e : (-1 : K) ^ (2 : ℤ) = 1 := by norm_num
  have h2 : |((2 : ℤ) : ℝ)| = 2 := by norm_num
  rw [e, h2, formHeightEqZero hH] at h
  linarith
/-- 改写后证明formHeight恒等式。 -/
private theorem formHeightEq_4 (hH : NumFieldFormHeightCond_3) {a : K} (ha : a ≠ 0) : formHeight ![a⁻¹] = formHeight ![a] := by
  have h := (hH K).2.1 a (-1) ha
  have h1 : |((-1 : ℤ) : ℝ)| = 1 := by norm_num
  rw [zpow_neg_one, h1, one_mul] at h
  exact h
/-- 改写后证明商的上界。 -/
private theorem formHeightBound_7 (hH : NumFieldFormHeightCond_3) (a : K) {b : K} (hb : b ≠ 0) :
    formHeight ![a / b] ≤ formHeight ![a] + formHeight ![b] := by
  rw [div_eq_mul_inv, ← formHeightEq_4 hH hb]
  exact (hH K).1 a b⁻¹
/-- 由线性关系推出乘积的上界。 -/
private theorem formHeightZpowNeZero (hH : NumFieldFormHeightCond_3) {ci cjA bi bjImpl : K} (k : ℤ) (hci : ci ≠ 0)
    (hcj : cjA ≠ 0) (hbiAux : bi ≠ 0) (hbj : bjImpl ≠ 0) :
    |(k : ℝ)| * formHeight ![bi / bjImpl] ≤ formHeight ![ci * bi ^ k / (cjA * bjImpl ^ k)] + formHeight ![ci] + formHeight ![cjA] := by
  have h1 : bjImpl ^ k ≠ 0 := zpow_ne_zero k hbj
  have h2 : cjA * bjImpl ^ k * ci ≠ 0 := mul_ne_zero (mul_ne_zero hcj h1) hci
  have hq : (bi / bjImpl) ^ k = ci * bi ^ k / (cjA * bjImpl ^ k) * (cjA / ci) := by
    rw [div_zpow, div_mul_div_comm, div_eq_div_iff h1 h2]
    ring
  rw [← (hH K).2.1 (bi / bjImpl) k (div_ne_zero hbiAux hbj), hq]
  have h3 := (hH K).1 (ci * bi ^ k / (cjA * bjImpl ^ k)) (cjA / ci)
  have h4 := formHeightBound_7 hH cjA hci
  linarith
/-- 逐步推得和式的上界。 -/
private theorem sumBound_232 {α ι : Type} [Fintype ι] (U : α → ℝ) (f : ι → α → ℝ)
    (hf : ∀ q, (Function.support (f q)).Finite)
    (hU : Function.support U ⊆ ⋃ q, Function.support (f q))
    (hptAux : ∀ v, U v ≤ ∑ q, f q v) : ∑ᶠ v, U v ≤ ∑ q, ∑ᶠ v, f q v := by
  classical
  let S : Finset α := Finset.univ.biUnion fun q => (hf q).toFinset
  have hfSAux : ∀ q, Function.support (f q) ⊆ (S : Set α) := fun q v hvAux =>
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, (hf q).mem_toFinset.mpr hvAux⟩)
  have hUS : Function.support U ⊆ (S : Set α) := by
    intro v hvAux
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hU hvAux)
    exact hfSAux q hq
  rw [finsum_eq_sum_of_support_subset U hUS]
  calc ∑ v ∈ S, U v ≤ ∑ v ∈ S, ∑ q, f q v := Finset.sum_le_sum fun v _ => hptAux v
    _ = ∑ q, ∑ v ∈ S, f q v := Finset.sum_comm
    _ = ∑ q, ∑ᶠ v, f q v :=
        Finset.sum_congr rfl fun q _ => (finsum_eq_sum_of_support_subset (f q) (hfSAux q)).symm
/-- 分情形证明logRadical的上界。 -/
private theorem formHeightBound_9 (hH : NumFieldFormHeightCond_3) {n : ℕ} (x : Fin (n + 1) → K) {ι : Type} [Fintype ι]
    (g : ι → K) (hg : ∀ q, g q ≠ 0)
    (hcov : ∀ v : FinitePlace K, (∃ i j, v (x i) ≠ v (x j)) → ∃ q, v (g q) ≠ 1) :
    logRadical x ≤ ∑ q, 2 * formHeight ![g q] := by
  have hL0Aux : ∀ v : FinitePlace K, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    fun v => Real.log_natCast_nonneg _
  have hd0Aux : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  have hq : ∀ q, (∑ᶠ v : FinitePlace K, if v (g q) ≠ 1 then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ) ≤
      2 * formHeight ![g q] := fun q => (hH K).2.2.2.2 (g q) (hg q)
  have hP0 : ∀ (q : ι) (v : FinitePlace K), 0 ≤ (if v (g q) ≠ 1 then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) := by
    intro q v
    by_cases h : v (g q) ≠ 1
    · rw [ite_eq_left h]; exact hL0Aux v
    · rw [ite_eq_right h]
  unfold logRadical
  refine le_trans (div_le_div_of_nonneg_right (sumBound_232 _
    (fun q (v : FinitePlace K) => if v (g q) ≠ 1 then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) ?_ ?_ ?_) hd0Aux) ?_
  · intro q
    have hfin : (Function.mulSupport fun v : FinitePlace K => v (g q)).Finite :=
      FinitePlace.hasFiniteMulSupport (hg q)
    refine hfin.subset ?_
    intro v hvAux
    rw [Function.mem_support] at hvAux
    rw [Function.mem_mulSupport]
    intro h1
    exact hvAux (by simp [h1])
  · intro v hvAux
    rw [Function.mem_support] at hvAux
    by_cases hex : ∃ i j, v (x i) ≠ v (x j)
    · rw [ite_eq_left hex] at hvAux
      obtain ⟨q, hq1Aux⟩ := hcov v hex
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      rw [Function.mem_support]
      rw [ite_eq_left hq1Aux]
      exact hvAux
    · rw [ite_eq_right hex] at hvAux
      exact absurd rfl hvAux
  · intro v
    by_cases hex : ∃ i j, v (x i) ≠ v (x j)
    · rw [ite_eq_left hex]
      obtain ⟨q, hq1Aux⟩ := hcov v hex
      calc Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
          = (if v (g q) ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) :=
            (ite_eq_left hq1Aux).symm
        _ ≤ ∑ q, (if v (g q) ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) :=
            Finset.single_le_sum (f := fun q => if v (g q) ≠ 1 then
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0)
              (fun q _ => hP0 q v) (Finset.mem_univ q)
    · rw [ite_eq_right hex]
      exact Finset.sum_nonneg fun q _ => hP0 q v
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun q _ => hq q
/-- 用反证法证明该结论。 -/
theorem mulEqZeroAbsurd {A : ℕ → ℕ → ℕ → ℕ} (hN : ManyTermAbcWith A) (hM : CardCond_42)
    (hH : NumFieldFormHeightCond_3) : NumFieldFinrankCond_163 A := by
  intro K _ _ d hd m c β k hβ hc hsum
  set y : Fin m → K := fun l => c l * β l ^ k with hy
  have hy0 : y ≠ 0 := by
    intro h
    apply hc
    funext l
    have h1 : c l * β l ^ k = 0 := congrFun h l
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 (zpow_ne_zero k (hβ l))
  obtain ⟨I, hI2, hIneImpl, hInfinitePlaceBound, hHfinCompExistsMinImage⟩ := hM K m y hsum hy0
  have hCEq_3 : ∀ l ∈ I, c l ≠ 0 := fun l hl h0 =>
    hIneImpl l hl (show c l * β l ^ k = 0 by rw [h0, zero_mul])
  have hF0 : ∀ a : K, 0 ≤ formHeight ![a] := fun a => formHeightNonneg _
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := logNonneg
  have hT0Aux : 0 ≤ ∑ l, (formHeight ![c l] + formHeight ![β l]) :=
    Finset.sum_nonneg fun l _ => add_nonneg (hF0 _) (hF0 _)
  have hMatrixNonneg_3 : 0 ≤ (rangeSup A m d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := by positivity
  have hm1 : (1 : ℝ) ≤ 2 * ((m : ℝ) ^ 2 + 2) := by nlinarith [sq_nonneg (m : ℝ)]
  have pair27 : ∀ i j, i ≠ j → formHeight ![c i] + formHeight ![c j] ≤ ∑ l, (formHeight ![c l] + formHeight ![β l]) := by
    intro i j hij
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => formHeight ![c l] + formHeight ![β l])
      (Finset.subset_univ {i, j}) (fun l _ _ => add_nonneg (hF0 (c l)) (hF0 (β l)))
    rw [Finset.sum_pair hij] at h
    have := hF0 (β i)
    have := hF0 (β j)
    linarith
  rcases Nat.lt_or_ge I.card 3 with h3 | h3
  ·
    obtain ⟨i, j, hij, hIeq⟩ := Finset.card_eq_two.mp (by omega : I.card = 2)
    have hi : i ∈ I := by rw [hIeq]; exact Finset.mem_insert_self i {j}
    have hj : j ∈ I := by rw [hIeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    refine ⟨i, j, hij, hCEq_3 i hi, hCEq_3 j hj, ?_⟩
    have hk : |(k : ℝ)| * formHeight ![β i / β j] ≤ formHeight ![y i / y j] + formHeight ![c i] + formHeight ![c j] :=
      formHeightZpowNeZero hH k (hCEq_3 i hi) (hCEq_3 j hj) (hβ i) (hβ j)
    have hs : y i + y j = 0 := by
      have h := hInfinitePlaceBound
      rw [hIeq, Finset.sum_pair hij] at h
      exact h
    have hyqImpl : y i / y j = -1 := by
      rw [eq_neg_of_add_eq_zero_left hs, neg_div, div_self (hIneImpl j hj)]
    rw [hyqImpl, formHeightEqZero_3 hH] at hk
    have hT : ∑ l, (formHeight ![c l] + formHeight ![β l]) ≤
        2 * ((m : ℝ) ^ 2 + 2) * ∑ l, (formHeight ![c l] + formHeight ![β l]) :=
      le_mul_of_one_le_left hT0Aux hm1
    have := pair27 i j hij
    linarith
  ·
    obtain ⟨n, hn⟩ : ∃ n, I.card = n + 1 := ⟨I.card - 1, by omega⟩
    have hn2 : 2 ≤ n := by omega
    have hIm : I.card ≤ m := by
      have h := Finset.card_le_univ I
      rwa [Fintype.card_fin] at h
    have hnm : n < m := by omega
    let e : Fin (n + 1) ≃ I := (I.equivFinOfCardEq hn).symm
    let ι : Fin (n + 1) → Fin m := fun a => (e a : Fin m)
    have hInjectiveEqIsFractionRing : Function.Injective ι := fun a b h => e.injective (Subtype.ext h)
    have hMaximalIdeal : ∀ a, ι a ∈ I := fun a => (e a).2
    have hFieldEqPow : ∀ f : Fin m → K, ∑ a, f (ι a) = ∑ l ∈ I, f l := fun f =>
      (Equiv.sum_comp e (fun i : I => f i)).trans (Finset.sum_coe_sort I f)
    have hMinEqCard : ∀ f : Fin m → ℝ, ∑ a, f (ι a) = ∑ l ∈ I, f l := fun f =>
      (Equiv.sum_comp e (fun i : I => f i)).trans (Finset.sum_coe_sort I f)
    let x : Fin (n + 1) → K := fun a => y (ι a)
    have hxsum : ∑ a, x a = 0 := (hFieldEqPow y).trans hInfinitePlaceBound
    have hSumDistinct : NoVanishingSubsum x := by
      intro J hJA formallyUnramifiedAux_5
      have hsJImpl : ∑ a ∈ J, x a = ∑ l ∈ J.image ι, y l :=
        (Finset.sum_image (f := y) (s := J) (g := ι) hInjectiveEqIsFractionRing.injOn).symm
      rw [hsJImpl]
      apply hHfinCompExistsMinImage
      · rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro l hl
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl
          exact hMaximalIdeal a
        · intro hEqAux
          apply formallyUnramifiedAux_5
          ext a
          simp only [Finset.mem_univ, iff_true]
          have ha : ι a ∈ J.image ι := by rw [hEqAux]; exact hMaximalIdeal a
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp ha
          exact hInjectiveEqIsFractionRing hba ▸ hb
      · exact hJA.image ι
    have hBN := hN n d 0 hn2 K hd x hxsum hSumDistinct
    have h01Aux : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
    rw [h01Aux] at hBN
    have hg : ∀ q, (Sum.elim (fun a => c (ι a)) (fun a => β (ι a)) q : K) ≠ 0 := by
      rintro (a | a)
      · exact hCEq_3 _ (hMaximalIdeal a)
      · exact hβ _
    have hcov : ∀ v : FinitePlace K, (∃ a b, v (x a) ≠ v (x b)) →
        ∃ q, v (Sum.elim (fun a => c (ι a)) (fun a => β (ι a)) q) ≠ 1 := by
      rintro v ⟨a, b, hab⟩
      by_contra hno
      push Not at hno
      have h1 : ∀ a, v (x a) = 1 := by
        intro a
        have hc1 : v (c (ι a)) = 1 := hno (Sum.inl a)
        have hb1 : v (β (ι a)) = 1 := hno (Sum.inr a)
        show v (c (ι a) * β (ι a) ^ k) = 1
        rw [map_mul, map_zpow₀, hc1, hb1, one_zpow, one_mul]
      exact hab (by rw [h1 a, h1 b])
    have hN1 : logRadical x ≤ 2 * ∑ l ∈ I, (formHeight ![c l] + formHeight ![β l]) := by
      refine (formHeightBound_9 hH x _ hg hcov).trans (le_of_eq ?_)
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
      exact congrArg (2 * ·) (hMinEqCard fun l => formHeight ![c l] + formHeight ![β l])
    have adicAbvAux : ∑ l ∈ I, (formHeight ![c l] + formHeight ![β l]) ≤ ∑ l, (formHeight ![c l] + formHeight ![β l]) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
        (fun l _ _ => add_nonneg (hF0 (c l)) (hF0 (β l)))
    let a0 : Fin (n + 1) := ⟨0, by omega⟩
    let a1 : Fin (n + 1) := ⟨1, by omega⟩
    have ha01 : a0 ≠ a1 := fun h => absurd (congrArg Fin.val h) (by simp [a0, a1])
    have hij : ι a0 ≠ ι a1 := fun h => ha01 (hInjectiveEqIsFractionRing h)
    refine ⟨ι a0, ι a1, hij, hCEq_3 _ (hMaximalIdeal a0), hCEq_3 _ (hMaximalIdeal a1), ?_⟩
    have hk : |(k : ℝ)| * formHeight ![β (ι a0) / β (ι a1)] ≤
        formHeight ![x a0 / x a1] + formHeight ![c (ι a0)] + formHeight ![c (ι a1)] :=
      formHeightZpowNeZero hH k (hCEq_3 _ (hMaximalIdeal a0)) (hCEq_3 _ (hMaximalIdeal a1)) (hβ _) (hβ _)
    have hyx : formHeight ![x a0 / x a1] ≤ affHt x := (hH K).2.2.2.1 (n + 1) x a0 a1 (hIneImpl _ (hMaximalIdeal a1))
    have hA : (A n d 0 : ℝ) ≤ rangeSup A m d := by
      have h : A n d 0 ≤ rangeSup A m d :=
        Finset.le_sup (f := fun n => A n d 0) (Finset.mem_range.mpr hnm)
      exact_mod_cast h
    have hC : (n.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h : n.choose 2 ≤ m ^ 2 := by
        rw [Nat.choose_two_right, sq]
        calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
          _ ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
      exact_mod_cast h
    have hD1 : 0 ≤ 1 + Real.log |(discr K : ℝ)| := by linarith
    have h6Aux : (A n d 0 : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
        (rangeSup A m d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := mul_le_mul_of_nonneg_right hA hD1
    have hcomapA : (0 : ℝ) ≤ (n.choose 2 : ℝ) + 1 := by positivity
    have h7 : ((n.choose 2 : ℝ) + 1) * logRadical x ≤
        ((n.choose 2 : ℝ) + 1) * (2 * ∑ l, (formHeight ![c l] + formHeight ![β l])) :=
      mul_le_mul_of_nonneg_left (hN1.trans (by linarith)) hcomapA
    have h8Aux : 0 ≤ (2 * ((m : ℝ) ^ 2 + 2) - 2 * ((n.choose 2 : ℝ) + 1) - 1) *
        ∑ l, (formHeight ![c l] + formHeight ![β l]) := mul_nonneg (by linarith) hT0Aux
    have := pair27 _ _ hij
    nlinarith
end Arithmetic.Roth.Subspace
end
end

/- P.M18667 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 由多项式不等式推出ComputableCond_10。 -/
theorem algebraMapAux_57 {A : ℕ → ℕ → ℕ → ℕ} {algMapA : ℕ → ℕ} (hCardLeR : NumFieldFinrankCond_163 A) (finrankLog_3 : NumFieldFinrankCond_65 algMapA)
    (hpreimageSub : NumFieldPolyCond_18) (hAnalyticAtLeMax : NumFieldFormHeightCond_5) (hAb : LogCond_30) (hB : NumFieldFormHeightCond) :
    ComputableCond_10 (algebraMapAux_16 A algMapA) := by
  intro n e d K _ _ hd α P hnd hdegAux k hsum hsome
  obtain ⟨hα0, oneLeExpExp⟩ := hnd
  have hc : (fun l => (P l).eval (k : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := hsome; intro h; exact hi (congrFun h i)
  obtain ⟨i, j, hij, _, _, hkeyAux⟩ := hCardLeR K d hd n (fun l => (P l).eval (k : K)) α k hα0 hc hsum
  have hq0Aux : α i / α j ≠ 0 := div_ne_zero (hα0 i) (hα0 j)
  have hlowAux := finrankLog_3 K d hd (α i / α j) hq0Aux (oneLeExpExp i j hij)
  have hk0Aux : (0 : ℝ) ≤ |(k : ℝ)| := abs_nonneg _
  have existsDenCast : |(k : ℝ)| ≤ (algMapA d : ℝ) * (|(k : ℝ)| * formHeight ![α i / α j]) := by
    have := mul_le_mul_of_nonneg_left hlowAux hk0Aux
    linarith
  obtain ⟨hA0Aux, hAD⟩ := hB.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [formHeightLog] at hAD; linarith
  have hP0 : ∀ l, 0 ≤ formHeight (fun j : Fin (e + 1) => (P l).coeff j) := fun l => (hB.1 K _ _).1
  set SmBind : ℝ := Real.log (|(k : ℝ)| + 1) with hPowBound_81
  have hCoeffEqNormPosIff : 0 ≤ SmBind := Real.log_nonneg (by linarith)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hn0Aux : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hLogEq_38 : Real.log ((e : ℝ) + 1) ≤ e := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (e : ℝ) + 1 by positivity); linarith
  have htermA : ∀ l, formHeight ![(P l).eval (k : K)] + formHeight ![α l] ≤
      formHeight (fun j : Fin (e + 1) => (P l).coeff j) + formHeight α + e * SmBind + e := by
    intro l
    have h1 := hpreimageSub K e (P l) (hdegAux l) k
    have h2 := hAnalyticAtLeMax K n α l
    linarith
  have hSumLeN : ∑ l, (formHeight ![(P l).eval (k : K)] + formHeight ![α l]) ≤
      formHeightCoeff e α P + n * formHeight α + n * e * SmBind + n * e := by
    calc ∑ l, (formHeight ![(P l).eval (k : K)] + formHeight ![α l])
        ≤ ∑ l : Fin n, (formHeight (fun j : Fin (e + 1) => (P l).coeff j) + formHeight α + e * SmBind + e) :=
          Finset.sum_le_sum fun l _ => htermA l
      _ = (∑ l : Fin n, formHeight (fun j : Fin (e + 1) => (P l).coeff j)) + n * (formHeight α + e * SmBind + e) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ formHeightCoeff e α P + n * formHeight α + n * e * SmBind + n * e := by simp only [formHeightCoeff]; nlinarith
  set X : ℝ := 1 + formHeightCoeff e α P + Real.log |(discr K : ℝ)| with hX
  have hByEq_159 : 0 ≤ formHeightCoeff e α P := by
    simp only [formHeightCoeff]; exact add_nonneg hA0Aux (Finset.sum_nonneg fun l _ => hP0 l)
  have hX1 : 1 ≤ X := by linarith
  set c2 : ℝ := 2 * ((n : ℝ) ^ 2 + 2) with hc2Aux
  have hC2Nonneg : 0 ≤ c2 := by positivity
  set am : ℝ := (rangeSup A n d : ℝ) with ham
  have hCastNonnegEq_45 : 0 ≤ am := Nat.cast_nonneg _
  set C1 : ℝ := c2 * (n + 1 + n * e) + am with hcomapA
  set C2Impl : ℝ := c2 * n * e with submodMatrix_8
  have hValueNonneg_96 : 0 ≤ C2Impl := by positivity
  have hFormHeightEqBy_3 : formHeight α ≤ formHeightCoeff e α P := by
    simp only [formHeightCoeff]; have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hP0 l; linarith
  have hbound : |(k : ℝ)| * formHeight ![α i / α j] ≤ C1 * X + C2Impl * SmBind := by
    refine hkeyAux.trans ?_
    have h1 : c2 * ∑ l, (formHeight ![(P l).eval (k : K)] + formHeight ![α l]) ≤
        c2 * (formHeightCoeff e α P + n * formHeight α + n * e * SmBind + n * e) := mul_le_mul_of_nonneg_left hSumLeN hC2Nonneg
    have h2 : (n : ℝ) * formHeight α ≤ n * X := mul_le_mul_of_nonneg_left (by linarith) hn0Aux
    have h3 : (n : ℝ) * e ≤ n * e * X := le_mul_of_one_le_right (by positivity) hX1
    have h4 : formHeightCoeff e α P + n * formHeight α + n * e ≤ (1 + n + n * e) * X := by linarith
    have h5 : c2 * (formHeightCoeff e α P + n * formHeight α + n * e) ≤ c2 * ((1 + n + n * e) * X) :=
      mul_le_mul_of_nonneg_left h4 hC2Nonneg
    have h6Aux : am * (1 + Real.log |(discr K : ℝ)|) ≤ am * X := mul_le_mul_of_nonneg_left (by linarith) hCastNonnegEq_45
    have e1 : c2 * (formHeightCoeff e α P + n * formHeight α + n * e * SmBind + n * e) =
        c2 * (formHeightCoeff e α P + n * formHeight α + n * e) + c2 * n * e * SmBind := by ring
    have e2 : C1 * X + C2Impl * SmBind = c2 * ((1 + n + n * e) * X) + am * X + c2 * n * e * SmBind := by
      rw [hcomapA, submodMatrix_8]; ring
    rw [e2]
    linarith
  have hcl0 : (0 : ℝ) ≤ algMapA d := Nat.cast_nonneg _
  have hfin : |(k : ℝ)| ≤ (algMapA d : ℝ) * C1 * X + ((algMapA d : ℝ) * C2Impl) * SmBind := by
    have := mul_le_mul_of_nonneg_left hbound hcl0
    have e3A : (algMapA d : ℝ) * (C1 * X + C2Impl * SmBind) = (algMapA d : ℝ) * C1 * X + ((algMapA d : ℝ) * C2Impl) * SmBind := by ring
    linarith
  have habs := hAb |(k : ℝ)| ((algMapA d : ℝ) * C1 * X) ((algMapA d : ℝ) * C2Impl) hk0Aux (by positivity) hfin
  have hcast : (algebraMapAux_16 A algMapA n e d : ℝ) = 2 * (algMapA d : ℝ) * C1 + ((algMapA d : ℝ) * C2Impl) ^ 2 := by
    simp only [algebraMapAux_16, hcomapA, submodMatrix_8, hc2Aux, ham]; push_cast; ring
  rw [hcast]
  have hsq : ((algMapA d : ℝ) * C2Impl) ^ 2 ≤ ((algMapA d : ℝ) * C2Impl) ^ 2 * X := le_mul_of_one_le_right (by positivity) hX1
  have e4 : (2 * (algMapA d : ℝ) * C1 + ((algMapA d : ℝ) * C2Impl) ^ 2) * X =
      2 * ((algMapA d : ℝ) * C1 * X) + ((algMapA d : ℝ) * C2Impl) ^ 2 * X := by ring
  rw [e4]
  linarith
end Arithmetic.Roth.Subspace
end
end

/- P.M98213 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K]
/-- 化简后证明上确界的上界。 -/
private theorem consAux_28 (f : K → ℝ) {n : ℕ} (α : Fin n → K) (l : Fin n) :
    ⨆ k : Fin (1 + 1), f ((Fin.cons 1 ![α l] : Fin (1 + 1) → K) k) ≤
      ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → K) k) := by
  have hb := (Set.finite_range fun k : Fin (n + 1) => f ((Fin.cons 1 α : Fin (n + 1) → K) k)).bddAbove
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun k' => ?_) k
  · exact le_ciSup_of_le hb 0 (by simp)
  · refine Fin.cases ?_ (fun j => j.elim0) k'
    exact le_ciSup_of_le hb l.succ (by simp)
/-- 由consAux_28推出该结论。 -/
theorem consAux_5 : NumFieldFormHeightCond_5 := by
  intro K _ _ n α l
  exact formHeightBound_2 _ _ (fun w => consAux_28 (fun y => w y) α l)
    (fun v => consAux_28 (fun y => v y) α l)
end Arithmetic.Roth.Subspace
end
end

/- P.M31919 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
/-- 由多项式不等式推出对数的上界。 -/
private theorem logLeSqrt_7 {u : ℝ} (hu : 0 ≤ u) : Real.log (u + 1) ≤ Real.sqrt u := by
  have hs0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have hexpAux := Real.sum_le_exp_of_nonneg hs0 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexpAux
  rw [Real.log_le_iff_le_exp (by linarith)]
  nlinarith [mul_nonneg hs0 (sq_nonneg (Real.sqrt u - 3 / 2))]
/-- 由多项式不等式推出LogCond_30。 -/
theorem sqrtSqrtNonneg : LogCond_30 := by
  intro u a b hu hb h
  have hs0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have h2 : u ≤ a + b * Real.sqrt u := by
    linarith [mul_le_mul_of_nonneg_left (logLeSqrt_7 hu) hb]
  nlinarith [sq_nonneg (b - Real.sqrt u)]
end Arithmetic.Roth.Subspace
end
end

/- P.M79316 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K]
/-- 由le_ciSup_of_le推出arithmeticRoth_4的上界。 -/
private theorem unfoldLeCiSupLe_2ForHeight {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : |(x i : ℝ)| ≤ arithmeticRoth_4 x :=
  Finite.le_ciSup_of_le (f := fun j => |(x j : ℝ)|) i le_rfl
/-- 由hj推出arithmeticRoth_4至少为一。 -/
private theorem oneBound_458 {n : ℕ} {x : Fin n → ℤ} (hx : x ≠ 0) : 1 ≤ arithmeticRoth_4 x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have h1 : (1 : ℝ) ≤ |(x j : ℝ)| := by
    have : (1 : ℤ) ≤ |x j| := Int.one_le_abs hj
    exact_mod_cast this
  exact h1.trans (unfoldLeCiSupLe_2ForHeight x j)
/-- 由mp推出乘积至少为一。 -/
private theorem oneLeMul_10 {n : ℕ} {x : Fin n → ℤ} (hx : x ≠ 0) :
    1 ≤ (n : ℝ) * arithmeticRoth_4 x := by
  obtain ⟨j, _⟩ := Function.ne_iff.mp hx
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (Fin.pos j).ne')
  exact one_le_mul_of_one_le_of_one_le hn (oneBound_458 hx)
/-- 由iSup_nonneg推出infiniteNorm非负。 -/
private theorem infiniteNormNonneg {m : ℕ} (w : InfinitePlace K) (y : Fin m → K) : 0 ≤ infiniteNorm w y :=
  Real.iSup_nonneg fun i => apply_nonneg w (y i)
/-- 由iSup_nonneg推出finiteNorm非负。 -/
private theorem finiteNormNonneg {m : ℕ} (v : FinitePlace K) (y : Fin m → K) : 0 ≤ finiteNorm v y :=
  Real.iSup_nonneg fun i => apply_nonneg v (y i)
/-- 化简后证明和式至少为一。 -/
private theorem infiniteNormConsForHeight {m : ℕ} (w : InfinitePlace K) (y : Fin m → K) :
    1 ≤ infiniteNorm w (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun i => w ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp)
/-- 化简后证明和式至少为一。 -/
private theorem finiteNormConsForHeight {m : ℕ} (v : FinitePlace K) (y : Fin m → K) :
    1 ≤ finiteNorm v (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun i => v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp)
/-- 改写后证明和式的上界。 -/
private theorem infiniteNormCons_8 {m : ℕ} (w : InfinitePlace K) (y : Fin m → K) (i : Fin m) :
    w (y i) ≤ infiniteNorm w (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun j => w ((Fin.cons 1 y : Fin (m + 1) → K) j)) i.succ
    (by rw [Fin.cons_succ])
/-- 改写后证明和式的上界。 -/
private theorem finiteNormCons_7 {m : ℕ} (v : FinitePlace K) (y : Fin m → K) (i : Fin m) :
    v (y i) ≤ finiteNorm v (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun j => v ((Fin.cons 1 y : Fin (m + 1) → K) j)) i.succ
    (by rw [Fin.cons_succ])
/-- 整理多项式得和式的上界。 -/
private theorem infiniteNormCons_5 {n : ℕ} (w : InfinitePlace K) (α : Fin n → K) {x : Fin n → ℤ}
    (hx : x ≠ 0) :
    infiniteNorm w (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ≤
      (n * arithmeticRoth_4 x) * infiniteNorm w (Fin.cons 1 α : Fin (n + 1) → K) := by
  have hc := oneLeMul_10 hx
  have hM := infiniteNormConsForHeight w α
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero, map_one]
    exact one_le_mul_of_one_le_of_one_le hc hM
  · simp only [Fin.cons_succ, Matrix.cons_val_fin_one]
    calc w (∑ i, α i * (x i : K)) ≤ ∑ i, w (α i * (x i : K)) := w.1.sum_le _ _
      _ ≤ ∑ _i : Fin n, infiniteNorm w (Fin.cons 1 α : Fin (n + 1) → K) * arithmeticRoth_4 x := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_mul, InfinitePlace.map_intCast, Int.norm_eq_abs]
        exact mul_le_mul (infiniteNormCons_8 w α i) (unfoldLeCiSupLe_2ForHeight x i) (abs_nonneg _)
          (infiniteNormNonneg _ _)
      _ = (n * arithmeticRoth_4 x) * infiniteNorm w (Fin.cons 1 α : Fin (n + 1) → K) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
/-- 逐步推得和式的上界。 -/
private theorem finiteNormCons_4 {n : ℕ} (v : FinitePlace K) (α : Fin n → K) (x : Fin n → ℤ) :
    finiteNorm v (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ≤
      finiteNorm v (Fin.cons 1 α : Fin (n + 1) → K) := by
  have hvAux : IsNonarchimedean (v : K → ℝ) := fun a b => FinitePlace.add_le v a b
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero, map_one]
    exact finiteNormConsForHeight v α
  · simp only [Fin.cons_succ, Matrix.cons_val_fin_one]
    refine (IsNonarchimedean.apply_sum_univ_le hvAux).trans (Real.iSup_le (fun i => ?_)
      (finiteNormNonneg _ _))
    have hxi : v ((x i : ℤ) : K) ≤ 1 :=
      IsNonarchimedean.apply_intCast_le_one (by simp) (map_one v) (fun a => map_neg_eq_map v a) hvAux
    rw [map_mul]
    calc v (α i) * v ((x i : ℤ) : K) ≤ v (α i) * 1 :=
          mul_le_mul_of_nonneg_left hxi (apply_nonneg v _)
      _ ≤ finiteNorm v (Fin.cons 1 α : Fin (n + 1) → K) := by
        rw [mul_one]
        exact finiteNormCons_7 v α i
/-- 逐点验证FinitePlace。 -/
private theorem finitePlaceFiniteNorm {m : ℕ} (y : Fin m → K) :
    (fun v : FinitePlace K => finiteNorm v (Fin.cons 1 y : Fin (m + 1) → K)).HasFiniteMulSupport := by
  have h : (fun v : FinitePlace K => finiteNorm v (Fin.cons 1 y : Fin (m + 1) → K)) =
      fun v => ⨆ i : Fin (m + 1), max (v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 1 := by
    funext v
    apply le_antisymm
    · exact ciSup_mono (Finite.bddAbove_range _) fun i => le_max_left _ _
    · exact ciSup_le fun i => max_le (Finite.le_ciSup_of_le i le_rfl) (finiteNormConsForHeight v y)
  rw [h]
  refine Function.HasFiniteMulSupport.iSup fun i => ?_
  rcases eq_or_ne ((Fin.cons 1 y : Fin (m + 1) → K) i) 0 with h0 | h0
  · simp only [h0, map_zero]
    have : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
    simp only [this]
    exact Function.hasFiniteMulSupport_one
  · exact (FinitePlace.hasFiniteMulSupport h0).max Function.hasFiniteMulSupport_one
/-- 由mul_pos推出和式为正。 -/
private theorem relativeLogHeightCons_4 {m : ℕ} (y : Fin m → K) :
    0 < relativeLogHeight (Fin.cons 1 y : Fin (m + 1) → K) := by
  unfold relativeLogHeight
  refine mul_pos (Finset.prod_pos fun w _ => pow_pos ?_ _) ?_
  · exact lt_of_lt_of_le zero_lt_one (infiniteNormConsForHeight w y)
  · exact lt_of_lt_of_le zero_lt_one (one_le_finprod fun v => finiteNormConsForHeight v y)
/-- 整理多项式得和式的上界。 -/
private theorem relativeLogHeightCons_6 {n : ℕ} (α : Fin n → K) {x : Fin n → ℤ} (hx : x ≠ 0) :
    relativeLogHeight (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ≤
      ((n : ℝ) * arithmeticRoth_4 x) ^ Module.finrank ℚ K * relativeLogHeight (Fin.cons 1 α : Fin (n + 1) → K) := by
  have hc : 0 ≤ (n : ℝ) * arithmeticRoth_4 x := zero_le_one.trans (oneLeMul_10 hx)
  unfold relativeLogHeight
  have hExpBound_8 : (∏ w : InfinitePlace K,
      infiniteNorm w (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ^ w.mult) ≤
      ((n : ℝ) * arithmeticRoth_4 x) ^ Module.finrank ℚ K *
        ∏ w : InfinitePlace K, infiniteNorm w (Fin.cons 1 α : Fin (n + 1) → K) ^ w.mult := by
    calc (∏ w : InfinitePlace K,
          infiniteNorm w (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ^ w.mult)
        ≤ ∏ w : InfinitePlace K,
          ((n * arithmeticRoth_4 x) * infiniteNorm w (Fin.cons 1 α : Fin (n + 1) → K)) ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infiniteNormNonneg _ _) _)
            (fun w _ => pow_le_pow_left₀ (infiniteNormNonneg _ _) (infiniteNormCons_5 w α hx) _)
      _ = ((n : ℝ) * arithmeticRoth_4 x) ^ Module.finrank ℚ K *
          ∏ w : InfinitePlace K, infiniteNorm w (Fin.cons 1 α : Fin (n + 1) → K) ^ w.mult := by
        rw [Finset.prod_congr rfl fun w _ => mul_pow _ _ _, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hfin : (∏ᶠ v : FinitePlace K,
      finiteNorm v (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K)) ≤
      ∏ᶠ v : FinitePlace K, finiteNorm v (Fin.cons 1 α : Fin (n + 1) → K) :=
    finprod_le_finprod₀ (finitePlaceFiniteNorm _) (fun v => finiteNormNonneg _ _)
      (finitePlaceFiniteNorm _) (fun v => finiteNormCons_4 v α x)
  calc _ ≤ (((n : ℝ) * arithmeticRoth_4 x) ^ Module.finrank ℚ K *
          ∏ w : InfinitePlace K, infiniteNorm w (Fin.cons 1 α : Fin (n + 1) → K) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, finiteNorm v (Fin.cons 1 α : Fin (n + 1) → K) :=
        mul_le_mul hExpBound_8 hfin (finprod_nonneg fun v => finiteNormNonneg _ _)
          (mul_nonneg (pow_nonneg hc _)
            (Finset.prod_nonneg fun w _ => pow_nonneg (infiniteNormNonneg _ _) _))
    _ = _ := by ring
/-- 整理多项式得该结论。 -/
theorem finrankCastPos_5 : NumFieldFormHeightCond_8 := by
  intro F _ _ n α x hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hc : (0 : ℝ) < n * arithmeticRoth_4 x := zero_lt_one.trans_le (oneLeMul_10 hx)
  have hA := relativeLogHeightCons_4 (K := F) α
  have hB := relativeLogHeightCons_4 (K := F) ![∑ i, α i * (x i : F)]
  unfold formHeight affHt
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  calc Real.log (relativeLogHeight (Fin.cons 1 ![∑ i, α i * (x i : F)] : Fin (1 + 1) → F))
      ≤ Real.log (((n : ℝ) * arithmeticRoth_4 x) ^ Module.finrank ℚ F *
          relativeLogHeight (Fin.cons 1 α : Fin (n + 1) → F)) :=
        Real.log_le_log hB (relativeLogHeightCons_6 α hx)
    _ = Real.log (relativeLogHeight (Fin.cons 1 α : Fin (n + 1) → F)) +
          Real.log ((n : ℝ) * arithmeticRoth_4 x) * Module.finrank ℚ F := by
        rw [Real.log_mul (pow_ne_zero _ hc.ne') hA.ne', Real.log_pow]
        ring
end Arithmetic.Roth.Subspace
end
end

/- P.M97467 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 由线性关系推出NumFieldPolyCond_18。 -/
theorem evalCoeffAux : NumFieldPolyCond_18 := by
  intro K _ _ e P hP k
  set x : Fin (e + 1) → ℤ := fun j => k ^ (j : ℕ) with hx
  have hx0 : x ≠ 0 := fun h => by simpa [hx] using congrFun h 0
  have hsum : P.eval (k : K) = ∑ j : Fin (e + 1), P.coeff j * ((x j : ℤ) : K) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
    simp only [hx, Int.cast_pow]
    exact (Fin.sum_univ_eq_sum_range (fun i => P.coeff i * (k : K) ^ i) (e + 1)).symm
  have hCombE : formHeight ![P.eval (k : K)] ≤
      formHeight (fun j : Fin (e + 1) => P.coeff j) + Real.log (((e + 1 : ℕ) : ℝ) * arithmeticRoth_4 x) := by
    rw [hsum]
    exact finrankCastPos_5 K (e + 1) _ x hx0
  have hk : 0 ≤ |(k : ℝ)| := abs_nonneg _
  have hsup : arithmeticRoth_4 x ≤ (|(k : ℝ)| + 1) ^ e := by
    unfold arithmeticRoth_4
    refine ciSup_le fun j => ?_
    simp only [hx, Int.cast_pow, abs_pow]
    calc |(k : ℝ)| ^ (j : ℕ) ≤ (|(k : ℝ)| + 1) ^ (j : ℕ) := pow_le_pow_left₀ hk (by linarith) _
      _ ≤ (|(k : ℝ)| + 1) ^ e := pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp j.isLt)
  have hFinitePlaceEq_3 : 1 ≤ arithmeticRoth_4 x := oneBound_181 x hx0
  have diffExp : Real.log (((e + 1 : ℕ) : ℝ) * arithmeticRoth_4 x) ≤
      e * Real.log (|(k : ℝ)| + 1) + Real.log ((e : ℝ) + 1) := by
    have he : (0 : ℝ) < ((e + 1 : ℕ) : ℝ) := by positivity
    have h1 : Real.log (arithmeticRoth_4 x) ≤ Real.log ((|(k : ℝ)| + 1) ^ e) :=
      Real.log_le_log (by linarith) hsup
    rw [Real.log_pow] at h1
    rw [Real.log_mul he.ne' (by linarith)]
    push_cast
    linarith
  linarith
end Arithmetic.Roth.Subspace
end
end

/- P.M23597 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K]
/-- 由多项式不等式推出对数的上界。 -/
private theorem logBound_423 {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ r, 0 < f r)
    (k : Fin (n + 1)) {a c : ℝ} (hc : 0 < c) (ha : f k ≤ c * a) :
    ((n : ℝ) + 1) * Real.log (f k) - ∑ r, Real.log (f r) - n * Real.log c ≤
      ∑ i : Fin n, Real.log (a / f (k.succAbove i)) := by
  have ha0 : 0 < a := pos_of_mul_pos_right ((hf k).trans_le ha) hc.le
  have diffExp : Real.log (f k) ≤ Real.log c + Real.log a := by
    rw [← Real.log_mul hc.ne' ha0.ne']
    exact Real.log_le_log (hf k) ha
  have hsplit : ∑ r, Real.log (f r) = Real.log (f k) + ∑ i : Fin n, Real.log (f (k.succAbove i)) :=
    Fin.sum_univ_succAbove _ k
  have hdivAux : ∑ i : Fin n, Real.log (a / f (k.succAbove i)) =
      n * Real.log a - ∑ i : Fin n, Real.log (f (k.succAbove i)) := by
    rw [Finset.sum_congr rfl fun i _ => Real.log_div ha0.ne' (hf (k.succAbove i)).ne',
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [hdivAux, hsplit]
  nlinarith [mul_le_mul_of_nonneg_left diffExp hn]
/-- 分情形证明LinearIndependent。 -/
private theorem linearIndependentGt_10 (n : ℕ) (k : Fin (n + 1)) :
    LinearIndependent K fun i => succAux (K := K) n (k.succAbove i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨G, hEBd2, hMvPolyEqZero⟩ : ∃ G : Fin (n + 1) → K, G k = 0 ∧ ∀ i, G (k.succAbove i) = g i :=
    ⟨Fin.insertNth k 0 g, Fin.insertNth_apply_same _ _ _, Fin.insertNth_apply_succAbove _ _ _⟩
  have hsum : ∑ r, G r • succAux (K := K) n r = 0 := by
    rw [Fin.sum_univ_succAbove _ k, hEBd2, zero_smul, zero_add]
    simpa only [hMvPolyEqZero] using hg
  have hcoord : ∀ j : Fin n, G 0 + G j.succ = 0 := by
    intro j
    have h := congrFun hsum j
    simpa [Finset.sum_apply, succAux, Fin.sum_univ_succ, Fin.succ_ne_zero, Fin.succ_inj] using h
  have h0 : G 0 = 0 := by
    by_cases hk : k = 0
    · exact hk ▸ hEBd2
    · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hk
      have := hcoord s
      rw [hEBd2, add_zero] at this
      exact this
  have hG : ∀ r, G r = 0 := by
    intro r
    refine Fin.cases h0 (fun j => ?_) r
    have := hcoord j
    rw [h0, zero_add] at this
    exact this
  intro i
  rw [← hMvPolyEqZero i]
  exact hG _
/-- 改写后证明succAux恒等式。 -/
private theorem succEq_10 {n : ℕ} (x : Fin (n + 1) → K) (hx : ∑ i, x i = 0)
    (r : Fin (n + 1)) :
    succAux n r ⬝ᵥ (fun j : Fin n => x j.succ) = if r = 0 then -x 0 else x r := by
  rw [Fin.sum_univ_succ] at hx
  refine Fin.cases ?_ (fun s => ?_) r
  · simp [dotProduct, succAux]
    linear_combination hx
  · simp [dotProduct, succAux, Fin.succ_ne_zero, Fin.succ_inj]
/-- 用反证法证明NumFieldUnivCondCond。 -/
theorem singletonNonemptyCard : NumFieldUnivCondCond := by
  classical
  intro K _ _ n hn x hsum hValLeOne
  have hx0 : ∀ r, x r ≠ 0 := by
    intro r
    have h := hValLeOne {r} (Finset.singleton_nonempty r) (by
      intro h
      have := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
      omega)
    simpa using h
  have hElim := succEq_10 x hsum
  have poly118 : ∀ (w : InfinitePlace K) r,
      w (succAux n r ⬝ᵥ (fun j : Fin n => x j.succ)) = w (x r) := by
    intro w r
    rw [hElim r]
    split_ifs with h
    · rw [h, InfinitePlace.coe_apply, InfinitePlace.coe_apply, AbsoluteValue.map_neg]
    · rfl
  have hVolumeEq : ∀ (v : FinitePlace K) r,
      v (succAux n r ⬝ᵥ (fun j : Fin n => x j.succ)) = v (x r) := by
    intro v r
    rw [hElim r]
    split_ifs with h
    · rw [h, FinitePlace.coe_apply, FinitePlace.coe_apply, AbsoluteValue.map_neg]
    · rfl
  have hSuccEq_3 : x 0 = -∑ j : Fin n, x j.succ := by
    rw [Fin.sum_univ_succ] at hsum
    linear_combination hsum
  have hn0Aux : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hIccEqMemIcc : ∀ w : InfinitePlace K, ∃ k, w (x k) = infiniteNorm w x := fun w => exists_eq_ciSup_of_finite
  have hInstFintypeNeZero : ∀ v : FinitePlace K, ∃ k, v (x k) = finiteNorm v x := fun v => exists_eq_ciSup_of_finite
  choose matrixAux_172 hIccEqMemIcc using hIccEqMemIcc
  choose instFintypeAux hInstFintypeNeZero using hInstFintypeNeZero
  have hInfiniteNormEq_3 : ∀ w : InfinitePlace K, 0 < infiniteNorm w x := fun w => by
    rw [← hIccEqMemIcc w]; exact InfinitePlace.pos_iff.mpr (hx0 _)
  have hFiniteNormEq_4 : ∀ v : FinitePlace K, 0 < finiteNorm v x := fun v => by
    rw [← hInstFintypeNeZero v]; exact FinitePlace.pos_iff.mpr (hx0 _)
  have frobLim : ∀ w : InfinitePlace K, infiniteNorm w x ≤ n * infiniteNorm w (fun j : Fin n => x j.succ) := by
    intro w
    have hy : ∀ j : Fin n, w (x j.succ) ≤ infiniteNorm w (fun j : Fin n => x j.succ) := fun j =>
      le_ciSup (Finite.bddAbove_range (fun j : Fin n => w (x j.succ))) j
    have hy0 : 0 ≤ infiniteNorm w (fun j : Fin n => x j.succ) :=
      (apply_nonneg w _).trans (hy ⟨0, by omega⟩)
    show (⨆ i, w (x i)) ≤ _
    refine ciSup_le fun r => ?_
    refine Fin.cases ?_ (fun s => ?_) r
    · show w (x 0) ≤ _
      rw [hSuccEq_3, InfinitePlace.coe_apply, AbsoluteValue.map_neg]
      refine (AbsoluteValue.sum_le _ _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => hy j).trans ?_
      simp
    · exact (hy s).trans (le_mul_of_one_le_left hy0 hn1)
  have onePtD : ∀ v : FinitePlace K, finiteNorm v x ≤ 1 * finiteNorm v (fun j : Fin n => x j.succ) := by
    intro v
    rw [one_mul]
    have hy : ∀ j : Fin n, v (x j.succ) ≤ finiteNorm v (fun j : Fin n => x j.succ) := fun j =>
      le_ciSup (Finite.bddAbove_range (fun j : Fin n => v (x j.succ))) j
    have hy0 : 0 ≤ finiteNorm v (fun j : Fin n => x j.succ) :=
      (apply_nonneg v _).trans (hy ⟨0, by omega⟩)
    show (⨆ i, v (x i)) ≤ _
    refine ciSup_le fun r => ?_
    refine Fin.cases ?_ (fun s => hy s) r
    show v (x 0) ≤ _
    rw [hSuccEq_3, FinitePlace.coe_apply, AbsoluteValue.map_neg, ← FinitePlace.coe_apply]
    exact Finset.sum_induction _ (fun z => v z ≤ finiteNorm v (fun j : Fin n => x j.succ))
      (fun a b ha hb => (FinitePlace.add_le v a b).trans (max_le ha hb)) (by simpa using hy0)
      (fun j _ => hy j)
  have hU : (⋃ r, Function.mulSupport fun v : FinitePlace K => v (x r)).Finite :=
    Set.finite_iUnion fun r => FinitePlace.hasFiniteMulSupport (hx0 r)
  set U := hU.toFinset
  have hsubr : ∀ r, Function.mulSupport (fun v : FinitePlace K => v (x r)) ⊆ (U : Set (FinitePlace K)) :=
    fun r v hvAux => Finset.mem_coe.mpr (hU.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨r, hvAux⟩))
  have hFinsumMemEqFiniteToFinsetSum : ∀ v, v ∉ U → ∀ r, v (x r) = 1 := by
    intro v hvAux r
    by_contra h
    exact hvAux (Finset.mem_coe.mp (hsubr r (Function.mem_mulSupport.mpr h)))
  set P : FinitePlace K → Prop := fun v => ∃ i j, v (x i) ≠ v (x j) with hPdef
  have hnPAux : ∀ v, ¬ P v → ∀ r, finiteNorm v x = v (x r) := by
    intro v hvAux r
    simp only [hPdef, not_exists, not_not] at hvAux
    unfold finiteNorm
    rw [show (fun i => v (x i)) = fun _ => v (x r) from funext fun i => hvAux i r]
    exact ciSup_const
  have hPU : ∀ v, P v → v ∈ U := by
    intro v hvAux
    by_contra h
    obtain ⟨i, j, hij⟩ := hvAux
    exact hij (by rw [hFinsumMemEqFiniteToFinsetSum v h i, hFinsumMemEqFiniteToFinsetSum v h j])
  set T := U.filter P with hTdef
  refine ⟨T, fun w => (matrixAux_172 w).succAbove, fun v => (instFintypeAux v).succAbove,
    And.intro (fun w => linearIndependentGt_10 n _)
      (fun v _ => linearIndependentGt_10 n _), ?_, ?_⟩
  ·
    unfold idealAbsNorm logRadical
    congr 1
    rw [Real.log_prod fun v _ => Nat.cast_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)]
    rw [finsum_eq_sum_of_support_subset (s := U), hTdef, Finset.sum_filter]
    intro v hvAux
    rw [Function.mem_support] at hvAux
    refine Finset.mem_coe.mpr (hPU v ?_)
    by_contra h
    exact hvAux (if_neg h)
  ·
    set d : ℝ := (Module.finrank ℚ K : ℝ) with hd
    have hd0Aux : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
    have hmult : ∑ w : InfinitePlace K, (w.mult : ℝ) = d := by
      rw [hd]; exact_mod_cast InfinitePlace.sum_mult_eq
    have hMulSupportEqBy : Function.mulSupport (fun v : FinitePlace K => finiteNorm v x) ⊆ (U : Set (FinitePlace K)) := by
      intro v hvAux
      by_contra h
      apply Function.mem_mulSupport.mp hvAux
      have hP : ¬ P v := fun hp => h (Finset.mem_coe.mpr (hPU v hp))
      rw [hnPAux v hP 0, hFinsumMemEqFiniteToFinsetSum v (fun h' => h (Finset.mem_coe.mpr h')) 0]
    have hLogEqInfinitePlace_2 : Real.log (relativeLogHeight x) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
        ∑ v ∈ U, Real.log (finiteNorm v x) := by
      unfold relativeLogHeight
      rw [finprod_eq_prod_of_mulSupport_subset _ hMulSupportEqBy]
      rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => (pow_pos (hInfiniteNormEq_3 w) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ => (hFiniteNormEq_4 v).ne'),
        Real.log_prod fun w _ => (pow_pos (hInfiniteNormEq_3 w) _).ne', Real.log_prod fun v _ => (hFiniteNormEq_4 v).ne']
      simp only [Real.log_pow]
    have hpf : ∀ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
        ∑ v ∈ U, Real.log (v (x r)) = 0 := by
      intro r
      have h := prod_abs_eq_one (hx0 r)
      rw [finprod_eq_prod_of_mulSupport_subset _ (hsubr r)] at h
      have h' := congrArg Real.log h
      rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ =>
          (pow_pos (InfinitePlace.pos_iff.mpr (hx0 r)) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ => (FinitePlace.pos_iff.mpr (hx0 r)).ne'),
        Real.log_prod fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr (hx0 r)) _).ne',
        Real.log_prod fun v _ => (FinitePlace.pos_iff.mpr (hx0 r)).ne'] at h'
      simpa only [Real.log_pow] using h'
    set e : ℝ := ∑ v ∈ U.filter (fun v => ¬ P v), Real.log (finiteNorm v x) with he
    have hLogEq_106 : ∑ v ∈ U, Real.log (finiteNorm v x) = ∑ v ∈ T, Real.log (finiteNorm v x) + e := by
      rw [he, hTdef, Finset.sum_filter_add_sum_filter_not]
    have hLogEq_212 : ∀ r, ∑ v ∈ U, Real.log (v (x r)) = ∑ v ∈ T, Real.log (v (x r)) + e := by
      intro r
      rw [← Finset.sum_filter_add_sum_filter_not U P, he, ← hTdef]
      congr 1
      exact Finset.sum_congr rfl fun v hvAux => by rw [hnPAux v (Finset.mem_filter.mp hvAux).2 r]
    have hA : ∀ w : InfinitePlace K, ((n : ℝ) + 1) * Real.log (infiniteNorm w x) -
        ∑ r, Real.log (w (x r)) - n * Real.log n ≤
        ∑ i : Fin n, Real.log (infiniteNorm w (fun j : Fin n => x j.succ) /
          w (succAux n ((matrixAux_172 w).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      intro w
      simp only [poly118]
      rw [← hIccEqMemIcc w]
      exact logBound_423 (fun r => w (x r)) (fun r => InfinitePlace.pos_iff.mpr (hx0 r))
        (matrixAux_172 w) hn0Aux (by show w (x (matrixAux_172 w)) ≤ _; rw [hIccEqMemIcc w]; exact frobLim w)
    have hB : ∀ v : FinitePlace K, ((n : ℝ) + 1) * Real.log (finiteNorm v x) - ∑ r, Real.log (v (x r)) ≤
        ∑ i : Fin n, Real.log (finiteNorm v (fun j : Fin n => x j.succ) /
          v (succAux n ((instFintypeAux v).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      intro v
      simp only [hVolumeEq]
      rw [← hInstFintypeNeZero v]
      have := logBound_423 (fun r => v (x r)) (fun r => FinitePlace.pos_iff.mpr (hx0 r))
        (instFintypeAux v) one_pos (by show v (x (instFintypeAux v)) ≤ _; rw [hInstFintypeNeZero v]; exact onePtD v)
      simpa only [Real.log_one, mul_zero, sub_zero] using this
    have hPolyEq_7 : ((n : ℝ) + 1) * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) -
        ∑ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) - d * (n * Real.log n) ≤
        ∑ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) *
          Real.log (infiniteNorm w (fun j : Fin n => x j.succ) /
            w (succAux n ((matrixAux_172 w).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      have hle := Finset.sum_le_sum fun (w : InfinitePlace K) (_ : w ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hA w) (Nat.cast_nonneg (w.mult))
      refine le_of_eq_of_le ?_ (hle.trans_eq (Finset.sum_congr rfl fun w _ => by rw [Finset.mul_sum]))
      rw [← hmult, Finset.mul_sum, Finset.sum_comm, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.mul_sum]
      ring
    have hBEqDep : ((n : ℝ) + 1) * ∑ v ∈ T, Real.log (finiteNorm v x) - ∑ r, ∑ v ∈ T, Real.log (v (x r)) ≤
        ∑ v ∈ T, ∑ i : Fin n, Real.log (finiteNorm v (fun j : Fin n => x j.succ) /
          v (succAux n ((instFintypeAux v).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      refine le_of_eq_of_le ?_ (Finset.sum_le_sum fun v (_ : v ∈ T) => hB v)
      rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
    have hInfinitePlaceMult_3 : ∑ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
        ∑ r, ∑ v ∈ T, Real.log (v (x r)) = -(((n : ℝ) + 1) * e) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
          ∑ v ∈ T, Real.log (v (x r)) = -e := fun r => by linarith [hpf r, hLogEq_212 r]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    unfold infinitePlaceMult_4 affHt
    beta_reduce
    rw [← hd, le_div_iff₀ hd0Aux]
    have hgoal : (((n : ℝ) + 1) * (Real.log (relativeLogHeight x) / d) - n * Real.log n) * d =
        ((n : ℝ) + 1) * Real.log (relativeLogHeight x) - d * (n * Real.log n) := by
      first | (field_simp; ring) | field_simp
    rw [hgoal, hLogEqInfinitePlace_2, hLogEq_106]
    linarith [hPolyEq_7, hBEqDep, hInfinitePlaceMult_3]
end Arithmetic.Roth.Subspace
end
end

/- P.M47880 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Height AdmissibleAbsValues
/-- 逐步推得大小关系。 -/
theorem succAddLeLe {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (n : ℤ) :
    v (n : K) ≤ |(n : ℝ)| := by
  have h : v (n : K) = v ((n.natAbs : ℕ) : K) := by
    rcases Int.natAbs_eq n with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  rw [h]
  calc v ((n.natAbs : ℕ) : K) ≤ (n.natAbs : ℝ) := v.apply_nat_le_self _
    _ = |(n : ℝ)| := by simp
/-- 用反证法证明nonarchAbsVal。 -/
theorem nonarchAbsValAbsVal_2 {K : Type*} [Field K] [AdmissibleAbsValues K]
    {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : (nonarchAbsVal : Set (AbsoluteValue K ℝ)) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  have hfin : (⋃ i : {i // x i ≠ 0},
      Function.mulSupport fun v : (nonarchAbsVal : Set (AbsoluteValue K ℝ)) ↦ v.val (x i)).Finite :=
    Set.finite_iUnion fun i ↦ hasFiniteMulSupport i.2
  refine hfin.subset fun v hvAux ↦ ?_
  by_contra hnot
  have key : ∀ i, x i ≠ 0 → v.val (x i) = 1 := fun i hi ↦ by
    by_contra h
    exact hnot (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, Function.mem_mulSupport.mpr h⟩)
  apply Function.mem_mulSupport.mp hvAux
  refine le_antisymm (ciSup_le fun i ↦ ?_) (Finite.le_ciSup_of_le i₀ (key i₀ hi₀).ge)
  rcases eq_or_ne (x i) 0 with h | h
  · rw [h, map_zero]
    exact zero_le_one
  · exact (key i h).le
/-- 逐点验证mulHeight的上界。 -/
theorem mulHeightLeTotalWeight_5 {K : Type*} [Field K] [AdmissibleAbsValues K]
    {ι ι' : Type*} [Finite ι] [Finite ι'] (u : ι → K) (a : ι' → K) (p q : ι' → ℤ) (f g : ι' → ι)
    (B : ℝ) (hB : 1 ≤ B) (hp : ∀ k, |(p k : ℝ)| ≤ B) (hq : ∀ k, |(q k : ℝ)| ≤ B)
    (ha : ∀ k, a k = (p k : K) * u (f k) + (q k : K) * u (g k)) :
    mulHeight a ≤ (2 * B) ^ totalWeight K * mulHeight u := by
  have H₀ : 1 ≤ (2 * B) ^ totalWeight K * mulHeight u :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_mulHeight u)
  rcases eq_or_ne a 0 with h | h
  · simpa [h] using H₀
  rcases eq_or_ne u 0 with hu | hu
  · exfalso
    apply h
    funext k
    simp [ha k, hu]
  have : Nonempty ι' := (Function.ne_iff.mp h).nonempty
  have : Nonempty ι := (Function.ne_iff.mp hu).nonempty
  have hExpBound_8 (v : AbsoluteValue K ℝ) : ⨆ k, v (a k) ≤ 2 * B * ⨆ i, v (u i) := by
    refine ciSup_le fun k ↦ ?_
    have h1 : v (u (f k)) ≤ ⨆ i, v (u i) := Finite.le_ciSup_of_le (f k) le_rfl
    have h2 : v (u (g k)) ≤ ⨆ i, v (u i) := Finite.le_ciSup_of_le (g k) le_rfl
    have hp' : v (p k : K) ≤ B := (succAddLeLe v _).trans (hp k)
    have hq' : v (q k : K) ≤ B := (succAddLeLe v _).trans (hq k)
    rw [ha k]
    calc v ((p k : K) * u (f k) + (q k : K) * u (g k))
        ≤ v ((p k : K) * u (f k)) + v ((q k : K) * u (g k)) := v.add_le _ _
      _ = v (p k : K) * v (u (f k)) + v (q k : K) * v (u (g k)) := by rw [map_mul, map_mul]
      _ ≤ B * (⨆ i, v (u i)) + B * (⨆ i, v (u i)) :=
          (add_le_add) (mul_le_mul hp' h1 (v.nonneg _) (by linarith))
            (mul_le_mul hq' h2 (v.nonneg _) (by linarith))
      _ = 2 * B * (⨆ i, v (u i)) := by ring
  have hnon (v : (nonarchAbsVal : Set (AbsoluteValue K ℝ))) :
      ⨆ k, v.val (a k) ≤ ⨆ i, v.val (u i) := by
    have hvAux := isNonarchimedean _ v.prop
    refine ciSup_le fun k ↦ ?_
    have h1 : v.val (u (f k)) ≤ ⨆ i, v.val (u i) := Finite.le_ciSup_of_le (f k) le_rfl
    have h2 : v.val (u (g k)) ≤ ⨆ i, v.val (u i) := Finite.le_ciSup_of_le (g k) le_rfl
    have hp' : v.val (p k : K) ≤ 1 := hvAux.apply_intCast_le_one (map_zero_le v.val 1) (map_one v.val)
      (map_neg_eq_map v.val)
    have hq' : v.val (q k : K) ≤ 1 := hvAux.apply_intCast_le_one (map_zero_le v.val 1) (map_one v.val)
      (map_neg_eq_map v.val)
    have hS : 0 ≤ ⨆ i, v.val (u i) := Real.iSup_nonneg_of_nonnegHomClass v.val _
    rw [ha k]
    refine (hvAux _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      calc v.val (p k : K) * v.val (u (f k)) ≤ 1 * ⨆ i, v.val (u i) :=
            mul_le_mul hp' h1 (v.val.nonneg _) zero_le_one
        _ = ⨆ i, v.val (u i) := one_mul _
    · rw [map_mul]
      calc v.val (q k : K) * v.val (u (g k)) ≤ 1 * ⨆ i, v.val (u i) :=
            mul_le_mul hq' h2 (v.val.nonneg _) zero_le_one
        _ = ⨆ i, v.val (u i) := one_mul _
  have hw : (2 * B) ^ totalWeight K =
      ((archAbsVal : Multiset (AbsoluteValue K ℝ)).map fun _ ↦ 2 * B).prod := by
    rw [Multiset.map_const', Multiset.prod_replicate, totalWeight]
  rw [mulHeight_eq h, mulHeight_eq hu, ← mul_assoc, hw, ← Multiset.prod_map_mul]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
    (Multiset.prod_map_nonneg fun v _ ↦
      mul_nonneg (by linarith) (Real.iSup_nonneg_of_nonnegHomClass v _))
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v _ ↦ hExpBound_8 v
  · exact finprod_le_finprod₀ (nonarchAbsValAbsVal_2 h)
      (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
      (nonarchAbsValAbsVal_2 hu) hnon
/-- 清分母后证明该结论。 -/
theorem neIffCastNeZero_2 : NumFieldFormHeightCond_9 := by
  intro F _ _ m α y x hy hyx
  obtain ⟨j₀, hMulLeAdd⟩ := Function.ne_iff.mp hy
  have hc0 : (y j₀ : F) ≠ 0 := Int.cast_ne_zero.mpr hMulLeAdd
  refine ⟨fun i ↦ α (j₀.succAbove i) - (y (j₀.succAbove i) : F) / (y j₀ : F) * α j₀,
    x ∘ j₀.succAbove, ?_, ?_, ?_⟩
  · have hyx' : (y j₀ : F) * x j₀ + ∑ i, (y (j₀.succAbove i) : F) * x (j₀.succAbove i) = 0 := by
      have := congrArg (Int.cast : ℤ → F) hyx
      rw [dotProduct, Fin.sum_univ_succAbove _ j₀] at this
      push_cast at this
      exact this
    have hs : ∑ i, (y (j₀.succAbove i) : F) * x (j₀.succAbove i) = -((y j₀ : F) * x j₀) := by
      linear_combination hyx'
    rw [Fin.sum_univ_succAbove (fun i ↦ α i * (x i : F)) j₀]
    dsimp only [Function.comp_apply]
    have key : ∑ i, (α (j₀.succAbove i) - (y (j₀.succAbove i) : F) / (y j₀ : F) * α j₀) *
          (x (j₀.succAbove i) : F) =
        ∑ i, α (j₀.succAbove i) * (x (j₀.succAbove i) : F) -
          α j₀ / (y j₀ : F) * ∑ i, (y (j₀.succAbove i) : F) * x (j₀.succAbove i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [key, hs, mul_neg, ← mul_assoc, div_mul_cancel₀ _ hc0]
    ring
  · exact Real.iSup_le (fun i ↦ Finite.le_ciSup_of_le (j₀.succAbove i) le_rfl)
      (Real.iSup_nonneg fun i ↦ abs_nonneg _)
  · set α' : Fin m → F := fun i ↦ α (j₀.succAbove i) - (y (j₀.succAbove i) : F) / (y j₀ : F) * α j₀
      with hα'
    have hyBAux : ∀ j, |(y j : ℝ)| ≤ arithmeticRoth_4 y := fun j ↦ Finite.le_ciSup_of_le j le_rfl
    have hB : 1 ≤ arithmeticRoth_4 y := by
      have : (1 : ℝ) ≤ |(y j₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hMulLeAdd
      exact this.trans (hyBAux j₀)
    set u : Fin (m + 2) → F := Fin.cons 1 α with hu
    set w : Fin (m + 1) → F := (y j₀ : F) • (Fin.cons 1 α' : Fin (m + 1) → F) with hw
    have hle : mulHeight w ≤ (2 * arithmeticRoth_4 y) ^ totalWeight F * mulHeight u := by
      refine mulHeightLeTotalWeight_5 u w (fun _ ↦ y j₀) (Fin.cons 0 fun i ↦ -y (j₀.succAbove i))
        (Fin.cons 0 fun i ↦ (j₀.succAbove i).succ) (fun _ ↦ j₀.succ) (arithmeticRoth_4 y) hB
        (fun _ ↦ hyBAux j₀) (fun k ↦ ?_) (fun k ↦ ?_)
      · refine Fin.cases ?_ (fun i ↦ ?_) k
        · simpa using zero_le_one.trans hB
        · simpa using hyBAux _
      · refine Fin.cases ?_ (fun i ↦ ?_) k
        · simp [hw, hu]
        · simp only [hw, hu, hα', Pi.smul_apply, smul_eq_mul, Fin.cons_succ, Int.cast_neg]
          field_simp
          ring
    have hmw : mulHeight w = mulHeight (Fin.cons 1 α' : Fin (m + 1) → F) :=
      mulHeight_smul_eq_mulHeight _ hc0
    have hne1 : (Fin.cons 1 α' : Fin (m + 1) → F) ≠ 0 := fun h ↦ by
      simpa using congrFun h 0
    have hne2 : u ≠ 0 := fun h ↦ by simpa [hu] using congrFun h 0
    have e1 : relativeLogHeight (Fin.cons 1 α' : Fin (m + 1) → F) = mulHeight (Fin.cons 1 α' : Fin (m + 1) → F) := by
      rw [NumberField.mulHeight_eq hne1]
      rfl
    have e2 : relativeLogHeight u = mulHeight u := by
      rw [NumberField.mulHeight_eq hne2]
      rfl
    have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
    have htwAux : (totalWeight F : ℝ) = Module.finrank ℚ F := by
      exact_mod_cast totalWeight_eq_finrank F
    have h2B : (0 : ℝ) < 2 * arithmeticRoth_4 y := by linarith
    have diffExp : Real.log (mulHeight (Fin.cons 1 α' : Fin (m + 1) → F)) ≤
        (Module.finrank ℚ F : ℝ) * Real.log (2 * arithmeticRoth_4 y) + Real.log (mulHeight u) := by
      rw [← hmw, ← htwAux, ← Real.log_pow, ← Real.log_mul (pow_pos h2B _).ne' (mulHeight_pos u).ne']
      exact Real.log_le_log (mulHeight_pos w) hle
    show Real.log (relativeLogHeight (Fin.cons 1 α' : Fin (m + 1) → F)) / (Module.finrank ℚ F : ℝ) ≤
      Real.log (relativeLogHeight u) / (Module.finrank ℚ F : ℝ) + Real.log (2 * arithmeticRoth_4 y)
    rw [e1, e2, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    linarith
end Arithmetic.Roth.Subspace
end
end

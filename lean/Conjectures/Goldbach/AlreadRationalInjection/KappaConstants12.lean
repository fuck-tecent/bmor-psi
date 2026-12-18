import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants8
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants9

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

/- P.M73619 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Arithmetic MvPolynomial OneLeExpHouseTheory
section Field
variable {F : Type} [Field F] [NumberField F]
/-- 由infinitePlaceAux_42构造matrixWittVector。 -/
private def matrixWittVector {d q : ℕ} (num : InfinitePlace F → Fin d) (infinitePlaceAux_42 : InfinitePlace F → Fin q) (ρ : Fin d) : Fin q :=
  infinitePlaceAux_42 (Function.invFun num ρ)
open Classical in
/-- 按条件分段定义rangeNum。 -/
private def rangeNum {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ) (ρ : Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0
/-- 改写后证明matrixWittVector恒等式。 -/
private theorem numEq_4 {d q : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (infinitePlaceAux_42 : InfinitePlace F → Fin q) (w : InfinitePlace F) : matrixWittVector num infinitePlaceAux_42 (num w) = infinitePlaceAux_42 w := by
  unfold matrixWittVector
  rw [Function.leftInverse_invFun hnum w]
/-- 改写后证明rangeNum恒等式。 -/
private theorem rangeNumEq {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : rangeNum num c (num w) i = c w i := by
  unfold rangeNum
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]
/-- 改写后证明rangeNum为零。 -/
private theorem rangeNumEqZero {d N : ℕ} {num : InfinitePlace F → Fin d} (c : InfinitePlace F → Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : rangeNum num c ρ i = 0 := by
  unfold rangeNum
  rw [if_neg hρ]
/-- 由rangeNum推出乘积的上界。 -/
private theorem mulLeRangeNum {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N → ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (hc2Aux : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ rangeNum num c ρ i ∧ rangeNum num c ρ i ≤ 1 := by
  unfold rangeNum
  split_ifs
  · exact ⟨hc2Aux _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩
/-- 定义inlInr_68的取值规则。 -/
private def inlInr_68 {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (finIdx15 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (mvPEqDet : InrCarrier_2 N q (kappa5 N t) → 𝓞 F)
    (y' : InrCarrier_2 N q (kappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : InrCarrier_2 N q (kappa5 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : InrCarrierCarrier N q d (kappa5 N t) → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (finIdx15 ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => mvPEqDet g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ kappa13 N q d t * θ, (∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, mvPEqDet g ^ arithmeticRoth_7 N q t g,
      a, cc, gg, s₀, t₀] k
/-- 用外延性验证求值恒等式。 -/
private theorem evalEqSubgroup_2 {N q d r₁ : ℕ} (z : InrCarrierCarrier N q d r₁ → 𝓞 F) (j : Fin N) :
    eval z (mvPolyAux_134 (𝓞 F) j) = sg22 (fun b i => z (InrCarrierCarrier.y b i)) j := by
  unfold mvPolyAux_134 sg22
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]
/-- 化简后证明求值为零。 -/
private theorem evalEqZero_92 {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (finIdx15 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (mvPEqDet : InrCarrier_2 N q (kappa5 N t) → 𝓞 F)
    (y' : InrCarrier_2 N q (kappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : InrCarrier_2 N q (kappa5 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (hy' : ∀ g i b, (M : 𝓞 F) ^ kappa5 N t * ∑ j, B g.1 i j * y b j = mvPEqDet g ^ (g.2 i : ℕ) * y' (g, i, b))
    (hA : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, mvPEqDet g' ^ arithmeticRoth_7 N q t g' = (M : 𝓞 F) ^ kappa15 N q t)
    (h₁ : (M₀ : 𝓞 F) * sg22 y j₁ = gg * a) (h₂ : (M₀ : 𝓞 F) * (sg22 y j₂ + (jjImpl : 𝓞 F) * sg22 y j₁) = gg * cc)
    (hb : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)) (x : InrCarrierCarrier_2 N q d (kappa5 N t)) :
    eval (inlInr_68 B finIdx15 y ε θ mvPEqDet y' A a cc gg s₀ t₀) (mvPolyAux_40 N q d t (𝓞 F) B finIdx15 M M₀ jjImpl j₁ j₂ x) = 0 := by
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · simp [mvPolyAux_40, mvPolyAux_65, mvPolyAux_111, inlInr_68]
  · simp [mvPolyAux_40, mvPolyAux_65, inlInr_68]
  · fin_cases k
    · simp [mvPolyAux_40, mvPolyAux_65, inlInr_68]
    · simp [mvPolyAux_40, mvPolyAux_65, inlInr_68]
  · simp only [mvPolyAux_40, mvPolyAux_65, mvPolyAux_111, map_sub, map_mul, map_pow, map_sum, eval_C, eval_X, inlInr_68]
    exact sub_eq_zero.2 (hy' g i b)
  · fin_cases k
    · simp only [mvPolyAux_40, mvPolyAux_65, mvPolyAux_131, Fin.zero_eta, Matrix.cons_val_zero, map_sub, map_mul, map_pow, map_sum,
        map_prod, eval_C, eval_X, inlInr_68]
      exact sub_eq_zero.2 hA
    · simp [mvPolyAux_40, mvPolyAux_65, inlInr_68, evalEqSubgroup_2, h₁]
    · simp [mvPolyAux_40, mvPolyAux_65, inlInr_68, evalEqSubgroup_2, h₂]
    · simp [mvPolyAux_40, mvPolyAux_65, inlInr_68, hb]
end Field
/-- 由线性关系推出乘积非负。 -/
private theorem mulNonneg_6 (N q d t : ℕ) :
    0 ≤ 1 / (2 * (kappa13 N q d t : ℝ)) ∧ 1 / (2 * (kappa13 N q d t : ℝ)) ≤ 1 ∧
      1 / (2 * (kappa13 N q d t : ℝ)) * kappa13 N q d t ≤ 1 := by
  rcases Nat.eq_zero_or_pos (kappa13 N q d t) with h | h
  · simp [h]
  · have he : (1 : ℝ) ≤ kappa13 N q d t := by exact_mod_cast h
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith
/-- 由多项式不等式推出乘积的上界。 -/
private theorem mulBoundAux_237 {N q d t : ℕ} (hd : 1 ≤ d) : N * kappa8 N q ≤ kappa11 N q d t := by
  have h0 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have h1 : N ≤ 2 * d * N ^ 2 := by nlinarith
  calc N * kappa8 N q ≤ 2 * d * N ^ 2 * kappa8 N q := Nat.mul_le_mul_right _ h1
    _ ≤ 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ kappa11 N q d t := Nat.le_succ _
/-- 由mul_le_mul_left推出幂的上界。 -/
private theorem powBoundAux_929 (N q d t : ℕ) : 2 * d * N ^ 2 * kappa9 N q t ≤ kappa11 N q d t :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_succ _)
/-- 由多项式不等式推出乘积的上界。 -/
private theorem mulBoundAux_230 {N q d t : ℕ} : 2 * d * N ≤ kappa11 N q d t := by
  have hs : 1 ≤ kappa9 N q t + kappa8 N q := by unfold kappa8; omega
  have h1 : N ≤ N ^ 2 * (kappa9 N q t + kappa8 N q) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  calc 2 * d * N ≤ 2 * d * (N ^ 2 * (kappa9 N q t + kappa8 N q)) := Nat.mul_le_mul_left _ h1
    _ = 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) := by ring
    _ ≤ kappa11 N q d t := Nat.le_succ _
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addBound_447 {N q d t : ℕ} (hN : 1 ≤ N) : 8 * d * N + 8 ≤ kappa21 N q d t := by
  have hA : 2 * d * N ≤ kappa11 N q d t := mulBoundAux_230
  unfold kappa21
  nlinarith [Nat.zero_le (kappa11 N q d t * kappa13 N q d t),
    Nat.zero_le (kappa15 N q t * kappa20 N q t * (8 * d * N + 8))]
/-- 整理多项式得arithmeticRoth_7的上界。 -/
private theorem unfoldSumLeSumLe {N q t : ℕ} (g : InrCarrier_2 N q (kappa5 N t)) : arithmeticRoth_7 N q t g ≤ kappa15 N q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * kappa5 N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, kappa5 N t := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).2
      _ = N * kappa5 N t := by simp
  unfold arithmeticRoth_7 kappa15
  calc kappa9 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - kappa8 N q ≤ kappa9 N q t * ((∑ i, (g.2 i : ℕ)) - 1) := Nat.sub_le _ _
    _ ≤ kappa9 N q t * (N * kappa5 N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) hs)
    _ = kappa9 N q t * N * kappa5 N t := by ring
/-- 由整数约束推出乘积的上界。 -/
private theorem addBound_349 {N q t : ℕ} (hN : 1 ≤ N) : N * N + kappa6 N q + N * kappa5 N t ≤ kappa15 N q t := by
  have hs : kappa6 N q + 4 ≤ kappa8 N q := by unfold kappa8; omega
  have hr : 0 < kappa5 N t := pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hN) (Nat.succ_pos N))
    (Nat.succ_pos t)) 2
  have hs1 : 0 < kappa8 N q := by omega
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have e1 : N * N ≤ N * N * (kappa8 N q * kappa5 N t) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hr)
  have e2 : kappa6 N q ≤ N * N * (kappa8 N q * kappa5 N t) :=
    le_trans (by omega : kappa6 N q ≤ kappa8 N q) (le_trans (Nat.le_mul_of_pos_right _ hr)
      (Nat.le_mul_of_pos_left _ hNN))
  have e3A : N * kappa5 N t ≤ N * N * (kappa8 N q * kappa5 N t) :=
    calc N * kappa5 N t ≤ N * kappa5 N t * (N * kappa8 N q) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hs1)
      _ = N * N * (kappa8 N q * kappa5 N t) := by ring
  unfold kappa15 kappa9
  calc N * N + kappa6 N q + N * kappa5 N t ≤ 3 * (N * N * (kappa8 N q * kappa5 N t)) := by omega
    _ ≤ (16 * (t + 1)) * (N * N * (kappa8 N q * kappa5 N t)) := Nat.mul_le_mul_right _        (by omega)
    _ = 16 * N * kappa8 N q * (t + 1) * N * kappa5 N t := by ring
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addLeCountablePoly_2 (spanBoundSubmod cN countablePolynomial : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {N q d t u : ℕ} (hN : 1 ≤ N) {L hh x₀ x₁ : ℝ}
    (hh1Impl : 1 ≤ hh) (hL : L ≤ hh - 1) (h₀ : x₀ ≤ cN N q d t u * hh) (h₁ : x₁ ≤ countablePolynomial N q d t u * hh) :
    1 + (N : ℝ) * N + ((kappa13 N q d t + 1 : ℕ) : ℝ) * d + (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * kappa5 N t) + L +
      ((kappa5 N t + kappa15 N q t : ℕ) : ℝ) * x₀ + x₁ ≤ kappa23 spanBoundSubmod cN countablePolynomial N q d t u * hh := by
  have hg := addBound_349 (q := q) (t := t) hN
  have hnatImpl : N * N + (kappa13 N q d t + 1) * d + kappa6 N q + N * kappa5 N t + 1 +
      (kappa5 N t + kappa15 N q t) * cN N q d t u + countablePolynomial N q d t u ≤ kappa23 spanBoundSubmod cN countablePolynomial N q d t u := by
    unfold kappa23
    nlinarith [Nat.zero_le (kappa13 N q d t * d * cN N q d t u), Nat.zero_le (d * cN N q d t u),
      Nat.zero_le ((kappa15 N q t + kappa5 N t + kappa13 N q d t * d + d) * countablePolynomial N q d t u),
      Nat.zero_le ((kappa15 N q t + kappa5 N t + kappa13 N q d t * d + d + 4) * spanBoundSubmod N q d t u)]
  have hPowEq_27 : ((N * N + (kappa13 N q d t + 1) * d + kappa6 N q + N * kappa5 N t + 1 +
      (kappa5 N t + kappa15 N q t) * cN N q d t u + countablePolynomial N q d t u : ℕ) : ℝ) ≤ kappa23 spanBoundSubmod cN countablePolynomial N q d t u := by
    exact_mod_cast hnatImpl
  push_cast at hPowEq_27 ⊢
  have hC : (0 : ℝ) ≤ (N : ℝ) * N + ((kappa13 N q d t : ℝ) + 1) * d + kappa6 N q + N * kappa5 N t := by positivity
  have k1A := le_mul_of_one_le_right hC hh1Impl
  have k2A := mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ (kappa5 N t : ℝ) + kappa15 N q t)
  have k3 := mul_le_mul_of_nonneg_right hPowEq_27 (by linarith : (0 : ℝ) ≤ hh)
  nlinarith
/-- 由线性关系推出N.factorial的上界。 -/
private theorem factorialLeExp_5 (N : ℕ) : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
    _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm
/-- 由多项式不等式推出inlInr_10的上界。 -/
private theorem powBoundAux_817 {N q d t : ℕ} (hN : 2 ≤ N) (hd1Aux : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    {ElimInlCond : ℝ} (real33 : (N : ℝ) ≤ ElimInlCond) (supportCoeff_37 : (kappa11 N q d t : ℝ) ≤ ElimInlCond) (heR : (kappa13 N q d t : ℝ) ≤ ElimInlCond)
    (hLogLeR : (kappa21 N q d t : ℝ) ≤ ElimInlCond) (hLe_129 : 10 ≤ ElimInlCond) (l : InrCarrierCarrier N q d (kappa5 N t)) :
    inlInr_10 N q d t c' h' l ≤ 5 * ElimInlCond ^ 2 := by
  have hA0Aux : (0 : ℝ) ≤ kappa11 N q d t := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ kappa13 N q d t := Nat.cast_nonneg _
  obtain ⟨t0, t1, t2⟩ := mulNonneg_6 N q d t
  have hFinrankEq_9 : (1 : ℝ) ≤ d := by exact_mod_cast hd1Aux
  have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hq0Aux : 0 ≤ 1 / (4 * (d : ℝ)) := by positivity
  have hMatrixNonneg : (kappa11 N q d t : ℝ) * kappa13 N q d t ≤ ElimInlCond ^ 2 := by
    rw [sq]; exact mul_le_mul supportCoeff_37 heR he0 (by linarith)
  have hPowEqSqSqrt_2 : ElimInlCond ≤ ElimInlCond ^ 2 := by nlinarith
  have hcc : (1 + 1 / (4 * (d : ℝ))) * h' ≤ 2 * N := by nlinarith
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show (2 : ℝ) ≤ _
    nlinarith
  · show 2 * (kappa11 N q d t : ℝ) + 1 / (2 * kappa13 N q d t) ≤ _
    nlinarith
  · show 2 * (kappa11 N q d t : ℝ) + c' ρ i + 1 / (2 * kappa13 N q d t) ≤ _
    nlinarith [(hc ρ i).2]
  · show 3 * (kappa11 N q d t : ℝ) - (kappa9 N q t * ∑ i, c' ρ i + N * kappa8 N q) + 1 / (2 * kappa13 N q d t) ≤ _
    have hs : -((N : ℝ) * (2 * d * N)) ≤ ∑ i, c' ρ i := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hc ρ i).1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hl : (0 : ℝ) ≤ kappa9 N q t := Nat.cast_nonneg _
    have hlAImpl : ((2 * d * N ^ 2 * kappa9 N q t : ℕ) : ℝ) ≤ kappa11 N q d t := by exact_mod_cast powBoundAux_929 N q d t
    push_cast at hlAImpl
    have k1A := mul_le_mul_of_nonneg_left hs hl
    have hNsImpl : (0 : ℝ) ≤ (N : ℝ) * kappa8 N q := by positivity
    nlinarith
  · show (kappa21 N q d t : ℝ) ≤ _
    nlinarith
  · show (kappa21 N q d t : ℝ) ≤ _
    nlinarith
  · show (kappa21 N q d t : ℝ) ≤ _
    nlinarith
  · fin_cases k
    · show 2 * (kappa11 N q d t : ℝ) ≤ _
      nlinarith
    · show (2 * (kappa11 N q d t : ℝ) + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t ≤ _
      nlinarith
    · show (kappa21 N q d t : ℝ) ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (N : ℝ) ≤ _
      nlinarith
    · show (kappa21 N q d t : ℝ) ≤ _
      nlinarith
    · show (kappa21 N q d t : ℝ) ≤ _
      nlinarith
/-- 由整数约束推出inlInr_10的上界。 -/
private theorem powLePowRightLe_3 {N q d t u : ℕ} (hN : 2 ≤ N) (hd1Aux : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    (l : InrCarrierCarrier N q d (kappa5 N t)) : inlInr_10 N q d t c' h' l ≤ kappa22 N q d t u := by
  obtain ⟨hNB, -, -, hAB, heB, hwB, h10Aux⟩ := nBound_10 N q d t u
  have hB2 : 5 * zeroLeOne N q d t u ^ 2 ≤ 20 * zeroLeOne N q d t u ^ 4 := by
    have : zeroLeOne N q d t u ^ 2 ≤ zeroLeOne N q d t u ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hValueEqZero_15 : 5 * (zeroLeOne N q d t u : ℝ) ^ 2 ≤ kappa22 N q d t u := by
    exact_mod_cast hB2.trans (powBoundAux_292 N q d t u)
  exact (powBoundAux_817 hN hd1Aux hc h0 hle (by exact_mod_cast hNB) (by exact_mod_cast hAB) (by exact_mod_cast heB)
    (by exact_mod_cast hwB) (by exact_mod_cast h10Aux) l).trans hValueEqZero_15
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addLePow_43 {N q d A e B : ℕ} (hN : N ≤ B) (hq : q ≤ B) (hd : d ≤ B) (hA : A ≤ B) (he : e ≤ B)
    (h10Aux : 10 ≤ B) : d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N) ≤ 20 * B ^ 4 := by
  have hB1 : 1 ≤ B := by omega
  have hb2 : B ≤ B * B := Nat.le_mul_of_pos_right _ hB1
  have coeffAux_53 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB1
  have realAux_35 : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ hB1
  calc d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N)
      ≤ B * (2 * B * B + 1 + 2 * B) + 3 * B * B + 2 + B * B * (B * B + B) := by gcongr
    _ ≤ 20 * B ^ 4 := by nlinarith
/-- 由hN推出乘积的上界。 -/
private theorem addBound_436 (N q d t u : ℕ) :
    d * (2 * kappa11 N q d t * kappa13 N q d t + 1 + 2 * kappa11 N q d t) + 3 * d * N + 2 + q * d * (N * N + N) ≤
      kappa22 N q d t u := by
  obtain ⟨hN, hq, hd, hA, he, -, h10Aux⟩ := nBound_10 N q d t u
  exact (addLePow_43 hN hq hd hA he h10Aux).trans (powBoundAux_292 N q d t u)
section Field
variable {F : Type} [Field F] [NumberField F]
/-- 由多项式不等式推出乘积的上界。 -/
private theorem prodLeMul {N q d t : ℕ} (hN : 1 ≤ N) {J : ℝ} (hJA : 0 ≤ J) {ψ : 𝓞 F} {mvPEqDet : InrCarrier_2 N q (kappa5 N t) → 𝓞 F}
    (hψ : modularCard.varLocalHeight ψ ≤ ((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t) * J)
    (hu : ∀ g, modularCard.varLocalHeight (mvPEqDet g) ≤ (8 * d * N + 8) * J) :
    modularCard.varLocalHeight (ψ * ∏ g, mvPEqDet g ^ arithmeticRoth_7 N q t g) ≤ (kappa21 N q d t : ℝ) * J := by
  have hsum : ∑ g, modularCard.varLocalHeight (mvPEqDet g ^ arithmeticRoth_7 N q t g) ≤
      (kappa20 N q t : ℝ) * kappa15 N q t * ((8 * d * N + 8) * J) := by
    calc ∑ g, modularCard.varLocalHeight (mvPEqDet g ^ arithmeticRoth_7 N q t g)
        ≤ ∑ _g : InrCarrier_2 N q (kappa5 N t), (kappa15 N q t : ℝ) * ((8 * d * N + 8) * J) :=
          Finset.sum_le_sum fun g _ => (powLeMul _ _).trans (mul_le_mul (by exact_mod_cast unfoldSumLeSumLe g)
            (hu g) (valueNonneg_7 _) (Nat.cast_nonneg _))
      _ = (kappa20 N q t : ℝ) * kappa15 N q t * ((8 * d * N + 8) * J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [InrCarrier_2, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, kappa20]
          push_cast
          ring
  have hle := (mulLeAdd_3 ψ _).trans (add_le_add hψ ((prodLeCard _ _).trans hsum))
  obtain ⟨-, -, t2⟩ := mulNonneg_6 N q d t
  have hw : ((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t : ℝ) +
      (kappa20 N q t : ℝ) * kappa15 N q t * (8 * d * N + 8) ≤ kappa21 N q d t := by
    unfold kappa21
    push_cast
    have hA0Aux : (0 : ℝ) ≤ kappa11 N q d t := Nat.cast_nonneg _
    have he0 : (0 : ℝ) ≤ kappa13 N q d t := Nat.cast_nonneg _
    have hMatrixNonneg : (0 : ℝ) ≤ kappa11 N q d t * kappa13 N q d t := mul_nonneg hA0Aux he0
    have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  calc modularCard.varLocalHeight (ψ * ∏ g, mvPEqDet g ^ arithmeticRoth_7 N q t g)
      ≤ ((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t) * J +
        (kappa20 N q t : ℝ) * kappa15 N q t * ((8 * d * N + 8) * J) := hle
    _ = (((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t : ℝ) +
        (kappa20 N q t : ℝ) * kappa15 N q t * (8 * d * N + 8)) * J := by ring
    _ ≤ (kappa21 N q d t : ℝ) * J := mul_le_mul_of_nonneg_right hw hJA
/-- 分情形证明varLocalHeight的上界。 -/
private theorem inlInrLeRangeNum {N q d t u : ℕ} (hN : 2 ≤ N) (hd1Aux : 1 ≤ d)
    {B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)} {infinitePlaceAux_42 : InfinitePlace F → Fin q} {y : Fin (N - 1) → Fin N → 𝓞 F}
    {c : InfinitePlace F → Fin N → ℝ} {J : ℝ} {num : InfinitePlace F → Fin d} {ε : Fin d → 𝓞 F} {θ : 𝓞 F}
    (hJA : 0 ≤ J) (hI : MatrixInfinitePlaceNumNumData N q d t B infinitePlaceAux_42 y c J num ε θ)
    {T : Finset (FinitePlace F)} {a : FinitePlace F → Fin N → ℕ} {o : ℝ} {mvPEqDet : InrCarrier_2 N q (kappa5 N t) → 𝓞 F}
    {y' : InrCarrier_2 N q (kappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F} {A : InrCarrier_2 N q (kappa5 N t) → 𝓞 F} {M : ℤ}
    (hF : MatrixFinitePlaceNumData N q d t B T a y o J mvPEqDet y' A M)
    {o' : ℝ} {j₁ j₂ : Fin N} {jjImpl : ℕ} {M₀ : ℤ} {a' cc gg s₀ t₀ : 𝓞 F} {h' : ℝ}
    (hP : PMembershipSubgroupNumData N q d t u y o' J j₁ j₂ jjImpl M₀ a' cc gg s₀ t₀ h') (l : InrCarrierCarrier N q d (kappa5 N t)) :
    modularCard.varLocalHeight (inlInr_68 B (matrixWittVector num infinitePlaceAux_42) y ε θ mvPEqDet y' A a' cc gg s₀ t₀ l) ≤
      inlInr_10 N q d t (rangeNum num c) h' l * J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hPowEqU : ((8 * d * N + 8 : ℕ) : ℝ) ≤ kappa21 N q d t := by exact_mod_cast addBound_447 (q := q) (t := t) (by omega)
  push_cast at hPowEqU
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show modularCard.varLocalHeight (y b i) ≤ 2 * J
    have h8Aux : 1 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hI.hAddBound_8 b i]
  · exact hI.hAddBound_9 ρ
  · show modularCard.varLocalHeight (ε ρ * ∑ j, B (matrixWittVector num infinitePlaceAux_42 ρ) i j * y b j) ≤
      (2 * kappa11 N q d t + rangeNum num c ρ i + 1 / (2 * kappa13 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      rw [numEq_4 hI.inj, rangeNumEq hI.inj]
      exact hI.hNumBound_2 w i b
    · rw [hI.zero ρ hρ, zero_mul, valueEqZero_33, rangeNumEqZero c hρ, add_zero]
      exact mul_nonneg (by positivity) hJA
  · show modularCard.varLocalHeight (ε ρ * θ) ≤
      (3 * kappa11 N q d t - (kappa9 N q t * ∑ i, rangeNum num c ρ i + N * kappa8 N q) + 1 / (2 * kappa13 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      simp only [rangeNumEq hI.inj]
      exact hI.hNumLeAdd w
    · rw [hI.zero ρ hρ, zero_mul, valueEqZero_33]
      simp only [rangeNumEqZero c hρ, Finset.sum_const_zero, mul_zero, zero_add]
      have hA : ((N * kappa8 N q : ℕ) : ℝ) ≤ kappa11 N q d t := by exact_mod_cast mulBoundAux_237 (t := t) hd1Aux
      push_cast at hA
      have t0 := (mulNonneg_6 N q d t).1
      have hA0Aux : (0 : ℝ) ≤ kappa11 N q d t := Nat.cast_nonneg _
      exact mul_nonneg (by nlinarith) hJA
  · show modularCard.varLocalHeight (mvPEqDet g) ≤ (kappa21 N q d t : ℝ) * J
    exact (hF.hAddBound_7 g).trans (mul_le_mul_of_nonneg_right hPowEqU hJA)
  · exact hF.hMulBound_6 x
  · exact hF.hMulBound_10 g
  · fin_cases k
    · exact hI.hMulBound_15
    · exact hI.hSumBound
    · exact prodLeMul (by omega) hJA hI.hSumBound hF.hAddBound_7
    · exact hP.hAddBound_6
    · exact hP.hAddBound_5
    · exact hP.hMulBound_5
    · exact hP.hMulBound_7
    · exact hP.hMulBound_8
/-- 改写后证明varLocalHeight的上界。 -/
private theorem detLeCard_3 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) :
    modularCard.varLocalHeight (B f).det ≤ (N : ℝ) * N + N * Real.log (maxHouse B) := by
  have hH0 : 0 < maxHouse B := lt_of_lt_of_le one_pos (oneLeMaxHouse B)
  have diffExp : 0 ≤ Real.log (maxHouse B) := Real.log_nonneg (oneLeMaxHouse B)
  refine logBound_21 _ (by positivity) ?_
  have h := houseLeCard (B f) (fun i j => houseLeMaxHouse_2 B f i j)
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  rw [Real.exp_add, Real.exp_nat_mul (Real.log (maxHouse B)) N, Real.exp_log hH0]
  exact mul_le_mul_of_nonneg_right (factorialLeExp_5 N) (pow_nonneg hH0.le _)
end Field
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
/-- 把有限位、无穷位及正交向量的估计合并。常数 κ₂₃ 同时支配三个输入常数。 -/
theorem countablePolyHNsubH : CountablePolyCond := by
  intro spanBoundSubmod cN countablePolynomial frobLim onePtD sigma5 countablePolyHNsubH_4 countablePolyHNsubH_3 hNsubH N q d t u hN F _ _ hd B hdetAux T infinitePlaceAux_42 submoduleZMod_2 y hli c a J hc1 hc2Aux
    mulLeAdd hT2Impl hLogBound_63 hordAux hinf hfin hvol hJA ξ hξ hGt_13 hOrderEmbOfFin_3
  have hd1Aux : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hlH : 0 ≤ Real.log (maxHouse B) := Real.log_nonneg (oneLeMaxHouse B)
  have hh1Impl : 1 ≤ logDiscr_3 B := by unfold logDiscr_3; linarith
  have logDiscr_22 : Real.log (maxHouse B) ≤ logDiscr_3 B - 1 := by unfold logDiscr_3; linarith
  have hY : spanBoundSubmod N q d t u + cN N q d t u + countablePolynomial N q d t u + 1 ≤ kappa23 spanBoundSubmod cN countablePolynomial N q d t u := by
    unfold kappa23; exact Nat.le_mul_of_pos_left _ (by positivity)
  have frameCond_2 : 4 ≤ kappa23 spanBoundSubmod cN countablePolynomial N q d t u := by
    unfold kappa23
    exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hcF : ∀ k : ℕ, k ≤ kappa23 spanBoundSubmod cN countablePolynomial N q d t u → (k : ℝ) * logDiscr_3 B ≤ J := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)) hJA
  have extAux_18 : 4 ≤ J := by
    have hCountablePolyEq : (4 : ℝ) ≤ kappa23 spanBoundSubmod cN countablePolynomial N q d t u := by exact_mod_cast frameCond_2
    nlinarith
  have hJ0Aux : 0 ≤ J := by linarith
  obtain ⟨num, ε, θ, hI⟩ := frobLim N q d t u hN F hd B hdetAux infinitePlaceAux_42 y hli c J hc1 hc2Aux hinf (hcF _ (by omega))
  obtain ⟨mvPEqDet, y', A, M, hF⟩ :=
    onePtD N q d t u hN F hd B hdetAux T submoduleZMod_2 y hli a J mulLeAdd hT2Impl hLogBound_63 hordAux hfin hI.hAddBound_8 (hcF _ (by omega))
  obtain ⟨j₁, j₂, jjImpl, M₀, a', cc, gg, s₀, t₀, h', hP⟩ :=
    sigma5 N q d t u hN F hd B y hli J hI.hAddBound_8 (hcF _ (by omega)) ξ hξ hGt_13 hOrderEmbOfFin_3
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hk0Aux : 0 < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have hByEq_107 : 0 ≤ h' := by
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos hk0Aux.le hneg.le
    linarith [hP.h_pos]
  have cardAux_126 : intHt M ≤ J := hF.hOBound_2.trans (hcF _ (by omega))
  have hcP : intHt M₀ ≤ J := hP.hOBound.trans (hcF _ (by omega))
  have hsize := inlInrLeRangeNum hN hd1Aux hJ0Aux hI hF hP
  refine ⟨inlInr_68 B (matrixWittVector num infinitePlaceAux_42) y ε θ mvPEqDet y' A a' cc gg s₀ t₀, matrixWittVector num infinitePlaceAux_42, M, M₀, jjImpl, j₁, j₂,
    rangeNum num c, h', ?_⟩
  refine
    { rel := ?_
      coeff := ?_
      size := hsize
      weight := ?_
      cbA := mulLeRangeNum num hc1 hc2Aux
      hb := hByEq_107
      valuationNeZeroIffLe := hP.valuationNeZeroIffLe
      valueNeZero_11 := hP.valueNeZero_11
      mvPIffVal := ?_
      ne := ?_
      small := ?_ }
  · exact evalEqZero_92 B (matrixWittVector num infinitePlaceAux_42) y ε θ mvPEqDet y' A a' cc gg s₀ t₀ M M₀ jjImpl j₁ j₂ hF.hSumEqPow hF.hUnivEqPow
      hP.pMembership hP.totalDegreeEqZero_2 hP.cardMemIdeal
  · intro x m
    refine logBound_21 _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
    exact (houseLeSupportHouse_2 _ m).trans ((supportHouseLeMul hN B (matrixWittVector num infinitePlaceAux_42) M M₀ jjImpl hP.valuationNeZeroIffLe j₁ j₂ x).trans
      ((mulLeExp_4 (by omega) B M M₀).trans (Real.exp_le_exp.2
        (addLeCountablePoly_2 spanBoundSubmod cN countablePolynomial (by omega) hh1Impl logDiscr_22 hF.hOBound_2 hP.hOBound))))
  · exact powLePowRightLe_3 hN hd1Aux (mulLeRangeNum num hc1 hc2Aux) hByEq_107 hP.h_le
  · have hValueEqZero_15 : ∀ n : ℕ, n ≤ kappa22 N q d t u → (n : ℝ) * J ≤ kappa22 N q d t u * J := fun n hn =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hJ0Aux
    obtain ⟨hNB, -, hdB, -, -, hwB, h10Aux⟩ := nBound_10 N q d t u
    have hDistBound_9 : d * kappa21 N q d t ≤ kappa22 N q d t u := by
      have := powBoundAux_292 N q d t u
      have h2 : d * kappa21 N q d t ≤ zeroLeOne N q d t u * zeroLeOne N q d t u := Nat.mul_le_mul hdB hwB
      have h3 : zeroLeOne N q d t u * zeroLeOne N q d t u ≤ zeroLeOne N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have hDLeN : 2 * d * N ≤ kappa22 N q d t u := by
      have := powBoundAux_292 N q d t u
      have h2 : d * N ≤ zeroLeOne N q d t u * zeroLeOne N q d t u := Nat.mul_le_mul hdB hNB
      have h3 : zeroLeOne N q d t u * zeroLeOne N q d t u ≤ zeroLeOne N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * d * N = 2 * (d * N) := by ring
      omega
    intro j hj
    cases j with
    | zero =>
      have hz : inlInr_68 B (matrixWittVector num infinitePlaceAux_42) y ε θ mvPEqDet y' A a' cc gg s₀ t₀ (comapEq_9 0) =
          (∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, mvPEqDet g ^ arithmeticRoth_7 N q t g := rfl
      rw [hz]
      have hφ : modularCard.varLocalHeight ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, mvPEqDet g ^ arithmeticRoth_7 N q t g) ≤ (kappa21 N q d t : ℝ) * J :=
        hsize (InrCarrierCarrier.exMatTr)
      have finsuppSingle_54 : Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) ≠ 0 := Algebra.norm_ne_zero_iff.2 hI.valueNeZero_46
      have hu0 : ∀ g, Algebra.norm ℤ (mvPEqDet g) ≠ 0 := fun g => Algebra.norm_ne_zero_iff.2 (hF.valueNeZero_17 g)
      have hnorm : (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, mvPEqDet g ^ arithmeticRoth_7 N q t g) : ℝ) =
          (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) : ℝ) *
            ∏ g, ((Algebra.norm ℤ (mvPEqDet g) : ℤ) : ℝ) ^ arithmeticRoth_7 N q t g := by
        simp only [map_mul, map_prod, map_pow]
        push_cast
        ring
      have hsum : Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) : ℝ)| +
          ∑ g, (arithmeticRoth_7 N q t g : ℝ) * Real.log |(Algebra.norm ℤ (mvPEqDet g) : ℝ)| ≤
          intHt (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, mvPEqDet g ^ arithmeticRoth_7 N q t g)) := by
        refine le_trans (le_of_eq ?_) (logBound_61 _)
        rw [hnorm]
        simp only [Real.log_abs]
        rw [Real.log_mul (by exact_mod_cast finsuppSingle_54)
          (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g)),
          Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g))]
        simp only [Real.log_pow]
      refine ⟨?_, countablePolyHNsubH_4 N q d t u _ _ _ _ _ J hN hd1Aux (by linarith) hvol hI.realAux_23 hF.mvP4 hsum⟩
      calc intHt (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, mvPEqDet g ^ arithmeticRoth_7 N q t g))
          ≤ d * modularCard.varLocalHeight ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, mvPEqDet g ^ arithmeticRoth_7 N q t g) := (hNsubH d F hd _).1
        _ ≤ d * ((kappa21 N q d t : ℝ) * J) := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)
        _ = ((d * kappa21 N q d t : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := hValueEqZero_15 _ hDistBound_9
    | succ j =>
      have hz : inlInr_68 B (matrixWittVector num infinitePlaceAux_42) y ε θ mvPEqDet y' A a' cc gg s₀ t₀ (comapEq_9 (j + 1)) = cc := rfl
      rw [hz]
      have hcc0 : Algebra.norm ℤ cc ≠ 0 := Algebra.norm_ne_zero_iff.2 hP.hCcNeZero
      refine ⟨?_, countablePolyHNsubH_3 N q d t u h' _ J hN hd1Aux (by linarith) hP.h_pos hP.h_le
        (hP.norm.trans (logBound_61 _)) (j + 1) (by omega) hj⟩
      have hFinrankEq_9 : (1 : ℝ) ≤ d := by exact_mod_cast hd1Aux
      have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hcc : (1 + 1 / (4 * (d : ℝ))) * h' * J ≤ 2 * N * J :=
        mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) hJ0Aux
      calc intHt (Algebra.norm ℤ cc) ≤ d * modularCard.varLocalHeight cc := (hNsubH d F hd _).1
        _ ≤ d * (2 * N * J) := mul_le_mul_of_nonneg_left (hP.hAddBound_5.trans hcc) (Nat.cast_nonneg _)
        _ = ((2 * d * N : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := hValueEqZero_15 _ hDLeN
  · show Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hF.hMNeZero) hP.hValueNeZero_5) ?_
    · exact Algebra.norm_ne_zero_iff.2 hI.valueNeZero_46
    · exact Algebra.norm_ne_zero_iff.2 hP.hValueNeZero_2
    · exact Algebra.norm_ne_zero_iff.2 hP.hCcNeZero
    · exact Finset.prod_ne_zero_iff.2 fun f _ => Algebra.norm_ne_zero_iff.2 (hdetAux f)
  · show intHt (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det) ≤ kappa22 N q d t u * J
    have h1 := arithmeticBound (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M * M₀) (∏ f, Algebra.norm ℤ (B f).det)
    have h2 := arithmeticBound (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M) M₀
    have h3 := arithmeticBound (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc) M
    have h4 := arithmeticBound (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ gg) (Algebra.norm ℤ cc)
    have h5 := arithmeticBound (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ)) (Algebra.norm ℤ gg)
    have h6Aux := prodLeSum_2 Finset.univ (fun f => Algebra.norm ℤ (B f).det)
    have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hFinrankEq_9 : (1 : ℝ) ≤ d := by exact_mod_cast hd1Aux
    obtain ⟨-, -, t2⟩ := mulNonneg_6 N q d t
    have b1A : intHt (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ)) ≤
        d * ((2 * kappa11 N q d t * kappa13 N q d t + 1 + 2 * kappa11 N q d t) * J) := by
      refine (hNsubH d F hd _).1.trans (mul_le_mul_of_nonneg_left (hI.hSumBound.trans ?_) hd0Aux)
      refine mul_le_mul_of_nonneg_right ?_ hJ0Aux
      nlinarith
    have b2A : intHt (Algebra.norm ℤ gg) ≤ d * (N * J) :=
      (hNsubH d F hd _).1.trans (mul_le_mul_of_nonneg_left hP.hMulBound_5 hd0Aux)
    have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have b3A : intHt (Algebra.norm ℤ cc) ≤ d * (2 * N * J) :=
      (hNsubH d F hd _).1.trans (mul_le_mul_of_nonneg_left (hP.hAddBound_5.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) hJ0Aux)) hd0Aux)
    have fieldRangeAux_3 : Real.log (maxHouse B) ≤ J := by
      have := hcF 1 (by omega)
      push_cast at this
      linarith
    have phiA : ∑ f, intHt (Algebra.norm ℤ (B f).det) ≤ q * (d * ((N : ℝ) * N + N * J)) := by
      calc ∑ f, intHt (Algebra.norm ℤ (B f).det) ≤ ∑ _f : Fin q, d * ((N : ℝ) * N + N * J) :=
            Finset.sum_le_sum fun f _ => (hNsubH d F hd _).1.trans (mul_le_mul_of_nonneg_left
              ((detLeCard_3 B f).trans (by
                have := mul_le_mul_of_nonneg_left fieldRangeAux_3 (Nat.cast_nonneg (α := ℝ) N)
                linarith only [this])) hd0Aux)
        _ = _ := by simp
    have hMulDistinct_2 : (d : ℝ) * (2 * kappa11 N q d t * kappa13 N q d t + 1 + 2 * kappa11 N q d t) + 3 * d * N + 2 +
        q * d * (N * N + N) ≤ kappa22 N q d t u := by
      have h := (Nat.cast_le (α := ℝ)).2 (addBound_436 N q d t u)
      have e : ((d * (2 * kappa11 N q d t * kappa13 N q d t + 1 + 2 * kappa11 N q d t) + 3 * d * N + 2 +
          q * d * (N * N + N) : ℕ) : ℝ) = (d : ℝ) * (2 * kappa11 N q d t * kappa13 N q d t + 1 + 2 * kappa11 N q d t) +
          3 * d * N + 2 + q * d * (N * N + N) := by push_cast; ring
      rw [e] at h
      exact h
    have hJ1 : (1 : ℝ) ≤ J := by linarith
    have hq0Aux : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e1 : (q : ℝ) * (d * ((N : ℝ) * N + N * J)) ≤ q * d * (N * N + N) * J := by
      have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ N * N) hJ1
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ q * d)
      linarith only [h']
    have e2 := mul_le_mul_of_nonneg_right hMulDistinct_2 hJ0Aux
    linarith only [h1, h2, h3, h4, h5, h6Aux, b1A, b2A, b3A, phiA, cardAux_126, hcP, e1, e2]
end Arithmetic.Roth.Subspace
end
end

/- P.M19986 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 整理多项式得infinitePlaceMult_4恒等式。 -/
private theorem logEq_85 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (infinitePlaceAux_42 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (submoduleZMod_2 v i) ⬝ᵥ x ≠ 0) :
    infinitePlaceMult_4 L T infinitePlaceAux_42 submoduleZMod_2 x = -Real.log (lhs L T infinitePlaceAux_42 submoduleZMod_2 x) / (Module.finrank ℚ K : ℝ) := by
  rw [logEqInfinitePlace L T infinitePlaceAux_42 submoduleZMod_2 hx hI hT]
  unfold infinitePlaceMult_4
  congr 1
  have e1 : ∀ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) * Real.log (infiniteNorm w x / w (L (infinitePlaceAux_42 w i) ⬝ᵥ x)) =
      -((w.mult : ℝ) * ∑ i, (Real.log (w (L (infinitePlaceAux_42 w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x))) := by
    intro w
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (infiniteNormPos w hx).ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
    ring
  have e2 : ∀ v ∈ T, ∑ i : Fin n, Real.log (finiteNorm v x / v (L (submoduleZMod_2 v i) ⬝ᵥ x)) =
      -∑ i, (Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) := by
    intro v hvAux
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (finiteNormPos v hx).ne' (FinitePlace.pos_iff.mpr (hT v hvAux i)).ne']
    ring
  rw [Finset.sum_congr rfl fun w _ => e1 w, Finset.sum_congr rfl e2, Finset.sum_neg_distrib,
    Finset.sum_neg_distrib]
  ring
set_option maxHeartbeats 1600000 in
/-- 用反证法证明两项条件等条件至少一项成立。 -/
theorem affineHeightBound_7 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ)
    (naturalAux_49 : ℕ → ℕ) (hMin : NumFieldFinitePlaceCond_7) (hMk : NumFieldFinrankCond_30 C₃) (dualNumber_36 : NumFieldFinrankCond_34 C₇)
    (hSP : NumFieldFinrankCond_42 naturalAux_49) (argumentAux_4 : NumFieldFinrankCond_142 G) {R d t : ℕ} (hn : 2 ≤ n)
    (hd : Module.finrank ℚ K = d) (L : Fin R → Fin n → K) (m : Fin R → ℕ) (hm : ∀ r, 0 < m r)
    (hInt : IsIntegralHouseCond (fun r j => (m r : K) * L r j) (Cₛ n R d * (1 + listHeight L)))
    (log153 : ∀ r, Real.log (m r) ≤ Cₛ n R d * (1 + listHeight L)) (T : Finset (FinitePlace K))
    (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R)
    (hF : Frames L T infinitePlaceAux_42 submoduleZMod_2) {x : Fin n → K} (hx : x ≠ 0)
    (hA : (kappa38 G C₃ C₇ Cₛ naturalAux_49 n R d t : ℝ) * listHeightLog L < affHt x) :
    (∃ r, L r ≠ 0 ∧ L r ⬝ᵥ x = 0) ∨ (∃ U : Submodule K (Fin n → K), IsRigid L U ∧ x ∈ U) ∨
      infinitePlaceMult_4 L T infinitePlaceAux_42 submoduleZMod_2 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affHt x +
        (n.choose 2 : ℝ) * (Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ)) := by
  obtain ⟨hHs, hBaseChangeEq_2, arithmeticAllDegreesForm, -, -, -, hHfv_12, hValEqEq_2⟩ := heightLogHeight_2
  by_cases hD0 : (∃ w i, L (infinitePlaceAux_42 w i) ⬝ᵥ x = 0) ∨ ∃ v ∈ T, ∃ i, L (submoduleZMod_2 v i) ⬝ᵥ x = 0
  · left
    rcases hD0 with ⟨w, i, h0⟩ | ⟨v, hvAux, i, h0⟩
    · exact ⟨infinitePlaceAux_42 w i, (hF.1 w).ne_zero i, h0⟩
    · exact ⟨submoduleZMod_2 v i, (hF.2 v hvAux).ne_zero i, h0⟩
  right
  push_neg at hD0
  obtain ⟨hI, hT⟩ := hD0
  have hn0Aux : 0 < n := by omega
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hR : 0 < R := Fin.pos (infinitePlaceAux_42 w₀ ⟨0, hn0Aux⟩)
  have hDPos : 0 < d := by
    rw [← hd]
    exact Module.finrank_pos
  obtain ⟨hD, cardAux_125, hL0Aux, -⟩ := hHfv_12 K n R L T
  obtain ⟨hrel0, finrankBound_20⟩ := arithmeticAllDegreesForm K n x hx
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hDPos
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn0Aux
  have hCardLeR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = listHeightLog L := ⟨_, rfl⟩
  have hHe : H = 1 + listHeight L + Real.log |(discr K : ℝ)| := by
    rw [hH]
    rfl
  have permAux_12 : 1 ≤ H := by
    rw [hHe]
    linarith
  rw [← hH] at hA
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : ℝ, h₁ = (Cₛ n R d : ℝ) * (1 + listHeight L) := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Fin R → Fin n → K, L' = fun r => (m r : K) • L r := ⟨_, rfl⟩
  have hHLEq : ∀ r j, L' r j = (m r : K) * L r j := fun r j => by rw [hL']; rfl
  have hByEq_79 : IsIntegralHouseCond L' h₁ := by
    intro r j
    rw [hHLEq, hh₁]
    exact hInt r j
  have hByEq_84 : 0 ≤ h₁ := by
    rw [hh₁]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hMulEqBy_28 : h₁ ≤ (Cₛ n R d : ℝ) * H := by
    rw [hh₁]
    exact mul_le_mul_of_nonneg_left (by rw [hHe]; linarith) (Nat.cast_nonneg _)
  have hLogEq_82 : ∀ r, Real.log (m r) ≤ h₁ := fun r => by
    rw [hh₁]
    exact log153 r
  have hMinpolyEq : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have hLinearIndependentGt : ∀ g : Fin n → Fin R, LinearIndependent K (fun i => L (g i)) →
      LinearIndependent K (fun i => L' (g i)) := by
    intro g hg
    have h2 := hg.units_smul fun i => Units.mk0 (m (g i) : K) (hMinpolyEq _)
    convert h2 using 1
    funext i
    rw [hL']
    simp [Pi.smul_apply', Units.smul_def]
  have hF' : Frames L' T infinitePlaceAux_42 submoduleZMod_2 := ⟨fun w => hLinearIndependentGt _ (hF.1 w), fun v hvAux => hLinearIndependentGt _ (hF.2 v hvAux)⟩
  obtain ⟨μ, hμ, hValuePos_29, finsuppWeight_36, hμf⟩ := hSP n d K hd x hx
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (naturalAux_49 d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have etaleAux_15 : c ≤ (naturalAux_49 d : ℝ) * H := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left (by rw [hHe]; linarith) (Nat.cast_nonneg _)
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, x' = μ • x := ⟨_, rfl⟩
  rw [← hx', ← hc] at finsuppWeight_36
  rw [← hx', ← hc] at hμf
  have hMulNeZeroDistinct : x' ≠ 0 := by
    rw [hx']
    exact smul_ne_zero hμ hx
  have hMapMulDistinct_2 : ∀ j, IsIntegral ℤ (x' j) := fun j => by
    rw [hx']
    exact hValuePos_29 j
  have hElim : ∀ r, L' r ⬝ᵥ x' = (m r : K) * μ * (L r ⬝ᵥ x) := by
    intro r
    rw [hL', hx']
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hI' : ∀ w i, L' (infinitePlaceAux_42 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [hElim]
    exact mul_ne_zero (mul_ne_zero (hMinpolyEq _) hμ) (hI w i)
  have hT' : ∀ v ∈ T, ∀ i, L' (submoduleZMod_2 v i) ⬝ᵥ x' ≠ 0 := fun v hvAux i => by
    rw [hElim]
    exact mul_ne_zero (mul_ne_zero (hMinpolyEq _) hμ) (hT v hvAux i)
  have hLhs : ∀ w i, L (infinitePlaceAux_42 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hI w i)
  have hT'' : ∀ v ∈ T, ∀ i, L (submoduleZMod_2 v i) ⬝ᵥ x' ≠ 0 := fun v hvAux i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hT v hvAux i)
  have hgx' : affHt x' = affHt x := by
    rw [hx']
    exact hHs K n x μ hμ
  have hLhsEq : lhs L T infinitePlaceAux_42 submoduleZMod_2 x' = lhs L T infinitePlaceAux_42 submoduleZMod_2 x := by
    rw [hx']
    exact hBaseChangeEq_2 K n R L T infinitePlaceAux_42 submoduleZMod_2 x μ hμ
  obtain ⟨a, ha⟩ : ∃ a : FinitePlace K → Fin n → ℕ,
      a = fun v i => logAux_38 v (L' (submoduleZMod_2 v i) ⬝ᵥ x') := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : InfinitePlace K → Fin n → ℝ,
      b = fun (w : InfinitePlace K) i => Real.log (w (L' (infinitePlaceAux_42 w i) ⬝ᵥ x')) := ⟨_, rfl⟩
  have smSpan52 : x' ∈ weierstrassPE (FCS.infMatrix L' T infinitePlaceAux_42 submoduleZMod_2) a := by
    rw [ha]
    exact xMemInfMatrix L' T infinitePlaceAux_42 submoduleZMod_2 (fun r j => (hByEq_79 r j).1) hMapMulDistinct_2 hT'
  have hbnImpl : infinitePlaceExp (FCS.infMatrix L' T infinitePlaceAux_42 submoduleZMod_2) b x' = 1 := by
    rw [hb]
    exact infMatrixEqOne L' T infinitePlaceAux_42 submoduleZMod_2 hn0Aux hI'
  have hLogLeAdd_2 : 0 ≤ Real.log n := Real.log_nonneg hnR
  have hLogEqBy_57 : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = affHt x + Real.log n + h₁ + c := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    linarith
  have hwB : ∀ r (w : InfinitePlace K), Real.log (w (L' r ⬝ᵥ x')) ≤ B := by
    intro r w
    rcases eq_or_lt_of_le (apply_nonneg w (L' r ⬝ᵥ x')) with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact hB0
    · rw [Real.log_le_iff_le_exp hpos]
      have h1 := expBound_18 w (fun j => (hByEq_79 r j).2) x'
      have h2 := finsuppWeight_36 w
      calc w (L' r ⬝ᵥ x') ≤ n * Real.exp h₁ * infiniteNorm w x' := h1
        _ ≤ n * Real.exp h₁ * Real.exp (affHt x + c) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.exp B := by
          rw [hB]
          simp only [Real.exp_add]
          rw [Real.exp_log (by linarith : (0 : ℝ) < n)]
          ring
  obtain ⟨S₀, hCard4⟩ : ∃ S₀ : ℝ, S₀ = R * (Real.log n + h₁ + c) := ⟨_, rfl⟩
  have hByEq_35 : 0 ≤ S₀ := by
    rw [hCard4]
    exact mul_nonneg (by linarith) (by linarith)
  have hBS : B ≤ affHt x + S₀ := by
    rw [hB, hCard4]
    have := le_mul_of_one_le_left (by linarith : 0 ≤ Real.log n + h₁ + c) hCardLeR
    linarith
  have hbSAux : ∀ w i, b w i ≤ affHt x + S₀ := fun w i => by
    rw [hb]
    exact (hwB _ w).trans hBS
  have hadmissible : -infinitePlaceMult_3 (FCS.infMatrix L' T infinitePlaceAux_42 submoduleZMod_2) a b ≤ d * (R * affHt x + S₀) := by
    have h1 := infMatrixLeFinrank L' T infinitePlaceAux_42 submoduleZMod_2 hF' (fun r j => (hByEq_79 r j).1) hMapMulDistinct_2 hT' hB0 hwB
    rw [← ha, ← hb, hd] at h1
    calc _ ≤ R * d * B := h1
      _ = d * (R * affHt x + S₀) := by
          rw [hB, hCard4]
          ring
  obtain ⟨xs, lam, hsmImpl⟩ := hMin n R K L' T infinitePlaceAux_42 submoduleZMod_2 hF' a b
  obtain ⟨hlpAux, hlm⟩ := hValEqEq_2 K n R L' T infinitePlaceAux_42 submoduleZMod_2 hF' a b xs lam hsmImpl
  have hli : LinearIndependent K xs := hsmImpl.1
  have htop : maxIdealMem xs n = ⊤ := topEq_15 hli
  obtain ⟨mvPA, hk0Aux, hMvPoly_34⟩ : ∃ mvPA, x' ∈ maxIdealMem xs mvPA ∧ ∀ k < mvPA, x' ∉ maxIdealMem xs k := by
    classical
    have hex : ∃ k, x' ∈ maxIdealMem xs k := ⟨n, by rw [htop]; exact Submodule.mem_top⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hOneLeMvPoly : 1 ≤ mvPA := by
    rcases Nat.eq_zero_or_pos mvPA with h0 | h0
    · rw [h0, botEq_13, Submodule.mem_bot] at hk0Aux
      exact absurd hk0Aux hMulNeZeroDistinct
    · exact h0
  have hMvPolyLeN : mvPA ≤ n := by
    by_contra hcon
    push_neg at hcon
    exact hMvPoly_34 n hcon (by rw [htop]; exact Submodule.mem_top)
  have hLamLeOne_2 : lam ⟨mvPA - 1, by omega⟩ ≤ 1 := by
    have h1 := (hsmImpl.2 ⟨mvPA - 1, by omega⟩).2.2 x' smSpan52 (hMvPoly_34 (mvPA - 1) (by omega))
    rwa [hbnImpl] at h1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((C₃ n R d : ℝ) + C₇ n R d + naturalAux_49 d + 1) * ((Cₛ n R d : ℝ) + 1) *
      ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (G n R d (n ^ 2 * (t + 1) - 1)
      (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) := ⟨_, rfl⟩
  have hMatrixNonneg : (kappa38 G C₃ C₇ Cₛ naturalAux_49 n R d t : ℝ) =
      8 * n ^ 2 * (t + 1) * M * (g + 1) + 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by
    rw [hM, hg]
    unfold kappa38
    push_cast
    ring
  obtain ⟨hMPos, hAddEqBy_4, hGLeM, hPowNonneg_8, hZM⟩ := powNonneg_3 (C₃ n R d) (C₇ n R d) (Cₛ n R d) (naturalAux_49 d)
    n R d t (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1))
    (by omega) hR hM
  rw [← hg] at hGLeM hPowNonneg_8 hZM
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ C₇ n R d := Nat.cast_nonneg _
  have hRecInlEqCastNonneg : (0 : ℝ) ≤ (R : ℝ) ^ n := by positivity
  have frameAux_4 : (0 : ℝ) ≤ 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by positivity
  have valuationSubringAux_119 : (0 : ℝ) ≤ H := by linarith
  have modA : ∀ X : ℝ, X ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) →
      X * H ≤ (kappa38 G C₃ C₇ Cₛ naturalAux_49 n R d t : ℝ) * H := fun X hX =>
    mul_le_mul_of_nonneg_right (by rw [hMatrixNonneg]; linarith) valuationSubringAux_119
  have hsS : logDiscr_5 K h₁ ≤ ((Cₛ n R d : ℝ) + 1) * H := by
    have e : logDiscr_5 K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have i3A : 1 + Real.log |(discr K : ℝ)| ≤ H := by
      rw [hHe]
      linarith
    rw [e]
    linarith
  have hLogDiscrEqBy : logDiscr_5 K h₁ + S₀ ≤ M * H := by
    have e : logDiscr_5 K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have i1A : (R : ℝ) * (Real.log n + h₁ + c) ≤
        R * (n * H + Cₛ n R d * H + naturalAux_49 d * H) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : (n : ℝ) ≤ n * H := le_mul_of_one_le_right (by linarith) permAux_12
      linarith
    have i2A : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + naturalAux_49 d)) * H ≤ M * H :=
      mul_le_mul_of_nonneg_right hAddEqBy_4 valuationSubringAux_119
    have i3A : 1 + Real.log |(discr K : ℝ)| ≤ H := by
      rw [hHe]
      linarith
    have i4A : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + naturalAux_49 d)) * H =
        H + Cₛ n R d * H + R * (n * H + Cₛ n R d * H + naturalAux_49 d * H) := by
      ring
    rw [e, hCard4]
    linarith
  have hFieldTermLeMul : (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) *
      (logDiscr_5 K h₁ + S₀) ≤ affHt x := by
    rw [← hg]
    have i1A : g * (logDiscr_5 K h₁ + S₀) ≤ g * (M * H) :=
      mul_le_mul_of_nonneg_left hLogDiscrEqBy hg0
    have i2A := modA (g * M) hGLeM
    have i3A : g * (M * H) = g * M * H := by ring
    linarith
  have hs₁ : ((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1 = (n : ℝ) ^ 2 * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ n ^ 2 * (t + 1) := Nat.mul_pos (pow_pos hn0Aux 2) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hu₁ : ((2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hR n))
        (pow_pos hn0Aux 2)) (by omega)) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hCoeffNeMapZero : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
  have ht0Aux : (t : ℝ) + 1 ≠ 0 := by positivity
  have hAddDistinct_2 : (n : ℝ) + R + 1 ≠ 0 := by positivity
  have hPowNePowNeZero_3 : (R : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by linarith)
  have hq : (0 : ℝ) < (n : ℝ) ^ 2 * ((t : ℝ) + 1) := mul_pos (pow_pos (by linarith) 2) (by linarith)
  by_cases hE : ∃ k, ∃ hk : k < n, mvPA ≤ k ∧
      Real.log (idealAbsNorm T) / d + affHt x / (((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1) ≤
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩)
  ·
    left
    obtain ⟨k, hk, hLogEqBy_27, hMatBd⟩ := hE
    have hk1Aux : 1 ≤ k := le_trans hOneLeMvPoly hLogEqBy_27
    have hω := argumentAux_4 n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1)
      hn K hd L' h₁ hByEq_79 hByEq_84 T infinitePlaceAux_42 submoduleZMod_2 hF' a b xs lam hsmImpl (affHt x) S₀ hByEq_35 hbSAux hadmissible k hk hk1Aux hMatBd
      hFieldTermLeMul
    rw [hu₁] at hω
    have e1 : (R : ℝ) ^ n * (((n : ℝ) + R + 1) * affHt x /
        (2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1))) =
        affHt x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      field_simp
    have e2 : (R : ℝ) ^ n * affHt (dim4 (castLEAux xs k hk.le)) ≤
        affHt x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [← e1]
      exact mul_le_mul_of_nonneg_left hω hRecInlEqCastNonneg
    have e3A : (C₇ n R d : ℝ) * logDiscr_5 K h₁ < affHt x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [div_div, lt_div_iff₀ (by positivity)]
      have i1A : (C₇ n R d : ℝ) * logDiscr_5 K h₁ ≤ (C₇ n R d : ℝ) * (((Cₛ n R d : ℝ) + 1) * H) :=
        mul_le_mul_of_nonneg_left hsS h7
      have i2A := mul_le_mul_of_nonneg_right i1A
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * 2)
      have i4A := modA _ hPowNonneg_8
      linarith
    rw [hs₁] at hMatBd
    have hN1 : 0 ≤ Real.log (idealAbsNorm T) / d := div_nonneg cardAux_125 (by linarith)
    have dualNumber_35 := dualNumber_36 n R d K hd L' h₁ hByEq_79 hByEq_84 T infinitePlaceAux_42 submoduleZMod_2 hF' a b xs lam hsmImpl k hk hk1Aux
      (by linarith)
    refine ⟨maxIdealMem xs k, castLEMembershipCastLEInjective L hli hk hk1Aux ?_, ?_⟩
    · have e := submodEq_42 L hMinpolyEq (dim4 (castLEAux xs k hk.le))
      rw [← hL'] at e
      rw [← e]
      exact dualNumber_35
    · have h1 : x' ∈ maxIdealMem xs k := submodSpanMonoLe xs hLogEqBy_27 hk0Aux
      have h2 : x = μ⁻¹ • x' := by rw [hx', smul_smul, inv_mul_cancel₀ hμ, one_smul]
      rw [h2]
      exact Submodule.smul_mem _ _ h1
  ·
    right
    push_neg at hE
    obtain ⟨q, hq'⟩ : ∃ q : ℝ, q = affHt x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
    obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = Real.log (idealAbsNorm T) / d := ⟨_, rfl⟩
    have hd0Aux : (d : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
    have hq0Aux : 0 ≤ q := by
      rw [hq']
      exact div_nonneg finrankBound_20 hq.le
    have real32 : 0 ≤ ν := by
      rw [hν]
      exact div_nonneg cardAux_125 (by linarith)
    have hEImpl : ∀ k (hk : k < n), mvPA ≤ k →
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < ν + q := by
      intro k hk hLogEqBy_27
      have := hE k hk hLogEqBy_27
      rwa [hs₁, ← hq', ← hν] at this
    have hsum := logLeMul_4 lam hlpAux hlm hOneLeMvPoly hMvPolyLeN (fun _ => hLamLeOne_2)
      (add_nonneg real32 hq0Aux) hEImpl
    obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = affHt x / ((t : ℝ) + 1) := ⟨_, rfl⟩
    have hε'0 : 0 ≤ ε' := by
      rw [hε']
      positivity
    have hkeyAux : q * ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤ ε' / 2 := by
      have e : ε' / 2 - q * ((n : ℝ) * ((n : ℝ) - 1) / 2) = ε' / (2 * n) := by
        rw [hε', hq']
        field_simp
        ring
      have : 0 ≤ ε' / (2 * n) := by positivity
      linarith
    have hDegreeEqAdd : (d : ℝ) * ν = Real.log (idealAbsNorm T) := by
      rw [hν]
      field_simp
    have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
    have hdSImpl : (d : ℝ) * ∑ j : Fin n, Real.log (lam j) ≤
        (n.choose 2 : ℝ) * Real.log (idealAbsNorm T) + d * (ε' / 2) := by
      have i1A := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ d)
      have i2A := mul_le_mul_of_nonneg_left hkeyAux (by linarith : (0 : ℝ) ≤ d)
      have e : (d : ℝ) * ((ν + q) * ((n : ℝ) * ((n : ℝ) - 1) / 2)) =
          (n.choose 2 : ℝ) * (d * ν) + d * (q * ((n : ℝ) * ((n : ℝ) - 1) / 2)) := by
        rw [hch]
        ring
      rw [hDegreeEqAdd] at e
      linarith
    have hmkImpl := hMk n R d K hd L' h₁ hByEq_79 hByEq_84 T infinitePlaceAux_42 submoduleZMod_2 hF' a b xs lam hsmImpl
    rw [Real.log_prod (fun j _ => (hlpAux j).ne')] at hmkImpl
    have hmk' := (abs_le.mp hmkImpl).1
    have hV := infMatrixLeLog_2 L L' m hHLEq (fun r j => (hByEq_79 r j).1) T infinitePlaceAux_42 submoduleZMod_2 hMulNeZeroDistinct hMapMulDistinct_2 hm
      hLogEq_82 hLhs hT''
    rw [← ha, ← hb, hd] at hV
    have hip : 0 < ∏ w : InfinitePlace K, infiniteNorm w x' ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (infiniteNormPos w hMulNeZeroDistinct) _
    have hfp : 0 < ∏ᶠ v : FinitePlace K, finiteNorm v x' := lt_of_lt_of_le (Real.exp_pos _) hμf
    have hW : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x') ≤ d * affHt x + c := by
      have h1 : Real.log (relativeLogHeight x') = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x') +
          Real.log (∏ᶠ v : FinitePlace K, finiteNorm v x') := by
        unfold relativeLogHeight
        rw [Real.log_mul hip.ne' hfp.ne',
          Real.log_prod (fun w _ => (pow_pos (infiniteNormPos w hMulNeZeroDistinct) _).ne')]
        simp only [Real.log_pow]
      have h2 : Real.log (relativeLogHeight x') = d * affHt x := by
        have e : affHt x' = Real.log (relativeLogHeight x') / (Module.finrank ℚ K : ℝ) := rfl
        rw [← hgx', e, hd]
        field_simp
      have h3 : -c ≤ Real.log (∏ᶠ v : FinitePlace K, finiteNorm v x') :=
        (Real.le_log_iff_exp_le hfp).mpr hμf
      linarith
    have hnW := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have j1A : (C₃ n R d : ℝ) * logDiscr_5 K h₁ ≤
        d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) := by
      have i1A := mul_le_mul_of_nonneg_left hsS h3
      have i2A : (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H ≤
          d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have j2A : (n : ℝ) * c ≤ d * ((n : ℝ) * naturalAux_49 d * H) := by
      have i1A := mul_le_mul_of_nonneg_left etaleAux_15 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have i2A : (n : ℝ) * naturalAux_49 d * H ≤ d * ((n : ℝ) * naturalAux_49 d * H) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have hPSGt : (n : ℝ) * d * h₁ ≤ d * ((n : ℝ) * Cₛ n R d * H) := by
      have i1A := mul_le_mul_of_nonneg_left hMulEqBy_28 (by positivity : (0 : ℝ) ≤ (n : ℝ) * d)
      linarith
    obtain ⟨Z, hZImpl⟩ : ∃ Z : ℝ, Z = (n : ℝ) * (naturalAux_49 d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) := ⟨_, rfl⟩
    have hZ1 : 2 * ((t : ℝ) + 1) * Z * H ≤ affHt x := by
      have := modA _ hZM
      rw [hZImpl]
      linarith
    have hZ2 : Z * H ≤ ε' / 2 := by
      rw [hε', div_div, le_div_iff₀ (by positivity)]
      linarith
    have hPowEqLeTrans_7 := mul_le_mul_of_nonneg_left hZ2 (by linarith : (0 : ℝ) ≤ d)
    have hPowEqLeSelfPow : (d : ℝ) * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) + d * ((n : ℝ) * naturalAux_49 d * H) +
        d * ((n : ℝ) * Cₛ n R d * H) ≤ d * (Z * H) := by
      have : (0 : ℝ) ≤ d * n * H := by positivity
      rw [hZImpl]
      linarith
    have hmainA : -Real.log (lhs L T infinitePlaceAux_42 submoduleZMod_2 x) ≤
        d * (((n : ℝ) + 1 / ((t : ℝ) + 1)) * affHt x) + (n.choose 2 : ℝ) * Real.log (idealAbsNorm T) := by
      have e : (d : ℝ) * (((n : ℝ) + 1 / ((t : ℝ) + 1)) * affHt x) = n * (d * affHt x) + d * ε' := by
        rw [hε']
        ring
      rw [← hLhsEq, e]
      linarith
    rw [logEq_85 L T infinitePlaceAux_42 submoduleZMod_2 hx hI hT, hd, div_le_iff₀ (by linarith : (0 : ℝ) < d)]
    have e : (n.choose 2 : ℝ) * (Real.log (idealAbsNorm T) / d) * d = (n.choose 2 : ℝ) * Real.log (idealAbsNorm T) := by
      rw [mul_assoc, div_mul_cancel₀ _ hd0Aux]
    rw [add_mul, e]
    linarith
/-- 由多项式不等式推出该结论。 -/
theorem submodZModArithRoth : ComputableCondArithRoth := by
  intro G C₃ C₇ Cₛ naturalAux_49 hMin hMk dualNumber_36 nhdsAux valuationCond_92 hSc hSP argumentAux_4 n R d t hn K _ _ hd L x hx hno hA T infinitePlaceAux_42 submoduleZMod_2
    hF
  obtain ⟨-, -, -, -, -, monicAux_34, hHfv_12, -⟩ := heightLogHeight_2
  obtain ⟨-, -, hL0Aux, -⟩ := hHfv_12 K n R L T
  obtain ⟨m, hm, hInt, log153⟩ := hSc n R d K hd L
  have hB : ((arithmeticRoth_21 n : ℕ) : ℝ) = 4 ^ n * n * ((n : ℝ) + 1) := by
    unfold arithmeticRoth_21
    push_cast
    ring
  have hc : (0 : ℝ) ≤ 4 ^ n * n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rcases affineHeightBound_7 G C₃ C₇ Cₛ naturalAux_49 hMin hMk dualNumber_36 hSP argumentAux_4 hn hd L m hm hInt log153 T infinitePlaceAux_42
    submoduleZMod_2 hF hx hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩ | h
  · exfalso
    obtain ⟨h1, h2⟩ := monicAux_34 K n R L r hr0
    refine hno (L r) hr0 ?_ hr
    rw [hB]
    have h4 : (1 : ℝ) ≤ 4 ^ n * n * ((n : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        hn1) (by linarith)
    have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ 1 + listHeight L) h4
    linarith
  · exfalso
    obtain ⟨y, hy0, hyU, hyh⟩ := valuationCond_92 n K U hU.2.1
    have hHUEq := nhdsAux n R K L U hU
    refine hno y hy0 ?_ (hyU x hxU)
    rw [hB]
    have key : listHeight L + n ≤ ((n : ℝ) + 1) * (1 + listHeight L) := by nlinarith
    have := mul_le_mul_of_nonneg_left key hc
    linarith
  · exact h
end Arithmetic.Roth.Subspace
end
end

/- P.M42570 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 由整数约束推出两项非零。 -/
private theorem valueNeZero_238 (hn : 2 ≤ n) {x : Fin (n + 1) → K}
    (hx : NoVanishingSubsum x) (i : Fin (n + 1)) : x i ≠ 0 := by
  have hNeA : ({i} : Finset (Fin (n + 1))) ≠ Finset.univ := by
    intro h1
    have h2 := congrArg Finset.card h1
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h2
    omega
  simpa using hx {i} (Finset.singleton_nonempty i) hNeA
/-- 改写后证明succAux非零。 -/
private theorem succNeZero_3 (hn : 2 ≤ n) {x : Fin (n + 1) → K} (hs : ∑ i, x i = 0)
    (hx : NoVanishingSubsum x) (r : Fin (n + 1)) :
    succAux n r ⬝ᵥ (fun j : Fin n => x j.succ) ≠ 0 := by
  cases r using Fin.cases with
  | zero =>
    have e : succAux (K := K) n 0 ⬝ᵥ (fun j : Fin n => x j.succ) = -x 0 := by
      have h2 := hs
      rw [Fin.sum_univ_succ] at h2
      simp only [succAux, dotProduct, true_or, ite_true, one_mul]
      linear_combination h2
    rw [e]
    exact neg_ne_zero.mpr (valueNeZero_238 hn hx 0)
  | succ k =>
    have e : succAux (K := K) n k.succ ⬝ᵥ (fun j : Fin n => x j.succ) = x k.succ := by
      simp [succAux, dotProduct, Fin.succ_ne_zero, Fin.succ_inj]
    rw [e]
    exact valueNeZero_238 hn hx _
/-- 改写后证明IsIntegralHouseCond。 -/
private theorem succGt_5 :
    IsIntegralHouseCond (fun r j => ((1 : ℕ) : K) * succAux (K := K) n r j)
      (((0 : ℕ) : ℝ) * (1 + listHeight (succAux (K := K) n))) := by
  intro r j
  simp only [Nat.cast_zero, zero_mul, Real.exp_zero, Nat.cast_one, one_mul]
  unfold succAux
  split_ifs
  · exact ⟨isIntegral_one, by simpa using (house_intCast (K := K) 1).le⟩
  · refine ⟨isIntegral_zero, ?_⟩
    have h0 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
    rw [h0]
    exact zero_le_one
/-- 由整数约束推出ComputableCondCond_2。 -/
theorem succAux_2 : ComputableCondCond_2 := by
  intro G C₃ C₇ naturalAux_49 hMin hMk dualNumber_36 hSP argumentAux_4 hSub n d t hn K _ _ hd x hs hValLeOne hA T infinitePlaceAux_42 submoduleZMod_2 hF
  have hy : (fun j : Fin n => x j.succ) ≠ 0 := fun h =>
    valueNeZero_238 hn hValLeOne (Fin.succ ⟨0, by omega⟩) (congrFun h ⟨0, by omega⟩)
  rcases affineHeightBound_7 G C₃ C₇ (fun _ _ _ => 0) naturalAux_49 hMin hMk dualNumber_36 hSP argumentAux_4 hn hd
      (succAux n) (fun _ => 1) (fun _ => Nat.one_pos) succGt_5 (fun _ => by simp)
      T infinitePlaceAux_42 submoduleZMod_2 hF hy hA with ⟨r, -, hr⟩ | ⟨U, hU, hyU⟩ | h
  · exact absurd hr (succNeZero_3 hn hs hValLeOne r)
  · exact absurd hValLeOne (hSub n K U hU x hs hyU)
  · exact h
end Arithmetic.Roth.Subspace
end
end

/- P.M53038 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Arithmetic
namespace IsRealIffConjugateCoeEqTheory
variable {F : Type} [Field F] [NumberField F]
/-- 由house推出共轭绝对值的上界。 -/
theorem houseLeB_3 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound_20 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _
/-- 改写后证明指数的上界。 -/
theorem expBound_36 (w : InfinitePlace F) (x : 𝓞 F) : w (x : F) ≤ Real.exp (modularCard.varLocalHeight x) := by
  unfold modularCard.varLocalHeight
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact (houseBound_20 w _).trans (le_max_right _ _)
/-- 逐步推得varLocalHeight的上界。 -/
theorem aBound_5 (x : 𝓞 F) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp A) : modularCard.varLocalHeight x ≤ A := by
  unfold modularCard.varLocalHeight
  have hh := houseLeB_3 (x : F) (Real.exp_pos A).le h
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp A) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (Real.one_le_exp hA) hh)
    _ = A := Real.log_exp A
/-- 由Real.log_nonneg推出varLocalHeight非负。 -/
theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ modularCard.varLocalHeight x :=
  Real.log_nonneg (le_max_left _ _)
/-- 化简后证明和式的上界。 -/
theorem addBound_111 (w : InfinitePlace F) (x y : F) : w (x + y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_add]
  exact norm_add_le _ _
/-- 化简后证明差的上界。 -/
theorem subLeAdd_12 (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _
/-- 改写后证明两项恒等式。 -/
theorem padicNormEq (w : InfinitePlace F) (n : ℕ) : w (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
/-- 改写后证明w.embedding为零。 -/
theorem embeddingEqZero_3 {w : InfinitePlace F} (hw : w.IsReal) (x : F) :
    (w.embedding x).im = 0 := by
  have h := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hw)
  have hx : (ComplexEmbedding.conjugate w.embedding) x = w.embedding x := by rw [h]
  rw [ComplexEmbedding.conjugate_coe_eq] at hx
  exact Complex.conj_eq_iff_im.1 hx
/-- 清分母后证明该结论。 -/
theorem fieldSimpDivPos (w : InfinitePlace F) (α α' : F) {m : ℝ} (hm : 0 < m)
    (hmax : m ≤ max (w α) (w α')) {d j₁ j₂ : ℕ} (hlt : j₁ < j₂) (h₁ : j₁ ≤ d)
    (hb₁ : w (α' + j₁ * α) < m / (2 * d + 2)) (hb₂ : w (α' + j₂ * α) < m / (2 * d + 2)) : False := by
  set q := m / (2 * (d : ℝ) + 2) with hq
  have hd2Impl : (0 : ℝ) < 2 * d + 2 := by positivity
  have hmqAux : m = (2 * d + 2) * q := by rw [hq]; field_simp
  have hq0Aux : 0 < q := div_pos hm hd2Impl
  have hdiff : (((j₂ - j₁ : ℕ) : ℝ)) * w α ≤ w (α' + j₂ * α) + w (α' + j₁ * α) := by
    have e : ((j₂ - j₁ : ℕ) : F) * α = (α' + j₂ * α) - (α' + j₁ * α) := by
      rw [Nat.cast_sub hlt.le]; ring
    calc (((j₂ - j₁ : ℕ) : ℝ)) * w α = w (((j₂ - j₁ : ℕ) : F) * α) := by
          rw [map_mul, padicNormEq]
      _ = w ((α' + j₂ * α) - (α' + j₁ * α)) := by rw [e]
      _ ≤ _ := subLeAdd_12 w _ _
  have honeA : (1 : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.sub_ne_zero_of_lt hlt)
  have hα0 : 0 ≤ w α := apply_nonneg w α
  have hαq : w α < 2 * q := by nlinarith
  have hByEq_128 : m ≤ w α' := by
    rcases le_total (w α) (w α') with h | h
    · rwa [max_eq_right h] at hmax
    · rw [max_eq_left h] at hmax
      nlinarith
  have htriAux : w α' ≤ w (α' + j₁ * α) + j₁ * w α := by
    have e : α' = (α' + j₁ * α) - (j₁ : F) * α := by ring
    calc w α' = w ((α' + j₁ * α) - (j₁ : F) * α) := by rw [← e]
      _ ≤ w (α' + j₁ * α) + w ((j₁ : F) * α) := subLeAdd_12 w _ _
      _ = w (α' + j₁ * α) + j₁ * w α := by rw [map_mul, padicNormEq]
  have hj : (j₁ : ℝ) * w α ≤ d * (2 * q) := by
    have : (j₁ : ℝ) ≤ d := by exact_mod_cast h₁
    nlinarith
  nlinarith
/-- 用反证法证明所需的jjImpl存在。 -/
theorem logBd8 (d : ℕ) (hd : Module.finrank ℚ F = d) (α α' : F)
    (hpos : ∀ w : InfinitePlace F, 0 < max (w α) (w α')) :
    ∃ jjImpl : ℕ, jjImpl ≤ d ∧ ∀ w : InfinitePlace F, max (w α) (w α') / (2 * d + 2) ≤ w (α' + jjImpl * α) := by
  classical
  set B : InfinitePlace F → Finset ℕ := fun w => (Finset.range (d + 1)).filter
    (fun j => w (α' + j * α) < max (w α) (w α') / (2 * d + 2)) with hB
  have hB1 : ∀ w, (B w).card ≤ 1 := fun w => Finset.card_le_one.2 (fun j₁ hj₁ j₂ hj₂ => by
    simp only [hB, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    rcases lt_trichotomy j₁ j₂ with h | h | h
    · exact (fieldSimpDivPos w α α' (hpos w) le_rfl h (by omega) hj₁.2 hj₂.2).elim
    · exact h
    · exact (fieldSimpDivPos w α α' (hpos w) le_rfl h (by omega) hj₂.2 hj₁.2).elim)
  have hMultisetEqNatDegree : Fintype.card (InfinitePlace F) ≤ d := by
    have hS : ∑ w : InfinitePlace F, w.mult = d := by rw [← hd]; exact InfinitePlace.sum_mult_eq
    calc Fintype.card (InfinitePlace F) = ∑ _w : InfinitePlace F, 1 := by simp
      _ ≤ ∑ w : InfinitePlace F, w.mult := Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
      _ = d := hS
  have hU : (Finset.univ.biUnion B).card < (Finset.range (d + 1)).card := by
    calc (Finset.univ.biUnion B).card ≤ ∑ w, (B w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w : InfinitePlace F, 1 := Finset.sum_le_sum fun w _ => hB1 w
      _ = Fintype.card (InfinitePlace F) := by simp
      _ < (Finset.range (d + 1)).card := by rw [Finset.card_range]; omega
  obtain ⟨jjImpl, hJNeR, hjU⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  refine ⟨jjImpl, by simpa [Nat.lt_succ_iff] using hJNeR, fun w => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact hjU (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨hJNeR, hlt⟩⟩)
/-- 由多项式不等式推出乘积的上界。 -/
theorem mulBoundAux_156 (d : ℕ) (hd : Module.finrank ℚ F = d) (L : InfinitePlace F → ℝ) {h u : ℝ}
    (logHeightAux_13 : h ≤ u) (hsum : (d : ℝ) * h ≤ ∑ w, (w.mult : ℝ) * L w) (hle : ∀ w, L w ≤ u)
    (w : InfinitePlace F) : h - ((d : ℝ) - 1) * (u - h) ≤ L w := by
  classical
  have hS : ∑ w' : InfinitePlace F, (w'.mult : ℝ) = d := by
    rw [← hd]; exact_mod_cast InfinitePlace.sum_mult_eq
  have h1 : ∑ w', (w'.mult : ℝ) * L w' ≤ (w.mult : ℝ) * L w + ((d : ℝ) - w.mult) * u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h2 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * L w' ≤
        ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * u :=
      Finset.sum_le_sum fun w' _ => mul_le_mul_of_nonneg_left (hle w') (by positivity)
    have h3 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * u = ((d : ℝ) - w.mult) * u := by
      rw [← Finset.sum_mul, ← hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
      ring
    linarith
  have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
  have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have key : (w.mult : ℝ) * (h - ((d : ℝ) - 1) * (u - h)) ≤ (w.mult : ℝ) * L w := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hm1) hd0Aux) (sub_nonneg.2 logHeightAux_13)]
  exact le_of_mul_le_mul_left key (by linarith)
/-- 化简后证明infiniteNorm恒等式。 -/
theorem infiniteNormEqMax (w : InfinitePlace F) (x : Fin 2 → F) : infiniteNorm w x = max (w (x 0)) (w (x 1)) := by
  unfold infiniteNorm
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove 0)
      (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove 1)
/-- 逐点验证所需的μ存在。 -/
theorem uNeIdeal (d : ℕ) (hd : Module.finrank ℚ F = d) (ξ₁ ξ₂ : 𝓞 F) (hξ : ξ₁ ≠ 0) :
    ∃ (μ : F) (a a' c₀ c₁ : 𝓞 F) (N : ℕ), μ ≠ 0 ∧ (a : F) = μ * ξ₁ ∧ (a' : F) = μ * ξ₂ ∧
      c₀ * a + c₁ * a' = (N : 𝓞 F) ∧ 1 ≤ N ∧
      Real.log N ≤ (2 * d + 2) * (1 + Real.log |(discr F : ℝ)|) ∧
      0 ≤ affHt (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) ∧
      (∀ w : InfinitePlace F, max (w (a : F)) (w (a' : F)) ≤
        Real.exp (affHt (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) + (2 * d + 2) * (1 + Real.log |(discr F : ℝ)|))) ∧
      (d : ℝ) * affHt (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w (a' : F))) := by
  set X : Fin 2 → F := ![(ξ₁ : F), (ξ₂ : F)] with hAlgEqEval
  have hAdjoinSimpleEq : (ξ₁ : F) ≠ 0 := fun h => hξ (RingOfIntegers.ext (by simpa using h))
  have hX : X ≠ 0 := fun h => hAdjoinSimpleEq (by simpa [hAlgEqEval] using congrFun h 0)
  obtain ⟨μ, hμ, hint, hupAux, hfin⟩ := logDiscr_8 2 d F hd X hX
  have hC : ((kappa36 d : ℕ) : ℝ) = 2 * d + 2 := by simp [kappa36]
  rw [hC] at hupAux hfin
  set s0 := 1 + Real.log |(discr F : ℝ)| with hs0
  let a : 𝓞 F := ⟨μ * X 0, hint 0⟩
  let a' : 𝓞 F := ⟨μ * X 1, hint 1⟩
  have ha : (a : F) = μ * ξ₁ := rfl
  have ha' : (a' : F) = μ * ξ₂ := rfl
  have hSmulNeZeroDistinct : μ • X ≠ 0 := smul_ne_zero hμ hX
  have hY : (fun i => ((![a, a'] i : 𝓞 F) : F)) = μ • X := by
    funext i; fin_cases i <;> rfl
  have hY0Aux : (![a, a'] : Fin 2 → 𝓞 F) ≠ 0 := by
    intro h
    have h0 : a = 0 := by simpa using congrFun h 0
    have h1 : (a : F) = 0 := by rw [h0]; simp
    rw [ha] at h1
    exact mul_ne_zero hμ hAdjoinSimpleEq h1
  have hprodA := NumberField.absNorm_mul_finprod_finitePlace_eq_one hY0Aux
  have hmem : ((Ideal.absNorm (Ideal.span (Set.range ![a, a'])) : ℕ) : 𝓞 F) ∈
      Ideal.span (Set.range ![a, a']) := Ideal.absNorm_mem _
  set N := Ideal.absNorm (Ideal.span (Set.range ![a, a'])) with hXEq_2
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  set P := ∏ᶠ v : FinitePlace F, finiteNorm v (μ • X) with hPdef
  have hPeq : (∏ᶠ v : FinitePlace F, ⨆ i, v ((![a, a'] i : 𝓞 F) : F)) = P := by
    rw [hPdef]
    congr 1
    funext v
    unfold finiteNorm
    rw [← hY]
  rw [hPeq] at hprodA
  have hP0 : 0 ≤ P := finprod_nonneg fun v => SpanFinsetEqZeroLtOfLeOfLtTheory.finiteNormNonneg v _
  have inlInr : N ≠ 0 := by
    intro h
    rw [h] at hprodA
    simp at hprodA
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 inlInr
  have hInfinitePlace_18 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hExpEqLtOfLtOfLe : (N : ℝ) ≤ Real.exp ((2 * d + 2) * s0) := by
    have h1 : (N : ℝ) * Real.exp (-((2 * d + 2) * s0)) ≤ 1 := by
      rw [← hprodA]
      exact mul_le_mul_of_nonneg_left hfin (Nat.cast_nonneg _)
    calc (N : ℝ) = ((N : ℝ) * Real.exp (-((2 * d + 2) * s0))) * Real.exp ((2 * d + 2) * s0) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp ((2 * d + 2) * s0) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp ((2 * d + 2) * s0) := one_mul _
  have hLogBound_38 : Real.log N ≤ (2 * d + 2) * s0 := by
    rw [← Real.log_exp ((2 * d + 2) * s0)]
    exact Real.log_le_log (by linarith) hExpEqLtOfLtOfLe
  have hP1 : P ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hInfinitePlace_18 hP0]
  have hPosOfMulPosRightEq : 0 < P := lt_of_le_of_ne hP0 (fun h => by rw [← h] at hprodA; simp at hprodA)
  have hrel := (heightLogHeight_2.2.2.1 F 2 (μ • X) hSmulNeZeroDistinct).1
  have listHeightLog := (heightLogHeight_2.2.2.1 F 2 X hX).2
  have hgsm := heightLogHeight_2.1 F 2 X μ hμ
  have hDPos : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hLogEqAffineHeight : Real.log (relativeLogHeight (μ • X)) = d * affHt X := by
    rw [← hgsm]
    unfold affHt
    rw [hd]
    field_simp
  have hm : ∀ w : InfinitePlace F, infiniteNorm w (μ • X) = max (w (a : F)) (w (a' : F)) := fun w => by
    rw [infiniteNormEqMax]
    rfl
  have hmpos : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (a' : F)) := fun w => by
    rw [← hm]
    exact SpanFinsetEqZeroLtOfLeOfLtTheory.infiniteNormPos_2 w _ hSmulNeZeroDistinct
  have hRelativeLogHeightEqInfinitePlace : relativeLogHeight (μ • X) = (∏ w : InfinitePlace F, (max (w (a : F)) (w (a' : F))) ^ w.mult) * P := by
    unfold relativeLogHeight
    rw [hPdef]
    congr 1
    exact Finset.prod_congr rfl fun w _ => by rw [hm]
  refine ⟨μ, a, a', c 0, c 1, N, hμ, ha, ha', hc, hN1, hLogBound_38, listHeightLog, fun w => by rw [← hm]; exact hupAux w, ?_⟩
  have hInfinitePlaceEq_4 : 0 < ∏ w : InfinitePlace F, (max (w (a : F)) (w (a' : F))) ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (hmpos w) _
  have hsplit : Real.log (relativeLogHeight (μ • X)) =
      (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w (a' : F)))) + Real.log P := by
    rw [hRelativeLogHeightEqInfinitePlace, Real.log_mul hInfinitePlaceEq_4.ne' hPosOfMulPosRightEq.ne',
      Real.log_prod (fun w _ => (pow_pos (hmpos w) _).ne')]
    congr 1
    exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]
  have hLogLeS : Real.log P ≤ 0 := Real.log_nonpos hP0 hP1
  linarith
end IsRealIffConjugateCoeEqTheory
set_option maxHeartbeats 1000000 in
open IsRealIffConjugateCoeEqTheory in
/-- 规范化两个坐标并选择有界平移，使第二坐标非零；同时估计贝祖系数和范数。 -/
theorem haAffineHeight : NumFieldFinrankCond_64 := by
  intro d F _ _ hd ξ₁ ξ₂ hξ
  obtain ⟨μ, a, a', c₀, c₁, N, hμ, ha, ha', hc, hN1, hLogBound_38, listHeightLog, hupAux, hsum⟩ :=
    uNeIdeal d hd ξ₁ ξ₂ hξ
  set h := affHt (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) with isLocalAux
  set s0 := 1 + Real.log |(discr F : ℝ)| with hs0
  have hSubNeSubNeZero : 1 ≤ s0 := by
    have := Real.log_nonneg (SpanFinsetEqZeroLtOfLeOfLtTheory.discrBound (K := F))
    linarith
  have hd1Aux : (1 : ℝ) ≤ d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hS : logDiscr_4 F d = 16 * ((d : ℝ) + 1) ^ 2 * s0 := by
    simp only [logDiscr_4, kappa3]
    push_cast
    ring
  set C : ℝ := 2 * d + 2 with hCdef
  have hCPos : 0 < C := by positivity
  have hInfinitePlace_18 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hExpEqLtOfLtOfLe : (N : ℝ) ≤ Real.exp (C * s0) := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < N)]
    exact Real.exp_le_exp.2 hLogBound_38
  have hAdjoinSimpleEq : (ξ₁ : F) ≠ 0 := fun h => hξ (RingOfIntegers.ext (by simpa using h))
  have hMulNeZeroDistinct_8 : (a : F) ≠ 0 := by rw [ha]; exact mul_ne_zero hμ hAdjoinSimpleEq
  set M : InfinitePlace F → ℝ := fun w => max (w (a : F)) (w (a' : F)) with hMdefA
  have hMPos : ∀ w, 0 < M w := fun w => lt_of_lt_of_le (w.pos_iff.2 hMulNeZeroDistinct_8) (le_max_left _ _)
  have hMLtA : ∀ w : InfinitePlace F, w (a : F) ≤ M w := fun w => le_max_left _ _
  have hLeMaxRightEq_22 : ∀ w : InfinitePlace F, w (a' : F) ≤ M w := fun w => le_max_right _ _
  have hExpEqBy_12 : ∀ w, M w ≤ Real.exp (h + C * s0) := hupAux
  have hlowAux : ∀ w, h - ((d : ℝ) - 1) * (C * s0) ≤ Real.log (M w) := by
    intro w
    have hCs : 0 ≤ C * s0 := by positivity
    have key := mulBoundAux_156 d hd (fun w => Real.log (M w)) (u := h + C * s0) (by linarith) hsum
      (fun w => by
        rw [← Real.log_exp (h + C * s0)]
        exact Real.log_le_log (hMPos w) (hExpEqBy_12 w)) w
    have e : h + C * s0 - h = C * s0 := by ring
    rw [e] at key
    exact key
  have hExpEq_30 : ∀ w, Real.exp (h - ((d : ℝ) - 1) * (C * s0)) ≤ M w := fun w => by
    rw [← Real.exp_log (hMPos w)]
    exact Real.exp_le_exp.2 (hlowAux w)
  obtain ⟨jjImpl, hjj, hgood⟩ := logBd8 d hd (a : F) (a' : F) hMPos
  set cc : 𝓞 F := a' + (jjImpl : 𝓞 F) * a with antidiagonalTupleAux_7
  have hAddEq_109 : (cc : F) = a' + (jjImpl : F) * a := by rw [antidiagonalTupleAux_7]; push_cast; ring
  have hHgoodEq : ∀ w : InfinitePlace F, M w / C ≤ w (cc : F) := fun w => by rw [hAddEq_109]; exact hgood w
  have hLtOfLtOfLeEq_22 : ∀ w : InfinitePlace F, 0 < w (cc : F) := fun w => lt_of_lt_of_le (div_pos (hMPos w) hCPos) (hHgoodEq w)
  have hInfinitePlace_16 : (cc : F) ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact w.pos_iff.1 (hLtOfLtOfLeEq_22 w)
  have hcc0 : cc ≠ 0 := fun h => hInfinitePlace_16 (by rw [h]; simp)
  have hInfinitePlace_11 : (jjImpl : ℝ) ≤ d := by exact_mod_cast hjj
  have hAddEqBy_62 : ∀ w : InfinitePlace F, w (cc : F) ≤ ((d : ℝ) + 1) * M w := by
    intro w
    rw [hAddEq_109]
    calc w ((a' : F) + jjImpl * a) ≤ w (a' : F) + w ((jjImpl : F) * a) := addBound_111 w _ _
      _ = w (a' : F) + jjImpl * w (a : F) := by rw [map_mul, padicNormEq]
      _ ≤ M w + d * M w := by nlinarith [apply_nonneg w (a : F), hMLtA w, hLeMaxRightEq_22 w]
      _ = ((d : ℝ) + 1) * M w := by ring
  obtain ⟨s, t, hst⟩ : ∃ s t : 𝓞 F, s * a + t * cc = (N : 𝓞 F) :=
    ⟨c₀ - c₁ * jjImpl, c₁, by rw [← hc, antidiagonalTupleAux_7]; ring⟩
  have hMonoEq_20 : (s : F) * a + t * cc = N := by
    have := congrArg (fun x : 𝓞 F => (x : F)) hst
    push_cast at this
    exact this
  obtain ⟨β, hTrueEq, hβ⟩ := minpolyNatDegree d F hd (fun w => w.embedding ((s : F) / cc))
    (fun w hw => embeddingEqZero_3 hw _)
  have hK : ((kappa32 d : ℕ) : ℝ) = 2 * d * (d + 1) := by simp [kappa32]
  rw [hK] at hβ
  set K : ℝ := 2 * d * (d + 1) with hLog4
  obtain ⟨β', hβ'⟩ : ∃ β' : 𝓞 F, (β' : F) = β := ⟨⟨β, hTrueEq⟩, rfl⟩
  have hred : ∀ w : InfinitePlace F, w ((s : F) / cc - β) ≤ Real.exp (K * s0) := by
    intro w
    rw [← InfinitePlace.norm_embedding_eq, map_sub]
    exact hβ w
  obtain ⟨g, constantH⟩ : ∃ g : 𝓞 F, (g : F) = ((s : F) + t * jjImpl) * ξ₁ + t * ξ₂ :=
    ⟨(s + t * jjImpl) * ξ₁ + t * ξ₂, by push_cast; ring⟩
  have hμg : μ * (g : F) = N := by
    rw [constantH]
    rw [hAddEq_109, ha, ha'] at hMonoEq_20
    linear_combination hMonoEq_20
  have hHouse_5 : ((s - β' * cc : 𝓞 F) : F) = ((s : F) / cc - β) * cc := by
    rw [show ((s - β' * cc : 𝓞 F) : F) = (s : F) - (β' : F) * cc from rfl, hβ', sub_mul,
      div_mul_cancel₀ _ hInfinitePlace_16]
  have htF : (t : F) = N / cc - (s : F) / cc * a := by
    field_simp
    linear_combination hMonoEq_20
  have hAddEqMul_6 : ((t + β' * a : 𝓞 F) : F) = N / cc - ((s : F) / cc - β) * a := by
    rw [show ((t + β' * a : 𝓞 F) : F) = (t : F) + (β' : F) * a from rfl, hβ', htF]
    ring
  have hExpEqAddOneLeExp_6 : ((d : ℝ) + 1) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  have hLogDiscrEqHCdef_4 : C * s0 ≤ logDiscr_4 F d := by rw [hS, hCdef]; nlinarith
  have hLogDiscrEqHCdef_3 : C * s0 + d ≤ logDiscr_4 F d := by rw [hS, hCdef]; nlinarith
  have hLogDiscrEqHCdef : K * s0 + d + C * s0 ≤ logDiscr_4 F d := by rw [hS, hCdef, hLog4]; nlinarith
  have hLogDiscrEqHCdef_2 : (K + C) * s0 + (2 * d + 2) ≤ logDiscr_4 F d := by rw [hS, hCdef, hLog4]; nlinarith
  have hLogDiscrEqHCdef_5 : (d : ℝ) * (C * s0) ≤ logDiscr_4 F d := by rw [hS, hCdef]; nlinarith
  have hS0 : 0 ≤ logDiscr_4 F d := le_trans (by positivity) hLogDiscrEqHCdef_4
  have hA : 0 ≤ h + logDiscr_4 F d := by linarith
  have hExpEqBy_30 : ∀ w : InfinitePlace F, w (cc : F) ≤ Real.exp (h + C * s0 + d) := by
    intro w
    calc w (cc : F) ≤ ((d : ℝ) + 1) * M w := hAddEqBy_62 w
      _ ≤ Real.exp d * Real.exp (h + C * s0) :=
          mul_le_mul hExpEqAddOneLeExp_6 (hExpEqBy_12 w) (hMPos w).le (Real.exp_pos _).le
      _ = Real.exp (h + C * s0 + d) := by rw [← Real.exp_add]; ring_nf
  have hbig : ∀ x ∈ [a, cc, s - β' * cc, t + β' * a], modularCard.varLocalHeight x ≤ h + logDiscr_4 F d := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine aBound_5 _ hA fun w => ?_
      exact (hMLtA w).trans ((hExpEqBy_12 w).trans (Real.exp_le_exp.2 (by linarith)))
    · refine aBound_5 _ hA fun w => ?_
      exact (hExpEqBy_30 w).trans (Real.exp_le_exp.2 (by linarith))
    · refine aBound_5 _ hA fun w => ?_
      rw [hHouse_5, map_mul]
      calc w ((s : F) / cc - β) * w (cc : F) ≤ Real.exp (K * s0) * Real.exp (h + C * s0 + d) :=
            mul_le_mul (hred w) (hExpEqBy_30 w) (apply_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (h + (K * s0 + d + C * s0)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (h + logDiscr_4 F d) := Real.exp_le_exp.2 (by linarith)
    · refine aBound_5 _ hA fun w => ?_
      rw [hAddEqMul_6]
      set E := Real.exp (h + (K + C) * s0 + (2 * d + 1)) with hE
      have hT2Impl : w (((s : F) / cc - β) * a) ≤ E := by
        rw [map_mul]
        calc w ((s : F) / cc - β) * w (a : F) ≤ Real.exp (K * s0) * Real.exp (h + C * s0) :=
              mul_le_mul (hred w) ((hMLtA w).trans (hExpEqBy_12 w)) (apply_nonneg _ _) (Real.exp_pos _).le
          _ = Real.exp (h + (K + C) * s0) := by rw [← Real.exp_add]; ring_nf
          _ ≤ E := Real.exp_le_exp.2 (by linarith)
      have cofNorm : w ((N : F) / cc) ≤ E := by
        rw [map_div₀, padicNormEq, div_le_iff₀ (hLtOfLtOfLeEq_22 w)]
        have hcomapA : C ≤ Real.exp (2 * d + 1) := by
          have := Real.add_one_le_exp (2 * (d : ℝ) + 1)
          rw [hCdef]; linarith
        have h1 : C * N ≤ E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) :=
          calc C * N ≤ Real.exp (2 * d + 1) * Real.exp (C * s0) :=
                mul_le_mul hcomapA hExpEqLtOfLtOfLe (by linarith) (Real.exp_pos _).le
            _ = Real.exp (2 * d + 1 + C * s0) := by rw [← Real.exp_add]
            _ ≤ Real.exp ((h + (K + C) * s0 + (2 * d + 1)) + (h - ((d : ℝ) - 1) * (C * s0))) :=
                Real.exp_le_exp.2 (by rw [hLog4, hCdef]; nlinarith)
            _ = E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) := by rw [hE, ← Real.exp_add]
        have h2 : E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) ≤ E * (C * w (cc : F)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have := hHgoodEq w
          rw [div_le_iff₀ hCPos] at this
          linarith [hExpEq_30 w]
        have h3 : C * N ≤ C * (E * w (cc : F)) := by linarith [h1.trans h2]
        exact le_of_mul_le_mul_left h3 hCPos
      calc w ((N : F) / cc - ((s : F) / cc - β) * a) ≤ w ((N : F) / cc) + w (((s : F) / cc - β) * a) :=
            subLeAdd_12 w _ _
        _ ≤ E + E := add_le_add cofNorm hT2Impl
        _ ≤ Real.exp 1 * E := by nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos (h + (K + C) * s0 + (2 * d + 1))]
        _ = Real.exp (h + ((K + C) * s0 + (2 * d + 2))) := by rw [hE, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (h + logDiscr_4 F d) := Real.exp_le_exp.2 (by linarith)
  have hgleImpl : modularCard.varLocalHeight g ≤ max (modularCard.varLocalHeight ξ₁) (modularCard.varLocalHeight ξ₂) + logDiscr_4 F d := by
    set L := max (modularCard.varLocalHeight ξ₁) (modularCard.varLocalHeight ξ₂) with hL
    have hL0Aux : 0 ≤ L := le_trans (valueNonneg_7 ξ₁) (le_max_left _ _)
    refine aBound_5 _ (by linarith) fun w => ?_
    have finsuppWeight_36 : 0 < w μ := w.pos_iff.2 hμ
    have hMaxEqMaxLe_4 : max (w (ξ₁ : F)) (w (ξ₂ : F)) ≤ Real.exp L := max_le
      ((expBound_36 w ξ₁).trans (Real.exp_le_exp.2 (le_max_left _ _)))
      ((expBound_36 w ξ₂).trans (Real.exp_le_exp.2 (le_max_right _ _)))
    have hInlEq_3 : M w = w μ * max (w (ξ₁ : F)) (w (ξ₂ : F)) := by
      simp only [hMdefA, ha, ha', map_mul]
      exact (mul_max_of_nonneg _ _ finsuppWeight_36.le).symm
    have hEvalEqZero : w (g : F) * M w ≤ Real.exp (C * s0) * Real.exp L := by
      have e : w (g : F) * M w = N * max (w (ξ₁ : F)) (w (ξ₂ : F)) := by
        rw [hInlEq_3, ← mul_assoc, mul_comm (w (g : F)), ← map_mul, hμg, padicNormEq]
      rw [e]
      exact mul_le_mul hExpEqLtOfLtOfLe hMaxEqMaxLe_4 (le_trans (apply_nonneg _ _) (le_max_left _ _)) (Real.exp_pos _).le
    have lam80 : Real.exp (-(((d : ℝ) - 1) * (C * s0))) ≤ M w :=
      (Real.exp_le_exp.2 (by linarith)).trans (hExpEq_30 w)
    calc w (g : F) = w (g : F) * M w / M w := by field_simp [(hMPos w).ne']
      _ ≤ Real.exp (C * s0) * Real.exp L / Real.exp (-(((d : ℝ) - 1) * (C * s0))) :=
          div_le_div₀ (by positivity) hEvalEqZero (Real.exp_pos _) lam80
      _ = Real.exp (L + (d : ℝ) * (C * s0)) := by
          rw [← Real.exp_add, ← Real.exp_sub]; ring_nf
      _ ≤ Real.exp (L + logDiscr_4 F d) := Real.exp_le_exp.2 (by linarith)
  have hLogDiscrEqBy_7 : (d : ℝ) * h - logDiscr_4 F d ≤ Real.log |((Algebra.norm ℤ cc : ℤ) : ℝ)| := by
    have hInfinitePlaceEqNorm : ∏ w : InfinitePlace F, w (cc : F) ^ w.mult = |((Algebra.norm ℤ cc : ℤ) : ℝ)| := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
      push_cast
      rfl
    rw [← hInfinitePlaceEqNorm, Real.log_prod (fun w _ => (pow_pos (hLtOfLtOfLeEq_22 w) _).ne')]
    simp_rw [Real.log_pow]
    have hlc : ∀ w : InfinitePlace F, Real.log (M w) - Real.log C ≤ Real.log (w (cc : F)) := by
      intro w
      rw [← Real.log_div (hMPos w).ne' hCPos.ne']
      exact Real.log_le_log (div_pos (hMPos w) hCPos) (hHgoodEq w)
    have hVal2 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
      rw [← hd]; exact_mod_cast InfinitePlace.sum_mult_eq
    have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (M w) - Real.log C) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (cc : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hlc w) (by positivity)
    have h2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (M w) - Real.log C) =
        (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w)) - d * Real.log C := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hVal2]
    have hLogDistinct : Real.log C ≤ 2 * d + 1 := by
      have := Real.log_le_sub_one_of_pos hCPos
      rw [hCdef] at this ⊢; linarith
    have h3 : (d : ℝ) * Real.log C ≤ logDiscr_4 F d := by
      rw [hS]
      nlinarith [mul_le_mul_of_nonneg_left hLogDistinct (Nat.cast_nonneg d)]
    have hsum' : (d : ℝ) * h ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w) := hsum
    linarith
  refine ⟨a, cc, g, s - β' * cc, t + β' * a, (N : ℤ), jjImpl, hjj, by exact_mod_cast (by omega : N ≠ 0),
    ?_, ?_, ?_, ?_, hcc0, hbig, hgleImpl, hLogDiscrEqBy_7⟩
  · unfold intHt
    have : |((N : ℤ) : ℝ)| = N := by push_cast; exact abs_of_nonneg (Nat.cast_nonneg _)
    rw [this, max_eq_right hInfinitePlace_18]
    linarith
  · apply RingOfIntegers.ext
    have key : ((N : ℕ) : F) * (ξ₁ : F) = (g : F) * (a : F) := by
      rw [ha]
      linear_combination (-(ξ₁ : F)) * hμg
    exact_mod_cast key
  · apply RingOfIntegers.ext
    have key : ((N : ℕ) : F) * ((ξ₂ : F) + jjImpl * ξ₁) = (g : F) * cc := by
      rw [hAddEq_109, ha, ha']
      linear_combination (-((ξ₂ : F) + jjImpl * ξ₁)) * hμg
    exact_mod_cast key
  · rw [Int.cast_natCast, ← hst]
    ring
end Arithmetic.Roth.Subspace
end
end

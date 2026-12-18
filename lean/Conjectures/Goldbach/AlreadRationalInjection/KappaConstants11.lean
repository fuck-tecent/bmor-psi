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

/- P.M18315 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Arithmetic
/-- 改写后证明Algebra.norm的上界。 -/
theorem normHouse_2 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (w : InfinitePlace F) :
    |(Algebra.norm ℤ x : ℝ)| ≤ w (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) := by
  have h := norm_norm_le_norm_mul_house_pow (x : F) w.embedding
  rw [InfinitePlace.norm_embedding_eq, ← Rat.norm_cast_real, Real.norm_eq_abs,
    ← Algebra.coe_norm_int] at h
  simpa using h
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound_2 {F : Type} [Field F] [NumberField F] (x : F) (w : InfinitePlace F) :
    w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _
/-- 由线性关系推出该结论。 -/
theorem finrankPosMax : NumFieldFinrankCond_171 := by
  intro d F _ _ hd x
  have hd1Aux : 1 ≤ d := hd ▸ Module.finrank_pos
  set H := max 1 (house (x : F)) with hH
  have exp149 : 1 ≤ H := le_max_left _ _
  have hAevalEq_5 : house (x : F) ≤ H := le_max_right _ _
  have hH0 : 0 < H := lt_of_lt_of_le one_pos exp149
  have hlh : modularCard.varLocalHeight x = Real.log H := rfl
  have key : ∀ w : InfinitePlace F, |(Algebra.norm ℤ x : ℝ)| ≤ w (x : F) * H ^ (d - 1) := by
    intro w
    refine (normHouse_2 x w).trans ?_
    rw [hd]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (house_nonneg _) hAevalEq_5 _) (by positivity)
  refine ⟨?_, ?_⟩
  · obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hN : |(Algebra.norm ℤ x : ℝ)| ≤ H ^ d := by
      refine (key w).trans ?_
      have hw : w (x : F) ≤ H := (houseBound_2 _ w).trans hAevalEq_5
      calc w (x : F) * H ^ (d - 1) ≤ H * H ^ (d - 1) :=
            mul_le_mul_of_nonneg_right hw (by positivity)
        _ = H ^ d := by rw [← pow_succ']; congr 1; omega
    have hmax : max 1 |(Algebra.norm ℤ x : ℝ)| ≤ H ^ d := max_le (one_le_pow₀ exp149) hN
    unfold intHt
    rw [hlh, ← Real.log_pow]
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  · intro hx w
    have hN1 : (1 : ℝ) ≤ |(Algebra.norm ℤ x : ℝ)| := by
      have hNeA : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
      exact_mod_cast Int.one_le_abs hNeA
    have hw0 : 0 < w (x : F) := by
      rw [InfinitePlace.pos_iff]
      exact_mod_cast hx
    have h1 : 1 ≤ w (x : F) * H ^ (d - 1) := hN1.trans (key w)
    have diffExp : 0 ≤ Real.log (w (x : F)) + ((d - 1 : ℕ) : ℝ) * Real.log H := by
      rw [← Real.log_pow, ← Real.log_mul hw0.ne' (by positivity)]
      exact Real.log_nonneg h1
    rw [hlh]
    have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hd1Aux, Nat.cast_one]
    rw [hc] at diffExp
    linarith
end Arithmetic.Roth.Subspace
end
end

/- P.M32366 -/
/- 把有限处的整除关系写成素理想幂次条件，再控制辅助多项式的取值和次数。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Arithmetic
section primeAlgNumbers
variable {F : Type} [Field F] [NumberField F]
/-- 用反证法证明asIdeal。 -/
theorem maximalIdealDvdIdeal (v : FinitePlace F) (x : 𝓞 F) (n : ℕ)
    (h : v (x : F) ≤ ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ n)⁻¹) :
    v.maximalIdeal.asIdeal ^ n ∣ Ideal.span {x} := by
  by_cases hx : x = 0
  · subst hx
    rw [Ideal.span_singleton_eq_bot.mpr rfl, ← Ideal.zero_eq_bot]
    exact dvd_zero _
  · have he := FinitePlace.apply_mul_absNorm_pow_eq_one v hx
    have hN : (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    set m := multiplicity v.maximalIdeal.asIdeal (Ideal.span {x}) with hm
    have hpos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ m := by positivity
    have hvAux : v (x : F) = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ m)⁻¹ := by
      field_simp
      linarith
    have hnm : n ≤ m := by
      by_contra hlt
      push Not at hlt
      have hlt' : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ n)⁻¹ <
          ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ m)⁻¹ :=
        inv_strictAnti₀ hpos (pow_lt_pow_right₀ hN hlt)
      linarith
    exact (pow_dvd_pow _ hnm).trans (pow_multiplicity_dvd _ _)
/-- 用外延性验证属于给定集合。 -/
theorem vMemS (v : FinitePlace F) (s : Finset (FinitePlace F)) (k : FinitePlace F → ℕ)
    (h : ∏ v' ∈ s, v'.maximalIdeal.asIdeal ^ k v' ≤ v.maximalIdeal.asIdeal) : v ∈ s := by
  obtain ⟨v', hv', hle⟩ := (Ideal.IsPrime.prod_le v.maximalIdeal.isPrime).mp h
  have hle' := Ideal.IsPrime.le_of_pow_le hle
  have heq : v'.maximalIdeal.asIdeal = v.maximalIdeal.asIdeal :=
    v'.maximalIdeal.isMaximal.eq_of_le v.maximalIdeal.isPrime.ne_top hle'
  have hvv : v' = v := (FinitePlace.maximalIdeal_inj v' v).mp (IsDedekindDomain.HeightOneSpectrum.ext heq)
  exact hvv ▸ hv'
/-- 改写后证明大小关系。 -/
theorem idealMemSpanSingletonLe (v : FinitePlace F) (z x W : 𝓞 F) (hz : z ∉ v.maximalIdeal.asIdeal)
    (h : z * x ∈ Ideal.span {W}) : v (x : F) ≤ v (W : F) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have hz1Aux : v (z : F) = 1 := by
    have h1 := (FinitePlace.norm_eq_one_iff_notMem F v.maximalIdeal z).mpr hz
    rwa [FinitePlace.norm_embedding_eq] at h1
  have hc1 : v (c : F) ≤ 1 := by
    have h1 := FinitePlace.norm_le_one F v.maximalIdeal c
    rwa [FinitePlace.norm_embedding_eq] at h1
  have hcx : ((z : F) * (x : F)) = (c : F) * (W : F) := by exact_mod_cast hc.symm
  have hvAux := congrArg v hcx
  rw [map_mul, map_mul, hz1Aux, one_mul] at hvAux
  rw [hvAux]
  exact mul_le_of_le_one_left (apply_nonneg v _) hc1
/-- 由整数约束推出Nonempty。 -/
theorem finitePlace_6 : Nonempty (FinitePlace F) := by
  have hd : Module.finrank ℤ (𝓞 F) ≠ 0 := by
    rw [RingOfIntegers.rank]
    exact Module.finrank_pos.ne'
  have h2 : ¬ IsUnit (2 : 𝓞 F) := by
    intro hu
    have h := hu.map (Algebra.norm ℤ (S := 𝓞 F))
    have e : Algebra.norm ℤ (2 : 𝓞 F) = 2 ^ Module.finrank ℤ (𝓞 F) := by
      simpa using Algebra.norm_algebraMap (S := 𝓞 F) (2 : ℤ)
    rw [e, isUnit_pow_iff hd, Int.isUnit_iff] at h
    omega
  have hNeA : Ideal.span {(2 : 𝓞 F)} ≠ ⊤ := fun h => h2 (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hNeA
  have hbot : P ≠ ⊥ := by
    intro hb
    have hMulLtN : (2 : 𝓞 F) ∈ P := hle (Ideal.mem_span_singleton_self _)
    rw [hb, Ideal.mem_bot] at hMulLtN
    exact two_ne_zero hMulLtN
  exact ⟨FinitePlace.mk ⟨P, hP.isPrime, hbot⟩⟩
/-- 逐步推得幂的上界。 -/
theorem powLeMul_10 (x : 𝓞 F) (n : ℕ) : modularCard.varLocalHeight (x ^ n) ≤ n * modularCard.varLocalHeight x := by
  unfold modularCard.varLocalHeight
  have h0 : 0 ≤ house (x : F) := house_nonneg _
  have hle : max 1 (house (x : F) ^ n) ≤ (max 1 (house (x : F))) ^ n :=
    max_le (one_le_pow₀ (le_max_left _ _)) (pow_le_pow_left₀ h0 (le_max_right _ _) n)
  calc Real.log (max 1 (house ((x ^ n : 𝓞 F) : F))) = Real.log (max 1 (house (x : F) ^ n)) := by
        push_cast; rw [house_pow]
    _ ≤ Real.log ((max 1 (house (x : F))) ^ n) := Real.log_le_log (by positivity) hle
    _ = n * Real.log (max 1 (house (x : F))) := Real.log_pow _ _
/-- 由Real.log_nonneg推出varLocalHeight非负。 -/
theorem valueNonneg_91 (x : 𝓞 F) : 0 ≤ modularCard.varLocalHeight x := Real.log_nonneg (le_max_left _ _)
/-- 由Real.log_le_log推出varLocalHeight的上界。 -/
theorem logBound_109 (x : 𝓞 F) (R : ℝ) (h1 : 1 ≤ R) (h : ∀ φ : F →+* ℂ, ‖φ (x : F)‖ ≤ R) :
    modularCard.varLocalHeight x ≤ Real.log R :=
  Real.log_le_log (by positivity) (max_le h1 ((canonicalEmbedding.norm_le_iff (x : F) R).mpr h))
end primeAlgNumbers
/-- 由多项式不等式推出乘积恒等式。 -/
theorem mulEqMax (l n s : ℕ) :
    ((l * (n - 1) - s : ℕ) : ℝ) = max 0 ((l : ℝ) * ((n : ℝ) - 1) - s) := by
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e1 : l * (0 - 1) - s = 0 := by simp
    rw [e1]
    simp only [Nat.cast_zero]
    rw [max_eq_left (by nlinarith)]
  · have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
    rcases le_or_gt s (l * (n - 1)) with hslAux | hslAux
    · have hsl' : (s : ℝ) ≤ (l : ℝ) * ((n : ℝ) - 1) := by rw [← h1]; exact_mod_cast hslAux
      rw [Nat.cast_sub hslAux, Nat.cast_mul, h1, max_eq_right (by linarith)]
    · have hsl' : (l : ℝ) * ((n : ℝ) - 1) < s := by rw [← h1]; exact_mod_cast hslAux
      rw [Nat.sub_eq_zero_of_le hslAux.le, Nat.cast_zero, max_eq_left (by linarith)]
/-- 整理多项式得arithmeticRoth_7的上界。 -/
theorem sumLeSumIsLeLe (N q t : ℕ) (g : InrCarrier_2 N q (kappa5 N t)) : arithmeticRoth_7 N q t g ≤ kappa15 N q t := by
  have h1 : ∑ i, (g.2 i : ℕ) ≤ N * kappa5 N t := by
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, kappa5 N t := Finset.sum_le_sum fun i _ => Fin.is_le (g.2 i)
      _ = N * kappa5 N t := by simp
  unfold arithmeticRoth_7 kappa15
  calc kappa9 N q t * (∑ i, (g.2 i : ℕ) - 1) - kappa8 N q ≤ kappa9 N q t * (∑ i, (g.2 i : ℕ) - 1) := Nat.sub_le _ _
    _ ≤ kappa9 N q t * (N * kappa5 N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) h1)
    _ = kappa9 N q t * N * kappa5 N t := by ring
/-- 化简后证明基数恒等式。 -/
theorem cardEq_42 (N q t : ℕ) : Fintype.card (InrCarrier_2 N q (kappa5 N t)) = kappa20 N q t := by
  simp [InrCarrier_2, kappa20, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
/-- 由整数约束推出kappa4的上界。 -/
theorem mulPosUnfoldLe {N t : ℕ} (hN : 1 ≤ N) : 2 ≤ kappa4 N t := by
  have h1 : 1 ≤ N * (N + 1) * (t + 1) := Nat.mul_pos (Nat.mul_pos hN (by omega)) (by omega)
  unfold kappa4
  calc 2 ≤ 24 * 1 := by norm_num
    _ ≤ 24 * (N * (N + 1) * (t + 1)) := Nat.mul_le_mul_left _ h1
    _ = 24 * N * (N + 1) * (t + 1) := by ring
section Types
variable {F : Type} [Field F] [NumberField F]
/-- 逐点定义ltSuccOfLe。 -/
def ltSuccOfLe (N q t : ℕ) (hN : 1 ≤ N) (submoduleZMod_2 : FinitePlace F → Fin q) (a : FinitePlace F → Fin N → ℕ)
    (v : FinitePlace F) : InrCarrier_2 N q (kappa5 N t) :=
  (submoduleZMod_2 v, fun i => ⟨univSup_8 (kappa4 N t) (a v) i,
    Nat.lt_succ_of_le ((oneBoundSumLeSum N (kappa4 N t) (a v) (mulPosUnfoldLe hN)).1 i)⟩)
/-- 以乘积定义idealAux_26。 -/
def idealAux_26 (N q t : ℕ) (hN : 1 ≤ N) (T : Finset (FinitePlace F)) (submoduleZMod_2 : FinitePlace F → Fin q)
    (a : FinitePlace F → Fin N → ℕ) (g : InrCarrier_2 N q (kappa5 N t)) : Ideal (𝓞 F) :=
  ∏ v ∈ T.filter (fun v => ltSuccOfLe N q t hN submoduleZMod_2 a v = g), v.maximalIdeal.asIdeal ^ univSup_6 (kappa4 N t) (a v)
end Types
/-- 由多项式不等式推出乘积的上界。 -/
theorem addBound_213 (N q d t : ℕ) (hN : 2 ≤ N) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    6 * N * (d + 2) * kappa15 N q t + 1 ≤ kappa21 N q d t ∧ 3 + 6 * N * kappa5 N t * d ≤ kappa21 N q d t := by
  have hr : 1 ≤ kappa5 N t := by
    unfold kappa5
    have := mulPosUnfoldLe (N := N) (t := t) (by omega)
    nlinarith
  have hl : 1 ≤ kappa9 N q t := by
    show 0 < _
    unfold kappa9
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by unfold kappa8; omega)) (by omega)
  have h4 : 4 ≤ kappa20 N q t := by
    unfold kappa20
    have : 4 ≤ (kappa5 N t + 1) ^ N := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
        _ ≤ (kappa5 N t + 1) ^ N := Nat.pow_le_pow_left (by omega) N
    nlinarith
  have hgs : kappa15 N q t = kappa9 N q t * N * kappa5 N t := rfl
  have hw : kappa15 N q t * kappa20 N q t * (8 * d * N + 8) + 4 * N + 4 ≤ kappa21 N q d t := by
    unfold kappa21; omega
  constructor
  · have : 6 * N * (d + 2) * kappa15 N q t ≤ kappa15 N q t * kappa20 N q t * (8 * d * N + 8) := by
      have h1 : 6 * N * (d + 2) ≤ 4 * (8 * d * N + 8) := by nlinarith
      calc 6 * N * (d + 2) * kappa15 N q t ≤ 4 * (8 * d * N + 8) * kappa15 N q t := Nat.mul_le_mul_right _ h1
        _ ≤ kappa20 N q t * (8 * d * N + 8) * kappa15 N q t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)
        _ = kappa15 N q t * kappa20 N q t * (8 * d * N + 8) := by ring
    omega
  · have hA : 6 * N * kappa5 N t * d ≤ N * kappa5 N t * (8 * d * N) := by
      have h0 : 6 * (N * kappa5 N t * d) ≤ (8 * N) * (N * kappa5 N t * d) := Nat.mul_le_mul_right _ (by omega)
      calc 6 * N * kappa5 N t * d = 6 * (N * kappa5 N t * d) := by ring
        _ ≤ (8 * N) * (N * kappa5 N t * d) := h0
        _ = N * kappa5 N t * (8 * d * N) := by ring
    have hB : 1 ≤ N * kappa5 N t := Nat.mul_pos (by omega) hr
    have hln : 1 ≤ kappa9 N q t * kappa20 N q t := Nat.mul_pos hl (by omega)
    have : 3 + 6 * N * kappa5 N t * d ≤ kappa15 N q t * kappa20 N q t * (8 * d * N + 8) := by
      calc 3 + 6 * N * kappa5 N t * d ≤ N * kappa5 N t * (8 * d * N) + N * kappa5 N t * 8 := by omega
        _ = N * kappa5 N t * (8 * d * N + 8) := by ring
        _ ≤ (kappa9 N q t * kappa20 N q t) * (N * kappa5 N t * (8 * d * N + 8)) := Nat.le_mul_of_pos_left _ hln
        _ = kappa15 N q t * kappa20 N q t * (8 * d * N + 8) := by rw [hgs]; ring
    omega
end Arithmetic.Roth.Subspace
end
end

/- P.M54177 -/
/- 在每个无穷位估计矩阵与伴随矩阵，用行列式界把共轭绝对值转化为高度界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Arithmetic
/-- 由多项式不等式推出指数的上界。 -/
private theorem expBd15 {a b : ℝ} (h : b ≤ a) : Real.exp a + Real.exp b ≤ Real.exp (a + 1) := by
  have h1 : Real.exp b ≤ Real.exp a := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith [Real.exp_pos a]
/-- 由多项式不等式推出指数的上界。 -/
private theorem expBound_77 {a b : ℝ} (h : b ≤ a - 1) :
    Real.exp (a - 1) ≤ Real.exp a - Real.exp b := by
  have h1 : Real.exp b ≤ Real.exp (a - 1) := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : Real.exp a = Real.exp (a - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos (a - 1)]
section primeAlgNumbers
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明varLocalHeight的上界。 -/
private theorem logBound_74 {x : 𝓞 F} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp R) : modularCard.varLocalHeight x ≤ R := by
  have hh : house (x : F) ≤ Real.exp R := by
    show ‖canonicalEmbedding F (x : F)‖ ≤ Real.exp R
    rw [canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    exact h _
  show Real.log (max 1 (house (x : F))) ≤ R
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact max_le (Real.one_le_exp hR) hh
/-- 化简后证明乘积恒等式。 -/
private theorem mulEq_223 (v : InfinitePlace F) (a b : 𝓞 F) :
    v ((a * b : 𝓞 F) : F) = v (a : F) * v (b : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]
/-- 由线性关系推出差的上界。 -/
private theorem subLeAdd_7 (v : InfinitePlace F) (a b : F) : v a - v b ≤ v (a + b) := by
  have h : v (a + b + -b) ≤ v (a + b) + v (-b) := v.1.add_le _ _
  have hn : v (-b) = v b := v.1.map_neg b
  rw [add_neg_cancel_right, hn] at h
  linarith
/- 下文用已证明的 houseLeMaxHouse 同时控制各个矩阵的系数。 -/
/-- 改写后证明M.det的上界。 -/
private theorem detLeFactorial_2 {N : ℕ} (w : InfinitePlace F) (M : Matrix (Fin N) (Fin N) (𝓞 F)) {H : ℝ}
    (hM : ∀ i j, w (M i j : F) ≤ H) : w (M.det : F) ≤ (N.factorial : ℝ) * H ^ N := by
  have h := Matrix.det_le (abv := w.1) (A := (algebraMap (𝓞 F) F).mapMatrix M) (x := H)
    (fun i j => hM i j)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at h
  exact h
/-- 改写后证明M.adjugate的上界。 -/
private theorem adjugateLeFactorial {N : ℕ} (w : InfinitePlace F) (M : Matrix (Fin N) (Fin N) (𝓞 F)) {H : ℝ}
    (hH : 1 ≤ H) (hM : ∀ i j, w (M i j : F) ≤ H) (i j : Fin N) :
    w (M.adjugate i j : F) ≤ (N.factorial : ℝ) * H ^ N := by
  rw [Matrix.adjugate_apply]
  refine detLeFactorial_2 w _ (fun k l => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using hH
    · simpa using (zero_le_one.trans hH)
  · exact hM k l
/-- 逐步推得arithmeticRoth_3的上界。 -/
private theorem expBound_82 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) (i : Fin N)
    (v : InfinitePlace F) (x : Fin N → 𝓞 F) {H R : ℝ} (hH : 0 ≤ H) (hB : ∀ j, v (B f i j : F) ≤ H)
    (hx : ∀ j, v (x j : F) ≤ Real.exp R) :
    v (arithmeticRoth_3 B f i fun j => (x j : F)) ≤ N * H * Real.exp R := by
  unfold arithmeticRoth_3
  calc v (∑ j : Fin N, ((B f i j : 𝓞 F) : F) * (x j : F))
      ≤ ∑ j : Fin N, v (((B f i j : 𝓞 F) : F) * (x j : F)) := v.1.sum_le _ _
    _ ≤ ∑ _j : Fin N, H * Real.exp R := Finset.sum_le_sum fun j _ => by
        rw [map_mul]
        exact mul_le_mul (hB j) (hx j) (apply_nonneg _ _) hH
    _ = N * H * Real.exp R := by simp [mul_assoc]
/-- 由多项式不等式推出对数的上界。 -/
private theorem expBound_80 {d N : ℕ} (hd : Module.finrank ℚ F = d) (w : InfinitePlace F)
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) (hM : M.det ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (infinitePlaceAux_45 : ∀ (v : InfinitePlace F) i j, v (M i j : F) ≤ H) (x : Fin N → 𝓞 F) {R : ℝ}
    (hx : ∀ i, w ((∑ k, M i k * x k : 𝓞 F) : F) ≤ Real.exp R) (j : Fin N) :
    w (x j : F) ≤
      Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log ((N.factorial : ℝ) * H ^ N)) := by
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * H ^ N := ⟨_, rfl⟩
  rw [← hPdef]
  have hd1Aux : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1Aux
  have hN : 0 < N := Fin.pos j
  have real33 : (0 : ℝ) < N := by exact_mod_cast hN
  have hP1 : 1 ≤ P := hPdef ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ hH)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have hdetAux : ∀ v : InfinitePlace F, v (M.det : F) ≤ Real.exp (Real.log P) := fun v => by
    rw [Real.exp_log hP0, hPdef]
    exact detLeFactorial_2 v M (infinitePlaceAux_45 v)
  have hlh : modularCard.varLocalHeight M.det ≤ Real.log P := logBound_74 (Real.log_nonneg hP1) hdetAux
  have hlowAux := (finrankPosMax d F hd M.det).2 hM w
  have hdet0 : 0 < w (M.det : F) := by
    rw [InfinitePlace.pos_iff]
    exact_mod_cast hM
  have hExpEqBy_32 : Real.exp (-((d : ℝ) * Real.log P)) ≤ w (M.det : F) := by
    rw [← Real.exp_log hdet0, Real.exp_le_exp]
    have h1 : ((d : ℝ) - 1) * modularCard.varLocalHeight M.det ≤ ((d : ℝ) - 1) * Real.log P :=
      mul_le_mul_of_nonneg_left hlh (by linarith)
    nlinarith [Real.log_nonneg hP1]
  have hidAux : M.det * x j = ∑ i, M.adjugate j i * ∑ k, M i k * x k := by
    have h : M.adjugate.mulVec (M.mulVec x) = M.det • x := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    exact h2.symm
  have hupAux : w (M.det : F) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) := by
    rw [← mulEq_223, hidAux]
    calc w ((∑ i, M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)
        = w (∑ i, ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)) := by
          simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]
      _ ≤ ∑ i, w ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F) := w.1.sum_le _ _
      _ ≤ ∑ _i : Fin N, P * Real.exp R := Finset.sum_le_sum fun i _ => by
          rw [mulEq_223, hPdef]
          exact mul_le_mul (adjugateLeFactorial w M hH (infinitePlaceAux_45 w) j i) (hx i) (apply_nonneg _ _)
            (by rw [← hPdef]; exact hP0.le)
      _ = (N : ℝ) * (P * Real.exp R) := by simp
  have h1 : Real.exp (-((d : ℝ) * Real.log P)) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) :=
    (mul_le_mul_of_nonneg_right hExpEqBy_32 (apply_nonneg _ _)).trans hupAux
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
  calc w (x j : F) ≤ Real.exp ((d : ℝ) * Real.log P) * ((N : ℝ) * (P * Real.exp R)) := h1
    _ = Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log P) := by
      rw [show ((d : ℝ) + 1) * Real.log P = (d : ℝ) * Real.log P + Real.log P by ring]
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hP0, Real.exp_log real33]
      ring
/-- 化简后证明幂恒等式。 -/
private theorem powEq_173 (v : InfinitePlace F) (S θ : 𝓞 F) (k : ℕ) :
    v ((S ^ k * θ : 𝓞 F) : F) = v (S : F) ^ k * v (θ : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow]
/-- 化简后证明和式恒等式。 -/
private theorem sumEq_188 {d : ℕ} (s : Fin d → 𝓞 F) : ((∑ ρ, s ρ : 𝓞 F) : F) = ∑ ρ, (s ρ : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]
end primeAlgNumbers
set_option maxHeartbeats 1000000 in
/-- 分情形证明kappa25。 -/
theorem finrankPosHNpos (hC : NumFieldFinrankCond_185) : NumFieldFinrankCond_125 kappa25 := by
  intro N q d t u hN F _ _ hd B hB infinitePlaceAux_42 y _hy c J hc1 hc2Aux hL hJA
  classical
  have hd1Aux : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1Aux
  have real33 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have exp149 : 1 ≤ maxHouse B := le_max_left _ _
  have hH0 : 0 < maxHouse B := lt_of_lt_of_le one_pos exp149
  have hdisc : 1 ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hLogEqLogNonneg_3 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hdisc
  have log157 : 0 ≤ Real.log (maxHouse B) := Real.log_nonneg exp149
  have permAux_12 : logDiscr_3 B = 1 + Real.log |(discr F : ℝ)| + Real.log (maxHouse B) := rfl
  have hh1Impl : 1 ≤ logDiscr_3 B := by linarith
  have toNatAux_17 : logDiscr_4 F d = 16 * ((d : ℝ) + 1) ^ 2 * (1 + Real.log |(discr F : ℝ)|) := by
    simp [logDiscr_4, kappa3]
  have sumAux : logDiscr_4 F d ≤ 16 * ((d : ℝ) + 1) ^ 2 * logDiscr_3 B := by
    rw [toNatAux_17]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hLogDiscrEq_3 : 0 ≤ logDiscr_4 F d := by rw [toNatAux_17]; positivity
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * maxHouse B ^ N := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hPdef ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ exp149)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have hLogDiscrEqLeMulOfOneLeRight_2 : (N : ℝ) ≤ N * logDiscr_3 B := le_mul_of_one_le_right hNpos.le hh1Impl
  have hLogDiscrEqLeMulOfOneLeRight : (d : ℝ) ≤ d * logDiscr_3 B := le_mul_of_one_le_right (by linarith) hh1Impl
  have filterEq : Real.log N ≤ N * logDiscr_3 B := by
    have := Real.log_le_sub_one_of_pos hNpos
    linarith
  have powerSeriesCoeff_14 : Real.log (maxHouse B) ≤ logDiscr_3 B := by linarith
  have pd : Real.log d ≤ d * logDiscr_3 B := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d)
    linarith
  have hLogLeS : Real.log P ≤ ((N : ℝ) ^ 2 + N) * logDiscr_3 B := by
    have hPle : P ≤ ((N : ℝ) * maxHouse B) ^ N := by
      rw [hPdef, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow N) (pow_nonneg hH0.le N)
    have h1 : Real.log P ≤ N * (Real.log N + Real.log (maxHouse B)) := by
      calc Real.log P ≤ Real.log (((N : ℝ) * maxHouse B) ^ N) := Real.log_le_log hP0 hPle
        _ = N * (Real.log N + Real.log (maxHouse B)) := by
          rw [Real.log_pow, Real.log_mul hNpos.ne' hH0.ne']
    have h2 : Real.log N + Real.log (maxHouse B) ≤ N * logDiscr_3 B + logDiscr_3 B := by linarith
    calc Real.log P ≤ N * (Real.log N + Real.log (maxHouse B)) := h1
      _ ≤ N * (N * logDiscr_3 B + logDiscr_3 B) := mul_le_mul_of_nonneg_left h2 hNpos.le
      _ = ((N : ℝ) ^ 2 + N) * logDiscr_3 B := by ring
  have hLogEqLogNonneg_15 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hLogEqLogNonneg_10 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hLogEqLogNonneg_19 : 0 ≤ Real.log d := Real.log_nonneg hdR
  obtain ⟨Y, hAlgebraMapEqAeval⟩ : ∃ Y : ℝ, Y = Real.log N + ((d : ℝ) + 1) * Real.log P := ⟨_, rfl⟩
  have hY0Aux : 0 ≤ Y := by rw [hAlgebraMapEqAeval]; positivity
  have pYA : Y ≤ (N + ((d : ℝ) + 1) * ((N : ℝ) ^ 2 + N)) * logDiscr_3 B := by
    have := mul_le_mul_of_nonneg_left hLogLeS (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
    rw [hAlgebraMapEqAeval]
    linarith
  obtain ⟨Z, space38⟩ : ∃ Z : ℝ, Z = (kappa24 N d : ℝ) * logDiscr_3 B := ⟨_, rfl⟩
  have hsum : logDiscr_4 F d + Y + Real.log N + Real.log (maxHouse B) + Real.log d + 2 ≤ Z := by
    have hW : (kappa24 N d : ℝ) = 16 * ((d : ℝ) + 1) ^ 2 + ((d : ℝ) + 1) * N ^ 2 + ((d : ℝ) + 1) * N +
        2 * N + d + 3 := by simp [kappa24]
    rw [space38, hW]
    linarith
  have hZ2 : 2 ≤ Z := by linarith
  set e : ℝ := (kappa13 N q d t : ℝ) with he
  have he1 : 1 ≤ e := by
    have : 1 ≤ kappa13 N q d t := by
      unfold kappa13
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _))
    rw [he]
    exact_mod_cast this
  have iooCarrier_6 : 8 * ((N : ℝ) + 1) * (e + 1) * Z ≤ J := by
    have hc : (kappa25 N q d t u : ℝ) = 8 * ((N : ℝ) + 1) * (e + 1) * (kappa24 N d : ℝ) := by
      simp [kappa25, he]
    rw [hc] at hJA
    rw [space38]
    linarith
  have hMulEqMulNonneg_28 : 0 ≤ (N : ℝ) * e * Z := mul_nonneg (mul_nonneg hNpos.le (by linarith)) (by linarith)
  have hMulEqMulNonneg_6 : 0 ≤ e * Z := mul_nonneg (by linarith) (by linarith)
  have hNZ : 0 ≤ (N : ℝ) * Z := mul_nonneg hNpos.le (by linarith)
  have hMulEq_76 : 8 * (N : ℝ) * Z ≤ J := by linarith
  have hMulEq_99 : 2 * e * Z ≤ J := by linarith
  have hCoeEqAlgebraMap : Z ≤ J := by linarith
  have hJ0Aux : 0 ≤ J := by linarith
  have hδ : Z ≤ 1 / (2 * e) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    linarith
  have hValueNonneg : 0 ≤ 1 / (2 * e) := div_nonneg zero_le_one (by linarith)
  have hMulEqBy_40 : Y ≤ 1 / (8 * (N : ℝ)) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right (show Y ≤ Z by linarith) (by linarith : (0 : ℝ) ≤ 8 * N)
    linarith
  set l : ℝ := (kappa9 N q t : ℝ) with hl
  set s : ℝ := (kappa8 N q : ℝ) with hs
  set A : ℝ := (kappa11 N q d t : ℝ) with hA
  have hMvP6 : A = 2 * d * N ^ 2 * (l + s) + 1 := by simp [hA, hl, hs, kappa11]
  have hAlgNeZero : 0 ≤ l := Nat.cast_nonneg _
  have hByEq_90 : 4 ≤ s := by
    have : (4 : ℝ) ≤ (kappa8 N q : ℝ) := by
      unfold kappa8; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (kappa6 N q), Nat.cast_nonneg (α := ℝ) (kappa7 N q)]
    linarith
  have hg : ∀ w, arithmeticRoth_37 q t (c w) = l * ∑ i, c w i + N * s := fun w => rfl
  have hSLeMul : ∀ w, ∑ i, c w i ≤ N := fun w => by
    calc ∑ i, c w i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hc1 w i
      _ = N := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hSge : ∀ w, -(2 * (d : ℝ) * N * N) ≤ ∑ i, c w i := fun w => by
    calc -(2 * (d : ℝ) * N * N) = ∑ _i : Fin N, -(2 * (d : ℝ) * N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i, c w i := Finset.sum_le_sum fun i _ => hc2Aux w i
  have fN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hPowEqLeMulOfOneLeLeft_5 : (N : ℝ) ^ 2 ≤ d * (N : ℝ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hdR
  have hN2 : (N : ℝ) ≤ 2 * d * N ^ 2 := by linarith
  have hPowEq_170 : 0 ≤ (d : ℝ) * N ^ 2 := by positivity
  have hPowEqMulLeMulOfNonnegRight_5 : (N : ℝ) * (l + s) ≤ 2 * d * N ^ 2 * (l + s) := mul_le_mul_of_nonneg_right hN2 (by linarith)
  have hGLeLam : l * N ≤ l * (2 * d * N ^ 2) := mul_le_mul_of_nonneg_left hN2 hAlgNeZero
  have hPowEqBy_119 : 4 * ((d : ℝ) * N ^ 2) ≤ (d : ℝ) * N ^ 2 * s := by
    have := mul_le_mul_of_nonneg_left hByEq_90 hPowEq_170
    linarith
  have hPowEqMulNonneg_6 : 0 ≤ (d : ℝ) * N ^ 2 * l := mul_nonneg hPowEq_170 hAlgNeZero
  have hPowEqMulLeMulOfNonnegLeft_4 : (d : ℝ) * N ≤ d * N ^ 2 := mul_le_mul_of_nonneg_left fN (by linarith)
  have hNsImpl : 0 ≤ (N : ℝ) * s := mul_nonneg hNpos.le (by linarith)
  have hA1 : 1 ≤ A := by rw [hMvP6]; linarith
  have submonoidAux : ∀ w, 1 ≤ A - arithmeticRoth_37 q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (hSLeMul w) hAlgNeZero
    rw [hg, hMvP6]
    linarith
  have G2 : ∀ w, 1 ≤ A + arithmeticRoth_37 q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (hSge w) hAlgNeZero
    rw [hg, hMvP6]
    linarith
  have MvPolyIdealCond : ∀ w v, arithmeticRoth_37 q t (c w) - arithmeticRoth_37 q t (c v) ≤ 2 * A - 1 := fun w v => by
    have h1 := mul_le_mul_of_nonneg_left (hSLeMul w) hAlgNeZero
    have h2 := mul_le_mul_of_nonneg_left (hSge v) hAlgNeZero
    rw [hg, hg, hMvP6]
    linarith
  have subgroupAux_6 : ∀ w i, 2 ≤ 2 * A + c w i := fun w i => by
    have := hc2Aux w i
    rw [hMvP6]
    linarith
  have hMulEq_102 : ∀ w, J ≤ (A - arithmeticRoth_37 q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (submonoidAux w)) hJ0Aux
    linarith
  have hAddEq_81 : ∀ w, J ≤ (A + arithmeticRoth_37 q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (G2 w)) hJ0Aux
    linarith
  have hMulEq_115 : ∀ w v, (arithmeticRoth_37 q t (c w) - arithmeticRoth_37 q t (c v)) * J ≤ (2 * A - 1) * J :=
    fun w v => mul_le_mul_of_nonneg_right (MvPolyIdealCond w v) hJ0Aux
  have hAddEqMulLeMulOfNonnegRight_2 : ∀ w i, 2 * J ≤ (2 * A + c w i) * J := fun w i => mul_le_mul_of_nonneg_right (subgroupAux_6 w i) hJ0Aux
  have dependsOnAux_17 : J ≤ A * J := le_mul_of_one_le_left hJ0Aux hA1
  have hcard : Fintype.card (InfinitePlace F) ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin, ← hd, ← InfinitePlace.sum_mult_eq, ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
  obtain ⟨num⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨θ, hIcoMem⟩ := hC d F hd (fun w => Real.exp ((A - arithmeticRoth_37 q t (c w)) * J))
    (fun w => (Real.exp_pos _).le)
  have hθ : ∀ v : InfinitePlace F, |v (θ : F) - Real.exp ((A - arithmeticRoth_37 q t (c v)) * J)| ≤
      Real.exp (logDiscr_4 F d) := fun v => hIcoMem v
  have hInfinitePlace : ∀ ρ : Fin d, ∃ x : 𝓞 F, ∀ w : InfinitePlace F,
      |w (x : F) - (if num w = ρ then Real.exp (2 * A * J) else 0)| ≤ Real.exp (logDiscr_4 F d) :=
    fun ρ => hC d F hd _ (fun w => by split_ifs <;> positivity)
  choose hCenEqLinearMap hInfinitePlace using hInfinitePlace
  obtain ⟨ε, univErase_21⟩ : ∃ ε : Fin d → 𝓞 F, ε = fun ρ => if ρ ∈ Set.range num then hCenEqLinearMap ρ else 0 :=
    ⟨_, rfl⟩
  have hIfNegEq : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0 := fun ρ h => by rw [univErase_21]; simp only [if_neg h]
  have hSubMemPow : ∀ v : InfinitePlace F, |v (ε (num v) : F) - Real.exp (2 * A * J)| ≤ Real.exp (logDiscr_4 F d) := fun v => by
    have h := hInfinitePlace (num v) v
    rw [if_pos rfl] at h
    rw [univErase_21]
    simp only [if_pos (Set.mem_range_self v)]
    exact h
  have hε0 : ∀ ρ (v : InfinitePlace F), num v ≠ ρ → v (ε ρ : F) ≤ Real.exp (logDiscr_4 F d) := fun ρ v h => by
    rw [univErase_21]
    by_cases hρ : ρ ∈ Set.range num
    · simp only [if_pos hρ]
      have h2 := hInfinitePlace ρ v
      rw [if_neg h, sub_zero, abs_of_nonneg (apply_nonneg _ _)] at h2
      exact h2
    · simp only [if_neg hρ, RingOfIntegers.coe_eq_algebraMap, map_zero]
      exact (Real.exp_pos _).le
  have hLogDiscrEq_4 : logDiscr_4 F d + Real.log d + 2 ≤ 2 * A * J := by linarith
  have hNumEq_2 : ∀ v : InfinitePlace F, v (ε (num v) : F) ≤ Real.exp (2 * A * J + 1) := fun v => by
    have h := (abs_sub_le_iff.mp (hSubMemPow v)).1
    exact (by linarith : v (ε (num v) : F) ≤ Real.exp (2 * A * J) + Real.exp (logDiscr_4 F d)).trans
      (expBd15 (by linarith))
  have hExpEq_39 : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 1) ≤ v (ε (num v) : F) := fun v => by
    have h := (abs_sub_le_iff.mp (hSubMemPow v)).2
    exact (expBound_77 (b := logDiscr_4 F d) (by linarith)).trans (by linarith)
  have hExpEq_46 : ∀ ρ (v : InfinitePlace F), v (ε ρ : F) ≤ Real.exp (2 * A * J + 1) := fun ρ v => by
    by_cases h : num v = ρ
    · rw [← h]; exact hNumEq_2 v
    · exact (hε0 ρ v h).trans (Real.exp_le_exp.mpr (by linarith))
  have hExpEq_49 : ∀ v : InfinitePlace F, v (θ : F) ≤ Real.exp ((A - arithmeticRoth_37 q t (c v)) * J + 1) := fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).1
    exact (by linarith : v (θ : F) ≤ Real.exp ((A - arithmeticRoth_37 q t (c v)) * J) + Real.exp (logDiscr_4 F d)).trans
      (expBd15 (by linarith [hMulEq_102 v]))
  have hExpEq_48 : ∀ v : InfinitePlace F, Real.exp ((A - arithmeticRoth_37 q t (c v)) * J - 1) ≤ v (θ : F) := fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).2
    exact (expBound_77 (b := logDiscr_4 F d) (by linarith [hMulEq_102 v])).trans (by linarith)
  have hCoeffBound : ∀ (v : InfinitePlace F) f i j, v (B f i j : F) ≤ maxHouse B :=
    fun v f i j => (houseBound_2 _ v).trans (houseLeMaxHouse B f i j)
  have mulLeAdd : ∀ f i b, ((∑ k, B f i k * y b k : 𝓞 F) : F) = arithmeticRoth_3 B f i (fun j => ((y b j : 𝓞 F) : F)) := by
    intro f i b
    simp only [arithmeticRoth_3, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
  have hyv : ∀ (v : InfinitePlace F) b j, v (y b j : F) ≤ Real.exp (J + Y) := fun v b j => by
    have h := expBound_80 hd v (B (infinitePlaceAux_42 v)) (hB (infinitePlaceAux_42 v)) exp149 (fun v' => hCoeffBound v' (infinitePlaceAux_42 v)) (y b)
      (R := J) (fun i => by
        rw [mulLeAdd]
        have := mul_le_mul_of_nonneg_right (hc1 v i) hJ0Aux
        exact (hL v i b).trans (Real.exp_le_exp.mpr (by linarith))) j
    rw [← hPdef] at h
    exact h.trans (Real.exp_le_exp.mpr (by rw [hAlgebraMapEqAeval]; linarith))
  have hExpEq_47 : ∀ v : InfinitePlace F, v ((∑ ρ, ε ρ : 𝓞 F) : F) ≤ Real.exp (2 * A * J + 1 + Real.log d) := fun v => by
    rw [sumEq_188]
    calc v (∑ ρ, (ε ρ : F)) ≤ ∑ ρ, v (ε ρ : F) := v.1.sum_le _ _
      _ ≤ ∑ eqZeroOrEqSucc_2 : Fin d, Real.exp (2 * A * J + 1) := Finset.sum_le_sum fun ρ _ => hExpEq_46 ρ v
      _ = Real.exp (2 * A * J + 1 + Real.log d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.exp_add (2 * A * J + 1),
          Real.exp_log (by linarith)]
        ring
  have hExpEq_34 : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 2) ≤ v ((∑ ρ, ε ρ : 𝓞 F) : F) := fun v => by
    rw [sumEq_188, ← Finset.add_sum_erase _ _ (Finset.mem_univ (num v))]
    have hrestA : v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F)) ≤ Real.exp (logDiscr_4 F d + Real.log d) := by
      calc v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
          ≤ ∑ ρ ∈ Finset.univ.erase (num v), v (ε ρ : F) := v.1.sum_le _ _
        _ ≤ ∑ eqZeroOrEqSucc_2 ∈ Finset.univ.erase (num v), Real.exp (logDiscr_4 F d) :=
            Finset.sum_le_sum fun ρ hρ => hε0 ρ v (Finset.ne_of_mem_erase hρ).symm
        _ ≤ d * Real.exp (logDiscr_4 F d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin d))) (a := num v)
            rw [Finset.card_univ, Fintype.card_fin] at this
            exact_mod_cast this
        _ = Real.exp (logDiscr_4 F d + Real.log d) := by
            rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    have h3 := subLeAdd_7 v (ε (num v) : F) (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
    have h4 := expBound_77 (a := 2 * A * J - 1) (b := logDiscr_4 F d + Real.log d) (by linarith)
    rw [show 2 * A * J - 1 - 1 = 2 * A * J - 2 by ring] at h4
    linarith [hExpEq_39 v]
  have incA2 : ∀ v : InfinitePlace F, v (((∑ ρ, ε ρ) ^ kappa13 N q d t * θ : 𝓞 F) : F) =
      v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ kappa13 N q d t * v (θ : F) := fun v => powEq_173 v _ _ _
  have hSumEq_10 : ∀ v : InfinitePlace F, 0 < v (((∑ ρ, ε ρ) ^ kappa13 N q d t * θ : 𝓞 F) : F) := fun v => by
    rw [incA2]
    exact mul_pos (pow_pos ((Real.exp_pos _).trans_le (hExpEq_34 v)) _)
      ((Real.exp_pos _).trans_le (hExpEq_48 v))
  refine ⟨num, ε, θ, ⟨num.injective, hIfNegEq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  ·
    intro b i
    refine logBound_74 (mul_nonneg (by positivity) hJ0Aux) fun v => (hyv v b i).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  ·
    intro ρ
    refine logBound_74 (mul_nonneg (by linarith) hJ0Aux) fun v => (hExpEq_46 ρ v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  ·
    refine logBound_74 (mul_nonneg (by linarith) hJ0Aux) fun v => (hExpEq_49 v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith [hAddEq_81 v])
  ·
    intro w i b
    refine logBound_74 (mul_nonneg (by linarith [subgroupAux_6 w i]) hJ0Aux) fun v => ?_
    rw [mulEq_223, mulLeAdd]
    by_cases hvAux : v = w
    · subst hvAux
      calc v (ε (num v) : F) * v (arithmeticRoth_3 B (infinitePlaceAux_42 v) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (2 * A * J + 1) * Real.exp (c v i * J) :=
            mul_le_mul (hNumEq_2 v) (hL v i b) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have hNeA : num v ≠ num w := fun h => hvAux (num.injective h)
      calc v (ε (num w) : F) * v (arithmeticRoth_3 B (infinitePlaceAux_42 w) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (logDiscr_4 F d) * ((N : ℝ) * maxHouse B * Real.exp (J + Y)) :=
            mul_le_mul (hε0 _ v hNeA)
              (expBound_82 B (infinitePlaceAux_42 w) i v (y b) hH0.le (fun j => hCoeffBound v _ i j) (fun j => hyv v b j))
              (apply_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (logDiscr_4 F d + Real.log N + Real.log (maxHouse B) + (J + Y)) := by
            simp only [Real.exp_add, Real.exp_log hNpos, Real.exp_log hH0]; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [hAddEqMulLeMulOfNonnegRight_2 w i])
  ·
    intro w
    refine logBound_74 (mul_nonneg (by linarith [submonoidAux w]) hJ0Aux) fun v => ?_
    rw [mulEq_223]
    by_cases hvAux : v = w
    · subst hvAux
      calc v (ε (num v) : F) * v (θ : F)
          ≤ Real.exp (2 * A * J + 1) * Real.exp ((A - arithmeticRoth_37 q t (c v)) * J + 1) :=
            mul_le_mul (hNumEq_2 v) (hExpEq_49 v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have hNeA : num v ≠ num w := fun h => hvAux (num.injective h)
      calc v (ε (num w) : F) * v (θ : F)
          ≤ Real.exp (logDiscr_4 F d) * Real.exp ((A - arithmeticRoth_37 q t (c v)) * J + 1) :=
            mul_le_mul (hε0 _ v hNeA) (hExpEq_49 v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith [hMulEq_115 w v]
  ·
    have hee : 1 / (2 * e) * e = 1 / 2 := by field_simp
    have hMulEq_84 : 1 / (2 * e) * e * J = J / 2 := by rw [hee]; ring
    have hLogEqBy : e * (1 + Real.log d) ≤ e * Z := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine logBound_74 (mul_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      hJ0Aux) fun v => ?_
    rw [incA2]
    have hIsNonarchimedeanBound : v (θ : F) ≤ Real.exp (2 * A * J) :=
      (hExpEq_49 v).trans (Real.exp_le_exp.mpr (by linarith [hAddEq_81 v]))
    calc v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ kappa13 N q d t * v (θ : F)
        ≤ Real.exp (2 * A * J + 1 + Real.log d) ^ kappa13 N q d t * Real.exp (2 * A * J) :=
          mul_le_mul (pow_le_pow_left₀ (apply_nonneg _ _) (hExpEq_47 v) _) hIsNonarchimedeanBound (apply_nonneg _ _)
            (by positivity)
      _ = Real.exp (e * (2 * A * J + 1 + Real.log d) + 2 * A * J) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  ·
    intro h0
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hpos := hSumEq_10 v
    rw [h0] at hpos
    simp at hpos
  ·
    have hnorm : |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) : ℝ)| =
        ∏ v : InfinitePlace F, v (((∑ ρ, ε ρ) ^ kappa13 N q d t * θ : 𝓞 F) : F) ^ v.mult := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int, Rat.cast_abs, Rat.cast_intCast]
    have hLogEqLogNatCastNonneg : ∀ v : InfinitePlace F, (2 * A * J - 2) * e + ((A - arithmeticRoth_37 q t (c v)) * J - 1) ≤
        Real.log (v (((∑ ρ, ε ρ) ^ kappa13 N q d t * θ : 𝓞 F) : F)) := fun v => by
      have hs0 := (Real.exp_pos _).trans_le (hExpEq_34 v)
      have hValuePos_26 := (Real.exp_pos _).trans_le (hExpEq_48 v)
      rw [incA2, Real.log_mul (pow_pos hs0 _).ne' hValuePos_26.ne', Real.log_pow, ← he]
      have h1 : 2 * A * J - 2 ≤ Real.log (v ((∑ ρ, ε ρ : 𝓞 F) : F)) :=
        (Real.le_log_iff_exp_le hs0).mpr (hExpEq_34 v)
      have h2 : (A - arithmeticRoth_37 q t (c v)) * J - 1 ≤ Real.log (v (θ : F)) :=
        (Real.le_log_iff_exp_le hValuePos_26).mpr (hExpEq_48 v)
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ e)
      linarith
    have hmult : (∑ v : InfinitePlace F, (v.mult : ℝ)) = d := by
      rw [← hd]
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hsplit : ∑ v : InfinitePlace F, (v.mult : ℝ) * ((2 * A * J - 2) * e + ((A - arithmeticRoth_37 q t (c v)) * J - 1))
        = ((2 * A * J - 2) * e + A * J - 1 - N * s * J) * ∑ v : InfinitePlace F, (v.mult : ℝ)
          - l * J * ∑ v : InfinitePlace F, ∑ i, (v.mult : ℝ) * c v i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum, hg]
      ring
    have hMvPolyEqCoeff : 2 * e + 1 ≤ J := by
      have := mul_le_mul_of_nonneg_left hZ2 (by linarith : (0 : ℝ) ≤ 2 * e)
      linarith
    have hDMemJ : (d : ℝ) * (2 * e + 1) ≤ d * J := mul_le_mul_of_nonneg_left hMvPolyEqCoeff (by linarith)
    rw [hnorm, Real.log_prod (fun v _ => (pow_pos (hSumEq_10 v) _).ne')]
    simp only [Real.log_pow]
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * ((2 * A * J - 2) * e + ((A - arithmeticRoth_37 q t (c v)) * J - 1)) := by
          rw [hsplit, hmult]; linarith
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hLogEqLogNatCastNonneg v) (Nat.cast_nonneg _)
/-- 由finrankPosHNpos推出kappa25。 -/
theorem sqrtDiscr_2 : NumFieldFinrankCond_125 kappa25 :=
  finrankPosHNpos sqrtDiscr
end Arithmetic.Roth.Subspace
end
end

/- P.M27516 -/
/- 对每个指标分组构造理想，把其绝对范数的乘积写成各有限位的加权和。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Arithmetic
set_option maxHeartbeats 1800000 in
/-- 在有限位上将行向量的上界转成理想整除条件，构造满足 κ₂₆ 高度限制的整数矩阵与公分母。 -/
theorem finrankPos_6 (hDv : NumFieldFinrankCond_58) (hTS : ArithRothCond_14) : NumFieldFinrankCond_156 kappa26 := by
  classical
  intro N q d t u hN F _ _ hd B _hB T submoduleZMod_2 y _hy a J submodZMod_138 ha2Aux submodZMod_140 hordAux hvalAux submodZMod_139 hJA
  have hN1 : 1 ≤ N := by omega
  have hd1Aux : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1Aux
  have real33 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hr2Aux : 2 ≤ kappa4 N t := mulPosUnfoldLe hN1
  obtain ⟨v₀⟩ := finitePlace_6 (F := F)
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact (submoduleZMod_2 v₀).elim0)
  have wittVector_115 : ∀ v : FinitePlace F, (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hlg : ∀ v : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := fun v =>
    Real.log_nonneg (wittVector_115 v).le
  have hNUImpl : ∀ g, (Ideal.absNorm (idealAux_26 N q t hN1 T submoduleZMod_2 a g) : ℝ) =
      ∏ v ∈ T.filter (fun v => ltSuccOfLe N q t hN1 submoduleZMod_2 a v = g), (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ univSup_6 (kappa4 N t) (a v) := by
    intro g
    simp only [idealAux_26, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  have hIdealEqBy_9 : ∀ g, (0 : ℝ) < Ideal.absNorm (idealAux_26 N q t hN1 T submoduleZMod_2 a g) := by
    intro g
    rw [hNUImpl]
    exact Finset.prod_pos fun v _ => pow_pos (by linarith [wittVector_115 v]) _
  have hIdealEqBy_6 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (idealAux_26 N q t hN1 T submoduleZMod_2 a g) := by
    intro g
    have h : 0 < Ideal.absNorm (idealAux_26 N q t hN1 T submoduleZMod_2 a g) := by exact_mod_cast hIdealEqBy_9 g
    exact_mod_cast h
  have hZZero : ∀ g, idealAux_26 N q t hN1 T submoduleZMod_2 a g ≠ ⊥ := by
    intro g h
    have h1 := hIdealEqBy_9 g
    rw [h, Ideal.absNorm_bot] at h1
    simp at h1
  have hLogEqFilter : ∀ g, Real.log (Ideal.absNorm (idealAux_26 N q t hN1 T submoduleZMod_2 a g)) = ∑ v ∈ T.filter (fun v => ltSuccOfLe N q t hN1 submoduleZMod_2 a v = g),
      (univSup_6 (kappa4 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro g
    rw [hNUImpl, Real.log_prod (fun v _ => (pow_pos (by linarith [wittVector_115 v]) _).ne')]
    exact Finset.sum_congr rfl fun v _ => Real.log_pow _ _
  have hkT : ∀ v ∈ T, (univSup_6 (kappa4 N t) (a v) : ℝ) ≤ ((∑ i, a v i : ℕ) : ℝ) := fun v hvAux => by
    have h2 := ha2Aux v hvAux
    exact_mod_cast (oneBoundSumLeSum N (kappa4 N t) (a v) hr2Aux).2.2.2 (by omega)
  have hLogEqBy_25 : ∑ g, Real.log (Ideal.absNorm (idealAux_26 N q t hN1 T submoduleZMod_2 a g)) ≤ 6 * (d : ℝ) * N * J := by
    calc ∑ g, Real.log (Ideal.absNorm (idealAux_26 N q t hN1 T submoduleZMod_2 a g)) = ∑ v ∈ T,
          (univSup_6 (kappa4 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
          simp_rw [hLogEqFilter]
          exact Finset.sum_fiberwise T (ltSuccOfLe N q t hN1 submoduleZMod_2 a) _
      _ ≤ logIdeal_7 T a := Finset.sum_le_sum fun v hvAux => mul_le_mul_of_nonneg_right (hkT v hvAux) (hlg v)
      _ ≤ _ := hordAux
  have hLogEq_122 : ∀ g, Real.log (Ideal.absNorm (idealAux_26 N q t hN1 T submoduleZMod_2 a g)) ≤ 6 * (d : ℝ) * N * J := fun g =>
    (Finset.single_le_sum (fun g' _ => Real.log_nonneg (hIdealEqBy_6 g')) (Finset.mem_univ g)).trans hLogEqBy_25
  have hdisc : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have hMaxHouseEqLeMaxLeft : 1 ≤ maxHouse B := le_max_left _ _
  have hHDvdM : 0 ≤ Real.log (maxHouse B) := Real.log_nonneg hMaxHouseEqLeMaxLeft
  have hH : logDiscr_3 B = 1 + Real.log |(discr F : ℝ)| + Real.log (maxHouse B) := rfl
  have exp149 : 1 ≤ logDiscr_3 B := by rw [hH]; linarith
  have hS0 : 0 ≤ logDiscr_4 F d := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hCoeffAux_8 : logDiscr_4 F d ≤ kappa3 d * logDiscr_3 B :=
    mul_le_mul_of_nonneg_left (by rw [hH]; linarith) (Nat.cast_nonneg _)
  have hJ0Aux : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hJA
  have cardAux_126 : ∀ X Y : ℕ, X ≤ 2 + kappa20 N q t * d + (d + 2) * kappa15 N q t * kappa20 N q t +
      kappa15 N q t * kappa20 N q t * d + kappa20 N q t + kappa5 N t * kappa20 N q t * d + kappa5 N t * d →
      Y ≤ N + 1 → kappa3 d * X + Y ≤ kappa26 N q d t u := by
    intro X Y hX hY
    unfold kappa26
    have := Nat.mul_le_mul_left (kappa3 d) hX
    omega
  have toNatAux_17 : ∀ X Y : ℕ, kappa3 d * X + Y ≤ kappa26 N q d t u →
      (X : ℝ) * logDiscr_4 F d + Y * logDiscr_3 B ≤ (kappa26 N q d t u : ℝ) * logDiscr_3 B := by
    intro X Y h
    have h1 : ((kappa3 d * X + Y : ℕ) : ℝ) * logDiscr_3 B ≤ (kappa26 N q d t u : ℝ) * logDiscr_3 B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
    have h2 : (X : ℝ) * logDiscr_4 F d ≤ X * (kappa3 d * logDiscr_3 B) := mul_le_mul_of_nonneg_left hCoeffAux_8 (Nat.cast_nonneg _)
    push_cast at h1
    linarith
  have disjointAux_22 : logDiscr_4 F d ≤ J := by
    have h := toNatAux_17 1 0 (cardAux_126 1 0 (by omega) (by omega))
    push_cast at h
    linarith
  have hsg : ∀ g, ∃ x ∈ idealAux_26 N q t hN1 T submoduleZMod_2 a g, x ≠ 0 ∧ ∀ w : InfinitePlace F,
      w (x : F) ≤ Real.exp (logDiscr_4 F d) * (Ideal.absNorm (idealAux_26 N q t hN1 T submoduleZMod_2 a g) : ℝ) ^ ((1 : ℝ) / d) :=
    fun g => finrankPosDiscr d F hd (idealAux_26 N q t hN1 T submoduleZMod_2 a g) (hZZero g)
  choose mvPEqDet hUBound_3 hUNeDivNeZero hHu'v using hsg
  have hIdealEqMul : ∀ g, ∃ m : Ideal (𝓞 F), Ideal.span {mvPEqDet g} = idealAux_26 N q t hN1 T submoduleZMod_2 a g * m := fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (idealAux_26 N q t hN1 T submoduleZMod_2 a g)).mpr (hUBound_3 g))
  choose m hm using hIdealEqMul
  have valueNeZero_140 : ∀ g, m g ≠ ⊥ := by
    intro g h
    have h1 := hm g
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h1
    exact hUNeDivNeZero g h1
  have hMatrixBound_9 : ∀ g, 0 < Ideal.absNorm (m g) := fun g =>
    Nat.pos_of_ne_zero fun h => valueNeZero_140 g (Ideal.absNorm_eq_zero_iff.mp h)
  have hIdealEq_34 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (m g) := fun g => by exact_mod_cast hMatrixBound_9 g
  obtain ⟨M, hMdefA⟩ : ∃ M : ℤ, M = ∏ g, (Ideal.absNorm (m g) : ℤ) := ⟨_, rfl⟩
  have hByEq_121 : 0 < M := by
    rw [hMdefA]
    exact Finset.prod_pos fun g _ => by exact_mod_cast hMatrixBound_9 g
  have hIdealEq_25 : ∀ g, m g ∣ Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} := fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (m g)).mpr (by simpa using Ideal.absNorm_mem (m g)))
  have hmM : ∀ g, m g ∣ Ideal.span {(M : 𝓞 F)} := fun g =>
    (hIdealEq_25 g).trans (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr
      (Int.cast_dvd_cast _ _ (by rw [hMdefA]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ g))))
  have hnorm : ∀ g, |(Algebra.norm ℤ (mvPEqDet g) : ℝ)| = (Ideal.absNorm (idealAux_26 N q t hN1 T submoduleZMod_2 a g) : ℝ) * Ideal.absNorm (m g) := by
    intro g
    have h1 := congrArg Ideal.absNorm (hm g)
    rw [Ideal.absNorm_span_singleton, map_mul] at h1
    have h2 : ((Algebra.norm ℤ (mvPEqDet g)).natAbs : ℝ) = |(Algebra.norm ℤ (mvPEqDet g) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← h2]
    exact_mod_cast h1
  have hLogEqBy_29 : ∀ g, modularCard.varLocalHeight (mvPEqDet g) ≤ logDiscr_4 F d + Real.log (Ideal.absNorm (idealAux_26 N q t hN1 T submoduleZMod_2 a g)) / d := by
    intro g
    have hR1 : 1 ≤ Real.exp (logDiscr_4 F d) * (Ideal.absNorm (idealAux_26 N q t hN1 T submoduleZMod_2 a g) : ℝ) ^ ((1 : ℝ) / d) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp hS0) (Real.one_le_rpow (hIdealEqBy_6 g) (by positivity))
    refine (logBound_109 (mvPEqDet g) _ hR1 fun φ => ?_).trans (le_of_eq ?_)
    · rw [← InfinitePlace.apply]
      exact hHu'v g (InfinitePlace.mk φ)
    · rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (hIdealEqBy_9 g) _).ne', Real.log_exp,
        Real.log_rpow (hIdealEqBy_9 g)]
      ring
  have hLogDiscrEqBy_3 : ∀ g, modularCard.varLocalHeight (mvPEqDet g) ≤ logDiscr_4 F d + 6 * N * J := by
    intro g
    have h1 := hLogEqBy_29 g
    have h2 : Real.log (Ideal.absNorm (idealAux_26 N q t hN1 T submoduleZMod_2 a g)) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hLogEq_122 g]
    linarith
  have hLogDiscrEqBy_5 : ∑ g, modularCard.varLocalHeight (mvPEqDet g) ≤ kappa20 N q t * logDiscr_4 F d + 6 * N * J := by
    have h1 : (∑ g, Real.log (Ideal.absNorm (idealAux_26 N q t hN1 T submoduleZMod_2 a g))) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hLogEqBy_25]
    calc ∑ g, modularCard.varLocalHeight (mvPEqDet g) ≤ ∑ g, (logDiscr_4 F d + Real.log (Ideal.absNorm (idealAux_26 N q t hN1 T submoduleZMod_2 a g)) / d) :=
          Finset.sum_le_sum fun g _ => hLogEqBy_29 g
      _ = kappa20 N q t * logDiscr_4 F d + (∑ g, Real.log (Ideal.absNorm (idealAux_26 N q t hN1 T submoduleZMod_2 a g))) / d := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, cardEq_42, Finset.sum_div,
            nsmul_eq_mul]
      _ ≤ _ := by linarith
  have log153 : ∀ g, Real.log (Ideal.absNorm (m g)) ≤ d * logDiscr_4 F d := by
    intro g
    have h1 := (finrankPosMax d F hd (mvPEqDet g)).1
    have hpos : 0 < |(Algebra.norm ℤ (mvPEqDet g) : ℝ)| := by
      rw [hnorm]
      exact mul_pos (hIdealEqBy_9 g) (by linarith [hIdealEq_34 g])
    have h2 : Real.log |(Algebra.norm ℤ (mvPEqDet g) : ℝ)| ≤ intHt (Algebra.norm ℤ (mvPEqDet g)) :=
      Real.log_le_log hpos (le_max_right _ _)
    rw [hnorm, Real.log_mul (hIdealEqBy_9 g).ne' (by linarith [hIdealEq_34 g])] at h2
    have h3 := mul_le_mul_of_nonneg_left (hLogEqBy_29 g) (by positivity : (0 : ℝ) ≤ d)
    have h4 : (d : ℝ) * (logDiscr_4 F d + Real.log (Ideal.absNorm (idealAux_26 N q t hN1 T submoduleZMod_2 a g)) / d) =
        d * logDiscr_4 F d + Real.log (Ideal.absNorm (idealAux_26 N q t hN1 T submoduleZMod_2 a g)) := by
      field_simp
    linarith
  have hMeasureLeAdd : Real.log (M : ℝ) ≤ kappa20 N q t * d * logDiscr_4 F d := by
    have e : Real.log (M : ℝ) = ∑ g, Real.log (Ideal.absNorm (m g)) := by
      rw [hMdefA, Int.cast_prod, Real.log_prod]
      · simp
      · intro g _
        exact_mod_cast (hMatrixBound_9 g).ne'
    rw [e]
    calc ∑ g, Real.log (Ideal.absNorm (m g)) ≤ ∑ _g : InrCarrier_2 N q (kappa5 N t), (d : ℝ) * logDiscr_4 F d :=
          Finset.sum_le_sum fun g _ => log153 g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, cardEq_42, nsmul_eq_mul]; ring
  have hM1 : (1 : ℝ) ≤ M := by
    have : (1 : ℤ) ≤ M := by omega
    exact_mod_cast this
  have hNormBound_4 : intHt M = Real.log M := by
    unfold intHt
    rw [abs_of_pos (by linarith), max_eq_right hM1]
  have hrel : ∀ (g : InrCarrier_2 N q (kappa5 N t)) (i : Fin N) (b : Fin (N - 1)), ∃ z : 𝓞 F,
      (M : 𝓞 F) ^ kappa5 N t * ∑ j, B g.1 i j * y b j = mvPEqDet g ^ (g.2 i : ℕ) * z := by
    intro g i b
    have presheaf2 : idealAux_26 N q t hN1 T submoduleZMod_2 a g ^ (g.2 i : ℕ) ∣ Ideal.span {∑ j, B g.1 i j * y b j} := by
      unfold idealAux_26
      rw [← Finset.prod_pow]
      simp_rw [← pow_mul]
      apply Finset.prod_dvd_of_coprime
      · intro v _ v' _ hvv
        exact (Ideal.isCoprime_of_isMaximal fun h =>
          hvv ((FinitePlace.maximalIdeal_inj v v').mp (IsDedekindDomain.HeightOneSpectrum.ext h))).pow
      · intro v hvAux
        obtain ⟨hvT, hValEq_4⟩ := Finset.mem_filter.mp hvAux
        apply maximalIdealDvdIdeal
        have hf : submoduleZMod_2 v = g.1 := by rw [← hValEq_4]; rfl
        have he : (g.2 i : ℕ) = univSup_8 (kappa4 N t) (a v) i := by rw [← hValEq_4]; rfl
        have h1 := hvalAux v hvT i b
        rw [hf] at h1
        have hArithRothEqSum : arithmeticRoth_3 B g.1 i (fun j => ((y b j : 𝓞 F) : F)) = ((∑ j, B g.1 i j * y b j : 𝓞 F) : F) := by
          simp only [arithmeticRoth_3, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
        rw [hArithRothEqSum] at h1
        have castHomEq : univSup_6 (kappa4 N t) (a v) * (g.2 i : ℕ) ≤ a v i := by
          rw [he]
          exact Nat.mul_div_le (a v i) _
        exact h1.trans (inv_anti₀ (pow_pos (by linarith [wittVector_115 v]) _) (pow_le_pow_right₀ (wittVector_115 v).le castHomEq))
    have hIdealEqBy_10 : m g ^ (g.2 i : ℕ) ∣ Ideal.span {(M : 𝓞 F) ^ kappa5 N t} := by
      rw [← Ideal.span_singleton_pow]
      exact (pow_dvd_pow _ (Fin.is_le (g.2 i))).trans (pow_dvd_pow_of_dvd (hmM g) _)
    have hdivAux : Ideal.span {mvPEqDet g ^ (g.2 i : ℕ)} ∣
        Ideal.span {(M : 𝓞 F) ^ kappa5 N t * ∑ j, B g.1 i j * y b j} := by
      rw [← Ideal.span_singleton_pow, hm g, mul_pow, ← Ideal.span_singleton_mul_span_singleton,
        mul_comm (idealAux_26 N q t hN1 T submoduleZMod_2 a g ^ _)]
      exact mul_dvd_mul hIdealEqBy_10 presheaf2
    exact Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp hdivAux
  choose matrixAux_43 hyyAux using hrel
  have hW : ∀ v : FinitePlace F, ∃ g, v (((M ^ kappa15 N q t : ℤ) : 𝓞 F) : F) ≤
      v ((∏ g' ∈ Finset.univ.erase g, mvPEqDet g' ^ arithmeticRoth_7 N q t g' : 𝓞 F) : F) := by
    intro v
    refine ⟨ltSuccOfLe N q t hN1 submoduleZMod_2 a v, ?_⟩
    have hnot : ¬ (∏ g' ∈ Finset.univ.erase (ltSuccOfLe N q t hN1 submoduleZMod_2 a v), idealAux_26 N q t hN1 T submoduleZMod_2 a g' ^ arithmeticRoth_7 N q t g') ≤
        v.maximalIdeal.asIdeal := by
      intro hle
      obtain ⟨g', hg', hle'⟩ := (Ideal.IsPrime.prod_le v.maximalIdeal.isPrime).mp hle
      have hvAux := vMemS v (T.filter (fun v' => ltSuccOfLe N q t hN1 submoduleZMod_2 a v' = g')) (fun v' => univSup_6 (kappa4 N t) (a v'))
        (Ideal.IsPrime.le_of_pow_le hle')
      exact (Finset.mem_erase.mp hg').1 (Finset.mem_filter.mp hvAux).2.symm
    obtain ⟨z, hzUImpl, hzPAux⟩ := SetLike.not_le_iff_exists.mp hnot
    apply idealMemSpanSingletonLe v z _ _ hzPAux
    have e1 : ∀ g', Ideal.span {mvPEqDet g' ^ arithmeticRoth_7 N q t g'} =
        idealAux_26 N q t hN1 T submoduleZMod_2 a g' ^ arithmeticRoth_7 N q t g' * m g' ^ arithmeticRoth_7 N q t g' := by
      intro g'
      rw [← Ideal.span_singleton_pow, hm g', mul_pow]
    have hdivAux : Ideal.span {∏ g' ∈ Finset.univ.erase (ltSuccOfLe N q t hN1 submoduleZMod_2 a v), mvPEqDet g' ^ arithmeticRoth_7 N q t g'} ∣
        (∏ g' ∈ Finset.univ.erase (ltSuccOfLe N q t hN1 submoduleZMod_2 a v), idealAux_26 N q t hN1 T submoduleZMod_2 a g' ^ arithmeticRoth_7 N q t g') *
          Ideal.span {((M ^ kappa15 N q t : ℤ) : 𝓞 F)} := by
      rw [← Ideal.prod_span_singleton]
      simp_rw [e1]
      rw [Finset.prod_mul_distrib]
      apply mul_dvd_mul_left
      calc ∏ g' ∈ Finset.univ.erase (ltSuccOfLe N q t hN1 submoduleZMod_2 a v), m g' ^ arithmeticRoth_7 N q t g'
          ∣ ∏ g' ∈ Finset.univ.erase (ltSuccOfLe N q t hN1 submoduleZMod_2 a v), Ideal.span {((Ideal.absNorm (m g') : ℤ) : 𝓞 F)} ^ kappa15 N q t :=
            Finset.prod_dvd_prod_of_dvd _ _ fun g' _ =>
              (pow_dvd_pow_of_dvd (hIdealEq_25 g') _).trans (pow_dvd_pow _ (sumLeSumIsLeLe N q t g'))
        _ ∣ ∏ g', Ideal.span {((Ideal.absNorm (m g') : ℤ) : 𝓞 F)} ^ kappa15 N q t :=
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
        _ = Ideal.span {((M ^ kappa15 N q t : ℤ) : 𝓞 F)} := by
            rw [Finset.prod_pow, Ideal.prod_span_singleton, Ideal.span_singleton_pow, hMdefA]
            push_cast
            rfl
    exact Ideal.dvd_iff_le.mp hdivAux (Ideal.mul_mem_mul hzUImpl (Ideal.mem_span_singleton_self _))
  obtain ⟨A, hPolyEq_7, hSizedLogEq⟩ := hDv d F hd (InrCarrier_2 N q (kappa5 N t)) (fun g => mvPEqDet g ^ arithmeticRoth_7 N q t g)
    (M ^ kappa15 N q t) (fun g => pow_ne_zero _ (hUNeDivNeZero g)) (pow_ne_zero _ hByEq_121.ne') hW
  have hValueNonnegEq_5 : ∀ g, 0 ≤ modularCard.varLocalHeight (mvPEqDet g) := fun g => valueNonneg_91 (mvPEqDet g)
  have hwb := addBound_213 N q d t hN hq hd1Aux
  have hLogDiscrEqBy_4 : intHt M ≤ (kappa26 N q d t u : ℝ) * logDiscr_3 B := by
    have h := toNatAux_17 (kappa20 N q t * d) 0 (cardAux_126 _ 0 (by omega) (by omega))
    push_cast at h
    rw [hNormBound_4]
    linarith
  have hAddEqBy_40 : ∀ g, modularCard.varLocalHeight (mvPEqDet g) ≤ (8 * (d : ℝ) * N + 8) * J := by
    intro g
    have h1 := hLogDiscrEqBy_3 g
    have h2 : (N : ℝ) * J ≤ d * (N * J) := le_mul_of_one_le_left (mul_nonneg (by positivity) hJ0Aux) hdR
    have h3 : 0 ≤ (N : ℝ) * J := mul_nonneg (by positivity) hJ0Aux
    linarith
  have hAlgOfSizeEq_7 : ∀ g, modularCard.varLocalHeight (A g) ≤ kappa21 N q d t * J := by
    intro g
    have h1 := hSizedLogEq g
    have hV : ∑ g', modularCard.varLocalHeight (mvPEqDet g' ^ arithmeticRoth_7 N q t g') ≤ kappa15 N q t * (kappa20 N q t * logDiscr_4 F d + 6 * N * J) := by
      calc ∑ g', modularCard.varLocalHeight (mvPEqDet g' ^ arithmeticRoth_7 N q t g') ≤ ∑ g', (kappa15 N q t : ℝ) * modularCard.varLocalHeight (mvPEqDet g') :=
            Finset.sum_le_sum fun g' _ => (powLeMul_10 _ _).trans
              (mul_le_mul_of_nonneg_right (by exact_mod_cast sumLeSumIsLeLe N q t g') (hValueNonnegEq_5 g'))
        _ = kappa15 N q t * ∑ g', modularCard.varLocalHeight (mvPEqDet g') := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hLogDiscrEqBy_5 (Nat.cast_nonneg _)
    have hx : intHt (M ^ kappa15 N q t) ≤ kappa15 N q t * (kappa20 N q t * d * logDiscr_4 F d) := by
      have realAux_76 : (1 : ℝ) ≤ ((M ^ kappa15 N q t : ℤ) : ℝ) := by push_cast; exact one_le_pow₀ hM1
      unfold intHt
      rw [abs_of_pos (by linarith), max_eq_right realAux_76]
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left hMeasureLeAdd (Nat.cast_nonneg _)
    simp only [cardEq_42] at h1
    have h3 := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ (d : ℝ) + 2)
    have h4 := toNatAux_17 ((d + 2) * kappa15 N q t * kappa20 N q t + kappa15 N q t * kappa20 N q t * d + kappa20 N q t + 1) 0
      (cardAux_126 _ 0 (by omega) (by omega))
    push_cast at h4
    have h5 : ((6 * N * (d + 2) * kappa15 N q t + 1 : ℕ) : ℝ) * J ≤ kappa21 N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.1) hJ0Aux
    push_cast at h5
    linarith
  have hMatrixEqBy_15 : ∀ g i b, modularCard.varLocalHeight (matrixAux_43 g i b) ≤ kappa21 N q d t * J := by
    intro g i b
    have hhy : ∀ b' j, house ((y b' j : 𝓞 F) : F) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := fun b' j =>
      (le_max_right _ _).trans ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).mp (submodZMod_139 b' j))
    have hCardEqBy_2 : ∀ j, house ((B g.1 i j : 𝓞 F) : F) ≤ maxHouse B := fun j => by
      unfold maxHouse
      refine le_max_of_le_right ?_
      refine le_ciSup_of_le (Set.finite_range fun f' : Fin q => ⨆ i' : Fin N, ⨆ j' : Fin N,
        house ((B f' i' j' : 𝓞 F) : F)).bddAbove g.1 ?_
      refine le_ciSup_of_le (Set.finite_range fun i' : Fin N => ⨆ j' : Fin N,
        house ((B g.1 i' j' : 𝓞 F) : F)).bddAbove i ?_
      exact le_ciSup (Set.finite_range fun j' : Fin N => house ((B g.1 i j' : 𝓞 F) : F)).bddAbove j
    have hLogEqMulNonneg_2 : house (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F) ≤
        N * (maxHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) := by
      simp only [map_sum, map_mul]
      refine (house_sum_le_sum_house _ _).trans ?_
      calc ∑ j, house (algebraMap (𝓞 F) F (B g.1 i j) * algebraMap (𝓞 F) F (y b j)) ≤
            ∑ _j : Fin N, maxHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
            Finset.sum_le_sum fun j _ => (house_mul_le _ _).trans
              (mul_le_mul (hCardEqBy_2 j) (hhy b j) (house_nonneg _) (by linarith))
        _ = _ := by simp
    set c0 := Real.exp (-(((d : ℝ) - 1) * modularCard.varLocalHeight (mvPEqDet g))) with hc0
    have hExpPosEq_3 : 0 < c0 := Real.exp_pos _
    have symbolAux_7 : c0 ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hValueNonnegEq_5 g])
    have hNsubH := (finrankPosMax d F hd (mvPEqDet g)).2 (hUNeDivNeZero g)
    set Q := (M : ℝ) ^ kappa5 N t * (N * (maxHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J))) with hQ
    set E := Real.exp (kappa5 N t * (((d : ℝ) - 1) * modularCard.varLocalHeight (mvPEqDet g))) with hE
    have hMulLeJ : c0 ^ kappa5 N t * E = 1 := by
      rw [hc0, hE, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    have hQ1Aux : 1 ≤ Q := by
      rw [hQ]
      have e1 : (1 : ℝ) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := Real.one_le_exp (by positivity)
      have e2 : (1 : ℝ) ≤ maxHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := one_le_mul_of_one_le_of_one_le hMaxHouseEqLeMaxLeft e1
      have e3A : (1 : ℝ) ≤ N * (maxHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
        one_le_mul_of_one_le_of_one_le (by linarith) e2
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) e3A
    have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (hValueNonnegEq_5 g)))
    have hGenEq : ∀ φ : F →+* ℂ, ‖φ ((matrixAux_43 g i b : 𝓞 F) : F)‖ ≤ Q * E := by
      intro φ
      have hw : c0 ≤ ‖φ ((mvPEqDet g : 𝓞 F) : F)‖ := by
        have h := hNsubH (InfinitePlace.mk φ)
        rw [InfinitePlace.apply] at h
        have hpos : 0 < ‖φ ((mvPEqDet g : 𝓞 F) : F)‖ :=
          norm_pos_iff.mpr ((map_ne_zero φ).mpr ((RingOfIntegers.coe_ne_zero_iff).mpr (hUNeDivNeZero g)))
        calc c0 ≤ Real.exp (Real.log ‖φ ((mvPEqDet g : 𝓞 F) : F)‖) := Real.exp_le_exp.mpr h
          _ = _ := Real.exp_log hpos
      have hCoeffEq_10 : ((M : ℤ) : F) ^ kappa5 N t * ((∑ j, B g.1 i j * y b j : 𝓞 F) : F) =
          ((mvPEqDet g : 𝓞 F) : F) ^ (g.2 i : ℕ) * ((matrixAux_43 g i b : 𝓞 F) : F) := by
        have := congrArg (algebraMap (𝓞 F) F) (hyyAux g i b)
        simpa only [map_mul, map_pow, map_intCast] using this
      have hn := congrArg (fun z : F => ‖φ z‖) hCoeffEq_10
      simp only [map_mul, map_pow, map_intCast, norm_mul, norm_pow, Complex.norm_intCast] at hn
      have hL := norm_embedding_le_house (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F) φ
      have hce : c0 ^ kappa5 N t ≤ ‖φ ((mvPEqDet g : 𝓞 F) : F)‖ ^ (g.2 i : ℕ) :=
        (pow_le_pow_of_le_one hExpPosEq_3.le symbolAux_7 (Fin.is_le (g.2 i))).trans (pow_le_pow_left₀ hExpPosEq_3.le hw _)
      have hAbsOfPosEq : |(M : ℝ)| = M := abs_of_pos (by linarith)
      rw [hAbsOfPosEq] at hn
      have hynAux := norm_nonneg (φ ((matrixAux_43 g i b : 𝓞 F) : F))
      have hQ' : ‖φ ((matrixAux_43 g i b : 𝓞 F) : F)‖ * c0 ^ kappa5 N t ≤ Q := by
        rw [hQ]
        calc ‖φ ((matrixAux_43 g i b : 𝓞 F) : F)‖ * c0 ^ kappa5 N t ≤
              ‖φ ((matrixAux_43 g i b : 𝓞 F) : F)‖ * ‖φ ((mvPEqDet g : 𝓞 F) : F)‖ ^ (g.2 i : ℕ) :=
              mul_le_mul_of_nonneg_left hce hynAux
          _ = (M : ℝ) ^ kappa5 N t * ‖φ (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F)‖ := by rw [hn]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hL.trans hLogEqMulNonneg_2) (pow_nonneg (by linarith) _)
      calc ‖φ ((matrixAux_43 g i b : 𝓞 F) : F)‖ = ‖φ ((matrixAux_43 g i b : 𝓞 F) : F)‖ * (c0 ^ kappa5 N t * E) := by rw [hMulLeJ, mul_one]
        _ = (‖φ ((matrixAux_43 g i b : 𝓞 F) : F)‖ * c0 ^ kappa5 N t) * E := by ring
        _ ≤ Q * E := mul_le_mul_of_nonneg_right hQ' (by linarith)
    have diffExp := logBound_109 (matrixAux_43 g i b) (Q * E) (one_le_mul_of_one_le_of_one_le hQ1Aux hE1) hGenEq
    have hLogEq_98 : Real.log (Q * E) = kappa5 N t * Real.log M + (Real.log N + (Real.log (maxHouse B) +
        (1 + 1 / (8 * (N : ℝ))) * J)) + kappa5 N t * (((d : ℝ) - 1) * modularCard.varLocalHeight (mvPEqDet g)) := by
      have hMr : (0 : ℝ) < (M : ℝ) ^ kappa5 N t := pow_pos (by linarith) _
      have hBe : (0 : ℝ) < maxHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := mul_pos (by linarith) (Real.exp_pos _)
      have hMaxHouseEqMulPos : (0 : ℝ) < N * (maxHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) := mul_pos (by linarith) hBe
      rw [hQ, hE, Real.log_mul (mul_pos hMr hMaxHouseEqMulPos).ne' (Real.exp_pos _).ne', Real.log_mul hMr.ne' hMaxHouseEqMulPos.ne',
        Real.log_pow, Real.log_mul (ne_of_gt (by linarith)) hBe.ne', Real.log_mul (ne_of_gt (by linarith)) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
    rw [hLogEq_98] at diffExp
    have k1A : (kappa5 N t : ℝ) * Real.log M ≤ kappa5 N t * (kappa20 N q t * d * logDiscr_4 F d) :=
      mul_le_mul_of_nonneg_left hMeasureLeAdd (Nat.cast_nonneg _)
    have k2A : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have k3 : Real.log (maxHouse B) ≤ logDiscr_3 B := by rw [hH]; linarith
    have k4 : (1 / (8 * (N : ℝ))) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hMulLeMulOfNonnegRightEq_10 := mul_le_mul_of_nonneg_right k4 hJ0Aux
    have k5 : (1 + 1 / (8 * (N : ℝ))) * J ≤ 2 * J := by linarith
    have k6 : ((d : ℝ) - 1) * modularCard.varLocalHeight (mvPEqDet g) ≤ d * (logDiscr_4 F d + 6 * N * J) :=
      mul_le_mul (by linarith) (hLogDiscrEqBy_3 g) (hValueNonnegEq_5 g) (by positivity)
    have frameA6 := mul_le_mul_of_nonneg_left k6 (Nat.cast_nonneg (kappa5 N t))
    have frame7 : (N : ℝ) ≤ N * logDiscr_3 B := le_mul_of_one_le_right (by positivity) exp149
    have h4 := toNatAux_17 (kappa5 N t * kappa20 N q t * d + kappa5 N t * d) (N + 1) (cardAux_126 _ _ (by omega) (by omega))
    push_cast at h4
    have h5 : ((3 + 6 * N * kappa5 N t * d : ℕ) : ℝ) * J ≤ kappa21 N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.2) hJ0Aux
    push_cast at h5
    linarith
  have hSphereMem : (kappa9 N q t : ℝ) * logIdeal_3 T a - kappa9 N q t * d * J / (4 * ((t : ℝ) + 1)) -
      6 * d * N * kappa8 N q * J ≤ ∑ g, (arithmeticRoth_7 N q t g : ℝ) * Real.log |(Algebra.norm ℤ (mvPEqDet g) : ℝ)| := by
    have hΔ : 24 * (N : ℝ) * (N + 1) ≤ 1 / ((t : ℝ) + 1) * (kappa4 N t : ℝ) := by
      have e : 1 / ((t : ℝ) + 1) * (kappa4 N t : ℝ) = 24 * N * (N + 1) := by
        rw [div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity)]
        unfold kappa4
        push_cast
        ring
      rw [e]
    have hValEqEq : ∑ P : T, ((∑ i, a P.1 i : ℕ) : ℝ) * Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal) ≤
        6 * (d : ℝ) * N * J := by
      exact (Finset.sum_coe_sort T (fun v => ((∑ i, a v i : ℕ) : ℝ) *
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))).trans_le hordAux
    have h1 := hTS N d (kappa4 N t) (kappa9 N q t) (kappa8 N q) (1 / ((t : ℝ) + 1)) J (↥T) (fun P => a P.1)
      (fun P => Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal)) hr2Aux (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by positivity) hJ0Aux (fun P => hlg P.1) hΔ hValEqEq
    have c1 : ∑ P : ↥T, (((∑ i, a P.1 i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal) =
        ∑ v ∈ T, (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Finset.sum_coe_sort T (fun v => (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))
    have c2 : ∑ P : ↥T, max 0 ((kappa9 N q t : ℝ) * (((∑ i, univSup_8 (kappa4 N t) (a P.1) i : ℕ) : ℝ) - 1) - kappa8 N q) *
          (univSup_6 (kappa4 N t) (a P.1) : ℝ) * Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal) =
        ∑ v ∈ T, max 0 ((kappa9 N q t : ℝ) * (((∑ i, univSup_8 (kappa4 N t) (a v) i : ℕ) : ℝ) - 1) - kappa8 N q) *
          (univSup_6 (kappa4 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Finset.sum_coe_sort T (fun v => max 0 ((kappa9 N q t : ℝ) * (((∑ i, univSup_8 (kappa4 N t) (a v) i : ℕ) : ℝ) - 1) -
        kappa8 N q) * (univSup_6 (kappa4 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))
    rw [c1, c2] at h1
    have hex : logIdeal_3 T a = ∑ v ∈ T, (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
      unfold logIdeal_3
      refine Finset.sum_congr rfl fun v hvAux => ?_
      have h2 := ha2Aux v hvAux
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have evalHom6 : ∀ v, (arithmeticRoth_7 N q t (ltSuccOfLe N q t hN1 submoduleZMod_2 a v) : ℝ) = max 0 ((kappa9 N q t : ℝ) *
        (((∑ i, univSup_8 (kappa4 N t) (a v) i : ℕ) : ℝ) - 1) - kappa8 N q) := fun v =>
      mulEqMax (kappa9 N q t) (∑ i, univSup_8 (kappa4 N t) (a v) i) (kappa8 N q)
    have hExteriorPowerMembership : ∑ g, (arithmeticRoth_7 N q t g : ℝ) * Real.log (Ideal.absNorm (idealAux_26 N q t hN1 T submoduleZMod_2 a g)) = ∑ v ∈ T,
        max 0 ((kappa9 N q t : ℝ) * (((∑ i, univSup_8 (kappa4 N t) (a v) i : ℕ) : ℝ) - 1) - kappa8 N q) *
          (univSup_6 (kappa4 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
      calc ∑ g, (arithmeticRoth_7 N q t g : ℝ) * Real.log (Ideal.absNorm (idealAux_26 N q t hN1 T submoduleZMod_2 a g)) = ∑ g, ∑ v ∈ T.filter (fun v => ltSuccOfLe N q t hN1 submoduleZMod_2 a v = g),
            (arithmeticRoth_7 N q t (ltSuccOfLe N q t hN1 submoduleZMod_2 a v) : ℝ) * (univSup_6 (kappa4 N t) (a v) : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [hLogEqFilter g, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v hvAux => ?_
            rw [(Finset.mem_filter.mp hvAux).2]
            ring
        _ = ∑ v ∈ T, (arithmeticRoth_7 N q t (ltSuccOfLe N q t hN1 submoduleZMod_2 a v) : ℝ) * (univSup_6 (kappa4 N t) (a v) : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := Finset.sum_fiberwise T (ltSuccOfLe N q t hN1 submoduleZMod_2 a) _
        _ = _ := Finset.sum_congr rfl fun v _ => by rw [evalHom6 v]
    have hUuImpl : ∑ g, (arithmeticRoth_7 N q t g : ℝ) * Real.log (Ideal.absNorm (idealAux_26 N q t hN1 T submoduleZMod_2 a g)) ≤
        ∑ g, (arithmeticRoth_7 N q t g : ℝ) * Real.log |(Algebra.norm ℤ (mvPEqDet g) : ℝ)| := by
      refine Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [hnorm]
      exact Real.log_le_log (hIdealEqBy_9 g) (le_mul_of_one_le_right (hIdealEqBy_9 g).le (hIdealEq_34 g))
    have e3A : (kappa9 N q t : ℝ) * d * (1 / ((t : ℝ) + 1)) * J / 4 = kappa9 N q t * d * J / (4 * ((t : ℝ) + 1)) := by
      field_simp
    rw [hex]
    linarith
  refine ⟨mvPEqDet, fun x => matrixAux_43 x.1 x.2.1 x.2.2, A, M, ?_⟩
  exact
    { hMNeZero := hByEq_121.ne'
      hOBound_2 := hLogDiscrEqBy_4
      valueNeZero_17 := hUNeDivNeZero
      hSumEqPow := fun g i b => hyyAux g i b
      hUnivEqPow := by
        have h := hPolyEq_7
        push_cast at h
        exact h
      hAddBound_7 := hAddEqBy_40
      hMulBound_6 := fun x => hMatrixEqBy_15 x.1 x.2.1 x.2.2
      hMulBound_10 := hAlgOfSizeEq_7
      mvP4 := hSphereMem }
end Arithmetic.Roth.Subspace
end
end

/- P.M99597 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
variable {IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {naturalAux_49 : ℕ → ℕ}
/-- 要求Computable。 -/
def ComputableCond_28 : Prop :=
  ∀ (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ), Computable B →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => cF p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => kappa30 (kappa29 B cF) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
/-- 由Computable推出Computable。 -/
theorem computableAux_6 : Computable arithmeticRoth_21 :=
  show Computable fun n : ℕ => 4 ^ n * n * (n + 1) from
    coeffMemW (coeffMemW (computableGtPow (computableGtC 4) Computable.id) Computable.id) (coeffEq Computable.id (computableGtC 1))
/-- 由matrixBlockSize推出该结论。 -/
theorem computableGtComputable
    (hComputableGt_5 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsUnitSubmonoidCond p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hComputableGt_6 : Computable fun p : ℕ × ℕ × ℕ => finitePlace_24 p.1 p.2.1 p.2.2)
    (hComputableGt_3 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hComputableGt_4 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (computableAux_143 : Computable naturalAux_49)
    (hH : NumFieldFinrankCond_25 IsUnitSubmonoidCond) (hG : ArithRothCond_7) (hE : ComputableCondArithRoth)
    (h1 : NumFieldFinitePlaceCond_7) (h3 : NumFieldFinrankCond_30 C₃) (he : NumFieldFinrankCond_39 finitePlace_24) (hcb : MatrixMatrixCond_5) (hdm : AbsValMatrixCond_3)
    (hdu : AbsValMaxCond) (hw : NumFieldLinearIndependent_2) (h7 : NumFieldFinrankCond_34 C₇) (hrh : NumFieldSubmodCond_2) (hn : NumFieldSubmodCond_3)
    (hs : NumFieldFinrankCond_52 Cₛ) (hp : NumFieldFinrankCond_42 naturalAux_49) : ComputableComputableCond_3 :=
  ⟨fun p => matrixBlockSize IsUnitSubmonoidCond C₃ finitePlace_24 C₇ Cₛ naturalAux_49 p.1 p.2.1 p.2.2.1 p.2.2.2, arithmeticRoth_21,
    computableGt_11 hComputableGt_5 c₃ hComputableGt_6 hComputableGt_3 hComputableGt_4 computableAux_143 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    computableAux_6, computableCond_4 hH hG hE h1 h3 he hcb hdm hdu hw h7 hrh hn hs hp⟩
/-- 由max推出该结论。 -/
theorem maxPrimrec
    (hComputableGt_5 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsUnitSubmonoidCond p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hComputableGt_6 : Computable fun p : ℕ × ℕ × ℕ => finitePlace_24 p.1 p.2.1 p.2.2)
    (hComputableGt_3 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hComputableGt_4 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (computableAux_143 : Computable naturalAux_49)
    (hH : NumFieldFinrankCond_25 IsUnitSubmonoidCond) (hG : ArithRothCond_7) (hE : ComputableCondArithRoth)
    (h1 : NumFieldFinitePlaceCond_7) (h3 : NumFieldFinrankCond_30 C₃) (he : NumFieldFinrankCond_39 finitePlace_24) (hcb : MatrixMatrixCond_5) (hdm : AbsValMatrixCond_3)
    (hdu : AbsValMaxCond) (hw : NumFieldLinearIndependent_2) (h7 : NumFieldFinrankCond_34 C₇) (hrh : NumFieldSubmodCond_2) (hn : NumFieldSubmodCond_3)
    (hs : NumFieldFinrankCond_52 Cₛ) (hp : NumFieldFinrankCond_42 naturalAux_49) (hF : NumFieldAffineHeightCond_2) : ComputableComputableCond_2 :=
  ⟨fun p => max (matrixBlockSize IsUnitSubmonoidCond C₃ finitePlace_24 C₇ Cₛ naturalAux_49 p.1 p.2.1 p.2.2.1 p.2.2.2) (arithmeticRoth_21 p.1),
    Primrec.nat_max.to_comp.comp
      (computableGt_11 hComputableGt_5 c₃ hComputableGt_6 hComputableGt_3 hComputableGt_4 computableAux_143 Computable.fst (Computable.fst.comp Computable.snd)
        (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (computableAux_6.comp Computable.fst),
    computableCondGtMax hH hG hE h1 h3 he hcb hdm hdu hw h7 hrh hn hs hp hF⟩
/-- 由kappa39推出该结论。 -/
theorem computableGtComputable_2
    (hComputableGt_5 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsUnitSubmonoidCond p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hComputableGt_6 : Computable fun p : ℕ × ℕ × ℕ => finitePlace_24 p.1 p.2.1 p.2.2)
    (hComputableGt_3 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2) (computableAux_143 : Computable naturalAux_49)
    (hH : NumFieldFinrankCond_25 IsUnitSubmonoidCond) (hG : ArithRothCond_7) (hE : ComputableCondCond_2)
    (h1 : NumFieldFinitePlaceCond_7) (h3 : NumFieldFinrankCond_30 C₃) (he : NumFieldFinrankCond_39 finitePlace_24) (hcb : MatrixMatrixCond_5) (hdm : AbsValMatrixCond_3)
    (hdu : AbsValMaxCond) (hw : NumFieldLinearIndependent_2) (h7 : NumFieldFinrankCond_34 C₇) (hp : NumFieldFinrankCond_42 naturalAux_49)
    (hsub : NumFieldSubmodCond_8) : ComputableComputableCond :=
  ⟨fun p => kappa39 IsUnitSubmonoidCond C₃ finitePlace_24 C₇ naturalAux_49 p.1 p.2.1 p.2.2,
    computableGt_11 (Cₛ := fun _ _ _ => 0) hComputableGt_5 c₃ hComputableGt_6 hComputableGt_3 (Computable.const 0) computableAux_143 Computable.fst
      (coeffEq Computable.fst (computableGtC 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd),
    computableCond_2 hH hG hE h1 h3 he hcb hdm hdu hw h7 hp hsub⟩
end Arithmetic.Roth.Subspace
end
end

/- P.M87114 -/
/- 按定义的依赖顺序证明各个 κ 常数可计算。对 κ₁₈ 使用自然数递归。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
section Constants
variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}
/-- 由定义得Computable。 -/
theorem computableGt_78 (hN : Computable N) (ht : Computable t) : Computable fun a => kappa4 (N a) (t a) :=
  (coeffMemW (coeffMemW (coeffMemW (computableGtC 24) hN) (coeffEq hN (computableGtC 1))) (coeffEq ht (computableGtC 1))).of_eq fun _ => rfl
/-- 由定义得Computable。 -/
theorem computableGt_32 (hN : Computable N) (ht : Computable t) : Computable fun a => kappa5 (N a) (t a) :=
  (computableGtPow (computableGt_78 hN ht) (computableGtC 2)).of_eq fun _ => rfl
/-- 由定义得Computable。 -/
theorem computableGt_64 (hN : Computable N) (hq : Computable q) : Computable fun a => kappa6 (N a) (q a) :=
  (coeffEq (Roth.computableLog.comp (coeffMemW (coeffMemW (computableGtC 8) (coeffEq hq (computableGtC 1))) hN)) (computableGtC 1)).of_eq
    fun _ => rfl
/-- 由定义得Computable。 -/
theorem computableGt_88 (hN : Computable N) (hq : Computable q) : Computable fun a => kappa7 (N a) (q a) :=
  have hb := computableGt_64 hN hq
  (coeffEq (coeffEq hN (coeffMemW (coeffEq hb (computableGtC 1)) hN)) hb).of_eq fun _ => rfl
/-- 由定义得Computable。 -/
theorem computableGt_55 (hN : Computable N) (hq : Computable q) : Computable fun a => kappa8 (N a) (q a) :=
  (coeffEq (coeffEq (computableGt_64 hN hq) (coeffMemW (computableGtC 2) (computableGt_88 hN hq))) (computableGtC 4)).of_eq fun _ => rfl
/-- 由定义得Computable。 -/
theorem computableGt_80 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => kappa9 (N a) (q a) (t a) :=
  (coeffMemW (coeffMemW (coeffMemW (computableGtC 16) hN) (computableGt_55 hN hq)) (coeffEq ht (computableGtC 1))).of_eq fun _ => rfl
/-- 由定义得Computable。 -/
theorem computableGt_122 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => kappa10 (N a) (q a) (t a) :=
  (computableGtSub_2 (computableGtPow (computableGtC 4) (computableGt_13 (coeffEq (coeffEq (coeffEq (computableGt_80 hN hq ht) (computableGtC 3))
    (computableGt_64 hN hq)) (computableGtC 1)) (computableGtC 2))) (computableGtC 1)).of_eq fun _ => rfl
/-- 由定义得Computable。 -/
theorem computableGt_66 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t) :
    Computable fun a => kappa11 (N a) (q a) (d a) (t a) :=
  (coeffEq (coeffMemW (coeffMemW (coeffMemW (computableGtC 2) hd) (computableGtPow hN (computableGtC 2)))
    (coeffEq (computableGt_80 hN hq ht) (computableGt_55 hN hq))) (computableGtC 1)).of_eq fun _ => rfl
/-- 由定义得Computable。 -/
theorem computableGt_105 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t) :
    Computable fun a => kappa12 (N a) (q a) (d a) (t a) :=
  have hm := computableGt_122 hN hq ht
  (coeffEq (coeffEq (coeffMemW (coeffMemW (coeffEq (coeffMemW (computableGtC 4) hm) (computableGtC 1)) (coeffEq hm (computableGtC 1)))
    (coeffEq (computableGt_32 hN ht) (computableGtC 1))) (coeffMemW (computableGtC 8) (computableGt_66 hN hq hd ht))) (computableGtC 5)).of_eq
    fun _ => rfl
/-- 由定义得Computable。 -/
theorem computableGt_28 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t) :
    Computable fun a => kappa13 (N a) (q a) (d a) (t a) :=
  (coeffMemW hd (coeffEq (coeffMemW (coeffMemW (coeffEq (computableGt_122 hN hq ht) (computableGtC 1)) hN)
    (coeffEq (computableGt_80 hN hq ht) (computableGt_55 hN hq))) (computableGtC 1))).of_eq fun _ => rfl
/-- 由定义得Computable。 -/
theorem computableGt_85 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t) :
    Computable fun a => kappa14 (N a) (q a) (d a) (t a) :=
  (coeffMemW (coeffMemW hN (coeffEq (computableGt_80 hN hq ht) (computableGt_55 hN hq))) (computableGt_105 hN hq hd ht)).of_eq
    fun _ => rfl
/-- 由定义得Computable。 -/
theorem computableGt_31 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => kappa15 (N a) (q a) (t a) :=
  (coeffMemW (coeffMemW (computableGt_80 hN hq ht) hN) (computableGt_32 hN ht)).of_eq fun _ => rfl
/-- 由定义得Computable。 -/
theorem computableGt_120 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t) :
    Computable fun a => kappa16 (N a) (q a) (d a) (t a) :=
  have hm := computableGt_122 hN hq ht
  have hD := computableGt_85 hN hq hd ht
  (coeffEq (computableGtPow (coeffEq (coeffMemW (computableGtC 2) hD) (computableGtC 2)) (computableGtPow (computableGtC 4) hm)) (coeffMemW (coeffEq hm (computableGtC 1)) hD)).of_eq
    fun _ => rfl
/-- 由定义得Computable。 -/
theorem computableGt_99 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t)
    (hu : Computable u) : Computable fun a => kappa17 (N a) (q a) (d a) (t a) (u a) :=
  have hT := computableGt_105 hN hq hd ht
  have hA := computableGt_66 hN hq hd ht
  (coeffMemW (coeffMemW (coeffMemW hd hN) (coeffEq hu (computableGtC 1)))
    (coeffEq (coeffEq (coeffMemW (coeffMemW (computableGtC 2) hT) (coeffEq (coeffMemW (coeffMemW (computableGtC 2) hA) (computableGt_28 hN hq hd ht))
      (coeffMemW (computableGtC 2) hA))) hT) (coeffMemW (coeffMemW (computableGtC 2) (computableGt_120 hN hq hd ht)) hN))).of_eq fun _ => rfl
/-- 由定义得Computable。 -/
theorem computableGt_22 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => kappa20 (N a) (q a) (t a) :=
  (coeffMemW hq (computableGtPow (coeffEq (computableGt_32 hN ht) (computableGtC 1)) hN)).of_eq fun _ => rfl
/-- 由定义得Computable。 -/
theorem computableGt_54 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t) :
    Computable fun a => kappa21 (N a) (q a) (d a) (t a) :=
  have hA := computableGt_66 hN hq hd ht
  (coeffEq (coeffEq (coeffEq (coeffEq (coeffMemW (coeffMemW (computableGtC 4) hA) (computableGt_28 hN hq hd ht)) (coeffMemW (computableGtC 4) hA))
    (coeffMemW (coeffMemW (computableGt_31 hN hq ht) (computableGt_22 hN hq ht))
      (coeffEq (coeffMemW (coeffMemW (computableGtC 8) hd) hN) (computableGtC 8)))) (coeffMemW (computableGtC 4) hN)) (computableGtC 4)).of_eq fun _ => rfl
end Constants
/-- 用归纳法证明和式恒等式。 -/
theorem addEqRec (N q d t u j : ℕ) : kappa18 N q d t u (j + 1) =
    Nat.rec (motive := fun _ => ℕ) (d * kappa16 N q d t)
      (fun _ x => x + kappa16 N q d t + (d - 1) * (4 * (x + kappa16 N q d t) + 2 + kappa17 N q d t u)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show kappa18 N q d t u (j + 1 + 1) = kappa18 N q d t u (j + 1) + kappa16 N q d t +
      (d - 1) * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u) from rfl, ih]
section Degrees
variable {α : Type} [Primcodable α] {N q d t u j : α → ℕ}
/-- 由定义得Computable。 -/
theorem computableGt_94 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => kappa18 (N a) (q a) (d a) (t a) (u a) (j a) := by
  have hK := computableGt_120 hN hq hd ht
  have hC := computableGt_99 hN hq hd ht hu
  have hstepA : Computable fun x : (α × ℕ) × ℕ × ℕ =>
      x.2.2 + kappa16 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) +
        (d x.1.1 - 1) * (4 * (x.2.2 + kappa16 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1)) + 2 +
          kappa17 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) (u x.1.1)) :=
    have f1 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.1.1 := Computable.fst.comp Computable.fst
    have e2 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    coeffEq (coeffEq e2 (hK.comp f1)) (coeffMemW (computableGtSub_2 (hd.comp f1) (computableGtC 1))
      (coeffEq (coeffEq (coeffMemW (computableGtC 4) (coeffEq e2 (hK.comp f1))) (computableGtC 2)) (hC.comp f1)))
  have hrec := Computable.nat_rec (σ := ℕ) Computable.snd
    (coeffMemW (hd.comp Computable.fst) (hK.comp Computable.fst)) hstepA.to₂
  refine (Computable.nat_casesOn hj (computableGtC 0) hrec.to₂).of_eq fun a => ?_
  generalize j a = n
  cases n with
  | zero => rfl
  | succ n => exact (addEqRec (N a) (q a) (d a) (t a) (u a) n).symm
/-- 由定义得Computable。 -/
theorem computableGt_89 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => kappa19 (N a) (q a) (d a) (t a) (u a) (j a) :=
  (coeffEq (coeffEq (coeffMemW (computableGtC 4) (coeffEq (computableGt_94 hN hq hd ht hu (computableGtSub_2 hj (computableGtC 1)))
    (computableGt_120 hN hq hd ht))) (computableGtC 2)) (computableGt_99 hN hq hd ht hu)).of_eq fun _ => rfl
/-- 由定义得Computable。 -/
theorem computableGt_119 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t)
    (hu : Computable u) : Computable fun a => kappa22 (N a) (q a) (d a) (t a) (u a) :=
  (computableGtPow (coeffEq (coeffEq (coeffEq (coeffEq (coeffEq (coeffEq (coeffEq (coeffEq (coeffEq (coeffEq (coeffEq (coeffEq (coeffEq (coeffEq (coeffEq (coeffEq
    (coeffEq (coeffEq hN hq) hd) ht) hu) (computableGt_122 hN hq ht)) (computableGt_32 hN ht))
    (computableGt_66 hN hq hd ht)) (computableGt_105 hN hq hd ht)) (computableGt_28 hN hq hd ht))
    (computableGt_31 hN hq ht)) (computableGt_85 hN hq hd ht)) (computableGt_120 hN hq hd ht))
    (computableGt_99 hN hq hd ht hu)) (computableGt_94 hN hq hd ht hu (coeffEq hd (computableGtC 1))))
    (computableGt_89 hN hq hd ht hu (coeffEq hd (computableGtC 1)))) (computableGt_54 hN hq hd ht))
    (computableGt_22 hN hq ht)) (computableGtC 10)) (computableGtC 8)).of_eq fun _ => rfl
end Degrees
/-- 由定义得ComputableCond_28。 -/
theorem computableAux_9 : ComputableCond_28 := by
  intro B cF hB hcF
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hk := computableGt_119 hN hq hd ht hu
  exact (coeffEq (coeffEq (coeffMemW (coeffEq (hB.comp (coeffMemW (computableGtC 5) (computableGtPow hk (computableGtC 2)))) (computableGtC 1)) (coeffEq hcF (computableGtC 1)))
    (coeffEq hu (computableGtC 1))) (coeffMemW (coeffMemW (computableGtC 6) (computableGtPow hd (computableGtC 2))) (computableGtPow hN (computableGtC 2)))).of_eq fun _ => rfl
end Arithmetic.Roth.Subspace
end
end

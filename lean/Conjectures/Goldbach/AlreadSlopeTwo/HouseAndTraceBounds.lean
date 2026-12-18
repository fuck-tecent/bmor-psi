import Conjectures.Goldbach.AlreadSlopeTwo.FieldInequality
import Conjectures.Goldbach.AlreadSlopeTwo.WittExponentials

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 由各个共轭绝对值的上界估计代数整数的迹，并控制整系数关系中的变量。 -/

section -- P.M55334
noncomputable section
namespace Arithmetic.AllDegreesForm.AbsLtOneIffHouseSumLeSumHouseTheory
open NumberField Module Arithmetic.AllDegreesForm
variable {F : Type} [Field F] [NumberField F]
/-- 化简后得到 phaseAux s ∅ J = ∏ i ∈ J, s i。 -/ theorem phaseEqProd {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    phaseAux s ∅ J = ∏ i ∈ J, s i := by
  simp [phaseAux]
/-- 给出 |((Algebra.trace ℚ F z : ℚ) : ℝ)| 的上界。 -/ theorem traceLeFinrank (z : F) :
    |((Algebra.trace ℚ F z : ℚ) : ℝ)| ≤ finrank ℚ F * house z := by
  have h : ((Algebra.trace ℚ F z : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ z := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ z) (fun σ => σ z) fun _ => rfl]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F)
  have h2 : |((Algebra.trace ℚ F z : ℚ) : ℝ)| = ‖((Algebra.trace ℚ F z : ℚ) : ℂ)‖ := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rw [h2, h]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun φ _ => norm_embedding_le_house z φ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
/-- 改写后证明代数迹的等式。 -/ theorem zEqTrace {b b' : Fin (finrank ℚ F) → F}
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (z : F) : z = ∑ i, Algebra.trace ℚ F (b' i * z) • b i := by
  have hli : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro α hα j
    have := congrArg (fun x => Algebra.trace ℚ F (b' j * x)) hα
    simpa [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, hb, Finset.sum_ite_eq] using this
  have hspImpl : Submodule.span ℚ (Set.range b) = ⊤ := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hz : z ∈ Submodule.span ℚ (Set.range b) := hspImpl ▸ Submodule.mem_top
  obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hz
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp [Finset.mul_sum, map_sum, map_smul, hb, Finset.sum_ite_eq]
/-- 改写后证明代数迹的等式。 -/ theorem zEqTrace_2 {b b' : Fin (finrank ℚ F) → F}
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (z : F) : z = ∑ i, Algebra.trace ℚ F (z * b i) • b' i := by
  have hb2 : ∀ i j, Algebra.trace ℚ F (b i * b' j) = if i = j then 1 else 0 := fun i j => by
    rw [mul_comm, hb j i]; simp [eq_comm]
  simpa [mul_comm] using zEqTrace hb2 z
/-- 求出 ((phaseAux s ∅ (J.map e) : 𝓞 F) : F) 的等价表达式。 -/ theorem emptyEq {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F) (e : Fin a ↪ Fin r)
    (constantZeroNumberField : ∀ j, s (e j) = sc j) (J : Finset (Fin a)) : ((phaseAux s ∅ (J.map e) : 𝓞 F) : F) = ((phaseAux sc ∅ J : 𝓞 F) : F) := by
  simp [phaseEqProd, Finset.prod_map, constantZeroNumberField]
/-- 求出 ((valueAux s c : 𝓞 F) : F) 的等价表达式。 -/ theorem valueEqPhase {r : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    ((valueAux s c : 𝓞 F) : F) = ∑ J, (c J : F) * ((phaseAux s ∅ J : 𝓞 F) : F) := by
  simp [valueAux]
/-- 改写后证明 Y ((k : F) * v) = k * Y v。 -/ theorem mulEq_517 (Y : F →ₗ[ℚ] ℝ) (k : ℤ) (v : F) : Y ((k : F) * v) = k * Y v := by
  rw [show ((k : F) * v) = (k : ℚ) • v by simp [Rat.smul_def], map_smul, Rat.smul_def]
  simp
/-- 构造满足共轭绝对值条件的 g。 -/ theorem valueLeFinrank {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F) (e : Fin a ↪ Fin r)
    (constantZeroNumberField : ∀ j, s (e j) = sc j) (c : Fin (finrank ℚ F) → Finset (Fin a) → ℤ) (G : ℝ) (hG : 0 < G)
    (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((valueAux sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (Y : F →ₗ[ℚ] ℝ) (ξ : Finset (Fin r) → ℤ) (η : ℝ) (hη : 0 ≤ η)
    (hξ : ∀ J, |(ξ J : ℝ) - Y ((phaseAux s ∅ J : 𝓞 F) : F)| ≤ η) : ∃ g : F, TraceHouseCond (fun i => valueAux sc (c i)) g ∧
      ∀ x : F, |Y x - (Algebra.trace ℚ F (g * x) : ℝ)| ≤ η * (finrank ℚ F ^ 2 * 2 ^ a * 8) * house x := by
  classical
  let n : Fin (finrank ℚ F) → ℤ := fun i => ∑ J, c i J * ξ (J.map e)
  refine ⟨∑ i, (n i : ℚ) • b' i, fun j => ⟨n j, ?_⟩, fun x => ?_⟩
  · simp [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, hb, Finset.sum_ite_eq']
  have hYbEqLam : ∀ i, |Y ((valueAux sc (c i) : 𝓞 F) : F) - n i| ≤ 2 ^ a * (2 * G) * η := by
    intro i
    have h1 : Y ((valueAux sc (c i) : 𝓞 F) : F) - n i = ∑ J, (c i J : ℝ) * (Y ((phaseAux s ∅ (J.map e) : 𝓞 F) : F) - ξ (J.map e)) := by
      rw [valueEqPhase, map_sum]
      simp only [n, Int.cast_sum, Int.cast_mul, mul_sub, Finset.sum_sub_distrib, emptyEq s sc e constantZeroNumberField]
      congr 1
      exact Finset.sum_congr rfl fun J _ => mulEq_517 Y _ _
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ J, |(c i J : ℝ) * (Y ((phaseAux s ∅ (J.map e) : 𝓞 F) : F) - ξ (J.map e))|
        ≤ ∑ _J : Finset (Fin a), 2 * G * η := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul (hc i J) (hξ _) (abs_nonneg _) (by linarith)
      _ = 2 ^ a * (2 * G) * η := by simp [Finset.card_univ]; ring
  have hx := zEqTrace hb x
  have hStarEq_2 : Y x = ∑ i, ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * Y ((valueAux sc (c i) : 𝓞 F) : F) := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Rat.smul_def]
  have htx : ((Algebra.trace ℚ F ((∑ i, (n i : ℚ) • b' i) * x) : ℚ) : ℝ) = ∑ i, ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * n i := by
    rw [Finset.sum_mul, map_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul, Rat.cast_mul, Rat.cast_intCast, mul_comm]
  have hdiff : Y x - (Algebra.trace ℚ F ((∑ i, (n i : ℚ) • b' i) * x) : ℝ) =
      ∑ i, ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * (Y ((valueAux sc (c i) : 𝓞 F) : F) - n i) := by
    rw [hStarEq_2, htx, ← Finset.sum_sub_distrib]
    simp [mul_sub]
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have htermA : ∀ i, |((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * (Y ((valueAux sc (c i) : 𝓞 F) : F) - n i)| ≤ η * (finrank ℚ F * 2 ^ a * 8) * house x := by
    intro i
    rw [abs_mul]
    have ht := (traceLeFinrank (b' i * x)).trans
      (mul_le_mul_of_nonneg_left (house_mul_le _ _) (Nat.cast_nonneg _))
    have hbiAux : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
    have hhx := house_nonneg x
    have coneAux_47 := house_nonneg (b' i)
    calc |((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ)| * |Y ((valueAux sc (c i) : 𝓞 F) : F) - n i|
        ≤ (finrank ℚ F * (4 / G * house x)) * (2 ^ a * (2 * G) * η) := mul_le_mul (ht.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hbiAux hhx) (Nat.cast_nonneg _))) (hYbEqLam i) (abs_nonneg _)
            (by positivity)
      _ = η * (finrank ℚ F * 2 ^ a * 8) * house x := by field_simp; ring
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∑ i, |((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * (Y ((valueAux sc (c i) : 𝓞 F) : F) - n i)|
      ≤ ∑ _i : Fin (finrank ℚ F), η * (finrank ℚ F * 2 ^ a * 8) * house x := Finset.sum_le_sum fun i _ => htermA i
    _ = η * (finrank ℚ F ^ 2 * 2 ^ a * 8) * house x := by simp [Finset.card_univ]; ring
/-- 求出 Algebra.trace ℚ F ((k : F) * v) 的等价表达式。 -/ theorem traceEq_23 (k : ℤ) (v : F) :
    Algebra.trace ℚ F ((k : F) * v) = k * Algebra.trace ℚ F v := by
  rw [show ((k : F) * v) = (k : ℚ) • v by simp [Rat.smul_def], map_smul, smul_eq_mul]
/-- 用归纳法证明 TraceHouseCond (id : 𝓞 F → 𝓞 F) g。 -/ theorem traceRoundMap (g : F)
    (h : ∀ x : 𝓞 F, ∃ m : ℤ, |((Algebra.trace ℚ F (g * x) : ℚ) : ℝ) - m| ≤ 1 / 4) : TraceHouseCond (id : 𝓞 F → 𝓞 F) g := by
  let t : 𝓞 F → ℝ := fun y => ((Algebra.trace ℚ F (g * y) : ℚ) : ℝ)
  have h0 : ∀ y, |t y - round (t y)| ≤ 1 / 4 := fun y => by
    obtain ⟨m, hm⟩ := h y
    exact (round_le _ m).trans hm
  have h2 : ∀ y : 𝓞 F, t (2 * y) = 2 * t y := fun y => by
    simp only [t]
    rw [show g * ((2 * y : 𝓞 F) : F) = ((2 : ℤ) : F) * (g * y) by
      rw [show ((2 * y : 𝓞 F) : F) = ((2 : ℤ) : F) * (y : F) by
        simp only [map_mul, RingOfIntegers.coe_eq_algebraMap, map_ofNat, Int.cast_ofNat]]; ring, traceEq_23]
    push_cast; ring
  have key : ∀ n : ℕ, ∀ y, |t y - round (t y)| ≤ 1 / 4 / 2 ^ n := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      intro y
      have hA := ih (2 * y)
      have hB := h0 y
      rw [h2] at hA
      have hMatBd : round (2 * t y) = 2 * round (t y) := by
        have hlt : |((round (2 * t y) : ℤ) : ℝ) - ((2 * round (t y) : ℤ) : ℝ)| < 1 := by
          have : (1 : ℝ) / 4 / 2 ^ n ≤ 1 / 4 := by
            apply div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
          push_cast
          calc |((round (2 * t y) : ℤ) : ℝ) - 2 * round (t y)|
              = |(2 * t y - 2 * round (t y)) - (2 * t y - round (2 * t y))| := by ring_nf
            _ ≤ |2 * t y - 2 * round (t y)| + |2 * t y - round (2 * t y)| := abs_sub _ _
            _ = 2 * |t y - round (t y)| + |2 * t y - round (2 * t y)| := by
                rw [← mul_sub, abs_mul, abs_two]
            _ < 1 := by linarith
        have h' : |round (2 * t y) - 2 * round (t y)| < 1 := by exact_mod_cast hlt
        exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h')
      rw [hMatBd] at hA
      push_cast at hA
      rw [← mul_sub, abs_mul, abs_two] at hA
      rw [pow_succ, ← div_div]
      linarith
  intro x
  refine ⟨round (t x), ?_⟩
  have hz : |t x - round (t x)| = 0 := by
    by_contra hNeA
    have hpos : 0 < |t x - round (t x)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hNeA)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 : ℝ) / 2 < 1)
    have := key n x
    have h4 : (1 : ℝ) / 4 / 2 ^ n ≤ (1 / 2) ^ n := by
      rw [one_div_pow, div_div]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (n := n) (by norm_num)])
    linarith
  have : t x = round (t x) := by linarith [abs_eq_zero.1 hz]
  have h5 : ((Algebra.trace ℚ F (g * x) : ℚ) : ℝ) = ((round (t x) : ℤ) : ℝ) := this
  exact_mod_cast h5
/-- 以 (∑ k, |(n k : ℝ)|) * η 为上界。 -/ theorem tracePhase {r : ℕ} (s : Fin r → 𝓞 F) (g : F) (ξ : Finset (Fin r) → ℤ) (η : ℝ)
    (hξ : ∀ J, |((Algebra.trace ℚ F (g * (phaseAux s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤ η)
    {κ : Type} [Fintype κ] (n : κ → ℤ) (K : κ → Finset (Fin r)) :
    |((Algebra.trace ℚ F (g * ∑ k, (n k : F) * (phaseAux s ∅ (K k) : 𝓞 F)) : ℚ) : ℝ) -
      ((∑ k, n k * ξ (K k) : ℤ) : ℝ)| ≤ (∑ k, |(n k : ℝ)|) * η := by
  have he : ((Algebra.trace ℚ F (g * ∑ k, (n k : F) * (phaseAux s ∅ (K k) : 𝓞 F)) : ℚ) : ℝ) - ((∑ k, n k * ξ (K k) : ℤ) : ℝ) = ∑ k, (n k : ℝ) *
        (((Algebra.trace ℚ F (g * (phaseAux s ∅ (K k) : 𝓞 F)) : ℚ) : ℝ) - ξ (K k)) := by
    rw [Finset.mul_sum, map_sum]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_left_comm, traceEq_23]
    push_cast
    ring
  rw [he, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hξ _) (abs_nonneg _)
/-- 化简后得到 TraceHouseCond b (∑ i, (m i : ℚ) • b' i)。 -/ theorem sumMulSmulMulAssoc {b : Fin (finrank ℚ F) → 𝓞 F} {b' : Fin (finrank ℚ F) → F}
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i = j then 1 else 0)
    (m : Fin (finrank ℚ F) → ℤ) : TraceHouseCond b (∑ i, (m i : ℚ) • b' i) := fun j =>
  ⟨m j, by simp [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, hb, Finset.sum_ite_eq']⟩
/-- 逐点验证 house (q : F) = |(q : ℝ)|。 -/ theorem houseEq_6 (q : ℚ) : house (q : F) = |(q : ℝ)| := by
  have h : canonicalEmbedding F (q : F) = fun _ => ((q : ℝ) : ℂ) := funext fun φ => by simp [canonicalEmbedding.apply_at]
  rw [house, h, pi_norm_const, Complex.norm_real, Real.norm_eq_abs]
/-- 逐步推得 house (q • x) ≤ |(q : ℝ)| * house x。 -/ theorem houseBound_15 (q : ℚ) (x : F) : house (q • x) ≤ |(q : ℝ)| * house x := by
  rw [Rat.smul_def]
  exact (house_mul_le _ _).trans (by rw [houseEq_6])
/-- 清除分母后证明共轭绝对值的等式。 -/ theorem valueGt_2 {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F) (e : Fin a ↪ Fin r)
    (constantZeroNumberField : ∀ j, s (e j) = sc j) (k : Fin r) (hk : ∀ j, e j ≠ k)
    (c : Fin (finrank ℚ F) → Finset (Fin a) → ℤ) (G : ℝ) (hG : 0 < G)
    (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((valueAux sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (tendsto16 : ∀ i, house ((valueAux sc (c i) : 𝓞 F) : F) ≤ 2 * G)
    (Y : F →ₗ[ℚ] ℝ) (ξ : Finset (Fin r) → ℤ) (η C : ℝ) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hξ : ∀ J, |(ξ J : ℝ) - Y ((phaseAux s ∅ J : 𝓞 F) : F)| ≤ η) (h : F)
    (hh : ∀ x : F, |Y x - (Algebra.trace ℚ F (h * x) : ℝ)| ≤ η * C * house x) : HouseFinrankCond (fun i => valueAux sc (c i)) ((s k : F) * h)
      (η * (8 * finrank ℚ F * (2 ^ a + C * house ((s k : 𝓞 F) : F)))) := by
  classical
  let m : Fin (finrank ℚ F) → ℤ := fun i => ∑ J, c i J * ξ (insert k (J.map e))
  refine ⟨∑ i, (m i : ℚ) • b' i, sumMulSmulMulAssoc hb m, ?_⟩
  have hsk := house_nonneg ((s k : 𝓞 F) : F)
  have hmono : ∀ J : Finset (Fin a), ((phaseAux s ∅ (insert k (J.map e)) : 𝓞 F) : F) = (s k : F) * ((phaseAux sc ∅ J : 𝓞 F) : F) := by
    intro J
    have hKLeJ : k ∉ J.map e := by
      simp only [Finset.mem_map]; rintro ⟨j, _, hj⟩; exact hk j hj
    simp [phaseEqProd, Finset.prod_insert hKLeJ, Finset.prod_map, constantZeroNumberField]
  have hSgEqSm : ∀ i, |Y ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F)) - m i| ≤ 2 ^ a * (2 * G) * η := by
    intro i
    have h1 : Y ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F)) - m i = ∑ J, (c i J : ℝ) *
        (Y ((phaseAux s ∅ (insert k (J.map e)) : 𝓞 F) : F) - ξ (insert k (J.map e))) := by
      rw [valueEqPhase, Finset.mul_sum, map_sum]
      simp only [m, Int.cast_sum, Int.cast_mul, mul_sub, Finset.sum_sub_distrib, hmono]
      congr 1
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [mul_left_comm, mulEq_517]
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ J, |(c i J : ℝ) * (Y ((phaseAux s ∅ (insert k (J.map e)) : 𝓞 F) : F) - ξ (insert k (J.map e)))|
        ≤ ∑ _J : Finset (Fin a), 2 * G * η := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul (hc i J) (hξ _) (abs_nonneg _) (by linarith)
      _ = 2 ^ a * (2 * G) * η := by simp [Finset.card_univ]; ring
  have hT : ∀ i, |((Algebra.trace ℚ F ((s k : F) * h * ((valueAux sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) - m i|
      ≤ 2 * G * η * (2 ^ a + C * house ((s k : 𝓞 F) : F)) := by
    intro i
    have h2 := hh ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F))
    have h3 : house ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F)) ≤ house ((s k : 𝓞 F) : F) * (2 * G) :=
      (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left (tendsto16 i) hsk)
    rw [show (s k : F) * h * ((valueAux sc (c i) : 𝓞 F) : F) = h * ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F)) by ring]
    calc _ ≤ |((Algebra.trace ℚ F (h * ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F))) : ℚ) : ℝ) - Y ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F))| +
          |Y ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F)) - m i| := abs_sub_le _ _ _
      _ ≤ η * C * (house ((s k : 𝓞 F) : F) * (2 * G)) + 2 ^ a * (2 * G) * η := by
          rw [abs_sub_comm]
          exact add_le_add (h2.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hη hC))) (hSgEqSm i)
      _ = 2 * G * η * (2 ^ a + C * house ((s k : 𝓞 F) : F)) := by ring
  have hexpAux := zEqTrace_2 hb ((s k : F) * h)
  have hdiff : (s k : F) * h - ∑ i, (m i : ℚ) • b' i = ∑ i, (Algebra.trace ℚ F ((s k : F) * h * ((valueAux sc (c i) : 𝓞 F) : F)) - m i) • b' i := by
    conv_lhs => rw [hexpAux]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  rw [hdiff]
  refine (house_sum_le_sum_house _ _).trans ?_
  have htermA : ∀ i, house ((Algebra.trace ℚ F ((s k : F) * h * ((valueAux sc (c i) : 𝓞 F) : F)) - m i) •
      b' i) ≤ η * (8 * (2 ^ a + C * house ((s k : 𝓞 F) : F))) := by
    intro i
    refine (houseBound_15 _ _).trans ?_
    rw [show (((Algebra.trace ℚ F ((s k : F) * h * ((valueAux sc (c i) : 𝓞 F) : F)) - m i : ℚ) : ℝ)) =
      ((Algebra.trace ℚ F ((s k : F) * h * ((valueAux sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) - m i by push_cast; rfl]
    have hbiAux : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
    calc _ ≤ (2 * G * η * (2 ^ a + C * house ((s k : 𝓞 F) : F))) * (4 / G) := mul_le_mul (hT i) hbiAux (house_nonneg _) (by positivity)
      _ = η * (8 * (2 ^ a + C * house ((s k : 𝓞 F) : F))) := by field_simp; ring
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∑ i, house ((Algebra.trace ℚ F ((s k : F) * h * ((valueAux sc (c i) : 𝓞 F) : F)) - m i) • b' i)
      ≤ ∑ _i : Fin (finrank ℚ F), η * (8 * (2 ^ a + C * house ((s k : 𝓞 F) : F))) := Finset.sum_le_sum fun i _ => htermA i
    _ = _ := by simp [Finset.card_univ]; ring
/-- 逐步推得 HouseFinrankCond b x ε'。 -/ theorem arithmeticAllDegreesForm_37 {ι : Type} {b : ι → 𝓞 F} {x : F} {ε ε' : ℝ} (h : HouseFinrankCond b x ε)
    (hε : ε ≤ ε') : HouseFinrankCond b x ε' := by
  obtain ⟨g, hg, hx⟩ := h
  exact ⟨g, hg, hx.trans hε⟩
/-- 用归纳法证明 TraceHouseCond b (∑ g ∈ t, g) 等条件。 -/ theorem sumMemCard {ι : Type} {b : ι → 𝓞 F} (s' : F) (ε : ℝ) (t : Finset F)
    (ht : ∀ g ∈ t, TraceHouseCond b g ∧ HouseFinrankCond b (s' * g) ε) : TraceHouseCond b (∑ g ∈ t, g) ∧ HouseFinrankCond b (s' * ∑ g ∈ t, g) (t.card * ε) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨fun i => ⟨0, by simp⟩, 0, fun i => ⟨0, by simp⟩, by simpa using (house_intCast (K := F) 0).le⟩
  | insert g t hgt ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => ht x (Finset.mem_insert_of_mem hx)
    obtain ⟨hg1, hg2⟩ := ht g (Finset.mem_insert_self g t)
    rw [Finset.sum_insert hgt, Finset.card_insert_of_notMem hgt]
    refine ⟨fun i => ?_, ?_⟩
    · obtain ⟨m, hm⟩ := hg1 i
      obtain ⟨m', hm'⟩ := h1 i
      exact ⟨m + m', by rw [add_mul, map_add, hm, hm']; push_cast; ring⟩
    · obtain ⟨u, hu, hu'⟩ := hg2
      obtain ⟨u', hu2, hMulInvEq⟩ := h2
      refine ⟨u + u', fun i => ?_, ?_⟩
      · obtain ⟨m, hm⟩ := hu i
        obtain ⟨m', hm'⟩ := hu2 i
        exact ⟨m + m', by rw [add_mul, map_add, hm, hm']; push_cast; ring⟩
      · rw [show s' * (g + ∑ x ∈ t, x) - (u + u') = (s' * g - u) + (s' * ∑ x ∈ t, x - u') by ring]
        refine (house_add_le _ _).trans ?_
        push_cast
        linarith
/-- 给出 house ((phaseAux t ∅ J : 𝓞 F) : F) 的上界。 -/ theorem houseLePow {m : ℕ} (t : Fin m → 𝓞 F) (B : ℝ) (hB : 1 ≤ B)
    (ht : ∀ i, house ((t i : 𝓞 F) : F) ≤ B) (J : Finset (Fin m)) : house ((phaseAux t ∅ J : 𝓞 F) : F) ≤ B ^ m := by
  classical
  have h1 : house ((phaseAux t ∅ J : 𝓞 F) : F) ≤ B ^ J.card := by
    rw [phaseEqProd]
    induction J using Finset.induction_on with
    | empty => simpa using (house_intCast (K := F) 1).le
    | insert i J hIMemRange ih =>
      rw [Finset.prod_insert hIMemRange, Finset.card_insert_of_notMem hIMemRange, pow_succ']
      push_cast
      exact (house_mul_le _ _).trans (mul_le_mul (ht i) (by simpa using ih) (house_nonneg _)
        (by linarith))
  exact h1.trans (pow_le_pow_right₀ hB (by simpa using J.card_le_univ))
end Arithmetic.AllDegreesForm.AbsLtOneIffHouseSumLeSumHouseTheory
end
end

section -- P.M44580
noncomputable section
namespace Arithmetic.AllDegreesForm.AbsLtOneIffHouseSumLeSumHouseTheory
open NumberField Module Arithmetic.AllDegreesForm
variable {F : Type} [Field F] [NumberField F]
/-- 逐点验证和式的等式。 -/ theorem ringOfIntegersEqZero {r : ℕ} (s : Fin r → 𝓞 F) (x : Finset (Fin r) → ℝ)
    (hx : ∀ φ : F →+* ℂ, ∑ J, (x J : ℂ) * phaseAux (fun i => φ (s i)) ∅ J = 0)
    (i : Free.ChooseBasisIndex ℤ (𝓞 F)) : ∑ J, ((RingOfIntegers.basis F).repr (phaseAux s ∅ J) i : ℝ) * x J = 0 := by
  classical
  set ω := RingOfIntegers.basis F
  set bQ := integralBasis F
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, ← Module.finrank_eq_card_basis bQ]
  let e : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  let E := Algebra.embeddingsMatrixReindex ℚ ℂ bQ e
  have hE : E.det ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis ℚ bQ
    have := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bQ e
    rw [h0, zero_pow two_ne_zero] at this
    exact (map_eq_zero _).1 this
  let v : Free.ChooseBasisIndex ℤ (𝓞 F) → ℂ := fun k => ∑ J, ((ω.repr (phaseAux s ∅ J) k : ℤ) : ℂ) * (x J : ℂ)
  have hvAux : Matrix.vecMul v E = 0 := by
    funext j
    have hφ := hx ((e j : F →ₐ[ℚ] ℂ) : F →+* ℂ)
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, E, Algebra.embeddingsMatrixReindex,
      Algebra.embeddingsMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_symm, v]
    rw [← hφ]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hJA : ((phaseAux s ∅ J : 𝓞 F) : F) = ∑ k, ((ω.repr (phaseAux s ∅ J) k : ℤ) : F) * (bQ k) := by
      conv_lhs => rw [← ω.sum_repr (phaseAux s ∅ J)]
      simp [bQ, integralBasis_apply, zsmul_eq_mul]
      rfl
    have hPhaseEq : phaseAux (fun i => (e j : F →ₐ[ℚ] ℂ) (s i : F)) ∅ J = (e j : F →ₐ[ℚ] ℂ) ((phaseAux s ∅ J : 𝓞 F) : F) := by
      simp [phaseEqProd, map_prod]
    simp only [RingHom.coe_coe] at hPhaseEq ⊢
    rw [hPhaseEq, hJA, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_intCast, Equiv.refl_symm, Equiv.refl_apply]
    ring
  have hv0Aux := Matrix.eq_zero_of_vecMul_eq_zero hE hvAux
  have hviImpl : v i = 0 := congrFun hv0Aux i
  have : ((∑ J, ((ω.repr (phaseAux s ∅ J) i : ℤ) : ℝ) * x J : ℝ) : ℂ) = 0 := by
    rw [← hviImpl]; push_cast; rfl
  exact_mod_cast this
/-- 求出 ₗ[ℚ] ℝ, ∀ x : 𝓞 F, Y (x : F) 的等价表达式。 -/ theorem ringOfIntegersEq (y : Free.ChooseBasisIndex ℤ (𝓞 F) → ℝ) :
    ∃ Y : F →ₗ[ℚ] ℝ, ∀ x : 𝓞 F, Y (x : F) = ∑ i, y i * ((RingOfIntegers.basis F).repr x i : ℝ) := by
  refine ⟨∑ i, y i • ((Algebra.linearMap ℚ ℝ).comp ((integralBasis F).coord i)), fun x => ?_⟩
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, Basis.coord_apply, smul_eq_mul, RingOfIntegers.coe_eq_algebraMap, integralBasis_repr_apply]
  simp
/-- 改写后证明与Y有关的存在性结论。 -/ theorem mEq_22 (I : AddSubgroup (𝓞 F)) (x₀ : 𝓞 F) (hx₀ : x₀ ∉ I) :
    ∃ Y : F →ₗ[ℚ] ℝ, (∀ x ∈ I, ∃ m : ℤ, Y (x : F) = m) ∧ ¬ ∃ m : ℤ, Y (x₀ : F) = m := by
  classical
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x₀ : 𝓞 F ⧸ I)) (mt (QuotientAddGroup.eq_zero_iff x₀).1 hx₀)
  let ψ : 𝓞 F →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' I)
  choose q hq using fun i => QuotientAddGroup.mk_surjective (ψ (RingOfIntegers.basis F i))
  obtain ⟨Y, hY⟩ := ringOfIntegersEq (F := F) (fun i => (q i : ℝ))
  let v : 𝓞 F → ℚ := fun x => ∑ i, q i * ((RingOfIntegers.basis F).repr x i : ℚ)
  have topAux_64 : ∀ x : 𝓞 F, Y (x : F) = (v x : ℝ) := fun x => by
    rw [hY]; simp [v]
  have key : ∀ x : 𝓞 F, ψ x = (QuotientAddGroup.mk' _ : ℚ →+ AddCircle (1 : ℚ)) (v x) := by
    intro x
    conv_lhs => rw [← (RingOfIntegers.basis F).sum_repr x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, ← hq i, mul_comm, ← zsmul_eq_mul, map_zsmul]
    rfl
  have hint : ∀ x : 𝓞 F, ψ x = 0 ↔ ∃ m : ℤ, Y (x : F) = m := by
    intro x
    rw [key, topAux_64]
    change ((v x : ℚ) : AddCircle (1 : ℚ)) = 0 ↔ _
    rw [AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [← hn]; simp⟩
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have : (v x : ℝ) = ((m : ℚ) : ℝ) := by rw [hm]; simp
      rw [Rat.cast_injective this]; simp
  refine ⟨Y, fun x hx => (hint x).1 ?_, fun h => hχ ((hint x₀).2 h)⟩
  change χ (QuotientAddGroup.mk' I x) = 0
  rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff x).2 hx, map_zero]
/-- 用反证法证明 NumFieldLiftValueHouseData s Λ。 -/ theorem ringOfIntegersBasis {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F)
    (e : Fin a ↪ Fin r) (constantZeroNumberField : ∀ j, s (e j) = sc j) (c : Fin (finrank ℚ F) → Finset (Fin a) → ℤ)
    (G : ℝ) (hG : 0 < G) (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((valueAux sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (expAux_163 C ThetaHeightBounds Λ : ℝ) (hValuePos_40 : 0 < expAux_163) (hC : 0 ≤ C)
    (housePhase : ∀ J, house ((phaseAux s ∅ J : 𝓞 F) : F) ≤ ThetaHeightBounds)
    (polynomialPadicAlgCl_2 : ∀ (Y : F →ₗ[ℚ] ℝ) (ξ : Finset (Fin r) → ℤ) (η : ℝ), 0 ≤ η → η ≤ expAux_163 →
      (∀ J, |(ξ J : ℝ) - Y ((phaseAux s ∅ J : 𝓞 F) : F)| ≤ η) → ∃ h : F, TraceHouseCond (id : 𝓞 F → 𝓞 F) h ∧
        ∀ x : F, |Y x - (Algebra.trace ℚ F (h * x) : ℝ)| ≤ η * C * house x)
    (finsuppSingle_53 : expAux_163 * (1 + C * ThetaHeightBounds) < 1) (hKC : MatrixMulVecCond)
    (realAux_47 : ((2 : ℝ) ^ r) ^ 2 / expAux_163 ≤ Real.exp Λ) (finrankAux_24 : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ) : NumFieldLiftValueHouseData s Λ := by
  classical
  set ω := RingOfIntegers.basis F with hω
  have hrepr : ∀ (c : Finset (Fin r) → ℤ) i, ω.repr (valueAux s c) i = ∑ J, c J * ω.repr (phaseAux s ∅ J) i := by
    intro c i
    simp only [valueAux, phaseEqProd, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, ← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  have hzeroA : ∀ c : Finset (Fin r) → ℤ, (∀ i, ∑ J, c J * ω.repr (phaseAux s ∅ J) i = 0) → valueAux s c = 0 := by
    intro c h
    refine (LinearEquiv.map_eq_zero_iff ω.repr).1 (Finsupp.ext fun i => ?_)
    rw [hrepr, h i, Finsupp.coe_zero, Pi.zero_apply]
  have hTraceEq_11 : ∀ (h : F) (c : Finset (Fin r) → ℤ), Algebra.trace ℚ F (h * ((valueAux s c : 𝓞 F) : F)) =
      ∑ J, (c J : ℚ) * Algebra.trace ℚ F (h * (phaseAux s ∅ J : 𝓞 F)) := by
    intro h c
    rw [valueEqPhase, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, traceEq_23]
  let mat52 : Finset (Fin r) ≃ Fin (2 ^ r) := Fintype.equivFinOfCardEq (by simp)
  let eι := Fintype.equivFin (Free.ChooseBasisIndex ℤ (𝓞 F))
  let M : Matrix (Fin (Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)))) (Fin (2 ^ r)) ℤ := Matrix.of fun i j => ω.repr (phaseAux s ∅ (mat52.symm j)) (eι.symm i)
  have hmul : ∀ k : Fin (2 ^ r) → ℤ, M.mulVec k = 0 → valueAux s (k ∘ mat52) = 0 := by
    intro k hk
    refine hzeroA _ fun i => ?_
    have h1 := congrFun hk (eι i)
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Equiv.symm_apply_apply, Pi.zero_apply] at h1
    rw [← h1, ← Equiv.sum_comp mat52]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp [mul_comm]
  have hK := hKC (Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F))) (2 ^ r) M expAux_163 hValuePos_40 (by
    intro ξ y hGt_13 k hk
    obtain ⟨Y, hY⟩ := ringOfIntegersEq (fun i => y (eι i))
    have hAddEqZero_10 : ∀ J, Y ((phaseAux s ∅ J : 𝓞 F) : F) = ∑ i', y i' * (M i' (mat52 J) : ℝ) := by
      intro J
      rw [hY, ← Equiv.sum_comp eι]
      simp [M, hω]
    obtain ⟨h, hSubalgebraEqMulLeMulOfNonnegRight, hLogEqBy_16⟩ := polynomialPadicAlgCl_2 Y (ξ ∘ mat52) expAux_163 hValuePos_40.le le_rfl (fun J => by
      rw [hAddEqZero_10]; exact hGt_13 (mat52 J))
    choose m hm using fun J => hSubalgebraEqMulLeMulOfNonnegRight (phaseAux s ∅ J)
    have heq : ∀ J, ξ (mat52 J) = m J := by
      intro J
      have h1 := hLogEqBy_16 ((phaseAux s ∅ J : 𝓞 F) : F)
      have h2 : |(ξ (mat52 J) : ℝ) - Y ((phaseAux s ∅ J : 𝓞 F) : F)| ≤ expAux_163 := by
        rw [hAddEqZero_10]; exact hGt_13 (mat52 J)
      have h3 : ((Algebra.trace ℚ F (h * ((phaseAux s ∅ J : 𝓞 F) : F)) : ℚ) : ℝ) = (m J : ℝ) := by
        have := hm J; simp only [id] at this; rw [this]; simp
      rw [h3] at h1
      have h4 : expAux_163 * C * house ((phaseAux s ∅ J : 𝓞 F) : F) ≤ expAux_163 * C * ThetaHeightBounds :=
        mul_le_mul_of_nonneg_left (housePhase J) (by positivity)
      have h5 : |((ξ (mat52 J) - m J : ℤ) : ℝ)| < 1 := by
        push_cast
        calc |(ξ (mat52 J) : ℝ) - m J|
            = |((ξ (mat52 J) : ℝ) - Y ((phaseAux s ∅ J : 𝓞 F) : F)) + (Y ((phaseAux s ∅ J : 𝓞 F) : F) - m J)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
          _ < 1 := by nlinarith
      have h6Aux : |ξ (mat52 J) - m J| < 1 := by exact_mod_cast h5
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h6Aux)
    have hvAux := hmul k hk
    have ht := hTraceEq_11 h (k ∘ mat52)
    rw [hvAux] at ht
    have h0 : ((0 : 𝓞 F) : F) = 0 := by simp
    rw [h0, mul_zero, map_zero] at ht
    have h7 : ((∑ J, m J * (k ∘ mat52) J : ℤ) : ℚ) = 0 := by
      push_cast
      rw [ht]
      refine Finset.sum_congr rfl fun J _ => ?_
      have := hm J; simp only [id] at this; rw [this]; ring
    have h8Aux : ∑ J, m J * (k ∘ mat52) J = 0 := by exact_mod_cast h7
    rw [dotProduct, ← Equiv.sum_comp mat52, ← h8Aux]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [heq]; rfl)
  have valuationAlgebraMap_5 : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ, ∑ J, (x J : ℂ) * phaseAux (fun i => φ (s i)) ∅ J = 0) →
      ∃ c, valueAux s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ := by
    intro x hx
    obtain ⟨k, hk0Aux, factorialAux_2⟩ := hK (x ∘ mat52.symm) (fun i => by
      have h1 := ringOfIntegersEqZero s x hx (eι.symm i)
      rw [← h1, ← Equiv.sum_comp mat52]
      refine Finset.sum_congr rfl fun J _ => ?_
      simp [M, mul_comm, hω])
    refine ⟨k ∘ mat52, hmul k hk0Aux, fun J => ?_⟩
    have h1 := factorialAux_2 (mat52 J)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
    refine h1.trans (le_trans ?_ realAux_47)
    push_cast
    rfl
  have hvadd : ∀ c c' : Finset (Fin r) → ℤ, valueAux s (c + c') = valueAux s c + valueAux s c' := by
    intro c c'
    simp [valueAux, add_mul, Finset.sum_add_distrib]
  have carrier18 : ∀ x : 𝓞 F, ∃ c, valueAux s c = x := by
    let V : (Finset (Fin r) → ℤ) →+ 𝓞 F :=
      { toFun := fun c => valueAux s c
        map_zero' := by simp [valueAux]
        map_add' := hvadd }
    intro x₀
    by_contra hno
    have hx₀ : x₀ ∉ V.range := fun ⟨c, hc⟩ => hno ⟨c, hc⟩
    obtain ⟨Y, isSymmAux_36, hStarEq_2⟩ := mEq_22 V.range x₀ hx₀
    have hmono : ∀ J, phaseAux s ∅ J ∈ V.range := fun J => ⟨Pi.single J 1, by
      simp [V, valueAux, Pi.single_apply]⟩
    choose ξ hξ using fun J => isSymmAux_36 _ (hmono J)
    obtain ⟨h, hSubalgebraEqMulLeMulOfNonnegRight, hLogEqBy_16⟩ := polynomialPadicAlgCl_2 Y ξ 0 le_rfl hValuePos_40.le (fun J => by rw [hξ J]; simp)
    obtain ⟨m, hm⟩ := hSubalgebraEqMulLeMulOfNonnegRight x₀
    refine hStarEq_2 ⟨m, ?_⟩
    have h1 := hLogEqBy_16 (x₀ : F)
    rw [zero_mul, zero_mul] at h1
    have h2 := abs_nonpos_iff.1 h1
    simp only [id] at hm
    rw [hm] at h2
    push_cast at h2
    linarith
  refine ⟨fun x => ?_, valuationAlgebraMap_5⟩
  let q : Fin (finrank ℚ F) → ℝ := fun i => ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ)
  let P : Fin (finrank ℚ F) → Finset (Fin r) → ℝ := fun i J => ∑ J', if J'.map e = J then (c i J' : ℝ) else 0
  let X : Finset (Fin r) → ℝ := fun J => ∑ i, q i * P i J
  have hPc : ∀ i J, ((P i J : ℝ) : ℂ) = ∑ J', if J'.map e = J then (c i J' : ℂ) else 0 := by
    intro i J
    simp only [P]
    push_cast
    refine Finset.sum_congr rfl fun J' _ => ?_
    split_ifs <;> simp
  have hAevalEq_9 : ∀ i (w : Finset (Fin r) → ℂ), ∑ J, ((P i J : ℝ) : ℂ) * w J = ∑ J', (c i J' : ℂ) * w (J'.map e) := by
    intro i w
    simp_rw [hPc, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    simp [ite_mul, Finset.sum_ite_eq]
  have hPle : ∀ i J, |P i J| ≤ 2 * G := by
    intro i J
    by_cases hJA : ∃ J' : Finset (Fin a), J'.map e = J
    · obtain ⟨J', rfl⟩ := hJA
      have : P i (J'.map e) = c i J' := by
        simp only [P]
        rw [Finset.sum_eq_single J']
        · simp
        · intro labOfApply _ hNeA; simp [Finset.map_inj, hNeA]
        · simp
      rw [this]; exact hc i J'
    · push_neg at hJA
      have : P i J = 0 := Finset.sum_eq_zero fun J' _ => by simp [hJA J']
      rw [this, abs_zero]; linarith
  obtain ⟨c₀, hc₀⟩ := carrier18 x
  have hPhaseEq : ∀ (φ : F →+* ℂ) J, phaseAux (fun i => φ (s i)) ∅ J = φ ((phaseAux s ∅ J : 𝓞 F) : F) := by
    intro φ J; simp [phaseEqProd, map_prod]
  have hrel : ∀ φ : F →+* ℂ, ∑ J, (((X J - c₀ J : ℝ)) : ℂ) * phaseAux (fun i => φ (s i)) ∅ J = 0 := by
    intro φ
    simp_rw [hPhaseEq]
    push_cast
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    have h1 : ∑ J, (c₀ J : ℂ) * φ ((phaseAux s ∅ J : 𝓞 F) : F) = φ (x : F) := by
      rw [← hc₀, valueEqPhase, map_sum]; simp
    rw [h1]
    have h2 : ∀ i, ∑ J, (q i : ℂ) * (((P i J : ℝ) : ℂ) * φ ((phaseAux s ∅ J : 𝓞 F) : F)) = (q i : ℂ) * φ ((valueAux sc (c i) : 𝓞 F) : F) := by
      intro i
      rw [← Finset.mul_sum, hAevalEq_9 i (fun J => φ ((phaseAux s ∅ J : 𝓞 F) : F))]
      congr 1
      rw [valueEqPhase, map_sum]
      refine Finset.sum_congr rfl fun J' _ => ?_
      rw [emptyEq s sc e constantZeroNumberField]; simp
    have h3 : ∑ J, ((X J : ℝ) : ℂ) * φ ((phaseAux s ∅ J : 𝓞 F) : F) = ∑ i, (q i : ℂ) * φ ((valueAux sc (c i) : 𝓞 F) : F) := by
      simp only [X]
      push_cast
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => h2 i
    rw [h3]
    conv_rhs => rw [zEqTrace hb (x : F)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Rat.smul_def, q]
  obtain ⟨c₁, hValueNonneg_66, hc₁⟩ := valuationAlgebraMap_5 (fun J => X J - c₀ J) hrel
  refine ⟨c₀ + c₁, by rw [hvadd, hc₀, hValueNonneg_66, add_zero], fun J => ?_⟩
  have hq : ∀ i, |q i| ≤ finrank ℚ F * (4 / G * house (x : F)) := by
    intro i
    have hbiAux : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
    refine (traceLeFinrank _).trans (mul_le_mul_of_nonneg_left ((house_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hbiAux (house_nonneg _))) (Nat.cast_nonneg _))
  have hX : |X J| ≤ Real.exp Λ * house (x : F) := by
    have hhx := house_nonneg (x : F)
    calc |X J| ≤ ∑ i, |q i * P i J| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (finrank ℚ F), finrank ℚ F * (4 / G * house (x : F)) * (2 * G) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hq i) (hPle i J) (abs_nonneg _) (by positivity)
      _ = 8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) := by
          simp [Finset.card_univ]; field_simp; ring
      _ ≤ Real.exp Λ * house (x : F) := mul_le_mul_of_nonneg_right finrankAux_24 hhx
  have h1 := hc₁ J
  simp only [Pi.add_apply, Int.cast_add]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc |(c₀ J : ℝ) + c₁ J| = |X J - (X J - c₀ J - c₁ J)| := by ring_nf
    _ ≤ |X J| + |X J - c₀ J - c₁ J| := abs_sub _ _
    _ ≤ Real.exp Λ * house (x : F) + Real.exp Λ := add_le_add hX h1
    _ = Real.exp Λ * (1 + house (x : F)) := by ring
/-- 求出 ((phaseAux s ∅ (A ∪ B) : 𝓞 F) : F) 的等价表达式。 -/ theorem phaseEq_2 {r : ℕ} (s : Fin r → 𝓞 F) {A B : Finset (Fin r)} (hAB : Disjoint A B) :
    ((phaseAux s ∅ (A ∪ B) : 𝓞 F) : F) = ((phaseAux s ∅ A : 𝓞 F) : F) * ((phaseAux s ∅ B : 𝓞 F) : F) := by
  simp [phaseEqProd, Finset.prod_union hAB]
/-- 给出 house ((valueAux t c : 𝓞 F) : F) 的上界。 -/ theorem houseBound_25 {r : ℕ} (t : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    house ((valueAux t c : 𝓞 F) : F) ≤ ∑ J, |(c J : ℝ)| * house ((phaseAux t ∅ J : 𝓞 F) : F) := by
  rw [valueEqPhase]
  refine (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, Int.cast_abs]
/-- 构造满足维数条件的 m。 -/ theorem traceLeFinrank_2 {r a₁ a₃ a₄ : ℕ} (s : Fin r → 𝓞 F)
    (sc : Fin a₁ → 𝓞 F) (e₁ : Fin a₁ ↪ Fin r) (chooseBasisIndex_2 : ∀ j, s (e₁ j) = sc j)
    (aevalMemSubmod_2 : Fin a₃ → 𝓞 F) (e₃ : Fin a₃ ↪ Fin r) (chooseBasisIndex_3 : ∀ j, s (e₃ j) = aevalMemSubmod_2 j)
    (tiA : Fin a₄ → 𝓞 F) (e₄ : Fin a₄ ↪ Fin r) (chooseBasisIndex : ∀ j, s (e₄ j) = tiA j)
    (hdisj : ∀ i j, e₁ i ≠ e₄ j) (c : Fin (finrank ℚ F) → Finset (Fin a₁) → ℤ) (G : ℝ)
    (hG : 0 < G) (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((valueAux sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (tendsto16 : ∀ i, house ((valueAux sc (c i) : 𝓞 F) : F) ≤ 2 * G)
    (h : F) (hh : TraceHouseCond (fun i => valueAux sc (c i)) h) (ξ : Finset (Fin r) → ℤ) (η : ℝ)
    (hξ : ∀ J, |((Algebra.trace ℚ F (h * (phaseAux s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤ η)
    (a : 𝓞 F) (ε : ℝ) (integerAux_19 : HouseFinrankCond (id : 𝓞 F → 𝓞 F) ((a : F) * h) ε) (FAux GaloisOrbitLemmas BddDegreeCond_3 : ℝ)
    (hfin : ∀ x : 𝓞 F, ∃ cf, a ∣ x - valueAux aevalMemSubmod_2 cf ∧ ∀ J, |(cf J : ℝ)| ≤ FAux)
    (hHT : ∀ J, house ((phaseAux aevalMemSubmod_2 ∅ J : 𝓞 F) : F) ≤ GaloisOrbitLemmas)
    (hinf : ∀ x : 𝓞 F, ∃ (ci : Fin (finrank ℚ F) → Finset (Fin a₄) → ℤ) (x₁ : 𝓞 F),
      a * x = ∑ i, valueAux tiA (ci i) * valueAux sc (c i) + a * x₁ ∧ house (x₁ : F) ≤ BddDegreeCond_3 ∧
      ∀ i J, |(ci i J : ℝ)| ≤ BddDegreeCond_3 * (1 + house ((a * x : 𝓞 F) : F)))
    (x : 𝓞 F) : ∃ m : ℤ, |((Algebra.trace ℚ F (h * x) : ℚ) : ℝ) - m| ≤ 2 ^ a₃ * FAux * η + finrank ℚ F * 2 ^ a₄ *
        (BddDegreeCond_3 * (1 + (finrank ℚ F * (2 * G) + 2 ^ a₃ * FAux * GaloisOrbitLemmas))) * 2 ^ a₁ * (2 * G) * η + finrank ℚ F * ε * BddDegreeCond_3 := by
  classical
  have hη : 0 ≤ η := (abs_nonneg _).trans (hξ ∅)
  have hunitAux_5 : 0 ≤ BddDegreeCond_3 := by
    obtain ⟨_, x₁, _, hx₁, _⟩ := hinf 0
    exact (house_nonneg _).trans hx₁
  have hBf : 0 ≤ FAux := by
    obtain ⟨cf, _, hcf⟩ := hfin 0
    exact (abs_nonneg _).trans (hcf ∅)
  have hHouseNonnegEq : 0 ≤ GaloisOrbitLemmas := (house_nonneg _).trans (hHT ∅)
  let q : Fin (finrank ℚ F) → ℚ := fun i => Algebra.trace ℚ F (b' i * (x : F))
  let x' : 𝓞 F := x - ∑ i, ⌊q i⌋ • valueAux sc (c i)
  have hValueEq_9 : ((x' : 𝓞 F) : F) = (x : F) - ∑ i, ((⌊q i⌋ : ℤ) : ℚ) • ((valueAux sc (c i) : 𝓞 F) : F) := by
    simp [x', Rat.smul_def]
  have hValueEq_2 : ((x' : 𝓞 F) : F) = ∑ i, (q i - ⌊q i⌋ : ℚ) • ((valueAux sc (c i) : 𝓞 F) : F) := by
    rw [hValueEq_9]
    conv_lhs => enter [1]; rw [zEqTrace hb (x : F)]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  have hLogHeightEq_11 : house ((x' : 𝓞 F) : F) ≤ finrank ℚ F * (2 * G) := by
    rw [hValueEq_2]
    refine (house_sum_le_sum_house _ _).trans ?_
    calc ∑ i, house ((q i - ⌊q i⌋ : ℚ) • ((valueAux sc (c i) : 𝓞 F) : F))
        ≤ ∑ _i : Fin (finrank ℚ F), 2 * G := by
          refine Finset.sum_le_sum fun i _ => (houseBound_15 _ _).trans ?_
          have h0 : (q i - ⌊q i⌋ : ℚ) = Int.fract (q i) := rfl
          have h1 : |((q i - ⌊q i⌋ : ℚ) : ℝ)| ≤ 1 := by
            rw [h0, abs_le]
            constructor
            · have : (0 : ℝ) ≤ ((Int.fract (q i) : ℚ) : ℝ) := Rat.cast_nonneg.2 (Int.fract_nonneg _)
              linarith
            · exact_mod_cast (Int.fract_lt_one (q i)).le
          calc |((q i - ⌊q i⌋ : ℚ) : ℝ)| * house ((valueAux sc (c i) : 𝓞 F) : F) ≤ 1 * (2 * G) := mul_le_mul h1 (tendsto16 i) (house_nonneg _) zero_le_one
            _ = 2 * G := one_mul _
      _ = finrank ℚ F * (2 * G) := by simp [Finset.card_univ]
  choose n hn using hh
  have hTraceEq_3 : ((Algebra.trace ℚ F (h * x) : ℚ) : ℝ) = ((∑ i, ⌊q i⌋ * n i : ℤ) : ℝ) + ((Algebra.trace ℚ F (h * (x' : F)) : ℚ) : ℝ) := by
    have : (x : F) = (x' : F) + ∑ i, ((⌊q i⌋ : ℤ) : F) * ((valueAux sc (c i) : 𝓞 F) : F) := by
      rw [hValueEq_9]; simp [Rat.smul_def]
    rw [this, mul_add, map_add, Finset.mul_sum, map_sum]
    push_cast
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, traceEq_23, hn i]
    push_cast; ring
  obtain ⟨cf, ⟨z, hz⟩, hcf⟩ := hfin x'
  obtain ⟨ci, z₁, hz₁, hChooseBasisIndex_5, hci⟩ := hinf z
  obtain ⟨δ, hδ, hMinLeRightEq⟩ := integerAux_19
  have hDegEq_2 : house ((valueAux aevalMemSubmod_2 cf : 𝓞 F) : F) ≤ 2 ^ a₃ * FAux * GaloisOrbitLemmas := by
    refine (houseBound_25 aevalMemSubmod_2 cf).trans ?_
    calc ∑ J, |(cf J : ℝ)| * house ((phaseAux aevalMemSubmod_2 ∅ J : 𝓞 F) : F) ≤ ∑ _J : Finset (Fin a₃), FAux * GaloisOrbitLemmas :=
          Finset.sum_le_sum fun J _ => mul_le_mul (hcf J) (hHT J) (house_nonneg _) hBf
      _ = 2 ^ a₃ * FAux * GaloisOrbitLemmas := by simp [Finset.card_univ]; ring
  have hHouseEqBy : house ((a * z : 𝓞 F) : F) ≤ finrank ℚ F * (2 * G) + 2 ^ a₃ * FAux * GaloisOrbitLemmas := by
    rw [← hz]
    have e1 : ((x' - valueAux aevalMemSubmod_2 cf : 𝓞 F) : F) = (x' : F) + ((-1 : ℤ) : F) * ((valueAux aevalMemSubmod_2 cf : 𝓞 F) : F) := by
      push_cast; ring
    rw [e1]
    refine (house_add_le _ _).trans (add_le_add hLogHeightEq_11 ?_)
    refine (house_mul_le _ _).trans ?_
    rw [house_intCast]
    simpa using hDegEq_2
  set finrankAux_34 := BddDegreeCond_3 * (1 + (finrank ℚ F * (2 * G) + 2 ^ a₃ * FAux * GaloisOrbitLemmas)) with finrankAux_33
  have hci' : ∀ i J, |(ci i J : ℝ)| ≤ finrankAux_34 := fun i J =>
    (hci i J).trans (mul_le_mul_of_nonneg_left (by linarith) hunitAux_5)
  have hAbsNonnegEq_5 : 0 ≤ finrankAux_34 := (abs_nonneg _).trans (hci' ⟨0, Module.finrank_pos⟩ ∅)
  have hWittVectorEq_4 : x' = valueAux aevalMemSubmod_2 cf + (∑ i, valueAux tiA (ci i) * valueAux sc (c i) + a * z₁) := by
    rw [← hz₁, ← hz]; ring
  have cofNorm : ((valueAux aevalMemSubmod_2 cf : 𝓞 F) : F) = ∑ J, (cf J : F) * ((phaseAux s ∅ (J.map e₃) : 𝓞 F) : F) := by
    rw [valueEqPhase]
    simp_rw [emptyEq s aevalMemSubmod_2 e₃ chooseBasisIndex_3]
  have hT2Aux : ((∑ i, valueAux tiA (ci i) * valueAux sc (c i) : 𝓞 F) : F) = ∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
        ((ci k.1 k.2.1 * c k.1 k.2.2 : ℤ) : F) * ((phaseAux s ∅ (k.2.1.map e₄ ∪ k.2.2.map e₁) : 𝓞 F) : F) := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_sum]
    simp only [map_mul, ← RingOfIntegers.coe_eq_algebraMap, Int.cast_mul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, valueEqPhase, valueEqPhase, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
    have hd : Disjoint (J.map e₄) (J'.map e₁) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_map]
      rintro _ ⟨j, _, rfl⟩ ⟨j', _, hj'⟩
      exact hdisj j' j hj'
    rw [phaseEq_2 s hd, emptyEq s tiA e₄ chooseBasisIndex, emptyEq s sc e₁ chooseBasisIndex_2]
    ring
  obtain ⟨maxLeMaxRightMap, hMBound⟩ := hδ z₁
  simp only [id] at hMBound
  have E1Impl := tracePhase s h ξ η hξ cf (fun J => J.map e₃)
  have E2 := tracePhase s h ξ η hξ (fun k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁) =>
    ci k.1 k.2.1 * c k.1 k.2.2) (fun k => k.2.1.map e₄ ∪ k.2.2.map e₁)
  rw [← cofNorm] at E1Impl
  rw [← hT2Aux] at E2
  have SpecialClosureComplexity : |((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ)| ≤ finrank ℚ F * ε * BddDegreeCond_3 := by
    refine (traceLeFinrank _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((house_mul_le _ _).trans ?_) (Nat.cast_nonneg _)
    exact mul_le_mul hMinLeRightEq hChooseBasisIndex_5 (house_nonneg _) ((house_nonneg _).trans hMinLeRightEq)
  have hS1 : ∑ J, |(cf J : ℝ)| ≤ 2 ^ a₃ * FAux := by
    calc ∑ J, |(cf J : ℝ)| ≤ ∑ _J : Finset (Fin a₃), FAux := Finset.sum_le_sum fun J _ => hcf J
      _ = 2 ^ a₃ * FAux := by simp [Finset.card_univ]
  have hS2 : ∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
      |((ci k.1 k.2.1 * c k.1 k.2.2 : ℤ) : ℝ)| ≤ finrank ℚ F * 2 ^ a₄ * finrankAux_34 * 2 ^ a₁ * (2 * G) := by
    calc _ ≤ ∑ _k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁), finrankAux_34 * (2 * G) := by
          refine Finset.sum_le_sum fun k _ => ?_
          push_cast
          rw [abs_mul]
          exact mul_le_mul (hci' _ _) (hc _ _) (abs_nonneg _) hAbsNonnegEq_5
      _ = _ := by simp [Finset.card_univ]; ring
  have ringKrullDimAux : ((Algebra.trace ℚ F (h * (x' : F)) : ℚ) : ℝ) = ((Algebra.trace ℚ F (h * ((valueAux aevalMemSubmod_2 cf : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((Algebra.trace ℚ F (h * ((∑ i, valueAux tiA (ci i) * valueAux sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) + (((Algebra.trace ℚ F (δ * (z₁ : F)) : ℚ) : ℝ) +
        ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ)) := by
    rw [hWittVectorEq_4]
    push_cast
    rw [← Rat.cast_add, ← Rat.cast_add, ← Rat.cast_add, ← map_add, ← map_add, ← map_add]
    congr 2
    ring
  refine ⟨(∑ i, ⌊q i⌋ * n i) + (∑ J, cf J * ξ (J.map e₃)) + (∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
      ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁)) + maxLeMaxRightMap, ?_⟩
  rw [hTraceEq_3, ringKrullDimAux, hMBound]
  have eq : ((∑ i, ⌊q i⌋ * n i : ℤ) : ℝ) + (((Algebra.trace ℚ F (h * ((valueAux aevalMemSubmod_2 cf : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((Algebra.trace ℚ F (h * ((∑ i, valueAux tiA (ci i) * valueAux sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((((maxLeMaxRightMap : ℤ) : ℚ) : ℝ) + ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ))) - ((((∑ i, ⌊q i⌋ * n i) + (∑ J, cf J * ξ (J.map e₃)) +
        (∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
          ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁)) + maxLeMaxRightMap : ℤ)) : ℝ) =
      (((Algebra.trace ℚ F (h * ((valueAux aevalMemSubmod_2 cf : 𝓞 F) : F)) : ℚ) : ℝ) - ((∑ J, cf J * ξ (J.map e₃) : ℤ) : ℝ)) +
      (((Algebra.trace ℚ F (h * ((∑ i, valueAux tiA (ci i) * valueAux sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) -
        ((∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁), ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁) : ℤ) : ℝ)) +
      ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ) := by
    push_cast; ring
  rw [eq]
  refine (abs_add_three _ _ _).trans ?_
  have := mul_le_mul_of_nonneg_right hS1 hη
  have := mul_le_mul_of_nonneg_right hS2 hη
  linarith
end Arithmetic.AllDegreesForm.AbsLtOneIffHouseSumLeSumHouseTheory
end
end

section -- P.M35343
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module Arithmetic.AllDegreesForm.AbsLtOneIffHouseSumLeSumHouseTheory
/-- 用多项式估计证明 (2 : ℝ) ≤ indicator2 F 等条件。 -/ private theorem indicatorEqBound_2 (F : Type) [Field F] [NumberField F] :
    (2 : ℝ) ≤ indicator2 F ∧ 1 ≤ logAux_4 F ∧ (finrank ℚ F : ℝ) ≤ Real.exp (logAux_4 F) ∧
      finrankExp F ≤ Real.exp (logAux_4 F) ∧ (1 : ℝ) ≤ ⌈8 * indicator2 F * finrank ℚ F * finrankExp F⌉₊ ∧
      2 * (⌈8 * indicator2 F * finrank ℚ F * finrankExp F⌉₊ : ℝ) ≤ Real.exp (3 * logAux_4 F) := by
  have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hcongAux_3 : (indicator2 F : ℝ) = Nat.clog 2 (finrank ℚ F) + 2 := by simp [indicator2]
  have logAux_162 : (Nat.clog 2 (finrank ℚ F) : ℝ) ≤ finrank ℚ F := by
    exact_mod_cast Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hl2Aux : (2 : ℝ) ≤ indicator2 F := by rw [hcongAux_3]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F))]
  have realAux_36 : (indicator2 F : ℝ) ≤ 3 * finrank ℚ F := by rw [hcongAux_3]; linarith
  have hdisc : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]; exact_mod_cast h
  have hByEq_16 : 0 ≤ logRootDiscr F := by
    unfold logRootDiscr
    exact div_nonneg (Real.log_nonneg hdisc) (Nat.cast_nonneg _)
  have hμ : finrankExp F = 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F) := rfl
  have hOneEq_13 : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp hByEq_16
  have hFinrankEqRpowInvNatCastPow : 2 * (finrank ℚ F : ℝ) ^ 2 ≤ finrankExp F := by
    rw [hμ]; nlinarith [sq_nonneg (finrank ℚ F : ℝ)]
  have coeffFinsupp_4 : 2 ≤ finrankExp F := by nlinarith
  have hExpEq_17 : Real.exp (logAux_4 F) = 3 * finrankExp F * Real.exp (logRootDiscr F) := by
    unfold logAux_4
    rw [Real.exp_add, Real.exp_log (by linarith)]
  have h3μ : 3 * finrankExp F ≤ Real.exp (logAux_4 F) := by
    rw [hExpEq_17]; nlinarith
  have hX1 : 1 ≤ logAux_4 F := by
    unfold logAux_4
    have h6Aux : 1 ≤ Real.log (3 * finrankExp F) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    linarith
  have cardAux_132 : (finrank ℚ F : ℝ) ≤ Real.exp (logAux_4 F) := by nlinarith
  set x : ℝ := 8 * indicator2 F * finrank ℚ F * finrankExp F with hx
  have hx0 : 0 < x := by rw [hx]; positivity
  have hg1 : (1 : ℝ) ≤ ⌈x⌉₊ := by
    have : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hx0
    exact_mod_cast this
  have hgx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  refine ⟨hl2Aux, hX1, cardAux_132, by linarith, hg1, ?_⟩
  have toIntegerAux : (3 * finrankExp F) ^ 3 ≤ Real.exp (3 * logAux_4 F) := by
    rw [show 3 * logAux_4 F = (3 : ℕ) * logAux_4 F by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) h3μ 3
  have hxb : x ≤ 24 * (finrank ℚ F : ℝ) ^ 2 * finrankExp F := by
    rw [hx]
    have hμ0 : 0 ≤ finrankExp F := by linarith
    have h1 : (indicator2 F : ℝ) * finrank ℚ F ≤ 3 * (finrank ℚ F : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hFinrankExpEq : x ≤ 12 * finrankExp F ^ 2 := by nlinarith
  nlinarith
/-- 用多项式估计证明对数的比较关系。 -/ private theorem logBound_404 (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (hd1Aux : 1 ≤ d)
    (hd : d ≤ Real.exp X) (hg1 : 1 ≤ g) (hg : 2 * g ≤ Real.exp (3 * X)) : 2 * Real.log (2 * d * ((2 * g) ^ l * g)) + 2 * X + 5 ≤ 16 * l * X ∧
      X + Real.log (2 * ((2 * g) ^ l * g)) ≤ 4 * (16 * l * X) := by
  have hg0 : 0 < g := by linarith
  have hd0Aux : 0 < d := by linarith
  have h2g : Real.log (2 * g) ≤ 3 * X := (Real.log_le_iff_le_exp (by linarith)).2 hg
  have hlg : Real.log g ≤ 3 * X := (Real.log_le_iff_le_exp hg0).2 (by linarith)
  have hLdNonneg : Real.log d ≤ X := (Real.log_le_iff_le_exp hd0Aux).2 hd
  have hl2Aux : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlr : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hpowA : Real.log ((2 * g) ^ l) ≤ l * (3 * X) := by
    rw [Real.log_pow]; exact mul_le_mul_of_nonneg_left h2g (Nat.cast_nonneg _)
  have hG : Real.log ((2 * g) ^ l * g) ≤ l * (3 * X) + 3 * X := by
    rw [Real.log_mul (by positivity) hg0.ne']; linarith
  have h1 : Real.log (2 * d * ((2 * g) ^ l * g)) ≤ 1 + X + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hd0Aux.ne']
    linarith
  have h2 : Real.log (2 * ((2 * g) ^ l * g)) ≤ 1 + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hSumNeZero : 2 * X ≤ l * X := mul_le_mul_of_nonneg_right hlr (by linarith)
  constructor <;> nlinarith
/-- 逐步推得 (2 : ℝ) ^ n ≤ Real.exp n。 -/ private theorem powLeExp_4 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]
/-- 利用单调性证明指数函数的比较关系。 -/ private theorem expBound_93 (l : ℕ) (X d : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (hd1Aux : 1 ≤ d)
    (hd : d ≤ Real.exp X) : Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) ≤ Real.exp (-9 * (16 * l * X)) ∧
      Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))) < 1 ∧
      ((2 : ℝ) ^ (l + 1 + 1 + 3 * l + (l + 1))) ^ 2 / Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) ≤ Real.exp (10 ^ 5 * l ^ 2 * X) ∧
      8 * d ^ 2 ≤ Real.exp (10 ^ 5 * l ^ 2 * X) ∧ Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (7 * (16 * l * X)))) ≤ Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) / (5 * d * (16 * l * X) + 1) := by
  have hL : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hClBallMem : 0 < X := by linarith
  have hltAux : (4 : ℝ) ≤ l ^ 2 := by nlinarith
  have logAux_160 : (l : ℝ) * X ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by positivity : (0 : ℝ) ≤ l * X)]
  have hCoeffEqConstantCoeff : X ≤ l ^ 2 * X / 4 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) hClBallMem.le]
  have toConeAux : (l : ℝ) ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (sq_nonneg (l : ℝ)) (by linarith : (0 : ℝ) ≤ X - 1), mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by linarith : (0 : ℝ) ≤ l)]
  have hMapSubLeEq : (4 : ℝ) ≤ l ^ 2 * X := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) (by linarith : (0 : ℝ) ≤ X - 1)]
  have hd0Aux : 0 ≤ d := by linarith
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * l + 3 := by push_cast; ring
  have hd2Impl : d ^ 2 ≤ Real.exp (2 * X) := by
    calc d ^ 2 ≤ Real.exp X ^ 2 := pow_le_pow_left₀ hd0Aux hd 2
      _ = Real.exp (2 * X) := by rw [← Real.exp_nat_mul]; norm_num
  have isUnitAux_123 : (2 : ℝ) ^ (l + 1) ≤ Real.exp (l + 1) := by exact_mod_cast powLeExp_4 (l + 1)
  have h8Aux : (8 : ℝ) ≤ Real.exp 3 := by
    have := powLeExp_4 3
    norm_num at this ⊢; exact this
  have hC : d ^ 2 * 2 ^ (l + 1) * 8 ≤ Real.exp (2 * X + (l + 1) + 3) := by
    rw [Real.exp_add, Real.exp_add]
    exact mul_le_mul (mul_le_mul hd2Impl isUnitAux_123 (by positivity) (Real.exp_pos _).le) h8Aux (by norm_num)
      (by positivity)
  have housePhase : Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) = Real.exp ((5 * l + 3) * (200 * l * X)) := by
    rw [← Real.exp_nat_mul, hr]
  have hExp_2 : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))
      ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1) := by
    rw [housePhase]
    have h1 : d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp ((5 * l + 3) * (200 * l * X)) ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X)) := by
      rw [Real.exp_add (2 * X + (l + 1) + 3)]
      exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    have h2 : (1 : ℝ) ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X)) := Real.one_le_exp (by positivity)
    rw [Real.exp_add _ 1]
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans h2)
    linarith
  refine ⟨Real.exp_le_exp.2 (by nlinarith), ?_, ?_, ?_, ?_⟩
  · calc Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))
        ≤ Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1) :=
          mul_le_mul_of_nonneg_left hExp_2 (Real.exp_pos _).le
      _ = Real.exp (-(10 ^ 5 * l ^ 2 * X / 2) + (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1)) := (Real.exp_add _ _).symm
      _ < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
      _ = 1 := Real.exp_zero
  · rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    have h := powLeExp_4 (l + 1 + 1 + 3 * l + (l + 1))
    calc ((2 : ℝ) ^ (l + 1 + 1 + 3 * l + (l + 1))) ^ 2
        ≤ Real.exp ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
      _ = Real.exp (2 * (5 * l + 3)) := by rw [← Real.exp_nat_mul, hr]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · calc 8 * d ^ 2 ≤ Real.exp 3 * Real.exp (2 * X) := mul_le_mul h8Aux hd2Impl (by positivity) (by positivity)
      _ = Real.exp (3 + 2 * X) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · have hD : 5 * d * (16 * l * X) + 1 ≤ Real.exp (6 + X + l * X) := by
      have h1 : (l : ℝ) * X + 1 ≤ Real.exp (l * X) := Real.add_one_le_exp _
      have h5 : (80 : ℝ) ≤ Real.exp 5 := by
        have he := Real.exp_one_gt_d9
        have hExpEq_32 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hExpEq_32]
        calc (80 : ℝ) ≤ 2.7 ^ 5 := by norm_num
          _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
      have hE : Real.exp (6 + X + l * X) = Real.exp 1 * (Real.exp 5 * Real.exp X * Real.exp (l * X)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hprodA : 80 * d * (l * X) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        have hLogLeLx : (l : ℝ) * X ≤ Real.exp (l * X) := by linarith
        exact mul_le_mul (mul_le_mul h5 hd (by positivity) (by positivity)) hLogLeLx (by positivity)
          (by positivity)
      have honeA : (1 : ℝ) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.one_le_exp (by positivity)
      rw [hE]
      nlinarith
    have hnum : 8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X))) ≤
        Real.exp (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) := by
      have h1 : 2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)) ≤ Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1) := by
        have ha : (2 : ℝ) ^ (l + 1) ≤ Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X)) := isUnitAux_123.trans (Real.exp_le_exp.2 (by nlinarith))
        have hb : d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)) ≤ Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X)) := by
          rw [Real.exp_add (2 * X + (l + 1) + 3)]
          exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
        rw [Real.exp_add _ 1]
        have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (2 * X + (l + 1) + 3 + 7 * (16 * l * X))).le
        linarith
      rw [Real.exp_add (3 + X), Real.exp_add 3 X]
      exact mul_le_mul (mul_le_mul h8Aux hd hd0Aux (by positivity)) h1 (by positivity) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)))) * (5 * d * (16 * l * X) + 1)
        ≤ Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * Real.exp (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) * Real.exp (6 + X + l * X) := by
          gcongr
      _ = Real.exp (-(10 ^ 5 * l ^ 2 * X / 2) + (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) +
          (6 + X + l * X)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
/-- 用多项式估计证明 1 + y ≤ Real.exp (1 + E)。 -/ private theorem addLeExp_5 {y E : ℝ} (hy : y ≤ Real.exp E) (hE : 0 ≤ E) :
    1 + y ≤ Real.exp (1 + E) := by
  have h1 : 1 ≤ Real.exp E := Real.one_le_exp hE
  have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith
/-- 以 1 / 4 为上界。 -/ private theorem expAux_102 (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (hd1Aux : 1 ≤ d)
    (hd : d ≤ Real.exp X) (hg1 : 1 ≤ g) (hg : 2 * g ≤ Real.exp (3 * X)) : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * l * X)) + 2)) *
        (Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) +
      d * 2 ^ (l + 1) * (Real.exp (10 * l * (4 * (16 * l * X))) * (1 + (d * (2 * ((2 * g) ^ l * g)) + 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * l * X)) + 2)) *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))))) * 2 ^ (l + 1) *
        (2 * ((2 * g) ^ l * g)) * (Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) +
      d * Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) * Real.exp (10 * l * (4 * (16 * l * X))) ≤ 1 / 4 := by
  set L : ℝ := (l : ℝ) with hLdef
  have hL : (2 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast hl
  set Q : ℝ := L ^ 2 * X with hQ
  have hL0Aux : (0 : ℝ) ≤ L := by linarith
  have hClBallMem : (0 : ℝ) ≤ X := by linarith
  have hL2 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
  have logAux_160 : L * X ≤ Q / 2 := by
    have := mul_nonneg (mul_nonneg hL0Aux hClBallMem) (by linarith : (0 : ℝ) ≤ L - 2)
    rw [hQ]; nlinarith
  have hCoeffEqConstantCoeff : X ≤ Q / 4 := by
    have := mul_nonneg hClBallMem (by linarith : (0 : ℝ) ≤ L ^ 2 - 4)
    rw [hQ]; nlinarith
  have toConeAux : L ≤ L * X := by nlinarith
  have hMapSubLeEq : 4 ≤ Q := by rw [hQ]; nlinarith
  have he2Impl : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * L + 3 := by push_cast; ring
  have housePhase : Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) = Real.exp (1000 * Q + 600 * (L * X)) := by
    rw [← Real.exp_nat_mul, hr]; congr 1; ring
  have h2p : ∀ n : ℕ, (2 : ℝ) ^ n ≤ Real.exp n := powLeExp_4
  have hd2Impl : d ^ 2 ≤ Real.exp (2 * X) := by
    rw [show 2 * X = X + X by ring, Real.exp_add, sq]
    exact mul_le_mul hd hd (by linarith) (Real.exp_pos _).le
  have h8Aux : (8 : ℝ) ≤ Real.exp 3 := by
    have := h2p 3; norm_num at this; exact this
  have hB1 : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤
      Real.exp (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))) := by
    refine addLeExp_5 ?_ (by positivity)
    rw [housePhase]
    have h3 := h2p (l + 1)
    push_cast at h3
    calc d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (1000 * Q + 600 * (L * X))
        ≤ Real.exp (2 * X) * Real.exp (L + 1) * Real.exp 3 * Real.exp (1000 * Q + 600 * (L * X)) := by
          gcongr
      _ = _ := by simp only [← Real.exp_add]
  have hA2 : Real.exp (4 * (16 * L * X)) + 2 ≤ Real.exp (2 + 64 * (L * X)) := by
    have h1 : 1 ≤ Real.exp (64 * (L * X)) := Real.one_le_exp (by positivity)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (64 * (L * X))).le
    rw [Real.exp_add, show 4 * (16 * L * X) = 64 * (L * X) by ring]
    linarith
  have hg' : g ≤ Real.exp (3 * X) := by linarith
  have hG : 2 * ((2 * g) ^ l * g) ≤ Real.exp (1 + 3 * X * (L + 1)) := by
    have h1 : (2 * g) ^ l ≤ Real.exp (3 * X) ^ l := by gcongr
    rw [← Real.exp_nat_mul] at h1
    calc 2 * ((2 * g) ^ l * g) ≤ Real.exp 1 * (Real.exp (L * (3 * X)) * Real.exp (3 * X)) := by
          gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hLtOfLeOfNeEq : (2 : ℝ) ^ (3 * l) ≤ Real.exp (3 * L) := by
    have := h2p (3 * l); push_cast at this; exact this
  have hll : (2 : ℝ) ^ l ≤ Real.exp L := h2p l
  have hl1Aux : (2 : ℝ) ^ (l + 1) ≤ Real.exp (L + 1) := by
    have := h2p (l + 1); push_cast at this; exact this
  have hExpEq_53 : Real.exp (10 * L * (4 * (16 * L * X))) = Real.exp (640 * Q) := by congr 1; ring
  have hinAux : 1 + (d * (2 * ((2 * g) ^ l * g)) + 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
      Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1))) ≤ Real.exp (2 + 2000 * Q) := by
    have hE : Real.exp (1335 * Q + 2) ≤ Real.exp (2000 * Q) := Real.exp_le_exp.2 (by linarith)
    have hu : d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp (2000 * Q) := by
      calc d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp X * Real.exp (1 + 3 * X * (L + 1)) := by gcongr
        _ = Real.exp (X + (1 + 3 * X * (L + 1))) := by simp only [Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have hvAux : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) * Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤ Real.exp (2000 * Q) := by
      rw [housePhase]
      calc _ ≤ Real.exp (3 * L) * (Real.exp L * Real.exp (2 + 64 * (L * X))) * Real.exp (1000 * Q + 600 * (L * X)) := by gcongr
        _ = Real.exp (3 * L + (L + (2 + 64 * (L * X))) + (1000 * Q + 600 * (L * X))) := by
            simp only [← Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have h1 : 1 ≤ Real.exp (2000 * Q) := Real.one_le_exp (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (2000 * Q)).le
    rw [Real.exp_add]
    linarith
  have cardBaseChange : Real.exp (-4) ≤ 1 / 16 := by
    rw [Real.exp_neg, show (1 : ℝ) / 16 = (16)⁻¹ by norm_num]
    gcongr
    have := h2p 4; norm_num at this; linarith
  have hQ2Aux : Real.exp (-(10 ^ 5 * L ^ 2 * X / 2)) = Real.exp (-(50000 * Q)) := by congr 1; ring
  have hExpEq_26 : Real.exp (-(10 ^ 5 * L ^ 2 * X / 4)) = Real.exp (-(25000 * Q)) := by congr 1; ring
  rw [hQ2Aux, hExpEq_26, hExpEq_53]
  have cofNorm : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) * (Real.exp (-(50000 * Q)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) ≤ 1 / 16 := by
    calc _ ≤ Real.exp (3 * L) * (Real.exp L * Real.exp (2 + 64 * (L * X))) *
          (Real.exp (-(50000 * Q)) * Real.exp (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X))))) := by
          gcongr
      _ = Real.exp (3 * L + (L + (2 + 64 * (L * X))) + (-(50000 * Q) + (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))))) := by
          simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := cardBaseChange
  have hT2Aux : d * 2 ^ (l + 1) * (Real.exp (640 * Q) * (1 + (d * (2 * ((2 * g) ^ l * g)) + 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1))))) * 2 ^ (l + 1) *
      (2 * ((2 * g) ^ l * g)) * (Real.exp (-(50000 * Q)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) ≤ 1 / 16 := by
    calc _ ≤ Real.exp X * Real.exp (L + 1) * (Real.exp (640 * Q) * Real.exp (2 + 2000 * Q)) * Real.exp (L + 1) * Real.exp (1 + 3 * X * (L + 1)) *
          (Real.exp (-(50000 * Q)) * Real.exp (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X))))) := by
          gcongr
      _ = Real.exp (X + (L + 1) + (640 * Q + (2 + 2000 * Q)) + (L + 1) + (1 + 3 * X * (L + 1)) +
          (-(50000 * Q) + (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))))) := by
          simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := cardBaseChange
  have coefficientNormMvPolynomial : d * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) ≤ 1 / 16 := by
    calc _ ≤ Real.exp X * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) := by gcongr
      _ = Real.exp (X + -(25000 * Q) + 640 * Q) := by simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := cardBaseChange
  linarith
/-- 利用单调性证明条件 ArithAllDegreesFormCond_26。 -/ theorem indicatorEqFinrank : ArithAllDegreesFormCond_26 := by
  intro castAddEmbAux primeCond_23 hCD onePtD frobLim hKC F _ _
  classical
  obtain ⟨hl2Aux, hX1, cardAux_132, hSmulNeZeroDistinct, hg1, hg3⟩ := indicatorEqBound_2 F
  set l := indicator2 F with hl
  set X := logAux_4 F with hX
  set d := finrank ℚ F with hd
  set g : ℕ := ⌈8 * indicator2 F * finrank ℚ F * finrankExp F⌉₊ with hg
  obtain ⟨sc, c, hscAux, hfr, hwt⟩ := castAddEmbAux F g (Nat.le_ceil _)
  set G : ℝ := (2 * (g : ℝ)) ^ l * g with hG
  have hG1Aux : 1 ≤ G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hg1
  have hG0Aux : 0 < G := by linarith
  obtain ⟨tendsto16, b', hb, hb'⟩ := hfr
  have hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G := by
    intro i J
    have h1 := hwt i J
    have h2 : 1 ≤ Real.exp (Real.log (2 * g) * J.card) := Real.one_le_exp (mul_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _))
    nlinarith [abs_nonneg (c i J : ℝ)]
  set D : ℝ := 16 * l * X with hD
  set A : ℝ := 4 * D with hA
  set Λ : ℝ := 10 ^ 5 * l ^ 2 * X with hΛ
  set expAux_163 : ℝ := Real.exp (-(Λ / 2)) with hValuePos_40
  set hFinSuccEquivCEq : ℝ := Real.exp (-(Λ / 4)) with poly120
  set hIntegralBoundEq : ℝ := hFinSuccEquivCEq / (5 * d * D + 1) with hAddBound_32
  have hD0 : 0 < D := by positivity
  have hLogEqBy_35 : 2 ≤ l := by exact_mod_cast hl2Aux
  have hd1Aux : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  obtain ⟨hLogBound_121, hActEq_2⟩ := logBound_404 l X d g hLogEqBy_35 hX1 hd1Aux cardAux_132 hg1 hg3
  obtain ⟨hExpBound_25, finsuppSingle_53, realAux_47, finrankAux_24, keyAux_7⟩ := expBound_93 l X d hLogEqBy_35 hX1 hd1Aux cardAux_132
  have hAddLePow := expAux_102 l X d g hLogEqBy_35 hX1 hd1Aux cardAux_132 hg1 hg3
  obtain ⟨s', hLogHeightEqBy_6, hs'⟩ := primeCond_23 F (fun i => valueAux sc (c i)) G D hFinSuccEquivCEq hG1Aux ⟨tendsto16, b', hb, hb'⟩ hLogBound_121
    (Real.exp_pos _) hExpBound_25
  let S : Set F := {h | TraceHouseCond (fun i => valueAux sc (c i)) h ∧ HouseFinrankCond (fun i => valueAux sc (c i)) ((s' : F) * h) hIntegralBoundEq}
  have hCastAddEmb : 0 < hIntegralBoundEq := by positivity
  obtain ⟨a, ha0, integerAux_19, haS⟩ := hCD F S D hFinSuccEquivCEq (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * d * G by
      nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast       Module.finrank_pos (R := ℚ) (M := F)])])
    (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith [show (0 : ℝ) ≤ Λ from by positivity])) (by
    intro t ht hcard
    obtain ⟨h1, h2⟩ := sumMemCard (s' : F) hIntegralBoundEq t fun x hx => ht hx
    refine hs' _ h1 (arithmeticAllDegreesForm_37 h2 ?_)
    rw [hAddBound_32, mul_div_assoc']
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hcard (Real.exp_pos _).le)
  have hHouseEqExpLeExp : house ((a : 𝓞 F) : F) ≤ Real.exp A := integerAux_19.trans (Real.exp_le_exp.2 (by linarith))
  obtain ⟨aevalMemSubmod_2, htf, hCastAddEmb_2⟩ := onePtD F a A ha0 hHouseEqExpLeExp
  have modA : logAux_4 F + Real.log (2 * G) ≤ A := hActEq_2
  obtain ⟨tiA, hti, hValueHb⟩ := frobLim F (fun i => valueAux sc (c i)) G a A hG1Aux ⟨tendsto16, b', hb, hb'⟩ ha0 hHouseEqExpLeExp modA
  let s : Fin (l + 1 + 1 + 3 * l + (l + 1)) → 𝓞 F := Fin.append (Fin.append (Fin.append sc (fun _ : Fin 1 => s')) aevalMemSubmod_2) tiA
  let e₁ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) := ((Fin.castAddEmb 1).trans (Fin.castAddEmb (3 * l))).trans (Fin.castAddEmb (l + 1))
  let k₂ : Fin (l + 1 + 1 + 3 * l + (l + 1)) := Fin.castAdd (l + 1) (Fin.castAdd (3 * l) (Fin.natAdd (l + 1) (0 : Fin 1)))
  let e₃ : Fin (3 * l) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) := (Fin.natAddEmb (l + 1 + 1) (m := 3 * l)).trans (Fin.castAddEmb (l + 1))
  let e₄ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) := Fin.natAddEmb (l + 1 + 1 + 3 * l)
  have chooseBasisIndex_2 : ∀ j, s (e₁ j) = sc j := fun j => by simp [s, e₁]
  have hsk : s k₂ = s' := by simp [s, k₂]
  have chooseBasisIndex_3 : ∀ j, s (e₃ j) = aevalMemSubmod_2 j := fun j => by simp [s, e₃]
  have chooseBasisIndex : ∀ j, s (e₄ j) = tiA j := fun j => by simp [s, e₄]
  have hk₂ : ∀ j, e₁ j ≠ k₂ := fun j h => by
    have := congrArg Fin.val h; simp [e₁, k₂] at this; omega
  have hdisj : ∀ i j, e₁ i ≠ e₄ j := fun i j h => by
    have := congrArg Fin.val h; simp [e₁, e₄] at this; omega
  set AffineHeightSubfieldCond : ℝ := Real.exp (200 * l * X) with independentAux_2
  have hOneLeExpEq : 1 ≤ AffineHeightSubfieldCond := Real.one_le_exp (by positivity)
  have hsh : ∀ i, house ((s i : 𝓞 F) : F) ≤ AffineHeightSubfieldCond := by
    have hSumNeZero : 0 ≤ (l : ℝ) * X := by positivity
    have hLogEqLogLeLog_10 : 2 * X ≤ (l : ℝ) * X := mul_le_mul_of_nonneg_right hl2Aux (by linarith only [hX1])
    have singleIdentity : 3 * X ≤ 200 * (l : ℝ) * X := mul_le_mul_of_nonneg_right (by linarith only [hl2Aux]) (by linarith only [hX1])
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp only [s, Fin.append_left]
          exact (hscAux i).1.trans (hg3.trans (Real.exp_le_exp.2 singleIdentity))
        · simp only [s, Fin.append_left, Fin.append_right]
          exact hLogHeightEqBy_6.trans (Real.exp_le_exp.2 (by simp only [hD]; linarith only [hSumNeZero]))
      · simp only [s, Fin.append_left, Fin.append_right]
        refine (htf j).trans ?_
        calc finrankExp F * Real.exp A ≤ Real.exp X * Real.exp A := mul_le_mul_of_nonneg_right hSmulNeZeroDistinct (Real.exp_pos _).le
          _ = Real.exp (X + A) := by rw [Real.exp_add]
          _ ≤ AffineHeightSubfieldCond := Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [hLogEqLogLeLog_10, hX1])
    · simp only [s, Fin.append_right]
      exact (hti j).trans (Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [hSumNeZero]))
  set C : ℝ := (d : ℝ) ^ 2 * 2 ^ (l + 1) * 8 with hC
  set ThetaHeightBounds : ℝ := AffineHeightSubfieldCond ^ (l + 1 + 1 + 3 * l + (l + 1)) with housePhase
  refine ⟨l + 1 + 1 + 3 * l + (l + 1), s, by omega, hsh, ?_⟩
  have hC0Aux : 0 ≤ C := by positivity
  refine ringOfIntegersBasis s sc e₁ chooseBasisIndex_2 c G hG0Aux hc b' hb hb' expAux_163 C ThetaHeightBounds Λ (Real.exp_pos _) hC0Aux
    (houseLePow s AffineHeightSubfieldCond hOneLeExpEq hsh) ?_ finsuppSingle_53 hKC realAux_47 finrankAux_24
  intro Y ξ η hValueNonneg_21 hKBound_6 hξ
  obtain ⟨h, coneAux_47, hLogEqBy_16⟩ := valueLeFinrank s sc e₁ chooseBasisIndex_2 c G hG0Aux hc b' hb hb' Y ξ η hValueNonneg_21 hξ
  have hnd := valueGt_2 s sc e₁ chooseBasisIndex_2 k₂ hk₂ c G hG0Aux hc b' hb hb' tendsto16 Y ξ η C hValueNonneg_21 hC0Aux hξ h hLogEqBy_16
  rw [hsk] at hnd
  have hS : h ∈ S := ⟨coneAux_47, arithmeticAllDegreesForm_37 hnd (by
    refine le_trans ?_ keyAux_7
    have hs0 := house_nonneg ((s' : 𝓞 F) : F)
    exact mul_le_mul hKBound_6 (by gcongr)
      (mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg hC0Aux hs0)))
      (Real.exp_pos _).le)⟩
  have hδ := haS h hS
  have hAevalIffEval : ∀ J, |((Algebra.trace ℚ F (h * (phaseAux s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤ η * (1 + C * ThetaHeightBounds) := by
    intro J
    have h1 := hLogEqBy_16 ((phaseAux s ∅ J : 𝓞 F) : F)
    have h2 := hξ J
    have h3 := houseLePow s AffineHeightSubfieldCond hOneLeExpEq hsh J
    calc _ ≤ |((Algebra.trace ℚ F (h * (phaseAux s ∅ J : 𝓞 F)) : ℚ) : ℝ) - Y ((phaseAux s ∅ J : 𝓞 F) : F)| +
          |Y ((phaseAux s ∅ J : 𝓞 F) : F) - ξ J| := abs_sub_le _ _ _
      _ ≤ η * C * ThetaHeightBounds + η := by
          exact add_le_add ((abs_sub_comm _ _).le.trans
            (h1.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hValueNonneg_21 hC0Aux)))) ((abs_sub_comm _ _).le.trans h2)
      _ = η * (1 + C * ThetaHeightBounds) := by ring
  refine ⟨h, traceRoundMap h fun x => ?_, hLogEqBy_16⟩
  obtain ⟨m, hm⟩ := traceLeFinrank_2 s sc e₁ chooseBasisIndex_2 aevalMemSubmod_2 e₃ chooseBasisIndex_3 tiA e₄ chooseBasisIndex hdisj c G hG0Aux hc b'
    hb tendsto16 h coneAux_47 ξ (η * (1 + C * ThetaHeightBounds)) hAevalIffEval a hFinSuccEquivCEq hδ (2 ^ l * (Real.exp A + 2)) ThetaHeightBounds
    (Real.exp (10 * l * A)) hCastAddEmb_2 (fun J => (houseLePow aevalMemSubmod_2 AffineHeightSubfieldCond hOneLeExpEq (fun j => chooseBasisIndex_3 j ▸ hsh (e₃ j)) J).trans
      (pow_le_pow_right₀ hOneLeExpEq (by omega)))
    hValueHb x
  refine ⟨m, hm.trans (le_trans ?_ hAddLePow)⟩
  have hAddEq_168 : η * (1 + C * ThetaHeightBounds) ≤ expAux_163 * (1 + C * ThetaHeightBounds) := mul_le_mul_of_nonneg_right hKBound_6 (by positivity)
  have hA0Aux : 0 ≤ Real.exp A := (Real.exp_pos _).le
  gcongr
end Arithmetic.AllDegreesForm
end
end

section -- P.M73938
noncomputable section
namespace Arithmetic.AllDegreesForm.DerivationCharZeroCond
open NumberField Module Arithmetic.AllDegreesForm
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明 w x ≤ house x。 -/ lemma houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house x _
/-- 改写后证明 house x ≤ B。 -/ lemma houseLeR {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  simpa [InfinitePlace.apply] using h (InfinitePlace.mk φ)
/-- 给出 |((Algebra.trace ℚ F y : ℚ) : ℝ)| 的上界。 -/ lemma traceFinrank (y : F) :
    |((Algebra.trace ℚ F y : ℚ) : ℝ)| ≤ finrank ℚ F * house y := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := y)
  have h1 : |((Algebra.trace ℚ F y : ℚ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.trace ℚ F y)‖ := by
    rw [eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rw [h1, h]
  calc ‖∑ σ : F →ₐ[ℚ] ℂ, σ y‖ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ y‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house y := Finset.sum_le_sum fun σ _ => norm_embedding_le_house y (σ : F →+* ℂ)
    _ = finrank ℚ F * house y := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]
/-- 改写后证明 house (q : F) ≤ |(q : ℝ)|。 -/ lemma houseBound_6 (q : ℚ) : house (q : F) ≤ |(q : ℝ)| := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
/-- 利用单调性证明与共轭绝对值有关的存在性结论。 -/ lemma finrankBound_63 {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G) (hb : HouseFinrankCond_2 b G)
    (ξ : F) : ∃ n : Fin (finrank ℚ F) → ℤ, (∀ i, |(n i : ℝ)| ≤ 4 * finrank ℚ F * house ξ + 1) ∧ house (ξ - ∑ i, (n i : F) * (b i : F)) ≤ 2 * finrank ℚ F * G := by
  obtain ⟨tendsto16, b', hSpanGtWithLp, hb'⟩ := hb
  have hli : LinearIndependent ℚ (fun i => (b i : F)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (fun z => Algebra.trace ℚ F (b' i * z)) hg
    simpa [Finset.mul_sum, map_sum, map_smul, hSpanGtWithLp] using this
  let B := basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp)
  have hB : ∀ i, B i = (b i : F) := fun i => by simp [B]
  have hrepr : ∀ j, B.repr ξ j = Algebra.trace ℚ F (b' j * ξ) := by
    intro j
    conv_rhs => rw [← B.sum_repr ξ]
    simp [Finset.mul_sum, map_sum, hB, hSpanGtWithLp]
  refine ⟨fun i => ⌊B.repr ξ i⌋, fun i => ?_, ?_⟩
  · have hHouseEqBy_5 : house (b' i) ≤ 4 := by
      have := hb' i
      nlinarith [house_nonneg (b' i)]
    have hr : |((B.repr ξ i : ℚ) : ℝ)| ≤ 4 * finrank ℚ F * house ξ := by
      rw [hrepr]
      calc _ ≤ finrank ℚ F * house (b' i * ξ) := traceFinrank _
        _ ≤ finrank ℚ F * (house (b' i) * house ξ) := by gcongr; exact house_mul_le _ _
        _ ≤ finrank ℚ F * (4 * house ξ) := by gcongr; exact house_nonneg _
        _ = 4 * finrank ℚ F * house ξ := by ring
    have h1 : (((⌊B.repr ξ i⌋ : ℤ) : ℚ) : ℝ) ≤ ((B.repr ξ i : ℚ) : ℝ) := by
      exact_mod_cast Int.floor_le (B.repr ξ i)
    have h2 : ((B.repr ξ i : ℚ) : ℝ) - 1 < (((⌊B.repr ξ i⌋ : ℤ) : ℚ) : ℝ) := by
      exact_mod_cast Int.sub_one_lt_floor (B.repr ξ i)
    have h3 : ((⌊B.repr ξ i⌋ : ℤ) : ℝ) = (((⌊B.repr ξ i⌋ : ℤ) : ℚ) : ℝ) := by push_cast; rfl
    rw [h3, abs_le]
    constructor <;> linarith [le_abs_self ((B.repr ξ i : ℚ) : ℝ), neg_abs_le ((B.repr ξ i : ℚ) : ℝ)]
  · have hsum : ξ - ∑ i, ((⌊B.repr ξ i⌋ : ℤ) : F) * (b i : F) = ∑ i, ((Int.fract (B.repr ξ i) : ℚ) : F) * (b i : F) := by
      nth_rewrite 1 [← B.sum_repr ξ]
      simp only [hB, Rat.smul_def, ← Finset.sum_sub_distrib, ← sub_mul, Int.fract]
      push_cast
      rfl
    rw [hsum]
    calc _ ≤ ∑ i, house (((Int.fract (B.repr ξ i) : ℚ) : F) * (b i : F)) := house_sum_le_sum_house _ _
      _ ≤ ∑ _i : Fin (finrank ℚ F), 2 * G := Finset.sum_le_sum fun i _ => ?_
      _ = 2 * finrank ℚ F * G := by simp; ring
    have hq : |((Int.fract (B.repr ξ i) : ℚ) : ℝ)| ≤ 1 := by
      rw [abs_le]
      have h0 : (0 : ℝ) ≤ ((Int.fract (B.repr ξ i) : ℚ) : ℝ) := by
        exact_mod_cast Int.fract_nonneg _
      have h1 : ((Int.fract (B.repr ξ i) : ℚ) : ℝ) < 1 := by exact_mod_cast Int.fract_lt_one _
      constructor <;> linarith
    calc _ ≤ house ((Int.fract (B.repr ξ i) : ℚ) : F) * house (b i : F) := house_mul_le _ _
      _ ≤ 1 * (2 * G) := mul_le_mul ((houseBound_6 _).trans hq) (tendsto16 i) (house_nonneg _) zero_le_one
      _ = 2 * G := one_mul _
/-- 清除分母后证明与维数有关的存在性结论。 -/ lemma finrankBound_57 {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G) (hb : HouseFinrankCond_2 b G)
    (ρ M : 𝓞 F) (hM : M ≠ 0) (R : ℝ) (hR : ∀ w : InfinitePlace F, w (ρ : F) ≤ R * w (M : F)) :
    ∃ n : Fin (finrank ℚ F) → ℤ, (∀ i, |(n i : ℝ)| ≤ 4 * finrank ℚ F * R + 1) ∧ ∀ w : InfinitePlace F,
        w ((ρ - M * ∑ i, (n i : 𝓞 F) * b i : 𝓞 F) : F) ≤ 2 * finrank ℚ F * G * w (M : F) := by
  have hM' : (M : F) ≠ 0 := by exact_mod_cast hM
  have hWMemM : ∀ w : InfinitePlace F, 0 < w (M : F) := fun w => w.pos_iff.mpr hM'
  have hq : house ((ρ : F) / M) ≤ R := houseLeR fun w => by
    rw [map_div₀, div_le_iff₀ (hWMemM w)]
    exact hR w
  obtain ⟨n, hn, hε⟩ := finrankBound_63 hG hb ((ρ : F) / M)
  refine ⟨n, fun i => (hn i).trans (by gcongr), fun w => ?_⟩
  have heq : ((ρ - M * ∑ i, (n i : 𝓞 F) * b i : 𝓞 F) : F) = (M : F) * ((ρ : F) / M - ∑ i, (n i : F) * (b i : F)) := by
    have hc : ∀ m : ℤ, ((m : 𝓞 F) : F) = (m : F) := fun m => by simp
    push_cast
    simp only [hc]
    field_simp
  rw [heq, map_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((houseBound w _).trans hε) (hWMemM w).le
/-- 用归纳法证明和式的等式。 -/ lemma testBitEqK (D k : ℕ) (hk : k < 2 ^ D) :
    ∑ i : Fin D, (if k.testBit i then 2 ^ (i : ℕ) else 0) = k := by
  induction D generalizing k with
  | zero => simp at hk; simp [hk]
  | succ D ih =>
    rw [Fin.sum_univ_succ]
    have hk2Aux : k / 2 < 2 ^ D := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hk; exact hk
    have h := ih (k / 2) hk2Aux
    have hs : ∑ i : Fin D, (if k.testBit (i.succ : ℕ) then 2 ^ ((i.succ : Fin (D + 1)) : ℕ) else 0) =
        2 * ∑ i : Fin D, (if (k / 2).testBit i then 2 ^ (i : ℕ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, Nat.testBit_add_one, pow_succ]
      split_ifs <;> ring
    rw [hs, h]
    simp only [Fin.val_zero, Nat.testBit_zero, pow_zero]
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega
omit [NumberField F] in
/-- 利用单调性证明指数函数的比较关系。 -/ lemma expBound_54 {n : ℕ} (f : Fin n → 𝓞 F) (w : InfinitePlace F) (E : ℝ)
    (x : Fin n → ℝ) (hE : 0 ≤ E)
    (h : ∀ j, E * Real.exp (-x j) ≤ w (f j : F) ∧ w (f j : F) ≤ 4 * E * Real.exp (-x j)) : E ^ n * Real.exp (-∑ j, x j) ≤ w ((∏ j, f j : 𝓞 F) : F) ∧
      w ((∏ j, f j : 𝓞 F) : F) ≤ (4 * E) ^ n * Real.exp (-∑ j, x j) := by
  have hw : w ((∏ j, f j : 𝓞 F) : F) = ∏ j, w (f j : F) := by
    rw [show ((∏ j, f j : 𝓞 F) : F) = ∏ j, (f j : F) by push_cast; rfl]
    exact map_prod w.1 _ _
  have hl : E ^ n * Real.exp (-∑ j, x j) = ∏ j, (E * Real.exp (-x j)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, Finset.sum_neg_distrib]
  have hu : (4 * E) ^ n * Real.exp (-∑ j, x j) = ∏ j, (4 * E * Real.exp (-x j)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, Finset.sum_neg_distrib]
  rw [hw, hl, hu]
  constructor
  · gcongr with j
    · exact (h j).1
  · gcongr with j
    · exact (h j).2
/-- 给出 (1 : ℝ) 的上界。 -/ lemma normBoundAux_11 (a : 𝓞 F) (ha : a ≠ 0) :
    (1 : ℝ) ≤ |((Algebra.norm ℚ (a : F) : ℚ) : ℝ)| := by
  rw [← Algebra.coe_norm_int]
  have h : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have h1 : (1 : ℤ) ≤ |Algebra.norm ℤ a| := Int.one_le_abs h
  push_cast
  exact_mod_cast h1
/-- 逐步推得维数的比较关系。 -/ lemma infinitePlaceLeFinrank_2 (a : 𝓞 F) (ha : a ≠ 0) (A : ℝ) (hA : house (a : F) ≤ Real.exp A) :
    (∀ w : InfinitePlace F, 0 < w (a : F) ∧ 0 ≤ A - Real.log (w (a : F))) ∧
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - Real.log (w (a : F))) ≤ finrank ℚ F * A := by
  have ha' : (a : F) ≠ 0 := by exact_mod_cast ha
  have hpos : ∀ w : InfinitePlace F, 0 < w (a : F) := fun w => InfinitePlace.pos_iff.mpr ha'
  refine ⟨fun w => ⟨hpos w, ?_⟩, ?_⟩
  · have h1 : w (a : F) ≤ Real.exp A := (houseBound w _).trans hA
    have h2 := Real.log_le_log (hpos w) h1
    rw [Real.log_exp] at h2
    linarith
  · have diffExp : Real.log (∏ w : InfinitePlace F, w (a : F) ^ w.mult) = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) := by
      rw [Real.log_prod (fun w _ => pow_ne_zero _ (hpos w).ne')]
      simp [Real.log_pow]
    have hgeAux : 0 ≤ Real.log (∏ w : InfinitePlace F, w (a : F) ^ w.mult) := by
      rw [InfinitePlace.prod_eq_abs_norm]
      exact Real.log_nonneg (by exact_mod_cast normBoundAux_11 a ha)
    have hd : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hsplit : ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - Real.log (w (a : F))) = (∑ w : InfinitePlace F, (w.mult : ℝ)) * A -
          ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [hsplit, hd, ← diffExp]
    linarith
/-- 构造满足维数条件的 z。 -/ lemma coeffNe (a : 𝓞 F) (ha : a ≠ 0) (A : ℝ) (hA : house (a : F) ≤ Real.exp A) :
    ∃ z : 𝓞 F, ∀ w : InfinitePlace F, finrankExp F * Real.exp A ≤ w ((a * z : 𝓞 F) : F) ∧ w ((a * z : 𝓞 F) : F) ≤ 3 * finrankExp F * Real.exp A := by
  have ha' : (a : F) ≠ 0 := by exact_mod_cast ha
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F := FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F) with hIdef
  have hI : I ≠ 0 := by
    rw [hIdef, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact ha'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, (fun _ => Real.exp A) w ^ w.mult := by
    rw [hIdef, FractionalIdeal.absNorm_span_singleton]
    have h := InfinitePlace.prod_eq_abs_norm (a : F)
    push_cast at h ⊢
    rw [← h]
    gcongr with w
    exact (houseBound w _).trans hA
  obtain ⟨u, hu, hb⟩ := hnormValuePos F I (fun _ => Real.exp A) hI (fun _ => Real.exp_pos A) hnorm
  obtain ⟨z, hz⟩ := (FractionalIdeal.mem_spanSingleton _).mp hu
  refine ⟨z, fun w => ?_⟩
  have hzu : ((a * z : 𝓞 F) : F) = u := by
    rw [← hz, Algebra.smul_def, mul_comm]
    push_cast
    rfl
  rw [hzu]
  exact hb w
/-- 构造满足维数条件的 u。 -/ lemma infinitePlaceLeExp (A : ℝ) (x : InfinitePlace F → ℝ)
    (hx : ∑ w : InfinitePlace F, (w.mult : ℝ) * x w ≤ finrank ℚ F * A) : ∃ u : 𝓞 F, ∀ w : InfinitePlace F, finrankExp F * Real.exp (A - x w) ≤ w (u : F) ∧
      w (u : F) ≤ 3 * finrankExp F * Real.exp (A - x w) := by
  have hd : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hnorm : ((FractionalIdeal.absNorm (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, (fun w => Real.exp (A - x w)) w ^ w.mult := by
    rw [FractionalIdeal.absNorm_one]
    simp only [← Real.exp_nat_mul]
    rw [← Real.exp_sum]
    push_cast
    apply Real.one_le_exp
    have hsplit : ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - x w) = (∑ w : InfinitePlace F, (w.mult : ℝ)) * A - ∑ w : InfinitePlace F, (w.mult : ℝ) * x w := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [hsplit, hd]
    linarith
  obtain ⟨u, hu, hb⟩ := hnormValuePos F 1 (fun w => Real.exp (A - x w)) one_ne_zero
    (fun _ => Real.exp_pos _) hnorm
  obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff _).mp hu
  refine ⟨y, fun w => ?_⟩
  have hyuAux : ((y : 𝓞 F) : F) = u := hy
  rw [hyuAux]
  exact hb w
/-- 构造满足维数条件的 n。 -/ lemma rangeEq_32 {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G) (hb : HouseFinrankCond_2 b G)
    (M : ℕ → 𝓞 F) (hM : ∀ k, M k ≠ 0) (R H : ℝ)
    (infPlace41 : ∀ k (w : InfinitePlace F), w (M k : F) ≤ R * w (M (k + 1) : F))
    (y : 𝓞 F) (hy : ∀ w : InfinitePlace F, w (y : F) ≤ H * w (M 0 : F)) (K : ℕ) : ∃ (n : ℕ → Fin (finrank ℚ F) → ℤ) (ρ : 𝓞 F),
      y = ∑ k ∈ Finset.range (K + 1), M k * ∑ i, (n k i : 𝓞 F) * b i + ρ ∧ (∀ w : InfinitePlace F, w (ρ : F) ≤ 2 * finrank ℚ F * G * w (M K : F)) ∧
      ∀ k i, |(n k i : ℝ)| ≤ 4 * finrank ℚ F * max H (2 * finrank ℚ F * G * R) + 1 := by
  have hd : (0 : ℝ) ≤ 4 * finrank ℚ F := by positivity
  -- 对 K 作归纳，分别处理初始情形与归纳步骤。
  induction K with
  | zero =>
    obtain ⟨n₀, hn₀, hρ⟩ := finrankBound_57 hG hb y (M 0) (hM 0) H hy
    refine ⟨fun _ => n₀, y - M 0 * ∑ i, (n₀ i : 𝓞 F) * b i, ?_, hρ, fun _ i => ?_⟩
    · simp
    · have := mul_le_mul_of_nonneg_left (le_max_left H (2 * finrank ℚ F * G * R)) hd
      linarith [hn₀ i]
  | succ K ih =>
    obtain ⟨n, ρ, hy', hρ, hn⟩ := ih
    have hR : ∀ w : InfinitePlace F, w (ρ : F) ≤ (2 * finrank ℚ F * G * R) * w (M (K + 1) : F) := by
      intro w
      have h2 : (0 : ℝ) ≤ 2 * finrank ℚ F * G := by positivity
      calc w (ρ : F) ≤ 2 * finrank ℚ F * G * w (M K : F) := hρ w
        _ ≤ 2 * finrank ℚ F * G * (R * w (M (K + 1) : F)) := mul_le_mul_of_nonneg_left (infPlace41 K w) h2
        _ = _ := by ring
    obtain ⟨n', hn', hLamBd4⟩ := finrankBound_57 hG hb ρ (M (K + 1)) (hM (K + 1)) _ hR
    refine ⟨fun k => if k = K + 1 then n' else n k, ρ - M (K + 1) * ∑ i, (n' i : 𝓞 F) * b i, ?_, hLamBd4, fun k i => ?_⟩
    · beta_reduce
      rw [Finset.sum_range_succ]
      simp only [ite_true]
      have hs : ∑ k ∈ Finset.range (K + 1), M k * ∑ i, ((if k = K + 1 then n' else n k) i : 𝓞 F) * b i =
          ∑ k ∈ Finset.range (K + 1), M k * ∑ i, (n k i : 𝓞 F) * b i := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≠ K + 1 := by simp at hk; omega
        simp only [hk', ite_false]
      rw [hs]
      nth_rw 1 [hy']
      ring
    · by_cases hk : k = K + 1
      · simp only [hk, ite_true]
        have := mul_le_mul_of_nonneg_left (le_max_right H (2 * finrank ℚ F * G * R)) hd
        linarith [hn' i]
      · simp only [hk, ite_false]
        exact hn k i
end Arithmetic.AllDegreesForm.DerivationCharZeroCond
end
end

section -- P.M92959
noncomputable section
namespace Arithmetic.AllDegreesForm.DegreeOfOneDegreeOfZeroTheory
open NumberField Module MvPolynomial
section ExpSr
variable {R : Type} [CommRing R] {r : ℕ}
/-- 给出 DegreeCoeffCond m η η' 的充要条件。 -/ theorem subIff_27 {m : ℕ} {η η' : MvPolynomial (Fin r) R} : DegreeCoeffCond m η η' ↔ DegreeCoeffCond m (η - η') 0
    := by
  unfold DegreeCoeffCond
  simp [sub_eq_zero]
/-- 逐步推得 DegreeCoeffCond m η η''。 -/
theorem DegreeCoeffCond.trans' {m : ℕ} {η η' η'' : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m η η') (h' : DegreeCoeffCond m
    η' η'') : DegreeCoeffCond m η η'' := fun μ hμ => (h μ hμ).trans (h' μ hμ)
/-- 证明 DegreeCoeffCond m η' η。 -/ theorem DegreeCoeffCond.symm' {m : ℕ} {η η' : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m η η') : DegreeCoeffCond m η' η :=
  fun μ hμ => (h μ hμ).symm
/-- 证明 DegreeCoeffCond k η η'。 -/ theorem DegreeCoeffCond.mono {m k : ℕ} {η η' : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m η η') (hk : k ≤ m) :
    DegreeCoeffCond k η η' := fun μ hμ => h μ (lt_of_lt_of_le hμ hk)
/-- 化简后得到 DegreeCoeffCond m (α + γ) (β + ε)。 -/
theorem DegreeCoeffCond.add {m : ℕ} {α β γ ε : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m α β) (h' : DegreeCoeffCond m γ ε) :
    DegreeCoeffCond m (α + γ) (β + ε) := by
  intro μ hμ
  simp [h μ hμ, h' μ hμ]
/-- 改写后证明和式的归属条件。 -/ theorem DegreeCoeffCond.mprA {ι : Type} {m : ℕ} (t : Finset ι) {α β : ι → MvPolynomial (Fin r) R}
    (h : ∀ i ∈ t, DegreeCoeffCond m (α i) (β i)) : DegreeCoeffCond m (∑ i ∈ t, α i) (∑ i ∈ t, β i) := by
  intro μ hμ
  rw [coeff_sum, coeff_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi μ hμ
/-- 改写后证明 DegreeCoeffCond m (C c * α) (C c * β)。 -/ theorem DegreeCoeffCond.polyAbs {m : ℕ} {α β : MvPolynomial (Fin r) R} (c : R) (h : DegreeCoeffCond m α β) :
    DegreeCoeffCond m (C c * α) (C c * β) := by
  intro μ hμ
  rw [coeff_C_mul, coeff_C_mul, h μ hμ]
/-- 分情况证明 DegreeCoeffCond (m + k) (α * β) 0。 -/
theorem coeffMulSumEqZero {m k : ℕ} {α β : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m α 0) (h' : DegreeCoeffCond k β
    0) : DegreeCoeffCond (m + k) (α * β) 0 := by
  intro μ hμ
  have e : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by simp
  rw [coeff_mul, e]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hd : x.1.degree + x.2.degree < m + k := by rw [← map_add, hx]; exact hμ
  by_cases h1 : x.1.degree < m
  · simp [h x.1 h1]
  · simp [h' x.2 (by omega)]
/-- 借助整数运算证明关于和的断言。 -/ theorem DegreeCoeffCond.mul {m k : ℕ} {α β α' β' : MvPolynomial (Fin r) R} (h : DegreeCoeffCond (m + 1) α β) (h0 :
    DegreeCoeffCond m α 0)
    (h' : DegreeCoeffCond (k + 1) α' β') (h0Aux : DegreeCoeffCond k α' 0) : DegreeCoeffCond (m + k + 1) (α * α') (β * β') := by
  have hβ : DegreeCoeffCond m β 0 := DegreeCoeffCond.trans' (DegreeCoeffCond.symm' (DegreeCoeffCond.mono h (Nat.le_succ m))) h0
  rw [subIff_27] at h h' ⊢
  have e : α * α' - β * β' = (α - β) * α' + β * (α' - β') := by ring
  rw [e]
  have h1 := coeffMulSumEqZero h h0Aux
  have h2 := coeffMulSumEqZero hβ h'
  have h3 := DegreeCoeffCond.add (DegreeCoeffCond.mono h1 (show m + k + 1 ≤ m + 1 + k by omega))
    (DegreeCoeffCond.mono h2 (show m + k + 1 ≤ m + (k + 1) by omega))
  rwa [add_zero] at h3
/-- 用归纳法证明关于乘方的断言。 -/ theorem DegreeCoeffCond.pow {k : ℕ} {α β : MvPolynomial (Fin r) R} (h : DegreeCoeffCond (k + 1) α β) (h0 : DegreeCoeffCond k α
    0) (n : ℕ) : DegreeCoeffCond (n * k + 1) (α ^ n) (β ^ n) ∧ DegreeCoeffCond (n * k) (α ^ n) 0 := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun μ hμ => by simp at hμ⟩
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ⟨DegreeCoeffCond.mul ih.1 ih.2 h h0, coeffMulSumEqZero ih.2 h0⟩
/-- 用归纳法证明和式的归属条件。 -/ theorem DegreeCoeffCond.prodMemCard_2 {ι : Type} (t : Finset ι) {α β : ι → MvPolynomial (Fin r) R} (n : ι → ℕ)
    (h : ∀ i ∈ t, DegreeCoeffCond 2 (α i) (β i)) (h0 : ∀ i ∈ t, DegreeCoeffCond 1 (α i) 0) :
    DegreeCoeffCond (∑ i ∈ t, n i + 1) (∏ i ∈ t, α i ^ n i) (∏ i ∈ t, β i ^ n i) ∧ DegreeCoeffCond (∑ i ∈ t, n i) (∏ i ∈ t, α i ^ n i) 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ _ => rfl, fun μ hμ => by simp at hμ⟩
  | insert i t hi ih =>
    have hp := DegreeCoeffCond.pow (h i (Finset.mem_insert_self i t)) (h0 i (Finset.mem_insert_self i t)) (n
        i)
    simp only [mul_one] at hp
    have ih' := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨DegreeCoeffCond.mul hp.1 hp.2 ih'.1 ih'.2, coeffMulSumEqZero hp.2 ih'.2⟩
/-- 借助整数运算证明系数的归属条件。 -/ theorem sumMemFinsuppAntidiag {a : ℕ} {η : MvPolynomial (Fin r) R} (h : DegreeCoeffCond a η 0) :
    DegreeCoeffCond (a + 1) η (∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, monomial μ (η.coeff μ)) := by
  intro ν hν
  rw [coeff_sum]
  simp only [coeff_monomial]
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hν) with hlt | heq
  · rw [h ν hlt, show (0 : MvPolynomial (Fin r) R).coeff ν = 0 by simp]
    refine (Finset.sum_eq_zero fun μ hμ => ite_eq_right_iff.mpr fun hμν => ?_).symm
    subst hμν
    exfalso
    rw [Finset.mem_finsuppAntidiag] at hμ
    have : μ.degree = a := by rw [Finsupp.degree_eq_sum]; exact hμ.1
    omega
  · rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hNeA
      exact ite_eq_right_iff.mpr fun h => absurd h hNeA
    · intro hν'
      exfalso
      apply hν'
      rw [Finset.mem_finsuppAntidiag]
      exact ⟨by rw [← Finsupp.degree_eq_sum]; exact heq, Finset.subset_univ _⟩
end ExpSr
section Taylor
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
omit [NumberField F] in
/-- 用归纳法证明关于代入值的断言。 -/ theorem mvPolyAeval_19 (s : Fin r → 𝓞 F) (Q : MvPolynomial (Fin r) ℤ) :
    DegreeCoeffCond 1 (mvPolyAux_25 s Q) (C (aeval s Q)) := by
  intro μ hμ
  have hμ0 : μ = 0 := by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hμ
    exact hμ
  subst hμ0
  rw [coeff_zero_C, ← constantCoeff_eq]
  unfold mvPolyAux_25
  induction Q using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
omit [NumberField F] in
/-- 求出 mvPolyAux_25 s (P + Q) 的等价表达式。 -/ theorem addEq_76 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    mvPolyAux_25 s (P + Q) = mvPolyAux_25 s P + mvPolyAux_25 s Q := map_add _ P Q
omit [NumberField F] in
/-- 求出 mvPolyAux_25 s (P * Q) 的等价表达式。 -/ theorem mulEq_143 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    mvPolyAux_25 s (P * Q) = mvPolyAux_25 s P * mvPolyAux_25 s Q := map_mul _ P Q
omit [NumberField F] in
/-- 求出 mvPolyAux_25 s (∑ i ∈ t, P i) 的等价表达式。 -/ theorem mvPolyEq_104 {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin r) ℤ) :
    mvPolyAux_25 s (∑ i ∈ t, P i) = ∑ i ∈ t, mvPolyAux_25 s (P i) := map_sum _ P t
omit [NumberField F] in
/-- 求出 mvPolyAux_25 s (∏ i ∈ t, P i ^ n i) 的等价表达式。 -/ theorem mvPolyEq_92 {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin
    r) ℤ)
    (n : ι → ℕ) : mvPolyAux_25 s (∏ i ∈ t, P i ^ n i) = ∏ i ∈ t, mvPolyAux_25 s (P i) ^ n i := by
  simp only [mvPolyAux_25, map_prod, map_pow]
omit [NumberField F] in
/-- 求出 mvPolyAux_25 s (∏ i ∈ t, P i) 的等价表达式。 -/ theorem prodEq_11 {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin r) ℤ) :
    mvPolyAux_25 s (∏ i ∈ t, P i) = ∏ i ∈ t, mvPolyAux_25 s (P i) := map_prod _ P t
omit [NumberField F] in
/-- 用归纳法证明与和式有关的存在性结论。 -/ theorem existsMvPoly_3 {ι : Type} [Fintype ι] (s : Fin r → 𝓞 F)
    (κ : ι → MvPolynomial (Fin r) ℤ) (hκ : ∀ j, aeval s (κ j) = 0) (n : ℕ) (x : MvPolynomial (Fin
        r) ℤ)
    (hx : x ∈ Ideal.span (Set.range κ) ^ n) : ∃ q : (Fin n → ι) → 𝓞 F,
      DegreeCoeffCond (n + 1) (mvPolyAux_25 s x) (∑ f, C (q f) * mvPolyAux_25 s (∏ k, κ (f k))) := by
  classical
  have hOneBd3 : ∀ j, DegreeCoeffCond 1 (mvPolyAux_25 s (κ j)) 0 := fun j => by
    have h := mvPolyAeval_19 s (κ j)
    rwa [hκ j, map_zero] at h
  have hzeroA : ∀ α : MvPolynomial (Fin r) (𝓞 F), DegreeCoeffCond 0 α 0 := fun _ μ hμ => absurd hμ
      (Nat.not_lt_zero _)
  have hprodA : ∀ (i : ℕ) (f : Fin i → ι), DegreeCoeffCond i (mvPolyAux_25 s (∏ k, κ (f k))) 0 := by
    intro i
    induction i with
    | zero => exact fun _ => hzeroA _
    | succ i ih =>
      intro f
      have h := coeffMulSumEqZero (hOneBd3 (f 0)) (ih (fun k => f k.succ))
      rw [show 1 + i = i + 1 by omega] at h
      simpa only [Fin.prod_univ_succ, mvPolyAux_25, map_mul] using h
  have htermA : ∀ (i : ℕ) (q : (Fin i → ι) → 𝓞 F), DegreeCoeffCond i (∑ f, C (q f) * mvPolyAux_25 s (∏ k, κ (f k))) 0 := by
    intro i q
    have h := DegreeCoeffCond.mprA (m := i) (Finset.univ : Finset (Fin i → ι))
      (α := fun f => C (q f) * mvPolyAux_25 s (∏ k, κ (f k))) (β := fun _ => 0)
      (fun f _ => by simpa only [zero_add] using coeffMulSumEqZero (hzeroA (C (q f))) (hprodA i f))
    simpa only [Finset.sum_const_zero] using h
  refine Submodule.pow_induction_on_left' (M := Ideal.span (Set.range κ))
    (C := fun n x _ => ∃ q : (Fin n → ι) → 𝓞 F, DegreeCoeffCond (n + 1) (mvPolyAux_25 s x) (∑ f, C (q f) * mvPolyAux_25 s (∏ k, κ (f k)))) ?_ ?_ ?_ hx
  · intro Q
    refine ⟨fun _ => aeval s Q, ?_⟩
    simpa [mvPolyAux_25] using mvPolyAeval_19 s Q
  · rintro x y i - - ⟨q, hq⟩ ⟨q', hq'⟩
    refine ⟨q + q', ?_⟩
    have h := DegreeCoeffCond.add hq hq'
    rw [← Finset.sum_add_distrib] at h
    simpa only [mvPolyAux_25, map_add, Pi.add_apply, add_mul] using h
  · rintro m hm i x - ⟨q, hq⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
    set A : MvPolynomial (Fin r) (𝓞 F) := ∑ j, C (aeval s (c j)) * mvPolyAux_25 s (κ j) with hAEqAdd
    set sm39 : MvPolynomial (Fin r) (𝓞 F) := ∑ f, C (q f) * mvPolyAux_25 s (∏ k, κ (f k)) with hBdefA
    have hA : DegreeCoeffCond 2 (mvPolyAux_25 s (∑ j, c j * κ j)) A := by
      have h := DegreeCoeffCond.mprA (m := 2) (Finset.univ : Finset ι)
        (α := fun j => mvPolyAux_25 s (c j) * mvPolyAux_25 s (κ j))
        (β := fun j => C (aeval s (c j)) * mvPolyAux_25 s (κ j))
        (fun j _ => DegreeCoeffCond.mul (m := 0) (k := 1) (mvPolyAeval_19 s (c j)) (hzeroA _)
          (fun μ _ => rfl) (hOneBd3 j))
      rw [hAEqAdd]
      simpa only [mvPolyAux_25, map_sum, map_mul] using h
    have hA0Aux : DegreeCoeffCond 1 A 0 := by
      have h := DegreeCoeffCond.mprA (m := 1) (Finset.univ : Finset ι)
        (α := fun j => C (aeval s (c j)) * mvPolyAux_25 s (κ j)) (β := fun _ => 0)
        (fun j _ => by simpa only [zero_add] using coeffMulSumEqZero (hzeroA (C (aeval s (c j)))) (hOneBd3
            j))
      rw [hAEqAdd]
      simpa only [Finset.sum_const_zero] using h
    have hm0 : DegreeCoeffCond 1 (mvPolyAux_25 s (∑ j, c j * κ j)) 0 := DegreeCoeffCond.trans' (DegreeCoeffCond.mono hA (by
        norm_num)) hA0Aux
    have hx0 : DegreeCoeffCond i (mvPolyAux_25 s x) 0 := DegreeCoeffCond.trans' (DegreeCoeffCond.mono hq (Nat.le_succ i)) (htermA i q)
    have h := DegreeCoeffCond.mul (m := 1) (k := i) hA hm0 hq hx0
    rw [show 1 + i + 1 = i.succ + 1 by omega] at h
    refine ⟨fun g => aeval s (c (g 0)) * q (fun k => g k.succ), ?_⟩
    have hsum : A * sm39 = ∑ g : Fin (i + 1) → ι, C (aeval s (c (g 0)) * q (fun k => g k.succ)) * mvPolyAux_25 s (∏ k, κ (g k)) := by
      rw [hAEqAdd, hBdefA, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (i + 1) => ι) _ _ ?_
      rintro ⟨j, f⟩
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ, Fin.cons_succ, mvPolyAux_25, map_mul]
      ring
    rw [← hsum]
    simpa only [mvPolyAux_25, map_mul] using h
end Taylor
section Bounds
variable {r : ℕ} {ℓ : ℝ}
/-- 逐步推得 DegreeOfCoeffCond ℓ k' P B'。 -/ theorem DegreeOfCoeffCond.mono {k k' : ℕ} {P : MvPolynomial (Fin r) ℤ} {B B' : ℝ} (h : DegreeOfCoeffCond ℓ k P B) (hk :
    k ≤ k')
    (hB : B ≤ B') : DegreeOfCoeffCond ℓ k' P B' := ⟨fun i => (h.1 i).trans hk, fun μ => (h.2 μ).trans hB⟩
/-- 逐步推得 DegreeOfCoeffCond ℓ k (P + P') (B + B')。 -/
theorem DegreeOfCoeffCond.add {k : ℕ} {P P' : MvPolynomial (Fin r) ℤ} {B B' : ℝ} (h : DegreeOfCoeffCond ℓ k P B)
    (h' : DegreeOfCoeffCond ℓ k P' B') : DegreeOfCoeffCond ℓ k (P + P') (B + B') := by
  refine ⟨fun i => (degreeOf_add_le i P P').trans (max_le (h.1 i) (h'.1 i)), fun μ => ?_⟩
  rw [show (P + P').coeff μ = P.coeff μ + P'.coeff μ by simp, Int.cast_add]
  calc |((P.coeff μ : ℤ) : ℝ) + ((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|((P.coeff μ : ℤ) : ℝ)| + |((P'.coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) := mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
    _ = |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) + |((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ
        * μ.degree) := (add_mul) _ _ _
    _ ≤ B + B' := add_le_add (h.2 μ) (h'.2 μ)
/-- 用归纳法证明和式的归属条件。 -/ theorem DegreeOfCoeffCond.mprA {ι : Type} {k : ℕ} (t : Finset ι) {P : ι → MvPolynomial (Fin r) ℤ} {B : ι → ℝ}
    (h : ∀ i ∈ t, DegreeOfCoeffCond ℓ k (P i) (B i)) : DegreeOfCoeffCond ℓ k (∑ i ∈ t, P i) (∑ i ∈ t, B i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun i => by simp [degreeOf_zero], fun μ => by simp⟩
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact DegreeOfCoeffCond.add (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i
        (Finset.mem_insert_of_mem hi))
/-- 分情况证明 DegreeOfCoeffCond (r := r) ℓ 0 1 1。 -/ theorem degreeOfOneCoeffOne : DegreeOfCoeffCond (r := r) ℓ 0 1 1 := by
  classical
  refine ⟨fun i => by simp [degreeOf_one], fun μ => ?_⟩
  rw [coeff_one]
  split_ifs with hμ
  · subst hμ
    simp
  · simp
/-- 用归纳法证明关于指数函数的断言。 -/ theorem DegreeOfCoeffCond.pow
    (hmul : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), DegreeOfCoeffCond ℓ k P B → DegreeOfCoeffCond ℓ k'
        P' B' → DegreeOfCoeffCond ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')))
    {p : MvPolynomial (Fin r) ℤ} {k : ℕ} {b : ℝ} (hb : 0 ≤ b) (h : DegreeOfCoeffCond ℓ k p b) (n : ℕ) :
    DegreeOfCoeffCond ℓ (n * k) (p ^ n) (b ^ n * Real.exp (k * r * (n : ℝ) ^ 2)) := by
  induction n with
  | zero => simpa using (degreeOfOneCoeffOne (r := r) (ℓ := ℓ))
  | succ n ih =>
    have h1 := hmul (n * k) k (p ^ n) p _ _ ih h
    rw [← pow_succ] at h1
    refine DegreeOfCoeffCond.mono h1 (le_of_eq (by ring)) ?_
    have hMulNonneg : (0 : ℝ) ≤ k * r := by positivity
    calc Real.exp (((n * k : ℕ) : ℝ) * r) * (b ^ n * Real.exp (k * r * (n : ℝ) ^ 2) * b)
        = b ^ (n + 1) * Real.exp (((n * k : ℕ) : ℝ) * r + k * r * (n : ℝ) ^ 2) := by
          rw [Real.exp_add, pow_succ]; ring
      _ ≤ b ^ (n + 1) * Real.exp (k * r * ((n + 1 : ℕ) : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hb _)
          push_cast
          nlinarith [mul_nonneg hMulNonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
/-- 用归纳法证明指数函数的归属条件。 -/ theorem DegreeOfCoeffCond.prodMemCard_2
    (hmul : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), DegreeOfCoeffCond ℓ k P B → DegreeOfCoeffCond ℓ k'
        P' B' → DegreeOfCoeffCond ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')))
    {ι : Type} (t : Finset ι) (p : ι → MvPolynomial (Fin r) ℤ) (n : ι → ℕ) {k : ℕ} {b : ℝ} (hb : 0
        ≤ b)
    (h : ∀ i ∈ t, DegreeOfCoeffCond ℓ k (p i) b) : DegreeOfCoeffCond ℓ ((∑ i ∈ t, n i) * k) (∏ i ∈ t, p i ^ n i)
      (b ^ (∑ i ∈ t, n i) * Real.exp (k * r * ((∑ i ∈ t, n i : ℕ) : ℝ) ^ 2)) := by
  classical
  -- 对 t 作归纳，分别处理初始情形与归纳步骤。
  induction t using Finset.induction_on with
  | empty => simpa using (degreeOfOneCoeffOne (r := r) (ℓ := ℓ))
  | @insert j t hj ih =>
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    set N := ∑ i ∈ t, n i
    set m := n j
    have hp := DegreeOfCoeffCond.pow hmul hb (h j (Finset.mem_insert_self j t)) m
    rcases Nat.eq_zero_or_pos m with hm | hm
    · rw [hm, pow_zero, one_mul, zero_add]
      exact ih'
    · have h1 := hmul (N * k) (m * k) _ _ _ _ ih' hp
      rw [mul_comm (∏ i ∈ t, p i ^ n i)] at h1
      refine DegreeOfCoeffCond.mono h1 (le_of_eq (by ring)) ?_
      have hMulNonneg : (0 : ℝ) ≤ k * r := by positivity
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hN : (0 : ℝ) ≤ N := by positivity
      calc Real.exp (((N * k : ℕ) : ℝ) * r) * (b ^ N * Real.exp (k * r * (N : ℝ) ^ 2) * (b ^ m * Real.exp (k * r * (m : ℝ) ^ 2)))
          = b ^ (m + N) * Real.exp (((N * k : ℕ) : ℝ) * r + k * r * (N : ℝ) ^ 2 + k * r * (m : ℝ)
              ^ 2) := by
            rw [Real.exp_add, Real.exp_add, pow_add]; ring
        _ ≤ b ^ (m + N) * Real.exp (k * r * ((m + N : ℕ) : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hb _)
            push_cast
            nlinarith [mul_nonneg (mul_nonneg hMulNonneg hN) (by linarith : (0 : ℝ) ≤ 2 * m - 1)]
end Bounds
end Arithmetic.AllDegreesForm.DegreeOfOneDegreeOfZeroTheory
end
end

section -- P.M38017
namespace Arithmetic.AllDegreesForm
/-- 将 code、inlDerivative 等组织成一组数据。 -/ structure CodeDenominatorFiniteCodeData : Prop where
  code : NumFieldIndicatorEq_2
  inlDerivative : NumFieldFinrankCond_59
  denominator : NumFieldLogCond_2
  finite : NumFieldHouseCond_2
  infinite : NumFieldFinrankCond_50
  kernel : MatrixMulVecCond
  matrixCard : ArithAllDegreesFormCond_26
  dualAux_3 : NumFieldHouseCond
  extend : NumFieldExpCond_4
  value : NumFieldValueCond
  generators : ArithAllDegreesFormCond_25
  mvPolyNorm : ArithAllDegreesFormCond_32
  maximal : IdealMvPolyCond_19
  codeAux : ArithAllDegreesFormCond_22
  power : ArithAllDegreesFormCond_27
  symbol : ArithAllDegreesFormCond_31
  codeAux_2 : ArithAllDegreesFormCond_30
  suppIdeal : ArithAllDegreesFormCond_23
  hkConstantCoeff : NumFieldFinProdFinEquivCond
  presentation : ArithAllDegreesFormCond_24
  data : ArithAllDegreesFormCond_20
/-- 由 h.data 推出 NumFieldIndicatorEq。 -/ theorem dualValue_2 (h : CodeDenominatorFiniteCodeData) : NumFieldIndicatorEq :=
  h.data (h.presentation (h.matrixCard h.code h.inlDerivative h.denominator h.finite h.infinite h.kernel) h.code h.extend) h.dualAux_3
    (h.suppIdeal h.dualAux_3 (h.symbol h.dualAux_3 h.value (h.generators h.dualAux_3 h.value) (h.mvPolyNorm h.dualAux_3 h.value)
      (h.power (h.codeAux h.maximal))) (h.codeAux_2 h.dualAux_3))
    h.hkConstantCoeff
end Arithmetic.AllDegreesForm
end

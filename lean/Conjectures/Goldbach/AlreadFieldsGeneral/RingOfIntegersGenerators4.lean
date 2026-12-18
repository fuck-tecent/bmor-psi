import Conjectures.Goldbach.AlreadFieldsGeneral.PrimeWeightedDegrees

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M46165 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.DerivationCharZeroCond
open NumberField Module Arithmetic.AllDegreesForm
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明共轭绝对值的上界。 -/
lemma houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house x _
/-- 改写后证明共轭绝对值的上界。 -/
lemma houseLeR {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  simpa [InfinitePlace.apply] using h (InfinitePlace.mk φ)
/-- 逐步推得Algebra.trace的上界。 -/
lemma traceFinrank (y : F) :
    |((Algebra.trace ℚ F y : ℚ) : ℝ)| ≤ finrank ℚ F * house y := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := y)
  have h1 : |((Algebra.trace ℚ F y : ℚ) : ℝ)| =
      ‖algebraMap ℚ ℂ (Algebra.trace ℚ F y)‖ := by
    rw [eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rw [h1, h]
  calc ‖∑ σ : F →ₐ[ℚ] ℂ, σ y‖ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ y‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house y :=
        Finset.sum_le_sum fun σ _ => norm_embedding_le_house y (σ : F →+* ℂ)
    _ = finrank ℚ F * house y := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]
/-- 改写后证明共轭绝对值的上界。 -/
lemma houseBound_6 (q : ℚ) : house (q : F) ≤ |(q : ℝ)| := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
/-- 由多项式不等式推出所需的n存在。 -/
lemma finrankBound_63 {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G) (hb : HouseFinrankCond_2 b G)
    (ξ : F) : ∃ n : Fin (finrank ℚ F) → ℤ, (∀ i, |(n i : ℝ)| ≤ 4 * finrank ℚ F * house ξ + 1) ∧
      house (ξ - ∑ i, (n i : F) * (b i : F)) ≤ 2 * finrank ℚ F * G := by
  obtain ⟨tendstoAux_16, b', hSpanGtWithLp, hb'⟩ := hb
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
  · have hsum : ξ - ∑ i, ((⌊B.repr ξ i⌋ : ℤ) : F) * (b i : F) =
        ∑ i, ((Int.fract (B.repr ξ i) : ℚ) : F) * (b i : F) := by
      nth_rewrite 1 [← B.sum_repr ξ]
      simp only [hB, Rat.smul_def, ← Finset.sum_sub_distrib, ← sub_mul, Int.fract]
      push_cast
      rfl
    rw [hsum]
    calc _ ≤ ∑ i, house (((Int.fract (B.repr ξ i) : ℚ) : F) * (b i : F)) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ _i : Fin (finrank ℚ F), 2 * G := Finset.sum_le_sum fun i _ => ?_
      _ = 2 * finrank ℚ F * G := by simp; ring
    have hq : |((Int.fract (B.repr ξ i) : ℚ) : ℝ)| ≤ 1 := by
      rw [abs_le]
      have h0 : (0 : ℝ) ≤ ((Int.fract (B.repr ξ i) : ℚ) : ℝ) := by
        exact_mod_cast Int.fract_nonneg _
      have h1 : ((Int.fract (B.repr ξ i) : ℚ) : ℝ) < 1 := by exact_mod_cast Int.fract_lt_one _
      constructor <;> linarith
    calc _ ≤ house ((Int.fract (B.repr ξ i) : ℚ) : F) * house (b i : F) := house_mul_le _ _
      _ ≤ 1 * (2 * G) :=
          mul_le_mul ((houseBound_6 _).trans hq) (tendstoAux_16 i) (house_nonneg _) zero_le_one
      _ = 2 * G := one_mul _
/-- 清分母后证明所需的n存在。 -/
lemma finrankBound_57 {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G) (hb : HouseFinrankCond_2 b G)
    (ρ M : 𝓞 F) (hM : M ≠ 0) (R : ℝ) (hR : ∀ w : InfinitePlace F, w (ρ : F) ≤ R * w (M : F)) :
    ∃ n : Fin (finrank ℚ F) → ℤ, (∀ i, |(n i : ℝ)| ≤ 4 * finrank ℚ F * R + 1) ∧
      ∀ w : InfinitePlace F,
        w ((ρ - M * ∑ i, (n i : 𝓞 F) * b i : 𝓞 F) : F) ≤ 2 * finrank ℚ F * G * w (M : F) := by
  have hM' : (M : F) ≠ 0 := by exact_mod_cast hM
  have hWMemM : ∀ w : InfinitePlace F, 0 < w (M : F) := fun w => w.pos_iff.mpr hM'
  have hq : house ((ρ : F) / M) ≤ R := houseLeR fun w => by
    rw [map_div₀, div_le_iff₀ (hWMemM w)]
    exact hR w
  obtain ⟨n, hn, hε⟩ := finrankBound_63 hG hb ((ρ : F) / M)
  refine ⟨n, fun i => (hn i).trans (by gcongr), fun w => ?_⟩
  have heq : ((ρ - M * ∑ i, (n i : 𝓞 F) * b i : 𝓞 F) : F) =
      (M : F) * ((ρ : F) / M - ∑ i, (n i : F) * (b i : F)) := by
    have hc : ∀ m : ℤ, ((m : 𝓞 F) : F) = (m : F) := fun m => by simp
    push_cast
    simp only [hc]
    field_simp
  rw [heq, map_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((houseBound w _).trans hε) (hWMemM w).le
/-- 用归纳法证明和式恒等式。 -/
lemma testBitEqK (D k : ℕ) (hk : k < 2 ^ D) :
    ∑ i : Fin D, (if k.testBit i then 2 ^ (i : ℕ) else 0) = k := by
  induction D generalizing k with
  | zero => simp at hk; simp [hk]
  | succ D ih =>
    rw [Fin.sum_univ_succ]
    have hk2Aux : k / 2 < 2 ^ D := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hk; exact hk
    have h := ih (k / 2) hk2Aux
    have hs : ∑ i : Fin D,
        (if k.testBit (i.succ : ℕ) then 2 ^ ((i.succ : Fin (D + 1)) : ℕ) else 0) =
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
/-- 借助单调性证明指数的上界。 -/
lemma expBound_54 {n : ℕ} (f : Fin n → 𝓞 F) (w : InfinitePlace F) (E : ℝ)
    (x : Fin n → ℝ) (hE : 0 ≤ E)
    (h : ∀ j, E * Real.exp (-x j) ≤ w (f j : F) ∧ w (f j : F) ≤ 4 * E * Real.exp (-x j)) :
    E ^ n * Real.exp (-∑ j, x j) ≤ w ((∏ j, f j : 𝓞 F) : F) ∧
      w ((∏ j, f j : 𝓞 F) : F) ≤ (4 * E) ^ n * Real.exp (-∑ j, x j) := by
  have hw : w ((∏ j, f j : 𝓞 F) : F) = ∏ j, w (f j : F) := by
    rw [show ((∏ j, f j : 𝓞 F) : F) = ∏ j, (f j : F) by push_cast; rfl]
    exact map_prod w.1 _ _
  have hl : E ^ n * Real.exp (-∑ j, x j) = ∏ j, (E * Real.exp (-x j)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, Finset.sum_neg_distrib]
  have hu : (4 * E) ^ n * Real.exp (-∑ j, x j) = ∏ j, (4 * E * Real.exp (-x j)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, Finset.sum_neg_distrib]
  rw [hw, hl, hu]
  constructor
  · gcongr with j
    · exact (h j).1
  · gcongr with j
    · exact (h j).2
/-- 改写后证明Algebra.norm的上界。 -/
lemma normBoundAux_11 (a : 𝓞 F) (ha : a ≠ 0) :
    (1 : ℝ) ≤ |((Algebra.norm ℚ (a : F) : ℚ) : ℝ)| := by
  rw [← Algebra.coe_norm_int]
  have h : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have h1 : (1 : ℤ) ≤ |Algebra.norm ℤ a| := Int.one_le_abs h
  push_cast
  exact_mod_cast h1
/-- 由线性关系推出InfinitePlace等条件同时成立。 -/
lemma infinitePlaceLeFinrank_2 (a : 𝓞 F) (ha : a ≠ 0) (A : ℝ) (hA : house (a : F) ≤ Real.exp A) :
    (∀ w : InfinitePlace F, 0 < w (a : F) ∧ 0 ≤ A - Real.log (w (a : F))) ∧
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - Real.log (w (a : F))) ≤ finrank ℚ F * A := by
  have ha' : (a : F) ≠ 0 := by exact_mod_cast ha
  have hpos : ∀ w : InfinitePlace F, 0 < w (a : F) := fun w => InfinitePlace.pos_iff.mpr ha'
  refine ⟨fun w => ⟨hpos w, ?_⟩, ?_⟩
  · have h1 : w (a : F) ≤ Real.exp A := (houseBound w _).trans hA
    have h2 := Real.log_le_log (hpos w) h1
    rw [Real.log_exp] at h2
    linarith
  · have diffExp : Real.log (∏ w : InfinitePlace F, w (a : F) ^ w.mult) =
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) := by
      rw [Real.log_prod (fun w _ => pow_ne_zero _ (hpos w).ne')]
      simp [Real.log_pow]
    have hgeAux : 0 ≤ Real.log (∏ w : InfinitePlace F, w (a : F) ^ w.mult) := by
      rw [InfinitePlace.prod_eq_abs_norm]
      exact Real.log_nonneg (by exact_mod_cast normBoundAux_11 a ha)
    have hd : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hsplit : ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - Real.log (w (a : F))) =
        (∑ w : InfinitePlace F, (w.mult : ℝ)) * A -
          ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [hsplit, hd, ← diffExp]
    linarith
/-- 借助单调性证明所需的z存在。 -/
lemma coeffNe (a : 𝓞 F) (ha : a ≠ 0) (A : ℝ) (hA : house (a : F) ≤ Real.exp A) :
    ∃ z : 𝓞 F, ∀ w : InfinitePlace F, finrankExp F * Real.exp A ≤ w ((a * z : 𝓞 F) : F) ∧
      w ((a * z : 𝓞 F) : F) ≤ 3 * finrankExp F * Real.exp A := by
  have ha' : (a : F) ≠ 0 := by exact_mod_cast ha
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F) with hIdef
  have hI : I ≠ 0 := by
    rw [hIdef, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact ha'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, (fun _ => Real.exp A) w ^ w.mult := by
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
/-- 由线性关系推出所需的u存在。 -/
lemma infinitePlaceLeExp (A : ℝ) (x : InfinitePlace F → ℝ)
    (hx : ∑ w : InfinitePlace F, (w.mult : ℝ) * x w ≤ finrank ℚ F * A) :
    ∃ u : 𝓞 F, ∀ w : InfinitePlace F, finrankExp F * Real.exp (A - x w) ≤ w (u : F) ∧
      w (u : F) ≤ 3 * finrankExp F * Real.exp (A - x w) := by
  have hd : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hnorm :
      ((FractionalIdeal.absNorm (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, (fun w => Real.exp (A - x w)) w ^ w.mult := by
    rw [FractionalIdeal.absNorm_one]
    simp only [← Real.exp_nat_mul]
    rw [← Real.exp_sum]
    push_cast
    apply Real.one_le_exp
    have hsplit : ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - x w) =
        (∑ w : InfinitePlace F, (w.mult : ℝ)) * A - ∑ w : InfinitePlace F, (w.mult : ℝ) * x w := by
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
/-- 用归纳法证明所需的n存在。 -/
lemma rangeEq_32 {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G) (hb : HouseFinrankCond_2 b G)
    (M : ℕ → 𝓞 F) (hM : ∀ k, M k ≠ 0) (R H : ℝ)
    (infinitePlaceAux_41 : ∀ k (w : InfinitePlace F), w (M k : F) ≤ R * w (M (k + 1) : F))
    (y : 𝓞 F) (hy : ∀ w : InfinitePlace F, w (y : F) ≤ H * w (M 0 : F)) (K : ℕ) :
    ∃ (n : ℕ → Fin (finrank ℚ F) → ℤ) (ρ : 𝓞 F),
      y = ∑ k ∈ Finset.range (K + 1), M k * ∑ i, (n k i : 𝓞 F) * b i + ρ ∧
      (∀ w : InfinitePlace F, w (ρ : F) ≤ 2 * finrank ℚ F * G * w (M K : F)) ∧
      ∀ k i, |(n k i : ℝ)| ≤ 4 * finrank ℚ F * max H (2 * finrank ℚ F * G * R) + 1 := by
  have hd : (0 : ℝ) ≤ 4 * finrank ℚ F := by positivity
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
        _ ≤ 2 * finrank ℚ F * G * (R * w (M (K + 1) : F)) :=
          mul_le_mul_of_nonneg_left (infinitePlaceAux_41 K w) h2
        _ = _ := by ring
    obtain ⟨n', hn', hLamBd4⟩ := finrankBound_57 hG hb ρ (M (K + 1)) (hM (K + 1)) _ hR
    refine ⟨fun k => if k = K + 1 then n' else n k,
      ρ - M (K + 1) * ∑ i, (n' i : 𝓞 F) * b i, ?_, hLamBd4, fun k i => ?_⟩
    · beta_reduce
      rw [Finset.sum_range_succ]
      simp only [ite_true]
      have hs : ∑ k ∈ Finset.range (K + 1),
          M k * ∑ i, ((if k = K + 1 then n' else n k) i : 𝓞 F) * b i =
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
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
/-- 改写后证明共轭绝对值的上界。 -/
private theorem houseBound_34 {F : Type} [Field F] [NumberField F] (x y : F) :
    house (x - y) ≤ house x + house y := by
  unfold house
  rw [map_sub]
  exact norm_sub_le _ _
/-- 由多项式不等式推出该量至少为一。 -/
private theorem oneLeMax {F : Type} [Field F] [NumberField F] {r : ℕ} {s : Fin r → 𝓞 F}
    {ℓ Λ : ℝ} (hs : EqnMonicCond s ℓ Λ) : 1 ≤ Λ ∧ (r : ℝ) ≤ Λ := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hdisc : 0 ≤ logRootDiscriminant F := by
    unfold logRootDiscriminant
    refine div_nonneg (Real.log_nonneg ?_) (by positivity)
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    have h' : ((1 : ℤ) : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := by exact_mod_cast h
    simpa using h'
  have hdiff : 0 ≤ logAux_4 F := by
    unfold logAux_4 finrankExp
    have he := Real.one_le_exp hdisc
    have hd2Core : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h1 : (1 : ℝ) ≤ 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) := by
      nlinarith
    linarith [Real.log_nonneg h1]
  have hPowLeJ_5 : 4 ≤ Real.log (expLog F) := by
    unfold expLog
    rw [Real.log_exp]
    nlinarith [Real.log_nonneg hd]
  have h := hs.size.2.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  constructor <;> linarith
/-- 化简后证明差恒等式。 -/
private theorem subEq_161 {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)
    (P Q : MvPolynomial (Fin r) ℤ) : mvPolyAux_25 s (P - Q) = mvPolyAux_25 s P - mvPolyAux_25 s Q := by
  simp only [mvPolyAux_25, map_sub]
/-- 化简后证明和式恒等式。 -/
private theorem addEq_76 {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)
    (P Q : MvPolynomial (Fin r) ℤ) : mvPolyAux_25 s (P + Q) = mvPolyAux_25 s P + mvPolyAux_25 s Q := by
  simp only [mvPolyAux_25, map_add]
/-- 由hμ推出DegreeHouseCond。 -/
private theorem ltOfLtOfLe_3 {F : Type} [Field F] [NumberField F] {r : ℕ} {ℓ B B' : ℝ} {a m : ℕ}
    {η : MvPolynomial (Fin r) (𝓞 F)} (ha : a ≤ m) (hB : B ≤ B') (h : DegreeHouseCond ℓ m η B) :
    DegreeHouseCond ℓ a η B' :=
  fun μ hμ => (h μ (lt_of_lt_of_le hμ ha)).trans hB
/-- 借助单调性证明DegreeHouseCond。 -/
private theorem coeffSubCoeff {F : Type} [Field F] [NumberField F] {r : ℕ} {ℓ B B' : ℝ} {m : ℕ}
    {η η' : MvPolynomial (Fin r) (𝓞 F)} (h : DegreeHouseCond ℓ m η B) (h' : DegreeHouseCond ℓ m η' B') :
    DegreeHouseCond ℓ m (η - η') (B + B') := by
  intro μ hμ
  rw [coeff_sub]
  have hsub : (((η.coeff μ - η'.coeff μ : 𝓞 F)) : F) = (η.coeff μ : F) - (η'.coeff μ : F) := by
    push_cast; rfl
  rw [hsub]
  calc house ((η.coeff μ : F) - (η'.coeff μ : F)) * Real.exp (ℓ * μ.degree)
      ≤ (house (η.coeff μ : F) + house (η'.coeff μ : F)) * Real.exp (ℓ * μ.degree) := by
        gcongr
        exact houseBound_34 _ _
    _ = house (η.coeff μ : F) * Real.exp (ℓ * μ.degree)
        + house (η'.coeff μ : F) * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (h μ hμ) (h' μ hμ)
/-- 化简后证明DegreeOfCoeffCond。 -/
private theorem mvPolyAux_334 {r : ℕ} {ℓ B : ℝ} (k : ℕ) (hB : 0 ≤ B) :
    DegreeOfCoeffCond ℓ k (0 : MvPolynomial (Fin r) ℤ) B :=
  ⟨fun i => by simp [degreeOf_zero], fun μ => by simpa using hB⟩
/-- 借助单调性证明DegreeOfCoeffCond。 -/
private theorem bAux {r : ℕ} {ℓ B B' B'' : ℝ} {k k' n : ℕ}
    {P P' : MvPolynomial (Fin r) ℤ} (h : DegreeOfCoeffCond ℓ k P B) (h' : DegreeOfCoeffCond ℓ k' P' B') (hk : k ≤ n)
    (hk' : k' ≤ n) (hB : B + B' ≤ B'') : DegreeOfCoeffCond ℓ n (P + P') B'' := by
  refine ⟨fun i => (degreeOf_add_le i P P').trans
    (max_le ((h.1 i).trans hk) ((h'.1 i).trans hk')), fun μ => ?_⟩
  have hc : (P + P').coeff μ = P.coeff μ + P'.coeff μ := by simp
  rw [hc, Int.cast_add]
  calc |((P.coeff μ : ℤ) : ℝ) + ((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|((P.coeff μ : ℤ) : ℝ)| + |((P'.coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) := by
        gcongr
        exact abs_add_le _ _
    _ = |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
        + |((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (h.2 μ) (h'.2 μ)
    _ ≤ B'' := hB
/-- 由多项式不等式推出指数的上界。 -/
private theorem expBound_33 {m a r : ℕ} {Λ C : ℝ} (ham : a + 1 ≤ m) (hr : (r : ℝ) ≤ Λ)
    (hΛ : 1 ≤ Λ) (hC : 1 ≤ C) :
    C + Real.exp (2 * ((4 * a + 1 : ℕ) : ℝ) * r) * (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C) ≤
      Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C := by
  have hENNRealEq_10 : (a : ℝ) + 1 ≤ m := by exact_mod_cast ham
  have hm1 : (1 : ℝ) ≤ m := by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set X := 2 * ((4 * a + 1 : ℕ) : ℝ) * r + 70 * ((a : ℝ) + 1) ^ 2 * Λ with hX
  clear_value X
  have hClosedBallMembership : 0 ≤ X := by rw [hX]; push_cast; positivity
  have hmul : Real.exp (2 * ((4 * a + 1 : ℕ) : ℝ) * r) * (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C)
      = Real.exp X * C := by rw [hX, Real.exp_add]; ring
  rw [hmul]
  have h2 : (2 : ℝ) ≤ Real.exp Λ := by linarith [Real.add_one_le_exp 1, Real.exp_le_exp.mpr hΛ]
  have hXLeMax : X + Λ ≤ 80 * (m : ℝ) ^ 2 * Λ := by
    rw [hX]; push_cast
    have h1 : 2 * (4 * (a : ℝ) + 1) * r ≤ 8 * m * Λ := by
      have : 2 * (4 * (a : ℝ) + 1) ≤ 8 * m := by linarith
      calc 2 * (4 * (a : ℝ) + 1) * r ≤ 8 * m * r := by gcongr
        _ ≤ 8 * m * Λ := by gcongr
    have h2' : 70 * ((a : ℝ) + 1) ^ 2 * Λ ≤ 70 * (m : ℝ) ^ 2 * Λ := by
      have : ((a : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
      have hValueNonneg_23 : 0 ≤ Λ := by linarith
      nlinarith
    have h3 : 8 * (m : ℝ) * Λ + Λ ≤ 9 * (m : ℝ) ^ 2 * Λ := by
      have : 8 * (m : ℝ) + 1 ≤ 9 * (m : ℝ) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hC0Aux : 0 ≤ C := by linarith
  have he1 : 1 ≤ Real.exp X := Real.one_le_exp hClosedBallMembership
  calc C + Real.exp X * C ≤ 2 * Real.exp X * C := by nlinarith
    _ ≤ Real.exp Λ * Real.exp X * C := by gcongr
    _ = Real.exp (X + Λ) * C := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C := by gcongr
/-- 用归纳法证明所需的R存在。 -/
private theorem mvPolyExp_2 (hN : NumberFieldHouseCond) (hS : NumberFieldMvPolyCond_30) {F : Type} [Field F]
    [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ Λ : ℝ} (hs : EqnMonicCond s ℓ Λ) :
    ∀ n a : ℕ, a + n = m → ∀ (Q : MvPolynomial (Fin r) ℤ) (C : ℝ), 1 ≤ C →
      DegreeCoeffCond a (mvPolyAux_25 s Q) 0 → DegreeHouseCond ℓ m (mvPolyAux_25 s Q) C →
      ∃ R, DegreeCoeffCond m (mvPolyAux_25 s R) (mvPolyAux_25 s Q) ∧
        DegreeOfCoeffCond ℓ (4 * m) R (n * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n * C) := by
  obtain ⟨hΛ, hr⟩ := oneLeMax hs
  have hD : 1 ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) := Real.one_le_exp (by positivity)
  intro n
  induction n with
  | zero =>
    intro a ha Q C hC hQ _
    simp only [add_zero] at ha
    subst ha
    refine ⟨0, fun μ hμ => ?_, mvPolyAux_334 _ (by simp)⟩
    rw [hQ μ hμ]
    simp [mvPolyAux_25]
  | succ n ih =>
    intro a ha Q C hC hQ hqcCore
    have ham : a + 1 ≤ m := by omega
    obtain ⟨P', hFoldrCoeffEq, hValuationEqBy_10⟩ := hS F r a s ℓ Λ C hs hC Q hQ (ltOfLtOfLe_3 ham le_rfl hqcCore)
    have matrixAux_954 := (hN F r (4 * a + 1) 0 m s ℓ (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C) 0
      hs.normLeHeight).1 P' hValuationEqBy_10
    have hQ' : DegreeHouseCond ℓ m (mvPolyAux_25 s (Q - P')) (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C) := by
      rw [subEq_161]
      exact ltOfLtOfLe_3 le_rfl (expBound_33 ham hr hΛ hC) (coeffSubCoeff hqcCore matrixAux_954)
    have hMvPolyEqBy_13 : DegreeCoeffCond (a + 1) (mvPolyAux_25 s (Q - P')) 0 := by
      intro μ hμ
      rw [subEq_161, coeff_sub, hFoldrCoeffEq μ hμ, sub_self]
      simp
    obtain ⟨R, hREqLeAntisymm, factorialAux_189⟩ := ih (a + 1) (by omega) (Q - P') _
      (one_le_mul_of_one_le_of_one_le hD hC) hMvPolyEqBy_13 hQ'
    refine ⟨R + P', fun μ hμ => ?_, bAux factorialAux_189 hValuationEqBy_10 le_rfl (by omega) ?_⟩
    · have hc : (mvPolyAux_25 s R + mvPolyAux_25 s P').coeff μ
          = (mvPolyAux_25 s R).coeff μ + (mvPolyAux_25 s P').coeff μ := by simp
      rw [addEq_76, hc, hREqLeAntisymm μ hμ, subEq_161, coeff_sub, sub_add_cancel]
    · have hE : Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) := by
        have hENNRealEq_10 : (a : ℝ) + 1 ≤ m := by exact_mod_cast ham
        have : ((a : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
        gcongr
        norm_num
      have hDn : Real.exp (80 * (m : ℝ) ^ 2 * Λ) ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) :=
        le_self_pow₀ hD (by omega)
      have hC0Aux : 0 ≤ C := by linarith
      have hECImpl := mul_le_mul_of_nonneg_right (hE.trans hDn) hC0Aux
      calc (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n * (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C)
            + Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C
          ≤ (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C
            + Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by
            have hp : (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n
                * (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C)
                = (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by ring
            linarith
        _ = ((n + 1 : ℕ) : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by
            push_cast; ring
/-- 由多项式不等式推出指数的上界。 -/
private theorem expBd8 {m : ℕ} {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    Real.exp (3 * m * Λ) + m * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ) ≤
      Real.exp (200 * (m : ℝ) ^ 3 * Λ) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hValueNonneg_23 : 0 ≤ Λ := by linarith
  have hpowA : Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m = Real.exp (80 * (m : ℝ) ^ 3 * Λ) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hAlgebraMapBound_7 : (m : ℝ) ≤ Real.exp (m * Λ) := by
    have := Real.add_one_le_exp (m * Λ)
    nlinarith
  have h2 : (2 : ℝ) ≤ Real.exp (m * Λ) := by
    have := Real.add_one_le_exp (m * Λ)
    nlinarith
  set Y := 80 * (m : ℝ) ^ 3 * Λ + 11 * m * Λ with hY
  clear_value Y
  have hA : Real.exp (3 * m * Λ) ≤ Real.exp Y := by
    rw [hY]; gcongr; nlinarith [pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) 3]
  have hB : (m : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ) ≤ Real.exp Y := by
    rw [hpowA, hY, show 80 * (m : ℝ) ^ 3 * Λ + 11 * m * Λ
      = m * Λ + 80 * (m : ℝ) ^ 3 * Λ + 10 * m * Λ by ring, Real.exp_add, Real.exp_add]
    gcongr
  have hC : Y + m * Λ ≤ 200 * (m : ℝ) ^ 3 * Λ := by
    rw [hY]
    have : 12 * (m : ℝ) ≤ 120 * (m : ℝ) ^ 3 := by nlinarith
    nlinarith
  calc Real.exp (3 * m * Λ) + m * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ)
      ≤ 2 * Real.exp Y := by linarith
    _ ≤ Real.exp (m * Λ) * Real.exp Y := by gcongr
    _ = Real.exp (Y + m * Λ) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (200 * (m : ℝ) ^ 3 * Λ) := by gcongr
/-- 由线性关系推出该结论。 -/
theorem expSubEq : ArithAllDegreesFormCond_23 := by
  intro hN hS hNS F _ _ r m s ℓ Λ B hs hB P hP
  obtain ⟨hΛ, -⟩ := oneLeMax hs
  obtain ⟨P₀, hMvPoly_42, hMvPoly_35⟩ := hNS F r m s ℓ Λ B hs hB (mvPolyAux_25 s P) hP
  have hQ : DegreeHouseCond ℓ m (mvPolyAux_25 s (P - P₀)) (Real.exp (10 * m * Λ)) := by
    rw [subEq_161]; exact hMvPoly_42
  have h10Aux : 1 ≤ Real.exp (10 * m * Λ) := Real.one_le_exp (by positivity)
  obtain ⟨R, hREqLeAntisymm, factorialAux_189⟩ := mvPolyExp_2 hN hS hs m 0 (zero_add m) (P - P₀) _ h10Aux
    (fun μ hμ => absurd hμ (Nat.not_lt_zero _)) hQ
  refine ⟨P₀ + R, fun μ hμ => ?_, bAux hMvPoly_35 factorialAux_189 (by omega) le_rfl ?_⟩
  · have hc : (mvPolyAux_25 s P₀ + mvPolyAux_25 s R).coeff μ
        = (mvPolyAux_25 s P₀).coeff μ + (mvPolyAux_25 s R).coeff μ := by simp
    rw [addEq_76, hc, hREqLeAntisymm μ hμ, subEq_161, coeff_sub, add_sub_cancel]
  · linarith [expBd8 (m := m) hΛ]
/-- 由expSubEq推出该结论。 -/
theorem arithAllDegreesForm_23 : ArithAllDegreesFormCond_23 := expSubEq
end Arithmetic.AllDegreesForm
end
end

/- P.M39103 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module Arithmetic.AllDegreesForm.DerivationCharZeroCond
variable {F : Type} [Field F] [NumberField F]
/-- 由多项式不等式推出所需的c存在。 -/
private lemma mulEqValue {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G)
    (hb : HouseFinrankCond_2 b G) (a : 𝓞 F) (ha : a ≠ 0) (D g : ℕ) (hg : 1 ≤ g) (t : Fin (D + 1) → 𝓞 F)
    (selA : ℕ → Fin (D + 1) → Bool) (M : ℕ → 𝓞 F) (hM0Aux : ∀ k, M k ≠ 0) (hdvd : ∀ k, a ∣ M k)
    (hUnivEq_11 : ∀ k, k < 2 ^ D → M k = (∏ j ∈ Finset.univ.filter (fun j => selA k j = true), t j) *
      (g : 𝓞 F) ^ (Finset.univ.filter (fun j => ¬ selA k j = true)).card)
    (R X : ℝ) (infinitePlaceAux_41 : ∀ k (w : InfinitePlace F), w (M k : F) ≤ R * w (M (k + 1) : F))
    (hOneBound_24 : ∀ w : InfinitePlace F, 1 ≤ w (M 0 : F))
    (hlast : ∀ w : InfinitePlace F,
      2 * finrank ℚ F * G * w (M (2 ^ D - 1) : F) ≤ X * w (a : F)) (x : 𝓞 F) :
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (D + 1)) → ℤ) (x₁ : 𝓞 F),
      a * x = ∑ i, valueAux t (c i) * b i + a * x₁ ∧ house (x₁ : F) ≤ X ∧
      ∀ i J, |(c i J : ℝ)| ≤ 2 ^ D * ((4 * finrank ℚ F * max (house ((a * x : 𝓞 F) : F))
        (2 * finrank ℚ F * G * R) + 1) * (g : ℝ) ^ (D + 1)) := by
  classical
  have hH0 : 0 ≤ house ((a * x : 𝓞 F) : F) := house_nonneg _
  have hy : ∀ w : InfinitePlace F,
      w ((a * x : 𝓞 F) : F) ≤ house ((a * x : 𝓞 F) : F) * w (M 0 : F) := by
    intro w
    have h1 := hOneBound_24 w
    have h3 := houseBound w ((a * x : 𝓞 F) : F)
    nlinarith
  obtain ⟨n, ρ, hSubmEqBy, hρ, hn⟩ :=
    rangeEq_32 hG hb M hM0Aux R _ infinitePlaceAux_41 (a * x) hy (2 ^ D - 1)
  rw [Nat.sub_add_cancel Nat.one_le_two_pow] at hSubmEqBy
  have hByEq_249 : a ∣ ρ := by
    have : ρ = a * x - ∑ k ∈ Finset.range (2 ^ D), M k * ∑ i, (n k i : 𝓞 F) * b i := by
      rw [hSubmEqBy]; ring
    rw [this]
    exact dvd_sub (dvd_mul_right a x) (Finset.dvd_sum fun k _ => (hdvd k).mul_right _)
  obtain ⟨x₁, hx₁⟩ := hByEq_249
  refine ⟨fun i J => ∑ k ∈ Finset.range (2 ^ D),
    if J = Finset.univ.filter (fun j => selA k j = true) then
      n k i * (g : ℤ) ^ (Finset.univ.filter (fun j => ¬ selA k j = true)).card else 0,
    x₁, ?_, ?_, fun i J => ?_⟩
  · have hvalAux : ∀ i, valueAux t (fun J => ∑ k ∈ Finset.range (2 ^ D),
        if J = Finset.univ.filter (fun j => selA k j = true) then
          n k i * (g : ℤ) ^ (Finset.univ.filter (fun j => ¬ selA k j = true)).card else 0) =
        ∑ k ∈ Finset.range (2 ^ D), (n k i : 𝓞 F) * M k := by
      intro i
      simp only [valueAux, phaseAux, Finset.empty_subset, ite_true, Finset.sdiff_empty]
      push_cast
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hUnivEq_11 k (Finset.mem_range.mp hk)]
      ring
    simp_rw [hvalAux]
    rw [← hx₁]
    nth_rw 1 [hSubmEqBy]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  · apply houseLeR
    intro w
    have hwa : 0 < w (a : F) := by
      rw [InfinitePlace.pos_iff]; exact_mod_cast ha
    have h1 := hρ w
    have h2 := hlast w
    have aevalAux_83 : w (ρ : F) = w (a : F) * w (x₁ : F) := by
      rw [hx₁]; push_cast; exact map_mul w _ _
    rw [aevalAux_83] at h1
    exact le_of_mul_le_mul_left (by nlinarith) hwa
  · have hcard : ∀ k, (Finset.univ.filter (fun j : Fin (D + 1) => ¬ selA k j = true)).card ≤ D + 1 :=
      fun k => (Finset.card_filter_le _ _).trans (by simp)
    have hg0 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k ∈ Finset.range (2 ^ D), (4 * finrank ℚ F * max (house ((a * x : 𝓞 F) : F))
          (2 * finrank ℚ F * G * R) + 1) * (g : ℝ) ^ (D + 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · rw [abs_mul, abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ g) _)]
            have h1 := pow_le_pow_right₀ hg0 (hcard k)
            have h3 := hn k i
            have : 0 ≤ (g : ℝ) ^ (Finset.univ.filter (fun j => ¬ selA k j = true)).card := by
              positivity
            calc _ ≤ (4 * finrank ℚ F * max (house ((a * x : 𝓞 F) : F))
                  (2 * finrank ℚ F * G * R) + 1) *
                  (g : ℝ) ^ (Finset.univ.filter (fun j => ¬ selA k j = true)).card := by gcongr
              _ ≤ _ := by gcongr
          · simp only [abs_zero]
            have : 0 ≤ 4 * (finrank ℚ F : ℝ) * max (house ((a * x : 𝓞 F) : F))
                (2 * finrank ℚ F * G * R) + 1 := by
              have := le_max_left (house ((a * x : 𝓞 F) : F)) (2 * finrank ℚ F * G * R)
              positivity
            positivity
      _ = _ := by simp
/-- 由多项式不等式推出指数的上界。 -/
private lemma finrankBound_10 (G A : ℝ) (hG : 1 ≤ G)
    (hsize : logAux_4 F + Real.log (2 * G) ≤ A) :
    (1 : ℝ) ≤ finrank ℚ F ∧ 2 * (finrank ℚ F : ℝ) ^ 2 ≤ finrankExp F ∧
      6 * finrankExp F * G ≤ Real.exp A ∧ 0 ≤ A := by
  have hd1Core : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hByEq_16 : 0 ≤ logRootDiscriminant F := by
    unfold logRootDiscriminant
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    have := NumberField.discr_ne_zero F
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs this
  have hFinrankEqRpowInvNatCastPow : 2 * (finrank ℚ F : ℝ) ^ 2 ≤ finrankExp F := by
    rw [finrankExp]
    have := Real.one_le_exp_iff.mpr hByEq_16
    nlinarith [sq_nonneg (finrank ℚ F : ℝ)]
  have coeffFinsupp_4 : 2 ≤ finrankExp F := by nlinarith
  have hValueNonneg_40 : 6 * finrankExp F * G ≤ Real.exp A := by
    have h1 : Real.log (3 * finrankExp F) + Real.log (2 * G) ≤ A := by
      have : Real.log (3 * finrankExp F) ≤ logAux_4 F := by
        rw [logAux_4]; linarith
      linarith
    rw [← Real.log_mul (by positivity) (by positivity)] at h1
    have := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (by positivity)] at this
    linarith
  refine ⟨hd1Core, hFinrankEqRpowInvNatCastPow, hValueNonneg_40, Real.one_le_exp_iff.mp (by nlinarith)⟩
/-- 由多项式不等式推出幂的上界。 -/
private lemma powLeMax_2 (d G μ e H g : ℝ) (D : ℕ) (hd : 1 ≤ d) (hG : 1 ≤ G)
    (hμ : 2 * d ^ 2 ≤ μ) (he : 6 * μ * G ≤ e) (hD : 2 ≤ D) (hg : g ≤ μ * e + 1) (hg1 : 1 ≤ g)
    (hH : 0 ≤ H) :
    2 * d * G * (4 * (μ * e)) ^ (D + 1) ≤ e ^ (10 * D) ∧
      2 ^ D * ((4 * d * max H (2 * d * G * (4 ^ (D + 1) * e)) + 1) * g ^ (D + 1)) ≤
        e ^ (10 * D) * (1 + H) := by
  have coeffFinsupp_4 : 2 ≤ μ := by nlinarith
  have he1 : 1 ≤ e := by nlinarith
  have hExpEqBy_14 : 4 ≤ e := by nlinarith
  have h8Aux : 4 * (μ * e) ≤ e ^ 2 := by nlinarith
  have hDLeCard : 2 * d * G ≤ e := by nlinarith
  constructor
  · calc 2 * d * G * (4 * (μ * e)) ^ (D + 1) ≤ e * (e ^ 2) ^ (D + 1) := by gcongr
      _ = e ^ (2 * D + 3) := by ring
      _ ≤ e ^ (10 * D) := pow_le_pow_right₀ he1 (by omega)
  · set R := (4 : ℝ) ^ (D + 1) * e with maxAux_118
    have idealAux_67 : (1 : ℝ) ≤ 4 ^ (D + 1) := one_le_pow₀ (by norm_num)
    have hR1 : 1 ≤ R := by nlinarith
    have hc0 : 1 ≤ 2 * d * G * R := by
      have : 1 ≤ 2 * d * G := by nlinarith
      nlinarith
    have hmax : 4 * d * max H (2 * d * G * R) + 1 ≤ (4 * d * (2 * d * G * R) + 1) * (1 + H) := by
      rcases le_total H (2 * d * G * R) with h | h
      · have hp : 0 ≤ 4 * d * (2 * d * G * R) := by positivity
        rw [max_eq_right h]; nlinarith [mul_nonneg hp hH]
      · have hp : 0 ≤ 4 * d * H := by positivity
        rw [max_eq_left h]; nlinarith [mul_le_mul_of_nonneg_left hc0 hp]
    have h4 : 4 * d * (2 * d * G * R) + 1 ≤ e ^ (D + 3) := by
      have hLogEq_13 : (4 : ℝ) ^ (D + 1) ≤ e ^ (D + 1) := pow_le_pow_left₀ (by norm_num) hExpEqBy_14 _
      have h10Aux : 10 * d ^ 2 * G ≤ e := by nlinarith
      have hd2Core : (1 : ℝ) ≤ d ^ 2 := one_le_pow₀ hd
      have h1 : 1 ≤ 2 * d ^ 2 * G * 4 ^ (D + 1) * e := by
        have : 1 ≤ 2 * d ^ 2 * G := by nlinarith
        have : 1 ≤ 2 * d ^ 2 * G * 4 ^ (D + 1) := by nlinarith
        nlinarith
      calc 4 * d * (2 * d * G * R) + 1 = 8 * d ^ 2 * G * 4 ^ (D + 1) * e + 1 := by
            rw [maxAux_118]; ring
        _ ≤ 10 * d ^ 2 * G * 4 ^ (D + 1) * e := by nlinarith
        _ ≤ e * e ^ (D + 1) * e := by gcongr
        _ = e ^ (D + 3) := by ring
    have h2Aux_5 : (2 : ℝ) ^ D ≤ e ^ D := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have hgECore : g ≤ e ^ 2 := by nlinarith
    calc (2 : ℝ) ^ D * ((4 * d * max H (2 * d * G * R) + 1) * g ^ (D + 1))
        ≤ e ^ D * ((e ^ (D + 3) * (1 + H)) * (e ^ 2) ^ (D + 1)) := by
          gcongr
          exact hmax.trans (by gcongr)
      _ = e ^ (4 * D + 5) * (1 + H) := by ring
      _ ≤ e ^ (10 * D) * (1 + H) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ he1 (by omega)) (by linarith)
omit [NumberField F] in
/-- 清分母后证明InfinitePlace等条件同时成立。 -/
private lemma infinitePlaceLePow_2 (a : 𝓞 F) (M : ℕ → 𝓞 F) (D : ℕ) (E A : ℝ) (hE : 1 ≤ E)
    (lam : InfinitePlace F → ℝ) (hlam : ∀ w, lam w = A - Real.log (w (a : F)))
    (hpos : ∀ w : InfinitePlace F, 0 < w (a : F)) (hLamNonneg_2 : ∀ w, 0 ≤ lam w)
    (hLamLeA : ∀ w, lam w / 2 ^ D ≤ A) (cut : ℕ → ℕ) (hCutEqMin : ∀ k, cut k = min k (2 ^ D - 1))
    (hMb : ∀ k (w : InfinitePlace F),
      E ^ (D + 1) * Real.exp (-(lam w * cut k / 2 ^ D)) ≤ w (M k : F) ∧
        w (M k : F) ≤ (4 * E) ^ (D + 1) * Real.exp (-(lam w * cut k / 2 ^ D))) :
    (∀ k (w : InfinitePlace F), w (M k : F) ≤ 4 ^ (D + 1) * Real.exp A * w (M (k + 1) : F)) ∧
      (∀ w : InfinitePlace F, 1 ≤ w (M 0 : F)) ∧
      ∀ w : InfinitePlace F, w (M (2 ^ D - 1) : F) ≤ (4 * E) ^ (D + 1) * w (a : F) := by
  have h2D : (0 : ℝ) < 2 ^ D := by positivity
  refine ⟨fun k w => ?_, fun w => ?_, fun w => ?_⟩
  · have hc : (cut (k + 1) : ℝ) ≤ cut k + 1 := by
      exact_mod_cast (show cut (k + 1) ≤ cut k + 1 by rw [hCutEqMin, hCutEqMin]; omega)
    have hl := hLamNonneg_2 w
    have h1 := (hMb k w).2
    have h2 := (hMb (k + 1) w).1
    have h3 : E ^ (D + 1) * Real.exp (-(lam w * (cut k + 1) / 2 ^ D)) ≤
        E ^ (D + 1) * Real.exp (-(lam w * cut (k + 1) / 2 ^ D)) := by
      gcongr
    have h4 : Real.exp (-(lam w * cut k / 2 ^ D)) =
        Real.exp (lam w / 2 ^ D) * Real.exp (-(lam w * (cut k + 1) / 2 ^ D)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h5 : Real.exp (lam w / 2 ^ D) ≤ Real.exp A := Real.exp_le_exp.mpr (hLamLeA w)
    calc w (M k : F) ≤ (4 * E) ^ (D + 1) * Real.exp (-(lam w * cut k / 2 ^ D)) := h1
      _ = 4 ^ (D + 1) * Real.exp (lam w / 2 ^ D) *
          (E ^ (D + 1) * Real.exp (-(lam w * (cut k + 1) / 2 ^ D))) := by rw [h4, mul_pow]; ring
      _ ≤ 4 ^ (D + 1) * Real.exp A * w (M (k + 1) : F) := by gcongr; linarith
  · have h1 := (hMb 0 w).1
    have hc0 : cut 0 = 0 := by rw [hCutEqMin]; simp
    rw [hc0] at h1
    simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at h1
    have h2 : 1 ≤ E ^ (D + 1) := one_le_pow₀ hE
    linarith
  · have hwa := hpos w
    have h2 := (hMb (2 ^ D - 1) w).2
    have hc : (cut (2 ^ D - 1) : ℝ) = 2 ^ D - 1 := by
      have h1 : cut (2 ^ D - 1) = 2 ^ D - 1 := by rw [hCutEqMin]; simp
      rw [h1, Nat.cast_sub Nat.one_le_two_pow]
      push_cast; ring
    rw [hc] at h2
    have h3 : Real.exp (-(lam w * (2 ^ D - 1) / 2 ^ D)) ≤ w (a : F) := by
      have h4 : -(lam w * (2 ^ D - 1) / 2 ^ D) = (Real.log (w (a : F)) - A) + lam w / 2 ^ D := by
        rw [hlam]; field_simp; ring
      rw [h4, Real.exp_add, Real.exp_sub, Real.exp_log hwa]
      have h5 : Real.exp (lam w / 2 ^ D) ≤ Real.exp A := Real.exp_le_exp.mpr (hLamLeA w)
      rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos A)]
      gcongr
    calc w (M (2 ^ D - 1) : F)
        ≤ (4 * E) ^ (D + 1) * Real.exp (-(lam w * (2 ^ D - 1) / 2 ^ D)) := h2
      _ ≤ (4 * E) ^ (D + 1) * w (a : F) := by gcongr
/-- 分情形证明该结论。 -/
theorem hsizeFinrankBound : NumberFieldFinrankCond_50 := by
  intro F _ _ b G a A hG hb ha hA hsize
  classical
  obtain ⟨hd1Core, hFinrankEqRpowInvNatCastPow, hValueNonneg_40, hA0Core⟩ := finrankBound_10 G A hG hsize
  have hD2Core : 2 ≤ indicator2 F := by unfold indicator2; omega
  have hDBound : (finrank ℚ F : ℝ) ≤ 2 ^ indicator2 F := by
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (finrank ℚ F)
    have h2 : 2 ^ Nat.clog 2 (finrank ℚ F) ≤ 2 ^ indicator2 F :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ 2)
    exact_mod_cast h1.trans h2
  obtain ⟨hpos, hsum⟩ := infinitePlaceLeFinrank_2 a ha A hA
  obtain ⟨lam, hlam⟩ : ∃ lam : InfinitePlace F → ℝ, lam = fun w => A - Real.log (w (a : F)) :=
    ⟨_, rfl⟩
  have hLamNonneg_2 : ∀ w, 0 ≤ lam w := fun w => by rw [hlam]; exact (hpos w).2
  have hsum' : ∑ w : InfinitePlace F, (w.mult : ℝ) * lam w ≤ finrank ℚ F * A := by
    rw [hlam]; exact hsum
  have h2D : (0 : ℝ) < 2 ^ indicator2 F := by positivity
  have hLamLeA : ∀ w, lam w / 2 ^ indicator2 F ≤ A := by
    intro w
    have hm : (1 : ℝ) ≤ w.mult := by exact_mod_cast w.one_le_mult
    have := Finset.single_le_sum (f := fun w : InfinitePlace F => (w.mult : ℝ) * lam w)
      (fun w _ => mul_nonneg (Nat.cast_nonneg _) (hLamNonneg_2 w)) (Finset.mem_univ w)
    rw [div_le_iff₀ h2D]
    nlinarith [hLamNonneg_2 w]
  obtain ⟨z, hz⟩ := coeffNe a ha A hA
  have hcongAux_3 : ∀ i : Fin (indicator2 F), ∃ u : 𝓞 F, ∀ w : InfinitePlace F,
      finrankExp F * Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F) ≤ w (u : F) ∧
      w (u : F) ≤ 3 * finrankExp F * Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F) := by
    intro i
    apply infinitePlaceLeExp
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) hsum'
    have hq : (2 : ℝ) ^ (i : ℕ) / 2 ^ indicator2 F ≤ 1 := by
      rw [div_le_one h2D]
      exact pow_le_pow_right₀ (by norm_num) i.2.le
    have := hLamNonneg_2 w
    have hm : (0 : ℝ) ≤ w.mult := Nat.cast_nonneg _
    calc (w.mult : ℝ) * (lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F)
        = (w.mult : ℝ) * lam w * (2 ^ (i : ℕ) / 2 ^ indicator2 F) := by ring
      _ ≤ (w.mult : ℝ) * lam w * 1 := by gcongr
      _ = _ := by ring
  choose u hu using hcongAux_3
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = finrankExp F * Real.exp A := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; nlinarith [Real.add_one_le_exp A]
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = ⌈E⌉₊ := ⟨_, rfl⟩
  have hg1 : E ≤ g := hg ▸ Nat.le_ceil E
  have hg2 : (g : ℝ) ≤ E + 1 := hg ▸ (Nat.ceil_lt_add_one (by linarith)).le
  obtain ⟨t, ht⟩ : ∃ t : Fin (indicator2 F + 1) → 𝓞 F, t = Fin.lastCases (a * z) u := ⟨_, rfl⟩
  obtain ⟨selA, hInrEq⟩ : ∃ selA : ℕ → Fin (indicator2 F + 1) → Bool,
      selA = fun k => Fin.lastCases true (fun i => k.testBit i) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Fin (indicator2 F + 1) → 𝓞 F,
      f = fun k j => if selA k j then t j else (g : 𝓞 F) := ⟨_, rfl⟩
  obtain ⟨cut, hCutEqMin⟩ : ∃ cut : ℕ → ℕ, cut = fun k => min k (2 ^ indicator2 F - 1) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ → 𝓞 F, M = fun k => ∏ j, f (cut k) j := ⟨_, rfl⟩
  obtain ⟨cardSm, hxw⟩ : ∃ cardSm : InfinitePlace F → ℕ → Fin (indicator2 F + 1) → ℝ, cardSm = fun w k =>
      Fin.lastCases 0
        (fun i => if k.testBit i then lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F else 0) := ⟨_, rfl⟩
  have hfac : ∀ k w j, E * Real.exp (-cardSm w k j) ≤ w (f k j : F) ∧
      w (f k j : F) ≤ 4 * E * Real.exp (-cardSm w k j) := by
    intro k w j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [hf, hInrEq, hxw, ht, Fin.lastCases_last, ite_true, neg_zero, Real.exp_zero, mul_one]
      obtain ⟨h1, h2⟩ := hz w
      rw [hE]
      constructor <;> nlinarith [Real.exp_pos A]
    · by_cases hb' : k.testBit i
      · simp only [hf, hInrEq, hxw, ht, Fin.lastCases_castSucc, hb', ite_true]
        obtain ⟨h1, h2⟩ := hu i w
        have hx : Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F) =
            Real.exp A * Real.exp (-(lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F)) := by
          rw [← Real.exp_add]; ring_nf
        rw [hx] at h1 h2
        have := Real.exp_pos (-(lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F))
        rw [hE]
        constructor <;> nlinarith [Real.exp_pos A]
      · simp only [hf, hInrEq, hxw, ht, Fin.lastCases_castSucc, hb', Bool.false_eq_true, ite_false,
          neg_zero, Real.exp_zero, mul_one]
        have hw : w (((g : 𝓞 F)) : F) = g := by
          rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]; simp
        rw [hw]
        constructor <;> linarith
  have hxsum : ∀ w k, k < 2 ^ indicator2 F → ∑ j, cardSm w k j = lam w * k / 2 ^ indicator2 F := by
    intro w k hk
    rw [Fin.sum_univ_castSucc]
    simp only [hxw, Fin.lastCases_last, Fin.lastCases_castSucc, add_zero]
    have h' := congrArg (Nat.cast (R := ℝ)) (testBitEqK (indicator2 F) k hk)
    push_cast at h'
    rw [← h', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hCutEqBy : ∀ k, cut k < 2 ^ indicator2 F := by
    intro k; rw [hCutEqMin]; have : 0 < 2 ^ indicator2 F := by positivity
    simp only; omega
  have hMb : ∀ k (w : InfinitePlace F),
      E ^ (indicator2 F + 1) * Real.exp (-(lam w * cut k / 2 ^ indicator2 F)) ≤ w (M k : F) ∧
      w (M k : F) ≤ (4 * E) ^ (indicator2 F + 1) * Real.exp (-(lam w * cut k / 2 ^ indicator2 F)) := by
    intro k w
    have := expBound_54 (f (cut k)) w E (cardSm w (cut k)) (by linarith) (hfac (cut k) w)
    rw [hxsum w _ (hCutEqBy k)] at this
    rw [hM]
    exact this
  have hM0Aux : ∀ k, M k ≠ 0 := by
    intro k hk
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have h1 := (hMb k w).1
    rw [hk] at h1
    have : 0 < E ^ (indicator2 F + 1) * Real.exp (-(lam w * cut k / 2 ^ indicator2 F)) := by positivity
    simp at h1
    linarith
  obtain ⟨infinitePlaceAux_41, hOneBound_24, hlast⟩ := infinitePlaceLePow_2 a M (indicator2 F) E A hE1 lam
    (fun w => by rw [hlam]) (fun w => (hpos w).1) hLamNonneg_2 hLamLeA cut (fun k => by rw [hCutEqMin]) hMb
  have hByEq_174 : ∀ k, a ∣ M k := by
    intro k
    have h : f (cut k) (Fin.last (indicator2 F)) = a * z := by simp [hf, hInrEq, ht]
    rw [hM]
    exact (dvd_mul_right a z).trans (h ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
  have hUnivEq_11 : ∀ k, k < 2 ^ indicator2 F →
      M k = (∏ j ∈ Finset.univ.filter (fun j => selA k j = true), t j) *
        (g : 𝓞 F) ^ (Finset.univ.filter (fun j => ¬ selA k j = true)).card := by
    intro k hk
    have hTotalLePow : cut k = k := by rw [hCutEqMin]; simp only; omega
    rw [hM]
    simp only [hTotalLePow, hf]
    rw [Finset.prod_ite, Finset.prod_const]
  have hCardEqBy_11 : 1 ≤ g := by exact_mod_cast hE1.trans hg1
  have hlast' : ∀ w : InfinitePlace F, 2 * finrank ℚ F * G * w (M (2 ^ indicator2 F - 1) : F) ≤
      2 * finrank ℚ F * G * (4 * E) ^ (indicator2 F + 1) * w (a : F) := by
    intro w
    have : (0 : ℝ) ≤ 2 * finrank ℚ F * G := by positivity
    calc 2 * finrank ℚ F * G * w (M (2 ^ indicator2 F - 1) : F)
        ≤ 2 * finrank ℚ F * G * ((4 * E) ^ (indicator2 F + 1) * w (a : F)) := by
          gcongr; exact hlast w
      _ = _ := by ring
  have h9Aux : Real.exp (10 * indicator2 F * A) = Real.exp A ^ (10 * indicator2 F) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hLe_109 : 3 * finrankExp F ≤ Real.exp A := by nlinarith
  refine ⟨t, fun i => ?_, fun x => ?_⟩
  · apply houseLeR
    intro w
    have h3 : Real.exp (3 * A) = Real.exp A ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have he1 : 1 ≤ Real.exp A := Real.one_le_exp_iff.mpr hA0Core
    have hee : Real.exp A * Real.exp A ≤ Real.exp A ^ 3 := by nlinarith
    rw [h3]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [ht, Fin.lastCases_last]
      have h1 := (hz w).2
      have : 3 * finrankExp F * Real.exp A ≤ Real.exp A * Real.exp A := by
        gcongr
      linarith
    · simp only [ht, Fin.lastCases_castSucc]
      have h1 := (hu i w).2
      have hx : Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F) ≤ Real.exp A := by
        apply Real.exp_le_exp.mpr
        have := hLamNonneg_2 w
        have : 0 ≤ lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F := by positivity
        linarith
      have : 3 * finrankExp F * Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F) ≤
          Real.exp A * Real.exp A := by
        gcongr
      linarith
  obtain ⟨c, x₁, heq, hx₁, hc⟩ := mulEqValue hG hb a ha (indicator2 F) g hCardEqBy_11 t selA M hM0Aux hByEq_174
    hUnivEq_11 _ _ infinitePlaceAux_41 hOneBound_24 hlast' x
  obtain ⟨hFinrankEqSubm, hfin2⟩ := powLeMax_2 (finrank ℚ F) G (finrankExp F) (Real.exp A)
    (house ((a * x : 𝓞 F) : F)) g (indicator2 F) hd1Core hG hFinrankEqRpowInvNatCastPow hValueNonneg_40 hD2Core (by rw [← hE]; linarith)
    (by exact_mod_cast hCardEqBy_11) (house_nonneg _)
  refine ⟨c, x₁, heq, hx₁.trans ?_, fun i J => (hc i J).trans ?_⟩
  · rw [h9Aux, hE]; exact hFinrankEqSubm
  · rw [h9Aux]; exact hfin2
end Arithmetic.AllDegreesForm
end
end

/- P.M95901 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CoeffAddConstantCoeffMap
open NumberField Module MvPolynomial Finset Arithmetic.AllDegreesForm
section ExpSr
variable {R : Type} [CommRing R] {r : ℕ}
/-- 化简后证明系数为零。 -/
theorem mvPolyEqZero_19 (κ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff κ = 0 := by simp
/-- 化简后证明系数恒等式。 -/
theorem coeff_add' (κ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f + g).coeff κ = f.coeff κ + g.coeff κ := by simp
/-- 化简后证明系数恒等式。 -/
theorem coeffEq_166 (κ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f - g).coeff κ = f.coeff κ - g.coeff κ := by simp
/-- 由定义得DegreeCoeffCond。 -/
theorem arithAllDegreesForm_30 (m : ℕ) (f : MvPolynomial (Fin r) R) : DegreeCoeffCond m f f := fun _ _ => rfl
/-- 由hκ推出DegreeCoeffCond。 -/
theorem arithAllDegreesForm_40 {m : ℕ} {f g : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m f g) : DegreeCoeffCond m g f :=
  fun κ hκ => (h κ hκ).symm
/-- 由hκ推出DegreeCoeffCond。 -/
theorem arithAllDegreesForm_34 {m : ℕ} {f g k : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m f g)
    (h' : DegreeCoeffCond m g k) : DegreeCoeffCond m f k :=
  fun κ hκ => (h κ hκ).trans (h' κ hκ)
/-- 改写后证明DegreeCoeffCond。 -/
theorem coeffAdd {m : ℕ} {f f' g g' : MvPolynomial (Fin r) R} (hf : DegreeCoeffCond m f f')
    (hg : DegreeCoeffCond m g g') : DegreeCoeffCond m (f + g) (f' + g') := by
  intro κ hκ; rw [coeff_add', coeff_add', hf κ hκ, hg κ hκ]
/-- 改写后证明DegreeCoeffCond。 -/
theorem coeffMulSumCongr {m : ℕ} {f f' g g' : MvPolynomial (Fin r) R} (hf : DegreeCoeffCond m f f')
    (hg : DegreeCoeffCond m g g') : DegreeCoeffCond m (f * g) (f' * g') := by
  intro κ hκ
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h1 : x.1.degree ≤ κ.degree := by rw [← hx]; exact Finsupp.degree_mono le_self_add
  have h2 : x.2.degree ≤ κ.degree := by rw [← hx]; exact Finsupp.degree_mono le_add_self
  rw [hf _ (lt_of_le_of_lt h1 hκ), hg _ (lt_of_le_of_lt h2 hκ)]
/-- 用归纳法证明DegreeCoeffCond。 -/
theorem succPowSucc_6 {m : ℕ} {f f' : MvPolynomial (Fin r) R} (hf : DegreeCoeffCond m f f') (k : ℕ) :
    DegreeCoeffCond m (f ^ k) (f' ^ k) := by
  induction k with
  | zero => exact arithAllDegreesForm_30 m 1
  | succ k ih => rw [pow_succ, pow_succ]; exact coeffMulSumCongr ih hf
/-- 用归纳法证明DegreeCoeffCond。 -/
theorem prodMembership_4 {m : ℕ} {ι : Type} (s : Finset ι) {f f' : ι → MvPolynomial (Fin r) R}
    (hf : ∀ i ∈ s, DegreeCoeffCond m (f i) (f' i)) : DegreeCoeffCond m (∏ i ∈ s, f i) (∏ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact arithAllDegreesForm_30 m 1
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact coeffMulSumCongr (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi))
/-- 由整数约束推出DegreeCoeffCond。 -/
theorem coeffMulSumEqZero {a b : ℕ} {f g : MvPolynomial (Fin r) R} (hf : DegreeCoeffCond a f 0)
    (hg : DegreeCoeffCond b g 0) : DegreeCoeffCond (a + b) (f * g) 0 := by
  intro κ hκ
  rw [coeff_mul, mvPolyEqZero_19]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have hdegAux : x.1.degree + x.2.degree = κ.degree := by rw [← hx, map_add]
  rcases lt_or_ge x.1.degree a with h1 | h1
  · rw [hf _ h1, mvPolyEqZero_19, zero_mul]
  · rw [hg _ (by omega), mvPolyEqZero_19, mul_zero]
/-- 改写后证明DegreeCoeffCond的等价刻画。 -/
theorem subIff_27 {m : ℕ} {f g : MvPolynomial (Fin r) R} :
    DegreeCoeffCond m f g ↔ DegreeCoeffCond m (f - g) 0 := by
  constructor
  · intro h κ hκ; rw [coeffEq_166, h κ hκ, sub_self, mvPolyEqZero_19]
  · intro h κ hκ; have := h κ hκ; rw [coeffEq_166, mvPolyEqZero_19, sub_eq_zero] at this; exact this
/-- 用归纳法证明DegreeCoeffCond。 -/
theorem aevalAux_30 {r' m : ℕ} {Φ : Fin r' → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {f : MvPolynomial (Fin r') R} (hf : DegreeCoeffCond m f 0) :
    DegreeCoeffCond m (aeval Φ f) 0 := by
  classical
  have h1 : ∀ i, DegreeCoeffCond 1 (Φ i) 0 := by
    intro i κ hκ
    have : κ = 0 := (Finsupp.degree_eq_zero_iff κ).1 (by omega)
    rw [this, ← constantCoeff_eq, hΦ i, mvPolyEqZero_19]
  have hpowA : ∀ i k, DegreeCoeffCond k (Φ i ^ k) 0 := by
    intro i k
    induction k with
    | zero => intro κ hκ; omega
    | succ k ih => rw [pow_succ]; exact coeffMulSumEqZero ih (h1 i)
  have hprodA : ∀ (κ : Fin r' →₀ ℕ) (s : Finset (Fin r')),
      DegreeCoeffCond (∑ i ∈ s, κ i) (∏ i ∈ s, Φ i ^ κ i) 0 := by
    intro κ s
    induction s using Finset.induction_on with
    | empty => intro κ' hκ'; simp at hκ'
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha]; exact coeffMulSumEqZero (hpowA a (κ a)) ih
  rw [as_sum f, map_sum]
  have hsum : ∀ (t : Finset (Fin r' →₀ ℕ)),
      (∀ κ ∈ t, DegreeCoeffCond m (aeval Φ (monomial κ (f.coeff κ))) 0) →
      DegreeCoeffCond m (∑ κ ∈ t, aeval Φ (monomial κ (f.coeff κ))) 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => intro κ _; rw [sum_empty]
    | insert a t ha ih =>
      rw [sum_insert ha]
      have := coeffAdd (ht a (mem_insert_self a t)) (ih fun κ hκ => ht κ (mem_insert_of_mem hκ))
      rwa [add_zero] at this
  refine hsum _ fun κ hκ => ?_
  have hdegAux : m ≤ κ.degree := by
    by_contra hlt
    exact (mem_support_iff.1 hκ) (by rw [hf κ (by omega), mvPolyEqZero_19])
  rw [aeval_monomial, Finsupp.prod]
  intro ν hν
  rw [algebraMap_eq, coeff_C_mul, hprodA κ κ.support ν (by rw [← Finsupp.degree_apply]; omega)]
  simp
/-- 改写后证明DegreeCoeffCond。 -/
theorem aevalAux_6 {r' m : ℕ} {Φ : Fin r' → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {f g : MvPolynomial (Fin r') R} (h : DegreeCoeffCond m f g) :
    DegreeCoeffCond m (aeval Φ f) (aeval Φ g) := by
  rw [subIff_27, ← map_sub]; exact aevalAux_30 hΦ (subIff_27.1 h)
/-- 改写后证明DegreeCoeffCond。 -/
theorem coeffMap {S : Type} [CommRing S] (φ : R →+* S) {m : ℕ}
    {f g : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m f g) : DegreeCoeffCond m (map φ f) (map φ g) := by
  intro κ hκ; rw [coeff_map, coeff_map, h κ hκ]
/-- 改写后证明求值恒等式。 -/
theorem polynomialEq_10 {S : Type} [CommRing S] (φ : R →+* S) {r' : ℕ}
    (Φ : Fin r' → MvPolynomial (Fin r) R) (η : MvPolynomial (Fin r') R) :
    map φ (aeval Φ η) = aeval (fun i => map φ (Φ i)) (map φ η) := by
  rw [aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]
/-- 用归纳法证明map。 -/
theorem constantCoeffMapMapZeroGt {S : Type} [CommRing S] (φ : R →+* S) {m : ℕ}
    {Φ G : Fin r → MvPolynomial (Fin r) R} (h : ConstantCoeffMvPolyCond m Φ G) :
    ConstantCoeffMvPolyCond m (fun i => map φ (Φ i)) (fun i => map φ (G i)) := by
  refine ⟨fun i => ⟨by rw [constantCoeff_map, (h.1 i).1, map_zero],
    by rw [constantCoeff_map, (h.1 i).2, map_zero]⟩, fun η => ⟨?_, ?_⟩⟩
  · have hX : ∀ i, DegreeCoeffCond m (aeval (fun i => map φ (Φ i)) (map φ (G i))) (X i) := by
      intro i
      have := coeffMap φ (h.2 (X i)).1
      rwa [aeval_X, polynomialEq_10, map_X] at this
    induction η using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, algebraMap_eq]; exact arithAllDegreesForm_30 m _
    | add p q hp hq => rw [map_add, map_add]; exact coeffAdd hp hq
    | mul_X p n hp => rw [map_mul, map_mul, aeval_X]; exact coeffMulSumCongr hp (hX n)
  · have hX : ∀ i, DegreeCoeffCond m (aeval (fun i => map φ (G i)) (map φ (Φ i))) (X i) := by
      intro i
      have := coeffMap φ (h.2 (X i)).2
      rwa [aeval_X, polynomialEq_10, map_X] at this
    induction η using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, algebraMap_eq]; exact arithAllDegreesForm_30 m _
    | add p q hp hq => rw [map_add, map_add]; exact coeffAdd hp hq
    | mul_X p n hp => rw [map_mul, map_mul, aeval_X]; exact coeffMulSumCongr hp (hX n)
end ExpSr
section PairComm
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseLeB_6 (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B := by
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h φ
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseLeB_2 (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  refine houseLeB_6 x ((apply_nonneg w x).trans (h w)) fun φ => ?_
  rw [← InfinitePlace.apply]
  exact h _
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house x _
/-- 化简后证明共轭绝对值为零。 -/
theorem numberFieldEqZero : house (0 : F) = 0 := by simp [house]
/-- 化简后证明共轭绝对值恒等式。 -/
theorem houseEq (x : F) : house (-x) = house x := by simp [house]
/-- 化简后证明共轭绝对值至多为一。 -/
theorem houseLeOne : house (1 : F) ≤ 1 :=
  houseLeB_6 1 zero_le_one fun φ => by simp
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound_7 (M : ℤ) : house (M : F) ≤ |(M : ℝ)| :=
  houseLeB_6 _ (abs_nonneg _) fun φ => by rw [map_intCast, Complex.norm_intCast]
/-- 改写后证明所需的z存在。 -/
theorem houseBound_16 (γ : 𝓞 F) (hγ : γ ≠ 0) (x : F) :
    ∃ z : 𝓞 F, house (x - (γ : F) * (z : F)) ≤ finrankExp F * house (γ : F) := by
  have hu' : (γ : F) ≠ 0 := by exact_mod_cast hγ
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (γ : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have hN : ∀ w : InfinitePlace F, 0 < w (γ : F) := fun w => w.pos_iff.mpr hu'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, w (γ : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, hvAux, aevalAux_80⟩ :=
    hnormUnits F I (fun w => w (γ : F)) hI0 hN hnorm (mixedEmbedding F x)
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp hvAux
  have hμ : 0 ≤ finrankExp F := by unfold finrankExp; positivity
  refine ⟨c, houseLeB_2 _ fun w => ?_⟩
  have h := aevalAux_80 w
  rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
  have h3 : w (x - (γ : F) * (c : F)) ≤ finrankExp F * w (γ : F) := by
    simpa [Algebra.smul_def, mul_comm] using h
  exact h3.trans (mul_le_mul_of_nonneg_left (houseBound w _) hμ)
/-- 逐点定义piFinsetRange_2。 -/
def piFinsetRange_2 (r m : ℕ) : Finset (Fin r →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin r => range m).image Finsupp.equivFunOnFinite.symm
/-- 用外延性验证属于piFinsetRange_2。 -/
theorem memImageMemPiFinsetMem {m : ℕ} {κ : Fin r →₀ ℕ} (h : κ.degree < m) : κ ∈ piFinsetRange_2 r m := by
  refine mem_image.2 ⟨⇑κ, Fintype.mem_piFinset.2 fun i =>
    mem_range.2 (lt_of_le_of_lt (Finsupp.le_degree i κ) h), ?_⟩
  ext i; simp
/-- 改写后证明基数的上界。 -/
theorem cardLePow_48 (m : ℕ) : ((piFinsetRange_2 r m).card : ℝ) ≤ (m : ℝ) ^ r := by
  have h := card_image_le (s := Fintype.piFinset fun _ : Fin r => range m)
    (f := Finsupp.equivFunOnFinite.symm)
  rw [Fintype.card_piFinset] at h
  simp only [card_range, prod_const, card_univ, Fintype.card_fin] at h
  exact_mod_cast h
/-- 由card_le_card推出基数的上界。 -/
theorem cardLePow_55 {m : ℕ} (s : Finset (Fin r →₀ ℕ))
    (hs : ∀ κ ∈ s, κ.degree < m) : (s.card : ℝ) ≤ (m : ℝ) ^ r :=
  le_trans (by exact_mod_cast card_le_card fun κ hκ => memImageMemPiFinsetMem (hs κ hκ)) (cardLePow_48 m)
/-- 改写后证明supportHouse_3恒等式。 -/
theorem houseEq_4 (ℓ : ℝ) {η : MvPolynomial (Fin r) F}
    {S : Finset (Fin r →₀ ℕ)} (hS : η.support ⊆ S) :
    supportHouse_3 ℓ η = ∑ μ ∈ S, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold supportHouse_3
  refine Finset.sum_subset hS fun μ _ hμ => ?_
  rw [notMem_support_iff.1 hμ, numberFieldEqZero, zero_mul]
/-- 由sum_nonneg推出supportHouse_3非负。 -/
theorem valueNonneg_41 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : 0 ≤ supportHouse_3 ℓ η :=
  sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le
/-- 改写后证明指数的上界。 -/
theorem houseBound_5 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (κ : Fin r →₀ ℕ) :
    house (η.coeff κ) * Real.exp (ℓ * κ.degree) ≤ supportHouse_3 ℓ η := by
  classical
  rw [houseEq_4 ℓ (subset_union_left : η.support ⊆ η.support ∪ {κ})]
  exact single_le_sum (f := fun μ => house (η.coeff μ) * Real.exp (ℓ * μ.degree))
    (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le)
    (mem_union_right _ (mem_singleton_self κ))
/-- 改写后证明和式的上界。 -/
theorem addBound_36 (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (f + g) ≤ supportHouse_3 ℓ f + supportHouse_3 ℓ g := by
  classical
  rw [houseEq_4 ℓ (support_add : (f + g).support ⊆ f.support ∪ g.support),
    houseEq_4 ℓ (subset_union_left : f.support ⊆ f.support ∪ g.support),
    houseEq_4 ℓ (subset_union_right : g.support ⊆ f.support ∪ g.support),
    ← sum_add_distrib]
  refine sum_le_sum fun μ _ => ?_
  rw [coeff_add', ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le
/-- 改写后证明supportHouse_3恒等式。 -/
theorem unfoldSupportNegEq (ℓ : ℝ) (f : MvPolynomial (Fin r) F) : supportHouse_3 ℓ (-f) = supportHouse_3 ℓ f := by
  unfold supportHouse_3
  rw [support_neg]
  refine sum_congr rfl fun μ _ => ?_
  rw [coeff_neg, houseEq]
/-- 改写后证明差的上界。 -/
theorem subLeAdd_2 (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (f - g) ≤ supportHouse_3 ℓ f + supportHouse_3 ℓ g := by
  rw [sub_eq_add_neg, ← unfoldSupportNegEq ℓ g]; exact addBound_36 ℓ f (-g)
/-- 用归纳法证明和式的上界。 -/
theorem sumBound_13 (ℓ : ℝ) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportHouse_3 ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportHouse_3]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (addBound_36 ℓ _ _).trans (add_le_add le_rfl ih)
/-- 改写后证明supportHouse_3的上界。 -/
theorem monomialLeHouse (ℓ : ℝ) (κ : Fin r →₀ ℕ) (c : F) :
    supportHouse_3 ℓ (monomial κ c) ≤ house c * Real.exp (ℓ * κ.degree) := by
  classical
  rw [houseEq_4 ℓ (support_monomial_subset : (monomial κ c).support ⊆ {κ}),
    sum_singleton]
  simp
/-- 由monomialLeHouse推出supportHouse_3的上界。 -/
theorem mvPolyLeHouse (ℓ : ℝ) (c : F) : supportHouse_3 ℓ (C c : MvPolynomial (Fin r) F) ≤ house c := by
  have h := monomialLeHouse (r := r) ℓ 0 c
  rwa [map_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h
/-- 整理多项式得乘积的上界。 -/
theorem mulBoundAux_10 (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (f * g) ≤ supportHouse_3 ℓ f * supportHouse_3 ℓ g := by
  classical
  have hfg : f * g = ∑ p ∈ f.support, ∑ q ∈ g.support,
      monomial (p + q) (f.coeff p * g.coeff q) := by
    conv_lhs => rw [as_sum f, as_sum g]
    rw [sum_mul_sum]
    simp only [monomial_mul_monomial]
  have hpq : ∀ p q, supportHouse_3 ℓ (monomial (p + q) (f.coeff p * g.coeff q)) ≤
      house (f.coeff p) * Real.exp (ℓ * p.degree) *
        (house (g.coeff q) * Real.exp (ℓ * q.degree)) := by
    intro p q
    refine (monomialLeHouse _ _ _).trans ?_
    rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
    calc house (f.coeff p * g.coeff q) * (Real.exp (ℓ * p.degree) * Real.exp (ℓ * q.degree))
        ≤ house (f.coeff p) * house (g.coeff q) *
            (Real.exp (ℓ * p.degree) * Real.exp (ℓ * q.degree)) :=
          mul_le_mul_of_nonneg_right (house_mul_le _ _) (by positivity)
      _ = _ := by ring
  rw [hfg]
  calc _ ≤ ∑ p ∈ f.support, ∑ q ∈ g.support, house (f.coeff p) * Real.exp (ℓ * p.degree) *
        (house (g.coeff q) * Real.exp (ℓ * q.degree)) :=
        (sumBound_13 _ _ _).trans (sum_le_sum fun p _ =>
          (sumBound_13 _ _ _).trans (sum_le_sum fun q _ => hpq p q))
    _ = supportHouse_3 ℓ f * supportHouse_3 ℓ g := by rw [supportHouse_3, supportHouse_3, sum_mul_sum]
/-- 改写后证明supportHouse_3至多为一。 -/
theorem mvPolyLeOne_3 (ℓ : ℝ) : supportHouse_3 ℓ (1 : MvPolynomial (Fin r) F) ≤ 1 := by
  rw [← C_1]; exact (mvPolyLeHouse ℓ 1).trans houseLeOne
/-- 用归纳法证明幂的上界。 -/
theorem powBoundAux_62 (ℓ : ℝ) (f : MvPolynomial (Fin r) F) (k : ℕ) :
    supportHouse_3 ℓ (f ^ k) ≤ supportHouse_3 ℓ f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact mvPolyLeOne_3 ℓ
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mulBoundAux_10 ℓ _ _).trans (mul_le_mul_of_nonneg_right ih (valueNonneg_41 _ _))
/-- 用归纳法证明乘积的上界。 -/
theorem prodBound_2 (ℓ : ℝ) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, supportHouse_3 ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty]; exact mvPolyLeOne_3 ℓ
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (mulBoundAux_10 ℓ _ _).trans (mul_le_mul_of_nonneg_left ih (valueNonneg_41 _ _))
/-- 整理多项式得求值的上界。 -/
theorem aevalLeSupport_2 (ℓ : ℝ) {r' m : ℕ} (y : Fin r' → MvPolynomial (Fin r) F)
    (p : MvPolynomial (Fin r') F) {c K : ℝ} (hdegAux : ∀ κ ∈ p.support, κ.degree < m)
    (hc : ∀ κ, house (p.coeff κ) ≤ c) (hy : ∀ i, supportHouse_3 ℓ (y i) ≤ K) (hK : 1 ≤ K) :
    supportHouse_3 ℓ (aeval y p) ≤ (m : ℝ) ^ r' * c * K ^ m := by
  classical
  have hc0 : 0 ≤ c := (house_nonneg _).trans (hc 0)
  have htermA : ∀ κ ∈ p.support, supportHouse_3 ℓ (aeval y (monomial κ (p.coeff κ))) ≤ c * K ^ m := by
    intro κ hκ
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    refine (mulBoundAux_10 _ _ _).trans ?_
    refine mul_le_mul ((mvPolyLeHouse _ _).trans (hc κ)) ?_ (valueNonneg_41 _ _) hc0
    refine (prodBound_2 _ _ _).trans ?_
    calc ∏ i ∈ κ.support, supportHouse_3 ℓ (y i ^ κ i) ≤ ∏ i ∈ κ.support, K ^ κ i :=
          prod_le_prod₀ (fun i _ => valueNonneg_41 _ _) fun i _ =>
            (powBoundAux_62 _ _ _).trans (pow_le_pow_left₀ (valueNonneg_41 _ _) (hy i) _)
      _ = K ^ κ.degree := by rw [prod_pow_eq_pow_sum, Finsupp.degree_apply]
      _ ≤ K ^ m := pow_le_pow_right₀ hK (hdegAux κ hκ).le
  have hsum : aeval y p = ∑ κ ∈ p.support, aeval y (monomial κ (p.coeff κ)) := by
    conv_lhs => rw [as_sum p]
    rw [map_sum]
  rw [hsum]
  calc supportHouse_3 ℓ (∑ κ ∈ p.support, aeval y (monomial κ (p.coeff κ)))
      ≤ ∑ κ ∈ p.support, supportHouse_3 ℓ (aeval y (monomial κ (p.coeff κ))) := sumBound_13 _ _ _
    _ ≤ ∑ κ ∈ p.support, c * K ^ m := sum_le_sum htermA
    _ = p.support.card * (c * K ^ m) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) ^ r' * (c * K ^ m) :=
        mul_le_mul_of_nonneg_right (cardLePow_55 _ hdegAux) (by positivity)
    _ = _ := by ring
end PairComm
end Arithmetic.AllDegreesForm.CoeffAddConstantCoeffMap
end
end

/- P.M27772 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial Finset CoeffAddConstantCoeffMap
section ProjectiveVarietiesMeasurableSet
/-- 化简后证明mvPolyAux_120恒等式。 -/
private lemma mvPolyEq_262 {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R)
    (h : Fin r → MvPolynomial (Fin r) R) (ha : a i₁ = 0) (hh : h i₁ = 0) :
    mvPolyAux_120 i₁ a h i₁ = X i₁ := by
  simp [mvPolyAux_120, ha, hh]
/-- 用归纳法证明constantCoeff恒等式。 -/
private lemma constantCoeffEqAeval {F : Type} [Field F] {r : ℕ}
    (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : constantCoeff (mvPolyAux_25 s P) = aeval s P := by
  unfold mvPolyAux_25
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp]; simp
/-- 用归纳法证明属于MvPolynomial。 -/
private lemma mvPolyEqMonomial_2 {R : Type} [CommRing R] {r : ℕ} (s : Finset (Fin r)) (e : Fin r → ℕ) :
    ∏ i ∈ s, (X i : MvPolynomial (Fin r) R) ^ e i =
      monomial (∑ i ∈ s, Finsupp.single i (e i)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
/-- 整理多项式得幂恒等式。 -/
private lemma mvPolyEqRange_4 {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (c : R) (a : ℕ) :
    (C c + X i₁ : MvPolynomial (Fin r) R) ^ a =
      ∑ k ∈ range (a + 1), C (c ^ (a - k) * (a.choose k : R)) * X i₁ ^ k := by
  rw [add_comm, add_pow]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, map_natCast]; ring
/-- 分情形证明该结论。 -/
private lemma univErase_9 {r : ℕ} (i₁ : Fin r) (μ : Fin r →₀ ℕ) :
    let b := ∑ i ∈ univ.erase i₁, Finsupp.single i (μ i)
    b i₁ = 0 ∧ (∀ j, j ≠ i₁ → b j = μ j) ∧ μ = Finsupp.single i₁ (μ i₁) + b := by
  classical
  intro b
  have hb : ∀ j, b j = if j = i₁ then 0 else μ j := by
    intro j
    simp only [b, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    rw [sum_ite_eq']
    by_cases hj : j = i₁ <;> simp [hj]
  refine ⟨by rw [hb, ite_eq_left rfl], fun j hj => by rw [hb, ite_eq_right hj], ?_⟩
  ext j
  rw [Finsupp.add_apply, hb, Finsupp.single_apply]
  by_cases hj : j = i₁
  · subst hj; simp
  · simp [hj, Ne.symm hj]
/-- 由整数约束推出i₁等条件同时成立。 -/
private lemma univEq_31 {R : Type} [CommRing R] {r : ℕ} (i₁ i₂ : Fin r) (hNeA : i₁ ≠ i₂)
    (c : R) (μ ν : Fin r →₀ ℕ) :
    (ν = μ → ((C c + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i :
        MvPolynomial (Fin r) R).coeff ν = 1) ∧
    (ν ≠ μ → ¬ DegreeMvPolyCond i₁ i₂ ν μ → ((C c + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i :
        MvPolynomial (Fin r) R).coeff ν = 0) := by
  classical
  obtain ⟨hb1, hbj, hμ⟩ := univErase_9 i₁ μ
  set b := ∑ i ∈ univ.erase i₁, Finsupp.single i (μ i) with hBEqMatrix
  set a := μ i₁ with hAEqAdd_2
  have hcoeff : ((C c + X i₁) ^ a * ∏ i ∈ univ.erase i₁, X i ^ μ i :
      MvPolynomial (Fin r) R).coeff ν = if b ≤ ν then ∑ k ∈ range (a + 1),
        c ^ (a - k) * (a.choose k : R) * (if Finsupp.single i₁ k = ν - b then 1 else 0) else 0 := by
    rw [mvPolyEqMonomial_2, ← hBEqMatrix, mvPolyEqRange_4, coeff_mul_monomial']
    split_ifs with h
    · rw [mul_one, coeff_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [coeff_C_mul, coeff_X_pow]
    · rfl
  have hform : ∀ k, b + Finsupp.single i₁ k = Finsupp.single i₁ k + b := fun k => add_comm _ _
  refine ⟨fun hνμ => ?_, fun hνμ hE => ?_⟩
  · rw [hcoeff, hνμ, ite_eq_left (by rw [hμ]; exact le_add_self)]
    have hsub : μ - b = Finsupp.single i₁ a := by
      conv_lhs => rw [hμ]
      rw [add_tsub_cancel_right]
    rw [hsub, sum_eq_single a]
    · simp
    · intro k _ hk
      rw [ite_eq_right fun h => hk (Finsupp.single_injective i₁ h), mul_zero]
    · intro h; exact absurd (mem_range.2 (Nat.lt_succ_self a)) h
  · rw [hcoeff]
    split_ifs with hAddEqEq
    · refine sum_eq_zero fun k hk => ?_
      rw [ite_eq_right, mul_zero]
      intro hk'
      have hν : ν = Finsupp.single i₁ k + b := by rw [hk', tsub_add_cancel_of_le hAddEqEq]
      have hka : k ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hk)
      rcases lt_or_eq_of_le hka with hlt | heq
      · apply hE
        right
        have e1 : ν i₁ = k := by rw [hν]; simp [hb1]
        have e2 : ν i₂ = μ i₂ := by
          rw [hν, hμ]; simp [hNeA]
        have e3A : ν.degree = k + b.degree := by rw [hν, map_add, Finsupp.degree_single]
        have e4 : μ.degree = a + b.degree := by
          conv_lhs => rw [hμ]
          rw [map_add, Finsupp.degree_single]
        refine ⟨?_, e2, ?_⟩
        · rw [e1, e3A, e4]; omega
        · rw [e1]; omega
      · exact hνμ (by rw [hν, heq, ← hμ])
    · rfl
end ProjectiveVarietiesMeasurableSet
section Bounds
/-- 化简后证明属于addSubmonoidIffCoeff。 -/
private lemma degreeIff_3 {r m : ℕ} (μ : Fin r →₀ ℕ) :
    μ ∈ addSubmonoidIffCoeff r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [addSubmonoidIffCoeff, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact hk
  · intro h; exact ⟨_, h, rfl⟩
/-- 由整数约束推出DegreeMvPolyCond。 -/
private lemma notUnfold_2 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ¬ DegreeMvPolyCond i₁ i₂ μ μ := by
  unfold DegreeMvPolyCond DegreeMvPoCond; omega
/-- 化简后证明DegreeMvPoCond。 -/
private lemma notUnfold {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ¬ DegreeMvPoCond i₁ i₂ 0 μ := by
  unfold DegreeMvPoCond; simp
/-- 由整数约束推出μ.degree恒等式。 -/
private lemma degreeEq_10 {r : ℕ} {i₁ i₂ : Fin r} {μ : Fin r →₀ ℕ}
    (h : DegreeMvPolyCond i₁ i₂ 0 μ) : μ.degree = μ i₁ := by
  have hle := Finsupp.le_degree i₁ μ
  unfold DegreeMvPolyCond DegreeMvPoCond at h; simp at h; omega
/-- 由多项式不等式推出指数的上界。 -/
private lemma logNonneg_34 {m r : ℕ} {ℓ β A : ℝ} (hm : 2 ≤ m) (hℓ : 0 ≤ ℓ) (hβ : 0 ≤ β)
    (hA : ℓ + 3 * β + 3 * m * (r + 3) ≤ A) :
    (m : ℝ) ^ r * Real.exp β * ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (6 * m ^ 2 * A) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hMLeR_2 : (m : ℝ) ^ r ≤ Real.exp (r * m) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have ha : (m : ℝ) ^ r * Real.exp β ≤ Real.exp (r * m + β) := by
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right hMLeR_2 (Real.exp_pos _).le
  have ha1Core : 1 + (m : ℝ) ^ r * Real.exp β ≤ Real.exp (r * m + β + 1) := by
    have h1 : 1 ≤ Real.exp (r * m + β) := Real.one_le_exp (by positivity)
    rw [Real.exp_add (r * m + β) 1]
    nlinarith [mul_le_mul_of_nonneg_left he1 (Real.exp_pos (r * m + β)).le]
  have hY : 4 * Real.exp (ℓ + A) ≤ Real.exp (ℓ + A + 2) := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [mul_le_mul he1 he1 (by norm_num) (Real.exp_pos 1).le]
    calc 4 * Real.exp (ℓ + A) ≤ Real.exp 2 * Real.exp (ℓ + A) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (ℓ + A + 2) := by rw [← Real.exp_add]; ring_nf
  have hSgEqSm : (4 * Real.exp (ℓ + A)) ^ m ≤ Real.exp (m * (ℓ + A + 2)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hY m
  have hK : (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m ≤
      Real.exp (r * m + β + 1 + m * (ℓ + A + 2)) := by
    calc _ ≤ Real.exp (r * m + β + 1) * Real.exp (m * (ℓ + A + 2)) :=
          mul_le_mul ha1Core hSgEqSm (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  have hExpBound_11 : ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (m * (r * m + β + 1 + m * (ℓ + A + 2))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hK m
  have hallAux : (m : ℝ) ^ r * Real.exp β *
      ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (r * m + β + m * (r * m + β + 1 + m * (ℓ + A + 2))) := by
    calc _ ≤ Real.exp (r * m + β) * Real.exp (m * (r * m + β + 1 + m * (ℓ + A + 2))) :=
          mul_le_mul ha hExpBound_11 (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  refine hallAux.trans (Real.exp_le_exp.2 ?_)
  have hm2Aux : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
  have isCoprimeAlgebraMap_2 := mul_le_mul_of_nonneg_left hA hm2Aux
  have e1 : (r : ℝ) * m ≤ m ^ 3 * r := by nlinarith [mul_nonneg hr0 (by linarith : (0:ℝ) ≤ m - 1)]
  have e2 : (m : ℝ) * (r * m) ≤ m ^ 3 * r := by
    nlinarith [mul_nonneg hr0 (by linarith : (0:ℝ) ≤ m - 1)]
  have e3A : β ≤ m ^ 2 * β := by nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ (m:ℝ) ^ 2 - 1)]
  have e4 : (m : ℝ) * β ≤ m ^ 2 * β := by
    nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ (m:ℝ) ^ 2 - m)]
  have e5 : (m : ℝ) ≤ m ^ 3 := by nlinarith
  have e6 : (m : ℝ) ^ 2 ≤ m ^ 3 := by nlinarith
  nlinarith
/-- 分情形证明乘积的上界。 -/
private lemma supportHouseLeDegree {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ A : ℝ)
    {i₁ i₂ : Fin r} (hNeA : i₁ ≠ i₂) (μ : Fin r →₀ ℕ) (Γ : Fin r → MvPolynomial (Fin r) F)
    (h1 : supportHouse_3 ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A)) (h2 : supportHouse_3 ℓ (Γ i₂) ≤ 8 * Real.exp (ℓ + A))
    (h3 : ∀ i, i ≠ i₂ → supportHouse_3 ℓ (Γ i) ≤ 8 * Real.exp ℓ) :
    supportHouse_3 ℓ (∏ i, Γ i ^ μ i) ≤
      8 ^ μ.degree * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A) := by
  classical
  set w : Fin r → ℝ := fun i => if i = i₁ then -A else if i = i₂ then A else 0 with hw
  have hΓ : ∀ i, supportHouse_3 ℓ (Γ i) ≤ 8 * Real.exp (ℓ + w i) := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1; simpa [hw, sub_eq_add_neg] using h1
    · by_cases hi2Core : i = i₂
      · subst hi2Core; simpa [hw, hi1] using h2
      · simpa [hw, hi1, hi2Core] using h3 i hi2Core
  have hptAux : ∀ i, (μ i : ℝ) * (ℓ + w i) = ℓ * μ i + ((if i = i₁ then -((μ i₁ : ℝ) * A) else 0) +
      (if i = i₂ then (μ i₂ : ℝ) * A else 0)) := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1; simp [hw, hNeA]; ring
    · by_cases hi2Core : i = i₂
      · subst hi2Core; simp [hw, hi1]; ring
      · simp [hw, hi1, hi2Core]; ring
  have hsum : ∑ i, (μ i : ℝ) * (ℓ + w i) = ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A := by
    rw [sum_congr rfl fun i _ => hptAux i, sum_add_distrib, sum_add_distrib, ← mul_sum]
    simp only [sum_ite_eq', mem_univ, ite_true, Finsupp.degree_eq_sum, Nat.cast_sum]
    ring
  calc supportHouse_3 ℓ (∏ i, Γ i ^ μ i) ≤ ∏ i, supportHouse_3 ℓ (Γ i ^ μ i) := prodBound_2 _ _ _
    _ ≤ ∏ i, (8 * Real.exp (ℓ + w i)) ^ μ i :=
        prod_le_prod₀ (fun i _ => valueNonneg_41 _ _) fun i _ =>
          (powBoundAux_62 _ _ _).trans (pow_le_pow_left₀ (valueNonneg_41 _ _) (hΓ i) _)
    _ = 8 ^ μ.degree * Real.exp (∑ i, (μ i : ℝ) * (ℓ + w i)) := by
      rw [Real.exp_sum, Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [mul_pow, Real.exp_nat_mul]
    _ = _ := by rw [hsum]
/-- 分情形证明supportHouse_3的上界。 -/
private lemma supportHouseLePow {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F}
    {i₁ i₂ : Fin r} {β A : ℝ} (N : MvPHouse s m i₁ i₂ β A) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A)
    (hSubringMembership_2 : β ≤ A) (hm : 1 ≤ m) (i : Fin r) :
    supportHouse_3 ℓ (N.suppIdeal i) ≤ (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m := by
  set ι := algebraMap (𝓞 F) F
  set y : Fin r → MvPolynomial (Fin r) F := fun j => map ι (X j - C (N.a j) * X i₁) with hy
  have matrixAux_954 : N.suppIdeal i = y i + aeval y (map ι (N.h i)) := by
    simp only [MvPHouse.suppIdeal, mvPolyAux_120, polynomialEq_10, map_add, aeval_X, y, ι]
  set Y := 4 * Real.exp (ℓ + A) with hAlgebraMapEqAeval
  have hHahnSeriesEq : 1 ≤ Y := by
    have := Real.one_le_exp (by linarith : 0 ≤ ℓ + A); rw [hAlgebraMapEqAeval]; linarith
  have hX : ∀ j, supportHouse_3 ℓ (X j : MvPolynomial (Fin r) F) ≤ Real.exp ℓ := by
    intro j
    have h := monomialLeHouse (F := F) ℓ (Finsupp.single j 1) 1
    rw [← X, Finsupp.degree_single, Nat.cast_one, mul_one] at h
    exact h.trans (by have := houseLeOne (F := F); nlinarith [Real.exp_pos ℓ])
  have ha : ∀ j, house (ι (N.a j)) ≤ 3 * Real.exp A := by
    intro j
    by_cases hj : j = i₂
    · subst hj; exact houseLeB_2 _ fun w => (N.hExpBound_3 w).2
    · have := N.leSupMemUnivLe j hj
      have h2 : Real.exp β ≤ Real.exp A := Real.exp_le_exp.2 hSubringMembership_2
      have h3 := Real.exp_pos A
      exact this.trans (by linarith)
  have hyjCore : ∀ j, supportHouse_3 ℓ (y j) ≤ Y := by
    intro j
    have e : y j = X j - C (ι (N.a j)) * X i₁ := by simp [y]
    rw [e]
    refine (subLeAdd_2 _ _ _).trans ?_
    have h1 := (mulBoundAux_10 ℓ (C (ι (N.a j))) (X i₁)).trans
      (mul_le_mul ((mvPolyLeHouse _ _).trans (ha j)) (hX i₁) (valueNonneg_41 _ _) (by positivity))
    have h2 := hX j
    have hexpAux : Real.exp (ℓ + A) = Real.exp ℓ * Real.exp A := Real.exp_add ℓ A
    have hA1 : 1 ≤ Real.exp A := Real.one_le_exp hA
    rw [hAlgebraMapEqAeval, hexpAux]
    nlinarith [Real.exp_pos ℓ]
  have hh : supportHouse_3 ℓ (aeval y (map ι (N.h i))) ≤ (m : ℝ) ^ r * Real.exp β * Y ^ m := by
    refine aevalLeSupport_2 ℓ y _ (fun κ hκ => ?_) (fun κ => ?_) hyjCore hHahnSeriesEq
    · have hκ' := support_map_subset _ _ hκ
      have := le_totalDegree hκ'
      have h2 := (N.hTotalDegreeLtM i).2
      have h3 : κ.degree = κ.sum fun _ e => e := Finsupp.degree_apply κ
      omega
    · rw [coeff_map]; exact N.h_le i κ
  rw [matrixAux_954]
  refine (addBound_36 _ _ _).trans ?_
  have hSgEqSm : Y ≤ Y ^ m := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ m := pow_le_pow_right₀ hHahnSeriesEq hm
  have := hyjCore i
  nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Y) m]
end Bounds
/-- 用归纳法证明求值恒等式。 -/
private lemma constantCoeffEq_13 {R : Type} [CommRing R] {r r' : ℕ}
    {Φ : Fin r' → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (f : MvPolynomial (Fin r') R) : constantCoeff (aeval Φ f) = constantCoeff f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, hΦ n]; simp
/-- 分情形证明该结论。 -/
theorem algebraMapMvPoly_5 : ArithAllDegreesFormCond_47 := by
  intro hSR hMC F _ _ r m s i₁ i₂ ℓ β A N Φ γ hNeA hℓ hβ hA hinv hValueNonneg_24 hγ hcov μ hμ M
  classical
  set ι : 𝓞 F →+* F := algebraMap (𝓞 F) F with hι
  set G := mvPolyAux_120 i₁ N.a N.h with hG
  set G' : Fin r → MvPolynomial (Fin r) F := fun i => map ι (G i) with hG'
  set Φ' : Fin r → MvPolynomial (Fin r) F := fun i => map ι (Φ i) with latticeAux_18
  have hDiscriminantEq : ConstantCoeffMvPolyCond m Φ' G' := constantCoeffMapMapZeroGt ι hinv
  have mvPowerSeriesConstantCoeff_4 : ∀ i, constantCoeff (Φ' i) = 0 := fun i => (hDiscriminantEq.1 i).1
  have hG0Aux : ∀ i, constantCoeff (G' i) = 0 := fun i => (hDiscriminantEq.1 i).2
  have hInjectiveEqIsFractionRing : Function.Injective ι := RingOfIntegers.coe_injective
  obtain ⟨hμ1, hμm⟩ := (degreeIff_3 μ).1 hμ
  have hm2Aux : 2 ≤ m := by omega
  have hA0Core : 0 ≤ A := by nlinarith
  have hSubringMembership_2 : β ≤ A := by nlinarith
  obtain ⟨Γ, hunitAux_4, hOneBound_42, hAddEqAddBound_2, hRealEq_2⟩ := hSR F r m s i₁ i₂ ℓ β A N hNeA hℓ hβ hA
  have hMon : ∀ ν : Fin r →₀ ℕ, ν.degree < m → ¬ DegreeMvPoCond i₁ i₂ ν μ →
      (aeval Φ' (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0 :=
    fun ν hν hD => hMC F r m i₁ i₂ Φ' G' Γ hNeA hDiscriminantEq hunitAux_4 μ ν hν hD
  have hrel : ∀ i, ∃ P : MvPolynomial (Fin r) ℤ, i ≠ i₁ → DegreeCoeffCond m (mvPolyAux_25 s P) (G i) := by
    intro i
    by_cases hi : i = i₁
    · exact ⟨0, fun h => absurd hi h⟩
    · obtain ⟨P, hP⟩ := N.rel i hi; exact ⟨P, fun _ => hP⟩
  choose PrA primeAux_32 using hrel
  have hGX : G' i₁ = X i₁ := by
    simp only [G', G, mvPolyEq_262 i₁ N.a N.h N.first.1 N.first.2, map_X]
  have hSingleEqHahnSeries : ∀ i, DegreeCoeffCond m (aeval Φ' (G' i)) (X i) := by
    intro i; have := (hDiscriminantEq.2 (X i)).1; rwa [aeval_X] at this
  set pure : Prop := μ.degree = μ i₁ with hpure
  set Q : MvPolynomial (Fin r) ℤ :=
    if pure then 0 else X i₁ ^ μ i₁ * ∏ i ∈ univ.erase i₁, PrA i ^ μ i with hQ
  set ctbleAlgNums := aeval Φ' (map ι (mvPolyAux_25 s Q)) with hBddDeg3
  have hPure : pure → ctbleAlgNums = 0 := by
    intro h; simp [ctbleAlgNums, Q, h, mvPolyAux_25]
  have hDegreeStrictBound : ¬ pure → ∀ ν : Fin r →₀ ℕ, ν.degree < m →
      (ν = μ → ctbleAlgNums.coeff ν = 1) ∧ (ν ≠ μ → ¬ DegreeMvPolyCond i₁ i₂ ν μ → ctbleAlgNums.coeff ν = 0) := by
    intro hp ν hν
    set Ψ : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
      (aeval Φ').toRingHom.comp ((map ι).comp (aeval fun i => C (s i) + X i).toRingHom) with hΨ
    have hUnivEq_25 : ctbleAlgNums = Ψ (X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, Ψ (PrA i) ^ μ i := by
      rw [hBddDeg3, hQ, ite_eq_right hp]
      change Ψ (X i₁ ^ μ i₁ * ∏ i ∈ univ.erase i₁, PrA i ^ μ i) = _
      rw [map_mul, map_pow, map_prod]
      simp_rw [map_pow]
    have hAddEqBy_13 : DegreeCoeffCond m (Ψ (X i₁)) (C (ι (s i₁)) + X i₁) := by
      have e : Ψ (X i₁) = C (ι (s i₁)) + aeval Φ' (G' i₁) := by
        rw [hGX]; simp [Ψ]
      rw [e]; exact coeffAdd (arithAllDegreesForm_30 m _) (hSingleEqHahnSeries i₁)
    have hPowEqBy_98 : ∀ i ∈ univ.erase i₁, DegreeCoeffCond m (Ψ (PrA i) ^ μ i) (X i ^ μ i) := by
      intro i hi
      have hi' : i ≠ i₁ := ne_of_mem_erase hi
      refine succPowSucc_6 (arithAllDegreesForm_34 ?_ (hSingleEqHahnSeries i)) _
      exact aevalAux_6 mvPowerSeriesConstantCoeff_4 (coeffMap ι (primeAux_32 i hi'))
    have hJA : DegreeCoeffCond m ctbleAlgNums ((C (ι (s i₁)) + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i) := by
      rw [hUnivEq_25]; exact coeffMulSumCongr (succPowSucc_6 hAddEqBy_13 _) (prodMembership_4 _ hPowEqBy_98)
    obtain ⟨h1, h2⟩ := univEq_31 i₁ i₂ hNeA (ι (s i₁)) μ ν
    exact ⟨fun e => (hJA ν hν).trans (h1 e), fun e hE => (hJA ν hν).trans (h2 e hE)⟩
  set lead : 𝓞 F := if pure then γ else 1 with hlead
  set W : MvPolynomial (Fin r) F := C (ι ((M : 𝓞 F) * lead)) * ∏ i, Γ i ^ μ i with hW
  set cW := aeval Φ' W with hcWCore
  have hDegree_2 : ∀ ν : Fin r →₀ ℕ, ν.degree < m → ¬ DegreeMvPoCond i₁ i₂ ν μ →
      cW.coeff ν = if ν = μ then ι ((M : 𝓞 F) * lead) else 0 := by
    intro ν hν hD
    rw [hcWCore, hW, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, hMon ν hν hD]
    split_ifs <;> simp
  choose cardEq_2 hzr using fun ν : Fin r →₀ ℕ =>
    houseBound_16 γ hValueNonneg_24 (cW.coeff ν - (M : F) * ctbleAlgNums.coeff ν)
  set S := (addSubmonoidIffCoeff r m).filter fun ν => DegreeMvPolyCond i₁ i₂ ν μ with hS
  have algebraMapAux_178 : μ ∉ S := fun h => notUnfold_2 i₁ i₂ μ (mem_filter.1 h).2
  obtain ⟨z, hz⟩ : ∃ z : MvPolynomial (Fin r) (𝓞 F),
      z = ∑ ν ∈ S, monomial ν (cardEq_2 ν) + (if pure then monomial μ (M : 𝓞 F) else 0) := ⟨_, rfl⟩
  have hCoeffMemS : ∀ ν ∈ S, z.coeff ν = cardEq_2 ν := by
    intro ν hν
    have hne' : μ ≠ ν := fun h => algebraMapAux_178 (h ▸ hν)
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hν, hne']
  have hCoeffEqPure : z.coeff μ = if pure then (M : 𝓞 F) else 0 := by
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, algebraMapAux_178]
  have hzo : ∀ ν, ν ∉ S → ν ≠ μ → z.coeff ν = 0 := by
    intro ν hν hne'
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hν, Ne.symm hne']
  obtain ⟨P', hP'⟩ := hγ (aeval G z)
  set P : MvPolynomial (Fin r) ℤ := C M * Q + P' with hP
  set T := map ι (mvPolyAux_25 s P) with hT
  have hSpanEq_6 : T = C (M : F) * map ι (mvPolyAux_25 s Q) + map ι (mvPolyAux_25 s P') := by
    simp [T, P, mvPolyAux_25]
  have hcoord : ∀ ν : Fin r →₀ ℕ, ν.degree < m →
      (aeval Φ' T).coeff ν = (M : F) * ctbleAlgNums.coeff ν + ι γ * ι (z.coeff ν) := by
    have h1 : DegreeCoeffCond m (map ι (mvPolyAux_25 s P')) (C (ι γ) * aeval G' (map ι z)) := by
      have := coeffMap ι hP'
      rwa [map_mul, map_C, polynomialEq_10] at this
    have h2 : DegreeCoeffCond m (aeval Φ' (map ι (mvPolyAux_25 s P'))) (C (ι γ) * map ι z) := by
      refine arithAllDegreesForm_34 (aevalAux_6 mvPowerSeriesConstantCoeff_4 h1) ?_
      rw [map_mul, aeval_C, algebraMap_eq]
      exact coeffMulSumCongr (arithAllDegreesForm_30 m _) (hDiscriminantEq.2 _).1
    intro ν hν
    rw [hSpanEq_6, map_add, map_mul, aeval_C, algebraMap_eq, coeff_add', coeff_C_mul, h2 ν hν,
      coeff_C_mul, coeff_map]
  obtain ⟨e, he⟩ : ∃ e : (Fin r →₀ ℕ) → F,
      e = fun ν => ι γ * ι (cardEq_2 ν) + (M : F) * ctbleAlgNums.coeff ν - cW.coeff ν := ⟨_, rfl⟩
  have hHouseEqBy_3 : ∀ ν, house (e ν) ≤ Real.exp β := by
    intro ν
    have h : e ν = -((cW.coeff ν - (M : F) * ctbleAlgNums.coeff ν) - (γ : F) * (cardEq_2 ν : F)) := by
      rw [he]; ring
    rw [h, houseEq]; exact (hzr ν).trans hcov
  obtain ⟨E, hE⟩ : ∃ E : MvPolynomial (Fin r) F, E = ∑ ν ∈ S, monomial ν (e ν) := ⟨_, rfl⟩
  have hEcAux : ∀ κ, E.coeff κ = if κ ∈ S then e κ else 0 := by
    intro κ; rw [hE]; simp [coeff_monomial]
  have hByEq_227 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → ¬ DegreeMvPoCond i₁ i₂ κ μ := by
    intro κ hκ hS' hD
    by_cases h0 : κ.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff κ).1 h0] at hD; exact notUnfold i₁ i₂ μ hD
    · exact hS' (mem_filter.2 ⟨(degreeIff_3 κ).2 ⟨by omega, hκ⟩, Or.inl hD⟩)
  have hByEq_142 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → ¬ pure → ¬ DegreeMvPolyCond i₁ i₂ κ μ := by
    intro κ hκ hS' hp hEImpl
    by_cases h0 : κ.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff κ).1 h0] at hEImpl; exact hp (degreeEq_10 hEImpl)
    · exact hS' (mem_filter.2 ⟨(degreeIff_3 κ).2 ⟨by omega, hκ⟩, hEImpl⟩)
  have hCoeffEq_46 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → κ ≠ μ → ctbleAlgNums.coeff κ = 0 := by
    intro κ hκ hS' hne'
    by_cases hp : pure
    · rw [hPure hp, mvPolyEqZero_19]
    · exact (hDegreeStrictBound hp κ hκ).2 hne' (hByEq_142 κ hκ hS' hp)
  have hJ2 : DegreeCoeffCond m (aeval Φ' T) (cW + E) := by
    intro κ hκ
    rw [hcoord κ hκ, coeff_add', hEcAux]
    by_cases hIntermediateFieldEqTop_4 : κ ∈ S
    · rw [ite_eq_left hIntermediateFieldEqTop_4, hCoeffMemS κ hIntermediateFieldEqTop_4, he]; ring
    · rw [ite_eq_right hIntermediateFieldEqTop_4, add_zero, hDegree_2 κ hκ (hByEq_227 κ hκ hIntermediateFieldEqTop_4)]
      by_cases hCase : κ = μ
      · rw [ite_eq_left hCase, hCase, hCoeffEqPure]
        by_cases hp : pure
        · rw [hPure hp, mvPolyEqZero_19]; simp [lead, hp]; ring
        · rw [(hDegreeStrictBound hp μ hμm).1 rfl]; simp [lead, hp]
      · rw [ite_eq_right hCase, hCoeffEq_46 κ hκ hIntermediateFieldEqTop_4 hCase, hzo κ hIntermediateFieldEqTop_4 hCase]; simp
  have hTSubsetIcc : DegreeCoeffCond m T (W + aeval G' E) := by
    have h1 : DegreeCoeffCond m T (aeval G' (aeval Φ' T)) := arithAllDegreesForm_40 (hDiscriminantEq.2 T).2
    have h2 : DegreeCoeffCond m (aeval G' (aeval Φ' T)) (aeval G' (cW + E)) := aevalAux_6 hG0Aux hJ2
    have h3 : DegreeCoeffCond m (aeval G' (cW + E)) (W + aeval G' E) := by
      rw [map_add]; exact coeffAdd (hDiscriminantEq.2 W).2 (arithAllDegreesForm_30 m _)
    exact arithAllDegreesForm_34 h1 (arithAllDegreesForm_34 h2 h3)
  have hAevalEq_107 : ∀ ν, ι ((aeval Φ (mvPolyAux_25 s P)).coeff ν) = (aeval Φ' T).coeff ν := by
    intro ν; rw [← coeff_map, polynomialEq_10]
  have hDegreeEqMapZero : (0 : Fin r →₀ ℕ).degree < m := by rw [map_zero]; omega
  have h0S : (0 : Fin r →₀ ℕ) ∉ S := fun h => by
    have := (degreeIff_3 _).1 (mem_filter.1 h).1; rw [map_zero] at this; omega
  have hLe_118 : (0 : Fin r →₀ ℕ) ≠ μ := fun h => by rw [← h, map_zero] at hμ1; omega
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  ·
    rw [evalEqZero_4, RingHom.mem_ker]
    apply hInjectiveEqIsFractionRing
    rw [map_zero]
    have h : ι (aeval s P) = (aeval Φ' T).coeff 0 := by
      rw [← constantCoeffEqAeval, ← constantCoeff_map, ← hT, ← constantCoeffEq_13 mvPowerSeriesConstantCoeff_4,
        constantCoeff_eq]
    rw [h, hcoord 0 hDegreeEqMapZero, hCoeffEq_46 0 hDegreeEqMapZero h0S hLe_118, hzo 0 h0S hLe_118]
    simp
  ·
    apply hInjectiveEqIsFractionRing
    rw [hAevalEq_107, hcoord μ hμm, hCoeffEqPure]
    by_cases hp : pure
    · rw [hPure hp, mvPolyEqZero_19, ite_eq_left hp, hlead, ite_eq_left hp, map_mul, map_intCast]
      ring
    · rw [(hDegreeStrictBound hp μ hμm).1 rfl, ite_eq_right hp, hlead, ite_eq_right hp]
      simp
  ·
    intro ν hν hne' hEImpl
    have hPowBound_82 : ν ∉ S := fun h => hEImpl (mem_filter.1 h).2
    have hSubmChartEq_3 := ((degreeIff_3 ν).1 hν).2
    apply hInjectiveEqIsFractionRing
    rw [hAevalEq_107, hcoord ν hSubmChartEq_3, hCoeffEq_46 ν hSubmChartEq_3 hPowBound_82 hne', hzo ν hPowBound_82 hne']
    simp
  ·
    intro κ hκ
    have hc : (((mvPolyAux_25 s P).coeff κ : 𝓞 F) : F) = W.coeff κ + (aeval G' E).coeff κ := by
      rw [← coeff_add', ← hTSubsetIcc κ hκ, hT, coeff_map]
    have hK1 : 1 ≤ (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m := by
      have h1 : 1 ≤ 1 + (m : ℝ) ^ r * Real.exp β := by
        have := Real.exp_pos β; have := pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) r; nlinarith
      have h2 : 1 ≤ (4 * Real.exp (ℓ + A)) ^ m := by
        apply one_le_pow₀
        have := Real.one_le_exp (by linarith : 0 ≤ ℓ + A); linarith
      nlinarith
    have realAux_64 : supportHouse_3 ℓ (aeval G' E) ≤ Real.exp (6 * m ^ 2 * A) := by
      refine (aevalLeSupport_2 ℓ G' E (fun ν hν => ?_) (fun ν => ?_)
        (fun i => supportHouseLePow N ℓ hℓ hA0Core hSubringMembership_2 (by omega) i) hK1).trans
        (logNonneg_34 hm2Aux hℓ hβ hA)
      · have hν' := mem_support_iff.1 hν
        rw [hEcAux] at hν'
        split_ifs at hν' with hPowBound_82
        · exact ((degreeIff_3 ν).1 (mem_filter.1 hPowBound_82).1).2
        · exact absurd rfl hν'
      · rw [hEcAux]; split_ifs
        · exact hHouseEqBy_3 ν
        · rw [numberFieldEqZero]; exact (Real.exp_pos β).le
    have hi'0Aux : house (ι ((M : 𝓞 F) * lead)) ≤
        |(M : ℝ)| * (if μ.degree = μ i₁ then house (γ : F) else 1) := by
      rw [map_mul, map_intCast]
      refine (house_mul_le _ _).trans (mul_le_mul (houseBound_7 M) ?_ (house_nonneg _)
        (abs_nonneg _))
      rw [hlead]
      split_ifs
      · exact le_rfl
      · rw [map_one]; exact houseLeOne
    have clsAux_10 := supportHouseLeDegree ℓ A hNeA μ Γ hOneBound_42 hAddEqAddBound_2 hRealEq_2
    have h8Aux : (8 : ℝ) ^ μ.degree ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hμm.le
    have hSupportHouseLeDegree : supportHouse_3 ℓ W ≤ |(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) *
        8 ^ m * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) := by
      rw [hW]
      refine (mulBoundAux_10 _ _ _).trans ?_
      have hL0Aux : 0 ≤ (if μ.degree = μ i₁ then house (γ : F) else 1) := by
        split_ifs
        · exact house_nonneg _
        · exact zero_le_one
      calc supportHouse_3 ℓ (C (ι ((M : 𝓞 F) * lead))) * supportHouse_3 ℓ (∏ i, Γ i ^ μ i)
          ≤ (|(M : ℝ)| * (if μ.degree = μ i₁ then house (γ : F) else 1)) *
            (8 ^ m * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) := by
            refine mul_le_mul ((mvPolyLeHouse _ _).trans hi'0Aux) (clsAux_10.trans ?_)
              (valueNonneg_41 _ _) (by positivity)
            exact mul_le_mul_of_nonneg_right h8Aux (Real.exp_pos _).le
        _ = _ := by ring
    rw [hc]
    calc house (W.coeff κ + (aeval G' E).coeff κ) * Real.exp (ℓ * κ.degree)
        ≤ (house (W.coeff κ) + house ((aeval G' E).coeff κ)) * Real.exp (ℓ * κ.degree) :=
          mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le
      _ = house (W.coeff κ) * Real.exp (ℓ * κ.degree) +
          house ((aeval G' E).coeff κ) * Real.exp (ℓ * κ.degree) := by ring
      _ ≤ supportHouse_3 ℓ W + supportHouse_3 ℓ (aeval G' E) :=
          (add_le_add) (houseBound_5 _ _ _) (houseBound_5 _ _ _)
      _ ≤ _ := add_le_add hSupportHouseLeDegree realAux_64
/-- 验证该结论。 -/
theorem arithAllDegreesForm_31 : ArithAllDegreesFormCond_47 := algebraMapMvPoly_5
end Arithmetic.AllDegreesForm
end
end

/- P.M83887 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial
section Norm
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ)
/-- 化简后证明共轭绝对值为零。 -/
private theorem houseEqZero_3 : house (0 : F) = 0 := by simp [house]
/-- 化简后证明共轭绝对值为一。 -/
private theorem houseEqOne_2 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1
/-- 化简后证明共轭绝对值恒等式。 -/
private theorem houseEq_3 (x : F) : house (-x) = house x := by simp [house]
/-- 改写后证明supportHouse_3恒等式。 -/
private theorem supportHouseEqHouse_9 {η : MvPolynomial (Fin r) F} {s : Finset (Fin r →₀ ℕ)}
    (hs : η.support ⊆ s) :
    supportHouse_3 ℓ η = ∑ μ ∈ s, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold supportHouse_3
  refine Finset.sum_subset hs fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, houseEqZero_3, zero_mul]
/-- 由sum_nonneg推出supportHouse_3非负。 -/
private theorem valueNonneg_41 (η : MvPolynomial (Fin r) F) : 0 ≤ supportHouse_3 ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le
/-- 化简后证明supportHouse_3为零。 -/
private theorem supportHouseEqZero : supportHouse_3 ℓ (0 : MvPolynomial (Fin r) F) = 0 := by
  simp [supportHouse_3]
/-- 改写后证明和式的上界。 -/
private theorem addBound_36 (η η' : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (η + η') ≤ supportHouse_3 ℓ η + supportHouse_3 ℓ η' := by
  classical
  rw [supportHouseEqHouse_9 ℓ (s := η.support ∪ η'.support) support_add,
    supportHouseEqHouse_9 ℓ (s := η.support ∪ η'.support) Finset.subset_union_left,
    supportHouseEqHouse_9 ℓ (s := η.support ∪ η'.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [show (η + η').coeff μ = η.coeff μ + η'.coeff μ from rfl, ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le
/-- 化简后证明supportHouse_3恒等式。 -/
private theorem unfoldSupportNegEq (η : MvPolynomial (Fin r) F) : supportHouse_3 ℓ (-η) = supportHouse_3 ℓ η := by
  simp [supportHouse_3, houseEq_3]
/-- 改写后证明和式的上界。 -/
private theorem sumBound_13 {ι : Type} (t : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∑ i ∈ t, f i) ≤ ∑ i ∈ t, supportHouse_3 ℓ (f i) := by
  classical
  refine Finset.induction_on t (by simp [supportHouseEqZero]) ?_
  intro a t ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (addBound_36 ℓ _ _).trans (add_le_add le_rfl ih)
/-- 改写后证明supportHouse_3恒等式。 -/
private theorem supportHouseEqHouse_3 (μ : Fin r →₀ ℕ) (c : F) :
    supportHouse_3 ℓ (monomial μ c) = house c * Real.exp (ℓ * μ.degree) := by
  classical
  rw [supportHouseEqHouse_9 ℓ (s := {μ}) support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp
/-- 整理多项式得乘积的上界。 -/
private theorem mulBoundAux_10 (η η' : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (η * η') ≤ supportHouse_3 ℓ η * supportHouse_3 ℓ η' := by
  have hprodA : η * η' = ∑ μ ∈ η.support, ∑ ν ∈ η'.support,
      monomial (μ + ν) (η.coeff μ * η'.coeff ν) := by
    conv_lhs => rw [η.as_sum, η'.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  calc supportHouse_3 ℓ (η * η')
      ≤ ∑ μ ∈ η.support, ∑ ν ∈ η'.support,
          supportHouse_3 ℓ (monomial (μ + ν) (η.coeff μ * η'.coeff ν)) := by
        rw [hprodA]
        exact (sumBound_13 ℓ _ _).trans (Finset.sum_le_sum fun μ _ => sumBound_13 ℓ _ _)
    _ ≤ ∑ μ ∈ η.support, ∑ ν ∈ η'.support,
          house (η.coeff μ) * Real.exp (ℓ * μ.degree) *
            (house (η'.coeff ν) * Real.exp (ℓ * ν.degree)) := by
        refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
        rw [supportHouseEqHouse_3, map_add, Nat.cast_add, mul_add, Real.exp_add]
        calc house (η.coeff μ * η'.coeff ν) * (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * ν.degree))
            ≤ house (η.coeff μ) * house (η'.coeff ν) *
                (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * ν.degree)) :=
              mul_le_mul_of_nonneg_right (house_mul_le _ _) (by positivity)
          _ = _ := by ring
    _ = supportHouse_3 ℓ η * supportHouse_3 ℓ η' := by rw [supportHouse_3, supportHouse_3, Finset.sum_mul_sum]
/-- 改写后证明supportHouse_3恒等式。 -/
private theorem supportHouseEqHouse (c : F) : supportHouse_3 ℓ (C c : MvPolynomial (Fin r) F) = house c := by
  rw [C_apply, supportHouseEqHouse_3]
  simp
/-- 改写后证明supportHouse_3恒等式。 -/
private theorem supportHouseEqExp (i : Fin r) : supportHouse_3 ℓ (X i : MvPolynomial (Fin r) F) = Real.exp ℓ := by
  change supportHouse_3 ℓ (monomial (Finsupp.single i 1) (1 : F)) = _
  rw [supportHouseEqHouse_3, Finsupp.degree_single, houseEqOne_2]
  simp
/-- 改写后证明supportHouse_3为一。 -/
private theorem supportHouseEqOne_2 : supportHouse_3 ℓ (1 : MvPolynomial (Fin r) F) = 1 := by
  rw [← C_1, supportHouseEqHouse, houseEqOne_2]
/-- 用归纳法证明幂的上界。 -/
private theorem powBoundAux_62 (η : MvPolynomial (Fin r) F) (n : ℕ) :
    supportHouse_3 ℓ (η ^ n) ≤ supportHouse_3 ℓ η ^ n := by
  induction n with
  | zero => simp [supportHouseEqOne_2]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mulBoundAux_10 ℓ _ _).trans (mul_le_mul_of_nonneg_right ih (valueNonneg_41 ℓ _))
/-- 改写后证明乘积的上界。 -/
private theorem prodBound_2 {ι : Type} (t : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∏ i ∈ t, f i) ≤ ∏ i ∈ t, supportHouse_3 ℓ (f i) := by
  classical
  refine Finset.induction_on t (by simp [supportHouseEqOne_2]) ?_
  intro a t ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (mulBoundAux_10 ℓ _ _).trans (mul_le_mul_of_nonneg_left ih (valueNonneg_41 ℓ _))
/-- 逐步推得求值的上界。 -/
private theorem aevalLeSupport_2 {p : MvPolynomial (Fin r) F} {z : Fin r → MvPolynomial (Fin r) F}
    {B ρ : ℝ} (hB : ∀ μ, house (p.coeff μ) ≤ B) (kAux : 0 ≤ ρ) (algMap148 : ρ ≤ 1)
    (hz : ∀ i, supportHouse_3 ℓ (z i) ≤ ρ) (hdegAux : ∀ μ ∈ p.support, 2 ≤ μ.degree) :
    supportHouse_3 ℓ (aeval z p) ≤ p.support.card * (B * ρ ^ 2) := by
  rw [aeval_def, eval₂_eq', algebraMap_eq]
  refine (sumBound_13 ℓ _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun μ hμ => ?_
  refine (mulBoundAux_10 ℓ _ _).trans ?_
  rw [supportHouseEqHouse]
  have hprodA : supportHouse_3 ℓ (∏ i, z i ^ μ i) ≤ ρ ^ 2 := by
    refine (prodBound_2 ℓ _ _).trans ?_
    calc ∏ i, supportHouse_3 ℓ (z i ^ μ i) ≤ ∏ i, ρ ^ μ i :=
          Finset.prod_le_prod₀ (fun i _ => valueNonneg_41 ℓ _) fun i _ =>
            (powBoundAux_62 ℓ _ _).trans (pow_le_pow_left₀ (valueNonneg_41 ℓ _) (hz i) _)
      _ = ρ ^ μ.degree := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
      _ ≤ ρ ^ 2 := pow_le_pow_of_le_one kAux algMap148 (hdegAux μ hμ)
  exact mul_le_mul (hB μ) hprodA (valueNonneg_41 ℓ _) ((house_nonneg _).trans (hB μ))
end Norm
/-- 化简后证明基数的上界。 -/
private theorem supportLeTotalDegree {R : Type} [CommRing R] {r m : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p.totalDegree < m) : (p.support.card : ℝ) ≤ (m : ℝ) ^ r := by
  have h : p.support.card ≤ (Fintype.piFinset fun _ : Fin r => Finset.range m).card := by
    refine Finset.card_le_card_of_injOn (fun μ => ⇑μ) (fun μ hμ => ?_)
      (fun μ _ ν _ hμν => DFunLike.coe_injective hμν)
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have h1 : μ.degree ≤ p.totalDegree := le_totalDegree hμ
    exact (Finsupp.le_degree i μ).trans_lt (h1.trans_lt hp)
  simp only [Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h
  exact_mod_cast h
section Ideals
variable {F : Type} [Field F] {r : ℕ}
/-- 化简后证明constantCoeff为零。 -/
private theorem constantCoeffEqZero_6 {p : MvPolynomial (Fin r) F}
    (hp : p ∈ Ideal.span (Set.range X)) : constantCoeff p = 0 := by
  have hle : Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) ≤
      RingHom.ker constantCoeff := Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; simp)
  exact RingHom.mem_ker.1 (hle hp)
/-- 改写后证明属于Ideal.span。 -/
private theorem aevalMemIdeal_7 {S : Type} [CommRing S] [Algebra F S] (z : Fin r → S)
    {p : MvPolynomial (Fin r) F} (hp : p ∈ Ideal.span (Set.range X)) :
    aeval z p ∈ Ideal.span (Set.range z) := by
  have h := Ideal.mem_map_of_mem (aeval z) hp
  rw [Ideal.map_span, ← Set.range_comp] at h
  simpa [Function.comp_def] using h
/-- 逐点验证属于Ideal.span。 -/
private theorem evalIdeal3 {S : Type} [CommRing S] [Algebra F S] (u v : Fin r → S)
    (q : MvPolynomial (Fin r) F) : aeval u q - aeval v q ∈ Ideal.span (Set.range (u - v)) := by
  rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk F, comp_aeval_apply, comp_aeval_apply]
  refine congrArg (fun f => aeval f q) (funext fun i => ?_)
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨i, rfl⟩
/-- 整理多项式得属于Ideal.span。 -/
private theorem aevalMemIdeal_8 {S : Type} [CommRing S] [Algebra F S] {I : Ideal S}
    (u v : Fin r → S) (hu : ∀ i, u i ∈ I) (hvAux : ∀ i, v i ∈ I) {p : MvPolynomial (Fin r) F}
    (hp : p ∈ Ideal.span (Set.range X) ^ 2) :
    aeval u p - aeval v p ∈ I * Ideal.span (Set.range (u - v)) := by
  have hI : ∀ z : Fin r → S, (∀ i, z i ∈ I) → Ideal.span (Set.range z) ≤ I :=
    fun z hz => Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hz i)
  rw [sq] at hp
  refine Submodule.mul_induction_on
    (C := fun p => aeval u p - aeval v p ∈ I * Ideal.span (Set.range (u - v))) hp
    (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · have e : aeval u (a * b) - aeval v (a * b) =
        aeval u b * (aeval u a - aeval v a) + aeval v a * (aeval u b - aeval v b) := by
      simp only [map_mul]; ring
    rw [e]
    exact add_mem (Ideal.mul_mem_mul (hI u hu (aevalMemIdeal_7 u hb)) (evalIdeal3 u v a))
      (Ideal.mul_mem_mul (hI v hvAux (aevalMemIdeal_7 v ha)) (evalIdeal3 u v b))
  · simpa only [map_add, add_sub_add_comm] using add_mem ha hb
/-- 用反证法证明属于Ideal.span。 -/
private theorem idealSpan_31 {p : MvPolynomial (Fin r) F} (hp : DegreeCoeffCond 2 p 0) :
    p ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) ^ 2 := by
  rw [p.as_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  have hdegAux : 2 ≤ μ.degree := by
    by_contra h
    exact (mem_support_iff.mp hμ) (by simpa using hp μ (by omega))
  rw [monomial_eq]
  refine Ideal.mul_mem_left _ _ ?_
  have hmem : μ.prod (fun n e => (X n : MvPolynomial (Fin r) F) ^ e) ∈
      Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) ^ μ.degree := by
    rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun i _ =>
      Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _
  exact Ideal.pow_le_pow_right hdegAux hmem
/-- 用归纳法证明大小关系。 -/
private theorem eLeK_2 {S : Type} [CommRing S] {K M E : Ideal S} {m : ℕ}
    (h : E ≤ K ⊔ M * E) (hm : M ^ m ≤ K) : E ≤ K := by
  have key : ∀ k : ℕ, E ≤ K ⊔ M ^ k * E := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_mul]; exact le_sup_right
    | succ k ih =>
      have h1 : M * E ≤ M * (K ⊔ M ^ k * E) := Ideal.mul_mono_right ih
      have h2 : M * (K ⊔ M ^ k * E) ≤ K ⊔ M ^ (k + 1) * E := by
        rw [Ideal.mul_sup, pow_succ', mul_assoc]
        exact sup_le_sup_right Ideal.mul_le_right _
      exact h.trans (sup_le le_sup_left (h1.trans h2))
  have h3 : M ^ m * E ≤ K := le_trans Ideal.mul_le_left hm
  exact (key m).trans (sup_le le_rfl h3)
/-- 按条件分段定义mvPolyAux_574。 -/
private def mvPolyAux_574 (i₁ i₂ : Fin r) (α : F) (h : Fin r → MvPolynomial (Fin r) F)
    (z : Fin r → MvPolynomial (Fin r) F) (i : Fin r) : MvPolynomial (Fin r) F :=
  if i = i₁ then C α⁻¹ * (X i₂ + aeval z (h i₂)) else -aeval z (h i)
/-- 定义mvPolyAux_546的取值规则。 -/
private def mvPolyAux_546 (i₁ i₂ : Fin r) (α : F) (h : Fin r → MvPolynomial (Fin r) F) :
    ℕ → Fin r → MvPolynomial (Fin r) F
  | 0 => 0
  | k + 1 => mvPolyAux_574 i₁ i₂ α h (mvPolyAux_546 i₁ i₂ α h k)
variable {i₁ i₂ : Fin r} {α : F} {h : Fin r → MvPolynomial (Fin r) F}
/-- 由定义得属于Ideal.span。 -/
private theorem mvPolyMemIdeal_5 (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2)
    {z : Fin r → MvPolynomial (Fin r) F} (hz : ∀ i, z i ∈ Ideal.span (Set.range X)) (i : Fin r) :
    mvPolyAux_574 i₁ i₂ α h z i ∈ Ideal.span (Set.range X) := by
  have hM : ∀ j, aeval z (h j) ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) :=
    fun j => Ideal.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hz k)
      (aevalMemIdeal_7 z (Ideal.pow_le_self two_ne_zero (hh j)))
  unfold mvPolyAux_574
  split_ifs
  · exact Ideal.mul_mem_left _ _ (add_mem (Ideal.subset_span ⟨i₂, rfl⟩) (hM i₂))
  · exact neg_mem (hM i)
/-- 整理多项式得属于Ideal.span。 -/
private theorem mvPolyMemIdeal_12 (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2)
    {u v : Fin r → MvPolynomial (Fin r) F} (hu : ∀ i, u i ∈ Ideal.span (Set.range X))
    (hvAux : ∀ i, v i ∈ Ideal.span (Set.range X)) (i : Fin r) :
    mvPolyAux_574 i₁ i₂ α h u i - mvPolyAux_574 i₁ i₂ α h v i ∈
      Ideal.span (Set.range X) * Ideal.span (Set.range (u - v)) := by
  unfold mvPolyAux_574
  split_ifs
  · rw [← mul_sub, add_sub_add_left_eq_sub]
    exact Ideal.mul_mem_left _ _ (aevalMemIdeal_8 u v hu hvAux (hh i₂))
  · rw [show -aeval u (h i) - -aeval v (h i) = -(aeval u (h i) - aeval v (h i)) by ring]
    exact neg_mem (aevalMemIdeal_8 u v hu hvAux (hh i))
/-- 用归纳法证明属于Ideal.span。 -/
private theorem mvPolyMemIdeal_13 (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2) (k : ℕ) (i : Fin r) :
    mvPolyAux_546 i₁ i₂ α h k i ∈ Ideal.span (Set.range X) := by
  induction k generalizing i with
  | zero => simp [mvPolyAux_546]
  | succ k ih => exact mvPolyMemIdeal_5 hh ih i
/-- 用归纳法证明属于Ideal.span。 -/
private theorem mvPolyMemIdeal_10 (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2) (k : ℕ) :
    ∀ i, mvPolyAux_546 i₁ i₂ α h k i - mvPolyAux_546 i₁ i₂ α h (k + 1) i ∈
      Ideal.span (Set.range X) ^ (k + 1) := by
  induction k with
  | zero =>
    intro i
    simp only [mvPolyAux_546, Pi.zero_apply, zero_sub, zero_add, pow_one]
    exact neg_mem (mvPolyMemIdeal_5 hh (fun _ => zero_mem _) i)
  | succ k ih =>
    intro i
    change mvPolyAux_574 i₁ i₂ α h (mvPolyAux_546 i₁ i₂ α h k) i -
      mvPolyAux_574 i₁ i₂ α h (mvPolyAux_546 i₁ i₂ α h (k + 1)) i ∈ _
    have hspanA : Ideal.span (Set.range (mvPolyAux_546 i₁ i₂ α h k - mvPolyAux_546 i₁ i₂ α h (k + 1)))
        ≤ Ideal.span (Set.range X) ^ (k + 1) :=
      Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact ih j)
    rw [pow_succ']
    exact Ideal.mul_mono_right hspanA
      (mvPolyMemIdeal_12 hh (mvPolyMemIdeal_13 hh k) (mvPolyMemIdeal_13 hh (k + 1)) i)
/-- 整理多项式得乘积恒等式。 -/
private theorem mvPolyEq_195 (hNeA : i₁ ≠ i₂) (hα : α ≠ 0) (k : ℕ) :
    C α * mvPolyAux_546 i₁ i₂ α h (k + 1) i₁ + mvPolyAux_546 i₁ i₂ α h (k + 1) i₂ = X i₂ := by
  change C α * mvPolyAux_574 i₁ i₂ α h _ i₁ + mvPolyAux_574 i₁ i₂ α h _ i₂ = X i₂
  simp only [mvPolyAux_574, hNeA.symm, ↓reduceIte]
  rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hα, C_1, one_mul]
  ring
/-- 由整数约束推出属于Ideal.span。 -/
private theorem mvPolyMemIdeal_14 (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2) (m : ℕ)
    {i : Fin r} (hi : i ≠ i₁) :
    mvPolyAux_546 i₁ i₂ α h (m + 1) i + aeval (mvPolyAux_546 i₁ i₂ α h (m + 1)) (h i) ∈
      Ideal.span (Set.range X) ^ m := by
  have hsub := mvPolyMemIdeal_10 hh (i₁ := i₁) (i₂ := i₂) (α := α) (m + 1) i
  have e : mvPolyAux_546 i₁ i₂ α h (m + 1 + 1) i = -aeval (mvPolyAux_546 i₁ i₂ α h (m + 1)) (h i) := by
    change mvPolyAux_574 i₁ i₂ α h _ i = _
    simp only [mvPolyAux_574, hi, ↓reduceIte]
  rw [e, sub_neg_eq_add] at hsub
  exact Ideal.pow_le_pow_right (by omega) hsub
/-- 分情形证明属于Ideal.span。 -/
private theorem mvPolyMemIdeal_8 (hNeA : i₁ ≠ i₂) {a : Fin r → F} (hα : a i₂ ≠ 0)
    (ha1Core : a i₁ = 0) (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2)
    {G : Fin r → MvPolynomial (Fin r) F}
    (hG : ∀ i, G i = X i - C (a i) * X i₁ + aeval (fun j => X j - C (a j) * X i₁) (h i))
    (m : ℕ) (i : Fin r) :
    X i - C (a i) * X i₁ - mvPolyAux_546 i₁ i₂ (a i₂) h (m + 1) i ∈
      Ideal.span (G '' {i₁}ᶜ) ⊔ Ideal.span (Set.range X) ^ m := by
  set y : Fin r → MvPolynomial (Fin r) F := fun j => X j - C (a j) * X i₁ with hy
  set x := mvPolyAux_546 i₁ i₂ (a i₂) h (m + 1) with hx
  set K := Ideal.span (G '' {i₁}ᶜ) ⊔ Ideal.span (Set.range X) ^ m with hK
  have toExtAux_19 : ∀ j, y j ∈ Ideal.span (Set.range X) := fun j =>
    sub_mem (Ideal.subset_span ⟨j, rfl⟩) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i₁, rfl⟩))
  have hIsIntegralEq : ∀ j, y j - mvPolyAux_574 i₁ i₂ (a i₂) h y j ∈ K := by
    intro j
    by_cases hj : j = i₁
    · rw [hj]
      have hC : C (a i₂)⁻¹ * C (a i₂) = (1 : MvPolynomial (Fin r) F) := by
        rw [← C_mul, inv_mul_cancel₀ hα, C_1]
      have e : y i₁ - mvPolyAux_574 i₁ i₂ (a i₂) h y i₁ = -(C (a i₂)⁻¹ * G i₂) := by
        rw [hG i₂]
        simp only [hy, mvPolyAux_574, ↓reduceIte, ha1Core, map_zero, zero_mul, sub_zero]
        linear_combination (-(X i₁ : MvPolynomial (Fin r) F)) * hC
      rw [e]
      exact neg_mem (Ideal.mul_mem_left _ _
        (Ideal.mem_sup_left (Ideal.subset_span ⟨i₂, hNeA.symm, rfl⟩)))
    · have e : y j - mvPolyAux_574 i₁ i₂ (a i₂) h y j = G j := by
        rw [hG j]
        simp only [hy, mvPolyAux_574, hj, ↓reduceIte, sub_neg_eq_add]
      rw [e]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨j, hj, rfl⟩)
  have hxK : ∀ j, x j - mvPolyAux_574 i₁ i₂ (a i₂) h x j ∈ K := fun j =>
    Ideal.mem_sup_right (Ideal.pow_le_pow_right (by omega) (mvPolyMemIdeal_10 hh (m + 1) j))
  have hE : Ideal.span (Set.range (y - x)) ≤ K ⊔ Ideal.span (Set.range X) *
      Ideal.span (Set.range (y - x)) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    have e : (y - x) j = (y j - mvPolyAux_574 i₁ i₂ (a i₂) h y j) -
        (x j - mvPolyAux_574 i₁ i₂ (a i₂) h x j) +
        (mvPolyAux_574 i₁ i₂ (a i₂) h y j - mvPolyAux_574 i₁ i₂ (a i₂) h x j) := by
      simp only [Pi.sub_apply]; ring
    rw [SetLike.mem_coe, e]
    exact add_mem (Ideal.mem_sup_left (sub_mem (hIsIntegralEq j) (hxK j)))
      (Ideal.mem_sup_right (mvPolyMemIdeal_12 hh toExtAux_19 (mvPolyMemIdeal_13 hh (m + 1)) j))
  exact eLeK_2 hE (le_sup_right : Ideal.span (Set.range X) ^ m ≤ K)
    (Ideal.subset_span ⟨i, rfl⟩)
end Ideals
section Main
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ)
/-- 用归纳法证明supportHouse_3的上界。 -/
private theorem supportHouseBound_35 {i₁ i₂ : Fin r} {α : F} {h : Fin r → MvPolynomial (Fin r) F}
    {A ρ : ℝ} (hα : house α⁻¹ ≤ Real.exp (-A)) (hA : 0 ≤ A) (hρ : ρ = 2 * Real.exp (ℓ - A))
    (hh : ∀ z : Fin r → MvPolynomial (Fin r) F, (∀ i, supportHouse_3 ℓ (z i) ≤ ρ) →
      ∀ i, supportHouse_3 ℓ (aeval z (h i)) ≤ ρ / 2) (k : ℕ) (i : Fin r) :
    supportHouse_3 ℓ (mvPolyAux_546 i₁ i₂ α h k i) ≤ ρ := by
  have kAux : 0 ≤ ρ := by rw [hρ]; positivity
  induction k generalizing i with
  | zero => simp [mvPolyAux_546, supportHouseEqZero, kAux]
  | succ k ih =>
    have hk := hh _ ih
    change supportHouse_3 ℓ (mvPolyAux_574 i₁ i₂ α h (mvPolyAux_546 i₁ i₂ α h k) i) ≤ ρ
    unfold mvPolyAux_574
    split_ifs
    · have hA1 : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h2 : Real.exp (-A) * (ρ / 2) ≤ 1 * (ρ / 2) :=
        mul_le_mul_of_nonneg_right hA1 (by linarith)
      calc supportHouse_3 ℓ (C α⁻¹ * (X i₂ + aeval (mvPolyAux_546 i₁ i₂ α h k) (h i₂)))
          ≤ house α⁻¹ * (Real.exp ℓ + ρ / 2) := by
            refine (mulBoundAux_10 ℓ _ _).trans ?_
            rw [supportHouseEqHouse]
            refine mul_le_mul_of_nonneg_left ((addBound_36 ℓ _ _).trans ?_) (house_nonneg _)
            rw [supportHouseEqExp]
            linarith [hk i₂]
        _ ≤ Real.exp (-A) * (Real.exp ℓ + ρ / 2) :=
            mul_le_mul_of_nonneg_right hα (by linarith [Real.exp_pos ℓ])
        _ = Real.exp (ℓ - A) + Real.exp (-A) * (ρ / 2) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
        _ ≤ ρ := by linarith
    · rw [unfoldSupportNegEq]
      linarith [hk i]
end Main
/-- 用归纳法证明该结论。 -/
theorem algebraMapCoeffMap : NumberFieldMvPolyCond_38 := by
  intro F _ _ r m s i₁ i₂ ℓ β A N hNeA hℓ hβ hA
  have hm : 1 ≤ m := by
    have := (N.hTotalDegreeLtM i₁).2
    omega
  have matrixAux_954 : ∀ i, DegreeCoeffCond 2 (map (algebraMap (𝓞 F) F) (N.h i)) 0 := by
    intro i μ hμ
    have := (N.hTotalDegreeLtM i).1 μ hμ
    rw [coeff_map, this]
    simp
  have hh2Core : ∀ i, map (algebraMap (𝓞 F) F) (N.h i) ∈ Ideal.span (Set.range X) ^ 2 :=
    fun i => idealSpan_31 (matrixAux_954 i)
  have hOverBd : ∀ φ : F →+* ℂ, Real.exp A ≤ ‖φ ((N.a i₂ : 𝓞 F) : F)‖ :=
    fun φ => (N.hExpBound_3 (InfinitePlace.mk φ)).1
  have hα0 : ((N.a i₂ : 𝓞 F) : F) ≠ 0 := by
    intro h0
    have := hOverBd (Classical.arbitrary _)
    rw [h0, map_zero, norm_zero] at this
    exact (Real.exp_pos A).not_ge this
  have hHouseEqBy_6 : house ((N.a i₂ : 𝓞 F) : F)⁻¹ ≤ Real.exp (-A) := by
    unfold house
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun φ => ?_
    rw [canonicalEmbedding.apply_at, map_inv₀, norm_inv, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos A) (hOverBd φ)
  have ha1Core : ((N.a i₁ : 𝓞 F) : F) = 0 := by simp [N.first.1]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hMulEq_118 : (0 : ℝ) ≤ m * r := by positivity
  have hexpAux : (r : ℝ) * m + β + (ℓ - A) ≤ -9 := by nlinarith
  have hA0Core : 0 ≤ A := by nlinarith
  have hExpEqBy_11 : Real.exp (-9) ≤ 1 / 10 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 9])
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 2 * Real.exp (ℓ - A) := ⟨_, rfl⟩
  have kAux : 0 ≤ ρ := by rw [hρ]; positivity
  have algMap148 : ρ ≤ 1 := by
    have : Real.exp (ℓ - A) ≤ Real.exp (-9) := Real.exp_le_exp.2 (by linarith)
    linarith
  have hMLeR_2 : (m : ℝ) ^ r ≤ Real.exp (r * m) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  have finsuppSingle_53 : (m : ℝ) ^ r * Real.exp β * ρ ≤ 1 / 2 := by
    calc (m : ℝ) ^ r * Real.exp β * ρ ≤ Real.exp (r * m) * Real.exp β * ρ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMLeR_2 (Real.exp_pos β).le) kAux
      _ = 2 * Real.exp (r * m + β + (ℓ - A)) := by rw [hρ, Real.exp_add, Real.exp_add]; ring
      _ ≤ 2 * Real.exp (-9) := by gcongr
      _ ≤ 1 / 2 := by linarith
  have botAux_2 : ∀ z : Fin r → MvPolynomial (Fin r) F, (∀ i, supportHouse_3 ℓ (z i) ≤ ρ) →
      ∀ i, supportHouse_3 ℓ (aeval z (map (algebraMap (𝓞 F) F) (N.h i))) ≤ ρ / 2 := by
    intro z hz i
    have hB : ∀ μ, house ((map (algebraMap (𝓞 F) F) (N.h i)).coeff μ) ≤ Real.exp β :=
      fun μ => by rw [coeff_map]; exact N.h_le i μ
    have hdegAux : ∀ μ ∈ (map (algebraMap (𝓞 F) F) (N.h i)).support, 2 ≤ μ.degree :=
      fun μ hμ => by
        by_contra hlt
        exact mem_support_iff.mp hμ (by simpa using matrixAux_954 i μ (by omega))
    have hcard : ((map (algebraMap (𝓞 F) F) (N.h i)).support.card : ℝ) ≤ (m : ℝ) ^ r :=
      (Nat.cast_le.2 (Finset.card_le_card (support_map_subset _ _))).trans
        (supportLeTotalDegree (N.hTotalDegreeLtM i).2)
    calc supportHouse_3 ℓ (aeval z (map (algebraMap (𝓞 F) F) (N.h i)))
        ≤ (map (algebraMap (𝓞 F) F) (N.h i)).support.card * (Real.exp β * ρ ^ 2) :=
          aevalLeSupport_2 ℓ hB kAux algMap148 hz hdegAux
      _ ≤ (m : ℝ) ^ r * (Real.exp β * ρ ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((m : ℝ) ^ r * Real.exp β * ρ) * ρ := by ring
      _ ≤ 1 / 2 * ρ := mul_le_mul_of_nonneg_right finsuppSingle_53 kAux
      _ = ρ / 2 := by ring
  have hMvPoly_10 : ∀ q : MvPolynomial (Fin r) (𝓞 F),
      map (algebraMap (𝓞 F) F)
        (aeval (fun j => (X j - C (N.a j) * X i₁ : MvPolynomial (Fin r) (𝓞 F))) q) =
        aeval (fun j => X j - C ((N.a j : 𝓞 F) : F) * X i₁) (map (algebraMap (𝓞 F) F) q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, hp, aeval_X, map_X, map_sub, map_C]
  have hG : ∀ i, N.suppIdeal i = X i - C ((N.a i : 𝓞 F) : F) * X i₁ +
      aeval (fun j => X j - C ((N.a j : 𝓞 F) : F) * X i₁) (map (algebraMap (𝓞 F) F) (N.h i)) := by
    intro i
    rw [MvPHouse.suppIdeal, mvPolyAux_120, hMvPoly_10, map_add, map_X, map_add, aeval_X]
  refine ⟨mvPolyAux_546 i₁ i₂ ((N.a i₂ : 𝓞 F) : F) (fun i => map (algebraMap (𝓞 F) F) (N.h i))
    (m + 1), fun i => ⟨?_, ?_, ?_⟩, ?_, fun i hi => ?_⟩
  · rw [← hρ]
    exact supportHouseBound_35 ℓ hHouseEqBy_6 hA0Core hρ botAux_2 (m + 1) i
  · exact constantCoeffEqZero_6 (mvPolyMemIdeal_13 hh2Core (m + 1) i)
  · exact mvPolyMemIdeal_8 (a := fun i => ((N.a i : 𝓞 F) : F)) hNeA hα0 ha1Core hh2Core hG m i
  · exact mvPolyEq_195 hNeA hα0 m
  · exact mvPolyMemIdeal_14 hh2Core m hi
/-- 验证该结论。 -/
theorem arithAllDegreesForm_36 : NumberFieldMvPolyCond_38 := algebraMapCoeffMap
end Arithmetic.AllDegreesForm
end
end

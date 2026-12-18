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

/- P.M01621 -/
/- 将算术次数与按素数对数加权的局部秩比较。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)
/-- 沿滤子验证d.IsCoprimeMass。 -/
theorem atTopAux_15 : ∀ᶠ C in atTop, d.IsCoprimeMass C := by
  obtain ⟨C₀, h₀, gam⟩ := ((eventually_ge_atTop 0).and d.atTopAux_5).exists
  filter_upwards [eventually_ge_atTop (16 * C₀ + 416)] with C hC k E p hp
  exact ⟨AGG.massA E.toData E.fin (ResTriv.zNeZero3 ℚ hp), ResTriv.errBd d E h₀ gam hC hp⟩
end ArakDeg
end APF
end
end

/- P.M29504 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding Finset
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明共轭绝对值的上界。 -/
private lemma houseLeB (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  change ‖canonicalEmbedding F x‖ ≤ B
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _
/-- 改写后证明Algebra.trace恒等式。 -/
private lemma traceEqInfinitePlace (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) =
      ∑ w : InfinitePlace F, (mult w : ℝ) * (w.embedding x).re := by
  classical
  have h := congr_arg Complex.re (trace_eq_sum_embeddings (E := ℂ) (K := ℚ) (L := F) (x := x))
  rw [eq_ratCast, Complex.ratCast_re] at h
  rw [h, Complex.re_sum, ← Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun f => (f x).re)
      (fun φ => (φ x).re) fun _ => by simp [RingHom.equivRatAlgHom_apply]]
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ => (φ x).re)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have key : ∀ φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset (F →+* ℂ)),
      (φ x).re = (w.embedding x).re := by
    intro φ hφ
    rw [← (Finset.mem_filter.mp hφ).2]
    rcases embedding_mk_eq φ with h | h <;> rw [h]
    simp [NumberField.ComplexEmbedding.conjugate_coe_eq]
  rw [Finset.sum_congr rfl key, Finset.sum_const, card_filter_mk_eq, nsmul_eq_mul]
omit [NumberField F] in
/-- 改写后证明w.embedding为零。 -/
private lemma embeddingEqZero_2 {w : InfinitePlace F} (hw : IsReal w) (x : F) :
    (w.embedding x).im = 0 := by
  rw [← embedding_of_isReal_apply hw x, Complex.ofReal_im]
/-- 分情形证明所需的a存在。 -/
private lemma genEqEval (τ : InfinitePlace F → ℂ) (hτ : ∀ w, IsReal w → (τ w).im = 0) :
    ∃ a : 𝓞 F, ∀ w : InfinitePlace F, ‖w.embedding (a : F) - τ w‖ ≤ finrankExp F := by
  obtain ⟨u, hu, aevalAux_80⟩ := hnormUnits F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos)
    (by simp) (((fun w => (τ w.1).re), fun w => τ w.1) : mixedSpace F)
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hu
  refine ⟨a, fun w => ?_⟩
  have h := aevalAux_80 w
  rw [mul_one] at h
  by_cases hw : IsReal w
  · rw [normAtPlace_apply_of_isReal hw] at h
    have e1 : τ w = ((τ w).re : ℂ) := Complex.ext (by simp) (by simp [hτ w hw])
    rw [e1, ← embedding_of_isReal_apply hw, ← Complex.ofReal_sub, Complex.norm_real,
      norm_sub_rev]
    simpa [mixedEmbedding_apply_isReal] using h
  · have hc := not_isReal_iff_isComplex.mp hw
    rw [normAtPlace_apply_of_isComplex hc] at h
    rw [norm_sub_rev]
    simpa [mixedEmbedding_apply_isComplex] using h
/-- 按条件分段定义该量。 -/
private def equivFinInfinitePlace_2 (w : InfinitePlace F) (j : ℕ) : ℤ :=
  if ((Fintype.equivFin (InfinitePlace F)) w : ℕ).testBit j then -1 else 1
/-- 由split_ifs推出乘积为一。 -/
private lemma mulEqOne_84 (w : InfinitePlace F) (j : ℕ) :
    equivFinInfinitePlace_2 w j * equivFinInfinitePlace_2 w j = 1 := by
  unfold equivFinInfinitePlace_2; split_ifs <;> norm_num
/-- 化简后证明范数为一。 -/
private lemma normEqOne_18 (w : InfinitePlace F) (j : ℕ) : ‖((equivFinInfinitePlace_2 w j : ℤ) : ℂ)‖ = 1 := by
  unfold equivFinInfinitePlace_2; split_ifs <;> simp
/-- 由整数约束推出基数的上界。 -/
private lemma cardLtIndicatorEq : Fintype.card (InfinitePlace F) < 2 ^ indicator2 F := by
  have h1 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
    rw [← sum_mult_eq]
    calc Fintype.card (InfinitePlace F) = ∑ _w : InfinitePlace F, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun w _ => mult_pos
  have h2 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  calc _ ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := h1.trans h2
    _ < 2 ^ indicator2 F := Nat.pow_lt_pow_right (by norm_num) (by unfold indicator2; omega)
/-- 用反证法证明所需的i存在。 -/
private lemma existsIndicatorEq {w v : InfinitePlace F} (h : w ≠ v) :
    ∃ i : Fin (indicator2 F), equivFinInfinitePlace_2 w i ≠ equivFinInfinitePlace_2 v i := by
  by_contra hNeA
  simp only [not_exists, not_not] at hNeA
  apply h
  apply (Fintype.equivFin (InfinitePlace F)).injective
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < indicator2 F
  · have := hNeA ⟨i, hi⟩
    simp only [equivFinInfinitePlace_2] at this
    rcases Bool.eq_false_or_eq_true (((Fintype.equivFin (InfinitePlace F)) w : ℕ).testBit i)
      with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (((Fintype.equivFin (InfinitePlace F)) v : ℕ).testBit i)
      with h2 | h2 <;> simp_all
  · have h2 : 2 ^ indicator2 F ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le
        (((Fintype.equivFin _) w).2.trans cardLtIndicatorEq) h2),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le
        (((Fintype.equivFin _) v).2.trans cardLtIndicatorEq) h2)]
/-- 由线性关系推出幂的上界。 -/
private lemma sizeBound_8 {t : ℝ} (n : ℕ) (ht : 0 ≤ t) (hnt : n * t ≤ 1) :
    (1 + t) ^ n ≤ 1 + 2 * n * t := by
  have h1 : (1 + t) ^ n ≤ Real.exp (n * t) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) n
  have h0 : (0 : ℝ) ≤ n * t := by positivity
  have h2 := Real.abs_exp_sub_one_le (x := n * t) (by rw [abs_of_nonneg h0]; exact hnt)
  rw [abs_of_nonneg h0] at h2
  linarith [le_abs_self (Real.exp (n * t) - 1)]
/-- 用归纳法证明乘积的上界。 -/
private lemma prodLeCard6 {n : ℕ} (z c : Fin n → ℂ) {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ j, ‖c j‖ ≤ 1) (hz : ∀ j, ‖z j - c j‖ ≤ a) :
    ‖∏ j, z j - ∏ j, c j‖ ≤ (1 + a) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h1 := ih (fun j => z j.succ) (fun j => c j.succ) (fun j => hc _) (fun j => hz _)
    have hc1 : ‖∏ j : Fin n, c j.succ‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hc _)
    have h2 : ‖∏ j : Fin n, z j.succ‖ ≤ (1 + a) ^ n := by
      have := norm_sub_norm_le (∏ j : Fin n, z j.succ) (∏ j : Fin n, c j.succ)
      linarith
    have e : z 0 * ∏ j : Fin n, z j.succ - c 0 * ∏ j : Fin n, c j.succ =
        (z 0 - c 0) * ∏ j : Fin n, z j.succ +
          c 0 * (∏ j : Fin n, z j.succ - ∏ j : Fin n, c j.succ) := by ring
    rw [e]
    calc _ ≤ ‖z 0 - c 0‖ * ‖∏ j : Fin n, z j.succ‖ +
          ‖c 0‖ * ‖∏ j : Fin n, z j.succ - ∏ j : Fin n, c j.succ‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ a * (1 + a) ^ n + 1 * ((1 + a) ^ n - 1) :=
          (add_le_add) (mul_le_mul (hz 0) h2 (norm_nonneg _) ha)
            (mul_le_mul (hc 0) h1 (norm_nonneg _) zero_le_one)
      _ = (1 + a) ^ (n + 1) - 1 := by ring
/-- 整理多项式得乘积恒等式。 -/
private lemma valueEqProd_2 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (a b : Fin r → ℤ) :
    valueAux s (fun J => (∏ j ∈ J, a j) * ∏ j ∈ Jᶜ, b j) = ∏ j, ((a j : R) * s j + b j) := by
  unfold valueAux phaseAux
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [Finset.empty_subset, ↓reduceIte, Finset.sdiff_empty, Finset.compl_eq_univ_sdiff]
  push_cast
  rw [Finset.prod_mul_distrib]
  ring
open Classical in
/-- 按条件分段定义arithAllDegreesForm_44。 -/
private def arithAllDegreesForm_44 (k : Σ w : InfinitePlace F, Fin (mult w)) (v : InfinitePlace F) : ℂ :=
  if v = k.1 then (if (k.2 : ℕ) = 0 then 1 else Complex.I) else 0
/-- 分情形证明和式的上界。 -/
private lemma infinitePlaceLeTrace (b : (Σ w : InfinitePlace F, Fin (mult w)) → F) {G : ℝ} (hG : 0 < G)
    (hErrBd : ∀ v : InfinitePlace F,
      ∑ k, ‖v.embedding (b k) - G * arithAllDegreesForm_44 k v‖ ≤ 3 / 4 * G) (x : F) :
    G / 4 * ∑ w : InfinitePlace F, (mult w : ℝ) * w x ≤
      ∑ k, |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| := by
  set S := ∑ w : InfinitePlace F, (mult w : ℝ) * w x with hSdef
  set M : (Σ w : InfinitePlace F, Fin (mult w)) → ℝ :=
    fun k => (mult k.1 : ℝ) * (k.1.embedding x * arithAllDegreesForm_44 k k.1).re with hMdefA
  set R : (Σ w : InfinitePlace F, Fin (mult w)) → ℝ := fun k => ∑ v, (mult v : ℝ) *
    (v.embedding x * (v.embedding (b k) - G * arithAllDegreesForm_44 k v)).re with hSubmCondEqMaxSubm
  have htrAux : ∀ k, ((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ) = G * M k + R k := by
    intro k
    rw [traceEqInfinitePlace]
    have hGLeMul : G * M k = ∑ v, (mult v : ℝ) * (v.embedding x * (G * arithAllDegreesForm_44 k v)).re := by
      rw [Finset.sum_eq_single k.1]
      · simp only [hMdefA]
        rw [mul_left_comm _ (G : ℂ), Complex.re_ofReal_mul]; ring
      · intro v _ hvAux; simp [arithAllDegreesForm_44, hvAux]
      · simp
    rw [hGLeMul, hSubmCondEqMaxSubm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, show v.embedding x * v.embedding (b k) = v.embedding x * (G * arithAllDegreesForm_44 k v) +
      v.embedding x * (v.embedding (b k) - G * arithAllDegreesForm_44 k v) by ring, Complex.add_re]
    ring
  have hmainA : S ≤ ∑ k, |M k| := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun w _ => ?_
    have hM : ∀ t : Fin (mult w), |M ⟨w, t⟩| = (fun n : ℕ => |(mult w : ℝ) *
        (w.embedding x * (if n = 0 then 1 else Complex.I)).re|) t := fun t => by
      simp only [hMdefA, arithAllDegreesForm_44, ite_true]
    rw [Finset.sum_congr rfl fun t _ => hM t, Fin.sum_univ_eq_sum_range (fun n : ℕ =>
        |(mult w : ℝ) * (w.embedding x * (if n = 0 then 1 else Complex.I)).re|) (mult w),
      ← norm_embedding_eq]
    by_cases hw : IsReal w
    · have hm : mult w = 1 := mult_isReal ⟨w, hw⟩
      rw [hm]
      simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, mul_one, Nat.cast_one,
        one_mul]
      exact le_of_eq (Complex.abs_re_eq_norm.2 (embeddingEqZero_2 hw x)).symm
    · have hm : mult w = 2 := mult_isComplex ⟨w, not_isReal_iff_isComplex.mp hw⟩
      rw [hm]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ↓reduceIte, mul_one,
        one_ne_zero, zero_add, Complex.mul_I_re, Nat.cast_ofNat, abs_mul, abs_neg]
      have := Complex.norm_le_abs_re_add_abs_im (w.embedding x)
      norm_num
      linarith
  have hR : ∀ k, |R k| ≤ ∑ v, (mult v : ℝ) * (v x * ‖v.embedding (b k) - G * arithAllDegreesForm_44 k v‖) := by
    intro k
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul, Nat.abs_cast, ← norm_embedding_eq v x, ← norm_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)
  have hErrLePow : ∑ k, |R k| ≤ 3 / 4 * G * S := by
    refine (Finset.sum_le_sum fun k _ => hR k).trans ?_
    rw [Finset.sum_comm, hSdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    simp_rw [← mul_assoc, ← Finset.mul_sum]
    have h0 : (0 : ℝ) ≤ (mult v : ℝ) * v x := by positivity
    calc (mult v : ℝ) * v x * ∑ k, ‖v.embedding (b k) - G * arithAllDegreesForm_44 k v‖
        ≤ (mult v : ℝ) * v x * (3 / 4 * G) := mul_le_mul_of_nonneg_left (hErrBd v) h0
      _ = 3 / 4 * G * (mult v : ℝ) * v x := by ring
  have hk : ∀ k, G * |M k| - |R k| ≤ |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| := by
    intro k
    rw [htrAux, ← abs_of_pos hG, ← abs_mul, abs_of_pos hG]
    have := abs_sub (G * M k + R k) (R k)
    rw [add_sub_cancel_right] at this
    linarith
  calc G / 4 * S = G * S - 3 / 4 * G * S := by ring
    _ ≤ G * ∑ k, |M k| - ∑ k, |R k| := by
        have := mul_le_mul_of_nonneg_left hmainA hG.le
        linarith
    _ = ∑ k, (G * |M k| - |R k|) := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun k _ => hk k
/-- 逐步推得共轭绝对值的上界。 -/
private lemma houseLeInfinitePlace (x : F) : house x ≤ ∑ w : InfinitePlace F, (mult w : ℝ) * w x :=
  houseLeB x (Finset.sum_nonneg fun w _ => by positivity) fun w =>
    calc w x ≤ (mult w : ℝ) * w x := le_mul_of_one_le_left (apply_nonneg w x) one_le_mult
      _ ≤ _ := Finset.single_le_sum (f := fun w => (mult w : ℝ) * w x)
          (fun w _ => by positivity) (Finset.mem_univ w)
/-- 用反证法证明HouseFinrankCond_2。 -/
private lemma finrankToFunGt (b : (Σ w : InfinitePlace F, Fin (mult w)) → 𝓞 F) {G : ℝ}
    (hG : 0 < G) (logMax_18 : ∀ k, house ((b k : 𝓞 F) : F) ≤ 2 * G)
    (hErrBd : ∀ v : InfinitePlace F,
      ∑ k, ‖v.embedding (b k : F) - G * arithAllDegreesForm_44 k v‖ ≤ 3 / 4 * G)
    (κ : Fin (finrank ℚ F) ≃ (Σ w : InfinitePlace F, Fin (mult w))) :
    HouseFinrankCond_2 (fun i => b (κ i)) G := by
  refine ⟨fun i => logMax_18 _, ?_⟩
  have hlowAux := infinitePlaceLeTrace (fun k => (b k : F)) hG hErrBd
  let Φ : F →ₗ[ℚ] (Fin (finrank ℚ F) → ℚ) :=
    { toFun := fun x i => Algebra.trace ℚ F (x * b (κ i))
      map_add' := fun x y => by ext i; simp [add_mul]
      map_smul' := fun c x => by ext i; simp }
  have hsum : ∀ x : F, ∑ k, |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| =
      ∑ i, |((Φ x i : ℚ) : ℝ)| := fun x =>
    (Fintype.sum_equiv κ _ _ fun i => rfl).symm
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 := hlowAux x
    rw [hsum, hx] at h0
    simp only [Pi.zero_apply, Rat.cast_zero, abs_zero, Finset.sum_const_zero] at h0
    have hS : ∑ w : InfinitePlace F, (mult w : ℝ) * w x ≤ 0 := by
      by_contra hneg
      have : 0 < G / 4 * ∑ w : InfinitePlace F, (mult w : ℝ) * w x := by
        have := not_le.1 hneg; positivity
      linarith
    obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    have hw : InfinitePlace.mk φ x ≤ 0 :=
      (le_mul_of_one_le_left (apply_nonneg _ x) one_le_mult).trans
        ((Finset.single_le_sum (f := fun w => (mult w : ℝ) * w x) (fun w _ => by positivity)
          (Finset.mem_univ (InfinitePlace.mk φ))).trans hS)
    rw [InfinitePlace.apply] at hw
    exact (map_eq_zero φ).1 (norm_le_zero_iff.1 hw)
  have hdim : finrank ℚ F = finrank ℚ (Fin (finrank ℚ F) → ℚ) := by simp
  let e := LinearMap.linearEquivOfInjective Φ hinj hdim
  have he : ∀ y, Φ (e.symm y) = y := fun y => e.apply_symm_apply y
  refine ⟨fun i => e.symm (Pi.single i 1), fun i j => ?_, fun i => ?_⟩
  · have := congr_fun (he (Pi.single i 1)) j
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this, Pi.single_apply]
    simp [eq_comm]
  · have h := hlowAux (e.symm (Pi.single i 1))
    rw [hsum, he] at h
    have h1 : ∑ j, |(((Pi.single i (1 : ℚ) : Fin (finrank ℚ F) → ℚ) j : ℚ) : ℝ)| = 1 := by
      simp only [Pi.single_apply, apply_ite (fun q : ℚ => |(q : ℝ)|), Rat.cast_one, abs_one,
        Rat.cast_zero, abs_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1] at h
    calc house (e.symm (Pi.single i 1)) * G ≤
        (∑ w : InfinitePlace F, (mult w : ℝ) * w (e.symm (Pi.single i 1))) * G :=
          mul_le_mul_of_nonneg_right (houseLeInfinitePlace _) hG.le
      _ ≤ 4 := by nlinarith
/-- 由split_ifs推出乘积恒等式。 -/
private lemma mulEq_525 {w v : InfinitePlace F} {j : ℕ}
    (h : equivFinInfinitePlace_2 w j ≠ equivFinInfinitePlace_2 v j) : equivFinInfinitePlace_2 w j * equivFinInfinitePlace_2 v j = -1 := by
  unfold equivFinInfinitePlace_2 at *; split_ifs at * <;> simp_all
/-- 由split_ifs推出范数至多为一。 -/
private lemma normLeOneAux_17 (w v : InfinitePlace F) (j : ℕ) :
    ‖(((equivFinInfinitePlace_2 w j * equivFinInfinitePlace_2 v j : ℤ) : ℂ) + 1) / 2‖ ≤ 1 := by
  unfold equivFinInfinitePlace_2; split_ifs <;> norm_num
/-- 按条件分段定义indicatorEq_17。 -/
private def indicatorEq_17 (k : Σ w : InfinitePlace F, Fin (mult w)) : Fin (indicator2 F + 1) → ℤ :=
  Fin.lastCases (if (k.2 : ℕ) = 0 then 0 else 1) (fun j => equivFinInfinitePlace_2 k.1 j)
/-- 按条件分段定义indicatorEq_15。 -/
private def indicatorEq_15 (g : ℕ) (k : Σ w : InfinitePlace F, Fin (mult w)) :
    Fin (indicator2 F + 1) → ℤ :=
  Fin.lastCases (if (k.2 : ℕ) = 0 then (g : ℤ) else 0) (fun _ => (g : ℤ))
/-- 以乘积定义indicatorEq_24。 -/
private def indicatorEq_24 (g : ℕ) (k : Σ w : InfinitePlace F, Fin (mult w)) :
    Finset (Fin (indicator2 F + 1)) → ℤ :=
  fun J => (∏ j ∈ J, indicatorEq_17 k j) * ∏ j ∈ Jᶜ, indicatorEq_15 g k j
open Classical in
/-- 按条件分段定义lastCasesMotive_2。 -/
private def lastCasesMotive_2 (g : ℕ) (j : Fin (indicator2 F + 1)) (v : InfinitePlace F) : ℂ :=
  Fin.lastCases (motive := fun _ => ℂ) (if IsReal v then (g : ℂ) else g * Complex.I)
    (fun i => (equivFinInfinitePlace_2 v i : ℂ) * g) j
/-- 用归纳法证明范数恒等式。 -/
private lemma normEqG (g : ℕ) (j : Fin (indicator2 F + 1)) (v : InfinitePlace F) :
    ‖lastCasesMotive_2 g j v‖ = g := by
  induction j using Fin.lastCases with
  | last => simp only [lastCasesMotive_2, Fin.lastCases_last]; split_ifs <;> simp
  | cast i =>
    have : |((equivFinInfinitePlace_2 v i : ℤ) : ℝ)| = 1 := by unfold equivFinInfinitePlace_2; split_ifs <;> simp
    simp [lastCasesMotive_2, this]
/-- 改写后证明乘积恒等式。 -/
private lemma valueEqProd {r : ℕ} (s : Fin r → 𝓞 F) (a b : Fin r → ℤ) (φ : F →+* ℂ) :
    φ ((valueAux s (fun J => (∏ j ∈ J, a j) * ∏ j ∈ Jᶜ, b j) : 𝓞 F) : F) =
      ∏ j, ((a j : ℂ) * φ (s j) + b j) := by
  rw [valueEqProd_2]; simp [map_prod]
/-- 用归纳法证明范数的上界。 -/
private lemma valuationEq_55 {g : ℕ} (hg : 0 < g) (s : Fin (indicator2 F + 1) → 𝓞 F)
    (hs : ∀ j v, ‖v.embedding (s j : F) - lastCasesMotive_2 g j v‖ ≤ finrankExp F)
    (k : Σ w : InfinitePlace F, Fin (mult w)) (v : InfinitePlace F) :
    ‖v.embedding ((valueAux s (indicatorEq_24 g k) : 𝓞 F) : F) -
        (((2 * g) ^ indicator2 F * g : ℝ) : ℂ) * arithAllDegreesForm_44 k v‖ ≤
      ((2 * g) ^ indicator2 F * g : ℝ) * ((1 + finrankExp F / g) ^ (indicator2 F + 1) - 1) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hgcCore : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hμ : 0 ≤ finrankExp F := (norm_nonneg _).trans (hs 0 v)
  let sc : Fin (indicator2 F + 1) → ℂ := Fin.lastCases (motive := fun _ => ℂ) (g : ℂ)
    (fun _ => 2 * (g : ℂ))
  have hscAux : ∀ j, sc j ≠ 0 := by
    intro j; induction j using Fin.lastCases with
    | last => simpa [sc] using hgcCore
    | cast i => simpa [sc] using hgcCore
  let Z : Fin (indicator2 F + 1) → ℂ := fun j =>
    ((indicatorEq_17 k j : ℂ) * v.embedding (s j) + indicatorEq_15 g k j) / sc j
  let C : Fin (indicator2 F + 1) → ℂ := Fin.lastCases (motive := fun _ => ℂ)
    (if (k.2 : ℕ) = 0 then 1 else lastCasesMotive_2 g (Fin.last _) v / g)
    (fun i => (((equivFinInfinitePlace_2 k.1 i * equivFinInfinitePlace_2 v i : ℤ) : ℂ) + 1) / 2)
  have hembAux : v.embedding ((valueAux s (indicatorEq_24 g k) : 𝓞 F) : F) =
      (((2 * g) ^ indicator2 F * g : ℝ) : ℂ) * ∏ j, Z j := by
    unfold indicatorEq_24
    rw [valueEqProd]
    have h1 : ∀ j, (indicatorEq_17 k j : ℂ) * v.embedding (s j) + indicatorEq_15 g k j = sc j * Z j :=
      fun j => (mul_div_cancel₀ _ (hscAux j)).symm
    rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib, Fin.prod_univ_castSucc]
    simp [sc]
  have hT : arithAllDegreesForm_44 k v = ∏ j, C j := by
    by_cases hvAux : v = k.1
    · rw [arithAllDegreesForm_44, Fin.prod_univ_castSucc]
      simp only [hvAux, ↓reduceIte]
      have h1 : ∀ i : Fin (indicator2 F), C i.castSucc = 1 := by
        intro i
        simp only [C, Fin.lastCases_castSucc, hvAux, mulEqOne_84]
        norm_num
      simp only [h1, Finset.prod_const_one, one_mul, C, Fin.lastCases_last]
      split_ifs with ht
      · rfl
      · have hnr : ¬ IsReal v := by
          intro hr
          have hm : mult k.1 = 1 := mult_isReal ⟨k.1, hvAux ▸ hr⟩
          have := k.2.2
          omega
        simp only [lastCasesMotive_2, Fin.lastCases_last, hnr, ↓reduceIte]
        field_simp
    · obtain ⟨i, hi⟩ := existsIndicatorEq (Ne.symm hvAux)
      rw [arithAllDegreesForm_44]
      simp only [hvAux, ↓reduceIte]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i.castSucc)
      have h' : ((equivFinInfinitePlace_2 k.1 i : ℂ) * equivFinInfinitePlace_2 v i) = -1 := by
        exact_mod_cast mulEq_525 hi
      simp only [C, Fin.lastCases_castSucc, Int.cast_mul, h']
      ring
  have hC : ∀ j, ‖C j‖ ≤ 1 := by
    intro j; induction j using Fin.lastCases with
    | last =>
      simp only [C, Fin.lastCases_last]
      split_ifs with ht
      · simp
      · rw [norm_div, normEqG, Complex.norm_natCast, div_self hg'.ne']
    | cast i =>
      simp only [C, Fin.lastCases_castSucc]
      exact normLeOneAux_17 _ _ _
  have hZImpl : ∀ j, ‖Z j - C j‖ ≤ finrankExp F / g := by
    intro j; induction j using Fin.lastCases with
    | last =>
      have h := hs (Fin.last _) v
      simp only [Z, C, sc, indicatorEq_17, indicatorEq_15, Fin.lastCases_last]
      split_ifs with ht
      · simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_natCast, div_self hgcCore, sub_self,
          norm_zero]
        positivity
      · simp only [Int.cast_one, one_mul, Int.cast_zero, add_zero]
        rw [← sub_div, norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right h hg'.le
    | cast i =>
      have h := hs i.castSucc v
      simp only [lastCasesMotive_2, Fin.lastCases_castSucc] at h
      simp only [Z, C, sc, indicatorEq_17, indicatorEq_15, Fin.lastCases_castSucc]
      have e : ((equivFinInfinitePlace_2 k.1 i : ℂ) * v.embedding (s i.castSucc) + ((g : ℤ) : ℂ)) / (2 * g) -
          (((equivFinInfinitePlace_2 k.1 i * equivFinInfinitePlace_2 v i : ℤ) : ℂ) + 1) / 2 = (equivFinInfinitePlace_2 k.1 i : ℂ) *
            (v.embedding (s i.castSucc) - (equivFinInfinitePlace_2 v i : ℂ) * g) / (2 * g) := by
        field_simp; push_cast; ring
      rw [e, norm_div, norm_mul, normEqOne_18, one_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_ofNat]
      calc _ ≤ finrankExp F / (2 * g) := div_le_div_of_nonneg_right h (by positivity)
        _ ≤ finrankExp F / g := div_le_div_of_nonneg_left hμ hg' (by linarith)
  rw [hembAux, hT, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (prodLeCard6 Z C (by positivity) hC hZImpl)
    (by positivity)
/-- 用归纳法证明indicatorEq_17至多为一。 -/
private lemma indicatorEqLastCases (k : Σ w : InfinitePlace F, Fin (mult w)) (j : Fin (indicator2 F + 1)) :
    |(indicatorEq_17 k j : ℝ)| ≤ 1 := by
  induction j using Fin.lastCases with
  | last => simp only [indicatorEq_17, Fin.lastCases_last]; split_ifs <;> simp
  | cast i => simp only [indicatorEq_17, Fin.lastCases_castSucc]; unfold equivFinInfinitePlace_2; split_ifs <;> simp
/-- 用归纳法证明indicatorEq_15的上界。 -/
private lemma indicatorEqLeG (g : ℕ) (k : Σ w : InfinitePlace F, Fin (mult w))
    (j : Fin (indicator2 F + 1)) : |(indicatorEq_15 g k j : ℝ)| ≤ g := by
  induction j using Fin.lastCases with
  | last => simp only [indicatorEq_15, Fin.lastCases_last]; split_ifs <;> simp
  | cast i => simp [indicatorEq_15]
/-- 用归纳法证明该结论。 -/
theorem finrankFinrankPos_11 : NumberFieldIndicatorEq_2 := by
  intro F _ _ g hg
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (2 : ℝ) ≤ indicator2 F := by
    have : 2 ≤ indicator2 F := by unfold indicator2; omega
    exact_mod_cast this
  have hμ : 0 < finrankExp F := by unfold finrankExp; positivity
  have hg0 : (0 : ℝ) < g := lt_of_lt_of_le (by positivity) hg
  have hCoeffLeN : 0 < g := by exact_mod_cast hg0
  have hDd : 2 ≤ (indicator2 F : ℝ) * finrank ℚ F := by nlinarith
  have hμg : 16 * finrankExp F ≤ g := by nlinarith [mul_le_mul_of_nonneg_right hDd hμ.le]
  set t := finrankExp F / g with ht
  have ht0Aux : 0 ≤ t := by positivity
  have eqnCutSubIff : 8 * indicator2 F * finrank ℚ F * t ≤ 1 := by
    have : 8 * (indicator2 F : ℝ) * finrank ℚ F * t =
        8 * indicator2 F * finrank ℚ F * finrankExp F / g := by
      rw [ht]; ring
    rw [this, div_le_one hg0]
    exact hg
  have hpowA : (1 + t) ^ (indicator2 F + 1) - 1 ≤ 3 / (8 * finrank ℚ F) := by
    have hdt : 0 ≤ (finrank ℚ F : ℝ) * t := by positivity
    have h1 := sizeBound_8 (indicator2 F + 1) ht0Aux (by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hD) hdt, mul_nonneg (sub_nonneg.2 hd) ht0Aux])
    push_cast at h1
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hD) hdt]
  have hex : ∀ j, ∃ a : 𝓞 F, ∀ v : InfinitePlace F,
      ‖v.embedding (a : F) - lastCasesMotive_2 g j v‖ ≤ finrankExp F := by
    intro j
    apply genEqEval
    intro w hw
    induction j using Fin.lastCases with
    | last => simp [lastCasesMotive_2, hw]
    | cast i => simp [lastCasesMotive_2]
  choose s hs using hex
  have hcard : Fintype.card (Σ w : InfinitePlace F, Fin (mult w)) = finrank ℚ F := by
    simp [Fintype.card_sigma, sum_mult_eq]
  let κ := (Fintype.equivFinOfCardEq hcard).symm
  have valuationAlgebraMap_5 := valuationEq_55 hCoeffLeN s hs
  set G : ℝ := (2 * g) ^ indicator2 F * g with hG
  have hG0Aux : 0 < G := by positivity
  have hX : G * ((1 + t) ^ (indicator2 F + 1) - 1) ≤ 3 / 8 * G / finrank ℚ F := by
    rw [mul_comm, div_eq_mul_inv]
    calc ((1 + t) ^ (indicator2 F + 1) - 1) * G ≤ 3 / (8 * finrank ℚ F) * G :=
          mul_le_mul_of_nonneg_right hpowA hG0Aux.le
      _ = 3 / 8 * G * (finrank ℚ F : ℝ)⁻¹ := by field_simp
  have hX1 : G * ((1 + t) ^ (indicator2 F + 1) - 1) ≤ G := by
    refine hX.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨s, fun i => indicatorEq_24 g (κ i), fun i => ⟨?_, fun w => ?_⟩, ?_, fun i J => ?_⟩
  · refine houseLeB _ (by positivity) fun w => ?_
    rw [← norm_embedding_eq]
    have h1 := norm_sub_norm_le (w.embedding (s i : F)) (lastCasesMotive_2 g i w)
    rw [normEqG] at h1
    linarith [hs i w]
  · rw [← norm_embedding_eq]
    have h1 := norm_sub_norm_le (lastCasesMotive_2 g i w) (w.embedding (s i : F))
    rw [norm_sub_rev, normEqG] at h1
    linarith [hs i w]
  · apply finrankToFunGt (fun k => valueAux s (indicatorEq_24 g k)) hG0Aux _ _ κ
    · intro k
      refine houseLeB _ (by positivity) fun v => ?_
      rw [← norm_embedding_eq]
      have h1 := valuationAlgebraMap_5 k v
      have h2 : ‖arithAllDegreesForm_44 k v‖ ≤ 1 := by unfold arithAllDegreesForm_44; split_ifs <;> simp
      have h3 := norm_sub_norm_le (v.embedding ((valueAux s (indicatorEq_24 g k) : 𝓞 F) : F))
        ((G : ℂ) * arithAllDegreesForm_44 k v)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hG0Aux.le] at h3
      nlinarith
    · intro v
      calc ∑ k, ‖v.embedding ((valueAux s (indicatorEq_24 g k) : 𝓞 F) : F) - (G : ℂ) * arithAllDegreesForm_44 k v‖
          ≤ ∑ _k : (Σ w : InfinitePlace F, Fin (mult w)), G * ((1 + t) ^ (indicator2 F + 1) - 1) :=
            Finset.sum_le_sum fun k _ => valuationAlgebraMap_5 k v
        _ = finrank ℚ F * (G * ((1 + t) ^ (indicator2 F + 1) - 1)) := by
            rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        _ ≤ finrank ℚ F * (3 / 8 * G / finrank ℚ F) :=
            mul_le_mul_of_nonneg_left hX (by positivity)
        _ ≤ 3 / 4 * G := by
            rw [mul_div_cancel₀ _ (by positivity)]
            linarith
  · have e1 : Real.exp (Real.log (2 * g) * J.card) = (2 * g) ^ J.card := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
    have e2 : (2 * (g : ℝ)) ^ J.card = ∏ _j ∈ J, (2 * (g : ℝ)) := (Finset.prod_const _).symm
    rw [e1]
    simp only [indicatorEq_24]
    push_cast
    rw [e2, abs_mul, Finset.abs_prod, Finset.abs_prod]
    calc (∏ j ∈ J, |(indicatorEq_17 (κ i) j : ℝ)|) * (∏ j ∈ Jᶜ, |(indicatorEq_15 g (κ i) j : ℝ)|) *
          ∏ _j ∈ J, (2 * (g : ℝ))
        = (∏ j ∈ J, (|(indicatorEq_17 (κ i) j : ℝ)| * (2 * g))) *
            ∏ j ∈ Jᶜ, |(indicatorEq_15 g (κ i) j : ℝ)| := by
          rw [Finset.prod_mul_distrib (s := J) (f := fun j => |(indicatorEq_17 (κ i) j : ℝ)|)
            (g := fun _ => 2 * (g : ℝ))]
          ring
      _ ≤ (∏ _j ∈ J, (2 * (g : ℝ))) * ∏ _j ∈ Jᶜ, (2 * (g : ℝ)) := by
          refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_)
            (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_)
            (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
          · nlinarith [indicatorEqLastCases (κ i) j]
          · linarith [indicatorEqLeG g (κ i) j]
      _ = 2 * ((2 * g) ^ indicator2 F * g) := by
          rw [Finset.prod_mul_prod_compl, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring
end Arithmetic.AllDegreesForm
end
end

/- P.M87291 -/
/- 研究超积中的度量与代数运算。 -/
section
open scoped BigOperators
noncomputable section
namespace APF.PPM.WittGeo.EvalQ
open FMS SMS Matrix
variable {K : Type} [Field K] {ι : Type} [Fintype ι]
/-- 汇集left_inv、wMembership_3等数据。 -/
structure OrthonormalCond (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K) (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  wMembership_3 : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v
/-- 改写后证明所需的t存在。 -/
theorem existsMatrixFinrank_2 (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K) (s : Matrix (Fin (Module.finrank K b)) ι K), OrthonormalCond b t s := by
  classical
  let e := (Module.finBasis K b).equivFun.symm
  let T : (Fin (Module.finrank K b) → K) →ₗ[K] (ι → K) := b.subtype ∘ₗ e.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.subtype_injective.comp e.injective))
  refine ⟨LinearMap.toMatrix' T, LinearMap.toMatrix' S, ?_, fun j => ?_, fun v hvAux => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · exact (e (Pi.single j 1)).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v := ⟨e.symm ⟨v, hvAux⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS, LinearMap.id_apply]
section Action
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}
/-- 逐点验证arAct恒等式。 -/
theorem arithActionEq_27 (t : Matrix κ ι K) (v : ι → K) (w : W) : arAct W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k
  simp [arEqSum, mulVec, dotProduct, Finset.sum_smul, mul_smul]
/-- 逐点验证arAct恒等式。 -/
theorem arithActionEqSum_5 (t : Matrix κ ι K) (y : ι → W) : arAct W t y = ∑ j, fun k => t k j • y j := by
  funext k
  simp [arEqSum]
/-- 逐点验证arAct恒等式。 -/
theorem arithActionEq_85 (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (arAct W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k
  simp [arEqSum, mulVec, dotProduct]
end Action
variable {M : FMS.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K} {s : Matrix (Fin r) ι K}
/-- 逐点定义submPowerSeries。 -/
abbrev submPowerSeries (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.toSMS.W) :=
  Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toSMS.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}
/-- 由Sub.evalSm3.2推出属于U.pow。 -/
theorem subSmulMemMem {κ : Type} [Fintype κ] {U : M.Sub Unit} (v : κ → K) {w : M.toSMS.W}
    (hw : (fun _ : Unit => w) ∈ U.1) : (fun i => v i • w) ∈ (U.pow κ).1 :=
  Sub.evalSm3.2 fun i => U.1.smul_mem (v i) hw
/-- 改写后证明U.pow恒等式。 -/
theorem OrthonormalCond.leAntisymmSubmEq (h : OrthonormalCond b t s) (U : M.Sub Unit) : ((U.pow (Fin r)).map t).1 = submPowerSeries b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [arithActionEqSum_5]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, h.wMembership_3 j, y j, Sub.evalSm3.1 hy j, rfl⟩
  · rintro _ ⟨v, hvAux, w, hw, rfl⟩
    exact ⟨_, subSmulMemMem (s *ᵥ v) hw, by rw [arithActionEq_27, h.fix v hvAux]⟩
/-- 改写后证明秩恒等式。 -/
theorem OrthonormalCond.subEqMul_2 (h : OrthonormalCond b t s) (U : M.Sub Unit) : rank ((U.pow (Fin r)).map t : M.Sub ι) = r * rank U := by
  have ker : (Sub.comap t ⊥ : M.Sub (Fin r)) = ⊥ := bot_unique fun y hy => by
    have e : arAct M.toSMS.W t y = 0 := hy
    have := congrArg (arAct M.toSMS.W s) e
    rwa [arAct4, h.left_inv, arEqEval, map_zero] at this
  have := rankMapKer t (U.pow (Fin r))
  rw [ker, inf_bot_eq, FMS.rank_bot, add_zero, subEqCard2, Fintype.card_fin] at this
  exact this.symm
/-- 逐点验证属于submPowerSeries。 -/
theorem dualIff_2 {U : M.Sub Unit} {x : ι → M.toSMS.W} :
    x ∈ submPowerSeries b U ↔ x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.toSMS.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := existsMatrixFinrank_2 b
  rw [← h.leAntisymmSubmEq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.arMemLe t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    have e : (t *ᵥ fun j => l (y j)) = ∑ j, l (y j) • fun i => t i j := by
      funext i
      simp [mulVec, dotProduct, mul_comm]
    rw [arithActionEq_85, e]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.wMembership_3 j)
  · rintro ⟨hx, hl⟩
    refine ⟨arAct _ s x, Sub.arMemLe s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := arithActionEq_85 l t (arAct _ s x)
    rw [arithActionEq_85 l s, h.fix _ (hl l)] at e
    exact congrFun e i
end APF.PPM.WittGeo.EvalQ
end
end

/- P.M32817 -/
/- 研究超积中的度量与代数运算。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {K : Type} [Field K] {M : FMS.{0} K}
namespace SASupp
variable {ι : Type} (G : SASupp M ι)
/-- 改写后证明G.midFldGt恒等式。 -/
theorem univEqTop : G.midFldGt Set.univ = ⊤ := by rw [midFldGt, univEqOne2, Sub.aId4]
end SASupp
section monotoneL
variable {ι : Type} [Fintype ι]
/-- 验证所需的S存在。 -/
theorem subEqEval (b : Submodule K (ι → K)) (U : M.Sub Unit) : ∃ S : M.Sub ι,
    S.1 = Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toSMS.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w} :=
  let ⟨_, _, h⟩ := EvalQ.existsMatrixFinrank_2 b
  ⟨_, h.leAntisymmSubmEq U⟩
/-- 取single2为(subEqEval b U).choose。 -/
def single2 (b : Submodule K (ι → K)) (U : M.Sub Unit) : M.Sub ι := (subEqEval b U).choose
/-- 由subEqEval推出single2恒等式。 -/
private theorem singleEqEq_11 (b : Submodule K (ι → K)) (U : M.Sub Unit) : (single2 b U).1 = EvalQ.submPowerSeries b U :=
  (subEqEval b U).choose_spec
/-- 改写后证明single2的上界。 -/
theorem singleEqIffScalarColumnImage {b : Submodule K (ι → K)} {U : M.Sub Unit} {S : M.Sub ι} :
    single2 b U ≤ S ↔ ∀ v ∈ b, U.colImage v ≤ S := by
  rw [Sub.iffIffConst, singleEqEq_11, Submodule.span_le]
  exact ⟨fun h v hvAux x hx => h ⟨v, hvAux, Sub.scalarImIff.1 hx⟩, fun h x ⟨v, hvAux, hx⟩ => h v hvAux (Sub.scalarImIff.2 hx)⟩
/-- 逐点验证并恒等式。 -/
theorem singleEqEq_5 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : single2 (b ⊔ b') U = single2 b U ⊔ single2 b' U := by
  refine le_antisymm (singleEqIffScalarColumnImage.2 fun v hvAux x hx => ?_) (sup_le
    (singleEqIffScalarColumnImage.2 fun v hvAux => singleEqIffScalarColumnImage.1 le_rfl v (Submodule.mem_sup_left hvAux))
    (singleEqIffScalarColumnImage.2 fun v hvAux => singleEqIffScalarColumnImage.1 le_rfl v (Submodule.mem_sup_right hvAux)))
  obtain ⟨c, hc, c', hc', rfl⟩ := Submodule.mem_sup.1 hvAux
  obtain ⟨w, hw, rfl⟩ := Sub.scalarImIff.1 hx
  exact Submodule.mem_sup.2 ⟨_, singleEqIffScalarColumnImage.1 le_rfl c hc (Sub.scalarImIff.2 ⟨w, hw, rfl⟩),
    _, singleEqIffScalarColumnImage.1 le_rfl c' hc' (Sub.scalarImIff.2 ⟨w, hw, rfl⟩), funext fun i => (add_smul _ _ _).symm⟩
/-- 用外延性验证交恒等式。 -/
theorem singleEqEq_3 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : single2 (b ⊓ b') U = single2 b U ⊓ single2 b' U :=
  Sub.ext fun x => by
    simp only [Sub.subMatEq, Submodule.mem_inf, singleEqEq_11, EvalQ.dualIff_2, forall_and]
    exact and_and_left
/-- 用外延性验证秩恒等式。 -/
theorem singleEqRk (b : Submodule K (ι → K)) (U : M.Sub Unit) : rank (single2 b U) = Module.finrank K b * rank U := by
  obtain ⟨t, s, h⟩ := EvalQ.existsMatrixFinrank_2 b
  rw [← h.subEqMul_2 U]
  exact congrArg rank (Subtype.ext ((singleEqEq_11 b U).trans (h.leAntisymmSubmEq U).symm))
end monotoneL
section sa3
variable {κ : Type} [Fintype κ] {A B : M.Sub κ}
end sa3
end APF.PPM.WittGeo
end
end

/- P.M31764 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
section CoeffH
variable {B : Type} [Fintype B]
namespace BindD
variable (P : BindD)
/-- 逐点定义subringAux_55。 -/
def subringAux_55 (G : Set (B → ℝ)) : Set (srA B) := P.sr49 ∩ {ω | (fun β => (ω β).2) ∈ G}
/-- 取subringAux_124为P.sr49 ∩ {ω | P.y ω ∈ G}。 -/
def subringAux_124 (G : Set (B → ℝ)) : Set (srA B) := P.sr49 ∩ {ω | P.y ω ∈ G}
/-- 汇集ε_pos、cardDepLe等数据。 -/
structure SrLam (j : B → ℕ) (κ : ℝ) : Prop where
  ε_pos : 0 < P.ε
  cardDepLe : 100 * (Fintype.card B + 1) * P.ε ≤ 1
  variableChangeEq : P.Δ = P.ε * P.N
  facBd : 8 ≤ P.ε * P.Δ
  cartanMatrixPosDef : 0 < P.A
  hMulBound_2 : 5 * P.N ≤ P.R
  r_pos : 0 < P.r
  hMulBound_9 : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(exCastSubmat j κ).real (P.subringAux_55 G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  hMulBound_18 : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(exCastSubmat j κ).real (P.subringAux_124 G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  tail : (exCastSubmat j κ).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  hValueNonneg_16 : 0 ≤ P.s
  completionE : ∀ β, P.s ≤ (P.A + P.Δ) / (j β + 1) - 5 * P.N - 15
  small : Real.exp (-P.s ^ 2 / (4 * κ)) * (3 * P.N) ^ Fintype.card B ≤ P.ε ^ 2 * P.Δ ^ Fintype.card B
end BindD
/-- 以求和定义CoeffEvalCond。 -/
def CoeffEvalCond (τ : B → ℝ) (c N : ℝ) : Set (B → ℝ) := {x | (∀ β, 0 ≤ x β) ∧ ∑ β, x β < N ∧ ∑ β, τ β * x β ≤ c}
/-- 取coeffCond为CoeffEvalCond 0 0 N。 -/
def coeffCond (B : Type) [Fintype B] (N : ℝ) : Set (B → ℝ) := CoeffEvalCond 0 0 N
end CoeffH
section Geometry
variable {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]
variable {p} {j : B → ℕ}
namespace MatZeroLocus
variable {Ω : FMS.{0} (midCl p)} {κ : ℝ} (X : MatZeroLocus p Ω j κ)
/-- 取analyticAtA为RLat.rel (X.M P) (X.psIdl P)。 -/
def analyticAtA (P : BindD) : ℝ := RLat.rel (X.M P) (X.psIdl P)
end MatZeroLocus
/-- 汇集N、a等数据。 -/
structure LiftSubLiftInfCellData {M : FMS.{0} (midCl p)} {c : ℕ} (w : SubRead M j c) (s : ℕ) (η : ℝ) where
  N : FMS.{0} (midCl p)
  a : SAEndCell N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  hLiftBound : ∀ S, rank S ≤ rank (lift S)
  logLePow : ∀ S, rank (lift S) ≤ (1 + η) * rank S
  liftBd : ∀ d, a.G.midFldGt {d} ≤ lift (w.G.midFldGt {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s})
  liftLePow : ∀ H : Set (B → ℕ),
    lift (w.G.midFldGt H) ≤ a.G.midFldGt {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.midFldGt {d}).sub3 (idealSpan a.T ε) ≤
    lift ((w.G.midFldGt {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).sub3 (w.U ε).1)
/-- 汇集N、a等数据。 -/
structure distLeAdd {Ω : FMS.{0} (midCl p)} {κ : ℝ} (X : MatZeroLocus p Ω j κ) (P : BindD) (D : ℕ) where
  N : FMS.{0} (midCl p)
  a : SAEndCell N j
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.smMat5 P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  hLiftEq : ∀ S, lift (S ⊓ X.M P ⊔ X.smMat5 P) = lift S
  lift_top : lift ⊤ = ⊤
  hLiftBound : ∀ S, rank (S ⊓ X.M P) - rank (S ⊓ X.smMat5 P) ≤ rank (lift S)
  logLePow : ∀ S, rank (lift S) ≤ rank (S ⊓ X.M P) - rank (S ⊓ X.smMat5 P) + P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  top : ∀ d, a.G.π d ≠ 0 → ∀ β, comapA p j D d β ≤ P.R + P.Δ + 2
  liftBound_2 : ∀ d, a.G.midFldGt {d} ≤ lift (X.C.cell (P.srCl ∩ {ω | ∀ β, |P.y ω β - comapA p j D d β| ≤ 2}))
  liftLeComap : ∀ E, MeasurableSet E →
    lift (X.C.cell E) ≤ a.G.midFldGt {d | ∃ ω ∈ E ∩ P.srCl, ∀ β, |P.y ω β - comapA p j D d β| ≤ 2}
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - comapA p j D d β) →
    (a.G.midFldGt {d}).sub3 (idealSpan a.T (WCP.wittVec2 p (midCl p) z)) ≤ lift (X.Y z (eval3 T) 0 c)
end Geometry
end APF.PPM.WittGeo
end
end

/- P.M89446 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {B : Type} [Fintype B]
/-- 改写后证明MeasurableSet。 -/
theorem measurableSetAux_3 (τ : B → ℝ) (c N : ℝ) : MeasurableSet (CoeffEvalCond τ c N) := by
  have h₁ : MeasurableSet {x : B → ℝ | ∀ β, 0 ≤ x β} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun β => measurableSet_le measurable_const (measurable_pi_apply β)
  have h₂ : MeasurableSet {x : B → ℝ | ∑ β, x β < N} := measurableSet_lt (by fun_prop) measurable_const
  have h₃ : MeasurableSet {x : B → ℝ | ∑ β, τ β * x β ≤ c} := measurableSet_le (by fun_prop) measurable_const
  exact h₁.inter (h₂.inter h₃)
/-- 由hx推出该量非负。 -/
theorem singleLeSumMemUnivMem (τ : B → ℝ) (c N : ℝ) : ∀ x ∈ CoeffEvalCond τ c N, ∀ β, 0 ≤ x β ∧ x β ≤ N := fun _ hx β =>
  ⟨hx.1 β, (Finset.single_le_sum (fun β _ => hx.1 β) (Finset.mem_univ β)).trans hx.2.1.le⟩
/-- 由CoeffEvalCond推出volume不等。 -/
theorem volumeNeTop (τ : B → ℝ) (c N : ℝ) : volume (CoeffEvalCond τ c N) ≠ ⊤ := by
  have h : CoeffEvalCond τ c N ⊆ Set.Icc 0 fun _ => N := fun x hx =>
    ⟨fun β => (singleLeSumMemUnivMem τ c N x hx β).1, fun β => (singleLeSumMemUnivMem τ c N x hx β).2⟩
  exact ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono h)
/-- 由hx推出volume.real的上界。 -/
theorem volumeBound {τ : B → ℝ} {c c' N N' : ℝ} (hc : c ≤ c') (hN : N ≤ N') :
    volume.real (CoeffEvalCond τ c N) ≤ volume.real (CoeffEvalCond τ c' N') :=
  measureReal_mono (fun _ hx => ⟨hx.1, hx.2.1.trans_le hN, hx.2.2.trans hc⟩) (volumeNeTop τ c' N')
/-- 清分母后证明基数的上界。 -/
theorem cardLeVolume {N : ℝ} (hN : 0 < N) : (N / Fintype.card B) ^ Fintype.card B ≤ volume.real (coeffCond B N) := by
  have prodMulDistribHprod : volume.real (Set.univ.pi fun _ : B => Set.Ico (0 : ℝ) (N / Fintype.card B)) =
      (N / Fintype.card B) ^ Fintype.card B := by
    rw [measureReal_def, Real.volume_pi_Ico_toReal (a := fun _ => 0) fun _ => by positivity]
    simp only [sub_zero, Finset.prod_const, Finset.card_univ]
  rw [← prodMulDistribHprod]
  refine measureReal_mono (fun x hx => ⟨fun β => (hx β trivial).1, ?_, by simp⟩) (volumeNeTop _ _ _)
  rcases isEmpty_or_nonempty B with hB | hB
  · simpa using hN
  · have hb : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc ∑ β, x β < ∑ _β : B, N / Fintype.card B :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun β _ => (hx β trivial).2
      _ = N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
/-- 化简后证明系数为正。 -/
theorem volumePos {N : ℝ} (hN : 0 < N) : 0 < volume.real (coeffCond B N) := by
  refine lt_of_lt_of_le ?_ (cardLeVolume hN)
  rcases Nat.eq_zero_or_pos (Fintype.card B) with h | h
  · simp [h]
  · positivity
/-- 分情形证明volume.real的上界。 -/
private theorem volumeBound_5 {τ : B → ℝ} {c c' N N' t : ℝ} (β : B) (ht : 0 ≤ t) (hN₀ : 0 ≤ N')
    (hc : c' ≤ c + τ β * t) (hN : N' ≤ N + t) :
    volume.real (CoeffEvalCond τ c' N') ≤ volume.real (CoeffEvalCond τ c N) + t * N' ^ (Fintype.card B - 1) := by
  classical
  let e : B → ℝ := Pi.single β (-t)
  let signE : Set (B → ℝ) := (fun x => x + e) ⁻¹' CoeffEvalCond τ c N
  let thin : Set (B → ℝ) := Set.Icc 0 (Function.update (fun _ => N') β t)
  have hfarAux : volume signE = volume (CoeffEvalCond τ c N) := measure_preimage_add_right _ _ _
  have consValFinOne : volume.real thin = t * N' ^ (Fintype.card B - 1) := by
    have hle : (0 : B → ℝ) ≤ Function.update (fun _ => N') β t := le_update_iff.mpr ⟨ht, fun _ _ => hN₀⟩
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
    simp [Finset.prod_update_of_mem (Finset.mem_univ β), Finset.card_sdiff]
  have hsub : CoeffEvalCond τ c' N' ⊆ signE ∪ thin := by
    intro x hx
    rcases le_total (x β) t with h | h
    · exact Or.inr ⟨hx.1, le_update_iff.mpr ⟨h, fun γ _ => (singleLeSumMemUnivMem τ c' N' x hx γ).2⟩⟩
    · refine Or.inl ⟨fun γ => ?_, ?_, ?_⟩
      · by_cases hγ : γ = β
        · subst hγ
          simpa [e] using h
        · simpa [e, hγ] using hx.1 γ
      · have h₁ : ∑ γ, (x + e) γ = ∑ γ, x γ - t := by
          simp [e, Finset.sum_add_distrib, sub_eq_add_neg]
        have := hx.2.1
        rw [h₁]
        linarith
      · have h₁ : ∑ γ, τ γ * (x + e) γ = ∑ γ, τ γ * x γ - τ β * t := by
          simp [e, mul_add, Finset.sum_add_distrib, sub_eq_add_neg, Pi.single_apply]
        have := hx.2.2
        rw [h₁]
        linarith
  have hfin : volume (signE ∪ thin) ≠ ⊤ :=
    measure_union_ne_top (hfarAux ▸ volumeNeTop τ c N) isCompact_Icc.measure_ne_top
  calc volume.real (CoeffEvalCond τ c' N') ≤ volume.real (signE ∪ thin) := measureReal_mono hsub hfin
    _ ≤ volume.real signE + volume.real thin := measureReal_union_le _ _
    _ = _ := by rw [consValFinOne, measureReal_def, hfarAux, measureReal_def]
/-- 清分母后证明基数的上界。 -/
private theorem cardBound_179 [Nonempty B] {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (hsN : s ≤ N) :
    2 * s * (N + s) ^ (Fintype.card B - 1) ≤
      (2 * Fintype.card B) ^ Fintype.card B * (s / N) * volume.real (coeffCond B N) := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card B = b + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  have hvAux := cardLeVolume (B := B) hN
  have hb₀ : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc 2 * s * (N + s) ^ (Fintype.card B - 1) ≤ 2 * s * (2 * N) ^ (Fintype.card B - 1) := by
        gcongr
        linarith
    _ = s / N * (2 * N) ^ Fintype.card B := by
        rw [hb, Nat.add_sub_cancel, pow_succ]
        field_simp
    _ = (2 * Fintype.card B) ^ Fintype.card B * (s / N) * (N / Fintype.card B) ^ Fintype.card B := by
        rw [mul_right_comm, ← mul_pow, mul_comm (s / N)]
        congr 2
        field_simp
    _ ≤ _ := by gcongr
/-- 由多项式不等式推出所需的C存在。 -/
theorem volumeBound_2 (B : Type) [Fintype B] : ∃ C : ℝ, 0 ≤ C ∧ ∀ N s : ℝ, 0 < N → 0 ≤ s → s ≤ N →
    volume.real (coeffCond B (N + s)) ≤ (1 + C * (s / N)) * volume.real (coeffCond B N) ∧
    ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
      volume.real (CoeffEvalCond τ (c + s) (N + s)) ≤ volume.real (CoeffEvalCond τ c N) + C * (s / N) * volume.real (coeffCond B N) := by
  refine ⟨(2 * Fintype.card B) ^ Fintype.card B, by positivity, fun N s hN hs hsN => ⟨?_, ?_⟩⟩
  · rw [add_mul, one_mul]
    rcases isEmpty_or_nonempty B with hB | hB
    · have h : coeffCond B (N + s) ⊆ coeffCond B N := fun x hx => ⟨hx.1, by simpa using hN, hx.2.2⟩
      exact (measureReal_mono h (volumeNeTop _ _ _)).trans (le_add_of_nonneg_right (by positivity))
    · have h := volumeBound_5 (τ := 0) (c := 0) (c' := 0) (N := N) (N' := N + s) (t := 2 * s) hB.some
        (by positivity) (by positivity) (by simp) (by linarith)
      exact h.trans (add_le_add le_rfl (cardBound_179 hN hs hsN))
  · rintro τ c - ⟨β, hβ⟩
    have : Nonempty B := ⟨β⟩
    have h := volumeBound_5 (τ := τ) (c := c) (c' := c + s) (N := N) (N' := N + s) (t := 2 * s) β
      (by positivity) (by positivity) (by nlinarith) (by linarith)
    exact h.trans (add_le_add le_rfl (cardBound_179 hN hs hsN))
/-- 由Finite推出Finite。 -/
private theorem ncardLeCard2 {σ : Type} [Fintype σ] (n : ℕ) : {a : σ →₀ ℕ | ∀ v, a v ≤ n}.Finite := by
  have h : {f : σ → ℕ | ∀ v, f v ≤ n}.Finite := Set.Finite.pi' fun _ => Set.finite_Iic n
  exact h.preimage DFunLike.coe_injective.injOn
/-- 逐点定义pts。 -/
def pts (w τ : B → ℝ) (c N : ℝ) : Set (B →₀ ℕ) := {a | (fun β => a β / w β) ∈ CoeffEvalCond τ c N}
/-- 改写后证明pts。 -/
theorem pts_2 {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (τ : B → ℝ) (c N : ℝ) : (pts w τ c N).Finite := by
  obtain ⟨n, hn⟩ := Finite.exists_le fun β => ⌈N * w β⌉₊
  refine (ncardLeCard2 n).subset fun a ha β => le_trans ?_ (hn β)
  have h : (a β : ℝ) / w β ≤ N := (singleLeSumMemUnivMem τ c N _ ha β).2
  rw [div_le_iff₀ (one_pos.trans_le (hw β))] at h
  exact_mod_cast h.trans (Nat.le_ceil _)
/-- 逐点定义box。 -/
private def box (w : B → ℝ) (a : B →₀ ℕ) : Set (B → ℝ) :=
  Set.univ.pi fun β => Set.Ico (a β / w β) ((a β + 1) / w β)
omit [Fintype B] in
/-- 改写后证明属于box。 -/
private theorem piGtIcc {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) {a : B →₀ ℕ} {x : B → ℝ} :
    x ∈ box w a ↔ ∀ β, (a β : ℝ) ≤ x β * w β ∧ x β * w β < a β + 1 := by
  refine Set.mem_univ_pi.trans (forall_congr' fun β => ?_)
  rw [Set.mem_Ico, div_le_iff₀ (one_pos.trans_le (hw β)), lt_div_iff₀ (one_pos.trans_le (hw β))]
/-- 清分母后证明乘积为一。 -/
private theorem volumeEqOne_2 {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (a : B →₀ ℕ) : (∏ β, w β) * volume.real (box w a) = 1 := by
  have hw₀ : ∀ β, 0 < w β := fun β => one_pos.trans_le (hw β)
  have hle : (fun β => (a β : ℝ) / w β) ≤ fun β => (a β + 1) / w β := fun β =>
    div_le_div_of_nonneg_right (by linarith) (hw₀ β).le
  rw [measureReal_def, box, Real.volume_pi_Ico_toReal hle, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun β _ => ?_
  have := (hw₀ β).ne'
  field_simp
  ring
/-- 改写后证明volume不等。 -/
private theorem volumeNeTop_2 (w : B → ℝ) (a : B →₀ ℕ) : volume (box w a) ≠ ⊤ := by
  rw [box, Real.volume_pi_Ico]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
/-- 用外延性验证乘积恒等式。 -/
private theorem volumeEqCard {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (S : Finset (B →₀ ℕ)) :
    (∏ β, w β) * volume.real (⋃ a ∈ S, box w a) = S.card := by
  have hdisj : (S : Set (B →₀ ℕ)).PairwiseDisjoint (box w) := by
    intro a _ a' _ hNeA
    refine Set.disjoint_left.mpr fun x hx hx' => hNeA (Finsupp.ext fun β => ?_)
    obtain ⟨h₁, h₂⟩ := (piGtIcc hw).mp hx β
    obtain ⟨h₃, h₄⟩ := (piGtIcc hw).mp hx' β
    have h₅ : a β < a' β + 1 := by exact_mod_cast h₁.trans_lt h₄
    have h₆ : a' β < a β + 1 := by exact_mod_cast h₃.trans_lt h₂
    omega
  rw [measureReal_biUnion_finset hdisj (fun a _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    fun a _ => volumeNeTop_2 w a, Finset.mul_sum, Finset.sum_congr rfl fun a _ => volumeEqOne_2 hw a]
  simp
/-- 改写后证明乘积的上界。 -/
theorem volumeLePts {w τ : B → ℝ} (hw : ∀ β, 1 ≤ w β) (hτ : ∀ β, 0 ≤ τ β) (c N : ℝ) :
    (∏ β, w β) * volume.real (CoeffEvalCond τ c N) ≤ (pts w τ c N).ncard := by
  have hw₀ : ∀ β, 0 < w β := fun β => one_pos.trans_le (hw β)
  have hfin := pts_2 hw τ c N
  rw [Set.ncard_eq_toFinset_card _ hfin, ← volumeEqCard hw]
  refine mul_le_mul_of_nonneg_left (measureReal_mono (fun x hx => ?_) ?_) (Finset.prod_nonneg fun β _ => (hw₀ β).le)
  · let a : B →₀ ℕ := Finsupp.equivFunOnFinite.symm fun β => ⌊x β * w β⌋₊
    have ha : ∀ β, (a β : ℝ) ≤ x β * w β ∧ x β * w β < a β + 1 := fun β =>
      ⟨Nat.floor_le (mul_nonneg (hx.1 β) (hw₀ β).le), Nat.lt_floor_add_one _⟩
    have hle : ∀ β, (a β : ℝ) / w β ≤ x β := fun β => (div_le_iff₀ (hw₀ β)).mpr (ha β).1
    have hmem : a ∈ pts w τ c N :=
      ⟨fun β => div_nonneg (Nat.cast_nonneg _) (hw₀ β).le,
        (Finset.sum_le_sum fun β _ => hle β).trans_lt hx.2.1,
        (Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (hle β) (hτ β)).trans hx.2.2⟩
    exact Set.mem_biUnion (hfin.mem_toFinset.mpr hmem) ((piGtIcc hw).mpr ha)
  · exact (measure_biUnion_lt_top (Finset.finite_toSet _) fun a _ => (volumeNeTop_2 w a).lt_top).ne
/-- 由线性关系推出pts的上界。 -/
theorem ptsLeVolume {w τ : B → ℝ} (hw : ∀ β, 1 ≤ w β) (hτ : ∀ β, 0 ≤ τ β ∧ τ β ≤ 1) (c N : ℝ) :
    ((pts w τ c N).ncard : ℝ) ≤ (∏ β, w β) * volume.real (CoeffEvalCond τ (c + Fintype.card B) (N + Fintype.card B)) := by
  have hw₀ : ∀ β, 0 < w β := fun β => one_pos.trans_le (hw β)
  have hfin := pts_2 hw τ c N
  rw [Set.ncard_eq_toFinset_card _ hfin, ← volumeEqCard hw]
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_ (volumeNeTop _ _ _))
    (Finset.prod_nonneg fun β _ => (hw₀ β).le)
  refine Set.iUnion₂_subset fun a ha x hx => ?_
  have hmem : a ∈ pts w τ c N := hfin.mem_toFinset.mp ha
  have hle : ∀ β, x β ≤ a β / w β + 1 := fun β => by
    have h₁ : x β < (a β + 1) / w β := (hx β trivial).2
    have h₂ : 1 / w β ≤ 1 := (div_le_one (hw₀ β)).mpr (hw β)
    rw [add_div] at h₁
    linarith
  refine ⟨fun β => (hmem.1 β).trans (hx β trivial).1, ?_, ?_⟩
  · calc ∑ β, x β ≤ ∑ β, (a β / w β + 1) := Finset.sum_le_sum fun β _ => hle β
      _ = ∑ β, a β / w β + Fintype.card B := by simp [Finset.sum_add_distrib]
      _ < N + Fintype.card B := add_lt_add_of_lt_of_le hmem.2.1 le_rfl
  · calc ∑ β, τ β * x β ≤ ∑ β, (τ β * (a β / w β) + 1) := Finset.sum_le_sum fun β _ => by
          have h₁ := mul_le_mul_of_nonneg_left (hle β) (hτ β).1
          have h₂ := (hτ β).2
          linarith
      _ = ∑ β, τ β * (a β / w β) + Fintype.card B := by simp [Finset.sum_add_distrib]
      _ ≤ c + Fintype.card B := add_le_add hmem.2.2 le_rfl
end APF.PPM.WittGeo
end
end

/- P.M32309 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.IntgGeLe
/-- 改写后证明Measure.pi恒等式。 -/
theorem measureEq_40 {ι : Type} [Fintype ι] {E : Type} [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]
    (f : ι → E → ℝ) (h₀ : ∀ i x, 0 ≤ f i x) (hf : ∀ i, Integrable (f i) μ) :
    (Measure.pi fun i => μ.withDensity fun x => ENNReal.ofReal (f i x)) =
      (Measure.pi fun _ : ι => μ).withDensity fun ω => ENNReal.ofReal (∏ i, f i (ω i)) := by
  have : ∀ i, IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (f i x)) := fun i =>
    isFiniteMeasure_withDensity_ofReal (hf i).2
  refine Measure.pi_eq fun s hs => ?_
  have hint : Integrable (fun ω : ι → E => ∏ i, f i (ω i)) (Measure.pi fun i => μ.restrict (s i)) :=
    Integrable.fintype_prod fun i => (hf i).restrict
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ω => Finset.prod_nonneg fun i _ => h₀ i _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (h₀ i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal (hf i).restrict (.of_forall (h₀ i))]
variable {B : Type} [Fintype B]
/-- 由gaussianPDFReal构造该量。 -/
def gaussianPDFRealToNNReal (i : ℕ) (κ : ℝ) (u : ℝ × ℝ) : ℝ :=
  gaussianPDFReal 0 ((i + 1) * κ).toNNReal u.1 * gaussianPDFReal 0 ((i + 1) * κ).toNNReal u.2
/-- 以乘积定义charpolyE。 -/
def charpolyE (j : B → ℕ) (κ : ℝ) (ω : srA B) : ℝ := ∏ β, gaussianPDFRealToNNReal (j β) κ (ω β)
/-- 逐点验证exCastSubmat恒等式。 -/
theorem volumeEq_2 (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) :
    exCastSubmat j κ = (volume : Measure (srA B)).withDensity fun ω => ENNReal.ofReal (charpolyE j κ ω) := by
  have hNeA : ∀ i : ℕ, ((i + 1) * κ).toNNReal ≠ 0 := fun i => (Real.toNNReal_pos.2 (addPos9 i hκ)).ne'
  have h₁ : ∀ i : ℕ, (gaussianReal 0 ((i + 1) * κ).toNNReal).prod (gaussianReal 0 ((i + 1) * κ).toNNReal) =
      (volume : Measure (ℝ × ℝ)).withDensity fun u => ENNReal.ofReal (gaussianPDFRealToNNReal i κ u) := fun i => by
    rw [gaussianReal_of_var_ne_zero _ (hNeA i),
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _), Measure.volume_eq_prod]
    congr 1
    funext u
    rw [gaussianPDFRealToNNReal, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    rfl
  unfold exCastSubmat
  simp only [h₁]
  refine measureEq_40 volume (fun β => gaussianPDFRealToNNReal (j β) κ)
    (fun β u => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)) fun β => ?_
  exact (integrable_gaussianPDFReal _ _).mul_prod (integrable_gaussianPDFReal _ _)
/-- 整理多项式得指数恒等式。 -/
theorem expEq_67 (i : ℕ) {κ : ℝ} (hκ : 0 < κ) (u : ℝ × ℝ) :
    gaussianPDFRealToNNReal i κ u = (2 * Real.pi * ((i + 1) * κ))⁻¹ * Real.exp (-(u.1 ^ 2 + u.2 ^ 2) / (2 * ((i + 1) * κ))) := by
  have hvAux := addPos9 i hκ
  have hpos : 0 ≤ 2 * Real.pi * ((i + 1) * κ) := by positivity
  simp only [gaussianPDFRealToNNReal, gaussianPDFReal, Real.coe_toNNReal _ hvAux.le, sub_zero]
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt hpos, ← Real.exp_add]
  congr 2
  ring
/-- 改写后证明该量为正。 -/
theorem valuePos_56 (i : ℕ) {κ : ℝ} (hκ : 0 < κ) (u : ℝ × ℝ) : 0 < gaussianPDFRealToNNReal i κ u := by
  rw [expEq_67 i hκ]
  positivity
/-- 清分母后证明幂恒等式。 -/
theorem powEq_89 (i : ℕ) {σ : ℝ} (hσ : 0 < σ) (A : ℝ) :
    gaussianPDFRealToNNReal i (σ ^ 2) (A * σ, 0) = gaussianPDFRealToNNReal i 1 (A, 0) / σ ^ 2 := by
  rw [expEq_67 i (by positivity), expEq_67 i one_pos]
  have h : -((A * σ) ^ 2 + (0 : ℝ) ^ 2) / (2 * ((i + 1) * σ ^ 2)) = -(A ^ 2 + (0 : ℝ) ^ 2) / (2 * ((i + 1) * 1)) := by
    field_simp
    ring
  simp only [h]
  field_simp
/-- 由多项式不等式推出所需的t存在。 -/
theorem mulEqExp_2 (i : ℕ) {κ ε A N : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hε' : ε ≤ 1 / 100) (hA : 0 ≤ A)
    (hAN : A * N = ε * κ) (hN : N ^ 2 ≤ ε ^ 2 * κ) {u : ℝ × ℝ} (h₁ : |u.1 - A| ≤ 4 * N) (h₂ : |u.2| ≤ 4 * N) :
    ∃ t, |t| ≤ 5 * ε ∧ gaussianPDFRealToNNReal i κ u = gaussianPDFRealToNNReal i κ (A, 0) * Real.exp t := by
  have hvAux := addPos9 i hκ
  refine ⟨-(u.1 ^ 2 - A ^ 2 + u.2 ^ 2) / (2 * ((i + 1) * κ)), ?_, ?_⟩
  · have hN₀ : 0 ≤ 4 * N := (abs_nonneg _).trans h₁
    have e₁ : (u.1 - A) ^ 2 ≤ (4 * N) ^ 2 := sq_le_sq' (abs_le.1 h₁).1 (abs_le.1 h₁).2
    have e₂ : u.2 ^ 2 ≤ (4 * N) ^ 2 := sq_le_sq' (abs_le.1 h₂).1 (abs_le.1 h₂).2
    have e₃ : A * (u.1 - A) ≤ A * (4 * N) := mul_le_mul_of_nonneg_left (abs_le.1 h₁).2 hA
    have e₄ : A * -(4 * N) ≤ A * (u.1 - A) := mul_le_mul_of_nonneg_left (abs_le.1 h₁).1 hA
    have e₅ : ε ^ 2 * κ ≤ 1 / 100 * (ε * κ) := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right hε' (by positivity)
    have e₆ : ε * κ ≤ ε * ((i + 1) * κ) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hκ.le (by simp)) hε.le
    have e₇ : 0 < ε * κ := by positivity
    rw [abs_div, abs_neg, abs_of_pos (mul_pos two_pos hvAux), div_le_iff₀ (mul_pos two_pos hvAux), abs_le]
    constructor
    · nlinarith [sq_nonneg (u.1 - A), sq_nonneg u.2]
    · nlinarith
  · rw [expEq_67 i hκ, expEq_67 i hκ, mul_assoc _ _ (Real.exp _), ← Real.exp_add]
    congr 2
    simp only
    ring
/-- 由多项式不等式推出差的上界。 -/
theorem charpolyEqCard (j : B → ℕ) {κ ε A N : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) (hA : 0 ≤ A) (hAN : A * N = ε * κ) (hN : N ^ 2 ≤ ε ^ 2 * κ)
    {ω : srA B} (h : ∀ β, |(ω β).1 - A| ≤ 4 * N ∧ |(ω β).2| ≤ 4 * N) :
    |charpolyE j κ ω - charpolyE j κ fun _ => (A, 0)| ≤ 10 * Fintype.card B * ε * charpolyE j κ fun _ => (A, 0) := by
  have hb : (0 : ℝ) ≤ Fintype.card B * ε := by positivity
  choose t ht hd using fun β => mulEqExp_2 (j β) hκ hε (by nlinarith) hA hAN hN (h β).1 (h β).2
  have hsum : |∑ β, t β| ≤ Fintype.card B * (5 * ε) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun β _ => ht β
  have hpos : 0 < charpolyE j κ fun _ => (A, 0) := Finset.prod_pos fun β _ => valuePos_56 _ hκ _
  have heq : charpolyE j κ ω = (charpolyE j κ fun _ => (A, 0)) * Real.exp (∑ β, t β) := by
    simp only [charpolyE, hd, Finset.prod_mul_distrib, Real.exp_sum]
  have hexpAux := Real.abs_exp_sub_one_le (x := ∑ β, t β) (by nlinarith)
  rw [heq, ← mul_sub_one, abs_mul, abs_of_pos hpos, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
/-- 由线性关系推出乘积的上界。 -/
theorem depLeCard (j : B → ℕ) {κ ϱ η : ℝ} (hκ : 0 < κ) {S : Set (srA B)} (hS : MeasurableSet S)
    (hfin : volume S ≠ ⊤) (h : ∀ ω ∈ S, |charpolyE j κ ω - ϱ| ≤ η) :
    |(exCastSubmat j κ).real S - ϱ * volume.real S| ≤ η * volume.real S := by
  have hmeas : Measurable (charpolyE j κ) := by
    unfold charpolyE gaussianPDFRealToNNReal
    fun_prop
  have h₀ : ∀ ω, 0 ≤ charpolyE j κ ω := fun ω => Finset.prod_nonneg fun β _ => (valuePos_56 _ hκ _).le
  have hc : ∀ c : ℝ, IntegrableOn (fun _ => c) S volume := fun c => integrableOn_const hfin
  have hint : IntegrableOn (charpolyE j κ) S volume :=
    Measure.integrableOn_of_bounded (M := η + |ϱ|) hfin hmeas.aestronglyMeasurable
      ((ae_restrict_iff' hS).2 (.of_forall fun ω hω => by
        have := abs_sub_abs_le_abs_sub (charpolyE j κ ω) ϱ
        have := h ω hω
        rw [Real.norm_eq_abs]
        linarith))
  have hRealEqTrue : (exCastSubmat j κ).real S = ∫ ω in S, charpolyE j κ ω := by
    rw [volumeEq_2 j hκ, Measure.real, withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall h₀), ENNReal.toReal_ofReal (integral_nonneg h₀)]
  have hsub : ∫ ω in S, (charpolyE j κ ω - ϱ) = (exCastSubmat j κ).real S - ϱ * volume.real S := by
    rw [integral_sub hint (hc ϱ), hRealEqTrue, setIntegral_const, smul_eq_mul, mul_comm]
  rw [← hsub]
  exact norm_setIntegral_le_of_norm_le_const (f := fun ω => charpolyE j κ ω - ϱ) hfin.lt_top h
end APF.PPM.WittGeo.IntgGeLe
end
end

/- P.M59107 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {B : Type} [Fintype B]
namespace BindD
variable (P : BindD)
/-- 由inter推出MeasurableSet。 -/
theorem measurableSetSubring_6 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.subringAux_55 G) :=
  P.msSetSr4.inter ((by fun_prop : Measurable fun (ω : srA B) β => (ω β).2) h)
/-- 由inter推出MeasurableSet。 -/
theorem measurableSetSubring_5 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.subringAux_124 G) :=
  P.msSetSr4.inter (P.msSr h)
/-- 用外延性验证volume恒等式。 -/
private theorem volumeEqENNReal_10 (hΔ : 0 ≤ P.Δ) {g : ℝ × ℝ → ℝ}
    (hg : MeasurePreserving (fun u : ℝ × ℝ => (u.1 + u.2, g u)) volume volume)
    {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.sr49 ∩ {ω : srA B | (fun β => g (ω β)) ∈ G}) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  have hmp := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ B).comp
    (measurePreserving_pi (fun _ : B => volume) (fun _ : B => volume) fun _ => hg)
  have prodMulDistribHprod : MeasurableSet (Set.univ.pi fun _ : B => Set.Ico P.A (P.A + P.Δ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hvol := hmp.measure_preimage (prodMulDistribHprod.prod h).nullMeasurableSet
  rw [Measure.volume_eq_prod (B → ℝ), Measure.prod_prod, Real.volume_pi_Ico] at hvol
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow hΔ] at hvol
  rw [← hvol]
  congr 1
  ext ω
  simp [sr49, morGt, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
/-- 由hΔ推出volume恒等式。 -/
theorem volumeEqENNReal_2 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.subringAux_55 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.volumeEqENNReal_10 hΔ (g := Prod.snd) (measurePreserving_add_prod volume volume) h
/-- 由hΔ推出volume恒等式。 -/
theorem volumeEqENNReal_5 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.subringAux_124 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  refine P.volumeEqENNReal_10 hΔ (g := fun u => P.A + P.Δ - u.1) ?_ h
  have h₁ : MeasurePreserving (fun u : ℝ × ℝ => (u.1, u.1 + u.2)) volume volume :=
    measurePreserving_prod_add volume volume
  have h₂ : MeasurePreserving (Prod.map (id : ℝ → ℝ) fun t : ℝ => P.A + P.Δ - t) volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume _)
  exact h₂.comp ((Measure.measurePreserving_swap).comp h₁)
/-- 改写后证明乘积的上界。 -/
private theorem flat (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ) (hAN : P.A * P.N = P.ε * κ)
    (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ) (hr : P.r = (IntgGeLe.charpolyE j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (srA B)} (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (prodMulDistribHprod : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(exCastSubmat j κ).real S - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have hFiniteRangeEq : volume G ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_Icc (a := 0) (b := fun _ => 4 * P.N)).measure_ne_top
      (measure_mono fun x hx => ⟨fun β => (hG x hx β).1, fun β => (hG x hx β).2⟩)
  have hfin : volume S ≠ ⊤ := hvol ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFiniteRangeEq
  have hRealEqTrue : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _), Measure.real]
  have h := IntgGeLe.depLeCard j hκ hS hfin fun ω hω => IntgGeLe.charpolyEqCard j hκ hε hε' hA hAN hN (prodMulDistribHprod ω hω)
  rw [hRealEqTrue] at h
  simpa only [hr, mul_assoc] using h
end BindD
/-- 改写后证明所需的A存在。 -/
private theorem oneLeExp_6 (b : ℕ) {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ 20 * n ≤ A ∧ Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have h₁ : Tendsto (fun A : ℝ => (A / (4 * n)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_id.atTop_div_const (by positivity))
  have h₂ : Tendsto (fun A : ℝ => Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b) atTop (𝓝 (0 * 3 ^ b)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp h₁).mul_const _
  rw [zero_mul] at h₂
  exact ((eventually_ge_atTop 1).and ((eventually_ge_atTop (20 * n)).and
    (h₂.eventually (eventually_le_nhds (by positivity))))).exists
/-- 由Tendsto推出所需的ρ存在。 -/
private theorem powPos_11 (m a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ ρ : ℝ, 0 < ρ ∧ a ≤ ρ ∧ m / ρ ^ 2 ≤ c := by
  have h : Tendsto (fun ρ : ℝ => m / ρ ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  exact ((eventually_gt_atTop 0).and ((eventually_ge_atTop a).and (h.eventually (eventually_le_nhds hc)))).exists
/-- 清分母后证明基数恒等式。 -/
private theorem charpolyEqEq (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (IntgGeLe.charpolyE j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B * σ ^ Fintype.card B =
      (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [IntgGeLe.charpolyE, IntgGeLe.powEq_89 _ hσ, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, mul_pow]
  field_simp
  ring
/-- 清分母后证明所需的A存在。 -/
theorem volumeEq (j : B → ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) :
    ∃ A ρ v₀ σ₀ : ℝ, 0 < A ∧ 0 < v₀ ∧ ∀ σ, σ₀ ≤ σ → ∃ P : BindD, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧
      P.ε = ε ∧ P.SrLam j (σ ^ 2) ∧ v₀ ≤ P.r * volume.real (coeffCond B P.N) := by
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  obtain ⟨n, hn, hjn⟩ : ∃ n : ℝ, 0 < n ∧ ∀ β, (j β : ℝ) + 1 ≤ n :=
    ⟨(Finset.univ.sup j : ℕ) + 1, by positivity, fun β =>
      (add_le_add_left) (Nat.cast_le.2 (Finset.le_sup (Finset.mem_univ β))) 1⟩
  obtain ⟨A, hA₁, hAn, finsuppSingle_53⟩ := oneLeExp_6 b hn hε
  have hA : 0 < A := one_pos.trans_le hA₁
  set ν := ε / A with hν
  have hDivPos3 : 0 < ν := by positivity
  have hDivLeSelfEq_2 : ν ≤ ε := div_le_self hε.le hA₁
  have hMulEqMulDivCancel : A * ν = ε := by rw [hν]; field_simp
  set c := (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hc₀ : 0 < c := mul_pos (Finset.prod_pos fun β _ => IntgGeLe.valuePos_56 _ one_pos _) (by positivity)
  obtain ⟨ρ, hρ, htailAux_3, htail⟩ := powPos_11 (∑ β, ((j β : ℝ) + 1)) (5 * ν)
    (c := ε ^ 2 * (c * (ε * ν) ^ b)) (by positivity)
  have hv₀ : 0 < (ν / b) ^ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · simp [h]
    · positivity
  refine ⟨A, ρ, c * (ν / b) ^ b, max 3 (8 / (ε * (ε * ν))), hA, mul_pos hc₀ hv₀, fun σ hValuationGt => ?_⟩
  have hLeMaxLeftEq_16 : 3 ≤ σ := (le_max_left _ _).trans hValuationGt
  have hσ : 0 < σ := by linarith
  have hbig : 8 ≤ σ * (ε * (ε * ν)) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hValuationGt)
  let P : BindD :=
    { A := A * σ, N := ν * σ, Δ := ε * (ν * σ), R := ρ * σ, ε := ε, s := A * σ / (2 * n)
      r := (IntgGeLe.charpolyE j (σ ^ 2) fun _ => (A * σ, 0)) * (ε * (ν * σ)) ^ b }
  have hr : P.r * σ ^ b = c := by simpa only [P, hc, hb, mul_assoc] using charpolyEqEq j A (ε * ν) hσ
  have hr₀ : 0 < P.r := (mul_pos_iff_of_pos_right (pow_pos hσ b)).1 (hr ▸ hc₀)
  have hN : 0 < P.N := mul_pos hDivPos3 hσ
  have hΔ : 0 < P.Δ := mul_pos hε hN
  have hNBound_11 : P.Δ ≤ P.N := mul_le_of_le_one_left hN.le hε₁
  have hflatA := @P.flat B _ j (σ ^ 2) (by positivity) hε hε' (mul_pos hA hσ).le hΔ.le
    (show A * σ * (ν * σ) = ε * σ ^ 2 by rw [← hMulEqMulDivCancel]; ring)
    (show (ν * σ) ^ 2 ≤ ε ^ 2 * σ ^ 2 by rw [mul_pow]; gcongr) rfl
  refine ⟨P, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine
      { ε_pos := hε, cardDepLe := hε', variableChangeEq := rfl, cartanMatrixPosDef := mul_pos hA hσ
        facBd := show 8 ≤ ε * (ε * (ν * σ)) by linarith
        hMulBound_2 := show 5 * (ν * σ) ≤ ρ * σ by nlinarith
        r_pos := hr₀
        hMulBound_9 := fun G hG hG' => hflatA hG' (P.measurableSetSubring_6 hG) (P.volumeEqENNReal_2 hΔ.le hG) ?_
        hMulBound_18 := fun G hG hG' => hflatA hG' (P.measurableSetSubring_5 hG) (P.volumeEqENNReal_5 hΔ.le hG) ?_
        tail := ?_
        hValueNonneg_16 := show 0 ≤ A * σ / (2 * n) by positivity
        completionE := fun β => ?_
        small := ?_ }
    · rintro ω ⟨hvAux, hx⟩ β
      have h₁ := hvAux β
      have h₂ := hG' _ hx β
      simp only [morGt, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · rintro ω ⟨hvAux, hx⟩ β
      have h₁ := hvAux β
      have h₂ := hG' _ hx β
      simp only [morGt, BindD.y, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · refine (IntgGeLe.realLeSum j (by positivity) (mul_pos hρ hσ)).trans ?_
      have h₁ : P.r * P.Δ ^ b = c * (ε * ν) ^ b := by
        rw [← hr]
        simp only [P, mul_pow]
        ring
      rw [h₁, mul_pow, mul_div_mul_right _ _ (by positivity)]
      exact htail
    ·
      have hq : 5 * σ ≤ A * σ / (4 * n) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h₁ : A * σ / n ≤ (P.A + P.Δ) / (j β + 1) :=
        div_le_div₀ (add_pos (mul_pos hA hσ) hΔ).le (le_add_of_nonneg_right hΔ.le) (by positivity) (hjn β)
      have h₂ : P.N ≤ σ := mul_le_of_le_one_left hσ.le (hDivLeSelfEq_2.trans hε₁)
      have h₃ : A * σ / n = 4 * (A * σ / (4 * n)) := by field_simp
      have h₄ : P.s = 2 * (A * σ / (4 * n)) := by
        simp only [P]
        field_simp
        norm_num
      linarith
    · have h₁ : -P.s ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 := by
        simp only [P]
        field_simp
        norm_num
      rw [h₁, show P.Δ = ε * P.N from rfl, mul_pow 3, mul_pow ε, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right finsuppSingle_53 (pow_nonneg hN.le _)
  · have h₁ : c * (ν / b) ^ b = P.r * (P.N / b) ^ b := by
      rw [← hr, mul_assoc, ← mul_pow]
      congr 2
      simp only [P]
      ring
    rw [h₁]
    exact mul_le_mul_of_nonneg_left (cardLeVolume hN) hr₀.le
end APF.PPM.WittGeo
end
end

/- P.M21864 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]
/-- 由trans推出基数恒等式。 -/
private theorem cardEqNcard (j s : B → ℕ) :
    Fintype.card (sm39 p j s) = {I : WCP.ProjH (elimInrDep j) | ∀ β, WCP.domDeg p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq {I : WCP.ProjH (elimInrDep j) | ∀ β, WCP.domDeg p I β ≤ s β})
/-- 化简后证明基数为正。 -/
private theorem cardPos_11 (j s : B → ℕ) : 0 < Fintype.card (sm39 p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [WCP.domDeg]⟩⟩
/-- 用外延性验证所需的s存在。 -/
theorem existsOutPrime_2 (j : B → ℕ) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ (M : FMS.{0} (midCl p)) (w : SubRead M j c), Nonempty (LiftSubLiftInfCellData w s η) := by
  obtain ⟨s, castNonnegDivNonneg⟩ := ncardBd4 p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← cardEqNcard j s, ← cardEqNcard j fun β => s β + c * p ^ j β] at castNonnegDivNonneg
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (sm39 p j s) := Nat.cast_pos.2 (cardPos_11 j s)
  obtain ⟨C⟩ := algNumsEqConj w s
  obtain ⟨Z⟩ : Nonempty (ProbabilityRepMem.FldZeroZero C.𝕄 (Fintype.card (sm39 p j s) : ℝ)⁻¹) :=
    ProbabilityRepMem.tendstoNeRep C.𝕄 (Fintype.card (sm39 p j s) : ℝ≥0)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.2 (cardPos_11 j s).ne'))
  obtain ⟨a, ha⟩ := ProbabilityRepMem.exRepSm C Z
  refine ⟨{ N := Z.N, a := a, lift := Z.lift, lift_inf := Z.infEqRk, lift_top := Z.liftEqCastSucc
            hLiftBound S := ?_, logLePow S := ?_, liftBd := ha.liftBd bound, liftLePow := ha.liftLePow bound, move := ha.move }⟩
  ·
    let incl : sm39 p j s → sm39 p j fun β => s β + c * p ^ j β := fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.depLeLift (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ rank S := ENNReal.toReal_nonneg
    refine (Z.liftLeDep (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 castNonnegDivNonneg) nonneg
end APF.PPM.WittGeo
end
end

/- P.M17319 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FMS.{0} (midCl p)} {κ : ℝ}
namespace MatZeroLocus
variable (X : MatZeroLocus p Ω j κ)
/-- 由X.C.cellBd推出X.C.cell的上界。 -/
private theorem expLeRange {E F : Set (srA B)} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    X.C.cell E ≤ X.C.cell F := X.C.cellBd hE hF (Filter.Eventually.of_forall fun _ hx => h hx)
omit [Fintype B] [DecidableEq B] in
/-- 由fst推出Measurable。 -/
private theorem msGt24 (β : B) : Measurable fun ω : srA B => (ω β).1 := (measurable_pi_apply β).fst
/-- 分情形证明X.algIndepEqZero的上界。 -/
private theorem cellBd2 (P : BindD) {E F : Set (srA B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.srCl ⊆ F) : X.algIndepEqZero P (X.C.cell E) ≤ X.algIndepEqZero P (X.C.cell F) := by
  have hM : MeasurableSet (P.sr28 : Set (srA B)) := P.msSetSr
  have hK := hM.diff P.msSetSr2
  rw [SumPoly.rkBdIff, M, smMat5, ← X.C.hCellE _ _ hE hM, ← X.C.hCellE _ _ hF hM,
    ← X.C.hCell2 _ _ (hF.inter hM) hK]
  refine X.expLeRange (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.srCl
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]
variable (p) in
/-- 由mvPEqZero构造rHBd。 -/
private def rHBd (P : BindD) (D : ℕ) (H : Set (B → ℕ)) : Set (srA B) := {ω | ∃ h ∈ H, ∀ β, mvPEqZero (p := p) P D ω β = h β}
omit [DecidableEq B] [Fact p.Prime] in
/-- 由Measurable推出MeasurableSet。 -/
private theorem msSet20 (P : BindD) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (rHBd p P D H) := by
  have m : Measurable (mvPEqZero (p := p) P D : srA B → B → ℤ) :=
    Measurable.of_eval fun β => ((msGt24 β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))
variable (p B) in
/-- 逐点定义box。 -/
private def box (P : BindD) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)
omit [Fact p.Prime] in
/-- 由线性关系推出属于rHBd。 -/
private theorem boxMem4 (P : BindD) (D : ℕ) {ω : srA B} (hω : ω ∈ P.srCl) : ω ∈ rHBd p P D (box B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have normLeEval : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have hvAux := hω.1 β
    have hx := hω.2 β
    simp only [morGt] at hvAux
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvAux.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvAux.2, hx.1]) hq)⟩
  refine ⟨fun β => (mvPEqZero (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_), fun β => ?_⟩
  · have := normLeEval β
    rw [Finset.mem_range, mvPEqZero]
    omega
  · have := normLeEval β
    simp only [mvPEqZero]
    omega
end MatZeroLocus
namespace SACell
variable {X : MatZeroLocus p Ω j κ} {D c : ℕ} (u : SACell X D c) (P : BindD)
end SACell
omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
/-- 由线性关系推出幂小于一。 -/
private theorem castSubCastNatCast (P : BindD) (D : ℕ) {ω : srA B} {β : B} {h : ℕ} (e : MatZeroLocus.mvPEqZero (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [MatZeroLocus.mvPEqZero, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', BindD.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]
omit [Fintype B] [DecidableEq B] in
/-- 清分母后证明幂的上界。 -/
private theorem powBoundAux_448 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ comapA p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (comapA p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [comapA, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l
omit [Fintype B] [DecidableEq B] in
/-- 清分母后证明差的上界。 -/
private theorem oneLeCastOut (P : BindD) {D s : ℕ} (hs : s ≤ p ^ D) {ω : srA B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : MatZeroLocus.mvPEqZero (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - comapA p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ comapA p j D d β * (p : ℝ) ^ D := by
    simpa using powBoundAux_448 (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : comapA p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : comapA p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [comapA, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (castSubCastNatCast P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]
namespace LiftSubLiftInfCellData
variable {M : FMS.{0} (midCl p)} {c s : ℕ} {w : SubRead M j c} {η : ℝ} (g : LiftSubLiftInfCellData w s η)
omit [Fintype B] in
/-- 改写后证明Monotone。 -/
private theorem mono : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]
omit [Fintype B] in
/-- 改写后证明g.lift恒等式。 -/
private theorem liftEqSucc : g.lift ⊥ = ⊥ :=
  CRL.aEqBot (L := g.N.Sub Unit) ((g.logLePow ⊥).trans_eq (by rw [FMS.rank_bot, mul_zero]))
end LiftSubLiftInfCellData
/-- 由线性关系推出秩至多为一。 -/
private theorem MatZeroLocus.oneBound_117 (X : MatZeroLocus p Ω j κ) (P : BindD) (S : Ω.Sub Unit) : rank (X.algIndepEqZero P S) ≤ 1 := by
  have top : rank (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.hCellEqTop, ← subCardEq, X.C.hCellEqReal _ .univ, X.law, probReal_univ]
  have h₁ : rank (S ⊓ X.M P) ≤ rank (⊤ : Ω.Sub Unit) := strictrank.monotone le_top
  have h₂ : 0 ≤ rank (S ⊓ X.smMat5 P) := ENNReal.toReal_nonneg
  rw [SumPoly.rkBdE]
  linarith
/-- 化简后证明degNeEval恒等式。 -/
private theorem sumEq_180 (T : Finset B) (ω : srA B) : degNeEval (eval3 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [degNeEval, eval3, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]
section Mod
variable {X : MatZeroLocus p Ω j κ} {P : BindD} {D c s : ℕ} {η : ℝ} {w : SubRead (X.FlipH P) j (c + 1)} (g : LiftSubLiftInfCellData w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.midFldGt H = X.algIndepEqZero P (X.C.cell {ω | ∃ h ∈ H, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β}))
omit [DecidableEq B] [Fact p.Prime] in
/-- 改写后证明MeasurableSet。 -/
private theorem measurableSetBound (d : B → ℕ) :
    MeasurableSet (P.srCl ∩ {ω : srA B | ∀ β, |P.y ω β - comapA p j D d β| ≤ 2}) := by
  refine P.msSetSr2.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.msSr).sub_const _).abs measurable_const
include hw
/-- 由hw推出w.G.midFldGt的上界。 -/
private theorem cellBound_4 {H : Set (B → ℕ)} {F : Set (srA B)} (hF : MeasurableSet F)
    (h : MatZeroLocus.rHBd p P D H ∩ P.srCl ⊆ F) : w.G.midFldGt H ≤ X.algIndepEqZero P (X.C.cell F) :=
  (hw H).trans_le (X.cellBd2 P (MatZeroLocus.msSet20 P D H) hF h)
/-- 由g.liftBd推出g.a.G.midFldGt的上界。 -/
private theorem liftBound_2 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.midFldGt {d} ≤ g.lift (X.algIndepEqZero P (X.C.cell (P.srCl ∩ {ω | ∀ β, |P.y ω β - comapA p j D d β| ≤ 2}))) := by
  refine (g.liftBd d).trans (g.mono (cellBound_4 hw (measurableSetBound d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => oneLeCastOut P hs (e β) (hh β)⟩
/-- 改写后证明g.lift的上界。 -/
private theorem liftLeComap (hs : s ≤ p ^ D) (E : Set (srA B)) (hE : MeasurableSet E) : g.lift (X.algIndepEqZero P (X.C.cell E)) ≤
    g.a.G.midFldGt {d | ∃ ω ∈ E ∩ P.srCl, ∀ β, |P.y ω β - comapA p j D d β| ≤ 2} := by
  have cover : X.algIndepEqZero P (X.C.cell E) ≤ w.G.midFldGt {h | ∃ ω ∈ E ∩ P.srCl, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β} := by
    rw [hw]
    refine X.cellBd2 P hE (MatZeroLocus.msSet20 (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := MatZeroLocus.boxMem4 (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.mono cover).trans ((g.liftLePow _).trans (g.a.G.sSubLe ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => oneLeCastOut P hs (e β) (hd β)⟩
/-- 用反证法证明comapA的上界。 -/
private theorem top (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) : comapA p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.srCl ∩ {ω : srA B | ∀ β, |P.y ω β - comapA p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, opTgt⟩ => ?_
    have h₁ := (abs_le.1 (opTgt β)).1
    have h₂ := (hω.1 β).1
    simp only [BindD.y, morGt] at h₁ h₂
    linarith [(hω.2 β).2]
  have := liftBound_2 g hw hs d
  rw [empty, X.C.cellEqBot, MatZeroLocus.algIndepEqZero, bot5, g.liftEqSucc, le_bot_iff, SASupp.midFldGt, SASupp.inlEqSingleEq,
    ComplUnion.subIff8] at this
  exact hd this
/-- 由多项式不等式推出g.a.G.midFldGt的上界。 -/
private theorem move (u : SACell X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.algIndepEqZero P S).sub3 (w.U ξ).1 = X.algIndepEqZero P (S.sub3 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - comapA p j D d β)) :
    (g.a.G.midFldGt {d}).sub3 (idealSpan g.a.T (WCP.wittVec2 p (midCl p) z)) ≤ g.lift (X.algIndepEqZero P (X.Y z (eval3 T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (eval3 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [eval3], X.one7, ← X.C.hCellEqTop]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [sumEq_180] using ha)
    rw [this, MatZeroLocus.algIndepEqZero, top6, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.sr28 : Set (srA B)) := P.msSetSr
  have hL : MeasurableSet {ω : srA B | a + c / (p : ℝ) ^ D ≤ degNeEval (eval3 T) 0 ω} :=
    measurableSet_le measurable_const (ms4 _ _)
  have cover : w.G.midFldGt {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.algIndepEqZero P (X.M P ⊓ X.Y 0 (eval3 T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (eval3 T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.sr28 ∩ {ω | a + c / (p : ℝ) ^ D ≤ degNeEval (eval3 T) 0 ω}) := by
      rw [X.one7]
      exact (X.C.hCellE _ _ hM hL).symm
    rw [cut]
    refine cellBound_4 hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - comapA p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (castSubCastNatCast P D (e β))).2
      have h₂ := powBoundAux_448 (j := j) D (hh β)
      have h₃ : P.y ω β ≤ comapA p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [BindD.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, sumEq_180]
    linarith
  refine (g.move _ d).trans (g.mono ((ComplUnion.monotoneLLe _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (sub31 _ Unit).mono ((ComplUnion.monotoneLLe _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Mod
/-- 由多项式不等式推出Nonempty。 -/
theorem atTopAux_4 (X : MatZeroLocus p Ω j κ) {P : BindD} (hP : P.SrLam j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (SACell X D c) → Nonempty (distLeAdd X P D) := by
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.facBd])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := existsOutPrime_2 (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D boundedDegree_140 hComputableGt ⟨u⟩
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := prLeIcc u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.algIndepEqZero P S)
    mono := g.mono.comp (sub31 (X.diffSubsetLe P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, MatZeroLocus.algIndepEqZero, leInfSubmSysEq _ ((Sub.nId _).trans_le h)]
    hLiftEq S := congrArg g.lift (SumPoly.leInfLeLeftEq _ S)
    lift_top := by rw [MatZeroLocus.algIndepEqZero, top6, g.lift_top]
    hLiftBound S := (SumPoly.rkBdE _ S).ge.trans (g.hLiftBound _)
    logLePow S := by
      rw [← SumPoly.rkBdE (X.diffSubsetLe P)]
      refine (g.logLePow _).trans ?_
      nlinarith [X.oneBound_117 P S]
    top := top g hw (boundedDegree_140.trans pow)
    liftBound_2 := liftBound_2 g hw (boundedDegree_140.trans pow)
    liftLeComap := liftLeComap g hw (boundedDegree_140.trans pow)
    move := move g hw u (hComputableGt.trans pow) hU }⟩
end APF.PPM.WittGeo
end
end

/- P.M29448 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
variable {dep}
/-- 由比值定义toLexA。 -/
def toLexA (p : ℕ) (dep : ι → ℕ) (N : ℝ) : Type := {a : WCP.ProjH dep // WCP.finsuppWt p 1 a < N}
/-- 由WCP.finsuppBd2推出Finite。 -/
theorem depAux_94 (p : ℕ) [Fact p.Prime] (N : ℝ) : Finite (toLexA p dep N) :=
  (show {a : WCP.ProjH dep | WCP.finsuppWt p 1 a < N}.Finite from
    (WCP.finsuppBd2 (w := fun β : WCP.inrE dep => (1 : ι → ℝ) β.1.1 / (p : ℝ) ^ β.1.2)
    (fun _ => div_pos one_pos (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)) N).subset
    fun a (ha : WCP.finsuppWt p 1 a < N) => ha.le).to_subtype
/-- 给出Fintype的实例。 -/
instance (p : ℕ) [Fact p.Prime] (N : ℝ) : Fintype (toLexA p dep N) := @Fintype.ofFinite _ (depAux_94 p N)
/-- 汇集π、e等数据。 -/
structure PrimeDepDepData (p : ℕ) [Fact p.Prime] {A : Type} [Ring A] [Algebra (midCl p) A] (T : WCP.ProjH (WCP.elimInrDep dep) →₀ A) (D : ℕ)
    (N : ℝ) where
  π : ∀ N : ℝ, WCP.psIdl (midCl p) dep →ₗ[midCl p] WCP.DualCarrier p dep (midCl p) N
  e : (ι → ℤ) → WCP.psIdl (midCl p) dep
  ϱ : WCP.psIdl (midCl p) dep →ₐ[midCl p] A
  μ : WCP.psIdl (midCl p) dep →ₐ[midCl p] A
  dist : WCP.DepSurjDep p dep (midCl p) π e
  lift : WCP.Lift p (midCl p) D T e ϱ fun β => μ (MvPolynomial.X β)
  bas : Module.Basis (toLexA p dep N) (midCl p) (WCP.DualCarrier p dep (midCl p) N)
  xEqY_25 : ∀ a, bas a = π N (MvPolynomial.monomial a.1 1)
/-- 汇集p、Ω等数据。 -/
structure ResidueParameter (dep : ι → ℕ) where
  p : ℕ
  [hp : Fact p.Prime]
  Ω : FMS.{0} (midCl p)
  κ : ℝ
  X : MatZeroLocus p Ω (fIff dep) κ
  P : BindD
  ok : P.SrLam (fIff dep) κ
  ddA : ℕ
  m : distLeAdd X P ddA
  cut : P.R + P.Δ + 3 ≤ p
  h : PrimeDepDepData p (dep := dep) m.a.T ddA P.N
/-- 给出Fact的实例。 -/
instance (S : ResidueParameter dep) : Fact S.p.Prime := S.hp
namespace ResidueParameter
variable (S : ResidueParameter dep)
/-- 以乘积定义elimInrDep_6。 -/
def elimInrDep_6 : ℝ := ∏ β : WCP.inrE dep, (S.p : ℝ) ^ β.1.2
/-- 取submAux_35为⌈S.P.N⌉₊。 -/
def submAux_35 : ℕ := ⌈S.P.N⌉₊
/-- 用幂运算定义intBd。 -/
def intBd (t : WCP.inrE dep → ℕ) : Set (WCP.inrE dep → ℕ) := {d | ∀ β, d β / S.p ^ S.ddA = t β}
/-- 取oneLeVal为S.m.a.G.midFldGt (S.intBd t)。 -/
def oneLeVal (t : WCP.inrE dep → ℕ) : S.m.N.Sub Unit := S.m.a.G.midFldGt (S.intBd t)
/-- 要求乘积恒等式。 -/
def MatAlg (s : WCP.inrE dep → ℕ) (f : S.m.N.toSMS.saEnd) : Prop :=
  ∀ d, f * S.m.a.G.π d = S.m.a.G.π (d + S.p ^ S.ddA • s) * f
/-- 用幂运算定义mulEq。 -/
def mulEq (β : WCP.inrE dep) : S.m.N.toSMS.saEnd := S.h.μ (MvPolynomial.X β) ^ S.p ^ β.1.2
/-- 以乘积定义cardEqLinMap。 -/
def cardEqLinMap : S.m.N.Sub Unit := Sub.sub18 (S.h.μ (∏ β, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.submAux_35))) ⊥
/-- 汇集low、high等数据。 -/
structure GeneralPositionA (t : WCP.inrE dep → ℕ) (C : ℝ) : Prop where
  low : ∀ β, 2 * S.P.Δ ≤ t β / (S.p : ℝ) ^ β.1.2
  high : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ
  mass : |S.elimInrDep_6 * rank (S.oneLeVal t) - S.P.r| ≤ C * S.P.ε * S.P.r
  ker : S.elimInrDep_6 * rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ C * S.P.ε * S.P.r
/-- 逐点定义matDep2。 -/
def matDep2 : Matrix Unit (toLexA S.p dep S.P.N) S.m.N.toSMS.saEnd := fun _ a => S.h.ϱ (MvPolynomial.monomial a.1 1)
/-- 由S.oneLeVal构造该量。 -/
def existsAlgebraicIndepOnInjective (t : WCP.inrE dep → ℕ) (Z : S.Ω.Sub Unit) : S.m.N.Sub (toLexA S.p dep S.P.N) :=
  (S.oneLeVal t).pow _ ⊓ Sub.sub53 S.matDep2 (S.m.lift Z)
/-- 由single2构造subDep。 -/
def subDep (t : WCP.inrE dep → ℕ) (b : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) : S.m.N.Sub (toLexA S.p dep S.P.N) :=
  single2 (b.map S.h.bas.equivFun.toLinearMap) (S.oneLeVal t)
/-- 逐点定义subAux_73。 -/
def subAux_73 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.Ω.Sub Unit :=
  S.X.M S.P ⊓ S.X.Y (fun β => z β.1.1) (eval3 (evalEqZero3 dep T)) 0 ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P
/-- 由WCP.natEqPoly构造submDep_11。 -/
def submDep_11 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N) :=
  WCP.natEqPoly S.p dep (midCl S.p) S.P.N (WCP.smDep4 dep (midCl S.p) (WCP.wittVec2 S.p (midCl S.p) z) (WCP.valLtOne2 T) θ)
/-- 逐点定义subAux_74。 -/
def subAux_74 (ω : ι → ℝ≥0) (γ : ℝ) : S.Ω.Sub Unit := S.X.M S.P ⊓ S.X.Y 0 0 (fun β => ω β.1.1) γ ⊔ S.X.psIdl S.P
/-- 逐点定义submDep_12。 -/
def submDep_12 (ω : ι → ℝ≥0) (γ : ℝ) : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N) :=
  WCP.natEqPoly S.p dep (midCl S.p) S.P.N (WCP.smDep6 S.p dep (midCl S.p) (fun l => ω l) γ)
end ResidueParameter
/-- 要求所需的C存在。 -/
def DepCond_6 (dep : ι → ℕ) (Q : ResidueParameter dep → ℝ → Prop) : Prop :=
  ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ S : ResidueParameter dep, S.P.ε ≤ ε₀ → Q S C
end APF.PPM.WittGeo
end
end

/- P.M42264 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
noncomputable section
namespace APF.PPM.WittGeo.RestrictRight
open MvPolynomial
/-- 改写后证明所需的μ存在。 -/
theorem existsMvPoly_2 {K A σ : Type} [CommRing K] [Ring A] [Algebra K A] (ν : σ → A) (h : ∀ a b, Commute (ν a) (ν b)) :
    ∃ μ : MvPolynomial σ K →ₐ[K] A, ∀ a, μ (X a) = ν a := by
  have hcomm : IsMulCommutative (Algebra.adjoin K (Set.range ν)) := by
    refine Algebra.isMulCommutative_adjoin K ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact h a b
  let A' : Type := Algebra.adjoin K (Set.range ν)
  let _ : CommRing A' := { (inferInstance : Ring A') with mul_comm := hcomm.is_comm.comm }
  let f : A' →ₐ[K] A := (Algebra.adjoin K (Set.range ν)).val
  refine ⟨f.comp (aeval fun a => (⟨ν a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : A')), fun a => ?_⟩
  rw [AlgHom.comp_apply, aeval_X]
  rfl
/-- 改写后证明所需的b存在。 -/
theorem smEqMap {K V σ : Type} [Field K] [AddCommGroup V] [Module K V] (π : MvPolynomial σ K →ₗ[K] V)
    (s : Set (σ →₀ ℕ)) (surj : Function.Surjective π) (ker : LinearMap.ker π = restrictSupport K sᶜ) :
    ∃ b : Module.Basis s K V, ∀ a, b a = π (monomial a.1 1) := by
  have span : Submodule.span K (Set.range fun a : s => (monomial a.1 1 : MvPolynomial σ K)) = restrictSupport K s := by
    rw [restrictSupport_eq_span, Set.image_eq_range]
  have li : LinearIndependent K fun a : s => (monomial a.1 1 : MvPolynomial σ K) :=
    (basisMonomials σ K).linearIndependent.comp (fun a : s => a.1) Subtype.val_injective
  have finSuccEquivGtScalarColumnImage : Disjoint (restrictSupport K s) (restrictSupport K sᶜ) := by
    refine Submodule.disjoint_def.2 fun x hx hx' => support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
    exact hx' ha (hx ha)
  have cod : restrictSupport K s ⊔ restrictSupport K sᶜ = ⊤ := by
    rw [restrictSupport_eq_span, restrictSupport_eq_span, ← Submodule.span_union, ← Set.image_union,
      ← restrictSupport_eq_span, Set.union_compl_self, restrictSupport_univ]
  refine ⟨Module.Basis.mk (li.map (f := π) (by rwa [span, ker])) ?_, fun a => Module.Basis.mk_apply _ _ a⟩
  rw [Set.range_comp, ← Submodule.map_span, span, ← LinearMap.range_eq_top.2 surj, ← Submodule.map_top, ← cod,
    Submodule.map_sup, ← ker]
  exact sup_le le_rfl (fun _ ⟨x, hx, e⟩ => by rw [← e, LinearMap.mem_ker.1 hx]; exact Submodule.zero_mem _)
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : WCP.ProjH dep →₀ E}
omit [DecidableEq ι] [Infinite K] in
/-- 改写后证明monomial恒等式。 -/
theorem monomialEqUniv (μ : WCP.psIdl K dep →ₐ[K] E) (a : WCP.ProjH dep) :
    μ (monomial a 1) = (Finset.univ.toList.map fun β => μ (X β) ^ a β).prod := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← Finset.prod_map_toList,
    map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun β _ => map_pow μ _ _)
end APF.PPM.WittGeo.RestrictRight
end
end

/- P.M83421 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
noncomputable section
namespace APF.PPM.WittGeo.RestrictRight
open FMS SMS
variable {K : Type} [Field K] {M : FMS.{0} K} {ι : Type} (G : SASupp M ι)
section shift
variable {f : M.toSMS.saEnd} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) {s s' : Set ι}
include h
end shift
/-- 由e'构造sm89。 -/
def sm89 (e' e : M.toSMS.saEnd) : Submodule K M.toSMS.saEnd := {
  carrier := {f | e' * f * e = 0}, add_mem' {f g} (hf : _ = _) (hg : _ = _) := show _ = _ by rw [mul_add, add_mul, hf, hg, add_zero]
  zero_mem' := show _ = _ by rw [mul_zero, zero_mul]
  smul_mem' c f (hf : _ = _) := show _ = _ by rw [mul_smul_comm, smul_mul_assoc, hf, smul_zero] }
/-- 由定义得属于sm89。 -/
theorem submIffMul_2 {e' e f : M.toSMS.saEnd} : f ∈ sm89 e' e ↔ e' * f * e = 0 := .rfl
end APF.PPM.WittGeo.RestrictRight
end
end

/- P.M06566 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 逐点验证Nonempty。 -/
theorem depSurj {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (midCl p) A] {T : WCP.ProjH (WCP.elimInrDep dep) →₀ A} {D : ℕ}
    (h : WCP.SmBd p (midCl p) T) (hCutEqMin : ∀ I (β : WCP.inrE dep), p ^ (D + β.1.2 + 1) ≤ WCP.domDeg p I β → T I = 0) {N : ℝ}
    (hN : N ≤ p) : Nonempty (PrimeDepDepData p T D N) := by
  obtain ⟨π, e, hd, hl⟩ := WCP.liftE5 p dep (midCl p)
  obtain ⟨ϱ, ν, hν⟩ := hl A D T h hCutEqMin
  obtain ⟨μ, hμ⟩ := RestrictRight.existsMvPoly_2 (K := midCl p) ν fun β β' => RestrictRight.commute9 h (hν.intMem β) (hν.intMem β')
  obtain ⟨b, hb⟩ := RestrictRight.smEqMap (π N) {a | WCP.finsuppWt p 1 a < N} (hd.surj N hN)
    ((hd.ker N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩⟩
/-- 用反证法证明m.a.T为零。 -/
theorem distLeAdd.evRange {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FMS.{0} (midCl p)} {κ : ℝ}
    {X : MatZeroLocus p Ω j κ} {P : BindD} {D : ℕ} (m : distLeAdd X P D) (h : P.R + P.Δ + 3 ≤ p) (I : WCP.ProjH (elimInrDep j)) (β : B)
    (hI : p ^ (D + j β + 1) ≤ WCP.domDeg p I β) : m.a.T I = 0 := by
  refine RestrictRight.fEqZero5 m.a.G fun d => ?_
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have zero : m.a.G.π (d + WCP.domDeg p I) = 0 := by
    by_contra hNeA
    have top := m.top _ hNeA β
    have low : (p : ℝ) ^ (D + j β + 1) ≤ ((d + WCP.domDeg p I) β : ℕ) := by exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [comapA, div_le_iff₀ (by positivity)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (by positivity)
    linarith
  rw [m.a.hMulEqAdd_2, zero, zero_mul]
namespace ResidueParameter
variable (S : ResidueParameter dep)
/-- 由WittGeo.comapA构造comapA。 -/
abbrev comapA (d : WCP.inrE dep → ℕ) (β : WCP.inrE dep) : ℝ := WittGeo.comapA S.p (fIff dep) S.ddA d β
/-- 由线性关系推出S.P.ε的上界。 -/
private theorem cardDepLe : S.P.ε ≤ 1 / 100 := by
  have h : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.cardDepLe]
/-- 由线性关系推出S.P.Δ为正。 -/
private theorem valuePos_163 : 0 < S.P.Δ := pos_of_mul_pos_left (by linarith [S.ok.facBd]) S.ok.ε_pos.le
/-- 由Nat.cast_pos.2推出S.p的上界。 -/
private theorem castPosOutLt : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
/-- 由线性关系推出S.P.N为正。 -/
theorem valPos7 : 0 < S.P.N := pos_of_mul_pos_left (by linarith [S.ok.variableChangeEq, S.valuePos_163]) S.ok.ε_pos.le
/-- 由多项式不等式推出S.P.Δ的上界。 -/
theorem factorialBoundValuePosLe : 8 ≤ S.P.Δ := by nlinarith [S.ok.facBd, S.cardDepLe, S.valuePos_163]
/-- 由线性关系推出S.P.N的上界。 -/
theorem cutValuePosLe : S.P.N ≤ S.p := by linarith [S.ok.hMulBound_2, S.cut, S.valuePos_163, S.valPos7]
/-- 由Finset.prod_pos推出S.elimInrDep_6为正。 -/
theorem valuePos_41 : 0 < S.elimInrDep_6 := Finset.prod_pos fun _ _ => pow_pos S.castPosOutLt _
/-- 用反证法证明S.X.smMat5的上界。 -/
theorem diffEventuallySubsetLe : S.X.smMat5 S.P ≤ S.X.psIdl S.P := by
  refine S.X.C.cellBd (S.P.msSetSr.diff S.P.msSetSr2) S.P.msSetSr3
    (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
  by_contra hO
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hO
  refine hg ⟨fun β => ⟨(hM β).1, hO.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
  have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
  linarith [hO.2, S.ok.hMulBound_2, S.valPos7]
/-- 由S.X.C.cellBd推出S.X.psIdl的上界。 -/
theorem interSubsetLeftEventuallyLELe : S.X.psIdl S.P ≤ S.X.M S.P :=
  S.X.C.cellBd S.P.msSetSr3 S.P.msSetSr (Filter.Eventually.of_forall fun _ hx => hx.1)
/-- 用外延性验证S.P.sr28恒等式。 -/
private theorem depEq_61 : S.P.sr28 \ S.P.sr50 = S.P.subringAux_55 (coeffCond (WCP.inrE dep) S.P.N) := by
  ext ω
  simp only [BindD.sr50, BindD.sr28, BindD.subringAux_55, BindD.sr49, coeffCond, CoeffEvalCond, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_ofPred_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl, and_true]
  constructor
  · rintro ⟨hM, hO⟩
    have hO' := fun h => hO ⟨hM, h⟩
    exact ⟨fun β => ⟨(hM β).1, not_le.1 fun h => hO' (.inl ⟨β, h⟩)⟩, fun β => (hM β).2, not_le.1 fun h => hO' (.inr h)⟩
  · rintro ⟨hvAux, hx, hN⟩
    refine ⟨fun β => ⟨(hvAux β).1, hx β⟩, ?_⟩
    rintro ⟨-, ⟨β, h⟩ | h⟩
    · exact (hvAux β).2.not_ge h
    · exact hN.not_ge h
/-- 改写后证明S.X.analyticAtA恒等式。 -/
theorem analyticAtEqDep : S.X.analyticAtA S.P = (exCastSubmat (fIff dep) S.κ).real (S.P.subringAux_55 (coeffCond (WCP.inrE dep) S.P.N)) := by
  rw [← S.depEq_61, measureReal_sdiff (s₂ := S.P.sr50) Set.inter_subset_left S.P.msSetSr3, MatZeroLocus.analyticAtA, RLat.rel,
    inf_eq_right.2 S.interSubsetLeftEventuallyLELe, MatZeroLocus.M, MatZeroLocus.psIdl, S.X.C.hCellEqReal _ S.P.msSetSr,
    S.X.C.hCellEqReal _ S.P.msSetSr3, S.X.law]
/-- 由线性关系推出系数的上界。 -/
theorem analyticAtLeCard : |S.X.analyticAtA S.P - S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N)| ≤
    10 * Fintype.card (WCP.inrE dep) * S.P.ε * (S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N)) := by
  rw [S.analyticAtEqDep]
  refine S.ok.hMulBound_9 _ (measurableSetAux_3 _ _ _) fun x hx β => ⟨(singleLeSumMemUnivMem _ _ _ x hx β).1, ?_⟩
  linarith [(singleLeSumMemUnivMem _ _ _ x hx β).2, S.valPos7]
/-- 由线性关系推出系数的上界。 -/
private theorem volumeLeAnalyticAt_3 : S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤ 2 * S.X.analyticAtA S.P := by
  have h := (abs_le.1 S.analyticAtLeCard).1
  have hvAux := (mul_pos S.ok.r_pos (volumePos (B := WCP.inrE dep) S.valPos7)).le
  have hε : 10 * Fintype.card (WCP.inrE dep) * S.P.ε ≤ 1 / 2 := by linarith [S.ok.cardDepLe, S.ok.ε_pos]
  linarith [mul_le_mul_of_nonneg_right hε hvAux]
/-- 由线性关系推出S.X.analyticAtA为正。 -/
theorem analyticAtPos : 0 < S.X.analyticAtA S.P := by
  linarith [S.volumeLeAnalyticAt_3, mul_pos S.ok.r_pos (volumePos (B := WCP.inrE dep) S.valPos7)]
/-- 由多项式不等式推出基数的上界。 -/
theorem cardLeAnalyticAt_2 : S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep) ≤ 2 * S.X.analyticAtA S.P := by
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ (cardLeVolume S.valPos7)) S.ok.r_pos.le).trans S.volumeLeAnalyticAt_3
  rcases Nat.eq_zero_or_pos (Fintype.card (WCP.inrE dep)) with h | h
  · rw [h, pow_zero, pow_zero]
  · refine pow_le_pow_left₀ S.valuePos_163.le ?_ _
    have hε : S.P.ε * Fintype.card (WCP.inrE dep) ≤ 1 := by nlinarith [S.ok.cardDepLe, S.ok.ε_pos, Nat.cast_pos (α := ℝ).2 h]
    rw [le_div_iff₀ (Nat.cast_pos.2 h), S.ok.variableChangeEq]
    nlinarith [S.valPos7]
/-- 由整数约束推出属于S.intBd。 -/
theorem toCMemIntegralBound {t d : WCP.inrE dep → ℕ} : d ∈ S.intBd t ↔
    ∀ β, t β / (S.p : ℝ) ^ β.1.2 ≤ S.comapA d β ∧ S.comapA d β < (t β + 1) / (S.p : ℝ) ^ β.1.2 := by
  refine forall_congr' fun β => ?_
  have hD : (0 : ℝ) < S.p ^ S.ddA := pow_pos S.castPosOutLt _
  have hj : (0 : ℝ) < S.p ^ β.1.2 := pow_pos S.castPosOutLt _
  have e : S.comapA d β = d β / S.p ^ S.ddA / S.p ^ β.1.2 := by rw [div_div, ← pow_add]; rfl
  rw [e, div_le_div_iff_of_pos_right hj, div_lt_div_iff_of_pos_right hj, le_div_iff₀ hD, div_lt_iff₀ hD]
  norm_cast
  rw [← Nat.le_div_iff_mul_le (pow_pos S.hp.out.pos _), ← Nat.div_lt_iff_lt_mul (pow_pos S.hp.out.pos _)]
  omega
/-- 改写后证明属于S.intBd。 -/
theorem integralBoundIff_8 {t d : WCP.inrE dep → ℕ} (s : WCP.inrE dep → ℕ) : d + S.p ^ S.ddA • s ∈ S.intBd (t + s) ↔ d ∈ S.intBd t := by
  refine forall_congr' fun β => ?_
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.add_mul_div_left _ _ (pow_pos S.hp.out.pos _),
    Nat.add_right_cancel_iff]
/-- 逐点验证t'恒等式。 -/
private theorem tEq_25 {t t' d : WCP.inrE dep → ℕ} (h : d ∈ S.intBd t) (h' : d ∈ S.intBd t') : t = t' :=
  funext fun β => (h β).symm.trans (h' β)
/-- 由线性关系推出和式的上界。 -/
theorem cardLeLift : S.m.a.G.midFldGt {d | S.P.N + Fintype.card (WCP.inrE dep) * (S.P.Δ + 2) ≤ ∑ β, S.comapA d β} ≤
    S.m.lift (S.X.psIdl S.P) := by
  refine S.m.a.G.coordLeZero fun d hd => (S.m.liftBound_2 d).trans (S.m.mono ?_)
  have measGt : MeasurableSet {ω : srA (WCP.inrE dep) | ∀ β, |S.P.y ω β - S.comapA d β| ≤ 2} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun β => measurableSet_le
      ((((measurable_pi_apply β).comp S.P.msSr).sub_const _).abs) measurable_const
  refine S.X.C.cellBd (S.P.msSetSr2.inter measGt) S.P.msSetSr3 (LE.le.eventuallySubset ?_)
  rintro ω ⟨⟨hvAux, hx⟩, hy⟩
  refine ⟨fun β => ⟨(hvAux β).1, (hx β).1⟩, .inr ?_⟩
  have one : ∀ β, S.comapA d β ≤ (ω β).2 + (S.P.Δ + 2) := fun β => by
    have h₁ : S.P.A ≤ (ω β).1 + (ω β).2 := (hvAux β).1
    have h₂ : -2 ≤ S.P.A + S.P.Δ - (ω β).1 - S.comapA d β := (abs_le.1 (hy β)).1
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  exact le_of_add_le_add_right (le_trans hd all)
/-- 由线性关系推出S.m.lift的上界。 -/
theorem liftLeCard_2 : S.m.lift (S.X.psIdl S.P) ≤ S.m.a.G.midFldGt {d | S.P.N - 2 * Fintype.card (WCP.inrE dep) ≤ ∑ β, S.comapA d β} := by
  refine (S.m.liftLeComap _ S.P.msSetSr3).trans (S.m.a.G.sSubLe ?_)
  rintro d ⟨ω, ⟨⟨-, hO⟩, hvAux, -⟩, hy⟩ -
  have hN : S.P.N ≤ ∑ β, (ω β).2 := hO.resolve_left fun ⟨β, h⟩ => (hvAux β).2.not_ge h
  have one : ∀ β, (ω β).2 ≤ S.comapA d β + 2 := fun β => by
    have h₁ : (ω β).1 + (ω β).2 < S.P.A + S.P.Δ := (hvAux β).2
    have h₂ : S.P.A + S.P.Δ - (ω β).1 - S.comapA d β ≤ 2 := (abs_le.1 (hy β)).2
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  rw [Set.mem_setOf_eq, sub_le_iff_le_add]
  simpa only [mul_comm] using hN.trans all
variable {S}
/-- 改写后证明S.MatAlg。 -/
theorem MatAlg.mul {s s' : WCP.inrE dep → ℕ} {f g} (h : S.MatAlg s f) (h' : S.MatAlg s' g) : S.MatAlg (s + s') (f * g) :=
  fun d => by rw [mul_assoc, h', ← mul_assoc, h, mul_assoc, add_assoc, ← smul_add, add_comm s' s]
/-- 由hneSuppLe推出S.oneLeVal的上界。 -/
theorem MatAlg.oneLeVal {s : WCP.inrE dep → ℕ} {f} (h : S.MatAlg s f) (t : WCP.inrE dep → ℕ) :
    (S.oneLeVal t).sub3 f ≤ S.oneLeVal (t + s) :=
  RestrictRight.hneSuppLe _ h fun _ hd => (S.integralBoundIff_8 s).2 hd
/-- 用归纳法证明S.MatAlg。 -/
theorem submSpanInduction_10 {s : WCP.ProjH dep} {f} (h : f ∈ WCP.sm196 S.p (midCl S.p) S.ddA S.m.a.T s) : S.MatAlg s f := by
  intro d
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show WCP.domDeg S.p I = S.p ^ S.ddA • (s : WCP.inrE dep → ℕ) from funext hI]
    exact S.m.a.hMulEqAdd_2 I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]
/-- 改写后证明S.MatAlg。 -/
private theorem matrixAux_225 : S.MatAlg 0 1 := fun d => by rw [smul_zero, add_zero, one_mul, mul_one]
/-- 用归纳法证明S.MatAlg。 -/
private theorem MatAlg.pow {s : WCP.inrE dep → ℕ} {f} (h : S.MatAlg s f) (n : ℕ) : S.MatAlg (n • s) (f ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact matrixAux_225
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
/-- 由mulEqZero13推出乘积为零。 -/
private theorem MatAlg.integralBoundEqZero {s a : WCP.inrE dep → ℕ} {f} (h : S.MatAlg s f) (hNeA : s ≠ a) (t : WCP.inrE dep → ℕ) :
    S.m.a.G.degMinpoly (S.intBd (t + a)) * f * S.m.a.G.degMinpoly (S.intBd t) = 0 :=
  RestrictRight.mulEqZero13 _ h fun _ hd hd' =>
    hNeA (add_left_cancel (S.tEq_25 ((S.integralBoundIff_8 s).2 hd) hd'))
variable (S)
/-- 用归纳法证明S.MatAlg。 -/
theorem mvPolyMonomial_2 (a : WCP.ProjH dep) : S.MatAlg a (S.h.μ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction with
  | zero => exact (map_one S.h.μ).symm ▸ matrixAux_225
  | single_add β n a _ _ ih =>
    rw [add_comm, MvPolynomial.monomial_add_single, map_mul, map_pow, Finsupp.coe_add, ← Finsupp.smul_single_one,
      Finsupp.coe_smul]
    exact ih.mul ((submSpanInduction_10 (S.h.lift.intMem β)).pow n)
/-- 由定义得S.m.a.G.midFldGt的上界。 -/
theorem depSubm_2 {Q : (WCP.inrE dep → ℕ) → Prop} {f} (h : f ∈ WCP.iteratedPreimage S.p (midCl S.p) (dep := WCP.elimInrDep dep) S.m.a.T Q)
    (H : Set (WCP.inrE dep → ℕ)) :
    (S.m.a.G.midFldGt H).sub3 f ≤ S.m.a.G.midFldGt {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := RestrictRight.submSubalgEnd _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact RestrictRight.hneSuppLe _ (S.m.a.hMulEqAdd_2 I) fun d hd => ⟨d, hd, _, hI, rfl⟩
/-- 改写后证明属于给定集合。 -/
private theorem lead (a : WCP.ProjH dep) {U : Submodule (midCl S.p) S.m.N.toSMS.saEnd}
    (hU : ∀ s : WCP.ProjH dep, (∀ ω, WCP.finsuppWt S.p ω s = WCP.finsuppWt S.p ω a) → WCP.affHt S.p a < WCP.affHt S.p s →
      ∀ f, S.MatAlg s f → f ∈ U) :
    S.h.ϱ (MvPolynomial.monomial a 1) - S.h.μ (MvPolynomial.monomial a 1) ∈ U := by
  have h := S.h.lift.lead a Finset.univ.toList (Finset.nodup_toList _) fun β => by simp
  rw [← RestrictRight.monomialEqUniv] at h
  refine (iSup₂_le fun s hs f hf => hU s (RestrictRight.finsuppWtE hs.1) hs.2 f (submSpanInduction_10 hf) : _ ≤ U) h
/-- 由定义得S.oneLeVal的上界。 -/
theorem mvPolyLeDep (a : WCP.ProjH dep) (t : WCP.inrE dep → ℕ) : (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
    S.m.a.G.midFldGt {d | ∃ s : WCP.ProjH dep, (∀ ω, WCP.finsuppWt S.p ω s = WCP.finsuppWt S.p ω a) ∧ d ∈ S.intBd (t + s)} := by
  have one : ∀ s : WCP.ProjH dep, (∀ ω, WCP.finsuppWt S.p ω s = WCP.finsuppWt S.p ω a) → ∀ f, S.MatAlg s f → f ∈ RestrictRight.submSubalgEnd (S.oneLeVal t)
      (S.m.a.G.midFldGt {d | ∃ s : WCP.ProjH dep, (∀ ω, WCP.finsuppWt S.p ω s = WCP.finsuppWt S.p ω a) ∧ d ∈ S.intBd (t + s)}) :=
    fun s hs f hf => (hf.oneLeVal t).trans (S.m.a.G.sSubLe fun d hd _ => ⟨s, hs, hd⟩)
  exact (Submodule.sub_mem_iff_left _ (one a (fun _ => rfl) _ (S.mvPolyMonomial_2 a))).1 (S.lead a fun s hs _ => one s hs)
/-- 改写后证明乘积恒等式。 -/
theorem integralBoundEqMvPoly (a : WCP.ProjH dep) (t : WCP.inrE dep → ℕ) :
    S.m.a.G.degMinpoly (S.intBd (t + a)) * S.h.ϱ (MvPolynomial.monomial a 1) * S.m.a.G.degMinpoly (S.intBd t) =
      S.h.μ (MvPolynomial.monomial a 1) * S.m.a.G.degMinpoly (S.intBd t) := by
  have h := S.lead a (U := RestrictRight.sm89 (S.m.a.G.degMinpoly (S.intBd (t + a))) (S.m.a.G.degMinpoly (S.intBd t)))
    fun s _ hs f hf => hf.integralBoundEqZero (fun e => hs.ne (by rw [DFunLike.coe_injective e])) t
  rw [RestrictRight.submIffMul_2, mul_sub, sub_mul, sub_eq_zero] at h
  exact h.trans (RestrictRight.mul224 _ (S.mvPolyMonomial_2 a) fun _ hd => (S.integralBoundIff_8 a).2 hd)
/-- 改写后证明乘积为零。 -/
theorem integralBoundEqZero_3 {a a' : WCP.ProjH dep} (hNeA : a' ≠ a) (h : WCP.affHt S.p a ≤ WCP.affHt S.p a') (t : WCP.inrE dep → ℕ) :
    S.m.a.G.degMinpoly (S.intBd (t + a)) * S.h.ϱ (MvPolynomial.monomial a' 1) * S.m.a.G.degMinpoly (S.intBd t) = 0 := by
  have one : ∀ s : WCP.ProjH dep, s ≠ a → ∀ f, S.MatAlg s f →
      f ∈ RestrictRight.sm89 (S.m.a.G.degMinpoly (S.intBd (t + a))) (S.m.a.G.degMinpoly (S.intBd t)) :=
    fun s hs f hf => hf.integralBoundEqZero (fun e => hs (DFunLike.coe_injective e)) t
  exact (Submodule.sub_mem_iff_left _ (one a' hNeA _ (S.mvPolyMonomial_2 a'))).1
    (S.lead a' fun s _ hs => one s fun e => (h.trans_lt hs).ne (by rw [e]))
/-- 逐点定义top。 -/
private def top : WCP.ProjH dep := Finsupp.equivFunOnFinite.symm fun β => S.p ^ β.1.2 * S.submAux_35
/-- 改写后证明基数恒等式。 -/
private theorem idealEqRH : S.cardEqLinMap = Sub.sub18 (S.h.μ (MvPolynomial.monomial S.top 1)) ⊥ := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl
/-- 改写后证明Sub.sub18的上界。 -/
theorem subBound_14 {a : WCP.ProjH dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.submAux_35) :
    Sub.sub18 (S.h.μ (MvPolynomial.monomial a 1)) ⊥ ≤ S.cardEqLinMap := by
  have e : (MvPolynomial.monomial S.top 1 : WCP.psIdl (midCl S.p) dep) =
      MvPolynomial.monomial (S.top - a) 1 * MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le (show a ≤ S.top from h)]
  rw [S.idealEqRH, e, map_mul, ← (Sub.galConnectionSub _).le_iff_le, Sub.mul15,
    le_bot_iff.1 ((Sub.galConnectionSub _).l_u_le ⊥), Sub.subEqBot5]
/-- 由S.idealEqRH推出S.m.a.G.IsLocalIdeal。 -/
theorem sub79 : S.m.a.G.IsLocalIdeal S.cardEqLinMap := S.idealEqRH ▸ S.m.a.G.sub79 (S.mvPolyMonomial_2 S.top)
end ResidueParameter
end APF.PPM.WittGeo
end
end

/- P.M19143 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMin
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
omit [DecidableEq ι] in
/-- 改写后证明属于pts。 -/
theorem ptsIff {p : ℕ} {N : ℝ} {a : WCP.ProjH dep} :
    a ∈ pts (fun β : WCP.inrE dep => (p : ℝ) ^ β.1.2) 0 0 N ↔ WCP.finsuppWt p 1 a < N := by
  rw [sum100]
  refine ⟨fun h => h.2.1, fun h => ⟨fun β => by positivity, h, ?_⟩⟩
  simp
/-- 用外延性验证CoeffEvalCond恒等式。 -/
theorem coeffCondEq {B : Type} [Fintype B] {c : ℝ} (hc : 0 ≤ c) (N : ℝ) : CoeffEvalCond (0 : B → ℝ) c N = coeffCond B N := by
  ext x
  simp [coeffCond, CoeffEvalCond, hc]
variable (S : ResidueParameter dep)
/-- 由one_le_pow₀推出幂的上界。 -/
theorem oneLeLam (β : WCP.inrE dep) : (1 : ℝ) ≤ (S.p : ℝ) ^ β.1.2 :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)
/-- 由多项式不等式推出S.P.ε至多为一。 -/
theorem oneBound_44 : S.P.ε ≤ 1 := by
  have h := S.ok.cardDepLe
  have hb : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  nlinarith [S.ok.ε_pos]
/-- 由多项式不等式推出基数的上界。 -/
theorem cardBound_79 : Fintype.card (WCP.inrE dep) * S.P.ε ≤ 1 / 100 := by
  nlinarith [S.ok.cardDepLe, S.ok.ε_pos]
/-- 由多项式不等式推出系数的上界。 -/
theorem volumeLeAnalyticAt : S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤ 2 * S.X.analyticAtA S.P := by
  have h := (abs_le.1 S.analyticAtLeCard).1
  have h₀ : 0 ≤ S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N) := mul_nonneg S.ok.r_pos.le measureReal_nonneg
  have h₁ := mul_le_mul_of_nonneg_right (cardBound_79 S) h₀
  nlinarith
/-- 由多项式不等式推出所需的C存在。 -/
theorem depNonneg (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : ResidueParameter dep,
    S.elimInrDep_6 * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤
        (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
      ((pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
        S.elimInrDep_6 * ((1 + C * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N)) := by
  obtain ⟨C, hC, evalBd⟩ := volumeBound_2 (WCP.inrE dep)
  set b : ℝ := ((Fintype.card (WCP.inrE dep) : ℕ) : ℝ)
  have hb0Aux : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * b, mul_nonneg hC hb0Aux, fun S => ⟨volumeLePts (oneLeLam S) (fun _ => le_rfl) 0 _, ?_⟩⟩
  have hN := S.valPos7
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.variableChangeEq ▸ S.factorialBoundValuePosLe
  have isIntAdj72 : b / S.P.N ≤ b * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have hCardEqBy_51 : b ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (isIntAdj72.trans (cardBound_79 S))
    linarith
  refine (ptsLeVolume (oneLeLam S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [coeffCondEq (by positivity)]
  refine mul_le_mul_of_nonneg_left ((evalBd _ _ hN hb0Aux hCardEqBy_51).1.trans ?_) S.valuePos_41.le
  rw [mul_assoc]
  gcongr
/-- 由多项式不等式推出所需的C存在。 -/
theorem depNonneg_2 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : ResidueParameter dep, ∃ V' : ℝ,
    S.elimInrDep_6 * V' ≤ (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0
        (S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
      V' ≤ volume.real (coeffCond (WCP.inrE dep) S.P.N) ∧ (1 - C * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤ V' := by
  obtain ⟨C, hC, evalBd⟩ := volumeBound_2 (WCP.inrE dep)
  set b : ℝ := ((Fintype.card (WCP.inrE dep) : ℕ) : ℝ)
  have hb0Aux : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * (8 * b), by positivity, fun S => ?_⟩
  set s := 4 * b * S.P.Δ with hs
  have hN := S.valPos7
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.variableChangeEq]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [cardBound_79 S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (coeffCond (WCP.inrE dep) (S.P.N - s)) ≤ volume.real (coeffCond (WCP.inrE dep) S.P.N) :=
    volumeBound le_rfl (by linarith)
  refine ⟨volume.real (coeffCond (WCP.inrE dep) (S.P.N - s)), volumeLePts (oneLeLam S) (fun _ => le_rfl) 0 _,
    measureReal_nonneg, hle, ?_⟩
  have h := (evalBd _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : C * (s / (S.P.N - s)) * volume.real (coeffCond (WCP.inrE dep) (S.P.N - s)) ≤
      C * (8 * b * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N) := by gcongr
  linarith
end APF.PPM.WittGeo.ProbabilityMin
end
end

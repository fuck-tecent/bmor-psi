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

/- P.M41166 -/
/- 将算术次数与按素数对数加权的局部秩比较。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace CastSeparable
/-- 清分母后证明幂的上界。 -/
private theorem powBoundAux_274 {β B a ϱ ε t : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (hLamBd3 : 0 < ϱ) (hε : 0 ≤ ε) {Λ : ℝ} (hΛ : Λ = 2 * β * a / ϱ) (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have hValuePos_27 : 0 < β := one_pos.trans_le hβ
  have hValueNonneg_39 : 0 < Λ := by rw [hΛ]; positivity
  have hs : √(ε / Λ) ^ 2 = ε / Λ := Real.sq_sqrt (by positivity)
  have s0 := Real.sqrt_nonneg (ε / Λ)
  set s := √(ε / Λ)
  have mvP4 : B * a * t ≤ β ^ 2 * a * (2 * a / Λ + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * a * t) ^ 2 = B ^ 2 * a ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * a ^ 2 * (B * (2 * a / Λ + 8 * s) ^ 2) := by gcongr
      _ = B ^ 3 * (a * (2 * a / Λ + 8 * s)) ^ 2 := by ring
      _ = _ := by rw [← hB]; ring
  have first : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by rw [hΛ]; field_simp
  have second : β ^ 2 * a * (2 * a / Λ) = β * a * ϱ := by rw [hΛ]; field_simp
  have analyticAtEqEval : β ^ 2 * a * (8 * s) ≤ β * a * ϱ + 8 * (β ^ 2 * ε) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : (β ^ 2 * a * (8 * s)) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, mul_pow 8, hs, hΛ]; field_simp; ring
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have : ε ≤ β ^ 2 * ε := le_mul_of_one_le_left hε (one_le_pow₀ hβ)
  linarith
/-- 由多项式不等式推出对数的上界。 -/
private theorem logBound_98 {R B a : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) (ha : 1 ≤ a) :
    Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ 4 * Real.log (2 + R * B * a) := by
  have one : 1 ≤ B * a ^ 2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ ha)
  have low : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have high : (⌈2 * B * a ^ 2⌉₊ : ℝ) ≤ 3 * (B * a ^ 2) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * B * a ^ 2 by positivity)]
  have t0 : 0 ≤ R * B * a := by positivity
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
  refine Real.log_le_log (mul_pos (by positivity) (by linarith)) ?_
  calc 2 * R * ⌈2 * B * a ^ 2⌉₊ ≤ 2 * R * (3 * (B * a ^ 2)) := by gcongr
    _ = 6 * (R * B * a ^ 2) * 1 := by ring
    _ ≤ 6 * (R * B * a ^ 2) * (R * B) := by gcongr; exact one_le_mul_of_one_le_of_one_le hR hB
    _ = 6 * (R * B * a) ^ 2 := by ring
    _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [pow_nonneg t0 2, pow_nonneg t0 3, pow_nonneg t0 4]
/-- 改写后证明StepLog。 -/
private theorem inlInrCastPos {K : Type} [Field K] {M : FMS.{0} K} {y : M.F} {R N : ℕ} (hN : 0 < N)
    (h : BinFm.IntStep y R) : StepLog y (N : ℝ)⁻¹ R := by
  refine ⟨fun a => ?_, (suppMonomialIff.2 h).2⟩
  have inlInr_2 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have statement_eq_proof_type : ⌈(⌈a * N⌉ : ℝ) / N⌉ = ⌈a⌉ := eq_of_forall_ge_iff fun k => by
    rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ inlInr_2, ← Int.cast_natCast, ← Int.cast_mul, Int.cast_le, Int.ceil_le,
      Int.cast_mul, Int.cast_natCast, mul_le_mul_iff_left₀ inlInr_2]
  rw [h.1 a, h.1 (_ * _), div_inv_eq_mul, inv_mul_eq_div, statement_eq_proof_type]
variable {A : AGG} (d : ArakDeg A) (ν : A.CharZeroInj) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y : A.M.F}
/-- 清分母后证明d.suppLog的上界。 -/
private theorem logBound_112 [NeZero B] {I : Fin B → Finset MAI} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjLeSm (coordPart (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (size_le : ∀ i, size ν c i ≤ a)
    {C β : ℝ} (hC : d.LogLog C) (C0 : 0 ≤ C) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (hBBound_13 : β ≤ B) (ha : 1 ≤ a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (xEqZero : A.IsFinGenerated y) (hy : BinFm.IntStep y R) :
    -d.suppLog ν y ≤ 3 * β * a * radius y.negShift + (18 * C + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have B1A : (1 : ℝ) ≤ B := hβ.trans hBBound_13
  have hLogBoundEq := logBound_98 hR B1A ha
  have mulReal : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (le_add_of_nonneg_right (by positivity)))
  have hPowEqLeCeil_4 : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have hN : 0 < ⌈2 * B * a ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2 * B * a ^ 2⌉₊
  set L := Real.log (2 + R * B * a)
  have submoduleMatrix : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have range : ((R * N : ℕ) : ℝ) * (N : ℝ)⁻¹ = R := by push_cast; field_simp
  have y0A := valNN y.negShift
  set ϱ := radius y.negShift + a⁻¹ with hLamBd3
  have hMulEqFieldSimp_5 : a * ϱ = a * radius y.negShift + 1 := by rw [hLamBd3]; field_simp
  have hSizeLe : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have hValueNonneg_39 : 0 < Λ := by positivity
  have hMulEqBy_6 : Λ * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity), hΛ, div_le_iff₀ hSizeLe]
    calc 2 * β * a = 2 * β * a * 1 := by ring
      _ ≤ 2 * B * a * (a * ϱ) := by gcongr; rw [hMulEqFieldSimp_5]; exact le_add_of_nonneg_left (by positivity)
      _ = 2 * B * a ^ 2 * ϱ := by ring
      _ ≤ N * ϱ := by gcongr
  obtain ⟨t, ht, le⟩ := ptsLeEval d ν c hI fixed size_le (z := y) (ε := (2 * C + 3) * R * L) (r := R * N) hC
    (δ := (N : ℝ)⁻¹) (by positivity) hValueNonneg_39 (by positivity) (by rw [range]; exact (inv_le_one_of_one_le₀ submoduleMatrix).trans hR)
    (by
      rw [range, div_inv_eq_mul]
      have := mul_le_mul_of_nonneg_left hLogBoundEq (show 0 ≤ C * R by positivity)
      have := mul_le_mul_of_nonneg_left hMulEqBy_6 (show (0 : ℝ) ≤ R by positivity)
      have := mul_le_mul_of_nonneg_left mulReal (show (0 : ℝ) ≤ R by positivity)
      linarith)
    ⟨xEqZero, by rw [range]; exact inlInrCastPos hN hy⟩
  have total := powBoundAux_274 hβ hB (by positivity) hSizeLe (by positivity) hΛ ht
  have penalty : Λ / 2 * radius y.negShift ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr; exact le_add_of_nonneg_right (by positivity)
  have sumSm2 : β * 1 * 1 * (1 / 2) ≤ β * β * R * L := by gcongr
  have split : β * (a * ϱ) = β * (a * radius y.negShift + 1) := by rw [hMulEqFieldSimp_5]
  linarith
/-- 借助单调性证明d.suppLog的上界。 -/
private theorem mulBoundAux_70 [NeZero B] (size_le : ∀ i, size ν c i ≤ a) {R : ℕ} (small : a ≤ 1 ∨ R = 0)
    (xEqZero : A.IsFinGenerated y) (hy : BinFm.IntStep y R) : -d.suppLog ν y ≤ B * R := by
  have a0 : 0 ≤ a := (szNonneg ν c 0).trans (size_le 0)
  have le := suppLeMul d ν c size_le .univ xEqZero
  have range := rBd7 (matE7 A) R.cast_nonneg (suppMonomialIff.2 hy)
  rw [univEqRk] at le
  refine le.trans ((mul_le_mul_of_nonneg_left range (by positivity)).trans ?_)
  rcases small with h | rfl
  · calc B * a * R ≤ B * 1 * R := by gcongr
      _ = B * R := by ring
  · simp
/-- 分情形证明d.suppLog的上界。 -/
private theorem bound [NeZero B] {I : Fin B → Finset MAI} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjLeSm (coordPart (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (size_le : ∀ i, size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.LogLog C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (xEqZero : A.IsFinGenerated y)
    (hy : BinFm.IntStep y R) : -d.suppLog ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * radius y.negShift + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
  have a0 : 0 ≤ a := (szNonneg ν c 0).trans (size_le 0)
  have B1A : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.one_le
  have hβ : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow B1A (by norm_num)
  have hBBound_13 : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le B1A (by norm_num : 3 / 4 ≤ (1 : ℝ))
  have hPowEqBy_3 : B ≤ (B : ℝ) ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le B1A (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have two : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg]; norm_num
  have four : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = B ^ 3 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg, ← Real.rpow_natCast]; norm_num
  have mulReal : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (le_add_of_nonneg_right (by positivity)))
  have y0A := valNN y.negShift
  have C2Core : 2 ≤ C := by linarith
  rw [two] at hPowEqBy_3 ⊢
  set β := (B : ℝ) ^ (3 / 4 : ℝ)
  by_cases small : a ≤ 1 ∨ R = 0
  · calc -d.suppLog ν y ≤ B * R := mulBoundAux_70 d ν c size_le small xEqZero hy
      _ = 2 * B * R * (1 / 2) := by ring
      _ ≤ C * β ^ 2 * R * Real.log (2 + R * B * a) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · push Not at small
    refine (logBound_112 d ν c hI fixed size_le hC₀ C0 hβ four hBBound_13 small.1.le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 small.2) xEqZero hy).trans ?_
    gcongr
    norm_num
end CastSeparable
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)
/-- 沿滤子验证d.SgPrimes。 -/
theorem atTopAux_11 : ∀ᶠ C in atTop, d.SgPrimes C := by
  obtain ⟨C₀, box, C0⟩ := (d.mes4.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (18 * C₀ + 33)] with C hC B I g ν c a hI fixed size_le y R xEqZero hy
  have : NeZero B := ⟨(c ⟨2, Nat.prime_two⟩).pos.ne'⟩
  rw [← CastSeparable.suppLogE d ν g⁻¹ xEqZero, ← CastSeparable.isoEqEq3 g⁻¹ y]
  refine CastSeparable.bound d _ c hI (fun ℓ hℓ h hh => ?_) (fun i => (CastSeparable.sz4 ν c g⁻¹ i).trans_le (size_le i)) box C0 hC
    (xEqZero.valStrictBd g⁻¹) (suppMonomialIff.1 (CastSeparable.actApp2 g⁻¹ (suppMonomialIff.2 hy)))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul, fixed ℓ hℓ h hh]
end ArakDeg
end APF
end
end

/- P.M46329 -/
/- 通过矩阵描述子模序列，比较其秩与极限。 -/
section
open Set
open scoped NNReal
noncomputable section
namespace APF.GeoPlace.InfSupAssocOfLeSupMem
open CSys CSys.ClCmp
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏) {z z' : L2F 𝔏}
/-- 由v.pure推出属于v.T.C。 -/
theorem mvPNeIsHom (S : 𝔏) : v.realize S ∈ v.T.C Unit := (v.pure S).1
/-- 由nId推出v.realize的上界。 -/
theorem subMonoLe (S : 𝔏) : v.realize S ≤ v.T.o := nId v.T.o ▸ (v.pure S).2.1
/-- 由v.T.L_le_C推出属于v.T.C。 -/
theorem realizeFiltration_mem (z : L2F 𝔏) : (v.realizeFiltration z).pt.1 ∈ v.T.C Unit := v.T.L_le_C _ (v.realizeFiltration z).pt.2
/-- 由le推出v.realize的上界。 -/
theorem grpOverBound_10 (hz : (range z.step).Finite) (c : ℝ) : v.realize (z.step c) ≤ v.T.scale c (v.realizeFiltration z).pt.1 := by
  have le := (monotoneA c (v.T.scaleC _ _ (mvPNeIsHom v _)) (realizeFiltration_mem v z)).2 ((v.isLUB_realizeFilt z hz).1 (mem_range_self c))
  rwa [EvalNeZero.equiv7 _ _ (mvPNeIsHom v _), add_neg_cancel, sId (mvPNeIsHom v _)] at le
/-- 改写后证明所需的M存在。 -/
theorem grpOverBound_3 (hz : (range z.step).Finite) (c M₀ : ℝ) :
    ∃ M ≥ M₀, (v.realizeFiltration z).pt.1 ≤ v.T.scale (-M) (v.realize (z.step c)) ⊔ v.T.scale (-c) v.T.o := by
  have hs := L2F.stepA2 hz
  obtain ⟨R, -, -, top⟩ := hs.filterLePow
  refine ⟨max M₀ R, le_max_left _ _, (v.isLUB_realizeFilt z hz).2 (forall_mem_range.2 fun β => ?_)⟩
  rcases le_total β c with h₁ | h₁
  · exact (((monotoneA _ (mvPNeIsHom v _) CSys.lubMem).2 (subMonoLe v _)).trans
      (subNonnegLe (neg_le_neg h₁) CSys.lubMem)).trans le_sup_right
  rcases le_total β R with h₂ | h₂
  · exact (((monotoneA _ (mvPNeIsHom v _) (mvPNeIsHom v _)).2 (v.realize.monotone (hs.anti h₁))).trans
      (subNonnegLe (neg_le_neg (h₂.trans (le_max_right _ _))) (mvPNeIsHom v _))).trans le_sup_left
  · rw [top β h₂, v.subEqBot, subEqBot4]
    exact bot_le
/-- 整理多项式得交的上界。 -/
theorem grpOverBound_11 (hz : (range z.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    v.T.o ⊓ v.T.scale c (v.realizeFiltration z).pt.1 ≤ v.T.subA φ (v.realize (z.step (c - φ))) := by
  obtain ⟨M, hM, le⟩ := grpOverBound_3 v hz (c - φ) c
  set S := v.realize (z.step (c - φ))
  have hS : S ∈ v.T.C Unit := mvPNeIsHom v _
  have ho : v.T.o ∈ v.T.C Unit := CSys.lubMem
  have exMatFull := (monotoneA c (realizeFiltration_mem v z) ((v.T.C Unit).sup_mem (v.T.scaleC _ _ hS) (v.T.scaleC _ _ ho))).2 le
  rw [supMemHSEq _ (v.T.scaleC _ _ hS) (v.T.scaleC _ _ ho), EvalNeZero.equiv7 _ _ hS, EvalNeZero.equiv7 _ _ ho,
    show c + -M = -(M - c) by ring, show c + -(c - φ) = φ by ring] at exMatFull
  have pure := pureNonnegEq (v.pure (z.step (c - φ))) (sub_nonneg.2 hM)
  rw [neg_zero, sId ho, sId hS] at pure
  refine (inf_le_inf_left _ exMatFull).trans_eq ?_
  rw [← inf_sup_assoc_of_le _ (v.T.scale_le φ hφ _ ho), inf_comm, pure, subA, nId]
/-- 逐步推得差的上界。 -/
theorem relLeDist_4 (hz : (range z.step).Finite) (hz' : (range z'.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    (v.T.rel (v.realize (z.step c)) (v.T.subA φ (v.realize (z'.step (c - φ))))).toReal ≤ dist (v.realizeFiltration z) (v.realizeFiltration z') := by
  refine le_trans (ENNReal.toReal_mono (v.T.toLatSys.relNe (v.realizeFiltration z).pt (v.realizeFiltration z').pt) ?_) (relLeDist2 _ _)
  calc v.T.rel (v.realize (z.step c)) (v.T.subA φ (v.realize (z'.step (c - φ))))
      ≤ v.T.rel (v.realize (z.step c)) (v.realize (z.step c) ⊓ v.T.scale c (v.realizeFiltration z').pt.1) :=
        v.T.relBd _ ((inf_le_inf_right _ (subMonoLe v _)).trans (grpOverBound_11 v hz' c hφ))
    _ = v.T.rel (v.realize (z.step c)) (v.T.scale c (v.realizeFiltration z').pt.1) := v.T.rel_inf _ _
    _ ≤ v.T.rel (v.T.scale c (v.realizeFiltration z).pt.1) (v.T.scale c (v.realizeFiltration z').pt.1) := v.T.relBd3 (grpOverBound_10 v hz c) _
    _ = v.T.rel (v.realizeFiltration z).pt.1 (v.realizeFiltration z').pt.1 := relEqReal c (realizeFiltration_mem v z) (realizeFiltration_mem v z')
end APF.GeoPlace.InfSupAssocOfLeSupMem
end
end

/- P.M11889 -/
/- 将算术次数与按素数对数加权的局部秩比较。 -/
section
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) {y z : A.M.F} {δ R : ℝ}
/-- 由多项式不等式推出d.InlBd。 -/
theorem finInlBound {C : ℝ} (hC : (3 + 4 * √gsRealA) * Real.pi ≤ C) :
    d.InlBd C := by
  intro x δ θ hδ a hx
  have fin : A.IsFinGenerated (((A.F x).discretize δ θ hδ).truncate a) := by
    refine ⟨L2F.rangeInlBd _ θ hδ a, fun b => ?_⟩
    rw [L2F.stepE]
    split_ifs
    exacts [sub24, smsGen ⟨x, _, hx, rfl⟩, sub21]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.normNonneg hδ
  have bound : ∀ b, -d.deg ((((A.F x).discretize δ θ hδ).truncate a).step b) ≤
      (3 + 4 * √gsRealA) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [L2F.stepE]
    split_ifs
    · rw [d.degEqZero2, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toGsGeo.stepEqNorm hx]
      refine binLeReal x.normNonneg hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.degEqZero, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.intgGtDeg fin).neg
      ((intgGtPow hs).const_mul _) bound
  rw [integral_const_mul, intEqMul hs] at le
  rw [D, ← integral_neg, (A.toGsGeo.normE hx).2]
  exact le.trans (by nlinarith)
/-- 由线性关系推出d.LogLog。 -/
theorem degLog_3 {C : ℝ} (hC : 96 ≤ C) : d.LogLog C := by
  intro y z δ R hδ hR xEqZero sr8 hy hz
  have h := d.stepBd10 hδ hR xEqZero sr8 hy hz d.deg d.degEqZero d.degEqZero2 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.degBd hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [primesLog, D]
  linarith
end ArakDeg
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A)
/-- 借助单调性证明对数的上界。 -/
private theorem logBound_121 {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr
/-- 由线性关系推出d.Log6。 -/
theorem logBound_58 {C : ℝ} (hC : 90 ≤ C) : d.Log6 C := by
  intro k E ν e he
  linarith [RedEmptyLeft.logBd59 E d ν he, logBound_121 hC E.H e]
/-- 由线性关系推出属于A.localDefect。 -/
private theorem logBound_49 {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : SuppDeg A k) (hR : 1 ≤ E.sumR) {e : ℕ}
    (he : e ≤ 2 * E.sumR + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.localDefect P (RedEmptyLeft.generalAdj E e) (RedEmptyLeft.numSpan E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := by
  have law := RedEmptyLeft.logLeDeg E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (finA E.toData E.fin e), logBound_121 hC E.H E.sumR]
/-- 由线性关系推出d.LogDeg。 -/
theorem eNNRealToRealNonneg {C : ℝ} (hC : 90 ≤ C) : d.LogDeg C := by
  intro k E e he hR
  refine ⟨?_, fun P => A.localDefect P (RedEmptyLeft.generalAdj E e) (RedEmptyLeft.numSpan E e), fun _ =>
      ENNReal.toReal_nonneg,
    d.logBound_49 hC E hR he, fun P E' h => RedEmptyLeft.subBd10 E d h e⟩
  have law := RedEmptyLeft.logLeDeg E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [logBound_121 hC E.H E.sumR]
/-- 由整数约束推出d.EvalPrimes。 -/
theorem hpSumLeSum {C : ℝ} (hC : 90 ≤ C) :
    d.EvalPrimes C := by
  intro k E
  refine ⟨RedEmptyLeft.evalA2 E, RedEmptyLeft.evalNonnegA E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => RedEmptyLeft.powEqEval E h hp hp', fun p hp =>
        RedEmptyLeft.dist31 E h hp⟩⟩
  have powNeZero := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (RedEmptyLeft.evalLeRange E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at powNeZero
  rw [Finset.sum_comm] at powNeZero
  refine powNeZero.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj =>
      d.logBound_49 hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
end ArakDeg
end APF
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (finInlBound)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (degLog_3)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (logBound_58)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (eNNRealToRealNonneg)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (hpSumLeSum)
end Arithmetic.E.DoubleFactorialPiLeFour
end
end
end

/- P.M12066 -/
/- 将算术次数与按素数对数加权的局部秩比较。 -/
section
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) (C : ℝ)
/-- 验证对数非负。 -/
private theorem logNonneg_20 (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)
/-- 由线性关系推出d.PrimesIsCoprime。 -/
theorem mulLeMulOfNonnegRightMulNonneg {C : ℝ} (hC : 200 ≤ C) : d.PrimesIsCoprime C := by
  intro k E p ν 𝔓 hc hp hd hν
  have powLeAdd := mul_le_mul_of_nonneg_right hC
      (mul_nonneg (sq_nonneg (E.sumR : ℝ)) (logNonneg_20 E.sumR))
  refine ⟨?_, fun v hvAux h => ?_⟩
  · have sum := IsCoprimeInt.infLeHt d E ν hc hp hd hν (fun _ => 0) fun _ =>
        IsCoprimeInt.intLeStep d E hc hp
    rw [Finset.sum_const_zero] at sum
    simp only [padicLog]
    linarith
  · have sum := IsCoprimeInt.infLeHt d E ν hc hp hd hν _ fun _ => IsCoprimeInt.intLeStep2 d E hp hvAux h
    rw [IsCoprimeInt.rangeEqLog d (IsCoprimeInt.oneInfty E hp)] at sum
    simp only [padicLog]
    linarith
section CoprimeCardCond
variable {k : ℕ} (E : SuppDeg A k) {p : ℤ × ℤ}
/-- 改写后证明E.exIsFac的上界。 -/
private theorem natAbsLeLe (v : Fin k) (i j : Fin 2) : |E.exIsFac v i j| ≤ E.H := by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  exact (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.exIsFac v q.1 q.2).natAbs)
      (Finset.mem_univ (i, j))).trans
    (E.bound v)
/-- 用反证法证明E.H至少为一。 -/
private theorem oneBd4 (v : Fin k) : 1 ≤ E.H := by
  by_contra h
  have zero : E.exIsFac v = 0 := by
    ext i j
    exact abs_nonpos_iff.1 ((natAbsLeLe E v i j).trans (by omega))
  simpa [zero] using E.one v
/-- 由imp_right推出E.sumR恒等式。 -/
private theorem eqZeroOrPosImpRightLe : E.sumR = 0 ∨ (1 : ℝ) ≤ E.sumR ∧ (1 : ℝ) ≤ E.H := by
  refine E.sumR.eq_zero_or_pos.imp_right fun h => ?_
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨by exact_mod_cast h, by exact_mod_cast oneBd4 E v⟩
/-- 由线性关系推出乘积的上界。 -/
private theorem addLeMax_6 {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H)
    (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  have hH := (abs_nonneg a).trans ha
  have h₁ := mul_le_mul ha hb (abs_nonneg _) hH
  have h₂ := mul_le_mul hc he (abs_nonneg _) hH
  have h₃ := abs_add_le (a * b) (c * e)
  rw [abs_mul, abs_mul] at h₃
  linarith
/-- 由整数约束推出对数的上界。 -/
private theorem logBound_80 (hc : IsCoprime p.1 p.2) (hp : E.saMvP (atTopElim p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hN : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast IsCoprimeInt.oneLeMax2 hc
  have hH : (0 : ℝ) < E.H := by exact_mod_cast oneBd4 E v
  have le : |E.u v p| ≤ 2 * E.H * (max p.1.natAbs p.2.natAbs : ℕ) :=
    addLeMax_6 (natAbsLeLe E v 0 0) (by rw [← Int.natCast_natAbs]; omega) (natAbsLeLe E v 0 1)
      (by rw [← Int.natCast_natAbs]; omega)
  rw [ht, add_comm, ← Real.log_mul (by positivity) hN.ne']
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 (IsCoprimeInt.valNeZero23 E hp v)))
    (by simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_two] using
          (Int.cast_le (R := ℝ)).2 le)
/-- 由多项式不等式推出所需的D存在。 -/
private theorem mDvdD (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D :=
        fun v w h => by
  have ne : E.exIsFac v 0 0 * E.exIsFac w 0 1 - E.exIsFac v 0 1 * E.exIsFac w 0 0 ≠ 0 := fun e => E.pairwise_point_ne h <| by
    simp only [E.cast, matZ, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.1 e
  have le : |E.exIsFac v 0 0 * E.exIsFac w 0 1 - E.exIsFac v 0 1 * E.exIsFac w 0 0| ≤ (2 * E.H) ^ 2 := by
    have := addLeMax_6 (natAbsLeLe E v 0 0) (natAbsLeLe E w 0 1) (natAbsLeLe E v 0 1)
      ((abs_neg _).trans_le (natAbsLeLe E w 0 0))
    rw [mul_neg, ← sub_eq_add_neg] at this
    nlinarith
  refine ⟨_, ne, ?_, fun m => IsCoprimeInt.mDvdMul hc⟩
  rw [← Nat.cast_two (R := ℝ), ← Real.log_pow]
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) (by exact_mod_cast le)
/-- 由线性关系推出所需的Fin存在。 -/
private theorem primesLeInt (hc : IsCoprime p.1 p.2) (hp : E.saMvP (atTopElim p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ padicLog (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.logInt ℓ (E.u v p) y z ≤
        A.mvP4 (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (radius z.negShift * radius y.negShift) := by
  classical
  obtain ⟨𝔓, 𝔔, hd, h⟩ := IsCoprimeInt.primesLeInt (IsCoprimeInt.valNeZero23 E hp)
    (mul_nonneg zero_le_two (logNonneg_20 E.H)) (mDvdD E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨pairwise_disjoint_blocks, mem, lamBinEntropy_2⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (mem ℓ).2 (.inl hℓ), ?_, fun y z => ?_⟩
  · rw [← IsCoprimeInt.logE5 all, Finset.sum_union pairwise_disjoint_blocks, padicLog]
    linarith
  · have low := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔔 v) =>
        (neg_le_abs _).trans (IsCoprimeInt.padicLog2 ℓ (E.u v p) y z)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at low
    rw [mvPEqSum2 (IsCoprimeInt.valNeZero23 E hp v) y z _ all, Finset.sum_union pairwise_disjoint_blocks]
    linarith [mul_le_mul_of_nonneg_right lamBinEntropy_2 (mul_nonneg (valNN z.negShift) (valNN y.negShift))]
variable {d C} in
/-- 整理多项式得对数的上界。 -/
private theorem Log6.logLeMul_6 (h : d.Log6 C) (ν : CharZeroInj A) :
    -∑ v, d.suppLog ν (E.z v) - 4 * C * (E.sumR ^ 2 * Real.log (2 * E.H) + E.sumR ^ 2 * Real.log
        (2 * E.sumR)) ≤
      d.degSupp ν (E.sections (2 * E.sumR)) := by
  refine le_of_eq_of_le ?_ (h E ν _ le_rfl)
  rw [Finset.sum_neg_distrib, Nat.cast_mul, Nat.cast_two]
  rcases eqZeroOrPosImpRightLe E with h₀ | ⟨hR, hH⟩
  · simp [h₀]
  · rw [Real.log_mul (x := 2 * E.H) (by positivity) (by positivity)]
    ring
/-- 由线性关系推出和式的上界。 -/
private theorem sumBound_21 (hp : E.saMvP (atTopElim p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ)
    {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * radius (E.rHBd (atTopElim p)).negShift ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤
        t * (radius (E.rHBd (atTopElim p)) ^ 2 - E.sumR ^ 2) +
      (E.sumR + (E.rHBd (atTopElim p)).mom1) * ∑ v, (E.R v - (E.z v).mom1) * ln v := by
  have sumR : (E.sumR : ℝ) = k * R := by simp [BinFm.Data.sumR, hR]
  have inner : t * (E.sumR - (E.rHBd (atTopElim p)).mom1) - 2 * R * ∑ v, δ v ≤ ∑ v,
      (E.R v - (E.z v).mom1) * ln v := by
    rw [IsCoprimeInt.sum3 E hp, BinFm.Data.sumR, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (IsCoprimeInt.rBd5 (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (IsCoprimeInt.rBd5 (IsCoprimeInt.oneInfty E hp))
  have dualNum2 := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [L2F.pow3 (show totalRank (A.M.Sub Unit) = 1 from A.mass)]
  rw [sumR] at dualNum2 range ⊢
  linarith
end CoprimeCardCond
/-- 由多项式不等式推出d.IsCoprimeLog。 -/
theorem lowGam {C₁ C₂ C : ℝ} (gam : d.Log6 C₁) (h₁ : 0 ≤ C₁)
    (star : d.PrimesIsCoprime C₂) (h₂ : 0 ≤ C₂) (hC : 8 * C₁ + C₂ ≤ C) : d.IsCoprimeLog C := by
  intro k E p hc hp
  have low := gam.logLeMul_6 E (CharZeroInj.triv A)
  have main := (star E p (CharZeroInj.triv A) (fun _ => ∅) hc hp
      (fun _ _ _ => by simp) fun _ => by simp).1
  have height := mul_nonneg (Real.log_natCast_nonneg (max p.1.natAbs p.2.natAbs))
      (sq_nonneg (radius (E.rHBd (atTopElim p))))
  simp only [padicLog, Finset.sum_empty, mul_zero, Finset.sum_const_zero, trivE] at low main
  rw [← ht] at height
  rcases eqZeroOrPosImpRightLe E with h₀ | ⟨hR, hH⟩
  · simp only [h₀, Nat.cast_zero] at low main ⊢
    linarith
  have hLogEqLogLeLog_11 : Real.log (2 * E.H) ≤ Real.log (2 * E.H * E.sumR) :=
      Real.log_le_log (by positivity) (by nlinarith)
  have hLogEqLogLeLog_6 : Real.log (2 * E.sumR) ≤ Real.log (2 * E.H * E.sumR) :=
      Real.log_le_log (by positivity) (by nlinarith)
  have sq := sq_nonneg (E.sumR : ℝ)
  linarith [mul_le_mul_of_nonneg_left hLogEqLogLeLog_11 (mul_nonneg h₁ sq),
      mul_le_mul_of_nonneg_left hLogEqLogLeLog_6 (mul_nonneg h₁ sq),
    mul_le_mul_of_nonneg_left hLogEqLogLeLog_6 (mul_nonneg h₂ sq),
    mul_le_mul_of_nonneg_right hC (mul_nonneg sq ((logNonneg_20 E.sumR).trans hLogEqLogLeLog_6))]
/-- 由lowGam推出d.IsCoprimeLog。 -/
theorem arithLowGam {C : ℝ} (hC : 8 * 90 + 200 ≤ C) :
    d.IsCoprimeLog C :=
  lowGam d (gam := Arithmetic.E.DoubleFactorialPiLeFour.logBound_58 d (le_refl (90 : ℝ)))
      (h₁ := by norm_num) (star := mulLeMulOfNonnegRightMulNonneg d (le_refl (200 : ℝ)))
          (h₂ := by norm_num) hC
/-- 由线性关系推出对数的上界。 -/
private theorem logBound_110 {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C)
    (k R H : ℕ) :
    4 * C₁ * ((k * R : ℕ) ^ 2 * Real.log (2 * H) + (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ))) +
      C₂ * (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ)) + 10 * (k ^ 3 * R ^ 2 * Real.log (2 * H)) ≤
          log7 C k R H := by
  have expE : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rw [pow_succ _ 2, sq]
    exact_mod_cast Nat.mul_le_mul_right k (Nat.le_mul_self k)
  have X := mul_nonneg (sq_nonneg (R : ℝ)) (logNonneg_20 H)
  have Y := mul_nonneg (sq_nonneg ((k * R : ℕ) : ℝ)) (logNonneg_20 (k * R))
  have X' := mul_nonneg (pow_nonneg k.cast_nonneg 3) X
  rw [log7, mul_assoc 2 (k : ℝ)]
  rw [Nat.cast_mul] at Y ⊢
  linarith [mul_le_mul_of_nonneg_right hC X', mul_le_mul_of_nonneg_right hC Y, mul_nonneg h₂ X',
    mul_le_mul_of_nonneg_right expE (mul_nonneg h₁ X)]
/-- 分情形证明d.IsCoprimeSupp。 -/
theorem dataShare {C₁ C₂ C : ℝ} (gam : d.Log6 C₁) (h₁ : 0 ≤ C₁)
    (star : d.PrimesIsCoprime C₂) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) : d.IsCoprimeSupp C := by
  intro k E R p ν hR hc hp hν
  have sumR : E.sumR = k * R := by simp [BinFm.Data.sumR, hR]
  obtain ⟨𝔓, hd, share⟩ := primesLeInt E hc hp
  obtain ⟨fin, inf⟩ := star E p ν 𝔓 hc hp hd fun v =>
    Finset.disjoint_left.2 fun ℓ hℓ hDecEq => hν ℓ hDecEq v ((share v).1 ℓ hℓ)
  have low := gam.logLeMul_6 E ν
  have err := sumR ▸ logBound_110 h₁ h₂ hC k R E.H
  have hLogEqLogLeLog_11 := logNonneg_20 E.H
  have dualAux_3 : ∀ v, radius (E.z v).negShift * radius (E.rHBd (atTopElim p)).negShift ≤ k * R ^ 2 := fun v => by
    have := mul_le_mul (IsCoprimeInt.rBd2 (E.int v))
        (IsCoprimeInt.rBd2 (IsCoprimeInt.oneInfty E hp)) (valNN _) (by positivity)
    rw [hR, sumR, Nat.cast_mul] at this
    linarith
  have expIdentityMemSubalgebra : ∑ v, ∑ ℓ ∈ 𝔓 v, A.logInt ℓ (E.u v p) (E.rHBd (atTopElim p)) (E.z v) ≤
      ∑ v, A.mvP4 (E.u v p) (E.rHBd (atTopElim p)) (E.z v) + 2 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) := by
    refine (Finset.sum_le_sum fun v _ => ((share v).2.2 _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (dualAux_3 v) (by positivity)) _)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have mid : ∀ ln hMaxEq_3 : Fin k → ℝ, (∀ v, 0 ≤ hMaxEq_3 v) →
      (∀ v, ht p - hMaxEq_3 v ≤ Real.log |(E.u v p : ℝ)| + ln v) →
      ht p * radius (E.rHBd (atTopElim p)).negShift ^ 2 - 4 * k * R ^ 2 * ∑ v,
          hMaxEq_3 v - 8 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) ≤
        ht p * (radius (E.rHBd (atTopElim p)) ^ 2 - E.sumR ^ 2) + (E.sumR + (E.rHBd (atTopElim p)).mom1) *
          (∑ v, (E.R v - (E.z v).mom1) * padicLog (𝔓 v) (E.u v p) + ∑ v,
              (E.R v - (E.z v).mom1) * ln v) := by
    intro ln hMaxEq_3 pos h
    have := sumBound_21 E hp hR (ht p) (ln := fun v => padicLog (𝔓 v) (E.u v p) + ln v)
      (δ := fun v => hMaxEq_3 v + k * (2 * Real.log (2 * E.H)))
          (fun v => add_nonneg (pos v) (by positivity))
      fun v => by linarith [(share v).2.1, h v]
    simp only [mul_add (E.R _ - _ : ℝ), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have hMaxEq_3 : ∀ v, ht p - max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤ Real.log |(E.u v p : ℝ)| + 0 :=
      fun v => by
    linarith [le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0]
  refine ⟨?_, fun v => ?_, fun v₀ hvAux h => ?_⟩
  · have := mid (fun _ => 0) _ (fun v => le_max_right _ 0) hMaxEq_3
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at this
    linarith
  · have mvP4 := (le_abs_self _).trans (mvPLog (IsCoprimeInt.valNeZero23 E hp v) (E.rHBd (atTopElim p))
        (E.z v))
    have err := logBound_110 (C := C) le_rfl le_rfl (by linarith) k R E.H
    have expE : (k : ℝ) ≤ k ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero k
    have X := mul_nonneg (sq_nonneg (R : ℝ)) hLogEqLogLeLog_11
    linarith [mul_le_mul_of_nonneg_right (logBound_80 E hc hp v)
        (mul_nonneg (valNN (E.z v).negShift) (valNN (E.rHBd (atTopElim p)).negShift)),
      mul_le_mul_of_nonneg_left (dualAux_3 v) hLogEqLogLeLog_11, mul_le_mul_of_nonneg_right expE X,
      mul_nonneg (pow_nonneg k.cast_nonneg 3) X]
  ·
    have node : ht p = Real.log |(E.u v₀ p : ℝ)| + Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      have u : E.u v₀ p = p.1 := by simp [SuppDeg.u, hvAux]
      have h₁ : (p.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (u ▸ IsCoprimeInt.valNeZero23 E hp v₀)
      have h₂ : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
      simp [u, IsCoprimeInt.log15 h, Real.log_div h₂ h₁]
    have := mid (fun v => if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (fun v => if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0)
          (fun v => by positivity) fun v => by
        by_cases e : v = v₀
        · simp [e, node]
        · simpa only [ne_eq, e, not_false_eq_true, ite_true, ite_false] using hMaxEq_3 v
    have main := inf v₀ hvAux h
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ← Finset.sum_filter] at this
    rw [show d.logBd16 (E.rHBd (atTopElim p)) (E.z v₀) (k * R) R = d.logBd16 _ _ E.sumR (E.R v₀) by rw [sumR, hR]]
    linarith
/-- 由dataShare推出d.IsCoprimeSupp。 -/
theorem arithDataShare {C : ℝ} (hC : 4 * 90 + 200 + 10 ≤ C) :
    d.IsCoprimeSupp C :=
  dataShare d (gam := Arithmetic.E.DoubleFactorialPiLeFour.logBound_58 d (le_refl (90 : ℝ)))
      (h₁ := by norm_num) (star := mulLeMulOfNonnegRightMulNonneg d (le_refl (200 : ℝ)))
          (h₂ := by norm_num) hC
end ArakDeg
end APF
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (mulLeMulOfNonnegRightMulNonneg)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (lowGam)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (arithLowGam)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (dataShare)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (arithDataShare)
end Arithmetic.E.DoubleFactorialPiLeFour
end
end
end

/- P.M51419 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.GenerationCharNeOne
open NumberField Module
/-- 以乘积定义oneLeVal。 -/
def oneLeVal {R : Type} [CommRing R] {D : ℕ} (u : Fin D → R) (g : Finset (Fin D)) : R :=
  (∏ i ∈ g, u i) * ∏ i ∈ gᶜ, (1 - u i)
/-- 要求所需的Q存在。 -/
private def PolyAevalCond_3 {F : Type} [Field F] (θ : 𝓞 F) (I : Ideal (𝓞 F)) : Prop :=
  ∀ x : 𝓞 F, ∃ Q : Polynomial ℤ, x - Polynomial.aeval θ Q ∈ I
section Generation
variable {F : Type} [Field F] [NumberField F]
/-- 由整数约束推出维数的上界。 -/
theorem finrankLeIndicatorEq : finrank ℚ F ≤ 2 ^ indicator2 F := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) (finrank ℚ F)
  calc finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := h
    _ ≤ 2 ^ indicator2 F := Nat.pow_le_pow_right (by norm_num) (by unfold indicator2; omega)
/-- 由整数约束推出所需的P存在。 -/
private lemma polynomialEqRange (θ : 𝓞 F) (Q : Polynomial ℤ) :
    ∃ P : ℕ → ℤ, Polynomial.aeval θ Q = ∑ k ∈ Finset.range (finrank ℚ F), (P k : 𝓞 F) * θ ^ k := by
  classical
  set p := LinearMap.charpoly (Algebra.lmul ℤ (𝓞 F) θ) with hp
  have hmonAux : p.Monic := LinearMap.charpoly_monic _
  have hdegAux : p.natDegree = finrank ℚ F := by
    rw [hp, LinearMap.charpoly_natDegree, RingOfIntegers.rank]
  have h0 : Polynomial.aeval θ p = 0 := by
    have h1 := LinearMap.aeval_self_charpoly (Algebra.lmul ℤ (𝓞 F) θ)
    rw [← hp, Polynomial.aeval_algHom_apply] at h1
    have h3 := congrArg (fun g : Module.End ℤ (𝓞 F) => g 1) h1
    simpa using h3
  have hpos : 0 < finrank ℚ F := Module.finrank_pos
  have hNeA : p ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at hdegAux
    omega
  refine ⟨fun k => ((Polynomial.modByMonic Q p)).coeff k, ?_⟩
  have hmodAux : Polynomial.aeval θ Q = Polynomial.aeval θ ((Polynomial.modByMonic Q p)) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div Q p]
    simp [h0]
  rw [hmodAux, Polynomial.aeval_eq_sum_range' (hdegAux ▸ Polynomial.natDegree_modByMonic_lt Q hmonAux hNeA)]
  simp [zsmul_eq_mul]
omit [NumberField F] in
/-- 改写后证明PolyAevalCond_3。 -/
private lemma PolyAevalCond_3.congr {θ θ' : 𝓞 F} {I : Ideal (𝓞 F)} (h : θ - θ' ∈ I)
    (hθ : PolyAevalCond_3 θ I) : PolyAevalCond_3 θ' I := by
  intro x
  obtain ⟨Q, hQ⟩ := hθ x
  refine ⟨Q, ?_⟩
  have e : Ideal.Quotient.mk I θ = Ideal.Quotient.mk I θ' := Ideal.Quotient.eq.mpr h
  have h1 := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℤ I) θ Q
  have h2 := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℤ I) θ' Q
  simp only [Ideal.Quotient.mkₐ_eq_mk] at h1 h2
  have h3 : Polynomial.aeval θ Q - Polynomial.aeval θ' Q ∈ I := by
    rw [← Ideal.Quotient.eq, ← h1, ← h2, e]
  have := I.add_mem hQ h3
  simpa using this
omit [NumberField F] in
/-- 整理多项式得PolyAevalCond_3。 -/
private lemma PolyAevalCond_3.degLeN {θ : 𝓞 F} {I J : Ideal (𝓞 F)} (hI : PolyAevalCond_3 θ I)
    (hJA : PolyAevalCond_3 θ J) (m : ℤ) (hm : (m : 𝓞 F) ∈ I) (hm' : (1 - m : 𝓞 F) ∈ J) :
    PolyAevalCond_3 θ (I ⊓ J) := by
  intro x
  obtain ⟨P, hP⟩ := hI x
  obtain ⟨Q, hQ⟩ := hJA x
  refine ⟨(1 - Polynomial.C m) * P + Polynomial.C m * Q, ?_⟩
  have e : x - Polynomial.aeval θ ((1 - Polynomial.C m) * P + Polynomial.C m * Q) =
      (1 - m) * (x - Polynomial.aeval θ P) + m * (x - Polynomial.aeval θ Q) := by
    simp only [map_add, map_mul, map_sub, map_one, eq_intCast, map_intCast]
    ring
  rw [e, Ideal.mem_inf]
  exact ⟨I.add_mem (I.mul_mem_left _ hP) (I.mul_mem_right _ hm),
    J.add_mem (J.mul_mem_right _ hm') (J.mul_mem_left _ hQ)⟩
/-- 改写后证明ringChar等条件同时成立。 -/
private lemma ringCharMemP (P : Ideal (𝓞 F)) (hP : P.IsMaximal ∧ P ≠ ⊥) :
    (ringChar (𝓞 F ⧸ P)).Prime ∧ ((ringChar (𝓞 F ⧸ P) : ℕ) : 𝓞 F) ∈ P := by
  have := hP.1
  have hNeA : ringChar (𝓞 F ⧸ P) ≠ 0 := CharP.char_ne_zero_of_finite (𝓞 F ⧸ P) _
  refine ⟨CharP.char_prime_of_ne_zero (𝓞 F ⧸ P) hNeA, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.Nat.cast_ringChar
/-- 用归纳法证明PolyAevalCond_3。 -/
private lemma PolyAevalCond_3.infGtPow (T : Finset (Ideal (𝓞 F))) (n : Ideal (𝓞 F) → ℕ)
    (θ : 𝓞 F) (hT : ∀ P ∈ T, P.IsMaximal ∧ P ≠ ⊥)
    (hchar : Set.InjOn (fun P : Ideal (𝓞 F) => ringChar (𝓞 F ⧸ P)) T)
    (hgen : ∀ P ∈ T, PolyAevalCond_3 θ (P ^ n P)) :
    PolyAevalCond_3 θ (T.inf fun P => P ^ n P) := by
  classical
  induction T using Finset.induction_on with
  | empty => intro x; exact ⟨0, by simp⟩
  | insert P T hPdimT ih =>
    rw [Finset.inf_insert]
    have hT' : ∀ Q ∈ T, Q.IsMaximal ∧ Q ≠ ⊥ := fun Q hQ => hT Q (Finset.mem_insert_of_mem hQ)
    have hInjOnEq : Set.InjOn (fun P : Ideal (𝓞 F) => ringChar (𝓞 F ⧸ P)) T :=
      hchar.mono (by simp [Finset.coe_insert])
    have hrestA := ih hT' hInjOnEq (fun Q hQ => hgen Q (Finset.mem_insert_of_mem hQ))
    obtain ⟨hp, hpP⟩ := ringCharMemP P (hT P (Finset.mem_insert_self P T))
    set N : ℕ := ∏ Q ∈ T, ringChar (𝓞 F ⧸ Q) ^ n Q with hN
    have hcop : Nat.Coprime (ringChar (𝓞 F ⧸ P) ^ n P) N := by
      refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun Q hQ => Nat.Coprime.pow_right _ ?_)
      have hq := (ringCharMemP Q (hT' Q hQ)).1
      refine (Nat.coprime_primes hp hq).mpr fun h => hPdimT ?_
      have := hchar (by simp) (by simp [hQ]) h
      exact this ▸ hQ
    obtain ⟨α, β, hαβ⟩ := Nat.isCoprime_iff_coprime.mpr hcop
    refine PolyAevalCond_3.degLeN (hgen P (Finset.mem_insert_self P T)) hrestA
      (α * ((ringChar (𝓞 F ⧸ P) ^ n P : ℕ) : ℤ)) ?_ ?_
    · push_cast
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hpP _)
    · have e : (1 - ((α * ((ringChar (𝓞 F ⧸ P) ^ n P : ℕ) : ℤ) : ℤ) : 𝓞 F)) =
          ((β : ℤ) : 𝓞 F) * ((N : ℕ) : 𝓞 F) := by
        have := congrArg (fun z : ℤ => (z : 𝓞 F)) hαβ
        push_cast at this ⊢
        linear_combination -this
      rw [e]
      refine Ideal.mul_mem_left _ _ (Submodule.mem_finsetInf.mpr fun Q hQ => ?_)
      rw [hN, Nat.cast_prod, ← Finset.mul_prod_erase T _ hQ]
      refine Ideal.mul_mem_right _ _ ?_
      push_cast
      exact Ideal.pow_mem_pow (ringCharMemP Q (hT' Q hQ)).2 _
/-- 改写后证明不属于给定集合。 -/
private lemma powNotMem {A : Type} [CommRing A] [IsDedekindDomain A] {P : Ideal A}
    [P.IsPrime] (hP : P ≠ ⊥) {π : A} (hπ : π ∈ P) (hAsIdealNotMem : π ∉ P ^ 2) (j : ℕ) :
    π ^ j ∉ P ^ (j + 1) := by
  intro h
  have hprime : Prime P := Ideal.prime_of_isPrime hP inferInstance
  obtain ⟨J, hJA⟩ : P ∣ Ideal.span {π} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hπ)
  have hJP : ¬ P ∣ J := by
    rintro ⟨K, rfl⟩
    apply hAsIdealNotMem
    rw [← Ideal.span_singleton_le_iff_mem, hJA, pow_two, ← mul_assoc]
    exact Ideal.mul_le_left
  apply hJP
  have h1 : P ^ (j + 1) ∣ Ideal.span {π} ^ j := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    exact h
  rw [hJA, mul_pow, pow_succ] at h1
  exact hprime.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (pow_ne_zero j hP)).mp h1)
/-- 改写后证明幂的上界。 -/
private lemma powLeIdeal {A : Type} [CommRing A] [IsDedekindDomain A] {P : Ideal A}
    [P.IsPrime] (hP : P ≠ ⊥) {π : A} (hπ : π ∈ P) (hAsIdealNotMem : π ∉ P ^ 2) (j : ℕ) :
    P ^ j ≤ Ideal.span {π ^ j} ⊔ P ^ (j + 1) := by
  have hle : Ideal.span {π ^ j} ⊔ P ^ (j + 1) ≤ P ^ j :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow hπ j))
      (Ideal.pow_le_pow_right (Nat.le_succ j))
  have hlt : P ^ (j + 1) < Ideal.span {π ^ j} ⊔ P ^ (j + 1) :=
    lt_of_le_of_ne le_sup_right fun h => powNotMem hP hπ hAsIdealNotMem j (by
      rw [h]; exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  exact (Ideal.eq_prime_pow_of_succ_lt_of_le hP hlt hle).ge
/-- 用归纳法证明所需的θ存在。 -/
private lemma existsIdealQuotient_3 (P : Ideal (𝓞 F)) [P.IsMaximal] (hP : P ≠ ⊥) (n : ℕ) :
    ∃ θ, PolyAevalCond_3 θ (P ^ n) := by
  classical
  let _ := Ideal.Quotient.field P
  let _ := Fintype.ofFinite (𝓞 F ⧸ P)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (𝓞 F ⧸ P)ˣ)
  obtain ⟨ζ, hζ⟩ := Ideal.Quotient.mk_surjective (g : 𝓞 F ⧸ P)
  have hpowA : ∀ y : 𝓞 F, y ^ Fintype.card (𝓞 F ⧸ P) - y ∈ P := fun y => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, FiniteField.pow_card, sub_self]
  have hq : (Fintype.card (𝓞 F ⧸ P) : 𝓞 F) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact FiniteField.cast_card_eq_zero _
  obtain ⟨hAlgebraMapNeZero_2, hValueNeZero, hAlgebraMapNeRoot_4⟩ : ∃ x ∈ P, x ∉ P ^ 2 := by
    by_contra h
    have hle : P ≤ P ^ 2 := fun x hx => by_contra fun h' => h ⟨x, hx, h'⟩
    have h2 : P * P = P * 1 := by
      rw [mul_one, ← pow_two]
      exact le_antisymm (Ideal.pow_le_self two_ne_zero) hle
    have h1 : P = 1 := mul_left_cancel₀ hP h2
    exact (‹P.IsMaximal›).ne_top (by rw [h1, Ideal.one_eq_top])
  set q := Fintype.card (𝓞 F ⧸ P) with rangePoly_2
  obtain ⟨θ, hRingChar_2, hIsNonarchimedeanBound⟩ : ∃ θ : 𝓞 F, θ - ζ ∈ P ∧ θ ^ q - θ ∉ P ^ 2 := by
    by_cases h : ζ ^ q - ζ ∈ P ^ 2
    · refine ⟨ζ + hAlgebraMapNeZero_2, by simpa using hValueNeZero, fun h' => hAlgebraMapNeRoot_4 ?_⟩
      obtain ⟨k, hk⟩ := Polynomial.binomExpansion
        (Polynomial.X ^ q - Polynomial.X : Polynomial (𝓞 F)) ζ hAlgebraMapNeZero_2
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
        Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_one] at hk
      have e : hAlgebraMapNeZero_2 = (ζ ^ q - ζ) + (q : 𝓞 F) * ζ ^ (q - 1) * hAlgebraMapNeZero_2 + k * hAlgebraMapNeZero_2 ^ 2 -
          ((ζ + hAlgebraMapNeZero_2) ^ q - (ζ + hAlgebraMapNeZero_2)) := by
        rw [hk]; ring
      rw [e]
      refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.add_mem _ h ?_) ?_) h'
      · rw [pow_two]
        exact Ideal.mul_mem_mul (Ideal.mul_mem_right _ P hq) hValueNeZero
      · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hValueNeZero 2)
    · exact ⟨ζ, by simp, h⟩
  have hres : ∀ z : 𝓞 F, ∃ Q : Polynomial ℤ, z - Polynomial.aeval θ Q ∈ P := by
    intro z
    by_cases hz : Ideal.Quotient.mk P z = 0
    · exact ⟨0, by simpa [Ideal.Quotient.eq_zero_iff_mem] using hz⟩
    · obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 _ hz))
      refine ⟨Polynomial.X ^ k, ?_⟩
      have hθ : Ideal.Quotient.mk P θ = Ideal.Quotient.mk P ζ := Ideal.Quotient.eq.mpr hRingChar_2
      have hk' := congrArg Units.val hk
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0] at hk'
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, Polynomial.aeval_X, map_pow, hθ, hζ,
        hk', sub_self]
  refine ⟨θ, fun x => ?_⟩
  have hPMembership : θ ^ q - θ ∈ P := hpowA θ
  have key : ∀ j, ∃ Q : Polynomial ℤ, x - Polynomial.aeval θ Q ∈ P ^ j := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨Q, hQ⟩ := ih
      obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.mp (powLeIdeal hP hPMembership hIsNonarchimedeanBound j hQ)
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      obtain ⟨R, hR⟩ := hres r
      refine ⟨Q + R * (Polynomial.X ^ q - Polynomial.X) ^ j, ?_⟩
      have e : x - Polynomial.aeval θ (Q + R * (Polynomial.X ^ q - Polynomial.X) ^ j) =
          (θ ^ q - θ) ^ j * (r - Polynomial.aeval θ R) + w := by
        simp only [map_add, map_mul, map_pow, map_sub, Polynomial.aeval_X]
        linear_combination (-1 : 𝓞 F) * hzw
      rw [e, pow_succ]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul (Ideal.pow_mem_pow hPMembership j) hR) hw
  exact key n
/-- 由整数约束推出基数的上界。 -/
private lemma cardLeFinrank_16 (p : ℕ) (T : Finset (Ideal (𝓞 F)))
    (hT : ∀ P ∈ T, P.IsMaximal ∧ P ≠ ⊥ ∧ ringChar (𝓞 F ⧸ P) = p) :
    T.card ≤ finrank ℚ F := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · simp
  have hfin : ∀ P ∈ T, Finite (𝓞 F ⧸ P) := by
    intro P hP
    apply Nat.finite_of_card_ne_zero
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact fun h => (hT P hP).2.1 (Ideal.absNorm_eq_zero_iff.mp h)
  have hchar : ∀ P ∈ T, CharP (𝓞 F ⧸ P) p := fun P hP => (hT P hP).2.2 ▸ ringChar.charP _
  have hmem : ∀ P ∈ T, ((p : ℕ) : 𝓞 F) ∈ P := by
    intro P hP
    have := hchar P hP
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero _ p
  have hcard : ∀ P ∈ T, p ≤ Ideal.absNorm P := by
    intro P hP
    have := hchar P hP
    have := hfin P hP
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have h := Nat.card_le_card_of_injective _ (ZMod.castHom_injective (R := 𝓞 F ⧸ P) (n := p))
    simpa [Nat.card_zmod] using h
  have hp2 : 1 < p := by
    have := hchar P₀ hP₀
    have := hfin P₀ hP₀
    have : P₀.IsMaximal := (hT P₀ hP₀).1
    have h0 := CharP.char_ne_zero_of_finite (𝓞 F ⧸ P₀) p
    have h1 := CharP.char_ne_one (𝓞 F ⧸ P₀) p
    omega
  have hle : Ideal.span {((p : ℕ) : 𝓞 F)} ≤ ∏ P ∈ T, P := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · simp only [le_iInf_iff]
      intro P hP
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hmem P hP
    · intro P hP Q hQ hPQ
      have := (hT P hP).1
      have := (hT Q hQ).1
      exact Ideal.isCoprime_of_isMaximal hPQ
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [map_prod, Ideal.absNorm_span_singleton] at hdvd
  have hnorm : (Algebra.norm ℤ ((p : ℕ) : 𝓞 F)).natAbs = p ^ finrank ℚ F := by
    have : ((p : ℕ) : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) := by simp
    rw [this, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
  rw [hnorm] at hdvd
  have hpos : 0 < p ^ finrank ℚ F := pow_pos (by omega) _
  have h1 : p ^ T.card ≤ ∏ P ∈ T, Ideal.absNorm P := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun P hP => hcard P hP
  exact (Nat.pow_le_pow_iff_right hp2).mp (h1.trans (Nat.le_of_dvd hpos hdvd))
/-- 改写后证明所需的Ideal存在。 -/
private lemma dLeLam (S : Finset (Ideal (𝓞 F))) (hS : ∀ P ∈ S, P.IsMaximal ∧ P ≠ ⊥) :
    ∃ ℓ : Ideal (𝓞 F) → Finset (Fin (indicator2 F)), ∀ P ∈ S, ∀ Q ∈ S, ℓ P = ℓ Q →
      ringChar (𝓞 F ⧸ P) = ringChar (𝓞 F ⧸ Q) → P = Q := by
  classical
  have hSLeUniv : ∀ p : ℕ, ∃ φ : Ideal (𝓞 F) → Finset (Fin (indicator2 F)),
      Set.InjOn φ (S.filter fun P => ringChar (𝓞 F ⧸ P) = p) := by
    intro p
    set T := S.filter fun P => ringChar (𝓞 F ⧸ P) = p
    have hT : T.card ≤ finrank ℚ F := cardLeFinrank_16 p T fun P hP => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hP
      exact ⟨(hS P h1).1, (hS P h1).2, h2⟩
    have hc : Fintype.card T ≤ Fintype.card (Finset (Fin (indicator2 F))) := by
      rw [Fintype.card_coe, Fintype.card_finset, Fintype.card_fin]
      exact hT.trans finrankLeIndicatorEq
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    refine ⟨fun P => if h : P ∈ T then e ⟨P, h⟩ else ∅, ?_⟩
    intro P hP Q hQ hPQ
    have hP' : P ∈ T := Finset.mem_coe.mp hP
    have hQ' : Q ∈ T := Finset.mem_coe.mp hQ
    simp only [hP', hQ', ↓reduceDIte] at hPQ
    exact congrArg Subtype.val (e.injective hPQ)
  choose φ hφ using hSLeUniv
  refine ⟨fun P => φ (ringChar (𝓞 F ⧸ P)) P, ?_⟩
  intro P hP Q hQ hPQ hc
  simp only at hPQ
  rw [← hc] at hPQ
  exact hφ _ (Finset.mem_filter.mpr ⟨hP, rfl⟩) (Finset.mem_filter.mpr ⟨hQ, hc.symm⟩) hPQ
/-- 改写后证明范数的上界。 -/
private lemma normLeHouse_5 {F : Type} [Field F] [NumberField F] (φ : F →+* ℂ) (x : F) :
    ‖φ x‖ ≤ house x := by
  rw [house_eq_sup']
  exact_mod_cast Finset.le_sup' (fun φ : F →+* ℂ ↦ ‖φ x‖₊) (Finset.mem_univ φ)
/-- 改写后证明共轭绝对值的上界。 -/
private lemma houseLeB {F : Type} [Field F] [NumberField F] (x : F) (B : ℝ)
    (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B := by
  obtain ⟨φ, -, hφ⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : F →+* ℂ ↦ ‖φ x‖₊)
  rw [house_eq_sup', hφ]
  exact h φ
/-- 改写后证明共轭绝对值的上界。 -/
private lemma houseBound {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) (x : F) :
    w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact normLeHouse_5 _ x
/-- 改写后证明所需的S存在。 -/
private lemma isMaximalLeIdeal (a : 𝓞 F) (ha : a ≠ 0) :
    ∃ (S : Finset (Ideal (𝓞 F))) (n : Ideal (𝓞 F) → ℕ), (∀ P ∈ S, P.IsMaximal ∧ P ≠ ⊥) ∧
      (S.inf fun P => P ^ n P) ≤ Ideal.span {a} := by
  classical
  have hI : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  set N := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})
  have hprime : ∀ P ∈ N.toFinset, Prime P := fun P hP =>
    UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  refine ⟨N.toFinset, fun P => N.count P, fun P hP => ?_, ?_⟩
  · have hP0 : P ≠ ⊥ := (hprime P hP).ne_zero
    exact ⟨Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime (hprime P hP)) hP0, hP0⟩
  · have h := IsDedekindDomain.inf_pow_eq_prod_of_prime N.toFinset (fun P => P)
      (fun P => N.count P) hprime (fun P _ Q _ h => h)
    rw [h, ← Finset.prod_multiset_count,
      Ideal.prod_normalizedFactors_eq_self hI]
/-- 整理多项式得所需的z存在。 -/
theorem houseBound_9 (a y : 𝓞 F) (ha : a ≠ 0) :
    ∃ z : 𝓞 F, a ∣ y - z ∧ house (z : F) ≤ finrankExp F * house (a : F) := by
  obtain ⟨c, hc⟩ := huFractionalIdeal F y a ha
  refine ⟨y - c * a, ⟨c, by ring⟩, houseLeB _ _ fun φ => ?_⟩
  have h := hc (InfinitePlace.mk φ)
  rw [InfinitePlace.apply, InfinitePlace.apply] at h
  refine h.trans (mul_le_mul_of_nonneg_left (normLeHouse_5 φ _) ?_)
  unfold finrankExp
  positivity
/-- 改写后证明所需的M存在。 -/
theorem housePos (a : 𝓞 F) (ha : a ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ a ∣ (M : 𝓞 F) ∧ (M : ℝ) ≤ house (a : F) ^ finrank ℚ F := by
  have hI : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  refine ⟨Ideal.absNorm (Ideal.span {a}),
    Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]),
    Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _), ?_⟩
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  have h1 : ((Algebra.norm ℤ a : ℤ) : ℝ) = ((Algebra.norm ℚ (a : F) : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]; norm_cast
  rw [h1, ← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, ← InfinitePlace.sum_mult_eq,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun w _ => by positivity)
    (fun w _ => pow_le_pow_left₀ (by positivity) (houseBound w _) _)
/-- 化简后证明oneLeVal恒等式。 -/
private lemma mapMulMapProdGt {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {D : ℕ}
    (u : Fin D → R) (g : Finset (Fin D)) : f (oneLeVal u g) = oneLeVal (fun i => f (u i)) g := by
  simp [oneLeVal, map_mul, map_prod, map_sub, map_one]
/-- 用反证法证明oneLeVal恒等式。 -/
private lemma unfoldProdEqOneMem {R : Type} [CommRing R] {D : ℕ} (g h : Finset (Fin D)) :
    oneLeVal (fun i => if i ∈ h then (1 : R) else 0) g = if g = h then 1 else 0 := by
  classical
  unfold oneLeVal
  by_cases hgh : g = h
  · subst hgh
    have h1 : ∏ i ∈ g, (fun i => if i ∈ g then (1 : R) else 0) i = 1 :=
      Finset.prod_eq_one fun i hi => by simp [hi]
    have h2 : ∏ i ∈ gᶜ, (1 - (fun i => if i ∈ g then (1 : R) else 0) i) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [Finset.mem_compl.mp hi]
    rw [h1, h2]
    simp
  · simp only [hgh, ↓reduceIte]
    by_cases hsub : g ⊆ h
    · obtain ⟨i, hihCore, hig⟩ : ∃ i ∈ h, i ∉ g := by
        by_contra hNeA
        exact hgh (Finset.Subset.antisymm hsub fun i hi => by
          by_contra hig
          exact hNeA ⟨i, hi, hig⟩)
      rw [Finset.prod_eq_zero (i := i) (Finset.mem_compl.mpr hig) (by simp [hihCore]),
        mul_zero]
    · obtain ⟨i, hig, hihCore⟩ := Finset.not_subset.mp hsub
      rw [Finset.prod_eq_zero (i := i) hig (by simp [hihCore]), zero_mul]
/-- 逐点验证所需的u存在。 -/
theorem sumMemRange (a : 𝓞 F) (ha : a ≠ 0) :
    ∃ (u : Fin (indicator2 F) → 𝓞 F) (θ : 𝓞 F), ∀ x : 𝓞 F,
      ∃ P : Finset (Fin (indicator2 F)) → ℕ → ℤ,
        x - ∑ g, oneLeVal u g * ∑ k ∈ Finset.range (finrank ℚ F), (P g k : 𝓞 F) * θ ^ k ∈
          Ideal.span {a} := by
  classical
  obtain ⟨S, n, hS, hle⟩ := isMaximalLeIdeal a ha
  obtain ⟨ℓ, hℓ⟩ := dLeLam S hS
  have hprime : ∀ P ∈ S, Prime (id P : Ideal (𝓞 F)) := fun P hP =>
    Ideal.prime_of_isPrime (hS P hP).2 (hS P hP).1.isPrime
  have hcop : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → (id P : Ideal (𝓞 F)) ≠ id Q := fun _ _ _ _ h => h
  have hu : ∀ i : Fin (indicator2 F), ∃ y : 𝓞 F, ∀ (P) (hP : P ∈ S),
      y - (fun Q : S => if i ∈ ℓ Q.1 then (1 : 𝓞 F) else 0) ⟨P, hP⟩ ∈ id P ^ n P :=
    fun i => IsDedekindDomain.exists_forall_sub_mem_ideal id n hprime hcop
      (fun Q : S => if i ∈ ℓ Q.1 then (1 : 𝓞 F) else 0)
  choose u hu using hu
  have hPMembership_2 : ∀ P ∈ S, ∃ θ : 𝓞 F, PolyAevalCond_3 θ (P ^ n P) := fun P hP => by
    have := (hS P hP).1
    exact existsIdealQuotient_3 P (hS P hP).2 (n P)
  choose ringCharAux hPMembership_2 using hPMembership_2
  obtain ⟨θ, hθ⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal id n hprime hcop
    (fun Q : S => ringCharAux Q.1 Q.2)
  have hPowEq_114 : ∀ P (hP : P ∈ S), PolyAevalCond_3 θ (P ^ n P) := fun P hP =>
    (hPMembership_2 P hP).congr (by rw [← neg_sub]; exact neg_mem (hθ P hP))
  have hgen : ∀ g : Finset (Fin (indicator2 F)),
      PolyAevalCond_3 θ ((S.filter fun P => ℓ P = g).inf fun P => P ^ n P) := fun g =>
    PolyAevalCond_3.infGtPow _ n θ (fun P hP => hS P (Finset.mem_filter.mp hP).1)
      (fun P hP Q hQ hPQ => hℓ P (Finset.mem_filter.mp hP).1 Q (Finset.mem_filter.mp hQ).1
        ((Finset.mem_filter.mp hP).2.trans (Finset.mem_filter.mp hQ).2.symm) hPQ)
      (fun P hP => hPowEq_114 P (Finset.mem_filter.mp hP).1)
  refine ⟨u, θ, fun x => ?_⟩
  choose Q hQ using fun g => hgen g x
  choose P hP using fun g => polynomialEqRange θ (Q g)
  refine ⟨P, ?_⟩
  have hsum : (∑ g, oneLeVal u g * ∑ k ∈ Finset.range (finrank ℚ F), (P g k : 𝓞 F) * θ ^ k) =
      ∑ g, oneLeVal u g * Polynomial.aeval θ (Q g) :=
    Finset.sum_congr rfl fun g _ => by rw [hP g]
  rw [hsum]
  refine hle (Submodule.mem_finsetInf.mpr fun R hR => ?_)
  have hcell : ∀ g, Ideal.Quotient.mk (R ^ n R) (oneLeVal u g) = if g = ℓ R then 1 else 0 := by
    intro g
    rw [mapMulMapProdGt]
    have hfunCore : (fun i => Ideal.Quotient.mk (R ^ n R) (u i)) =
        fun i => if i ∈ ℓ R then 1 else 0 := by
      funext i
      have h := hu i R hR
      simp only [id] at h
      rw [Ideal.Quotient.eq.mpr h]
      split_ifs <;> simp
    rw [hfunCore, unfoldProdEqOneMem]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum]
  simp only [map_mul, hcell, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  have hR' : ((S.filter fun P => ℓ P = ℓ R).inf fun P => P ^ n P) ≤ R ^ n R :=
    Finset.inf_le (f := fun P => P ^ n P) (Finset.mem_filter.mpr ⟨hR, rfl⟩)
  exact hR' (hQ (ℓ R))
end Generation
end Arithmetic.AllDegreesForm.GenerationCharNeOne
end
end

/- P.M54816 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
section ExpSr
variable {R : Type} [CommRing R] {r : ℕ}
/-- 要求系数为零。 -/
private def DegreeCoeffCond_3 (n : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < n → p.coeff μ = 0
/-- 由absurd推出DegreeCoeffCond_3。 -/
private lemma absurdNotLtZero_3 (p : MvPolynomial (Fin r) R) : DegreeCoeffCond_3 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)
/-- 由hμ推出DegreeCoeffCond_3。 -/
private lemma DegreeCoeffCond_3.mono {a b : ℕ} {p : MvPolynomial (Fin r) R} (h : DegreeCoeffCond_3 a p)
    (hb : b ≤ a) : DegreeCoeffCond_3 b p :=
  fun μ hμ => h μ (lt_of_lt_of_le hμ hb)
/-- 分情形证明DegreeCoeffCond_3。 -/
private lemma DegreeCoeffCond_3.mul {a b : ℕ} {p q : MvPolynomial (Fin r) R} (hp : DegreeCoeffCond_3 a p)
    (hq : DegreeCoeffCond_3 b q) : DegreeCoeffCond_3 (a + b) (p * q) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hdegAux : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]
/-- 由整数约束推出DegreeCoeffCond_3。 -/
private lemma finsuppDegreeEqZeroIff_2 {p : MvPolynomial (Fin r) R} (h : constantCoeff p = 0) :
    DegreeCoeffCond_3 1 p := by
  intro μ hμ
  have hμ0 : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst hμ0
  exact h
/-- 用归纳法证明DegreeCoeffCond_3。 -/
private lemma DegreeCoeffCond_3.pow {a : ℕ} {p : MvPolynomial (Fin r) R} (hp : DegreeCoeffCond_3 a p) (k : ℕ) :
    DegreeCoeffCond_3 (a * k) (p ^ k) := by
  induction k with
  | zero => rw [Nat.mul_zero]; exact absurdNotLtZero_3 _
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hp
/-- 用归纳法证明DegreeCoeffCond_3。 -/
private lemma sumMemProd_6 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R)
    (a : ι → ℕ) (h : ∀ i ∈ s, DegreeCoeffCond_3 (a i) (f i)) :
    DegreeCoeffCond_3 (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using absurdNotLtZero_3 (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 改写后证明DegreeCoeffCond_3。 -/
private lemma sumMembership_41 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R) {n : ℕ}
    (h : ∀ i ∈ s, DegreeCoeffCond_3 n (f i)) : DegreeCoeffCond_3 n (∑ i ∈ s, f i) := by
  intro μ hμ
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi μ hμ
/-- 用反证法证明DegreeCoeffCond_3。 -/
private lemma aevalAux_27 {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {n : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : DegreeCoeffCond_3 n p) : DegreeCoeffCond_3 n (aeval Φ p) := by
  rw [aeval_def, eval₂_eq']
  refine sumMembership_41 _ _ fun d hd => ?_
  have hn : n ≤ d.degree := by
    by_contra hlt
    exact (mem_support_iff.1 hd) (hp d (by omega))
  have hprodA : DegreeCoeffCond_3 d.degree (∏ i, Φ i ^ d i) := by
    have := sumMemProd_6 Finset.univ (fun i => Φ i ^ d i) (fun i => 1 * d i)
      fun i _ => (finsuppDegreeEqZeroIff_2 (hΦ i)).pow (d i)
    simpa [Finsupp.degree_eq_sum] using this
  simpa using (absurdNotLtZero_3 (algebraMap R (MvPolynomial (Fin r) R) (p.coeff d))).mul
    (hprodA.mono hn)
/-- 改写后证明DegreeCoeffCond。 -/
private lemma aevalAux_6 {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {m : ℕ} {η η' : MvPolynomial (Fin r) R}
    (h : DegreeCoeffCond m η η') : DegreeCoeffCond m (aeval Φ η) (aeval Φ η') := by
  have hd : DegreeCoeffCond_3 m (η - η') := fun μ hμ => by rw [coeff_sub, h μ hμ, sub_self]
  intro μ hμ
  have := aevalAux_27 hΦ hd μ hμ
  rwa [map_sub, coeff_sub, sub_eq_zero] at this
end ExpSr
section PairComm
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
omit [NumberField F] in
/-- 用归纳法证明constantCoeff恒等式。 -/
private lemma constantCoeffEqAeval (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    constantCoeff (mvPolyAux_25 s P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolyAux_25]
  | add p q hp hq => simp only [mvPolyAux_25, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp => simp only [mvPolyAux_25, map_mul] at hp ⊢; rw [hp]; simp
/-- 由整数约束推出属于evalEqZero_4。 -/
private lemma constantCoeffRingHomMem {s : Fin r → 𝓞 F} {m : ℕ} (hm : 1 ≤ m)
    {P P' : MvPolynomial (Fin r) ℤ} (hP : P ∈ evalEqZero_4 s)
    (h : DegreeCoeffCond m (mvPolyAux_25 s P') (mvPolyAux_25 s P)) : P' ∈ evalEqZero_4 s := by
  have h0 := h 0 (by simp; omega)
  change constantCoeff (mvPolyAux_25 s P') = constantCoeff (mvPolyAux_25 s P) at h0
  rw [constantCoeffEqAeval, constantCoeffEqAeval] at h0
  simp only [evalEqZero_4, RingHom.mem_ker] at hP ⊢
  rw [h0]
  exact hP
/-- 改写后证明μ.degree的上界。 -/
private lemma degreeLtM {m : ℕ} {μ : Fin r →₀ ℕ} (h : μ ∈ addSubmonoidIffCoeff r m) :
    μ.degree < m := by
  simp only [addSubmonoidIffCoeff, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_finsuppAntidiag] at h
  obtain ⟨k, ⟨_, hk⟩, hsum, _⟩ := h
  rw [Finsupp.degree_eq_sum, hsum]
  exact hk
/-- 改写后证明μ.degree的上界。 -/
private lemma degreeBoundAux (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)
variable (F) in
/-- 改写后证明logRootDiscriminant非负。 -/
private lemma valueNonneg_11 : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have h := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h
variable (F) in
/-- 由多项式不等式推出维数的上界。 -/
private lemma unfoldFinrankLe : 2 ≤ finrankExp F := by
  unfold finrankExp
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp (valueNonneg_11 F)
  have hd2Core : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith
variable (F) in
/-- 由线性关系推出对数的上界。 -/
private lemma logBound_131 : Real.log (finrankExp F) ≤ logAux_4 F := by
  unfold logAux_4
  have hc := unfoldFinrankLe F
  have := Real.log_le_log (by linarith) (by linarith : finrankExp F ≤ 3 * finrankExp F)
  linarith [valueNonneg_11 F]
variable (F) in
/-- 由线性关系推出logAux_4非负。 -/
private lemma valueNonneg_71 : 0 ≤ logAux_4 F := by
  have := Real.log_nonneg (by linarith [unfoldFinrankLe F] : (1 : ℝ) ≤ finrankExp F)
  linarith [logBound_131 F]
variable (F) in
/-- 改写后证明对数非负。 -/
private lemma logNonneg_12 : 0 ≤ Real.log (expLog F) := by
  unfold expLog
  rw [Real.log_exp]
  positivity
variable (F) in
/-- 由线性关系推出indicator2的上界。 -/
private lemma indicatorEqBound : (2 : ℝ) ≤ indicator2 F := by
  unfold indicator2
  push_cast
  linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (Nat.clog 2 (finrank ℚ F) : ℝ))]
/-- 由线性关系推出幂的上界。 -/
private lemma powLeExp_24 (m : ℕ) : (8 : ℝ) ^ m ≤ Real.exp (3 * m) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (8 : ℝ) ^ m = 2 ^ (3 * m) := by rw [pow_mul]; norm_num
    _ ≤ Real.exp 1 ^ (3 * m) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp (3 * m) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
/-- 由多项式不等式推出指数的上界。 -/
private lemma expBd15 {a b H : ℝ} (ha : a ≤ H - 1) (hb : b ≤ H - 1) :
    Real.exp a + Real.exp b ≤ Real.exp H := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hH : Real.exp H = Real.exp (H - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h1 := Real.exp_le_exp.2 ha
  have h3 := Real.exp_le_exp.2 hb
  have h4 := Real.exp_pos (H - 1)
  nlinarith
end PairComm
/-- 分情形证明该结论。 -/
theorem hcondHlift : ArithAllDegreesFormCond_39 := by
  intro hcondCore hlift hnormal hinv hshift horder F _ _ r m s i₁ i₂ ℓ Λ δ hs h12 hδ hTotalDegreeLeS hMvPoly_4 hcondHlift_2
  obtain ⟨hValueNonneg_25, hMulBound_27, hSize_7⟩ := hs.size
  have hValueNonnegEq_8 := valueNonneg_71 F
  have hbl := logNonneg_12 F
  have torsionPoints := indicatorEqBound F
  have hr1 : (1 : ℝ) ≤ r := by
    have : 1 ≤ r := Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact i₁.elim0
    exact_mod_cast this
  have hDegree : (r : ℝ) ≤ Λ := by linarith
  have hLogEq_181 : logAux_4 F ≤ Λ := by linarith
  have hByEq_30 : ℓ ≤ Λ := by
    have := mul_le_mul_of_nonneg_left hr1 hValueNonneg_25
    linarith
  have hValueNonneg_23 : 0 ≤ Λ := by linarith
  have hL0Aux : 0 ≤ Λ + indicator2 F := by linarith
  have hH0 : 0 ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + indicator2 F) := mul_nonneg (by positivity) hL0Aux
  have hE0 : (0 : ℝ) ≤ m ^ 5 * logAux_4 F + 40 * m ^ 4 * (r + indicator2 F) * (r + 1) ^ m :=
    (add_nonneg) (mul_nonneg (by positivity) hValueNonnegEq_8) (by positivity)
  have honeA : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
  by_cases hm : m < 2
  · have hPowEqSubring : addSubmonoidIffCoeff r m = ∅ := by
      unfold addSubmonoidIffCoeff
      rw [Finset.Ico_eq_empty_of_le (by omega : m ≤ 1), Finset.biUnion_empty]
    refine ⟨⟨X, ⟨X, fun i => ⟨constantCoeff_X _ i, constantCoeff_X _ i⟩, fun η => ?_⟩,
      fun _ => 0, ?_, fun _ => 1, fun _ => ⟨one_ne_zero, ?_⟩, fun _ => 0, ?_, ?_, ?_⟩⟩
    · simp only [aeval_X_left_apply]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · rw [hPowEqSubring]
      simp
    · rw [honeA]
      exact Real.one_le_exp hH0
    · simp [hPowEqSubring]
    · simp [hPowEqSubring]
    · rw [hPowEqSubring, Finset.sum_empty]
      exact hE0
  have hm2Aux : 2 ≤ m := by omega
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm2Aux
  have hM1 : (1 : ℝ) ≤ m := by linarith
  have hsurj : Function.Surjective (valueAux s) := fun x => by
    obtain ⟨c, hc, _⟩ := hs.matrixCard.lift x
    exact ⟨c, hc⟩
  have hValueNonneg_24 : δ ^ m ^ 3 ≠ 0 := pow_ne_zero _ hδ
  have hHcondEq := hcondCore F r m s δ hsurj hMvPoly_4
  have formHeightAux_12 : house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp (m ^ 3 * logAux_4 F) := by
    have hc : ((δ ^ m ^ 3 : 𝓞 F) : F) = (δ : F) ^ m ^ 3 := by push_cast; rfl
    rw [hc, house_pow]
    calc house (δ : F) ^ m ^ 3 ≤ Real.exp (logAux_4 F) ^ m ^ 3 :=
          pow_le_pow_left₀ (house_nonneg _) hTotalDegreeLeS _
      _ = Real.exp (m ^ 3 * logAux_4 F) := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have hMatrixEqLeTrans_4 := unfoldFinrankLe F
  have hLeadingCoeffEq_3 := logBound_131 F
  have hLogEqLogNonneg_99 : 0 ≤ Real.log (finrankExp F) := Real.log_nonneg (by linarith)
  obtain ⟨β, hAddEq_9⟩ : ∃ β : ℝ, β = Real.log (finrankExp F) + m ^ 3 * logAux_4 F := ⟨_, rfl⟩
  obtain ⟨A, hAEqAdd⟩ : ∃ A : ℝ, A = ℓ + 3 * β + 3 * m * (r + 3) := ⟨_, rfl⟩
  have hPowEqMulNonneg_14 : 0 ≤ (m : ℝ) ^ 3 * logAux_4 F := mul_nonneg (by positivity) hValueNonnegEq_8
  have filter54 : 0 ≤ β := by rw [hAddEq_9]; linarith
  have hSubringMembership_2 : β ≤ A := by
    rw [hAEqAdd]
    have : (0 : ℝ) ≤ 3 * m * (r + 3) := by positivity
    linarith
  have hA0Core : 0 ≤ A := by linarith
  have hMulMembership_2 : finrankExp F * house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp β := by
    rw [hAddEq_9, Real.exp_add, Real.exp_log (by linarith)]
    exact mul_le_mul_of_nonneg_left formHeightAux_12 (by linarith)
  obtain ⟨NF⟩ := hnormal F r m s i₁ i₂ (δ ^ m ^ 3) β A hm2Aux h12 hValueNonneg_24 hHcondEq hcondHlift_2 hMulMembership_2 hSubringMembership_2
  obtain ⟨Φ, hΦ⟩ := hinv (𝓞 F) r m i₁ NF.a NF.h NF.first.1 fun i => (NF.hTotalDegreeLtM i).1
  have hsh := hshift F r m s i₁ i₂ ℓ β A NF Φ (δ ^ m ^ 3) h12 hValueNonneg_25 filter54 hAEqAdd.ge hΦ hValueNonneg_24 hHcondEq hMulMembership_2
  obtain ⟨⟨rank, hInjectiveEq_26, hrank⟩, hsum, hcard, hpure⟩ := horder r m i₁ i₂
  have mvPowerSeriesConstantCoeff_4 : ∀ i, constantCoeff (Φ i) = 0 := fun i => (hΦ.1 i).1
  have hM3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ hM1 (by norm_num : 1 ≤ 3)
  have hmono : ∀ k ≤ 5, (m : ℝ) ^ k * (Λ + indicator2 F) ≤ (m : ℝ) ^ 5 * (Λ + indicator2 F) :=
    fun k hk => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 hk) hL0Aux
  have hA : A ≤ 15 * (m : ℝ) ^ 3 * (Λ + indicator2 F) := by
    have p1 : (m : ℝ) ^ 3 * logAux_4 F ≤ (m : ℝ) ^ 3 * Λ :=
      mul_le_mul_of_nonneg_left hLogEq_181 (by positivity)
    have p2 : (m : ℝ) * r ≤ m * Λ := mul_le_mul_of_nonneg_left hDegree (by positivity)
    have primrecGtPair : (m : ℝ) * Λ ≤ m ^ 3 * Λ := mul_le_mul_of_nonneg_right hM3 hValueNonneg_23
    have primrecGt : Λ ≤ (m : ℝ) ^ 3 * Λ := le_mul_of_one_le_left hValueNonneg_23 (one_le_pow₀ hM1)
    have seven_le : (m : ℝ) ^ 3 * 2 ≤ m ^ 3 * (Λ + indicator2 F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have powBoundAux_23 : 0 ≤ (m : ℝ) ^ 3 * indicator2 F := by positivity
    rw [hAEqAdd, hAddEq_9]
    linarith
  have hPowEqPowLePowRight_18 : 500 * (m : ℝ) ^ 5 * (Λ + indicator2 F) ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + indicator2 F) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 5) (by norm_num)) hL0Aux
  have hIndicatorEqEqBy_3 : (2 : ℝ) ≤ (m : ℝ) ^ 5 * (Λ + indicator2 F) := by
    have := hmono 0 (by norm_num)
    simp only [pow_zero, one_mul] at this
    linarith
  have hAevalDistinct : (m : ℝ) ^ 3 * (r + indicator2 F) ≤ (m : ℝ) ^ 3 * (Λ + indicator2 F) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨wt, hwt⟩ : ∃ wt : (Fin r →₀ ℕ) → ℝ, ∀ μ, wt μ = 30 * (m : ℝ) ^ 3 * (r + indicator2 F) +
      (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logAux_4 F else 0) + 3 * m + ℓ * μ.degree -
        ((μ i₁ : ℝ) - μ i₂) * A := ⟨_, fun _ => rfl⟩
  refine ⟨⟨Φ, ⟨_, hΦ⟩, rank, hInjectiveEq_26, fun μ => if μ.degree = μ i₁ then δ ^ m ^ 3 else 1, ?_, wt,
    ?_, ?_, ?_⟩⟩
  · intro μ
    split_ifs
    · refine ⟨hValueNonneg_24, formHeightAux_12.trans (Real.exp_le_exp.2 ?_)⟩
      have := hmono 3 (by norm_num)
      have : (m : ℝ) ^ 3 * logAux_4 F ≤ (m : ℝ) ^ 3 * (Λ + indicator2 F) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · exact ⟨one_ne_zero, by rw [honeA]; exact Real.one_le_exp hH0⟩
  · intro μ hμ
    have hD : (μ.degree : ℝ) ≤ m := by exact_mod_cast (degreeLtM hμ).le
    have ha1Core : (μ i₁ : ℝ) ≤ μ.degree := by exact_mod_cast degreeBoundAux μ i₁
    have ha2Aux : (μ i₂ : ℝ) ≤ μ.degree := by exact_mod_cast degreeBoundAux μ i₂
    have hp : 0 ≤ (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logAux_4 F else 0) ∧
        (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logAux_4 F else 0) ≤
          (m : ℝ) ^ 3 * logAux_4 F := by
      split_ifs
      · exact ⟨hPowEqMulNonneg_14, le_rfl⟩
      · exact ⟨le_rfl, hPowEqMulNonneg_14⟩
    have e1 : ℓ * μ.degree ≤ Λ * m := mul_le_mul hByEq_30 hD (Nat.cast_nonneg _) hValueNonneg_23
    have e2 : 0 ≤ ℓ * μ.degree := mul_nonneg hValueNonneg_25 (Nat.cast_nonneg _)
    have e3A : (μ i₂ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (ha2Aux.trans hD) hA0Core
    have e4 : 0 ≤ (μ i₂ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hA0Core
    have e5 : (μ i₁ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (ha1Core.trans hD) hA0Core
    have e6 : 0 ≤ (μ i₁ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hA0Core
    have e7Core : (m : ℝ) * A ≤ m * (15 * (m : ℝ) ^ 3 * (Λ + indicator2 F)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have e8 : (m : ℝ) ^ 3 * logAux_4 F ≤ (m : ℝ) ^ 3 * (Λ + indicator2 F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have intermediateFieldIndepCondMap : (m : ℝ) * 2 ≤ m * (Λ + indicator2 F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have subNeZero : Λ * m ≤ m * (Λ + indicator2 F) := by
      have : 0 ≤ (m : ℝ) * indicator2 F := by positivity
      linarith
    have e11 : 0 ≤ 30 * (m : ℝ) ^ 3 * (r + indicator2 F) := by positivity
    have h1 := hmono 1 (by norm_num)
    have h3 := hmono 3 (by norm_num)
    have h4 := hmono 4 (by norm_num)
    rw [hwt μ, abs_le]
    constructor <;> linarith
  · intro μ hμ n
    have hdegAux := degreeLtM hμ
    obtain ⟨P, hMvPolyEq_21, hCoeffEq_15, hAevalAevalEq_3, hPle⟩ := hsh μ hμ n
    have hc0 : 0 ≤ (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) := by
      split_ifs
      · exact house_nonneg _
      · exact zero_le_one
    have hc : (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) ≤
        Real.exp (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logAux_4 F else 0) := by
      split_ifs
      · exact formHeightAux_12
      · simp
    obtain ⟨P', hFoldrCoeffEq, hValuationEqBy_10⟩ := hlift F r m s ℓ Λ _ hs
      (add_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hc0 (by positivity))
        (Real.exp_pos _).le)) (Real.exp_pos _).le) P hPle
    refine ⟨P', constantCoeffRingHomMem (by omega) hMvPolyEq_21 hFoldrCoeffEq, ?_, ?_, ?_⟩
    · rw [aevalAux_6 mvPowerSeriesConstantCoeff_4 hFoldrCoeffEq μ hdegAux]
      exact hCoeffEq_15
    · intro ν hν hlt
      rw [aevalAux_6 mvPowerSeriesConstantCoeff_4 hFoldrCoeffEq ν (degreeLtM hν)]
      refine hAevalAevalEq_3 ν hν ?_ ?_
      · rintro rfl
        exact lt_irrefl _ hlt
      · intro hE
        exact absurd hlt (not_lt.2 (hrank μ hμ ν hν hE).le)
    · refine ⟨hValuationEqBy_10.1, fun ν => (hValuationEqBy_10.2 ν).trans ?_⟩
      have key : Real.exp (30 * m ^ 3 * (r + indicator2 F)) *
          ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
            Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) ≤ Real.exp (wt μ) := by
        have e : wt μ = 30 * (m : ℝ) ^ 3 * (r + indicator2 F) +
            ((if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logAux_4 F else 0) +
              (3 * m + (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) := by rw [hwt μ]; ring
        rw [e, Real.exp_add, Real.exp_add, Real.exp_add, mul_assoc _ (8 ^ m)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hc (mul_le_mul_of_nonneg_right
          (powLeExp_24 m) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      have hOneBound_24 : 30 * (m : ℝ) ^ 3 * (r + indicator2 F) + 6 * m ^ 2 * A ≤
          500 * ((m : ℝ) + 1) ^ 5 * (Λ + indicator2 F) - 1 := by
        have f1 : 6 * (m : ℝ) ^ 2 * A ≤ 6 * m ^ 2 * (15 * (m : ℝ) ^ 3 * (Λ + indicator2 F)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
        have h3 := hmono 3 (by norm_num)
        linarith
      have hOneBound_31 : 200 * (m : ℝ) ^ 3 * Λ ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + indicator2 F) - 1 := by
        have h3 := hmono 3 (by norm_num)
        have : (m : ℝ) ^ 3 * Λ ≤ (m : ℝ) ^ 3 * (Λ + indicator2 F) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      calc Real.exp (30 * m ^ 3 * (r + indicator2 F)) * (|(n : ℝ)| *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A)) +
            Real.exp (200 * m ^ 3 * Λ)
          = |(n : ℝ)| * (Real.exp (30 * m ^ 3 * (r + indicator2 F)) *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) +
            (Real.exp (30 * m ^ 3 * (r + indicator2 F) + 6 * m ^ 2 * A) +
              Real.exp (200 * m ^ 3 * Λ)) := by rw [Real.exp_add]; ring
        _ ≤ |(n : ℝ)| * Real.exp (wt μ) + Real.exp (500 * ((m : ℝ) + 1) ^ 5 * (Λ + indicator2 F)) :=
          (add_le_add) (mul_le_mul_of_nonneg_left key (abs_nonneg _))
            (expBd15 hOneBound_24 hOneBound_31)
  · have htermA : ∀ μ ∈ addSubmonoidIffCoeff r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) =
        ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + indicator2 F) + 3 * m) +
          ((m : ℝ) - μ.degree) * (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logAux_4 F else 0) -
          A * (((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂)) := fun μ _ => by rw [hwt μ]; ring
    rw [Finset.sum_congr rfl htermA, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum, mul_zero, sub_zero]
    have h1 : ∑ μ ∈ addSubmonoidIffCoeff r m, ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + indicator2 F) + 3 * m) ≤
        ∑ μ ∈ addSubmonoidIffCoeff r m, (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + indicator2 F) + 3 * m) :=
      Finset.sum_le_sum fun μ _ => mul_le_mul_of_nonneg_right
        (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) (by positivity)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ∑ μ ∈ addSubmonoidIffCoeff r m, ((m : ℝ) - μ.degree) *
          (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logAux_4 F else 0) ≤
        ∑ μ ∈ (addSubmonoidIffCoeff r m).filter (fun μ => μ.degree = μ i₁),
          (m : ℝ) * ((m : ℝ) ^ 3 * logAux_4 F) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun μ _ => ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_right
          (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) hPowEqMulNonneg_14
      · simp
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have hUnivEqHcard : ((addSubmonoidIffCoeff r m).card : ℝ) ≤ ((r : ℝ) + 1) ^ m := by exact_mod_cast hcard
    have hFilterEqBy_6 : (((addSubmonoidIffCoeff r m).filter fun μ => μ.degree = μ i₁).card : ℝ) ≤ m := by
      exact_mod_cast hpure
    have hT : (2 : ℝ) ≤ r + indicator2 F := by linarith
    have k1A := mul_le_mul_of_nonneg_right hUnivEqHcard
      (by positivity : (0 : ℝ) ≤ (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + indicator2 F) + 3 * m))
    have k2A : (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + indicator2 F) + 3 * m) ≤
        40 * m ^ 4 * (r + indicator2 F) := by
      have f1 : (m : ℝ) ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
      have f2 : (m : ℝ) ^ 4 * 2 ≤ m ^ 4 * (r + indicator2 F) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      have f3A : (0 : ℝ) ≤ (m : ℝ) ^ 4 := by positivity
      linarith
    have k3 := mul_le_mul_of_nonneg_left k2A (by positivity : (0 : ℝ) ≤ ((r : ℝ) + 1) ^ m)
    have k4 := mul_le_mul_of_nonneg_right hFilterEqBy_6
      (mul_nonneg (by positivity) hPowEqMulNonneg_14 : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) ^ 3 * logAux_4 F))
    linarith
end Arithmetic.AllDegreesForm
end
end

/- P.M22257 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
/-- 用归纳法证明DegreeOfCoeffCond。 -/
private theorem sumMemCard_4 (hA : MvPolyExpCond_3) {r k : ℕ} {ℓ B : ℝ} {ι : Type}
    (u : Finset ι) (f : ι → MvPolynomial (Fin r) ℤ) (hf : ∀ j ∈ u, DegreeOfCoeffCond ℓ k (f j) B) :
    DegreeOfCoeffCond ℓ k (∑ j ∈ u, f j) (u.card * B) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (hA r k k ℓ 0 0).1
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_mul, one_mul,
      (add_comm) ((u.card : ℝ) * B) B]
    exact (hA r k k ℓ B (u.card * B)).2.2.1 _ _ (hf a (Finset.mem_insert_self a u))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
/-- 由多项式不等式推出维数的上界。 -/
private theorem finrankLeExp_5 {F : Type} [Field F] [NumberField F] {r : ℕ} {s : Fin r → 𝓞 F}
    {ℓ Λ : ℝ} (hP : EqnMonicCond s ℓ Λ) (hr : 0 < r) :
    8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ ∧ expLog F ≤ Real.exp Λ ∧
      expLog F * Real.exp (logRootDiscriminant F) ≤ Real.exp Λ ∧ Real.exp ℓ ≤ Real.exp Λ ∧
      Real.exp r ≤ Real.exp Λ := by
  obtain ⟨hValueNonneg_25, hMulBound_27, hsize⟩ := hP.size
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hd1Core : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hL : 0 ≤ logRootDiscriminant F := div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _)
  have hELeL : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp hL
  have hS : 1 ≤ expLog F := Real.one_le_exp (by positivity)
  have torsionPoints_2 : 2 ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
  have hd2Core : 1 ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd1Core
  have hc : 0 < 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) := by positivity
  have hmainA : 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) *
      Real.exp (logRootDiscriminant F) * expLog F * Real.exp r ≤ Real.exp Λ := by
    have h := Real.exp_le_exp.2 hsize
    rwa [Real.exp_add, Real.exp_add, logAux_4, Real.exp_add, finrankExp, Real.exp_log hc,
      Real.exp_log (by linarith)] at h
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) :=
    one_le_mul_of_one_le_of_one_le hd2Core hELeL
  have hBallMembership : 1 ≤ Real.exp (logRootDiscriminant F) * expLog F := one_le_mul_of_one_le_of_one_le hELeL hS
  have hSLCore : expLog F * Real.exp (logRootDiscriminant F) ≤ Real.exp Λ := by
    calc expLog F * Real.exp (logRootDiscriminant F)
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) * Real.exp r) *
          (expLog F * Real.exp (logRootDiscriminant F)) :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := hmainA
  refine ⟨?_, ?_, hSLCore, Real.exp_le_exp.2 (by nlinarith), ?_⟩
  · calc 8 * (finrank ℚ F : ℝ) ^ 2
        ≤ (6 * (Real.exp (logRootDiscriminant F) * (Real.exp (logRootDiscriminant F) * expLog F)) *
          Real.exp r) * (finrank ℚ F : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : 1 ≤ Real.exp (logRootDiscriminant F) * (Real.exp (logRootDiscriminant F) * expLog F) :=
            one_le_mul_of_one_le_of_one_le hELeL hBallMembership
          nlinarith
      _ = _ := by ring
      _ ≤ _ := hmainA
  · nlinarith
  · calc Real.exp r
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) *
          (Real.exp (logRootDiscriminant F) * expLog F)) * Real.exp r :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := hmainA
/-- 用外延性验证该结论。 -/
theorem hdiffPos : ArithAllDegreesFormCond_62 := by
  intro hT hJA hA hN hV F _ _ r s ℓ Λ δ hP hδ hPowEqLeSelfPow_2 i
  obtain ⟨ω, hω⟩ := finrankFinrankPos_4 F
  obtain ⟨ω', -, hsum, hmul, hHdiff_2, hdiff⟩ := hT F ω hω
  choose z hz using hdiff δ hδ
  obtain ⟨hPowEq_128, hESCore, hSLCore, hPosAux, hMulEqJ⟩ := finrankLeExp_5 hP i.pos
  have hd1Core : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have lift : ∀ x : 𝓞 F, ∃ P : MvPolynomial (Fin r) ℤ,
      DegreeOfCoeffCond ℓ 1 P (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧
        aeval s P = x := by
    intro x
    obtain ⟨c, hc, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨P, hP1, hP2⟩ := (hN F r 1 1 1 s ℓ _ 0 hP.normLeHeight).2.2 c hw
    exact ⟨P, hP1, hP2.trans hc⟩
  choose Ω mvPowerSeriesPderiv hKAux_4 using fun j => lift (ω j)
  choose laurentSeries hLz laurentSeriesLift using fun j => lift (z j)
  have h1 : ∀ j, s i * aeval s (Ω j) =
      ∑ k, ((ω.repr (s i * ω j) k : ℤ) : 𝓞 F) * aeval s (Ω k) := by
    intro j
    simp only [hKAux_4]
    conv_lhs => rw [← ω.sum_repr (s i * ω j)]
    simp only [zsmul_eq_mul]
  have h2 : ∀ k, s i * aeval s (laurentSeries k) =
      ∑ j, ((ω.repr (s i * ω j) k : ℤ) : 𝓞 F) * aeval s (laurentSeries j) := by
    intro k
    simp only [laurentSeriesLift]
    apply RingOfIntegers.ext
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_sum, map_intCast] at hz hmul ⊢
    rw [hz k, mul_left_comm, hmul (s i) k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz j]
    ring
  have h3 : ∑ j, aeval s (Ω j) * aeval s (laurentSeries j) = δ := by
    simp only [hKAux_4, laurentSeriesLift]
    apply RingOfIntegers.ext
    push_cast
    simp_rw [hz]
    calc ∑ j, ((ω j : 𝓞 F) : F) * ((δ : F) * ω' j)
        = (δ : F) * ∑ j, ((ω j : 𝓞 F) : F) * ω' j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = δ := by rw [hsum, mul_one]
  refine ⟨_, hJA F r _ s i (fun j k => ω.repr (s i * ω j) k) Ω laurentSeries δ h1 h2 h3, ?_⟩
  set E := Real.exp Λ with hE
  have hPowEq_16 : 8 ≤ E := by nlinarith
  have hE1 : 1 ≤ E := by linarith
  have hSubmEq_3 : (finrank ℚ F : ℝ) ≤ E := by nlinarith
  have hE2Core : Real.exp (2 * Λ) = E ^ 2 := by
    rw [hE, ← Real.exp_nat_mul]
    norm_num
  have naturalAux_42 : ∀ k : ℕ, Real.exp (k * r) ≤ E ^ k := fun k => by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hMulEqJ k
  have hstepA : ∀ (c : ℝ) (n : ℕ), c ≤ E → c * E ^ n ≤ E ^ (n + 1) := fun c n h => by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have mono : ∀ (k k' : ℕ) (B B' : ℝ) (P : MvPolynomial (Fin r) ℤ), k ≤ k' → B ≤ B' →
      DegreeOfCoeffCond ℓ k P B → DegreeOfCoeffCond ℓ k' P B' :=
    fun k k' B B' P hk hB h => (hA r k k' ℓ B B').2.2.2.2 P hk hB h
  have hLogHeightEqBy_3 : ∀ j, house ((ω j : 𝓞 F) : F) ≤ E := fun j => (hω.normLeHeight j).trans hSLCore
  have houseAux_9 : ∀ j, house ((z j : 𝓞 F) : F) ≤ 2 * E ^ 2 := by
    intro j
    rw [hz j]
    calc house ((δ : F) * ω' j) ≤ house (δ : F) * house (ω' j) := house_mul_le _ _
      _ ≤ E * (2 * E) :=
          mul_le_mul hPowEqLeSelfPow_2 (by linarith [hHdiff_2 j]) (house_nonneg _) (Real.exp_pos _).le
      _ = 2 * E ^ 2 := by ring
  have ht : ∀ j k, |((ω.repr (s i * ω j) k : ℤ) : ℝ)| ≤ E ^ 3 := by
    intro j k
    have hh : house (((s i * ω j : 𝓞 F)) : F) ≤ E * E := by
      calc house (((s i * ω j : 𝓞 F)) : F)
          = house (((s i : 𝓞 F) : F) * ((ω j : 𝓞 F) : F)) := by norm_cast
        _ ≤ house ((s i : 𝓞 F) : F) * house ((ω j : 𝓞 F) : F) := house_mul_le _ _
        _ ≤ E * E := mul_le_mul ((hP.normLeHeight i).trans hPosAux) (hLogHeightEqBy_3 j) (house_nonneg _)
            (Real.exp_pos _).le
    calc _ ≤ expLog F * house (((s i * ω j : 𝓞 F)) : F) := hω.hReprLeExpLog _ k
      _ ≤ E * (E * E) := mul_le_mul hESCore hh (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 3 := by ring
  have hPowEqMono_13 : ∀ j, DegreeOfCoeffCond ℓ 1 (Ω j) (E ^ 3) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [hE2Core]
      have := mul_le_mul hPowEq_128 (hLogHeightEqBy_3 j) (house_nonneg _) (by positivity)
      have : 2 * E ^ 2 ≤ E ^ 3 := hstepA 2 2 (by linarith)
      linarith) (mvPowerSeriesPderiv j)
  have frameAux_5 : ∀ j, DegreeOfCoeffCond ℓ 1 (laurentSeries j) (E ^ 4) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [hE2Core]
      have := mul_le_mul hPowEq_128 (houseAux_9 j) (house_nonneg _) (by positivity)
      have : 3 * E ^ 3 ≤ E ^ 4 := hstepA 3 3 (by linarith)
      have : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ hE1 (by norm_num)
      linarith) (hLz j)
  have hX : DegreeOfCoeffCond ℓ 1 (X i : MvPolynomial (Fin r) ℤ) E :=
    mono 1 1 _ _ _ le_rfl hPosAux ((hA r 1 1 ℓ 0 0).2.1 i)
  have hPowEq_308 : ∀ j, DegreeOfCoeffCond ℓ 2 (X i * Ω j) (E ^ 5) := fun j =>
    mono _ 2 _ _ _ le_rfl (by
      have := mul_le_mul_of_nonneg_right (naturalAux_42 1) (by positivity : (0 : ℝ) ≤ E * E ^ 3)
      linarith) ((hN F r 1 1 1 s ℓ E (E ^ 3) hP.normLeHeight).2.1 _ _ hX (hPowEqMono_13 j))
  have hRangeEq_11 : ∀ j, DegreeOfCoeffCond ℓ 2 (∑ k, C (ω.repr (s i * ω j) k) * Ω k) (E ^ 7) := fun j =>
    mono 2 2 _ _ _ le_rfl (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hstepA _ 6 hSubmEq_3) (sumMemCard_4 hA Finset.univ _ fun k _ =>
        mono 1 2 _ _ _ (by norm_num) (by
          have := mul_le_mul_of_nonneg_right (ht j k) (by positivity : (0 : ℝ) ≤ E ^ 3)
          linarith) ((hA r 1 1 ℓ (E ^ 3) 0).2.2.2.1 (Ω k) _ (hPowEqMono_13 k)))
  have hκ : ∀ j, DegreeOfCoeffCond ℓ 2 (X i * Ω j - ∑ k, C (ω.repr (s i * ω j) k) * Ω k) (E ^ 8) := by
    intro j
    have hneg := (hA r 2 2 ℓ (E ^ 7) 0).2.2.2.1 _ (-1) (hRangeEq_11 j)
    have haddAux := (hA r 2 2 ℓ (E ^ 5) _).2.2.1 _ _ (hPowEq_308 j) hneg
    rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at haddAux
    refine mono 2 2 _ _ _ le_rfl ?_ haddAux
    have : 2 * E ^ 7 ≤ E ^ 8 := hstepA 2 7 (by linarith)
    have : E ^ 5 ≤ E ^ 7 := pow_le_pow_right₀ hE1 (by norm_num)
    norm_num
    linarith
  have lAlgebraMap : ∀ j, DegreeOfCoeffCond ℓ 3 ((X i * Ω j - ∑ k, C (ω.repr (s i * ω j) k) * Ω k) * laurentSeries j)
      (E ^ 14) := fun j =>
    mono _ 3 _ _ _ le_rfl (by
      have := mul_le_mul_of_nonneg_right (naturalAux_42 2) (by positivity : (0 : ℝ) ≤ E ^ 8 * E ^ 4)
      linarith) ((hN F r 2 1 1 s ℓ (E ^ 8) (E ^ 4) hP.normLeHeight).2.1 _ _ (hκ j) (frameAux_5 j))
  refine mono 3 4 _ _ _ (by norm_num) ?_ (sumMemCard_4 hA Finset.univ _ fun j _ => lAlgebraMap j)
  rw [Finset.card_univ, Fintype.card_fin,
    show (40 : ℝ) * Λ = ((40 : ℕ) : ℝ) * Λ by norm_num, Real.exp_nat_mul]
  exact (hstepA _ 14 hSubmEq_3).trans (pow_le_pow_right₀ hE1 (by norm_num))
end Arithmetic.AllDegreesForm
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial
/-- 用外延性验证系数恒等式。 -/
private theorem coeffEq_135 {σ R : Type*} [CommRing R] {μ : σ →₀ ℕ}
    (hμ : μ.degree = 1) (p q : MvPolynomial σ R) :
    (p * q).coeff μ = p.coeff 0 * q.coeff μ + p.coeff μ * q.coeff 0 := by
  classical
  have h0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hanti : Finset.HasAntidiagonal.antidiagonal μ = {(0, μ), (μ, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro rfl
      rw [map_add] at hμ
      rcases (by omega : a.degree = 0 ∨ b.degree = 0) with h | h
      · rw [Finsupp.degree_eq_zero_iff] at h; subst h; simp
      · rw [Finsupp.degree_eq_zero_iff] at h; subst h; simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [coeff_mul, hanti, Finset.sum_pair (by simp [Ne.symm h0])]
/-- 用归纳法证明求值恒等式。 -/
private theorem constantCoeffEqAeval_2 {σ R : Type*} [CommRing R] (s : σ → R)
    (P : MvPolynomial σ ℤ) : constantCoeff (aeval (fun i => C (s i) + X i) P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
/-- 分情形证明该结论。 -/
theorem mvPolyMvPoly_4 : NumberFieldMvPolyCond_78 := by
  intro F _ _ r n s i t ω L δ hω hL hδ μ hμ
  have hT0Aux : ∀ P : MvPolynomial (Fin r) ℤ, (mvPolyAux_25 s P).coeff 0 = aeval s P := fun P => by
    exact constantCoeffEqAeval_2 s P
  have hValueNonneg_22 : ∀ j, aeval s (X i * ω j - ∑ k, C (t j k) * ω k) = 0 := fun j => by
    simp [hω j]
  have hsum : mvPolyAux_25 s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j) =
      ∑ j, mvPolyAux_25 s (X i * ω j - ∑ k, C (t j k) * ω k) * mvPolyAux_25 s (L j) := by
    simp only [mvPolyAux_25, map_sum, map_mul]
  rw [hsum]
  rcases (by omega : μ.degree = 0 ∨ μ.degree = 1) with h | h
  · rw [Finsupp.degree_eq_zero_iff] at h
    subst h
    simp only [← constantCoeff_eq, map_sum, map_mul, constantCoeff_X, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [constantCoeff_eq, hT0Aux, hValueNonneg_22, zero_mul]
  · simp only [coeff_sum, coeffEq_135 h, hT0Aux, hValueNonneg_22, zero_mul, zero_add]
    have hμ0 : (0 : Fin r →₀ ℕ) ≠ μ := by rintro rfl; simp at h
    have hlinAux : ∀ j, (mvPolyAux_25 s (X i * ω j - ∑ k, C (t j k) * ω k)).coeff μ =
        (if Finsupp.single i 1 = μ then aeval s (ω j) else 0) +
          s i * (mvPolyAux_25 s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (mvPolyAux_25 s (ω k)).coeff μ := by
      intro j
      have e : mvPolyAux_25 s (X i * ω j - ∑ k, C (t j k) * ω k) =
          (C (s i) + X i) * mvPolyAux_25 s (ω j) - ∑ k, C (t j k : 𝓞 F) * mvPolyAux_25 s (ω k) := by
        simp [mvPolyAux_25]
      rw [e, coeff_sub, coeffEq_135 h, coeff_sum]
      simp only [coeff_C_mul]
      simp [coeff_C, coeff_X, hμ0, hT0Aux]
      ring
    have hr : (C δ : MvPolynomial (Fin r) (𝓞 F)).coeff 0 *
          (X i : MvPolynomial (Fin r) (𝓞 F)).coeff μ +
        (C δ : MvPolynomial (Fin r) (𝓞 F)).coeff μ *
          (X i : MvPolynomial (Fin r) (𝓞 F)).coeff 0 =
        if Finsupp.single i 1 = μ then δ else 0 := by
      simp [coeff_C, coeff_X, hμ0]
    have key : ∑ j, (s i * (mvPolyAux_25 s (ω j)).coeff μ -
        ∑ k, (t j k : 𝓞 F) * (mvPolyAux_25 s (ω k)).coeff μ) * aeval s (L j) = 0 := by
      have e : ∀ j, (s i * (mvPolyAux_25 s (ω j)).coeff μ -
          ∑ k, (t j k : 𝓞 F) * (mvPolyAux_25 s (ω k)).coeff μ) * aeval s (L j) =
          (∑ k, (t k j : 𝓞 F) * aeval s (L k)) * (mvPolyAux_25 s (ω j)).coeff μ -
            ∑ k, (t j k : 𝓞 F) * (mvPolyAux_25 s (ω k)).coeff μ * aeval s (L j) := by
        intro j
        rw [← hL j]
        simp only [sub_mul, Finset.sum_mul]
        ring
      rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, sub_eq_zero]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hsplit : ∀ j, ((if Finsupp.single i 1 = μ then aeval s (ω j) else 0) +
        s i * (mvPolyAux_25 s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (mvPolyAux_25 s (ω k)).coeff μ) *
          aeval s (L j) = (if Finsupp.single i 1 = μ then aeval s (ω j) else 0) * aeval s (L j) +
        (s i * (mvPolyAux_25 s (ω j)).coeff μ -
          ∑ k, (t j k : 𝓞 F) * (mvPolyAux_25 s (ω k)).coeff μ) * aeval s (L j) := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => by rw [hlinAux j, hsplit j], Finset.sum_add_distrib, key,
      (add_zero), hr]
    by_cases hi : Finsupp.single i 1 = μ <;> simp [hi, hδ]
/-- 由mvPolyMvPoly_4推出该结论。 -/
theorem arithAllDegreesForm_21 : NumberFieldMvPolyCond_78 := mvPolyMvPoly_4
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open MvPolynomial
/-- 化简后证明DegreeOfCoeffCond。 -/
private lemma mvPolyAux_334 {r : ℕ} (ℓ : ℝ) (k : ℕ) :
    DegreeOfCoeffCond ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 := by
  refine ⟨fun i => by simp [degreeOf_zero], fun μ => by simp⟩
/-- 改写后证明DegreeOfCoeffCond。 -/
private lemma mvPolyExp_3 {r : ℕ} (ℓ : ℝ) (i : Fin r) :
    DegreeOfCoeffCond ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ) := by
  classical
  refine ⟨fun j => ?_, fun μ => ?_⟩
  · rw [degreeOf_X]
    split_ifs <;> simp
  · rw [coeff_X]
    split_ifs with h
    · subst h
      simp [Finsupp.degree_single]
    · simpa using (Real.exp_pos ℓ).le
/-- 逐步推得DegreeOfCoeffCond。 -/
private lemma bAux {r : ℕ} {ℓ B B' : ℝ} {k : ℕ} {P Q : MvPolynomial (Fin r) ℤ}
    (hP : DegreeOfCoeffCond ℓ k P B) (hQ : DegreeOfCoeffCond ℓ k Q B') : DegreeOfCoeffCond ℓ k (P + Q) (B + B') := by
  refine ⟨fun i => (degreeOf_add_le i P Q).trans (max_le (hP.1 i) (hQ.1 i)), fun μ => ?_⟩
  have hw : 0 ≤ Real.exp (ℓ * μ.degree) := (Real.exp_pos _).le
  calc |((P + Q).coeff μ : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|(P.coeff μ : ℝ)| + |(Q.coeff μ : ℝ)|) * Real.exp (ℓ * μ.degree) := by
        rw [show ((P + Q).coeff μ : ℝ) = P.coeff μ + Q.coeff μ by simp]
        exact mul_le_mul_of_nonneg_right (abs_add_le _ _) hw
    _ = |(P.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) +
          |(Q.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (hP.2 μ) (hQ.2 μ)
/-- 改写后证明DegreeOfCoeffCond。 -/
private lemma degreeOfCMulLeCoeffCMul {r : ℕ} {ℓ B : ℝ} {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (n : ℤ)
    (hP : DegreeOfCoeffCond ℓ k P B) : DegreeOfCoeffCond ℓ k (C n * P) (|(n : ℝ)| * B) := by
  refine ⟨fun i => (degreeOf_C_mul_le P i n).trans (hP.1 i), fun μ => ?_⟩
  rw [coeff_C_mul, Int.cast_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hP.2 μ) (abs_nonneg _)
/-- 由hP.1推出DegreeOfCoeffCond。 -/
private lemma arithAllDegreesForm_43 {r : ℕ} {ℓ B B' : ℝ} {k k' : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hk : k ≤ k') (hB : B ≤ B') (hP : DegreeOfCoeffCond ℓ k P B) : DegreeOfCoeffCond ℓ k' P B' :=
  ⟨fun i => (hP.1 i).trans hk, fun μ => (hP.2 μ).trans hB⟩
/-- 由mvPolyAux_334推出MvPolyExpCond_3。 -/
theorem mvPolyAux_652 : MvPolyExpCond_3 := fun _ _ _ ℓ _ _ =>
  ⟨mvPolyAux_334 ℓ _, mvPolyExp_3 ℓ, fun _ _ hP hQ => bAux hP hQ,
    fun _ n hP => degreeOfCMulLeCoeffCMul n hP, fun _ hk hB hP => arithAllDegreesForm_43 hk hB hP⟩
/-- 由mvPolyAux_652推出MvPolyExpCond_3。 -/
theorem mvPolyAux_293 : MvPolyExpCond_3 := mvPolyAux_652
end Arithmetic.AllDegreesForm
end
namespace Arithmetic.AllDegreesForm
open Polynomial
/-- 整理多项式得所需的g存在。 -/
private theorem idealEqN {A : Type} [CommRing A] [IsJacobsonRing A] {n : ℕ}
    (h : ∀ M : Ideal A, M.IsMaximal → ∃ g : Fin (n + 1) → A, Ideal.span (Set.range g) = M)
    (N : Ideal A[X]) (hN : N.IsMaximal) :
    ∃ g : Fin (n + 2) → A[X], Ideal.span (Set.range g) = N := by
  have hM : (N.comap (C : A →+* A[X])).IsMaximal :=
    Polynomial.isMaximal_comap_C_of_isJacobsonRing N
  obtain ⟨g, hg⟩ := h _ hM
  let _ : Field (A ⧸ N.comap (C : A →+* A[X])) := Ideal.Quotient.field _
  let φ : A[X] →+* (A ⧸ N.comap (C : A →+* A[X]))[X] := mapRingHom (Ideal.Quotient.mk _)
  have hφ : Function.Surjective φ := map_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨q, hq⟩ := (IsPrincipalIdealRing.principal (N.map φ)).principal
  obtain ⟨f, rfl⟩ := hφ q
  have hkerAux : RingHom.ker φ ≤ Ideal.span (Set.range (C ∘ g)) := by
    intro x hx
    rw [Set.range_comp, ← Ideal.map_span, hg]
    refine Ideal.mem_map_C_iff.2 fun k => ?_
    rw [RingHom.mem_ker] at hx
    have hk := congrArg (fun y => AddMonoidAlgebra.coeff y k) hx
    simpa [φ, Ideal.Quotient.eq_zero_iff_mem] using hk
  have hCNImpl : Ideal.span (Set.range (C ∘ g)) ≤ N := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : g i ∈ N.comap (C : A →+* A[X]) := hg ▸ Ideal.subset_span ⟨i, rfl⟩
    exact hi
  have hfN : f ∈ N := by
    have hf : φ f ∈ N.map φ := by rw [hq]; exact Submodule.mem_span_singleton_self _
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ hφ] at hf
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
    exact N.add_mem hy (hCNImpl (hkerAux hz))
  refine ⟨Fin.cons f (C ∘ g), ?_⟩
  rw [Fin.range_cons, Ideal.span_insert]
  apply le_antisymm
  · refine sup_le ?_ hCNImpl
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hfN
  · intro x hx
    have sumSubtypeAddSumSubtype_2 : φ x ∈ N.map φ := Ideal.mem_map_of_mem φ hx
    rw [hq] at sumSubtypeAddSumSubtype_2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 sumSubtypeAddSumSubtype_2
    obtain ⟨c', rfl⟩ := hφ c
    have hdiff : x - c' * f ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sub, map_mul, ← smul_eq_mul, hc, sub_self]
    rw [show x = c' * f + (x - c' * f) by ring]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f))
      (hkerAux hdiff)
/-- 分情形证明IsJacobsonRing。 -/
private theorem isJacobsonRingAux : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.2 fun P hP => ?_
  by_cases h : P = ⊥
  · subst h
    refine le_antisymm (fun x hx => ?_) bot_le
    have hu := Ideal.mem_jacobson_bot.1 hx x
    rw [Ideal.mem_bot]
    rcases Int.isUnit_iff.1 hu with h1 | h1 <;> nlinarith
  · have : P.IsMaximal := IsPrime.to_maximal_ideal h
    exact Ideal.jacobson_eq_self_of_isMaximal
/-- 用归纳法证明所需的g存在。 -/
private theorem mvPolyEqM (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ))
    (hM : M.IsMaximal) :
    ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range g) = M := by
  induction r with
  | zero =>
    have : IsPrincipalIdealRing (MvPolynomial (Fin 0) ℤ) :=
      IsPrincipalIdealRing.of_surjective (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 0) ℤ)
        (MvPolynomial.C_surjective (Fin 0))
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal M).principal
    exact ⟨fun _ => a, by rw [Set.range_const, ha]⟩
  | succ n ih =>
    have := isJacobsonRingAux
    let e := (MvPolynomial.finSuccEquiv ℤ n).toRingEquiv
    have hN : (M.comap e.symm).IsMaximal := Ideal.comap_isMaximal_of_surjective _ e.symm.surjective
    obtain ⟨g, hg⟩ := idealEqN ih _ hN
    refine ⟨fun i => e.symm (g i), ?_⟩
    rw [show Set.range (fun i => e.symm (g i)) = e.symm '' Set.range g from Set.range_comp _ _,
      ← Ideal.map_span, hg, Ideal.map_comap_of_surjective _ e.symm.surjective]
/-- 由hM推出IdealMvPolyCond_19。 -/
theorem arithAllDegreesForm_26 : IdealMvPolyCond_19 :=
  fun r M _ hM _ _ => mvPolyEqM r M hM
end Arithmetic.AllDegreesForm
end

/- P.M39454 -/
/- 构造带有素数处作用的算术高斯几何。 -/
section
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF
section Tower
variable {K K' W : Type} [Field K] [Field K'] [Algebra K K'] [AddCommGroup W] [Module K' W]
  [Module K W]
  [IsScalarTower K K' W] {ι κ : Type}
/-- 逐点验证arAct恒等式。 -/
theorem arithActionEqAlgebraMap [Fintype ι] (t : Matrix κ ι K) (x : ι → W) :
    arAct W (t.map (algebraMap K K')) x = arAct W t x := by
  funext k
  simp only [arEqSum, Matrix.map_apply, algebraMap_smul]
/-- 用外延性验证B.map恒等式。 -/
theorem arithActionEqRestrictScalars [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (ι → W)) :
    (B.map (arAct W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).map (arAct W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_map, arithActionEqAlgebraMap]
/-- 用外延性验证B.comap恒等式。 -/
theorem comapEqRestrictScalars_2 [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (κ → W)) :
    (B.comap (arAct W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).comap (arAct W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, arithActionEqAlgebraMap]
/-- 用外延性验证B.comap恒等式。 -/
theorem comapEqRestrictScalars (f : κ → ι) (B : Submodule K' (κ → W)) :
    (B.comap (LinearMap.funLeft K' W f)).restrictScalars K =
      (B.restrictScalars K).comap (LinearMap.funLeft K W f) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap]
  exact Iff.rfl
end Tower
/-- 用外延性验证matZ恒等式。 -/
theorem algebraMapEq_161 {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}
    (t : Matrix κ ι ℤ) :
    (matZ K t).map (algebraMap K K') = matZ K' t := by
  ext k i
  simp
section Restrict
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] (M : FMS.{0} K')
/-- 给出Module的实例。 -/
local instance (priority := 10) compHomAlgebraMap : Module K M.W := Module.compHom M.W (algebraMap K K')
/-- 给出IsScalarTower的实例。 -/
local instance ofAlgebraMapSmul : IsScalarTower K K' M.W := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
/-- 由M.D构造submAux_465。 -/
def submAux_465 (ι : Type) : Set (Submodule K (ι → M.W)) := {A | ∃ B ∈ M.D ι, B.restrictScalars K = A}
/-- 化简后证明SmBotInfBotMem。 -/
theorem submAux_491 : SmBotInfBotMem K M.W (submAux_465 K M) where
  bot_mem ι _ := ⟨⊥, M.bot_mem ι, by simp⟩
  inf_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊓ B, M.inf_mem hA hB, Submodule.restrictScalars_inf K A B⟩
  sup_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊔ B, M.sup_mem hA hB, Submodule.restrictScalars_sup K A B⟩
  map_mem t := by
    rintro A ⟨B, hB, rfl⟩
    exact ⟨_, M.map_mem (t.map (algebraMap K K')) hB, arithActionEqRestrictScalars t B⟩
  aMemComap t := by
    rintro B ⟨C, hC, rfl⟩
    exact ⟨_, M.comap_mem (t.map (algebraMap K K')) hC, comapEqRestrictScalars_2 t C⟩
/-- 由SMS.srMap构造submSystem_22。 -/
def submSystem_22 : SMS.{0} K := SMS.srMap M.W (submAux_465 K M) (submAux_491 K M)
/-- 验证所需的B存在。 -/
theorem restrictScalarsEqA {ι : Type} {A : Submodule K (ι → M.W)} (h : A ∈ (submSystem_22 K M).D ι) :
    ∃ B ∈ M.D ι, B.restrictScalars K = A := h
/-- 组合各分量定义subSubmSystem_3。 -/
def subSubmSystem_3 (ι : Type) [Fintype ι] : M.Sub ι ≃o (submSystem_22 K M).Sub ι where
  toFun B := ⟨B.1.restrictScalars K, B.1, B.2, rfl⟩
  invFun A := ⟨(restrictScalarsEqA K M A.2).choose, (restrictScalarsEqA K M A.2).choose_spec.1⟩
  left_inv B := Subtype.ext <| Submodule.restrictScalars_injective K _ _
    (show ∃ C ∈ M.D ι, C.restrictScalars K =
        B.1.restrictScalars K from ⟨B.1, B.2, rfl⟩).choose_spec.2
  right_inv A := Subtype.ext (restrictScalarsEqA K M A.2).choose_spec.2
  map_rel_iff' := Iff.rfl
variable {K M} {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 用外延性验证subSubmSystem_3恒等式。 -/
theorem algebraMapEq_220 (t : Matrix κ ι K) (B : M.Sub ι) :
    subSubmSystem_3 K M κ (B.map (t.map (algebraMap K K'))) = (subSubmSystem_3 K M ι B).map t :=
  Subtype.ext (arithActionEqRestrictScalars t B.1)
/-- 用外延性验证subSubmSystem_3恒等式。 -/
theorem comapSubmEq_68 (t : Matrix κ ι K) (B : M.Sub κ) :
    subSubmSystem_3 K M ι (B.comap (t.map (algebraMap K K'))) = (subSubmSystem_3 K M κ B).comap t :=
  Subtype.ext (comapEqRestrictScalars_2 t B.1)
/-- 改写后证明subSubmSystem_3恒等式。 -/
theorem algebraMapEq_236 (t : Matrix κ ι K) (A : (submSystem_22 K M).Sub ι) :
    (subSubmSystem_3 K M κ).symm (A.map t) =
        ((subSubmSystem_3 K M ι).symm A).map (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, algebraMapEq_220, OrderIso.apply_symm_apply]
/-- 改写后证明subSubmSystem_3恒等式。 -/
theorem comapSubmEq_76 (t : Matrix κ ι K) (A : (submSystem_22 K M).Sub κ) :
    (subSubmSystem_3 K M ι).symm (A.comap t) =
        ((subSubmSystem_3 K M κ).symm A).comap (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, comapSubmEq_68, OrderIso.apply_symm_apply]
/-- 用外延性验证subSubmSystem_3恒等式。 -/
theorem directSumSubmsEq_13 (B : M.Sub ι) (C : M.Sub κ) :
    subSubmSystem_3 K M (ι ⊕ κ) (B.directSum C) = (subSubmSystem_3 K M ι B).directSum (subSubmSystem_3 K M κ C) :=
  Subtype.ext <| by
    show (APF.directSum B.1 C.1).restrictScalars K =
        APF.directSum (B.1.restrictScalars K) (C.1.restrictScalars K)
    simp only [APF.directSum, Submodule.restrictScalars_inf, comapEqRestrictScalars]
/-- 用外延性验证subSubmSystem_3恒等式。 -/
theorem submSystemEq_39 {J : Type} [Fintype J] (B : J → M.Sub ι) :
    subSubmSystem_3 K M (ι × J) (SMS.Sub.pi B) = SMS.Sub.pi fun j => subSubmSystem_3 K M ι (B j) :=
  Subtype.ext <| by
    show (⨅ j, (B j).1.comap (LinearMap.funLeft K' M.W fun i => (i, j))).restrictScalars K =
      ⨅ j, ((B j).1.restrictScalars K).comap (LinearMap.funLeft K M.W fun i => (i, j))
    simp only [Submodule.restrictScalars_iInf, comapEqRestrictScalars]
variable (K M) in
/-- 由M.rel构造relAux_12。 -/
abbrev relAux_12 {ι : Type} [Fintype ι] (A B : (submSystem_22 K M).Sub ι) : ℝ≥0∞ :=
  M.rel ((subSubmSystem_3 K M ι).symm A) ((subSubmSystem_3 K M ι).symm B)
variable (K M) in
/-- 化简后证明SMSMap2。 -/
theorem submSystemRel_5 : SMSMap2 (submSystem_22 K M) (relAux_12 K M) where
  relEqZero h := M.rel_eq_zero_of_le ((subSubmSystem_3 K M _).symm.monotone h)
  hRelE A B := by simp only [relAux_12, map_inf, M.rel_inf]
  rel_add h h' := M.rel_add ((subSubmSystem_3 K M _).symm.monotone h)
      ((subSubmSystem_3 K M _).symm.monotone h')
  rel_map t A B := by
    simp only [relAux_12, map_sup, algebraMapEq_236, comapSubmEq_76]
    exact M.rel_map _ _ _
variable (K M) in
/-- 化简后证明StrictMap2。 -/
theorem submSystemRel_3 : StrictMap2 (MSys.srMap (submSystem_22 K M) (relAux_12 K M)
    (submSystemRel_5 K M)) where
  strict h := (subSubmSystem_3 K M _).symm.le_iff_le.1 (M.strict h)
  complete :=
    ⟨fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.up (fun n => (subSubmSystem_3 K M _).symm (A n))
        ((subSubmSystem_3 K M _).symm.monotone.comp hA) h
      exact ⟨subSubmSystem_3 K M _ B, fun n => by simpa [relAux_12] using le n, by
          simpa [relAux_12] using lim⟩,
    fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.down (fun n => (subSubmSystem_3 K M _).symm (A n))
        ((subSubmSystem_3 K M _).symm.monotone.comp_antitone hA) h
      exact ⟨subSubmSystem_3 K M _ B, fun n => by simpa [relAux_12] using le n, by
          simpa [relAux_12] using lim⟩⟩
  fin := by simpa [relAux_12] using M.fin
variable (K M) in
/-- 由FMS.srMap构造submSystemRel_2。 -/
def submSystemRel_2 : FMS.{0} K :=
  FMS.srMap (MSys.srMap (submSystem_22 K M) (relAux_12 K M) (submSystemRel_5 K M))
      (submSystemRel_3 K M)
variable (K M) in
/-- 取subAux_143为subSubmSystem_3 K M ι。 -/
def subAux_143 (ι : Type) [Fintype ι] : M.Sub ι ≃o (submSystemRel_2 K M).Sub ι := subSubmSystem_3 K M ι
/-- 验证subAux_143恒等式。 -/
theorem algebraMapEq_288 (t : Matrix κ ι K) (B : M.Sub ι) :
    subAux_143 K M κ (B.map (t.map (algebraMap K K'))) = (subAux_143 K M ι B).map t :=
  algebraMapEq_220 t B
/-- 由comapSubmEq_68推出subAux_143恒等式。 -/
theorem comapSubmEq_56 (t : Matrix κ ι K) (B : M.Sub κ) :
    subAux_143 K M ι (B.comap (t.map (algebraMap K K'))) = (subAux_143 K M κ B).comap t :=
  comapSubmEq_68 t B
/-- 验证subAux_143恒等式。 -/
theorem algebraMapEq_223 (t : Matrix κ ι K) (A : (submSystemRel_2 K M).Sub ι) :
    (subAux_143 K M κ).symm (A.map t) =
        ((subAux_143 K M ι).symm A).map (t.map (algebraMap K K')) :=
  algebraMapEq_236 t A
/-- 由comapSubmEq_76推出subAux_143恒等式。 -/
theorem comapSubmEq_77 (t : Matrix κ ι K) (A : (submSystemRel_2 K M).Sub κ) :
    (subAux_143 K M ι).symm (A.comap t) =
        ((subAux_143 K M κ).symm A).comap (t.map (algebraMap K K')) :=
  comapSubmEq_76 t A
/-- 验证subAux_143恒等式。 -/
theorem directSumSubmsEq_15 (B : M.Sub ι) (C : M.Sub κ) :
    subAux_143 K M (ι ⊕ κ) (B.directSum C) = (subAux_143 K M ι B).directSum (subAux_143 K M κ C) :=
  directSumSubmsEq_13 B C
/-- 由submSystemEq_39推出subAux_143恒等式。 -/
theorem submSystemEq_49 {J : Type} [Fintype J] (B : J → M.Sub ι) :
    subAux_143 K M (ι × J) (SMS.Sub.pi B) = SMS.Sub.pi fun j => subAux_143 K M ι (B j) :=
  submSystemEq_39 B
/-- 改写后证明秩恒等式。 -/
theorem relToReal_3 (A : (submSystemRel_2 K M).Sub ι) :
    FMS.rank (M := submSystemRel_2 K M) A = FMS.rank ((subAux_143 K M ι).symm A) := by
  show (M.rel ((subSubmSystem_3 K M ι).symm A) ((subSubmSystem_3 K M ι).symm ⊥)).toReal = _
  rw [map_bot]
  rfl
/-- 改写后证明秩恒等式。 -/
theorem orderIsoSymmApplyApply (B : M.Sub ι) : FMS.rank (M := submSystemRel_2 K M) (subAux_143 K M ι B) =
    FMS.rank B := by
  rw [relToReal_3, OrderIso.symm_apply_apply]
/-- 改写后证明上确界恒等式。 -/
theorem submSystemEq_46 {ρ : Type} [Fintype ρ] (v : Matrix ρ κ K) (U : κ → M.Sub Unit) :
    (⨆ i, SMS.Sub.colImage (fun r => v r i) (subAux_143 K M Unit (U i)) : (submSystemRel_2 K M).Sub ρ) =
      subAux_143 K M ρ (⨆ i, SMS.Sub.colImage (fun r => v.map (algebraMap K K') r i) (U i)) := by
  rw [FMS.sms2 (M := submSystemRel_2 K M) v fun i => subAux_143 K M Unit (U i),
    FMS.sms2 (M := M) (v.map (algebraMap K K')) U, ← submSystemEq_49, ← algebraMapEq_288]
  rfl
/-- 由app构造appToFun_2。 -/
def appToFun_2 {G : Type} [Group G] (a : FMS.AppD G M) : FMS.AppD G (submSystemRel_2 K M) where
  hom g :=
    { app ι _ :=
        { toFun A := subAux_143 K M ι ((a.hom g).app ι ((subAux_143 K M ι).symm A))
          map_sup' A B := by simp only [map_sup]
          map_inf' A B := by simp only [map_inf]
          map_top' := by simp only [map_top]
          map_bot' := by simp only [map_bot] }
      app_map t A := by
        show subAux_143 K M _ ((a.hom g).app _ ((subAux_143 K M _).symm (A.map t))) =
          (subAux_143 K M _ ((a.hom g).app _ ((subAux_143 K M _).symm A))).map t
        rw [algebraMapEq_223, (a.hom g).app_map, algebraMapEq_288]
      app_comap t A := by
        show subAux_143 K M _ ((a.hom g).app _ ((subAux_143 K M _).symm (A.comap t))) =
          (subAux_143 K M _ ((a.hom g).app _ ((subAux_143 K M _).symm A))).comap t
        rw [comapSubmEq_77, (a.hom g).app_comap, comapSubmEq_56] }
  one ι _ A := by
    show subAux_143 K M ι ((a.hom 1).app ι ((subAux_143 K M ι).symm A)) = A
    rw [a.one, OrderIso.apply_symm_apply]
  mul g h ι _ A := by
    show subAux_143 K M ι ((a.hom (g * h)).app ι ((subAux_143 K M ι).symm A)) =
      subAux_143 K M ι ((a.hom g).app ι ((subAux_143 K M ι).symm
        (subAux_143 K M ι ((a.hom h).app ι ((subAux_143 K M ι).symm A)))))
    rw [a.mul, OrderIso.symm_apply_apply]
  logAbs g ι _ A := by
    show FMS.rank (M := submSystemRel_2 K M)
        (subAux_143 K M ι ((a.hom g).app ι ((subAux_143 K M ι).symm A))) = _
    rw [orderIsoSymmApplyApply, a.logAbs, relToReal_3]
end Restrict
section Reduction
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] {A : GsGeo ℚ} {T : CSys}
  {b : ClPure A.M T}
/-- 改写后证明r.res.SubTopPair。 -/
theorem resMonotone (r : NumRk A b K') :
    r.res.SubTopPair (submSystemRel_2 K r.res.M)
        ⟨subAux_143 K r.res.M Unit, (subAux_143 K r.res.M Unit).monotone⟩
      (appToFun_2 (⟨r.res.act, r.res.rank_act⟩ : FMS.AppD (renamingGroup MAI) r.res.M)) where
  logAbs := orderIsoSymmApplyApply
  top := (subAux_143 K r.res.M Unit).map_top
  act g S := by
    show subAux_143 K _ Unit ((r.res.act.hom g).app Unit
        ((subAux_143 K _ Unit).symm (subAux_143 K _ Unit S))) = _
    rw [OrderIso.symm_apply_apply]
    rfl
  pair _ _ _ _ a a' := by
    show FMS.rank (subAux_143 K _ Unit _ ⊓ subAux_143 K _ Unit _) = FMS.rank _
    rw [← map_inf, orderIsoSymmApplyApply]
  power c _ _ _ _ v x a hx := by
    show FMS.rank (M := submSystemRel_2 K r.res.M)
        (⨆ i, SMS.Sub.colImage (fun k => v k i) (subAux_143 K _ Unit _)) =
      FMS.rank (M := submSystemRel_2 K r.res.M)
          (⨆ i, SMS.Sub.colImage (fun k => v k i) (subAux_143 K _ Unit _))
    rw [submSystemEq_46, submSystemEq_46, orderIsoSymmApplyApply, orderIsoSymmApplyApply]
    exact r.res.power c (v.map (algebraMap K K')) x a hx
/-- 逐点定义resResMonotone。 -/
def resResMonotone (r : NumRk A b K') : NumRk A b K where
  res := (resMonotone K r).cardE
  red {ι} _ := ⟨fun S => subAux_143 K r.res.M ι (r.red S), fun _ _ h =>
      (subAux_143 K r.res.M ι).monotone (r.red.monotone h)⟩
  finrankBoundPolynomialIdentity S := (orderIsoSymmApplyApply _).trans (r.finrankBoundPolynomialIdentity S)
  polynomialIdentityMemResidueField x a hx := congrArg (subAux_143 K r.res.M Unit) (r.polynomialIdentityMemResidueField x a hx)
  polynomialIdentityEqFinrankBound g ι _ S := by
    show subAux_143 K _ ι (r.red _) = subAux_143 K _ ι ((r.res.act.hom g).app ι
      ((subAux_143 K _ ι).symm (subAux_143 K _ ι (r.red S))))
    rw [OrderIso.symm_apply_apply, r.polynomialIdentityEqFinrankBound]
  poly3 S S' := by
    show subAux_143 K _ _ (r.red (S.directSum S')) =
        (subAux_143 K _ _ (r.red S)).directSum (subAux_143 K _ _ (r.red S'))
    rw [r.poly3, directSumSubmsEq_15]
  polyIdBd t S := by
    obtain ⟨le, rel⟩ := r.polyIdBd t S
    have e : (subAux_143 K r.res.M _ (r.red S)).map (matZ K t) =
        subAux_143 K r.res.M _ ((r.red S).map (matZ K' t)) := by
      rw [← algebraMapEq_288, algebraMapEq_161]
    refine ⟨?_, ?_⟩
    · show (subAux_143 K r.res.M _ (r.red S)).map (matZ K t) ≤
          subAux_143 K r.res.M _ (r.red _)
      rw [e]
      exact (subAux_143 K r.res.M _).monotone le
    · show (submSystemRel_2 K r.res.M).rel (subAux_143 K r.res.M _ (r.red _))
        ((subAux_143 K r.res.M _ (r.red S)).map (matZ K t)) ≤ _
      rw [e]
      show r.res.M.rel ((subAux_143 K r.res.M _).symm (subAux_143 K r.res.M _ _))
        ((subAux_143 K r.res.M _).symm (subAux_143 K r.res.M _ _)) ≤ _
      rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
      exact rel
end Reduction
/-- 由A.res构造resRed_3。 -/
def resRed_3 (A : AGG) (P : Nat.Primes) : NumRk A.toGsGeo (A.grpPrimes2 P) (AlgClosZMod P) where
  res := A.res P
  red := A.red P
  finrankBoundPolynomialIdentity := A.rank_red P
  polynomialIdentityMemResidueField := A.red_step_F P
  polynomialIdentityEqFinrankBound := A.red_act P
  poly3 := A.red_directSum P
  polyIdBd := A.map_red_le_and_rel_le P
end Arithmetic.AllDegreesForm
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF
/-- 用外延性验证leftMulMatrix恒等式。 -/
theorem leftMulMatrixEq_3 {K F n : Type} [Field K] [Field F] [Algebra K F] [Fintype n]
    [DecidableEq n]
    (b : Module.Basis n K F) (φ : F ≃ₐ[K] F) (x : F) :
    Algebra.leftMulMatrix (b.map φ.toLinearEquiv) (φ x) = Algebra.leftMulMatrix b x := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, ← map_mul]
variable {K K' : Type} [Field K] [Field K'] [Algebra K K']
/-- 组合各分量定义baseChangeHomCore。 -/
def baseChangeHomCore {M : FMS.{0} K} {N : FMS.{0} K'} (B : FMS.BaseChange M N) (ι : Type)
    [Fintype ι] :
    M.Sub ι →o N.Sub ι :=
  ⟨B.app ι, OrderHomClass.mono _⟩
/-- 化简后证明N.rel恒等式。 -/
theorem relEq_63 {M : FMS.{0} K} {N : FMS.{0} K'} (B : FMS.BaseChange M N) {ι : Type}
    [Fintype ι]
    (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [FMS.relEqReal2, RLat.rel, FMS.subCardEq, ← InfHomClass.map_inf, B.hSubGt]
variable [Algebra.IsAlgebraic K K']
/-- 由B.hSubGt推出A.SubTopPair。 -/
theorem val51 (A : GsGeo K) {N : FMS.{0} K'} (B : FMS.BaseChange A.M N)
    {b : FMS.AppD (renamingGroup MAI) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.SubTopPair N (baseChangeHomCore B Unit) b where
  logAbs := B.hSubGt Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.hSubGt Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (PathP.listSum (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id
/-- 用外延性验证基数恒等式。 -/
theorem appCard [Fintype K] {M : FMS.{0} K} {N : FMS.{0} K'}
    (B : FMS.BaseChange M N)
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : M.Sub ι) :
    FMS.rank (M := N) ((B.app ι S).map (t.map fun x => x ^ Fintype.card K)) =
        FMS.rank (M := N) ((B.app ι S).map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := BasisProd.algEqZero2 t (⊥ : IntermediateField K K')
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K F
  let b := Module.finBasis K F
  have hs : (s.map F.val).map (fun x => x ^ Fintype.card K) = (s.map φ).map F.val := by
    ext k i
    simp [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [hs]
  refine mul_left_cancel₀ (BasisProd.cardPos b).ne' ?_
  rw [B.reg F (b.map φ.toLinearEquiv) (s.map φ) S, B.reg F b s S]
  congr 2
  ext k i
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [leftMulMatrixEq_3]
/-- 改写后证明所需的r'存在。 -/
theorem existsMatrixSub_2 [Fintype K] {A : GsGeo ℚ} {T : CSys} {b : ClPure A.M T}
    (r : NumRk A b K) :
    ∃ r' : NumRk A b K', ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K')
        (S : A.M.Sub ι),
      FMS.rank (M := r'.res.M) ((r'.red S).map (t.map fun x => x ^ Fintype.card K)) =
        FMS.rank (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.exBaseChange (K' := K')
  obtain ⟨a, ha⟩ := B.subEqApp ⟨r.res.act, r.res.rank_act⟩
  refine ⟨{ res := (val51 r.res B fun g => ha g Unit).cardE
            red := (baseChangeHomCore B _).comp r.red
            finrankBoundPolynomialIdentity := fun S => (B.hSubGt _ _).trans (r.finrankBoundPolynomialIdentity S)
            polynomialIdentityMemResidueField := fun x c hx => congrArg (B.app Unit) (r.polynomialIdentityMemResidueField x c hx)
            polynomialIdentityEqFinrankBound := fun g ι _ S => (congrArg (B.app ι) (r.polynomialIdentityEqFinrankBound g ι S)).trans (ha g ι _).symm
            poly3 := fun S S' => (congrArg (B.app _) (r.poly3 S S')).trans (B.app9 _ _)
            polyIdBd := fun t S => ?_ }, fun t S => appCard B t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.polyIdBd t S
  have e := B.kroneckerMapApplyOneApplyEq (matZ K t) (r.red S)
  rw [algebraMapEq_161] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((relEq_63 B _ _).trans_le rel)⟩
end Arithmetic.AllDegreesForm
end
end
end

import Conjectures.Goldbach.AlreadSlopeTwo.SuccessiveDistances
import Conjectures.Goldbach.AlreadSlopeTwo.DistributionLimits2
import Conjectures.Goldbach.AlreadSlopeTwo.ScaleBounds3
import Conjectures.Goldbach.AlreadSlopeTwo.IdealNorms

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

/-! 沿指定滤子选取尺度，使估计中所需的不等式最终同时成立。 沿超滤子缩放高斯几何，在极限中比较距离、表示和坐标条件。 在各个素数处比较有理点的约化，控制多轮提升的误差。 -/

section -- P.M72616
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
/-- 证明 IsRatVal d 𝒮 x z ε' D'。 -/ theorem ar23 {s : Sc} {𝒮 : FamA A n C₀ s} {x} {z ε ε' D D' : ℝ} (h : IsRatVal d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : IsRatVal d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 在给定条件下推出 IsRatVal d 𝒮 x z ε D。 -/ theorem inj2 : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) x (y : A.M.F) (L : MSS → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (entF (𝒮 p).W)) → s.logSubIff n C₀ ≤ z → MesUnif s.J z L → IsRat d y (s.t + 1) D →
    RedFun 𝒮 ς e y x L → ς ≤ ε → e + s.tiA 1 ≤ ε → IsRatVal d 𝒮 x z ε D := by
  filter_upwards [arSubIff8 (A := A) (n := n) h₀ 1, MesUnif.mulEqCard n (C₀ := C₀) (by omega)]
    with s opTgt mulEqCard 𝒮 x y L z ς e ε D hx hz hL hy hl renaming10 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g, (opTgt 𝒮 ς e _ x _ L' hx (mulEqCard z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.detLog g)).mono renaming10 he⟩
/-- 构造满足乘方条件的 C'。 -/ theorem lamBd28 (C₁ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : MSS → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.logSubIff n C₀ ≤ z → MesUnif s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 → (EvalGtNcard ς fun p => dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (u p)) ≤ e) →
    (∀ p E, FilterPrimesPrimes s E L → dist (stabProj L (u p)) ((𝒮 p).T.ValMvPH j α E) ≤ s.tiA 1) → ς + s.tiA 1 ≤ ε → e + 4 * s.tiA 1 ≤ ε → ε ≤ 1 / 2 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) z ε (D + s.lam ^ C') := by
  obtain ⟨C', hproj⟩ := bLeIsRat (n := n) hA h₀ (C₁ + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hproj, arSubIff3 (n := n) hA h₀ 1, inj2 (n := n) hA h₀, MesUnif.mulEqCard n (C₀ := C₀) (by omega),
    antitoneBd, arSubIff2, powBdA19 n 0 1, cLeLam 1]
    with s hproj hSupE htrAux mulEqCard ⟨_, erA, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL logHeightLeNum hD opTgt hu renaming10 he hε
  have tiA : s.tiA (C₁ + 1) ≤ s.tiA 1 := anti (by omega)
  have hw₀ : 0 ≤ winMass s.srMem := by linarith [hw.hLe_7, hw.pos]
  obtain ⟨w', hRatCard, -, hred⟩ := hproj 𝒮 L w _ D u hL.detLog logHeightLeNum (pow_le_pow_right₀ hl (by omega)) hD
  have lift : RedFun 𝒮 (ς + s.tiA 1) (e + 2 * s.tiA 1) w' (fun p => (𝒮 p).T.ValMvPH j α) L := (opTgt.depGt hred).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).dist8] at h₃
      linarith [dist_triangle (A.reduceFil p.1 w') ((𝒮 p).evalEqZero2 (stabProj L (u p))) ((𝒮 p).evalEqZero2 ((𝒮 p).T.ValMvPH j α E))]
  have unit : √(n * winMass s.srMem) ≤ 1 := by
    have h₁ : s.erA 1 ≤ 1 := by simpa [Sc.erA] using erA (Nat.zero_le 1)
    have h₂ : n * winMass s.srMem ≤ n * s.erA 2 := by gcongr; exact hw.expBd2
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := hSupE 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.toNNRealEqPow j hj α hα E hE).1,
    (mulBd12 _ hj hα hw₀ hE).trans unit, ((icc5 _ hj hα).isCentered E hE).eNNRealLeBall⟩) (mulEqCard z L hz hL) (by linarith)
    (by linarith [pos 1]) hRatCard lift
  exact htrAux 𝒮 _ y L z _ _ ε _ (fun p => ⟨(icc5 _ hj hα).eqv, loLe _ hj hα⟩) hz hL hy hlift renaming10 (by linarith)
/-- 构造满足对数条件的 C'。 -/ theorem adjoinEq_2 (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j k : ℕ), j < n → 5 ≤ k →
    k ≤ 2 * s.t ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) (z / 2 + s.logSubIff n C₀) ε₁ D₁ → IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expSubIff z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(winMass s.srMem) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j (α - 1 / k)) z (ε₁ + ε₂ + 2 * s.srMem * √(winMass s.srMem) / k + s.erA (κ + 5))
      (D₁ + D₂ + s.val5 * Real.log (expSubIff z) + s.lam ^ C') := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, .of_forall fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨c₁, hSLeUniv⟩ := polynomialEqIdeal (n := n) hA h₀ C₁ κ
  obtain ⟨c₂, hrem⟩ := lamBd28 (n := n) hA h₀ 4
  refine ⟨c₁ + c₂ + 1, ?_⟩
  filter_upwards [hSLeUniv, hrem, addNeLog n (C₀ := C₀) (by omega), smBd5 n h₀ 1, MesUnif.mulEqCard n (C₀ := C₀) (by omega),
    mulLePow2 n (C₀ := C₀) (by omega), mulLeLam_3 hn κ, arithmeticSubIff_5, arSubIff2, lamNonneg, mulBd7 16 (κ + 5), antitoneBd,
    evalE9 2 κ, lamBd 2 c₁, lamBd (2 * C₁) 1, lamBd2, evalEqDep 8, valPos13 h₀]
    with s hSLeUniv hrem hVarsSubsetUniv hloc mulEqCard ⟨hΔ, _⟩ ⟨sqrtLeAdd, _⟩ ⟨_, hMulMemAdjoin⟩ hw ⟨_, slope⟩ hti ⟨_, erA, pos, _⟩ hκ hc₁ hC₁
      ⟨_, htlAux, hLamEqDivEqMulInv⟩ ht hnPAux 𝒮 j k hj hk zeroLeCardDistinct α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' h₁ h₂ hε hPowBd73 hPowBd75
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hJA : 8 ≤ s.J := ht.trans (htlAux.trans hLamEqDivEqMulInv)
  obtain ⟨hQ, -, diffExp⟩ := oneLeLog (show 0 ≤ z by linarith)
  have hk₀ : (0 : ℝ) ≤ 1 / k := by positivity
  have hk₁ : (1 : ℝ) / k ≤ 1 / 5 := by gcongr
  have m₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m₂ : (1 : ℝ) / k ∈ Set.Icc (0 : ℝ) 1 := ⟨hk₀, by linarith⟩
  have nonnegStarEq := sm83 (J := s.J) (z := z / 2 + s.logSubIff n C₀) (by linarith) (by linarith) 0
  have sY := sm83 (J := s.J) (z := z - Real.log (expSubIff z)) (by linarith) (by linarith) 1
  obtain ⟨linearMapFstAdd, hg, hEImpl⟩ := hVarsSubsetUniv z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  choose g hg using fun v : Fin k => hg (exMvIdeal k v) (by
    simpa [exMvIdeal] using (Nat.cast_le.2 v.2.le).trans (zeroLeCardDistinct.trans hκ))
  choose E' hEImpl using hEImpl
  choose E₁ E₂ valE2 opTgt hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.ValMvPH j (α - 1 / k)) ((𝒮 p).T.ValMvPH j (1 / k)) _ _
    (expSubIff z) (E' p) (icc5 _ hj m₁) (icc5 _ hj m₂) (loLe _ hj m₁) (loLe _ hj m₂) nonnegStarEq.detLog sY.detLog
    (mulEqCard z _ (by linarith) linearMapFstAdd) (hEImpl p).1 (hEImpl p).2.1 (hEImpl p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ nonnegStarEq
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  obtain ⟨w, logHeightLeNum, hred⟩ := hSLeUniv 𝒮 j k (expSubIff z) α ε₁ ε₂ D₁ D₂ ⟨_, _, nonnegStarEq.detLog, sY.detLog, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    valE2, fun p v => loc15 (by linarith) (valE2 p) (opTgt p) (hg v)⟩ hj hk zeroLeCardDistinct hQ (by linarith) hα hα' hε hPowBd73 hPowBd75
  have hw₁ : 0 ≤ 2 * s.srMem * √(winMass s.srMem) / k := by have := hw.pos; positivity
  refine ar23 (hrem 𝒮 j _ z _ _ _ _ _ w _ hj m₁ (by linarith) linearMapFstAdd logHeightLeNum ?_ hred hu (by linarith [pos 1])
    (by linarith) ?_) le_rfl (by linarith [powBd35 (show 2 ≤ s.lam by linarith) c₁ c₂])
  · have h₃ : s.val5 * Real.log (expSubIff z) ≤ s.lam * (C₁ * s.J) := mul_le_mul slope (by linarith) (Real.log_natCast_nonneg _) (by linarith)
    have h₄ : 2 * C₁ * s.lam ^ 1 * s.J ≤ s.J * s.J := by gcongr
    nlinarith
  · have inv : s.t⁻¹ ≤ 8⁻¹ := by gcongr
    have h₃ : s.erA (κ + 5) ≤ s.t⁻¹ := by simpa [Sc.erA] using erA (show 1 ≤ κ + 5 by omega)
    have h₄ := le_mul_of_one_le_left (add_nonneg (powNonneg l₁ hnPAux) (powNonneg l₂ hnPAux))
      (show (1 : ℝ) ≤ k by linarith)
    have h₅ : 2 * s.srMem * √(winMass s.srMem) / k ≤ 2 * (1 / 4) * 8⁻¹ / 1 := by
      gcongr
      exacts [hw.small.le, hMulMemAdjoin.trans inv, by linarith]
    linarith
end APF.ResGeo.TranscendentalEval
end
end

section -- P.M34694
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
/-- 利用单调性证明 C₁ * s.J ≤ (5 / 3) ^ ⌊5 * s.t⌋₊。 -/ theorem mulLePow_17 (C₁ : ℝ) : ∀ᶠ s : Sc in subIff2, C₁ * s.J ≤ (5 / 3) ^ ⌊5 * s.t⌋₊ := by
  filter_upwards [cBd C₁, cBd 1, evalEqDep 1] with s hC hJA ht
  have hN : 4 * s.t ≤ ⌊5 * s.t⌋₊ := by linarith [Nat.lt_floor_add_one (5 * s.t)]
  have mulReal : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  calc C₁ * s.J ≤ s.J * s.J := by gcongr
    _ = Real.exp (s.t + s.t) := by rw [Real.exp_add, Sc.t, Real.exp_log (by linarith)]
    _ ≤ Real.exp (⌊5 * s.t⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ _ := by rw [Real.exp_nat_mul]; gcongr
/-- 逐步推得 5 ≤ ⌈s.t ^ κ⌉₊ 等条件。 -/ theorem powBoundAux_99 {κ : ℕ} (hκ : 1 ≤ κ) : ∀ᶠ s : Sc in subIff2, 5 ≤ ⌈s.t ^ κ⌉₊ ∧ s.t ^ κ ≤ ⌈s.t ^ κ⌉₊ ∧
    (⌈s.t ^ κ⌉₊ : ℝ) ≤ 2 * s.t ^ κ := by
  filter_upwards [evalEqDep 5] with s ht
  have h : 5 ≤ s.t ^ κ := ht.trans (le_self_pow₀ (by linarith) (by omega))
  exact ⟨by exact_mod_cast h.trans (Nat.le_ceil _), Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.t ^ κ by linarith)]⟩
/-- 用平方根定义 oneA。 -/ def oneA (s : Sc) (κ : ℕ) (k r : ℝ) : ℝ :=
  s.erA (κ + 5) + r * (s.erA (κ + 6) + 2 * s.srMem * √(winMass s.srMem) / k + s.erA (κ + 5))
/-- 给出 k * (oneA s κ k r + s.erA (κ + 6)) 的上界。 -/ theorem addLeMul {n : ℕ} (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ k r : ℝ, 0 < k → k ≤ 2 * s.t ^ κ →
    r ≤ 5 * s.t → k * (oneA s κ k r + s.erA (κ + 6)) ≤ √(winMass s.srMem) / (16 * √n * √s.t) := by
  filter_upwards [arithmeticSubIff_5, evalEqDep ((928 * √n) ^ 2), evalEqDep 1, antitoneBd]
    with s ⟨hw, _⟩ hn' ht ⟨pos, anti, _⟩ k r hk zeroLeCardDistinct hr
  have ht₀ : 0 < s.t := by linarith
  have hn₀ : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hu : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have h₅ : k * s.erA (κ + 5) ≤ 2 * s.t⁻¹ ^ 5 :=
    calc k * s.erA (κ + 5) ≤ 2 * s.t ^ κ * s.erA (κ + 5) := by gcongr; exact (pos _).le
      _ = 2 * (s.t * s.t⁻¹) ^ κ * s.t⁻¹ ^ 5 := by rw [Sc.erA];      ring
      _ = 2 * s.t⁻¹ ^ 5 := by rw [mul_inv_cancel₀ ht₀.ne', one_pow,     mul_one]
  have h₆ : k * s.erA (κ + 6) ≤ 2 * s.t⁻¹ ^ 5 := le_trans (by gcongr; exact anti (by omega)) h₅
  have h₀ : 0 ≤ k * s.erA (κ + 6) + 2 * s.t⁻¹ ^ 2 * √(winMass s.srMem) + k * s.erA (κ + 5) := by
    have := pos (κ + 5)
    have := pos (κ + 6)
    positivity
  have hp : s.t⁻¹ ^ 4 ≤ s.t⁻¹ * (2 * √(winMass s.srMem)) :=
    calc s.t⁻¹ ^ 4 ≤ s.t⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
      _ ≤ _ := by rw [sq]; gcongr; linarith
  have hp' : s.t⁻¹ ^ 5 ≤ s.t⁻¹ ^ 4 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc k * (oneA s κ k r + s.erA (κ + 6)) = k * s.erA (κ + 5) + k * s.erA (κ + 6) +
        r * (k * s.erA (κ + 6) + 2 * s.t⁻¹ ^ 2 * √(winMass s.srMem) + k * s.erA (κ + 5)) := by
        rw [oneA, show s.srMem = s.t⁻¹ ^ 2 from rfl]
        generalize s.t⁻¹ = u
        field_simp
        ring
    _ ≤ 2 * s.t⁻¹ ^ 5 + 2 * s.t⁻¹ ^ 5 + 5 * s.t * (2 * s.t⁻¹ ^ 5 + 2 * s.t⁻¹ ^ 2 * √(winMass s.srMem) + 2 * s.t⁻¹ ^ 5) := by
        gcongr
    _ = 4 * s.t⁻¹ ^ 5 + 20 * s.t⁻¹ ^ 4 + 10 * (s.t⁻¹ * √(winMass s.srMem)) := by field_simp; ring
    _ ≤ 58 * (s.t⁻¹ * √(winMass s.srMem)) := by linarith
    _ = √(winMass s.srMem) / (16 * √n * √s.t) * (928 * √n / √s.t) := by
        rw [div_mul_div_comm, mul_assoc _ √s.t, Real.mul_self_sqrt ht₀.le]
        field_simp
        ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le hn'))
/-- 清除分母后证明 r * (1 / k) ≤ 1 / 2 等条件。 -/ theorem rLeAdd (a : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ k r : ℝ, s.t ^ (a + 3) ≤ k → 0 ≤ r → r ≤ 5 * s.t →
    r * (1 / k) ≤ 1 / 2 ∧ oneA s (a + 3) k r + r * (1 / k) * √(winMass s.srMem) ≤ s.erA a := by
  filter_upwards [arithmeticSubIff_5, evalEqDep 4, antitoneBd, powBdA19 26 0 (a + 2)]
    with s ⟨_, hw⟩ ht ⟨pos, anti, _⟩ memComplSingletonIff_7 k r hk hr₀ hr
  have ht₀ : 0 < s.t := by linarith
  have hu : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hk' : 1 / k ≤ s.erA (a + 3) := by rw [Sc.erA, inv_pow, one_div]; gcongr
  have hk₀ : 0 ≤ 1 / k := one_div_nonneg.2 (le_trans (by positivity) hk)
  have hvAux := (pos (a + 3)).le
  constructor
  · calc r * (1 / k) ≤ 5 * s.t * s.erA 3 := by gcongr; exact hk'.trans (anti (by omega))
      _ = 5 / s.t ^ 2 := by rw [Sc.erA]; field_simp
      _ ≤ 5 / 4 ^ 2 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  · have next : ∀ b, a + 4 ≤ b → s.erA b ≤ s.t⁻¹ * s.erA (a + 3) := fun b hb => (anti hb).trans_eq (pow_succ' _ _)
    have hη : s.srMem ≤ 1 := pow_le_one₀ (show 0 ≤ s.t⁻¹ by positivity) hu
    have h₁ : 2 * s.srMem * √(winMass s.srMem) / k ≤ 2 * 1 * s.t⁻¹ * s.erA (a + 3) := by
      rw [div_eq_mul_one_div]
      gcongr
    rw [pow_zero, mul_one] at memComplSingletonIff_7
    calc oneA s (a + 3) k r + r * (1 / k) * √(winMass s.srMem) ≤ s.erA (a + 3) + 5 * s.t * (s.t⁻¹ * s.erA (a + 3) +
          2 * 1 * s.t⁻¹ * s.erA (a + 3) + s.t⁻¹ * s.erA (a + 3)) + 5 * s.t * s.erA (a + 3) * s.t⁻¹ := by
          have := mul_le_mul_of_nonneg_left (add_le_add_three (next (a + 3 + 6) (by omega)) h₁
            (next (a + 3 + 5) (by omega))) hr₀
          unfold oneA
          refine add_le_add (add_le_add (anti (by omega)) (this.trans ?_)) ?_ <;> gcongr
      _ = 26 * s.erA (a + 3) := by field_simp; ring
      _ ≤ s.erA a := memComplSingletonIff_7.trans (anti (by omega))
/-- 构造满足乘方条件的 M。 -/ theorem rLeLam (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (C₁ : ℝ) (c c' : ℕ) : ∃ M : ℕ, ∀ᶠ s : Sc in subIff2,
    s.lam ^ c + s.lam ^ c' + s.val5 * (n * (s.logSubIff n C₀ + 1)) ≤ s.lam ^ M ∧ ∀ j z r : ℝ, j ≤ n → 0 ≤ z → z ≤ C₁ * s.J → r ≤ 5 * s.t →
      (r + 1) * s.lam ^ M ≤ s.lam ^ (M + 1) ∧ s.val5 * j * z + (r + 1) * s.lam ^ M ≤ s.J ^ 2 / 2 := by
  refine ⟨c + c' + 1 + 2 + 1, ?_⟩
  filter_upwards [lamNonneg, mulLePow2 n (C₀ := C₀) (by omega), evalE9 (n * ((n + 4) * C₀ + 22)) 1, evalE9 6 1,
    lamBd (4 * n * C₁) 1, lamBd 1 (c + c' + 1 + 2 + 1 + 1), lamBd2, cBd 4]
    with s ⟨σ₀, σ⟩ ⟨weierstrassCurve_32, hΔ, _⟩ hn h6Aux hC hM ⟨ht, htlAux, _⟩ hJA
  have hl : 2 ≤ s.lam := ht.trans htlAux
  rw [pow_one] at hn h6Aux hC
  refine ⟨?_, fun j z r hj hz hzJ hr => ?_⟩
  · have h₁ : n * (s.logSubIff n C₀ + 1) ≤ s.lam := le_trans (by rw [mul_assoc]; gcongr; linarith) hn
    have h₂ : s.val5 * (n * (s.logSubIff n C₀ + 1)) ≤ s.lam * s.lam := mul_le_mul σ h₁ (mul_nonneg n.cast_nonneg (by linarith)) (by linarith)
    linarith [powBd35 hl c c', powBd35 hl (c + c' + 1) 2]
  · have h₁ : (r + 1) * s.lam ^ (c + c' + 1 + 2 + 1) ≤ s.lam ^ (c + c' + 1 + 2 + 1 + 1) := by
      rw [pow_succ' _ (c + c' + 1 + 2 + 1)]
      gcongr
      linarith
    have h₂ : s.val5 * j * z ≤ s.lam * n * (C₁ * s.J) := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj σ₀) hz).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right σ n.cast_nonneg) hzJ hz (mul_nonneg (by linarith) n.cast_nonneg))
    have h₃ : 4 * n * C₁ * s.lam * s.J ≤ s.J * s.J := by gcongr
    exact ⟨h₁, by nlinarith⟩
end APF.ResGeo.TranscendentalEval
end
end

section -- P.M57946
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
/-- 以 ⌈s.t ^ κ⌉₊ 定义此量。 -/ def Sc.kkA (s : Sc) (κ : ℕ) : ℕ := ⌈s.t ^ κ⌉₊
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 构造满足对数条件的 C'。 -/ theorem subringMembershipBound (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) (z / 2 + s.logSubIff n C₀) ε₁ D₁ → IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expSubIff z)) ε₂ D₂ →
    s.kkA κ * (ε₁ + ε₂) ≤ √(winMass s.srMem) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j (α - 1 / s.kkA κ)) z
      (ε₁ + ε₂ + 2 * s.srMem * √(winMass s.srMem) / s.kkA κ + s.erA (κ + 5))
      (D₁ + D₂ + s.val5 * Real.log (expSubIff z) + s.lam ^ C') := by
  obtain ⟨C', h⟩ := TranscendentalEval.adjoinEq_2 (n := n) hA h₀ C₁ κ
  refine ⟨C', ?_⟩
  filter_upwards [h, TranscendentalEval.powBoundAux_99 (κ := κ) (by omega)] with s h ⟨h₁, _, h₂⟩ 𝒮 j hj using h 𝒮 j (s.kkA κ) hj h₁ h₂
omit hA in
/-- 逐步推得乘方的比较关系。 -/ theorem zLeLam {j a c : ℕ} (hj : j ≤ n) (h : SubIffFamCond_3 d n C₀ j (a + 1) c) (hA : NumMap d C) : ∀ᶠ s : Sc in subIff2,
    ∀ (𝒮 : FamA A n C₀ s) (z : ℝ), s.logSubIff n C₀ ≤ z → z ≤ 30 * s.logSubIff n C₀ → IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) z (s.erA a) (s.lam ^ c) := by
  filter_upwards [h, TranscendentalEval.inj2 (n := n) hA h₀, MesUnif.mulEqCard n (C₀ := C₀) (by omega),
    mulLePow2 n (C₀ := C₀) (by omega), powBdA19 2 0 a, mulBd7 1 (a + 1), antitoneBd, evalEqDep 1, cBd 1]
    with s h htrAux mulEqCard ⟨hΔ, _, hbase⟩ torsionPoints_2 hti ⟨pos, _⟩ ht hJA 𝒮 z hz hz'
  have hL := sm83 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.algMap n C₀ := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := C₀) hJA])) (one_le_pow₀ hJA)) hbase
  have size : Real.exp z ≤ s.logLeRk2 n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.logSubIff n C₀) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.algMap n C₀ : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.logSubIff, Real.exp_log (by linarith)]
      _ ≤ (s.algMap n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (mulEqCard z _ hz hL) fun ω => (smLeExp (by linarith) 0 ω).trans size
  rw [pow_zero, mul_one] at torsionPoints_2
  exact htrAux 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.eqvReflMat j hj).eqv, (𝒮 p).T.diffHj j hj⟩) hz hL hy hl
    (by linarith [pos (a + 1)]) (by linarith)
/-- 选取 a 使 SubIffFam4 d n C₀ C₁ (j + 1) a' C'。 -/ theorem fgDefMapSpanGt (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ,
    SubIffFamCond_3 d n C₀ (j + 1) a c → SubIffFam4 d n C₀ C₁ j a c → SubIffFam4 d n C₀ C₁ (j + 1) a' C' := by
  refine ⟨a' + 3 + 6, fun c => ?_⟩
  obtain ⟨c', xRepAux_3⟩ := subringMembershipBound (n := n) hA h₀ C₁ (κ := a' + 3) (by omega)
  obtain ⟨M, hM⟩ := TranscendentalEval.rLeLam n h₀ C₁ c c'
  refine ⟨M + 1, fun hT0Aux hT => ?_⟩
  filter_upwards [xRepAux_3, hM, hT, zLeLam h₀ hj hT0Aux hA, TranscendentalEval.mulLePow_17 C₁, TranscendentalEval.powBoundAux_99 (κ := a' + 3) (by omega),
    TranscendentalEval.addLeMul (Nat.zero_lt_of_lt hj) (a' + 3), TranscendentalEval.rLeAdd a', TranscendentalEval.lamNonneg, TranscendentalEval.arSubIff2, antitoneBd,
    mulLePow2 n (C₀ := C₀) (by omega), lamBd2]
    with s xRepAux_3 ⟨hB, hM⟩ hT hbase primeCond_24 ⟨_, hk, hk'⟩ hstepA hend ⟨σ, _⟩ hw ⟨pos, _⟩ ⟨hΔ, _⟩ ⟨ht, htlAux, _⟩ 𝒮 z hz hzJ
  change 0 ≤ s.val5 at σ
  change s.t ^ (a' + 3) ≤ s.kkA (a' + 3) at hk
  change (s.kkA (a' + 3) : ℝ) ≤ _ at hk'
  set k : ℝ := (s.kkA (a' + 3) : ℝ)
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hN : ∀ r ≤ ⌊5 * s.t⌋₊, (r : ℝ) ≤ 5 * s.t := fun r hr =>
    (Nat.cast_le.2 hr).trans (Nat.floor_le (by linarith))
  have hpowA : ∀ m, 0 ≤ s.lam ^ m := fun m => pow_nonneg (by linarith) m
  have hn : 0 ≤ s.val5 * (n * (s.logSubIff n C₀ + 1)) := mul_nonneg σ (mul_nonneg n.cast_nonneg (by linarith))
  have unit : 0 ≤ s.erA (a' + 3 + 6) + 2 * s.srMem * √(winMass s.srMem) / k + s.erA (a' + 3 + 5) := by
    have := hw.pos
    have := pos (a' + 3 + 6)
    have := pos (a' + 3 + 5)
    positivity
  let P : ℕ → ℝ → ℝ → Prop := fun r α z => IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) z (TranscendentalEval.oneA s (a' + 3) k r)
    (s.val5 * (j + 1) * z + (r + 1) * s.lam ^ M)
  have base : ∀ r z, 10 * s.logSubIff n C₀ ≤ z → z ≤ 30 * s.logSubIff n C₀ → P r 1 z := fun r z h₁ h₂ => by
    simp only [P, TranscendentalEval.add35]
    refine TranscendentalEval.ar23 (hbase 𝒮 z (by linarith) h₂) (le_add_of_nonneg_right (by positivity)) ?_
    have : 0 ≤ s.val5 * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
    linarith [hpowA c', mul_nonneg r.cast_nonneg (hpowA M)]
  have step : ∀ r < ⌊5 * s.t⌋₊, ∀ α z, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 - r * (1 / k) ≤ α → α ≤ 1 →
      P r α (z / 2 + s.logSubIff n C₀) → P (r + 1) (α - 1 / k) z := fun r hr α z h₁ h₂ a₁ a₂ H => by
    have hr' := hN r hr.le
    obtain ⟨-, q₁, q₂⟩ := TranscendentalEval.oneLeLog (show 0 ≤ z by linarith)
    have q₀ : 0 ≤ Real.log (expSubIff z) := Real.log_natCast_nonneg _
    have mulReal := (hend k r hk r.cast_nonneg hr').1
    have hPowBd75 := (hM j (z - Real.log (expSubIff z)) 0 (by linarith) (by linarith) (by linarith) (by linarith)).2
    refine TranscendentalEval.ar23 (xRepAux_3 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) a₂ H
      (hT 𝒮 _ (by linarith) (by linarith)) (hstepA k r hk₀ hk' hr')
      (hM _ _ r hj' (by linarith) (by linarith) hr').2 (by linarith [hpowA c'])) (le_of_eq ?_) ?_
    · simp only [TranscendentalEval.oneA, Nat.cast_succ]
      ring
    · have := mul_le_mul_of_nonneg_left (TranscendentalEval.addBd51 (Δ := s.logSubIff n C₀) j.cast_nonneg hj'
        (by linarith) q₁ q₂) σ
      push_cast
      linarith
  obtain ⟨α, hα, hα', H⟩ := TranscendentalEval.mulBd20 (by linarith) (by positivity) base step _ le_rfl z hz hzJ
    (hzJ.trans (primeCond_24.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  intro L hL
  obtain ⟨y, hy, hl⟩ := H L hL
  obtain ⟨mulReal, fin⟩ := hend k _ hk (Nat.cast_nonneg _) (hN _ le_rfl)
  have hw₀ : 0 ≤ ⌊5 * s.t⌋₊ * (1 / k) * √(winMass s.srMem) := by positivity
  refine ⟨y, hy.mono le_rfl ?_, EvalGtNcard.mono hl (by linarith) fun p hp E hE => ?_⟩
  · push_cast
    linarith [(hM 0 z _ n.cast_nonneg (by linarith) hzJ (hN _ le_rfl)).1]
  · have e := TranscendentalEval.distEqMul (𝒮 p).T hj ⟨by linarith, hα'⟩ hE.1
    rw [← (𝒮 p).dist8] at e
    refine (dist_triangle _ _ _).trans ((add_le_add (hp E hE) e.le).trans (le_trans ?_ fin))
    gcongr
    linarith
/-- 逐步推得 SubIffFam4 d n C₀ C₁ 0 a 0。 -/ theorem ar30 (C₁ : ℝ) (a : ℕ) : SubIffFam4 d n C₀ C₁ 0 a 0 := by
  filter_upwards [antitoneBd, evalEqDep 0] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.aevalIff hA).mono (by linarith) (by simp), EvalGtNcard.filterH (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.valEqZero21 E hE.1, DenseD.valEqZero31]
  exact ((resE2 p.1 0).2.trans valEqZero8).trans_le (pos a).le
end APF.ResGeo
end
end

section -- P.M03156
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.TranscendentalEval
variable [Arithmetic.AbsCast.srA]
open RMA
/-- 利用单调性证明 C₁ * s.J ≤ (5 / 3) ^ ⌊5 * s.t⌋₊。 -/ theorem Arithmetic.AbsCast.mulLePow_17 (C₁ : ℝ)
    [Arithmetic.AbsCast.Bd (C₁ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, C₁ * s.J ≤ (5 / 3) ^ ⌊5 * s.t⌋₊ := by
  filter_upwards [Arithmetic.AbsCast.cBd C₁ (Arithmetic.AbsCast.xLeSr2 C₁), Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hC hJA ht
  have hN : 4 * s.t ≤ ⌊5 * s.t⌋₊ := by linarith [Nat.lt_floor_add_one (5 * s.t)]
  have mulReal : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  calc C₁ * s.J ≤ s.J * s.J := by gcongr
    _ = Real.exp (s.t + s.t) := by rw [Real.exp_add, Sc.t, Real.exp_log (by linarith)]
    _ ≤ Real.exp (⌊5 * s.t⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ _ := by rw [Real.exp_nat_mul]; gcongr
/-- 逐步推得 5 ≤ ⌈s.t ^ κ⌉₊ 等条件。 -/
theorem Arithmetic.AbsCast.powBoundAux_99 {κ : ℕ} (hκ : 1 ≤ κ) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, 5 ≤ ⌈s.t ^ κ⌉₊ ∧ s.t ^ κ ≤ ⌈s.t ^ κ⌉₊ ∧
    (⌈s.t ^ κ⌉₊ : ℝ) ≤ 2 * s.t ^ κ := by
  filter_upwards [Arithmetic.AbsCast.evalEqDep 5 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s ht
  have h : 5 ≤ s.t ^ κ := ht.trans (le_self_pow₀ (by linarith) (by omega))
  exact ⟨by exact_mod_cast h.trans (Nat.le_ceil _), Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.t ^ κ by linarith)]⟩
/-- 给出 k * (oneA s κ k r + s.erA (κ + 6)) 的上界。 -/ theorem Arithmetic.AbsCast.addLeMul {n : ℕ} (hn : 0 < n) (κ : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ k r : ℝ, 0 < k → k ≤ 2 * s.t ^ κ →
    r ≤ 5 * s.t → k * (oneA s κ k r + s.erA (κ + 6)) ≤ √(winMass s.srMem) / (16 * √n * √s.t) := by
  filter_upwards [Arithmetic.AbsCast.arithmeticSubIff_5, Arithmetic.AbsCast.evalEqDep ((928 * √n) ^ 2) (Arithmetic.AbsCast.powLeSubring n),
    Arithmetic.AbsCast.evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.antitoneBd]
    with s ⟨hw, _⟩ hn' ht ⟨pos, anti, _⟩ k r hk zeroLeCardDistinct hr
  have ht₀ : 0 < s.t := by linarith
  have hn₀ : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hu : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have h₅ : k * s.erA (κ + 5) ≤ 2 * s.t⁻¹ ^ 5 :=
    calc k * s.erA (κ + 5) ≤ 2 * s.t ^ κ * s.erA (κ + 5) := by gcongr; exact (pos _).le
      _ = 2 * (s.t * s.t⁻¹) ^ κ * s.t⁻¹ ^ 5 := by rw [Sc.erA];      ring
      _ = 2 * s.t⁻¹ ^ 5 := by rw [mul_inv_cancel₀ ht₀.ne', one_pow,     mul_one]
  have h₆ : k * s.erA (κ + 6) ≤ 2 * s.t⁻¹ ^ 5 := le_trans (by gcongr; exact anti (by omega)) h₅
  have h₀ : 0 ≤ k * s.erA (κ + 6) + 2 * s.t⁻¹ ^ 2 * √(winMass s.srMem) + k * s.erA (κ + 5) := by
    have := pos (κ + 5)
    have := pos (κ + 6)
    positivity
  have hp : s.t⁻¹ ^ 4 ≤ s.t⁻¹ * (2 * √(winMass s.srMem)) :=
    calc s.t⁻¹ ^ 4 ≤ s.t⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
      _ ≤ _ := by rw [sq]; gcongr; linarith
  have hp' : s.t⁻¹ ^ 5 ≤ s.t⁻¹ ^ 4 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc k * (oneA s κ k r + s.erA (κ + 6)) = k * s.erA (κ + 5) + k * s.erA (κ + 6) +
        r * (k * s.erA (κ + 6) + 2 * s.t⁻¹ ^ 2 * √(winMass s.srMem) + k * s.erA (κ + 5)) := by
        rw [oneA, show s.srMem = s.t⁻¹ ^ 2 from rfl]
        generalize s.t⁻¹ = u
        field_simp
        ring
    _ ≤ 2 * s.t⁻¹ ^ 5 + 2 * s.t⁻¹ ^ 5 + 5 * s.t * (2 * s.t⁻¹ ^ 5 + 2 * s.t⁻¹ ^ 2 * √(winMass s.srMem) + 2 * s.t⁻¹ ^ 5) := by
        gcongr
    _ = 4 * s.t⁻¹ ^ 5 + 20 * s.t⁻¹ ^ 4 + 10 * (s.t⁻¹ * √(winMass s.srMem)) := by field_simp; ring
    _ ≤ 58 * (s.t⁻¹ * √(winMass s.srMem)) := by linarith
    _ = √(winMass s.srMem) / (16 * √n * √s.t) * (928 * √n / √s.t) := by
        rw [div_mul_div_comm, mul_assoc _ √s.t, Real.mul_self_sqrt ht₀.le]
        field_simp
        ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le hn'))
/-- 清除分母后证明 r * (1 / k) ≤ 1 / 2 等条件。 -/
theorem Arithmetic.AbsCast.rLeAdd (a : ℕ) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ k r : ℝ, s.t ^ (a + 3) ≤ k → 0 ≤ r → r ≤ 5 * s.t →
    r * (1 / k) ≤ 1 / 2 ∧ oneA s (a + 3) k r + r * (1 / k) * √(winMass s.srMem) ≤ s.erA a := by
  filter_upwards [Arithmetic.AbsCast.arithmeticSubIff_5, Arithmetic.AbsCast.evalEqDep 4 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.antitoneBd,
    Arithmetic.AbsCast.powBdA19 26 0 (a + 2) (Arithmetic.AbsCast.xLeSr (by norm_num))]
    with s ⟨_, hw⟩ ht ⟨pos, anti, _⟩ memComplSingletonIff_7 k r hk hr₀ hr
  have ht₀ : 0 < s.t := by linarith
  have hu : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hk' : 1 / k ≤ s.erA (a + 3) := by rw [Sc.erA, inv_pow, one_div]; gcongr
  have hk₀ : 0 ≤ 1 / k := one_div_nonneg.2 (le_trans (by positivity) hk)
  have hvAux := (pos (a + 3)).le
  constructor
  · calc r * (1 / k) ≤ 5 * s.t * s.erA 3 := by gcongr; exact hk'.trans (anti (by omega))
      _ = 5 / s.t ^ 2 := by rw [Sc.erA]; field_simp
      _ ≤ 5 / 4 ^ 2 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  · have next : ∀ b, a + 4 ≤ b → s.erA b ≤ s.t⁻¹ * s.erA (a + 3) := fun b hb => (anti hb).trans_eq (pow_succ' _ _)
    have hη : s.srMem ≤ 1 := pow_le_one₀ (show 0 ≤ s.t⁻¹ by positivity) hu
    have h₁ : 2 * s.srMem * √(winMass s.srMem) / k ≤ 2 * 1 * s.t⁻¹ * s.erA (a + 3) := by
      rw [div_eq_mul_one_div]
      gcongr
    rw [pow_zero, mul_one] at memComplSingletonIff_7
    calc oneA s (a + 3) k r + r * (1 / k) * √(winMass s.srMem) ≤ s.erA (a + 3) + 5 * s.t * (s.t⁻¹ * s.erA (a + 3) +
          2 * 1 * s.t⁻¹ * s.erA (a + 3) + s.t⁻¹ * s.erA (a + 3)) + 5 * s.t * s.erA (a + 3) * s.t⁻¹ := by
          have := mul_le_mul_of_nonneg_left (add_le_add_three (next (a + 3 + 6) (by omega)) h₁
            (next (a + 3 + 5) (by omega))) hr₀
          unfold oneA
          refine add_le_add (add_le_add (anti (by omega)) (this.trans ?_)) ?_ <;> gcongr
      _ = 26 * s.erA (a + 3) := by field_simp; ring
      _ ≤ s.erA a := memComplSingletonIff_7.trans (anti (by omega))
/-- 选取 M 使 M = c + c' + 4。 -/ theorem Arithmetic.AbsCast.rLeLam (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (C₁ : ℝ) (c c' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C₁ : ℝ)] (hAddLeAr : c + c' + 6 ≤ Arithmetic.AbsCast.srA.be) : ∃ M : ℕ, M = c + c' + 4 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2,
    s.lam ^ c + s.lam ^ c' + s.val5 * (n * (s.logSubIff n C₀ + 1)) ≤ s.lam ^ M ∧ ∀ j z r : ℝ, j ≤ n → 0 ≤ z → z ≤ C₁ * s.J → r ≤ 5 * s.t →
      (r + 1) * s.lam ^ M ≤ s.lam ^ (M + 1) ∧ s.val5 * j * z + (r + 1) * s.lam ^ M ≤ s.J ^ 2 / 2) := by
  refine ⟨c + c' + 1 + 2 + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.lamNonneg, Arithmetic.AbsCast.mulLePow2 n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.evalE9 (n * ((n + 4) * C₀ + 22)) 1 (Arithmetic.AbsCast.addLeSr3 n C₀) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.evalE9 6 1 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd (4 * n * C₁) 1 (Arithmetic.AbsCast.mulLeSubring_4 n C₁) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd 1 (c + c' + 1 + 2 + 1 + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd2, Arithmetic.AbsCast.cBd 4 (Arithmetic.AbsCast.xLeSr (by norm_num))]
    with s ⟨σ₀, σ⟩ ⟨weierstrassCurve_32, hΔ, _⟩ hn h6Aux hC hM ⟨ht, htlAux, _⟩ hJA
  clear hAddLeAr
  have hl : 2 ≤ s.lam := ht.trans htlAux
  rw [pow_one] at hn h6Aux hC
  refine ⟨?_, fun j z r hj hz hzJ hr => ?_⟩
  · have h₁ : n * (s.logSubIff n C₀ + 1) ≤ s.lam := le_trans (by rw [mul_assoc]; gcongr; linarith) hn
    have h₂ : s.val5 * (n * (s.logSubIff n C₀ + 1)) ≤ s.lam * s.lam := mul_le_mul σ h₁ (mul_nonneg n.cast_nonneg (by linarith)) (by linarith)
    linarith [powBd35 hl c c', powBd35 hl (c + c' + 1) 2]
  · have h₁ : (r + 1) * s.lam ^ (c + c' + 1 + 2 + 1) ≤ s.lam ^ (c + c' + 1 + 2 + 1 + 1) := by
      rw [pow_succ' _ (c + c' + 1 + 2 + 1)]
      gcongr
      linarith
    have h₂ : s.val5 * j * z ≤ s.lam * n * (C₁ * s.J) := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj σ₀) hz).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right σ n.cast_nonneg) hzJ hz (mul_nonneg (by linarith) n.cast_nonneg))
    have h₃ : 4 * n * C₁ * s.lam * s.J ≤ s.J * s.J := by gcongr
    exact ⟨h₁, by nlinarith⟩
end
end
end

section -- P.M01320
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.TranscendentalEval
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
/-- 清除分母后证明平方根的比较关系。 -/ theorem Arithmetic.AbsCast.mulLeLam_3 (hn : 0 < n) (κ : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] (hAddLeArith_2 : κ + 3 ≤ Arithmetic.AbsCast.srA.al) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, √(winMass s.srMem) / (16 * √n * √s.t) ≤ 1 / 16 ∧
    12 * s.t ^ κ ≤ lo s.srMem s.lam * (√(winMass s.srMem) / (16 * √n * √s.t)) ∧ s.srMem ≤ 1 / √s.t := by
  filter_upwards [Arithmetic.AbsCast.arSubIff2, Arithmetic.AbsCast.arithmeticSubIff_5,
    Arithmetic.AbsCast.evalE9 (768 * √n) (κ + 2) (Arithmetic.AbsCast.mulLeSubring_6 n) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd2] with s hw ⟨w₁, w₂⟩ hl ⟨ht, htlAux, _⟩
  clear hAddLeArith_2
  have hn' : 1 ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have ht' : 1 ≤ √s.t := Real.one_le_sqrt.2 (by linarith)
  have ht₀ : 0 < s.t := by linarith
  have hst : √s.t ≤ s.t := Real.sqrt_le_iff.2 ⟨ht₀.le, by nlinarith⟩
  have hinv : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · calc 12 * s.t ^ κ = 768 * √n * s.t ^ (κ + 2) / 2 * (s.t⁻¹ / 2 / (16 * √n * s.t)) := by field_simp; ring
      _ ≤ s.lam / 2 * (√(winMass s.srMem) / (16 * √n * √s.t)) := by
          have : 0 ≤ s.lam := by linarith
          gcongr
      _ ≤ _ := by gcongr; exact hw.mulBd2
  · calc s.srMem = s.t⁻¹ * s.t⁻¹ := sq _
      _ ≤ 1 * s.t⁻¹ := by gcongr
      _ ≤ 1 / √s.t := by rw [one_mul, one_div]; gcongr
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 选取 C' 使 C' = 5。 -/ theorem Arithmetic.AbsCast.logPos3
    [Arithmetic.AbsCast.Bd (C : ℝ)] : ∃ C' : ℕ, C' = 5 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ)
    (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
    ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.IsFinGenerated (z v)) ∧ (∀ v, BinFm.IntStep (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).mom1| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo s.srMem s.lam * (D₁ + D₂ + s.lam ^ C')) ∧ EvalGtNcard (ε₁ + ε₂ + s.tiA 1) fun p => ∀ v,
        dist (A.reduceFil p.1 (z v)) ((𝒮 p).evalEqZero2 (U.x p v)) ≤ lo s.srMem s.lam * (ε₁ + ε₂) + 3) := by
  obtain ⟨C', hAr2, hlab⟩ := Arithmetic.AbsCast.supportMonomLeLam hA h₀
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hlab, Arithmetic.AbsCast.arSubIff2,
    Arithmetic.AbsCast.cLeLam 0 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hlab hw hl 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα hPowBd73 hPowBd75
  clear hAr2
  obtain ⟨z, R, fin, int, hR, mean, hD, opTgt⟩ := hlab _ _ _ _ U.isRat4 U.isRat5 hPowBd73 hPowBd75
  refine ⟨fun v => U.g v • z, R, fun v => fin.valStrictBd _, fun v => suppMonomialIff.1
    ((stepH3 (U.g v)).2 (suppMonomialIff.2 int)), hR, fun v => by rwa [(actIndEq _ _).2], ?_, ?_⟩
  · exact sumLeMul5 fun v => (d.actAbsEq (U.g v) fin).trans_le hD
  · refine ((U.leRfl_3.depGt U.lift₂).depGt opTgt).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [res7]
    refine distBd48 (𝒮 p) hj hα U.locA12 U.locA4 (fun E E' hE hEImpl => ?_) _ (U.hat p v).1 (U.hat p v).2
    rw [APF.ResGeo.TranscendentalEval.lab, DenseD.isoEqEq, DenseD.coneMatEq]
    refine (h₃ _ _).trans ?_
    have : 0 ≤ lo s.srMem s.lam := by linarith [hw.mulBd2]
    gcongr
    exacts [h₁ E hE, h₂ E' hEImpl]
/-- 选取 C' 使 C' = 21。 -/ theorem Arithmetic.AbsCast.admEqRange (C₁ : ℝ)
    [Arithmetic.AbsCast.Bd (C₁ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] : ∃ C' : ℕ, C' = 21 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo s.srMem s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (radius h * (∑ v, a v - radius h))) ∧
      EvalGtNcard (ε₁ + ε₂ + 3 * s.tiA 1) fun p => (∀ v, k * |a v - radius (U.x p v)| ≤ k * (lo s.srMem s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.reduceFil p.1 h) ((𝒮 p).evalEqZero2 (hZImpl p.1 (exMvIdeal k) (U.x p) Q)) ≤ k * (lo s.srMem s.lam * (ε₁ + ε₂) + 6)) := by
  obtain ⟨c₁, hAr2, hlab⟩ := Arithmetic.AbsCast.logPos3 (n := n) hA h₀
  obtain ⟨c₂, hArBd, hRkE⟩ := Arithmetic.AbsCast.logBd40 hA 2
  refine ⟨c₁ + c₂ + 1, by omega, ?_⟩
  filter_upwards [hlab, hRkE, Arithmetic.AbsCast.sumLeDist (n := n) hA h₀ C₁, Arithmetic.AbsCast.arSubIff2,
    Arithmetic.AbsCast.lamBd 1 c₁ (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd 2 2 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.cLeLam 4 (Arithmetic.AbsCast.xLeSr (by norm_num))]
    with s hlab hRkE hred hw hc₁ hEqAux_41 ⟨_, _, hLamEqDivEqMulInv⟩ hl 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk existsDenCast hQ diffExp hα hPowBd73 hPowBd75
  clear hAr2 hArBd
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hJA : 1 ≤ s.J := by linarith
  have hl₁ : 1 ≤ s.lam := by linarith
  have hlo : 1 ≤ lo s.srMem s.lam := by linarith [hw.mulBd2]
  have hJ₁ : s.J ≤ s.J ^ 2 := le_self_pow₀ hJA two_ne_zero
  have hPowEqHalfLeSelf : s.J ^ 2 / 2 ≤ s.J ^ 3 := (half_le_self (sq_nonneg _)).trans (pow_le_pow_right₀ hJA (by norm_num))
  obtain ⟨z, R, hf, hz, hR, mean, hD, opTgt⟩ := hlab 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (hPowBd73.trans hPowEqHalfLeSelf) (hPowBd75.trans hPowEqHalfLeSelf)
  obtain ⟨spanUniv_33, logHeightLeNum⟩ := isRatOff hA hf hz hQ mean
  have hRkE := hRkE (dExtIff z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl
    (existsDenCast.trans (le_self_pow₀ hl₁ two_ne_zero)) hR
  have hred := hred 𝒮 z R Q hf hz hQ existsDenCast hR diffExp (hD.trans <|
    calc k * (lo s.srMem s.lam * (D₁ + D₂ + s.lam ^ c₁)) ≤ k * (lo s.srMem s.lam * (2 * s.J ^ 2)) := by
          gcongr; linarith
      _ ≤ s.lam * (s.lam * (2 * s.J ^ 2)) := by gcongr; exact hw.lo_le
      _ = 2 * s.lam ^ 2 * s.J ^ 2 := by ring
      _ ≤ s.J ^ 2 * s.J ^ 2 := by gcongr; linarith
      _ = s.J ^ 4 := by ring)
  refine ⟨_, fun v => radius (z v).negShift, logHeightLeNum.mono ?_ (hRkE.trans ?_), (opTgt.depGt hred).mono (by linarith) fun p ⟨h₁, h₂⟩ => ⟨fun v => ?_, ?_⟩⟩
  · calc (k : ℝ) * R + 2 * k ≤ s.lam * s.lam ^ 2 + 2 * s.lam ^ 3 := by
          gcongr; exact existsDenCast.trans (le_self_pow₀ hl₁ three_ne_zero)
      _ = 3 * s.lam ^ 3 := by ring
      _ ≤ s.lam * s.lam ^ 3 := by gcongr; linarith
      _ = s.lam ^ 4 := by ring
  · have one : 1 ≤ k * lo s.srMem s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
    have h₂ : s.lam ^ c₂ ≤ k * lo s.srMem s.lam * s.lam ^ c₂ := le_mul_of_one_le_left (by positivity) one
    have h₃ := mul_le_mul_of_nonneg_left (powBd35 (show 2 ≤ s.lam by linarith) c₁ c₂) (zero_le_one.trans one)
    change ∑ v, d.D (z v) + Real.log Q * (_ * (∑ v, radius (z v).negShift - _)) + _ ≤ _
    linarith
  · have := (resLam_2 (𝒮 p) _ _).trans ((distBd79 p.1 _ _).trans (add_le_add (mean v) (h₁ v)))
    gcongr
    linarith
  · linarith [(distBd79 p.1 _ _).trans (add_le_add spanUniv_33 (h₂ (U.x p))), sumLeMul5 h₁]
/-- 选取 C' 使 C' = 21。 -/ theorem Arithmetic.AbsCast.polynomialEqIdeal (C₁ : ℝ) (κ : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₁ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : κ + 3 ≤ Arithmetic.AbsCast.srA.al) : ∃ C' : ℕ, C' = 21 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(winMass s.srMem) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + s.val5 * Real.log Q + s.lam ^ C') ∧
      EvalGtNcard (ε₁ + ε₂ + 3 * s.tiA 1) fun p => dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2
        (APF.RMA.box ((𝒮 p).T.ValMvPH j (α - 1 / k) (isHomMap (U.E₁ p) (U.E₂ p) Q)) ((𝒮 p).T.ValMvPH j (1 / k) (U.E₂ p)))) ≤
        ε₁ + ε₂ + 12 * s.tiA 1 + 2 * s.srMem * √(winMass s.srMem) / k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, rfl, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C', hAr2, hInjBound⟩ := Arithmetic.AbsCast.admEqRange (n := n) hA h₀ C₁
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hInjBound, Arithmetic.AbsCast.mulLeLam_3 (n := n) hn κ (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.arSubIff2,
    Arithmetic.AbsCast.evalE9 2 κ (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.cLeLam 4 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.valPos13 h₀]
    with s hInjBound ⟨b₁, b₂, b₃⟩ hw hκ ⟨ht, _, hLamEqDivEqMulInv⟩ hl hnPAux 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk zeroLeCardDistinct hQ diffExp hα hα' hε hPowBd73 hPowBd75
  clear hAddLeArith_2 hAr2
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hlo : 1 ≤ lo s.srMem s.lam := by linarith [hw.mulBd2]
  have one : 1 ≤ k * lo s.srMem s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
  have hkp : ∀ p : sm12 C₀ s.J, k ≤ p.1 := fun p => by
    have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
    exact_mod_cast (zeroLeCardDistinct.trans hκ).trans (hLamEqDivEqMulInv.trans (this.trans p.2.1))
  obtain ⟨h, a, logHeightLeNum, good⟩ := hInjBound 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) (zeroLeCardDistinct.trans hκ) hQ diffExp
    ⟨by linarith, hα'⟩ hPowBd73 hPowBd75
  have hti : s.tiA 1 = s.lam⁻¹ := pow_one _
  have coe : ((((k : ℝ≥0) * toNNRealSubm2 s.srMem s.lam)⁻¹ : ℝ≥0) : ℝ) = (k * lo s.srMem s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, toNNRealSubm2, Real.coe_toNNReal _ (by linarith)]
  refine ⟨_, (logHeightLeNum.smul hA ((k : ℝ≥0) * toNNRealSubm2 s.srMem s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe, inv_mul_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_left (by positivity) one
  ·
    have small : ε₁ + ε₂ + 3 * s.tiA 1 < 1 := by
      have h₁ : s.lam⁻¹ ≤ 4⁻¹ := by gcongr
      have h₂ := le_mul_of_one_le_left (add_nonneg (powNonneg U.leRfl_3 hnPAux) (powNonneg U.lift₂ hnPAux)) hk'
      linarith
    obtain ⟨p, ha, hb⟩ := good.jLeRk small hnPAux
    have hβ : k * (lo s.srMem s.lam * (ε₁ + ε₂) + 6) ≤ lo s.srMem s.lam * √(winMass s.srMem) / (8 * √n * √s.t) :=
      calc _ = lo s.srMem s.lam * (k * (ε₁ + ε₂)) + 6 * k := by ring
        _ ≤ lo s.srMem s.lam * (√(winMass s.srMem) / (16 * √n * √s.t)) + lo s.srMem s.lam * (√(winMass s.srMem) / (16 * √n * √s.t)) :=
            (add_le_add) (mul_le_mul_of_nonneg_left hε (by linarith)) (by linarith)
        _ = _ := by ring
    have count := sumLeLam hw (by linarith) hj hk (hkp p) hα hα' (U.valE2 p) Q (𝒮 p).T (by linarith) b₃ hβ ha
      ((resLam_2 (𝒮 p) _ _).trans hb)
    rw [coe, inv_mul_le_iff₀ (by linarith), Sc.val5]
    linarith [mul_le_mul_of_nonneg_left count (Real.log_natCast_nonneg Q)]
  · rw [AGG.resE]
    refine distLeAdd_9 (𝒮 p) hw (by linarith) hj hk (hkp p) hα hα' (U.valE2 p) Q (hp.2.trans ?_)
    have : 6 ≤ lo s.srMem s.lam * (12 * s.tiA 1) := by
      calc (6 : ℝ) = s.lam / 2 * (12 * s.lam⁻¹) := by field_simp; norm_num
        _ ≤ _ := by rw [hti]; gcongr; exact hw.mulBd2
    rw [mul_assoc, mul_add _ (ε₁ + ε₂)]
    gcongr
end
end
end

section -- P.M05601
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.TranscendentalEval
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 在给定条件下推出 IsRatVal d 𝒮 x z ε D。 -/ theorem Arithmetic.AbsCast.inj2
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) x (y : A.M.F) (L : MSS → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (entF (𝒮 p).W)) → s.logSubIff n C₀ ≤ z → MesUnif s.J z L → IsRat d y (s.t + 1) D →
    RedFun 𝒮 ς e y x L → ς ≤ ε → e + s.tiA 1 ≤ ε → IsRatVal d 𝒮 x z ε D := by
  filter_upwards [Arithmetic.AbsCast.arSubIff8 (A := A) (n := n) h₀ 1 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.arSubIff7 n (C₀ := C₀) (by omega)]
    with s opTgt mulEqCard 𝒮 x y L z ς e ε D hx hz hL hy hl renaming10 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g, (opTgt 𝒮 ς e _ x _ L' hx (mulEqCard z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.detLog g)).mono renaming10 he⟩
/-- 选取 C' 使 C' = 30 * C₁ + 77。 -/ theorem Arithmetic.AbsCast.lamBd28 (C₁ : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 30 * C₁ + 79 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 30 * C₁ + 77 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : MSS → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.logSubIff n C₀ ≤ z → MesUnif s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 → (EvalGtNcard ς fun p => dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (u p)) ≤ e) →
    (∀ p E, FilterPrimesPrimes s E L → dist (stabProj L (u p)) ((𝒮 p).T.ValMvPH j α E) ≤ s.tiA 1) → ς + s.tiA 1 ≤ ε → e + 4 * s.tiA 1 ≤ ε → ε ≤ 1 / 2 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) z ε (D + s.lam ^ C')) := by
  obtain ⟨C', hAr2, hproj⟩ := Arithmetic.AbsCast.bLeIsRat (n := n) hA h₀ (C₁ + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hproj, Arithmetic.AbsCast.arSubIff3 (n := n) hA h₀ 1 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.inj2 (n := n) hA h₀,
    Arithmetic.AbsCast.arSubIff7 n (C₀ := C₀) (by omega), Arithmetic.AbsCast.antitoneBd, Arithmetic.AbsCast.arSubIff2,
    Arithmetic.AbsCast.powBdA19 n 0 1 (Arithmetic.AbsCast.xLeSr2 (n : ℝ)), Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num))]
    with s hproj hSupE htrAux mulEqCard ⟨_, erA, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL logHeightLeNum hD opTgt hu renaming10 he hε
  clear hAddLeAr hAr2
  have tiA : s.tiA (C₁ + 1) ≤ s.tiA 1 := anti (by omega)
  have hw₀ : 0 ≤ winMass s.srMem := by linarith [hw.hLe_7, hw.pos]
  obtain ⟨w', hRatCard, -, hred⟩ := hproj 𝒮 L w _ D u hL.detLog logHeightLeNum (pow_le_pow_right₀ hl (by omega)) hD
  have lift : RedFun 𝒮 (ς + s.tiA 1) (e + 2 * s.tiA 1) w' (fun p => (𝒮 p).T.ValMvPH j α) L := (opTgt.depGt hred).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).dist8] at h₃
      linarith [dist_triangle (A.reduceFil p.1 w') ((𝒮 p).evalEqZero2 (stabProj L (u p))) ((𝒮 p).evalEqZero2 ((𝒮 p).T.ValMvPH j α E))]
  have unit : √(n * winMass s.srMem) ≤ 1 := by
    have h₁ : s.erA 1 ≤ 1 := by simpa [Sc.erA] using erA (Nat.zero_le 1)
    have h₂ : n * winMass s.srMem ≤ n * s.erA 2 := by gcongr; exact hw.expBd2
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := hSupE 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.toNNRealEqPow j hj α hα E hE).1,
    (mulBd12 _ hj hα hw₀ hE).trans unit, ((icc5 _ hj hα).isCentered E hE).eNNRealLeBall⟩) (mulEqCard z L hz hL) (by linarith)
    (by linarith [pos 1]) hRatCard lift
  exact htrAux 𝒮 _ y L z _ _ ε _ (fun p => ⟨(icc5 _ hj hα).eqv, loLe _ hj hα⟩) hz hL hy hlift renaming10 (by linarith)
/-- 选取 C' 使 C' = 219。 -/ theorem Arithmetic.AbsCast.adjoinEq_2 (C₁ : ℝ) (κ : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C₁ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : κ + 6 ≤ Arithmetic.AbsCast.srA.al) : ∃ C' : ℕ, C' = 219 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j k : ℕ), j < n → 5 ≤ k →
    k ≤ 2 * s.t ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) (z / 2 + s.logSubIff n C₀) ε₁ D₁ → IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expSubIff z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(winMass s.srMem) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j (α - 1 / k)) z (ε₁ + ε₂ + 2 * s.srMem * √(winMass s.srMem) / k + s.erA (κ + 5))
      (D₁ + D₂ + s.val5 * Real.log (expSubIff z) + s.lam ^ C')) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, rfl, .of_forall fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨c₁, hAr2, hSLeUniv⟩ := Arithmetic.AbsCast.polynomialEqIdeal (n := n) hA h₀ C₁ κ (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨c₂, hArBd, hrem⟩ := Arithmetic.AbsCast.lamBd28 (n := n) hA h₀ 4 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨c₁ + c₂ + 1, by omega, ?_⟩
  filter_upwards [hSLeUniv, hrem, Arithmetic.AbsCast.addNeLog n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.smBd5 n h₀ 1 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.arSubIff7 n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.mulLePow2 n (C₀ := C₀) (by omega), Arithmetic.AbsCast.mulLeLam_3 (n := n) hn κ (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.arithmeticSubIff_5, Arithmetic.AbsCast.arSubIff2, Arithmetic.AbsCast.lamNonneg,
    Arithmetic.AbsCast.mulBd7 16 (κ + 5) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.antitoneBd,
    Arithmetic.AbsCast.evalE9 2 κ (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd 2 c₁ (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd (2 * C₁) 1 (Arithmetic.AbsCast.mulLeSr2 C₁) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.evalEqDep 8 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.valPos13 h₀]
    with s hSLeUniv hrem hVarsSubsetUniv hloc mulEqCard ⟨hΔ, _⟩ ⟨sqrtLeAdd, _⟩ ⟨_, hMulMemAdjoin⟩ hw ⟨_, slope⟩ hti ⟨_, erA, pos, _⟩ hκ hc₁ hC₁
      ⟨_, htlAux, hLamEqDivEqMulInv⟩ ht hnPAux 𝒮 j k hj hk zeroLeCardDistinct α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' h₁ h₂ hε hPowBd73 hPowBd75
  clear hAddLeArith_2 hAr2 hArBd
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hJA : 8 ≤ s.J := ht.trans (htlAux.trans hLamEqDivEqMulInv)
  obtain ⟨hQ, -, diffExp⟩ := oneLeLog (show 0 ≤ z by linarith)
  have hk₀ : (0 : ℝ) ≤ 1 / k := by positivity
  have hk₁ : (1 : ℝ) / k ≤ 1 / 5 := by gcongr
  have m₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m₂ : (1 : ℝ) / k ∈ Set.Icc (0 : ℝ) 1 := ⟨hk₀, by linarith⟩
  have nonnegativeStarIdentity := sm83 (J := s.J) (z := z / 2 + s.logSubIff n C₀) (by linarith) (by linarith) 0
  have sY := sm83 (J := s.J) (z := z - Real.log (expSubIff z)) (by linarith) (by linarith) 1
  obtain ⟨linearMapFstAdd, hg, hEImpl⟩ := hVarsSubsetUniv z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  choose g hg using fun v : Fin k => hg (exMvIdeal k v) (by
    simpa [exMvIdeal] using (Nat.cast_le.2 v.2.le).trans (zeroLeCardDistinct.trans hκ))
  choose E' hEImpl using hEImpl
  choose E₁ E₂ valE2 opTgt hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.ValMvPH j (α - 1 / k)) ((𝒮 p).T.ValMvPH j (1 / k)) _ _
    (expSubIff z) (E' p) (icc5 _ hj m₁) (icc5 _ hj m₂) (loLe _ hj m₁) (loLe _ hj m₂) nonnegativeStarIdentity.detLog sY.detLog
    (mulEqCard z _ (by linarith) linearMapFstAdd) (hEImpl p).1 (hEImpl p).2.1 (hEImpl p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ nonnegativeStarIdentity
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  obtain ⟨w, logHeightLeNum, hred⟩ := hSLeUniv 𝒮 j k (expSubIff z) α ε₁ ε₂ D₁ D₂ ⟨_, _, nonnegativeStarIdentity.detLog, sY.detLog, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    valE2, fun p v => loc15 (by linarith) (valE2 p) (opTgt p) (hg v)⟩ hj hk zeroLeCardDistinct hQ (by linarith) hα hα' hε hPowBd73 hPowBd75
  have hw₁ : 0 ≤ 2 * s.srMem * √(winMass s.srMem) / k := by have := hw.pos; positivity
  refine ar23 (hrem 𝒮 j _ z _ _ _ _ _ w _ hj m₁ (by linarith) linearMapFstAdd logHeightLeNum ?_ hred hu (by linarith [pos 1])
    (by linarith) ?_) le_rfl (by linarith [powBd35 (show 2 ≤ s.lam by linarith) c₁ c₂])
  · have h₃ : s.val5 * Real.log (expSubIff z) ≤ s.lam * (C₁ * s.J) := mul_le_mul slope (by linarith) (Real.log_natCast_nonneg _) (by linarith)
    have h₄ : 2 * C₁ * s.lam ^ 1 * s.J ≤ s.J * s.J := by gcongr
    nlinarith
  · have inv : s.t⁻¹ ≤ 8⁻¹ := by gcongr
    have h₃ : s.erA (κ + 5) ≤ s.t⁻¹ := by simpa [Sc.erA] using erA (show 1 ≤ κ + 5 by omega)
    have h₄ := le_mul_of_one_le_left (add_nonneg (powNonneg l₁ hnPAux) (powNonneg l₂ hnPAux))
      (show (1 : ℝ) ≤ k by linarith)
    have h₅ : 2 * s.srMem * √(winMass s.srMem) / k ≤ 2 * (1 / 4) * 8⁻¹ / 1 := by
      gcongr
      exacts [hw.small.le, hMulMemAdjoin.trans inv, by linarith]
    linarith
end
end
end

section -- P.M55865
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 选取 C' 使 C' = 219。 -/ theorem Arithmetic.AbsCast.subringMembershipBound (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C₁ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : κ + 6 ≤ Arithmetic.AbsCast.srA.al) : ∃ C' : ℕ, C' = 219 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) (z / 2 + s.logSubIff n C₀) ε₁ D₁ → IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expSubIff z)) ε₂ D₂ →
    s.kkA κ * (ε₁ + ε₂) ≤ √(winMass s.srMem) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j (α - 1 / s.kkA κ)) z
      (ε₁ + ε₂ + 2 * s.srMem * √(winMass s.srMem) / s.kkA κ + s.erA (κ + 5))
      (D₁ + D₂ + s.val5 * Real.log (expSubIff z) + s.lam ^ C')) := by
  obtain ⟨C', hAr2, h⟩ := Arithmetic.AbsCast.adjoinEq_2 (n := n) hA h₀ C₁ κ (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [h, Arithmetic.AbsCast.powBoundAux_99 (κ := κ) (by omega)] with s h ⟨h₁, _, h₂⟩ 𝒮 j hj using h 𝒮 j (s.kkA κ) hj h₁ h₂
omit hA in
/-- 逐步推得乘方的比较关系。 -/ theorem Arithmetic.AbsCast.zLeLam {j a c : ℕ} (hj : j ≤ n) (h : Arithmetic.AbsCast.SubIffFamCond_3 d n C₀ j (a + 1) c) (hA : NumMap d C)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hAddLeArith_2 : a + 2 ≤ Arithmetic.AbsCast.srA.al) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2,
    ∀ (𝒮 : FamA A n C₀ s) (z : ℝ), s.logSubIff n C₀ ≤ z → z ≤ 30 * s.logSubIff n C₀ → IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) z (s.erA a) (s.lam ^ c) := by
  filter_upwards [h, Arithmetic.AbsCast.inj2 (n := n) hA h₀, Arithmetic.AbsCast.arSubIff7 n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.mulLePow2 n (C₀ := C₀) (by omega), Arithmetic.AbsCast.powBdA19 2 0 a (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.mulBd7 1 (a + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.antitoneBd,
    Arithmetic.AbsCast.evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num))]
    with s h htrAux mulEqCard ⟨hΔ, _, hbase⟩ torsionPoints_2 hti ⟨pos, _⟩ ht hJA 𝒮 z hz hz'
  clear hAddLeArith_2
  have hL := sm83 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.algMap n C₀ := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := C₀) hJA])) (one_le_pow₀ hJA)) hbase
  have size : Real.exp z ≤ s.logLeRk2 n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.logSubIff n C₀) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.algMap n C₀ : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.logSubIff, Real.exp_log (by linarith)]
      _ ≤ (s.algMap n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (mulEqCard z _ hz hL) fun ω => (smLeExp (by linarith) 0 ω).trans size
  rw [pow_zero, mul_one] at torsionPoints_2
  exact htrAux 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.eqvReflMat j hj).eqv, (𝒮 p).T.diffHj j hj⟩) hz hL hy hl
    (by linarith [pos (a + 1)]) (by linarith)
/-- 选取 a 使 a = a' + 9。 -/ theorem Arithmetic.AbsCast.fgDefMapSpanGt (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C₁ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : a' + 10 ≤ Arithmetic.AbsCast.srA.al) : ∃ a : ℕ, a = a' + 9 ∧ (∀ c : ℕ, c + 225 ≤ Arithmetic.AbsCast.srA.be → ∃ C' : ℕ, C' = c + 224 ∧ (
    Arithmetic.AbsCast.SubIffFamCond_3 d n C₀ (j + 1) a c → Arithmetic.AbsCast.SubIffFam4 d n C₀ C₁ j a c → Arithmetic.AbsCast.SubIffFam4 d n C₀ C₁ (j + 1) a' C')) := by
  refine ⟨a' + 3 + 6, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨c', hAr2, xRepAux_3⟩ := Arithmetic.AbsCast.subringMembershipBound (n := n) hA h₀ C₁ (κ := a' + 3) (by omega) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨M, hArBd, hM⟩ := Arithmetic.AbsCast.rLeLam n h₀ C₁ c c' (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨M + 1, by omega, fun hT0Aux hT => ?_⟩
  filter_upwards [xRepAux_3, hM, hT, Arithmetic.AbsCast.zLeLam (n := n) h₀ hj hT0Aux hA (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.mulLePow_17 C₁, Arithmetic.AbsCast.powBoundAux_99 (κ := a' + 3) (by omega),
    Arithmetic.AbsCast.addLeMul (n := n) (Nat.zero_lt_of_lt hj) (a' + 3), Arithmetic.AbsCast.rLeAdd a', Arithmetic.AbsCast.lamNonneg,
    Arithmetic.AbsCast.arSubIff2, Arithmetic.AbsCast.antitoneBd, Arithmetic.AbsCast.mulLePow2 n (C₀ := C₀) (by omega), Arithmetic.AbsCast.lamBd2]
    with s xRepAux_3 ⟨hB, hM⟩ hT hbase primeCond_24 ⟨_, hk, hk'⟩ hstepA hend ⟨σ, _⟩ hw ⟨pos, _⟩ ⟨hΔ, _⟩ ⟨ht, htlAux, _⟩ 𝒮 z hz hzJ
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd
  change 0 ≤ s.val5 at σ
  change s.t ^ (a' + 3) ≤ s.kkA (a' + 3) at hk
  change (s.kkA (a' + 3) : ℝ) ≤ _ at hk'
  set k : ℝ := (s.kkA (a' + 3) : ℝ)
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hN : ∀ r ≤ ⌊5 * s.t⌋₊, (r : ℝ) ≤ 5 * s.t := fun r hr =>
    (Nat.cast_le.2 hr).trans (Nat.floor_le (by linarith))
  have hpowA : ∀ m, 0 ≤ s.lam ^ m := fun m => pow_nonneg (by linarith) m
  have hn : 0 ≤ s.val5 * (n * (s.logSubIff n C₀ + 1)) := mul_nonneg σ (mul_nonneg n.cast_nonneg (by linarith))
  have unit : 0 ≤ s.erA (a' + 3 + 6) + 2 * s.srMem * √(winMass s.srMem) / k + s.erA (a' + 3 + 5) := by
    have := hw.pos
    have := pos (a' + 3 + 6)
    have := pos (a' + 3 + 5)
    positivity
  let P : ℕ → ℝ → ℝ → Prop := fun r α z => IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) z (TranscendentalEval.oneA s (a' + 3) k r)
    (s.val5 * (j + 1) * z + (r + 1) * s.lam ^ M)
  have base : ∀ r z, 10 * s.logSubIff n C₀ ≤ z → z ≤ 30 * s.logSubIff n C₀ → P r 1 z := fun r z h₁ h₂ => by
    simp only [P, TranscendentalEval.add35]
    refine TranscendentalEval.ar23 (hbase 𝒮 z (by linarith) h₂) (le_add_of_nonneg_right (by positivity)) ?_
    have : 0 ≤ s.val5 * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
    linarith [hpowA c', mul_nonneg r.cast_nonneg (hpowA M)]
  have step : ∀ r < ⌊5 * s.t⌋₊, ∀ α z, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 - r * (1 / k) ≤ α → α ≤ 1 →
      P r α (z / 2 + s.logSubIff n C₀) → P (r + 1) (α - 1 / k) z := fun r hr α z h₁ h₂ a₁ a₂ H => by
    have hr' := hN r hr.le
    obtain ⟨-, q₁, q₂⟩ := TranscendentalEval.oneLeLog (show 0 ≤ z by linarith)
    have q₀ : 0 ≤ Real.log (expSubIff z) := Real.log_natCast_nonneg _
    have mulReal := (hend k r hk r.cast_nonneg hr').1
    have hPowBd75 := (hM j (z - Real.log (expSubIff z)) 0 (by linarith) (by linarith) (by linarith) (by linarith)).2
    refine TranscendentalEval.ar23 (xRepAux_3 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) a₂ H
      (hT 𝒮 _ (by linarith) (by linarith)) (hstepA k r hk₀ hk' hr')
      (hM _ _ r hj' (by linarith) (by linarith) hr').2 (by linarith [hpowA c'])) (le_of_eq ?_) ?_
    · simp only [TranscendentalEval.oneA, Nat.cast_succ]
      ring
    · have := mul_le_mul_of_nonneg_left (TranscendentalEval.addBd51 (Δ := s.logSubIff n C₀) j.cast_nonneg hj'
        (by linarith) q₁ q₂) σ
      push_cast
      linarith
  obtain ⟨α, hα, hα', H⟩ := TranscendentalEval.mulBd20 (by linarith) (by positivity) base step _ le_rfl z hz hzJ
    (hzJ.trans (primeCond_24.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  intro L hL
  obtain ⟨y, hy, hl⟩ := H L hL
  obtain ⟨mulReal, fin⟩ := hend k _ hk (Nat.cast_nonneg _) (hN _ le_rfl)
  have hw₀ : 0 ≤ ⌊5 * s.t⌋₊ * (1 / k) * √(winMass s.srMem) := by positivity
  refine ⟨y, hy.mono le_rfl ?_, EvalGtNcard.mono hl (by linarith) fun p hp E hE => ?_⟩
  · push_cast
    linarith [(hM 0 z _ n.cast_nonneg (by linarith) hzJ (hN _ le_rfl)).1]
  · have e := TranscendentalEval.distEqMul (𝒮 p).T hj ⟨by linarith, hα'⟩ hE.1
    rw [← (𝒮 p).dist8] at e
    refine (dist_triangle _ _ _).trans ((add_le_add (hp E hE) e.le).trans (le_trans ?_ fin))
    gcongr
    linarith
/-- 逐步推得关于SubIffFam4的断言。 -/ theorem Arithmetic.AbsCast.ar30 (C₁ : ℝ) (a : ℕ) : Arithmetic.AbsCast.SubIffFam4 d n C₀ C₁ 0 a 0 := by
  filter_upwards [Arithmetic.AbsCast.antitoneBd, Arithmetic.AbsCast.evalEqDep 0 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.aevalIff hA).mono (by linarith) (by simp), EvalGtNcard.filterH (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.valEqZero21 E hE.1, DenseD.valEqZero31]
  exact ((resE2 p.1 0).2.trans valEqZero8).trans_le (pos a).le
end
end
end

section -- P.M54745
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
/-- 以 fun ω => ω (ResGeo.coordIdx q l) 定义此量。 -/ def sigmaAux (q l : ℕ) : MSS → ℕ := fun ω => ω (ResGeo.coordIdx q l)
/-- 给出 filterAux_4 的逐点定义。 -/ def filterAux_4 {K : Type} [Field K] (W : GsGeo K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : Fin 3 → W.M.F :=
  ![lab W l (sigmaAux q l₁), lab W l fun ω => (sigmaAux q l₁ ω + sigmaAux q l₂ ω) % q, lab W l (sigmaAux q l₂)]
/-- 用商定义 labSigma。 -/ def labSigma {K : Type} [Field K] (W : GsGeo K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : W.M.F :=
  lab W (3 / 2 * l) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂))
/-- 给出 submodAux_226 的逐点定义。 -/
def submodAux_226 (q l₁ l₂ : ℕ) : Fin 3 → MSS → ℕ := ![sigmaAux q l₁, fun ω => (sigmaAux q l₁ ω + sigmaAux q l₂ ω) % q, sigmaAux q l₂]
/-- 用ResGeo.coordIdx定义 filterLab。 -/ def filterLab (q l₁ l₂ : ℕ) : Finset MAI := {ResGeo.coordIdx q l₁, ResGeo.coordIdx q l₂}
section NameKind
variable {q l₁ l₂ : ℕ} {l : ℝ≥0}
/-- 求出 filterAux_4 W l q l₁ l₂ v 的等价表达式。 -/
theorem filterEqLab {K : Type} [Field K] (W : GsGeo K) (v : Fin 3) : filterAux_4 W l q l₁ l₂ v = lab W l (submodAux_226 q l₁ l₂ v) := by
  fin_cases v <;> rfl
/-- 化简后得到关于DependsOn的断言。 -/ theorem dependsOnA : DependsOn (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) (filterLab q l₁ l₂ : Set MAI) := fun ω ω' h => by
  simp only [ResGeo.pairV, sigmaAux, h (ResGeo.coordIdx q l₁) (by simp [filterLab]), h (ResGeo.coordIdx q l₂) (by simp [filterLab])]
/-- 化简后得到关于DependsOn的断言。 -/ theorem dependsOnSubmod_3 (v : Fin 3) : DependsOn (submodAux_226 q l₁ l₂ v) (filterLab q l₁ l₂ : Set MAI) := fun ω ω' h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (dependsOnA h)
  fin_cases v <;> simp [submodAux_226, h₁, h₂]
/-- 改写后证明左端表达式等于 filterAux_4 (A.res P) l q l₁ l₂ v。 -/ theorem resEqFilter {A : AGG} (P : Nat.Primes) (v : Fin 3) :
    A.reduceFil P (filterAux_4 A.toGsGeo l q l₁ l₂ v) = filterAux_4 (A.res P) l q l₁ l₂ v := by
  rw [filterEqLab, filterEqLab, labEq_8 P ⟨_, dependsOnSubmod_3 v⟩]
/-- 证明左端表达式等于 labSigma (A.res P) l q l₁ l₂。 -/ theorem resEqLabSigma {A : AGG} (P : Nat.Primes) :
    A.reduceFil P (labSigma A.toGsGeo l q l₁ l₂) = labSigma (A.res P) l q l₁ l₂ := labEq_8 P ⟨_, dependsOnA⟩
/-- 逐点验证sigmaAux的等式。 -/ private theorem sigmaEqCoord (hq : 2 ≤ q) (a : ℕ) : sigmaAux q a = fun ω => (ResGeo.coordVar q a ω).val := funext fun ω => by
  have lt : (ω (ResGeo.coordIdx q a) : ℕ) < q - 2 + 2 := (ω (ResGeo.coordIdx q a)).2
  exact (ZMod.val_cast_of_lt (lt.trans_eq (Nat.sub_add_cancel hq))).symm
/-- 化简后得到关于LocU的断言。 -/ private theorem coordAux_6 [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) : LocU (ResGeo.pairV (ResGeo.coordVar q l₁) (ResGeo.coordVar q l₂)) :=
  PerfectRingCoprimeTwoLeftTheory.addMonoidHomMkGt (ResGeo.coordGt hq ⟨![l₁, l₂], by simp [h]⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩
variable {K : Type} [Field K] (W : GsGeo K)
/-- 证明 lab W l (fun ω => f (Z ω)) = lab W l Z。 -/ private theorem labEq_11 {Γ Δ : Type} (Z : MSS → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    lab W l (fun ω => f (Z ω)) = lab W l Z := congrArg (l • ·) (ResGeo.leBdEq (fun _ _ e => congrArg f e) fun _ _ e => hf e)
/-- 求出 filterAux_4 W l q l₁ l₂ 的等价表达式。 -/ private theorem filterEqLab_2 [NeZero q] (hq : 2 ≤ q) : filterAux_4 W l q l₁ l₂ =
    ![lab W l (ResGeo.coordVar q l₁), lab W l (ResGeo.coordVar q l₁ + ResGeo.coordVar q l₂), lab W l (ResGeo.coordVar q l₂)] := by
  simp only [filterAux_4, sigmaEqCoord hq, ← ZMod.val_add, labEq_11 W _ (ZMod.val_injective q)]
  rfl
/-- 求出 labSigma W l q l₁ l₂ 的等价表达式。 -/ private theorem labSigmaEqLab [NeZero q] (hq : 2 ≤ q) :
    labSigma W l q l₁ l₂ = lab W (3 / 2 * l) (ResGeo.pairV (ResGeo.coordVar q l₁) (ResGeo.coordVar q l₂)) := by
  rw [labSigma, sigmaEqCoord hq, sigmaEqCoord hq]
  exact labEq_11 W (ResGeo.pairV (ResGeo.coordVar q l₁) (ResGeo.coordVar q l₂)) ((ZMod.val_injective q).prodMap (ZMod.val_injective q))
end NameKind
/-- 借助整数运算证明对数的等式。 -/ theorem labSigmaEqLog {K : Type} [Field K] (W : GsGeo K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂) :
    RMA.radius (labSigma W l q l₁ l₂) ^ 2 = 9 / 2 * (l ^ 2 * Real.log q) ∧ ∀ v, RMA.radius (filterAux_4 W l q l₁ l₂ v) ^ 2 = l ^ 2 * Real.log q ∧
      RMA.cPair (filterAux_4 W l q l₁ l₂ v) (labSigma W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  have valE2 := coordAux_6 hq h
  have nested : ∀ {Z : MSS → ZMod q}, LocU Z → ResGeo.DetBy Z (ResGeo.pairV (ResGeo.coordVar q l₁) (ResGeo.coordVar q l₂)) →
      RMA.radius (lab W l Z) ^ 2 = l ^ 2 * Real.log q ∧ RMA.cPair (lab W l Z) (labSigma W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := fun hZImpl fn => by
    rw [labSigmaEqLab W hq, RMA.matE, matrixEqMul_26 W _ _ valE2.1 fn, hZImpl.H, ZMod.card]
    exact ⟨PerfectRingCoprimeTwoLeftTheory.labEqLog W l hZImpl, by push_cast; ring⟩
  refine ⟨?_, fun v => ?_⟩
  · rw [labSigmaEqLab W hq, labEqPow W _ valE2.1, valE2.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Real.log_mul (NeZero.ne _) (NeZero.ne _)]
    push_cast
    ring
  · rw [filterEqLab_2 W hq]
    fin_cases v
    · exact nested (ResGeo.indepIff.1 valE2).1 fun _ _ e => congrArg Prod.fst e
    · exact nested (PerfectRingCoprimeTwoLeftTheory.addGt2 valE2) fun _ _ e => congrArg (fun a => a.1 + a.2) e
    · exact nested (ResGeo.indepIff.1 valE2).2.1 fun _ _ e => congrArg Prod.snd e
/-- 以 2 + 2 * (l ^ 2 * Real.log q) / ρ 为上界。 -/ theorem distLeLog_3 {K : Type} [Field K] (W : GsGeo K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) (v : Fin 3) : dist (mat12 ρ (filterAux_4 W l q l₁ l₂ v)) (filterAux_4 W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  have loc : Loc (submodAux_226 q l₁ l₂ v) := ⟨_, dependsOnSubmod_3 v⟩
  rw [← ((labSigmaEqLog W l hq h).2 v).1, filterEqLab, labEqPow _ _ loc, dist_comm]
  exact distLePow_11 _ l loc hρ
/-- 以 9 / 2 * (l ^ 2 * Real.log q) 为上界。 -/ theorem evalEqLeLog {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] (W : GsGeo K) (l : ℝ≥0)
    {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (s : OnePoint K) :
    RMA.radius (evalE7 2 (onePt2 K) (filterAux_4 W l q l₁ l₂) s) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  rw [filterEqLab_2 W (by omega), PerfectRingCoprimeTwoLeftTheory.evalEqEqTri 2 W.mass]
  exact PerfectRingCoprimeTwoLeftTheory.triLeLog W l (by omega) ho (coordAux_6 (by omega) h)
/-- 逐步推得对数的比较关系。 -/ theorem massLeLog {A : AGG} {d : ArakDeg A} {C} (hA : d.NumMap C) (l : ℝ≥0) {q l₁ l₂ ρ : ℕ} (hq : 3 ≤ q)
    (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) : RMA.radius (suppMonomialD3 A.mass (onePt2 ℚ) (fun v => mat12 ρ (filterAux_4 A.toGsGeo l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  let P : Nat.Primes := ⟨2, Nat.prime_two⟩
  have red := massBound hA (y := fun v => mat12 ρ (filterAux_4 A.toGsGeo l q l₁ l₂ v))
    (fun v => filterEqLab A.toGsGeo v ▸ lab_5 hA ⟨_, dependsOnSubmod_3 v⟩) (fun v => supportMonomMatrix ρ _) P
  simp only [resEqMatrix_2, resEqFilter] at red
  have opTgt := (distBd22 P injectiveOnePoint (fun v => mat12 ρ (filterAux_4 (A.res P) l q l₁ l₂ v))
    (filterAux_4 (A.res P) l q l₁ l₂) (0 : AlgClosZMod P)).1.trans
    (Finset.sum_le_card_nsmul _ _ _ fun v _ => distLeLog_3 (A.res P) (by omega) h hρ v)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at opTgt
  have hLeSqrtOfSqLeEq_3 := Real.le_sqrt_of_sq_le (evalEqLeLog (K := AlgebraicClosure (ZMod 2)) (A.res P) l hq ho h (0 : AlgClosZMod P))
  exact red.trans ((dist_triangle _ _ 0).trans ((add_le_add opTgt hLeSqrtOfSqLeEq_3).trans_eq (add_comm _ _)))
end APF.Ultralimits
end
end

section -- P.M84723
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {A : AGG}
/-- 用suppMonomialD3定义 massOnePoint。 -/ abbrev massOnePoint (A : AGG) (y : Fin 3 → A.M.F) : A.M.F := suppMonomialD3 A.mass (onePt2 ℚ) y (0, 1)
/-- 用模整数环定义 resAux_9。 -/ abbrev resAux_9 (A : AGG) (P : Nat.Primes) (w : Fin 3 → (A.res P).M.F) : (A.res P).M.F :=
  evalE7 (K := AlgebraicClosure (ZMod P)) P (onePt2 _) w (0 : AlgebraicClosure (ZMod P))
/-- 用对数定义 logAux_66。 -/ def logAux_66 (d : ArakDeg A) (C : ℝ) (y : Fin 3 → A.M.F) (ρ : ℕ) : ℝ :=
  C * (3 * ρ + 1) ^ 2 * (∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)))
/-- 逐步推得 A.IsFinGenerated (massOnePoint A y) 等条件。 -/
theorem errBound_3 {d : ArakDeg A} {C : ℝ} (hA : d.NumMap C) {y : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, A.IsFinGenerated (y v)) (hρ : ∀ v, BinFm.IntStep (y v) ρ) :
    A.IsFinGenerated (massOnePoint A y) ∧ BinFm.IntStep (massOnePoint A y) (3 * ρ) ∧ d.D (massOnePoint A y) ≤ logAux_66 d C y ρ ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧ (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ logAux_66 d C y ρ) ∧
      ∀ P, dist (A.reduceFil P (massOnePoint A y)) (resAux_9 A P fun v => A.reduceFil P (y v)) ^ 2 ≤ 12 * ρ * err P := by
  obtain ⟨D, hg, rfl, hR⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hρ
  let E : AGG.SuppDeg A 3 := ⟨D, mat228, fun v => (hg v).trans (matrixEq_237 ℚ v), matrixEqOne_34, hf, 1, matLeOne⟩
  have dEqAdd : D.sumR = 3 * ρ := by simp [BinFm.Data.sumR, hR]
  have e : massOnePoint A D.z = (D.h A.mass).fiber (atTopElim (0, 1)) := by
    rw [show atTopElim (0, 1) = (0, 1) by simp [atTopElim]]
    exact oneSmulEq_2 _ D hg (valueNeZero_108 ℚ)
  have eβ : d.log14 C E (0, 1) = logAux_66 d C D.z ρ := by
    simp [ArakDeg.log14, logAux_66, E, dEqAdd, ht]
  obtain ⟨fin, hD, err, h0, hs, hd⟩ := hA.node E (0, 1) isCoprime_one_right
  rw [eβ] at hD hs
  refine ⟨e ▸ fin, ?_, e ▸ hD, err, h0, hs, fun P => ?_⟩
  · rw [massOnePoint, oneSmulEq_2 _ D hg (valueNeZero_108 ℚ), ← dEqAdd]
    exact D.oneInfty (valueNeZero_108 ℚ)
  · obtain ⟨D', hg', hz', hR'⟩ := equivFinE (M := (A.res P).M) injectiveOnePoint (ρ := fun _ => ρ)
      fun v => AGG.suppRes P (hρ v)
    have h := hd P D' ⟨fun v => (hg' v).trans (matrixEq_237 _ v), fun v => congrFun hz' v, hR'.trans hR.symm⟩
    have e' : (resAux_9 A P fun v => A.reduceFil P (D.z v)) = (D'.h (A.res P).mass).fiber (((0 : ℤ) : AlgClosZMod P), ((1 : ℤ) : AlgClosZMod P)) := by
      rw [Int.cast_zero, Int.cast_one, ← oneSmulEq_2 _ D' hg' (valueNeZero_108 _), hz']
      exact evalEqMonomial (A.res P).mass P injectiveOnePoint (fun v => ⟨ρ, AGG.suppRes P (hρ v)⟩) _
    rw [e, e']
    refine h.trans_eq ?_
    change 4 * (D.sumR : ℝ) * _ = _
    rw [dEqAdd]
    push_cast
    ring
/-- 逐点验证massOnePoint的等式。 -/ theorem dBoxGt {y f : Fin 3 → A.M.F} {ρ : ℕ} (hy : ∀ v, BinFm.IntStep (y v) ρ) (hf : ∀ v, BinFm.IntStep (f v) ρ)
    {I I' : Finset MAI} (hI' : Disjoint I I')
    (wyA : ∀ v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) Unit ((y v).step a))
    (wf : ∀ v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I') Unit ((f v).step a)) :
    massOnePoint A (fun v => (APF.RMA.box (y v) (f v))) = (APF.RMA.box (massOnePoint A y) (massOnePoint A f)) := by
  obtain ⟨D'', hAlgIndependentEqBy, complexAux_12, -⟩ := equivFinE (M := A.M) injectiveOnePoint fun v => (hy v).box (hf v)
  obtain ⟨D, hg, rfl, -⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hy
  obtain ⟨D', hg', rfl, -⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hf
  rw [← complexAux_12, massOnePoint, massOnePoint, massOnePoint, oneSmulEq_2 _ D hg (valueNeZero_108 ℚ), oneSmulEq_2 _ D' hg' (valueNeZero_108 ℚ),
    oneSmulEq_2 _ D'' hAlgIndependentEqBy (valueNeZero_108 ℚ)]
  exact A.eEqMass D D' D'' I I' hI' wyA wf ⟨funext fun v => (hg' v).trans (hg v).symm,
    funext fun v => (hAlgIndependentEqBy v).trans (hg v).symm⟩ (congrFun complexAux_12) _ (valueNeZero_108 ℚ)
/-- 给出 ∑ v, RMA.cPair (f v) u 的上界。 -/ theorem matrixBound_76 {f : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, BinFm.IntStep (f v) ρ) (u : A.M.F) :
    ∑ v, RMA.cPair (f v) u ≤ RMA.cPair (massOnePoint A f) u := by
  obtain ⟨D, hg, rfl, -⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hf
  rw [massOnePoint, oneSmulEq_2 _ D hg (valueNeZero_108 ℚ)]
  exact BinFm.aId D _ (valueNeZero_108 ℚ) u
end APF.Ultralimits
end
end

section -- P.M27851
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {A : AGG} {q l₁ l₂ ρ : ℕ} {l : ℝ≥0}
variable (A) in
/-- 用mat12定义 finiteTypeEqSpec。 -/ abbrev finiteTypeEqSpec (l : ℝ≥0) (q l₁ l₂ ρ : ℕ) (v : Fin 3) : A.M.F := mat12 ρ (filterAux_4 A.toGsGeo l q l₁ l₂ v)
/-- 以 2 + 2 * (l ^ 2 * Real.log q) / ρ 为上界。 -/ theorem distLeLog_4 (hq : 2 ≤ q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (finiteTypeEqSpec A l q l₁ l₂ ρ v) (filterAux_4 A.toGsGeo l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := distLeLog_3 _ hq h hρ v
/-- 逐步推得对数的比较关系。 -/ theorem distLeLog_5 {d : ArakDeg A} {C : ℝ} (hA : d.NumMap C) (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) {δ : ℝ} (hδ : 2 + 2 * (l ^ 2 * Real.log q) / ρ ≤ δ) : dist (massOnePoint A (finiteTypeEqSpec A l q l₁ l₂ ρ)) (labSigma A.toGsGeo l q l₁ l₂) ^ 2 ≤
      12 * δ * √(9 / 2 * (l ^ 2 * Real.log q)) + 9 * δ ^ 2 := by
  obtain ⟨hs, hvAux⟩ := labSigmaEqLog A.toGsGeo l (by omega : 2 ≤ q) h
  set u := labSigma A.toGsGeo l q l₁ l₂
  have up : RMA.radius (massOnePoint A (finiteTypeEqSpec A l q l₁ l₂ ρ)) ≤ RMA.radius u + 3 * δ := by
    have := massLeLog hA l hq ho h hρ
    rw [← hs, Real.sqrt_sq (valNN u)] at this
    exact this.trans (by linarith)
  have one : ∀ v, 3 / 2 * (l ^ 2 * Real.log q) - RMA.radius u * δ ≤ RMA.cPair (finiteTypeEqSpec A l q l₁ l₂ ρ v) u := fun v => by
    have h₁ := matLeDist u (filterAux_4 A.toGsGeo l q l₁ l₂ v) (finiteTypeEqSpec A l q l₁ l₂ ρ v)
    have h₂ := mul_le_mul_of_nonneg_left ((distLeLog_4 (A := A) (l := l) (by omega : 2 ≤ q) h hρ v).trans hδ) (valNN u)
    rw [RMA.matE u, RMA.matE u, (hvAux v).2, dist_comm] at h₁
    linarith
  have low := matrixBound_76 (f := finiteTypeEqSpec A l q l₁ l₂ ρ) (fun v => supportMonomMatrix ρ _) u
  rw [Fin.sum_univ_three] at low
  rw [← hs, Real.sqrt_sq (valNN u), intIoi]
  have := pow_le_pow_left₀ (valNN _) up 2
  nlinarith [one 0, one 1, one 2]
/-- 用线性估计证明距离的比较关系。 -/ theorem distBound_139 (P : Nat.Primes) {y f f' : Fin 3 → A.M.F} {u : A.M.F} {w : Fin 3 → (A.res P).M.F} {δ : ℝ}
    (add : massOnePoint A (fun v => (APF.RMA.box (y v) (f v))) = (APF.RMA.box (massOnePoint A y) (massOnePoint A f))) (hδ : ∀ v, dist (f v) (f' v) ≤ δ)
    (h₁ : ∀ v, dist (A.reduceFil P (APF.RMA.box (y v) (f v))) (APF.RMA.box (A.reduceFil P (y v)) (A.reduceFil P (f v))) ≤ 1)
    (h₂ : dist (A.reduceFil P (massOnePoint A fun v => (APF.RMA.box (y v) (f v)))) (resAux_9 A P fun v => A.reduceFil P (APF.RMA.box (y v) (f v))) ≤ 1)
    (h₃ : dist (A.reduceFil P (APF.RMA.box (massOnePoint A y) (massOnePoint A f))) (APF.RMA.box (A.reduceFil P (massOnePoint A y)) (A.reduceFil P (massOnePoint A f))) ≤ 1)
    (h₄ : dist (A.reduceFil P (massOnePoint A y)) (resAux_9 A P fun v => A.reduceFil P (y v)) ≤ 1) :
    dist (resAux_9 A P fun v => (APF.RMA.box (w v) (A.reduceFil P (f' v)))) (APF.RMA.box (resAux_9 A P w) (A.reduceFil P u)) ≤
      2 * ∑ v, dist (A.reduceFil P (y v)) (w v) + (6 + 3 * δ + dist (massOnePoint A f) u) := by
  have red : ∀ x x', dist (A.reduceFil P x) (A.reduceFil P x') ≤ dist x x' := fun x x' => by
    simpa using (AGG.distBd3 P).dist_le_mul x x'
  have evalBd : ∀ z z', dist (resAux_9 A P z) (resAux_9 A P z') ≤ ∑ v, dist (z v) (z' v) := fun z z' =>
    (distBd22 P injectiveOnePoint z z' _).1
  have lab : ∀ v, dist (A.reduceFil P (APF.RMA.box (y v) (f v))) (APF.RMA.box (w v) (A.reduceFil P (f' v))) ≤
      dist (A.reduceFil P (y v)) (w v) + (1 + δ) := fun v => by
    have := dist_triangle (A.reduceFil P (APF.RMA.box (y v) (f v))) (APF.RMA.box (A.reduceFil P (y v)) (A.reduceFil P (f v))) (APF.RMA.box (w v) (A.reduceFil P (f' v)))
    linarith [distBd (A.reduceFil P (y v)) (A.reduceFil P (f v)) (w v) (A.reduceFil P (f' v)), red (f v) (f' v), hδ v, h₁ v]
  have s₁ := evalBd (fun v => A.reduceFil P (APF.RMA.box (y v) (f v))) fun v => (APF.RMA.box (w v) (A.reduceFil P (f' v)))
  have s₂ := evalBd (fun v => A.reduceFil P (y v)) w
  have s₃ := distBd (A.reduceFil P (massOnePoint A y)) (A.reduceFil P (massOnePoint A f)) (resAux_9 A P w) (A.reduceFil P u)
  have s₄ := dist_triangle (A.reduceFil P (massOnePoint A y)) (resAux_9 A P fun v => A.reduceFil P (y v)) (resAux_9 A P w)
  have s₅ := dist_triangle4 (resAux_9 A P fun v => (APF.RMA.box (w v) (A.reduceFil P (f' v)))) (A.reduceFil P (APF.RMA.box (massOnePoint A y) (massOnePoint A f)))
    (APF.RMA.box (A.reduceFil P (massOnePoint A y)) (A.reduceFil P (massOnePoint A f))) (APF.RMA.box (resAux_9 A P w) (A.reduceFil P u))
  have s₆ := dist_triangle_left (resAux_9 A P fun v => (APF.RMA.box (w v) (A.reduceFil P (f' v)))) (A.reduceFil P (APF.RMA.box (massOnePoint A y) (massOnePoint A f)))
    (resAux_9 A P fun v => A.reduceFil P (APF.RMA.box (y v) (f v)))
  rw [add, dist_comm] at h₂
  rw [Fin.sum_univ_three] at s₁ s₂ ⊢
  linarith [lab 0, lab 1, lab 2, red (massOnePoint A f) u]
end APF.Ultralimits
end
end

section -- P.M73236
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace UFTopUnif
variable (R : UFTopUnif)
/-- 以 R.J i ^ (1 / 20 : ℝ) 定义此量。 -/ def sumEv (i : ℕ) : ℝ := R.J i ^ (1 / 20 : ℝ)
/-- 以 ⌈R.sumEv i ^ 3⌉₊ 定义此量。 -/ def matZMod (i : ℕ) : ℕ := ⌈R.sumEv i ^ 3⌉₊
/-- 证明 c ≤ R.sumEv i。 -/ theorem cBound_7 (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ R.sumEv i :=
  ((tendsto_rpow_atTop (by norm_num)).comp tendstoFilter).eventually_ge_atTop c
/-- 改写后证明 R.J i = R.sumEv i ^ 20 等条件。 -/ theorem powEq_142 : ∀ᶠ i in (R.U : Filter ℕ), R.J i = R.sumEv i ^ 20 ∧ R.J i ^ (1 / 10 : ℝ) = R.sumEv i ^ 2 := by
  filter_upwards [tendstoFilter.eventually_ge_atTop 0] with i h
  constructor
  · rw [sumEv, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
  · rw [sumEv, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
/-- 逐步推得 1 ≤ R.matZMod i 等条件。 -/
theorem oneLeMatrixZMod : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.matZMod i ∧ R.sumEv i ^ 3 ≤ R.matZMod i ∧ (R.matZMod i : ℝ) ≤ 2 * R.sumEv i ^ 3 := by
  filter_upwards [R.cBound_7 1] with i h
  have h₁ : 1 ≤ R.sumEv i ^ 3 := one_le_pow₀ h
  exact ⟨Nat.one_le_ceil_iff.2 (by linarith), Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩
end UFTopUnif
/-- 利用单调性证明 c * t ^ a ≤ t ^ b。 -/ theorem powBoundAux_25 {c t : ℝ} {a b : ℕ} (hc : c ≤ t) (ht : 1 ≤ t) (hab : a < b) : c * t ^ a ≤ t ^ b :=
  calc c * t ^ a ≤ t * t ^ a := by gcongr
    _ = t ^ (a + 1) := by ring
    _ ≤ t ^ b := pow_le_pow_right₀ ht hab
/-- 利用单调性证明 logAux_66 d C y ρ ≤ t ^ 60。 -/ theorem powBoundAux_603 {A : AGG} {d : ArakDeg A} {C t : ℝ} (hC : 0 ≤ C) {y : Fin 3 → A.M.F} {ρ : ℕ} (ht : 13 ≤ t)
    (hCt : 5 * C ≤ t) (hρ : (ρ : ℝ) ≤ 4 * t ^ 3) (hD : ∀ v, d.D (y v) ≤ t ^ 24) : logAux_66 d C y ρ ≤ t ^ 60 := by
  have t1 : 1 ≤ t := by linarith
  have r : (3 * ρ + 1 : ℝ) ≤ t ^ 4 := by
    have := powBoundAux_25 ht t1 (by norm_num : 3 < 4)
    linarith [one_le_pow₀ (n := 3) t1]
  have logAbs : Real.log (2 * (3 * ρ + 1)) ≤ 2 * t ^ 4 := (Real.log_le_self (by positivity)).trans (by linarith)
  have wEq_5 : 0 ≤ Real.log (2 * (3 * ρ + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ρ])
  have inner : ∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ 5 * t ^ 24 := by
    have : (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ (t ^ 4) ^ 2 * (2 * t ^ 4) := by gcongr
    have := pow_le_pow_right₀ t1 (by norm_num : 12 ≤ 24)
    rw [Fin.sum_univ_three]
    linarith [hD 0, hD 1, hD 2]
  calc logAux_66 d C y ρ ≤ C * (3 * ρ + 1) ^ 2 * (5 * t ^ 24) := mul_le_mul_of_nonneg_left inner (by positivity)
    _ ≤ C * (t ^ 4) ^ 2 * (5 * t ^ 24) := by gcongr
    _ = 5 * C * t ^ 32 := by ring
    _ ≤ t ^ 60 := powBoundAux_25 hCt t1 (by norm_num)
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 证明 Real.log (R.J i) ≤ S.lam i 等条件。 -/ theorem logLeLam_2 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (R.J i) ≤ S.lam i ∧ (S.lam i : ℝ) ≤ R.sumEv i :=
  (S.powBd15.and S.lamLeExp).filter_mono R.hU
/-- 证明极限的等式。 -/ theorem tendstoGtLam_11 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.tendstoGtLam_2).mono_left R.hU
/-- 要求 S.A.IsFinGenerated (y i) 等条件。 -/ def SubmodCond_8 (k : ℕ) (y : ℕ → S.A.M.F) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) (k * R.matZMod i) ∧ S.d.D (y i) ≤ R.sumEv i ^ (22 + k)
variable {S} {y z : ℕ → S.A.M.F}
/-- 利用单调性证明 S.SubmodCond_8 1 y。 -/ theorem submodCond_7 (h : S.IntLog y) : S.SubmodCond_8 1 y := by
  obtain ⟨ρ, hρ, hO⟩ := h.range
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨c', hc'⟩ := h.height.bound
  filter_upwards [hc, hc', R.cBound_7 c, R.cBound_7 (max c' 0), R.cBound_7 1, R.powEq_142, R.oneLeMatrixZMod, S.logLeLam_2] with
    i hc hc' algMap3 hcAux_4 t1 ⟨e₁, e₂⟩ ⟨_, r, _⟩ ⟨_, hl⟩
  refine ⟨h.fin i, (hρ i).mono ?_, ?_⟩
  · rw [e₂, Real.norm_natCast, Real.norm_of_nonneg (by positivity)] at hc
    have := hc.trans ((powBoundAux_25 algMap3 t1 (by norm_num)).trans r)
    rw [one_mul]
    exact_mod_cast this
  · rw [e₁, Real.norm_of_nonneg (r := _ * _) (by positivity)] at hc'
    calc S.d.D (y i) ≤ c' * (S.lam i ^ 2 * R.sumEv i ^ 20) := (le_abs_self _).trans hc'
      _ ≤ max c' 0 * (R.sumEv i ^ 2 * R.sumEv i ^ 20) := by gcongr; exact le_max_left _ _
      _ = max c' 0 * R.sumEv i ^ 22 := by ring
      _ ≤ _ := powBoundAux_25 hcAux_4 t1 (by norm_num)
/-- 利用单调性证明S.SubmodCond_8的等式。 -/
theorem SubmodCond_8.box (h : S.SubmodCond_8 1 y) (h' : S.SubmodCond_8 1 z) : S.SubmodCond_8 2 fun i => (APF.RMA.box (y i) (z i)) := by
  filter_upwards [h, h', R.cBound_7 (2 + 8 * S.c₀), R.cBound_7 1, R.oneLeMatrixZMod] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ algMap3 t1
    ⟨r₁, _, r₂⟩
  rw [one_mul] at r r'
  refine ⟨f.box f', two_mul (R.matZMod i) ▸ r.box r', ?_⟩
  have box := S.d.logBd30 (AGG.CharZeroInj.triv S.A) S.hA.box one_pos (by exact_mod_cast r₁) f f'
    (suppMonomialIff.2 r) (suppMonomialIff.2 r')
  simp only [ArakDeg.trivE, div_one] at box
  have c0 := S.hA.nonneg
  have logAbs : Real.log (2 * R.matZMod i) ≤ 4 * R.sumEv i ^ 3 := (Real.log_le_self (by positivity)).trans (by linarith)
  calc S.d.D (APF.RMA.box (y i) (z i)) ≤ R.sumEv i ^ 23 + R.sumEv i ^ 23 + S.c₀ * (2 * R.sumEv i ^ 3) * (4 * R.sumEv i ^ 3) := by
        refine box.trans (add_le_add (add_le_add hD hD') ?_)
        refine (mul_le_mul_of_nonneg_left logAbs (by positivity)).trans ?_
        gcongr
    _ = 2 * R.sumEv i ^ 23 + 8 * S.c₀ * R.sumEv i ^ 6 := by ring
    _ ≤ 2 * R.sumEv i ^ 23 + 8 * S.c₀ * R.sumEv i ^ 23 := by gcongr; norm_num
    _ = (2 + 8 * S.c₀) * R.sumEv i ^ 23 := by ring
    _ ≤ _ := powBoundAux_25 algMap3 t1 (by norm_num)
/-- 以 1 为上界。 -/ theorem distLeOne_3 (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) (3 * R.matZMod i) ∧
      S.d.D (y i) ≤ R.sumEv i ^ 60)
    (h' : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (z i) ∧ BinFm.IntStep (z i) (3 * R.matZMod i) ∧ S.d.D (z i) ≤ R.sumEv i ^ 60) :
    ∀ᶠ p in R.filterPrimes, dist (S.A.reduceFil p.2 (APF.RMA.box (y p.1) (z p.1))) (APF.RMA.box (S.A.reduceFil p.2 (y p.1)) (S.A.reduceFil p.2 (z p.1))) ≤ 1 := by
  refine (scalarColumnImageLeDist (ρ := fun i => 3 * R.matZMod i) ?_).mono fun p hp => hp.2
  filter_upwards [h, h', R.cBound_7 6, R.powEq_142, R.oneLeMatrixZMod] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ powBd10 ⟨e, _⟩ ⟨r₁, _, r₂⟩
  have e' : R.J i ^ 3 = R.sumEv i ^ 60 := by rw [e]; ring
  refine ⟨f, f', r, r', by omega, ?_, hD.trans_eq e'.symm, hD'.trans_eq e'.symm⟩
  have := powBoundAux_25 powBd10 (by linarith) (by norm_num : 3 < 20)
  push_cast
  linarith
/-- 逐步推得 S.A.IsFinGenerated (y i) 等条件。 -/
theorem SubmodCond_8.tendstoGtCompletion_2 (h : S.SubmodCond_8 1 y) : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) (3 * R.matZMod i) ∧
    S.d.D (y i) ≤ R.sumEv i ^ 60 := by
  filter_upwards [h, R.cBound_7 1] with i ⟨f, r, hD⟩ t1
  exact ⟨f, r.mono (by omega), hD.trans (pow_le_pow_right₀ t1 (by norm_num))⟩
/-- 利用单调性证明距离的比较关系。 -/ theorem filterLeOne {k : ℕ} (hk : k ≤ 2) {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.SubmodCond_8 k (y v)) :
    (∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (massOnePoint S.A (y · i)) ∧ BinFm.IntStep (massOnePoint S.A (y · i)) (3 * (k * R.matZMod i)) ∧
      S.d.D (massOnePoint S.A (y · i)) ≤ R.sumEv i ^ 60) ∧
    ∀ᶠ p in R.filterPrimes, dist (S.A.reduceFil p.2 (massOnePoint S.A (y · p.1))) (resAux_9 S.A p.2 fun v => S.A.reduceFil p.2 (y v p.1)) ≤ 1 := by
  have range : ∀ᶠ i in (R.U : Filter ℕ), ((k * R.matZMod i : ℕ) : ℝ) ≤ 4 * R.sumEv i ^ 3 := by
    filter_upwards [R.oneLeMatrixZMod] with i ⟨_, _, r⟩
    have : (k : ℝ) * R.matZMod i ≤ 2 * R.matZMod i := by gcongr; exact_mod_cast hk
    push_cast
    linarith
  have β : ∀ᶠ i in (R.U : Filter ℕ), logAux_66 S.d S.c₀ (y · i) (k * R.matZMod i) ≤ R.sumEv i ^ 60 := by
    filter_upwards [eventually_all.2 h, range, R.cBound_7 13, R.cBound_7 (5 * S.c₀)] with i h r t₁ t₂
    exact powBoundAux_603 S.hA.nonneg t₁ t₂ r fun v => (h v).2.2.trans (pow_le_pow_right₀ (by linarith) (by omega))
  have node := (eventually_all.2 h).mono fun i h => errBound_3 S.hA (fun v => (h v).1) fun v => (h v).2.1
  refine ⟨?_, ?_⟩
  · filter_upwards [node, β] with i h β using ⟨h.1, h.2.1, h.2.2.1.trans β⟩
  obtain ⟨err, hErrBd⟩ := (node.mono fun i h => h.2.2.2).choice
  have small := R.powBoundAux_58 err (hErrBd.mono fun i h => h.1) (by
    filter_upwards [hErrBd, β, R.cBound_7 1, R.powEq_142] with i h β t1 ⟨e, _⟩ s
    rw [e, ← pow_mul]
    exact (h.2.1 s).trans (β.trans (pow_le_pow_right₀ t1 (by norm_num))))
  filter_upwards [small, R.tendstoFilterPrimes.eventually (hErrBd.and (range.and ((R.cBound_7 48).and R.powEq_142)))] with
    p hp ⟨h, r, t, e, _⟩
  have evalEqAbove : 0 < R.sumEv p.1 := by linarith
  refine pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero |>.1 ((h.2.2 p.2).trans ?_)
  calc 12 * ((k * R.matZMod p.1 : ℕ) : ℝ) * err p.1 p.2 ≤ 12 * (4 * R.sumEv p.1 ^ 3) * (1 / R.J p.1 ^ 2) := by
        gcongr; exact h.1 _
    _ = 48 * R.sumEv p.1 ^ 3 / R.sumEv p.1 ^ 40 := by rw [e]; ring
    _ ≤ 1 := (div_le_one (by positivity)).2 (powBoundAux_25 t (by linarith) (by norm_num))
variable (S) in
/-- 证明c的等式。 -/ theorem filterPrimesEq (c : ℝ) : (fun _ => c) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (S.tendstoGtLam_11.comp R.tendstoFilterPrimes)))
/-- 化简后得到 S.SuccH w w'。 -/ theorem isBigOOfBound {w w' : S.TorH} (h : ∀ᶠ p in R.filterPrimes, dist (w p) (w' p) ≤ 1) : S.SuccH w w' :=
  (IsBigO.of_bound 1 (h.mono fun p hp => by simpa using hp)).trans_isLittleO (S.filterPrimesEq 1)
/-- 求出 S.triA (y 0) (y 1) (y 2) 的等价表达式。 -/ theorem triE (y : Fin 3 → S.A.M.F) : S.triA (y 0) (y 1) (y 2) = massOnePoint S.A y := by
  rw [triA]
  congr
  funext v
  fin_cases v <;> rfl
end IndepH
end APF.Ultralimits
end
end

section -- P.M37323
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.NatLtLtMul
open ResGeo
section LocU
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
/-- 证明 LocU fun ω => e (E ω)。 -/ theorem smIndep {E : MSS → Γ} (h : LocU E) (e : Γ ≃ Δ) : LocU fun ω => e (E ω) := h.comp (uniqueSymmApply e)
/-- 证明 LocU fun ω (_ : Unit) => E ω。 -/ theorem singleSumEqSingleGt {E : MSS → Γ} (h : LocU E) : LocU fun ω (_ : Unit) => E ω :=
  smIndep h (Equiv.funUnique Unit Γ).symm
/-- 给出 (LocU fun ω α => E α ω) 的充要条件。 -/ theorem coordGt2 {E : Fin 2 → MSS → Γ} : (LocU fun ω α => E α ω) ↔ LocU (pairV (E 0) (E 1)) := by
  refine ⟨fun h => smIndep h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert smIndep h (finTwoArrowEquiv Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl
/-- 证明 LocU (pairV (fun ω => A ω + B ω) B)。 -/ theorem addGt2 [AddCommGroup Γ] {A B : MSS → Γ} (h : LocU (pairV A B)) : LocU (pairV (fun ω => A ω + B ω) B) := by
  obtain ⟨hA, hB, hi⟩ := indepIff.1 h
  obtain ⟨h₁, h₂⟩ := hi.mvPDvdEval hA fun b => Equiv.addRight b
  exact indepIff.2 ⟨h₁, hB, h₂⟩
/-- 给出 eventProb (fun ω => E ω ∈ A) 的上界。 -/ theorem cardBound_28 {E : MSS → Γ} (h : LocU E) (A : Finset Γ) :
    eventProb (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  have e : {ω | E ω ∈ A} = ⋃ c ∈ A, {ω | E ω = c} := by ext ω; simp
  have one : ∀ c, prodMes.real {ω | E ω = c} = 1 / Fintype.card Γ := h.2
  rw [eventProb, e]
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  simp [one, div_eq_mul_inv]
end LocU
/-- 证明 eventProb A 非负。 -/ theorem valNonneg6 (A : MSS → Prop) : 0 ≤ eventProb A := measureReal_nonneg
/-- 证明 eventProb A ≤ eventProb A'。 -/ theorem mesSmLe {A A' : MSS → Prop} (h : ∀ ω, A ω → A' ω) : eventProb A ≤ eventProb A' := measureReal_mono h
/-- 以 Real.log 2 为上界。 -/ theorem subLeLog_3 {S : MSS → ℕ} (h : Loc S) {q : ℕ} (hS : ∀ ω, S ω < 2 * q) :
    H S - H (fun ω => S ω % q) ≤ Real.log 2 := by
  have hLocEq_63 : Loc fun ω => S ω % q := h.comp (· % q)
  have locGt : Loc fun ω => ((S ω / q : ℕ) : ZMod 2) := h.comp fun s => ((s / q : ℕ) : ZMod 2)
  have h₁ : H S ≤ H (pairV (fun ω => S ω % q) fun ω => ((S ω / q : ℕ) : ZMod 2)) := logBdLe (hLocEq_63.evalEqZero locGt) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      have small : ∀ ω, S ω / q % 2 = S ω / q := fun ω =>
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS ω))
      rw [ZMod.natCast_eq_natCast_iff', small, small] at e₂
      rw [← Nat.div_add_mod (S ω) q, ← Nat.div_add_mod (S ω') q, e₂, show S ω % q = S ω' % q from e₁]
  have h₂ := addBd24 hLocEq_63 locGt
  have h₃ := logBd28 locGt
  rw [ZMod.card, Nat.cast_ofNat] at h₃
  linarith
/-- 给出 Real.binEntropy π + π * a 的上界。 -/ theorem powLeBinEntropy {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b := (add_le_add) (Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans h, by linarith⟩ h)
    (mul_le_mul h hab ha (h0.trans h))
/-- 证明 sigmaAux q l ω < q。 -/ theorem sigmaLtQ {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : MSS) : sigmaAux q l ω < q :=
  (ω (coordIdx q l)).2.trans_eq (Nat.sub_add_cancel hq)
/-- 用模整数环定义 zMod_115。 -/ def zMod_115 (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun y := (y : ℕ)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext (ZMod.val_cast_of_lt y.2)
/-- 以 ⟨sigmaAux q l ω, sigmaLtQ hq l ω⟩ 定义此量。 -/ def wfDvdComap {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : MSS) : Fin q := ⟨sigmaAux q l ω, sigmaLtQ hq l ω⟩
/-- 利用外延性证明关于LocU的断言。 -/ theorem neZeroInj {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) : LocU (pairV (wfDvdComap hq l₁) (wfDvdComap hq l₂)) := by
  have : NeZero q := ⟨by omega⟩
  have inj : Function.Injective ![l₁, l₂] := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have he : ∀ l ω, zMod_115 q (coordVar q l ω) = wfDvdComap hq l ω := fun l ω => Fin.ext (ZMod.val_cast_of_lt (sigmaLtQ hq l ω))
  have := smIndep (coordGt2.1 (coordGt hq ⟨_, inj⟩)) ((zMod_115 q).prodCongr (zMod_115 q))
  simpa [he] using this
/-- 根据条件分段定义 zModInr。 -/ def zModInr {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]
/-- 用反证法证明 Fin M, LocU (pairV Y Z) 等条件。 -/ theorem pderivEqAeval {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : MSS → Γ} {X : MSS → Fin q}
    {Z : MSS → Δ} (hu : LocU (pairV X Z)) (hi : Indep E (pairV X Z)) :
    ∃ Y : MSS → Fin M, LocU (pairV Y Z) ∧ Indep E (pairV Y Z) ∧ eventProb (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨U, hU, hIndepEqAlgIndependent⟩ := isRatLeSqrt (Fin M) (hi.1.evalEqZero hu.1)
  have h₁ : LocU (pairV U (pairV X Z)) := indepIff.2 ⟨hU, hu, hIndepEqAlgIndependent.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e⟩
  let e : Fin M × Fin q × Δ ≃ (Fin M × Δ) × Fin q :=
    (Equiv.prodAssoc _ _ _).symm.trans (((Equiv.prodComm _ _).trans (zModInr h)).prodCongr (Equiv.refl Δ)) |>.trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
        (Equiv.prodAssoc _ _ _).symm))
  refine ⟨fun ω => (zModInr h (X ω, U ω)).1, ?_, ?_, ?_⟩
  · exact (indepIff (E' := fun ω => (zModInr h (X ω, U ω)).2).1 (smIndep h₁ e)).1
  · refine (hIndepEqAlgIndependent.elimA hi).2.mono (fun _ _ e => e) fun ω ω' e => ?_
    simp only [pairV, Prod.mk.injEq] at e ⊢
    exact ⟨by rw [e.1, e.2.1], e.2.2⟩
  · have hX := (indepIff.1 hu).1
    refine (mesSmLe fun ω hω => ?_).trans ((cardBound_28 hX (Finset.univ.filter fun x => M ≤ (x : ℕ))).trans ?_)
    · rw [Finset.mem_filter_univ]
      by_contra hx
      exact hω (by simp [zModInr, not_le.1 hx])
    · rw [Fintype.card_fin, ← Nat.card_Ico]
      gcongr
      exact Finset.card_le_card_of_injOn Fin.val (fun x hx => by simpa using hx) Fin.val_injective.injOn
/-- 利用单调性证明 ℕ, (∀ ω, Y ω < q) 等条件。 -/ theorem flatLeCard {Γ : Type} {N q l₁ l₂ : ℕ} [NeZero N] (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hN : N ≤ q) {E : MSS → Γ}
    (hi : Indep E (pairV (sigmaAux q l₁) (sigmaAux q l₂))) : ∃ Y : MSS → ℕ, (∀ ω, Y ω < q) ∧ LocU (fun ω => (Y ω : ZMod N)) ∧
      Indep (fun ω => (Y ω : ZMod N)) (pairV (fun ω => Y ω / N) (sigmaAux q l₂)) ∧ Indep E (pairV Y (sigmaAux q l₂)) ∧
      eventProb (fun ω => sigmaAux q l₁ ω ≠ Y ω) ≤ N / q := by
  have inlInr := NeZero.pos N
  obtain ⟨Y, hu, hY, opTgt⟩ := pderivEqAeval (M := q / N * N) (Nat.mul_pos (Nat.div_pos hN inlInr) inlInr)
    (Nat.div_mul_le_self q N) (neZeroInj hq hl) (hi.mono (fun _ _ e => e) fun ω ω' e => by
      simp only [pairV, Prod.mk.injEq, wfDvdComap, Fin.mk.injEq] at e ⊢
      exact e)
  let e : Fin (q / N * N) × Fin q ≃ ZMod N × Fin (q / N) × Fin q := ((finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
      ((zMod_115 N).symm.prodCongr (Equiv.refl _)))).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have res : ∀ ω, (zMod_115 N).symm (Y ω).modNat = ((Y ω : ℕ) : ZMod N) := fun ω => ZMod.natCast_mod _ N
  obtain ⟨h₁, -, h₂⟩ := (indepIff (E := fun ω => (zMod_115 N).symm (Y ω).modNat)
    (E' := pairV (fun ω => (Y ω).divNat) (wfDvdComap hq l₂))).1 (smIndep hu e)
  simp only [res] at h₁ h₂
  refine ⟨fun ω => Y ω, fun ω => (Y ω).2.trans_le (Nat.div_mul_le_self q N), h₁,
    h₂.mono (fun _ _ e => e) fun ω ω' e => ?_, hY.mono (fun _ _ e => e) fun ω ω' e => ?_, opTgt.trans ?_⟩
  · simpa only [pairV, Prod.mk.injEq, wfDvdComap, Fin.ext_iff, Fin.coe_divNat] using e
  · simpa only [pairV, Prod.mk.injEq, wfDvdComap, Fin.ext_iff] using e
  · gcongr
    have := Nat.lt_div_mul_add (a := q) inlInr
    omega
end APF.Ultralimits.NatLtLtMul
end
end

section -- P.M35848
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.NatLtLtMul
open RMA ResGeo
section Weights
variable {n : ℕ} {σ : Type}
/-- 以 fun q => top n (t q.1) q.2 定义此量。 -/ def szpiroCount (n : ℕ) (t : σ → ℝ≥0) : σ × Fin n → ℝ≥0 := fun q => top n (t q.1) q.2
/-- 化简后得到和的等式。 -/ theorem topEqLast (t : ℝ≥0) (j : Fin (n + 1)) : top (n + 1) t j = if j = Fin.last n then t else 0 := by
  simp [top, Fin.ext_iff]
/-- 求出 szpiroCount n (s + t) 的等价表达式。 -/ theorem szpiroCountEq (s t : σ → ℝ≥0) : szpiroCount n (s + t) = szpiroCount n s + szpiroCount n t := by
  funext q
  simp only [szpiroCount, top, Pi.add_apply]
  split_ifs <;> simp
/-- 化简后得到 ∑ j, top n 1 j ≤ 1。 -/ theorem topLeOne : ∑ j, top n 1 j ≤ 1 := by
  cases n <;> simp [topEqLast]
/-- 化简后得到 eNNRealLeMetric n κ (top n 1) = n * κ。 -/ theorem topEqMul (κ : ℝ) : eNNRealLeMetric n κ (top n 1) = n * κ := by
  cases n <;> simp [eNNRealLeMetric, topEqLast, apply_ite NNReal.toReal]
/-- 化简后得到左端表达式等于 (∑ α, (s α : ℝ) * t α) * (n * κ)。 -/ theorem szpiroCountEqSum [Fintype σ] [DecidableEq σ] (κ : ℝ) (s t : σ → ℝ≥0) :
    ∑ x, ∑ y, (szpiroCount n s x : ℝ) * cardEqT σ n κ x y * szpiroCount n t y = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Fintype.sum_prod_type, szpiroCount, topEqLast, apply_ite NNReal.toReal, cardEqT, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp
    ring
end Weights
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {ζ : BotCases W n} {κ κ₁ : ℝ} {l : ℝ≥0}
/-- 给出 zeta 的逐点定义。 -/ def zeta (ζ : BotCases W n) (E : MSS → ZMod (p ^ n)) : W.M.F := ζ (fun _ : Unit => E) fun q => top n 1 q.2
omit [NeZero p] in
/-- 改写后证明 SmComb W Z (lab W c Z)。 -/ theorem lab_7 (c : ℝ≥0) {Δ : Type} {Z : MSS → Δ} (h : Loc Z) : SmComb W Z (lab W c Z) :=
  ⟨(topBot7 _).stepBd c fun t => FMS.sMem3 (.gen ⟨_, t, setoidKer h, rfl⟩), fun g hg => by rw [labEqZ W g c h, hg]⟩
omit [NeZero p] in
/-- 证明 SmComb W Z 0。 -/ theorem topBot_9 {Δ : Type} (Z : MSS → Δ) : SmComb W Z 0 := ⟨(topBot7 _).stepEqBot, fun g _ => valEqZero4 g⟩
variable (h : SmOnePt ζ κ κ₁ l)
include h
section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω)
include hE
/-- 改写后证明 ζ E 0 = 0。 -/ theorem valEqZero87 : ζ E 0 = 0 := by
  rw [← RMA.valEqZero3 (ζ E 0), ← h.smul E 0 0 hE, smul_zero]
/-- 改写后证明左端表达式等于 (∑ α, (s α : ℝ) * t α) * (n * κ)。 -/ theorem matrixEqSum_12 (s t : σ → ℝ≥0) :
    RMA.cPair (ζ E (szpiroCount n s)) (ζ E (szpiroCount n t)) = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  rw [h.gram E _ _ hE, szpiroCountEqSum]
/-- 求出 RMA.cPair (ζ E a) (ζ E (b + c)) 的等价表达式。 -/ theorem mat173 (a b c : σ × Fin n → ℝ≥0) :
    RMA.cPair (ζ E a) (ζ E (b + c)) = RMA.cPair (ζ E a) (ζ E b) + RMA.cPair (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
/-- 求出 ζ E (szpiroCount n (Pi.single α 1)) 的等价表达式。 -/ theorem szpiroCountEqZeta (α : σ) : ζ E (szpiroCount n (Pi.single α 1)) = zeta ζ (E α) := by
  rw [h.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => ?_]
  · exact congrArg (ζ _) (funext fun q => congrArg (top n · q.2) (Pi.single_eq_same α 1))
  · have : q.1 ≠ α := fun e => hq ⟨(), e.symm⟩
    simp [szpiroCount, top, this]
variable {Δ : Type} {Z : MSS → Δ} (hi : Indep (fun ω α => E α ω) Z) {y y' : W.M.F}
include hi
/-- 改写后证明左端表达式等于 RMA.cPair (ζ E a) (ζ E b) + RMA.cPair y y'。 -/ theorem matrixEq_287 (hy : SmComb W Z y) (hy' : SmComb W Z y') (a b : σ × Fin n → ℝ≥0) :
    RMA.cPair (APF.RMA.box (ζ E a) y) (APF.RMA.box (ζ E b) y') = RMA.cPair (ζ E a) (ζ E b) + RMA.cPair y y' := by
  have norm : ∀ a {y}, SmComb W Z y → RMA.radius (APF.RMA.box (ζ E a) y) ^ 2 = RMA.radius (ζ E a) ^ 2 + RMA.radius y ^ 2 := by
    intro a y hy
    have := h.prod E Z a 0 y 0 hE hi hy (topBot_9 Z)
    rwa [valEqZero87 h hE, boxEqTop] at this
  rw [RMA.cPair, RMA.cPair, RMA.cPair, norm a hy, norm b hy', h.prod E Z a b y y' hE hi hy hy']
  ring
/-- 改写后证明左端表达式等于 (APF.RMA.box (ζ E (a + b)) y)。 -/
theorem addEq_278 (hy : SmComb W Z y) (a b : σ × Fin n → ℝ≥0) : (APF.RMA.box (APF.RMA.box (ζ E a) y) (ζ E b)) = (APF.RMA.box (ζ E (a + b)) y) := by
  have left := fun a => matrixEq_287 h hE hi hy hy a
  have right := fun a b => matrixEq_287 h hE hi hy (topBot_9 Z) a b
  simp only [boxEqTop, matEqZero, add_zero] at right
  have add := mat173 h hE (a + b) a b
  have sq : RMA.radius (APF.RMA.box (APF.RMA.box (ζ E a) y) (ζ E b)) ^ 2 = RMA.radius (APF.RMA.box (ζ E (a + b)) y) ^ 2 := by
    rw [powEqMat, ← matEqPow, ← matEqPow (APF.RMA.box _ y), left, left, right, matEqPow (ζ E (a + b)), h.add E a b hE, powEqMat, matEqPow]
    ring
  refine (wId ((sq_le_sq₀ (valNN _) (valNN _)).1 sq.ge) (le_of_eq ?_)).symm
  rw [sq, ← matEqPow, left, left, right, add]
  ring
end Family
section One
variable {E : MSS → ZMod (p ^ n)} (hE : LocU E)
include hE
/-- 化简后得到 RMA.radius (zeta ζ E) ^ 2 = n * κ。 -/ theorem zetaEqMul : RMA.radius (zeta ζ E) ^ 2 = n * κ := by
  simpa [matEqPow] using! matrixEqSum_12 h (E := fun _ : Unit => E) (singleSumEqSingleGt hE) 1 1
/-- 改写后证明 RMA.radius (zeta ζ E) = √(n * κ)。 -/ theorem zetaEqMul_2 : RMA.radius (zeta ζ E) = √(n * κ) := by
  rw [← zetaEqMul h hE, Real.sqrt_sq (valNN _)]
/-- 证明 g • zeta ζ E = zeta ζ (moveVar g E)。 -/ theorem zetaEq (g : sgEquiv) : g • zeta ζ E = zeta ζ (moveVar g E) := h.zMod_5 _ _ g (singleSumEqSingleGt hE)
/-- 改写后证明 SmComb W Z (zeta ζ E)。 -/ theorem zetaAux_3 {Δ : Type} {Z : MSS → Δ} (hZImpl : DetBy E Z) : SmComb W Z (zeta ζ E) :=
  ⟨h.yMembership _ _ (singleSumEqSingleGt hE), StabFix.mono (fun g hg => by rw [zetaEq h hE, hg]) hZImpl⟩
/-- 证明左端表达式等于 (APF.RMA.box (zeta ζ E) (lab W l Z))。 -/ theorem zetaEq_3 {Δ : Type} {Z : MSS → Δ} (hi : Indep E Z) (f : Δ → ZMod (p ^ n)) :
    (APF.RMA.box (zeta ζ (fun ω => E ω + f (Z ω))) (lab W l Z)) = (APF.RMA.box (zeta ζ E) (lab W l Z)) := h.submoduleZMod_22 E Z f _ hE hi topLeOne
/-- 给出 dist (zeta ζ E) (zeta ζ E') 的上界。 -/ theorem distLeMul_36 {E' : MSS → ZMod (p ^ n)} (hEImpl : LocU E') :
    dist (zeta ζ E) (zeta ζ E') ≤ 4 * l * √(H fun ω => E ω - E' ω) := by
  refine (h.mod E E' _ hE hEImpl).trans ?_
  have : ((∑ j, top n 1 j : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast topLeOne
  gcongr
  exact mul_le_of_le_one_right l.2 this
/-- 求出 RMA.cPair (zeta ζ E) (lab W c (pairV E Z)) 的等价表达式。 -/ theorem matrixEqMul_31 {Δ : Type} {Z : MSS → Δ} (hi : Indep E Z) (c : ℝ≥0) :
    RMA.cPair (zeta ζ E) (lab W c (pairV E Z)) = c * (n * κ₁) := by
  have := h.submoduleZMod_45 E Z (fun q => top n 1 q.2) hE hi
  rw [lab, one_smul, topEqMul] at this
  rw [lab, matE2, ← this]
  rfl
end One
section Two
/-- 逐点验证左端表达式等于 ζ E (szpiroCount n 1)。 -/ theorem zetaEqSzpiroCount {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω) :
    (APF.RMA.box (zeta ζ (E 0)) (zeta ζ (E 1))) = ζ E (szpiroCount n 1) := by
  rw [← szpiroCountEqZeta h hE, ← szpiroCountEqZeta h hE, ← h.add E _ _ hE, ← szpiroCountEq]
  congr 2
  funext α
  fin_cases α <;> simp
/-- 逐点验证左端表达式等于 (APF.RMA.box (zeta ζ A) (zeta ζ B))。 -/ theorem zetaEq_2 {A B : MSS → ZMod (p ^ n)} (hu : LocU (pairV A B)) :
    (APF.RMA.box (zeta ζ (fun ω => A ω + B ω)) (zeta ζ B)) = (APF.RMA.box (zeta ζ A) (zeta ζ B)) := by
  have h₁ : LocU fun ω α => ![A, B] α ω := coordGt2.2 hu
  have h₂ : LocU fun ω α => ![fun ω => A ω + B ω, B] α ω := coordGt2.2 (addGt2 hu)
  refine (zetaEqSzpiroCount h h₂).trans (Eq.trans ?_ (zetaEqSzpiroCount h h₁).symm)
  rw [← h.mvPDvdEval ![A, B] (szpiroCount n 1) 0 1 1 1 zero_ne_one isUnit_one h₁ fun _ => le_rfl]
  congr 1
  funext α
  fin_cases α <;> simp
end Two
end APF.Ultralimits.NatLtLtMul
end
end

section -- P.M60053
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ} {y : V → ι → ℤ}
/-- 给出 x.eval (submodSubfield_11 p dep N y) 的上界。 -/ theorem evalLeSubmodSubmod (x : sm6 (IhCases ι V)) :
    x.eval (submodSubfield_11 p dep N y) ≤ (smSm3 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (submodSubfield_11 p dep N y) ⊔ x'.eval (submodSubfield_11 p dep N y) ≤ (smSm3 p dep N y x ⊓ smSm3 p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (submodSubfield_11 p dep N y) ⊓ x'.eval (submodSubfield_11 p dep N y) ≤ (smSm3 p dep N y x ⊔ smSm3 p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'
/-- 改写后证明子域的比较关系。 -/ theorem submodSubmodLeDep (x : sm6 (IhCases ι V)) :
    (smSm3 p dep N y x).map (smDep5 p dep (ResGeo.PFC p) N).subtype ≤ mvPolyIffAeval p dep (ResGeo.PFC p) N (x.eval (submodSubfield_11 p dep N y)) := by
  have h := depIff.1 (evalLeSubmodSubmod (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (smSm3 p dep N y x).dualAnnihilator = natEqPoly p dep (ResGeo.PFC p) N ((smSm3 p dep N y x).map (smDep5 p dep (ResGeo.PFC p) N).subtype) := by
    rw [natEqPoly, Submodule.comap_map_eq_of_injective (smDep5 p dep (ResGeo.PFC p) N).injective_subtype]
  rw [e, depEq_12]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)
end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ} {K : Type} [Field K]
/-- 用反证法证明维数的比较关系。 -/ theorem finrankLeDep {b : Submodule K (DualCarrier p dep K N)} {F : psIdl K dep} {z : Pt p ι K} {θ : ℝ}
    (hF : ev K dep z F ≠ 0) (hb : ∀ Q ∈ smDep6 p dep K 1 θ, F * Q ∈ mvPolyIffAeval p dep K N b) :
    (Module.finrank K (smDep6 p dep K 1 θ) : ℝ) ≤ relativeFinrank (natEqPoly p dep K N (smDep4 dep K z (valLtOne2 Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun a b h => mul_left_cancel₀ hF0 h
  have h1 : valLtOne2 (Finset.univ : Finset ι) = 1 := by
    funext l
    simp [valLtOne2]
  have := finrankBound_25 (a := natEqPoly p dep K N (smDep4 dep K z (valLtOne2 Finset.univ) θ)) (b := b)
    (M := (smDep6 p dep K 1 θ).map (LinearMap.mulLeft K F)) (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ) (by
      rw [depEq_12, h1, Submodule.disjoint_def]
      rintro _ ⟨Q, hQ, rfl⟩ ⟨h2, -⟩
      have h3 : algIndepEqZero dep K z Q ∈ smDep7 p dep K 1 θ := qMemDep_7 hF h2
      have h4 := depMem16 (fun _ => zero_le_one) z hQ
      have h5 : algIndepEqZero dep K z Q = 0 := by
        by_contra h6Aux
        obtain ⟨a, ha⟩ := support_nonempty.2 h6Aux
        exact lt_asymm (depIffSupp5.1 h3 a ha) (depIffSupp4.1 h4 a ha)
      have h7 := trdeg2 (-z) z Q
      rw [h5, map_zero, neg_add_cancel, depEqHom] at h7
      simp [show Q = 0 from h7])
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at this
  rw [relativeFinrank, le_sub_iff_add_le]
  exact_mod_cast this
end
/-- 由定义直接得到子域的等式。 -/ theorem submodEqDep_3 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} (v : V) (θ : ℝ) : (sm6.atom (IhCases.t v Finset.univ θ) : sm6 (IhCases ι V)).eval (submodSubfield_11 p dep N y) =
      natEqPoly p dep (ResGeo.PFC p) N (smDep4 dep (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) (y v)) (valLtOne2 Finset.univ) (θ * N)) := rfl
/-- 改写后证明条件 PrimeDepCond_11。 -/ theorem depSubmodDep : PrimeDepCond_11 := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ smDep6 p dep (ResGeo.PFC p) 1 (θ * N), F * Q ∈ mvPolyIffAeval p dep (ResGeo.PFC p) N (x'.eval (submodSubfield_11 p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (smDep5 p dep (ResGeo.PFC p) N).subtype) hA
    exact submodSubmodLeDep x' hm
  have key := finrankLeDep (N := N) (b := x'.eval (submodSubfield_11 p dep N y)) (θ := θ * N) hF hb
  rw [← submodEqDep_3 (N := N) (y := y) v θ] at key
  rw [comapA]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)
end Arithmetic.ConstTuple
end
end

section -- P.M27372
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsMeasureRealNonnegTheory
open UFTopUnif
variable {R : UFTopUnif}
/-- 化简后得到 x ≤ y。 -/ theorem xLeY_5 {x y : ℝ} (K : ℝ) (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → x ≤ y + ε * K) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ≥0 => y + ε * K) (𝓝[>] 0) (𝓝 y) :=
    ((by fun_prop : Continuous fun ε : ℝ≥0 => y + ε * K).tendsto' 0 y (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)] with ε pos le
  exact h ε pos le
/-- 证明 f i ≤ g i。 -/ theorem filterAux_36 {f g : ℕ → ℝ} {s t : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t)) (h : s < t) : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ g i := by
  filter_upwards [hf.eventually_lt hg h, IdxDiscrete.valuePos_18] with i hi hJA
  exact ((div_lt_div_iff_of_pos_right hJA).1 hi).le
/-- 证明 R.FilterLogCond f。 -/ theorem filterIsLittleOPowLogIdAtTop {f : ℕ → ℝ} {s : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (h0 : 0 < s) (h2 : s < 2) : R.FilterLogCond f := (tEq_2 (filterAux_36 ((Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendstoFilter)
    hf h0) h2 hf).1
/-- 用线性估计证明指数函数的等式。 -/ theorem belowGtExp {Y : smVarieties} (hY : R.MatDer Y) {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s)) (h0 : 0 < s) : R.BelowA Y fun i => Real.exp (f i) / R.J i := by
  refine FilterRealCond.mono' (hY (s / 2) (half_pos h0)) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [filterAux_36 (AsymptoticsIsLittleOLogIdAtTopTheory.tendstoGtLog_18 (s / 2) 1) hf (half_lt_self h0), IdxDiscrete.valuePos_18] with i hi hJA
  refine measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_le_of_lt ?_ hω
  rw [le_div_iff₀ hJA, ← Real.exp_log hJA, ← Real.exp_add, Real.exp_log hJA]
  exact Real.exp_le_exp.2 (by linarith)
/-- 改写后证明 R.MesUnif (Z + Y) z。 -/ theorem indMono {Z Y : smVarieties} {z} (hZImpl : R.MesUnif Z z) (hz : 0 < R.logLeRk2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.MatDer Y) : R.MesUnif (Z + Y) z := by
  have ind : R.ProdRealCond Z fun _ : Unit => Y := by
    refine hi.mono (fun _ => valNonneg27 _ _) fun i => ?_
    have := ciSupLeApplyLe (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i)))
      (Prod.map id fun y (_ : Unit) => y)
    rwa [Measure.map_map Measurable.of_discrete ((msA (hZImpl.1 () i)).prodMk (msA (hY i))),
      ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id, Measure.map_map Measurable.of_discrete (msA (hY i))] at this
  refine (addGt_9 hZImpl (fun _ => hY) ind (fun _ y => y ()) ⟨1, ?_⟩).1
  simpa only [one_mul] using belowGtExp hb (hZImpl.2.1 ()).tendstoGtTop5 hz
/-- 选取 u 使 (valSr.inf u).SrLam R。 -/ theorem valEqS {s : ℝ} (hs : 0 < s) : ∃ u, (valSr.inf u).SrLam R ∧ (valSr.inf u).depth R = s := by
  let u : ℕ → ℕ := fun i => ⌈Real.exp (s * R.J i)⌉₊
  have low : ∀ i, Real.exp (s * R.J i) ≤ u i := fun i => Nat.le_ceil _
  have up : ∀ᶠ i in (R.U : Filter ℕ), (u i : ℝ) ≤ Real.exp (s * R.J i + 1 * Real.log (R.J i)) := by
    filter_upwards [tendstoFilter.eventually_ge_atTop 2] with i hJA
    have one : 1 ≤ Real.exp (s * R.J i) := Real.one_le_exp (by positivity)
    have ceil : (u i : ℝ) < Real.exp (s * R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    rw [one_mul, Real.exp_add, Real.exp_log (by positivity)]
    nlinarith
  have depth : (valSr.inf u).depth R = s := by
    refine UFTopUnif.limsupReal
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' (AsymptoticsIsLittleOLogIdAtTopTheory.tendstoGtLog_18 s 0) (AsymptoticsIsLittleOLogIdAtTopTheory.tendstoGtLog_18 s 1) ?_ ?_)
    · filter_upwards [IdxDiscrete.valuePos_18] with i hJA
      refine div_le_div_of_nonneg_right ?_ hJA.le
      rw [zero_mul, add_zero]
      exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (low i))).2 (low i)
    · filter_upwards [up, IdxDiscrete.valuePos_18] with i hi hJA
      exact div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le (low i))).2 hi) hJA.le
  refine ⟨u, ⟨?_, ⟨s + 1, ?_⟩, fun _ _ => depth ▸ hs⟩, depth⟩
  · filter_upwards [IdxDiscrete.valuePos_18] with i hJA
    exact Nat.lt_ceil.2 (by simpa using mul_pos hs hJA)
  · filter_upwards [up, IdxDiscrete.valuePos_18] with i hi hJA
    rw [Int.cast_natCast, Nat.abs_cast]
    refine hi.trans (Real.exp_le_exp.2 ?_)
    linarith [Real.log_le_self hJA.le]
/-- 用对数定义 zModGtSub。 -/ noncomputable def zModGtSub (R : UFTopUnif) (𝔭 : valSr) (z : ℕ → ℝ) (α : ℕ) (i : ℕ) : ℝ :=
  z i - α * (Real.log (𝔭.u i) + 5 * Real.log (R.J i))
variable {𝔭 : valSr} {z : ℕ → ℝ}
/-- 逐点验证 zModGtSub R 𝔭 z 0 = z。 -/ theorem zEq_31 : zModGtSub R 𝔭 z 0 = z := by
  funext i
  simp [zModGtSub]
/-- 化简后得到对数的等式。 -/ private theorem tendstoGtLog2 (hWeightedHomogComponent : 𝔭.SrLam R) (k : ℝ) : Tendsto
    (fun i => (Real.log (𝔭.u i) + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := by
  simpa only [add_div, mul_div_assoc, mul_zero, add_zero, valSr.depth] using
    hWeightedHomogComponent.2.1.filterGtLog.1.add (AsymptoticsIsLittleOLogIdAtTopTheory.tendstoGtLog_16.const_mul k)
/-- 化简后得到极限的等式。 -/ theorem tendstoGtFilter_2 (hWeightedHomogComponent : 𝔭.SrLam R) (hz : R.FilterLogCond z) (α : ℕ) :
    Tendsto (fun i => zModGtSub R 𝔭 z α i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 z - α * 𝔭.depth R)) := by
  simpa only [zModGtSub, sub_div, mul_div_assoc] using hz.tendstoGtTop5.sub ((tendstoGtLog2 hWeightedHomogComponent 5).const_mul (α : ℝ))
variable {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
/-- 利用单调性证明关于DepLamCond的断言。 -/ theorem univA (hn : 0 < R.n) (hWeightedHomogComponent : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (hz : R.FilterLogCond z) {ρ : ℕ}
    (hρ : (ρ + 1) * 𝔭.depth R < R.logLeRk2 z) : W.toLimitGeometry.DepLamCond 𝔭 Set.univ ρ (zModGtSub R 𝔭 z) := by
  have above : ∀ α ≤ ρ, 𝔭.depth R < R.logLeRk2 z - α * 𝔭.depth R := fun α hα => by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hα) hd.le
    linarith
  have size : ∀ α ≤ ρ, R.FilterLogCond (zModGtSub R 𝔭 z α) := fun α hα =>
    filterIsLittleOPowLogIdAtTop (tendstoGtFilter_2 hWeightedHomogComponent hz α) (hd.trans (above α hα))
      ((sub_le_self _ (by positivity)).trans_lt hz.valueNonneg_55.2)
  refine ⟨fun α hα => ⟨trivial, size α hα⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine W.univAux_8 hn hWeightedHomogComponent hd (size α hα.le) (size _ hα) ?_ (Eventually.of_forall fun i => le_of_eq ?_)
    · simpa only [one_mul] using filterAux_36 (tendstoGtLog2 hWeightedHomogComponent 1) (tendstoGtFilter_2 hWeightedHomogComponent hz _) (above (α + 1) hα)
    · simp only [zModGtSub]
      push_cast
      ring
  · filter_upwards [AsymptoticsIsLittleOLogIdAtTopTheory.multiplicityBound hWeightedHomogComponent, hWeightedHomogComponent.1, tendstoFilter.eventually_ge_atTop 1] with i hm hu hJA
    have e : zModGtSub R 𝔭 z α i = Real.log (R.J i ^ 5 * 𝔭.u i) + zModGtSub R 𝔭 z (α + 1) i := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      simp only [zModGtSub]
      push_cast
      ring
    rw [e, Real.exp_add, Real.exp_log (by positivity)]
    calc R.J i * 𝔭.finInf i * _ ≤ R.J i * 𝔭.u i * _ := by gcongr
      _ ≤ _ := by
        gcongr
        exact le_self_pow₀ hJA (by norm_num)
end APF.Ultralimits.AsymptoticsMeasureRealNonnegTheory
end

section -- P.M05682
noncomputable section
namespace Arithmetic.F
open NumberField Height
/-- 用线性估计证明条件 NumMap。 -/ theorem finrankFinrankPos_2 : NumMap := by
  intro F _ _ y
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have domDeg : ((totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h1 : logHeight₁ (y + 1) ≤ Module.finrank ℚ F * Real.log 2 + logHeight₁ y := by
    have := logHeight₁_add_le y (1 : F)
    rw [logHeight₁_one, domDeg] at this
    linarith
  have h2 : logHeight₁ (2 : F) ≤ Module.finrank ℚ F * Real.log 2 := by
    have e : (2 : F) = 1 + 1 := by norm_num
    have := logHeight₁_add_le (1 : F) 1
    rw [logHeight₁_one, domDeg] at this
    rw [e]
    linarith
  have h3 : logHeight₁ (2 * y) ≤ Module.finrank ℚ F * Real.log 2 + logHeight₁ y := by
    have := logHeight₁_mul_le (2 : F) y
    linarith
  have key : ∀ a b : ℝ, a ≤ Module.finrank ℚ F * Real.log 2 + b → a / Module.finrank ℚ F ≤ b / Module.finrank ℚ F + Real.log 2 := by
    intro a b hab
    rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    linarith
  refine ⟨key _ _ h1, key _ _ h3, ?_, ?_, ?_⟩
  · unfold AbcStatement.ht
    rw [logHeight₁_inv]
  · unfold AbcStatement.ht
    rw [logHeight₁_pow]
    push_cast
    ring
  · unfold AbcStatement.ht
    rw [logHeight₁_neg]
end Arithmetic.F
end
end

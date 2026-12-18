import Conjectures.Goldbach.AlreadSlopeTwo.IntegralRestriction2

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

/-! 从素数集合的最小元和对数界出发，控制约化产生的误差。 沿超滤子研究归一化随机变量的极限，比较概率分布和高度界。 综合算术条件，获得所需的二元高斯模型。 -/

section -- P.M11504
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
/-- 以 ⋃ l ∈ Λ, window η l 定义此量。 -/ private def sm132 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, window η l
/-- 证明 (sm132 η Λ) 的开性。 -/ private theorem isOpenSubmod : IsOpen (sm132 η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo
omit [Fact p.Prime] [NeZero p] in
/-- 证明 sm132 η Λ ⊆ windowRange p。 -/
private theorem submodInclusion (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) : sm132 η Λ ⊆ windowRange p := Set.iUnion₂_subset hI
omit [Fact p.Prime] [NeZero p] in
/-- 用多项式估计证明 zetaA η Λ 为正。 -/ private theorem valuePos_55 (h : IsDnsHj.ParSpan p η Λ) (hNeA : Λ.Nonempty) : 0 < zetaA η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) hNeA
  obtain ⟨-, hValuePos_3, hLtA, l2A, -⟩ := h.par l hl
  have valPos9 : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have hLoLtHi : lo η l < hiEnd η l := by rw [lo, hiEnd]; nlinarith
  nlinarith
omit [NeZero p] in
/-- 逐步推得 SrLam p (gam (sm132 η Λ)) lam。 -/
private theorem gamSubmod (h : IsDnsHj.ParSpan p η Λ) (hNeA : Λ.Nonempty) (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam) : SrLam p (gam (sm132 η Λ)) lam where
  pf := filterGam isOpenSubmod.measurableSet (submodInclusion hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, hSubmodEq_14, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l hSubmodEq_14))
  pos := (mesPr4 h hl).1 ▸ valuePos_55 h hNeA
open Classical in
/-- 逐步推得 LamSm 𝒥。 -/ private theorem lamGamSubmod [W.IsDense] {D : DigMod W} (S : PrSys D) (h : IsDnsHj.ParSpan p η Λ)
    (L : ∀ l : Λ, GoodTower D η l) (𝒥 : ExpSr W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, LocU E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E) : LamSm 𝒥 := by
  intro hNeA hI lam hl
  have ok := gamSubmod h hNeA hI hl
  obtain ⟨zilberHeights, srMem3, opTgt⟩ := mesPr4 h hl
  have zeta := S.lam3 (n := n) ok.pf ok.le
  have exact := S.exact isOpenSubmod (submodInclusion hI) ok n
  rw [sm132, zilberHeights] at zeta exact
  rw [srMem3] at zeta
  refine ⟨_, zeta, exact, fun E a hE => ?_⟩
  have link : ∀ (l : Λ) (j : Fin n) E, LocU E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (winInd η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (PrP3.poly4 j.2 hE)).symm
  have steps : WinWt p (∑ l ∈ Λ, (lo η l).toNNReal • winInd η l) := WinWt.mprA fun l hl => (filterBase (hI l hl)).smul _
  rw [S.toNNRealId5 hI 𝒥 link hE a]
  exact (S.distLeSum ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left opTgt (by positivity))
/-- 改写后证明 LamSm zeta4。 -/ private theorem LamSm.evalEqZero2 (c : Core W) {𝒥 : ExpSr c.W' n η Λ} (h : LamSm 𝒥) {zeta4 : ExpSr W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → MSS → ZMod (p ^ n)) a, zeta4.comb E a = c.evalEqZero2 (𝒥.comb E a)) : LamSm zeta4 := by
  intro hNeA hI lam hl
  obtain ⟨ζ, zeta, exact, opTgt⟩ := h hNeA hI lam hl
  refine ⟨backA c ζ, smulGram c zeta, exact.evalEqZero2 c, fun E a hE => ?_⟩
  have limNe : Ultralimits.limNe zeta4 E a = c.evalEqZero2 (Ultralimits.limNe 𝒥 E a) := e _ _
  rw [limNe]
  exact (congrArg (· ^ 2) (c.isoA.dist_eq _ _)).trans_le (opTgt E a hE)
open Classical in
/-- 逐步推得与和有关的存在性结论。 -/ theorem combEqAdd_3 (W : ResGG p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η) (h4 : η < 1 / 4)
    (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : ExpSr W n η Λ, (𝒥.SmMod2 ∧ LamSm 𝒥) ∧ ∀ l : Λ, ∃ S : DenseD W n l η, ∀ (j : Fin n) E, LocU E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.evalEqZero2 (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := core6 (exAlgClosZMod p) W
  obtain ⟨D⟩ := nonempModel (W := c.W')
  obtain ⟨S⟩ := nonemple D hp
  have h : ∀ l ∈ Λ, ResGeo.WinOK p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, GoodTower D η l := fun l => (strictEqUniv (h l l.2)).some
  choose T hT using fun l : Λ => exZeta (h l l.2) (L l) n
  obtain ⟨𝒥, hK, e⟩ := combEqAdd h hd T hp ⟨h0, h4⟩
  obtain ⟨zeta4, hK', e'⟩ := c.zEqComb 𝒥 hK
  have ex : LamSm 𝒥 := lamGamSubmod S ⟨h, hd⟩ L 𝒥 fun l j E hE => by rw [e l j E hE, hT]
  exact ⟨zeta4, ⟨hK', ex.evalEqZero2 c e'⟩, fun l => ⟨⟨c.W', c.φ, c.logAbs Unit, c.g, c.F, ResGeo.towerOfSubRead (T l) (h l l.2)⟩,
    fun j E hE => (e' _ _).trans (congrArg c.evalEqZero2 (e l j E hE))⟩⟩
end Prime
/-- 逐步推得resAtTop的等式。 -/ theorem andLamBoundGt {A : AGG} (d : ArakDeg A) {C} (h : d.NumMap C) :
    resAtTop d fun p _ _ _ 𝒥 => LamSm (p := p) 𝒥 := by
  intro n C₀ C₁ h₀
  obtain ⟨c, hc⟩ := zLeValEq (n := n) h h₀ C₁
  obtain ⟨b₀, hb⟩ := existsAtTopLog (hc.and ((mulLePow2 n (C₀ := C₀) (by omega)).and (lamBd2.and (lamBd 2 1))))
  refine ⟨b₀, fun b hb₀ => ⟨max (b * c) (10 * ((n + 4) * C₀ + 21)), ?_⟩⟩
  filter_upwards [hb b hb₀, eventually_ge_atTop (7 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 3]
    with J H hJA ht Λ hΛ hd
  have hη : (0 : ℝ) < (Real.log J)⁻¹ ^ 2 := by positivity
  have existsCongr : (Real.log J)⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    combEqAdd_3 (p := p) (A.res p) n _ Λ hη existsCongr (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hJA.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logSubIff ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log J by linarith)
    simp only [Sc.t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, suppLeLog, hUnivGtGood, hgood⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, suppLeLog, hy.fin, hy.mean, hy.range.2 _ (by simp [Sc.t]), ?_, hy.ht.trans ?_, hUnivGtGood, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [Sc.t]))
  · have h1 : (l : ℝ) ^ c ≤ Real.log J ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) := (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Sc.val5, Sc.t, Sc.srMem]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hDepPos_3 : DependsOn (fun ω => E ω ≠ sm2 _ L ω) (I : Set MAI) := fun ω ω' hω => by
      simp only [sm2, dependsIffInr.2 hI hω, dependsIffInr.2 hI' hω]
    have := hgood ⟨p, h₁, h₂⟩ hp E ⟨hE, (smUnivEq hDepPos_3).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Sc.erA, Sc.t]; linarith)
end APF.PPM
end
end

section -- P.M06879
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.SideWindows
open Ultralimits Ultralimits.BddDeg ResGeo
section Windows
variable {η x : ℝ} {Λ : Finset ℝ} (hη : 0 < η) (existsCongr : η < 1 / 4)
include hη existsCongr
/-- 改写后证明和式的比较关系。 -/ theorem windowSumBounds (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l * winMass η ≤ zeta2 η Λ ∧ zeta2 η Λ ≤ (1 + η) * ∑ l ∈ Λ, lo η l * winMass η := by
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => mulLeSub2 hη existsCongr (hΛ l hl),
    Finset.sum_le_sum fun l hl => (CombToNNRealThry.subLeAdd4 hη existsCongr (hΛ l hl)).trans_eq (mul_assoc _ _ _)⟩
end Windows
/-- 改写后证明 (fun J => g J / l J) atTop (𝓝 κ) 的沿滤子的收敛性。 -/ theorem tendstoGtAtTop_36 {f g l : ℝ → ℝ} {κ : ℝ} (m : ℕ) (hl : ∀ J, 0 ≤ l J)
    (lim : Tendsto (fun J => f J / l J) atTop (𝓝 κ)) (h : ∀ᶠ J in atTop, f J ≤ g J ∧ g J ≤ (1 + srMem J) ^ m * f J) :
    Tendsto (fun J => g J / l J) atTop (𝓝 κ) := by
  have above := ((tendstoSubringMembership.const_add 1).pow m).mul lim
  rw [add_zero, one_pow, one_mul] at above
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim above (h.mono fun J hJA => ?_) (h.mono fun J hJA => ?_)
  · exact div_le_div_of_nonneg_right hJA.1 (hl J)
  · exact (div_le_div_of_nonneg_right hJA.2 (hl J)).trans_eq (mul_div_assoc _ _ _)
section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (existsCongr : η < 1 / 4)
include h0 h1 hη existsCongr
end Side
/-- 构造满足极限条件的 b、C。 -/ theorem primesRes_3 {A : AGG} {d : ArakDeg A} (hB : resAtTop d fun p _ _ _ 𝒥 => LamSm (p := p) 𝒥) (n : ℕ)
    {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) : ∃ (b C : ℕ) (Λ : ℝ → Finset ℝ) (ζ ζ' : ℝ → ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n), 3 ≤ b ∧
      (∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J) ∧ ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        PrNeZeroSide (srMem J) (Λ J) (lePrimes b J) (ζ' J P) (ζ J P)) ∧
      Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 ((1 - θ ^ 2) / 2)) ∧
      Tendsto (fun J => srMem3 J (Λ J) / lePrimes b J) atTop (𝓝 (1 - θ)) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hB n 10 2 le_rfl
  obtain ⟨C, hC⟩ := hb₀ (max b₀ 3) (le_max_left _ _)
  have hb : 3 ≤ max b₀ 3 := le_max_right _ _
  set b := max b₀ 3
  set Λ : ℝ → Finset ℝ := fun J => cardLI θ (srMem J) (Real.log J ^ b)
  have largeAux := Real.tendsto_log_atTop.eventually_ge_atTop 3
  have small : ∀ᶠ J in atTop, 3 * srMem J < 1 - θ := (tendstoSubringMembership.const_mul 3).eventually_lt_const (by linarith)
  have log11 : ∀ᶠ J in atTop, ∃ ζ : (∀ P : Nat.Primes, BotCases (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n, PrimesResErr d b C J (Λ J) ζ.1 ∧ ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        PrNeZeroSide (srMem J) (Λ J) (lePrimes b J) (ζ.2 P) (ζ.1 P) := by
    filter_upwards [hC, largeAux, small, logLePow_6 b one_pos, eventually_ge_atTop 2]
      with J matNeZero ht small range hJA
    obtain ⟨hη, existsCongr⟩ := valNonneg19 ht
    have hL : 0 < Real.log J ^ b := by positivity
    have mem := memPosMem h0 h1 hη existsCongr hL
    have pos : ∀ l ∈ Λ J, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
    obtain ⟨𝒥, hKN, lifts⟩ := matNeZero (Λ J) (fun l hl => ⟨(mem l hl).1,
      le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (hlImMem h0 hη existsCongr hL)
    have low : 27 ≤ Real.log J ^ b := le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
    have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
      rw [Real.rpow_one] at range
      nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
    choose ζ' comapSm3 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
      exLam (hKN P h.1 h.2).2 hη.le (nonempIffNeEmptyEmpty h0 h1 hη existsCongr hL small)
        (lowSubset h0 h1 hη existsCongr low (high.trans h.1)) (cardBd21 h0 h1 hη existsCongr) (lam := lePrimes b J)
        fun l hl => (mem l hl).2.trans logBd17
    refine ⟨(fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then limNe (𝒥 P h.1 h.2) else fun _ _ => 0,
      fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0),
      ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (cardBd16 h0 h1 hη existsCongr).trans_eq ?_, 𝒥, fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
    · rw [srMem, inv_pow, div_inv_eq_mul]
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · refine (comapSm3 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  have : ∀ _ : ℝ, Nonempty ((∀ P : Nat.Primes, BotCases (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n) := fun _ => ⟨fun _ _ _ _ _ => 0, fun _ _ _ _ _ => 0⟩
  obtain ⟨ζ, hζ⟩ := log11.choice
  refine ⟨b, C, Λ, fun J => (ζ J).1, fun J => (ζ J).2, hb, hζ, tendstoGtAtTop_51 (by omega) 2 (largeAux.mono fun J ht => ?_), ?_⟩
  · exact rangeBdNonneg h0 h1 (valNonneg19 ht).1 (valNonneg19 ht).2 (by positivity)
  · simpa only [pow_one] using tendstoGtAtTop_51 (b := b) (by omega) 1 (f := fun J => srMem3 J (Λ J))
      (largeAux.mono fun J ht => by
        simpa only [pow_one] using sumLeMul4 h0 h1 (valNonneg19 ht).1 (valNonneg19 ht).2 (by positivity))
end APF.PPM.SideWindows
end
end

section -- P.M75260
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits APF.Ultralimits.BddDeg
/-- 将 logBd7、hJBound 等组织成一组数据。 -/ structure LogScale (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  logBd7 : Real.log J ≤ t
  hJBound : 20 ≤ J
  hBBd2 : 20 ≤ b
  hPowBd14 : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  hPowLeJ_4 : t ^ C ≤ J
  hPowLeJ_3 : t ^ (10 * (b + 30)) ≤ J
/-- 将 b、C 等组织成一组数据。 -/ structure PairUpper {A : AGG} (d : ArakDeg A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  hA : d.NumMap c₀
  containsSpecialLinearLog : LogScale n b C c₀ J (Real.log J)
  ζ : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n
  log11 : PrimesResErr d b C J (cardLI (1 / 2) (srMem J) (Real.log J ^ b)) ζ
  comapSm3 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    PPM.SideWindows.PrNeZeroSide (srMem J) (cardLI (1 / 2) (srMem J) (Real.log J ^ b)) (lePrimes b J) (ζ' P) (ζ P)
namespace PairUpper
variable {A : AGG} {d : ArakDeg A} {n : ℕ}
/-- 以 Real.log W.J 定义此量。 -/ def t (W : PairUpper d n) : ℝ := Real.log W.J
/-- 用对数定义 Λ。 -/ def Λ (W : PairUpper d n) : Finset ℝ := cardLI (1 / 2) (srMem W.J) (Real.log W.J ^ W.b)
end PairUpper
/-- 以 10 ^ 30 定义此量。 -/ def pSL : ℝ := 10 ^ 30
/-- 以 Filter.principal {W | pSL ≤ W.t} 定义此量。 -/ def facBd {A : AGG} (d : ArakDeg A) (n : ℕ) : Filter (PairUpper d n) := Filter.principal {W | pSL ≤ W.t}
/-- 将 le组织成一组数据。 -/ class Bd (Q x : ℝ) (w : outParam ℤ) : Prop where
  le : |x| ≤ Q ^ w
end Arithmetic.E
end
end

section -- P.M46731
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- 将 c₀、hA 等组织成一组数据。 -/ structure PrimesPmin {A : AGG} (d : ArakDeg A) (n : ℕ) where
  c₀ : ℝ
  hA : d.NumMap c₀
  W : Finset Nat.Primes
  pmin : ℕ
  real18 : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ real18
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  hValueNonneg_3 : 0 ≤ κ
  eXA : ℝ
  ζ : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n
  lam3 : ∀ P ∈ W, SmOnePt (ζ P) κ κ₁ lam
  unit : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod ((P : ℕ) ^ n)) a
    (β : σ → (ZMod ((P : ℕ) ^ n))ˣ), LocU (fun ω α => E α ω) → ζ P (fun α ω => β α * E α ω) a = ζ P E a
  exact : ∀ P ∈ W, PPM.ValMvP (ζ' P) κ'
  opTgt : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    LocU (fun ω α => E α ω) → dist (ζ' P E a) (ζ P E a) ≤ eXA * ∑ q, (a q : ℝ)
  srScale2 : ℕ → ℝ → ℝ
  cbA : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ pmin → Ar5 (ζ P) κ α γ a k (srScale2 k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  hZNonneg : ∀ z ∈ sizes, 0 ≤ z
  hEvenA : ℕ
  hL : ℝ
  logAck : ℝ
  eL : ℝ
  real26 : ℝ
  lift : ℝ → Fin n → A.M.F
  lift_spec : ∀ z ∈ sizes, ∀ j : Fin n, A.IsFinGenerated (lift z j) ∧ BinFm.IntStep (lift z j) hEvenA ∧
    d.D (lift z j) ≤ (1 + hL) * ((j : ℕ) + 1) * κ * z + logAck ∧ ∀ P ∈ W, ∃ E, ZMod2 ((P : ℕ) ^ n) (fun _ : Unit => ResGeo.sm60 z 0) E real26 ∧
      dist (A.reduceFil P (lift z j)) (ζ P E (Pi.single ((), j) 1)) ≤ eL
  ratFuncSubmodule : ℕ
  TrdegOverCondition : ℝ
  η : ℝ
  one_le : 1 ≤ ratFuncSubmodule
  hValuePos_2 : 0 < η
namespace PrimesPmin
variable {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
/-- 要求 A.IsFinGenerated y 等条件。 -/ def SmH (y : A.M.F) : Prop := A.IsFinGenerated y ∧ BinFm.IntStep y S.ratFuncSubmodule ∧ d.D y ≤ S.TrdegOverCondition
/-- 用子模定义 lamBinEntropy_2。 -/ def lamBinEntropy_2 : ℝ := 4 * (S.TrdegOverCondition + S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) / S.η
/-- 以 √(8 * S.ratFuncSubmodule * S.η) 定义此量。 -/ def algIndepEqZero : ℝ := √(8 * S.ratFuncSubmodule * S.η)
/-- 用平方根定义 binBd。 -/ def binBd (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.real18))
/-- 要求存在 B 使 (B.card : ℝ) ≤ m。 -/ def EvalGtNcard (m : ℝ) (q : Nat.Primes → Prop) : Prop := ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.W, P ∉ B → q P
end PrimesPmin
variable {A : AGG} {d : ArakDeg A} {n : ℕ}
/-- 将 card、subA 等组织成一组数据。 -/ structure PowSqLe (S : PrimesPmin d n) (b : ℕ) (J t : ℝ) : Prop where
  card : J ^ 9 / 2 ≤ S.W.card
  subA : ∀ P ∈ S.W, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  pmin : J ^ 10 ≤ S.pmin
  real18 : S.real18 = 11 * t
  c₀ : S.c₀ ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  zilberHeights : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧ S.κ' ≤ 2 / 5 * (S.lam : ℝ) ^ 2
  eXA : 0 ≤ S.eXA ∧ S.eXA ≤ √(2 * n) * S.lam / t ^ 2
  srScale2 : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J → 0 ≤ S.srScale2 k s ∧ S.srScale2 k s ≤ n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  hEvenA : (S.hEvenA : ℝ) ≤ t ^ (b + 5)
  hL : S.hL = 3 / √(t)
  logAck : 0 ≤ S.logAck ∧ S.logAck ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  eL : S.eL ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  real26 : 0 ≤ S.real26 ∧ S.real26 ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  ratFuncSubmodule : S.ratFuncSubmodule = ⌊J ^ (1 / 4 : ℝ)⌋₊
  TrdegOverCondition : S.TrdegOverCondition = J ^ 3
  η : S.η = J⁻¹ ^ 2
end Arithmetic.E
end
end

section -- P.M70776
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- 要求满足 Bd Q x w'。 -/ def MaxCond_10 : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → Bd Q x w → w ≤ w' → Bd Q x w'
/-- 要求满足 Bd Q (x * y) (w + w')。 -/ def MaxCond_15 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [Bd Q x w] [Bd Q y w'], Bd Q (x * y) (w + w')
/-- 要求满足 Bd Q (x + y) (max w w' + 1)。 -/ def MaxCond_14 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [Bd Q x w] [Bd Q y w'], Bd Q (x + y) (max w w' + 1)
/-- 要求满足 Bd Q (x ^ k) (k * w)。 -/ def CardCondCond_17 : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [Bd Q x w], Bd Q (x ^ k) (k * w)
/-- 要求满足 Bd Q (√x) ((w + 1) / 2)。 -/ def CardCond_41 : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [Bd Q x w], Bd Q (√x) ((w + 1) / 2)
/-- 要求满足 Bd Q (k : ℝ) k。 -/ def CardCond_34 : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], Bd Q (k : ℝ) k
/-- 要求满足 Bd Q (∑ i ∈ s, f i) (k + w)。 -/ def CardCond_32 : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ), 1 ≤ Q → (s.card : ℝ) ≤ Q ^ k →
  (∀ i ∈ s, Bd Q (f i) w) → Bd Q (∑ i ∈ s, f i) (k + w)
/-- 要求满足 S.EvalGtNcard m' q'。 -/ def PrimesCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (m m' : ℝ) (q q' : Nat.Primes → Prop),
  S.EvalGtNcard m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.EvalGtNcard m' q'
/-- 要求 S.EvalGtNcard (m + m') fun P => q P 等条件。 -/
def PrimesCond_2 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (m m' : ℝ) (q q' : Nat.Primes → Prop),
  S.EvalGtNcard m q → S.EvalGtNcard m' q' → S.EvalGtNcard (m + m') fun P => q P ∧ q' P
/-- 规定素数所需满足的全称条件。 -/ def PrimesCardCond_5 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {ι : Type} (s : Finset ι) (m : ℝ)
  (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.EvalGtNcard m (r i)) → S.EvalGtNcard (s.card * m) fun P => ∀ i ∈ s, r i P
/-- 要求存在 P 使 q P。 -/ def PrimesCardCond_6 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (m : ℝ) (q : Nat.Primes → Prop),
  S.EvalGtNcard m q → m < S.W.card → ∃ P ∈ S.W, q P
/-- 要求满足 S.EvalGtNcard 0 q。 -/ def PrimesLogCond_6 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (q : Nat.Primes → Prop),
  (∀ P ∈ S.W, q P) → S.EvalGtNcard 0 q
/-- 规定对数所需满足的全称条件。 -/ def PrimesLogCond_7 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (f : Nat.Primes → ℝ) (T ε : ℝ),
  (∀ P, 0 ≤ f P) → 0 < ε → (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) → S.EvalGtNcard (2 * T / ε) fun P => f P ≤ ε
/-- 规定指数函数所需满足的全称条件。 -/ def ExpIsUnitCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (u : ℤ) (T : ℝ), u ≠ 0 → (|u| : ℝ) ≤ Real.exp T →
  S.EvalGtNcard (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))
open Classical in
/-- 用存在条件刻画与对数有关的性质。 -/ def resLog_2 {A : AGG} (d : ArakDeg A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), ResGeo.ExpSr (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop := ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → ResGeo.hiEnd ((Real.log J)⁻¹ ^ 2) l ≤ ResGeo.lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ → ResGeo.ExpSr (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').SmMod2 ∧ Q p _ _ _ (𝒥 p h h')) ∧ ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : MSS → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → ResGeo.MesUnif J z L →
        ∃ (y : A.M.F) (suppLeLog : Finset ℕ), A.IsFinGenerated y ∧ y.mom1 = 0 ∧ y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * ResGeo.lo ((Real.log J)⁻¹ ^ 2) l * ResGeo.winMass ((Real.log J)⁻¹ ^ 2) * z + Real.log J ^ C ∧
          (suppLeLog.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 * ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ suppLeLog → ∀ (E : MSS → ZMod ((p : ℕ) ^ n)) (I : Finset MAI), LocU E →
            SampPart.IsSuppOn (Setoid.ker E) I → SampPart.IsSuppOn (Setoid.ker L) I → ResGeo.sz3 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.reduceFil p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤ 2 * (Real.log J)⁻¹ ^ 5
/-- 规定对数所需满足的全称条件。 -/ def LogResLogCond : Prop := ∀ {A : AGG} (d : ArakDeg A) (c₀ : ℝ), d.NumMap c₀ → ∀ (n C₀ m b c : ℕ) (C₁ J : ℝ),
  10 ≤ C₀ → n ≤ m → C₀ ≤ m → C₁ ≤ m → c₀ ≤ m → 17 * 1755 ^ n + m + 5 ≤ b → 1729 * 2 ^ n ≤ c → 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ Real.log J → Real.log J ^ (b * c) ≤ J →
  resLog_2 d (fun p _ _ _ 𝒥 => PPM.LamSm (p := p) 𝒥) n C₀ C₁ b (max (b * c) (10 * ((n + 4) * C₀ + 21))) J
/-- 要求存在 W 使 W.J = J。 -/
def ContainsSpecialLinearLogCond : Prop := ∀ {A : AGG} (d : ArakDeg A) (c₀ : ℝ) (n b C : ℕ) (J : ℝ), d.NumMap c₀ → LogScale n b C c₀ J (Real.log J) →
  resLog_2 d (fun p _ _ _ 𝒥 => PPM.LamSm (p := p) 𝒥) n 10 2 b C J → ∃ W : PairUpper d n, W.J = J ∧ W.b = b ∧ W.C = C ∧ W.c₀ = c₀
/-- 以 max (max n 10) M 定义此量。 -/ def max18 (M n : ℕ) : ℕ := max (max n 10) M
/-- 以 17 * 1755 ^ n + max18 M n + 5 定义此量。 -/ def rootsAux_2 (M n : ℕ) : ℕ := 17 * 1755 ^ n + max18 M n + 5
/-- 以 1729 * 2 ^ n 定义此量。 -/ def cW (n : ℕ) : ℕ := 1729 * 2 ^ n
/-- 用最大值定义 maxAux_13。 -/ def maxAux_13 (M n : ℕ) : ℕ := max (rootsAux_2 M n * cW n) (10 * ((n + 4) * 10 + 21))
/-- 用和定义 maxSubmod。 -/ def maxSubmod (M n : ℕ) : ℕ := maxAux_13 M n + 10 * (rootsAux_2 M n + 30) + rootsAux_2 M n * cW n
/-- 用乘方定义 Sm16。 -/ def Sm16 (M n : ℕ) : ℕ := maxSubmod M n ^ 2 + 10 ^ 6 * (max18 M n + 1) ^ 3 + maxAux_13 M n + 11 * n + 20 + 10 ^ 30
/-- 以 3 ^ Sm16 M n 定义此量。 -/ def sm72 (M n : ℕ) : ℕ := 3 ^ Sm16 M n
/-- 要求 pSL ≤ Real.log J 等条件。 -/ def SubmodPowerSeriesCond : Prop := ∀ (M n : ℕ) (J : ℝ), (sm72 M n : ℝ) ≤ J → pSL ≤ Real.log J ∧
  10 ^ 6 * ((max18 M n : ℝ) + 1) ^ 3 ≤ Real.log J ∧ Real.log J ^ (rootsAux_2 M n * cW n) ≤ J ∧
  ∀ c₀ : ℝ, c₀ ≤ M → LogScale n (rootsAux_2 M n) (maxAux_13 M n) c₀ J (Real.log J)
/-- 要求存在 W 使 W.J = J。 -/ def SubmodMaxCond : Prop := ∀ {A : AGG} (d : ArakDeg A) (c₀ : ℝ) (M : ℕ), d.NumMap c₀ → c₀ ≤ M →
  ∀ (n : ℕ) (J : ℝ), (sm72 M n : ℝ) ≤ J →
    ∃ W : PairUpper d n, W.J = J ∧ W.c₀ = c₀ ∧ W.b = rootsAux_2 M n ∧ W.C = maxAux_13 M n ∧ W ∈ {W : PairUpper d n | pSL ≤ W.t}
/-- 要求存在满足乘方条件的 y。 -/ def ErrPrimes : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (W : PairUpper d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (suppLeLog : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.IsFinGenerated y ∧ BinFm.IntStep y ⌊W.t ^ (W.b + 5)⌋₊) ∧ PrimesSmErr d W.c₀ W.b W.C W.J (zilberHeights W.J W.Λ) W.ζ j z (ResGeo.sm60 z 0) y suppLeLog err
/-- 规定基数所需满足的全称条件。 -/ def PrNeZero82 : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ → ∀ (a : σ × Fin n → ℝ≥0),
  SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p)
  (η : ℝ) (Λ : Finset ℝ) (𝒥 : ResGeo.ExpSr W n η Λ) (l : ℝ), 𝒥.SmMod2 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ ResGeo.hiEnd η x ≤ l) → 2 * k + 8 ≤ p →
  Ar5 (limNe 𝒥) (∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η) α γ a k
    (η * (n * ∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η) + 2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)
/-- 要求 J ^ 9 ≤ (idealNeZero J : ℝ)。 -/ def PrimesCond_4 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (idealNeZero J : ℝ)
/-- 规定乘方所需满足的全称条件。 -/ def SrMem : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (W : PairUpper d n),
  ((lePrimes W.b W.J : ℕ) : ℝ) ^ 2 / 3 ≤ zilberHeights W.J W.Λ ∧ zilberHeights W.J W.Λ ≤ PPM.zetaA (srMem W.J) W.Λ ∧
  PPM.zetaA (srMem W.J) W.Λ ≤ (1 + 3 / W.t ^ 2) * zilberHeights W.J W.Λ ∧ PPM.zetaA (srMem W.J) W.Λ ≤ 2 / 5 * ((lePrimes W.b W.J : ℕ) : ℝ) ^ 2
/-- 用素数定义 primes5。 -/ def primes5 (J : ℝ) : Finset Nat.Primes := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).subtype Nat.Prime
namespace PairUpper
variable {A : AGG} {d : ArakDeg A} {n : ℕ} (W : PairUpper d n)
/-- 以 ⌊W.t ^ (W.b + 5)⌋₊ 定义此量。 -/ def srMem7 : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
/-- 以 3 / √W.t 定义此量。 -/ def srMem2 : ℝ := 3 / √W.t
/-- 用乘方定义 srCard2。 -/ def srCard2 : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
/-- 用乘方定义 srCard。 -/ def srCard : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
/-- 用平方根定义 srCard3。 -/ def srCard3 : ℝ := √(2 * n) * srMem W.J * (lePrimes W.b W.J : ℝ)
/-- 用基数定义 srCard4。 -/ def srCard4 (k : ℕ) (s : ℝ) : ℝ := srMem W.J * (n * zilberHeights W.J W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (lePrimes W.b W.J : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end PairUpper
/-- 要求 J ^ 9 / 2 ≤ ((primes5 J) \ B).card 等条件。 -/ def ExpBd : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → ∀ B : Finset Nat.Primes,
  (B.card : ℝ) ≤ (idealNeZero J : ℝ) / 50 + J ^ 5 → J ^ 9 / 2 ≤ ((primes5 J) \ B).card ∧
    ∀ P ∈ primes5 J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧ ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ 11 * Real.log J
/-- 要求满足 ExpBd。 -/ def PrimesCondCond_3 : Prop := PrimesCond_4 → ExpBd
/-- 要求存在 y 使 A.IsFinGenerated y。 -/ def PrimesMonomial6 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (W : PairUpper d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.IsFinGenerated y ∧ BinFm.IntStep y W.srMem7 ∧ d.D y ≤ (1 + W.srMem2) * ((j : ℕ) + 1) * zilberHeights W.J W.Λ * z + W.srCard2 ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * idealNeZero W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ primes5 W.J, P ∉ B → ∃ E, ZMod2 ((P : ℕ) ^ n) (fun _ : Unit => ResGeo.sm60 z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.reduceFil P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.srCard
/-- 要求满足 PrimesMonomial6。 -/ def ErrH : Prop := ErrPrimes → PrimesMonomial6
/-- 规定和式所需满足的全称条件。 -/ def Primes3 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (W : PairUpper d n),
  (∀ P ∈ primes5 W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ → Ar5 (W.ζ P) (zilberHeights W.J W.Λ) α γ a k (W.srCard4 k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J → 0 ≤ W.srCard4 k s ∧ W.srCard4 k s ≤ n * ((lePrimes W.b W.J : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
/-- 要求满足 Primes3。 -/ def PrimesH : Prop := PrNeZero82 → Primes3
/-- 规定模整数环所需满足的全称条件。 -/ def SrMemSm : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (W : PairUpper d n), ∀ P ∈ primes5 W.J,
  SmOnePt (W.ζ P) (zilberHeights W.J W.Λ) (srMem3 W.J W.Λ) (lePrimes W.b W.J) ∧ PPM.ValMvP (W.ζ' P) (PPM.zetaA (srMem W.J) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    LocU (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.srCard3 * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    LocU (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a
/-- 要求存在 S 使 PowSqLe S W.b W.J W.t。 -/ def CardSizesH : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (W : PairUpper d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : PrimesPmin d n, PowSqLe S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ'
/-- 要求满足 CardSizesH。 -/ def Primes2 : Prop := ExpBd → PrimesMonomial6 → Primes3 → SrMemSm → SrMem → CardSizesH
/-- 要求 S.lamBinEntropy_2 ≤ 5 * J ^ 5 等条件。 -/
def ContainsSpecialLinearLamCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (b C : ℕ) (J t : ℝ), PowSqLe S b J t →
  LogScale n b C S.c₀ J t → S.lamBinEntropy_2 ≤ 5 * J ^ 5 ∧ S.algIndepEqZero ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.binBd p ≤ S.lam / t ^ 6
/-- 要求 MaxCond_10 等条件。 -/ def MaxCondCardCondCond : Prop :=
  MaxCond_10 ∧ MaxCond_15 ∧ MaxCond_14 ∧ CardCondCond_17 ∧ CardCond_41 ∧ CardCond_34 ∧ CardCond_32 ∧
  PrimesCond ∧ PrimesCond_2 ∧ PrimesCardCond_5 ∧ PrimesCardCond_6 ∧ PrimesLogCond_6 ∧ PrimesLogCond_7 ∧ ExpIsUnitCond ∧
  SubmodMaxCond ∧ CardSizesH ∧ ContainsSpecialLinearLamCond
end Arithmetic.E
end
end

section -- P.M00409
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg
/-- 改写后证明 ⌈J ^ 10⌉₊ ≤ (P : ℕ) 等条件。 -/ theorem powBoundAux_135 {J : ℝ} (hJA : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ primes5 J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨h1, Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩
/-- 化简后得到 (primes5 J).card = idealNeZero J。 -/ theorem cardEq_44 (J : ℝ) : (primes5 J).card = idealNeZero J := by
  unfold primes5
  convert Finset.card_subtype Nat.Prime ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime) using 1
  all_goals first
    | rfl
    | (simp only [idealNeZero, Finset.filter_filter, and_self])
    | (simp [idealNeZero, Finset.filter_filter])
    | (congr 1; ext; simp)
end Arithmetic.E.PairUpper
namespace Arithmetic.E.PairUpper.ExpBd
open Arithmetic.E APF APF.Ultralimits APF.Ultralimits.BddDeg
/-- 逐步推得条件 PrimesCond_4。 -/ theorem oneLeLeTrans2 : PrimesCond_4 := by
  intro J hJA
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hJA
  have hx : (1 : ℝ) ≤ J ^ 10 := one_le_pow₀ h1
  set m := ⌊J ^ 10⌋₊ with hm
  have hlt : J ^ 10 < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ J ^ 10 := Nat.floor_le (le_trans zero_le_one hx)
  have hsub : APF.ResGeo.UFRep.iocFilter m ⊆ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq1Aux, hq2Aux⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast hq1Aux)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast hq2Aux
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hTendstoEqBy : J ^ 10 ≤ 2 * (m : ℝ) := by linarith
  exact (APF.ResGeo.UFRep.powLeFilter hJA hTendstoEqBy).trans (Nat.cast_le.2 (Finset.card_le_card hsub))
/-- 逐步推得条件 PrimesCondCond_3。 -/ theorem leTransLtOfLtOfLe : PrimesCondCond_3 := by
  intro hW J hJA B hB
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hJA
  have hJ0Aux : (0 : ℝ) < J := lt_of_lt_of_le one_pos h1
  have hValueNeZero_34 : (0 : ℝ) < J ^ 10 := pow_pos hJ0Aux 10
  refine ⟨?_, ?_⟩
  · have hn : (primes5 J).card ≤ ((primes5 J) \ B).card + B.card := Finset.card_le_card_sdiff_add_card
    have hr : ((primes5 J).card : ℝ) ≤ (((primes5 J) \ B).card : ℝ) + B.card := by exact_mod_cast hn
    rw [cardEq_44] at hr
    have h9Aux := hW J hJA
    have h4 : (3 : ℝ) ≤ J ^ 4 := le_trans (by linarith) (le_self_pow₀ h1 (by norm_num))
    have h5 : 3 * J ^ 5 ≤ J ^ 9 := by
      calc 3 * J ^ 5 ≤ J ^ 4 * J ^ 5 := mul_le_mul_of_nonneg_right h4 (pow_pos hJ0Aux 5).le
        _ = J ^ 9 := by ring
    linarith
  · intro P hP
    obtain ⟨ha, hA, hB2⟩ := powBoundAux_135 hJ0Aux.le hP
    refine ⟨hA, hB2, ha, ?_⟩
    have hP0 : 0 < ((P : ℕ) : ℝ) := lt_of_lt_of_le hValueNeZero_34 hA
    have hl2Aux : Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log ((P : ℕ) : ℝ) ≤ Real.log (2 * J ^ 10) := Real.log_le_log hP0 hB2
      _ = Real.log 2 + 10 * Real.log J := by
        rw [Real.log_mul (by norm_num) hValueNeZero_34.ne', Real.log_pow]; push_cast; ring
      _ ≤ 11 * Real.log J := by linarith
end Arithmetic.E.PairUpper.ExpBd
end
end

section -- P.M29501
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- 逐步推得条件 PrNeZero82。 -/ theorem partsDep : PrNeZero82 := by
  intro n σ _ _ α γ hNeA a ha k p _ _ W η Λ 𝒥 l hK hη existsCongr hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, hENNRealGt, parts⟩ := CombToNNRealThry.cardBdE3 hNeA ha
  have dep : ∀ (l : Λ) m, subMemL (fun j => CombToNNRealThry.cardBd η Λ a (α, l, j)) (m + 1) ≤
      subMemL (fun j => CombToNNRealThry.cardBd η Λ a (γ, l, j)) m := fun l m => by
    rw [CombToNNRealThry.subMem5, CombToNNRealThry.subMem5]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, limNe 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (CombToNNRealThry.evNIdl E α γ (zMod32 (N v))) (CombToNNRealThry.cardBd η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := CombToNNRealThry.zMod34 (N v)
    simpa only [one_mul, CombToNNRealThry.expEqPoly] using CombToNNRealThry.comb3 hE hNeA 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := CombToNNRealThry.exliftA hs
  simp only [label]
  rw [CombToNNRealThry.expEqPoly, CombToNNRealThry.expEqPoly, CombToNNRealThry.comb3 hE hNeA 𝒥 hβ hχ dep, CombToNNRealThry.comb4 𝒥 hE, hENNRealGt,
    CombToNNRealThry.evalIdEqUniv hN fun t => 𝒥.comb (CombToNNRealThry.evNIdl E α γ t) (CombToNNRealThry.cardBd η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := CombToNNRealThry.sumEqCard 𝒥 hE hNeA hK hη existsCongr hl (b := CombToNNRealThry.cardBd η Λ b)
    (fun l m => by simp only [CombToNNRealThry.completionE, CombToNNRealThry.subMem5, hb, sub_self]) hc (parts η Λ) (card.symm ▸ hp) s
  have size := (CombToNNRealThry.sumBd29 (Finset.univ.map ⟨_, hN⟩) _ s).trans (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    CombToNNRealThry.combLeCard 𝒥 (CombToNNRealThry.zInfty hE hNeA t) hη existsCongr hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (CombToNNRealThry.valNonneg31 hη existsCongr)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := CombToNNRealThry.numNonneg (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (CombToNNRealThry.cardNonneg hη existsCongr hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]
/-- 清除分母后证明基数的比较关系。 -/ theorem cardNonneg_9 (n k t J lam L zilberHeights card s P : ℝ) (hn : 0 ≤ n) (hnt : n ≤ t) (ht : 20 ≤ t) (hJA : 20 ≤ J)
    (hPowLeJ_8 : t ^ 7 ≤ J) (hL : 0 ≤ L) (hLLeLam : L ≤ lam)
    (real51 : |zilberHeights - (1 - (1 / 2 : ℝ) ^ 2) / 2 * L ^ 2| ≤ 3 * (t⁻¹ ^ 2) * L ^ 2)
    (hc0 : 0 ≤ card) (hc : card ≤ 2 * t ^ 2) (hk0Aux : 0 ≤ k) (hk : k ≤ J) (hs0 : 0 ≤ s) (hs : s ≤ J)
    (hP : J ^ 10 ≤ P) : 0 ≤ t⁻¹ ^ 2 * (n * zilberHeights) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ∧
    t⁻¹ ^ 2 * (n * zilberHeights) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ≤ n * lam ^ 2 / (2 * t ^ 2) := by
  have t0 : 0 < t := by linarith
  have J0A : 0 < J := by linarith
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hValuePos_3 : 0 ≤ t⁻¹ ^ 2 := by positivity
  have hOneBd26 : t⁻¹ ^ 2 ≤ 1 / 400 := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have L2 : L ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hL hLLeLam 2
  rw [abs_le] at real51
  have hLBd2 : t⁻¹ ^ 2 * L ^ 2 ≤ 1 / 400 * L ^ 2 := mul_le_mul_of_nonneg_right hOneBd26 (sq_nonneg L)
  have row2 : 0 ≤ zilberHeights := by nlinarith [sq_nonneg L]
  have hLamEqSqNonneg : zilberHeights ≤ 2 / 5 * lam ^ 2 := by nlinarith [sq_nonneg L]
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ 2 + 2 * n + n * s := by positivity
  have hX : 2 + 2 * n + n * s ≤ 3 * t * J := by
    have : n * s ≤ t * J := mul_le_mul hnt hs hs0 t0.le
    nlinarith
  have hcomapA : card + 1 ≤ 3 * t ^ 2 := by nlinarith
  have hC : (card + 1) ^ 2 ≤ (3 * t ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hcomapA 2
  set Q := 2 * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 with hQEqAdd
  have LatticeSubmoduleCondition : 0 ≤ Q := by positivity
  have hQ : Q ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 := by
    have a1 : 2 * k ≤ 2 * J := by linarith
    have a2 : 2 * k * (2 + 2 * n + n * s) ≤ 2 * J * (3 * t * J) := mul_le_mul a1 hX xNeZeroIsHomogeneousXNotMem (by linarith)
    exact mul_le_mul a2 hC (by positivity) (by positivity)
  have hPowEqBy_15 : (1080 : ℝ) ≤ J ^ 7 := by
    have : (20 : ℝ) ^ 7 ≤ J ^ 7 := pow_le_pow_left₀ (by norm_num) hJA 7
    norm_num at this ⊢
    linarith
  have hQP : Q * (10 * t ^ 2) ≤ P := by
    have e1 : Q * (10 * t ^ 2) ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) := mul_le_mul_of_nonneg_right hQ (by positivity)
    have e2 : 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) = 540 * t ^ 7 * J ^ 2 := by ring
    have e3A : 540 * t ^ 7 * J ^ 2 ≤ 540 * J * J ^ 2 := by
      have := mul_le_mul_of_nonneg_right hPowLeJ_8 (sq_nonneg J)
      nlinarith
    have e4 : 540 * J * J ^ 2 ≤ J ^ 10 := by
      have : J ^ 10 = J ^ 7 * J ^ 3 := by ring
      rw [this]
      have h3 : 0 ≤ J ^ 3 := by positivity
      nlinarith
    linarith
  have A0A : 0 ≤ n * lam ^ 2 := by positivity
  have hCardEqLam : 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P = n * lam ^ 2 * (Q / P) := by
    rw [hQEqAdd]; ring
  have MvPolynomialIccCondition : Q / P ≤ 1 / (10 * t ^ 2) := by
    rw [div_le_div_iff₀ P0 (by positivity)]
    linarith
  have T2A : n * lam ^ 2 * (Q / P) ≤ n * lam ^ 2 * (1 / (10 * t ^ 2)) := mul_le_mul_of_nonneg_left MvPolynomialIccCondition A0A
  have T1 : t⁻¹ ^ 2 * (n * zilberHeights) ≤ t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLamEqSqNonneg hn) hValuePos_3
  have hsum : t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) + n * lam ^ 2 * (1 / (10 * t ^ 2)) = n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  have hLamEqMulNonneg_3 : 0 ≤ n * lam ^ 2 * (Q / P) := mul_nonneg A0A (div_nonneg LatticeSubmoduleCondition P0.le)
  rw [hCardEqLam]
  constructor
  · have : 0 ≤ t⁻¹ ^ 2 * (n * zilberHeights) := mul_nonneg hValuePos_3 (mul_nonneg hn row2)
    linarith
  · linarith
/-- 逐步推得条件 PrimesH。 -/ theorem logPowBd : PrimesH := by
  intro evalEval14 A d n W
  have hB := W.containsSpecialLinearLog
  have hT := W.log11
  have hJA : (0 : ℝ) ≤ W.J := by linarith [hB.hJBound]
  have hη := valNonneg19 hT.largeAux
  obtain ⟨𝒥, msSet35, -⟩ := hT.matNeZero
  have hl : ∀ x ∈ W.Λ, 0 < x ∧ ResGeo.hiEnd (srMem W.J) x ≤ ((lePrimes W.b W.J : ℕ) : ℝ) := fun x hx =>
    ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans (by exact_mod_cast logBd17)⟩
  refine ⟨?_, ?_⟩
  · intro P hP σ _ _ α γ a k hNeA ha hk
    obtain ⟨hc, h1, h2⟩ := powBoundAux_135 hJA hP
    obtain ⟨hCNImpl, hζ⟩ := msSet35 P h1 h2
    have coreA : 2 * k + 8 ≤ (P : ℕ) := hk.trans hc
    have key := evalEval14 hNeA a ha k (P : ℕ) (A.res P) (srMem W.J) W.Λ (𝒥 P h1 h2) ((lePrimes W.b W.J : ℕ) : ℝ) hCNImpl hη.1 hη.2
      hl coreA
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    refine le_trans ?_ (key E N β χ s hE hN hβ hs)
    have hpos : (0 : ℝ) < (⌈W.J ^ 10⌉₊ : ℝ) := by
      have : (0 : ℝ) < W.J ^ 10 := by have := hB.hJBound; positivity
      exact this.trans_le (Nat.le_ceil _)
    have hnum : 0 ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 * ((lePrimes W.b W.J : ℕ) : ℝ) ^ 2 := by positivity
    have hdivAux : 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((lePrimes W.b W.J : ℕ) : ℝ) ^ 2 / ((P : ℕ) : ℝ) ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) *
        (W.Λ.card + 1) ^ 2 * ((lePrimes W.b W.J : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) := div_le_div_of_nonneg_left hnum hpos (by exact_mod_cast hc)
    have e : W.srCard4 k (∑ q, (a q : ℝ)) = srMem W.J * (n * zilberHeights W.J W.Λ) + 2 * (n : ℝ) * k *
        (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 * ((lePrimes W.b W.J : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) := rfl
    rw [e]
    exact sub_le_sub_left (add_le_add le_rfl hdivAux) _
  · intro k s hk hs0 hs
    have ht : 11 * (n : ℝ) + 20 ≤ Real.log W.J := hB.hPowBd14.2.1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hLog12 : (20 : ℝ) ≤ Real.log W.J := by linarith
    have hPowLeJ_8 : Real.log W.J ^ 7 ≤ W.J := le_trans (pow_le_pow_right₀ (by linarith) (by have := hB.hBBd2; omega)) hB.hPowLeJ_3
    have hL : 0 < Real.log W.J ^ W.b := by positivity
    have hsq := rangeBdNonneg (θ := 1 / 2) (by norm_num) (by norm_num) hη.1 hη.2 hL
    have hcard : (W.Λ.card : ℝ) ≤ 2 * Real.log W.J ^ 2 := hT.card
    have hP : W.J ^ 10 ≤ (⌈W.J ^ 10⌉₊ : ℝ) := Nat.le_ceil _
    have := cardNonneg_9 n k (Real.log W.J) W.J ((lePrimes W.b W.J : ℕ) : ℝ) (Real.log W.J ^ W.b) (zilberHeights W.J W.Λ) W.Λ.card s
      (⌈W.J ^ 10⌉₊ : ℝ) hn (by linarith) hLog12 hB.hJBound hPowLeJ_8 hL.le logBd17 hsq (Nat.cast_nonneg _) hcard
      (Nat.cast_nonneg _) hk hs0 hs hP
    exact this
end Arithmetic.E.PairUpper
end
end

section -- P.M59175
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open Arithmetic.E
/-- 逐步推得条件 PrimesCond。 -/ theorem primesCond_2 : PrimesCond := by
  intro A d n S m m' q q' h hm hqqAux
  obtain ⟨B, hB, hq⟩ := h
  exact ⟨B, hB.trans hm, fun P hP logHt8 => hqqAux P hP (hq P hP logHt8)⟩
/-- 用线性估计证明条件 PrimesCond_2。 -/ theorem hBHq : PrimesCond_2 := by
  classical
  intro A d n S m m' q q' h h'
  obtain ⟨B, hB, hq⟩ := h
  obtain ⟨B', hB', hq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP logHt8 => ?_⟩
  · have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le B B'
    linarith
  · rw [Finset.mem_union, not_or] at logHt8
    exact ⟨hq P hP logHt8.1, hq' P hP logHt8.2⟩
/-- 逐步推得条件 PrimesCardCond_5。 -/ theorem primesCard : PrimesCardCond_5 := by
  classical
  intro A d n S ι s m r h
  have h' : ∀ i ∈ s, ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.W, P ∉ B → r i P := h
  choose! B hB hr using h'
  refine ⟨s.biUnion B, ?_, fun P hP logHt8 i hi => hr i hi P hP fun hPi => logHt8 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
  calc ((s.biUnion B).card : ℝ) ≤ ((∑ i ∈ s, (B i).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ = ∑ i ∈ s, ((B i).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hB
    _ = s.card * m := by rw [Finset.sum_const, nsmul_eq_mul]
/-- 用反证法证明条件 PrimesCardCond_6。 -/ theorem cardTransLt : PrimesCardCond_6 := by
  classical
  intro A d n S m q h hm
  obtain ⟨B, hB, hq⟩ := h
  have hlt : B.card < S.W.card := by exact_mod_cast hB.trans_lt hm
  obtain ⟨P, hPW, logHt8⟩ : ∃ P ∈ S.W, P ∉ B := by
    by_contra hcon
    push_neg at hcon
    exact absurd (Finset.card_le_card fun P hP => hcon P hP) (not_le.2 hlt)
  exact ⟨P, hPW, hq P hPW logHt8⟩
/-- 化简后得到条件 PrimesLogCond_6。 -/ theorem arithmeticAux_110 : PrimesLogCond_6 := by
  intro A d n S q h
  exact ⟨∅, by simp, fun P hP _ => h P hP⟩
/-- 以 T 为上界。 -/ theorem filterLeT_2 (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) (hf : ∀ P, 0 ≤ f P) {T ε : ℝ}
    (h : ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) ≤ T) : ((S.filter fun P => ε < f P).card : ℝ) * (ε * (1 / 2)) ≤ T := by
  classical
  calc _ = (S.filter fun P => ε < f P).card • (ε * (1 / 2)) := (nsmul_eq_mul _ _).symm
    _ ≤ ∑ P ∈ S.filter (fun P => ε < f P), f P * Real.log ((P : ℕ) : ℝ) := Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (APF.Ultralimits.PrimesCard2.logBd26 P.2) (by norm_num) (hf P)
    _ ≤ ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
          mul_nonneg (hf P) (Real.log_natCast_nonneg _)
    _ ≤ T := h
/-- 用反证法证明条件 PrimesLogCond_7。 -/ theorem filterLeDivIff : PrimesLogCond_7 := by
  classical
  intro A d n S f T ε hf hε hT
  refine ⟨S.W.filter fun P => ε < f P, ?_, fun P hP logHt8 => ?_⟩
  · rw [le_div_iff₀ hε]
    linarith [filterLeT_2 S.W f hf (ε := ε) (hT S.W)]
  · by_contra hcon
    exact logHt8 (Finset.mem_filter.2 ⟨hP, not_le.1 hcon⟩)
/-- 利用外延性证明条件 ExpIsUnitCond。 -/ theorem filterPrimes_3 : ExpIsUnitCond := by
  classical
  intro A d n S u T hu0 logNumField_3
  refine ⟨S.W.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u, ?_, fun P hP logHt8 => ?_⟩
  · have hc : (S.W.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u).card ≤ u.natAbs.primeFactors.card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) (fun P hP => ?_)
        (fun P _ Q _ h => Subtype.ext h)
      have hd := (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
      show (P : ℕ) ∈ u.natAbs.primeFactors
      rw [Nat.mem_primeFactors]
      exact ⟨P.2, by simpa using Int.natAbs_dvd_natAbs.2 hd, Int.natAbs_ne_zero.2 hu0⟩
    exact le_trans (by exact_mod_cast hc) (APF.Ultralimits.PrimesCard2.prBd hu0 logNumField_3)
  · have hnd : ¬ ((P : ℕ) : ℤ) ∣ u := fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)
    refine ⟨hnd, ?_⟩
    rw [ZMod.isUnit_intCast_iff_isCoprime]
    push_cast
    exact ((Nat.prime_iff_prime_int.1 P.2).coprime_iff_not_dvd.2 hnd).pow_left
end Arithmetic.E.PairUpper
end
end

section -- P.M37072
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open Ultralimits Ultralimits.BddDeg
/-- 证明与多项式有关的存在性结论。 -/ theorem resLim {R : UFTopUnif} (S : IndepH R) (mvPolynomialIff naturalAux_20 : ℕ → ℝ)
    (ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (S.A.res p.2) R.n)
    (lim : Tendsto (fun i => mvPolynomialIff i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (hTendstoGtLam_3 : Tendsto (fun i => naturalAux_20 i / S.lam i) (R.U : Filter ℕ) (𝓝 S.κ₁))
    (zeta : ∀ᶠ p in R.filterPrimes, SmOnePt (ζ p) (mvPolynomialIff p.1) (naturalAux_20 p.1) (S.lam p.1))
    (opTgt : ∀ ε > 0, ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), LocU (fun ω α => E α ω) → dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1) :
    ∃ S' : IndepH R, S'.κ = S.κ ∧ S'.κ₁ = S.κ₁ ∧ S'.mvPolynomialIff = mvPolynomialIff ∧
      ∀ q : ∀ p : ℕ × Nat.Primes, ∀ W : ResGeo.ResGG p.2, BotCases (p := p.2) W R.n → Prop,
        (∀ᶠ p in R.filterPrimes, q p _ (ζ p)) → ∀ᶠ p in R.filterPrimes, q p _ (S'.ζ p) :=
  ⟨{ S with
      mvPolynomialIff := mvPolynomialIff
      naturalAux_20 := naturalAux_20
      hTendstoGtLam := lim
      hTendstoGtLam_2 := hTendstoGtLam_3
      ζ := ζ
      lam3 := zeta
      rangeAux_3 := fun _ _ _ k _ hNeA ha hε => SideWindows.filterPrimesLam lim opTgt k hNeA ha hε
      lift := fun z hz j => by
        obtain ⟨L, y, E, size, adm, height, hat, red⟩ := S.lift z hz j
        exact ⟨L, y, E, size, adm, height, hat, SideWindows.distEqFilterPrimes opTgt hat.1 red⟩ }, rfl, rfl, rfl, fun _ h => h⟩
/-- 选取 S 使 S.κ = (1 - θ ^ 2) / 2。 -/ theorem filterPrimesEq_2 {A : AGG} (d : ArakDeg A) {C} (hA : d.NumMap C) {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1)
    (R : UFTopUnif) : ∃ S : IndepH R, S.κ = (1 - θ ^ 2) / 2 ∧ S.κ₁ = 1 - θ ∧ ∀ᶠ p in R.filterPrimes, ValMvP (S.ζ p) (S.mvPolynomialIff p.1) := by
  obtain ⟨b, C', Λ, ζ, ζ', hb, both, hκ, hκ₁⟩ := SideWindows.primesRes_3 (andLamBoundGt d hA) R.n h0 h1
  have hT := both.mono fun _ h => h.1
  have largeAux := R.hJA.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  let S : IndepH R := {
    A := A
    d := d
    c₀ := C
    hA := hA
    lam := fun i => lePrimes b (R.J i)
    tendstoGtLam_2 := tendsto_nat_ceil_atTop.comp ((tendstoGtLog_6 (by omega)).comp R.hJA)
    powBd15 := largeAux.mono fun i ht => (le_self_pow₀ (by linarith) (by omega)).trans logBd17
    lamLeExp := by
      filter_upwards [largeAux, R.hJA.eventually (logLePow_6 (b + 1) (by norm_num : (0 : ℝ) < 1 / 20))]
        with i ht le using (logBound_87 ht).trans le
    κ := (1 - θ ^ 2) / 2
    κ₁ := 1 - θ
    hValuePos_7 := by nlinarith
    mvPolynomialIff := fun i => zilberHeights (R.J i) (Λ (R.J i))
    naturalAux_20 := fun i => srMem3 (R.J i) (Λ (R.J i))
    hTendstoGtLam := hκ.comp R.tendstoFilter
    hTendstoGtLam_2 := hκ₁.comp R.tendstoFilter
    ζ := fun p => ζ (R.J p.1) p.2
    lam3 := filterPrimesSubringMembership hT
    rangeAux_3 := fun _ _ _ k _ hNeA ha hε => filterPrimes_5 hT hκ k hNeA ha hε
    lift := fun _ hz j => exliftA hA hb hT hκ hz j }
  have lim := SideWindows.tendstoGtAtTop_36 (g := fun J => zetaA (srMem J) (Λ J)) 2 (fun _ => sq_nonneg _) hκ
    (hT.mono fun _ h => SideWindows.sumBd18 (valNonneg19 h.largeAux).1 (valNonneg19 h.largeAux).2 fun l hl => (h.mem l hl).1)
  have hTendstoGtLam_3 := SideWindows.tendstoGtAtTop_36 (g := fun J => zeta2 (srMem J) (Λ J)) 1 (fun _ => Nat.cast_nonneg _) hκ₁
    (hT.mono fun _ h => by
      simpa only [pow_one] using
        SideWindows.windowSumBounds (valNonneg19 h.largeAux).1 (valNonneg19 h.largeAux).2 fun l hl => (h.mem l hl).1)
  have comapSm3 : ∀ᶠ p in R.filterPrimes, SideWindows.PrNeZeroSide (srMem (R.J p.1)) (Λ (R.J p.1)) (lePrimes b (R.J p.1))
      (ζ' (R.J p.1) p.2) (ζ (R.J p.1) p.2) := by
    filter_upwards [powBoundAux_316, R.tendstoFilterPrimes.eventually (filter3 both)] with p subA h using h.2 p.2 subA.1 subA.2
  have small := (tendstoSubringMembership.const_mul √(2 * R.n)).comp (R.tendstoFilter.comp R.tendstoFilterPrimes)
  rw [mul_zero] at small
  obtain ⟨S', e, e₁, mvPolynomialIff, keep⟩ := resLim S (fun i => zetaA (srMem (R.J i)) (Λ (R.J i)))
    (fun i => zeta2 (srMem (R.J i)) (Λ (R.J i))) (fun p => ζ' (R.J p.1) p.2) (lim.comp R.tendstoFilter)
    (hTendstoGtLam_3.comp R.tendstoFilter) (comapSm3.mono fun _ h => h.lam3) fun ε hε => by
      filter_upwards [comapSm3, small.eventually_le_const hε] with p h le σ _ _ E a hE
      exact (h.opTgt E a hE).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right le (by positivity)) (Nat.cast_nonneg _))
  refine ⟨S', e, e₁, ?_⟩
  rw [mvPolynomialIff]
  exact keep (fun p _ ξ => ValMvP ξ (zetaA (srMem (R.J p.1)) (Λ (R.J p.1)))) (comapSm3.mono fun _ h => h.exact)
end APF.PPM
end
end

section -- P.M82934
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- 用多项式估计证明条件 ErrPrimes。 -/ theorem hzNonneg : ErrPrimes := by
  intro A d n W j z hz hz'
  have hB := W.containsSpecialLinearLog
  have e : W.t = Real.log W.J := rfl
  rw [e] at hz
  have memComplSingletonIff : (20 : ℝ) ≤ Real.log W.J := by
    have := hB.hPowBd14.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hsq : Real.log W.J ^ 2 = Real.log W.J * Real.log W.J := sq _
  have hCt := mul_le_mul_of_nonneg_right hB.hPowBd14.1 (by linarith : (0 : ℝ) ≤ Real.log W.J)
  have hC : (W.C : ℝ) * Real.log W.J ≤ z := by linarith
  have hJ0Aux : (0 : ℝ) ≤ W.J := by linarith [hB.hJBound]
  have hz0Aux : 0 ≤ z := by nlinarith
  exact W.log11.exErrLog W.hA j hC hz' (ResGeo.sm83 hJ0Aux hz0Aux 0)
/-- 逐步推得 16 * t ^ k ≤ J。 -/ theorem powLeJ_3 {t J : ℝ} {b : ℕ} (ht : 20 ≤ t) (hpb : t ^ (10 * (b + 30)) ≤ J) (k : ℕ)
    (hk : k + 4 ≤ 10 * (b + 30)) : 16 * t ^ k ≤ J := by
  have exp148 : (16 : ℝ) ≤ t ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20) ht 4
    norm_num at this
    linarith
  calc 16 * t ^ k ≤ t ^ 4 * t ^ k := mul_le_mul_of_nonneg_right exp148 (by positivity)
    _ = t ^ (k + 4) := by ring
    _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) hk
    _ ≤ J := hpb
/-- 逐步推得 0 ≤ zilberHeights J Λ 等条件。 -/ theorem powNonneg_10 {J t : ℝ} {b : ℕ} {Λ : Finset ℝ} (ht : 0 ≤ t) (hη : 0 < srMem J ∧ srMem J < 1 / 4)
    (hmem : ∀ l ∈ Λ, 0 < l ∧ ResGeo.hiEnd (srMem J) l ≤ t ^ b) (hcard : (Λ.card : ℝ) ≤ 2 * t ^ 2) :
    0 ≤ zilberHeights J Λ ∧ zilberHeights J Λ ≤ 2 * t ^ 2 * t ^ (2 * b) := by
  obtain ⟨hValueNonneg_21, hOneBd22⟩ := hη
  have hlo : ∀ l ∈ Λ, 0 ≤ ResGeo.lo (srMem J) l ∧ ResGeo.lo (srMem J) l ≤ t ^ b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold ResGeo.hiEnd at h1
    unfold ResGeo.lo
    refine ⟨mul_nonneg h0.le (by linarith), le_trans ?_ h1⟩
    exact mul_le_mul_of_nonneg_left (by linarith) h0.le
  have hWLeD : 0 ≤ ResGeo.winMass (srMem J) ∧ ResGeo.winMass (srMem J) ≤ 1 := by
    unfold ResGeo.winMass
    have hpos : 0 < 1 - srMem J / 4 := by linarith
    have hr1 : 1 ≤ (1 + srMem J / 2) / (1 - srMem J / 4) := by
      rw [one_le_div hpos]; linarith
    have hr2Aux : (1 + srMem J / 2) / (1 - srMem J / 4) ≤ 2 := by
      rw [div_le_iff₀ hpos]; linarith
    refine ⟨Real.log_nonneg hr1, ?_⟩
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (1 + srMem J / 2) / (1 - srMem J / 4))
    linarith
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) hWLeD.1, ?_⟩
  calc zilberHeights J Λ ≤ Λ.card • (t ^ b) ^ 2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) hWLeD.2).trans (pow_le_pow_left₀ (hlo l hl).1 (hlo l hl).2 2)
    _ = (Λ.card : ℝ) * (t ^ b) ^ 2 := nsmul_eq_mul _ _
    _ ≤ 2 * t ^ 2 * (t ^ b) ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * t ^ 2 * t ^ (2 * b) := by ring
/-- 以 J ^ 2 为上界。 -/ theorem powBoundAux_927 {t J κ z c₀ x : ℝ} {b C : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (hJA : 20 ≤ J) (hz0Aux : 0 ≤ z)
    (hz : z ≤ 2 * J) (hValueNonneg_22 : 0 ≤ κ) (hκ : κ ≤ 2 * t ^ 2 * t ^ (2 * b)) (hx0 : 0 ≤ x) (hx : x + 1 ≤ t)
    (hc0 : c₀ ≤ t ^ 2) (hPowLeJ_6 : t ^ C ≤ J) (hpb : t ^ (10 * (b + 30)) ≤ J) :
    (1 + 3 / √t) * (x + 1) * κ * z + 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤ J ^ 2 := by
  have h9Aux : (3 : ℝ) ≤ √t := by
    have : √(9 : ℝ) ≤ √t := Real.sqrt_le_sqrt (by linarith)
    rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have h3 : 3 / √t ≤ 1 := by
    rw [div_le_one (by linarith)]; exact h9Aux
  have e1 : (1 + 3 / √t) * (x + 1) ≤ 2 * t := mul_le_mul (by linarith) hx (by positivity) (by norm_num)
  have e2 := mul_le_mul e1 hκ hValueNonneg_22 (by positivity)
  have e3A := mul_le_mul e2 hz hz0Aux (by positivity)
  have e4 : t ^ b * t ^ C ≤ t ^ b * J := mul_le_mul_of_nonneg_left hPowLeJ_6 (by positivity)
  have e5 : 2 * c₀ * (t ^ (b + 5)) ^ 2 ≤ 2 * t ^ 2 * (t ^ (b + 5)) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have e6 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤ 2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add e4 e5) (by positivity)
  have i1A : 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) = 8 * t ^ (2 * b + 3) * J := by ring
  have i2A : 2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) = 2 * t ^ (b + 2) * J + 4 * t ^ (2 * b + 14) := by ring
  have hJ0Aux : (0 : ℝ) ≤ J := by linarith
  have k1A := mul_le_mul_of_nonneg_right (powLeJ_3 ht hpb (2 * b + 3) (by omega)) hJ0Aux
  have k2A := mul_le_mul_of_nonneg_right (powLeJ_3 ht hpb (b + 2) (by omega)) hJ0Aux
  have k3 := powLeJ_3 ht hpb (2 * b + 14) (by omega)
  have hJJ : 4 * J ≤ J ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hJA]) hJ0Aux
  have hsq : J ^ 2 = J * J := sq J
  linarith
/-- 清除分母后证明 c ≤ 2 * J ^ 4。 -/ theorem cLePow_9 {c J : ℝ} (hJA : 0 < J) (h : c * (J⁻¹ ^ 2 * (1 / 2)) ≤ J ^ 2) : c ≤ 2 * J ^ 4 := by
  have e : c = c * (J⁻¹ ^ 2 * (1 / 2)) * (2 * J ^ 2) := by
    field_simp
  rw [e]
  calc _ ≤ J ^ 2 * (2 * J ^ 2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2 * J ^ 4 := by ring
/-- 给出 2 * (((p ^ n : ℕ)) : ℝ) / Real.exp z 的上界。 -/ theorem expLePow_21 {J z : ℝ} {n p : ℕ} (hJA : 20 ≤ J) (ht : 11 * (n : ℝ) + 20 ≤ Real.log J)
    (hz : Real.log J ^ 2 ≤ z) (hp : (p : ℝ) ≤ 2 * J ^ 10) : 2 * (((p ^ n : ℕ)) : ℝ) / Real.exp z ≤ J⁻¹ ^ 4 := by
  have hJ0Aux : 0 < J := by linarith
  have hn0Aux : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hExpEqExpLog : Real.exp (Real.log J) = J := Real.exp_log hJ0Aux
  have hSumMemRange : (((p ^ n : ℕ)) : ℝ) ≤ J ^ (11 * n) := by
    push_cast
    have hZMod9 : 2 * J ^ 10 ≤ J ^ 11 := by
      rw [show J ^ 11 = J * J ^ 10 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (p : ℝ) ^ n ≤ (2 * J ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp n
      _ ≤ (J ^ 11) ^ n := pow_le_pow_left₀ (by positivity) hZMod9 n
      _ = J ^ (11 * n) := by rw [← pow_mul]
  have hX : 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ Real.exp z := by
    calc 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ J * J ^ (11 * n) * J ^ 4 := by
          gcongr
          linarith
      _ = J ^ (11 * n + 5) := by ring
      _ = Real.exp (((11 * n + 5 : ℕ) : ℝ) * Real.log J) := by rw [Real.exp_nat_mul, hExpEqExpLog]
      _ ≤ Real.exp z := by
          rw [Real.exp_le_exp]
          push_cast
          have : (11 * (n : ℝ) + 5) * Real.log J ≤ Real.log J * Real.log J := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          nlinarith
  rw [div_le_iff₀ (Real.exp_pos z)]
  calc 2 * (((p ^ n : ℕ)) : ℝ) = J⁻¹ ^ 4 * (2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4) := by
        field_simp
    _ ≤ J⁻¹ ^ 4 * Real.exp z := mul_le_mul_of_nonneg_left hX (by positivity)
/-- 以 2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) 为上界。 -/ theorem powBoundAux_864 {t J e : ℝ} {b : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (hpb : t ^ (10 * (b + 30)) ≤ J)
    (he0 : 0 ≤ e) (he : e ≤ J⁻¹ ^ 2) : 2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * e)) ≤ 2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) := by
  have ht0Aux : 0 < t := by linarith
  have hBernoulliEqBernoulli'EqZeroOfOdd : t ^ b * (2 * t⁻¹ ^ 5) = 2 * t ^ (b - 5) := by
    have : t ^ b = t ^ (b - 5) * t ^ 5 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this]
    field_simp
  have k4 := powLeJ_3 ht hpb (b + 5) (by omega)
  have hp1 : (1 : ℝ) ≤ t ^ (b + 5) := one_le_pow₀ (by linarith)
  have hJA : 1 ≤ J := by linarith
  have hJJ : J ≤ J ^ 2 := by
    simpa only [one_mul, sq] using mul_le_mul_of_nonneg_right hJA (zero_le_one.trans hJA)
  have hJ2 : 8 * t ^ (b + 5) ≤ J ^ 2 := by linarith
  have hs : 8 * t ^ (b + 5) * e ≤ 1 := by
    calc 8 * t ^ (b + 5) * e ≤ J ^ 2 * J⁻¹ ^ 2 := mul_le_mul hJ2 he he0 (by positivity)
      _ = 1 := by field_simp
  have hsq1 : √(8 * t ^ (b + 5) * e) ≤ 1 := (Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one
  rw [hBernoulliEqBernoulli'EqZeroOfOdd]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith
open Classical in
/-- 逐步推得条件 ErrH。 -/ theorem hzErr : ErrH := by
  intro srMem2 A d n W j z hz hz'
  obtain ⟨y, suppLeLog, err, ⟨fin, lab⟩, sl⟩ := srMem2 W j z hz hz'
  have hB := W.containsSpecialLinearLog
  have e : W.t = Real.log W.J := rfl
  simp only [PairUpper.srMem2, PairUpper.srCard2, PairUpper.srCard, PairUpper.srMem7, e] at hz hz' ⊢
  have hn0Aux : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hLog12 : (20 : ℝ) ≤ Real.log W.J := by linarith [hB.hPowBd14.2.1]
  have hJ0Aux : 0 < W.J := by linarith [hB.hJBound]
  have hz0Aux : 0 ≤ z := by nlinarith
  have hκ : 0 ≤ zilberHeights W.J W.Λ ∧ zilberHeights W.J W.Λ ≤ 2 * Real.log W.J ^ 2 * Real.log W.J ^ (2 * W.b) :=
    powNonneg_10 (by linarith) (valNonneg19 W.log11.largeAux) W.log11.mem W.log11.card
  have hj : ((j : ℕ) : ℝ) + 1 ≤ Real.log W.J := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    linarith [hB.hPowBd14.2.1]
  have hH := powBoundAux_927 hLog12 hB.hBBd2 hB.hJBound hz0Aux hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj hB.hPowBd14.2.2
    hB.hPowLeJ_4 hB.hPowLeJ_3
  have hD := d.valNonneg4 fin
  have hsum : ∑ P ∈ primes5 W.J, err P * Real.log ((P : ℕ) : ℝ) ≤ W.J ^ 2 := by
    linarith [sl.height (primes5 W.J)]
  have hM2 := cLePow_9 hJ0Aux (filterLeT_2 (primes5 W.J) err sl.valueNonneg_13 (ε := W.J⁻¹ ^ 2) hsum)
  have hB1 : (((primes5 W.J).filter fun P : Nat.Primes => P.1 ∈ suppLeLog).card : ℝ) ≤ suppLeLog.card := by
    have hsub : ((primes5 W.J).filter fun P : Nat.Primes => P.1 ∈ suppLeLog).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ suppLeLog := by
      intro x hx
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hx
      exact (Finset.mem_filter.1 hP).2
    exact_mod_cast (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)
  refine ⟨y, (primes5 W.J).filter fun P => P.1 ∈ suppLeLog ∨ W.J⁻¹ ^ 2 < err P, fin, lab, ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    have q1A : Real.log W.J ^ W.b * Real.log W.J ^ W.C = Real.log W.J ^ (W.b + W.C) := by ring
    have q2A : (Real.log W.J ^ (W.b + 5)) ^ 2 = Real.log W.J ^ (2 * W.b + 10) := by ring
    rw [q1A, q2A] at h0
    exact h0
  · have hsub : ((primes5 W.J).filter fun P => P.1 ∈ suppLeLog ∨ W.J⁻¹ ^ 2 < err P) ⊆
        ((primes5 W.J).filter fun P : Nat.Primes => P.1 ∈ suppLeLog) ∪ ((primes5 W.J).filter fun P => W.J⁻¹ ^ 2 < err P) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hP.2 with h | h
      · exact Or.inl ⟨hP.1, h⟩
      · exact Or.inr ⟨hP.1, h⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc' : (((primes5 W.J).filter fun P => P.1 ∈ suppLeLog ∨ W.J⁻¹ ^ 2 < err P).card : ℝ) ≤
        (((primes5 W.J).filter fun P : Nat.Primes => P.1 ∈ suppLeLog).card : ℝ) +
          (((primes5 W.J).filter fun P => W.J⁻¹ ^ 2 < err P).card : ℝ) := by exact_mod_cast hc
    linarith [sl.hCardLeLog]
  · intro P hP logHt8
    have hnot : ¬ (P.1 ∈ suppLeLog ∨ W.J⁻¹ ^ 2 < err P) := fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)
    push_neg at hnot
    obtain ⟨-, h1, h2⟩ := powBoundAux_135 hJ0Aux.le hP
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    obtain ⟨E, squarefree10, hMaxEqBy⟩ := zLeExp z ((P : ℕ) ^ n)
    have submoduleZMod_124 := (hMaxEqBy hz0Aux).trans (expLePow_21 hB.hJBound hB.hPowBd14.2.1 hz h2)
    refine ⟨E, by unfold ZMod2; exact ⟨squarefree10, submoduleZMod_124⟩, ?_⟩
    exact (sl.red P h1 h2 hnot.1 E squarefree10 submoduleZMod_124).trans
      (powBoundAux_864 hLog12 hB.hBBd2 hB.hPowLeJ_3 (sl.valueNonneg_13 P) hnot.2)
end Arithmetic.E.PairUpper
end
end

section -- P.M10955
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- 以 L ^ 2 * J / t ^ 17 为上界。 -/ theorem powBoundAux_640 (t X Y J c L : ℝ) (t1 : 1 ≤ t) (hX : 4 * t ^ 19 ≤ X) (hY0Aux : 0 ≤ Y) (hY : Y ≤ J)
    (hJA : 8 * t ^ 31 ≤ J) (hc0 : 0 ≤ c) (hc : c ≤ t ^ 2) (hL : X ≤ L) : 2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) ≤ L ^ 2 * J / t ^ 17 := by
  have evalEqAbove : 0 < t := by linarith
  have hPowEqPowPos_8 : 0 < t ^ 17 := pow_pos evalEqAbove 17
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ X := le_trans (by positivity) hX
  have J0A : 0 ≤ J := le_trans (by positivity) hJA
  rw [le_div_iff₀ hPowEqPowPos_8]
  have a1 : 2 * t ^ 19 * X * Y ≤ X * X * J / 2 := by
    have h1 : 2 * t ^ 19 * Y ≤ X / 2 * J := mul_le_mul (by linarith) hY hY0Aux (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 xNeZeroIsHomogeneousXNotMem]
  have a2 : 4 * c * t ^ 29 * X * X ≤ X * X * J / 2 := by
    have h2 : 4 * c * t ^ 29 ≤ J / 2 := by
      have : c * t ^ 29 ≤ t ^ 2 * t ^ 29 := mul_le_mul_of_nonneg_right hc (by positivity)
      have e : t ^ 2 * t ^ 29 = t ^ 31 := by ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg xNeZeroIsHomogeneousXNotMem xNeZeroIsHomogeneousXNotMem)]
  have a3 : X * X ≤ L ^ 2 := by rw [sq]; exact mul_le_mul hL hL xNeZeroIsHomogeneousXNotMem (xNeZeroIsHomogeneousXNotMem.trans hL)
  calc 2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) * t ^ 17
        = 2 * t ^ 19 * X * Y + 4 * c * t ^ 29 * X * X := by ring
    _ ≤ X * X * J := by linarith
    _ ≤ L ^ 2 * J := mul_le_mul_of_nonneg_right a3 J0A
/-- 给出 2 * t ^ 2 * (3 + 2 * t ^ k) 的上界。 -/ theorem powBoundAux_823 (t L : ℝ) (k : ℕ) (hTBd5 : 20 ≤ t) (hk : 15 ≤ k) (hL : t ^ k * t ^ 5 ≤ L) :
    2 * t ^ 2 * (3 + 2 * t ^ k) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
  have evalEqAbove : 0 < t := by linarith
  have q : 0 ≤ 4 / t ^ 3 + 1 / t ^ 5 := by positivity
  have e : t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) = 4 * t ^ 2 * t ^ k + t ^ k := by
    field_simp
  have idealA2 : 6 * t ^ 2 ≤ t ^ k := by
    have h3 : t ^ 3 ≤ t ^ k := pow_le_pow_right₀ (by linarith) (by omega)
    have e3A : t ^ 3 = t * t ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_right hTBd5 (sq_nonneg t)]
  calc 2 * t ^ 2 * (3 + 2 * t ^ k) ≤ t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) := by rw [e]; nlinarith
    _ ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := mul_le_mul_of_nonneg_right hL q
/-- 分情况证明条件 Primes2。 -/ theorem castNonnegLog : Primes2 := by
  intro sizes7 isInt182 sizes6 hZImpl hK A d n W 𝔖 h𝔖 hc
  have hB := W.containsSpecialLinearLog
  have hTBd5 : (20 : ℝ) ≤ W.t := by
    have h := hB.hPowBd14.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    show (20 : ℝ) ≤ Real.log W.J
    linarith
  have t0 : 0 ≤ W.t := by linarith
  have t1 : 1 ≤ W.t := by linarith
  have tpos : 0 < W.t := by linarith
  have tb : W.t ^ (10 * (W.b + 30)) ≤ W.J := hB.hPowLeJ_3
  have fromRowsEqMul : ∀ i : ℕ, i ≤ 500 → W.t ^ i ≤ W.J := fun i hi =>
    (pow_le_pow_right₀ t1 (by have := hB.hBBd2; omega)).trans tb
  have hNameA : 0 < W.J := by have := hB.hJBound; linarith
  have hJ1 : 1 ≤ W.J := by have := hB.hJBound; linarith
  have hPowEqBy_84 : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) hTBd5 4
    have := fromRowsEqMul 4 (by norm_num)
    norm_num at h4 ⊢
    linarith
  have hPow88 : W.t ^ 2 ≤ 2 * W.J := by have := fromRowsEqMul 2 (by norm_num); linarith
  have hPow93 : W.t ^ 3 ≤ W.J := fromRowsEqMul 3 (by norm_num)
  have F : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes), W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      (A.IsFinGenerated y ∧ BinFm.IntStep y W.srMem7 ∧ d.D y ≤ (1 + W.srMem2) * ((j : ℕ) + 1) * zilberHeights W.J W.Λ * z + W.srCard2 ∧
      (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * idealNeZero W.J + 2 * W.J ^ 4 ∧
      ∀ P ∈ primes5 W.J, P ∉ B → ∃ E, ZMod2 ((P : ℕ) ^ n) (fun _ : Unit => ResGeo.sm60 z 0) E (W.J⁻¹ ^ 4) ∧
        dist (A.reduceFil P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.srCard) := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := isInt182 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := isInt182 W j (W.t ^ 2) le_rfl hPow88
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B hyBAux using F
  set Ball : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j with padicNormA
  have hBallEqBy_2 : (Ball.card : ℝ) ≤ (idealNeZero W.J : ℝ) / 50 + W.J ^ 5 := by
    set X : ℝ := 2 * W.t⁻¹ ^ 3 * idealNeZero W.J + 2 * W.J ^ 4 with hX
    have h1 : Ball.card ≤ ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
    have h2 : (((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ)) : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, X := by
      push_cast
      exact Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (hyBAux z j (h𝔖 z hz)).2.2.2.1
    have h3 : (∑ z ∈ 𝔖, ∑ _j : Fin n, X) = (𝔖.card : ℝ) * n * X := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have addBd7 : W.t ^ 3 * W.t⁻¹ ^ 3 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ tpos.ne', one_pow]
    have hPowEqPowNonneg_3 : 0 ≤ W.t⁻¹ ^ 3 := pow_nonneg (inv_nonneg.2 t0) 3
    have e1 : (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ 1 / 100 := by
      calc (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ (W.t ^ 3 / 100) * W.t⁻¹ ^ 3 := mul_le_mul_of_nonneg_right (by linarith) hPowEqPowNonneg_3
        _ = (W.t ^ 3 * W.t⁻¹ ^ 3) / 100 := by ring
        _ = 1 / 100 := by rw [addBd7]
    have hIsEqIdeal : (n : ℝ) * 𝔖.card ≤ W.J / 100 := by linarith
    have e2 : (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) ≤ W.J / 100 * (2 * W.J ^ 4) := mul_le_mul_of_nonneg_right hIsEqIdeal (by positivity)
    have hP0 : (0 : ℝ) ≤ idealNeZero W.J := Nat.cast_nonneg _
    have e3A := mul_le_mul_of_nonneg_right e1 hP0
    have Gcd2 : 0 ≤ W.J ^ 5 := by positivity
    calc (Ball.card : ℝ) ≤ (𝔖.card : ℝ) * n * X := by
          rw [← h3]; exact le_trans (by exact_mod_cast h1) h2
      _ = 2 * ((n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 * idealNeZero W.J) + (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) := by
          rw [hX]; ring
      _ ≤ (idealNeZero W.J : ℝ) / 50 + W.J ^ 5 := by linarith only [e2, e3A, Gcd2]
  obtain ⟨hcard, hIcoInclusion⟩ := sizes7 W.J hPowEqBy_84 Ball hBallEqBy_2
  have hsub : ∀ P ∈ primes5 W.J \ Ball, P ∈ primes5 W.J := fun P hP => (Finset.mem_sdiff.1 hP).1
  have hl : ((lePrimes W.b W.J : ℝ≥0) : ℝ) = ((lePrimes W.b W.J : ℕ) : ℝ) := NNReal.coe_natCast _
  have hlam : W.t ^ W.b ≤ ((lePrimes W.b W.J : ℕ) : ℝ) := Nat.le_ceil _
  have hKW := hK W
  have c0 : 0 ≤ W.c₀ := W.hA.nonneg
  refine ⟨{
    c₀ := W.c₀
    hA := W.hA
    W := primes5 W.J \ Ball
    pmin := ⌈W.J ^ 10⌉₊
    real18 := 11 * W.t
    hP := fun P hP => ⟨(hIcoInclusion P (hsub P hP)).2.2.1, (hIcoInclusion P (hsub P hP)).2.2.2⟩
    lam := (lePrimes W.b W.J : ℝ≥0)
    κ := zilberHeights W.J W.Λ
    κ₁ := srMem3 W.J W.Λ
    κ' := PPM.zetaA (srMem W.J) W.Λ
    hValueNonneg_3 := le_trans (by positivity) hKW.1
    eXA := W.srCard3
    ζ := W.ζ
    ζ' := W.ζ'
    lam3 := fun P hP => (hZImpl W P (hsub P hP)).1
    unit := by
      intro P hP
      exact (hZImpl W P (hsub P hP)).2.2.2
    exact := fun P hP => (hZImpl W P (hsub P hP)).2.1
    opTgt := by
      intro P hP
      exact (hZImpl W P (hsub P hP)).2.2.1
    srScale2 := W.srCard4
    cbA := by
      intro P hP
      exact (sizes6 W).1 P (hsub P hP)
    sizes := 𝔖
    hZNonneg := fun z hz => le_trans (pow_nonneg t0 2) (h𝔖 z hz).1
    hEvenA := W.srMem7
    hL := W.srMem2
    logAck := W.srCard2
    eL := W.srCard
    real26 := W.J⁻¹ ^ 4
    lift := y
    lift_spec := by
      intro z hz j
      obtain ⟨h1, h2, h3, -, h5⟩ := hyBAux z j (h𝔖 z hz)
      refine ⟨h1, h2, h3, fun P hP => h5 P (hsub P hP) fun logHt8 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, logHt8⟩⟩
    ratFuncSubmodule := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    TrdegOverCondition := W.J ^ 3
    η := W.J⁻¹ ^ 2
    one_le := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    hValuePos_2 := pow_pos (inv_pos.2 hNameA) 2 }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { card := hcard
      subA := fun P hP => ⟨(hIcoInclusion P (hsub P hP)).1, (hIcoInclusion P (hsub P hP)).2.1⟩
      pmin := Nat.le_ceil _
      real18 := rfl
      c₀ := hB.hPowBd14.2.2
      lam := ?_
      zilberHeights := ?_
      eXA := ?_
      srScale2 := ?_
      hEvenA := Nat.floor_le (pow_nonneg t0 _)
      hL := rfl
      logAck := ?_
      eL := ?_
      real26 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      ratFuncSubmodule := rfl
      TrdegOverCondition := rfl
      η := rfl }
  · show ((lePrimes W.b W.J : ℝ≥0) : ℝ) = ((⌈W.t ^ W.b⌉₊ : ℕ) : ℝ)
    rw [hl]
    rfl
  · show ((lePrimes W.b W.J : ℝ≥0) : ℝ) ^ 2 / 3 ≤ zilberHeights W.J W.Λ ∧ zilberHeights W.J W.Λ ≤ PPM.zetaA (srMem W.J) W.Λ ∧
      PPM.zetaA (srMem W.J) W.Λ ≤ (1 + 3 / W.t ^ 2) * zilberHeights W.J W.Λ ∧ PPM.zetaA (srMem W.J) W.Λ ≤ 2 / 5 * ((lePrimes W.b W.J : ℝ≥0) : ℝ) ^ 2
    rw [hl]
    exact hKW
  · show 0 ≤ W.srCard3 ∧ W.srCard3 ≤ √(2 * n) * ((lePrimes W.b W.J : ℝ≥0) : ℝ) / W.t ^ 2
    rw [hl]
    unfold PairUpper.srCard3 srMem
    refine ⟨by positivity, le_of_eq ?_⟩
    show √(2 * n) * (Real.log W.J)⁻¹ ^ 2 * ((lePrimes W.b W.J : ℕ) : ℝ) = √(2 * n) * ((lePrimes W.b W.J : ℕ) : ℝ) / Real.log W.J ^ 2
    ring
  · intro k s hk hs0 hs
    show 0 ≤ W.srCard4 k s ∧ W.srCard4 k s ≤ n * ((lePrimes W.b W.J : ℝ≥0) : ℝ) ^ 2 / (2 * W.t ^ 2)
    rw [hl]
    exact (sizes6 W).2 k s hk hs0 hs
  · show 0 ≤ W.srCard2 ∧ W.srCard2 ≤ ((lePrimes W.b W.J : ℝ≥0) : ℝ) ^ 2 * W.J / W.t ^ 17
    rw [hl]
    have eA : W.srCard2 = 2 * W.t ^ 2 * (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
      unfold PairUpper.srCard2
      ring
    rw [eA]
    refine ⟨by positivity, ?_⟩
    have hX : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
      have memComplSingletonIff : W.t ^ 20 ≤ W.t ^ W.b := pow_le_pow_right₀ t1 (by have := hB.hBBd2; omega)
      have memComplSingletonIff_6 := pow_nonneg t0 19
      calc 4 * W.t ^ 19 ≤ 20 * W.t ^ 19 := by linarith
        _ ≤ W.t * W.t ^ 19 := mul_le_mul_of_nonneg_right hTBd5 memComplSingletonIff_6
        _ = W.t ^ 20 := by ring
        _ ≤ W.t ^ W.b := memComplSingletonIff
    have hPowEqLeSelfPow_3 : 8 * W.t ^ 31 ≤ W.J := by
      have h32 := fromRowsEqMul 32 (by norm_num)
      have h31 := pow_nonneg t0 31
      calc 8 * W.t ^ 31 ≤ 20 * W.t ^ 31 := by linarith
        _ ≤ W.t * W.t ^ 31 := mul_le_mul_of_nonneg_right hTBd5 h31
        _ = W.t ^ 32 := by ring
        _ ≤ W.J := h32
    exact powBoundAux_640 W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ t1 hX (pow_nonneg t0 _) hB.hPowLeJ_4 hPowEqLeSelfPow_3 c0 hB.hPowBd14.2.2 hlam
  · show W.srCard ≤ ((lePrimes W.b W.J : ℝ≥0) : ℝ) * (4 / W.t ^ 3 + 1 / W.t ^ 5)
    rw [hl]
    unfold PairUpper.srCard
    have hBernoulliEqBernoulli'EqZeroOfOdd : 5 ≤ W.b := by have := hB.hBBd2; omega
    refine powBoundAux_823 W.t _ (W.b - 5) hTBd5 (by have := hB.hBBd2; omega) ?_
    rw [← pow_add, Nat.sub_add_cancel hBernoulliEqBernoulli'EqZeroOfOdd]
    exact hlam
end Arithmetic.E.PairUpper
end
end

section -- P.M62582
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
/-- 清除分母后证明条件 ContainsSpecialLinearLamCond。 -/ theorem powBoundCastNonneg : ContainsSpecialLinearLamCond := by
  intro A d n S b C J t hN hB
  have hByEq_5 := hB.hJBound
  have hJ0Aux : (0:ℝ) ≤ J := by linarith
  have hJ1 : (1:ℝ) ≤ J := by linarith
  have hIdealEqBy : (0:ℝ) < J := by linarith
  obtain ⟨_, subIff_4, _⟩ := hB.hPowBd14
  have hn0Aux : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hLog12 : (20:ℝ) ≤ t := by linarith
  have ht1Aux : (1:ℝ) ≤ t := by linarith
  have ht0Aux : (0:ℝ) < t := by linarith
  have hPowEqBy_109 : t ^ 500 ≤ J := by
    have hb := hB.hBBd2
    calc t ^ 500 ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ ht1Aux (by omega)
      _ ≤ J := hB.hPowLeJ_3
  set w : ℝ := J ^ (1/24 : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hIdealEqBy _
  have hw1 : 1 ≤ w := Real.one_le_rpow hJ1 (by norm_num)
  have hwJ : w ^ 24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux]; norm_num
  have vAdd_7 : J ^ (1/4 : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux]; norm_num
  have hMapDivEq_4 : J ^ (-7/8 : ℝ) = (w ^ 21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux, ← Real.rpow_neg hJ0Aux]; norm_num
  have hPowEqU : J ^ (-1/3 : ℝ) = (w ^ 8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux, ← Real.rpow_neg hJ0Aux]; norm_num
  have isLtAux_6 : (S.ratFuncSubmodule : ℝ) ≤ w ^ 6 := by
    rw [hN.ratFuncSubmodule, ← vAdd_7]; exact Nat.floor_le (Real.rpow_nonneg hJ0Aux _)
  have ht2Aux : t ^ 2 ≤ J := le_trans (pow_le_pow_right₀ ht1Aux (by norm_num)) hPowEqBy_109
  have hByEq_2 : S.lamBinEntropy_2 ≤ 5 * J ^ 5 := by
    have hR2Impl : (S.ratFuncSubmodule : ℝ) ^ 2 ≤ J := by
      calc (S.ratFuncSubmodule : ℝ) ^ 2 ≤ (w ^ 6) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) isLtAux_6 2
        _ = w ^ 12 := by ring
        _ ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        _ = J := hwJ
    have hX : S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ J ^ 2 := by
      calc S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ t ^ 2 * (S.ratFuncSubmodule : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hN.c₀ (by positivity)
        _ ≤ J * J := mul_le_mul ht2Aux hR2Impl (by positivity) hJ0Aux
        _ = J ^ 2 := by ring
    have h4 : 4 * J ^ 2 ≤ J ^ 3 := by nlinarith [sq_nonneg J]
    have hJne : J ≠ 0 := hIdealEqBy.ne'
    show 4 * (S.TrdegOverCondition + S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) / S.η ≤ 5 * J ^ 5
    rw [hN.TrdegOverCondition, hN.η, div_le_iff₀ (by positivity)]
    have e : 5 * J ^ 5 * J⁻¹ ^ 2 = 5 * J ^ 3 := by field_simp <;> ring
    rw [e]
    linarith
  have htrAux : S.algIndepEqZero ≤ 3 * J ^ (-7/8 : ℝ) := by
    rw [hMapDivEq_4]
    show Real.sqrt (8 * S.ratFuncSubmodule * S.η) ≤ _
    rw [hN.η, ← hwJ]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hwne : w ≠ 0 := hw0.ne'
    calc 8 * (S.ratFuncSubmodule : ℝ) * ((w ^ 24)⁻¹) ^ 2 ≤ 8 * w ^ 6 * ((w ^ 24)⁻¹) ^ 2 := by gcongr
      _ = 8 / w ^ 42 := by field_simp <;> ring
      _ ≤ 9 / w ^ 42 := by gcongr; norm_num
      _ = (3 * (w ^ 21)⁻¹) ^ 2 := by field_simp <;> ring
  refine ⟨hByEq_2, htrAux, ?_⟩
  intro p hp0 hp
  rw [hPowEqU] at hp
  have hwt : 32 * t ^ 14 ≤ w ^ 8 := by
    have idealMembershipAddBound : (20:ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) hLog12 4
    have h3 : (32 * t ^ 14) ^ 3 ≤ (w ^ 8) ^ 3 := by
      calc (32 * t ^ 14) ^ 3 = 32768 * t ^ 42 := by ring
        _ ≤ t ^ 4 * t ^ 42 := by gcongr; norm_num at idealMembershipAddBound; linarith
        _ = t ^ 46 := by ring
        _ ≤ t ^ 500 := pow_le_pow_right₀ ht1Aux (by norm_num)
        _ ≤ J := hPowEqBy_109
        _ = w ^ 24 := hwJ.symm
        _ = (w ^ 8) ^ 3 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
  have hPowEq_347 : 0 < w ^ 8 := by positivity
  have hPowEqOneLePow_32 : (1:ℝ) ≤ t ^ 14 := one_le_pow₀ ht1Aux
  have hPowEq_381 : (4:ℝ) ≤ w ^ 8 := by linarith
  set q : ℝ := 2 * (w ^ 8)⁻¹ with hq
  have hCastPos : 0 < q := by positivity
  have hByEq_278 : q ≤ 2⁻¹ := by
    calc q = 2 * (w ^ 8)⁻¹ := hq
      _ ≤ 2 * (4:ℝ)⁻¹ := by gcongr
      _ = 2⁻¹ := by norm_num
  have hq1Aux : 1 - q > 0 := by linarith
  have hHp : Real.binEntropy p ≤ Real.binEntropy q := Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, le_trans hp hByEq_278⟩ ⟨hCastPos.le, hByEq_278⟩ hp
  have mvPolynomialEval_43 : Real.binEntropy q ≤ q * t + q := by
    unfold Real.binEntropy
    have hA : Real.log q⁻¹ ≤ t := by
      have hInvLtOneOfOneLtEq : q⁻¹ ≤ J := by
        rw [hq, mul_inv, inv_inv, ← hwJ]
        have : w ^ 8 ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        linarith
      calc Real.log q⁻¹ ≤ Real.log J := Real.log_le_log (inv_pos.mpr hCastPos) hInvLtOneOfOneLtEq
        _ ≤ t := hB.logBd7
    have hB' : (1 - q) * Real.log (1 - q)⁻¹ ≤ q := by
      have h1 := Real.one_sub_inv_le_log_of_pos hq1Aux
      have h2 : (1 - q) * (1 - (1 - q)⁻¹) ≤ (1 - q) * Real.log (1 - q) := mul_le_mul_of_nonneg_left h1 hq1Aux.le
      have h3 : (1 - q) * (1 - (1 - q)⁻¹) = -q := by
        rw [mul_sub, mul_inv_cancel₀ hq1Aux.ne']; ring
      rw [Real.log_inv]
      linarith
    have hA' : q * Real.log q⁻¹ ≤ q * t := mul_le_mul_of_nonneg_left hA hCastPos.le
    linarith
  have hX : Real.binEntropy p + p * (n * S.real18) ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := by
    rw [hN.real18]
    have hpn : p * (n * (11 * t)) ≤ q * (n * (11 * t)) := mul_le_mul_of_nonneg_right hp (by positivity)
    have httAux : t * (11 * (n : ℝ) + 20) ≤ t * t := mul_le_mul_of_nonneg_left subIff_4 ht0Aux.le
    have hkeyAux : t + 1 + n * (11 * t) ≤ t ^ 2 := by nlinarith
    have hk : q * (t + 1 + n * (11 * t)) ≤ q * t ^ 2 := mul_le_mul_of_nonneg_left hkeyAux hCastPos.le
    have hq2Aux : 2 * t ^ 2 * (w ^ 8)⁻¹ = q * t ^ 2 := by rw [hq]; ring
    rw [hq2Aux]
    nlinarith
  have hsq : Real.sqrt (Real.binEntropy p + p * (n * S.real18)) ≤ 1 / (4 * t ^ 6) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have e1 : 2 * t ^ 2 * (w ^ 8)⁻¹ = (2 * t ^ 2) / w ^ 8 := by ring
    have e2 : (1 / (4 * t ^ 6)) ^ 2 = 1 / (16 * t ^ 12) := by ring
    calc _ ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := hX
      _ ≤ (1 / (4 * t ^ 6)) ^ 2 := by
        rw [e1, e2, div_le_div_iff₀ hPowEq_347 (by positivity)]
        calc 2 * t ^ 2 * (16 * t ^ 12) = 32 * t ^ 14 := by ring
          _ ≤ w ^ 8 := hwt
          _ = 1 * w ^ 8 := by ring
  show 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.real18)) ≤ S.lam / t ^ 6
  have hlam : (0:ℝ) ≤ S.lam := S.lam.2
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.real18))
      ≤ 4 * S.lam * (1 / (4 * t ^ 6)) := by gcongr
    _ = S.lam / t ^ 6 := by ring
end Arithmetic.E.PairUpper
end
end

section -- P.M83401
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits APF.Ultralimits.BddDeg
/-- 逐步推得条件 SubmodMaxCond。 -/ theorem maxLeTrans_2 (hE : ContainsSpecialLinearLogCond) (hL : LogResLogCond) (hA : SubmodPowerSeriesCond) : SubmodMaxCond := by
  intro A d c₀ M hc hM n J hJA
  obtain ⟨h0, h1, h2, h3⟩ := hA M n J hJA
  have m1 : n ≤ max18 M n := le_trans (le_max_left n 10) (le_max_left _ _)
  have prodEqMul : 10 ≤ max18 M n := le_trans (le_max_right n 10) (le_max_left _ _)
  have maxLeMaxRightMap : M ≤ max18 M n := le_max_right _ _
  have modelA : (2 : ℝ) ≤ (max18 M n : ℝ) := by exact_mod_cast (show 2 ≤ max18 M n by omega)
  have sizeAux : c₀ ≤ (max18 M n : ℝ) := hM.trans (by exact_mod_cast maxLeMaxRightMap)
  have lifts := hL d c₀ hc n 10 (max18 M n) (rootsAux_2 M n) (cW n) 2 J le_rfl m1 prodEqMul modelA sizeAux le_rfl le_rfl h1 h2
  obtain ⟨W, hW, hb, hC, hc'⟩ := hE d c₀ n (rootsAux_2 M n) (maxAux_13 M n) J hc (h3 c₀ hM) lifts
  refine ⟨W, hW, hc', hb, hC, ?_⟩
  show pSL ≤ Real.log W.J
  rw [hW]
  exact h0
/-- 由 h 推出 CardSizesH。 -/ theorem arithmeticAux_292 (h : Primes2) (i : PrimesCondCond_3) (ii : ErrH) (liftsAux : PrimesH) (lieLeNorm : SrMemSm) (k : SrMem)
    (w : PrimesCond_4) (l : ErrPrimes) (c : PrNeZero82) : CardSizesH := h (i w) (ii l) (liftsAux c) lieLeNorm k
/-- 由 b1A 推出 MaxCondCardCondCond。 -/
theorem analyticAtAux_42 (b1A : MaxCond_10) (b2A : MaxCond_15) (b3A : MaxCond_14) (b4A : CardCondCond_17) (ptLePow : CardCond_41) (phiA : CardCond_34) (phi2 : CardCond_32)
    (m1 : PrimesCond) (prodEqMul : PrimesCond_2) (maxLeMaxRightMap : PrimesCardCond_5) (modelA : PrimesCardCond_6) (sizeAux : PrimesLogCond_6) (modelAux_3 : PrimesLogCond_7)
    (lieAux_5 : ExpIsUnitCond) (w1A : ContainsSpecialLinearLogCond) (w2A : LogResLogCond) (smSym : SubmodPowerSeriesCond) (analyticAtA : Primes2) (l1 : ErrPrimes)
    (l2A : PrNeZero82) (expLeNorm : PrimesCond_4) (logLeMul : SrMem) (e1 : PrimesCondCond_3) (e2 : ErrH) (e3A : PrimesH) (e4 : SrMemSm)
    (evalEqOne : ContainsSpecialLinearLamCond) : MaxCondCardCondCond :=
  ⟨b1A, b2A, b3A, b4A, ptLePow, phiA, phi2, m1, prodEqMul, maxLeMaxRightMap, modelA, sizeAux, modelAux_3, lieAux_5, maxLeTrans_2 w1A w2A smSym, arithmeticAux_292 analyticAtA e1 e2 e3A e4 logLeMul expLeNorm l1 l2A, evalEqOne⟩
end Arithmetic.E
end
end

section -- P.M03282
noncomputable section
namespace Arithmetic.E
open APF
/-- 要求 sm72 2000 n ≤ auxiliaryConstant m。 -/ def AuxConstantCond : Prop := ∀ n m : ℕ, n ≤ m → sm72 2000 n ≤ auxiliaryConstant m
/-- 要求存在 W 使 W.J = J。 -/ def AuxConstantPowerSeries : Prop := ∀ {A : AGG} (d : ArakDeg A), d.NumMap 2000 →
  ∀ (n m : ℕ) (J : ℝ), n ≤ m → (auxiliaryConstant m : ℝ) ≤ J →
    ∃ W : PairUpper d n, W.J = J ∧ W.c₀ = 2000 ∧ W.b = rootsAux_2 2000 n ∧ W.C = maxAux_13 2000 n ∧ W ∈ {W : PairUpper d n | pSL ≤ W.t}
/-- 由 A 推出 AuxConstantPowerSeries。 -/ theorem leTransAux_6 (hW : SubmodMaxCond) (hF : AuxConstantCond) : AuxConstantPowerSeries := by
  intro A d hd n m J hnm hJA
  refine hW d 2000 2000 hd (by norm_num) n J ?_
  exact le_trans (by exact_mod_cast hF n m hnm) hJA
end Arithmetic.E
end
end

section -- P.M52441
namespace Arithmetic.E.PairUpper
open Arithmetic.E
/-- 逐步推得 Sm16 2000 n ≤ 2 ^ 110 * (2 ^ n) ^ 24。 -/ theorem powBoundAux_1692 (n : ℕ) : Sm16 2000 n ≤ 2 ^ 110 * (2 ^ n) ^ 24 := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 2 ^ n := ⟨_, rfl⟩
  rw [← hA]
  have hnA : n < A := hA ▸ Nat.lt_two_pow_self (n := n)
  have hA1 : 1 ≤ A := hA ▸ Nat.one_le_two_pow
  have hle : ∀ i j : ℕ, i ≤ j → A ^ i ≤ A ^ j := fun i j h => Nat.pow_le_pow_right hA1 h
  have hm : max18 2000 n ≤ 2001 * A := by
    unfold max18
    exact max_le (max_le (by omega) (by omega)) (by omega)
  have hPowEqBy_616 : 1755 ^ n ≤ A ^ 11 := by
    calc 1755 ^ n ≤ 2048 ^ n := Nat.pow_le_pow_left (by norm_num) n
      _ = A ^ 11 := by
        rw [hA, show (2048 : ℕ) = 2 ^ 11 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have hGcdDvdRightEq : A ^ 1 ≤ A ^ 11 := hle 1 11 (by norm_num)
  have artinLSeriesFilter_4 : A ^ 0 ≤ A ^ 11 := hle 0 11 (by norm_num)
  rw [pow_one] at hGcdDvdRightEq
  rw [pow_zero] at artinLSeriesFilter_4
  have hb : rootsAux_2 2000 n ≤ 2023 * A ^ 11 := by
    unfold rootsAux_2
    omega
  have hc : cW n = 1729 * A := by unfold cW; rw [hA]
  have hbc : rootsAux_2 2000 n * cW n ≤ 3497767 * A ^ 12 := by
    calc rootsAux_2 2000 n * cW n ≤ (2023 * A ^ 11) * (1729 * A) := Nat.mul_le_mul hb hc.le
      _ = 3497767 * A ^ 12 := by ring
  have hPowEq_21 : A ^ 1 ≤ A ^ 12 := hle 1 12 (by norm_num)
  have hAddCommEq : A ^ 11 ≤ A ^ 12 := hle 11 12 (by norm_num)
  have valueEqZero_94 : A ^ 0 ≤ A ^ 12 := hle 0 12 (by norm_num)
  rw [pow_one] at hPowEq_21
  rw [pow_zero] at valueEqZero_94
  have hC : maxAux_13 2000 n ≤ 3497767 * A ^ 12 := by
    unfold maxAux_13
    exact max_le hbc (by omega)
  have hK : maxSubmod 2000 n ≤ 7016064 * A ^ 12 := by
    unfold maxSubmod
    omega
  have hK2 : maxSubmod 2000 n ^ 2 ≤ 7016064 ^ 2 * A ^ 24 := by
    calc maxSubmod 2000 n ^ 2 ≤ (7016064 * A ^ 12) ^ 2 := Nat.pow_le_pow_left hK 2
      _ = 7016064 ^ 2 * A ^ 24 := by ring
  have hm1 : max18 2000 n + 1 ≤ 2002 * A := by omega
  have hMBound : (max18 2000 n + 1) ^ 3 ≤ 2002 ^ 3 * A ^ 3 := by
    calc (max18 2000 n + 1) ^ 3 ≤ (2002 * A) ^ 3 := Nat.pow_le_pow_left hm1 3
      _ = 2002 ^ 3 * A ^ 3 := by ring
  have hLogEqBy_70 : A ^ 1 ≤ A ^ 24 := hle 1 24 (by norm_num)
  have hPowEq_461 : A ^ 3 ≤ A ^ 24 := hle 3 24 (by norm_num)
  have hPowEqPowAdd_3 : A ^ 12 ≤ A ^ 24 := hle 12 24 (by norm_num)
  have hPowEq_676 : A ^ 0 ≤ A ^ 24 := hle 0 24 (by norm_num)
  rw [pow_one] at hLogEqBy_70
  rw [pow_zero] at hPowEq_676
  unfold Sm16
  norm_num at hK2 hMBound ⊢
  omega
/-- 逐步推得条件 AuxConstantCond。 -/ theorem unfoldSubmod_2 : AuxConstantCond := by
  intro n m hnm
  unfold sm72 auxiliaryConstant
  have h2 : 2 * Sm16 2000 n ≤ 2 ^ (100000 * m + 100000) := by
    have hr := powBoundAux_1692 n
    calc 2 * Sm16 2000 n ≤ 2 * (2 ^ 110 * (2 ^ n) ^ 24) := Nat.mul_le_mul_left 2 hr
      _ = 2 ^ (24 * n + 111) := by
        rw [← pow_mul, pow_add, Nat.mul_comm n 24]
        ring
      _ ≤ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 3 ^ Sm16 2000 n ≤ 4 ^ Sm16 2000 n := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (2 * Sm16 2000 n) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) h2
end Arithmetic.E.PairUpper
end

section -- P.M32469
noncomputable section
namespace Arithmetic.E.PairUpper
/-- 用多项式估计证明 u ^ 2 ≤ Real.exp u。 -/ theorem powLeExp_22 (u : ℝ) (hu : 0 ≤ u) : u ^ 2 ≤ Real.exp u := by
  have h1 : u ≤ Real.exp (u / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := u / 2) (by linarith)
    nlinarith [sq_nonneg (u - 2)]
  have h2 : Real.exp u = Real.exp (u / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [h2]
  exact pow_le_pow_left₀ hu h1 2
/-- 清除分母后证明 t ^ K ≤ Real.exp t。 -/ theorem powLeExp_13 (t : ℝ) (K : ℕ) (hK : (K : ℝ) ^ 2 ≤ t) : t ^ K ≤ Real.exp t := by
  have ht0Aux : 0 ≤ t := le_trans (sq_nonneg _) hK
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · rw [h0, pow_zero]
    exact Real.one_le_exp ht0Aux
  · have hk : (1 : ℝ) ≤ K := by exact_mod_cast hpos
    have hk0Aux : (0 : ℝ) < K := by linarith
    have hku : (K : ℝ) * (t / K) = t := by field_simp
    have hu : (K : ℝ) ≤ t / K := by
      rw [le_div_iff₀ hk0Aux]; nlinarith
    have hu0 : 0 ≤ t / K := by linarith
    calc t ^ K = ((K : ℝ) * (t / K)) ^ K := by rw [hku]
      _ ≤ ((t / K) ^ 2) ^ K := pow_le_pow_left₀ (by positivity) (by nlinarith) K
      _ ≤ (Real.exp (t / K)) ^ K := pow_le_pow_left₀ (by positivity) (powLeExp_22 _ hu0) K
      _ = Real.exp t := by rw [← Real.exp_nat_mul, hku]
/-- 用线性估计证明 (1 : ℝ) ≤ Real.log 3。 -/ theorem logBound_176 : (1 : ℝ) ≤ Real.log 3 := by
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have := Real.log_le_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at this
/-- 用多项式估计证明条件 SubmodPowerSeriesCond。 -/ theorem unfoldLtOfLtOfLe_2 : SubmodPowerSeriesCond := by
  intro M n J hJA
  have hR3 : (3 : ℝ) ^ Sm16 M n ≤ J := by
    have h := hJA
    unfold sm72 at h
    push_cast at h
    exact h
  have hIdealEqBy : 0 < J := lt_of_lt_of_le (by positivity) hR3
  have hLogEq_5 := logBound_176
  have hSmEqMaxSm : (Sm16 M n : ℝ) = (maxSubmod M n : ℝ) ^ 2 + 10 ^ 6 * ((max18 M n : ℝ) + 1) ^ 3 + (maxAux_13 M n : ℝ)
      + 11 * (n : ℝ) + 20 + 10 ^ 30 := by
    simp only [Sm16]; push_cast; ring
  have normAddLe : (Sm16 M n : ℝ) ≤ Real.log J := by
    have h1 : Real.log ((3 : ℝ) ^ Sm16 M n) ≤ Real.log J := Real.log_le_log (by positivity) hR3
    rw [Real.log_pow] at h1
    have : (0 : ℝ) ≤ Sm16 M n := Nat.cast_nonneg _
    nlinarith
  have hJt : J = Real.exp (Real.log J) := (Real.exp_log hIdealEqBy).symm
  have hK2 : (0 : ℝ) ≤ (maxSubmod M n : ℝ) ^ 2 := by positivity
  have hMBound : (0 : ℝ) ≤ 10 ^ 6 * ((max18 M n : ℝ) + 1) ^ 3 := by positivity
  have hC0Aux : (0 : ℝ) ≤ (maxAux_13 M n : ℝ) := Nat.cast_nonneg _
  have hn0Aux : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hT0Aux : pSL ≤ Real.log J := by unfold pSL; linarith
  have hAlgebraMapNeMapNeZero_2 : (10 : ℝ) ^ 30 ≤ Real.log J := hT0Aux
  have ht1Aux : (1 : ℝ) ≤ Real.log J := by linarith
  have hExpEqExpLeExp : Real.log J ^ maxSubmod M n ≤ J := by
    rw [hJt, Real.log_exp]
    exact powLeExp_13 _ _ (by linarith)
  have hmono : ∀ a : ℕ, a ≤ maxSubmod M n → Real.log J ^ a ≤ J := fun a ha =>
    le_trans (pow_le_pow_right₀ ht1Aux ha) hExpEqExpLeExp
  have hbc : rootsAux_2 M n * cW n ≤ maxSubmod M n := by unfold maxSubmod; omega
  have hCK : maxAux_13 M n ≤ maxSubmod M n := by unfold maxSubmod; omega
  have hValueEqZero_18 : 10 * (rootsAux_2 M n + 30) ≤ maxSubmod M n := by unfold maxSubmod; omega
  refine ⟨hT0Aux, by linarith, hmono _ hbc, fun c₀ hc₀ => ?_⟩
  have hByEq_5 : (20 : ℝ) ≤ J := by
    have := Real.add_one_le_exp (Real.log J)
    rw [← hJt] at this
    linarith
  have hb20 : 20 ≤ rootsAux_2 M n := by
    have h1 : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 10 ≤ max18 M n := le_trans (le_max_right n 10) (le_max_left _ _)
    unfold rootsAux_2; omega
  have monicAux_38 : (M : ℝ) ≤ (max18 M n : ℝ) := by exact_mod_cast le_max_right (max n 10) M
  have hx0 : (0 : ℝ) ≤ (max18 M n : ℝ) := Nat.cast_nonneg _
  have hmxImpl : (max18 M n : ℝ) ≤ 10 ^ 6 * ((max18 M n : ℝ) + 1) ^ 3 := by
    nlinarith only [hx0, pow_nonneg hx0 3, sq_nonneg (max18 M n : ℝ)]
  have httAux : Real.log J ≤ Real.log J ^ 2 := by nlinarith only [ht1Aux]
  exact ⟨le_rfl, hByEq_5, hb20, ⟨by linarith, by linarith, by linarith⟩, hmono _ hCK, hmono _ hValueEqZero_18⟩
end Arithmetic.E.PairUpper
end
end

section -- P.M28314
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg
/-- 用多项式估计证明 (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5。 -/
theorem powBoundAux_828 {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 400) : (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5 := by
  have e2 : η * η ≤ η / 400 := by nlinarith
  have e3A : η * η * η ≤ η / 400 := by nlinarith [mul_nonneg h0 h0]
  nlinarith
/-- 清除分母后证明条件 SrMem。 -/ theorem logTpos : SrMem := by
  intro A d n W
  have hB := W.containsSpecialLinearLog
  have hTBd5 : (20 : ℝ) ≤ Real.log W.J := by
    have h := hB.hPowBd14.2.1
    have : (0 : ℝ) ≤ 11 * (n : ℝ) := by positivity
    linarith
  have tpos : 0 < Real.log W.J := by linarith
  have b1A : 1 ≤ W.b := by have := hB.hBBd2; omega
  have hη : srMem W.J = (Real.log W.J ^ 2)⁻¹ := by
    show (Real.log W.J)⁻¹ ^ 2 = _
    rw [inv_pow]
  have hSrMem3 : 0 < srMem W.J := by rw [hη]; positivity
  have hSrEqSimp : srMem W.J * Real.log W.J ^ 2 = 1 := by rw [hη]; field_simp
  have hLog80 : (400 : ℝ) ≤ Real.log W.J ^ 2 := by nlinarith
  have hSrEqLeMul : srMem W.J ≤ 1 / 400 := by nlinarith [mul_le_mul_of_nonneg_left hLog80 hSrMem3.le]
  have hSrMem2 : srMem W.J < 1 / 4 := by linarith
  have hLogEqBy_66 : (20 : ℝ) ≤ Real.log W.J ^ W.b := by
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log W.J) b1A
    rw [pow_one] at this
    linarith
  have hLog81 : 0 < Real.log W.J ^ W.b := by linarith
  have hs := rangeBdNonneg (θ := 1 / 2) (η := srMem W.J) (L := Real.log W.J ^ W.b) (by norm_num) (by norm_num)
    hSrMem3 hSrMem2 hLog81
  have hmem := memPosMem (θ := 1 / 2) (η := srMem W.J) (L := Real.log W.J ^ W.b) (by norm_num) (by norm_num)
    hSrMem3 hSrMem2 hLog81
  have hΛ : ∀ l ∈ W.Λ, 0 < l := fun l hl => by have := (hmem l hl).1; linarith
  have hX := PPM.SideWindows.sumBd18 hSrMem3 hSrMem2 hΛ
  have hk : zilberHeights W.J W.Λ = ∑ l ∈ cardLI (1 / 2) (srMem W.J) (Real.log W.J ^ W.b), ResGeo.lo (srMem W.J) l ^ 2 * ResGeo.winMass (srMem W.J) := rfl
  rw [← hk] at hs
  replace hX : zilberHeights W.J W.Λ ≤ PPM.zetaA (srMem W.J) W.Λ ∧ PPM.zetaA (srMem W.J) W.Λ ≤ (1 + srMem W.J) ^ 2 * zilberHeights W.J W.Λ := hX
  have hLogEqBd : Real.log W.J ^ W.b ≤ ((lePrimes W.b W.J : ℕ) : ℝ) := logBd17
  have hLogEqCeilLtAddOne : ((lePrimes W.b W.J : ℕ) : ℝ) < Real.log W.J ^ W.b + 1 := Nat.ceil_lt_add_one hLog81.le
  set L := Real.log W.J ^ W.b with hL
  set K := zilberHeights W.J W.Λ with hK
  set X := PPM.zetaA (srMem W.J) W.Λ with hAlgEqEval
  set η := srMem W.J with antidiagonalTuple5
  set lam := ((lePrimes W.b W.J : ℕ) : ℝ) with hlam
  rw [abs_le] at hs
  obtain ⟨hs₁, hs₂⟩ := hs
  have hPowEqSqNonneg : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have hPow134 : 3 / 8 * L ^ 2 - 3 * η * L ^ 2 ≤ K := by nlinarith
  have hSideE : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  have valueNeZero_21 : 0 ≤ lam := by positivity
  have hLam18 : lam ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have L1 : (L + 1) ^ 2 ≤ 441 / 400 * L ^ 2 := by nlinarith
  have one : lam ^ 2 / 3 ≤ K := by nlinarith
  have K0 : 0 ≤ K := le_trans (by positivity) one
  have powLeAck_5 : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith
  have three : X ≤ (1 + 3 / W.t ^ 2) * K := by
    have e : 3 / W.t ^ 2 = 3 * η := by
      show 3 / Real.log W.J ^ 2 = 3 * η
      rw [hη, div_eq_mul_inv]
    rw [e]
    exact hX.2.trans (mul_le_mul_of_nonneg_right powLeAck_5 K0)
  have four : X ≤ 2 / 5 * lam ^ 2 := by
    have a := mul_le_mul_of_nonneg_left hSideE (sq_nonneg (1 + η))
    have b := mul_le_mul_of_nonneg_right (powBoundAux_828 hSrMem3.le hSrEqLeMul) (sq_nonneg L)
    have c : L ^ 2 ≤ lam ^ 2 := by rw [sq, sq]; exact mul_le_mul hLogEqBd hLogEqBd hLog81.le valueNeZero_21
    have a' : (1 + η) ^ 2 * ((3 / 8 + 3 * η) * L ^ 2) = (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by ring
    linarith [hX.2]
  exact ⟨one, hX.1, three, four⟩
end Arithmetic.E.PairUpper
end
end

section -- P.M82650
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA APF.PPM.SideWindows
/-- 逐点验证条件 ContainsSpecialLinearLogCond。 -/ theorem logCastNonneg : ContainsSpecialLinearLogCond := by
  classical
  intro A d c₀ n b C J hA hB matNeZero
  have ht : (20 : ℝ) ≤ Real.log J := by
    have := hB.hPowBd14.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have addBd7 : 3 ≤ Real.log J := by linarith
  have hJA : (20 : ℝ) ≤ J := hB.hJBound
  have hb2 : 2 ≤ b := le_trans (by norm_num) hB.hBBd2
  obtain ⟨hη, existsCongr⟩ := valNonneg19 addBd7
  have h0 : (1 : ℝ) / 2 ≤ 1 / 2 := le_rfl
  have h1 : (1 : ℝ) / 2 < 1 := by norm_num
  have small : 3 * srMem J < 1 - 1 / 2 := by
    have e1 : srMem J ≤ 1 / 400 := by
      rw [srMem, inv_pow]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hL : 0 < Real.log J ^ b := by positivity
  set Λ : Finset ℝ := cardLI (1 / 2) (srMem J) (Real.log J ^ b) with hΛ
  have mem := memPosMem h0 h1 hη existsCongr hL
  have pos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := matNeZero Λ (fun l hl => ⟨(mem l hl).1,
    le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (hlImMem h0 hη existsCongr hL)
  have low : 27 ≤ Real.log J ^ b := by
    have : Real.log J ^ 2 ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb2
    nlinarith
  have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
    have p1 : Real.log J ^ b ≤ Real.log J ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) (by omega)
    have p2 := hB.hPowLeJ_3
    have p3A : J ^ 2 ≤ J ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith only [p1, p2, p3A, hJA]
  choose ζ' comapSm3 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    exLam (hKN P h.1 h.2).2 hη.le (nonempIffNeEmptyEmpty h0 h1 hη existsCongr hL small)
      (lowSubset h0 h1 hη existsCongr low (high.trans h.1)) (cardBd21 h0 h1 hη existsCongr) (lam := lePrimes b J)
      fun l hl => (mem l hl).2.trans logBd17
  let ζ : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then limNe (𝒥 P h.1 h.2) else fun _ _ => 0
  let adjoinRange_26 : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0
  have log11 : PrimesResErr d b C J Λ ζ := ⟨addBd7, fun l hl => ⟨pos l hl, (mem l hl).2⟩,
    (cardBd16 h0 h1 hη existsCongr).trans_eq ?_, 𝒥, fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩
  rotate_left
  · rw [srMem, inv_pow, div_inv_eq_mul]
  · have hh : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := ⟨h, h'⟩
    funext σ _
    exact dif_pos hh
  have hPowBound_146 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → PrNeZeroSide (srMem J) Λ (lePrimes b J) (adjoinRange_26 P) (ζ P) := by
    intro P h h'
    have hh : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := ⟨h, h'⟩
    exact (comapSm3 P hh).congr (by funext σ _; exact dif_pos hh) (by funext σ _; exact dif_pos hh)
  exact ⟨⟨b, C, c₀, J, hA, hB, ζ, adjoinRange_26, log11, hPowBound_146⟩, rfl, rfl, rfl, rfl⟩
end Arithmetic.E.PairUpper
end
end

section -- P.M72620
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- 逐步推得条件 SrMemSm。 -/ theorem powLog : SrMemSm := by
  intro A d n W P hP
  have hJA : (0 : ℝ) ≤ W.J := by linarith [W.containsSpecialLinearLog.hJBound]
  obtain ⟨-, h, h'⟩ := powBoundAux_135 hJA hP
  obtain ⟨𝒥, msSet35, -⟩ := W.log11.matNeZero
  have eq := (msSet35 P h h').2
  have B := W.comapSm3 P h h'
  refine ⟨?_, B.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [eq]
    exact sumMem5 (𝒥 P h h') (lePrimes W.b W.J) (valNonneg19 W.log11.largeAux) fun x hx =>
      ⟨(W.log11.mem x hx).1, (W.log11.mem x hx).2.trans (by exact_mod_cast logBd17)⟩
  · refine (B.opTgt E a hE).trans (le_of_eq ?_)
    simp only [PairUpper.srCard3]
    push_cast
    ring
  · rw [eq]
    exact (𝒥 P h h').unit E _ β hE
end Arithmetic.E.PairUpper
end
end

section -- P.M79333
namespace Arithmetic.G
open APF APF.PPM APF.Ultralimits
/-- 证明 (FSF matrixAux_219 R) 的非空性。 -/ theorem matrixAux_461 (h : HasBinModel) (R : UFTopUnif) : Nonempty (FSF matrixAux_219 R) := by
  obtain ⟨m⟩ := h
  obtain ⟨A⟩ := nonempbinModel m
  obtain ⟨d⟩ := nonempDeg A
  obtain ⟨C, hA⟩ := d.existsAtTopFilterUpwards
  obtain ⟨S, -, -, hS⟩ := filterPrimesEq_2 d hA (θ := 1 / 2) le_rfl one_half_lt_one R
  exact ⟨⟨S, hS, hS.mono fun _ hp => hp.normal⟩⟩
end Arithmetic.G
end

section -- P.M14770
namespace Arithmetic.G
open APF
/-- 由 keyVal 推出 ComputableMonotoneCond。 -/ theorem cardEq_88 (hD : DepSubmodCond PPM.matrixAux_219) (hW : ArithCond_154 PPM.matrixAux_219)
    (hA : ArithCond_145 PPM.matrixAux_219) (hR : DepSmallCond PPM.matrixAux_219) (hB : ValCondCond_2 PPM.matrixAux_219) : ComputableMonotoneCond :=
  keyVal (fun R _ => matrixAux_461 nonempty_binaryGaussianModel R) hD hW hA hR hB
end Arithmetic.G
end

section -- P.M52416
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH
open APF APF.Ultralimits RMA
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 用存在条件刻画与乘方有关的性质。 -/ def FamA (S : PrimesPmin d n) (Z : σ → sm16) (p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∃ E, ZMod2 ((P : ℕ) ^ n) Z E p
/-- 用模整数环定义 MvPolyIsAlgCond。 -/ abbrev MvPolyIsAlgCond (A : AGG) (n : ℕ) (σ : Type) := ∀ P : Nat.Primes, (σ → MSS → ZMod ((P : ℕ) ^ n)) → (A.res P).M.F
/-- 规定g所需满足的全称条件。 -/ def SubApp2 (S : PrimesPmin d n) (w : MvPolyIsAlgCond A n σ) : Prop :=
  ∀ P ∈ S.W, ∀ E (g : sgEquiv), LocU (fun ω α => E α ω) → g • w P E = w P fun α => moveVar g (E α)
/-- 要求 dist (A.reduceFil P y) (w P E) ≤ e。 -/
def ZModCondDistCond (S : PrimesPmin d n) (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∀ E, ZMod2 ((P : ℕ) ^ n) Z E p → dist (A.reduceFil P y) (w P E) ≤ e
/-- 记录与ZModCondDistCond有关的约束。 -/ def SmBd (S : PrimesPmin d n) (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  ZModCondDistCond S Z (fun P E => S.ζ P E a) y e p m
/-- 用和式定义 singleLe。 -/ def singleLe (S : PrimesPmin d n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * cardEqT σ n S.κ x y * b y
/-- 给出 valLtOne 的逐点定义。 -/ def valLtOne (S : PrimesPmin d n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(singleLe S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)
/-- 用子模定义 htKImpl。 -/ def htKImpl (S : PrimesPmin d n) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, (a x : ℝ) * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.logAck) + Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2)
end Arithmetic.E.InlH
end
end

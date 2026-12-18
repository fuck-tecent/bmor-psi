import Conjectures.Goldbach.AlreadFourTerm.Abc.GaussianLimits4
import Conjectures.Goldbach.AlreadFourTerm.Abc.GaussianLimits5
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M88908 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA ENNIsDns
private theorem addEq_187 {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by unfold ex; omega
private theorem valPos29 (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by unfold ex; omega
private theorem sumLeCard (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
private theorem addBound_181 (s : Sc) (n C₀ k : ℕ) : s.algMap n C₀ ≤ s.logLeRk2 n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)
private theorem lamEq_22 {s : Sc} {n C₀ p : ℕ} (h : PowSqLe s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / s.matZMod (2 * a)) = s.erA a * s.lam := by
  have ht : 0 < s.t := by linarith [h.hPowBd14]
  have := h.lamStrictBd
  rw [(h.matrixZModEqPow _).2, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by unfold Sc.erA; positivity), Sc.erA, inv_pow]
  field_simp
  ring
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem arithmeticSubIff_13 : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense] (T : TowerConstsAux W n s.lam s.srMem)
    (j : ℕ), j < n → ∀ (δ : ℝ) (yo : (MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) → W.M.F), sm7 T j δ yo →
    PderivGt T s j δ (s.logLeRk2 n C₀ (ex n j)) yo → SubmodZModIndepLamData T j (10 * δ + 1) (2 * s.logLeRk2 n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [subIff12 n h₀, arSubIff n (by omega : 1 ≤ C₀)] with s num mulEqCard p W _ T j hj δ yo hS hP
  have h := num p
  have hq := h.logBound_75 (sumLeCard n j)
  have subMemQ := fun (Y : MSS → ZMod (s.logLeRk2 n C₀ (ex n j))) hY =>
    (mulEqCard _ Y (by rw [valPos29 n j]; exact addBound_181 s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, sub14, -⟩ := isRatLeSqrt (ZMod (s.logLeRk2 n C₀ (ex n j + 1))) (Z := fun _ => ()) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', eAux, hElim_2⟩ := isRatLeSqrt (ZMod (s.logLeRk2 n C₀ (ex n j + 1))) sub14.1
    exact dist_nonneg.trans (hS.up E' E (finLI eAux sub14 hElim_2))
  refine ⟨fun X V hX hi hV => (distLeAdd_7 h hj hq hS hP subMemQ ?_ hX hi hV).trans (by linarith),
    fun X E hu => (distLeAdd_10 h hj hq hS hP subMemQ ?_ hu).trans (by linarith)⟩
  · exact h.addBd22 (by exact_mod_cast NeZero.pos _) (by rw [addEq_187 hj]; exact h.ratio _)
  · rw [valPos29 n j]
    exact_mod_cast h.powBoundAux_144 _
theorem existsSubIffIsDense (a' : ℕ) : ∃ r a : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem) (j : ℕ), j < n → ∀ (yo : (MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) → W.M.F)
    (X : MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) (X' : MSS → ZMod (s.logLeRk2 n C₀ (ex n (j + 1) + 1))),
    sm7 T j (s.erA a * s.lam) yo → SubmodZModIndepLamData T j (s.erA a * s.lam) (2 * s.logLeRk2 n C₀ (ex n (j + 1) + 1)) yo →
    LocU (pairV X X') →
    let v := stabProj X' (APF.RMA.box (s.matZMod r • yo X) (s.lamE • entF W (mvPPoly2 X (lieLeNorm X'))))
    radius (polyIff v) ≤ s.erA a * s.lam →
    ∃ yh, SubmodSubmodCondCond T j (s.erA a' * s.lam) yh ∧ ∀ E, FilterPrimesPrimes s E (lieLeNorm X') → dist v (yh E) ≤ s.erA a' * s.lam := by
  refine ⟨2 * (a' + 1), 2 * (a' + 1) + (2 * (2 * (a' + 1)) + 1) + 1, ?_⟩
  set r := 2 * (a' + 1) with hr
  filter_upwards [subIff12 n h₀, arSubIff n (by omega : 1 ≤ C₀), oneLeLam_2 (r + (2 * r + 1) + 1), antitoneBd,
    powBdA19 10 r (a' + 1), powBdA19 30 (2 * r + 1) r, powBdA19 5 0 a']
    with s num mulEqCard one ⟨pos, anti, _⟩ lin distBd4 last p W _ T j hj yo X X' hS hP hu v hvAux
  have h := num p
  have hl := h.lamStrictBd
  have ht : 0 < s.t := by linarith [h.hPowBd14]
  obtain ⟨E₀, eqvAux_53, hSubmodDistinct_4⟩ := (mulEqCard _ X' (addBound_181 s n C₀ _) (indepIff.1 hu).2.1).2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.matrixZModEqPow r
  have e₁ : 10 * (s.matZMod r * (s.erA (r + (2 * r + 1) + 1) * s.lam)) ≤ s.erA (a' + 1) * s.lam := by
    have := anti (show a' + 1 + r + 1 ≤ r + (2 * r + 1) + 1 by omega)
    calc _ = 10 * s.t ^ r * s.erA (r + (2 * r + 1) + 1) * s.lam := by rw [ρ₂]; ring
      _ ≤ 10 * s.t ^ r * s.erA (a' + 1 + r + 1) * s.lam := by gcongr
      _ ≤ _ := by gcongr
  have e₂ : √(2 * (3 * s.matZMod r * s.lam * s.t) * (5 * (s.matZMod r * (s.erA (r + (2 * r + 1) + 1) * s.lam)))) ≤
      s.erA (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (pos _) hl).le, ?_⟩
    calc _ = 30 * s.t ^ (2 * r + 1) * s.erA (r + (2 * r + 1) + 1) * s.lam ^ 2 := by rw [ρ₂]; ring
      _ ≤ s.erA r * s.lam ^ 2 := by gcongr
      _ = _ := by rw [hr, Sc.erA, Sc.erA]; ring
  obtain ⟨yh, hM, hd⟩ := eval8 h hj (h.logBound_75 (sumLeCard n j)) (h.powBoundAux_144 _) (h.powLeAdd_5 _) ρ₁ one e₁ e₂
    (lamEq_22 h (a' + 1)).le hS hP hu eqvAux_53 hSubmodDistinct_4 hvAux
  have fin : 5 * (s.erA (a' + 1) * s.lam) ≤ s.erA a' * s.lam := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using last) hl.le
  exact ⟨yh, hM.mono fin, fun E hE => (hd E hE).trans fin⟩
theorem distLeLam_4 (a' : ℕ) : ∃ r : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem) (j : ℕ), j < n → ∀ (X' : MSS → ZMod (s.logLeRk2 n C₀ (ex n (j + 1) + 1))) (V : MSS → ℤ),
    LocU X' → Indep X' V → MatPosBits s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.logLeRk2 n C₀ (ex n (j + 1))) →
    ∃ E₀, FilterPrimesPrimes s E₀ (lieLeNorm X') ∧ ∀ E, FilterPrimesPrimes s E V →
      dist (stabProj V (APF.RMA.box (s.matZMod r • T.q j E₀) (s.lamE • entF W (mvPPoly2 X' V)))) (s.lamE • T.G (j + 1) E) ≤ s.erA a' * s.lam := by
  refine ⟨2 * (a' + 1), ?_⟩
  filter_upwards [subIff12 n h₀, arSubIff n (by omega : 1 ≤ C₀), oneLeLam_2 (a' + 1), powBdA19 4 0 a',
    evalE9 1 (2 * (a' + 1))] with s num mulEqCard one last hρ p W _ T j hj X' V hX hi hV hm
  have h := num p
  obtain ⟨X₀, eAux_3, hSubmodDistinct_5⟩ := (mulEqCard _ X' (addBound_181 s n C₀ _) hX).2 p
  obtain ⟨L₀, eA2, hSmNe3⟩ := hV.2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.matrixZModEqPow (2 * (a' + 1))
  have hP0 : (0 : ℝ) ≤ ((p.1 : ℕ) : ℝ) ^ n := by positivity
  have hle : (p.1 : ℕ) ^ n ≤ s.logLeRk2 n C₀ (ex n (j + 1) + 1) := by
    exact_mod_cast (by linarith [h.powLeAdd_5 (ex n (j + 1)), h.powBoundAux_87] :
      ((p.1 : ℕ) : ℝ) ^ n ≤ s.logLeRk2 n C₀ (ex n (j + 1) + 1))
  have hmqAux : (s.logLeRk2 n C₀ (ex n (j + 1)) : ℝ) / s.logLeRk2 n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 := by
    refine h.addBd22 (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.ratio _))
    have : 0 < s.J := by linarith [h.hJBound]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) (s.logLeRk2 n C₀ (ex n (j + 1)))]
  obtain ⟨E₀, dist12, hd⟩ := maxIdealId2 h (T := T) hj (h.hLogBd14 _ (sumLeCard n (j + 1))) (h.powBoundAux_144 _) hle ρ₁
    (by rw [ρ₂]; linarith) hX hi hm hmqAux eAux_3 hSubmodDistinct_5 eA2 hSmNe3
  refine ⟨E₀, dist12, fun E hE => (hd E hE).trans ?_⟩
  have := mul_le_mul_of_nonneg_right last h.lamStrictBd.le
  simp only [pow_zero, mul_one, add_zero] at this
  rw [lamEq_22 h]
  linarith
theorem smBd5 (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (x x' : (MSS → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : MSS → ℤ) (Q : ℤ) (E' : MSS → ZMod ((p.1 : ℕ) ^ n)),
    CtrEqv x → CtrEqv x' → Le x (entF W) → Le x' (entF W) → Loc X → Loc Y → MatPosBits s n C₀ (fun ω => X ω + Q * Y ω) →
    LocU E' → Indep E' (fun ω => X ω + Q * Y ω) → eventProb (fun ω => E' ω ≠ sm2 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, LocU (pairV E₁ E₂) ∧ eventProb (fun ω => E₁ ω ≠ sm2 _ X ω ∨ E₂ ω ≠ sm2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, FilterPrimesPrimes s E (fun ω => X ω + Q * Y ω) →
        dist (stabProj (fun ω => X ω + Q * Y ω) (APF.RMA.box (x (isHomMap E₁ E₂ Q)) (x' E₂))) (x E) ≤ s.tiA c := by
  filter_upwards [subIff12 n h₀, lamBd11 (c + 1), lamBd4 8 0 c, cLeLam 1]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ mulEqCard eAux hi hSmNe2
  obtain ⟨L₀, eA2, hSmNe3⟩ := mulEqCard.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := symNe (num p) hx hx' le eA2 hSmNe3 eAux hi hSmNe2
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (valNonneg23 s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end APF.ResGeo
end
end
/- P.M84128 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.AMAlg
open RMA L2F
variable {L : Type*} [CRL L] {a : ℝ} {k : ℝ≥0} {y u v : L2F L}
theorem monotoneE : PrimesPmin id := ⟨monotone_id, 1, fun t => by simp⟩
theorem primesPminMinMax (a : ℝ) (k : ℝ≥0) : PrimesPmin (minMax10 a k) := by
  refine ⟨fun s t h => by unfold minMax10; gcongr, k, fun t => ?_⟩
  rw [abs_of_nonneg (minMaxNonneg t).1]
  exact (minMaxNonneg t).2.trans (le_mul_of_one_le_right k.coe_nonneg (by simp))
def mid (a : ℝ) (k : ℝ≥0) (y : L2F L) : L2F L := comp (minMax10 a k) (primesPminMinMax a k) y
theorem midEqY (a : ℝ) (k : ℝ≥0) (y : L2F L) : (APF.RMA.box (sumSm2 a k y) (mid a k y)) = y := by
  rw [sumSm2, mid, addEq_330 _ _ _ _ (maxMinEqE ▸ monotoneE)]
  simpa only [maxMinEqE] using monotoneEqX monotoneE y
theorem stepMid (c : ℝ) : (mid a k y).step c = if c ≤ 0 then ⊤ else if c ≤ k then y.step (a + c) else ⊥ := by
  split_ifs with h₀ h₁
  · exact IntAemeasurable.stepEqTop4 _ _ fun b => h₀.trans (minMaxNonneg b).1
  · refine IntAemeasurable.step21 _ _ fun b => ?_
    simp only [minMax10, le_min_iff, le_max_iff, h₀, h₁, or_false, and_true, le_sub_iff_add_le']
  · exact IntAemeasurable.stepEqBot4 _ _ fun b => (minMaxNonneg b).2.trans_lt (not_le.1 h₁)
theorem stepEqBot_9 (T : L) (c : ℝ) : (k • ofLatEl T).step c = if c ≤ 0 then ⊤ else if c ≤ k then T else ⊥ := by
  obtain rfl | hk := eq_or_ne k 0
  · rw [RMA.valEqZero3, stepEqBot]
    split_ifs with h₀ h₁
    exacts [rfl, absurd h₁ h₀, rfl]
  · have pos : (0 : ℝ) < k := NNReal.coe_pos.2 hk.bot_lt
    simp only [stepBd hk, stepEqBot2, div_le_iff₀ pos, zero_mul, one_mul]
theorem midAux : (mid a k y).LowS k where
  low c hc := by rw [stepMid, ite_eq_left (by linarith [k.coe_nonneg])]
  high c hc := by rw [stepMid, ite_eq_right (by linarith [k.coe_nonneg]), ite_eq_right hc.not_ge]
theorem natAbsAux_9 {r c s : ℝ} (h : y.LowS r) (hc : |c| ≤ s) : (y.shift c).LowS (r + s) :=
  ⟨fun b hb => h.low _ (by linarith [(abs_le.1 hc).1]), fun b hb => h.high _ (by linarith [(abs_le.1 hc).2])⟩
theorem distLeStep_2 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) :
    dist (mid a k y) (k • ofLatEl (y.step j)) ^ 2 ≤ k ^ 2 * (val (y.step a) - val (y.step (a + k))) := by
  have hk := k.coe_nonneg
  have subMemL : PrimesPmin fun t => if j ≤ t then (k : ℝ) else 0 := by
    refine ⟨fun s t h => ?_, k, fun t => ?_⟩
    · split_ifs with hs ht ht
      exacts [le_rfl, absurd (hs.trans h) ht, hk, le_rfl]
    · refine le_trans ?_ (le_mul_of_one_le_right hk (by simp))
      split_ifs <;> simp
  have jump : k • ofLatEl (y.step j) = comp _ subMemL y := by
    apply L2F.ext; funext c
    rw [stepEqBot_9]
    split_ifs with c₀ c₁
    · exact (IntAemeasurable.stepEqTop4 _ _ fun b => by split_ifs <;> linarith).symm
    · exact (IntAemeasurable.step21 _ _ fun b => by split_ifs with hb <;> simp [hb, c₀, c₁]).symm
    · exact (IntAemeasurable.stepEqBot4 _ _ fun b => by split_ifs <;> linarith).symm
  rw [jump, mid, distEqInt, ← ResGeo.DiracFin.realEqStep3 y (by linarith), mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ measurableSet_Ico]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_const _).indicator measurableSet_Ico) (.of_forall fun t => ?_)
  obtain ⟨m₀, m₁⟩ := minMaxNonneg (a := a) (k := k) t
  by_cases ht : t ∈ Set.Ico a (a + k)
  · rw [Set.indicator_of_mem ht]
    refine sq_le_sq' ?_ ?_ <;> split_ifs <;> linarith
  · rw [Set.indicator_of_notMem ht]
    rcases not_and_or.1 ht with h | h
    · simp [minMax10, max_eq_right (show t - a ≤ 0 by linarith), show ¬j ≤ t by linarith]
    · simp [minMax10, show (k : ℝ) ≤ t - a by linarith, show j ≤ t by linarith]
theorem stepCond_5 : Step12 y (sumSm2 a k y) := fun c => by
  rw [step10]
  split_ifs <;> simp
theorem Step12.natAbsA (h : Step12 y u) (c : ℝ) : Step12 y (u.shift c) := fun _ => h _
theorem Step12.stepCond_7 (h : Step12 y u) (h' : Step12 y v) : StepCond_4 u v := fun b c => by
  rcases h b with e | e | ⟨s, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' c with e' | e' | ⟨t, e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · rw [← e, ← e']
    exact (le_total t s).imp (fun l => y.anti l) fun l => y.anti l
theorem distBound_41 {r : ℝ≥0} (h : v.LowS r) (u : L2F L) : dist u (u.truncate r) ≤ 2 * dist u v := by
  have short := (lipschitzGtLam r).dist_le_mul u v
  rw [h.lamE2, NNReal.coe_one, one_mul] at short
  linarith [dist_triangle_right u (u.truncate r) v]
end APF.Ultralimits.AMAlg
end
end
/- P.M81492 -/
section
noncomputable section
namespace APF.PPM.WCP.SigDep
open MvPolynomial WVD
section isAsymptoticFil
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ} {a a' b b' : WittVector p S}
structure SuccH (Φ : WVD.MulSubgroups S) (m : ℕ) (a b : WittVector p S) : Prop where
  base : AnalyticAtH Φ 0 m b
  diff : AnalyticAtH Φ (-1) m (a - b)
theorem SuccH.left (hm : Monotone Φ.F) (h : SuccH Φ m a b) : AnalyticAtH Φ 0 m a := by
  simpa using (h.diff.mono hm (by norm_num : (-1 : ℤ) ≤ 0)).add h.base
theorem SuccH.midFldGt (h : SuccH Φ m a b) (h' : SuccH Φ m a' b') : SuccH Φ m (a - a') (b - b') := by
  refine ⟨by simpa [sub_eq_add_neg] using h.base.add h'.base.exAlgClos, ?_⟩
  have : a - a' - (b - b') = a - b + -(a' - b') := by ring
  rw [this]
  exact h.diff.add h'.diff.exAlgClos
theorem SuccH.mul (hm : Monotone Φ.F) (h : SuccH Φ m a b) (h' : SuccH Φ m a' b') : SuccH Φ m (a * a') (b * b') := by
  refine ⟨(h.base.mul h'.base).ofeqA (by simp), ?_⟩
  have : a * a' - b * b' = (a - b) * a' + b * (a' - b') := by ring
  rw [this]
  exact ((h.diff.mul (h'.left hm)).ofeqA (by simp)).add ((h.base.mul h'.diff).ofeqA (by simp))
theorem SuccH.pow (hm : Monotone Φ.F) (h : SuccH Φ m a b) (e : ℕ) : SuccH Φ m (a ^ e) (b ^ e) := by
  induction e with
  | zero => exact ⟨by simpa using AnalyticAtH.ackMem, by simpa using AnalyticAtH.aevalIff⟩
  | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul hm h
end isAsymptoticFil
def evalIffEval (v : Fin 3) : Fin 3 → Fin 7 := ![![1, 0, 1] v, 4, 5]
def differentiableOnE : Fin 2 → Fin 7 := ![0, 1]
theorem parNeZero (v k : Fin 3) : evalIffEval v k ≠ 6 := by revert v k; decide
theorem revertAckMembershipNe (k : Fin 2) : differentiableOnE k ≠ 6 := by revert k; decide
theorem ackMembershipMembership (v k : Fin 3) : evalIffEval v k ∈ ackMem := by revert v k; decide
theorem ackMembershipMembership_2 (k : Fin 2) : differentiableOnE k ∈ ackMem := by revert k; decide
theorem nEq_31 {n : ℕ} {l : Fin 7} (h : l ≠ 6) : depAux_17 n l = n := ite_eq_right h
theorem addBound_93 (m : ℕ) (l : Fin 7) : depAux_17 (m + 1) l ≤ m + 1 := by unfold depAux_17; split_ifs <;> omega
theorem nEqEq_2 (n : ℕ) (v k : Fin 3) : depA 3 n k = depAux_17 n (evalIffEval v k) := (nEq_31 (parNeZero v k)).symm
theorem nEqEq (n : ℕ) (k : Fin 2) : depA 2 n k = depAux_17 n (differentiableOnE k) := (nEq_31 (revertAckMembershipNe k)).symm
section ring
variable {A B : Type} [CommRing A] [CommRing B] (v : Fin 3) (e : ℕ)
def singleAux (w : Fin 7 → A) (k : Fin 2) : A := sig v e (fun i => w (evalIffEval v i)) (differentiableOnE k)
theorem sigE (f : A →+* B) (z : Fin 3 → A) (k : Fin 2) :
    f (sig v e z (differentiableOnE k)) = sig v e (fun i => f (z i)) (differentiableOnE k) := by
  fin_cases v <;> fin_cases k <;> simp [sig, differentiableOnE]
theorem singleEq_83 (f : A →+* B) (w : Fin 7 → A) (k : Fin 2) : f (singleAux v e w k) = singleAux v e (fun l => f (w l)) k :=
  sigE v e f _ k
theorem singleEqSig (z : Fin 3 → A) (k : Fin 2) : singleAux v e (sig v e z) k = sig v e z (differentiableOnE k) := by
  have : (fun i => sig v e z (evalIffEval v i)) = z := by
    funext i
    fin_cases v <;> fin_cases i <;> rfl
  rw [singleAux, this]
end ring
section lmIff
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ} (v : Fin 3) (e : ℕ)
theorem sigAux_3 (hm : Monotone Φ.F) {z : Fin 3 → WittVector p S} (hz : ∀ i, AnalyticAtH Φ 1 m (z i)) (k : Fin 2) :
    AnalyticAtH Φ (e + 1 : ℕ) m (sig v e z (differentiableOnE k)) := by
  have h0 : AnalyticAtH Φ (e + 1 : ℕ) m (z 0) := (hz 0).mono hm (by omega)
  have h1 : AnalyticAtH Φ (e + 1 : ℕ) m (z 1 ^ e * z 2) := (((hz 1).pow e).mul (hz 2)).ofeqA (by simp)
  have h2 : AnalyticAtH Φ (e + 1 : ℕ) m (z 1 ^ e * z 2 - z 0) := by rw [sub_eq_add_neg]; exact h1.add h0.exAlgClos
  fin_cases v <;> fin_cases k
  exacts [h1, h0, h0, h1, h2, h0]
theorem sigAux_4 (hm : Monotone Φ.F) {z z' : Fin 3 → WittVector p S} (hz : ∀ i, SuccH Φ m (z i) (z' i)) (k : Fin 2) :
    SuccH Φ m (sig v e z (differentiableOnE k)) (sig v e z' (differentiableOnE k)) := by
  have h0 := hz 0
  have h1 := ((hz 1).pow hm e).mul hm (hz 2)
  have h2 := h1.midFldGt h0
  fin_cases v <;> fin_cases k
  exacts [h1, h0, h0, h1, h2, h0]
end lmIff
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)
variable (p K m) in
def srMem : Pt p (Fin 2) (psIdl K (depAux_17 (m + 1))) :=
  fun k => aevalId p (depAux_17 (m + 1)) K (differentiableOnE k) - singleAux v e (aevalId p (depAux_17 (m + 1)) K) k
variable (K m) in
def fIff : psIdl K (depA 3 (m + 1)) →ₐ[K] psIdl K (depAux_17 (m + 1)) := rename (elimInrDep2 (evalIffEval v) (nEqEq_2 (m + 1) v))
theorem fIffEqSingle (Q : psIdl K (depA 2 (m + 1))) :
    fIff K m v (ev K _ (sigA p K m v e) Q) = ev K _ (singleAux v e (aevalId p (depAux_17 (m + 1)) K)) Q := by
  rw [sfE]
  congr 2
  funext k
  have hx : sigA p K m v e k = sig v e (aevalId p (depA 3 (m + 1)) K) (differentiableOnE k) := by fin_cases k <;> rfl
  rw [Pt.map, hx, sigE, singleAux]
  congr 1
  funext i
  exact wittEqEval (nEqEq_2 (m + 1) v) i
theorem univGt {l : Fin 7} (hl : l ≠ 6) :
    AnalyticAtH (dep4 p (depAux_17 (m + 1)) K (m + 1) Finset.univ) 1 m (aevalId p (depAux_17 (m + 1)) K l) := by
  simpa [nEq_31 hl] using depMem3 (p := p) (dep := depAux_17 (m + 1)) (K := K) (n := m + 1) Finset.univ l m
theorem depUniv_3 (k : Fin 2) : AnalyticAtH (dep4 p (depAux_17 (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m
    (singleAux v e (aevalId p (depAux_17 (m + 1)) K) k) :=
  sigAux_3 v e monotoneDep (fun i => univGt (parNeZero v i)) k
theorem depUniv_2 (k : Fin 2) :
    AnalyticAtH (dep4 p (depAux_17 (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m (srMem p K m v e k) := by
  rw [srMem, sub_eq_add_neg]
  exact ((univGt (revertAckMembershipNe k)).mono monotoneDep (by omega)).add (depUniv_3 v e k).exAlgClos
theorem depAckMembership_2 (y : Pt p (Fin 7) K) {l : Fin 7} (hl : l ≠ 6) (hl' : l ∈ ackMem) :
    SuccH (dep10 (depAux_17 (m + 1)) K (m + 1) ackMem y) m (aevalId p (depAux_17 (m + 1)) K l)
      (Pt.map (C : K →+* psIdl K (depAux_17 (m + 1))) y l) := by
  refine ⟨AnalyticAtH.coeffEqSupp (algebraMapMemDep_2 y) (y l), ?_⟩
  simpa [nEq_31 hl, hl'] using depMem9 (dep := depAux_17 (m + 1)) (n := m + 1) ackMem y l (m := m)
    (by rw [nEq_31 hl]; omega)
theorem depAckMembership (z : Fin 3 → ℤ) (k : Fin 2) :
    AnalyticAtH (dep10 (depAux_17 (m + 1)) K (m + 1) ackMem (wittVec2 p K (sig v e z))) (-1) m (srMem p K m v e k) := by
  set y := wittVec2 p K (sig v e z) with hy
  have h1 := depAckMembership_2 (m := m) y (revertAckMembershipNe k) (ackMembershipMembership_2 k)
  have h2 := sigAux_4 v e (monotoneDep_2 y) (fun i => depAckMembership_2 (m := m) y (parNeZero v i) (ackMembershipMembership v i)) k
  have h3 := (h1.midFldGt h2).diff
  have h4 : singleAux v e (Pt.map (C : K →+* psIdl K (depAux_17 (m + 1))) y) k = Pt.map (C : K →+* psIdl K (depAux_17 (m + 1))) y (differentiableOnE k) := by
    rw [hy, Pt.wittVecE4]
    have := singleEq_83 v e (Int.castRingHom (WittVector p (psIdl K (depAux_17 (m + 1))))) (sig v e z) k
    rw [singleEqSig] at this
    exact this.symm
  rw [singleAux] at h4
  rwa [h4, sub_self, sub_zero] at h3
theorem aevalEqEqSupport (P : psIdl K (depA 2 (m + 1))) :
    ev K _ (fun k => aevalId p (depAux_17 (m + 1)) K (differentiableOnE k)) P = ∑ I ∈ (isRelBind p _ K P).support,
      fIff K m v (ev K _ (sigA p K m v e) (D p K I P)) * ev K _ (srMem p K m v e) (monomial I 1) := by
  have : (fun k => aevalId p (depAux_17 (m + 1)) K (differentiableOnE k)) = singleAux v e (aevalId p (depAux_17 (m + 1)) K) + srMem p K m v e := by
    funext k; simp [srMem]
  rw [this, eval10 _ _ P subset_rfl]
  simp only [fIffEqSingle]
theorem fIffMemSubmodDep {P : psIdl K (depA 2 (m + 1))} {δ : ℝ} (hδ : P ∈ smDep p _ K 1 δ) (I : ProjH (depA 2 (m + 1))) :
    fIff K m v (ev K _ (sigA p K m v e) (D p K I P)) * ev K _ (srMem p K m v e) (monomial I 1) ∈
      smDep p (depAux_17 (m + 1)) K 1 ((e + 1) * δ) := by
  classical
  have h1 := depMemDep (addBound_93 m) (depUniv_3 v e) (depMem I hδ)
  have hI : (monomial I 1 : psIdl K (depA 2 (m + 1))) ∈ smDep p _ K 1 (idlEqP p 1 I) :=
    depIffSupp.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  have h2 := depMemDep (addBound_93 m) (depUniv_2 v e) hI
  rw [fIffEqSingle]
  convert mulDep h1 h2 using 2
  push_cast; ring
theorem subringMembershipMemSubmodDep (z : Fin 3 → ℤ) {θ : ℝ} {I : ProjH (depA 2 (m + 1))} (hI : θ < idlEqP p 1 I) :
    ev K _ (srMem p K m v e) (monomial I 1) ∈ smDep4 _ K (wittVec2 p K (sig v e z)) (valLtOne2 ackMem) θ :=
  qDep2 (depMemSubmodDep_5 (addBound_93 m) (depAckMembership v e z) I) hI
end APF.PPM.WCP.SigDep
end
end
/- P.M87969 -/
section
noncomputable section
namespace APF.PPM.WCP.SigDep
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)
variable (m) in
def elimInr_9 : inrE (depAux_17 (m + 1)) := ⟨(4, 0), Nat.succ_pos m⟩
variable (p K m) in
def matZMod : psIdl K (depAux_17 (m + 1)) := X (elimInr_9 m) ^ p ^ m - X (elimInr_5 (m + 1))
theorem elimInrEqOne_2 : ((p ^ m : ℕ) : ℝ) * natBd p (elimInr_9 m) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : natBd p (elimInr_9 m) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1) := rfl
  rw [this]
  push_cast
  field_simp
  ring
theorem elimInrEqOne : natBd p (elimInr_5 (m + 1)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : natBd p (elimInr_5 (m + 1)) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 1 := rfl
  rw [this, div_self (pow_ne_zero _ hp)]
theorem matrixZModMemSubmodDep_2 {ω : Fin 7 → ℝ} (h4 : ω 4 = 1) (h6Aux : ω 6 = 1) : matZMod p K m ∈ smDep2 p _ K ω 1 := by
  refine sub_mem ?_ ?_
  · have := depDep2 (p := p) (K := K) (ω := ω) (elimInr_9 m) (p ^ m)
    rwa [show ω (elimInr_9 m).1.1 = 1 from h4, one_mul, elimInrEqOne_2] at this
  · have := depDep2 (p := p) (K := K) (ω := ω) (elimInr_5 (m + 1)) 1
    rwa [show ω (elimInr_5 (m + 1)).1.1 = 1 from h6Aux, elimInrEqOne, pow_one, Nat.cast_one, mul_one, mul_one] at this
theorem elimInrMemSubmodDep_2 {ω : Fin 7 → ℝ} (h6Aux : ω 6 = 1) (k : ℕ) :
    (X (elimInr_5 (m + 1)) ^ k : psIdl K (depAux_17 (m + 1))) ∈ smDep2 p _ K ω k := by
  have := depDep2 (p := p) (K := K) (ω := ω) (elimInr_5 (m + 1)) k
  rwa [show ω (elimInr_5 (m + 1)).1.1 = 1 from h6Aux, elimInrEqOne, mul_one, mul_one] at this
theorem depEq_35 {ι : Type} {dep : ι → ℕ} (y : ι → ℤ) (w : inrE dep) (h : w.1.2 = 0) :
    algIndepEqZero dep K (wittVec2 p K y) (X w) = C (y w.1.1 : K) + X w := by
  have hX : (aevalId p dep K w.1.1).coeff w.1.2 = X w := by rw [← depEqCoeff (K := K), depEqQ]
  rw [algIndepEqZero, depEqCoeff, ← hX, h, Pi.add_apply, WittVector.add_coeff_zero, Pt.map, WittVector.map_coeff, wittVecE8]
theorem wittVectorEqMatrixZMod [CharP K p] (z : Fin 3 → ℤ) : algIndepEqZero _ K (wittVec2 p K (sig v e z)) (matZMod p K m) = matZMod p K m := by
  have hz : ((z 1 : ℤ) : K) ^ p ^ m = z 1 := map_intCast (iterateFrobenius K p m) (z 1)
  have h4 : algIndepEqZero _ K (wittVec2 p K (sig v e z)) (X (elimInr_9 m)) = C (z 1 : K) + X (elimInr_9 m) := depEq_35 (sig v e z) _ rfl
  have h6Aux : algIndepEqZero _ K (wittVec2 p K (sig v e z)) (X (elimInr_5 (m + 1))) = C (z 1 : K) + X (elimInr_5 (m + 1)) :=
    depEq_35 (sig v e z) _ rfl
  rw [matZMod, map_sub, map_pow, h4, h6Aux, add_pow_char_pow, ← map_pow, hz]
  ring
theorem matrixZModMemSubmodDep [CharP K p] (z : Fin 3 → ℤ) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    matZMod p K m ^ i ∈ smDep4 _ K (wittVec2 p K (sig v e z)) (valLtOne2 ackMem) θ := by
  show algIndepEqZero _ K (wittVec2 p K (sig v e z)) (matZMod p K m ^ i) ∈ smDep7 p _ K (valLtOne2 ackMem) θ
  rw [map_pow, wittVectorEqMatrixZMod]
  have h := matrixZModMemSubmodDep_2 (p := p) (K := K) (m := m) (ω := valLtOne2 ackMem) (by simp [valLtOne2, ackMem]) (by simp [valLtOne2, ackMem])
  exact qDep2 (qDep5 (powDep2 h i)) (by simpa using hi)
theorem split [CharP K p] {g θ N : ℝ} {k : ℕ} (hk : g + θ < k) {B : psIdl K (depAux_17 (m + 1))}
    (hB : X (elimInr_9 m) ^ (p ^ m * k) * B ∈ smDep5 p _ K N) :
    X (elimInr_9 m) ^ (p ^ m * k) * B ∈ ((⨅ z : Fin 3 → ℤ, smDep4 _ K (wittVec2 p K (sig v e z)) (valLtOne2 ackMem) θ) ⊓ smDep5 p _ K N) ⊔
      (smDep7 p _ K (valLtOne2 {6}) g ⊓ smDep5 p _ K N) := by
  have hB' : B ∈ smDep6 p _ K 1 (N - k) := by
    have := qMemSubmodDep_10 hB
    rwa [Pi.one_apply, one_mul, Nat.cast_mul, mul_right_comm, elimInrEqOne_2, one_mul] at this
  have hx : (X (elimInr_9 m) ^ p ^ m : psIdl K (depAux_17 (m + 1))) = matZMod p K m + X (elimInr_5 (m + 1)) := by rw [matZMod, sub_add_cancel]
  rw [pow_mul, hx, add_pow, Finset.sum_mul]
  refine sum_mem fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hN : matZMod p K m ^ i * X (elimInr_5 (m + 1)) ^ (k - i) * B ∈ smDep5 p _ K N := by
    have h := mulDep3 (powDep2 (matrixZModMemSubmodDep_2 (p := p) (K := K) (m := m) (ω := 1) rfl rfl) i) (elimInrMemSubmodDep_2 rfl (k - i))
    convert smDep_mul_smDepLt (qDep h) hB' using 2
    rw [Nat.cast_sub hik]; ring
  by_cases hθ : θ < i
  · refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, hN⟩
    rw [mul_assoc]
    exact mulDep5 (valNonneg21 _) (matrixZModMemSubmodDep v e z hθ) _
  · refine Submodule.mem_sup_right ⟨?_, hN⟩
    rw [mul_comm (matZMod p K m ^ i), mul_assoc]
    refine mulSmDep (valNonneg21 _) (qDep2 (qDep5 (elimInrMemSubmodDep_2 (by simp [valLtOne2]) (k - i))) ?_) _
    rw [Nat.cast_sub hik]
    linarith [not_lt.1 hθ]
omit [Fact p.Prime] in
theorem fIffEqElimInr : fIff K m v (X (succPos m)) = X (elimInr_9 m) := rename_X _ _
theorem elimInrDvdFIff {A : psIdl K (depA 3 (m + 1))} {s : ℝ} (hA : A ∈ sm101 p K m s) :
    X (elimInr_9 m) ^ (p ^ m * ⌊s⌋₊) ∣ fIff K m v A := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← fIffEqElimInr v, ← map_pow]
  refine map_dvd _ (powDvdA2 fun a ha => ?_)
  have h1 : s ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := hA ha
  have h2 : (⌊s⌋₊ : ℝ) ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m :=
    (Nat.cast_le.2 (Nat.floor_mono h1)).trans (Nat.floor_le (by positivity))
  rw [le_div_iff₀ (by positivity), mul_comm] at h2
  exact_mod_cast h2
end APF.PPM.WCP.SigDep
end
end
/- P.M96923 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)
def supId : psIdl K (depA 2 (m + 1)) →ₐ[K] psIdl K (depAux_17 (m + 1)) :=
  ev K _ ![aevalId p (depAux_17 (m + 1)) K 0, aevalId p (depAux_17 (m + 1)) K 1]
def submodAux_314 (v : Fin 3) (e : ℕ) (θ : ℝ) : Submodule K (psIdl K (depAux_17 (m + 1))) :=
  ⨅ z : Fin 3 → ℤ, smDep4 _ K (wittVec2 p K (sig v e z)) (valLtOne2 ackMem) θ
def submodAux_210 (v : Fin 3) (θ : ℝ) : Submodule K (psIdl K (depAux_17 (m + 1))) :=
  ⨅ z : Fin 2 → ℤ, smDep4 _ K (wittVec2 p K (univToList_2 v z)) (valLtOne2 Finset.univ) θ
variable {p K m}
omit [Fact p.Prime] in
private theorem supEqEqAevalEq : supId p K m = ev K _ fun k => aevalId p (depAux_17 (m + 1)) K (SigDep.differentiableOnE k) := by
  rw [supId]
  congr 1
  funext k
  fin_cases k <;> rfl
theorem supEq_7 {ω : Fin 7 → ℝ} {γ : ℝ} {P : psIdl K (depA 2 (m + 1))} (h : P ∈ smDep p _ K ![ω 0, ω 1] γ) :
    supId p K m P ∈ smDep p _ K ω γ := by
  have hω : ![ω 0, ω 1] = fun k => ω (SigDep.differentiableOnE k) := by funext k; fin_cases k <;> rfl
  rw [supEqEqAevalEq, SigDep.evalEqRename (SigDep.nEqEq (m + 1))]
  exact SigDep.renameSmDep _ (hω ▸ h)
theorem supEqMemSubmod [CharP K p] {v : Fin 3} {e : ℕ} (he : 1 ≤ e) {g₀ g θ δ ρ N : ℝ} {P : psIdl K (depA 2 (m + 1))}
    {R : psIdl K (depAux_17 (m + 1))} (hP : P ∈ sm122 p K m v e g₀) (hδ : P ∈ smDep p _ K 1 δ) (hR : R ∈ smDep p _ K 1 ρ)
    (hθ : 0 ≤ θ) (hg : g + θ + (e + m + 1) * θ + 1 ≤ g₀) (hN : (e + 1) * δ + ρ < N) :
    supId p K m P * R ∈ (submodAux_314 p K m v e θ ⊓ smDep5 p _ K N) ⊔ (smDep7 p _ K (valLtOne2 {6}) g ⊓ smDep5 p _ K N) := by
  rw [supEqEqAevalEq, SigDep.aevalEqEqSupport v e, Finset.sum_mul]
  refine sum_mem fun I _ => ?_
  have hdegAux := SigDep.qDep3 (mulDep (SigDep.fIffMemSubmodDep v e hδ I) hR) hN
  by_cases hI : θ < idlEqP p 1 I
  ·
    refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, hdegAux⟩
    rw [mul_comm (SigDep.fIff K m v _), mul_assoc]
    exact mulDep5 (SigDep.valNonneg21 _) (SigDep.subringMembershipMemSubmodDep v e z hI) _
  ·
    obtain ⟨B, hB⟩ := SigDep.elimInrDvdFIff v (smIffSig.1 hP I)
    have hk : g + θ < ⌊g₀ - (e + m + 1) * idlEqP p 1 I⌋₊ := by
      have h1 : (e + m + 1 : ℝ) * idlEqP p 1 I ≤ (e + m + 1) * θ :=
        mul_le_mul_of_nonneg_left (not_lt.1 hI) (by positivity)
      linarith [Nat.sub_one_lt_floor (g₀ - (e + m + 1) * idlEqP p 1 I)]
    rw [hB, mul_assoc, mul_assoc] at hdegAux ⊢
    exact SigDep.split v e hk hdegAux
end APF.PPM.WCP
end
end
/- P.M67784 -/
section
noncomputable section
namespace APF.PPM.WCP.SuppWt
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω ω' : ι → ℝ} {γ γ' : ℝ} {Q R : psIdl K dep}
theorem smallerWeights (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ smDep6 p dep K ω' γ) : Q ∈ smDep6 p dep K ω γ' :=
  depIffSupp4.2 fun a ha => ((suppLeSumLe hω a).trans_lt (depIffSupp4.1 h a ha)).trans_le hγ
theorem qDep5 (h : Q ∈ smDep2 p dep K ω γ) : Q ∈ smDep3 p dep K ω γ :=
  depIffSupp3.2 fun a ha => (depIffSupp2.1 h a ha).ge
theorem qMemSubmodDep_13 (hω : ∀ l, 0 ≤ ω l) (Q : psIdl K dep) : Q ∈ smDep3 p dep K ω 0 :=
  depIffSupp3.2 fun a _ => degNonneg hω a
theorem depMembership_12 (ω : ι → ℝ) (v : inrE dep) : (X v : psIdl K dep) ∈ smDep2 p dep K ω (ω v.1.1 * natBd p v) :=
  depIffSupp2.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    simp [this, idlEqP, Finsupp.weight_apply]
variable [DecidableEq ι]
theorem unfoldLe_3 (T : Finset ι) (l : ι) : valLtOne2 T l ≤ (1 : ι → ℝ) l := by
  unfold valLtOne2; split_ifs <;> norm_num
section point
variable {d m : ℕ}
theorem depMemFinsupp {S : Type} [CommRing S] [Algebra K S] {Φ : WVD.MulSubgroups S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p (Fin d) S} {g : ℤ} (hz : ∀ l, WVD.AnalyticAtH Φ g m (z l))
    (I : ProjH (depA d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (domDeg p I l : ℤ)) :=
  depMem7 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]
private theorem sumEqMul_5 (g : ℤ) (I : ProjH (depA d (m + 1))) :
    ((g * ∑ l, (domDeg p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * idlEqP p 1 I := by
  rw [depE]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring
theorem depMemSubmodDep_13 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p (Fin d) (psIdl K dep)} {g : ℤ}
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p dep K (m + 1) T) g m (z l)) (I : ProjH (depA d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ smDep p dep K (valLtOne2 T) (g * idlEqP p 1 I) := by
  rw [← sumEqMul_5]
  exact qDep4 hn (depMemFinsupp (Φ := dep4 p dep K (m + 1) T) (WVD.monotoneMvP _)
    (fun c => WVD.mvPMem _ c) hz I c)
theorem depMemDep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p (Fin d) (psIdl K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p dep K (m + 1) T) g m (z l)) {A : psIdl K (depA d (m + 1))}
    (hA : A ∈ smDep p _ K 1 γ) : ev K _ z A ∈ smDep p dep K (valLtOne2 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => qMemDep2 (fun _ => le_rfl) ?_ (depMemSubmodDep_13 hn hz a _)
  exact mul_le_mul_of_nonneg_left (depIffSupp.1 hA a ha) (by exact_mod_cast hg)
theorem monomialMemSubmodDep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : Pt p ι K} {z : Pt p (Fin d) (psIdl K dep)}
    (hz : ∀ l, WVD.AnalyticAtH (dep10 dep K (m + 1) T y) (-1) m (z l)) {I : ProjH (depA d (m + 1))} (hI : γ < idlEqP p 1 I) :
    ev K _ z (monomial I 1) ∈ smDep4 dep K y (valLtOne2 T) γ := by
  have h := depMemFinsupp (K := K) (Φ := dep10 dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WVD.monotoneMvP _ hxy hP)
    (fun c => by
      show algIndepEqZero dep K y (algebraMap K _ c) ∈ (WVD.mvP14 K _).F 0
      rw [AlgHom.commutes]
      exact WVD.mvPMem _ c) hz I 1
  rw [neg_mul] at h
  have h' := depDep7 hn h
  rw [sumEqMul_5, Int.cast_one, one_mul] at h'
  exact qDep2 hI h'
end point
end APF.PPM.WCP.SuppWt
end
end
/- P.M62012 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS
abbrev sgEval {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) : ℕ := Fintype.card (WCP.inrE dep)
def DepCond_16 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) (Q : SrCan dep → ℝ → Prop) : Prop :=
  ∀ S : SrCan dep, S.P.ε ≤ ε₀ → Q S C
def VolumeRealCond : Prop := ∀ (B : Type) [Fintype B], ∀ N s : ℝ, 0 < N → 0 ≤ s → s ≤ N →
    volume.real (coeffCond B (N + s)) ≤ (1 + cVImpl (Fintype.card B) * (s / N)) * volume.real (coeffCond B N) ∧
    ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
      volume.real (CoeffEvalH τ (c + s) (N + s)) ≤ volume.real (CoeffEvalH τ c N) + cVImpl (Fintype.card B) * (s / N) * volume.real (coeffCond B N)
def DepDepCondCond_6 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  DepCond_16 dep (coeffEqF (sgEval dep)) 1 fun S C => ∃ t, S.GeneralPositionA t C
def DepVolumeCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : SrCan dep),
  S.elimInrDep_6 * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤
    (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
  ((pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
    S.elimInrDep_6 * ((1 + isAdicIdeal2 (sgEval dep) * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N))
def DepPtsCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : SrCan dep), ∃ V' : ℝ,
  S.elimInrDep_6 * V' ≤ (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0
    (S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
  V' ≤ volume.real (coeffCond (WCP.inrE dep) S.P.N) ∧
  (1 - maxAux_40 (sgEval dep) * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤ V'
def DepElimInrCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : SrCan dep)
  (τ : WCP.inrE dep → ℝ) (c : ℝ), ProbabilityMono.sm3 τ →
  ProbabilityMono.zMod7 S τ (c + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)
      (S.P.N + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ) ≤
    ProbabilityMono.zMod7 S τ c S.P.N + maxAux_26 (sgEval dep) * S.P.ε * S.X.analyticAtA S.P
def DepGeneralPositionCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ) (S : SrCan dep) t,
  S.GeneralPositionA t C₀ → ∀ (τ : WCP.inrE dep → ℝ) (c c' : ℝ), ProbabilityMono.sm3 τ →
  c + Fintype.card (WCP.inrE dep) ≤ c' + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ →
  ProbabilityMono.logLeRk S τ c * rank (S.oneLeVal t) ≤ ProbabilityMono.zMod7 S τ c' S.P.N + maxAux_35 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P
def DepDepCondCond_4 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_30 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ →
    |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤ C * S.P.ε * S.X.analyticAtA S.P
def DepDepCondCond_7 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_45 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ →
    rank (⊤ : S.m.N.Sub Unit) - rank (((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift (S.X.psIdl S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.analyticAtA S.P
def DepCondDepCond_2 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ C ε₀ : ℝ) : Prop :=
  DepCond_16 dep C ε₀ fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ Z, S.X.psIdl S.P ≤ Z → Z ≤ S.X.M S.P →
    |rank (S.existsAlgIndepOnInjective t Z) - (rank Z - rank (S.X.psIdl S.P))| ≤ C * S.P.ε * S.X.analyticAtA S.P
def DepMaxCond_2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCondDepCond_2 dep C₀ (maxAux_28 (sgEval dep) C₀) 1
def DepDepCondCond_2 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_22 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ z T θ, (evalEqZero3 dep T).Nonempty →
    RLat.rkDist (S.existsAlgIndepOnInjective t (S.subAux_73 z T θ)) (S.subDep t (S.submodDep_11 z T θ)) ≤ C * S.P.ε * S.X.analyticAtA S.P
def DepDepCondCond_3 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_37 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : WCP.inrE dep, 1 / 2 ≤ ω β.1.1) →
    RLat.rkDist (S.existsAlgIndepOnInjective t (S.subAux_74 ω γ)) (S.subDep t (S.submodDep_12 ω γ)) ≤ C * S.P.ε * S.X.analyticAtA S.P
def DepCondDepCond {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) : Prop :=
  DepCond_16 dep C ε₀ fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : sm6 α),
    (x.ForAllA fun a => S.Pair (Z a) (b a)) → (y.ForAllA fun a => S.Pair (Z a) (b a)) →
    |RLat.rel (x.eval Z) (y.eval Z) - S.X.analyticAtA S.P * (relativeFinrank (x.eval b) (y.eval b) /
      Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))| ≤ C * (saMvP2 x + saMvP2 y) * S.P.ε * S.X.analyticAtA S.P
def DepMaxCond : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ), DepCondDepCond dep (maxAux_15 (sgEval dep)) 1
def CardMaxSqrtCond : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (n : ℕ) (ε : ℝ), 0 < ε →
  100 * (Fintype.card B + 1) * ε ≤ 1 → 1 ≤ n → (∀ β, j β + 1 ≤ n) →
  0 < maxSqrt (Fintype.card B) n ε ∧ 0 < maxMaxSqrt (Fintype.card B) n ε ∧
  ∀ σ, maxMaxSqrt_2 (Fintype.card B) n ε ≤ σ → ∃ P : BindD, P.A = maxSqrt (Fintype.card B) n ε * σ ∧
    P.N = ε / maxSqrt (Fintype.card B) n ε * σ ∧ P.R = maxSqrt_2 (Fintype.card B) n ε * σ ∧ P.ε = ε ∧
    P.SrLam j (σ ^ 2) ∧ maxMaxSqrt (Fintype.card B) n ε ≤ P.r * volume.real (coeffCond B P.N)
def ArithConstantFamilyCond_5 : Prop := VolumeRealCond
def ArithConstantFamilyCond_11 : Prop := DepDepCondCond_6
def ArithConstantFamilyCond_4 : Prop := VolumeRealCond → DepVolumeCond
def ArithConstantFamilyCond_9 : Prop := VolumeRealCond → DepPtsCond
def ArithConstantFamilyCond_10 : Prop := VolumeRealCond → DepElimInrCond
def ArithConstantFamilyCond_6 : Prop := DepElimInrCond → DepGeneralPositionCond
def ArithConstantFamilyCond_13 : Prop := DepVolumeCond → DepDepCondCond_4
def ArithConstantFamilyCond_8 : Prop := DepPtsCond → DepDepCondCond_7
def ArithConstantFamilyCond : Prop := DepDepCondCond_4 → DepDepCondCond_7 → DepMaxCond_2
def ArithConstantFamilyCond_2 : Prop := DepMaxCond_2 → DepElimInrCond → DepGeneralPositionCond → DepDepCondCond_2
def ArithConstantFamilyCond_3 : Prop := DepMaxCond_2 → DepDepCondCond_4 → DepGeneralPositionCond → DepDepCondCond_3
def ArithConstantFamilyCond_7 : Prop := DepDepCondCond_6 → DepDepCondCond_2 → DepDepCondCond_3 → DepMaxCond_2 → DepDepCondCond_4 → DepMaxCond
end Arithmetic.E.ConstantFamily
end
end
/- P.M95917 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS
namespace ManyCoeEquivFunOnFiniteSymmTheory
open APF.PPM.WittGeo.RPosPiUnivIccTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable (S : SrCan dep)
theorem subBound_75 {t t' : WCP.inrE dep → ℕ} (ht : t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ framePre (cellA S) (3 * S.P.Δ) S.P.Δ) : rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ rank (S.oneLeVal t') := by
  rw [frameIffMul (oneBound_81 S)] at ht ht'
  have pos : ∀ β, 0 < cellA S β := fun β => one_pos.trans_le (oneBound_81 S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.expLeRange t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.submodAux_35 * cellA S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, mulBoundAux_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submodAux_35 from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.submodAux_35 := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift
theorem framePreEq_14 (a : ℝ) :
    ∑ t ∈ framePre (cellA S) a S.P.Δ, rank (S.oneLeVal t) = rank (S.m.a.G.midFldGt (elimInrDep_7 S a)) := by
  simpa only [top_inf_eq] using (framePreEq_4 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm
theorem framePreLeCard_2 : ∑ t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ, rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤
    5 * Fintype.card (WCP.inrE dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  simp only [inf_comm _ S.cardEqLinMap]
  rw [← framePreEq_4 S.sub79]
  refine le_trans (powSucc (inf_le_inf_left _ (S.m.a.G.sSubLe ?_))) S.kernel
  intro d hd _ β
  linarith [(aLeComap hd β).2, mulBoundAux_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submodAux_35 from Nat.le_ceil _]
theorem framePreLeCard_3 {a : ℝ} (ha : 0 ≤ a) : (framePre (cellA S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (WCP.inrE dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 := by
  refine (insertLeSubfield (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (powBoundAux_126 (by linarith [S.factorialBoundValuePosLe]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.facBd]) (by linarith [cardLeOne S, cardNonneg S, S.ok.ε_pos])) S.valuePos_41.le
theorem cardLeFramePre_3 {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (WCP.inrE dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 ≤
      (framePre (cellA S) a S.P.Δ).card := by
  refine le_trans ?_ (cardLeFramePre (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (powBoundAux_143 _ (by linarith [S.factorialBoundValuePosLe]) (by linarith [cardDepLe S])
    (by linarith [S.ok.facBd])) S.valuePos_41.le
theorem subLeMul_11 {η : ℝ} (hη : η = (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) :
    ∃ t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ, |rank (S.oneLeVal t) - S.P.r / S.elimInrDep_6| ≤ 5 * η * (S.P.r / S.elimInrDep_6) ∧
      rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ 5 * η * (S.P.r / S.elimInrDep_6) := by
  have hΔ := S.factorialBoundValuePosLe
  have hN := mulBoundAux_65 S
  have hb := cardLeOne S
  have hb₀ := cardNonneg S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 := mul_pos (pow_pos (by linarith) _) S.valuePos_41
  have total : S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 * (S.P.r / S.elimInrDep_6) =
      S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep) := by field_simp [S.valuePos_41.ne']
  have up : 1 + 2 * Fintype.card (WCP.inrE dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (WCP.inrE dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6) ≤ (framePre (cellA S) a S.P.Δ).card :=
    fun a ha => by linarith [cardLeFramePre_3 S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine jLeRk (T₂ := framePre (cellA S) (3 * S.P.Δ) S.P.Δ) (m := fun t => rank (S.oneLeVal t))
    (k := fun t => rank (S.oneLeVal t ⊓ S.cardEqLinMap)) hV (div_pos S.ok.r_pos S.valuePos_41) (by linarith) (by linarith) hε
    (by linarith) (fun _ => valNonneg5 _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => subBound_75 S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [framePreLeCard_3 S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, framePreEq_14, hη]
    exact cardBound_67 le_rfl (by linarith)
  · rw [total, framePreEq_14, hη]
    exact cardBound_60 (by linarith) (by linarith)
  · rw [total]
    refine (framePreLeCard_2 S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end ManyCoeEquivFunOnFiniteSymmTheory
theorem depGeneralPosition : ArithConstantFamilyCond_11 := by
  intro ι _ _ dep S _
  show ∃ t, S.GeneralPositionA t (5 * (13 * (Fintype.card (WCP.inrE dep) : ℝ) + 1))
  obtain ⟨t, ht, mass, ker⟩ := ManyCoeEquivFunOnFiniteSymmTheory.subLeMul_11 S rfl
  rw [RPosPiUnivIccTheory.frameIffMul (RPosPiUnivIccTheory.oneBound_81 S)] at ht
  have back : S.elimInrDep_6 * (S.P.r / S.elimInrDep_6) = S.P.r := mul_div_cancel₀ _ S.valuePos_41.ne'
  have bound : S.elimInrDep_6 * (5 * ((13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) * (S.P.r / S.elimInrDep_6)) =
      5 * (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.valuePos_41, back]
    exact mul_le_mul_of_nonneg_left mass S.valuePos_41.le
  · exact (mul_le_mul_of_nonneg_left ker S.valuePos_41.le).trans_eq bound
section matrixPowerSeries
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
theorem valueNonneg_361 {S : SrCan dep} {t : WCP.inrE dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionA t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos
theorem submodMatrixLeLift (S : SrCan dep) {Z : S.Ω.Sub Unit} (h : S.X.psIdl S.P ≤ Z) :
    rank (Z ⊓ S.X.M S.P) - rank (S.X.smMat5 S.P) ≤ rank (S.m.lift Z) ∧
      rank (S.m.lift Z) ≤ rank (Z ⊓ S.X.M S.P) - rank (S.X.smMat5 S.P) + 2 * S.P.ε * S.X.analyticAtA S.P := by
  have lower := S.m.hLiftBound Z
  have upper := S.m.logLePow Z
  rw [inf_eq_right.2 (S.diffEventuallySubsetLe.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) ≤ S.P.ε * (2 * S.X.analyticAtA S.P) :=
    mul_le_mul (by nlinarith [ProbabilityMin.oneBound_44 S]) S.cardLeAnalyticAt_2
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.factorialBoundValuePosLe]) _)) hε.le
  exact ⟨lower, by linarith⟩
theorem analyticAtEqSub_2 (S : SrCan dep) : S.X.analyticAtA S.P = rank (S.X.M S.P) - rank (S.X.psIdl S.P) := by
  rw [MatZeroLocus.analyticAtA, RLat.rel, inf_eq_right.2 S.interSubsetLeftEventuallyLELe]
  rfl
end matrixPowerSeries
theorem depCount_2 : ArithConstantFamilyCond_13 := by
  intro countAux_10 ι _ _ dep C₀ S _ t ht
  have count := countAux_10 dep
  have hC : 0 ≤ isAdicIdeal2 (Fintype.card (WCP.inrE dep)) := by unfold isAdicIdeal2 cVImpl; positivity
  show |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤
    2 * (isAdicIdeal2 (Fintype.card (WCP.inrE dep)) + (1 + isAdicIdeal2 (Fintype.card (WCP.inrE dep))) * |C₀| +
      10 * Fintype.card (WCP.inrE dep)) * S.P.ε * S.X.analyticAtA S.P
  generalize isAdicIdeal2 (Fintype.card (WCP.inrE dep)) = C at hC count ⊢
  obtain ⟨low, up⟩ := count S
  have hC₀ := valueNonneg_361 ht
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.analyticAtLeCard
  have hValBoundEq := ProbabilityMin.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hε₁ := ProbabilityMin.oneBound_44 S
  have hr := S.ok.r_pos
  have hm : 0 ≤ rank (S.oneLeVal t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.cardEqPts]
  set V := volume.real (coeffCond (WCP.inrE dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have hE0 : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.elimInrDep_6 * rank (S.oneLeVal t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.elimInrDep_6 * rank (S.oneLeVal t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.elimInrDep_6 * rank (S.oneLeVal t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (WCP.inrE dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (2 * S.X.analyticAtA S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hValBoundEq hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have optionEquivLeftNeAeval := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith
theorem depCount : ArithConstantFamilyCond_8 := by
  intro countAux_10 ι _ _ dep C₀ S _ t ht
  have count := countAux_10 dep
  have hC : 0 ≤ maxAux_40 (Fintype.card (WCP.inrE dep)) := by unfold maxAux_40 cVImpl; positivity
  show rank (⊤ : S.m.N.Sub Unit) - rank (((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift (S.X.psIdl S.P) : S.m.N.Sub Unit) ≤
    (2 * (maxAux_40 (Fintype.card (WCP.inrE dep)) + 2 * |C₀| + 10 * Fintype.card (WCP.inrE dep)) + 2) *
      S.P.ε * S.X.analyticAtA S.P
  generalize maxAux_40 (Fintype.card (WCP.inrE dep)) = C at hC count ⊢
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := valueNonneg_361 ht
  have image := ProbabilityMin.ptsLeMatrixDep S t ht.high
  have top := (submodMatrixLeLift S (le_top (a := S.X.psIdl S.P))).2
  have bottomA := (submodMatrixLeLift S le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.interSubsetLeftEventuallyLELe] at bottomA
  have l₂ := (abs_le.1 S.analyticAtLeCard).2
  have hValBoundEq := ProbabilityMin.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have hmkImpl : 0 ≤ rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) := sub_nonneg.2 (strictrank.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.elimInrDep_6 * (rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (coeffCond (WCP.inrE dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low hmkImpl
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (2 * S.X.analyticAtA S.P)) := by gcongr
  linarith [analyticAtEqSub_2 S]
theorem totDep : ArithConstantFamilyCond := by
  intro tot basAux ι _ _ dep C₀ S hS t ht Z hO hM
  have hC₂ : 0 ≤ maxAux_45 (sgEval dep) C₀ := by unfold maxAux_45 maxAux_40 cVImpl; positivity
  show |rank (S.existsAlgIndepOnInjective t Z) - (rank Z - rank (S.X.psIdl S.P))| ≤ (maxAux_30 (sgEval dep) C₀ + maxAux_45 (sgEval dep) C₀ + 2) * S.P.ε * S.X.analyticAtA S.P
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot dep C₀ S hS t ht)
  have completionE := basAux dep C₀ S hS t ht
  have elimNeZero := ProbabilityMin.subEq_41 S.matDep2 ((S.oneLeVal t).pow _) (S.m.lift Z)
  have below := strictrank.monotone (sup_le_sup_left (S.m.mono hO) (((S.oneLeVal t).pow _).sub34 S.matDep2))
  have above := strictrank.monotone (le_top (a := ((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift Z))
  obtain ⟨u₁, lamSm⟩ := submodMatrixLeLift S (le_top (a := S.X.psIdl S.P))
  obtain ⟨z₁, z₂⟩ := submodMatrixLeLift S hO
  rw [S.m.lift_top, top_inf_eq] at u₁ lamSm
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [subEqCard2] at elimNeZero
  have pos : 0 ≤ maxAux_45 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.analyticAtPos.le
  rw [SrCan.existsAlgIndepOnInjective, abs_le]
  constructor <;> linarith [analyticAtEqSub_2 S]
end Arithmetic.E.ConstantFamily
end
end
/- P.M39891 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS
theorem realVolume (P : BindD) {B : Type} [Fintype B] (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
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
theorem charpolyEqEq_2 {B : Type} [Fintype B] (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (IntgGeLe.charpolyE j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B * σ ^ Fintype.card B =
      (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [IntgGeLe.charpolyE, IntgGeLe.powEq_89 _ hσ, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, mul_pow]
  field_simp
  ring
theorem oneLeMaxSqrt (b n : ℕ) {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    1 ≤ maxSqrt b n ε ∧ 20 * (n : ℝ) ≤ maxSqrt b n ε ∧
      Real.exp (-(maxSqrt b n ε / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have hn0Aux : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set X : ℝ := (b + 2) * Real.log (1 / ε) + b * Real.log 3 with hX
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have realAux_36 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hClBallMem : 0 ≤ X := by positivity
  set M : ℝ := max 5 (Real.sqrt X) with hM
  have hA : maxSqrt b n ε = 4 * n * M := rfl
  have hq : maxSqrt b n ε / (4 * n) = M := by
    rw [hA]; exact mul_div_cancel_left₀ M (by positivity)
  have varsX_3 : 5 ≤ M := le_max_left _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; nlinarith
  · rw [hq]
    have extAux_17 : X ≤ M ^ 2 := by
      have h1 : Real.sqrt X ≤ M := le_max_right _ _
      have h2 := Real.sq_sqrt hClBallMem
      nlinarith [Real.sqrt_nonneg X]
    have hexpAux : Real.exp (-M ^ 2) ≤ Real.exp (-X) := Real.exp_le_exp.2 (by linarith)
    have hvalAux : Real.exp (-X) * 3 ^ b = ε ^ 2 * ε ^ b := by
      have e1 : -X = ((b + 2 : ℕ) : ℝ) * Real.log ε + -((b : ℝ) * Real.log 3) := by
        rw [hX, one_div, Real.log_inv]; push_cast; ring
      rw [e1, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hε, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      have h3 : (3 : ℝ) ^ b ≠ 0 := by positivity
      field_simp
      ring
    calc Real.exp (-M ^ 2) * 3 ^ b ≤ Real.exp (-X) * 3 ^ b := by gcongr
      _ = ε ^ 2 * ε ^ b := hvalAux
theorem expLeCharpolyEq {B : Type} [Fintype B] (j : B → ℕ) (n : ℕ) (A : ℝ) (hjn : ∀ β, j β + 1 ≤ n) :
    (Real.exp (-A ^ 2 / 2) / (2 * Real.pi * n)) ^ Fintype.card B ≤ IntgGeLe.charpolyE j 1 fun _ => (A, 0) := by
  unfold IntgGeLe.charpolyE
  rw [← Finset.card_univ, ← Finset.prod_const]
  gcongr with β hβ
  rw [IntgGeLe.expEq_67 _ one_pos]
  have hj : (1 : ℝ) ≤ (j β : ℝ) + 1 := by
    have := (Nat.cast_nonneg (j β) : (0 : ℝ) ≤ _); linarith
  have hJBd2 : (j β : ℝ) + 1 ≤ n := by exact_mod_cast hjn β
  have e : (A, (0 : ℝ)).1 ^ 2 + (A, (0 : ℝ)).2 ^ 2 = A ^ 2 := by simp
  rw [e, mul_one]
  have h1 : (2 * Real.pi * (n : ℝ))⁻¹ ≤ (2 * Real.pi * ((j β : ℝ) + 1))⁻¹ := by
    apply inv_anti₀ (by positivity)
    gcongr
  have h2 : Real.exp (-A ^ 2 / 2) ≤ Real.exp (-A ^ 2 / (2 * ((j β : ℝ) + 1))) := by
    apply Real.exp_le_exp.2
    have h3 : A ^ 2 / (2 * ((j β : ℝ) + 1)) ≤ A ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg A) (by norm_num) (by linarith)
    rw [neg_div, neg_div]
    linarith
  rw [div_eq_mul_inv, mul_comm (2 * Real.pi * ((j β : ℝ) + 1))⁻¹]
  exact mul_le_mul h2 h1 (by positivity) (by positivity)
theorem charpolyEqEq_3 {B : Type} [Fintype B] (j : B → ℕ) {ε n A ρ : ℝ} (hε : 0 < ε)
    (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) (hn : 0 < n) (hjn : ∀ β, (j β : ℝ) + 1 ≤ n)
    (hA₁ : 1 ≤ A) (hAn : 20 * n ≤ A)
    (finsuppSingle_53 : Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ Fintype.card B ≤ ε ^ 2 * ε ^ Fintype.card B)
    (hρ : 0 < ρ) (htailAux_3 : 5 * (ε / A) ≤ ρ)
    (htail : (∑ β, ((j β : ℝ) + 1)) / ρ ^ 2 ≤
      ε ^ 2 * ((IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * (ε / A)) ^ Fintype.card B * (ε * (ε / A)) ^ Fintype.card B)) :
    ∀ σ, max 3 (8 / (ε * (ε * (ε / A)))) ≤ σ → ∃ P : BindD, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧
      P.ε = ε ∧ P.SrLam j (σ ^ 2) ∧
      (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * (ε / A)) ^ Fintype.card B * ((ε / A) / Fintype.card B) ^ Fintype.card B
        ≤ P.r * volume.real (coeffCond B P.N) := by
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  have hA : 0 < A := one_pos.trans_le hA₁
  set ν := ε / A with hν
  have hDivPos3 : 0 < ν := by positivity
  have hDivLeSelfEq_2 : ν ≤ ε := div_le_self hε.le hA₁
  have hMulEqMulDivCancel : A * ν = ε := by rw [hν]; field_simp
  set c := (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hc₀ : 0 < c := mul_pos (Finset.prod_pos fun β _ => IntgGeLe.valuePos_56 _ one_pos _) (by positivity)
  intro σ hValGt
  have hLeMaxLeftEq_16 : 3 ≤ σ := (le_max_left _ _).trans hValGt
  have hσ : 0 < σ := by linarith
  have hbig : 8 ≤ σ * (ε * (ε * ν)) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hValGt)
  let P : BindD :=
    { A := A * σ, N := ν * σ, Δ := ε * (ν * σ), R := ρ * σ, ε := ε, s := A * σ / (2 * n)
      r := (IntgGeLe.charpolyE j (σ ^ 2) fun _ => (A * σ, 0)) * (ε * (ν * σ)) ^ b }
  have hr : P.r * σ ^ b = c := by simpa only [P, hc, hb, mul_assoc] using charpolyEqEq_2 j A (ε * ν) hσ
  have hr₀ : 0 < P.r := (mul_pos_iff_of_pos_right (pow_pos hσ b)).1 (hr ▸ hc₀)
  have hN : 0 < P.N := mul_pos hDivPos3 hσ
  have hΔ : 0 < P.Δ := mul_pos hε hN
  have hNBound_11 : P.Δ ≤ P.N := mul_le_of_le_one_left hN.le hε₁
  have hflatA := @realVolume P B _ j (σ ^ 2) (by positivity) hε hε' (mul_pos hA hσ).le hΔ.le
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
theorem cardMulNonneg : CardMaxSqrtCond := by
  intro B _ j n ε hε hε' hn hjn
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  have hn0Aux : (0 : ℝ) < n := by exact_mod_cast hn
  have hJBd2 : ∀ β, (j β : ℝ) + 1 ≤ n := fun β => by exact_mod_cast hjn β
  obtain ⟨hA₁, hAn, finsuppSingle_53⟩ := oneLeMaxSqrt b n hn hε hε₁
  have helimA := expLeCharpolyEq j n (maxSqrt b n ε) hjn
  have hA : 0 < maxSqrt b n ε := by linarith
  have hDivPos3 : 0 < maxSqrtExp b n ε := div_pos hε hA
  have hMaxSqrtEq : maxSqrtExp b n ε = ε / maxSqrt b n ε := rfl
  set A := maxSqrt b n ε with hAEqAdd
  set ν := maxSqrtExp b n ε with hν
  set c := (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hclAux : expMaxSqrt b n ε ≤ c := mul_le_mul_of_nonneg_right helimA (by positivity)
  have hcl0 : 0 < expMaxSqrt b n ε := by
    have h1 : 0 < Real.exp (-A ^ 2 / 2) / (2 * Real.pi * n) := by positivity
    exact mul_pos (pow_pos h1 _) (pow_pos (mul_pos hε hDivPos3) _)
  have hsum : (∑ β, ((j β : ℝ) + 1)) ≤ b * n := by
    calc (∑ β, ((j β : ℝ) + 1)) ≤ ∑ _β : B, (n : ℝ) := Finset.sum_le_sum fun β _ => hJBd2 β
      _ = b * n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set D := ε ^ 2 * (expMaxSqrt b n ε * (ε * ν) ^ b) with hD
  have hD0 : 0 < D := mul_pos (pow_pos hε 2) (mul_pos hcl0 (pow_pos (mul_pos hε hDivPos3) _))
  set Y := (b * n : ℝ) / D with hY
  have hY0Aux : 0 ≤ Y := div_nonneg (by positivity) hD0.le
  have hMaxSqrtEqMax : maxSqrt_2 b n ε = max (5 * ν) (Real.sqrt Y) := rfl
  have kAux : 0 < maxSqrt_2 b n ε := lt_of_lt_of_le (by positivity : (0:ℝ) < 5 * ν) ((le_max_left (5 * ν) (Real.sqrt Y)).trans_eq hMaxSqrtEqMax.symm)
  have hMaxSqrtEqBy : Y ≤ maxSqrt_2 b n ε ^ 2 := by
    have h1 : Real.sqrt Y ≤ maxSqrt_2 b n ε := (le_max_right (5 * ν) (Real.sqrt Y)).trans_eq hMaxSqrtEqMax.symm
    have h2 := Real.sq_sqrt hY0Aux
    nlinarith [Real.sqrt_nonneg Y]
  have htail : (∑ β, ((j β : ℝ) + 1)) / maxSqrt_2 b n ε ^ 2 ≤ ε ^ 2 * (c * (ε * (ε / A)) ^ b) := by
    calc (∑ β, ((j β : ℝ) + 1)) / maxSqrt_2 b n ε ^ 2 ≤ (b * n : ℝ) / maxSqrt_2 b n ε ^ 2 :=
          div_le_div_of_nonneg_right hsum (by positivity)
      _ ≤ D := by
          rw [div_le_iff₀ (by positivity)]
          have hPowEqLtTwoPowSelf_2 : D * Y = b * n := by rw [hY]; field_simp
          nlinarith
      _ ≤ ε ^ 2 * (c * (ε * (ε / A)) ^ b) := by
          rw [hD, ← hMaxSqrtEq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hclAux (by positivity)) (by positivity)
  have htailAux_3 : 5 * (ε / A) ≤ maxSqrt_2 b n ε := by rw [← hMaxSqrtEq]; exact (le_max_left (5 * ν) (Real.sqrt Y)).trans_eq hMaxSqrtEqMax.symm
  have hvAux : 0 < (ν / b) ^ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · simp [h]
    · positivity
  refine ⟨hA, mul_pos hcl0 hvAux, fun σ hσ => ?_⟩
  obtain ⟨P, h1, h2, h3, h4, h5, h6Aux⟩ := charpolyEqEq_3 j hε hε' hn0Aux hJBd2 hA₁ hAn finsuppSingle_53 kAux htailAux_3 htail σ hσ
  refine ⟨P, h1, h2, h3, h4, h5, le_trans ?_ h6Aux⟩
  show expMaxSqrt b n ε * (ν / b) ^ b ≤ c * ((ε / A) / b) ^ b
  rw [← hMaxSqrtEq]
  exact mul_le_mul_of_nonneg_right hclAux hvAux.le
end Arithmetic.E.ConstantFamily
end
end
/- P.M51700 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS
theorem depWide : ArithConstantFamilyCond_2 := by
  intro depAux_140 encardBoundDep encardBd2
  intro ι _ _ dep C₀ S hε t h z T θ hT
  have hτ := ProbabilityMono.submodGtAevalEq hT
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ with hIcoMem
  have below := S.subDepBound_3 h z T θ
  have hIioE := ProbabilityMono.leRflSubmodLe S t (ProbabilityMono.distSubmodLe S z T (show θ' ≤ θ by linarith))
  have triA := RLat.relBd4 (S.existsAlgIndepOnInjective t (S.subAux_73 z T θ)) (S.subDep t (S.submodDep_11 z T θ')) (S.subDep t (S.submodDep_11 z T θ))
  rw [RLat.supInfCommEq _ (S.subDep t (S.submodDep_11 z T θ')), RLat.subE3 below, RLat.subE3 hIioE] at triA
  simp only [subCardEq, ProbabilityMono.finrankEq_7, ProbabilityMono.finrankEqAevalEq] at triA
  have len := (abs_le.1 (depAux_140 dep C₀ S hε t h _ (S.leSupRightSupLeLe z T θ).1 (S.leSupRightSupLeLe z T θ).2)).2
  have szZMod := S.subLeFIff z T θ
  have flat := (abs_le.1 (ProbabilityMono.depLeCard S (fun β => eval3 (evalEqZero3 dep T) β)
    (θ + Fintype.card (WCP.inrE dep) * S.P.Δ))).2
  have cut := (ProbabilityMono.zModBound_5 S _ (c := θ + Fintype.card (WCP.inrE dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (encardBoundDep dep S _ θ' hτ)
  have low := ProbabilityMono.zModLeAnalyticAt h hτ θ'
  have high := encardBd2 dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : maxAux_22 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P = maxAux_28 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P +
      20 * (Fintype.card (WCP.inrE dep) : ℝ) * S.P.ε * S.X.analyticAtA S.P + maxAux_26 (sgEval dep) * S.P.ε * S.X.analyticAtA S.P +
      maxAux_35 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P + 2 * (2 * |C₀| * S.P.ε * S.X.analyticAtA S.P) := by
    simp only [maxAux_22, sgEval]; ring
  show _ ≤ maxAux_22 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P
  rw [split]
  linarith
theorem depSubmod_3 : ArithConstantFamilyCond_3 := by
  intro depAux_140 encardBound_21 encardBd2
  intro ι _ _ dep C₀ S hε t h ω γ hω mulReal
  have hτ : ProbabilityMono.sm3 fun β : WCP.inrE dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, mulReal.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨mulReal.choose⟩)
  show _ ≤ maxAux_37 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P
  rw [RLat.supInfCommEq, RLat.subE3 (S.subDepBound_4 h ω γ), subCardEq, subCardEq, ProbabilityMono.finrankEq_7]
  have len := (abs_le.1 (depAux_140 dep C₀ S hε t h _ (S.leSupRightSupLeLe_2 ω γ).1 (S.leSupRightSupLeLe_2 ω γ).2)).2
  have szZMod := S.subLeAnalyticAt_2 ω γ
  have flat := (abs_le.1 (ProbabilityMono.depLeCard S (fun β => ω β.1.1) (γ - 1))).1
  have fueterPolyaConjectureStatement := (abs_le.1 (encardBound_21 dep C₀ S hε t h)).1
  have dim := mul_le_mul_of_nonneg_right (ProbabilityMono.cardLeFinrank_3 S ω γ) (CRL.padicNonneg (S.oneLeVal t))
  have high := encardBd2 dep C₀ S t h _ γ (γ - 1) hτ (by linarith)
  rw [subCardEq] at dim
  have split : maxAux_37 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P = maxAux_28 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P +
      20 * (Fintype.card (WCP.inrE dep) : ℝ) * S.P.ε * S.X.analyticAtA S.P + maxAux_30 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P +
      maxAux_35 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P := by
    simp only [maxAux_37, sgEval]; ring
  rw [split]
  linarith
section depAux_167
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
theorem finrankEqCard_14 (S : SrCan dep) :
    Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N) = Fintype.card (toLexA S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
theorem cardPos_13 (S : SrCan dep) : 0 < Fintype.card (toLexA S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [WCP.finsuppWt] using S.valPos7⟩⟩
theorem cardNonneg_11 (S : SrCan dep) (b b' : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) :
    0 ≤ relativeFinrank b b' ∧ relativeFinrank b b' ≤ Fintype.card (toLexA S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (midCl S.p) b' : ℝ) ≤ Module.finrank (midCl S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (midCl S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (toLexA S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq (finrankEqCard_14 S))
  rw [relativeFinrank]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (midCl S.p) b')]
theorem analyticAtFinrank_2 (S : SrCan dep) (t : WCP.inrE dep → ℕ)
    (b b' : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) {e : ℝ}
    (total : |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤ e) :
    |relativeFinrank b b' * rank (S.oneLeVal t) -
      S.X.analyticAtA S.P * (relativeFinrank b b' / Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (toLexA S.p dep S.P.N) := Nat.cast_pos.2 (cardPos_13 S)
  obtain ⟨low, high⟩ := cardNonneg_11 S b b'
  have factor : relativeFinrank b b' * rank (S.oneLeVal t) - S.X.analyticAtA S.P * (relativeFinrank b b' / Fintype.card (toLexA S.p dep S.P.N)) =
      relativeFinrank b b' / Fintype.card (toLexA S.p dep S.P.N) *
        (Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P) := by
    field_simp
  rw [finrankEqCard_14 S, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
theorem analyticAtBound_2 (S : SrCan dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.analyticAtA S.P ≤ C' * S.P.ε * S.X.analyticAtA S.P := by
  gcongr
  exacts [S.analyticAtPos.le, S.ok.ε_pos.le]
theorem subDepLeMax_2 (depAux_144 : DepDepCondCond_2) (depAux_143 : DepDepCondCond_3) (dep : ι → ℕ) (C₀ : ℝ) (S : SrCan dep) (hS : S.P.ε ≤ 1)
    (t : WCP.inrE dep → ℕ) (ht : S.GeneralPositionA t C₀) (Z : S.Ω.Sub Unit)
    (b : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) (pair : S.Pair Z b) :
    (S.X.psIdl S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      RLat.rkDist (S.existsAlgIndepOnInjective t Z) (S.subDep t b) ≤ max (maxAux_22 (sgEval dep) C₀) (maxAux_37 (sgEval dep) C₀) * S.P.ε * S.X.analyticAtA S.P := by
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.leSupRightSupLeLe z T θ, (depAux_144 dep C₀ S hS t ht z T θ hT).trans (analyticAtBound_2 S (le_max_left _ _))⟩
  · exact ⟨S.leSupRightSupLeLe_2 ω γ, (depAux_143 dep C₀ S hS t ht ω γ h₁ h₂).trans (analyticAtBound_2 S (le_max_right _ _))⟩
end depAux_167
theorem depMax : ArithConstantFamilyCond_7 := by
  intro depAux_141 depAux_144 depAux_143 depAux_140 encardBound_21
  intro ι _ _ dep S hS α Z b x y hx hy
  have hD : maxAux_15 (sgEval dep) = 6 * max (max (max (maxAux_22 (sgEval dep) (coeffEqF (sgEval dep))) (maxAux_37 (sgEval dep) (coeffEqF (sgEval dep))))
      (maxAux_28 (sgEval dep) (coeffEqF (sgEval dep)))) (maxAux_30 (sgEval dep) (coeffEqF (sgEval dep))) := rfl
  show _ ≤ maxAux_15 (sgEval dep) * (saMvP2 x + saMvP2 y) * S.P.ε * S.X.analyticAtA S.P
  rw [hD]
  set C := max (max (max (maxAux_22 (sgEval dep) (coeffEqF (sgEval dep))) (maxAux_37 (sgEval dep) (coeffEqF (sgEval dep))))
      (maxAux_28 (sgEval dep) (coeffEqF (sgEval dep)))) (maxAux_30 (sgEval dep) (coeffEqF (sgEval dep))) with hC
  obtain ⟨t, ht⟩ := depAux_141 dep S hS
  have encodeBd : ∀ a, S.Pair (Z a) (b a) → (S.X.psIdl S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      RLat.rkDist (S.existsAlgIndepOnInjective t (Z a)) (S.subDep t (b a)) ≤ C * S.P.ε * S.X.analyticAtA S.P := fun a pa =>
    have hp := subDepLeMax_2 depAux_144 depAux_143 dep _ S hS t ht _ _ pa
    ⟨hp.1, hp.2.trans (analyticAtBound_2 S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have addBd58 : ∀ Z', S.X.psIdl S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |rank (S.existsAlgIndepOnInjective t Z') - (rank Z' - rank (S.X.psIdl S.P))| ≤ C * S.P.ε * S.X.analyticAtA S.P := fun Z' h₁ h₂ =>
    (depAux_140 dep _ S hS t ht Z' h₁ h₂).trans (analyticAtBound_2 S (le_max_of_le_left (le_max_right _ _)))
  have mass := (encardBound_21 dep _ S hS t ht).trans (analyticAtBound_2 S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.analyticAtA S.P)
  have unifEqRoot := relEval (f := S.existsAlgIndepOnInjective t) (b := fun a => S.subDep t (b a)) (fun Z _ => S.liftInfMatrixDepEq t Z) addBd58
    (hx.mono fun a => encodeBd a) (hy.mono fun a => encodeBd a)
  have finrankDim_2 := analyticAtFinrank_2 S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.analyticAtA S.P := (abs_nonneg _).trans finrankDim_2
  have size : (1 : ℝ) ≤ saMvP2 x + saMvP2 y := by exact_mod_cast (oneBd17 x).trans (Nat.le_add_right ..)
  rw [S.relEqEval] at unifEqRoot
  calc _ ≤ _ := abs_sub_le _ (relativeFinrank (x.eval b) (y.eval b) * rank (S.oneLeVal t)) _
    _ ≤ 5 * (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) + (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) :=
      (add_le_add) unifEqRoot (finrankDim_2.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring
end Arithmetic.E.ConstantFamily
end
end
/- P.M73257 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS
section depAux_174
variable {B : Type} [Fintype B]
theorem volumeBound_6 {τ : B → ℝ} {c c' N N' t : ℝ} (β : B) (ht : 0 ≤ t) (hN₀ : 0 ≤ N')
    (hc : c' ≤ c + τ β * t) (hN : N' ≤ N + t) :
    volume.real (CoeffEvalH τ c' N') ≤ volume.real (CoeffEvalH τ c N) + t * N' ^ (Fintype.card B - 1) := by
  classical
  let e : B → ℝ := Pi.single β (-t)
  let signE : Set (B → ℝ) := (fun x => x + e) ⁻¹' CoeffEvalH τ c N
  let thin : Set (B → ℝ) := Set.Icc 0 (Function.update (fun _ => N') β t)
  have hfarAux : volume signE = volume (CoeffEvalH τ c N) := measure_preimage_add_right _ _ _
  have consValFinOne : volume.real thin = t * N' ^ (Fintype.card B - 1) := by
    have hle : (0 : B → ℝ) ≤ Function.update (fun _ => N') β t := le_update_iff.mpr ⟨ht, fun _ _ => hN₀⟩
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
    simp [Finset.prod_update_of_mem (Finset.mem_univ β), Finset.card_sdiff]
  have hsub : CoeffEvalH τ c' N' ⊆ signE ∪ thin := by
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
  calc volume.real (CoeffEvalH τ c' N') ≤ volume.real (signE ∪ thin) := measureReal_mono hsub hfin
    _ ≤ volume.real signE + volume.real thin := measureReal_union_le _ _
    _ = _ := by rw [consValFinOne, measureReal_def, hfarAux, measureReal_def]
theorem cardBound_305 [Nonempty B] {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (hsN : s ≤ N) :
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
end depAux_174
theorem valueNonneg_315 (b : ℕ) : 0 ≤ cVImpl b := by unfold cVImpl; positivity
theorem unfoldAddMul : ArithConstantFamilyCond_5 := by
  intro B _ N s hN hs hsN
  unfold cVImpl
  refine ⟨?_, ?_⟩
  · rw [add_mul, one_mul]
    rcases isEmpty_or_nonempty B with hB | hB
    · have h : coeffCond B (N + s) ⊆ coeffCond B N := fun x hx => ⟨hx.1, by simpa using hN, hx.2.2⟩
      exact (measureReal_mono h (volumeNeTop _ _ _)).trans (le_add_of_nonneg_right (by positivity))
    · have h := volumeBound_6 (τ := 0) (c := 0) (c' := 0) (N := N) (N' := N + s) (t := 2 * s) hB.some
        (by positivity) (by positivity) (by simp) (by linarith)
      exact h.trans (add_le_add le_rfl (cardBound_305 hN hs hsN))
  · rintro τ c - ⟨β, hβ⟩
    have : Nonempty B := ⟨β⟩
    have h := volumeBound_6 (τ := τ) (c := c) (c' := c + s) (N := N) (N' := N + s) (t := 2 * s) β
      (by positivity) (by positivity) (by nlinarith) (by linarith)
    exact h.trans (add_le_add le_rfl (cardBound_305 hN hs hsN))
theorem evalBoundDep : ArithConstantFamilyCond_4 := by
  intro evalBd ι _ _ dep S
  have hC := valueNonneg_315 (sgEval dep)
  have hb0Aux : (0 : ℝ) ≤ (Fintype.card (WCP.inrE dep) : ℝ) := Nat.cast_nonneg _
  refine ⟨volumeLePts (ProbabilityMin.oneLeLam S) (fun _ => le_rfl) 0 _, ?_⟩
  have hN := S.valPos7
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.variableChangeEq ▸ S.factorialBoundValuePosLe
  have isIntAdj72 : (Fintype.card (WCP.inrE dep) : ℝ) / S.P.N ≤
      (Fintype.card (WCP.inrE dep) : ℝ) * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have hCardEqBy_51 : (Fintype.card (WCP.inrE dep) : ℝ) ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (isIntAdj72.trans (ProbabilityMin.cardBound_79 S))
    linarith
  refine (ptsLeVolume (ProbabilityMin.oneLeLam S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [ProbabilityMin.coeffCondEq (by positivity)]
  refine mul_le_mul_of_nonneg_left
    ((evalBd (WCP.inrE dep) _ _ hN hb0Aux hCardEqBy_51).1.trans ?_) S.valuePos_41.le
  unfold isAdicIdeal2
  rw [mul_assoc]
  gcongr
theorem evalBoundDep_2 : ArithConstantFamilyCond_9 := by
  intro evalBd ι _ _ dep S
  have hC := valueNonneg_315 (sgEval dep)
  have hb0Aux : (0 : ℝ) ≤ (Fintype.card (WCP.inrE dep) : ℝ) := Nat.cast_nonneg _
  set b : ℝ := ((Fintype.card (WCP.inrE dep) : ℕ) : ℝ) with hBEqMat
  set s := 4 * b * S.P.Δ with hs
  have hN := S.valPos7
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.variableChangeEq]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [ProbabilityMin.cardBound_79 S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (coeffCond (WCP.inrE dep) (S.P.N - s)) ≤
      volume.real (coeffCond (WCP.inrE dep) S.P.N) :=
    volumeBound le_rfl (by linarith)
  refine ⟨volume.real (coeffCond (WCP.inrE dep) (S.P.N - s)),
    volumeLePts (ProbabilityMin.oneLeLam S) (fun _ => le_rfl) 0 _, measureReal_nonneg, hle, ?_⟩
  have h := (evalBd (WCP.inrE dep) _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : cVImpl (sgEval dep) * (s / (S.P.N - s)) * volume.real (coeffCond (WCP.inrE dep) (S.P.N - s)) ≤
      cVImpl (sgEval dep) * (8 * b * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N) := by gcongr
  have e : maxAux_40 (sgEval dep) = cVImpl (sgEval dep) * (8 * b) := rfl
  rw [e]
  linarith
theorem evalBoundDep_3 : ArithConstantFamilyCond_10 := by
  intro evalBd ι _ _ dep S τ c hτ
  have hC := valueNonneg_315 (sgEval dep)
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.factorialBoundValuePosLe]
  have hε := S.ok.ε_pos
  have cardBd2 := (evalBd (WCP.inrE dep) S.P.N (4 * Fintype.card (WCP.inrE dep) * S.P.Δ) S.valPos7
    (by positivity) (by linarith [ProbabilityMono.cardBound_75 S, S.valPos7])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (WCP.inrE dep) * S.P.Δ / S.P.N =
      4 * Fintype.card (WCP.inrE dep) * S.P.ε := by
    rw [S.ok.variableChangeEq, div_eq_iff S.valPos7.ne']
    ring
  rw [ratio] at cardBd2
  have injEqMap := mul_le_mul_of_nonneg_left cardBd2 S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (ProbabilityMono.volumeLeAnalyticAt_2 S)
    (show 0 ≤ cVImpl (sgEval dep) * (4 * Fintype.card (WCP.inrE dep) * S.P.ε) by positivity)
  have e : maxAux_26 (sgEval dep) = 8 * (Fintype.card (WCP.inrE dep) : ℝ) * cVImpl (sgEval dep) := rfl
  rw [e]
  unfold ProbabilityMono.zMod7
  linarith
theorem cardBoundDep : ArithConstantFamilyCond_6 := by
  intro cardBd2 ι _ _ dep C₀ S t h τ c c' hτ hc
  have hC : 0 ≤ maxAux_26 (sgEval dep) := by
    unfold maxAux_26; have := valueNonneg_315 (sgEval dep); positivity
  have hε := S.ok.ε_pos
  have hl := S.analyticAtPos
  have count := mul_le_mul_of_nonneg_right (ptsLeVolume (w := fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2)
    (fun β => ProbabilityMin.oneLeLam S _) hτ.1 c S.P.N) (CRL.padicNonneg (S.oneLeVal t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (ProbabilityMono.mulBoundAux_122 h)).2 (measureReal_nonneg (μ := volume)
    (s := CoeffEvalH τ (c + Fintype.card (WCP.inrE dep)) (S.P.N + Fintype.card (WCP.inrE dep))))
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have opTgt := (ProbabilityMono.zModBound_5 S τ hc (N₁ := S.P.N + Fintype.card (WCP.inrE dep)) (by linarith)).trans
    (cardBd2 dep S τ c' hτ)
  have small : maxAux_26 (sgEval dep) * S.P.ε * S.X.analyticAtA S.P ≤ maxAux_26 (sgEval dep) * 1 * S.X.analyticAtA S.P := by
    gcongr; exact ProbabilityMono.oneBound_44 S
  have bound : ProbabilityMono.zMod7 S τ (c + Fintype.card (WCP.inrE dep))
      (S.P.N + Fintype.card (WCP.inrE dep)) ≤ (2 + maxAux_26 (sgEval dep)) * S.X.analyticAtA S.P := by
    linarith [ProbabilityMono.zModBd S τ c']
  have injEqMap := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold maxAux_35
  unfold ProbabilityMono.zMod7 ProbabilityMono.logLeRk SrCan.elimInrDep_6 at *
  rw [subCardEq] at count
  linarith
end Arithmetic.E.ConstantFamily
end
end
/- P.M46456 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open Ultralimits
structure FSF (X : mat7) (R : UFTopUnif) extends IndepH R where
  exact : ∀ᶠ p in R.filterPrimes, X p.2 (A.res p.2) R.n (ζ p) (mvPolynomialIff p.1)
  normal : ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) a,
    LocU (fun ω α => E α ω) →
      (ζ p E a).rankMes = ProbabilityTheory.gaussianReal 0 (RMA.radius (ζ p E a) ^ 2).toNNReal
end APF.PPM
end
end
/- P.M60705 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM (sm6 mat7 UFRep)
open APF.PPM.WittGeo (CardSubMemH SrCan BindD distLeAdd WittDualLift fIff evalEqZero3 eval3 forAllDataGtPair volumeEq atTopAux_4 depSurj saMvP2 atomSupEq
  oneBd17)
section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {κ : ℝ}
  {E : mat2 dep → ResGeo.MSS → ZMod (p ^ n)} (d : CardSubMemH ζ κ (fIff dep) E) {P : BindD}
variable (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : distLeAdd d.midMem P D}
  (h : WittDualLift p (dep := dep) m.a.T D P.N)
abbrev depAux_50 : SrCan dep := ⟨p, W.M, κ, d.midMem, P, ok, D, m, hCutEqMin, h⟩
end Prime
end Arithmetic.G
end
end
/- P.M73236 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace UFTopUnif
variable (R : UFTopUnif)
def sumEv (i : ℕ) : ℝ := R.J i ^ (1 / 20 : ℝ)
def matZMod (i : ℕ) : ℕ := ⌈R.sumEv i ^ 3⌉₊
theorem cBound_7 (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ R.sumEv i :=
  ((tendsto_rpow_atTop (by norm_num)).comp tendstoFilter).eventually_ge_atTop c
theorem powEq_142 : ∀ᶠ i in (R.U : Filter ℕ), R.J i = R.sumEv i ^ 20 ∧ R.J i ^ (1 / 10 : ℝ) = R.sumEv i ^ 2 := by
  filter_upwards [tendstoFilter.eventually_ge_atTop 0] with i h
  constructor
  · rw [sumEv, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
  · rw [sumEv, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
theorem oneLeMatrixZMod : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.matZMod i ∧ R.sumEv i ^ 3 ≤ R.matZMod i ∧ (R.matZMod i : ℝ) ≤ 2 * R.sumEv i ^ 3 := by
  filter_upwards [R.cBound_7 1] with i h
  have h₁ : 1 ≤ R.sumEv i ^ 3 := one_le_pow₀ h
  exact ⟨Nat.one_le_ceil_iff.2 (by linarith), Nat.le_ceil _,
    (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩
end UFTopUnif
theorem powBoundAux_25 {c t : ℝ} {a b : ℕ} (hc : c ≤ t) (ht : 1 ≤ t) (hab : a < b) : c * t ^ a ≤ t ^ b :=
  calc c * t ^ a ≤ t * t ^ a := by gcongr
    _ = t ^ (a + 1) := by ring
    _ ≤ t ^ b := pow_le_pow_right₀ ht hab
theorem powBoundAux_603 {A : AGG} {d : ArakDeg A} {C t : ℝ} (hC : 0 ≤ C) {y : Fin 3 → A.M.F} {ρ : ℕ} (ht : 13 ≤ t)
    (hCt : 5 * C ≤ t) (hρ : (ρ : ℝ) ≤ 4 * t ^ 3) (hD : ∀ v, d.D (y v) ≤ t ^ 24) : logAux_66 d C y ρ ≤ t ^ 60 := by
  have t1 : 1 ≤ t := by linarith
  have r : (3 * ρ + 1 : ℝ) ≤ t ^ 4 := by
    have := powBoundAux_25 ht t1 (by norm_num : 3 < 4)
    linarith [one_le_pow₀ (n := 3) t1]
  have logAbs : Real.log (2 * (3 * ρ + 1)) ≤ 2 * t ^ 4 :=
    (Real.log_le_self (by positivity)).trans (by linarith)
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
theorem logLeLam_2 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (R.J i) ≤ S.lam i ∧ (S.lam i : ℝ) ≤ R.sumEv i :=
  (S.powBd15.and S.lamLeExp).filter_mono R.hU
theorem tendstoGtLam_11 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.tendstoGtLam_2).mono_left R.hU
def SubmodCond_8 (k : ℕ) (y : ℕ → S.A.M.F) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) (k * R.matZMod i) ∧ S.d.D (y i) ≤ R.sumEv i ^ (22 + k)
variable {S} {y z : ℕ → S.A.M.F}
theorem submodCond_7 (h : S.IntLog y) : S.SubmodCond_8 1 y := by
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
theorem distLeOne_3 (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) (3 * R.matZMod i) ∧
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
theorem SubmodCond_8.tendstoGtCompletion_2 (h : S.SubmodCond_8 1 y) : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) (3 * R.matZMod i) ∧
    S.d.D (y i) ≤ R.sumEv i ^ 60 := by
  filter_upwards [h, R.cBound_7 1] with i ⟨f, r, hD⟩ t1
  exact ⟨f, r.mono (by omega), hD.trans (pow_le_pow_right₀ t1 (by norm_num))⟩
theorem filterLeOne {k : ℕ} (hk : k ≤ 2) {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.SubmodCond_8 k (y v)) :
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
theorem filterPrimesEq (c : ℝ) : (fun _ => c) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (S.tendstoGtLam_11.comp R.tendstoFilterPrimes)))
theorem isBigOOfBound {w w' : S.TorH} (h : ∀ᶠ p in R.filterPrimes, dist (w p) (w' p) ≤ 1) : S.SuccH w w' :=
  (IsBigO.of_bound 1 (h.mono fun p hp => by simpa using hp)).trans_isLittleO (S.filterPrimesEq 1)
theorem triE (y : Fin 3 → S.A.M.F) : S.triA (y 0) (y 1) (y 2) = massOnePoint S.A y := by
  rw [triA]
  congr
  funext v
  fin_cases v <;> rfl
end IndepH
end APF.Ultralimits
end
end
/- P.M46114 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
theorem addBound_174 (x : ℝ) : ∃ q : ℕ, Odd q ∧ (0 < x → 3 ≤ q ∧ x ≤ q ∧ (q : ℝ) ≤ x + 3) := by
  refine ⟨2 * ⌈x / 2⌉₊ + 1, odd_two_mul_add_one _, fun hx => ?_⟩
  have h₀ : 1 ≤ ⌈x / 2⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have h₁ := Nat.le_ceil (x / 2)
  have h₂ := Nat.ceil_lt_add_one (by linarith : 0 ≤ x / 2)
  refine ⟨by omega, ?_, ?_⟩ <;> push_cast <;> linarith
theorem pairwiseGtDisjoint (q : ℕ) (I : Finset MAI) : ∃ l₁ l₂, l₁ ≠ l₂ ∧ Disjoint I (filterLab q l₁ l₂) := by
  refine ⟨I.sup Prod.snd + 1, I.sup Prod.snd + 2, by omega, Finset.disjoint_left.2 fun m hm h => ?_⟩
  have le : m.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hm
  rcases Finset.mem_insert.1 h with e | e
  · have : m.2 = I.sup Prod.snd + 1 := congrArg Prod.snd e
    omega
  · have : m.2 = I.sup Prod.snd + 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
    omega
namespace UFTopUnif
variable {R : UFTopUnif}
theorem logBound_14 {q : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) :
    ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ (11 * R.n + 2) * Real.log (R.J i) := by
  filter_upwards [h, tendstoFilter.eventually_ge_atTop 4] with i h SubmodIdealCondCond
  have LamAlgebraicNumbersCondition : 1 ≤ R.J i := by linarith
  have P : (2 * R.P₀ i : ℝ) ≤ R.J i ^ 11 := by
    have h₁ : (R.P₀ i : ℝ) < R.J i ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [powBoundAux_25 SubmodIdealCondCond LamAlgebraicNumbersCondition (by norm_num : 10 < 11), one_le_pow₀ (n := 10) LamAlgebraicNumbersCondition]
  have le : (q i : ℝ) ≤ R.J i ^ (11 * R.n + 2) := by
    have h₁ : R.J i * (2 * R.P₀ i) ^ R.n ≤ R.J i ^ (11 * R.n + 1) := by
      rw [pow_succ', pow_mul]; gcongr
    linarith [powBoundAux_25 SubmodIdealCondCond LamAlgebraicNumbersCondition (by norm_num : 11 * R.n + 1 < 11 * R.n + 2), one_le_pow₀ (n := 11 * R.n + 1) LamAlgebraicNumbersCondition]
  rcases Nat.eq_zero_or_pos (q i) with e | pos
  · rw [e, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg LamAlgebraicNumbersCondition)
  · simpa using Real.log_le_log (by exact_mod_cast pos) le
theorem FilterPrimesPrimes.pairwiseGtDisjoint {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {E} (h : R.FilterPrimesPrimes Z E) :
    ∃ I : ℕ → Finset MAI, ∀ᶠ p in R.filterPrimes, DependsOn (fun ω α => E p α ω) (I p.1 : Set MAI) := by
  obtain ⟨I, hI⟩ := (h.1.mono fun p hp => hp.1).choice
  refine ⟨fun i => ((R.subA i).subtype Nat.Prime : Finset Nat.Primes).biUnion fun P => I (i, P), ?_⟩
  filter_upwards [hI, tendsto_comap.eventually R.aMembershipEventuallyMem] with p hp hw
  refine hp.mono fun m hm => ?_
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨p.2, Finset.mem_subtype.2 hw, hm⟩)
variable {Z : Fin 2 → smVarieties} {z : Fin 2 → ℕ → ℝ}
theorem LocMeasureCond_2.sizeLeMax (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) : R.MesUnif (Z 0 + Z 1) (z 0) := by
  have below : R.BelowA (Z 1) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) (hZImpl.addGtLog 1).finEqRk
    filter_upwards [hz, tendstoFilter.eventually_ge_atTop 1] with i hz LamAlgebraicNumbersCondition
    have le : Real.exp (z 1 i) ≤ 1 * Real.exp (z 0 i) / R.J i := by
      rw [one_mul, ← Real.exp_log (by linarith : 0 < R.J i), ← Real.exp_sub]
      exact Real.exp_le_exp.2 (by linarith [Real.log_nonneg LamAlgebraicNumbersCondition])
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg, one_mul (prodMes.real _)]
    exact measureReal_mono (fun ω hω => le.trans_lt hω) (measure_ne_top prodMes _)
  exact (updateGt_3 hZImpl 0 (fun _ w => w 1) (fun _ _ _ h => h 1 (by simp)) ⟨1, below⟩).1.addGtLog 0
def fmA (Z : Fin 2 → smVarieties) : Fin 3 → smVarieties := ![Z 0, Z 0 + Z 1, Z 1]
theorem LocMeasureCond_2.existsForms (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) (v : Fin 3) :
    ∃ y, R.MesUnif (fmA Z v) y := by
  fin_cases v
  exacts [⟨_, hZImpl.addGtLog 0⟩, ⟨_, hZImpl.sizeLeMax hz⟩, ⟨_, hZImpl.addGtLog 1⟩]
theorem FilterPrimesPrimes.fmA {E} (h : R.FilterPrimesPrimes Z E) (v : Fin 3) :
    R.FilterPrimesPrimes (fun _ : Unit => fmA Z v) fun p _ => ![E p 0, E p 0 + E p 1, E p 1] v := by
  let e (α : Fin 2) : Unit ↪ Fin 2 := ⟨fun _ => α, fun _ _ _ => rfl⟩
  fin_cases v
  · exact h.comp (e 0)
  · have := (h.mvPDvdEval (α := 0) (γ := 1) (by decide) (β := fun _ => 1) (χ := fun _ => 1) (cGt 1)
      (.of_forall fun _ => one_ne_zero)).comp (e 0)
    have he : ∀ u, e 0 u = 0 := fun _ => rfl
    convert this using 2 <;> ext <;> simp [he, UFTopUnif.fmA]
  · exact h.comp (e 1)
end UFTopUnif
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R) {Z : Fin 2 → smVarieties} {z : Fin 2 → ℕ → ℝ}
def adjoinEqA (Z : Fin 2 → smVarieties) (v : Fin 3) : S.X := S.K (fun _ : Unit => UFTopUnif.fmA Z v) fun p => top R.n 1 p.2
theorem resGt_2 (hZImpl : R.LocMeasureCond_2 Z z) (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E}
    (hE : R.FilterPrimesPrimes Z E) (v : Fin 3) :
    S.SuccH (fun p => S.A.reduceFil p.2 (S.rep (S.adjoinEqA Z v) p.1)) fun p => isHomogDvdCastRingHom (S.ζ p) (E p) v :=
  (resGt (S.inlCondRep _)).opTgt (S.overEqUnfoldGt (fun _ => hZImpl.existsForms hz v) (hE.fmA v) _)
end IndepH
end APF.Ultralimits
end
end
/- P.M84940 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
theorem dLePow_4 {D δ c l L : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ) (hL : L ≤ c * l)
    (h : D ^ 2 ≤ 12 * δ * √(9 / 2 * (l ^ 2 * L)) + 9 * δ ^ 2) :
    D ≤ √(12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l := by
  have s : √(9 / 2 * (l ^ 2 * L)) ≤ √(9 / 2 * (c / l)) * l ^ 2 := by
    rw [← Real.sqrt_sq (sq_nonneg l), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (sq_nonneg l)]
    refine Real.sqrt_le_sqrt ?_
    calc 9 / 2 * (l ^ 2 * L) ≤ 9 / 2 * (l ^ 2 * (c * l)) := by gcongr
      _ = _ := by field_simp
  calc D ≤ √((12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2) := by
        refine Real.le_sqrt_of_sq_le (h.trans ?_)
        have : 9 * (δ / l) ^ 2 * l ^ 2 = 9 * δ ^ 2 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left s hδ]
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg l), Real.sqrt_sq hl.le]
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R) (q l₁ l₂ : ℕ → ℕ)
def distLeAdd (c : ℝ) : Prop := 0 ≤ c ∧
  ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ Odd (q i) ∧ l₁ i ≠ l₂ i ∧ Real.log (q i) ≤ c * S.lam i
abbrev lamMatrixZMod (v : Fin 3) (i : ℕ) : S.A.M.F := finiteTypeEqSpec S.A (S.lam i) (q i) (l₁ i) (l₂ i) (R.matZMod i) v
variable {S q l₁ l₂} {c : ℝ}
theorem distLeAdd.expE (h : S.distLeAdd q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ),
    ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) ≤ c * R.sumEv i ^ 3 := by
  filter_upwards [h.2, S.logLeLam_2] with i ⟨_, _, _, hq⟩ ⟨_, hl⟩
  have := h.1
  rw [NNReal.coe_natCast]
  calc (S.lam i : ℝ) ^ 2 * Real.log (q i) ≤ S.lam i ^ 2 * (c * S.lam i) := by gcongr
    _ = c * S.lam i ^ 3 := by ring
    _ ≤ _ := by gcongr
theorem distLeAdd.delta (h : S.distLeAdd q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.matZMod i ∧
    2 + 2 * (((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i)) / R.matZMod i ≤ 2 + 2 * c := by
  filter_upwards [h.expE, R.oneLeMatrixZMod] with i hc ⟨r₁, r₂, _⟩
  have := mul_le_mul_of_nonneg_left r₂ h.1
  refine ⟨r₁, add_le_add le_rfl ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast r₁)]
  linarith
theorem distLeAdd.submodCondFilter (h : S.distLeAdd q l₁ l₂ c) (v : Fin 3) : S.SubmodCond_8 1 (S.lamMatrixZMod q l₁ l₂ v) ∧ ∀ᶠ i in (R.U : Filter ℕ),
    ∀ a, SMS.GeneratedBy (stepSubspsOn PathP.FSF S.A.F (filterLab (q i) (l₁ i) (l₂ i))) Unit ((S.lamMatrixZMod q l₁ l₂ v i).step a) := by
  refine (eventually_and.1 ?_ :)
  filter_upwards [h.2, h.expE, S.tendstoGtLam_11.eventually_gt_atTop 0, R.cBound_7 c, R.cBound_7 (2 * S.c₀), R.cBound_7 1] with
    i ⟨q3A, _, hl, _⟩ hc analyticAtA algMap3 hcAux_4 t1
  obtain ⟨f, hD, w⟩ := labBound (ρ := R.matZMod i) (l := S.lam i) S.hA (by exact_mod_cast analyticAtA.ne')
    (dependsOnSubmod_3 (q := q i) (l₁ := l₁ i) (l₂ := l₂ i) v)
  rw [← filterEqLab] at f hD w
  refine ⟨⟨f, by rw [one_mul]; exact supportMonomMatrix _ _, hD.trans ?_⟩, w⟩
  have finrankEqProd : RMA.radius (filterAux_4 S.A.toGsGeo (S.lam i) (q i) (l₁ i) (l₂ i) v) ≤ R.sumEv i ^ 2 := by
    refine (pow_le_pow_iff_left₀ (valNN _) (by positivity) two_ne_zero).1 ?_
    rw [((labSigmaEqLog _ _ (by omega) hl).2 v).1, ← pow_mul]
    exact hc.trans (powBoundAux_25 algMap3 t1 (by norm_num))
  have c0 := S.hA.nonneg
  calc _ ≤ S.c₀ * (R.sumEv i ^ 2 + R.sumEv i ^ 2) := by gcongr; exact one_le_pow₀ t1
    _ = 2 * S.c₀ * R.sumEv i ^ 2 := by ring
    _ ≤ _ := powBoundAux_25 hcAux_4 t1 (by norm_num)
theorem distLeAdd.distEqFilter (h : S.distLeAdd q l₁ l₂ c) : (fun i => dist (massOnePoint S.A (S.lamMatrixZMod q l₁ l₂ · i))
    (labSigma S.A.toGsGeo (S.lam i) (q i) (l₁ i) (l₂ i))) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have lim : Tendsto (fun i => √(12 * (2 + 2 * c) * √(9 / 2 * (c / S.lam i)) + 9 * ((2 + 2 * c) / S.lam i) ^ 2))
      (R.U : Filter ℕ) (𝓝 0) := by
    have h₁ := S.tendstoGtLam_11.const_div_atTop c
    have h₂ := S.tendstoGtLam_11.const_div_atTop (2 + 2 * c)
    simpa using ((((h₁.const_mul (9 / 2)).sqrt.const_mul (12 * (2 + 2 * c))).add ((h₂.pow 2).const_mul 9)).sqrt)
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [h.2, h.delta, S.tendstoGtLam_11.eventually_gt_atTop 0, lim.eventually_le_const hε] with
    i ⟨q3A, odd, hl, hq⟩ ⟨r, hδ⟩ analyticAtA small
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  have bound := distLeLog_5 S.hA q3A odd hl r hδ
  rw [NNReal.coe_natCast] at bound
  have δpos : 0 ≤ 2 + 2 * c := by linarith only [h.1]
  have key := dLePow_4 analyticAtA δpos hq bound
  exact key.trans (mul_le_mul_of_nonneg_right small analyticAtA.le)
theorem distLeAdd.eval8 (h : S.distLeAdd q l₁ l₂ c) {y : Fin 3 → ℕ → S.A.M.F} (hy : ∀ v, S.IntLog (y v)) {I : ℕ → Finset MAI}
    (hI : ∀ i, Disjoint (I i) (filterLab (q i) (l₁ i) (l₂ i)))
    (wyA : ∀ i v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF S.A.F (I i)) Unit ((y v i).step a)) {w : Fin 3 → S.TorH}
    (hw : ∀ v, S.SuccH (fun p => S.A.reduceFil p.2 (y v p.1)) (w v)) :
    S.SuccH (fun p => resAux_9 S.A p.2 fun v => (APF.RMA.box (w v p) (filterAux_4 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)))
      fun p => (APF.RMA.box (resAux_9 S.A p.2 (w · p)) (labSigma (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1))) := by
  have my := fun v => submodCond_7 (hy v)
  have memSupportIffCoeffSum := fun v => (h.submodCondFilter v).1
  have add : ∀ᶠ i in (R.U : Filter ℕ), massOnePoint S.A (fun v => (APF.RMA.box (y v i) (S.lamMatrixZMod q l₁ l₂ v i))) =
      (APF.RMA.box (massOnePoint S.A (y · i)) (massOnePoint S.A (S.lamMatrixZMod q l₁ l₂ · i))) := by
    filter_upwards [eventually_all.2 my, eventually_all.2 memSupportIffCoeffSum, eventually_all.2 fun v => (h.submodCondFilter v).2] with i my memSupportIffCoeffSum wf
    exact dBoxGt (fun v => (my v).2.1) (fun v => (memSupportIffCoeffSum v).2.1) (hI i) (wyA i) wf
  have h₁ := eventually_all.2 fun v => distLeOne_3 (my v).tendstoGtCompletion_2 (memSupportIffCoeffSum v).tendstoGtCompletion_2
  have h₂ := (filterLeOne le_rfl fun v => (my v).box (memSupportIffCoeffSum v)).2
  obtain ⟨ty, h₄⟩ := filterLeOne one_le_two my
  have aevalMemSubmod_2 := (filterLeOne one_le_two memSupportIffCoeffSum).1
  simp only [one_mul] at ty aevalMemSubmod_2
  have h₃ := distLeOne_3 ty aevalMemSubmod_2
  have small : (fun p : ℕ × Nat.Primes => 2 * ∑ v, dist (S.A.reduceFil p.2 (y v p.1)) (w v p) + (6 + 3 * (2 + 2 * c) +
      dist (massOnePoint S.A (S.lamMatrixZMod q l₁ l₂ · p.1)) (labSigma S.A.toGsGeo (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1))))
      =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
    ((IsLittleO.fun_sum fun v _ => hw v).const_mul_left 2).add
      ((S.filterPrimesEq _).add (h.distEqFilter.comp_tendsto R.tendstoFilterPrimes))
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) small
  filter_upwards [h₁, h₂, h₃, h₄, R.tendstoFilterPrimes.eventually (add.and (h.2.and h.delta))] with
    p h₁ h₂ h₃ h₄ ⟨add, ⟨q3A, _, hl, _⟩, r, hδ⟩
  rw [one_mul, Real.norm_of_nonneg dist_nonneg, ← resEqLabSigma]
  simp only [← resEqFilter]
  exact (distBound_139 p.2 add (fun v => (distLeLog_4 (by omega) hl r v).trans hδ) h₁ h₂ h₃ h₄).trans (le_abs_self _)
end IndepH
end APF.Ultralimits
end
end
/- P.M32500 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
theorem binEntropyLeLog {J : ℝ} (hJA : 1 < J) : Real.binEntropy (1 / J) ≤ (Real.log J + 1) / J := by
  have h₀ : 0 < 1 - 1 / J := by rw [sub_pos, div_lt_one (by linarith)]; exact hJA
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 h₀)) h₀.le
  rw [mul_sub, mul_inv_cancel₀ h₀.ne', Real.log_inv] at h₁
  have h₂ : Real.log (1 / J) = -Real.log J := by rw [one_div, Real.log_inv]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog, h₂, add_div]
  linarith [show Real.log J / J = 1 / J * Real.log J by ring]
theorem powLeLog_7 {n k k₁ l e N u L g : ℝ} (hl : 0 < l) (hu : √u ≤ g) (hL : √u * √L ≤ g)
    (h : 2 * (n * k) - 3 / 2 * l * (n * k₁) ≤ √(n * k) * (2 * (e + √(5 * (n * k) - N ^ 2)) + 2 * l * √(Real.log 2)) +
      30 * l * √u * (√(n * k) + l * √L)) :
    (2 * (k / l ^ 2) - 3 / 2 * (k₁ / l)) * n ≤ √(n * (k / l ^ 2)) *
      (2 * √(Real.log 2) + 2 * (e / l + √(5 * (n * (k / l ^ 2)) - (N / l) ^ 2))) +
      30 * (g * √(n * (k / l ^ 2)) + g) := by
  have root : ∀ x, √x = √(x / l ^ 2) * l := fun x => by
    rw [Real.sqrt_div' _ (sq_nonneg l), Real.sqrt_sq hl.le, div_mul_cancel₀ _ hl.ne']
  rw [root (n * k), root (5 * (n * k) - N ^ 2), mul_div_assoc n,
    show (5 * (n * k) - N ^ 2) / l ^ 2 = 5 * (n * (k / l ^ 2)) - (N / l) ^ 2 by ring] at h
  set a := √(n * (k / l ^ 2))
  set b := √(5 * (n * (k / l ^ 2)) - (N / l) ^ 2)
  have err : √u * a + √u * √L ≤ g * a + g := add_le_add (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)) hL
  refine le_of_mul_le_mul_right ?_ (pow_pos hl 2)
  calc (2 * (k / l ^ 2) - 3 / 2 * (k₁ / l)) * n * l ^ 2 = 2 * (n * k) - 3 / 2 * l * (n * k₁) := by field_simp
    _ ≤ _ := h
    _ = (a * (2 * √(Real.log 2) + 2 * (e / l + b)) + 30 * (√u * a + √u * √L)) * l ^ 2 := by field_simp; ring
    _ ≤ _ := by gcongr
theorem UFTopUnif.tendstoGtFilter_3 (R : UFTopUnif) :
    Tendsto (fun i => √(1 / R.sumEv i)) (R.U : Filter ℕ) (𝓝 0) := by
  simpa using ((tendsto_atTop.2 R.cBound_7).const_div_atTop 1).sqrt
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
include S in
theorem binEntropyBound_3 {q : ℕ → ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ c * Real.log (R.J i)) : ∀ᶠ i in (R.U : Filter ℕ),
    √(Real.binEntropy (1 / R.J i) + 3 * (1 / R.J i) * Real.log (q i)) ≤ √(1 / R.sumEv i) ∧
    √(Real.binEntropy (1 / R.J i) + 3 * (1 / R.J i) * Real.log (q i)) * √(Real.log (q i)) ≤ √(1 / R.sumEv i) := by
  filter_upwards [hq, S.logLeLam_2, R.cBound_7 (2 + 3 * c), R.powEq_142, UFTopUnif.tendstoFilter.eventually_gt_atTop 1] with
    i hq ⟨l₁, l₂⟩ algMap3 ⟨e, _⟩ LamAlgebraicNumbersCondition
  set t := R.sumEv i
  have t1 : 1 ≤ t := by linarith
  have comapSubtype : Real.log (R.J i) ≤ t := l₁.trans l₂
  have lq : Real.log (q i) ≤ c * t := hq.trans (by gcongr)
  have u : Real.binEntropy (1 / R.J i) + 3 * (1 / R.J i) * Real.log (q i) ≤ t ^ 2 / t ^ 20 :=
    calc _ ≤ (Real.log (R.J i) + 1) / R.J i + 3 * (1 / R.J i) * Real.log (q i) := by
          gcongr; exact binEntropyLeLog LamAlgebraicNumbersCondition
      _ = (Real.log (R.J i) + 1 + 3 * Real.log (q i)) / t ^ 20 := by rw [← e]; ring
      _ ≤ _ := by gcongr; nlinarith
  have rkEqSm : ∀ a < 20, t ^ a / t ^ 20 ≤ 1 / t := fun a ha => by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ]
    exact pow_le_pow_right₀ t1 ha
  refine ⟨Real.sqrt_le_sqrt (u.trans (rkEqSm 2 (by norm_num))), ?_⟩
  rw [← Real.sqrt_mul' _ (Real.log_natCast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc _ ≤ t ^ 2 / t ^ 20 * t ^ 2 :=
        mul_le_mul u (lq.trans (by nlinarith)) (Real.log_natCast_nonneg _) (by positivity)
    _ = t ^ 4 / t ^ 20 := by ring
    _ ≤ _ := rkEqSm 4 (by norm_num)
theorem SuccH.tendstoGtLam {S : IndepH R} {w w' : S.TorH} (h : S.SuccH w w') {s : ℝ}
    (hs : Tendsto (fun p => RMA.radius (w p) / S.lam p.1) R.filterPrimes (𝓝 s)) :
    Tendsto (fun p => RMA.radius (w' p) / S.lam p.1) R.filterPrimes (𝓝 s) := by
  have sub : (fun p => RMA.radius (w' p) - RMA.radius (w p)) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
    IsBigO.trans_isLittleO (IsBigO.of_bound 1 (.of_forall fun p => by
      simpa [RMA.radius, dist_comm (w p)] using abs_dist_sub_le (w' p) (w p) 0)) h
  simpa [sub_div] using sub.tendsto_div_nhds_zero.add hs
end IndepH
end APF.Ultralimits
end
end
/- P.M27901 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
namespace DivAtTopTendstoConstNhdsTheory
variable {R : UFTopUnif} (S : IndepH R) {f : ℕ → ℝ}
theorem powBoundAux_252 {n : ℕ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ n) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i ^ (n + 1) := by
  obtain ⟨C, hC⟩ := h.bound
  filter_upwards [hC, UFTopUnif.tendstoFilter.eventually_ge_atTop C, TransIsLtOne.oneBound_6 R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ n)] at hi
  rw [pow_succ']
  exact (le_abs_self _).trans (hi.trans (by gcongr))
theorem sqrtBd4 (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have facBd := ((tendsto_rpow_atTop (y := 9 / 10) (by norm_num)).comp (UFTopUnif.tendstoFilter (R := R))).eventually_ge_atTop C
  filter_upwards [hC, facBd, TransIsLtOne.oneBound_6 R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ (1 / 10 : ℝ))] at hi
  refine (le_abs_self _).trans (hi.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq ?_))
  rw [Function.comp, ← Real.rpow_add (by linarith)]
  norm_num
theorem lamLePow_3 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i := by
  filter_upwards [R.hU S.lamLeExp, TransIsLtOne.oneBound_6 R] with i hi hJA
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact (Real.rpow_le_rpow_of_exponent_le hJA (by norm_num)).trans_eq (Real.rpow_one _)
variable {S} in
theorem logEqFilter {y} (h : S.IntLog y) : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 2 := by
  refine h.height.trans (.of_bound' ?_)
  filter_upwards [lamLePow_3 S, TransIsLtOne.oneBound_6 R] with i hi hJA
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), sq (R.J i)]
  gcongr
theorem tendstoGtLam_19 (c : ℝ) : Tendsto (fun i => c / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (TransIsLtOne.tendstoGtLam_2 S))
variable {S} {P : ℕ → ℕ} {ℓ : ℕ → Nat.Primes} {x z : S.X} {y y' : ℕ → S.A.M.F}
theorem tendstoGtLam_9 (hP : (valSr.fin P).SrLam R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.InlH y x.1) {n}
    (hn : S.IntegralEqFilterCond P n) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) (n i (ℓ i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 ((S.surjIffVal (.fin P)).limTop x (S.mvPEqEval P n))) := by
  refine ((S.finAux_3 hP).hTendstoGt x y n hy hn).congr' (hℓ.mono fun i hi => ?_)
  have log : Real.log (ℓ i) ≠ 0 := (Real.log_pos (by exact_mod_cast (ℓ i).2.one_lt)).ne'
  simp only [hi, IndepH.primeFactorsMemSingletonEq, Finset.sum_singleton, mul_div_mul_left _ _ log]
theorem tendstoGtLam_22 (hP : (valSr.fin P).SrLam R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.InlH y x.1)
    (hy' : S.InlH y' z.1) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) ((S.A.pl (ℓ i)).isUnitIffEval (y' i)) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 ((S.surjIffVal (.fin P)).limTop x ((S.surjIffVal (.fin P)).ν z))) := by
  obtain ⟨valLePow, e⟩ := (S.finAux_3 hP).inlCond_2 z y' hy'
  rw [e]
  refine (tendstoGtLam_9 hP hℓ hy valLePow).congr' (hℓ.mono fun i hi => ?_)
  simp only [hi, (ℓ i).2.factorization_self, Nat.cast_one, one_smul]
theorem filterCondGtFin_3 (x z : S.X) : R.FilterH fun P => S.valLePow3.HZCond (.fin P) x z := by
  have hy := S.inlCondRep x
  have hy' := S.inlCondRep z
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨ρ', isIntIff, hLamBd4⟩ := hy'.1.range
  have both : ∀ i, BinFm.IntStep (S.rep x i) (ρ i + ρ' i + 1) ∧ BinFm.IntStep (S.rep z i) (ρ i + ρ' i + 1) :=
    fun i => ⟨(int i).mono (by omega), (isIntIff i).mono (by omega)⟩
  have small := IndepH.scalarColumnImageLeDist (S := S) (y := S.rep x) (y' := S.rep z) (ρ := fun i => ρ i + ρ' i + 1) (by
    filter_upwards [sqrtBd4 ((hρ.add hLamBd4).add (TransIsLtOne.filterEq_5 R 1)), powBoundAux_252 (logEqFilter hy.1),
      powBoundAux_252 (logEqFilter hy'.1)] with i h₁ h₂ h₃
    exact ⟨hy.1.fin i, hy'.1.fin i, (both i).1, (both i).2, by omega, by exact_mod_cast h₁, h₂, h₃⟩)
  refine ((UFTopUnif.primesEq small).depGt UFTopUnif.filterCondGtFin).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ p => ?_
  obtain ⟨n, hn, rfl⟩ := (S.finAux_3 hP).surj p
  have eq := hℓ.mono fun _ => And.left
  have left := ((tendstoGtLam_9 hP eq hy hn).add (tendstoGtLam_9 hP eq hy' hn)).sub (tendstoGtLam_19 S 1)
  rw [sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendstoGtLam_9 (x := (APF.Ultralimits.MetricCone.box x z)) hP eq (hy.box hy').1 hn) ?_
  filter_upwards [hℓ, TransIsLtOne.oneBound_6 R] with i hi hJA
  have col := S.d.scalarBd3 one_pos (hy.1.fin i) (hy'.1.fin i) (suppMonomialIff.2 (both i).1)
    (suppMonomialIff.2 (both i).2) (ℓ i) (n i (ℓ i)) (hn.1 i _)
  have one : 1 / R.J i ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hJA) (by positivity)
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [hi.2.1]) (by positivity)
theorem filterCondGtFin_2 {σ : Type} [Fintype σ] {Z : σ → smVarieties} (hZImpl : LimitGeometry.FamA R Z) :
    R.FilterH fun P => S.valLePow3.RampProfiles (.fin P) (Set.range (S.K Z)) := by
  obtain ⟨T, count, dense⟩ := TopologicalSpace.exists_countable_dense (σ × Fin R.n → ℝ≥0)
  have rangeUnion := UFTopUnif.FilterH.tailGt count fun a _ => UFTopUnif.FilterH.tailGt count fun b _ =>
    filterCondGtFin_3 (S.K Z a) (S.K Z b)
  exact (rangeUnion.depGt UFTopUnif.filterCondGtFin).mono fun P ⟨h, hP⟩ =>
    S.valLePow3.rangeAux_36 hP hZImpl (S.valLePow3.continuousContinuousId hP hZImpl dense h)
end DivAtTopTendstoConstNhdsTheory
end APF.Ultralimits
end
end

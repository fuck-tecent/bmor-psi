import Conjectures.Goldbach.AlreadRationalRadical.EliminationParameterBounds
import Conjectures.Goldbach.AlreadRationalRadical.IteratedPrimeEstimates

/-! 结合素数处的统一消失结论与显式高度界，推出对数根基界和带三层幂塔常数的有理数 abc 不等式。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M70656 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
namespace DepPrimesDep
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0} (a:DepPrimesDep K dep τ)
/-- 用d.D y控制乘N的积 -/
theorem infBd7 (h:K.AddLevel) (hs:DepCardDep K dep τ) (N:ℕ)
    (s t:InrD dep → ℝ≥0) (y:A.M.F) (hN:0 < N) (hst: ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hy:K.LevelH a.frame ((N:ℝ≥0) • G.wt dep s t) y (N*K.logRk3 50) 10 (K.Q^10)) :
    N*(K.logHtRk2 a.infPlace3 (G.wt dep s t)-3*K.logRk3 9*K.levelLam*K.J) ≤
      d.D y := by
  have hSphereMem := a.mvP4 N s t y hN hst hy
  have hLevelFrame:DependsRenaming.NatDeg2 K.level a.frame y (N*K.logRk3 50) (10*K.π)
      ((K.Q:ℝ)^10*K.μ) := by
    simpa using hy.levelA h
  have htop := a.top y _ (hy.1.monoLeRight h le_rfl)
    (mul_nonneg N.cast_nonneg (h.logRkPos 50).le) hLevelFrame
  unfold PrimesStep.log34 at htop
  have hfam := (LevelLevel.level3 (Z' := a.frame) h 1 a.hElimGt (fun α => (a.size α).2)
    (cardBd13 h hs).2.2).2.1
  have hc:K.Q^10+K.Q^10 ≤ K.Q^59 := by
    have := h.powBd56 (show 10 < 59 by norm_num)
    omega
  have sqrtLog_7 := (abs_le.1 (hy.distLevel h hfam hy le_rfl le_rfl hc).2.2.1).2
  have hgd := (depLeLam h hs N s t hst).1
  have hN1:(1:ℝ) ≤ N := by exact_mod_cast hN
  have hJA := h.valPos3
  have hlam := h.oneLeLevelLam
  have hP:0 ≤ (N:ℝ)*K.J*K.levelLam := by positivity
  have intermediateFieldIndepConditionMap:K.Q*K.logRk3 10 = K.logRk3 9 := h.logRk4 9
  have hFrame_63 := h.logRkE (a := 11) (i := 39) (j := 50) rfl
  have hZeroLe3:K.logRk3 50 ≤ K.levelLam := h.logRkBd2 (Nat.zero_le 50) |>.trans_eq
    K.logEqLam2
  have valPosOneNeZero := h.logRkBd (show 9 < 10 by norm_num)
  have hMulBd4 := h.logRkBd (show 9 < 39 by norm_num)
  have hMulBd3 := h.logRkBd (show 9 < 40 by norm_num)
  have hLowerE := h.logRkPos 10
  have hValPos3 := h.logRkPos 40
  have a1:K.logRk3 10*K.J*radius y.negShift ≤
      9/10*K.logRk3 9*(N*K.J*K.levelLam) +
        K.logRk3 10*(N*K.J*K.levelLam) :=
    calc K.logRk3 10*K.J*radius y.negShift
        ≤ K.logRk3 10*K.J*(N*(9/10*K.Q*K.levelLam)+N*K.levelLam) := by
          gcongr
          linarith [mul_le_mul_of_nonneg_left hZeroLe3 (N.cast_nonneg (α := ℝ))]
      _ = 9/10*(K.Q*K.logRk3 10)*(N*K.J*K.levelLam) +
          K.logRk3 10*(N*K.J*K.levelLam) := by ring
      _ = _ := by rw [intermediateFieldIndepConditionMap]
  have a2:(K.Q:ℝ)^11*K.levelLam*K.J*(N*K.logRk3 50) =
      K.logRk3 39*(N*K.J*K.levelLam) := by
    rw [← hFrame_63]; ring
  have a3:K.logRk3 40*K.J ≤ K.logRk3 40*(N*K.J*K.levelLam) :=
    mul_le_mul_of_nonneg_left (by nlinarith [one_le_mul_of_one_le_of_one_le hN1 hlam]) hValPos3.le
  nlinarith [mul_le_mul_of_nonneg_right valPosOneNeZero hP, mul_le_mul_of_nonneg_right hMulBd4 hP,
    mul_le_mul_of_nonneg_right hMulBd3 hP, mul_nonneg (h.logRkPos 9).le hP]
set_option maxRecDepth 4096 in
/-- 选取l控制b -/
theorem bLeRk (h:K.AddLevel) (_hs:DepCardDep K dep τ)
    (w:mat2 dep × Fin n → ℝ≥0) (x:A.M.F) (b:ℝ)
    (hx:K.LevelH a.frame w x (K.logRk3 60) 100 1) (hn:radius x.negShift ≤ K.Q*K.levelLam)
    (hD:PrimesStep.log34 d a.q a.Λ x ≤ 2*K.logRk3 9*K.levelLam*K.J) :
    ∃ l:ℤ, b ≤ l ∧ l ≤ b+2*K.logRk3 4 ∧
      -(K.logRk3 4*K.J) ≤ PrimesStep.degLog d a.q a.Λ (x.step l) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, primesH5, hComp⟩ :=
    DependsRenaming.lawMass smMes maxCard SADifferentiable.leRflPrimes
  obtain ⟨hLe, hL2, hAbsPos, hLinCombination3⟩ := h.logRkBd3
  set L:ℕ := ⌈K.logRk3 4⌉₊
  obtain ⟨hfin, hlab, hDx⟩ := hx.1
  obtain ⟨hrf, hrlAux, hRange4, hrn, -, c, hc1, hc2Aux, hCutEqMin⟩ :=
    PrimesStep.sumBd.stepDeg A d a.q a.Λ x (1*K.ρ) L ⌊b⌋ a.intE hfin hlab hAbsPos
  set r := AMAlg.sumSm2 ((⌊b⌋ : ℤ):ℝ) (L:ℝ≥0) x
  have hr:K.SuppMonomial6 2 r :=
    ⟨hrf, hrlAux.mono (by omega), by push_cast at hDx ⊢; linarith [h.valPos12]⟩
  have hLevelFrame:DependsRenaming.NatDeg2 K.level a.frame r (K.logRk3 60) (10*K.π)
      ((K.Q:ℝ)^10*K.μ) := by
    refine primesH5 K.level a.frame r _ _ _ _ _ _ (hComp K.level a.frame x _ _ _ _
      (AMAlg.maxMin8 _ _) (AMAlg.lipschitzMaxMin _ _) (hx.levelA h)) le_rfl ?_ ?_
    · push_cast; linarith [h.arithmeticOrder.1]
    · push_cast; nlinarith [h.valNonneg10, h.powBd51 10]
  have htop := a.top r _ (hr.monoLeRight h
    (le_trans (by norm_num) (h.hLe_4.trans (Nat.le_self_pow (by norm_num) _))))
    (h.logRkPos 60).le hLevelFrame
  have hJA := h.valPos3
  have hlam := h.oneLeLevelLam
  have hP:0 ≤ K.levelLam*K.J := by positivity
  have intermediateFieldIndepConditionMap:K.Q*K.logRk3 10 = K.logRk3 9 := h.logRk4 9
  have hPowEqPow3 := h.logRkE (a := 11) (i := 49) (j := 60) rfl
  have e8:K.logRk3 4*K.logRk3 4 = K.logRk3 8*K.levelLam :=
    K.logRkId3 4 4
  have t1:K.logRk3 10*K.J*radius r.negShift ≤ K.logRk3 9*(K.levelLam*K.J) :=
    calc K.logRk3 10*K.J*radius r.negShift ≤ K.logRk3 10*K.J*(K.Q*K.levelLam) := by
          gcongr
          · exact mul_nonneg (h.logRkPos 10).le hJA.le
          · exact hrn.trans hn
      _ = K.logRk3 9*(K.levelLam*K.J) := by rw [← intermediateFieldIndepConditionMap]; ring
  have t2:(K.Q:ℝ)^11*K.levelLam*K.J*K.logRk3 60 =
      K.logRk3 49*(K.levelLam*K.J) := by
    rw [← hPowEqPow3]; ring
  have t3A:K.logRk3 40*K.J ≤ K.logRk3 40*(K.levelLam*K.J) := by
    nlinarith [mul_le_mul_of_nonneg_left hlam (mul_nonneg (h.logRkPos 40).le hJA.le)]
  have univPiFinset := mul_le_mul_of_nonneg_right (h.logRkBd (show 9 < 49 by norm_num)) hP
  have ltOfLeOfNeSubAddCancel := mul_le_mul_of_nonneg_right (h.logRkBd (show 9 < 40 by norm_num)) hP
  have powBd10 := mul_le_mul_of_nonneg_right (h.logRkBd (show 8 < 9 by norm_num)) hP
  refine ⟨c, ?_, ?_, ?_⟩
  · have:(⌊b⌋ : ℝ)+1 ≤ c := by exact_mod_cast hc1
    linarith [Int.lt_floor_add_one b]
  · have:(c:ℝ) ≤ ⌊b⌋ + L := by exact_mod_cast hc2Aux
    linarith [Int.floor_le b]
  · by_contra hlt
    push Not at hlt
    have hL0Aux:(0:ℝ) < L := by exact_mod_cast hAbsPos
    have h1:(L:ℝ)*PrimesStep.degLog d a.q a.Λ (x.step c) ≤ -(K.logRk3 8*(K.levelLam
        * K.J)) :=
      calc (L:ℝ)*PrimesStep.degLog d a.q a.Λ (x.step c) ≤ L * -(K.logRk3 4*K.J) :=
          by gcongr
        _ ≤ K.logRk3 4 * -(K.logRk3 4*K.J) :=
          mul_le_mul_of_nonpos_right hLe (by nlinarith [h.logRkPos 4])
        _ = -(K.logRk3 4*K.logRk3 4*K.J) := by ring
        _ = _ := by rw [e8]; ring
    unfold PrimesStep.log34 at htop hD hCutEqMin
    linarith [mul_pos (h.logRkPos 9) (mul_pos h.levelLamPos hJA)]
set_option maxRecDepth 4096 in
/-- 选取y满足A.IsFinGenerated -/
private theorem idealBd2 (h:K.BaseMap) (hs:DepCardDep K dep τ) (s t:InrD dep → ℝ≥0) :
    ∃ y:A.M.F, A.IsFinGenerated y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.SuppMonomial5 y ∧
      K.LevelH a.frame (G.wt dep s t) y (K.logRk3 60) 100 1 ∧
      d.D y ≤ K.logHtRk2 a.infPlace3 (G.wt dep s t)+K.logRk3 60*K.levelLam*K.J ∧
      radius y.negShift ≤ K.Q*K.levelLam ∧
      PrimesStep.log34 d a.q a.Λ y ≤ 2*K.logRk3 9*K.levelLam*K.J) := by
  have hK := h.level4
  by_cases hst: ∀ β, s β ≤ 1 ∧ t β ≤ 1
  swap
  · exact ⟨0, (LevelLevel.evalIffZeroMul hK).1, fun h' => absurd h' hst⟩
  have hw := depLeLam hK hs 1 s t hst
  have hENNRealGt: ∑ x, (G.wt (n := n) dep s t x:ℝ) ≤ (K.Q:ℝ)^28 := by
    have := hK.powBd37 (show 1 < 28 by norm_num)
    rw [pow_one] at this
    linarith [hw.2, hK.starPos]
  have hcard := (cardBd13 hK hs).2.2
  obtain ⟨y, hFilterGt, hy, hD⟩ := h.level7 a.frame a.infPlace3 (G.wt dep s t)
    (fun α => ⟨(a.size α).1, smMes.2.1 a.frame a.infPlace3 0 a.hElimGt α⟩) hcard hENNRealGt
  have hfam := (LevelLevel.level3 (Z' := a.frame) hK 1 a.hElimGt (fun α => (a.size α).2)
    hcard).2.1
  have hc:1+1 ≤ K.Q^59 := by
    have := hK.powBd56 (show 0 < 59 by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have sqrtLog_7 := (abs_le.1 (hy.distLevel hK hfam hy (by norm_num) (by norm_num) hc).2.2.1).2
  have hgd:SADifferentiable.extIffA K.level (G.wt dep s t) 0 ≤ 9/10*K.Q*K.levelLam :=
      by simpa using hw.1
  have hy':K.LevelH a.frame (((1:ℕ):ℝ≥0) • G.wt dep s t) y ((1:ℕ)*K.logRk3 50) 10
      (K.Q^10) := by
    simpa using hy.mono hK (hK.logRkBd2 (show 50 ≤ 60 by norm_num)) (by norm_num)
      (hK.oneLePow3 10)
  have hSphereMem := a.mvP4 1 s t y one_pos hst hy'
  simp only [Nat.cast_one, one_mul] at hSphereMem
  have hZeroLe:K.logRk3 60 ≤ K.levelLam :=
    (hK.logRkBd2 (Nat.zero_le 60)).trans_eq K.logEqLam2
  have hLogRkEqBy5:K.logRk3 60*K.levelLam*K.J ≤ K.logRk3 9*K.levelLam*K.J := by
    gcongr
    · exact hK.valPos3.le
    · exact hK.levelLamPos.le
    · exact hK.logRkBd2 (by norm_num)
  refine ⟨y, hy.1.1, fun _ => ⟨hFilterGt, hy, hD, ?_, ?_⟩⟩
  · nlinarith [hK.starPosBdLe, hK.levelLamPos]
  · unfold PrimesStep.log34
    linarith
/-- 反证证a.IterateClass非空 -/
theorem idealLevel (h:K.BaseMap) (hs:DepCardDep K dep τ):Nonempty a.IterateClass := by
  choose x hxf hxr using a.idealBd2 h hs
  have hl: ∀ s t (b:ℝ), ∃ l:ℤ, b*K.level5 ≤ l ∧
      l ≤ b*K.level5+2*K.logRk3 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.logRk3 4*K.J) ≤ PrimesStep.degLog d a.q a.Λ ((x s
          t).step l)) := by
    intro s t b
    by_cases hst: ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hy, -, hn, hD⟩ := hxr s t hst
      obtain ⟨l, hl⟩ := a.bLeRk h.level4 hs _ _ (b*K.level5) hy hn hD
      exact ⟨l, hl.1, hl.2.1, fun _ => hl.2.2⟩
    · refine ⟨⌈b*K.level5⌉, Int.le_ceil _, ?_, fun h' => absurd h' hst⟩
      linarith [Int.ceil_lt_add_one (b*K.level5),
        h.level4.oneLeLogRk (show 4 ≤ 60 by norm_num)]
  choose level level21 level22 depH7 using hl
  exact ⟨⟨x, level, hxf, hxr, fun s t b => ⟨level21 s t b, level22 s t b⟩, depH7⟩⟩
end DepPrimesDep
end ExpBd.PrLevels
end
end

/- P.M98575 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
/-- 分情形得S≤(c•x).step 0 -/
private theorem sLeStep4 {L:Type*} [CRL L] (c:ℝ≥0) (x:L2F L) {S:L}
    (h:S ≤ x.step 0):S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [RMA.valEqZero3, L2F.stepEqBot]
  · rwa [L2F.stepBd hc, zero_div]
/-- 化简得S≤(APF.RMA.box x y).step 0 -/
private theorem sLeStep3 {L:Type*} [CRL L] (x y:L2F L) {S:L}
    (hx:S ≤ x.step 0) (hy:S ≤ y.step 0):S ≤ (APF.RMA.box x y).step 0 := by
  simpa using (le_inf hx hy).trans (L2F.stepBd6 x y 0 0)
/-- 用外延性证有限和不超过一 -/
private theorem sumLeOne2 (n c:ℕ) :
    ∑ j:Fin n, (if (j:ℕ) = c then (1:ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h:(Finset.univ.filter fun j:Fin n => (j:ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type}
/-- 把联合wt分解为两项和 -/
private theorem depInsert [DecidableEq ι] {dep:ι → ℕ} (r:InrD dep → ℝ≥0) (c:InrD dep)
    (s:Finset (InrD dep)) (hc:c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext ⟨⟨β, optionLeft2⟩, j⟩
  by_cases hβ:β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp
/-- 选取y控制S -/
private theorem sLeStep8 [DecidableEq ι] {K:LevelLevel d n}
    {dep:ι → ℕ} [Fintype (InrD dep)] (h:K.AddLevel) (Z:mat2 dep → sm63) (x:InrD dep →
        A.M.F)
    (r:InrD dep → ℕ) (N:ℕ) {e:ℝ} (he:0 ≤ e)
    (hx: ∀ b, K.LevelH Z (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1)
    (hr: ∀ b, r b ≤ N) (s:Finset (InrD dep)) (hc:s.card*(N+2) ≤ K.Q^60) :
    ∃ y:A.M.F, K.LevelH Z (G.wt dep 0 fun b => if b ∈ s then (r b:ℝ≥0) else 0) y
        (s.card*(N*e+1)) 100 (s.card*(N+2)) ∧
      ∀ S:A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => by simp [L2F.stepEqBot]⟩
    have hw:(G.wt (n := n) dep 0 fun _ => (0:ℝ≥0)) = 0 := by
      funext q
      simp [G.wt]
    simpa [hw] using LevelLevel.levelH h Z 100
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁:K.LevelH Z ((r c:ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c:ℝ≥0) • x c)
        (N*e) 100 (N+1) :=
      ((hx c).valLeSz h (r c)).mono h (by gcongr; exact_mod_cast hr c) le_rfl (by simpa using hr c)
    have hle:N+1+s.card*(N+2) ≤ K.Q^60 := by nlinarith
    refine ⟨(APF.RMA.box ((r c:ℝ≥0) • x c) y), ?_, fun S hS' => ?_⟩
    · rw [depInsert (fun b => (r b:ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine (h₁.succBoxMem h hy hle).mono h (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact sLeStep3 _ _ (sLeStep4 _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))
/-- 分类证绝对值和不超过一 -/
private theorem depLeOne {dep:ι → ℕ} (N:ℕ) (t:InrD dep → ℝ≥0)
    (α:mat2 dep) :
    ∑ j:Fin n, |((((N:ℝ≥0) • G.wt dep 0 t) (α, j):ℝ≥0):ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N:ℝ)*t b⌋₊ : ℕ):ℝ≥0)) (α, j):ℝ)| ≤ 1 := by
  refine (Finset.sum_le_sum fun j _ => ?_).trans (sumLeOne2 n (G.InrD.matDep α.1))
  obtain ⟨β, optionLeft2⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs
  · have h₁ := Nat.floor_le (by positivity:(0:ℝ) ≤ N*t β)
    have h₂ := Nat.lt_floor_add_one ((N:ℝ)*t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  all_goals simp
namespace DepPrimesDep.IterateClass
variable [Fintype ι] [DecidableEq ι] {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0}
  {a:DepPrimesDep K dep τ} (V:a.IterateClass)
set_option maxRecDepth 4096 in
/-- 选取x控制距离 -/
theorem sLeStep6 (h:K.AddLevel) (hs:DepCardDep K dep τ) (t:InrD dep → ℝ≥0)
    (ht: ∀ β, t β ≤ 1) :
    ∃ x':A.M.F, dist (V.rep 0 t) x' ≤ K.logRk3 10 ∧
      ∀ S:A.M.Sub Unit, (∀ β, S ≤ V.sub29 ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0 := by
  have hQ := h.hLe_4
  have hMatBd9:Fintype.card (mat2 dep) ≤ K.Q^15 := (cardBd13 h hs).2.2
  have hCardEqBy_41:Fintype.card (InrD dep) ≤ K.Q^15 := by
    rw [Fintype.card_prod, Fintype.card_bool] at hMatBd9
    omega
  set N:ℕ := K.Q^20 with hN
  have hN1:1 ≤ N := h.oneLePow3 20
  have hNpos:(0:ℝ) < N := by exact_mod_cast hN1
  have hc:(Fintype.card (InrD dep)+1)*(N+2) ≤ K.Q^59 := by
    have exp148 := h.powBd56 (i := 15) (j := 16) (by norm_num)
    have h21 := h.powBd56 (i := 20) (j := 21) (by norm_num)
    have dep131 := h.oneLePow3 15
    calc _ ≤ K.Q^16*K.Q^21 := Nat.mul_le_mul (by omega) (by omega)
      _ = K.Q^37 := by rw [← pow_add]
      _ ≤ K.Q^59 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqLeTrans_18:(Finset.univ:Finset (InrD dep)).card*(N+2) ≤ K.Q^60 := by
    have := Nat.pow_le_pow_right (n := K.Q) (by omega) (show 59 ≤ 60 by norm_num)
    rw [Finset.card_univ]
    nlinarith
  let r:InrD dep → ℕ := fun b => ⌊(N:ℝ)*t b⌋₊
  have hr: ∀ b, r b ≤ N := fun b =>
    Nat.floor_le_of_le (mul_le_of_le_one_right hNpos.le (by exact_mod_cast ht b))
  have hx: ∀ b, K.LevelH a.frame (G.wt dep 0 (Pi.single b 1)) (V.rep 0 (Pi.single b 1))
      (K.logRk3 60) 100 1 := fun b =>
    (V.rep_spec 0 _ fun β => ⟨by simp, by rw [Pi.single_apply]; split_ifs <;> simp⟩).2.1
  obtain ⟨y, hy, hstepA⟩ := sLeStep8 h a.frame
    (fun b => V.rep 0 (Pi.single b 1)) r N (h.logRkPos 60).le hx hr Finset.univ hPowEqLeTrans_18
  simp only [Finset.mem_univ, ite_true, Finset.card_univ] at hy
  refine ⟨(N:ℝ≥0)⁻¹ • y, ?_, fun S hS => sLeStep4 _ _ (hstepA S fun b _ => ?_)⟩
  ·
    have isInt183 := (V.rep_spec 0 t fun β => ⟨by simp, ht β⟩).2.1.valLeSz h N
    have evalEqZero_3 :=
      (LevelLevel.level3 (Z' := a.frame) h 1 a.hElimGt (fun α => (a.size α).2) hMatBd9).2.1
    have hd := (abs_sub_le_iff.1 (isInt183.distLevel h evalEqZero_3 hy (by norm_num) (by norm_num)
      (by nlinarith)).1).1
    set u := K.logRk3 10
    have hlam:K.levelLam = (K.Q:ℝ)^10*u := by
      rw [h.logRkE (a := 10) (i := 0) rfl, LevelLevel.logEqLam2]
    have hsum: ∑ α:mat2 dep, (∑ j:Fin n, |((((N:ℝ≥0) • G.wt dep 0 t) (α, j):ℝ≥0):ℝ) -
        (G.wt dep 0 (fun b => (r b:ℝ≥0)) (α, j):ℝ)|)^2 ≤ (K.Q:ℝ)^15 := by
      refine (Finset.sum_le_sum fun α _ => pow_le_one₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (depLeOne N t α)).trans ?_
      simpa using (show (Fintype.card (mat2 dep):ℝ) ≤ (K.Q:ℝ)^15 by exact_mod_cast hMatBd9)
    have hgd:SADifferentiable.extIffA K.level ((N:ℝ≥0) • G.wt dep 0 t) (G.wt dep 0
        fun b => (r b:ℝ≥0)) ≤
        (K.Q:ℝ)^18*u := by
      refine (abs_le_of_sq_le_sq' ((SADifferentiable.leRflPrimes.2.2.2.2.2.2.1 K.level _
          _).trans ?_)
        (mul_pos (h.powBd3 18) (h.logRkPos 10)).le).2
      refine (mul_le_mul h.levelLeLam hsum (by positivity) (by positivity)).trans ?_
      rw [hlam]
      nlinarith [h.powBd3 36, sq_nonneg u]
    have hOrderBd:(N:ℝ)*K.logRk3 60 = K.logRk3 40 := by
      rw [hN, Nat.cast_pow]
      exact h.logRkE rfl
    have memComplSingletonIff_5:(K.Q:ℝ)^15*K.logRk3 40 = K.logRk3 25 := h.logRkE rfl
    have hcard:(Fintype.card (InrD dep):ℝ) ≤ (K.Q:ℝ)^15 := by exact_mod_cast hCardEqBy_41
    have hLogRk:K.logRk3 40 ≤ u := h.logRkBd2 (by norm_num)
    have hLogRk5:K.logRk3 25 ≤ u := h.logRkBd2 (by norm_num)
    have hu1:1 ≤ u := h.oneLeLogRk (by norm_num)
    have memComplSingletonIff_4 := mul_le_mul_of_nonneg_right
      (h.powBd37 (i := 18) (j := 20) (by norm_num)) (by linarith:0 ≤ u)
    have dep131 := mul_le_mul_of_nonneg_right
      (h.powBd37 (i := 15) (j := 20) (by norm_num)) (by linarith:0 ≤ u)
    have hPowEqBy_17:(K.Q:ℝ)^15 ≤ (K.Q:ℝ)^15*u :=
      le_mul_of_one_le_right (h.powBd3 15).le hu1
    have hPowEqOneLePow_46:u ≤ (K.Q:ℝ)^15*u := le_mul_of_one_le_left (by linarith) (h.powBd51 15)
    have hcardA := mul_le_mul_of_nonneg_right hcard
      (by linarith [h.logRkPos 40]:(0:ℝ) ≤ K.logRk3 40+1)
    have idealAbsNorm_17:(N:ℝ) = (K.Q:ℝ)^20 := by rw [hN, Nat.cast_pow]
    have hdist:dist ((N:ℝ≥0) • V.rep 0 t) y ≤ (K.Q:ℝ)^20*u := by
      rw [hOrderBd] at hd
      linarith
    have hx0:V.rep 0 t = (N:ℝ≥0)⁻¹ • ((N:ℝ≥0) • V.rep 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [hx0, RMA.distE, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hNpos, idealAbsNorm_17]
    exact hdist
  ·
    have hvalAux:V.sub29 ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.rep 0 (Pi.single b 1)).step (V.level 0 (Pi.single b 1) 0) := by
      change (A.act.hom (a.move 0)).app Unit _ = _
      rw [a.evalIff2]
      exact A.act.one Unit _
    have hl:(0:ℝ) ≤ V.level 0 (Pi.single b 1) 0 := by
      simpa using (V.hLevelBd 0 (Pi.single b 1) 0).1
    exact (hvalAux ▸ hS b).trans ((V.rep 0 (Pi.single b 1)).anti hl)
end DepPrimesDep.IterateClass
end ExpBd.PrLevels
end
end

/- P.M79862 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0}
/-- 改写得√(2*c)≤m*(2*a+b) -/
private theorem mulLePow29 {a b m c:ℝ} (ha:0 ≤ a) (hb:0 ≤ b) (hm:1 ≤ m)
    (hc:2*c ≤ 2*m*a^2+m^2*b^2): √(2*c) ≤ m*(2*a+b) := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg m),
    mul_nonneg (sq_nonneg a) (sub_nonneg.2 hm)]
namespace Val4
variable {R:DepDep K dep τ} {q:Nat.Primes} {m:ℕ}
/-- 构造LevelDepH所需见证 -/
theorem fld15 (h:K.AddLevel) (hs:DepCardDep K dep τ) (hg:Val4 R q m)
    (ω:ι → ℝ≥0) (hω: ∀ l, ω l = τ l ∨ ω l = 0) (hc:R.ScalarLevel q ω) :
    LevelDepH K q (R.iffLinIndepSubm q m) R.fldE ω (R.dep68 q m ω) := by
  intro x hx
  have evalEqZero_3 := (LevelLevel.level3 h (Z' := R.fldE) 1 R.depFilter (fun α => (depBd10 h _).2)
    (cardBd13 h hs).2.2).2.1
  have hOneDistinct_2: ∀ β:InrD dep, (0:ℝ≥0) ≤ 1 ∧ ω (G.InrD.submatId β) ≤ 1 := fun β =>
    ⟨zero_le_one, by rcases hω (G.InrD.submatId β) with e | e <;> simp [e, hs.hOneBd13]⟩
  have hPowEqBy_395:1+(K.Q^13+1)*K.Q^10 ≤ K.Q^59 := by
    have := h.powBd56 (show 23 < 59 by norm_num)
    have := h.oneLePow3 10
    have:K.Q^10 ≤ K.Q^23 := Nat.pow_le_pow_right (by linarith [h.hLe_4]) (by norm_num)
    have:(K.Q^13+1)*K.Q^10 = K.Q^23+K.Q^10 := by ring
    linarith
  have valPosOneNeZero:K.Q^10+K.Q^10 ≤ K.Q^59 := by
    have := h.powBd56 (show 10 < 59 by norm_num)
    omega
  have hSingle5 := ((R.depMatrix ω).distLevel h evalEqZero_3 (hx.valLeSz h (K.Q^13)) (by norm_num) le_rfl hPowEqBy_395).1
  have hxx := (hx.distLevel h evalEqZero_3 hx le_rfl le_rfl valPosOneNeZero).2.2.1
  have hCutEqMin := levelLeLam3 h hs ω hω
  have hwt := (depLeLam h hs 1 0 _ hOneDistinct_2).1
  simp only [Nat.cast_one, one_smul, one_mul] at hwt
  have hJA := h.valPos3
  have hlam := h.oneLeLevelLam
  have hL := h.valPos36
  have hQl {i:ℕ} (hi:0 < i):100*K.levelLam ≤ (K.Q:ℝ)^i*K.levelLam := by
    have := h.powBd37 hi
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have erA (i:ℕ):K.logRk3 i ≤ K.levelLam :=
    (h.logRkBd2 (Nat.zero_le i)).trans_eq K.logEqLam2
  have hZeroLe4:((K.Q^13:ℕ):ℝ)*K.logRk3 50 = K.logRk3 37 := by
    rw [Nat.cast_pow]; exact h.logRkE rfl
  have e11:K.level2*((K.Q:ℝ)^2*K.levelLam) = K.logRk3 11*K.J := by
    simp only [LevelLevel.level2, LevelLevel.logEqLam]; field_simp
  have subNeZero:100*K.logRk3 11 ≤ K.logRk3 10 := h.logRkBd (by norm_num)
  have hValPos := h.logRkPos 11
  have ha:radius x.negShift ≤ K.Q*K.levelLam := by
    linarith [(abs_le.1 hxx).2, erA 50, pow_one (K.Q:ℝ) ▸ hQl one_pos]
  have hδ:dist (R.Θ ω).negShift (((K.Q^13:ℕ):ℝ≥0) • x.negShift) ≤ (K.Q:ℝ)^2*K.levelLam := by
    rw [← L2F.eqNeSimpEq]
    refine (L2F.distBd2 (show APF.totalRank (A.M.Sub Unit) = 1 from A.mass) _ _).trans ?_
    linarith [(abs_le.1 hSingle5).2, erA 60, erA 37, hQl two_pos]
  have ht:radius (R.Θ ω).negShift ≤ (K.Q:ℝ)^13*radius x.negShift+(K.Q:ℝ)^2*K.levelLam := by
    have h₁:radius (R.Θ ω).negShift ≤ dist (R.Θ ω).negShift (((K.Q^13:ℕ):ℝ≥0) • x.negShift) +
        radius (((K.Q^13:ℕ):ℝ≥0) • x.negShift) := dist_triangle _ _ _
    rw [RMA.val3, NNReal.coe_natCast] at h₁
    push_cast at h₁ hδ
    linarith
  have diffExp:0 < Real.log (q:ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1:(1:ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0:0 ≤ (m:ℝ)*Real.log (q:ℕ) := by positivity
  have hIntgE:(m:ℝ)*Real.log (q:ℕ) ≤ K.level2 :=
    hg.hi.trans (sub_le_self _ h.powLeLog.1)
  have fldRange3:(K.Q:ℝ)^13*K.level2 = K.J := h.pow81
  have hLam_3:K.logRk3 11*K.J ≤ K.logRk3 10*K.J :=
    mul_le_mul_of_nonneg_right (by linarith) hJA.le
  constructor
  ·
    have hd:dist (R.dep68 q m ω) (R.iffLinIndepSubm q m) ≤ m*radius (R.Θ ω).negShift := by
      unfold DepDep.dep68 DepDep.iffLinIndepSubm
      rw [RMA.boxE]
      refine ((A.pl q).intgIdL _ _).1.trans_eq ?_
      rw [← NegRev.addNegRevEq2, dist_comm, RMA.dist4, L2F.eqNeSimpEq, RMA.val3,
        NNReal.coe_natCast]
    calc Real.log (q:ℕ)*dist (R.dep68 q m ω) (R.iffLinIndepSubm q m)
        ≤ m*Real.log (q:ℕ)*radius (R.Θ ω).negShift := by
          rw [mul_comm (m:ℝ), mul_assoc]; exact mul_le_mul_of_nonneg_left hd diffExp.le
      _ ≤ K.level2*((K.Q:ℝ)^13*radius x.negShift+(K.Q:ℝ)^2*K.levelLam) :=
          mul_le_mul hIntgE ht (valNN _) hL.le
      _ = K.J*radius x.negShift+K.logRk3 11*K.J := by rw [mul_add, e11, ← fldRange3]; ring
      _ ≤ K.J*(radius x.negShift+K.logRk3 10) := by linarith
  ·
    intro v
    have hvAux := valNN v.negShift
    unfold DepDep.dep68 DepDep.iffLinIndepSubm
    rw [RMA.boxE]
    have g1 := PrimesStep.sumBd.mvPEqLam A q ((m:ℝ≥0) • R.y₀) ((m:ℝ≥0) • R.Θ ω) v
    rw [L2F.eqNeSimpEq, RMA.matE2, NNReal.coe_natCast] at g1
    have g2 := PrimesStep.sumBd.matMonomial A d q R.y₀ (R.Θ ω) (1*K.ρ) (K.Q^24) (m:ℝ≥0)
        R.inlDep.1.1
      (R.depMatrix ω).1.1 R.inlDep.1.2.1 (R.depMatrix ω).1.2.1 (h.oneLePow3 24)
    push_cast at g2
    have hcol:A.scalarIm q (((K.Q^24:ℕ):ℝ≥0) • R.y₀) (R.Θ ω) ≤ (1/(K.Q:ℝ)^30)^2 := by
      refine hc.trans (h.trace.2.trans_eq ?_)
      rw [div_pow, one_pow, ← pow_mul]
    push_cast at hcol
    have hcd:2*PrimesStep.matMonomial q ((m:ℝ≥0) • R.Θ ω) ((m:ℝ≥0) • R.y₀) ≤
        2*m*(1/(K.Q:ℝ)^30)^2+m^2*(radius (R.Θ ω).negShift/(K.Q:ℝ)^12)^2 := by
      have := mul_le_mul_of_nonneg_left (add_le_add_right hcol
        ((m:ℝ)*radius (R.Θ ω).negShift^2/(2*(K.Q:ℝ)^24))) (Nat.cast_nonneg (α := ℝ) m)
      have e:2*((m:ℝ)*((1/(K.Q:ℝ)^30)^2 +
          m*radius (R.Θ ω).negShift^2/(2*(K.Q:ℝ)^24))) =
          2*m*(1/(K.Q:ℝ)^30)^2+m^2*(radius (R.Θ ω).negShift/(K.Q:ℝ)^12)^2 := by
        field_simp
      linarith
    have hFrame4 := valNN (R.Θ ω).negShift
    have hsq := mulLePow29 (by positivity) (by positivity) hm1 hcd
    have hb:2*(1/(K.Q:ℝ)^30)+radius (R.Θ ω).negShift/(K.Q:ℝ)^12 ≤
        3*((K.Q:ℝ)^2*K.levelLam) := by
      have hPowBd74:1/(K.Q:ℝ)^30 ≤ 1 := (div_le_one (h.powBd3 30)).2 (h.powBd51 30)
      have h12:radius (R.Θ ω).negShift/(K.Q:ℝ)^12 ≤ 2*((K.Q:ℝ)^2*K.levelLam) := by
        rw [div_le_iff₀ (h.powBd3 12)]
        have := mul_le_mul_of_nonneg_left ha (h.powBd3 13).le
        have := mul_le_mul_of_nonneg_right (h.powBd81 (show 2 ≤ 14 by norm_num))
          (show 0 ≤ K.levelLam by linarith)
        linarith
      linarith [hQl two_pos]
    have hPow9 :
        Real.log (q:ℕ)*(radius v.negShift * √(2*PrimesStep.matMonomial q ((m:ℝ≥0) • R.Θ ω) ((m:ℝ≥0)
            • R.y₀))) ≤
          3*(radius v.negShift*(K.logRk3 11*K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg diffExp.le hvAux)
      have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul hIntgE hb (by positivity) hL.le) hvAux
      rw [← e11]
      linarith
    have hip := RMA.matLeDist v.negShift (((K.Q^13:ℕ):ℝ≥0) • x.negShift) (R.Θ ω).negShift
    rw [RMA.matE2, NNReal.coe_natCast, dist_comm] at hip
    have hMulLeNonnegLeft49 := mul_le_mul_of_nonneg_left hip hu0
    have hdist := (mul_le_mul hIntgE (mul_le_mul_of_nonneg_left hδ hvAux) (mul_nonneg hvAux dist_nonneg)
      hL.le).trans_eq (show _ = radius v.negShift*(K.logRk3 11*K.J) by rw [← e11]; ring)
    have hN: |(m:ℝ)*Real.log (q:ℕ)*(K.Q:ℝ)^13-K.J| ≤ K.J/(K.Q:ℝ)^47 := by
      have e:(K.Q:ℝ)^13*(K.J/(K.Q:ℝ)^60) = K.J/(K.Q:ℝ)^47 :=
        h.pow64 _ rfl
      have h₁ := mul_le_mul_of_nonneg_left hg.lo (h.powBd3 13).le
      have h₂ := mul_le_mul_of_nonneg_left hIntgE (h.powBd3 13).le
      rw [mul_sub] at h₁
      rw [abs_le]; constructor <;> linarith
    have hε:K.J/(K.Q:ℝ)^47*(K.Q*K.levelLam) ≤ K.logRk3 11*K.J := by
      calc _ = K.logRk3 46*K.J := by rw [LevelLevel.logEqLam]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (h.logRkBd2 (by norm_num)) hJA.le
    have hMat19: -(radius v.negShift*(K.logRk3 11*K.J)) ≤
        ((m:ℝ)*Real.log (q:ℕ)*(K.Q:ℝ)^13-K.J)*cPair v.negShift x.negShift := by
      refine neg_le_of_abs_le ((abs_mul _ _).trans_le ?_)
      calc _ ≤ K.J/(K.Q:ℝ)^47*(radius v.negShift*(K.Q*K.levelLam)) :=
            mul_le_mul hN ((RMA.matLeMul _ _).trans (mul_le_mul_of_nonneg_left ha hvAux))
              (abs_nonneg _) (by positivity)
        _ = radius v.negShift*(K.J/(K.Q:ℝ)^47*(K.Q*K.levelLam)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hε hvAux
    have hMulLeNonnegLeft6 := mul_le_mul_of_nonneg_left subNeZero (mul_nonneg hvAux hJA.le)
    have subalgebraCoreCondition := mul_le_mul_of_nonneg_left g1 diffExp.le
    have hMulNonneg12 := mul_nonneg hvAux (mul_pos hValPos hJA).le
    push_cast at hMulLeNonnegLeft49 hdist
    linarith
end Val4
end ExpBd.PrLevels
end
end

/- P.M40186 -/
section
open scoped NNReal
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
/-- 化简得sm131 Z α γ 1 0=Z -/
private theorem smEqZ4 {σ:Type} [DecidableEq σ] (Z:σ → sm63) (α γ:σ) :
    sm131 Z α γ 1 0 = Z := by
  simp [sm131]
/-- 逐点传递ExpBdH条件 -/
private theorem ofFinA {σ:Type} [Finite σ] [DecidableEq σ] {Z Z':σ → sm63} {p:ℝ}
    (hZImpl:ExpBdH Z Z' p) (α γ:σ) (b c:ℤ):ExpBdH (sm131 Z α γ b c) (sm131 Z' α
             γ b c) p := by
  have := Fintype.ofFinite σ
  convert sm11 Z Z' p hZImpl (fun x v => if x = α then b*v α+c*v γ else v x) using 1 <;>
    funext x ω <;> by_cases hx:x = α <;> simp [sm131, hx]
/-- 逐点得sm91 g⁻¹ (sm91 g Z)=Z -/
private theorem smEqZ6 {σ:Type} (g:sgEquiv) (Z:σ → sm63):sm91 g⁻¹ (sm91 g
    Z) = Z :=
  funext fun α => ResGeo.ILeSqLe.eIdL g (Z α)
/-- 整数运算证使β与β₀相等 -/
private theorem exDepSubmatId {ι:Type} {dep:ι → ℕ} {l:ι} (hl:dep l = 1) :
    ∃ β₀:InrD dep, G.InrD.submatId β₀ = l ∧ G.InrD.matDep β₀ = 0 ∧ ∀ β:InrD dep, G.InrD.submatId β = l → β = β₀ := by
  refine ⟨⟨(l, 0), by change 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl':l' = l := hβ
  subst hl'
  have hj0:j = 0 := by change j < dep l' at hj; omega
  subst hj0
  rfl
/-- 逐点，把sm131化为G.rkE -/
private theorem smEqRk2 {ι:Type} [DecidableEq ι] {dep:ι → ℕ} (F:mat2 dep → sm63)
    (z:ι → ℤ) (l:ι) (β₀:InrD dep) (hl:G.InrD.submatId β₀ = l)
    (huniq: ∀ β:InrD dep, G.InrD.submatId β = l → β = β₀) :
    sm131 (G.rkE dep z F) (β₀, false) (β₀, true) 1 (-z l) =
      G.rkE dep (Function.update z l 0) F := by
  funext x ω
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [sm131, G.rkE]
  | false =>
    by_cases hβ:β = β₀
    · subst hβ
      simp [sm131, G.rkE, hl]
    · have hFalse2:G.InrD.submatId β ≠ l := fun h => hβ (huniq β h)
      simp [sm131, G.rkE, hβ, hFalse2]
namespace DepPrimesDep.IterateClass
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0} {a:DepPrimesDep K dep τ}
  (V:a.IterateClass)
set_option maxRecDepth 4096 in
/-- 逐点估计3*K.logRk3 2*K.J的下界 -/
theorem logBd177 (h:K.BaseMap) (hs:DepCardDep K dep τ) (z:ι → ℤ) (l:ι) (u:ℕ)
    (g b:ℝ) (s:InrD dep → ℝ≥0) (hz:a.NatAbsMin z) (hl:dep l = 1) (hzlAux:0 < z l)
    (hu:(u:ℤ) ∣ z l) (hg:0 ≤ g) (hgQAux:g ≤ K.Q)
    (hslAux: ∀ β, s β = if G.InrD.submatId β = l then 1 else 0) :
    AtomNonneg.logFactorization2 A u (g*K.level5) (V.sub29 ⟨z, s, 0, b⟩) (V.sub29 ⟨0, s, 0, b
        - g⟩) ≤
      3*K.logRk3 2*K.J := by
  have hN := h.level4
  obtain ⟨β₀, hLevel_8, hLevel_6, hLevel_10⟩ := exDepSubmatId hl
  have hSDistinct: ∀ β, s β = if β = β₀ then 1 else 0 := fun β => by
    by_cases hβ:β = β₀
    · subst hβ
      simp [hslAux, hLevel_8]
    · have hFalse2:G.InrD.submatId β ≠ l := fun h' => hβ (hLevel_10 β h')
      simp [hslAux, hβ, hFalse2]
  have hst: ∀ β, s β ≤ 1 ∧ (0:InrD dep → ℝ≥0) β ≤ 1 := fun β =>
    ⟨by rw [hSDistinct]; split_ifs <;> simp, by simp⟩
  have hw:Dep13 s 0 := ⟨hst, β₀, Or.inl (by simp [hSDistinct])⟩
  obtain ⟨hFilterGt, hrep, hD, -, -⟩ := V.rep_spec s 0 hst
  have hilAux:SubMem (fun j:Fin n => G.wt dep s 0 ((β₀, false), j))
      fun j => G.wt dep s 0 ((β₀, true), j) := by
    convert matLtLtLe hs β₀ 0 using 1 <;> funext j <;>
      simp [G.wt, arFm8, hLevel_6, hSDistinct]
  have hsum: ∑ x, (G.wt (n := n) dep s 0 x:ℝ) ≤ (K.Q:ℝ)^28 := by
    have h₁ := (depLeLam hN hs 1 s 0 hst).2
    have h₂:(K.Q:ℝ)^2 ≤ (K.Q:ℝ)^28 := hN.powBd81 (by norm_num)
    nlinarith [hN.starPosBdLe]
  have elim171 := locMes a.frame a.infPlace3 0 a.hElimGt (a.move z)
  have hPolyMem:K.FacCompletion (sm91 (a.move z) a.frame) a.infPlace3 (β₀, false) (β₀, true)
      (G.wt dep s 0) (a.move z • V.rep s 0) :=
    { hElimGt := elim171
      facBd := fun δ => (a.size δ).2
      card := (cardBd13 hN hs).2.2
      ne := by simp
      completionE := a.completionE β₀
      cardGt2 := hFilterGt.smul hN _ (V.rep3 s 0)
      rep := hrep.smul hN _ a.hElimGt.1
      lamBd6 := hilAux
      sum_le := hsum }
  obtain ⟨f, hSLeUniv, hcon⟩ := h.level10 _ _ _ _ _ _ hPolyMem
  have hExpEqBy_34:(z l:ℝ) ≤ Real.exp (3*K.J) := by
    have hq:(0:ℝ) < (a.q:ℕ) := by exact_mod_cast a.q.2.pos
    have h₁:((a.q:ℕ):ℝ)^a.natural13 l = Real.exp (a.natural13 l*Real.log (a.q:ℕ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    have h₂ := (a.hMulLeLog_3 l).2
    have h₃:K.J/(K.Q:ℝ)^12 ≤ K.J := div_le_self hN.valPos3.le (hN.powBd51 12)
    calc (z l:ℝ) ≤ |(z l:ℝ)| := le_abs_self _
      _ ≤ ((a.q:ℕ):ℝ)^a.natural13 l*Real.exp (K.J/(K.Q:ℝ)^12) := hz l
      _ = Real.exp (a.natural13 l*Real.log (a.q:ℕ)+K.J/(K.Q:ℝ)^12) := by
        rw [h₁, Real.exp_add]
      _ ≤ Real.exp (3*K.J) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨s₀, hs₀⟩: ∃ s₀:ℕ, (s₀:ℤ) = z l := ⟨(z l).toNat, Int.toNat_of_nonneg hzlAux.le⟩
  have hLtMin:0 < s₀ := by omega
  have hBy216:u ∣ s₀ := by
    rw [← hs₀] at hu
    exact_mod_cast hu
  have hExp51:(s₀:ℝ) ≤ Real.exp (3*K.J) := by
    have:(s₀:ℝ) = (z l:ℝ) := by exact_mod_cast hs₀
    linarith
  have logNumberField_4:Real.log u ≤ 3*K.J := by
    have:(u:ℝ) ≤ s₀ := by exact_mod_cast Nat.le_of_dvd hLtMin hBy216
    rw [Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_dvd_of_pos hBy216 hLtMin)]
    linarith
  have hkAux:0 < K.k := by have := hN.nodes.1; omega
  have hValueEqZero_15:(0:ℝ) < K.k := by exact_mod_cast hkAux
  obtain ⟨hC₁, hC₂, hCPos, -⟩ := hN.logRkBd3
  have hφ:0 ≤ g*K.level5 := mul_nonneg hg hN.levelPos.le
  have hOneBd6:1 ≤ K.logRk3 4 := hN.oneLeLogRk (by norm_num)
  have hMulEqBy_21:(K.k:ℝ)*(2*K.logRk3 60) ≤ K.k*K.logRk3 52 := by
    have := hN.logRkBd (i := 52) (j := 60) (by norm_num)
    have := hN.logRkPos 60
    gcongr
    linarith
  have hExpPos2:(K.k:ℝ)*(2*K.logRk3 60) ≤ K.k*K.logRk3 50 :=
    hMulEqBy_21.trans (by gcongr; exact hN.logRkBd2 (by norm_num))
  have hAevalNeZero_4:2 ≤ K.Q^10 := by
    have := hN.powBd56 (i := 0) (j := 10) (by norm_num)
    simp only [pow_zero, mul_one] at this
    omega
  have hPowEqBy_38:100 ≤ K.Q^9 := by
    have := hN.powBd56 (i := 0) (j := 9) (by norm_num)
    simp only [pow_zero, mul_one] at this
    omega
  obtain ⟨c, hc₁, hc₂, hAlgLeT⟩ := hcon s₀ u ⌈g*K.level5⌉₊ (K.k * ⌈K.logRk3 4⌉₊)
    (K.k*V.level s 0 b-(K.k * ⌈K.logRk3 4⌉₊ : ℕ)) hLtMin hBy216 (Nat.mul_pos hkAux hCPos)
  have hLevelEqBy_2:(K.k:ℝ)*V.level s 0 b-K.k * ⌈K.logRk3 4⌉₊ < c := by
    have:(K.k:ℤ)*V.level s 0 b-K.k * ⌈K.logRk3 4⌉₊ < c := by
      push_cast at hc₁
      linarith
    exact_mod_cast this
  have hLevelEqBy:(c:ℝ) ≤ K.k*V.level s 0 b := by
    have:c ≤ (K.k:ℤ)*V.level s 0 b := by
      push_cast at hc₂
      linarith
    exact_mod_cast this
  have hLevelEqBy_6:(V.level s 0 b:ℝ) - ⌈K.logRk3 4⌉₊ ≤ c/K.k := by
    rw [le_div_iff₀ hValueEqZero_15]
    linarith
  have hLevelEqBy_7:(c:ℝ)/K.k ≤ V.level s 0 b := by
    rw [div_le_iff₀ hValueEqZero_15]
    linarith
  have hw₁ := V.hLevelBd s 0 b
  have hw₂ := V.hLevelBd s 0 (b-g)
  have hG₁:g*K.level5 ≤ ⌈g*K.level5⌉₊ := Nat.le_ceil _
  have hG₂:(⌈g*K.level5⌉₊ : ℝ) < g*K.level5+1 := Nat.ceil_lt_add_one hφ
  have hd₁: |(c:ℝ)/K.k-V.level s 0 b| ≤ 2*K.logRk3 4 := by
    rw [abs_le]
    constructor <;> linarith
  have hSigE:((c - ⌈g*K.level5⌉₊ * K.k:ℤ):ℝ) = c - ⌈g*K.level5⌉₊ * K.k := by
    push_cast
    ring
  have hd₂: |((c - ⌈g*K.level5⌉₊ * K.k:ℤ):ℝ)/K.k-V.level s 0 (b-g)| ≤
      5*K.logRk3 4 := by
    rw [hSigE, sub_div, mul_div_cancel_right₀ _ hValueEqZero_15.ne', abs_le]
    constructor <;> linarith
  have hf₀ := hSLeUniv 0 (by rw [Nat.cast_zero]; positivity)
  simp only [Nat.cast_zero, neg_zero, smEqZ4] at hf₀
  have hRkGeDep:K.LevelH (G.rkE dep z a.frame) ((K.k:ℝ≥0) • G.wt dep s 0) (f 0)
      (K.k*K.logRk3 52) 90 2 :=
    (hf₀.valEMem (i := 97) hN (a.im2 z hz)).mono hN hMulEqBy_21 (by norm_num) le_rfl
  have hback := hf₀.smul hN (a.move z)⁻¹ elim171.1
  rw [smEqZ6] at hback
  have hHL := a.infBd7 hN hs K.k s 0 _ hkAux hst (hback.mono hN hExpPos2 (by norm_num) hAevalNeZero_4)
  rw [LevelLevel.levelEq3 _ hf₀.1.1] at hHL
  rw [LevelLevel.levelEq3 _ (V.rep3 s 0)] at hAlgLeT
  have hfsAux := (hSLeUniv s₀ hExp51).valEMem (i := 97) hN (ofFinA (a.im2 z hz) _ _ 1 _)
  rw [hs₀, smEqRk2 a.frame z l β₀ hLevel_8 hLevel_10] at hfsAux
  have hcondA: ∀ β, s β ≤ (0:InrD dep → ℝ≥0) β ∨ Function.update z l 0 (G.InrD.submatId β) = 0 := by
    intro β
    by_cases hβ:G.InrD.submatId β = l
    · right
      simp [hβ]
    · left
      simp [hslAux, hβ]
  have hFrameGeDep:K.LevelH (G.rkE dep (0:ι → ℤ) a.frame) ((K.k:ℝ≥0) • G.wt dep s 0) (f s₀)
      (K.k*K.logRk3 52) 90 2 := by
    rw [LevelLevel.levelIff a.frame (0:ι → ℤ) s 0 _ _ _ _ _ fun _ => Or.inr rfl]
    rw [LevelLevel.levelIff a.frame (Function.update z l 0) s 0 _ _ _ _ _ hcondA] at hfsAux
    exact hfsAux.mono hN hMulEqBy_21 (by norm_num) le_rfl
  have ts₁ := a.stepLam hN hs K.k 2 z s 0 (f 0) c (V.level s 0 b) (2*K.logRk3 4) hkAux hw
    hRkGeDep hd₁
  have ts₂ := a.stepLam hN hs K.k 2 0 s 0 (f s₀) (c - ⌈g*K.level5⌉₊ * K.k)
    (V.level s 0 (b-g)) (5*K.logRk3 4) hkAux hw hFrameGeDep hd₂
  rw [hSigE] at ts₂
  have hadm0:a.NatAbsMin 0 := fun _ => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have hShape2 := (level8 hN hs V ⟨z, s, 0, b⟩ ⟨hz, hw⟩).1
  have hShapeE := (level8 hN hs V ⟨0, s, 0, b-g⟩ ⟨hadm0, hw⟩).1
  have dA := hShape2.powBd464 hN hs ts₁ (by omega)
  have dBA := ts₂.powBd464 hN hs hShapeE (by omega)
  have hmid:AtomNonneg.logFactorization2 A u ⌈g*K.level5⌉₊ ((f 0).step c)
      ((f s₀).step ((c:ℝ) - ⌈g*K.level5⌉₊ * K.k)) ≤ 5*K.logRk3 5*K.J := by
    have hX := (AtomNonneg.sumNonnegNonneg A u (⌈g*K.level5⌉₊ : ℝ) ((f 0).step c)
      ((f s₀).step ((c:ℝ) - ⌈g*K.level5⌉₊ * K.k)) (Nat.cast_nonneg _)).1
    have hk1Aux:(1:ℝ) ≤ K.k*K.logRk3 9*K.levelLam :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hkAux)
        (hN.oneLeLogRk (by norm_num))) hN.oneLeLevelLam
    have hJA := le_mul_of_one_le_left hN.valPos3.le hk1Aux
    have relIdx2:(K.k:ℝ)*(K.logRk3 60*K.levelLam*K.J) ≤
        K.k*(K.logRk3 9*K.levelLam*K.J) := by
      have := hN.logRkBd2 (i := 9) (j := 60) (by norm_num)
      have := hN.levelLamPos
      have := hN.valPos3
      gcongr
    have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ hValueEqZero_15.le) hX
    have hB := mul_le_mul_of_nonneg_left hD hValueEqZero_15.le
    have e:(K.k:ℝ)*K.logRk3 4*(5*K.logRk3 5*K.J) =
        5*(K.k*K.logRk3 9*K.levelLam*K.J) := by
      linear_combination (5*K.k*K.J)*K.logRkId3 4 5
    push_cast at hAlgLeT
    refine le_of_mul_le_mul_left ?_ (mul_pos hValueEqZero_15 (hN.logRkPos 4))
    linarith
  have hmono := (PrimesStep.hULogBd A d a.q _ _ ts₁.1 ts₂.1).1 u _ _ hφ hG₁
  have hσ:K.level5 ≤ K.levelLam := by
    linarith [hN.levelLeLevel.2, hN.levelLamPos]
  have hMvP23:g*K.level5 ≤ K.Q*K.levelLam :=
    mul_le_mul hgQAux hσ hN.levelPos.le hN.starPos.le
  have hMapDiv9 := hN.powBd113 zero_le_one (i := 4) (j := 32) (by norm_num)
  have hZeroLeOne2 := hN.powBd113 zero_le_one (i := 4) (j := 60) (by norm_num)
  have hAlgNeZero := hN.levelLamPos.ne'
  have hq4 := (hN.powBd3 4).ne'
  have hr₁:2*(2*K.logRk3 4)/K.levelLam = 4*(1/(K.Q:ℝ)^4) := by
    rw [LevelLevel.logEqLam]
    field_simp
    ring
  have hr₂:2*(5*K.logRk3 4)/K.levelLam = 10*(1/(K.Q:ℝ)^4) := by
    rw [LevelLevel.logEqLam]
    field_simp
    ring
  rw [hr₁] at dA
  rw [hr₂] at dBA
  have hLogHt5 := RLat.relNonneg ((f 0).step c) (V.sub29 ⟨z, s, 0, b⟩)
  have hRelNonneg := RLat.relNonneg (V.sub29 ⟨0, s, 0, b-g⟩)
    ((f s₀).step ((c:ℝ) - ⌈g*K.level5⌉₊ * K.k))
  rw [RLat.rel2] at dA dBA
  have hrel:RLat.rel (V.sub29 ⟨z, s, 0, b⟩) ((f 0).step c) +
      RLat.rel ((f s₀).step ((c:ℝ) - ⌈g*K.level5⌉₊ * K.k))
        (V.sub29 ⟨0, s, 0, b-g⟩) ≤ 30*(1/(K.Q:ℝ)^4) := by
    have := hN.powBd3 4
    have:(0:ℝ) ≤ 1/(K.Q:ℝ)^4 := by positivity
    linarith
  have shrinkA:Real.log u*(g*K.level5)*(RLat.rel (V.sub29 ⟨z, s, 0, b⟩)
      ((f 0).step c)+RLat.rel ((f s₀).step ((c:ℝ) - ⌈g*K.level5⌉₊ * K.k))
        (V.sub29 ⟨0, s, 0, b-g⟩)) ≤ 90*K.logRk3 3*K.J := by
    have hJA := hN.valPos3
    have h₁:Real.log u*(g*K.level5) ≤ 3*K.J*(K.Q*K.levelLam) :=
      mul_le_mul logNumberField_4 hMvP23 hφ (by linarith)
    have h₂ := mul_le_mul h₁ hrel (add_nonneg (RLat.relNonneg _ _) (RLat.relNonneg _ _))
      (by have := hN.starPos; have := hN.levelLamPos; positivity)
    have e:3*K.J*(K.Q*K.levelLam)*(30*(1/(K.Q:ℝ)^4)) =
        90*K.logRk3 3*K.J := by
      have := hN.starPos.ne'
      rw [LevelLevel.logEqLam]
      field_simp
      ring
    linarith
  have hfin:90*K.logRk3 3*K.J+5*K.logRk3 5*K.J ≤ 3*K.logRk3 2*K.J := by
    have h₁ := mul_le_mul_of_nonneg_right
      (hN.logRkBd (i := 2) (j := 3) (by norm_num)) hN.valPos3.le
    have h₂ := mul_le_mul_of_nonneg_right
      (hN.logRkBd (i := 2) (j := 5) (by norm_num)) hN.valPos3.le
    have h₃ := mul_pos (hN.logRkPos 2) hN.valPos3
    linarith
  have t₁ := AtomNonneg.logDistrib A u _ (V.sub29 ⟨z, s, 0, b⟩) ((f 0).step c)
    (V.sub29 ⟨0, s, 0, b-g⟩) hφ
  have t₂ := AtomNonneg.logDistrib A u _ ((f 0).step c)
    ((f s₀).step ((c:ℝ) - ⌈g*K.level5⌉₊ * K.k)) (V.sub29 ⟨0, s, 0, b-g⟩) hφ
  have l₁ := (AtomNonneg.sumNonnegNonneg A u _ (V.sub29 ⟨z, s, 0, b⟩) ((f 0).step c)
      hφ).2
  have l₂ := (AtomNonneg.sumNonnegNonneg A u _ ((f s₀).step ((c:ℝ) - ⌈g*K.level5⌉₊ *
      K.k))
    (V.sub29 ⟨0, s, 0, b-g⟩) hφ).2
  linarith
end DepPrimesDep.IterateClass
end ExpBd.PrLevels
end
end

/- P.M99090 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 推出0≤RLat.rel S T≤1 -/
private theorem relNonneg4 (A:AGG) (q:Nat.Primes) (S T:A.M.Sub Unit) :
    0 ≤ RLat.rel S T ∧ RLat.rel S T ≤ 1 :=
  ⟨sub_nonneg.2 (RLat.strict.monotone inf_le_left),
    (sub_le_self _ (L2F.padicNonneg _)).trans ((L2F.leTopNonnegLe _).trans_eq (A.pl q).totalRank_eq_one)⟩
/-- 层级中半径不超过一 -/
private theorem oneBd65 (A:AGG) (q:Nat.Primes) (T:A.M.Sub Unit) :
    radius (L2F.ofLatEl T).negShift ≤ 1 := by
  have hm := (A.pl q).totalRank_eq_one
  have hsq:radius (L2F.ofLatEl T)^2 ≤ 1 :=
    (L2F.pow5 T).trans_le ((L2F.leTopNonnegLe T).trans_eq hm)
  exact (L2F.rBd2 hm (L2F.ofLatEl T)).trans ((sq_le_one_iff₀ (valNN _)).1 hsq)
namespace DepPrimesDep.IterateClass
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0} {a:DepPrimesDep K dep τ}
  (V:a.IterateClass)
set_option maxRecDepth 4096 in
/-- 用积控制和 -/
private theorem addLeMul13 (h:K.AddLevel) :
    4+2*(K.logRk3 3*K.J)+2*(K.logRk3 10*K.J)+K.logRk3 10*K.J +
      K.J*(2*K.logRk3 60+1+2*K.logRk3 10)+2*K.logRk3 4*K.J ≤
        K.logRk3 2*K.J := by
  have hJA := h.oneBd6
  have relIdx2 := h.oneLeLogRk (i := 60) le_rfl
  have h₁ := h.logRkBd (i := 2) (j := 3) (by norm_num)
  have h₂ := h.logRkBd (i := 3) (j := 4) (by norm_num)
  have h₃ := h.logRkBd (i := 4) (j := 10) (by norm_num)
  have h₄ := h.logRkBd (i := 10) (j := 60) (by norm_num)
  have hsum:2*K.logRk3 3+2*K.logRk3 4+5*K.logRk3 10+7*K.logRk3 60 ≤
      K.logRk3 2 := by
    linarith [h.logRkPos 60]
  nlinarith [mul_le_mul_of_nonneg_right hsum (zero_le_one.trans hJA),
    mul_nonneg (sub_nonneg.2 relIdx2) (zero_le_one.trans hJA)]
set_option maxRecDepth 4096 in
/-- 用和控制PrimesStep.log60 -/
theorem logLeLevel (h:K.AddLevel) (hs:DepCardDep K dep τ) (z:ι → ℤ) (ω:ι → ℝ≥0)
    (γ:ℝ) (x x':sm6 (G.DepTight dep (ι → ℤ))) (hz:a.NatAbsMin z) (rules11:a.IntFrame ω)
    (hω: ∀ l, ω l ≤ 1) (hValueEqZero_44: ∀ l, ω l ≠ τ l → z l = 0) (hx:x.ForAllA a.Dep24)
    (hx':x'.ForAllA a.Dep24) (hw:saMvP2 x+saMvP2 x' ≤ K.Q)
    (hEvalLeSingle: ∀ β, x.eval V.sub29 ≤ V.sub29 ⟨0, 0, Pi.single β 1, 0⟩)
    (range117:(x.eval V.sub29 ⊔ x'.eval V.sub29) ⊓
      V.sub29 ⟨0, 0, fun β => ω (G.InrD.submatId β), γ⟩ ≤ x'.eval V.sub29) :
    PrimesStep.log60 A a.q (x.eval V.sub29) (x'.eval V.sub29) ≤
      γ*K.level5*K.J*RLat.rel (x.eval V.sub29) (x'.eval V.sub29) -
        a.degLog z (x.eval V.sub29)-a.degLog 0 (x'.eval V.sub29) +
        K.logRk3 2*K.J := by
  obtain ⟨p, hTwist, hLevel_7, hLevel_9⟩ := rules11
  set S := x.eval V.sub29
  set T := x'.eval V.sub29
  set c:InrD dep → ℝ≥0 := fun β => ω (G.InrD.submatId β)
  have hJA:0 ≤ K.J := h.valPos3.le
  have hc: ∀ β, c β ≤ 1 := fun β => hω _
  obtain ⟨y', hyy', hsub⟩ := V.sLeStep6 h hs c hc
  have hrep := (V.rep_spec 0 c fun β => ⟨zero_le, hc β⟩).2.1
  set y := V.rep 0 c
  have hS:A.StepGen S := (V.evalLeLevel h hs x hx (le_of_add_le_left hw)).1
  have hT:A.StepGen T := (V.evalLeLevel h hs x' hx' (le_of_add_le_right hw)).1
  have hlowAux: ∀ U, PrimesStep.degLog d a.q a.Λ U+K.J*cPair (L2F.ofLatEl U).negShift y.negShift-K.logRk3
      10*K.J ≤
      PrimesStep.degLog d a.q p U := by
    intro U
    have log154 := (hLevel_7 _ (hrep.mono h (h.logRkBd2 (by norm_num)) (by norm_num)
      (h.oneLePow3 10))).2 (L2F.ofLatEl U)
    have hΛ := (PrimesStep.sumBd.succBoxMem A d a.q a.Λ a.intE).1 U 1
    have hp := (PrimesStep.sumBd.succBoxMem A d a.q p hTwist).1 U 1
    simp only [PrimesStep.log34, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hn := mul_le_mul_of_nonneg_left (oneBd65 A a.q U)
      (mul_nonneg (h.logRkPos 10).le hJA)
    linarith
  have hupAux: ∀ U, U = S ⊔ T ∨ U = S ⊓ T →
      PrimesStep.degLog d a.q p U ≤ K.J*cPair (L2F.ofLatEl U).negShift y.negShift+K.logRk3 3*K.J := by
    rintro U (rfl | rfl)
    · exact V.degLeMat h hs ω p (x ⊔ x') hω hTwist hLevel_7 ⟨hx, hx'⟩ hw
    · exact V.degLeMat h hs ω p (x ⊓ x') hω hTwist hLevel_7 ⟨hx, hx'⟩ hw
  have hgy:dist (a.move z • y) y ≤ 2*K.logRk3 60+1 := by
    have hSmulE := (hrep.smul h (a.move z) a.hElimGt.1).valEMem h (a.im2 z hz)
    have hframe:K.LevelH a.frame (G.wt dep 0 c) (a.move z • y) (K.logRk3 60) 99 1 := by
      have := (LevelLevel.levelIff (K := K) a.frame z 0 c 1 (a.move z • y)
        (K.logRk3 60) 99 1 fun β => Or.inl zero_le).1
        (by rwa [one_smul])
      rwa [one_smul] at this
    have hfam := (LevelLevel.level3 h (Z' := a.frame) 1 a.hElimGt (fun α => (a.size α).2)
      (cardBd13 h hs).2.2).2.1
    have hQ:1+1 ≤ K.Q^59 := by
      have := h.powBd56 (i := 0) (j := 59) (by norm_num)
      rw [pow_zero] at this
      omega
    have hd := hframe.distLevel h hfam hrep (by norm_num) (by norm_num) hQ
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have hStepEqBy:(S ⊔ T) ⊓ y.step (V.level 0 c γ) ≤ T := by
    have e:V.sub29 ⟨0, 0, c, γ⟩ = y.step (V.level 0 c γ) := by
      simp only [sub29, a.evalIff2]
      exact A.act.one Unit _
    rw [← e]
    exact range117
  have hIB := ExpBd.PrLevels.logLeLevel d hS hT hTwist hJA hStepEqBy (hsub _ hEvalLeSingle) hupAux hlowAux
    (hLevel_9 z hz hValueEqZero_44)
  obtain ⟨hr0, hr1⟩ := relNonneg4 A a.q S T
  have hX4:a.degLog 0 T = PrimesStep.degLog d a.q a.Λ T :=
      by simp [degLog, a.evalIff2]
  have hEvalEqPoly:a.degLog z S = PrimesStep.degLog d a.q (a.move z • a.Λ) S := rfl
  have hlev := (V.hLevelBd 0 c γ).2
  have hA:K.J*(V.level 0 c γ:ℝ)*RLat.rel S T ≤
      γ*K.level5*K.J*RLat.rel S T+2*K.logRk3 4*K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev hJA) hr0
    have h₂ := mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg zero_le_two (h.logRkPos 4).le) hJA) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgy (mul_le_mul_of_nonneg_left hyy' zero_le_two)) hJA
  rw [hX4, hEvalEqPoly]
  linarith [addLeMul13 h, hIB]
/-- 由add_mul推得sumGt18 -/
private theorem sumGt18 (S:PrLog d n) {α:Type} (sz:α → ℕ) (c:ℝ)
    (r:α → Nat.Primes → Prop) :
    ∀ l:List α, (∀ x ∈ l, S.PrimesCard2 (sz x*c) (r x)) →
      S.PrimesCard2 ((l.map sz).sum*c) fun P => ∀ x ∈ l, r x P := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, -, hallAux, -⟩ := maxCard
  intro l
  induction l with
  | nil =>
    intro _
    refine hmono S 0 _ _ _ (hallAux S (fun _ => True) fun _ _ => trivial) (by simp) ?_
    simp
  | cons x l ih =>
    intro hl
    refine hmono S _ _ _ _ (hand S _ _ _ _ (hl x List.mem_cons_self)
      (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))) (by simp [add_mul]) ?_
    rintro P-⟨hx, hl⟩ y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hx, hl y hy]
/-- 选取P满足ZMod -/
theorem zModMem8 (h:K.AddLevel) (hs:DepCardDep K dep τ)
    (𝒲:List (sm6 (G.DepTight dep (ι → ℤ)))) (M:ℤ) (hallAux: ∀ x ∈ 𝒲, x.ForAllA a.Dep24)
    (hw:(𝒲.map saMvP2).sum ≤ K.Q) (hM:M ≠ 0) (hMle: |(M:ℝ)| ≤ Real.exp (K.Q*K.J)) :
    ∃ P ∈ K.level.idealNeZero, P ≠ a.q ∧ ¬ ((P:ℕ):ℤ) ∣ M ∧
      ∃ E:mat2 dep → MSS → ZMod ((P:ℕ)^n), LocU (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲,
        |RLat.val (x.eval V.sub29) -
          RLat.val (x.eval fun i => a.primesMat i.y i.s i.t (i.β*K.level5) P E)| ≤
            saMvP2 x*(6/(K.Q:ℝ)^4) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, hex, -, -, hdvd, -⟩ := maxCard
  have hμ:0 ≤ K.μ := h.valNonneg10
  have injectiveWord: ∀ x ∈ 𝒲, K.level.PrimesCard2 (saMvP2 x*(4*K.μ)) fun P => P ≠ a.q ∧
      ∀ E, ZMod2 ((P:ℕ)^n) a.frame E (90*K.π) →
        RLat.rkDist (A.red P (x.eval V.sub29))
          (x.eval fun i => a.primesMat i.y i.s i.t (i.β*K.level5) P E) ≤
            saMvP2 x*(5/(K.Q:ℝ)^4+1/(K.Q:ℝ)^60) := by
    intro x hx
    have hle:saMvP2 x ≤ K.Q :=
      (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans hw
    have h9Aux := h.powBd56 (i := 1) (j := 9) (by norm_num)
    have htLeRk:saMvP2 x*(3+1) ≤ K.Q^9 := by rw [pow_one] at h9Aux; omega
    have htrAux := DepPrimesDep.HasFderiv.eval h hs V.sub29
      (fun i => a.primesMat i.y i.s i.t (i.β*K.level5)) (5/(K.Q:ℝ)^4) 3 x
      ((hallAux x hx).mono fun i hi => (V.level8 h hs i hi).2) htLeRk
    exact hmono K.level _ _ _ _ htrAux.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have hfam := (LevelLevel.level3 h (Z' := a.frame) 1 a.hElimGt (fun α => (a.size α).2)
    (cardBd13 h hs).2.2).1
  have hNeA:K.level.PrimesCard2 1
      fun P => P ≠ a.q := ⟨{a.q}, by simp, fun P _ hP => by simpa using hP⟩
  have hcard:((𝒲.map saMvP2).sum:ℝ)*(4*K.μ)+2*(K.Q*K.J)+1+0 <
      K.level.idealNeZero.card := by
    refine h.xLtLevel ?_
    have h₁:((𝒲.map saMvP2).sum:ℝ)*(4*K.μ) ≤ K.Q*(4*K.μ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by linarith)
    have h₂:(K.Q:ℝ)*K.J ≤ K.μ := by
      have := mul_le_mul_of_nonneg_right (h.powBd81 (i := 1) (j := 20) (by norm_num))
        h.valPos3.le
      rw [pow_one] at this
      exact this.trans h.powBd403
    have h₃ := h.powBd37 (i := 1) (j := 60) (by norm_num)
    rw [pow_one] at h₃
    have h₄:(4*(K.Q:ℝ)+3)*K.μ ≤ (K.Q:ℝ)^60*K.μ :=
      mul_le_mul_of_nonneg_right (by linarith [h.starPosBdLe]) hμ
    linarith [h.oneBd22]
  obtain ⟨P, hPW, ⟨⟨hMemCons, hPowBd76⟩, real31⟩, E, hE⟩ := hex K.level _ _
    (hand K.level _ _ _ _ (hand K.level _ _ _ _
      (hand K.level _ _ _ _ (sumGt18 K.level saMvP2 (4*K.μ) _ 𝒲 injectiveWord)
        (hdvd K.level M (K.Q*K.J) hM hMle)) hNeA) hfam) hcard
  refine ⟨P, hPW, real31, hPowBd76.1, E, hE.1, fun x hx => ?_⟩
  have hd := (hMemCons x hx).2 E ⟨hE.1, hE.2.trans (by linarith [h.arithmeticOrder.1])⟩
  have hQ:1/(K.Q:ℝ)^60 ≤ 1/(K.Q:ℝ)^4 :=
    one_div_le_one_div_of_le (h.powBd3 4) (h.powBd81 (by norm_num))
  have hvalAux:RLat.val (A.red P (x.eval V.sub29)) = RLat.val (x.eval V.sub29) :=
    A.rank_red P _
  rw [← hvalAux]
  refine (RLat.subBd _ _).trans (hd.trans ?_)
  have h6Aux:(6:ℝ)/(K.Q:ℝ)^4 = 5/(K.Q:ℝ)^4+1/(K.Q:ℝ)^4 := by ring
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
end DepPrimesDep.IterateClass
end ExpBd.PrLevels
end
end

/- P.M98938 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF Arithmetic Arithmetic.E
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 将Arithmetic.intHt化为对数 -/
private theorem log17 (x:ℤ):Arithmetic.intHt x = Real.log (x.natAbs:ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Arithmetic.intHt]
  · have h1:(1:ℝ) ≤ |(x:ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hx
    rw [Arithmetic.intHt, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]
/-- 将有限和化为(l.map F).sum -/
private theorem sum250 {α:Type} (F:α → ℝ) :
    ∀ l:List α, ∑ i:Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    change ∑ i:Fin (l.length+1), F (a :: l)[(i:ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← sum250 F l]
    simp
/-- 清分母证积同时作上界 -/
private theorem logRkLeLevel {A:AGG} {d:ArakDeg A} {n:ℕ} {K:LevelLevel d n} {m:ℕ}
    (h:K.AddLevel) (hQ:K.Q = 100*m^3) :
    3*(K.logRk3 2*K.J) ≤ 1/(1200*(m:ℝ)^6)*(K.level5*K.J) ∧
      4 ≤ 1/(1200*(m:ℝ)^6)*(K.level5*K.J) := by
  have hm:0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.hLe_4
      simp [hQ, h0] at this
    · exact h0
  have hσ := h.levelLeLevel.1
  have hlam := h.oneLeLevelLam
  have hJA:100*(K.Q:ℝ)^2 ≤ K.J :=
    (h.powBd37 (by norm_num:2 < 60)).trans h.powBd9
  have negYA:(K.Q:ℝ)^2 = 10000*(m:ℝ)^6 := by
    rw [show (K.Q:ℝ) = 100*(m:ℝ)^3 by exact_mod_cast hQ]
    ring
  have hJ0Aux := h.valPos3
  have hSigEqMulLeMulOfNonnegRight:57/100*(K.levelLam*K.J) ≤ K.level5*K.J := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hσ hJ0Aux.le
  rw [negYA] at hJA
  rw [LevelLevel.logEqLam, negYA, one_div_mul_eq_div, le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  refine ⟨?_, by nlinarith⟩
  calc 3*(K.levelLam/(10000*(m:ℝ)^6)*K.J)*(1200*(m:ℝ)^6)
      = 9/25*(K.levelLam*K.J) := by field_simp; ring
    _ ≤ _ := by nlinarith
/-- 清分母时用求和控制积 -/
private theorem sumBd233 {κ:Type} [Fintype κ] (lm ln g:κ → ℝ) {σ J γ R I Ψ₁ matrixMvPolynomial_41 E ε:ℝ}
    (hσ:0 < σ) (hJA:0 < J) (h6Aux: ∑ i, (lm i*(g i*σ)*R-ln i) ≤ I)
    (hL:I ≤ γ*σ*J*R-Ψ₁-matrixMvPolynomial_41+E) (hE:E ≤ ε*(σ*J)) :
    ((∑ i, lm i/J*g i)-γ)*R ≤
      ∑ i, ln i/(σ*J)-Ψ₁/(σ*J)-matrixMvPolynomial_41/(σ*J)+ε := by
  have hc:0 < σ*J := mul_pos hσ hJA
  have eA: ∑ i, lm i*(g i*σ)*R = σ*J*((∑ i, lm i/J*g i)*R) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [Finset.sum_sub_distrib, eA] at h6Aux
  rw [← Finset.sum_div, ← sub_div, ← sub_div, ← sub_le_iff_le_add, le_div_iff₀ hc]
  linarith
/-- 归纳证核对eval对val的影响 -/
theorem DepPrimesDep.IterateClass.smEqEvalNe {A:AGG} {d:ArakDeg A} (T:Arithmetic.FinRules)
    {K:LevelLevel d T.n} {a:DepPrimesDep K T.dep T.τ} (V:a.IterateClass) (s :
        PPM.UFRep)
    (m Q':ℕ) (y:T.V → T.ι → ℤ) (e:T.V → T.ι → ℕ) (h:K.BaseMap)
    (hyp:DepSmall.ArVal T s m) (hQ:K.Q = 100*m^3) (hQ':K.Q^12 ≤ Q')
    (hvAux:AdmRules T Q' K.J a.q y e) (rules11: ∀ r ∈ T.rules, a.IntFrame r.ω) :
    ∃ L:DepSmall.NumRed T s m (fun v l => Arithmetic.intHt (y v l)/K.J) (35*m^3)
        (1/(1200*(m:ℝ)^6)),
      ∀ x:sm6 (DepSmall.DepCarrier T), RLat.val (x.eval L.value) =
        RLat.val ((x.map (G.DepTight.map fun v:DepSmall.ExpCarrier8 T =>
          evalNe3 a.q a.natural13 y e v.1)).eval V.sub29) := by
  have hU := h.level4
  obtain ⟨hs, -, hOneBd44⟩ := depEqMul (K := K) hyp hQ
  obtain ⟨-, hadm, hz, finsuppSingle_53⟩ := evalNeEqSmall T a Q' y e hU hQ' hvAux
  obtain ⟨hErrBd, hBy194⟩ := logRkLeLevel hU hQ
  have hc:0 < K.level5*K.J := mul_pos hU.levelPos hU.valPos3
  have hε:0 ≤ K.logRk3 2*K.J := mul_nonneg (hU.logRkPos 2).le hU.valPos3.le
  set polyA:DepSmall.DepCarrier T → G.DepTight T.dep (T.ι → ℤ) :=
    G.DepTight.map fun v:DepSmall.ExpCarrier8 T => evalNe3 a.q a.natural13 y e v.1 with hat
  let pt:Option T.V → T.ι → ℤ := fun o => o.elim 0 (evalNe3 a.q a.natural13 y e)
  have hptAux: ∀ o, a.NatAbsMin (pt o)
    | none => fun l => by
      simp only [pt, Option.elim, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
    | some v => hadm v
  have injectiveWord: ∀ x:sm6 (DepSmall.DepCarrier T), A.StepGen (x.eval
      fun b => V.sub29 (polyA b)) := by
    intro x
    induction x with
    | atom b => exact AGG.actApp _ ((V.rep3 _ _).2 _)
    | sup x x' ih ih' => exact AGG.smsSup ih ih'
    | inf x x' ih ih' => exact AGG.smsInf ih ih'
  have hok: ∀ {b}, DepSmall.DepCarrier.NatAbsMin T m b → a.Dep24 (polyA b) :=
      fun hb => ⟨hadm _, hb.1, hb.2.1⟩
  have hSmCarrier: ∀ {x:sm6 (DepSmall.DepCarrier T)}, x.ForAllA (DepSmall.DepCarrier.NatAbsMin T m)
      → (x.map polyA).ForAllA a.Dep24 :=
    fun hx => sm6.ForAllA.accCard (q' := a.Dep24) (g := fun b => sm6.atom (polyA b)) (fun _ hb => hok hb) hx
  have hzeroA: ∀ s t β, polyA ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ := fun s t β => by
    simp only [hat, G.DepTight.map]
    exact congrArg (fun z => (⟨z, s, t, β⟩:G.DepTight T.dep (T.ι → ℤ))) hz
  have hexpAux: ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ f.g*s.N*K.level5 := fun r hr f hf =>
    mul_nonneg ((hOneBd44 r hr).2 f hf).2.1 hU.levelPos.le
  have hPrimeNatAbs: ∀ r ∈ T.rules, ∀ f ∈ r.pl, ¬ (a.q:ℕ) ∣ (y r.z f.ϖ).natAbs :=
      fun r hr f hf hd =>
    ((hvAux.mvPIffVal r hr).1 f hf).2.1 (Int.natCast_dvd.2 hd)
  refine ⟨{
    carrier := A.M.Sub Unit
    value := fun b => V.sub29 (polyA b)
    slope := fun o S => a.degLog (pt o) S/(K.level5*K.J)
    carrier8 := fun S S' => PrimesStep.log60 A a.q S S'/(K.level5*K.J)
    arithmeticCarrier := fun r f S S' =>
      AtomNonneg.logFactorization2 A (y r.z f.ϖ).natAbs (f.g*s.N*K.level5) S S' /
          (K.level5*K.J)
    hCarrierNonneg :=
        fun x x' => div_nonneg (PrimesStep.sumBd.primes12 A d a.q a.Λ _ _ (injectiveWord x)
          (injectiveWord x')).1 hc.le
    rules2 := fun r hr f hf S S' => by
      have h1 := (AtomNonneg.atomNonpos.1 A (y r.z f.ϖ).natAbs _ S S' (hexpAux r hr f hf)).2
      rw [div_le_iff₀ hc, log17]
      calc _ ≤ _ := h1
        _ = _ := by field_simp [hU.valPos3.ne']
    hSMemL := fun r hr f hf S S' S'' => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (AtomNonneg.atomNonpos.2.1 A _ _ S S' S'' (hexpAux r hr f hf))
          hc.le
    hSmMem2 := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right ((PrimesStep.sumBd.logFactorization2 A d a.q _ _ (injectiveWord x)
          (injectiveWord x')).2.1 _ _ S
        (hexpAux r hr f hf) (hPrimeNatAbs r hr f hf)).1 hc.le
    hSmMem := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right ((PrimesStep.sumBd.logFactorization2 A d a.q _ _ (injectiveWord x)
          (injectiveWord x')).2.1 _ _ S
        (hexpAux r hr f hf) (hPrimeNatAbs r hr f hf)).2 hc.le
    maxLeAdd := fun o x hx hw => by
      have h1 := V.degLeRk hU hs (pt o) (x.map polyA) (hptAux o) (hSmCarrier hx)
        (by rw [PPM.WittGeo.atomSupEq, hQ]; omega)
      rw [sm6.eval17] at h1
      exact (div_le_iff₀ hc).2 (h1.trans (by linarith))
    submoduleDepCarrier_2 := fun o x x' => by
      have h1 := div_le_div_of_nonneg_right
        (PrimesStep.sumBd.primes12 A d a.q (a.move (pt o) • a.Λ) _ _ (injectiveWord x) (injectiveWord
            x')).2 hc.le
      have h4:4/(K.level5*K.J) ≤ 1/(1200*(m:ℝ)^6) := (div_le_iff₀ hc).2 hBy194
      simp only [add_div] at h1
      simp only [DepPrimesDep.degLog]
      linarith
    hSlopeBd := fun o b hb hf => by
      have hcaseA:(polyA b).y = pt o ∨ ((polyA b).y = 0 ∧ (polyA b).s ≤ (polyA b).t) ∨
          (pt o = 0 ∧ Exp19 K a.q a.natural13 (polyA b).y) := by
        rcases o with _ | v
        · exact Or.inr (Or.inr ⟨rfl, finsuppSingle_53 _ (hb.2.2.2 hf)⟩)
        · rcases (hf:b.y = (v, true) ∨ DepSmall.DepCarrier.DistH T b) with h1 | ⟨h0, hst⟩
          · left
            change evalNe3 a.q a.natural13 y e b.y.1 = _
            rw [h1]
            rfl
          · refine Or.inr (Or.inl ⟨?_, hst⟩)
            change evalNe3 a.q a.natural13 y e b.y.1 = 0
            rw [h0]
            exact hz
      have h1 := V.logRkLeLog hU hs (pt o) (polyA b) (hptAux o) (hok hb) hcaseA
      rw [le_div_iff₀ hc]
      linarith
    rulesA := fun r hr f hf => by
      obtain ⟨hDepPos_3, hg0, hgQAux⟩ := (hOneBd44 r hr).2 f hf
      have hpos := ((hvAux.mvPIffVal r hr).1 f hf).1
      have h1 := V.logBd177 h hs (evalNe3 a.q a.natural13 y e r.z) f.ϖ (y r.z
          f.ϖ).natAbs
        (f.g*s.N) (G.sgEval T.dep {f.ϖ}*s.A-r.θ*s.N)
        (fun β => if G.InrD.submatId β ∈ ({f.ϖ}:Finset T.ι) then 1 else 0) (hadm r.z) hDepPos_3
        (mul_pos hpos (pow_pos (by exact_mod_cast a.q.2.pos) _))
        (dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _) hg0 hgQAux
        (fun β => by simp only [Finset.mem_singleton])
      have e1:polyA (G.UFRep.opTgt T.dep s (0:DepSmall.ExpCarrier8 T) {f.ϖ} (f.g +
          r.θ)) =
          ⟨0, fun β => if G.InrD.submatId β ∈ ({f.ϖ}:Finset T.ι) then 1 else 0, 0,
            G.sgEval T.dep {f.ϖ}*s.A-r.θ*s.N-f.g*s.N⟩ := by
        change (⟨evalNe3 a.q a.natural13 y e T.o,
          fun β => if G.InrD.submatId β ∈ ({f.ϖ}:Finset T.ι) then 1 else 0, 0,
          G.sgEval T.dep {f.ϖ}*s.A-(f.g+r.θ)*s.N⟩:G.DepTight T.dep (T.ι →
              ℤ)) = _
        rw [hz]
        congr 1
        ring
      rw [e1, div_le_iff₀ hc]
      exact h1.trans (by linarith)
    liouville := fun r hr x x' hx hx' _ _ hw hβ hCutEqMin => by
      obtain ⟨hω, -⟩ := hOneBd44 r hr
      have hw':saMvP2 (x.map polyA)+saMvP2 (x'.map polyA) ≤ K.Q := by
        rw [PPM.WittGeo.atomSupEq, PPM.WittGeo.atomSupEq, hQ]
        omega
      have hEval_5: ∀ l, r.ω l ≠ T.τ l → evalNe3 a.q a.natural13 y e r.z l = 0 :=
          fun l hl => by
        rcases hvAux.wt r hr l with h1 | ⟨-, h0⟩
        · exact absurd h1 hl
        · simp only [evalNe3, h0, zero_mul]
      have hL := V.logLeLevel hU hs (evalNe3 a.q a.natural13 y e r.z) r.ω (r.γ*s.N)
          (x.map polyA)
        (x'.map polyA) (hadm r.z) (rules11 r hr) hω hEval_5 (hSmCarrier hx) (hSmCarrier hx') hw'
        (fun β => by rw [sm6.eval17, ← hzeroA]; exact hβ β)
        (by rw [sm6.eval17, sm6.eval17, ← hzeroA]; exact hCutEqMin)
      rw [sm6.eval17, sm6.eval17] at hL
      have hcop:Pairwise fun i j:Fin r.pl.length =>
          Nat.Coprime (y r.z r.pl[i].ϖ).natAbs (y r.z r.pl[j].ϖ).natAbs :=
              by
        intro i j hij
        have hAevalEqPow := (hvAux.mvPIffVal r hr).2
        rcases lt_or_gt_of_ne hij with h1 | h1
        · exact Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 hAevalEqPow i j i.2 j.2 h1)
        · exact Nat.Coprime.symm
            (Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 hAevalEqPow j i j.2 i.2 h1))
      have h6Aux := (PrimesStep.sumBd.logFactorization2 A d a.q _ _ (injectiveWord x) (injectiveWord x')).2.2 (Fin
          r.pl.length)
        (fun i => (y r.z r.pl[i].ϖ).natAbs) (fun i => r.pl[i].g*s.N*K.level5)
        (fun i => hexpAux r hr _ (List.getElem_mem i.2)) (fun i => hPrimeNatAbs r hr _ (List.getElem_mem i.2))
        hcop
      simp only [← log17] at h6Aux
      have key := sumBd233 (κ := Fin r.pl.length)
          (fun i => Arithmetic.intHt (y r.z r.pl[i].ϖ))
        (fun i => AtomNonneg.logFactorization2 A (y r.z r.pl[i].ϖ).natAbs (r.pl[i].g*s.N*K.level5)
          (x.eval fun b => V.sub29 (polyA b)) (x'.eval fun b => V.sub29 (polyA b)))
        (fun i => r.pl[i].g*s.N) hU.levelPos hU.valPos3
        (R := RLat.rel (x.eval fun b => V.sub29 (polyA b))
          (x'.eval fun b => V.sub29 (polyA b)))
        h6Aux hL (ε := 1/(1200*(m:ℝ)^6)) (by linarith only [hErrBd, hε])
      rw [← sum250, ← sum250]
      exact key }, fun x => congrArg RLat.val (sm6.eval17 V.sub29 polyA x).symm⟩
end ExpBd.PrLevels
end
end

/- P.M61457 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.PrLevels
open APF APF.Ultralimits RMA Arithmetic
open Arithmetic.G (InrD mat2)
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
  {K:LevelLevel d n} {dep:ι → ℕ} {τ:ι → ℝ≥0}
omit [DecidableEq ι] in
/-- 构造InjTop所需见证 -/
private theorem depGtInr3 (hs:DepCardDep K dep τ) :
    InjTop (fun β:InrD dep => matDep6 K dep τ (β, false))
      fun β => (.inr (β, true):DepCarrierCarrier K dep) :=
  ⟨fun _ _ e => congrArg Prod.fst (injDep hs e),
    fun β β' => depNeInr2 (K := K) β β' (dep29 K τ (G.InrD.submatId β))⟩
omit [DecidableEq ι] in
/-- 逐点证核对函数与dep32相等 -/
private theorem depE29 (hs:DepCardDep K dep τ) (ω:ι → ℝ≥0) (β:InrD dep)
    (hω:ω (G.InrD.submatId β) = τ (G.InrD.submatId β)) :
    (fun j => (dep32 K dep τ+dep72 K dep τ ω) (matDep6 K dep τ (β, false), j)) =
      fun j => (dep32 K dep τ+dep72 K dep τ ω) (.inr (β, true), j) := by
  funext j
  simp only [Pi.add_apply, depEqDep2 hs, (depEqZero10 ω).1]
  simp [dep32, dep72, matDep8, hω]
namespace Val4
variable {R:DepDep K dep τ} {q:Nat.Primes} {m:ℕ}
set_option maxRecDepth 4096 in
/-- 分类时用积控制对数 -/
theorem logLeLogRk (h:K.AddLevel) (hs:DepCardDep K dep τ)
    (hg:Val4 R q m) (ω:ι → ℝ≥0) (z:ι → ℤ) (g:sgEquiv) (hz: ∀ l, ω l ≠ τ l → z l = 0)
    (hoff:ExpBdH (sm91 g R.Z) (sm211 (dep52 K dep τ z) R.Z) K.π) :
    Real.log (q:ℕ)*dist (g • R.dep68 q m ω) (R.dep68 q m ω) ≤
      K.logRk3 10*K.J := by
  have hZeroLe := h.oneLeLogRk (i := 60) (by norm_num)
  have hQ (j:ℕ):100 ≤ K.Q^(j+1) := by
    simpa using h.powBd56 (i := 0) (j := j+1) j.succ_pos
  have hw := R.dep9.succBoxMem h (R.depA16 ω) (le_trans (by norm_num) (hQ 59))
  have hEvalEqZero := (hw.smul h g R.hElimGt.1).valEMem (i := 99) h hoff
  have hDep_4 := (LevelLevel.levelIff2 _ _ _ _ _ _ _
    (depGtInr3 hs) fun β => ?_).1 hEvalEqZero
  · have hfam := (LevelLevel.level3 h (Z' := R.Z) g R.hElimGt (fun x => (depBd10 h x).2)
      (cardBd13 h hs).1).2.1
    have hd := hDep_4.distLevel h hfam hw (by norm_num) (by norm_num)
      (le_trans (by norm_num) (hQ 58))
    have hdist:dist (g • (APF.RMA.box R.y₀ (R.Θ ω))) (APF.RMA.box R.y₀ (R.Θ ω)) ≤ 7*K.logRk3 60 := by
      have := (abs_le.1 hd.1).2
      rw [hd.2.2.2.2, sub_zero] at this
      linarith
    have rules11:dist (g • R.dep68 q m ω) (R.dep68 q m ω) ≤ m*(7*K.logRk3 60) := by
      unfold DepDep.dep68
      rw [← (A.placeEq q g ((m:ℝ≥0) • (APF.RMA.box R.y₀ (R.Θ ω))) 0 L2Pt.o).1]
      refine ((A.pl q).distBd26 _ _).trans ?_
      rw [GsGeo.sgAbsEq, ← GsGeo.arLeftMat, RMA.distE, NNReal.coe_natCast]
      exact mul_le_mul_of_nonneg_left hdist m.cast_nonneg
    have diffExp:0 ≤ Real.log (q:ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hm:m*Real.log (q:ℕ) ≤ K.level2 := hg.hi.trans (sub_le_self _ h.powLeLog.1)
    have hPowEqPow := h.logRkBd (i := 10) (j := 73) (by norm_num)
    calc Real.log (q:ℕ)*dist (g • R.dep68 q m ω) (R.dep68 q m ω)
        ≤ (m*Real.log (q:ℕ))*(7*K.logRk3 60) := by
          nlinarith [mul_le_mul_of_nonneg_left rules11 diffExp]
      _ ≤ K.level2*(7*K.logRk3 60) := by gcongr
      _ = 7*(K.logRk3 73*K.J) := by rw [mul_left_comm, K.logRk2]
      _ ≤ K.logRk3 10*K.J := by nlinarith [h.valPos3, h.logRkPos 73]
  · by_cases hω:ω (G.InrD.submatId β) = τ (G.InrD.submatId β)
    · exact .inr fun l => (congrArg (subMemL · l) (depE29 hs ω β hω)).le
    · exact .inl (hz _ hω)
end Val4
/-- 选取a满足a.IntFrame -/
theorem LevelLevel.BaseMap.exDepBd (h:K.BaseMap) (hs:DepCardDep K dep τ)
    (rkBd7:List (ι → ℝ≥0)) (M:ℤ) (hRkBdBd:rkBd7.length ≤ K.Q) (hM:M ≠ 0)
    (hMle: |(M:ℝ)| ≤ Real.exp (K.Q*K.J)) :
    ∃ a:DepPrimesDep K dep τ, ¬ ((a.q:ℕ):ℤ) ∣ M ∧
      ∀ ω ∈ rkBd7, (∀ l, ω l = τ l ∨ ω l = 0) → a.IntFrame ω := by
  have hu := h.level4
  obtain ⟨R⟩ := h.depA89 hs
  obtain ⟨q, m, hg, hdvd, hclean⟩ := h.valDvdBd hs R rkBd7 M hRkBdBd hM hMle
  obtain ⟨hexpAux, move, homMove, hoff⟩ := hg.relativeGtInl hu hs
  have completionE (β:InrD dep):dep35 K dep (matDep6 K dep τ (β, true))+K.real15 ≤
      dep35 K dep (matDep6 K dep τ (β, false)) := by
    have htop := (oneLePow4 hs (G.InrD.submatId β)).2.1
    have:0 ≤ (dep29 K τ (G.InrD.submatId β):ℝ)*K.level2 := by
      have := hu.valPos36; positivity
    have:0 ≤ K.J/(K.Q:ℝ)^12 := by have := hu.valPos3; positivity
    change K.real15+K.real15 ≤ dep35 K dep (zGtSub K dep β (dep29 K τ (G.InrD.submatId β)))
    rw [depEqAdd β htop]
    linarith [hu.powLeLog.2.2.2.1]
  refine ⟨⟨q, R.iffLinIndepSubm q m, R.fldE, dep35 K dep ∘ matDep6 K dep τ,
    fun l => m*dep29 K τ l, move, hg.mem, ((A.pl q).intgIdL _ 0).2.1, R.depFilter,
    fun _ => depBd10 hu _, completionE, hexpAux, homMove, fun z hz => (hoff z hz).2, hg.levelLevel hu hs,
    hg.fld11 hu hs, hg.fldDep hu hs, hg.fldGt hu hs⟩, hdvd, fun ω hω hτ =>
    ⟨R.dep68 q m ω, ((A.pl q).intgIdL _ 0).2.1, hg.fld15 hu hs ω hτ (hclean ω hω),
      fun z hz eventuallyCurryIff => hg.logLeLogRk hu hs ω z _ eventuallyCurryIff (hoff z hz).1⟩⟩
end ExpBd.PrLevels
end
end

/- P.M39455 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPoly
open APF APF.Ultralimits RMA Arithmetic.E
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2 atomSupEq)
/-- 要求塔常数中M对积的封闭性 -/
def ArPr3 (T:FinRules) (s:PPM.UFRep) (m Q:ℕ) (J:ℝ) (𝒲:List (sm6 (AtomRulesTh.RelativeAt T))):Prop :=
  ∀ M:ℤ, M ≠ 0 → Arithmetic.intHt M ≤ m*J → ∃ q:ℕ, q.Prime ∧ ¬ (q:ℤ) ∣ M ∧ (q:ℝ) ≤ 2*J^10 ∧
    ∀ y e, Arithmetic.E.AdmRules T Q J q y e →
    ∃ L:AtomRulesTh.RelativeAr T s m (fun v l => Arithmetic.intHt (y v l)/J) (35*m^3) (1/(1200*(m:ℝ)^6)),
        ∃ (p:ℕ) (_:Fact p.Prime) (_:NeZero p) (W:ResGeo.ResGG p) (ζ:Ultralimits.BotCases W T.n) (σ:ℝ)
          (E:G.mat2 T.dep → ResGeo.MSS → ZMod (p^T.n)), ¬ (p:ℤ) ∣ q*M ∧ PPM.ValMvP ζ (σ^2) ∧
          ResGeo.LocU (fun ω α => E α ω) ∧ (m:ℝ) ≤ σ ∧ σ^3 ≤ p ∧
          ∀ y':T.V → T.ι → ℤ, (∀ v, Arithmetic.E.ZMODH q ((p:ℤ)^T.n) (y v) (e v) (y' v)) →
            L.DepAll2 T 𝒲 ζ σ E fun v l => ((y' v l:ℤ):ZMod (p^T.n))
variable {A:AGG} {d:ArakDeg A} {T:FinRules} {s:PPM.UFRep} {m Q':ℕ} {𝒲:List (sm6 (AtomRulesTh.RelativeAt T))}
/-- 推出ArPr3 T s m Q' K.J 𝒲 -/
theorem filterAr2 (K:ExpBd.PrLevels.LevelLevel d T.n) (hK:K.BaseMap) (hT:AtomRulesTh.OrderHypotheses T s m) (hQ:K.Q = 100*m^3)
    (hQ':K.Q^12 ≤ Q') (hw: ∀ x ∈ 𝒲, x.ForAllA (AtomRulesTh.RelativeAt.SrLam T m)) (hsum:(𝒲.map saMvP2).sum ≤ 35*m^3) :
    ArPr3 T s m Q' K.J 𝒲 := by
  have hN:K.AddLevel := hK.level4
  obtain ⟨hsh, hlen, -⟩ := ExpBd.PrLevels.depEqMul (K := K) (explBds69 hT) hQ
  have hm1:1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h0 => by
    have := hT.subsetAdjoinInlMem
    norm_num [h0] at this
  have hMLeMid:m ≤ K.Q :=
    hQ ▸ (Nat.le_self_pow three_ne_zero m).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  intro M hM hlpAux
  have hMatDistinct: |(M:ℝ)| ≤ Real.exp (K.Q*K.J) := (ExpBd.expBd17 hlpAux).trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hMLeMid) hN.valPos3.le))
  obtain ⟨a, haM, rules11⟩ := hK.exDepBd hsh (T.rules.map (·.ω)) M
    (by rwa [List.length_map]) hM hMatDistinct
  refine ⟨a.q, a.q.2, haM, (hN.logPos a.q a.mem).2, fun y e hy => ?_⟩
  obtain ⟨hle, hadm, -, -⟩ := ExpBd.PrLevels.evalNeEqSmall T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := a.idealLevel hK hsh
  obtain ⟨L, hL⟩ := V.smEqEvalNe T s m Q' y e hK (explBds69 hT) hQ hQ' hy fun r hr =>
    rules11 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  refine ⟨carrierVal L, ?_⟩
  let g:AtomRulesTh.RelativeAt T → G.DepTight T.dep (T.ι → ℤ) :=
    G.DepTight.map fun v:AtomRulesTh.Pt T => ExpBd.PrLevels.evalNe3 a.q a.natural13 y e v.1
  have hok: ∀ x ∈ 𝒲.map (·.map g), x.ForAllA a.Dep24 := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact sm6.ForAllA.accCard (q := fun i => a.Dep24 (g i)) (fun i hi => (sm6.atomIff _ _).2 hi)
      ((hw x₀ hx₀).mono fun i hi => ⟨hadm i.y.1, hi.1, hi.2.1⟩)
  have htLeRk:((𝒲.map (·.map g)).map saMvP2).sum ≤ K.Q := by
    simp only [List.map_map, Function.comp_def, atomSupEq, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, hPW, real31, hPowBd76, E, hE, hred⟩ :=
    V.zModMem8 hN hsh (𝒲.map (·.map g)) M hok htLeRk hM hMatDistinct
  have:Fact (P:ℕ).Prime := ⟨P.2⟩
  have:NeZero (P:ℕ) := ⟨P.2.ne_zero⟩
  have:NeZero ((P:ℕ)^T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit:IsUnit ((a.q:ℕ):ZMod ((P:ℕ)^T.n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes a.q.2 P.2).2 fun hq => real31 (Subtype.ext hq.symm)
  have hσ := hN.levelLeLevel
  refine ⟨P, inferInstance, inferInstance, A.res P, K.level.hResE P, K.level5,
    ExpBd.PrLevels.matDep9 a.q a.natural13 0 E, ?_, ?_,
    ExpBd.PrLevels.depModGt a.natural13 0 E hunit hE, ?_, ?_, ?_⟩
  · intro hdvd
    rcases (Nat.prime_iff_prime_int.1 P.2).dvd_or_dvd hdvd with hd | hd
    · exact real31 <| Subtype.ext <|
        (Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 hd)
    · exact hPowBd76 hd
  · rw [hN.levelE2]
    exact K.level.isExact P hPW
  · have h2:100*(K.Q:ℝ) ≤ K.levelLam := by
      simpa using (hN.powBd37 (i := 1) (j := 60) (by norm_num)).trans hN.hPowLeLevelLam
    have h1:(m:ℝ) ≤ K.Q := by exact_mod_cast hMLeMid
    linarith [hσ.1, hN.starPos]
  · calc K.level5^3 ≤ K.levelLam^3 :=
          pow_le_pow_left₀ hN.levelPos.le (by linarith [hσ.2, hN.levelLamPos]) 3
      _ ≤ _ := (hN.logPos P hPW).1
  · intro y' hy' x hx
    have hpowA: ∀ {N k e:ℕ} {z z':ℤ}, e ≤ k → (a.q:ℤ)^e*z' ≡ z [ZMOD (N:ℤ)] →
        ((a.q:ℕ):ZMod N)^k*((z':ℤ):ZMod N) =
          ((z*((a.q:ℕ):ℤ)^(k-e):ℤ):ZMod N) := by
      intro N k e z z' he h
      have h₂ := (ZMod.intCast_eq_intCast_iff _ _ N).2 h
      push_cast at h₂ ⊢
      rw [← Nat.sub_add_cancel he, pow_add, mul_assoc, h₂, Nat.add_sub_cancel, mul_comm]
    have hfr: ∀ v, G.rkE T.dep (fun l => ((y' v l:ℤ):ZMod ((P:ℕ)^T.n)))
        (ExpBd.PrLevels.matDep9 a.q a.natural13 0 E) =
          ExpBd.PrLevels.matDep9 a.q a.natural13 (ExpBd.PrLevels.evalNe3 a.q a.natural13 y e v) E :=
      fun v => ExpBd.PrLevels.rk17 a.natural13 _ E hunit _ fun l =>
        hpowA (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3:(6:ℝ)/(K.Q:ℝ)^4 ≤ 1/(1200*(m:ℝ)^6) := by
      have negYA:(K.Q:ℝ) = 100*(m:ℝ)^3 := by exact_mod_cast hQ
      have real44:(1:ℝ) ≤ (m:ℝ)^6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.powBd3 4) (by positivity), negYA]
      nlinarith [mul_le_mul_of_nonneg_left real44 (by positivity:(0:ℝ) ≤ (m:ℝ)^6)]
    have hb := (hred _ (List.mem_map.2 ⟨x, hx, rfl⟩)).trans
      (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    have h2:(x.map g).eval (fun i => a.primesMat i.y i.s i.t (i.β*K.level5) P E) =
        (x.map (G.DepTight.map fun v:AtomRulesTh.Pt T =>
            fun l => ((y' v.1 l:ℤ):ZMod ((P:ℕ)^T.n)))).eval
          (G.prodGt2 (K.level.hResE P) (ExpBd.PrLevels.matDep9 a.q a.natural13 0 E) K.level5) := by
      rw [sm6.eval17, sm6.eval17]
      congr 1
      funext i
      exact congrArg
          (fun F => (K.level.hResE P F (G.wt T.dep i.s i.t)).step (i.β*K.level5))
        (hfr i.y.1).symm
    rw [atomSupEq] at hb
    have hL':RLat.val (x.eval (carrierVal L).val) =
        RLat.val ((x.map g).eval V.sub29) := hL x
    rwa [hL', ← h2]
/-- 按定义得ArPr3 T s m Q' J 𝒲 -/
theorem filterAr {S:ExpBd.PrLog d T.n} {b C:ℕ} {J t:ℝ} (pre:ExpBd.PrLevels.NumLevel S b C J t (100*m^3))
    (hT:AtomRulesTh.OrderHypotheses T s m) (tol:(100*m^3)^12 ≤ Q') (hw: ∀ x ∈ 𝒲, x.ForAllA (AtomRulesTh.RelativeAt.SrLam T m))
    (hsum:(𝒲.map saMvP2).sum ≤ 35*m^3):ArPr3 T s m Q' J 𝒲 :=
  filterAr2 (ExpBd.PrLevels.level6 S b J t (100*m^3))
    ⟨pre.level4, pre.level7, pre.level9, pre.level10⟩
    hT rfl tol hw hsum
end Arithmetic.AbcPoly
end
end

/- P.M24522 -/
section
noncomputable section
namespace Arithmetic.AbcPoly
open APF E
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 归纳时用和控制(l.map X).sum -/
private theorem sumBd70 {α:Type} (l:List α) (X Y:α → ℝ) (c:ℝ)
    (h: ∀ f ∈ l, X f ≤ Y f+c):(l.map X).sum ≤ (l.map Y).sum+l.length*c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith
/-- 分情形得x≤l.sum -/
private theorem sumBd68: ∀ (l:List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (sumBd68 l x hx).trans (Nat.le_add_left _ _)
/-- 推出(l.map c).sum≤(l.map b).sum -/
private theorem sumBd67 {α:Type} (c b:α → ℕ) :
    ∀ (l:List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (sumBd67 c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
/-- 用(l.map b).sum控制和 -/
private theorem flatLeSum {α β:Type} (g:α → List β) (c:β → ℕ) (b:α → ℕ) :
    ∀ (l:List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (flatLeSum g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
/-- 对l归纳，把和化为积 -/
private theorem sum193 {α:Type} (l:List α) (u:α → ℝ) (N:ℝ) :
    (l.map fun f => u f*N).sum = (l.map u).sum*N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]
/-- 通过flatMap构造smAt -/
def smAt (T:FinRules) (maxE:T.V → ℝ) (s:UFRep):List (sm6 (AtomRulesTh.RelativeAt T)) := T.rules.flatMap fun r =>
  AtomRulesTh.up T s true (srcStrictBd maxE r) :: (AtomRulesTh.up T s true (srcStrictBd maxE r) ⊓ AtomRulesTh.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [AtomRulesTh.up T s true (srcStrictBd maxE r) ⊓ AtomRulesTh.up T s false f.P, AtomRulesTh.up T s true (srcStrictBd maxE r) ⊓ AtomRulesTh.up T s true (.atom (.t r.z {f.ϖ} r.θ))]
variable {T:FinRules} {maxE:T.V → ℝ} {s:UFRep} {m:ℕ}
/-- 构造ruleA的见证 -/
theorem ruleA (h:AtomRulesTh.OrderHypotheses T s m) (hl: ∀ r ∈ T.rules, 0 ≤ maxE r.z ∧ maxE r.z ≤ T.k) {r:SmRules T.ι T.V}
    (hr:r ∈ T.rules):(IhCases.t r.z r.T (maxE r.z):IhCases T.ι T.V).SrLam T.k :=
  ⟨(show (IhCases.t r.z r.T r.θ:IhCases T.ι T.V).SrLam T.k from (h.wf.rule r hr).1).1, hl r hr⟩
/-- 由srcStrictBd推得forLeRules -/
theorem forLeRules (h:AtomRulesTh.OrderHypotheses T s m) (hl: ∀ r ∈ T.rules, 0 ≤ maxE r.z ∧ maxE r.z ≤ T.k) :
    (∀ x ∈ smAt T maxE s, x.ForAllA (AtomRulesTh.RelativeAt.SrLam T m) ∧ saMvP2 x ≤ 35*m^3) ∧
    ((smAt T maxE s).map saMvP2).sum ≤ 35*m^3 ∧ ∀ r ∈ T.rules, AtomRulesTh.up T s true (srcStrictBd maxE r) ∈ smAt T maxE s ∧
      (AtomRulesTh.up T s true (srcStrictBd maxE r) ⊓ AtomRulesTh.up T s false (r.K T.o)) ∈ smAt T maxE s ∧
      ∀ f ∈ r.pl, (AtomRulesTh.up T s true (srcStrictBd maxE r) ⊓ AtomRulesTh.up T s false f.P) ∈ smAt T maxE s ∧
        (AtomRulesTh.up T s true (srcStrictBd maxE r) ⊓ AtomRulesTh.up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ smAt T maxE s := by
  have hk:T.k ≤ m := h.k
  have hMaxE: ∀ r ∈ T.rules, (AtomRulesTh.up T s true (srcStrictBd maxE r)).ForAllA (AtomRulesTh.RelativeAt.SrLam T m) := fun r hr =>
    (ExpBd.DepSmall.distInr T s m (explBds69 h) r.z r.T _ (ruleA h hl hr)).mono fun _ ha => ha.1
  have hForAll2: ∀ r ∈ T.rules, (AtomRulesTh.up T s false (r.K T.o)).ForAllA (AtomRulesTh.RelativeAt.SrLam T m) := fun r hr =>
    (ExpBd.DepSmall.distMono T s m (explBds69 h) _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have hForAll3: ∀ r ∈ T.rules, ∀ f ∈ r.pl, (AtomRulesTh.up T s false f.P).ForAllA (AtomRulesTh.RelativeAt.SrLam T m) := fun r hr f hf =>
    (ExpBd.DepSmall.distMono T s m (explBds69 h) _ ((ExpBd.DepSmall.ruleUnfold2 T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have hRules_2: ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (AtomRulesTh.up T s true (.atom (.t r.z {f.ϖ} r.θ))).ForAllA (AtomRulesTh.RelativeAt.SrLam T m) := fun r hr f hf =>
    (ExpBd.DepSmall.distInr T s m (explBds69 h) r.z {f.ϖ} r.θ ((ExpBd.DepSmall.ruleHsize T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have hallAux: ∀ x ∈ smAt T maxE s, x.ForAllA (AtomRulesTh.RelativeAt.SrLam T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hMaxE r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxE r hr, hForAll2 r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxE r hr, hForAll3 r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxE r hr, hRules_2 r hr f hf⟩
    · simp at hx
  set c := 7*m^2
  have hupAux: ∀ (b:Bool) x, saMvP2 (AtomRulesTh.up T s b x) ≤ c*saMvP2 x := fun b x => ExpBd.DepSmall.cardOneLePow T s m (explBds69 h) b x
  have hrule: ∀ r ∈ T.rules,
      ((AtomRulesTh.up T s true (srcStrictBd maxE r) :: (AtomRulesTh.up T s true (srcStrictBd maxE r) ⊓ AtomRulesTh.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [AtomRulesTh.up T s true (srcStrictBd maxE r) ⊓ AtomRulesTh.up T s false f.P, AtomRulesTh.up T s true (srcStrictBd maxE r) ⊓ AtomRulesTh.up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          saMvP2).sum ≤ c*(3*saMvP2 (r.K T.o)) := by
    intro r hr
    have hS1:saMvP2 (AtomRulesTh.up T s true (srcStrictBd maxE r)) ≤ c := by simpa [srcStrictBd, saMvP2] using hupAux true (srcStrictBd maxE r)
    have hK := hupAux false (r.K T.o)
    have hplAux:((r.pl.flatMap fun f =>
        [AtomRulesTh.up T s true (srcStrictBd maxE r) ⊓ AtomRulesTh.up T s false f.P, AtomRulesTh.up T s true (srcStrictBd maxE r) ⊓ AtomRulesTh.up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          saMvP2).sum ≤ (r.pl.map fun f => c*(saMvP2 f.P+1+1+1)).sum := by
      refine flatLeSum _ _ _ r.pl fun f _ => ?_
      have h1 := hupAux false f.P
      have h2:saMvP2 (AtomRulesTh.up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [saMvP2] using hupAux true (.atom (.t r.z {f.ϖ} r.θ))
      show saMvP2 (AtomRulesTh.up T s true (srcStrictBd maxE r))+saMvP2 (AtomRulesTh.up T s false f.P) +
        (saMvP2 (AtomRulesTh.up T s true (srcStrictBd maxE r))+saMvP2 (AtomRulesTh.up T s true (.atom (.t r.z {f.ϖ} r.θ)))+0) ≤ _
      nlinarith
    have htLeRk := (ExpBd.DepSmall.ruleUnfold2 T h.wf r hr).1
    have htwo:(r.pl.map fun f => saMvP2 f.P+1+1+1).sum ≤ (r.pl.map fun f => 2*(saMvP2 f.P+1)).sum :=
      sumBd67 _ _ r.pl fun f _ => by
        have := APF.PPM.WittGeo.oneBd17 f.P
        omega
    rw [List.sum_map_mul_left] at hplAux htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2:c*saMvP2 (r.K T.o) = c+c*(r.pl.map fun f => saMvP2 f.P+1).sum := by rw [htLeRk]; ring
    have e0:saMvP2 (AtomRulesTh.up T s true (srcStrictBd maxE r) ⊓ AtomRulesTh.up T s false (r.K T.o)) =
        saMvP2 (AtomRulesTh.up T s true (srcStrictBd maxE r))+saMvP2 (AtomRulesTh.up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have coeff52:((smAt T maxE s).map saMvP2).sum ≤ 35*m^3 := by
    have h1 := flatLeSum _ saMvP2 (fun r => c*(3*saMvP2 (r.K T.o))) T.rules hrule
    have h2:(T.rules.map fun r => c*(3*saMvP2 (r.K T.o))).sum = c*3*(T.rules.map fun r => saMvP2 (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((smAt T maxE s).map saMvP2).sum ≤ c*3*(T.rules.map fun r => saMvP2 (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7*m^2*3*m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35*m^3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨hallAux x hx, (sumBd68 _ _ (List.mem_map_of_mem hx)).trans coeff52⟩, coeff52, ?_⟩
  intro r hr
  have mem: ∀ x, x ∈ (AtomRulesTh.up T s true (srcStrictBd maxE r) :: (AtomRulesTh.up T s true (srcStrictBd maxE r) ⊓ AtomRulesTh.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [AtomRulesTh.up T s true (srcStrictBd maxE r) ⊓ AtomRulesTh.up T s false f.P, AtomRulesTh.up T s true (srcStrictBd maxE r) ⊓ AtomRulesTh.up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ smAt T maxE s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
section
variable {dp:T.V → T.ι → ℝ} {w:ℕ} {ε:ℝ} (L:AtomRulesTh.RelativeAr T s m dp w ε)
/-- 用和控制L.ixA -/
theorem maxIdealIff3 (hH:AtomRulesTh.OrderHypotheses T s m) (hε:0 ≤ ε) (hw:14*m^3 ≤ w) {r:SmRules T.ι T.V} (hr:r ∈ T.rules)
    {f:MatAct T.ι T.V} (hf:f ∈ r.pl) (S:L.𝔏) :
    L.ixA r f S (L.ev T false (r.K T.o)) ≤ dp r.z f.ϖ*(f.g*s.N)*(RLat.rel S (L.ev T false f.P) +
      RLat.rel S (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))+10*w*ε := by
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g+r.θ)))
  set aevalMemSubmodule_2 := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ*(f.g*s.N)
  obtain ⟨-, hRuleUnfold⟩ := ExpBd.DepSmall.ruleUnfold2 T hH.wf r hr
  obtain ⟨hMat10, hRules_4⟩ := hRuleUnfold f hf
  have hLeRfl9:saMvP2 f.P ≤ T.k := ((ExpBd.DepSmall.ruleHsize T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have hRules := ExpBd.DepSmall.distMono T s m (explBds69 hH) f.P hMat10
  have hAtomE := ExpBd.DepSmall.distMono T s m (explBds69 hH) (.atom (.t T.o {f.ϖ} (f.g+r.θ))) ⟨hRules_4, hH.wf.zero⟩
  have hm:1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have htLeRk:saMvP2 (AtomRulesTh.up T s false f.P)+saMvP2 (AtomRulesTh.up T s false (.atom (.t T.o {f.ϖ} (f.g+r.θ)))) ≤ w := by
    have h1 := ExpBd.DepSmall.cardOneLePow T s m (explBds69 hH) false f.P
    have h2 := ExpBd.DepSmall.cardOneLePow T s m (explBds69 hH) false (.atom (.t T.o {f.ϖ} (f.g+r.θ)))
    have h3:saMvP2 (sm6.atom (IhCases.t T.o {f.ϖ} (f.g+r.θ)):sm6 (IhCases T.ι T.V)) = 1 := rfl
    have h4:7*m^2*saMvP2 f.P ≤ 7*m^2*m := Nat.mul_le_mul_left _ (hLeRfl9.trans hH.k)
    have h5:7*m^2*1 ≤ 7*m^2*m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7*m^2*saMvP2 f.P+7*m^2*1 := Nat.add_le_add h1 h2
      _ ≤ 7*m^2*m+7*m^2*m := Nat.add_le_add h4 h5
      _ = 14*m^3 := by ring
      _ ≤ w := hw
  have e1 := L.addBd25 r hr f hf S (P ⊓ O) K
  have e2 := L.finBd2 r hr f hf (P ⊓ O) K
  have hVal4:P ⊓ O ≤ K := (ExpBd.DepSmall.atomLeEval T s L.val r).2 f hf
  rw [show RLat.rel (P ⊓ O) K = 0 by simp [RLat.rel, inf_eq_left.mpr hVal4], mul_zero] at e2
  have e3A := L.valLeAdd r hr f hf (AtomRulesTh.up T s false f.P) (AtomRulesTh.up T s false (.atom (.t T.o {f.ϖ} (f.g+r.θ)))) S
  have e4 := L.addBd25 r hr f hf S aevalMemSubmodule_2 O
  have e5 := L.finBd2 r hr f hf S P
  have e6 := L.finBd2 r hr f hf S aevalMemSubmodule_2
  have e7A:L.ixA r f aevalMemSubmodule_2 O ≤ 7*w*ε :=
    (expBd85 L).atomLeMul (explBds69 hH) hε hw r hr f hf
  have e8:L.io P O ≤ 3*w*ε := (expBd85 L).evalLeMul3 hε none _ _ hRules hAtomE htLeRk
  change L.ixA r f S (P ⊓ O) ≤ L.ixA r f S P+L.ixA r f S O+L.io P O at e3A
  change L.io P O ≤ 3*w*ε at e8
  change L.ixA r f S K ≤ c*(RLat.rel S P+RLat.rel S aevalMemSubmodule_2)+10*w*ε
  rw [mul_add]
  linarith
/-- 用和控制积 -/
theorem sumLeRel (hH:AtomRulesTh.OrderHypotheses T s m) (hl: ∀ r ∈ T.rules, 0 ≤ maxE r.z ∧ maxE r.z ≤ T.k) (hε:0 ≤ ε) (hw:14*m^3 ≤ w)
    {r:SmRules T.ι T.V} (hr:r ∈ T.rules) :
    ((r.pl.map fun f => dp r.z f.ϖ*f.g).sum-r.γ)*RLat.rel (L.ev T true (srcStrictBd maxE r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => dp r.z f.ϖ*f.g*(RLat.rel (L.ev T true (srcStrictBd maxE r)) (L.ev T false f.P) +
        RLat.rel (L.ev T true (srcStrictBd maxE r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum +
        14*(m:ℝ)*(w:ℝ)*ε/s.N := by
  obtain ⟨-, -, hKBd3, -, -, hlen, -⟩ := ExpBd.DepSmall.ruleHsize T hH.wf T.k le_rfl r hr
  have hN := s.valPos7
  have hm1:(1:ℝ) ≤ m := by
    have h1 := hH.subsetAdjoinInlMem
    have h2 := hH.N
    have h0:(0:ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have hABd:1 ≤ m := by exact_mod_cast hm1
  have injRingHom := hH.k
  have hForAll4:(AtomRulesTh.up T s true (srcStrictBd maxE r)).ForAllA (fun a => AtomRulesTh.RelativeAt.SrLam T m a ∧ AtomRulesTh.RelativeAt.relativeAt2 T (some r.z) a) :=
    ExpBd.DepSmall.distInr T s m (explBds69 hH) r.z r.T _ (ruleA hH hl hr)
  have hForAll:(AtomRulesTh.up T s false (r.K T.o)).ForAllA (fun a => AtomRulesTh.RelativeAt.SrLam T m a ∧ AtomRulesTh.RelativeAt.relativeAt2 T none a) :=
    ExpBd.DepSmall.distMono T s m (explBds69 hH) (r.K T.o) (hH.wf.rule r hr).2.1
  have hPowEqBy_10:saMvP2 (AtomRulesTh.up T s true (srcStrictBd maxE r)) ≤ 7*m^2 := by
    have h1:saMvP2 (AtomRulesTh.up T s true (srcStrictBd maxE r)) ≤ 7*m^2*saMvP2 (srcStrictBd maxE r) :=
      ExpBd.DepSmall.cardOneLePow T s m (explBds69 hH) true (srcStrictBd maxE r)
    simpa [srcStrictBd, saMvP2] using h1
  have hPowEqBy_9:saMvP2 (AtomRulesTh.up T s false (r.K T.o)) ≤ 7*m^3 := by
    have h1 := ExpBd.DepSmall.cardOneLePow T s m (explBds69 hH) false (r.K T.o)
    have h2:saMvP2 (r.K T.o) ≤ m := hKBd3.trans injRingHom
    calc saMvP2 (AtomRulesTh.up T s false (r.K T.o)) ≤ 7*m^2*saMvP2 (r.K T.o) := h1
      _ ≤ 7*m^2*m := Nat.mul_le_mul_left _ h2
      _ = 7*m^3 := by ring
  have hMaxEqDivEqOneIffEq:m^2 ≤ m^3 := Nat.pow_le_pow_right hABd (by norm_num)
  have htLeRk:saMvP2 (AtomRulesTh.up T s true (srcStrictBd maxE r))+saMvP2 (AtomRulesTh.up T s false (r.K T.o)) ≤ w := by omega
  have hCutEqMin:((AtomRulesTh.up T s true (srcStrictBd maxE r)).eval L.val ⊔ (AtomRulesTh.up T s false (r.K T.o)).eval L.val) ⊓
      L.val (G.UFRep.evRange T.dep s r.ω r.γ) ≤ (AtomRulesTh.up T s false (r.K T.o)).eval L.val := by
    have hc:((G.UFRep.M T.dep s:sm6 (AtomRulesTh.RelativeAt T)).eval L.val ⊓ L.val (G.UFRep.evRange T.dep s r.ω r.γ)) ⊔
        (G.UFRep.psIdl T.dep s:sm6 (AtomRulesTh.RelativeAt T)).eval L.val ≤ (AtomRulesTh.up T s false (r.K T.o)).eval L.val :=
      (ExpBd.DepSmall.atomLeEval T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (ExpBd.DepSmall.evalLeDep T s L.val true (srcStrictBd maxE r)) (ExpBd.DepSmall.evalLeDep T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have sig8:((r.pl.map fun f => dp r.z f.ϖ*(f.g*s.N)).sum-r.γ*s.N) *
      RLat.rel (L.ev T true (srcStrictBd maxE r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.ixA r f (L.ev T true (srcStrictBd maxE r)) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true (srcStrictBd maxE r))-L.Ψ none (L.ev T false (r.K T.o))+ε :=
    L.bLeFinrank r hr _ _ (hForAll4.mono fun _ h => h.1) (hForAll.mono fun _ h => h.1) (hForAll4.mono fun _ h => h.2)
      (hForAll.mono fun _ h => h.2) htLeRk
      (fun β => (ExpBd.DepSmall.evalLeDep T s L.val true (srcStrictBd maxE r)).trans (ExpBd.DepSmall.depLeSingle T s L.val β)) hCutEqMin
  have hTS: -((3*(saMvP2 (AtomRulesTh.up T s true (srcStrictBd maxE r)):ℝ)-2)*ε) ≤ L.Ψ (some r.z) (L.ev T true (srcStrictBd maxE r)) :=
    (expBd85 L).mulLeSlope (some r.z) _ hForAll4 ((Nat.le_add_right _ _).trans htLeRk)
  have hTK: -((3*(saMvP2 (AtomRulesTh.up T s false (r.K T.o)):ℝ)-2)*ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    (expBd85 L).mulLeSlope none _ hForAll ((Nat.le_add_left _ _).trans htLeRk)
  have hAdd67:(saMvP2 (AtomRulesTh.up T s true (srcStrictBd maxE r)):ℝ)+saMvP2 (AtomRulesTh.up T s false (r.K T.o)) ≤ w := by exact_mod_cast htLeRk
  have equationA: -L.Ψ (some r.z) (L.ev T true (srcStrictBd maxE r))-L.Ψ none (L.ev T false (r.K T.o))+ε ≤ 3*w*ε := by
    have := mul_le_mul_of_nonneg_right hAdd67 hε
    nlinarith
  have hSumBd3:(r.pl.map fun f => L.ixA r f (L.ev T true (srcStrictBd maxE r)) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ*f.g*(RLat.rel (L.ev T true (srcStrictBd maxE r)) (L.ev T false f.P) +
        RLat.rel (L.ev T true (srcStrictBd maxE r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum*s.N +
      r.pl.length*(10*w*ε) := by
    have h := sumBd70 r.pl (fun f => L.ixA r f (L.ev T true (srcStrictBd maxE r)) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ*f.g*(RLat.rel (L.ev T true (srcStrictBd maxE r)) (L.ev T false f.P) +
        RLat.rel (L.ev T true (srcStrictBd maxE r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))*s.N) (10*w*ε) fun f hf => by
        have := maxIdealIff3 L hH hε hw hr hf (L.ev T true (srcStrictBd maxE r))
        linarith
    rwa [sum193] at h
  have hC:(r.pl.map fun f => dp r.z f.ϖ*(f.g*s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ*f.g).sum*s.N := by
    simp only [← mul_assoc]
    exact sum193 _ _ _
  rw [hC] at sig8
  have hToNatEqAdd:(r.pl.length:ℝ) ≤ m := by exact_mod_cast hlen.trans injRingHom
  have hwe:0 ≤ (w:ℝ)*ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hMulEqBy_39:(r.pl.length:ℝ)*(10*w*ε) ≤ 10*m*w*ε := by
    have := mul_le_mul_of_nonneg_right hToNatEqAdd hwe
    nlinarith
  have h3:3*(w:ℝ)*ε ≤ 4*m*w*ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have hdivAux:s.N*(14*(m:ℝ)*(w:ℝ)*ε/s.N) = 14*(m:ℝ)*(w:ℝ)*ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, hdivAux]
  have hrw:s.N*(((r.pl.map fun f => dp r.z f.ϖ*f.g).sum-r.γ) *
      RLat.rel (L.ev T true (srcStrictBd maxE r)) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ*f.g).sum*s.N-r.γ*s.N) *
      RLat.rel (L.ev T true (srcStrictBd maxE r)) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith
/-- 用2*(w*ε)控制两项之差 -/
theorem relLeAdd2 {𝒲:List (sm6 (AtomRulesTh.RelativeAt T))} (hε:0 ≤ ε) (hw: ∀ x ∈ 𝒲, saMvP2 x ≤ w) {p:ℕ} [Fact p.Prime]
    [NeZero p] {W:ResGeo.ResGG p} (ζ:Ultralimits.BotCases W T.n) (σ:ℝ)
    (E:G.mat2 T.dep → ResGeo.MSS → ZMod (p^T.n)) (y':T.V → T.ι → ℤ)
    (hy: ∀ l, ((y' T.o l:ℤ):ZMod (p^T.n)) = 0)
    (hRed:L.DepAll2 T 𝒲 ζ σ E (fun v l => ((y' v l:ℤ):ZMod (p^T.n))))
    (b b':Bool) (u u':sm6 (IhCases T.ι T.V)) (h₁:AtomRulesTh.up T s b u ∈ 𝒲) (h₂:(AtomRulesTh.up T s b u ⊓ AtomRulesTh.up T s b' u') ∈ 𝒲) :
    |RLat.rel (L.ev T b u) (L.ev T b' u')-RLat.rel (G.sub4 s ζ E σ y' u) (G.sub4 s ζ E σ y' u')| ≤
      2*(w*ε) := by
  have htLeRk: ∀ x ∈ 𝒲, (saMvP2 x:ℝ)*ε ≤ w*ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw x hx) hε
  have e₁ := le_trans (hRed _ h₁) (htLeRk _ h₁)
  have e₂ := le_trans (hRed _ h₂) (htLeRk _ h₂)
  rw [ExpBd.DepSmall.zMod158 T s p W ζ σ E y' hy b u, ExpBd.DepSmall.zMod158 T s p W ζ σ E y' hy b' u']
  exact le_of_le_of_eq (ExpBd.relAbsLe (L.ev T b u) (L.ev T b' u') _ _ (w*ε) (w*ε) e₁ e₂) (two_mul _).symm
end
/-- 改写得PrNeZero39 T maxE s m Q J -/
theorem max55 {Q:ℕ} {J:ℝ} (hH:AtomRulesTh.OrderHypotheses T s m) (hl: ∀ r ∈ T.rules, 0 ≤ maxE r.z ∧ maxE r.z ≤ T.k)
    (hJ0Aux:0 ≤ J) (hF:ArPr3 T s m Q J (smAt T maxE s)):PrNeZero39 T maxE s m Q J := by
  have hT := hH.wf
  intro M hM hMJ
  obtain ⟨q, hq, hMBd, hq2Aux, hqyAux⟩ := hF M hM hMJ
  have hIdealEqBy:0 < J := ExpBd.jPos hq hJ0Aux hq2Aux
  refine ⟨q, hq, hMBd, hq2Aux, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := hqyAux y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvP, hEx, hU, hMinpoly5, hCardEqLeAddRight, hred⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvP, hEx, hU, hMinpoly5, hCardEqLeAddRight, fun y' hy' => ?_⟩
  have h0 := ExpBd.DepSmall.zEqZero2 T _ J q y e p y' hT hV hy'
  obtain ⟨hallAux, -, hmem⟩ := forLeRules hH hl
  have key := relLeAdd2 L (by positivity) (fun x hx => (hallAux x hx).2) ζ σ E y' h0 (hred y' hy')
  have hdpAux := ExpBd.DepSmall.arNonneg3 T _ J q y e hT hIdealEqBy hV
  have hk:1 ≤ T.k := hT.card.2.2
  intro r hr
  have hrule := sumLeRel L hH hl (by positivity) (by omega) hr
  obtain ⟨-, -, -, hValueNonneg_24, hKBd4, hlen, hplAux⟩ := ExpBd.DepSmall.ruleHsize T hT T.k le_rfl r hr
  have hc: ∀ f ∈ r.pl, 0 ≤ Arithmetic.intHt (y r.z f.ϖ)/J*f.g ∧ Arithmetic.intHt (y r.z f.ϖ)/J*f.g ≤ T.k := by
    intro f hf
    have h1Aux := hdpAux r hr f hf
    have h2' := hplAux f hf
    refine ⟨mul_nonneg h1Aux.1 h2'.1, ?_⟩
    have := mul_le_mul h1Aux.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨hC0Aux, hC⟩ := ExpBd.sumNonneg3 r.pl (fun f => Arithmetic.intHt (y r.z f.ϖ)/J*f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨m₁, m₂, m₃⟩ := hmem r hr
  have ht := ExpBd.sumBd127 r.pl (fun f => Arithmetic.intHt (y r.z f.ϖ)/J*f.g)
    (fun f => RLat.rel (L.ev T true (srcStrictBd maxE r)) (L.ev T false f.P))
    (fun f => RLat.rel (L.ev T true (srcStrictBd maxE r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => RLat.rel (G.sub4 s ζ E σ y' (srcStrictBd maxE r)) (G.sub4 s ζ E σ y' f.P))
    (fun f => RLat.rel (G.sub4 s ζ E σ y' (srcStrictBd maxE r)) (G.sub4 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (RLat.rel (L.ev T true (srcStrictBd maxE r)) (L.ev T false (r.K T.o)))
    (RLat.rel (G.sub4 s ζ E σ y' (srcStrictBd maxE r)) (G.sub4 s ζ E σ y' (r.K T.o)))
    (14*(m:ℝ)*((35*m^3:ℕ):ℝ)*(1/(1200*(m:ℝ)^6))/s.N)
    (2*(((35*m^3:ℕ):ℝ)*(1/(1200*(m:ℝ)^6)))) (by positivity) (fun f hf => (hc f hf).1)
    (key _ _ _ _ m₁ m₂) (fun f hf => ⟨key _ _ _ _ m₁ (m₃ f hf).1, key _ _ _ _ m₁ (m₃ f hf).2⟩) hrule
  have he := ExpBd.DepSmall.powBd525 T.k m _ r.γ s.N hk hH.k hH.subsetAdjoinInlMem hC0Aux hC hValueNonneg_24 hKBd4
  rw [sub_zero]
  exact ht.trans (add_le_add le_rfl he)
/-- 推出PrNeZero39 T maxE s m Q J -/
theorem preTol {A:AGG} {d:ArakDeg A} {S:ExpBd.PrLog d T.n} {b C Q:ℕ} {J t:ℝ}
    (pre:ExpBd.PrLevels.NumLevel S b C J t (100*m^3)) (hH:AtomRulesTh.OrderHypotheses T s m) (hl: ∀ r ∈ T.rules, 0 ≤ maxE r.z ∧ maxE r.z ≤ T.k)
    (hJ0Aux:0 ≤ J) (tol:(100*m^3)^12 ≤ Q):PrNeZero39 T maxE s m Q J :=
  have ok := forLeRules hH hl
  max55 hH hl hJ0Aux (filterAr pre hH tol (fun x hx => (ok.1 x hx).1) ok.2.1)
end Arithmetic.AbcPoly
end
end

/- P.M58663 -/
section
noncomputable section
namespace ExpBd.PrLevels
open APF Arithmetic Arithmetic.E
/-- 由单调性得8*t^2≤J -/
private theorem powLeJ4 {b:ℕ} {J t:ℝ} (ht:8 ≤ t)
    (hJA:t^(10*(b+30)) ≤ J):8*t^2 ≤ J :=
  calc 8*t^2 ≤ t*t^2 := by gcongr
    _ = t^3 := by ring
    _ ≤ t^(10*(b+30)) := pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ J := hJA
/-- 由单调性得400*Q^14≤t^3 -/
private theorem powBd553 {Q t:ℝ} (hQ:100 ≤ Q) (ht:Q^200 ≤ t) :
    400*Q^14 ≤ t^3 :=
  calc 400*Q^14 ≤ Q^2*Q^14 := by gcongr; nlinarith
    _ = Q^16 := by ring
    _ ≤ (Q^200)^3 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ t^3 := by gcongr
set_option maxRecDepth 4096 in
/-- 由insertRange7推得insertLePow -/
theorem insertLePow {n b C Q:ℕ} {c₀ J t:ℝ} (hbig:LogScale n b C c₀ J t) (hQ:100 ≤ Q)
    (hn:n ≤ Q) (ht:(Q:ℝ)^200 ≤ t) :
    (∀ z ∈ insertRange7 J t Q, t^2 ≤ z ∧ z ≤ 2*J) ∧
      100*(n:ℝ)*(insertRange7 J t Q).card ≤ t^3 := by
  have hQ':(100:ℝ) ≤ Q := by exact_mod_cast hQ
  have elim170:(Q:ℝ) ≤ t := (le_self_pow₀ (by linarith) (by norm_num)).trans ht
  have hJA:8*t^2 ≤ J := powLeJ4 (by linarith) hbig.hPowLeJ_3
  have hJ0Aux:0 ≤ J := by linarith [hbig.hJBound]
  have h12:100 ≤ (Q:ℝ)^12 := hQ'.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h13:100 ≤ (Q:ℝ)^13 := hQ'.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hPowEqDivLeDivOfNonnegLeft:J/(Q:ℝ)^12 ≤ J/100 := div_le_div_of_nonneg_left hJ0Aux (by norm_num) h12
  have hPowEqDivLeDivOfNonnegLeft_2:J/(Q:ℝ)^13 ≤ J/100 := div_le_div_of_nonneg_left hJ0Aux (by norm_num) h13
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [insertRange7, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with rfl | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · have hi':(i:ℝ)*(J/(Q:ℝ)^13) ≤ J+J/(Q:ℝ)^13 :=
        calc (i:ℝ)*(J/(Q:ℝ)^13) ≤ ((Q:ℝ)^13+1)*(J/(Q:ℝ)^13) := by
              gcongr; exact_mod_cast (by omega:i ≤ Q^13+1)
          _ = J+J/(Q:ℝ)^13 := by rw [add_mul, mul_div_cancel₀ _ (by positivity), one_mul]
      have:0 ≤ J/(Q:ℝ)^12 := by positivity
      have:0 ≤ (i:ℝ)*(J/(Q:ℝ)^13) := by positivity
      unfold level11
      constructor <;> nlinarith
  · have hc:(insertRange7 J t Q).card ≤ Q^13+3 := by
      have := (Finset.card_image_le (s := Finset.range (Q^13+2))
        (f := fun i:ℕ => level11 J t Q+i*(J/(Q:ℝ)^13))).trans_eq
        (Finset.card_range _)
      exact (Finset.card_insert_le _ _).trans (by omega)
    have hc':((insertRange7 J t Q).card:ℝ) ≤ 4*(Q:ℝ)^13 :=
      (Nat.cast_le.2 hc).trans (by push_cast; linarith)
    calc 100*(n:ℝ)*(insertRange7 J t Q).card ≤ 100*Q*(4*(Q:ℝ)^13) := by
          gcongr
      _ = 400*(Q:ℝ)^14 := by ring
      _ ≤ t^3 := powBd553 hQ' ht
/-- 验证积满足T.n -/
theorem powBd74 {T:Arithmetic.FinRules} {s:PPM.UFRep} {m:ℕ} (hyp :
    AtomRulesTh.OrderHypotheses T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100*m^3 ∧ T.n ≤ 100*m^3 := by
  have hnm:T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have hm:1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have hn:0 < T.n := let ⟨l⟩ :=
      hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have hMBound:m ≤ m^3 := Nat.le_self_pow (by norm_num) m
  exact ⟨hnm, hn, by omega, by omega⟩
end ExpBd.PrLevels
end
end

/- P.M35315 -/
section
noncomputable section
namespace Arithmetic.AbcPoly
open APF APF.Ultralimits E E.WidthExpThry
/-- 推出PrNeZero39 T maxE s m Q₀ J -/
theorem max39 (scale:LogAr) (hL:LogCard4) {T:FinRules} {maxE:T.V → ℝ}
    {s:PPM.UFRep} {m Q₀:ℕ} {J:ℝ} (hyp:AtomRulesTh.OrderHypotheses T s m) (hl: ∀ r ∈ T.rules, 0 ≤ maxE r.z ∧ maxE r.z ≤ T.k)
    (hJA:ar7 T.n m ≤ J) (inr38:(100*m^3)^12 ≤ Q₀):PrNeZero39 T maxE s m Q₀ J := by
  obtain ⟨finsuppAntidiagIffDegree⟩ := G.nonempty_binaryGaussianModel
  obtain ⟨A⟩ := nonempbinModel finsuppAntidiagIffDegree
  obtain ⟨d⟩ := nonempDeg A
  obtain ⟨-, n0, hQ, hMulLeQ⟩ := ExpBd.PrLevels.powBd74 hyp
  have expE:10^6*(ExpBd.max18 2000 T.n+1)^3 ≤ (100*m^3)^200 := by
    generalize 100*m^3 = Q at hQ hMulLeQ
    have h₁:ExpBd.max18 2000 T.n+1 ≤ Q*Q := le_trans (by unfold ExpBd.max18; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10^6*(ExpBd.max18 2000 T.n+1)^3 ≤ Q^3*(Q*Q)^3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q^9 := by ring
      _ ≤ Q^200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, elim170, hK, depth⟩ := scale T.n (((100*m^3:ℕ):ℝ)^200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [ar7, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) hJA)
  have hT:10^6*((ExpBd.max18 2000 T.n:ℝ)+1)^3 ≤ t := by
    refine le_trans ?_ elim170
    rw [← Nat.cast_pow (100*m^3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 expE)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := ExpBd.PrLevels.insertLePow (containsMax hT hK (logLeT2 n0 hT hK depth)) hQ hMulLeQ elim170
  obtain ⟨S, num, facBd, sizes⟩ := hL d (ExpBd.EffIneq.FilHtBd.degLog2 d) T.n J t _ n0 hT hK depth s₁ s₂
  exact preTol ⟨num, facBd, hQ, n0, hMulLeQ, elim170, sizes⟩ hyp hl ((Nat.cast_nonneg _).trans hJA) inr38
/-- 展开证整数运算得MaxRed ar7 -/
theorem ar19:Ar125 := fun scale hL T _ _ m _ hyp hl hJA =>
  have hQ := (ExpBd.PrLevels.powBd74 hyp).2.2.1
  max39 scale @hL hyp hl hJA
    (((Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans
      (Nat.le_self_pow (by unfold max5; omega) _))
end Arithmetic.AbcPoly
end
end

/- P.M95433 -/
section
namespace Arithmetic.AbcPoly
variable (subfieldIff:DepCard logLog) (lifts:E.WidthExpThry.MaxLog)
include subfieldIff lifts
/-- 核验塔常数中的UnifBudget -/
theorem uniformPrimeVanishing_of_lifting_inputs:RationalAbc.UnifBudget IntegerPrimeVanishingCriterion (towerSz ar7) :=
  card9 WittVan.ar46 @subfieldIff cardLeSelfPow ExpBd.AtomDep2.letLarge ExpBd.IntegerRed.constHA
    (ar19 maxUnfold (ar10 @lifts))
/-- 化简核对AbcInequality条件 -/
theorem abcStatementAbcInequality
    (idealMem: ∀ B, RationalAbc.UnifBudget IntegerPrimeVanishingCriterion B → ∀ j, 2 ≤ j → RationalAbc.LogAbove j (RationalAbc.logCutoff B j))
    (size:RationalAbc.SzDepth) (nat:RationalAbc.NaturalInequalityAtOfLogRadicalBound) (h:RationalAbc.AbcTower3) :
    AbcStatement.AbcInequality ∧ AbcStatement.LogarithmicRadicalBound :=
  have above := idealMem _ (uniformPrimeVanishing_of_lifting_inputs @subfieldIff @lifts)
  ⟨abcAt above (szHt size depthLeSucc) nat, fun a b c ha hb hab e hc hl => by
    simpa using towerIdealMem above (szHt size depthLeSucc) h a b c ha hb hab e hc (by simpa using hl)⟩
end Arithmetic.AbcPoly
end

/- P.M51623 -/
section
namespace Arithmetic
open RationalAbc in
/-- 核验有理数域中的AbcInequality -/
theorem AbcPoly.abc_and_logarithmicRadicalBound:AbcStatement.AbcInequality ∧ AbcStatement.LogarithmicRadicalBound :=
  AbcPoly.abcStatementAbcInequality @AbcPoly.prCoeff @E.WidthExpThry.ar60
    (ExpBd.EffIneq.RationalAbc.logbudget ExpBd.EffIneq.RationalAbc.expLogBd ExpBd.EffIneq.RationalAbc.depthDepth (ExpBd.EffIneq.RationalAbc.szVal ChartPoly.prCharP7 WittVan.elim)
      (ExpBd.EffIneq.RationalAbc.logcertificate ExpBd.EffIneq.RationalAbc.hQLeLeRight (ExpBd.EffIneq.RationalAbc.smallGrouping ExpBd.EffIneq.RationalAbc.groupbd)
        (ExpBd.EffIneq.RationalAbc.hkLePow ExpBd.EffIneq.RationalAbc.ar103 (ExpBd.EffIneq.RationalAbc.rkLePosLeft ExpBd.EffIneq.RationalAbc.ar103 (ExpBd.EffIneq.RationalAbc.outPr10 ExpBd.EffIneq.RationalAbc.evalIdEval2 ExpBd.EffIneq.RationalAbc.leSig)))))
    ExpBd.EffIneq.RationalAbc.cardA ExpBd.EffIneq.RationalAbc.abcAbove ExpBd.EffIneq.RationalAbc.logLogPos
/-- 推出AbcStatement.AbcInequality -/
theorem abcInequalityRationals:AbcStatement.AbcInequality := AbcPoly.abc_and_logarithmicRadicalBound.1
end Arithmetic
end
